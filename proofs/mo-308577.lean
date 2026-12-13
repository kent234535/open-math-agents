import OMAStatements.S_mo_308577

namespace OMA.P_mo_308577

open OMA.S_mo_308577

open Classical

/-! ## Section 1: Basic Ordered Field Algebra and Order Lemmas -/

section FieldOps

variable {k : Type} (F : OrderedField k)

private def sub (a b : k) : k := F.add a (F.neg b)
private def two : k := F.add F.one F.one
private def three : k := F.add (two F) F.one
private def four : k := F.add (three F) F.one
private def five : k := F.add (four F) F.one

private lemma add_zero (a : k) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma add_right_neg (a : k) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private lemma add_left_cancel {a b c : k} (h : F.add c a = F.add c b) : a = b := by
  have h1 := congrArg (F.add (F.neg c)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private lemma add_right_cancel {a b c : k} (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact add_left_cancel F h

private lemma neg_eq_of_add_eq_zero {a b : k} (h : F.add a b = F.zero) : b = F.neg a := by
  apply add_left_cancel F (c := a)
  rw [h, add_right_neg]

private lemma neg_zero : F.neg F.zero = F.zero :=
  (neg_eq_of_add_eq_zero F (F.zero_add F.zero)).symm

private lemma neg_neg (a : k) : F.neg (F.neg a) = a :=
  (neg_eq_of_add_eq_zero F (F.add_left_neg a)).symm

private lemma neg_add (a b : k) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply neg_eq_of_add_eq_zero F
  rw [F.add_assoc, ← F.add_assoc b (F.neg a), F.add_comm b (F.neg a),
      F.add_assoc (F.neg a) b (F.neg b), add_right_neg, add_zero, add_right_neg]

private lemma neg_inj {a b : k} (h : F.neg a = F.neg b) : a = b := by
  have := congrArg F.neg h
  rwa [neg_neg, neg_neg] at this

private lemma sub_self (a : k) : sub F a a = F.zero := add_right_neg F a

private lemma eq_of_sub_eq_zero {a b : k} (h : sub F a b = F.zero) : a = b := by
  apply add_right_cancel F (c := F.neg b)
  unfold sub at h
  rw [h, add_right_neg]

private lemma sub_eq_zero_of_eq {a b : k} (h : a = b) : sub F a b = F.zero := by
  rw [h]; exact sub_self F b

private lemma mul_one (a : k) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private lemma right_distrib (a b c : k) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private lemma mul_zero (a : k) : F.mul a F.zero = F.zero := by
  apply add_left_cancel F (c := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, add_zero]

private lemma zero_mul (a : k) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

private lemma mul_neg (a b : k) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply neg_eq_of_add_eq_zero F
  rw [← F.left_distrib, add_right_neg, mul_zero]

private lemma neg_mul (a b : k) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

private lemma neg_mul_neg (a b : k) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

private lemma inv_mul_cancel {a : k} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm]; exact F.mul_inv_cancel a ha

private lemma mul_ne_zero {a b : k} (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  have h1 : F.mul (F.inv a) (F.mul a b) = F.mul (F.inv a) F.zero := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, inv_mul_cancel F ha, F.one_mul, mul_zero] at h1
  exact hb h1

private lemma eq_zero_of_mul_eq_zero_left {a b : k} (ha : a ≠ F.zero) (h : F.mul a b = F.zero) :
    b = F.zero := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, inv_mul_cancel F ha, F.one_mul, mul_zero] at h1
  exact h1

private lemma inv_ne_zero {a : k} (ha : a ≠ F.zero) : F.inv a ≠ F.zero := by
  intro h
  have h1 := F.mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact F.zero_ne_one h1

private lemma inv_neg {a : k} (ha : a ≠ F.zero) : F.inv (F.neg a) = F.neg (F.inv a) := by
  have hna : F.neg a ≠ F.zero := by
    intro h; apply ha; have := congrArg F.neg h; rwa [neg_neg, neg_zero] at this
  have h1 : F.mul (F.neg a) (F.inv (F.neg a)) = F.mul (F.neg a) (F.neg (F.inv a)) := by
    rw [F.mul_inv_cancel _ hna, neg_mul_neg, F.mul_inv_cancel a ha]
  have h2 := congrArg (F.mul (F.inv (F.neg a))) h1
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel F hna, F.one_mul, F.one_mul] at h2
  exact h2

private lemma add_add_add_comm (a b c d : k) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

/-! ### Order Lemmas -/

private lemma le_of_lt {a b : k} (h : F.lt a b) : F.le a b :=
  (F.lt_iff_le_not_le a b).mp h |>.1

private lemma not_le_of_lt {a b : k} (h : F.lt a b) : ¬ F.le b a :=
  (F.lt_iff_le_not_le a b).mp h |>.2

private lemma lt_irrefl (a : k) : ¬ F.lt a a := fun h => not_le_of_lt F h (F.le_refl a)

private lemma ne_of_lt {a b : k} (h : F.lt a b) : a ≠ b := by
  intro heq; subst heq; exact lt_irrefl F a h

private lemma ne_of_gt {a b : k} (h : F.lt a b) : b ≠ a := fun heq => ne_of_lt F h heq.symm

private lemma lt_of_le_of_lt {a b c : k} (hab : F.le a b) (hbc : F.lt b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le]
  exact ⟨F.le_trans a b c hab (le_of_lt F hbc), fun hca => not_le_of_lt F hbc (F.le_trans c a b hca hab)⟩

private lemma lt_of_lt_of_le {a b c : k} (hab : F.lt a b) (hbc : F.le b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le]
  exact ⟨F.le_trans a b c (le_of_lt F hab) hbc, fun hca => not_le_of_lt F hab (F.le_trans b c a hbc hca)⟩

private lemma lt_trans {a b c : k} (hab : F.lt a b) (hbc : F.lt b c) : F.lt a c :=
  lt_of_le_of_lt F (le_of_lt F hab) hbc

private lemma add_le_add_right {a b : k} (c : k) (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]; exact F.add_le_add_left a b c h

private lemma add_le_add {a b c d : k} (hab : F.le a b) (hcd : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (add_le_add_right F c hab) (F.add_le_add_left c d b hcd)

private lemma add_lt_add_left {a b : k} (c : k) (h : F.lt a b) : F.lt (F.add c a) (F.add c b) := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.add_le_add_left a b c (le_of_lt F h), fun hba => ?_⟩
  have h1 := F.add_le_add_left _ _ (F.neg c) hba
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact not_le_of_lt F h h1

private lemma add_lt_add_right {a b : k} (c : k) (h : F.lt a b) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]; exact add_lt_add_left F c h

private lemma add_lt_add {a b c d : k} (hab : F.lt a b) (hcd : F.lt c d) :
    F.lt (F.add a c) (F.add b d) :=
  lt_trans F (add_lt_add_right F c hab) (add_lt_add_left F b hcd)

private lemma add_pos {a b : k} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.add a b) := by
  have h := add_lt_add F ha hb
  rwa [F.zero_add] at h

private lemma add_nonneg {a b : k} (ha : F.le F.zero a) (hb : F.le F.zero b) :
    F.le F.zero (F.add a b) := by
  have h := add_le_add F ha hb
  rwa [F.zero_add] at h

private lemma neg_le_neg {a b : k} (h : F.le a b) : F.le (F.neg b) (F.neg a) := by
  have h1 := F.add_le_add_left a b (F.add (F.neg a) (F.neg b)) h
  have hl : F.add (F.add (F.neg a) (F.neg b)) a = F.neg b := by
    rw [F.add_comm (F.neg a) (F.neg b), F.add_assoc, F.add_left_neg, add_zero]
  have hr : F.add (F.add (F.neg a) (F.neg b)) b = F.neg a := by
    rw [F.add_assoc, F.add_left_neg, add_zero]
  rwa [hl, hr] at h1

private lemma neg_lt_neg {a b : k} (h : F.lt a b) : F.lt (F.neg b) (F.neg a) := by
  rw [F.lt_iff_le_not_le]
  refine ⟨neg_le_neg F (le_of_lt F h), fun hle => ?_⟩
  have h1 := neg_le_neg F hle
  rw [neg_neg, neg_neg] at h1
  exact not_le_of_lt F h h1

private lemma neg_pos_of_neg {a : k} (h : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have := neg_lt_neg F h; rwa [neg_zero] at this

private lemma neg_neg_of_pos {a : k} (h : F.lt F.zero a) : F.lt (F.neg a) F.zero := by
  have := neg_lt_neg F h; rwa [neg_zero] at this

private lemma neg_nonneg_of_nonpos {a : k} (h : F.le a F.zero) : F.le F.zero (F.neg a) := by
  have := neg_le_neg F h; rwa [neg_zero] at this

private lemma neg_nonpos_of_nonneg {a : k} (h : F.le F.zero a) : F.le (F.neg a) F.zero := by
  have := neg_le_neg F h; rwa [neg_zero] at this

private lemma sub_nonneg_of_le {a b : k} (h : F.le b a) : F.le F.zero (sub F a b) := by
  have := add_le_add_right F (F.neg b) h
  rwa [add_right_neg] at this

private lemma sub_pos_of_lt {a b : k} (h : F.lt b a) : F.lt F.zero (sub F a b) := by
  have := add_lt_add_right F (F.neg b) h
  rwa [add_right_neg] at this

private lemma le_of_sub_nonneg {a b : k} (h : F.le F.zero (sub F a b)) : F.le b a := by
  have := add_le_add_right F b h
  rw [F.zero_add, sub, F.add_assoc, F.add_left_neg, add_zero] at this
  exact this

private lemma lt_of_sub_pos {a b : k} (h : F.lt F.zero (sub F a b)) : F.lt b a := by
  have := add_lt_add_right F b h
  rw [F.zero_add, sub, F.add_assoc, F.add_left_neg, add_zero] at this
  exact this

private lemma lt_trichotomy (a b : k) : F.lt a b ∨ a = b ∨ F.lt b a := by
  rcases F.le_total a b with hab | hba
  · by_cases h : F.le b a
    · exact Or.inr (Or.inl (F.le_antisymm a b hab h))
    · exact Or.inl ((F.lt_iff_le_not_le a b).mpr ⟨hab, h⟩)
  · by_cases h : F.le a b
    · exact Or.inr (Or.inl (F.le_antisymm a b h hba))
    · exact Or.inr (Or.inr ((F.lt_iff_le_not_le b a).mpr ⟨hba, h⟩))

private lemma le_of_not_lt {a b : k} (h : ¬ F.lt b a) : F.le a b := by
  rcases lt_trichotomy F a b with h1 | rfl | h2
  · exact le_of_lt F h1
  · exact F.le_refl a
  · exact False.elim (h h2)

private lemma mul_nonneg {a b : k} (ha : F.le F.zero a) (hb : F.le F.zero b) :
    F.le F.zero (F.mul a b) := by
  rcases lt_trichotomy F F.zero a with ha' | rfl | ha'
  · rcases lt_trichotomy F F.zero b with hb' | rfl | hb'
    · exact le_of_lt F (F.mul_pos a b ha' hb')
    · rw [mul_zero]; exact F.le_refl F.zero
    · exact False.elim (not_le_of_lt F hb' hb)
  · rw [zero_mul]; exact F.le_refl F.zero
  · exact False.elim (not_le_of_lt F ha' ha)

private lemma mul_le_mul_of_nonneg_left {a b c : k} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul c a) (F.mul c b) := by
  apply le_of_sub_nonneg F
  have h1 : sub F (F.mul c b) (F.mul c a) = F.mul c (sub F b a) := by
    rw [sub, sub, F.left_distrib, mul_neg]
  rw [h1]
  exact mul_nonneg F hc (sub_nonneg_of_le F hab)

private lemma mul_le_mul_of_nonneg_right {a b c : k} (hc : F.le F.zero c) (hab : F.le a b) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left F hc hab

private lemma mul_lt_mul_of_pos_left {a b c : k} (hc : F.lt F.zero c) (hab : F.lt a b) :
    F.lt (F.mul c a) (F.mul c b) := by
  apply lt_of_sub_pos F
  have h1 : sub F (F.mul c b) (F.mul c a) = F.mul c (sub F b a) := by
    rw [sub, sub, F.left_distrib, mul_neg]
  rw [h1]
  exact F.mul_pos c (sub F b a) hc (sub_pos_of_lt F hab)

private lemma mul_lt_mul_of_pos_right {a b c : k} (hc : F.lt F.zero c) (hab : F.lt a b) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_left F hc hab

private lemma sq_nonneg (a : k) : F.le F.zero (F.mul a a) := by
  rcases F.le_total F.zero a with h | h
  · exact mul_nonneg F h h
  · rw [← neg_mul_neg F a a]
    have hn := neg_nonneg_of_nonpos F h
    exact mul_nonneg F hn hn

private lemma inv_pos_of_pos {a : k} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  rcases lt_trichotomy F F.zero (F.inv a) with h | h | h
  · exact h
  · exfalso
    have h1 := F.mul_inv_cancel a (ne_of_gt F ha)
    rw [← h, mul_zero] at h1
    exact F.zero_ne_one h1
  · exfalso
    have h1 : F.lt F.zero (F.mul a (F.neg (F.inv a))) := F.mul_pos a (F.neg (F.inv a)) ha (neg_pos_of_neg F h)
    rw [mul_neg, F.mul_inv_cancel a (ne_of_gt F ha)] at h1
    have h2 := neg_lt_neg F h1
    rw [neg_neg, neg_zero] at h2
    exact lt_irrefl F F.zero (lt_trans F F.zero_lt_one h2)

private lemma inv_neg_of_neg {a : k} (ha : F.lt a F.zero) : F.lt (F.inv a) F.zero := by
  have h1 : F.lt F.zero (F.inv (F.neg a)) := inv_pos_of_pos F (neg_pos_of_neg F ha)
  rw [inv_neg F (ne_of_lt F ha)] at h1
  have h2 := neg_lt_neg F h1
  rwa [neg_neg, neg_zero] at h2

private lemma two_pos : F.lt F.zero (two F) := add_pos F F.zero_lt_one F.zero_lt_one
private lemma two_ne_zero : two F ≠ F.zero := ne_of_gt F (two_pos F)
private lemma three_pos : F.lt F.zero (three F) := add_pos F (two_pos F) F.zero_lt_one
private lemma three_ne_zero : three F ≠ F.zero := ne_of_gt F (three_pos F)
private lemma four_pos : F.lt F.zero (four F) := add_pos F (three_pos F) F.zero_lt_one
private lemma four_ne_zero : four F ≠ F.zero := ne_of_gt F (four_pos F)
private lemma five_pos : F.lt F.zero (five F) := add_pos F (four_pos F) F.zero_lt_one
private lemma five_ne_zero : five F ≠ F.zero := ne_of_gt F (five_pos F)

private noncomputable def absVal (a : k) : k :=
  if F.le F.zero a then a else F.neg a

private lemma absVal_nonneg (a : k) : F.le F.zero (absVal F a) := by
  unfold absVal
  split
  · assumption
  · rename_i h
    exact neg_nonneg_of_nonpos F (le_of_not_lt F (fun hlt => h (le_of_lt F hlt)))

private lemma le_absVal (a : k) : F.le a (absVal F a) := by
  unfold absVal
  split
  · exact F.le_refl a
  · rename_i h
    have ha : F.le a F.zero := le_of_not_lt F (fun hlt => h (le_of_lt F hlt))
    exact F.le_trans a F.zero (F.neg a) ha (neg_nonneg_of_nonpos F ha)

private lemma neg_le_absVal (a : k) : F.le (F.neg a) (absVal F a) := by
  unfold absVal
  split
  · rename_i h
    exact F.le_trans (F.neg a) F.zero a (neg_nonpos_of_nonneg F h) h
  · exact F.le_refl (F.neg a)

private lemma neg_absVal_le (a : k) : F.le (F.neg (absVal F a)) a := by
  have := neg_le_neg F (neg_le_absVal F a)
  rwa [neg_neg] at this

private noncomputable def minVal (a b : k) : k :=
  if F.le a b then a else b

private lemma minVal_le_left (a b : k) : F.le (minVal F a b) a := by
  unfold minVal; split
  · exact F.le_refl a
  · rename_i h; exact le_of_not_lt F (fun hlt => h (le_of_lt F hlt))

private lemma minVal_le_right (a b : k) : F.le (minVal F a b) b := by
  unfold minVal; split
  · assumption
  · exact F.le_refl b

private lemma minVal_pos {a b : k} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (minVal F a b) := by
  unfold minVal; split <;> assumption

private noncomputable def maxVal (a b : k) : k :=
  if F.le a b then b else a

private lemma le_maxVal_left (a b : k) : F.le a (maxVal F a b) := by
  unfold maxVal; split
  · assumption
  · exact F.le_refl a

private lemma le_maxVal_right (a b : k) : F.le b (maxVal F a b) := by
  unfold maxVal; split
  · exact F.le_refl b
  · rename_i h; exact le_of_not_lt F (fun hlt => h (le_of_lt F hlt))

/-- Core algebraic lemma: a quadratic polynomial `A + B t + D t^2` over any ordered field
that is `>= 0` on `(0, 1)` and `<= 0` on `(-1, 0)` must have `A = 0`. -/
private lemma quad_zero_of_sign_change (A B D : k)
    (hpos : ∀ t, F.lt F.zero t → F.lt t F.one →
      F.le F.zero (F.add (F.add A (F.mul B t)) (F.mul D (F.mul t t))))
    (hneg : ∀ t, F.lt (F.neg F.one) t → F.lt t F.zero →
      F.le (F.add (F.add A (F.mul B t)) (F.mul D (F.mul t t))) F.zero) :
    A = F.zero := by
  let M : k := F.add F.one (F.add (absVal F B) (absVal F D))
  have hM_gt : F.lt F.zero M :=
    lt_of_lt_of_le F F.zero_lt_one
      (by
        have h1 := add_nonneg F (absVal_nonneg F B) (absVal_nonneg F D)
        have h2 := F.add_le_add_left _ _ F.one h1
        rwa [add_zero] at h2)
  have hBD_lt_M : F.lt (F.add (absVal F B) (absVal F D)) M := by
    have h := add_lt_add_right F (F.add (absVal F B) (absVal F D)) F.zero_lt_one
    rwa [F.zero_add] at h
  have hhalf_pos : F.lt F.zero (F.inv (two F)) := inv_pos_of_pos F (two_pos F)
  have hhalf_lt_one : F.lt (F.inv (two F)) F.one := by
    have h1 : F.lt F.one (two F) := by
      have := F.add_le_add_left F.zero F.one F.one (le_of_lt F F.zero_lt_one)
      have h' := add_lt_add_left F F.one F.zero_lt_one
      rwa [add_zero] at h'
    have h2 := mul_lt_mul_of_pos_left F hhalf_pos h1
    rwa [mul_one, inv_mul_cancel F (two_ne_zero F)] at h2
  rcases lt_trichotomy F A F.zero with hAneg | hAz | hApos
  · -- Case A < 0: pick small t > 0 to contradict hpos
    let nA := F.neg A
    have hnA : F.lt F.zero nA := neg_pos_of_neg F hAneg
    let t := minVal F (F.inv (two F)) (F.mul nA (F.inv (F.mul (two F) M)))
    have h2M_pos : F.lt F.zero (F.mul (two F) M) := F.mul_pos _ _ (two_pos F) hM_gt
    have ht_pos : F.lt F.zero t :=
      minVal_pos F hhalf_pos (F.mul_pos _ _ hnA (inv_pos_of_pos F h2M_pos))
    have ht_lt1 : F.lt t F.one := lt_of_le_of_lt F (minVal_le_left F _ _) hhalf_lt_one
    have ht_le_bound : F.le t (F.mul nA (F.inv (F.mul (two F) M))) := minVal_le_right F _ _
    have ht_sq_le : F.le (F.mul t t) t := by
      have h1 := mul_le_mul_of_nonneg_left F (le_of_lt F ht_pos) (le_of_lt F ht_lt1)
      rwa [mul_one] at h1
    have hBt : F.le (F.mul B t) (F.mul (absVal F B) t) :=
      mul_le_mul_of_nonneg_right F (le_of_lt F ht_pos) (le_absVal F B)
    have hDt2 : F.le (F.mul D (F.mul t t)) (F.mul (absVal F D) t) :=
      F.le_trans _ _ _
        (mul_le_mul_of_nonneg_right F (mul_nonneg F (le_of_lt F ht_pos) (le_of_lt F ht_pos)) (le_absVal F D))
        (mul_le_mul_of_nonneg_left F (absVal_nonneg F D) ht_sq_le)
    have hsum_le : F.le (F.add (F.mul B t) (F.mul D (F.mul t t)))
        (F.mul (F.add (absVal F B) (absVal F D)) t) := by
      rw [right_distrib]; exact add_le_add F hBt hDt2
    have hlt_Mt : F.lt (F.mul (F.add (absVal F B) (absVal F D)) t) (F.mul M t) :=
      mul_lt_mul_of_pos_right F ht_pos hBD_lt_M
    have hMt_lt : F.lt (F.mul M t) nA := by
      have h1 : F.le (F.mul M t) (F.mul M (F.mul nA (F.inv (F.mul (two F) M)))) :=
        mul_le_mul_of_nonneg_left F (le_of_lt F hM_gt) ht_le_bound
      have h2' : F.mul M (F.mul nA (F.inv (F.mul (two F) M))) = F.mul nA (F.inv (two F)) := by
        have hMne : M ≠ F.zero := ne_of_gt F hM_gt
        have h2ne : two F ≠ F.zero := two_ne_zero F
        have h2Mne : F.mul (two F) M ≠ F.zero := mul_ne_zero F h2ne hMne
        have heq : F.mul (F.mul (two F) M) (F.mul M (F.mul nA (F.inv (F.mul (two F) M)))) =
            F.mul (F.mul (two F) M) (F.mul nA (F.inv (two F))) := by
          calc
            F.mul (F.mul (two F) M) (F.mul M (F.mul nA (F.inv (F.mul (two F) M))))
                = F.mul M (F.mul nA (F.mul (F.mul (two F) M) (F.inv (F.mul (two F) M)))) := by
                  rw [F.mul_comm (F.mul (two F) M) (F.mul M _), F.mul_assoc, F.mul_assoc,
                      F.mul_comm (F.inv (F.mul (two F) M)) (F.mul (two F) M)]
            _ = F.mul M nA := by rw [F.mul_inv_cancel _ h2Mne, mul_one]
            _ = F.mul M (F.mul nA (F.mul (two F) (F.inv (two F)))) := by
                  rw [F.mul_inv_cancel _ h2ne, mul_one]
            _ = F.mul (F.mul (two F) M) (F.mul nA (F.inv (two F))) := by
                  rw [F.mul_comm (two F) M, F.mul_assoc, F.mul_comm (two F) (F.mul nA _),
                      F.mul_assoc nA (F.inv (two F)) (two F), F.mul_comm (F.inv (two F)) (two F)]
        have := congrArg (F.mul (F.inv (F.mul (two F) M))) heq
        rw [← F.mul_assoc (F.inv (F.mul (two F) M)) (F.mul (two F) M),
            ← F.mul_assoc (F.inv (F.mul (two F) M)) (F.mul (two F) M),
            inv_mul_cancel F h2Mne, F.one_mul, F.one_mul] at this
        exact this
      rw [h2'] at h1
      have h3 : F.lt (F.mul nA (F.inv (two F))) nA := by
        have := mul_lt_mul_of_pos_left F hnA hhalf_lt_one
        rwa [mul_one] at this
      exact lt_of_le_of_lt F h1 h3
    have htot : F.lt (F.add (F.mul B t) (F.mul D (F.mul t t))) nA :=
      lt_trans F (lt_of_le_of_lt F hsum_le hlt_Mt) hMt_lt
    have hlt0 : F.lt (F.add (F.add A (F.mul B t)) (F.mul D (F.mul t t))) F.zero := by
      rw [F.add_assoc]
      have := add_lt_add_left F A htot
      rwa [add_right_neg] at this
    exact False.elim (not_le_of_lt F hlt0 (hpos t ht_pos ht_lt1))
  · exact hAz
  · -- Case A > 0: pick small s > 0 and t = -s < 0 to contradict hneg
    let s := minVal F (F.inv (two F)) (F.mul A (F.inv (F.mul (two F) M)))
    have h2M_pos : F.lt F.zero (F.mul (two F) M) := F.mul_pos _ _ (two_pos F) hM_gt
    have hs_pos : F.lt F.zero s :=
      minVal_pos F hhalf_pos (F.mul_pos _ _ hApos (inv_pos_of_pos F h2M_pos))
    have hs_lt1 : F.lt s F.one := lt_of_le_of_lt F (minVal_le_left F _ _) hhalf_lt_one
    have hs_le_bound : F.le s (F.mul A (F.inv (F.mul (two F) M))) := minVal_le_right F _ _
    let t := F.neg s
    have ht_neg : F.lt t F.zero := neg_neg_of_pos F hs_pos
    have ht_gt_neg1 : F.lt (F.neg F.one) t := neg_lt_neg F hs_lt1
    have hs_sq_le : F.le (F.mul s s) s := by
      have h1 := mul_le_mul_of_nonneg_left F (le_of_lt F hs_pos) (le_of_lt F hs_lt1)
      rwa [mul_one] at h1
    have hBt : F.le (F.neg (F.mul (absVal F B) s)) (F.mul B t) := by
      have h1 : F.mul B t = F.mul (F.neg B) s := by rw [mul_neg, neg_mul]
      rw [h1, ← neg_mul]
      have h2 := neg_le_neg F (le_absVal F B)
      exact mul_le_mul_of_nonneg_right F (le_of_lt F hs_pos) h2
    have hDt2 : F.le (F.neg (F.mul (absVal F D) s)) (F.mul D (F.mul t t)) := by
      have h1 : F.mul t t = F.mul s s := neg_mul_neg F s s
      rw [h1]
      have h2 : F.le (F.mul (F.neg (absVal F D)) (F.mul s s)) (F.mul D (F.mul s s)) :=
        mul_le_mul_of_nonneg_right F (mul_nonneg F (le_of_lt F hs_pos) (le_of_lt F hs_pos)) (neg_absVal_le F D)
      have h3 : F.le (F.neg (F.mul (absVal F D) s)) (F.mul (F.neg (absVal F D)) (F.mul s s)) := by
        rw [neg_mul]
        exact neg_le_neg F (mul_le_mul_of_nonneg_left F (absVal_nonneg F D) hs_sq_le)
      exact F.le_trans _ _ _ h3 h2
    have hsum_ge : F.le (F.neg (F.mul (F.add (absVal F B) (absVal F D)) s))
        (F.add (F.mul B t) (F.mul D (F.mul t t))) := by
      rw [right_distrib, neg_add]; exact add_le_add F hBt hDt2
    have hlt_Ms : F.lt (F.mul (F.add (absVal F B) (absVal F D)) s) (F.mul M s) :=
      mul_lt_mul_of_pos_right F hs_pos hBD_lt_M
    have hMs_lt : F.lt (F.mul M s) A := by
      have h1 : F.le (F.mul M s) (F.mul M (F.mul A (F.inv (F.mul (two F) M)))) :=
        mul_le_mul_of_nonneg_left F (le_of_lt F hM_gt) hs_le_bound
      have h2 : F.mul M (F.mul A (F.inv (F.mul (two F) M))) = F.mul A (F.inv (two F)) := by
        have hMne : M ≠ F.zero := ne_of_gt F hM_gt
        have h2ne : two F ≠ F.zero := two_ne_zero F
        have h2Mne : F.mul (two F) M ≠ F.zero := mul_ne_zero F h2ne hMne
        have heq : F.mul (F.mul (two F) M) (F.mul M (F.mul A (F.inv (F.mul (two F) M)))) =
            F.mul (F.mul (two F) M) (F.mul A (F.inv (two F))) := by
          calc
            F.mul (F.mul (two F) M) (F.mul M (F.mul A (F.inv (F.mul (two F) M))))
                = F.mul M (F.mul A (F.mul (F.mul (two F) M) (F.inv (F.mul (two F) M)))) := by
                  rw [F.mul_comm (F.mul (two F) M) (F.mul M _), F.mul_assoc, F.mul_assoc,
                      F.mul_comm (F.inv (F.mul (two F) M)) (F.mul (two F) M)]
            _ = F.mul M A := by rw [F.mul_inv_cancel _ h2Mne, mul_one]
            _ = F.mul M (F.mul A (F.mul (two F) (F.inv (two F)))) := by
                  rw [F.mul_inv_cancel _ h2ne, mul_one]
            _ = F.mul (F.mul (two F) M) (F.mul A (F.inv (two F))) := by
                  rw [F.mul_comm (two F) M, F.mul_assoc, F.mul_comm (two F) (F.mul A _),
                      F.mul_assoc A (F.inv (two F)) (two F), F.mul_comm (F.inv (two F)) (two F)]
        have := congrArg (F.mul (F.inv (F.mul (two F) M))) heq
        rw [← F.mul_assoc (F.inv (F.mul (two F) M)) (F.mul (two F) M),
            ← F.mul_assoc (F.inv (F.mul (two F) M)) (F.mul (two F) M),
            inv_mul_cancel F h2Mne, F.one_mul, F.one_mul] at this
        exact this
      rw [h2] at h1
      have h3 : F.lt (F.mul A (F.inv (two F))) A := by
        have := mul_lt_mul_of_pos_left F hApos hhalf_lt_one
        rwa [mul_one] at this
      exact lt_of_le_of_lt F h1 h3
    have hgt_negA : F.lt (F.neg A) (F.add (F.mul B t) (F.mul D (F.mul t t))) :=
      lt_of_lt_of_le F (neg_lt_neg F (lt_trans F hlt_Ms hMs_lt)) hsum_ge
    have hgt0 : F.lt F.zero (F.add (F.add A (F.mul B t)) (F.mul D (F.mul t t))) := by
      rw [F.add_assoc]
      have := add_lt_add_left F A hgt_negA
      rwa [add_right_neg] at this
    exact False.elim (not_le_of_lt F hgt0 (hneg t ht_gt_neg1 ht_neg))

end FieldOps

/-! ## Section 2: Finite Sums, Inner Product, and Basis Vectors -/

section VecInner

variable {k : Type} (F : OrderedField k)

private def vecZero (n : Nat) : Fin n → k := fun _ => F.zero

private def stdBasis {n : Nat} (i : Fin n) : Fin n → k :=
  fun j => if j = i then F.one else F.zero

private lemma finSum_zero : ∀ (n : Nat), finSum F (fun _ : Fin n => F.zero) = F.zero
  | 0 => rfl
  | n + 1 => by simp only [finSum, finSum_zero n, F.zero_add]

private lemma finSum_congr {n : Nat} {f g : Fin n → k} (h : ∀ i, f i = g i) :
    finSum F f = finSum F g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private lemma finSum_add {n : Nat} (f g : Fin n → k) :
    finSum F (fun i => F.add (f i) (g i)) = F.add (finSum F f) (finSum F g) := by
  induction n with
  | zero => simp only [finSum, F.zero_add]
  | succ n ih =>
    simp only [finSum]
    rw [ih, add_add_add_comm]

private lemma finSum_smul {n : Nat} (c : k) (f : Fin n → k) :
    finSum F (fun i => F.mul c (f i)) = F.mul c (finSum F f) := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih, F.left_distrib]

private lemma finSum_single {n : Nat} (i : Fin n) (v : k) :
    finSum F (fun j : Fin n => if j = i then v else F.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [finSum]
    by_cases hi : i.val = n
    · have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i := Fin.ext hi.symm
      rw [if_pos hlast]
      have hrest : finSum F (fun j : Fin n =>
          if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = i then v else F.zero) = F.zero := by
        rw [finSum_congr F (g := fun _ => F.zero)]
        · exact finSum_zero F n
        · intro j
          have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ i := by
            intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          rw [if_neg hne]
      rw [hrest, F.zero_add]
    · have hlt : i.val < n := by have := i.isLt; omega
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; exact hi this.symm
      rw [if_neg hne_last, add_zero]
      have hcongr : finSum F (fun j : Fin n =>
          if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = i then v else F.zero) =
          finSum F (fun j : Fin n => if j = ⟨i.val, hlt⟩ then v else F.zero) := by
        apply finSum_congr F
        intro j
        by_cases hj : j.val = i.val
        · rw [if_pos (Fin.ext hj), if_pos (Fin.ext hj)]
        · rw [if_neg (fun heq => hj (congrArg Fin.val heq)), if_neg (fun heq => hj (congrArg Fin.val heq))]
      rw [hcongr, ih ⟨i.val, hlt⟩]

private lemma semiInner_comm (p q : Nat) (x y : Fin (p + q) → k) :
    semiInner F p q x y = semiInner F p q y x := by
  unfold semiInner
  apply finSum_congr F
  intro i; rw [F.mul_comm (x i) (y i)]

private lemma semiInner_add_left (p q : Nat) (x₁ x₂ y : Fin (p + q) → k) :
    semiInner F p q (vecAdd F x₁ x₂) y = F.add (semiInner F p q x₁ y) (semiInner F p q x₂ y) := by
  unfold semiInner vecAdd
  rw [← finSum_add]
  apply finSum_congr F
  intro i; rw [right_distrib, F.left_distrib]

private lemma semiInner_add_right (p q : Nat) (x y₁ y₂ : Fin (p + q) → k) :
    semiInner F p q x (vecAdd F y₁ y₂) = F.add (semiInner F p q x y₁) (semiInner F p q x y₂) := by
  rw [semiInner_comm, semiInner_add_left, semiInner_comm F p q y₁ x, semiInner_comm F p q y₂ x]

private lemma semiInner_smul_left (p q : Nat) (c : k) (x y : Fin (p + q) → k) :
    semiInner F p q (vecSmul F c x) y = F.mul c (semiInner F p q x y) := by
  unfold semiInner vecSmul
  rw [← finSum_smul]
  apply finSum_congr F
  intro i
  rw [F.mul_assoc c (x i) (y i), ← F.mul_assoc (sigSign F p q i) c _,
      F.mul_comm (sigSign F p q i) c, F.mul_assoc]

private lemma semiInner_smul_right (p q : Nat) (c : k) (x y : Fin (p + q) → k) :
    semiInner F p q x (vecSmul F c y) = F.mul c (semiInner F p q x y) := by
  rw [semiInner_comm, semiInner_smul_left, semiInner_comm]

private lemma semiInner_basis (p q : Nat) (i j : Fin (p + q)) :
    semiInner F p q (stdBasis F i) (stdBasis F j) = if i = j then sigSign F p q i else F.zero := by
  unfold semiInner stdBasis
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hcongr : finSum F (fun t : Fin (p + q) =>
        F.mul (sigSign F p q t) (F.mul (if t = i then F.one else F.zero) (if t = i then F.one else F.zero))) =
        finSum F (fun t : Fin (p + q) => if t = i then sigSign F p q i else F.zero) := by
      apply finSum_congr F; intro t
      by_cases ht : t = i
      · subst ht; simp only [ite_true]; rw [F.one_mul, mul_one]
      · simp only [ht, ite_false]; rw [zero_mul, mul_zero]
    rw [hcongr, finSum_single]
  · rw [if_neg hij]
    rw [finSum_congr F (g := fun _ => F.zero)]
    · exact finSum_zero F (p + q)
    · intro t
      by_cases hti : t = i
      · subst hti
        rw [if_pos rfl, if_neg hij, mul_zero, mul_zero]
      · rw [if_neg hti, zero_mul, mul_zero]

private lemma sigSign_sq (p q : Nat) (i : Fin (p + q)) :
    F.mul (sigSign F p q i) (sigSign F p q i) = F.one := by
  unfold sigSign; split
  · exact F.one_mul F.one
  · rw [neg_mul_neg, F.one_mul]

private lemma sigSign_ne_zero (p q : Nat) (i : Fin (p + q)) :
    sigSign F p q i ≠ F.zero := by
  unfold sigSign; split
  · exact F.zero_ne_one.symm
  · intro h; apply F.zero_ne_one.symm
    have := congrArg F.neg h; rwa [neg_neg, neg_zero] at this

private lemma sigSign_eq_or_neg (p q : Nat) (i j : Fin (p + q)) :
    sigSign F p q i = sigSign F p q j ∨ sigSign F p q i = F.neg (sigSign F p q j) := by
  unfold sigSign
  by_cases hi : i.val < p <;> by_cases hj : j.val < p
  · rw [if_pos hi, if_pos hj]; exact Or.inl rfl
  · rw [if_pos hi, if_neg hj]; exact Or.inr (neg_neg F F.one).symm
  · rw [if_neg hi, if_pos hj]; exact Or.inr rfl
  · rw [if_neg hi, if_neg hj]; exact Or.inl rfl

end VecInner

/-! ## Section 3: Algebraic Curvature Tensor Multilinearity & Constructions -/

section CurvProps

variable {k : Type} (F : OrderedField k)

private lemma R_skew_right {n : Nat} (T : AlgCurvTensor F n) (x y z w : Fin n → k) :
    T.R x y z w = F.neg (T.R x y w z) := by
  rw [T.pair_symm, T.skew_left, T.pair_symm]

private lemma R_self_left {n : Nat} (T : AlgCurvTensor F n) (x z w : Fin n → k) :
    T.R x x z w = F.zero := by
  have h1 : F.add (T.R x x z w) (T.R x x z w) = F.zero := by
    conv => lhs; rhs; rw [T.skew_left]
    exact add_right_neg F _
  have h2 : F.mul (two F) (T.R x x z w) = F.zero := by
    rw [two, right_distrib, F.one_mul]; exact h1
  exact eq_zero_of_mul_eq_zero_left F (two_ne_zero F) h2

private lemma R_self_right {n : Nat} (T : AlgCurvTensor F n) (x y z : Fin n → k) :
    T.R x y z z = F.zero := by
  rw [T.pair_symm]; exact R_self_left F T z x y

private lemma R_add_2 {n : Nat} (T : AlgCurvTensor F n) (x y₁ y₂ z w : Fin n → k) :
    T.R x (vecAdd F y₁ y₂) z w = F.add (T.R x y₁ z w) (T.R x y₂ z w) := by
  rw [T.skew_left, T.add_left, neg_add, ← T.skew_left, ← T.skew_left]

private lemma R_smul_2 {n : Nat} (T : AlgCurvTensor F n) (c : k) (x y z w : Fin n → k) :
    T.R x (vecSmul F c y) z w = F.mul c (T.R x y z w) := by
  rw [T.skew_left, T.smul_left, ← mul_neg, ← T.skew_left]

private lemma R_add_3 {n : Nat} (T : AlgCurvTensor F n) (x y z₁ z₂ w : Fin n → k) :
    T.R x y (vecAdd F z₁ z₂) w = F.add (T.R x y z₁ w) (T.R x y z₂ w) := by
  rw [T.pair_symm, T.add_left, T.pair_symm z₁, T.pair_symm z₂]

private lemma R_smul_3 {n : Nat} (T : AlgCurvTensor F n) (c : k) (x y z w : Fin n → k) :
    T.R x y (vecSmul F c z) w = F.mul c (T.R x y z w) := by
  rw [T.pair_symm, T.smul_left, T.pair_symm]

private lemma R_add_4 {n : Nat} (T : AlgCurvTensor F n) (x y z w₁ w₂ : Fin n → k) :
    T.R x y z (vecAdd F w₁ w₂) = F.add (T.R x y z w₁) (T.R x y z w₂) := by
  rw [T.pair_symm, R_add_2, T.pair_symm z w₁, T.pair_symm z w₂]

private lemma R_smul_4 {n : Nat} (T : AlgCurvTensor F n) (c : k) (x y z w : Fin n → k) :
    T.R x y z (vecSmul F c w) = F.mul c (T.R x y z w) := by
  rw [T.pair_symm, R_smul_2, T.pair_symm]

private lemma R_zero_1 {n : Nat} (T : AlgCurvTensor F n) (y z w : Fin n → k) :
    T.R (vecZero F n) y z w = F.zero := by
  have hz : vecZero F n = vecSmul F F.zero (vecZero F n) := by
    funext i; exact (zero_mul F F.zero).symm
  rw [hz, T.smul_left, zero_mul]

private lemma R_zero_2 {n : Nat} (T : AlgCurvTensor F n) (x z w : Fin n → k) :
    T.R x (vecZero F n) z w = F.zero := by
  rw [T.skew_left, R_zero_1, neg_zero]

private lemma R_zero_3 {n : Nat} (T : AlgCurvTensor F n) (x y w : Fin n → k) :
    T.R x y (vecZero F n) w = F.zero := by
  rw [T.pair_symm, R_zero_1]

private lemma R_zero_4 {n : Nat} (T : AlgCurvTensor F n) (x y z : Fin n → k) :
    T.R x y z (vecZero F n) = F.zero := by
  rw [T.pair_symm, R_zero_2]

/-- Standard constant-curvature tensor `c * (g(x,z)g(y,w) - g(x,w)g(y,z))` as an `AlgCurvTensor`. -/
private def mkConstCurv (p q : Nat) (c : k) : AlgCurvTensor F (p + q) where
  R := constCurvTensor F p q c
  add_left x₁ x₂ y z w := by
    unfold constCurvTensor
    rw [semiInner_add_left, semiInner_add_left, right_distrib, right_distrib,
        neg_add, add_add_add_comm, F.left_distrib]
  smul_left a x y z w := by
    unfold constCurvTensor
    rw [semiInner_smul_left, semiInner_smul_left, F.mul_assoc a, F.mul_assoc a,
        ← mul_neg, ← F.left_distrib, ← F.mul_assoc c a, F.mul_comm c a, F.mul_assoc]
  skew_left x y z w := by
    unfold constCurvTensor
    rw [← mul_neg F c, neg_add, neg_neg, F.add_comm, F.mul_comm (semiInner F p q y z),
        F.mul_comm (semiInner F p q y w)]
  pair_symm x y z w := by
    unfold constCurvTensor
    rw [semiInner_comm F p q x z, semiInner_comm F p q y w,
        semiInner_comm F p q x w, semiInner_comm F p q y z,
        F.mul_comm (semiInner F p q w x) (semiInner F p q z y)]
  bianchi x y z w := by
    unfold constCurvTensor
    rw [← F.left_distrib, ← F.left_distrib]
    suffices h : F.add
        (F.add (F.add (F.mul (semiInner F p q x z) (semiInner F p q y w))
                      (F.neg (F.mul (semiInner F p q x w) (semiInner F p q y z))))
               (F.add (F.mul (semiInner F p q y x) (semiInner F p q z w))
                      (F.neg (F.mul (semiInner F p q y w) (semiInner F p q z x)))))
        (F.add (F.mul (semiInner F p q z y) (semiInner F p q x w))
               (F.neg (F.mul (semiInner F p q z w) (semiInner F p q x y)))) = F.zero by
      rw [h, mul_zero]
    rw [semiInner_comm F p q y x, semiInner_comm F p q z x, semiInner_comm F p q z y]
    let a := F.mul (semiInner F p q x z) (semiInner F p q y w)
    let b := F.mul (semiInner F p q x w) (semiInner F p q y z)
    let d := F.mul (semiInner F p q x y) (semiInner F p q z w)
    have ha : F.mul (semiInner F p q y w) (semiInner F p q x z) = a := F.mul_comm _ _
    have hb : F.mul (semiInner F p q y z) (semiInner F p q x w) = b := F.mul_comm _ _
    have hd : F.mul (semiInner F p q z w) (semiInner F p q x y) = d := F.mul_comm _ _
    rw [ha, hb, hd]
    change F.add (F.add (F.add a (F.neg b)) (F.add d (F.neg a))) (F.add b (F.neg d)) = F.zero
    -- (a - b) + (d - a) + (b - d) = 0
    have h1 : F.add (F.add a (F.neg b)) (F.add d (F.neg a)) = F.add d (F.neg b) := by
      rw [add_add_add_comm, F.add_comm a d, F.add_assoc d a, F.add_comm (F.neg b) (F.neg a),
          ← F.add_assoc a (F.neg a), add_right_neg, F.zero_add]
    rw [h1, add_add_add_comm, F.add_comm d b, add_add_add_comm, add_right_neg, add_right_neg, F.zero_add]

/-- Difference of two algebraic curvature tensors `T₁ - T₂`. -/
private def curvSub {n : Nat} (T₁ T₂ : AlgCurvTensor F n) : AlgCurvTensor F n where
  R x y z w := sub F (T₁.R x y z w) (T₂.R x y z w)
  add_left x₁ x₂ y z w := by
    simp only [sub, T₁.add_left, T₂.add_left, neg_add, add_add_add_comm]
  smul_left c x y z w := by
    simp only [sub, T₁.smul_left, T₂.smul_left, F.left_distrib, mul_neg]
  skew_left x y z w := by
    simp only [sub]; rw [neg_add, neg_neg, T₁.skew_left, T₂.skew_left, neg_neg]
  pair_symm x y z w := by
    simp only [sub, T₁.pair_symm, T₂.pair_symm]
  bianchi x y z w := by
    simp only [sub]
    rw [add_add_add_comm F (T₁.R x y z w), add_add_add_comm, T₁.bianchi, ← neg_add, ← neg_add, T₂.bianchi,
        neg_zero, F.zero_add]

/-- Negation of an algebraic curvature tensor `-T`. -/
private def curvNeg {n : Nat} (T : AlgCurvTensor F n) : AlgCurvTensor F n where
  R x y z w := F.neg (T.R x y z w)
  add_left x₁ x₂ y z w := by rw [T.add_left, neg_add]
  smul_left c x y z w := by rw [T.smul_left, mul_neg]
  skew_left x y z w := by rw [T.skew_left, neg_neg]
  pair_symm x y z w := by rw [T.pair_symm]
  bianchi x y z w := by rw [← neg_add, ← neg_add, T.bianchi, neg_zero]

/-- If an algebraic curvature tensor vanishes on all 4-tuples of standard basis vectors,
it vanishes identically on all vectors. -/
private lemma curv_zero_of_basis_zero {n : Nat} (S : AlgCurvTensor F n)
    (hB : ∀ i j r l : Fin n, S.R (stdBasis F i) (stdBasis F j) (stdBasis F r) (stdBasis F l) = F.zero) :
    ∀ x y z w, S.R x y z w = F.zero := by
  -- Helper: any vector is a prefix-sum of basis vectors
  let prefixVec : (m : Nat) → (m ≤ n) → (Fin n → k) → (Fin n → k) := fun m _ x j =>
    if j.val < m then x j else F.zero
  have hprefix_zero : ∀ x, prefixVec 0 (Nat.zero_le n) x = vecZero F n := by
    intro x; funext j; simp [prefixVec, vecZero]
  have hprefix_full : ∀ x, prefixVec n (Nat.le_refl n) x = x := by
    intro x; funext j; simp [prefixVec, j.isLt]
  have hprefix_step : ∀ (m : Nat) (hm : m < n) (x : Fin n → k),
      prefixVec (m + 1) hm x =
        vecAdd F (prefixVec m (Nat.le_of_lt hm) x) (vecSmul F (x ⟨m, hm⟩) (stdBasis F ⟨m, hm⟩)) := by
    intro m hm x; funext j
    simp only [prefixVec, vecAdd, vecSmul, stdBasis]
    by_cases h1 : j.val < m
    · have h2 : j.val < m + 1 := Nat.lt_succ_of_lt h1
      have hne : j ≠ ⟨m, hm⟩ := fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
      simp only [h1, h2, hne, ite_true, ite_false]
      rw [mul_zero, add_zero]
    · by_cases h2 : j.val = m
      · have h3 : j.val < m + 1 := by omega
        have heq : j = ⟨m, hm⟩ := Fin.ext h2
        rw [if_pos h3, if_neg h1, if_pos heq, mul_one, F.zero_add, heq]
      · have h3 : ¬ j.val < m + 1 := by omega
        have hne : j ≠ ⟨m, hm⟩ := fun heq => h2 (congrArg Fin.val heq)
        simp only [h1, h3, hne, ite_false]
        rw [mul_zero, F.zero_add]
  have hstep1 : ∀ (f : (Fin n → k) → k),
      f (vecZero F n) = F.zero →
      (∀ u v, f (vecAdd F u v) = F.add (f u) (f v)) →
      (∀ c u, f (vecSmul F c u) = F.mul c (f u)) →
      (∀ i : Fin n, f (stdBasis F i) = F.zero) →
      ∀ x, f x = F.zero := by
    intro f h0 hadd hsmul hb x
    have hrec : ∀ (m : Nat) (hm : m ≤ n), f (prefixVec m hm x) = F.zero := by
      intro m
      induction m with
      | zero => intro _; rw [hprefix_zero]; exact h0
      | succ m ih =>
        intro hm
        rw [hprefix_step m hm x, hadd, ih (Nat.le_of_lt hm), hsmul, hb ⟨m, hm⟩, mul_zero, F.zero_add]
    rw [← hprefix_full x]; exact hrec n (Nat.le_refl n)
  have h4 : ∀ i j r w, S.R (stdBasis F i) (stdBasis F j) (stdBasis F r) w = F.zero := fun i j r =>
    hstep1 (fun w => S.R (stdBasis F i) (stdBasis F j) (stdBasis F r) w)
      (R_zero_4 F S _ _ _) (fun u v => R_add_4 F S _ _ _ u v)
      (fun c u => R_smul_4 F S c _ _ _ u) (fun l => hB i j r l)
  have h3 : ∀ i j z w, S.R (stdBasis F i) (stdBasis F j) z w = F.zero := fun i j z w =>
    hstep1 (fun z => S.R (stdBasis F i) (stdBasis F j) z w)
      (R_zero_3 F S _ _ _) (fun u v => R_add_3 F S _ _ u v _)
      (fun c u => R_smul_3 F S c _ _ u _) (fun r => h4 i j r w) z
  have h2 : ∀ i y z w, S.R (stdBasis F i) y z w = F.zero := fun i y z w =>
    hstep1 (fun y => S.R (stdBasis F i) y z w)
      (R_zero_2 F S _ _ _) (fun u v => R_add_2 F S _ u v _ _)
      (fun c u => R_smul_2 F S c _ u _ _) (fun j => h3 i j z w) y
  intro x y z w
  exact hstep1 (fun x => S.R x y z w)
    (R_zero_1 F S _ _ _) (fun u v => S.add_left u v _ _ _)
    (fun c u => S.smul_left c u _ _ _) (fun i => h2 i y z w) x

end CurvProps

/-! ## Section 4: Kulkarni's Rigidity Theorem (1979) -/

section Kulkarni

variable {k : Type} (F : OrderedField k)

/-- Null-Plane Vanishing Lemma: If `T` has non-negative sectional curvature on all nondegenerate
2-planes, then `T.R x y x y = 0` for every non-null `x` and null `y` orthogonal to `x` admitting
a dual `w` orthogonal to `x` with `g(y, w) = 1`. -/
private lemma null_plane_vanish {p q : Nat} (T : AlgCurvTensor F (p + q))
    (hK : ∀ u v, gramDet F p q u v ≠ F.zero → F.le F.zero (secCurv F T u v))
    (x y w : Fin (p + q) → k)
    (hxx : semiInner F p q x x ≠ F.zero)
    (hxy : semiInner F p q x y = F.zero)
    (hxw : semiInner F p q x w = F.zero)
    (hyy : semiInner F p q y y = F.zero)
    (hyw : semiInner F p q y w = F.one) :
    T.R x y x y = F.zero := by
  let r : k := F.inv (F.add F.one (absVal F (semiInner F p q w w)))
  have hdenom_pos : F.lt F.zero (F.add F.one (absVal F (semiInner F p q w w))) := by
    have h1 := F.add_le_add_left _ _ F.one (absVal_nonneg F (semiInner F p q w w))
    rw [add_zero] at h1
    exact lt_of_lt_of_le F F.zero_lt_one h1
  have hr_pos : F.lt F.zero r := inv_pos_of_pos F hdenom_pos
  have hr_ww_lt1 : F.lt (F.mul r (absVal F (semiInner F p q w w))) F.one := by
    have h1 : F.lt (absVal F (semiInner F p q w w)) (F.add F.one (absVal F (semiInner F p q w w))) := by
      have := add_lt_add_right F (absVal F (semiInner F p q w w)) F.zero_lt_one
      rwa [F.zero_add] at this
    have h2 := mul_lt_mul_of_pos_left F hr_pos h1
    rwa [inv_mul_cancel F (ne_of_gt F hdenom_pos)] at h2
  -- Compute gramDet F p q x (y + (r*t) w) = g(x,x) * (r*t) * (2 + (r*t)*g(w,w))
  have hQ : ∀ t : k,
      gramDet F p q x (vecAdd F y (vecSmul F (F.mul r t) w)) =
        F.mul (semiInner F p q x x)
          (F.mul (F.mul r t) (F.add (two F) (F.mul (F.mul r t) (semiInner F p q w w)))) := by
    intro t
    unfold gramDet
    rw [semiInner_add_right F p q x y, semiInner_smul_right F p q _ x w, hxy, hxw, mul_zero, F.zero_add, zero_mul, neg_zero, add_zero]
    rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
        semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
        hyy, hyw, semiInner_comm F p q w y, hyw, F.zero_add, mul_one]
    congr 1
    rw [F.left_distrib, two, F.left_distrib, mul_one, F.add_assoc]
  -- Show 2 + (r*t)*g(w,w) > 0 for -1 < t < 1
  have h2_pos : ∀ t : k, F.lt (F.neg F.one) t → F.lt t F.one →
      F.lt F.zero (F.add (two F) (F.mul (F.mul r t) (semiInner F p q w w))) := by
    intro t htl htu
    have habs_t : F.le (absVal F t) F.one := by
      unfold absVal; split
      · exact le_of_lt F htu
      · have := neg_lt_neg F htl; rw [neg_neg] at this; exact le_of_lt F this
    have hprod_ge : F.le (F.neg (F.mul r (absVal F (semiInner F p q w w))))
        (F.mul (F.mul r t) (semiInner F p q w w)) := by
      have h1 : F.le (F.neg (F.mul (absVal F t) (absVal F (semiInner F p q w w))))
          (F.mul t (semiInner F p q w w)) := by
        rcases F.le_total F.zero t with ht0 | ht0
        · have hge := mul_le_mul_of_nonneg_left F ht0 (neg_absVal_le F (semiInner F p q w w))
          rw [mul_neg] at hge
          have heq : absVal F t = t := by unfold absVal; rw [if_pos ht0]
          rwa [heq]
        · have hnt0 := neg_nonneg_of_nonpos F ht0
          have hge := mul_le_mul_of_nonneg_left F hnt0 (le_absVal F (semiInner F p q w w))
          have hge' := neg_le_neg F hge
          rw [neg_mul F t (semiInner F p q w w), neg_neg] at hge'
          have heq : absVal F t = F.neg t := by
            unfold absVal
            by_cases h0 : F.le F.zero t
            · rw [if_pos h0]
              have htzero : t = F.zero := F.le_antisymm _ _ ht0 h0
              rw [htzero, neg_zero]
            · rw [if_neg h0]
          rw [heq]; exact hge'
      have h2 : F.le (F.neg (absVal F (semiInner F p q w w)))
          (F.neg (F.mul (absVal F t) (absVal F (semiInner F p q w w)))) := by
        apply neg_le_neg F
        have := mul_le_mul_of_nonneg_right F (absVal_nonneg F (semiInner F p q w w)) habs_t
        rwa [F.one_mul] at this
      have h3 := mul_le_mul_of_nonneg_left F (le_of_lt F hr_pos) (F.le_trans _ _ _ h2 h1)
      rwa [mul_neg, ← F.mul_assoc] at h3
    have hgt1 : F.lt F.one (F.add (two F) (F.neg (F.mul r (absVal F (semiInner F p q w w))))) := by
      have h := add_lt_add_left F (two F) (neg_lt_neg F hr_ww_lt1)
      have htwo1 : F.add (two F) (F.neg F.one) = F.one := by
        rw [two, F.add_assoc, add_right_neg, add_zero]
      rwa [htwo1] at h
    exact lt_trans F F.zero_lt_one (lt_of_lt_of_le F hgt1 (F.add_le_add_left _ _ (two F) hprod_ge))
  -- Expand R(x, y + (r*t) w, x, y + (r*t) w) = A + B*t + D*t^2
  let A := T.R x y x y
  let B := F.mul (two F) (F.mul r (T.R x y x w))
  let D := F.mul (F.mul r r) (T.R x w x w)
  have hR_exp : ∀ t : k,
      T.R x (vecAdd F y (vecSmul F (F.mul r t) w)) x (vecAdd F y (vecSmul F (F.mul r t) w)) =
        F.add (F.add A (F.mul B t)) (F.mul D (F.mul t t)) := by
    intro t
    rw [R_add_2, R_add_4, R_add_4, R_smul_2, R_smul_4, R_smul_4, R_smul_2]
    have hsym : T.R x w x y = T.R x y x w := T.pair_symm x w x y
    rw [hsym]
    have hmid : F.add (F.mul (F.mul r t) (T.R x y x w)) (F.mul (F.mul r t) (T.R x y x w)) = F.mul B t := by
      change _ = F.mul (F.mul (two F) (F.mul r (T.R x y x w))) t
      rw [two, right_distrib, F.one_mul, right_distrib, F.mul_assoc r (T.R x y x w) t,
          F.mul_comm (T.R x y x w) t, ← F.mul_assoc r t (T.R x y x w)]
    have hlast : F.mul (F.mul r t) (F.mul (F.mul r t) (T.R x w x w)) = F.mul D (F.mul t t) := by
      change _ = F.mul (F.mul (F.mul r r) (T.R x w x w)) (F.mul t t)
      rw [← F.mul_assoc (F.mul r t) (F.mul r t), F.mul_comm (F.mul (F.mul r r) (T.R x w x w)) (F.mul t t),
          ← F.mul_assoc (F.mul t t) (F.mul r r)]
      congr 1
      rw [F.mul_assoc r t, ← F.mul_assoc t r t, F.mul_comm t r, F.mul_assoc r t t,
          ← F.mul_assoc, F.mul_comm (F.mul r r)]
    rw [F.add_assoc (T.R x y x y), ← F.add_assoc (F.mul (F.mul r t) (T.R x y x w)), hmid, hlast, ← F.add_assoc]
  -- Helper: from K(u,v) >= 0, Q > 0 => R >= 0 and Q < 0 => R <= 0
  have hR_nonneg : ∀ u v, F.lt F.zero (gramDet F p q u v) → F.le F.zero (T.R u v u v) := by
    intro u v hq
    have h1 := hK u v (ne_of_gt F hq)
    have h2 := mul_le_mul_of_nonneg_right F (le_of_lt F hq) h1
    unfold secCurv at h2
    rw [zero_mul, F.mul_assoc, inv_mul_cancel F (ne_of_gt F hq), mul_one] at h2
    exact h2
  have hR_nonpos : ∀ u v, F.lt (gramDet F p q u v) F.zero → F.le (T.R u v u v) F.zero := by
    intro u v hq
    have h1 := hK u v (ne_of_lt F hq)
    have hnq : F.lt F.zero (F.neg (gramDet F p q u v)) := neg_pos_of_neg F hq
    have h2 := mul_le_mul_of_nonneg_right F (le_of_lt F hnq) h1
    unfold secCurv at h2
    rw [zero_mul, mul_neg, F.mul_assoc, inv_mul_cancel F (ne_of_lt F hq), mul_one] at h2
    have h3 := neg_le_neg F h2
    rwa [neg_neg, neg_zero] at h3
  -- Split on sign of g(x, x) ≠ 0
  rcases lt_trichotomy F F.zero (semiInner F p q x x) with hxx_pos | hxx_z | hxx_neg
  · apply quad_zero_of_sign_change F A B D
    · intro t ht0 ht1
      rw [← hR_exp t]
      apply hR_nonneg
      rw [hQ t]
      exact F.mul_pos _ _ hxx_pos (F.mul_pos _ _ (F.mul_pos _ _ hr_pos ht0)
        (h2_pos t (lt_trans F (neg_neg_of_pos F F.zero_lt_one) ht0) ht1))
    · intro t htm1 ht0
      rw [← hR_exp t]
      apply hR_nonpos
      rw [hQ t]
      have hrt_neg : F.lt (F.mul r t) F.zero := by
        have := F.mul_pos _ _ hr_pos (neg_pos_of_neg F ht0)
        rw [mul_neg] at this
        have h := neg_lt_neg F this; rwa [neg_neg, neg_zero] at h
      have hfac := h2_pos t htm1 (lt_trans F ht0 F.zero_lt_one)
      have hprod_neg : F.lt (F.mul (F.mul r t) (F.add (two F) (F.mul (F.mul r t) (semiInner F p q w w)))) F.zero := by
        have := F.mul_pos _ _ (neg_pos_of_neg F hrt_neg) hfac
        rw [neg_mul] at this
        have h := neg_lt_neg F this; rwa [neg_neg, neg_zero] at h
      have := F.mul_pos _ _ hxx_pos (neg_pos_of_neg F hprod_neg)
      rw [mul_neg] at this
      have h := neg_lt_neg F this; rwa [neg_neg, neg_zero] at h
  · exact False.elim (hxx hxx_z.symm)
  · have hnegA : F.neg A = F.zero := by
      apply quad_zero_of_sign_change F (F.neg A) (F.neg B) (F.neg D)
      · intro t ht0 ht1
        have hrew : F.add (F.add (F.neg A) (F.mul (F.neg B) t)) (F.mul (F.neg D) (F.mul t t)) =
            F.neg (F.add (F.add A (F.mul B t)) (F.mul D (F.mul t t))) := by
          rw [neg_mul, neg_mul, neg_add, neg_add]
        rw [hrew, ← hR_exp t]
        apply neg_nonneg_of_nonpos F
        apply hR_nonpos
        rw [hQ t]
        have hpos_r := F.mul_pos _ _ (F.mul_pos _ _ hr_pos ht0)
          (h2_pos t (lt_trans F (neg_neg_of_pos F F.zero_lt_one) ht0) ht1)
        have := F.mul_pos _ _ (neg_pos_of_neg F hxx_neg) hpos_r
        rw [neg_mul] at this
        have h := neg_lt_neg F this; rwa [neg_neg, neg_zero] at h
      · intro t htm1 ht0
        have hrew : F.add (F.add (F.neg A) (F.mul (F.neg B) t)) (F.mul (F.neg D) (F.mul t t)) =
            F.neg (F.add (F.add A (F.mul B t)) (F.mul D (F.mul t t))) := by
          rw [neg_mul, neg_mul, neg_add, neg_add]
        rw [hrew, ← hR_exp t]
        apply neg_nonpos_of_nonneg F
        apply hR_nonneg
        rw [hQ t]
        have hrt_neg : F.lt (F.mul r t) F.zero := by
          have := F.mul_pos _ _ hr_pos (neg_pos_of_neg F ht0)
          rw [mul_neg] at this
          have h := neg_lt_neg F this; rwa [neg_neg, neg_zero] at h
        have hfac := h2_pos t htm1 (lt_trans F ht0 F.zero_lt_one)
        have hprod_neg : F.lt (F.mul (F.mul r t) (F.add (two F) (F.mul (F.mul r t) (semiInner F p q w w)))) F.zero := by
          have := F.mul_pos _ _ (neg_pos_of_neg F hrt_neg) hfac
          rw [neg_mul] at this
          have h := neg_lt_neg F this; rwa [neg_neg, neg_zero] at h
        rw [← neg_mul_neg]
        exact F.mul_pos _ _ (neg_pos_of_neg F hxx_neg) (neg_pos_of_neg F hprod_neg)
    exact neg_inj F (by rw [hnegA, neg_zero])

/-- Opposite-Sign Orthogonal Pair Lemma: if `S` vanishes on all null planes (via `null_plane_vanish`),
then for any mutually orthogonal `x, y, z` with `g(x,x) ≠ 0`, `g(y,y) = λ ≠ 0`, `g(z,z) = -λ`,
we have `S.R x y x z = 0` and `S.R x y x y + S.R x z x z = 0`. -/
private lemma opp_sign_pair {p q : Nat} (S : AlgCurvTensor F (p + q))
    (hNull : ∀ x y w, semiInner F p q x x ≠ F.zero →
      semiInner F p q x y = F.zero → semiInner F p q x w = F.zero →
      semiInner F p q y y = F.zero → semiInner F p q y w = F.one →
      S.R x y x y = F.zero)
    (x y z : Fin (p + q) → k) (lam : k) (hlam : lam ≠ F.zero)
    (hxx : semiInner F p q x x ≠ F.zero)
    (hxy : semiInner F p q x y = F.zero)
    (hxz : semiInner F p q x z = F.zero)
    (hyz : semiInner F p q y z = F.zero)
    (hyy : semiInner F p q y y = lam)
    (hzz : semiInner F p q z z = F.neg lam) :
    S.R x y x z = F.zero ∧ F.add (S.R x y x y) (S.R x z x z) = F.zero := by
  have h2lam : F.mul (two F) lam ≠ F.zero := mul_ne_zero F (two_ne_zero F) hlam
  let c := F.inv (F.mul (two F) lam)
  let nz := vecSmul F (F.neg F.one) z
  have h1 : S.R x (vecAdd F y z) x (vecAdd F y z) = F.zero := by
    apply hNull x (vecAdd F y z) (vecSmul F c (vecAdd F y nz)) hxx
    · rw [semiInner_add_right, hxy, hxz, F.zero_add]
    · rw [semiInner_smul_right, semiInner_add_right, semiInner_smul_right, hxy, hxz, mul_zero, F.zero_add, mul_zero]
    · rw [semiInner_add_left, semiInner_add_right, semiInner_add_right, hyy, hyz,
          semiInner_comm F p q z y, hyz, hzz, add_zero, F.zero_add, add_right_neg]
    · rw [semiInner_smul_right, semiInner_add_left, semiInner_add_right, semiInner_add_right,
          semiInner_smul_right, semiInner_smul_right, hyy, hyz, semiInner_comm F p q z y, hyz, hzz,
          mul_zero, add_zero, F.zero_add, neg_mul, F.one_mul, neg_neg]
      have hadd : F.add lam lam = F.mul (two F) lam := by rw [two, right_distrib, F.one_mul]
      rw [hadd, inv_mul_cancel F h2lam]
  have h2 : S.R x (vecAdd F y nz) x (vecAdd F y nz) = F.zero := by
    apply hNull x (vecAdd F y nz) (vecSmul F c (vecAdd F y z)) hxx
    · rw [semiInner_add_right, semiInner_smul_right, hxy, hxz, mul_zero, F.zero_add]
    · rw [semiInner_smul_right, semiInner_add_right, hxy, hxz, F.zero_add, mul_zero]
    · rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
          semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
          hyy, hyz, semiInner_comm F p q z y, hyz, hzz]
      simp only [mul_zero, add_zero, F.zero_add, neg_mul, F.one_mul, neg_neg, add_right_neg]
    · rw [semiInner_smul_right, semiInner_add_left, semiInner_add_right, semiInner_add_right,
          semiInner_smul_left, semiInner_smul_left, hyy, hyz, semiInner_comm F p q z y, hyz, hzz,
          add_zero, mul_zero, F.zero_add, neg_mul, F.one_mul, neg_neg]
      have hadd : F.add lam lam = F.mul (two F) lam := by rw [two, right_distrib, F.one_mul]
      rw [hadd, inv_mul_cancel F h2lam]
  have he1 : F.add (F.add (S.R x y x y) (S.R x z x z)) (F.mul (two F) (S.R x y x z)) = F.zero := by
    rw [R_add_2, R_add_4, R_add_4] at h1
    rw [S.pair_symm x z x y] at h1
    have : F.add (F.add (S.R x y x y) (S.R x y x z)) (F.add (S.R x y x z) (S.R x z x z)) =
        F.add (F.add (S.R x y x y) (S.R x z x z)) (F.mul (two F) (S.R x y x z)) := by
      rw [two, right_distrib, F.one_mul, add_add_add_comm, F.add_comm (S.R x y x z) (S.R x z x z),
          add_add_add_comm]
    rw [← this]; exact h1
  have he2 : F.add (F.add (S.R x y x y) (S.R x z x z)) (F.neg (F.mul (two F) (S.R x y x z))) = F.zero := by
    rw [R_add_2, R_add_4, R_add_4, R_smul_2, R_smul_4, R_smul_4, R_smul_2] at h2
    rw [S.pair_symm x z x y, neg_mul, neg_mul, neg_mul, F.one_mul, F.one_mul, F.one_mul, neg_neg] at h2
    have : F.add (F.add (S.R x y x y) (F.neg (S.R x y x z)))
                 (F.add (F.neg (S.R x y x z)) (S.R x z x z)) =
        F.add (F.add (S.R x y x y) (S.R x z x z)) (F.neg (F.mul (two F) (S.R x y x z))) := by
      rw [two, right_distrib, F.one_mul, neg_add, add_add_add_comm,
          F.add_comm (F.neg (S.R x y x z)) (S.R x z x z), add_add_add_comm,
          F.add_comm (S.R x y x y) (S.R x z x z), F.add_comm (S.R x z x z) (S.R x y x y)]
    rw [← this]; exact h2
  have hsum : F.add (F.add (F.add (S.R x y x y) (S.R x z x z)) (F.mul (two F) (S.R x y x z)))
                    (F.add (F.add (S.R x y x y) (S.R x z x z)) (F.neg (F.mul (two F) (S.R x y x z)))) = F.zero := by
    rw [he1, he2, F.zero_add]
  have hsum' : F.mul (two F) (F.add (S.R x y x y) (S.R x z x z)) = F.zero := by
    rw [two, right_distrib, F.one_mul]
    rw [add_add_add_comm, add_right_neg, add_zero] at hsum
    exact hsum
  have hAD : F.add (S.R x y x y) (S.R x z x z) = F.zero :=
    eq_zero_of_mul_eq_zero_left F (two_ne_zero F) hsum'
  rw [hAD, F.zero_add] at he1
  have hB : S.R x y x z = F.zero := eq_zero_of_mul_eq_zero_left F (two_ne_zero F) he1
  exact ⟨hB, hAD⟩

/-- Main Kulkarni rigidity theorem for a lower bound `C` on all nondegenerate 2-planes. -/
private theorem kulkarni_lower_bound {p q : Nat} (hp : p ≥ 1) (hq : q ≥ 1) (hn : p + q ≥ 3)
    (T : AlgCurvTensor F (p + q)) (C : k)
    (hK : ∀ x y, gramDet F p q x y ≠ F.zero → F.le C (secCurv F T x y)) :
    ∃ c : k, F.le C c ∧ HasConstSecCurv F p q T c := by
  let i0 : Fin (p + q) := ⟨0, by omega⟩
  let ip : Fin (p + q) := ⟨p, by omega⟩
  have hi0_lt : i0.val < p := by dsimp [i0]; omega
  have hip_ge : ¬ ip.val < p := by dsimp [ip]; omega
  have hi0_ne_ip : i0 ≠ ip := by intro h; have := congrArg Fin.val h; dsimp [i0, ip] at this; omega
  have hQ0p : gramDet F p q (stdBasis F i0) (stdBasis F ip) = F.neg F.one := by
    unfold gramDet
    rw [semiInner_basis, semiInner_basis, semiInner_basis, if_pos rfl, if_pos rfl, if_neg hi0_ne_ip]
    simp only [sigSign, hi0_lt, hip_ge, ite_true, ite_false]
    rw [F.one_mul, zero_mul, neg_zero, add_zero]
  have hQ0p_ne : gramDet F p q (stdBasis F i0) (stdBasis F ip) ≠ F.zero := by
    rw [hQ0p]
    intro h; apply F.zero_ne_one.symm
    have := congrArg F.neg h; rwa [neg_neg, neg_zero] at this
  let c : k := secCurv F T (stdBasis F i0) (stdBasis F ip)
  refine ⟨c, hK (stdBasis F i0) (stdBasis F ip) hQ0p_ne, ?_⟩
  -- Shift T by C to apply null_plane_vanish
  let TC : AlgCurvTensor F (p + q) := curvSub F T (mkConstCurv F p q C)
  have hK_TC : ∀ u v, gramDet F p q u v ≠ F.zero → F.le F.zero (secCurv F TC u v) := by
    intro u v hQ
    have hle := hK u v hQ
    have hsec : secCurv F TC u v = sub F (secCurv F T u v) C := by
      unfold secCurv TC curvSub mkConstCurv constCurvTensor sub
      rw [right_distrib, neg_mul, F.mul_assoc C _ (F.inv _)]
      have hG : F.add (F.mul (semiInner F p q u u) (semiInner F p q v v))
                      (F.neg (F.mul (semiInner F p q u v) (semiInner F p q v u))) =
          gramDet F p q u v := by
        unfold gramDet; rw [semiInner_comm F p q v u]
      rw [hG, F.mul_inv_cancel _ hQ, mul_one]
    rw [hsec]
    exact sub_nonneg_of_le F hle
  -- Define S = T - c * R_1
  let S : AlgCurvTensor F (p + q) := curvSub F T (mkConstCurv F p q c)
  -- Null planes vanish for S (because on null planes, R_1(x,y,x,y) = Q(x,y) = 0, so S = TC!)
  have hNull : ∀ x y w, semiInner F p q x x ≠ F.zero →
      semiInner F p q x y = F.zero → semiInner F p q x w = F.zero →
      semiInner F p q y y = F.zero → semiInner F p q y w = F.one →
      S.R x y x y = F.zero := by
    intro x y w hxx hxy hxw hyy hyw
    have hTC0 := null_plane_vanish F TC hK_TC x y w hxx hxy hxw hyy hyw
    have hR1 : ∀ a : k, constCurvTensor F p q a x y x y = F.zero := by
      intro a; unfold constCurvTensor
      rw [hyy, hxy, mul_zero, zero_mul, neg_zero, F.zero_add, mul_zero]
    change sub F (T.R x y x y) (constCurvTensor F p q c x y x y) = F.zero
    change sub F (T.R x y x y) (constCurvTensor F p q C x y x y) = F.zero at hTC0
    rw [hR1 C, sub, neg_zero, add_zero] at hTC0
    rw [hR1 c, sub, neg_zero, add_zero]
    exact hTC0
  -- Convenience: basis-triple opp_sign_pair
  have hBasisOpp : ∀ a b d : Fin (p + q), a ≠ b → a ≠ d → b ≠ d →
      sigSign F p q d = F.neg (sigSign F p q b) →
      S.R (stdBasis F a) (stdBasis F b) (stdBasis F a) (stdBasis F d) = F.zero ∧
      F.add (S.R (stdBasis F a) (stdBasis F b) (stdBasis F a) (stdBasis F b))
            (S.R (stdBasis F a) (stdBasis F d) (stdBasis F a) (stdBasis F d)) = F.zero := by
    intro a b d hab had hbd hsign
    apply opp_sign_pair F S hNull (stdBasis F a) (stdBasis F b) (stdBasis F d) (sigSign F p q b)
      (sigSign_ne_zero F p q b)
    · rw [semiInner_basis, if_pos rfl]; exact sigSign_ne_zero F p q a
    · rw [semiInner_basis, if_neg hab]
    · rw [semiInner_basis, if_neg had]
    · rw [semiInner_basis, if_neg hbd]
    · rw [semiInner_basis, if_pos rfl]
    · rw [semiInner_basis, if_pos rfl]; exact hsign
  -- Step 1: S(e_i, e_j, e_i, e_j) = 0 for all i, j
  have hS0p : S.R (stdBasis F i0) (stdBasis F ip) (stdBasis F i0) (stdBasis F ip) = F.zero := by
    change sub F (T.R (stdBasis F i0) (stdBasis F ip) (stdBasis F i0) (stdBasis F ip))
                 (constCurvTensor F p q c (stdBasis F i0) (stdBasis F ip) (stdBasis F i0) (stdBasis F ip)) = F.zero
    have hR1 : constCurvTensor F p q c (stdBasis F i0) (stdBasis F ip) (stdBasis F i0) (stdBasis F ip) =
        F.mul c (gramDet F p q (stdBasis F i0) (stdBasis F ip)) := by
      unfold constCurvTensor gramDet; rw [semiInner_comm F p q (stdBasis F ip) (stdBasis F i0)]
    rw [hR1]
    dsimp only [c, secCurv]
    rw [F.mul_assoc, inv_mul_cancel F hQ0p_ne, mul_one]
    exact sub_self F _
  have hS_sym : ∀ i j, S.R (stdBasis F i) (stdBasis F j) (stdBasis F i) (stdBasis F j) =
      S.R (stdBasis F j) (stdBasis F i) (stdBasis F j) (stdBasis F i) := by
    intro i j
    rw [S.skew_left, R_skew_right, neg_neg]
  have hS_opp_zero : ∀ a b d : Fin (p + q), a ≠ b → a ≠ d → b ≠ d →
      sigSign F p q d = F.neg (sigSign F p q b) →
      S.R (stdBasis F a) (stdBasis F b) (stdBasis F a) (stdBasis F b) = F.zero →
      S.R (stdBasis F a) (stdBasis F d) (stdBasis F a) (stdBasis F d) = F.zero := by
    intro a b d hab had hbd hsign h0
    have h := (hBasisOpp a b d hab had hbd hsign).2
    rwa [h0, F.zero_add] at h
  have hS_0j : ∀ j : Fin (p + q), j.val ≥ p →
      S.R (stdBasis F i0) (stdBasis F j) (stdBasis F i0) (stdBasis F j) = F.zero := by
    intro j hj
    by_cases hjp : j = ip
    · subst hjp; exact hS0p
    · have hj_not_lt : ¬ j.val < p := by omega
      have h0_ne_j : i0 ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
      have hsign_pj : sigSign F p q j = F.neg (sigSign F p q i0) := by
        simp [sigSign, hi0_lt, hj_not_lt]
      have hSpj : S.R (stdBasis F ip) (stdBasis F j) (stdBasis F ip) (stdBasis F j) = F.zero := by
        apply hS_opp_zero ip i0 j hi0_ne_ip.symm (Ne.symm hjp) h0_ne_j hsign_pj
        rw [hS_sym]; exact hS0p
      have hsign_0p : sigSign F p q ip = F.neg (sigSign F p q i0) := by
        simp [sigSign, hi0_lt, hip_ge]
      have hSj0 : S.R (stdBasis F j) (stdBasis F i0) (stdBasis F j) (stdBasis F i0) = F.zero := by
        have h := (hBasisOpp j i0 ip h0_ne_j.symm hjp hi0_ne_ip hsign_0p).2
        rw [hS_sym j ip, hSpj, add_zero] at h
        exact h
      rw [hS_sym]; exact hSj0
  have hS_ip : ∀ i : Fin (p + q), i.val < p →
      S.R (stdBasis F i) (stdBasis F ip) (stdBasis F i) (stdBasis F ip) = F.zero := by
    intro i hi
    by_cases hi0 : i = i0
    · subst hi0; exact hS0p
    · have hi_ne_p : i ≠ ip := by intro h; have := congrArg Fin.val h; dsimp [ip] at this; omega
      have hsign_ip : sigSign F p q ip = F.neg (sigSign F p q i) := by
        simp [sigSign, hi, hip_ge]
      have hS0i : S.R (stdBasis F i0) (stdBasis F i) (stdBasis F i0) (stdBasis F i) = F.zero := by
        have h := (hBasisOpp i0 i ip (Ne.symm hi0) hi0_ne_ip hi_ne_p hsign_ip).2
        rw [hS0p, add_zero] at h
        exact h
      have hsign_0p : sigSign F p q ip = F.neg (sigSign F p q i0) := by
        simp [sigSign, hi0_lt, hip_ge]
      apply hS_opp_zero i i0 ip hi0 hi_ne_p hi0_ne_ip hsign_0p
      rw [hS_sym]; exact hS0i
  have hS_2 : ∀ i j : Fin (p + q),
      S.R (stdBasis F i) (stdBasis F j) (stdBasis F i) (stdBasis F j) = F.zero := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact R_self_left F S _ _ _
    · by_cases hi : i.val < p
      · by_cases hj : j.val < p
        · -- both spacelike
          have hi_ne_p : i ≠ ip := by intro h; have := congrArg Fin.val h; dsimp [ip] at this; omega
          have hj_ne_p : j ≠ ip := by intro h; have := congrArg Fin.val h; dsimp [ip] at this; omega
          have hsign : sigSign F p q ip = F.neg (sigSign F p q j) := by
            simp [sigSign, hj, hip_ge]
          have h := (hBasisOpp i j ip hij hi_ne_p hj_ne_p hsign).2
          rw [hS_ip i hi, add_zero] at h
          exact h
        · -- i spacelike, j timelike
          by_cases hi0 : i = i0
          · subst hi0; exact hS_0j j (by omega)
          · have h0_ne_j : i0 ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
            have hsign : sigSign F p q j = F.neg (sigSign F p q i0) := by
              simp [sigSign, hi0_lt, hj]
            have hS0i : S.R (stdBasis F i0) (stdBasis F i) (stdBasis F i0) (stdBasis F i) = F.zero := by
              have hi_ne_p : i ≠ ip := by intro h; have := congrArg Fin.val h; dsimp [ip] at this; omega
              have hsign' : sigSign F p q ip = F.neg (sigSign F p q i) := by
                simp [sigSign, hi, hip_ge]
              have h := (hBasisOpp i0 i ip (Ne.symm hi0) hi0_ne_ip hi_ne_p hsign').2
              rw [hS0p, add_zero] at h
              exact h
            apply hS_opp_zero i i0 j hi0 hij h0_ne_j hsign
            rw [hS_sym]; exact hS0i
      · by_cases hj : j.val < p
        · -- i timelike, j spacelike
          rw [hS_sym]
          by_cases hj0 : j = i0
          · subst hj0; exact hS_0j i (by omega)
          · have h0_ne_i : i0 ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
            have hsign : sigSign F p q i = F.neg (sigSign F p q i0) := by
              simp [sigSign, hi0_lt, hi]
            have hS0j : S.R (stdBasis F i0) (stdBasis F j) (stdBasis F i0) (stdBasis F j) = F.zero := by
              have hj_ne_p : j ≠ ip := by intro h; have := congrArg Fin.val h; dsimp [ip] at this; omega
              have hsign' : sigSign F p q ip = F.neg (sigSign F p q j) := by
                simp [sigSign, hj, hip_ge]
              have h := (hBasisOpp i0 j ip (Ne.symm hj0) hi0_ne_ip hj_ne_p hsign').2
              rw [hS0p, add_zero] at h
              exact h
            apply hS_opp_zero j i0 i hj0 (Ne.symm hij) h0_ne_i hsign
            rw [hS_sym]; exact hS0j
        · -- both timelike
          have h0_ne_i : i0 ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
          have h0_ne_j : i0 ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
          have hsign : sigSign F p q j = F.neg (sigSign F p q i0) := by
            simp [sigSign, hi0_lt, hj]
          apply hS_opp_zero i i0 j h0_ne_i.symm hij h0_ne_j hsign
          rw [hS_sym]; exact hS_0j i (by omega)
  -- Step 2: S(e_i, e_j, e_i, e_r) = 0 for all i, j, r
  have h25_ne : F.mul (five F) (five F) ≠ F.zero := mul_ne_zero F (five_ne_zero F) (five_ne_zero F)
  have h24_ne : F.mul (two F) (F.mul (three F) (four F)) ≠ F.zero :=
    mul_ne_zero F (two_ne_zero F) (mul_ne_zero F (three_ne_zero F) (four_ne_zero F))
  have hpyth : F.add (F.mul (three F) (three F)) (F.mul (four F) (four F)) = F.mul (five F) (five F) := by
    simp only [five, four, three, two, F.left_distrib, mul_one, F.add_assoc]
  have hS_3 : ∀ i j r : Fin (p + q),
      S.R (stdBasis F i) (stdBasis F j) (stdBasis F i) (stdBasis F r) = F.zero := by
    intro i j r
    by_cases hij : i = j
    · subst hij; exact R_self_left F S _ _ _
    · by_cases hir : i = r
      · subst hir; exact R_self_right F S _ _ _
      · by_cases hjr : j = r
        · subst hjr; exact hS_2 i j
        · rcases sigSign_eq_or_neg F p q r j with hsame | hopp
          · -- sigSign r = sigSign j
            rcases sigSign_eq_or_neg F p q i j with hisame | hiopp
            · -- all three have same sign: pick m with opposite sign (i0 or ip)
              have hex_m : ∃ m : Fin (p + q), m ≠ i ∧ m ≠ j ∧ m ≠ r ∧
                  sigSign F p q m = F.neg (sigSign F p q j) := by
                by_cases hj : j.val < p
                · refine ⟨ip, ?_, ?_, ?_, ?_⟩
                  · intro h; subst h
                    have : sigSign F p q ip = F.one := by rw [hisame]; simp [sigSign, hj]
                    simp [sigSign, hip_ge] at this
                    have := congrArg (F.add F.one) this
                    rw [add_right_neg] at this
                    exact two_ne_zero F this.symm
                  · intro h; subst h; exact hip_ge hj
                  · intro h; subst h
                    have : sigSign F p q ip = F.one := by rw [hsame]; simp [sigSign, hj]
                    simp [sigSign, hip_ge] at this
                    have := congrArg (F.add F.one) this
                    rw [add_right_neg] at this
                    exact two_ne_zero F this.symm
                  · simp [sigSign, hj, hip_ge]
                · refine ⟨i0, ?_, ?_, ?_, ?_⟩
                  · intro h; subst h
                    have : sigSign F p q i0 = F.neg F.one := by rw [hisame]; simp [sigSign, hj]
                    simp [sigSign, hi0_lt] at this
                    have := congrArg (F.add F.one) this
                    rw [add_right_neg] at this
                    exact two_ne_zero F this
                  · intro h; subst h; exact hj hi0_lt
                  · intro h; subst h
                    have : sigSign F p q i0 = F.neg F.one := by rw [hsame]; simp [sigSign, hj]
                    simp [sigSign, hi0_lt] at this
                    have := congrArg (F.add F.one) this
                    rw [add_right_neg] at this
                    exact two_ne_zero F this
                  · simp [sigSign, hj, hi0_lt, neg_neg]
              rcases hex_m with ⟨m, hmi, hmj, hmr, hmsign⟩
              let y := vecAdd F (vecSmul F (three F) (stdBasis F j)) (vecSmul F (four F) (stdBasis F r))
              let z := vecSmul F (five F) (stdBasis F m)
              have hpair := opp_sign_pair F S hNull (stdBasis F i) y z
                (F.mul (F.mul (five F) (five F)) (sigSign F p q j))
                (mul_ne_zero F h25_ne (sigSign_ne_zero F p q j))
                (by rw [semiInner_basis, if_pos rfl]; exact sigSign_ne_zero F p q i)
                (by dsimp only [y]; rw [semiInner_add_right, semiInner_smul_right, semiInner_smul_right,
                      semiInner_basis, semiInner_basis, if_neg hij, if_neg hir, mul_zero, mul_zero, F.zero_add])
                (by dsimp only [z]; rw [semiInner_smul_right, semiInner_basis, if_neg (Ne.symm hmi), mul_zero])
                (by dsimp only [y, z]; rw [semiInner_smul_right, semiInner_add_left, semiInner_smul_left, semiInner_smul_left,
                      semiInner_basis, semiInner_basis, if_neg (Ne.symm hmj), if_neg (Ne.symm hmr),
                      mul_zero, mul_zero, F.zero_add, mul_zero])
                (by dsimp only [y]; rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
                      semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                      semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                      semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
                      if_pos rfl, if_neg hjr, if_neg (Ne.symm hjr), if_pos rfl,
                      hsame]
                    simp only [mul_zero, add_zero, F.zero_add]
                    rw [← F.mul_assoc, ← F.mul_assoc, ← right_distrib, hpyth])
                (by dsimp only [z]; rw [semiInner_smul_left, semiInner_smul_right, semiInner_basis,
                      if_pos rfl, hmsign, ← F.mul_assoc, mul_neg])
              have hS_iz : S.R (stdBasis F i) z (stdBasis F i) z = F.zero := by
                dsimp only [z]; rw [R_smul_2, R_smul_4, hS_2, mul_zero, mul_zero]
              have hS_iy : S.R (stdBasis F i) y (stdBasis F i) y = F.zero := by
                have h := hpair.2; rwa [hS_iz, add_zero] at h
              dsimp only [y] at hS_iy
              rw [R_add_2, R_add_4, R_add_4,
                  R_smul_2, R_smul_4, R_smul_2, R_smul_4,
                  R_smul_2, R_smul_4, R_smul_2, R_smul_4,
                  hS_2, hS_2, mul_zero, mul_zero, mul_zero, mul_zero,
                  F.zero_add, add_zero, S.pair_symm (stdBasis F i) (stdBasis F r)] at hS_iy
              have h24 : F.mul (F.mul (two F) (F.mul (three F) (four F)))
                  (S.R (stdBasis F i) (stdBasis F j) (stdBasis F i) (stdBasis F r)) = F.zero := by
                have heq : F.add (F.mul (three F) (F.mul (four F) (S.R (stdBasis F i) (stdBasis F j) (stdBasis F i) (stdBasis F r))))
                                 (F.mul (four F) (F.mul (three F) (S.R (stdBasis F i) (stdBasis F j) (stdBasis F i) (stdBasis F r)))) =
                    F.mul (F.mul (two F) (F.mul (three F) (four F)))
                          (S.R (stdBasis F i) (stdBasis F j) (stdBasis F i) (stdBasis F r)) := by
                  rw [← F.mul_assoc (three F) (four F), ← F.mul_assoc (four F) (three F),
                      F.mul_comm (four F) (three F), two, right_distrib, F.one_mul, right_distrib]
                rw [← heq]; exact hS_iy
              exact eq_zero_of_mul_eq_zero_left F h24_ne h24
            · -- sigSign i = - sigSign j = - sigSign r (works even in dim 3!)
              let x := vecAdd F (vecSmul F (three F) (stdBasis F j)) (vecSmul F (four F) (stdBasis F r))
              let y := vecAdd F (vecSmul F (four F) (stdBasis F j)) (vecSmul F (F.neg (three F)) (stdBasis F r))
              let z := vecSmul F (five F) (stdBasis F i)
              have hpair := opp_sign_pair F S hNull x y z
                (F.mul (F.mul (five F) (five F)) (sigSign F p q j))
                (mul_ne_zero F h25_ne (sigSign_ne_zero F p q j))
                (by dsimp only [x]; rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
                      semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                      semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                      semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
                      if_pos rfl, if_neg hjr, if_neg (Ne.symm hjr), if_pos rfl,
                      hsame]
                    simp only [mul_zero, add_zero, F.zero_add]
                    rw [← F.mul_assoc, ← F.mul_assoc, ← right_distrib, hpyth]
                    exact mul_ne_zero F h25_ne (sigSign_ne_zero F p q j))
                (by dsimp only [x, y]; rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
                      semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                      semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                      semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
                      if_pos rfl, if_neg hjr, if_neg (Ne.symm hjr), if_pos rfl,
                      hsame]
                    simp only [mul_zero, add_zero, F.zero_add]
                    rw [← F.mul_assoc (three F), ← F.mul_assoc (four F), mul_neg, neg_mul,
                        F.mul_comm (four F) (three F), add_right_neg])
                (by dsimp only [x, z]; rw [semiInner_smul_right, semiInner_add_left, semiInner_smul_left, semiInner_smul_left,
                      semiInner_basis, semiInner_basis, if_neg (Ne.symm hij), if_neg (Ne.symm hir),
                      mul_zero, mul_zero, F.zero_add, mul_zero])
                (by dsimp only [y, z]; rw [semiInner_smul_right, semiInner_add_left, semiInner_smul_left, semiInner_smul_left,
                      semiInner_basis, semiInner_basis, if_neg (Ne.symm hij), if_neg (Ne.symm hir),
                      mul_zero, mul_zero, F.zero_add, mul_zero])
                (by dsimp only [y]; rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
                      semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                      semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                      semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
                      if_pos rfl, if_neg hjr, if_neg (Ne.symm hjr), if_pos rfl,
                      hsame]
                    simp only [mul_zero, add_zero, F.zero_add]
                    rw [← F.mul_assoc, ← F.mul_assoc, neg_mul_neg, ← right_distrib, F.add_comm, hpyth])
                (by dsimp only [z]; rw [semiInner_smul_left, semiInner_smul_right, semiInner_basis,
                      if_pos rfl, hiopp, ← F.mul_assoc, mul_neg])
              -- S(x, y, x, y) = 0 because x, y lie in span{e_j, e_r} and S(e_j, e_r, e_j, e_r) = 0
              have hS_xy_slot : ∀ u v, S.R x y u v = F.mul (F.neg (F.mul (five F) (five F))) (S.R (stdBasis F j) (stdBasis F r) u v) := by
                intro u v
                dsimp only [x, y]
                rw [S.add_left, R_add_2, R_add_2, S.smul_left, S.smul_left, S.smul_left, S.smul_left,
                    R_smul_2, R_smul_2, R_smul_2, R_smul_2,
                    R_self_left, R_self_left, mul_zero, mul_zero, mul_zero, mul_zero, F.zero_add, add_zero,
                    S.skew_left (stdBasis F r) (stdBasis F j)]
                rw [neg_mul F (three F), mul_neg, mul_neg, mul_neg, ← F.mul_assoc, ← F.mul_assoc, ← neg_add, ← right_distrib, hpyth, neg_mul]
              have hS_xy : S.R x y x y = F.zero := by
                rw [hS_xy_slot, S.pair_symm, hS_xy_slot, hS_2, mul_zero, mul_zero]
              have hS_xz : S.R x z x z = F.zero := by
                have h := hpair.2; rwa [hS_xy, F.zero_add] at h
              dsimp only [x, z] at hS_xz
              rw [R_smul_2, R_smul_4] at hS_xz
              have hS_xi : S.R (vecAdd F (vecSmul F (three F) (stdBasis F j)) (vecSmul F (four F) (stdBasis F r))) (stdBasis F i)
                               (vecAdd F (vecSmul F (three F) (stdBasis F j)) (vecSmul F (four F) (stdBasis F r))) (stdBasis F i) = F.zero :=
                eq_zero_of_mul_eq_zero_left F (five_ne_zero F) (eq_zero_of_mul_eq_zero_left F (five_ne_zero F) hS_xz)
              rw [S.add_left, R_add_3, R_add_3, S.smul_left, S.smul_left, S.smul_left, S.smul_left,
                  R_smul_3, R_smul_3, R_smul_3, R_smul_3,
                  hS_2, hS_2, mul_zero, mul_zero, mul_zero, mul_zero, F.zero_add, add_zero,
                  S.pair_symm (stdBasis F r) (stdBasis F i)] at hS_xi
              have h24 : F.mul (F.mul (two F) (F.mul (three F) (four F)))
                  (S.R (stdBasis F j) (stdBasis F i) (stdBasis F r) (stdBasis F i)) = F.zero := by
                have heq : F.add (F.mul (three F) (F.mul (four F) (S.R (stdBasis F j) (stdBasis F i) (stdBasis F r) (stdBasis F i))))
                                 (F.mul (four F) (F.mul (three F) (S.R (stdBasis F j) (stdBasis F i) (stdBasis F r) (stdBasis F i)))) =
                    F.mul (F.mul (two F) (F.mul (three F) (four F)))
                          (S.R (stdBasis F j) (stdBasis F i) (stdBasis F r) (stdBasis F i)) := by
                  rw [← F.mul_assoc (three F) (four F), ← F.mul_assoc (four F) (three F),
                      F.mul_comm (four F) (three F), two, right_distrib, F.one_mul, right_distrib]
                rw [← heq]; exact hS_xi
              have hji := eq_zero_of_mul_eq_zero_left F h24_ne h24
              rw [S.skew_left, R_skew_right, neg_neg] at hji
              exact hji
          · -- sigSign r = - sigSign j: directly from hBasisOpp!
            exact (hBasisOpp i j r hij hir hjr hopp).1
  -- Step 3: S(e_i, e_j, e_r, e_l) = 0 for all i, j, r, l
  have hS_3_2 : ∀ i j r : Fin (p + q),
      S.R (stdBasis F i) (stdBasis F j) (stdBasis F r) (stdBasis F j) = F.zero := by
    intro i j r
    rw [S.skew_left, R_skew_right, neg_neg]
    exact hS_3 j i r
  -- Helper for 4 distinct indices when sigSign b = - sigSign d:
  -- S(e_a, e_b, e_c, e_d) = S(e_b, e_c, e_a, e_d)
  have hcyc_opp : ∀ a b r d : Fin (p + q),
      a ≠ b → a ≠ r → a ≠ d → b ≠ r → b ≠ d → r ≠ d →
      sigSign F p q d = F.neg (sigSign F p q b) →
      S.R (stdBasis F a) (stdBasis F b) (stdBasis F r) (stdBasis F d) =
        S.R (stdBasis F b) (stdBasis F r) (stdBasis F a) (stdBasis F d) := by
    intro a b r d hab har had hbr hbd hrd hsign
    let y := vecAdd F (stdBasis F b) (stdBasis F d)
    let c_w := F.inv (F.mul (two F) (sigSign F p q b))
    let w := vecSmul F c_w (vecAdd F (stdBasis F b) (vecSmul F (F.neg F.one) (stdBasis F d)))
    have h2sb : F.mul (two F) (sigSign F p q b) ≠ F.zero :=
      mul_ne_zero F (two_ne_zero F) (sigSign_ne_zero F p q b)
    have h4_g : ∀ s : k, s = two F ∨ s = F.neg (two F) →
        semiInner F p q (vecAdd F (stdBasis F a) (vecSmul F s (stdBasis F r)))
                        (vecAdd F (stdBasis F a) (vecSmul F s (stdBasis F r))) ≠ F.zero := by
      intro s hs
      rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
          semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
          semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
          if_pos rfl, if_neg har, if_neg (Ne.symm har), if_pos rfl]
      simp only [mul_zero, add_zero, F.zero_add]
      rw [← F.mul_assoc]
      have hss : F.mul s s = four F := by
        rcases hs with rfl | rfl
        · simp only [four, three, two, F.left_distrib, mul_one, F.add_assoc]
        · rw [neg_mul_neg]
          simp only [four, three, two, F.left_distrib, mul_one, F.add_assoc]
      rw [hss]
      rcases sigSign_eq_or_neg F p q a r with heq | hne
      · rw [heq]
        have : F.add (sigSign F p q r) (F.mul (four F) (sigSign F p q r)) =
            F.mul (five F) (sigSign F p q r) := by
          rw [five, F.add_comm (four F) F.one, right_distrib, F.one_mul]
        rw [this]; exact mul_ne_zero F (five_ne_zero F) (sigSign_ne_zero F p q r)
      · rw [hne]
        have : F.add (F.neg (sigSign F p q r)) (F.mul (four F) (sigSign F p q r)) =
            F.mul (three F) (sigSign F p q r) := by
          rw [four, right_distrib, F.one_mul, F.add_comm (F.mul (three F) _),
              ← F.add_assoc, F.add_left_neg, F.zero_add]
        rw [this]; exact mul_ne_zero F (three_ne_zero F) (sigSign_ne_zero F p q r)
    have hnull_s : ∀ s : k, s = two F ∨ s = F.neg (two F) →
        S.R (vecAdd F (stdBasis F a) (vecSmul F s (stdBasis F r))) y
            (vecAdd F (stdBasis F a) (vecSmul F s (stdBasis F r))) y = F.zero := by
      intro s hs
      apply hNull _ y w (h4_g s hs)
      · dsimp only [y]; rw [semiInner_add_left, semiInner_smul_left, semiInner_add_right, semiInner_add_right,
          semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
          if_neg hab, if_neg had, if_neg (Ne.symm hbr), if_neg hrd]
        simp only [F.zero_add, mul_zero]
      · dsimp only [w]; rw [semiInner_smul_right, semiInner_add_left, semiInner_smul_left,
          semiInner_add_right, semiInner_add_right, semiInner_smul_right, semiInner_smul_right,
          semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
          if_neg hab, if_neg had, if_neg (Ne.symm hbr), if_neg hrd]
        simp only [mul_zero, F.zero_add]
      · dsimp only [y]; rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
          semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
          if_pos rfl, if_neg hbd, if_neg (Ne.symm hbd), if_pos rfl, hsign,
          add_zero, F.zero_add, add_right_neg]
      · dsimp only [y, w]; rw [semiInner_smul_right, semiInner_add_left, semiInner_add_right, semiInner_add_right,
          semiInner_smul_right, semiInner_smul_right,
          semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
          if_pos rfl, if_neg hbd, if_neg (Ne.symm hbd), if_pos rfl, hsign,
          mul_zero, add_zero, F.zero_add, neg_mul, F.one_mul, neg_neg]
        have hadd : F.add (sigSign F p q b) (sigSign F p q b) = F.mul (two F) (sigSign F p q b) := by
          rw [two, right_distrib, F.one_mul]
        rw [hadd, inv_mul_cancel F h2sb]
    have hp2 := hnull_s (two F) (Or.inl rfl)
    have hm2 := hnull_s (F.neg (two F)) (Or.inr rfl)
    have hexp : ∀ s : k,
        S.R (vecAdd F (stdBasis F a) (vecSmul F s (stdBasis F r))) y
            (vecAdd F (stdBasis F a) (vecSmul F s (stdBasis F r))) y =
        F.add (F.add (S.R (stdBasis F a) y (stdBasis F a) y)
                     (F.mul (F.mul s s) (S.R (stdBasis F r) y (stdBasis F r) y)))
              (F.mul (F.mul (two F) s) (S.R (stdBasis F a) y (stdBasis F r) y)) := by
      intro s
      rw [S.add_left, R_add_3, R_add_3, S.smul_left, S.smul_left, R_smul_3, R_smul_3,
          S.pair_symm (stdBasis F r) y (stdBasis F a) y, ← F.mul_assoc s s]
      have hmid : F.add (F.mul s (S.R (stdBasis F a) y (stdBasis F r) y))
                        (F.mul s (S.R (stdBasis F a) y (stdBasis F r) y)) =
          F.mul (F.mul (two F) s) (S.R (stdBasis F a) y (stdBasis F r) y) := by
        rw [two, right_distrib, F.one_mul, right_distrib]
      rw [F.add_assoc (S.R (stdBasis F a) y (stdBasis F a) y), ← F.add_assoc (F.mul s _), hmid,
          F.add_comm (F.mul (F.mul (two F) s) _), ← F.add_assoc]
    rw [hexp (two F)] at hp2
    rw [hexp (F.neg (two F)), neg_mul_neg, mul_neg, neg_mul] at hm2
    -- Subtract hm2 from hp2:
    have hdiff : F.mul (F.mul (two F) (F.mul (two F) (two F))) (S.R (stdBasis F a) y (stdBasis F r) y) = F.zero := by
      have h1 : sub F (F.add (F.add (S.R (stdBasis F a) y (stdBasis F a) y)
          (F.mul (F.mul (two F) (two F)) (S.R (stdBasis F r) y (stdBasis F r) y)))
          (F.mul (F.mul (two F) (two F)) (S.R (stdBasis F a) y (stdBasis F r) y)))
        (F.add (F.add (S.R (stdBasis F a) y (stdBasis F a) y)
          (F.mul (F.mul (two F) (two F)) (S.R (stdBasis F r) y (stdBasis F r) y)))
          (F.neg (F.mul (F.mul (two F) (two F)) (S.R (stdBasis F a) y (stdBasis F r) y)))) = F.zero := by
        rw [hp2, hm2, sub_self]
      simp only [sub] at h1
      rw [neg_add, neg_neg, add_add_add_comm, add_right_neg, F.zero_add] at h1
      rw [two, right_distrib, F.one_mul, right_distrib]
      exact h1
    have h8_ne : F.mul (two F) (F.mul (two F) (two F)) ≠ F.zero :=
      mul_ne_zero F (two_ne_zero F) (mul_ne_zero F (two_ne_zero F) (two_ne_zero F))
    have hSayry := eq_zero_of_mul_eq_zero_left F h8_ne hdiff
    dsimp only [y] at hSayry
    rw [R_add_2, R_add_4, R_add_4, hS_3_2 a b r, hS_3_2 a d r, F.zero_add, add_zero] at hSayry
    -- Now S(a,b,r,d) + S(a,d,r,b) = 0, and S(a,d,r,b) = -S(b,r,a,d)
    have hrew : S.R (stdBasis F a) (stdBasis F d) (stdBasis F r) (stdBasis F b) =
        F.neg (S.R (stdBasis F b) (stdBasis F r) (stdBasis F a) (stdBasis F d)) := by
      rw [S.pair_symm, S.skew_left]
    rw [hrew] at hSayry
    exact eq_of_sub_eq_zero F hSayry
  -- Mixed-sign 4-distinct case: if at least one of {i, j, r, l} has opposite sign to another
  have hS_4_mixed : ∀ i j r l : Fin (p + q),
      i ≠ j → i ≠ r → i ≠ l → j ≠ r → j ≠ l → r ≠ l →
      (sigSign F p q i ≠ sigSign F p q j ∨ sigSign F p q i ≠ sigSign F p q r ∨ sigSign F p q i ≠ sigSign F p q l) →
      S.R (stdBasis F i) (stdBasis F j) (stdBasis F r) (stdBasis F l) = F.zero := by
    -- Helper when at least 2 of {a, b, c} differ in sign from d
    have htwo_diff : ∀ a b r d : Fin (p + q),
        a ≠ b → a ≠ r → a ≠ d → b ≠ r → b ≠ d → r ≠ d →
        ((sigSign F p q d = F.neg (sigSign F p q b) ∧ sigSign F p q d = F.neg (sigSign F p q r)) ∨
         (sigSign F p q d = F.neg (sigSign F p q a) ∧ sigSign F p q d = F.neg (sigSign F p q b)) ∨
         (sigSign F p q d = F.neg (sigSign F p q a) ∧ sigSign F p q d = F.neg (sigSign F p q r))) →
        S.R (stdBasis F a) (stdBasis F b) (stdBasis F r) (stdBasis F d) = F.zero := by
      intro a b r d hab har had hbr hbd hrd hcond
      let X := S.R (stdBasis F a) (stdBasis F b) (stdBasis F r) (stdBasis F d)
      let Y := S.R (stdBasis F b) (stdBasis F r) (stdBasis F a) (stdBasis F d)
      let Z := S.R (stdBasis F r) (stdBasis F a) (stdBasis F b) (stdBasis F d)
      have hbi : F.add (F.add X Y) Z = F.zero := S.bianchi _ _ _ _
      have hXY : sigSign F p q d = F.neg (sigSign F p q b) → X = Y := fun h =>
        hcyc_opp a b r d hab har had hbr hbd hrd h
      have hYZ : sigSign F p q d = F.neg (sigSign F p q r) → Y = Z := fun h =>
        hcyc_opp b r a d hbr (Ne.symm hab) hbd (Ne.symm har) hrd had h
      have hZX : sigSign F p q d = F.neg (sigSign F p q a) → Z = X := fun h =>
        hcyc_opp r a b d (Ne.symm har) (Ne.symm hbr) hrd hab had hbd h
      have hXYZ : X = Y ∧ Y = Z := by
        rcases hcond with ⟨hb, hr⟩ | ⟨ha, hb⟩ | ⟨ha, hr⟩
        · exact ⟨hXY hb, hYZ hr⟩
        · exact ⟨hXY hb, (hXY hb).symm.trans (hZX ha).symm⟩
        · exact ⟨(hZX ha).symm.trans (hYZ hr).symm, hYZ hr⟩
      rw [← hXYZ.1, ← hXYZ.2, ← hXYZ.1] at hbi
      have h3X : F.mul (three F) X = F.zero := by
        rw [three, two, right_distrib, right_distrib, F.one_mul]; exact hbi
      exact eq_zero_of_mul_eq_zero_left F (three_ne_zero F) h3X
    intro i j r l hij hir hil hjr hjl hrl hmix
    -- Count signs relative to l
    rcases sigSign_eq_or_neg F p q l i with hli | hli <;>
    rcases sigSign_eq_or_neg F p q l j with hlj | hlj <;>
    rcases sigSign_eq_or_neg F p q l r with hlr | hlr
    · -- all 4 equal: contradicts hmix
      exfalso
      rcases hmix with h | h | h
      · exact h (hli.symm.trans hlj)
      · exact h (hli.symm.trans hlr)
      · exact h hli.symm
    · -- only r differs from l, i, j: move r into 4th slot via skew_right
      rw [R_skew_right]
      have hri : sigSign F p q r = F.neg (sigSign F p q i) := by rw [← hli, hlr, neg_neg]
      have hrj : sigSign F p q r = F.neg (sigSign F p q j) := by rw [← hlj, hlr, neg_neg]
      rw [htwo_diff i j l r hij hil hir hjl hjr (Ne.symm hrl) (Or.inr (Or.inl ⟨hri, hrj⟩)), neg_zero]
    · -- only j differs from l, i, r: move j into 4th slot via pair_symm
      rw [S.pair_symm]
      have hji : sigSign F p q j = F.neg (sigSign F p q i) := by rw [← hli, hlj, neg_neg]
      have hjr' : sigSign F p q j = F.neg (sigSign F p q r) := by rw [← hlr, hlj, neg_neg]
      exact htwo_diff r l i j hrl (Ne.symm hir) (Ne.symm hjr) (Ne.symm hil) (Ne.symm hjl) hij
        (Or.inr (Or.inr ⟨hjr', hji⟩))
    · -- j and r differ from l
      exact htwo_diff i j r l hij hir hil hjr hjl hrl (Or.inl ⟨hlj, hlr⟩)
    · -- only i differs from l, j, r: move i into 4th slot via pair_symm + skew_right
      rw [S.pair_symm, R_skew_right]
      have hij' : sigSign F p q i = F.neg (sigSign F p q j) := by rw [← hlj, hli, neg_neg]
      have hir' : sigSign F p q i = F.neg (sigSign F p q r) := by rw [← hlr, hli, neg_neg]
      rw [htwo_diff r l j i hrl (Ne.symm hjr) (Ne.symm hir) (Ne.symm hjl) (Ne.symm hil) (Ne.symm hij)
        (Or.inr (Or.inr ⟨hir', hij'⟩)), neg_zero]
    · -- i and r differ from l
      exact htwo_diff i j r l hij hir hil hjr hjl hrl (Or.inr (Or.inr ⟨hli, hlr⟩))
    · -- i and j differ from l
      exact htwo_diff i j r l hij hir hil hjr hjl hrl (Or.inr (Or.inl ⟨hli, hlj⟩))
    · -- all 3 of i, j, r differ from l
      exact htwo_diff i j r l hij hir hil hjr hjl hrl (Or.inl ⟨hlj, hlr⟩)
  -- Now ALL 4-tuples (including all-same-sign via Pythagorean null vector 3 e_b + 4 e_d + 5 e_m)
  have hS_4 : ∀ i j r l : Fin (p + q),
      S.R (stdBasis F i) (stdBasis F j) (stdBasis F r) (stdBasis F l) = F.zero := by
    intro i j r l
    by_cases hij : i = j
    · subst hij; exact R_self_left F S _ _ _
    · by_cases hrl : r = l
      · subst hrl; exact R_self_right F S _ _ _
      · by_cases hir : i = r
        · subst hir; exact hS_3 i j l
        · by_cases hil : i = l
          · subst hil; rw [R_skew_right, hS_3 i j r, neg_zero]
          · by_cases hjr : j = r
            · subst hjr; rw [S.skew_left, hS_3 j i l, neg_zero]
            · by_cases hjl : j = l
              · subst hjl; exact hS_3_2 i j r
              · by_cases hmix : sigSign F p q i ≠ sigSign F p q j ∨
                    sigSign F p q i ≠ sigSign F p q r ∨ sigSign F p q i ≠ sigSign F p q l
                · exact hS_4_mixed i j r l hij hir hil hjr hjl hrl hmix
                · -- All 4 have the same sign!
                  have h_ij : sigSign F p q i = sigSign F p q j :=
                    Classical.byContradiction (fun h => hmix (Or.inl h))
                  have h_ir : sigSign F p q i = sigSign F p q r :=
                    Classical.byContradiction (fun h => hmix (Or.inr (Or.inl h)))
                  have h_il : sigSign F p q i = sigSign F p q l :=
                    Classical.byContradiction (fun h => hmix (Or.inr (Or.inr h)))
                  -- Find a 5th index m with opposite sign
                  have hex_m : ∃ m : Fin (p + q),
                      m ≠ i ∧ m ≠ j ∧ m ≠ r ∧ m ≠ l ∧ sigSign F p q m = F.neg (sigSign F p q i) := by
                    by_cases hi : i.val < p
                    · have hne : ∀ u : Fin (p + q), sigSign F p q i = sigSign F p q u → ip ≠ u := by
                        intro u hu heq; subst heq
                        simp [sigSign, hi, hip_ge] at hu
                        have := congrArg (F.add F.one) hu
                        rw [add_right_neg] at this
                        exact two_ne_zero F this
                      exact ⟨ip, hne i rfl, hne j h_ij, hne r h_ir, hne l h_il, by simp [sigSign, hi, hip_ge]⟩
                    · have hne : ∀ u : Fin (p + q), sigSign F p q i = sigSign F p q u → i0 ≠ u := by
                        intro u hu heq; subst heq
                        simp [sigSign, hi, hi0_lt] at hu
                        have := congrArg (F.add F.one) hu
                        rw [add_right_neg] at this
                        exact two_ne_zero F this.symm
                      exact ⟨i0, hne i rfl, hne j h_ij, hne r h_ir, hne l h_il, by simp [sigSign, hi, hi0_lt, neg_neg]⟩
                  rcases hex_m with ⟨m, hmi, hmj, hmr, hml, hmsign⟩
                  -- Same-sign cyclic helper using y = 3 e_b + 4 e_d + 5 e_m
                  have hcyc_same : ∀ a b c' d : Fin (p + q),
                      a ≠ b → a ≠ c' → a ≠ d → b ≠ c' → b ≠ d → c' ≠ d →
                      m ≠ a → m ≠ b → m ≠ c' → m ≠ d →
                      sigSign F p q a = sigSign F p q i →
                      sigSign F p q b = sigSign F p q i →
                      sigSign F p q c' = sigSign F p q i →
                      sigSign F p q d = sigSign F p q i →
                      S.R (stdBasis F a) (stdBasis F b) (stdBasis F c') (stdBasis F d) =
                        S.R (stdBasis F b) (stdBasis F c') (stdBasis F a) (stdBasis F d) := by
                    intro a b c' d hab hac had hbc hbd hcd hma hmb hmc hmd hsa hsb hsc hsd
                    let u := vecAdd F (vecSmul F (three F) (stdBasis F b)) (vecSmul F (four F) (stdBasis F d))
                    let y := vecAdd F u (vecSmul F (five F) (stdBasis F m))
                    let lam := F.mul (F.mul (five F) (five F)) (sigSign F p q i)
                    have hlam_ne : lam ≠ F.zero := mul_ne_zero F h25_ne (sigSign_ne_zero F p q i)
                    have h2lam : F.mul (two F) lam ≠ F.zero := mul_ne_zero F (two_ne_zero F) hlam_ne
                    let cw := F.inv (F.mul (two F) lam)
                    let w := vecSmul F cw (vecAdd F u (vecSmul F (F.neg (five F)) (stdBasis F m)))
                    have hnull_s : ∀ s : k, s = two F ∨ s = F.neg (two F) →
                        S.R (vecAdd F (stdBasis F a) (vecSmul F s (stdBasis F c'))) y
                            (vecAdd F (stdBasis F a) (vecSmul F s (stdBasis F c'))) y = F.zero := by
                      intro s hs
                      apply hNull _ y w
                      · rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
                            semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                            semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
                            if_pos rfl, if_neg hac, if_neg (Ne.symm hac), if_pos rfl]
                        simp only [mul_zero, add_zero, F.zero_add]
                        rw [← F.mul_assoc, hsa, hsc]
                        have hss : F.mul s s = four F := by
                          rcases hs with rfl | rfl
                          · simp only [four, three, two, F.left_distrib, mul_one, F.add_assoc]
                          · rw [neg_mul_neg]
                            simp only [four, three, two, F.left_distrib, mul_one, F.add_assoc]
                        rw [hss]
                        have : F.add (sigSign F p q i) (F.mul (four F) (sigSign F p q i)) =
                            F.mul (five F) (sigSign F p q i) := by
                          rw [five, F.add_comm (four F) F.one, right_distrib, F.one_mul]
                        rw [this]; exact mul_ne_zero F (five_ne_zero F) (sigSign_ne_zero F p q i)
                      · dsimp only [y, u]
                        rw [semiInner_add_left, semiInner_smul_left,
                            semiInner_add_right, semiInner_add_right, semiInner_add_right, semiInner_add_right,
                            semiInner_smul_right, semiInner_smul_right, semiInner_smul_right,
                            semiInner_smul_right, semiInner_smul_right, semiInner_smul_right,
                            semiInner_basis, semiInner_basis, semiInner_basis,
                            semiInner_basis, semiInner_basis, semiInner_basis,
                            if_neg hab, if_neg had, if_neg (Ne.symm hma),
                            if_neg (Ne.symm hbc), if_neg hcd, if_neg (Ne.symm hmc)]
                        simp only [mul_zero, F.zero_add]
                      · dsimp only [w, u]
                        rw [semiInner_smul_right, semiInner_add_left, semiInner_smul_left,
                            semiInner_add_right, semiInner_add_right, semiInner_add_right, semiInner_add_right,
                            semiInner_smul_right, semiInner_smul_right, semiInner_smul_right,
                            semiInner_smul_right, semiInner_smul_right, semiInner_smul_right,
                            semiInner_basis, semiInner_basis, semiInner_basis,
                            semiInner_basis, semiInner_basis, semiInner_basis,
                            if_neg hab, if_neg had, if_neg (Ne.symm hma),
                            if_neg (Ne.symm hbc), if_neg hcd, if_neg (Ne.symm hmc)]
                        simp only [mul_zero, F.zero_add]
                      · have huu : semiInner F p q u u = lam := by
                          dsimp only [u, lam]
                          rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
                              semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                              semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                              semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
                              if_pos rfl, if_neg hbd, if_neg (Ne.symm hbd), if_pos rfl, hsb, hsd]
                          simp only [mul_zero, add_zero, F.zero_add]
                          rw [← F.mul_assoc, ← F.mul_assoc, ← right_distrib, hpyth]
                        have hum : semiInner F p q u (stdBasis F m) = F.zero := by
                          dsimp only [u]
                          rw [semiInner_add_left, semiInner_smul_left, semiInner_smul_left,
                              semiInner_basis, semiInner_basis, if_neg (Ne.symm hmb), if_neg (Ne.symm hmd),
                              mul_zero, mul_zero, F.zero_add]
                        dsimp only [y]
                        rw [semiInner_add_left F p q u, semiInner_add_right F p q u u,
                            semiInner_add_right F p q (vecSmul F (five F) (stdBasis F m)) u,
                            semiInner_smul_right F p q (five F) u,
                            semiInner_smul_left F p q (five F) (stdBasis F m) u,
                            semiInner_smul_left F p q (five F) (stdBasis F m),
                            semiInner_smul_right F p q (five F) (stdBasis F m),
                            huu, hum, semiInner_comm F p q (stdBasis F m) u, hum,
                            semiInner_basis, if_pos rfl, hmsign]
                        simp only [mul_zero, add_zero, F.zero_add]
                        rw [← F.mul_assoc, mul_neg]
                        exact add_right_neg F lam
                      · have huu : semiInner F p q u u = lam := by
                          dsimp only [u, lam]
                          rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
                              semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                              semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
                              semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
                              if_pos rfl, if_neg hbd, if_neg (Ne.symm hbd), if_pos rfl, hsb, hsd]
                          simp only [mul_zero, add_zero, F.zero_add]
                          rw [← F.mul_assoc, ← F.mul_assoc, ← right_distrib, hpyth]
                        have hum : semiInner F p q u (stdBasis F m) = F.zero := by
                          dsimp only [u]
                          rw [semiInner_add_left, semiInner_smul_left, semiInner_smul_left,
                              semiInner_basis, semiInner_basis, if_neg (Ne.symm hmb), if_neg (Ne.symm hmd),
                              mul_zero, mul_zero, F.zero_add]
                        dsimp only [y, w]
                        rw [semiInner_smul_right F p q cw, semiInner_add_left F p q u,
                            semiInner_add_right F p q u u,
                            semiInner_add_right F p q (vecSmul F (five F) (stdBasis F m)) u,
                            semiInner_smul_right F p q (F.neg (five F)) u,
                            semiInner_smul_left F p q (five F) (stdBasis F m) u,
                            semiInner_smul_left F p q (five F) (stdBasis F m),
                            semiInner_smul_right F p q (F.neg (five F)) (stdBasis F m),
                            huu, hum, semiInner_comm F p q (stdBasis F m) u, hum,
                            semiInner_basis, if_pos rfl, hmsign]
                        simp only [mul_zero, add_zero, F.zero_add]
                        rw [mul_neg, neg_mul, mul_neg, mul_neg, neg_neg, ← F.mul_assoc]
                        have hadd : F.add lam lam = F.mul (two F) lam := by
                          rw [two, right_distrib, F.one_mul]
                        rw [hadd, inv_mul_cancel F h2lam]
                    have hp2 := hnull_s (two F) (Or.inl rfl)
                    have hm2 := hnull_s (F.neg (two F)) (Or.inr rfl)
                    have hexp : ∀ s : k,
                        S.R (vecAdd F (stdBasis F a) (vecSmul F s (stdBasis F c'))) y
                            (vecAdd F (stdBasis F a) (vecSmul F s (stdBasis F c'))) y =
                        F.add (F.add (S.R (stdBasis F a) y (stdBasis F a) y)
                                     (F.mul (F.mul s s) (S.R (stdBasis F c') y (stdBasis F c') y)))
                              (F.mul (F.mul (two F) s) (S.R (stdBasis F a) y (stdBasis F c') y)) := by
                      intro s
                      rw [S.add_left, R_add_3, R_add_3, S.smul_left, S.smul_left, R_smul_3, R_smul_3,
                          S.pair_symm (stdBasis F c') y (stdBasis F a) y, ← F.mul_assoc s s]
                      have hmid : F.add (F.mul s (S.R (stdBasis F a) y (stdBasis F c') y))
                                        (F.mul s (S.R (stdBasis F a) y (stdBasis F c') y)) =
                          F.mul (F.mul (two F) s) (S.R (stdBasis F a) y (stdBasis F c') y) := by
                        rw [two, right_distrib, F.one_mul, right_distrib]
                      rw [F.add_assoc (S.R (stdBasis F a) y (stdBasis F a) y), ← F.add_assoc (F.mul s _), hmid,
                          F.add_comm (F.mul (F.mul (two F) s) _), ← F.add_assoc]
                    rw [hexp (two F)] at hp2
                    rw [hexp (F.neg (two F)), neg_mul_neg, mul_neg, neg_mul] at hm2
                    have hdiff : F.mul (F.mul (two F) (F.mul (two F) (two F)))
                        (S.R (stdBasis F a) y (stdBasis F c') y) = F.zero := by
                      have h1 : sub F (F.add (F.add (S.R (stdBasis F a) y (stdBasis F a) y)
                          (F.mul (F.mul (two F) (two F)) (S.R (stdBasis F c') y (stdBasis F c') y)))
                          (F.mul (F.mul (two F) (two F)) (S.R (stdBasis F a) y (stdBasis F c') y)))
                        (F.add (F.add (S.R (stdBasis F a) y (stdBasis F a) y)
                          (F.mul (F.mul (two F) (two F)) (S.R (stdBasis F c') y (stdBasis F c') y)))
                          (F.neg (F.mul (F.mul (two F) (two F)) (S.R (stdBasis F a) y (stdBasis F c') y)))) = F.zero := by
                        rw [hp2, hm2, sub_self]
                      simp only [sub] at h1
                      rw [neg_add, neg_neg, add_add_add_comm, add_right_neg, F.zero_add] at h1
                      rw [two, right_distrib, F.one_mul, right_distrib]
                      exact h1
                    have h8_ne : F.mul (two F) (F.mul (two F) (two F)) ≠ F.zero :=
                      mul_ne_zero F (two_ne_zero F) (mul_ne_zero F (two_ne_zero F) (two_ne_zero F))
                    have hSaycy := eq_zero_of_mul_eq_zero_left F h8_ne hdiff
                    -- Expand y = u + 5 e_m; all m-terms vanish by hS_3_2 or hS_4_mixed!
                    have hm_ne_sign : sigSign F p q a ≠ sigSign F p q m := by
                      rw [hsa, hmsign]
                      intro h; have := congrArg (F.add (sigSign F p q i)) h
                      rw [add_right_neg] at this
                      have h2 : F.mul (two F) (sigSign F p q i) = F.zero := by
                        rw [two, right_distrib, F.one_mul]; exact this
                      exact mul_ne_zero F (two_ne_zero F) (sigSign_ne_zero F p q i) h2
                    have hSam : S.R (stdBasis F a) (stdBasis F m) (stdBasis F c') u = F.zero := by
                      dsimp only [u]
                      rw [R_add_4, R_smul_4, R_smul_4,
                          hS_4_mixed a m c' b (Ne.symm hma) hac hab hmc hmb (Ne.symm hbc) (Or.inl hm_ne_sign),
                          hS_4_mixed a m c' d (Ne.symm hma) hac had hmc hmd hcd (Or.inl hm_ne_sign),
                          mul_zero, mul_zero, F.zero_add]
                    have hSau : S.R (stdBasis F a) u (stdBasis F c') (stdBasis F m) = F.zero := by
                      rw [S.pair_symm]
                      dsimp only [u]
                      rw [R_add_4, R_smul_4, R_smul_4,
                          hS_4_mixed c' m a b (Ne.symm hmc) (Ne.symm hac) (Ne.symm hbc) hma hmb hab
                            (Or.inl (by rw [hsc, ← hsa]; exact hm_ne_sign)),
                          hS_4_mixed c' m a d (Ne.symm hmc) (Ne.symm hac) hcd hma hmd had
                            (Or.inl (by rw [hsc, ← hsa]; exact hm_ne_sign)),
                          mul_zero, mul_zero, F.zero_add]
                    dsimp only [y] at hSaycy
                    rw [R_add_2 F S (stdBasis F a) u,
                        R_add_4 F S (stdBasis F a) u (stdBasis F c') u,
                        R_add_4 F S (stdBasis F a) (vecSmul F (five F) (stdBasis F m)) (stdBasis F c') u,
                        R_smul_4 F S (five F) (stdBasis F a) u (stdBasis F c'),
                        R_smul_2 F S (five F) (stdBasis F a) (stdBasis F m) (stdBasis F c') u,
                        R_smul_2 F S (five F) (stdBasis F a) (stdBasis F m) (stdBasis F c'),
                        R_smul_4 F S (five F) (stdBasis F a) (stdBasis F m) (stdBasis F c'),
                        hS_3_2 a m c', hSam, hSau] at hSaycy
                    simp only [mul_zero, add_zero, F.zero_add] at hSaycy
                    dsimp only [u] at hSaycy
                    rw [R_add_2, R_add_4, R_add_4,
                        R_smul_2, R_smul_4, R_smul_2, R_smul_4,
                        R_smul_2, R_smul_4, R_smul_2, R_smul_4,
                        hS_3_2 a b c', hS_3_2 a d c'] at hSaycy
                    simp only [mul_zero, F.zero_add, add_zero] at hSaycy
                    have h12 : F.mul (F.mul (three F) (four F))
                        (F.add (S.R (stdBasis F a) (stdBasis F b) (stdBasis F c') (stdBasis F d))
                               (S.R (stdBasis F a) (stdBasis F d) (stdBasis F c') (stdBasis F b))) = F.zero := by
                      have heq : F.add (F.mul (three F) (F.mul (four F) (S.R (stdBasis F a) (stdBasis F b) (stdBasis F c') (stdBasis F d))))
                                       (F.mul (four F) (F.mul (three F) (S.R (stdBasis F a) (stdBasis F d) (stdBasis F c') (stdBasis F b)))) =
                          F.mul (F.mul (three F) (four F))
                                (F.add (S.R (stdBasis F a) (stdBasis F b) (stdBasis F c') (stdBasis F d))
                                       (S.R (stdBasis F a) (stdBasis F d) (stdBasis F c') (stdBasis F b))) := by
                        rw [F.left_distrib, ← F.mul_assoc (three F) (four F), ← F.mul_assoc (four F) (three F),
                            F.mul_comm (four F) (three F)]
                      rw [← heq]; exact hSaycy
                    have h12_ne : F.mul (three F) (four F) ≠ F.zero := mul_ne_zero F (three_ne_zero F) (four_ne_zero F)
                    have hsum0 := eq_zero_of_mul_eq_zero_left F h12_ne h12
                    have hrew : S.R (stdBasis F a) (stdBasis F d) (stdBasis F c') (stdBasis F b) =
                        F.neg (S.R (stdBasis F b) (stdBasis F c') (stdBasis F a) (stdBasis F d)) := by
                      rw [S.pair_symm, S.skew_left]
                    rw [hrew] at hsum0
                    exact eq_of_sub_eq_zero F hsum0
                  have hXY := hcyc_same i j r l hij hir hil hjr hjl hrl hmi hmj hmr hml
                    rfl h_ij.symm h_ir.symm h_il.symm
                  have hYZ := hcyc_same j r i l hjr (Ne.symm hij) hjl (Ne.symm hir) hrl hil hmj hmr hmi hml
                    h_ij.symm h_ir.symm rfl h_il.symm
                  have hbi := S.bianchi (stdBasis F i) (stdBasis F j) (stdBasis F r) (stdBasis F l)
                  rw [← hXY, ← hYZ, ← hXY] at hbi
                  have h3X : F.mul (three F) (S.R (stdBasis F i) (stdBasis F j) (stdBasis F r) (stdBasis F l)) = F.zero := by
                    rw [three, two, right_distrib, right_distrib, F.one_mul]; exact hbi
                  exact eq_zero_of_mul_eq_zero_left F (three_ne_zero F) h3X
  -- Step 4: Multilinear expansion!
  have hS_zero := curv_zero_of_basis_zero F S hS_4
  intro x y z w
  exact eq_of_sub_eq_zero F (hS_zero x y z w)

/-- Dual Kulkarni rigidity theorem for an upper bound `C` on all nondegenerate 2-planes. -/
private theorem kulkarni_upper_bound {p q : Nat} (hp : p ≥ 1) (hq : q ≥ 1) (hn : p + q ≥ 3)
    (T : AlgCurvTensor F (p + q)) (C : k)
    (hK : ∀ x y, gramDet F p q x y ≠ F.zero → F.le (secCurv F T x y) C) :
    ∃ c : k, F.le c C ∧ HasConstSecCurv F p q T c := by
  have hnegK : ∀ x y, gramDet F p q x y ≠ F.zero → F.le (F.neg C) (secCurv F (curvNeg F T) x y) := by
    intro x y hQ
    have h1 := neg_le_neg F (hK x y hQ)
    unfold secCurv curvNeg at *
    rwa [neg_mul]
  rcases kulkarni_lower_bound F hp hq hn (curvNeg F T) (F.neg C) hnegK with ⟨c', hc', hconst⟩
  refine ⟨F.neg c', ?_, ?_⟩
  · have h1 := neg_le_neg F hc'; rwa [neg_neg] at h1
  · intro x y z w
    have h1 := hconst x y z w
    dsimp only [curvNeg] at h1
    have h2 := congrArg F.neg h1
    rw [neg_neg] at h2
    unfold constCurvTensor at h2 ⊢
    rw [← neg_mul] at h2
    exact h2

end Kulkarni

/-! ## Section 5: Explicit Product Curvature Tensor `S^2 x R_1` and `S^2 x R` -/

section Examples

variable {k : Type} (F : OrderedField k)

private def det01 {n : Nat} (hn : n ≥ 2) (x y : Fin n → k) : k :=
  sub F (F.mul (x ⟨0, by omega⟩) (y ⟨1, by omega⟩))
        (F.mul (x ⟨1, by omega⟩) (y ⟨0, by omega⟩))

/-- The algebraic curvature tensor `(x_0 y_1 - x_1 y_0)(z_0 w_1 - z_1 w_0)` modeling `S^2 x R`. -/
private def s2ProdTensor (n : Nat) (hn : n ≥ 2) : AlgCurvTensor F n where
  R x y z w := F.mul (det01 F hn x y) (det01 F hn z w)
  add_left x₁ x₂ y z w := by
    unfold det01 vecAdd sub
    rw [right_distrib F (x₁ ⟨0, by omega⟩), right_distrib F (x₁ ⟨1, by omega⟩),
        neg_add, add_add_add_comm, right_distrib]
  smul_left c x y z w := by
    unfold det01 vecSmul sub
    rw [F.mul_assoc c, F.mul_assoc c, ← mul_neg, ← F.left_distrib, F.mul_assoc]
  skew_left x y z w := by
    unfold det01 sub
    rw [← neg_mul F (F.add (F.mul (y ⟨0, by omega⟩) (x ⟨1, by omega⟩)) _),
        neg_add, neg_neg, F.add_comm, F.mul_comm (y ⟨0, by omega⟩), F.mul_comm (y ⟨1, by omega⟩)]
  pair_symm x y z w := F.mul_comm _ _
  bianchi x y z w := by
    -- Plücker identity for 2D determinants:
    -- (x0 y1 - x1 y0)(z0 w1 - z1 w0) + (y0 z1 - y1 z0)(x0 w1 - x1 w0) + (z0 x1 - z1 x0)(y0 w1 - y1 w0) = 0
    unfold det01 sub
    let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩
    let y0 := y ⟨0, by omega⟩; let y1 := y ⟨1, by omega⟩
    let z0 := z ⟨0, by omega⟩; let z1 := z ⟨1, by omega⟩
    let w0 := w ⟨0, by omega⟩; let w1 := w ⟨1, by omega⟩
    have hexp : ∀ a b c d : k,
        F.mul (F.add a (F.neg b)) (F.add c (F.neg d)) =
        F.add (F.add (F.mul a c) (F.mul b d)) (F.add (F.neg (F.mul a d)) (F.neg (F.mul b c))) := by
      intro a b c d
      rw [F.left_distrib, right_distrib, right_distrib, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg,
          add_add_add_comm, F.add_comm (F.neg (F.mul b c)) (F.mul b d),
          add_add_add_comm]
    rw [hexp, hexp, hexp]
    -- Group the 6 pairs of opposite 4-fold products!
    let t1 := F.mul (F.mul x0 y1) (F.mul z0 w1)
    let t2 := F.mul (F.mul x1 y0) (F.mul z1 w0)
    let t3 := F.mul (F.mul x0 y1) (F.mul z1 w0)
    let t4 := F.mul (F.mul x1 y0) (F.mul z0 w1)
    let t5 := F.mul (F.mul y0 z1) (F.mul x0 w1)
    let t6 := F.mul (F.mul y1 z0) (F.mul x1 w0)
    have h4comm : ∀ p1 p2 p3 p4 : k, F.mul (F.mul p1 p2) (F.mul p3 p4) = F.mul (F.mul p1 p3) (F.mul p2 p4) := by
      intro p1 p2 p3 p4
      rw [F.mul_assoc p1 p2, ← F.mul_assoc p2 p3 p4, F.mul_comm p2 p3, F.mul_assoc p3 p2 p4, ← F.mul_assoc]
    -- Let's match the exact 6 products carefully!
    -- Term 1: (x0 y1)(z0 w1) + (x1 y0)(z1 w0) - (x0 y1)(z1 w0) - (x1 y0)(z0 w1)
    -- Term 2: (y0 z1)(x0 w1) + (y1 z0)(x1 w0) - (y0 z1)(x1 w0) - (y1 z0)(x0 w1)
    -- Term 3: (z0 x1)(y0 w1) + (z1 x0)(y1 w0) - (z0 x1)(y1 w0) - (z1 x0)(y0 w1)
    -- Notice:
    --   (x0 y1)(z0 w1) = (z0 x0 y1 w1) = (y1 z0)(x0 w1)  [+ in T1, - in T2]
    --   (x1 y0)(z1 w0) = (y0 z1)(x1 w0)                  [+ in T1, - in T2]
    --   (x0 y1)(z1 w0) = (z1 x0)(y1 w0)                  [- in T1, + in T3]
    --   (x1 y0)(z0 w1) = (z0 x1)(y0 w1)                  [- in T1, + in T3]
    --   (y0 z1)(x0 w1) = (z1 x0)(y0 w1)                  [+ in T2, - in T3]
    --   (y1 z0)(x1 w0) = (z0 x1)(y1 w0)                  [+ in T2, - in T3]
    have c1 : F.mul (F.mul y1 z0) (F.mul x0 w1) = t1 := by
      dsimp only [t1]; rw [F.mul_comm y1 z0, h4comm, F.mul_comm z0 x0, h4comm]
    have c2 : F.mul (F.mul y0 z1) (F.mul x1 w0) = t2 := by
      dsimp only [t2]; rw [F.mul_comm y0 z1, h4comm, F.mul_comm z1 x1, h4comm]
    have c3 : F.mul (F.mul z1 x0) (F.mul y1 w0) = t3 := by
      dsimp only [t3]; rw [F.mul_comm z1 x0, h4comm]
    have c4 : F.mul (F.mul z0 x1) (F.mul y0 w1) = t4 := by
      dsimp only [t4]; rw [F.mul_comm z0 x1, h4comm]
    have c5 : F.mul (F.mul z1 x0) (F.mul y0 w1) = t5 := by
      dsimp only [t5]; rw [h4comm, F.mul_comm z1 y0]
    have c6 : F.mul (F.mul z0 x1) (F.mul y1 w0) = t6 := by
      dsimp only [t6]; rw [h4comm, F.mul_comm z0 y1]
    rw [c1, c2, c3, c4, c5, c6]
    -- Now: ((t1 + t2) + (-t3 + -t4)) + ((t5 + t6) + (-t2 + -t1)) + ((t4 + t3) + (-t6 + -t5)) = 0
    have hcancel : ∀ a b : k, F.add (F.add a b) (F.add (F.neg b) (F.neg a)) = F.zero := by
      intro a b
      rw [F.add_comm (F.neg b) (F.neg a), add_add_add_comm, add_right_neg, add_right_neg, F.zero_add]
    have h12 : F.add (F.add (F.add t1 t2) (F.add (F.neg t3) (F.neg t4)))
                     (F.add (F.add t5 t6) (F.add (F.neg t2) (F.neg t1))) =
               F.add (F.add t5 t6) (F.add (F.neg t3) (F.neg t4)) := by
      calc
        F.add (F.add (F.add t1 t2) (F.add (F.neg t3) (F.neg t4)))
              (F.add (F.add t5 t6) (F.add (F.neg t2) (F.neg t1)))
            = F.add (F.add (F.add t1 t2) (F.add (F.neg t2) (F.neg t1)))
                    (F.add (F.add t5 t6) (F.add (F.neg t3) (F.neg t4))) := by
              rw [add_add_add_comm, F.add_comm (F.add (F.neg t3) (F.neg t4)) (F.add (F.neg t2) (F.neg t1)),
                  add_add_add_comm]
        _ = F.add (F.add t5 t6) (F.add (F.neg t3) (F.neg t4)) := by rw [hcancel t1 t2, F.zero_add]
    rw [h12, add_add_add_comm, F.add_comm (F.add (F.neg t3) (F.neg t4)) (F.add (F.neg t6) (F.neg t5)),
        add_add_add_comm, hcancel t5 t6, hcancel t4 t3, F.zero_add]

/-- Explicit Lorentzian 3-space witness (`p = 2, q = 1`, `S^2 x R_1`). -/
private theorem lorentzian_witness :
    ∃ T : AlgCurvTensor F (2 + 1),
      (∀ x y, F.lt F.zero (gramDet F 2 1 x y) → F.le F.zero (secCurv F T x y)) ∧
      (∀ x y, F.lt (gramDet F 2 1 x y) F.zero → F.le (secCurv F T x y) F.zero) ∧
      (∀ c : k, ¬ HasConstSecCurv F 2 1 T c) ∧
      (∀ M : k,
        (∃ x y, gramDet F 2 1 x y ≠ F.zero ∧ F.lt M (secCurv F T x y)) ∧
        (∃ x y, gramDet F 2 1 x y ≠ F.zero ∧ F.lt (secCurv F T x y) M)) := by
  let T := s2ProdTensor F (2 + 1) (by omega)
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · -- Q > 0 => K >= 0
    intro x y hQ
    unfold secCurv
    exact mul_nonneg F (sq_nonneg F (det01 F (by omega) x y)) (le_of_lt F (inv_pos_of_pos F hQ))
  · -- Q < 0 => K <= 0
    intro x y hQ
    unfold secCurv
    have h1 := mul_nonneg F (sq_nonneg F (det01 F (by omega) x y))
      (le_of_lt F (neg_pos_of_neg F (inv_neg_of_neg F hQ)))
    rw [mul_neg] at h1
    have h2 := neg_le_neg F h1; rwa [neg_neg, neg_zero] at h2
  · -- Not constant sectional curvature
    intro c hc
    let e0 : Fin (2 + 1) → k := stdBasis F ⟨0, by omega⟩
    let e1 : Fin (2 + 1) → k := stdBasis F ⟨1, by omega⟩
    let e2 : Fin (2 + 1) → k := stdBasis F ⟨2, by omega⟩
    have h01 := hc e0 e1 e0 e1
    have hT01 : T.R e0 e1 e0 e1 = F.one := by
      dsimp only [T, s2ProdTensor, det01, sub, e0, e1, stdBasis]
      simp only [ite_true, show (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ by decide,
                 show (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ by decide, ite_false]
      rw [F.one_mul, zero_mul, neg_zero, add_zero, F.one_mul]
    have hC01 : constCurvTensor F 2 1 c e0 e1 e0 e1 = c := by
      unfold constCurvTensor
      rw [semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
          if_pos rfl, if_pos rfl, if_neg (by decide), if_neg (by decide)]
      simp only [sigSign, show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, ite_true]
      rw [F.one_mul, zero_mul, neg_zero, add_zero, mul_one]
    rw [hT01, hC01] at h01
    have h02 := hc e0 e2 e0 e2
    have hT02 : T.R e0 e2 e0 e2 = F.zero := by
      dsimp only [T, s2ProdTensor, det01, sub, e0, e2, stdBasis]
      simp only [show (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ by decide,
                 show (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ by decide, ite_false]
      rw [mul_zero, mul_zero, neg_zero, F.zero_add, zero_mul]
    have hC02 : constCurvTensor F 2 1 c e0 e2 e0 e2 = F.neg c := by
      unfold constCurvTensor
      rw [semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
          if_pos rfl, if_pos rfl, if_neg (by decide), if_neg (by decide)]
      simp only [sigSign, show (0 : Nat) < 2 by omega, show ¬ ((2 : Nat) < 2) by omega, ite_true, ite_false]
      rw [F.one_mul, zero_mul, neg_zero, add_zero, mul_neg, mul_one]
    rw [hT02, hC02, ← h01] at h02
    have h1 := congrArg F.neg h02
    rw [neg_zero, neg_neg] at h1
    exact F.zero_ne_one h1
  · -- Unbounded above and below via x = e0, y = e1 + t e2
    intro M
    let e0 : Fin (2 + 1) → k := stdBasis F ⟨0, by omega⟩
    let e1 : Fin (2 + 1) → k := stdBasis F ⟨1, by omega⟩
    let e2 : Fin (2 + 1) → k := stdBasis F ⟨2, by omega⟩
    have hR_t : ∀ t : k, T.R e0 (vecAdd F e1 (vecSmul F t e2)) e0 (vecAdd F e1 (vecSmul F t e2)) = F.one := by
      intro t
      dsimp only [T, s2ProdTensor, det01, sub, vecAdd, vecSmul, e0, e1, e2, stdBasis]
      simp only [ite_true, show (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ by decide,
                 show (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ by decide,
                 show (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ by decide,
                 show (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ by decide, ite_false]
      simp only [mul_zero, add_zero, F.zero_add, F.one_mul, neg_zero]
    have hQ_t : ∀ t : k, gramDet F 2 1 e0 (vecAdd F e1 (vecSmul F t e2)) = sub F F.one (F.mul t t) := by
      intro t
      unfold gramDet
      rw [semiInner_add_right F 2 1 e0 e1, semiInner_smul_right F 2 1 t e0 e2,
          semiInner_basis, semiInner_basis, semiInner_basis,
          if_pos rfl, if_neg (by decide), if_neg (by decide)]
      simp only [mul_zero, F.zero_add, neg_zero, add_zero]
      rw [semiInner_add_left, semiInner_add_right, semiInner_add_right,
          semiInner_smul_left, semiInner_smul_right, semiInner_smul_left, semiInner_smul_right,
          semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
          if_pos rfl, if_neg (by decide), if_neg (by decide), if_pos rfl]
      simp only [mul_zero, add_zero, F.zero_add]
      simp only [sigSign, show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega,
                 show ¬ ((2 : Nat) < 2) by omega, ite_true, ite_false]
      rw [F.one_mul, mul_neg, mul_one, mul_neg, sub]
    constructor
    · -- Unbounded above: take t = 1 - ε with 0 < ε < min(1/2, 1/(2 M₀))
      let M0 := maxVal F M F.one
      have hM0_ge_M : F.le M M0 := le_maxVal_left F M F.one
      have hM0_ge_1 : F.le F.one M0 := le_maxVal_right F M F.one
      have hM0_pos : F.lt F.zero M0 := lt_of_lt_of_le F F.zero_lt_one hM0_ge_1
      let eps := F.inv (F.mul (three F) M0)
      have h3M0_pos : F.lt F.zero (F.mul (three F) M0) := F.mul_pos _ _ (three_pos F) hM0_pos
      have heps_pos : F.lt F.zero eps := inv_pos_of_pos F h3M0_pos
      have h1_lt_3M0 : F.lt F.one (F.mul (three F) M0) := by
        have h1 : F.lt F.one (three F) := lt_trans F
          (by have := add_lt_add_left F F.one F.zero_lt_one; rwa [add_zero] at this)
          (by have := add_lt_add_left F (two F) F.zero_lt_one; rwa [add_zero] at this)
        exact lt_of_lt_of_le F h1 (by have := mul_le_mul_of_nonneg_left F (le_of_lt F (three_pos F)) hM0_ge_1; rwa [mul_one] at this)
      have heps_lt1 : F.lt eps F.one := by
        have := mul_lt_mul_of_pos_left F heps_pos h1_lt_3M0
        rwa [mul_one, inv_mul_cancel F (ne_of_gt F h3M0_pos)] at this
      let t := sub F F.one eps
      have hQ_eq : sub F F.one (F.mul t t) = F.mul eps (sub F (two F) eps) := by
        dsimp only [t, sub]
        rw [F.left_distrib, right_distrib, right_distrib, F.one_mul, mul_neg, neg_mul, mul_one,
            neg_mul_neg, neg_add, neg_add, neg_add, neg_neg, neg_neg,
            F.add_assoc (F.neg F.one), ← F.add_assoc F.one (F.neg F.one), add_right_neg, F.zero_add,
            F.one_mul, F.left_distrib, mul_neg, two, F.left_distrib, mul_one, F.add_assoc]
      have h2me_pos : F.lt F.zero (sub F (two F) eps) := by
        apply sub_pos_of_lt F
        exact lt_trans F heps_lt1 (by have := add_lt_add_left F F.one F.zero_lt_one; rwa [add_zero] at this)
      have h2me_lt2 : F.lt (sub F (two F) eps) (two F) := by
        have := add_lt_add_left F (two F) (neg_neg_of_pos F heps_pos)
        rwa [add_zero] at this
      have hQ_pos : F.lt F.zero (sub F F.one (F.mul t t)) := by
        rw [hQ_eq]; exact F.mul_pos _ _ heps_pos h2me_pos
      have hQ_lt : F.lt (sub F F.one (F.mul t t)) (F.inv M0) := by
        rw [hQ_eq]
        have h1 : F.lt (F.mul eps (sub F (two F) eps)) (F.mul eps (two F)) :=
          mul_lt_mul_of_pos_left F heps_pos h2me_lt2
        have h2 : F.lt (F.mul eps (two F)) (F.inv M0) := by
          have h2lt3 : F.lt (two F) (three F) := by
            have := add_lt_add_left F (two F) F.zero_lt_one; rwa [add_zero] at this
          have h3 := mul_lt_mul_of_pos_left F heps_pos h2lt3
          have heq : F.mul eps (three F) = F.inv M0 := by
            dsimp only [eps]
            have hM0_ne : M0 ≠ F.zero := ne_of_gt F hM0_pos
            have h3M0_ne : F.mul (three F) M0 ≠ F.zero := ne_of_gt F h3M0_pos
            have he := congrArg (F.mul (F.inv M0)) (F.mul_inv_cancel (F.mul (three F) M0) h3M0_ne)
            rw [mul_one, F.mul_comm (F.mul (three F) M0), ← F.mul_assoc (F.inv M0),
                F.mul_comm (F.inv M0) (F.inv _), F.mul_assoc (F.inv _),
                F.mul_comm (F.inv M0) (F.mul (three F) M0), F.mul_assoc (three F),
                F.mul_inv_cancel M0 hM0_ne, mul_one] at he
            exact he
          rwa [heq] at h3
        exact lt_trans F h1 h2
      refine ⟨e0, vecAdd F e1 (vecSmul F t e2), ?_, ?_⟩
      · rw [hQ_t t]; exact ne_of_gt F hQ_pos
      · unfold secCurv
        rw [hR_t t, hQ_t t, F.one_mul]
        have h1 := mul_lt_mul_of_pos_left F (inv_pos_of_pos F hQ_pos)
          (mul_lt_mul_of_pos_left F hM0_pos hQ_lt)
        rw [F.mul_inv_cancel M0 (ne_of_gt F hM0_pos), mul_one,
            F.mul_comm M0 (sub F F.one (F.mul t t)), ← F.mul_assoc,
            inv_mul_cancel F (ne_of_gt F hQ_pos), F.one_mul] at h1
        exact lt_of_le_of_lt F hM0_ge_M h1
    · -- Unbounded below: take t = 1 + ε with ε = 1 / (4 M₀)
      let M0 := maxVal F (F.neg M) F.one
      have hM0_ge_nM : F.le (F.neg M) M0 := le_maxVal_left F (F.neg M) F.one
      have hM0_ge_1 : F.le F.one M0 := le_maxVal_right F (F.neg M) F.one
      have hM0_pos : F.lt F.zero M0 := lt_of_lt_of_le F F.zero_lt_one hM0_ge_1
      let eps := F.inv (F.mul (four F) M0)
      have h4M0_pos : F.lt F.zero (F.mul (four F) M0) := F.mul_pos _ _ (four_pos F) hM0_pos
      have heps_pos : F.lt F.zero eps := inv_pos_of_pos F h4M0_pos
      have h1_lt_4M0 : F.lt F.one (F.mul (four F) M0) := by
        have h1 : F.lt F.one (four F) := lt_trans F
          (lt_trans F (by have := add_lt_add_left F F.one F.zero_lt_one; rwa [add_zero] at this)
                      (by have := add_lt_add_left F (two F) F.zero_lt_one; rwa [add_zero] at this))
          (by have := add_lt_add_left F (three F) F.zero_lt_one; rwa [add_zero] at this)
        exact lt_of_lt_of_le F h1 (by have := mul_le_mul_of_nonneg_left F (le_of_lt F (four_pos F)) hM0_ge_1; rwa [mul_one] at this)
      have heps_lt1 : F.lt eps F.one := by
        have := mul_lt_mul_of_pos_left F heps_pos h1_lt_4M0
        rwa [mul_one, inv_mul_cancel F (ne_of_gt F h4M0_pos)] at this
      let t := F.add F.one eps
      have hQ_eq : F.neg (sub F F.one (F.mul t t)) = F.mul eps (F.add (two F) eps) := by
        dsimp only [t, sub]
        rw [neg_add, neg_neg, F.left_distrib, right_distrib, right_distrib, F.one_mul, F.one_mul, mul_one,
            F.add_comm (F.neg F.one), F.add_assoc F.one,
            F.add_comm F.one (F.add eps (F.add eps (F.mul eps eps))),
            F.add_assoc (F.add eps (F.add eps (F.mul eps eps))),
            add_right_neg, add_zero, F.left_distrib, two, F.left_distrib, mul_one, F.add_assoc]
      have h2pe_pos : F.lt F.zero (F.add (two F) eps) := add_pos F (two_pos F) heps_pos
      have h2pe_lt3 : F.lt (F.add (two F) eps) (three F) := by
        rw [three]; exact add_lt_add_left F (two F) heps_lt1
      have hnQ_pos : F.lt F.zero (F.neg (sub F F.one (F.mul t t))) := by
        rw [hQ_eq]; exact F.mul_pos _ _ heps_pos h2pe_pos
      have hnQ_lt : F.lt (F.neg (sub F F.one (F.mul t t))) (F.inv M0) := by
        rw [hQ_eq]
        have h1 : F.lt (F.mul eps (F.add (two F) eps)) (F.mul eps (three F)) :=
          mul_lt_mul_of_pos_left F heps_pos h2pe_lt3
        have h2 : F.lt (F.mul eps (three F)) (F.inv M0) := by
          have h3lt4 : F.lt (three F) (four F) := by
            have := add_lt_add_left F (three F) F.zero_lt_one; rwa [add_zero] at this
          have h3 := mul_lt_mul_of_pos_left F heps_pos h3lt4
          have heq : F.mul eps (four F) = F.inv M0 := by
            dsimp only [eps]
            have hM0_ne : M0 ≠ F.zero := ne_of_gt F hM0_pos
            have h4M0_ne : F.mul (four F) M0 ≠ F.zero := ne_of_gt F h4M0_pos
            have he := congrArg (F.mul (F.inv M0)) (F.mul_inv_cancel (F.mul (four F) M0) h4M0_ne)
            rw [mul_one, F.mul_comm (F.mul (four F) M0), ← F.mul_assoc (F.inv M0),
                F.mul_comm (F.inv M0) (F.inv _), F.mul_assoc (F.inv _),
                F.mul_comm (F.inv M0) (F.mul (four F) M0), F.mul_assoc (four F),
                F.mul_inv_cancel M0 hM0_ne, mul_one] at he
            exact he
          rwa [heq] at h3
        exact lt_trans F h1 h2
      have hQ_ne : sub F F.one (F.mul t t) ≠ F.zero := by
        intro h; rw [h, neg_zero] at hnQ_pos; exact lt_irrefl F F.zero hnQ_pos
      refine ⟨e0, vecAdd F e1 (vecSmul F t e2), ?_, ?_⟩
      · rw [hQ_t t]; exact hQ_ne
      · unfold secCurv
        rw [hR_t t, hQ_t t, F.one_mul]
        have h1 := mul_lt_mul_of_pos_left F (inv_pos_of_pos F hnQ_pos)
          (mul_lt_mul_of_pos_left F hM0_pos hnQ_lt)
        rw [F.mul_inv_cancel M0 (ne_of_gt F hM0_pos), mul_one,
            F.mul_comm M0 (F.neg (sub F F.one (F.mul t t))), ← F.mul_assoc,
            inv_mul_cancel F (ne_of_gt F hnQ_pos), F.one_mul, inv_neg F hQ_ne] at h1
        have h2 := neg_lt_neg F (lt_of_le_of_lt F hM0_ge_nM h1)
        rwa [neg_neg, neg_neg] at h2

/-- Sharp Riemannian contrast (`p = 3, q = 0`, `S^2 x R`): `0 <= K <= 1` everywhere, yet non-constant. -/
private theorem riemannian_contrast :
    ∃ T : AlgCurvTensor F (3 + 0),
      (∀ x y, gramDet F 3 0 x y ≠ F.zero →
        F.le F.zero (secCurv F T x y) ∧ F.le (secCurv F T x y) F.one) ∧
      (∀ c : k, ¬ HasConstSecCurv F 3 0 T c) := by
  let T := s2ProdTensor F (3 + 0) (by omega)
  refine ⟨T, ?_, ?_⟩
  · intro x y hQ
    -- Lagrange identity in R^3: Q(x, y) = d01^2 + d02^2 + d12^2
    let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩; let x2 := x ⟨2, by omega⟩
    let y0 := y ⟨0, by omega⟩; let y1 := y ⟨1, by omega⟩; let y2 := y ⟨2, by omega⟩
    let d01 := sub F (F.mul x0 y1) (F.mul x1 y0)
    let d02 := sub F (F.mul x0 y2) (F.mul x2 y0)
    let d12 := sub F (F.mul x1 y2) (F.mul x2 y1)
    have hLagrange : gramDet F 3 0 x y =
        F.add (F.mul d01 d01) (F.add (F.mul d02 d02) (F.mul d12 d12)) := by
      have hinner : ∀ u v : Fin 3 → k,
          semiInner F 3 0 u v =
            F.add (F.add (F.mul (u ⟨0, by omega⟩) (v ⟨0, by omega⟩))
                         (F.mul (u ⟨1, by omega⟩) (v ⟨1, by omega⟩)))
                  (F.mul (u ⟨2, by omega⟩) (v ⟨2, by omega⟩)) := by
        intro u v
        simp only [semiInner, finSum, sigSign,
          show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega, show (2 : Nat) < 3 by omega,
          ite_true, F.one_mul, F.zero_add]
      unfold gramDet
      rw [hinner x x, hinner y y, hinner x y]
      change F.add (F.mul (F.add (F.add (F.mul x0 x0) (F.mul x1 x1)) (F.mul x2 x2))
                          (F.add (F.add (F.mul y0 y0) (F.mul y1 y1)) (F.mul y2 y2)))
                   (F.neg (F.mul (F.add (F.add (F.mul x0 y0) (F.mul x1 y1)) (F.mul x2 y2))
                                 (F.add (F.add (F.mul x0 y0) (F.mul x1 y1)) (F.mul x2 y2)))) =
             F.add (F.mul d01 d01) (F.add (F.mul d02 d02) (F.mul d12 d12))
      have hpair : ∀ a b c d : k,
          F.add (F.add (F.mul (F.mul a a) (F.mul d d)) (F.mul (F.mul b b) (F.mul c c)))
                (F.neg (F.add (F.mul (F.mul a c) (F.mul b d)) (F.mul (F.mul b d) (F.mul a c)))) =
          F.mul (sub F (F.mul a d) (F.mul b c)) (sub F (F.mul a d) (F.mul b c)) := by
        intro a b c d
        have hsq : ∀ p q' : k,
            F.mul (sub F p q') (sub F p q') =
            F.add (F.add (F.mul p p) (F.mul q' q')) (F.neg (F.add (F.mul p q') (F.mul q' p))) := by
          intro p q'
          unfold sub
          rw [F.left_distrib, right_distrib, right_distrib, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg,
              neg_add, add_add_add_comm, F.add_comm (F.neg (F.mul q' p)) (F.mul q' q'),
              add_add_add_comm, F.add_comm (F.neg (F.mul p q')) (F.neg (F.mul q' p)),
              F.add_comm (F.neg (F.mul q' p)) (F.neg (F.mul p q'))]
        rw [hsq]
        have h4c : ∀ p1 p2 p3 p4 : k, F.mul (F.mul p1 p2) (F.mul p3 p4) = F.mul (F.mul p1 p3) (F.mul p2 p4) := by
          intro p1 p2 p3 p4
          rw [F.mul_assoc p1 p2, ← F.mul_assoc p2 p3 p4, F.mul_comm p2 p3, F.mul_assoc p3 p2 p4, ← F.mul_assoc]
        have e1 : F.mul (F.mul a d) (F.mul a d) = F.mul (F.mul a a) (F.mul d d) := h4c a d a d
        have e2 : F.mul (F.mul b c) (F.mul b c) = F.mul (F.mul b b) (F.mul c c) := h4c b c b c
        have e3 : F.mul (F.mul a d) (F.mul b c) = F.mul (F.mul a c) (F.mul b d) := by
          rw [h4c, F.mul_comm d c, h4c]
        have e4 : F.mul (F.mul b c) (F.mul a d) = F.mul (F.mul b d) (F.mul a c) := by
          rw [F.mul_comm (F.mul b c), e3, F.mul_comm]
        rw [e1, e2, e3, e4]
      -- Expand 3x3 products on LHS and cancel diagonal terms (x0 y0)^2, (x1 y1)^2, (x2 y2)^2
      have h3x3 : ∀ a0 a1 a2 b0 b1 b2 : k,
          F.mul (F.add (F.add a0 a1) a2) (F.add (F.add b0 b1) b2) =
          F.add (F.add (F.add (F.mul a0 b0) (F.mul a1 b1)) (F.mul a2 b2))
                (F.add (F.add (F.mul a0 b1) (F.mul a1 b0))
                       (F.add (F.add (F.mul a0 b2) (F.mul a2 b0))
                              (F.add (F.mul a1 b2) (F.mul a2 b1)))) := by
        intro a0 a1 a2 b0 b1 b2
        rw [F.left_distrib, F.left_distrib, right_distrib, right_distrib, right_distrib,
            right_distrib, right_distrib, right_distrib]
        -- Pure commutative-associative rearrangement of 9 terms
        -- Group 1: (a0 b0 + a1 b1) + a2 b2
        -- Group 2: (a0 b1 + a1 b0) + ((a0 b2 + a2 b0) + (a1 b2 + a2 b1))
        have hstep1 :
            F.add (F.add (F.add (F.mul a0 b0) (F.mul a1 b0)) (F.mul a2 b0))
                  (F.add (F.add (F.mul a0 b1) (F.mul a1 b1)) (F.mul a2 b1)) =
            F.add (F.add (F.mul a0 b0) (F.mul a1 b1))
                  (F.add (F.add (F.mul a0 b1) (F.mul a1 b0))
                         (F.add (F.mul a2 b0) (F.mul a2 b1))) := by
          rw [add_add_add_comm F (F.add (F.mul a0 b0) (F.mul a1 b0)),
              add_add_add_comm F (F.mul a0 b0), F.add_comm (F.mul a1 b0) (F.mul a1 b1),
              add_add_add_comm F (F.mul a0 b0),
              F.add_assoc (F.add (F.mul a0 b0) (F.mul a1 b1))]
        rw [hstep1]
        rw [F.add_assoc (F.add (F.mul a0 b0) (F.mul a1 b1)),
            F.add_comm (F.add (F.add (F.mul a0 b1) (F.mul a1 b0)) (F.add (F.mul a2 b0) (F.mul a2 b1))),
            ← F.add_assoc (F.add (F.mul a0 b0) (F.mul a1 b1)),
            F.add_comm (F.add (F.mul a0 b2) (F.mul a1 b2)) (F.mul a2 b2),
            ← F.add_assoc (F.add (F.mul a0 b0) (F.mul a1 b1)) (F.mul a2 b2),
            F.add_assoc (F.add (F.add (F.mul a0 b0) (F.mul a1 b1)) (F.mul a2 b2))]
        congr 1
        rw [F.add_comm (F.add (F.mul a0 b2) (F.mul a1 b2)), F.add_assoc (F.add (F.mul a0 b1) (F.mul a1 b0))]
        congr 1
        rw [add_add_add_comm, F.add_comm (F.mul a2 b0) (F.mul a0 b2), F.add_comm (F.mul a2 b1) (F.mul a1 b2)]
      rw [h3x3, h3x3]
      have h4c : ∀ p1 p2 p3 p4 : k, F.mul (F.mul p1 p2) (F.mul p3 p4) = F.mul (F.mul p1 p3) (F.mul p2 p4) := by
        intro p1 p2 p3 p4
        rw [F.mul_assoc p1 p2, ← F.mul_assoc p2 p3 p4, F.mul_comm p2 p3, F.mul_assoc p3 p2 p4, ← F.mul_assoc]
      rw [h4c x0 y0 x0 y0, h4c x1 y1 x1 y1, h4c x2 y2 x2 y2]
      rw [neg_add, add_add_add_comm, add_right_neg, F.zero_add,
          neg_add F (F.add (F.mul (F.mul x0 y0) (F.mul x1 y1)) (F.mul (F.mul x1 y1) (F.mul x0 y0))),
          add_add_add_comm,
          neg_add F (F.add (F.mul (F.mul x0 y0) (F.mul x2 y2)) (F.mul (F.mul x2 y2) (F.mul x0 y0))),
          add_add_add_comm F (F.add (F.mul (F.mul x0 x0) (F.mul y2 y2)) (F.mul (F.mul x2 x2) (F.mul y0 y0))),
          hpair x0 x1 y0 y1, hpair x0 x2 y0 y2, hpair x1 x2 y1 y2]
    have hQ_nonneg : F.le F.zero (gramDet F 3 0 x y) := by
      rw [hLagrange]
      exact add_nonneg F (sq_nonneg F d01) (add_nonneg F (sq_nonneg F d02) (sq_nonneg F d12))
    have hQ_pos : F.lt F.zero (gramDet F 3 0 x y) := by
      rcases lt_trichotomy F F.zero (gramDet F 3 0 x y) with h | h | h
      · exact h
      · exact False.elim (hQ h.symm)
      · exact False.elim (not_le_of_lt F h hQ_nonneg)
    have hR_le_Q : F.le (T.R x y x y) (gramDet F 3 0 x y) := by
      rw [hLagrange]
      change F.le (F.mul d01 d01) (F.add (F.mul d01 d01) (F.add (F.mul d02 d02) (F.mul d12 d12)))
      have h1 := F.add_le_add_left _ _ (F.mul d01 d01) (add_nonneg F (sq_nonneg F d02) (sq_nonneg F d12))
      rwa [add_zero] at h1
    constructor
    · unfold secCurv
      exact mul_nonneg F (sq_nonneg F d01) (le_of_lt F (inv_pos_of_pos F hQ_pos))
    · unfold secCurv
      have h1 := mul_le_mul_of_nonneg_right F (le_of_lt F (inv_pos_of_pos F hQ_pos)) hR_le_Q
      rwa [F.mul_inv_cancel _ hQ] at h1
  · -- Not constant sectional curvature
    intro c hc
    let e0 : Fin (3 + 0) → k := stdBasis F ⟨0, by omega⟩
    let e1 : Fin (3 + 0) → k := stdBasis F ⟨1, by omega⟩
    let e2 : Fin (3 + 0) → k := stdBasis F ⟨2, by omega⟩
    have h01 := hc e0 e1 e0 e1
    have hT01 : T.R e0 e1 e0 e1 = F.one := by
      dsimp only [T, s2ProdTensor, det01, sub, e0, e1, stdBasis]
      simp only [ite_true, show (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ by decide,
                 show (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ by decide, ite_false]
      rw [F.one_mul, zero_mul, neg_zero, add_zero, F.one_mul]
    have hC01 : constCurvTensor F 3 0 c e0 e1 e0 e1 = c := by
      unfold constCurvTensor
      rw [semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
          if_pos rfl, if_pos rfl, if_neg (by decide), if_neg (by decide)]
      simp only [sigSign, show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega, ite_true]
      rw [F.one_mul, zero_mul, neg_zero, add_zero, mul_one]
    rw [hT01, hC01] at h01
    have h02 := hc e0 e2 e0 e2
    have hT02 : T.R e0 e2 e0 e2 = F.zero := by
      dsimp only [T, s2ProdTensor, det01, sub, e0, e2, stdBasis]
      simp only [show (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ by decide,
                 show (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ by decide, ite_false]
      rw [mul_zero, mul_zero, neg_zero, F.zero_add, zero_mul]
    have hC02 : constCurvTensor F 3 0 c e0 e2 e0 e2 = c := by
      unfold constCurvTensor
      rw [semiInner_basis, semiInner_basis, semiInner_basis, semiInner_basis,
          if_pos rfl, if_pos rfl, if_neg (by decide), if_neg (by decide)]
      simp only [sigSign, show (0 : Nat) < 3 by omega, show (2 : Nat) < 3 by omega, ite_true]
      rw [F.one_mul, zero_mul, neg_zero, add_zero, mul_one]
    rw [hT02, hC02, ← h01] at h02
    exact F.zero_ne_one h02

end Examples

/-! ## Section 6: Canonical `OrderedField Rat` Witness -/

private def ratOrderedField : OrderedField Rat where
  zero := 0
  one := 1
  add := Rat.add
  neg := Rat.neg
  mul := Rat.mul
  inv := Rat.inv
  le := (· ≤ ·)
  lt := (· < ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_left_neg := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  zero_ne_one := by decide
  mul_inv_cancel := Rat.mul_inv_cancel
  le_refl := fun _ => Rat.le_refl
  le_trans := fun _ _ _ => Rat.le_trans
  le_antisymm := fun _ _ => Rat.le_antisymm
  le_total := fun _ _ => Rat.le_total
  lt_iff_le_not_le := fun a b => by
    constructor
    · intro h
      exact ⟨Rat.le_of_lt h, Rat.not_le.mpr h⟩
    · rintro ⟨_, hnba⟩
      exact Rat.not_le.mp hnba
  add_le_add_left := fun _ _ _ h => Rat.add_le_add_left.mpr h
  mul_pos := fun _ _ => Rat.mul_pos
  zero_lt_one := by decide

end OMA.P_mo_308577

open OMA.S_mo_308577
open OMA.P_mo_308577

theorem OMA.solution : type_of% @OMA.S_mo_308577.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Kulkarni lower-bound rigidity
    intro k F p q hp hq hn T C hK
    exact kulkarni_lower_bound F hp hq hn T C hK
  · -- Part 2: Kulkarni upper-bound rigidity
    intro k F p q hp hq hn T C hK
    exact kulkarni_upper_bound F hp hq hn T C hK
  · -- Part 3: Non-negative and positive sectional curvature
    intro k F p q hp hq hn T
    refine ⟨?_, ?_⟩
    · intro hK
      exact kulkarni_lower_bound F hp hq hn T F.zero hK
    · intro hK
      have hK_le : ∀ x y, gramDet F p q x y ≠ F.zero → F.le F.zero (secCurv F T x y) :=
        fun x y hQ => le_of_lt F (hK x y hQ)
      rcases kulkarni_lower_bound F hp hq hn T F.zero hK_le with ⟨c, _, hc⟩
      let i0 : Fin (p + q) := ⟨0, by omega⟩
      let ip : Fin (p + q) := ⟨p, by omega⟩
      have hi0_lt : i0.val < p := by dsimp [i0]; omega
      have hip_ge : ¬ ip.val < p := by dsimp [ip]; omega
      have hi0_ne_ip : i0 ≠ ip := by intro h; have := congrArg Fin.val h; dsimp [i0, ip] at this; omega
      have hQ0p : gramDet F p q (stdBasis F i0) (stdBasis F ip) = F.neg F.one := by
        unfold gramDet
        rw [semiInner_basis, semiInner_basis, semiInner_basis, if_pos rfl, if_pos rfl, if_neg hi0_ne_ip]
        simp only [sigSign, hi0_lt, hip_ge, ite_true, ite_false]
        rw [F.one_mul, zero_mul, neg_zero, add_zero]
      have hQ0p_ne : gramDet F p q (stdBasis F i0) (stdBasis F ip) ≠ F.zero := by
        rw [hQ0p]
        intro h; apply F.zero_ne_one.symm
        have := congrArg F.neg h; rwa [neg_neg, neg_zero] at this
      have hsec_eq : secCurv F T (stdBasis F i0) (stdBasis F ip) = c := by
        unfold secCurv
        rw [hc, constCurvTensor]
        have hG : F.add (F.mul (semiInner F p q (stdBasis F i0) (stdBasis F i0))
                               (semiInner F p q (stdBasis F ip) (stdBasis F ip)))
                        (F.neg (F.mul (semiInner F p q (stdBasis F i0) (stdBasis F ip))
                                      (semiInner F p q (stdBasis F ip) (stdBasis F i0)))) =
            gramDet F p q (stdBasis F i0) (stdBasis F ip) := by
          unfold gramDet; rw [semiInner_comm F p q (stdBasis F ip) (stdBasis F i0)]
        rw [hG, F.mul_assoc, F.mul_inv_cancel _ hQ0p_ne, mul_one]
      refine ⟨c, ?_, hc⟩
      rw [← hsec_eq]
      exact hK (stdBasis F i0) (stdBasis F ip) hQ0p_ne
  · -- Part 4: Lorentzian sign-split and unboundedness witness
    intro k F
    exact lorentzian_witness F
  · -- Part 5: Sharp Riemannian contrast and non-vacuity on Rat
    exact ⟨fun k F => riemannian_contrast F, ⟨ratOrderedField⟩⟩
