import OMAStatements.S_mo_302027

open OMA.S_mo_302027

/-! ## Section 1: OrderedField, StarField, and NormedStarAlg Basics -/

private theorem of_add_zero (O : OrderedField) (a : O.R) : O.add a O.zero = a := by
  rw [O.add_comm, O.zero_add]

private theorem of_add_right_neg (O : OrderedField) (a : O.R) : O.add a (O.neg a) = O.zero := by
  rw [O.add_comm, O.add_left_neg]

private theorem of_add_left_cancel (O : OrderedField) {a b c : O.R}
    (h : O.add a b = O.add a c) : b = c := by
  have h1 := congrArg (O.add (O.neg a)) h
  rw [← O.add_assoc, ← O.add_assoc, O.add_left_neg, O.zero_add, O.zero_add] at h1
  exact h1

private theorem of_mul_one (O : OrderedField) (a : O.R) : O.mul a O.one = a := by
  rw [O.mul_comm, O.one_mul]

private theorem of_right_distrib (O : OrderedField) (a b c : O.R) :
    O.mul (O.add a b) c = O.add (O.mul a c) (O.mul b c) := by
  rw [O.mul_comm, O.left_distrib, O.mul_comm c a, O.mul_comm c b]

private theorem of_mul_zero (O : OrderedField) (a : O.R) : O.mul a O.zero = O.zero := by
  apply of_add_left_cancel O (a := O.mul a O.zero)
  rw [← O.left_distrib, O.zero_add, of_add_zero]

private theorem of_zero_mul (O : OrderedField) (a : O.R) : O.mul O.zero a = O.zero := by
  rw [O.mul_comm, of_mul_zero]

private theorem of_neg_mul (O : OrderedField) (a b : O.R) :
    O.mul (O.neg a) b = O.neg (O.mul a b) := by
  apply of_add_left_cancel O (a := O.mul a b)
  rw [← of_right_distrib, of_add_right_neg, of_zero_mul, of_add_right_neg]

private theorem of_mul_neg (O : OrderedField) (a b : O.R) :
    O.mul a (O.neg b) = O.neg (O.mul a b) := by
  rw [O.mul_comm, of_neg_mul, O.mul_comm]

private theorem of_neg_neg (O : OrderedField) (a : O.R) : O.neg (O.neg a) = a := by
  apply of_add_left_cancel O (a := O.neg a)
  rw [of_add_right_neg, O.add_left_neg]

private theorem of_add_le_add_right (O : OrderedField) {a b : O.R} (c : O.R)
    (h : O.le a b) : O.le (O.add a c) (O.add b c) := by
  rw [O.add_comm a c, O.add_comm b c]
  exact O.add_le_add_left a b c h

private theorem of_add_le_add (O : OrderedField) {a b c d : O.R}
    (h1 : O.le a b) (h2 : O.le c d) : O.le (O.add a c) (O.add b d) :=
  O.le_trans _ _ _ (of_add_le_add_right O c h1) (O.add_le_add_left c d b h2)

private theorem of_zero_le_one (O : OrderedField) : O.le O.zero O.one := by
  rcases O.le_total O.zero O.one with h | h
  · exact h
  · have hneg : O.le O.zero (O.neg O.one) := by
      have h1 := O.add_le_add_left O.one O.zero (O.neg O.one) h
      rw [O.add_left_neg, of_add_zero] at h1
      exact h1
    have hmul := O.mul_nonneg _ _ hneg hneg
    rw [of_neg_mul, of_mul_neg, of_neg_neg, O.one_mul] at hmul
    exact hmul

private theorem of_zero_lt_one (O : OrderedField) : ofLt O O.zero O.one :=
  ⟨of_zero_le_one O, O.zero_ne_one⟩

private theorem of_lt_of_le_of_lt (O : OrderedField) {a b c : O.R}
    (h1 : O.le a b) (h2 : ofLt O b c) : ofLt O a c :=
  ⟨O.le_trans a b c h1 h2.1, fun heq => h2.2 (O.le_antisymm b c h2.1 (heq ▸ h1))⟩

private theorem of_lt_of_lt_of_le (O : OrderedField) {a b c : O.R}
    (h1 : ofLt O a b) (h2 : O.le b c) : ofLt O a c :=
  ⟨O.le_trans a b c h1.1 h2, fun heq => h1.2 (O.le_antisymm a b h1.1 (heq ▸ h2))⟩

private theorem of_lt_trans (O : OrderedField) {a b c : O.R}
    (h1 : ofLt O a b) (h2 : ofLt O b c) : ofLt O a c :=
  of_lt_of_le_of_lt O h1.1 h2

private theorem of_add_lt_add_left (O : OrderedField) {a b : O.R} (c : O.R)
    (h : ofLt O a b) : ofLt O (O.add c a) (O.add c b) :=
  ⟨O.add_le_add_left a b c h.1, fun heq => h.2 (of_add_left_cancel O heq)⟩

private theorem of_add_lt_add_right (O : OrderedField) {a b : O.R} (c : O.R)
    (h : ofLt O a b) : ofLt O (O.add a c) (O.add b c) := by
  rw [O.add_comm a c, O.add_comm b c]
  exact of_add_lt_add_left O c h

private theorem of_add_lt_add (O : OrderedField) {a b c d : O.R}
    (h1 : ofLt O a b) (h2 : ofLt O c d) : ofLt O (O.add a c) (O.add b d) :=
  of_lt_trans O (of_add_lt_add_right O c h1) (of_add_lt_add_left O b h2)

private theorem of_pos_add_pos (O : OrderedField) {a b : O.R}
    (ha : ofLt O O.zero a) (hb : ofLt O O.zero b) : ofLt O O.zero (O.add a b) := by
  have h := of_add_lt_add O ha hb
  rw [O.zero_add] at h
  exact h

private theorem of_pos_add_nonneg (O : OrderedField) {a b : O.R}
    (ha : ofLt O O.zero a) (hb : O.le O.zero b) : ofLt O O.zero (O.add a b) := by
  have h := of_lt_of_lt_of_le O ha (by
    have := O.add_le_add_left O.zero b a hb
    rw [of_add_zero] at this
    exact this)
  exact h

private theorem of_mul_le_mul_of_nonneg_left (O : OrderedField) {a b c : O.R}
    (h : O.le a b) (hc : O.le O.zero c) : O.le (O.mul c a) (O.mul c b) := by
  have hba : O.le O.zero (O.add b (O.neg a)) := by
    have h1 := of_add_le_add_right O (O.neg a) h
    rw [of_add_right_neg] at h1
    exact h1
  have hm := O.mul_nonneg c (O.add b (O.neg a)) hc hba
  rw [O.left_distrib, of_mul_neg] at hm
  have h2 := of_add_le_add_right O (O.mul c a) hm
  rw [O.zero_add, O.add_assoc, O.add_left_neg, of_add_zero] at h2
  exact h2

private theorem of_mul_le_mul_of_nonneg_right (O : OrderedField) {a b c : O.R}
    (h : O.le a b) (hc : O.le O.zero c) : O.le (O.mul a c) (O.mul b c) := by
  rw [O.mul_comm a c, O.mul_comm b c]
  exact of_mul_le_mul_of_nonneg_left O h hc

private theorem of_mul_le_mul (O : OrderedField) {a b c d : O.R}
    (h1 : O.le a b) (h2 : O.le c d) (hc : O.le O.zero c) (hb : O.le O.zero b) :
    O.le (O.mul a c) (O.mul b d) :=
  O.le_trans _ _ _
    (of_mul_le_mul_of_nonneg_right O h1 hc)
    (of_mul_le_mul_of_nonneg_left O h2 hb)

private theorem of_mul_pos (O : OrderedField) {a b : O.R}
    (ha : ofLt O O.zero a) (hb : ofLt O O.zero b) : ofLt O O.zero (O.mul a b) := by
  refine ⟨O.mul_nonneg a b ha.1 hb.1, ?_⟩
  intro heq
  have h1 := congrArg (fun x => O.mul (O.mul x (O.inv b)) (O.inv a)) heq.symm
  rw [of_zero_mul, of_zero_mul, O.mul_assoc a b (O.inv b),
      O.mul_inv_cancel b (Ne.symm hb.2), of_mul_one,
      O.mul_inv_cancel a (Ne.symm ha.2)] at h1
  exact O.zero_ne_one h1.symm

private theorem of_inv_pos (O : OrderedField) {a : O.R} (ha : ofLt O O.zero a) :
    ofLt O O.zero (O.inv a) := by
  rcases O.le_total O.zero (O.inv a) with h | h
  · refine ⟨h, ?_⟩
    intro heq
    have h1 := O.mul_inv_cancel a (Ne.symm ha.2)
    rw [← heq, of_mul_zero] at h1
    exact O.zero_ne_one h1
  · exfalso
    have hneg : O.le O.zero (O.neg (O.inv a)) := by
      have h1 := of_add_le_add_right O (O.neg (O.inv a)) h
      rw [of_add_right_neg, O.zero_add] at h1
      exact h1
    have hm := O.mul_nonneg a (O.neg (O.inv a)) ha.1 hneg
    rw [of_mul_neg, O.mul_inv_cancel a (Ne.symm ha.2)] at hm
    have h2 := of_add_le_add_right O O.one hm
    rw [O.zero_add, O.add_left_neg] at h2
    exact O.zero_ne_one (O.le_antisymm O.zero O.one (of_zero_le_one O) h2)

private theorem of_mul_lt_mul_of_pos_left (O : OrderedField) {a b c : O.R}
    (h : ofLt O a b) (hc : ofLt O O.zero c) : ofLt O (O.mul c a) (O.mul c b) := by
  refine ⟨of_mul_le_mul_of_nonneg_left O h.1 hc.1, ?_⟩
  intro heq
  have h1 := congrArg (O.mul (O.inv c)) heq
  rw [← O.mul_assoc, ← O.mul_assoc, O.mul_comm (O.inv c) c,
      O.mul_inv_cancel c (Ne.symm hc.2), O.one_mul, O.one_mul] at h1
  exact h.2 h1

private theorem of_mul_lt_mul_of_pos_right (O : OrderedField) {a b c : O.R}
    (h : ofLt O a b) (hc : ofLt O O.zero c) : ofLt O (O.mul a c) (O.mul b c) := by
  rw [O.mul_comm a c, O.mul_comm b c]
  exact of_mul_lt_mul_of_pos_left O h hc

private theorem of_half_exists (O : OrderedField) {eps : O.R} (heps : ofLt O O.zero eps) :
    ∃ d : O.R, ofLt O O.zero d ∧ O.add d d = eps := by
  have h2 : ofLt O O.zero (O.add O.one O.one) := of_pos_add_pos O (of_zero_lt_one O) (of_zero_lt_one O)
  let d := O.mul eps (O.inv (O.add O.one O.one))
  refine ⟨d, of_mul_pos O heps (of_inv_pos O h2), ?_⟩
  show O.add (O.mul eps (O.inv (O.add O.one O.one))) (O.mul eps (O.inv (O.add O.one O.one))) = eps
  have hsum : O.add (O.mul eps (O.inv (O.add O.one O.one)))
      (O.mul eps (O.inv (O.add O.one O.one))) =
      O.mul eps (O.mul (O.add O.one O.one) (O.inv (O.add O.one O.one))) := by
    rw [of_right_distrib, O.one_mul, O.left_distrib]
  rw [hsum, O.mul_inv_cancel _ (Ne.symm h2.2), of_mul_one]

private theorem of_div_bound (O : OrderedField) {M eps : O.R}
    (hM : O.le O.zero M) (heps : ofLt O O.zero eps) :
    ∃ d : O.R, ofLt O O.zero d ∧ ofLt O (O.mul M d) eps := by
  have hM1 : ofLt O O.zero (O.add M O.one) := by
    rw [O.add_comm]
    exact of_pos_add_nonneg O (of_zero_lt_one O) hM
  let d := O.mul eps (O.inv (O.add M O.one))
  have hd : ofLt O O.zero d := of_mul_pos O heps (of_inv_pos O hM1)
  refine ⟨d, hd, ?_⟩
  have hlt : ofLt O M (O.add M O.one) := by
    have h := of_add_lt_add_left O M (of_zero_lt_one O)
    rw [of_add_zero] at h
    exact h
  have h1 := of_mul_lt_mul_of_pos_right O hlt hd
  have heq : O.mul (O.add M O.one) d = eps := by
    show O.mul (O.add M O.one) (O.mul eps (O.inv (O.add M O.one))) = eps
    rw [O.mul_comm eps _, ← O.mul_assoc, O.mul_inv_cancel _ (Ne.symm hM1.2), O.one_mul]
  rw [heq] at h1
  exact h1

private theorem sf_add_zero (F : StarField) (a : F.K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem sf_add_right_neg (F : StarField) (a : F.K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem sf_add_left_cancel (F : StarField) {a b c : F.K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem sf_mul_zero (F : StarField) (a : F.K) : F.mul a F.zero = F.zero := by
  apply sf_add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, sf_add_zero]

private theorem sf_conj_ne_zero (F : StarField) {a : F.K} (ha : a ≠ F.zero) :
    F.conj a ≠ F.zero := by
  intro h
  have h1 := congrArg F.conj h
  rw [F.conj_conj, F.conj_zero] at h1
  exact ha h1

private theorem nsa_add_zero {F : StarField} (D : NormedStarAlg F) (x : D.V) :
    D.add x D.zero = x := by
  rw [D.add_comm, D.zero_add]

private theorem nsa_add_right_neg {F : StarField} (D : NormedStarAlg F) (x : D.V) :
    D.add x (D.neg x) = D.zero := by
  rw [D.add_comm, D.add_left_neg]

private theorem nsa_add_left_cancel {F : StarField} (D : NormedStarAlg F) {x y z : D.V}
    (h : D.add x y = D.add x z) : y = z := by
  have h1 := congrArg (D.add (D.neg x)) h
  rw [← D.add_assoc, ← D.add_assoc, D.add_left_neg, D.zero_add, D.zero_add] at h1
  exact h1

private theorem nsa_neg_zero {F : StarField} (D : NormedStarAlg F) :
    D.neg D.zero = D.zero := by
  apply nsa_add_left_cancel D (x := D.zero)
  rw [nsa_add_right_neg, D.zero_add]

private theorem nsa_neg_neg {F : StarField} (D : NormedStarAlg F) (x : D.V) :
    D.neg (D.neg x) = x := by
  apply nsa_add_left_cancel D (x := D.neg x)
  rw [nsa_add_right_neg, D.add_left_neg]

private theorem nsa_neg_add {F : StarField} (D : NormedStarAlg F) (x y : D.V) :
    D.neg (D.add x y) = D.add (D.neg x) (D.neg y) := by
  apply nsa_add_left_cancel D (x := D.add x y)
  rw [nsa_add_right_neg, D.add_assoc, ← D.add_assoc y (D.neg x),
      D.add_comm y (D.neg x), D.add_assoc (D.neg x) y (D.neg y),
      nsa_add_right_neg, nsa_add_zero, nsa_add_right_neg]

private theorem nsa_sub_self {F : StarField} (D : NormedStarAlg F) (x : D.V) :
    nsaSub D x x = D.zero :=
  nsa_add_right_neg D x

private theorem nsa_sub_zero {F : StarField} (D : NormedStarAlg F) (x : D.V) :
    nsaSub D x D.zero = x := by
  unfold nsaSub; rw [nsa_neg_zero, nsa_add_zero]

private theorem nsa_sub_split {F : StarField} (D : NormedStarAlg F) (x y z : D.V) :
    nsaSub D x z = D.add (nsaSub D x y) (nsaSub D y z) := by
  unfold nsaSub
  rw [D.add_assoc, ← D.add_assoc (D.neg y) y (D.neg z), D.add_left_neg, D.zero_add]

private theorem nsa_norm_sub_triangle {F : StarField} (D : NormedStarAlg F) (x y z : D.V) :
    F.O.le (D.norm (nsaSub D x z)) (F.O.add (D.norm (nsaSub D x y)) (D.norm (nsaSub D y z))) := by
  rw [nsa_sub_split D x y z]
  exact D.norm_add_le _ _

private theorem nsa_norm_sub_symm {F : StarField} (D : NormedStarAlg F) (x y : D.V) :
    D.norm (nsaSub D x y) = D.norm (nsaSub D y x) := by
  have h : D.neg (nsaSub D x y) = nsaSub D y x := by
    unfold nsaSub; rw [nsa_neg_add, nsa_neg_neg, D.add_comm]
  rw [← D.norm_neg, h]

private theorem nsa_mul_zero {F : StarField} (D : NormedStarAlg F) (x : D.V) :
    D.mul x D.zero = D.zero := by
  apply nsa_add_left_cancel D (x := D.mul x D.zero)
  rw [← D.left_distrib, D.zero_add, nsa_add_zero]

private theorem nsa_zero_mul {F : StarField} (D : NormedStarAlg F) (x : D.V) :
    D.mul D.zero x = D.zero := by
  apply nsa_add_left_cancel D (x := D.mul D.zero x)
  rw [← D.right_distrib, D.zero_add, nsa_add_zero]

private theorem nsa_neg_mul {F : StarField} (D : NormedStarAlg F) (x y : D.V) :
    D.mul (D.neg x) y = D.neg (D.mul x y) := by
  apply nsa_add_left_cancel D (x := D.mul x y)
  rw [← D.right_distrib, nsa_add_right_neg, nsa_zero_mul, nsa_add_right_neg]

private theorem nsa_mul_neg {F : StarField} (D : NormedStarAlg F) (x y : D.V) :
    D.mul x (D.neg y) = D.neg (D.mul x y) := by
  apply nsa_add_left_cancel D (x := D.mul x y)
  rw [← D.left_distrib, nsa_add_right_neg, nsa_mul_zero, nsa_add_right_neg]

private theorem nsa_sub_mul {F : StarField} (D : NormedStarAlg F) (x y z : D.V) :
    D.mul (nsaSub D x y) z = nsaSub D (D.mul x z) (D.mul y z) := by
  unfold nsaSub; rw [D.right_distrib, nsa_neg_mul]

private theorem nsa_mul_sub {F : StarField} (D : NormedStarAlg F) (x y z : D.V) :
    D.mul x (nsaSub D y z) = nsaSub D (D.mul x y) (D.mul x z) := by
  unfold nsaSub; rw [D.left_distrib, nsa_mul_neg]

private theorem nsa_star_zero {F : StarField} (D : NormedStarAlg F) :
    D.star D.zero = D.zero := by
  apply nsa_add_left_cancel D (x := D.star D.zero)
  rw [← D.star_add, D.zero_add, nsa_add_zero]

private theorem nsa_sub_add_sub {F : StarField} (D : NormedStarAlg F) (a b c d : D.V) :
    nsaSub D (D.add a b) (D.add c d) = D.add (nsaSub D a c) (nsaSub D b d) := by
  unfold nsaSub
  rw [nsa_neg_add, D.add_assoc, D.add_assoc, ← D.add_assoc b (D.neg c),
      D.add_comm b (D.neg c), D.add_assoc (D.neg c) b (D.neg d)]

private theorem nsa_norm_mul_sub_le {F : StarField} (D : NormedStarAlg F) (x y z : D.V) :
    F.O.le (D.norm (nsaSub D (D.mul x y) (D.mul x z))) (F.O.mul (D.norm x) (D.norm (nsaSub D y z))) := by
  rw [← nsa_mul_sub]
  exact D.norm_mul_le _ _


private theorem of_neg_zero (O : OrderedField) : O.neg O.zero = O.zero := by
  have h := O.add_left_neg O.zero
  rw [of_add_zero] at h
  exact h

private theorem of_neg_add (O : OrderedField) (a b : O.R) :
    O.neg (O.add a b) = O.add (O.neg a) (O.neg b) := by
  apply of_add_left_cancel O (a := O.add a b)
  rw [of_add_right_neg]
  rw [O.add_assoc, ← O.add_assoc b (O.neg a), O.add_comm b (O.neg a),
      O.add_assoc (O.neg a) b, of_add_right_neg, of_add_zero, of_add_right_neg]

private theorem of_mul_eq_zero (O : OrderedField) {a b : O.R} (h : O.mul a b = O.zero) :
    a = O.zero ∨ b = O.zero := by
  rcases O.le_total a O.zero with ha | ha
  · by_cases ha0 : a = O.zero
    · exact Or.inl ha0
    · right
      have h1 := congrArg (O.mul (O.inv a)) h
      rw [← O.mul_assoc, O.mul_comm (O.inv a) a, O.mul_inv_cancel a ha0, O.one_mul, of_mul_zero] at h1
      exact h1
  · by_cases ha0 : a = O.zero
    · exact Or.inl ha0
    · right
      have h1 := congrArg (O.mul (O.inv a)) h
      rw [← O.mul_assoc, O.mul_comm (O.inv a) a, O.mul_inv_cancel a ha0, O.one_mul, of_mul_zero] at h1
      exact h1

private theorem sf_abs_neg (F : StarField) (a : F.K) : F.abs (F.neg a) = F.abs a := by
  have hneg1 : F.neg a = F.mul (F.neg F.one) a := by
    apply sf_add_left_cancel F (a := a)
    rw [sf_add_right_neg]
    have h1 : F.add a (F.mul (F.neg F.one) a) = F.mul (F.add F.one (F.neg F.one)) a := by
      rw [F.mul_comm (F.add F.one (F.neg F.one)) a, F.left_distrib, F.mul_comm a F.one,
          F.one_mul, F.mul_comm a (F.neg F.one)]
    rw [h1, sf_add_right_neg, F.mul_comm, sf_mul_zero]
  have hone : F.mul (F.neg F.one) (F.neg F.one) = F.one := by
    have h1 : F.add (F.mul (F.neg F.one) (F.neg F.one)) (F.neg F.one) = F.zero := by
      have ha : F.add (F.mul (F.neg F.one) (F.neg F.one)) (F.neg F.one) =
          F.mul (F.neg F.one) (F.add (F.neg F.one) F.one) := by
        rw [F.left_distrib, F.mul_comm (F.neg F.one) F.one, F.one_mul]
      rw [ha, F.add_left_neg, sf_mul_zero]
    apply sf_add_left_cancel F (a := F.neg F.one)
    rw [F.add_comm (F.neg F.one), h1, F.add_left_neg]
  have habs1 : F.abs (F.neg F.one) = F.O.one := by
    have hsq : F.O.mul (F.abs (F.neg F.one)) (F.abs (F.neg F.one)) = F.O.one := by
      rw [← F.abs_mul, hone, F.abs_one]
    have hnn := F.abs_nonneg (F.neg F.one)
    rcases F.O.le_total (F.abs (F.neg F.one)) F.O.one with hle | hge
    · apply F.O.le_antisymm _ _ hle
      by_cases heq : F.abs (F.neg F.one) = F.O.one
      · rw [heq]; exact F.O.le_refl _
      · exfalso
        have hlt : ofLt F.O (F.abs (F.neg F.one)) F.O.one := ⟨hle, heq⟩
        have h1 := of_mul_le_mul_of_nonneg_left F.O hle hnn
        rw [of_mul_one] at h1
        rw [hsq] at h1
        exact heq (F.O.le_antisymm _ _ hle h1)
    · apply F.O.le_antisymm _ _ _ hge
      have h2 := of_mul_le_mul_of_nonneg_left F.O hge hnn
      rw [of_mul_one, hsq] at h2
      exact h2
  rw [hneg1, F.abs_mul, habs1, F.O.one_mul]

private theorem nsa_zero_smul {F : StarField} (D : NormedStarAlg F) (x : D.V) :
    D.smul F.zero x = D.zero := by
  have h : D.add (D.smul F.zero x) (D.smul F.zero x) = D.smul F.zero x := by
    rw [← D.add_smul, F.zero_add]
  apply nsa_add_left_cancel D (x := D.smul F.zero x)
  rw [h, nsa_add_zero]

private theorem nsa_smul_neg {F : StarField} (D : NormedStarAlg F) (c : F.K) (x : D.V) :
    D.smul c (D.neg x) = D.neg (D.smul c x) := by
  apply nsa_add_left_cancel D (x := D.smul c x)
  rw [← D.smul_add, nsa_add_right_neg, nsa_add_right_neg]
  have h : D.add (D.smul c D.zero) (D.smul c D.zero) = D.smul c D.zero := by
    rw [← D.smul_add, D.zero_add]
  apply nsa_add_left_cancel D (x := D.smul c D.zero)
  rw [h, nsa_add_zero]

/-! ## Section 2: Part (1) — Absence of Nonzero Characters -/

private theorem no_characters_of_orth_iso {F : StarField}
    (A : UnitalNormedStarAlg F) (B : NormedStarAlg F) (T : TensorProductAlg A B)
    (hiso : HasOrthogonalIsometries A) (chi : T.D.V → F.K) :
    ¬ IsCharacter T.D chi := by
  intro hchi
  rcases hiso with ⟨s1, s2, hs1, hs2, hs12, _, _⟩
  rcases hchi.nontrivial with ⟨x, hx⟩
  have hchi_zero : chi T.D.zero = F.zero := by
    apply sf_add_left_cancel F (a := chi T.D.zero)
    rw [← hchi.map_add, T.D.zero_add, sf_add_zero]
  have h1 : F.mul (F.conj (chi (T.lmul s1 x))) (chi (T.lmul s1 x)) =
      F.mul (F.conj (chi x)) (chi x) := by
    rw [← hchi.map_star, ← hchi.map_mul, T.lmul_star_mul, ← T.lmul_mul, hs1, T.lmul_one,
        hchi.map_mul, hchi.map_star]
  have h2 : F.mul (F.conj (chi (T.lmul s2 x))) (chi (T.lmul s2 x)) =
      F.mul (F.conj (chi x)) (chi x) := by
    rw [← hchi.map_star, ← hchi.map_mul, T.lmul_star_mul, ← T.lmul_mul, hs2, T.lmul_one,
        hchi.map_mul, hchi.map_star]
  have h12 : F.mul (F.conj (chi (T.lmul s1 x))) (chi (T.lmul s2 x)) = F.zero := by
    rw [← hchi.map_star, ← hchi.map_mul, T.lmul_star_mul, ← T.lmul_mul, hs12, T.lmul_zero,
        nsa_mul_zero, hchi_zero]
  have hxx : F.mul (F.conj (chi x)) (chi x) ≠ F.zero := by
    intro h
    rcases F.mul_eq_zero _ _ h with hc | hc
    · exact sf_conj_ne_zero F hx hc
    · exact hx hc
  rcases F.mul_eq_zero _ _ h12 with hc1 | hc2
  · rw [hc1, F.mul_comm, sf_mul_zero] at h1
    exact hxx h1.symm
  · rw [hc2, sf_mul_zero] at h2
    exact hxx h2.symm

/-! ## Section 3: m-Fold Asymptotic Central Isometries & Pure Infiniteness -/

private theorem asymp_to_orth {F : StarField} (A : UnitalNormedStarAlg F)
    (hasymp : HasAsympCentralIsometries A) : HasOrthogonalIsometries A := by
  rcases hasymp [] F.O.one (of_zero_lt_one F.O) with ⟨s1, s2, hs1, hs2, hs12, hn1, hn2, _⟩
  exact ⟨s1, s2, hs1, hs2, hs12, hn1, hn2⟩

private theorem orth_symm {F : StarField} (A : UnitalNormedStarAlg F) {s1 s2 : A.V}
    (h : A.mul (A.star s1) s2 = A.zero) : A.mul (A.star s2) s1 = A.zero := by
  have h1 := congrArg A.star h
  rw [A.star_mul, A.star_star, nsa_star_zero A.toNormedStarAlg] at h1
  exact h1

private theorem asymp_central_iso_n {F : StarField} (A : UnitalNormedStarAlg F)
    (hasymp : HasAsympCentralIsometries A) (m : Nat) :
    ∀ (l : List A.V) (eps : F.O.R), ofLt F.O F.O.zero eps →
      ∃ s : Fin m → A.V,
        (∀ i : Fin m, A.mul (A.star (s i)) (s i) = A.one) ∧
        (∀ i j : Fin m, i ≠ j → A.mul (A.star (s i)) (s j) = A.zero) ∧
        (∀ i : Fin m, F.O.le (A.norm (s i)) F.O.one) ∧
        (∀ (i : Fin m) (a : A.V), a ∈ l →
          ofLt F.O (A.norm (nsaSub A.toNormedStarAlg (A.mul (s i) a) (A.mul a (s i)))) eps) := by
  induction m with
  | zero =>
      intro l eps _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
             fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
      intro l eps heps
      rcases of_half_exists F.O heps with ⟨d, hd, hdd⟩
      rcases hasymp l d hd with ⟨s1, s2, hs1, hs2, hs12, hn1, hn2, hcomm12⟩
      rcases ih l d hd with ⟨t, ht_iso, ht_orth, ht_norm, ht_comm⟩
      let s : Fin (m + 1) → A.V := fun i =>
        match i with
        | ⟨0, _⟩ => s1
        | ⟨k + 1, hk⟩ => A.mul s2 (t ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
      have hs_iso : ∀ i : Fin (m + 1), A.mul (A.star (s i)) (s i) = A.one := by
        intro ⟨i, hi⟩
        cases i with
        | zero => exact hs1
        | succ k =>
            show A.mul (A.star (A.mul s2 (t ⟨k, _⟩))) (A.mul s2 (t ⟨k, _⟩)) = A.one
            rw [A.star_mul, A.mul_assoc, ← A.mul_assoc (A.star s2) s2, hs2, A.one_mul]
            exact ht_iso ⟨k, Nat.lt_of_succ_lt_succ hi⟩
      have hs_orth : ∀ i j : Fin (m + 1), i ≠ j → A.mul (A.star (s i)) (s j) = A.zero := by
        intro ⟨i, hi⟩ ⟨j, hj⟩ hne
        cases i with
        | zero =>
            cases j with
            | zero => exact absurd rfl hne
            | succ k =>
                show A.mul (A.star s1) (A.mul s2 (t ⟨k, _⟩)) = A.zero
                rw [← A.mul_assoc, hs12, nsa_zero_mul A.toNormedStarAlg]
        | succ k =>
            cases j with
            | zero =>
                show A.mul (A.star (A.mul s2 (t ⟨k, _⟩))) s1 = A.zero
                rw [A.star_mul, A.mul_assoc, orth_symm A hs12, nsa_mul_zero A.toNormedStarAlg]
            | succ k' =>
                show A.mul (A.star (A.mul s2 (t ⟨k, _⟩))) (A.mul s2 (t ⟨k', _⟩)) = A.zero
                rw [A.star_mul, A.mul_assoc, ← A.mul_assoc (A.star s2) s2, hs2, A.one_mul]
                apply ht_orth ⟨k, Nat.lt_of_succ_lt_succ hi⟩ ⟨k', Nat.lt_of_succ_lt_succ hj⟩
                intro heq
                apply hne
                exact Fin.ext (congrArg (fun x => x.val + 1) heq)
      have hs_norm : ∀ i : Fin (m + 1), F.O.le (A.norm (s i)) F.O.one := by
        intro ⟨i, hi⟩
        cases i with
        | zero => exact hn1
        | succ k =>
            show F.O.le (A.norm (A.mul s2 (t ⟨k, _⟩))) F.O.one
            have h1 := A.norm_mul_le s2 (t ⟨k, Nat.lt_of_succ_lt_succ hi⟩)
            have h2 := of_mul_le_mul F.O hn2 (ht_norm ⟨k, Nat.lt_of_succ_lt_succ hi⟩)
              (A.norm_nonneg _) (of_zero_le_one F.O)
            rw [F.O.one_mul] at h2
            exact F.O.le_trans _ _ _ h1 h2
      have hs_comm : ∀ (i : Fin (m + 1)) (a : A.V), a ∈ l →
          ofLt F.O (A.norm (nsaSub A.toNormedStarAlg (A.mul (s i) a) (A.mul a (s i)))) eps := by
        intro ⟨i, hi⟩ a ha
        have hd_lt_eps : ofLt F.O d eps := by
          rw [← hdd]
          have h := of_add_lt_add_left F.O d hd
          rw [of_add_zero] at h
          exact h
        cases i with
        | zero =>
            exact of_lt_trans F.O (hcomm12 a ha).1 hd_lt_eps
        | succ k =>
            let tk := t ⟨k, Nat.lt_of_succ_lt_succ hi⟩
            show ofLt F.O (A.norm (nsaSub A.toNormedStarAlg (A.mul (A.mul s2 tk) a) (A.mul a (A.mul s2 tk)))) eps
            have htri := nsa_norm_sub_triangle A.toNormedStarAlg
              (A.mul (A.mul s2 tk) a) (A.mul s2 (A.mul a tk)) (A.mul a (A.mul s2 tk))
            have hleft : F.O.le (A.norm (nsaSub A.toNormedStarAlg (A.mul (A.mul s2 tk) a) (A.mul s2 (A.mul a tk))))
                (F.O.mul (A.norm s2) (A.norm (nsaSub A.toNormedStarAlg (A.mul tk a) (A.mul a tk)))) := by
              rw [A.mul_assoc s2 tk a, ← nsa_mul_sub A.toNormedStarAlg]
              exact A.norm_mul_le _ _
            have hleft' : ofLt F.O (A.norm (nsaSub A.toNormedStarAlg (A.mul (A.mul s2 tk) a) (A.mul s2 (A.mul a tk)))) d := by
              have h1 := of_mul_le_mul_of_nonneg_right F.O hn2 (A.norm_nonneg (nsaSub A.toNormedStarAlg (A.mul tk a) (A.mul a tk)))
              rw [F.O.one_mul] at h1
              exact of_lt_of_le_of_lt F.O (F.O.le_trans _ _ _ hleft h1) (ht_comm ⟨k, Nat.lt_of_succ_lt_succ hi⟩ a ha)
            have hright : F.O.le (A.norm (nsaSub A.toNormedStarAlg (A.mul s2 (A.mul a tk)) (A.mul a (A.mul s2 tk))))
                (F.O.mul (A.norm (nsaSub A.toNormedStarAlg (A.mul s2 a) (A.mul a s2))) (A.norm tk)) := by
              rw [← A.mul_assoc s2 a tk, ← A.mul_assoc a s2 tk, ← nsa_sub_mul A.toNormedStarAlg]
              exact A.norm_mul_le _ _
            have hright' : ofLt F.O (A.norm (nsaSub A.toNormedStarAlg (A.mul s2 (A.mul a tk)) (A.mul a (A.mul s2 tk)))) d := by
              have h1 := of_mul_le_mul_of_nonneg_left F.O (ht_norm ⟨k, Nat.lt_of_succ_lt_succ hi⟩) (A.norm_nonneg (nsaSub A.toNormedStarAlg (A.mul s2 a) (A.mul a s2)))
              rw [of_mul_one] at h1
              exact of_lt_of_le_of_lt F.O (F.O.le_trans _ _ _ hright h1) (hcomm12 a ha).2
            rw [← hdd]
            exact of_lt_of_le_of_lt F.O htri (of_add_lt_add F.O hleft' hright')
      exact ⟨s, hs_iso, hs_orth, hs_norm, hs_comm⟩

private theorem lmul_sub {F : StarField} {A : UnitalNormedStarAlg F} {B : NormedStarAlg F}
    (T : TensorProductAlg A B) (a : A.V) (x y : T.D.V) :
    T.lmul a (nsaSub T.D x y) = nsaSub T.D (T.lmul a x) (T.lmul a y) := by
  unfold nsaSub; rw [T.lmul_add, T.lmul_neg]

private theorem rmul_sub {F : StarField} {A : UnitalNormedStarAlg F} {B : NormedStarAlg F}
    (T : TensorProductAlg A B) (a : A.V) (x y : T.D.V) :
    T.rmul a (nsaSub T.D x y) = nsaSub T.D (T.rmul a x) (T.rmul a y) := by
  unfold nsaSub; rw [T.rmul_add, T.rmul_neg]

private theorem lmul_dzero {F : StarField} {A : UnitalNormedStarAlg F} {B : NormedStarAlg F}
    (T : TensorProductAlg A B) (a : A.V) : T.lmul a T.D.zero = T.D.zero := by
  apply nsa_add_left_cancel T.D (x := T.lmul a T.D.zero)
  rw [← T.lmul_add, T.D.zero_add, nsa_add_zero]

private theorem rmul_dzero {F : StarField} {A : UnitalNormedStarAlg F} {B : NormedStarAlg F}
    (T : TensorProductAlg A B) (a : A.V) : T.rmul a T.D.zero = T.D.zero := by
  apply nsa_add_left_cancel T.D (x := T.rmul a T.D.zero)
  rw [← T.rmul_add, T.D.zero_add, nsa_add_zero]

private def listBNormSum {F : StarField} {A : UnitalNormedStarAlg F} {B : NormedStarAlg F}
    (l : List (A.V × B.V)) : F.O.R :=
  l.foldr (fun p acc => F.O.add (B.norm p.2) acc) F.O.zero

private theorem listBNormSum_nonneg {F : StarField} {A : UnitalNormedStarAlg F} {B : NormedStarAlg F}
    (l : List (A.V × B.V)) : F.O.le F.O.zero (listBNormSum (A := A) l) := by
  induction l with
  | nil => exact F.O.le_refl F.O.zero
  | cons p ps ih =>
      unfold listBNormSum at ih ⊢
      dsimp only [List.foldr]
      have h := of_add_le_add F.O (B.norm_nonneg p.2) ih
      rw [F.O.zero_add] at h
      exact h

private theorem lmul_rmul_sumPure_bound {F : StarField} {A : UnitalNormedStarAlg F}
    {B : NormedStarAlg F} (T : TensorProductAlg A B) (s : A.V) (eta : F.O.R)
    (_heta : F.O.le F.O.zero eta) (l : List (A.V × B.V))
    (hcomm : ∀ a : A.V, a ∈ l.map Prod.fst →
      F.O.le (A.norm (nsaSub A.toNormedStarAlg (A.mul s a) (A.mul a s))) eta) :
    F.O.le (T.D.norm (nsaSub T.D (T.lmul s (sumPure T.pure l)) (T.rmul s (sumPure T.pure l))))
      (F.O.mul (listBNormSum (A := A) l) eta) := by
  induction l with
  | nil =>
      unfold sumPure listBNormSum
      dsimp only [List.foldr]
      rw [lmul_dzero, rmul_dzero, nsa_sub_self, T.D.norm_zero, of_zero_mul]
      exact F.O.le_refl F.O.zero
  | cons p ps ih =>
      unfold sumPure listBNormSum at ih ⊢
      dsimp only [List.foldr]
      rw [T.lmul_add, T.rmul_add, nsa_sub_add_sub, T.lmul_pure, T.rmul_pure, T.pure_sub_left]
      have h1 := T.D.norm_add_le
        (T.pure (nsaSub A.toNormedStarAlg (A.mul s p.1) (A.mul p.1 s)) p.2)
        (nsaSub T.D (T.lmul s (ps.foldr (fun p acc => T.D.add (T.pure p.1 p.2) acc) T.D.zero))
                    (T.rmul s (ps.foldr (fun p acc => T.D.add (T.pure p.1 p.2) acc) T.D.zero)))
      have hp : F.O.le (T.D.norm (T.pure (nsaSub A.toNormedStarAlg (A.mul s p.1) (A.mul p.1 s)) p.2))
          (F.O.mul (B.norm p.2) eta) := by
        have hpn := T.pure_norm_le (nsaSub A.toNormedStarAlg (A.mul s p.1) (A.mul p.1 s)) p.2
        have hcomm_p := hcomm p.1 (List.Mem.head _)
        have hm := of_mul_le_mul_of_nonneg_right F.O hcomm_p (B.norm_nonneg p.2)
        rw [F.O.mul_comm eta (B.norm p.2)] at hm
        exact F.O.le_trans _ _ _ hpn hm
      have hps := ih (fun a ha => hcomm a (List.Mem.tail _ ha))
      rw [of_right_distrib]
      exact F.O.le_trans _ _ _ h1 (of_add_le_add F.O hp hps)

private theorem tensor_asymp_comm_n {F : StarField} {A : UnitalNormedStarAlg F}
    {B : NormedStarAlg F} (T : TensorProductAlg A B)
    (hasymp : HasAsympCentralIsometries A) (x : T.D.V) (m : Nat)
    (eps : F.O.R) (heps : ofLt F.O F.O.zero eps) :
    ∃ s : Fin m → A.V,
      (∀ i : Fin m, A.mul (A.star (s i)) (s i) = A.one) ∧
      (∀ i j : Fin m, i ≠ j → A.mul (A.star (s i)) (s j) = A.zero) ∧
      (∀ i : Fin m, F.O.le (A.norm (s i)) F.O.one) ∧
      (∀ i : Fin m, ofLt F.O (T.D.norm (nsaSub T.D (T.lmul (s i) x) (T.rmul (s i) x))) eps) := by
  rcases of_half_exists F.O heps with ⟨e2, he2, he22⟩
  rcases of_half_exists F.O he2 with ⟨e4, he4, he44⟩
  rcases T.dense_tensors x e4 he4 with ⟨l, hl⟩
  rcases of_div_bound F.O (listBNormSum_nonneg (A := A) l) he2 with ⟨eta, heta, heta_lt⟩
  rcases asymp_central_iso_n A hasymp m (l.map Prod.fst) eta heta with ⟨s, hiso, horth, hnorm, hcomm⟩
  refine ⟨s, hiso, horth, hnorm, ?_⟩
  intro i
  let x0 := sumPure T.pure l
  have h1 := nsa_norm_sub_triangle T.D (T.lmul (s i) x) (T.lmul (s i) x0) (T.rmul (s i) x)
  have h2 := nsa_norm_sub_triangle T.D (T.lmul (s i) x0) (T.rmul (s i) x0) (T.rmul (s i) x)
  have hA : ofLt F.O (T.D.norm (nsaSub T.D (T.lmul (s i) x) (T.lmul (s i) x0))) e4 := by
    rw [← lmul_sub]
    have hm := T.lmul_norm_le (s i) (nsaSub T.D x x0)
    have hle := of_mul_le_mul_of_nonneg_right F.O (hnorm i) (T.D.norm_nonneg (nsaSub T.D x x0))
    rw [F.O.one_mul] at hle
    exact of_lt_of_le_of_lt F.O (F.O.le_trans _ _ _ hm hle) hl
  have hB : ofLt F.O (T.D.norm (nsaSub T.D (T.lmul (s i) x0) (T.rmul (s i) x0))) e2 := by
    have hb := lmul_rmul_sumPure_bound T (s i) eta heta.1 l (fun a ha => (hcomm i a ha).1)
    exact of_lt_of_le_of_lt F.O hb heta_lt
  have hC : ofLt F.O (T.D.norm (nsaSub T.D (T.rmul (s i) x0) (T.rmul (s i) x))) e4 := by
    rw [nsa_norm_sub_symm, ← rmul_sub]
    have hm := T.rmul_norm_le (s i) (nsaSub T.D x x0)
    have hle := of_mul_le_mul_of_nonneg_right F.O (hnorm i) (T.D.norm_nonneg (nsaSub T.D x x0))
    rw [F.O.one_mul] at hle
    exact of_lt_of_le_of_lt F.O (F.O.le_trans _ _ _ hm hle) hl
  have hBC : ofLt F.O (F.O.add (T.D.norm (nsaSub T.D (T.lmul (s i) x0) (T.rmul (s i) x0)))
      (T.D.norm (nsaSub T.D (T.rmul (s i) x0) (T.rmul (s i) x)))) (F.O.add e2 e4) :=
    of_add_lt_add F.O hB hC
  have h2' := of_lt_of_le_of_lt F.O h2 hBC
  have h1' := of_lt_of_le_of_lt F.O h1 (of_add_lt_add F.O hA h2')
  have hsum : F.O.add e4 (F.O.add e2 e4) = eps := by
    rw [F.O.add_comm e2 e4, ← F.O.add_assoc, he44, he22]
  rw [hsum] at h1'
  exact h1'

private theorem mul_star_lmul_lmul {F : StarField} {A : UnitalNormedStarAlg F}
    {B : NormedStarAlg F} (T : TensorProductAlg A B) (s1 s2 : A.V) (x w1 w2 : T.D.V) :
    T.D.mul (T.D.star (T.lmul s1 w1)) (T.D.mul x (T.lmul s2 w2)) =
    T.D.mul (T.D.star w1) (T.D.mul (T.lmul (A.star s1) (T.rmul s2 x)) w2) := by
  rw [T.lmul_star_mul, T.mul_lmul s2 x w2, ← T.lmul_mul_left]

private theorem approx_unit_conj_bound {F : StarField} (D : NormedStarAlg F)
    (x e : D.V) (d : F.O.R) (hsa : D.star e = e) (he : F.O.le (D.norm e) F.O.one)
    (hL : ofLt F.O (D.norm (nsaSub D (D.mul e x) x)) d)
    (hR : ofLt F.O (D.norm (nsaSub D (D.mul x e) x)) d) :
    ofLt F.O (D.norm (nsaSub D (D.mul (D.star e) (D.mul x e)) x)) (F.O.add d d) := by
  have htri := nsa_norm_sub_triangle D (D.mul (D.star e) (D.mul x e)) (D.mul (D.star e) x) x
  have h1 : ofLt F.O (D.norm (nsaSub D (D.mul (D.star e) (D.mul x e)) (D.mul (D.star e) x))) d := by
    have hm := nsa_norm_mul_sub_le D (D.star e) (D.mul x e) x
    rw [D.norm_star] at hm
    have hle := of_mul_le_mul_of_nonneg_right F.O he (D.norm_nonneg (nsaSub D (D.mul x e) x))
    rw [F.O.one_mul] at hle
    exact of_lt_of_le_of_lt F.O (F.O.le_trans _ _ _ hm hle) hR
  have h2 : ofLt F.O (D.norm (nsaSub D (D.mul (D.star e) x) x)) d := by
    rw [hsa]
    exact hL
  exact of_lt_of_le_of_lt F.O htri (of_add_lt_add F.O h1 h2)

private theorem properly_infinite_n {F : StarField} {A : UnitalNormedStarAlg F}
    {B : NormedStarAlg F} (T : TensorProductAlg A B)
    (hasymp : HasAsympCentralIsometries A) (x : T.D.V) (m : Nat) :
    ProperlyInfiniteN T.D x m := by
  intro eps heps
  rcases of_half_exists F.O heps with ⟨e2, he2, he22⟩
  rcases of_half_exists F.O he2 with ⟨e4, he4, he44⟩
  rcases T.hasApproxUnit x e4 he4 with ⟨e, hsa, he_norm, heL, heR⟩
  rcases tensor_asymp_comm_n T hasymp x m e2 he2 with ⟨s, hiso, horth, hnorm, hcomm⟩
  refine ⟨fun i => T.lmul (s i) e, ?_, ?_⟩
  · intro i
    rw [mul_star_lmul_lmul]
    have htri := nsa_norm_sub_triangle T.D
      (T.D.mul (T.D.star e) (T.D.mul (T.lmul (A.star (s i)) (T.rmul (s i) x)) e))
      (T.D.mul (T.D.star e) (T.D.mul x e))
      x
    have hmid : ofLt F.O (T.D.norm (nsaSub T.D
        (T.D.mul (T.D.star e) (T.D.mul (T.lmul (A.star (s i)) (T.rmul (s i) x)) e))
        (T.D.mul (T.D.star e) (T.D.mul x e)))) e2 := by
      have heq : nsaSub T.D
          (T.D.mul (T.D.star e) (T.D.mul (T.lmul (A.star (s i)) (T.rmul (s i) x)) e))
          (T.D.mul (T.D.star e) (T.D.mul x e)) =
          T.D.mul (T.D.star e) (T.D.mul (T.lmul (A.star (s i)) (nsaSub T.D (T.rmul (s i) x) (T.lmul (s i) x))) e) := by
        rw [lmul_sub, ← T.lmul_mul, hiso i, T.lmul_one, nsa_sub_mul, nsa_mul_sub]
      rw [heq]
      have h1 := T.D.norm_mul_le (T.D.star e) (T.D.mul (T.lmul (A.star (s i)) (nsaSub T.D (T.rmul (s i) x) (T.lmul (s i) x))) e)
      rw [T.D.norm_star] at h1
      have h2 := of_mul_le_mul_of_nonneg_right F.O he_norm (T.D.norm_nonneg (T.D.mul (T.lmul (A.star (s i)) (nsaSub T.D (T.rmul (s i) x) (T.lmul (s i) x))) e))
      rw [F.O.one_mul] at h2
      have h3 := T.D.norm_mul_le (T.lmul (A.star (s i)) (nsaSub T.D (T.rmul (s i) x) (T.lmul (s i) x))) e
      have h4 := of_mul_le_mul_of_nonneg_left F.O he_norm (T.D.norm_nonneg (T.lmul (A.star (s i)) (nsaSub T.D (T.rmul (s i) x) (T.lmul (s i) x))))
      rw [of_mul_one] at h4
      have h5 := T.lmul_norm_le (A.star (s i)) (nsaSub T.D (T.rmul (s i) x) (T.lmul (s i) x))
      rw [A.norm_star] at h5
      have h6 := of_mul_le_mul_of_nonneg_right F.O (hnorm i) (T.D.norm_nonneg (nsaSub T.D (T.rmul (s i) x) (T.lmul (s i) x)))
      rw [F.O.one_mul] at h6
      have hchain := F.O.le_trans _ _ _ h1 (F.O.le_trans _ _ _ h2
        (F.O.le_trans _ _ _ h3 (F.O.le_trans _ _ _ h4 (F.O.le_trans _ _ _ h5 h6))))
      rw [nsa_norm_sub_symm] at hchain
      exact of_lt_of_le_of_lt F.O hchain (hcomm i)
    have hconj := approx_unit_conj_bound T.D x e e4 hsa he_norm heL heR
    rw [he44] at hconj
    rw [← he22]
    exact of_lt_of_le_of_lt F.O htri (of_add_lt_add F.O hmid hconj)
  · intro i j hne
    rw [mul_star_lmul_lmul]
    have heq : T.lmul (A.star (s i)) (T.rmul (s j) x) =
        T.lmul (A.star (s i)) (nsaSub T.D (T.rmul (s j) x) (T.lmul (s j) x)) := by
      rw [lmul_sub, ← T.lmul_mul, horth i j hne, T.lmul_zero, nsa_sub_zero]
    rw [heq]
    have h1 := T.D.norm_mul_le (T.D.star e) (T.D.mul (T.lmul (A.star (s i)) (nsaSub T.D (T.rmul (s j) x) (T.lmul (s j) x))) e)
    rw [T.D.norm_star] at h1
    have h2 := of_mul_le_mul_of_nonneg_right F.O he_norm (T.D.norm_nonneg (T.D.mul (T.lmul (A.star (s i)) (nsaSub T.D (T.rmul (s j) x) (T.lmul (s j) x))) e))
    rw [F.O.one_mul] at h2
    have h3 := T.D.norm_mul_le (T.lmul (A.star (s i)) (nsaSub T.D (T.rmul (s j) x) (T.lmul (s j) x))) e
    have h4 := of_mul_le_mul_of_nonneg_left F.O he_norm (T.D.norm_nonneg (T.lmul (A.star (s i)) (nsaSub T.D (T.rmul (s j) x) (T.lmul (s j) x))))
    rw [of_mul_one] at h4
    have h5 := T.lmul_norm_le (A.star (s i)) (nsaSub T.D (T.rmul (s j) x) (T.lmul (s j) x))
    rw [A.norm_star] at h5
    have h6 := of_mul_le_mul_of_nonneg_right F.O (hnorm i) (T.D.norm_nonneg (nsaSub T.D (T.rmul (s j) x) (T.lmul (s j) x)))
    rw [F.O.one_mul] at h6
    have hchain := F.O.le_trans _ _ _ h1 (F.O.le_trans _ _ _ h2
      (F.O.le_trans _ _ _ h3 (F.O.le_trans _ _ _ h4 (F.O.le_trans _ _ _ h5 h6))))
    rw [nsa_norm_sub_symm] at hchain
    have he2_lt : ofLt F.O e2 eps := by
      rw [← he22]
      have h := of_add_lt_add_left F.O e2 he2
      rw [of_add_zero] at h
      exact h
    exact of_lt_trans F.O (of_lt_of_le_of_lt F.O hchain (hcomm j)) he2_lt

private theorem properly_infinite_of_asymp {F : StarField} {A : UnitalNormedStarAlg F}
    {B : NormedStarAlg F} (T : TensorProductAlg A B)
    (hasymp : HasAsympCentralIsometries A) (x : T.D.V) :
    ProperlyInfinite T.D x := by
  intro eps heps
  rcases properly_infinite_n T hasymp x 2 eps heps with ⟨rs, hdiag, hoff⟩
  refine ⟨rs ⟨0, by decide⟩, rs ⟨1, by decide⟩, hdiag ⟨0, by decide⟩, hdiag ⟨1, by decide⟩, ?_⟩
  exact hoff ⟨0, by decide⟩ ⟨1, by decide⟩ (by intro h; have h' := congrArg Fin.val h; cases h')

/-- Sum of T.lmul (s i) (ws[i]) over a list indexed by Fin ws.length. -/
private def sumLmulList {F : StarField} {A : UnitalNormedStarAlg F} {B : NormedStarAlg F}
    (T : TensorProductAlg A B) : (ws : List T.D.V) → (Fin ws.length → A.V) → T.D.V
  | [], _ => T.D.zero
  | w :: ws, s =>
      T.D.add (T.lmul (s ⟨0, Nat.zero_lt_succ _⟩) w)
        (sumLmulList T ws (fun i => s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

private def listDNormSum {F : StarField} (D : NormedStarAlg F) (ws : List D.V) : F.O.R :=
  ws.foldr (fun w acc => F.O.add (D.norm w) acc) F.O.zero

private theorem listDNormSum_nonneg {F : StarField} (D : NormedStarAlg F) (ws : List D.V) :
    F.O.le F.O.zero (listDNormSum D ws) := by
  induction ws with
  | nil => exact F.O.le_refl F.O.zero
  | cons w ws ih =>
      unfold listDNormSum at ih ⊢
      dsimp only [List.foldr]
      have h := of_add_le_add F.O (D.norm_nonneg w) ih
      rw [F.O.zero_add] at h
      exact h

private theorem cross_sum_bound {F : StarField} {A : UnitalNormedStarAlg F} {B : NormedStarAlg F}
    (T : TensorProductAlg A B) (b w0 : T.D.V) (s0 : A.V) (eta : F.O.R)
    (hs0_norm : F.O.le (A.norm s0) F.O.one)
    (ws : List T.D.V) (s : Fin ws.length → A.V)
    (horth : ∀ i : Fin ws.length, A.mul (A.star s0) (s i) = A.zero)
    (hcomm : ∀ i : Fin ws.length,
      F.O.le (T.D.norm (nsaSub T.D (T.lmul (s i) b) (T.rmul (s i) b))) eta) :
    F.O.le (T.D.norm (T.D.mul (T.D.star (T.lmul s0 w0)) (T.D.mul b (sumLmulList T ws s))))
      (F.O.mul (T.D.norm w0) (F.O.mul (listDNormSum T.D ws) eta)) := by
  induction ws with
  | nil =>
      unfold sumLmulList listDNormSum
      dsimp only [List.foldr]
      rw [nsa_mul_zero, nsa_mul_zero, T.D.norm_zero, of_zero_mul, of_mul_zero]
      exact F.O.le_refl F.O.zero
  | cons w ws ih =>
      dsimp only [sumLmulList, listDNormSum, List.foldr]
      rw [T.D.left_distrib, T.D.left_distrib]
      have htri := T.D.norm_add_le
        (T.D.mul (T.D.star (T.lmul s0 w0)) (T.D.mul b (T.lmul (s ⟨0, Nat.zero_lt_succ _⟩) w)))
        (T.D.mul (T.D.star (T.lmul s0 w0)) (T.D.mul b (sumLmulList T ws (fun i => s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))))
      have hhead : F.O.le
          (T.D.norm (T.D.mul (T.D.star (T.lmul s0 w0)) (T.D.mul b (T.lmul (s ⟨0, Nat.zero_lt_succ _⟩) w))))
          (F.O.mul (T.D.norm w0) (F.O.mul (T.D.norm w) eta)) := by
        rw [mul_star_lmul_lmul]
        have heq : T.lmul (A.star s0) (T.rmul (s ⟨0, Nat.zero_lt_succ _⟩) b) =
            T.lmul (A.star s0) (nsaSub T.D (T.rmul (s ⟨0, Nat.zero_lt_succ _⟩) b)
              (T.lmul (s ⟨0, Nat.zero_lt_succ _⟩) b)) := by
          rw [lmul_sub, ← T.lmul_mul, horth ⟨0, Nat.zero_lt_succ _⟩, T.lmul_zero, nsa_sub_zero]
        rw [heq]
        let d0 := nsaSub T.D (T.rmul (s ⟨0, Nat.zero_lt_succ _⟩) b) (T.lmul (s ⟨0, Nat.zero_lt_succ _⟩) b)
        have h1 := T.D.norm_mul_le (T.D.star w0) (T.D.mul (T.lmul (A.star s0) d0) w)
        rw [T.D.norm_star] at h1
        have h2 := T.D.norm_mul_le (T.lmul (A.star s0) d0) w
        have h3 := T.lmul_norm_le (A.star s0) d0
        rw [A.norm_star] at h3
        have h4 := of_mul_le_mul_of_nonneg_right F.O hs0_norm (T.D.norm_nonneg d0)
        rw [F.O.one_mul] at h4
        have hc0 : F.O.le (T.D.norm d0) eta := by
          dsimp only [d0]; rw [nsa_norm_sub_symm]; exact hcomm ⟨0, Nat.zero_lt_succ _⟩
        have h5 := F.O.le_trans _ _ _ h3 (F.O.le_trans _ _ _ h4 hc0)
        have h6 := of_mul_le_mul_of_nonneg_right F.O h5 (T.D.norm_nonneg w)
        rw [F.O.mul_comm eta (T.D.norm w)] at h6
        have h7 := of_mul_le_mul_of_nonneg_left F.O (F.O.le_trans _ _ _ h2 h6) (T.D.norm_nonneg w0)
        exact F.O.le_trans _ _ _ h1 h7
      have htail := ih (fun i => s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => horth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hcomm ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [of_right_distrib, F.O.left_distrib]
      exact F.O.le_trans _ _ _ htri (of_add_le_add F.O hhead htail)

private theorem cross_sum_bound_left {F : StarField} {A : UnitalNormedStarAlg F} {B : NormedStarAlg F}
    (T : TensorProductAlg A B) (b w0 : T.D.V) (s0 : A.V) (eta : F.O.R)
    (hs0_comm : F.O.le (T.D.norm (nsaSub T.D (T.lmul s0 b) (T.rmul s0 b))) eta)
    (ws : List T.D.V) (s : Fin ws.length → A.V)
    (hnorm : ∀ i : Fin ws.length, F.O.le (A.norm (s i)) F.O.one)
    (horth : ∀ i : Fin ws.length, A.mul (A.star (s i)) s0 = A.zero) :
    F.O.le (T.D.norm (T.D.mul (T.D.star (sumLmulList T ws s)) (T.D.mul b (T.lmul s0 w0))))
      (F.O.mul (listDNormSum T.D ws) (F.O.mul (T.D.norm w0) eta)) := by
  induction ws with
  | nil =>
      unfold sumLmulList listDNormSum
      dsimp only [List.foldr]
      rw [nsa_star_zero, nsa_zero_mul, T.D.norm_zero, of_zero_mul]
      exact F.O.le_refl F.O.zero
  | cons w ws ih =>
      dsimp only [sumLmulList, listDNormSum, List.foldr]
      rw [T.D.star_add, T.D.right_distrib]
      have htri := T.D.norm_add_le
        (T.D.mul (T.D.star (T.lmul (s ⟨0, Nat.zero_lt_succ _⟩) w)) (T.D.mul b (T.lmul s0 w0)))
        (T.D.mul (T.D.star (sumLmulList T ws (fun i => s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)))
          (T.D.mul b (T.lmul s0 w0)))
      have hhead : F.O.le
          (T.D.norm (T.D.mul (T.D.star (T.lmul (s ⟨0, Nat.zero_lt_succ _⟩) w)) (T.D.mul b (T.lmul s0 w0))))
          (F.O.mul (T.D.norm w) (F.O.mul (T.D.norm w0) eta)) := by
        rw [mul_star_lmul_lmul]
        have heq : T.lmul (A.star (s ⟨0, Nat.zero_lt_succ _⟩)) (T.rmul s0 b) =
            T.lmul (A.star (s ⟨0, Nat.zero_lt_succ _⟩)) (nsaSub T.D (T.rmul s0 b) (T.lmul s0 b)) := by
          rw [lmul_sub, ← T.lmul_mul, horth ⟨0, Nat.zero_lt_succ _⟩, T.lmul_zero, nsa_sub_zero]
        rw [heq]
        let d0 := nsaSub T.D (T.rmul s0 b) (T.lmul s0 b)
        have h1 := T.D.norm_mul_le (T.D.star w) (T.D.mul (T.lmul (A.star (s ⟨0, Nat.zero_lt_succ _⟩)) d0) w0)
        rw [T.D.norm_star] at h1
        have h2 := T.D.norm_mul_le (T.lmul (A.star (s ⟨0, Nat.zero_lt_succ _⟩)) d0) w0
        have h3 := T.lmul_norm_le (A.star (s ⟨0, Nat.zero_lt_succ _⟩)) d0
        rw [A.norm_star] at h3
        have h4 := of_mul_le_mul_of_nonneg_right F.O (hnorm ⟨0, Nat.zero_lt_succ _⟩) (T.D.norm_nonneg d0)
        rw [F.O.one_mul] at h4
        have hc0 : F.O.le (T.D.norm d0) eta := by
          dsimp only [d0]; rw [nsa_norm_sub_symm]; exact hs0_comm
        have h5 := F.O.le_trans _ _ _ h3 (F.O.le_trans _ _ _ h4 hc0)
        have h6 := of_mul_le_mul_of_nonneg_right F.O h5 (T.D.norm_nonneg w0)
        rw [F.O.mul_comm eta (T.D.norm w0)] at h6
        have h7 := of_mul_le_mul_of_nonneg_left F.O (F.O.le_trans _ _ _ h2 h6) (T.D.norm_nonneg w)
        exact F.O.le_trans _ _ _ h1 h7
      have htail := ih (fun i => s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hnorm ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => horth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [of_right_distrib]
      exact F.O.le_trans _ _ _ htri (of_add_le_add F.O hhead htail)

private theorem sumLmul_conj_bound {F : StarField} {A : UnitalNormedStarAlg F} {B : NormedStarAlg F}
    (T : TensorProductAlg A B) (b : T.D.V) (eta : F.O.R)
    (ws : List T.D.V) (s : Fin ws.length → A.V)
    (hiso : ∀ i : Fin ws.length, A.mul (A.star (s i)) (s i) = A.one)
    (horth : ∀ i j : Fin ws.length, i ≠ j → A.mul (A.star (s i)) (s j) = A.zero)
    (hnorm : ∀ i : Fin ws.length, F.O.le (A.norm (s i)) F.O.one)
    (hcomm : ∀ i : Fin ws.length,
      F.O.le (T.D.norm (nsaSub T.D (T.lmul (s i) b) (T.rmul (s i) b))) eta) :
    F.O.le (T.D.norm (nsaSub T.D
        (T.D.mul (T.D.star (sumLmulList T ws s)) (T.D.mul b (sumLmulList T ws s)))
        (sumConj T.D b ws)))
      (F.O.mul (F.O.mul (listDNormSum T.D ws) (listDNormSum T.D ws)) eta) := by
  induction ws with
  | nil =>
      unfold sumLmulList sumConj listDNormSum
      dsimp only [List.foldr]
      rw [nsa_star_zero, nsa_zero_mul, nsa_sub_self, T.D.norm_zero, of_zero_mul, of_zero_mul]
      exact F.O.le_refl F.O.zero
  | cons w ws ih =>
      let s0 := s ⟨0, Nat.zero_lt_succ _⟩
      let st : Fin ws.length → A.V := fun i => s ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      let r0 := T.lmul s0 w
      let rt := sumLmulList T ws st
      show F.O.le (T.D.norm (nsaSub T.D
          (T.D.mul (T.D.star (T.D.add r0 rt)) (T.D.mul b (T.D.add r0 rt)))
          (T.D.add (T.D.mul (T.D.star w) (T.D.mul b w)) (sumConj T.D b ws))))
        (F.O.mul (F.O.mul (F.O.add (T.D.norm w) (listDNormSum T.D ws))
                          (F.O.add (T.D.norm w) (listDNormSum T.D ws))) eta)
      have hexp : nsaSub T.D
          (T.D.mul (T.D.star (T.D.add r0 rt)) (T.D.mul b (T.D.add r0 rt)))
          (T.D.add (T.D.mul (T.D.star w) (T.D.mul b w)) (sumConj T.D b ws)) =
          T.D.add
            (T.D.add (nsaSub T.D (T.D.mul (T.D.star r0) (T.D.mul b r0)) (T.D.mul (T.D.star w) (T.D.mul b w)))
                     (T.D.mul (T.D.star r0) (T.D.mul b rt)))
            (T.D.add (T.D.mul (T.D.star rt) (T.D.mul b r0))
                     (nsaSub T.D (T.D.mul (T.D.star rt) (T.D.mul b rt)) (sumConj T.D b ws))) := by
        rw [T.D.star_add, T.D.left_distrib, T.D.right_distrib, T.D.left_distrib, T.D.left_distrib]
        unfold nsaSub
        rw [nsa_neg_add]
        -- Rearrange 6-term abelian group sum
        have hswap : ∀ p1 p2 p3 p4 q1 q2 : T.D.V,
            T.D.add (T.D.add (T.D.add p1 p2) (T.D.add p3 p4)) (T.D.add q1 q2) =
            T.D.add (T.D.add (T.D.add p1 q1) p2) (T.D.add p3 (T.D.add p4 q2)) := by
          intro p1 p2 p3 p4 q1 q2
          calc T.D.add (T.D.add (T.D.add p1 p2) (T.D.add p3 p4)) (T.D.add q1 q2)
              = T.D.add p1 (T.D.add p2 (T.D.add p3 (T.D.add p4 (T.D.add q1 q2)))) := by
                  simp only [T.D.add_assoc]
            _ = T.D.add p1 (T.D.add p2 (T.D.add p3 (T.D.add q1 (T.D.add p4 q2)))) := by
                  congr 3; rw [← T.D.add_assoc p4 q1 q2, T.D.add_comm p4 q1, T.D.add_assoc]
            _ = T.D.add p1 (T.D.add p2 (T.D.add q1 (T.D.add p3 (T.D.add p4 q2)))) := by
                  congr 2; rw [← T.D.add_assoc p3 q1, T.D.add_comm p3 q1, T.D.add_assoc]
            _ = T.D.add p1 (T.D.add q1 (T.D.add p2 (T.D.add p3 (T.D.add p4 q2)))) := by
                  congr 1; rw [← T.D.add_assoc p2 q1, T.D.add_comm p2 q1, T.D.add_assoc]
            _ = T.D.add (T.D.add (T.D.add p1 q1) p2) (T.D.add p3 (T.D.add p4 q2)) := by
                  simp only [T.D.add_assoc]
        exact hswap _ _ _ _ _ _
      rw [hexp]
      have h1 := T.D.norm_add_le
        (T.D.add (nsaSub T.D (T.D.mul (T.D.star r0) (T.D.mul b r0)) (T.D.mul (T.D.star w) (T.D.mul b w)))
                 (T.D.mul (T.D.star r0) (T.D.mul b rt)))
        (T.D.add (T.D.mul (T.D.star rt) (T.D.mul b r0))
                 (nsaSub T.D (T.D.mul (T.D.star rt) (T.D.mul b rt)) (sumConj T.D b ws)))
      have h2 := T.D.norm_add_le (nsaSub T.D (T.D.mul (T.D.star r0) (T.D.mul b r0)) (T.D.mul (T.D.star w) (T.D.mul b w)))
        (T.D.mul (T.D.star r0) (T.D.mul b rt))
      have h3 := T.D.norm_add_le (T.D.mul (T.D.star rt) (T.D.mul b r0))
        (nsaSub T.D (T.D.mul (T.D.star rt) (T.D.mul b rt)) (sumConj T.D b ws))
      have hdiag : F.O.le
          (T.D.norm (nsaSub T.D (T.D.mul (T.D.star r0) (T.D.mul b r0)) (T.D.mul (T.D.star w) (T.D.mul b w))))
          (F.O.mul (F.O.mul (T.D.norm w) (T.D.norm w)) eta) := by
        show F.O.le (T.D.norm (nsaSub T.D (T.D.mul (T.D.star (T.lmul s0 w)) (T.D.mul b (T.lmul s0 w)))
            (T.D.mul (T.D.star w) (T.D.mul b w)))) _
        rw [mul_star_lmul_lmul]
        have heq : nsaSub T.D (T.D.mul (T.D.star w) (T.D.mul (T.lmul (A.star s0) (T.rmul s0 b)) w))
            (T.D.mul (T.D.star w) (T.D.mul b w)) =
            T.D.mul (T.D.star w) (T.D.mul (T.lmul (A.star s0) (nsaSub T.D (T.rmul s0 b) (T.lmul s0 b))) w) := by
          rw [lmul_sub, ← T.lmul_mul, hiso ⟨0, Nat.zero_lt_succ _⟩, T.lmul_one, nsa_sub_mul, nsa_mul_sub]
        rw [heq]
        let d0 := nsaSub T.D (T.rmul s0 b) (T.lmul s0 b)
        have ha := T.D.norm_mul_le (T.D.star w) (T.D.mul (T.lmul (A.star s0) d0) w)
        rw [T.D.norm_star] at ha
        have hb := T.D.norm_mul_le (T.lmul (A.star s0) d0) w
        have hc := T.lmul_norm_le (A.star s0) d0
        rw [A.norm_star] at hc
        have hd := of_mul_le_mul_of_nonneg_right F.O (hnorm ⟨0, Nat.zero_lt_succ _⟩) (T.D.norm_nonneg d0)
        rw [F.O.one_mul] at hd
        have hc0 : F.O.le (T.D.norm d0) eta := by
          dsimp only [d0]; rw [nsa_norm_sub_symm]; exact hcomm ⟨0, Nat.zero_lt_succ _⟩
        have he := F.O.le_trans _ _ _ hc (F.O.le_trans _ _ _ hd hc0)
        have hf := of_mul_le_mul_of_nonneg_right F.O he (T.D.norm_nonneg w)
        rw [F.O.mul_comm eta (T.D.norm w)] at hf
        have hg := of_mul_le_mul_of_nonneg_left F.O (F.O.le_trans _ _ _ hb hf) (T.D.norm_nonneg w)
        rw [← F.O.mul_assoc] at hg
        exact F.O.le_trans _ _ _ ha hg
      have hcr1 := cross_sum_bound T b w s0 eta (hnorm ⟨0, Nat.zero_lt_succ _⟩) ws st
        (fun i => horth ⟨0, Nat.zero_lt_succ _⟩ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          (by intro h; have h' := congrArg Fin.val h; cases h'))
        (fun i => hcomm ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      have hcr2 := cross_sum_bound_left T b w s0 eta (hcomm ⟨0, Nat.zero_lt_succ _⟩) ws st
        (fun i => hnorm ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => horth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩
          (by intro h; have h' := congrArg Fin.val h; cases h'))
      have htail := ih st
        (fun i => hiso ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i j hne => horth ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          (by intro h; apply hne; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))))
        (fun i => hnorm ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hcomm ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      have hrhs : F.O.mul (F.O.mul (F.O.add (T.D.norm w) (listDNormSum T.D ws))
                                   (F.O.add (T.D.norm w) (listDNormSum T.D ws))) eta =
          F.O.add
            (F.O.add (F.O.mul (F.O.mul (T.D.norm w) (T.D.norm w)) eta)
                     (F.O.mul (T.D.norm w) (F.O.mul (listDNormSum T.D ws) eta)))
            (F.O.add (F.O.mul (listDNormSum T.D ws) (F.O.mul (T.D.norm w) eta))
                     (F.O.mul (F.O.mul (listDNormSum T.D ws) (listDNormSum T.D ws)) eta)) := by
        rw [of_right_distrib, F.O.left_distrib, F.O.left_distrib,
            of_right_distrib, of_right_distrib, of_right_distrib,
            F.O.mul_assoc (T.D.norm w) (listDNormSum T.D ws) eta,
            F.O.mul_assoc (listDNormSum T.D ws) (T.D.norm w) eta]
      rw [hrhs]
      exact F.O.le_trans _ _ _ h1
        (of_add_le_add F.O
          (F.O.le_trans _ _ _ h2 (of_add_le_add F.O hdiag hcr1))
          (F.O.le_trans _ _ _ h3 (of_add_le_add F.O hcr2 htail)))

private theorem cuntz_of_in_pos_ideal {F : StarField} {A : UnitalNormedStarAlg F}
    {B : NormedStarAlg F} (T : TensorProductAlg A B)
    (hasymp : HasAsympCentralIsometries A) (a b : T.D.V) (hideal : InPosIdeal T.D a b) :
    CuntzSub T.D a b := by
  intro eps heps
  rcases of_half_exists F.O heps with ⟨e2, he2, he22⟩
  rcases hideal e2 he2 with ⟨ws, hws⟩
  let M := F.O.mul (listDNormSum T.D ws) (listDNormSum T.D ws)
  have hM : F.O.le F.O.zero M := F.O.mul_nonneg _ _ (listDNormSum_nonneg T.D ws) (listDNormSum_nonneg T.D ws)
  rcases of_div_bound F.O hM he2 with ⟨eta, heta, heta_lt⟩
  rcases tensor_asymp_comm_n T hasymp b ws.length eta heta with ⟨s, hiso, horth, hnorm, hcomm⟩
  refine ⟨sumLmulList T ws s, ?_⟩
  have htri := nsa_norm_sub_triangle T.D
    (T.D.mul (T.D.star (sumLmulList T ws s)) (T.D.mul b (sumLmulList T ws s)))
    (sumConj T.D b ws)
    a
  have h1 := sumLmul_conj_bound T b eta ws s hiso horth hnorm (fun i => (hcomm i).1)
  have h1' := of_lt_of_le_of_lt F.O h1 heta_lt
  rw [nsa_norm_sub_symm T.D (sumConj T.D b ws) a] at htri
  rw [← he22]
  exact of_lt_of_le_of_lt F.O htri (of_add_lt_add F.O h1' hws)

private theorem cuntz_refl {F : StarField} (D : NormedStarAlg F)
    (hau : HasApproxUnit D) (x : D.V) : CuntzSub D x x := by
  intro eps heps
  rcases of_half_exists F.O heps with ⟨e2, he2, he22⟩
  rcases hau x e2 he2 with ⟨e, hsa, he_norm, heL, heR⟩
  refine ⟨e, ?_⟩
  rw [← he22]
  exact approx_unit_conj_bound D x e e2 hsa he_norm heL heR

private theorem cuntz_trans {F : StarField} (D : NormedStarAlg F) {x y z : D.V}
    (hxy : CuntzSub D x y) (hyz : CuntzSub D y z) : CuntzSub D x z := by
  intro eps heps
  rcases of_half_exists F.O heps with ⟨e2, he2, he22⟩
  rcases hxy e2 he2 with ⟨r, hr⟩
  let M := F.O.mul (D.norm r) (D.norm r)
  have hM : F.O.le F.O.zero M := F.O.mul_nonneg _ _ (D.norm_nonneg r) (D.norm_nonneg r)
  rcases of_div_bound F.O hM he2 with ⟨eta, heta, heta_lt⟩
  rcases hyz eta heta with ⟨s, hs⟩
  refine ⟨D.mul s r, ?_⟩
  have htri := nsa_norm_sub_triangle D
    (D.mul (D.star (D.mul s r)) (D.mul z (D.mul s r)))
    (D.mul (D.star r) (D.mul y r))
    x
  have h1 : ofLt F.O (D.norm (nsaSub D
      (D.mul (D.star (D.mul s r)) (D.mul z (D.mul s r)))
      (D.mul (D.star r) (D.mul y r)))) e2 := by
    have heq : nsaSub D
        (D.mul (D.star (D.mul s r)) (D.mul z (D.mul s r)))
        (D.mul (D.star r) (D.mul y r)) =
        D.mul (D.star r) (D.mul (nsaSub D (D.mul (D.star s) (D.mul z s)) y) r) := by
      rw [nsa_sub_mul, nsa_mul_sub, D.star_mul, D.mul_assoc (D.star r),
          D.mul_assoc (D.star s) (D.mul z s) r, D.mul_assoc z s r]
    rw [heq]
    have ha := D.norm_mul_le (D.star r) (D.mul (nsaSub D (D.mul (D.star s) (D.mul z s)) y) r)
    rw [D.norm_star] at ha
    have hb := D.norm_mul_le (nsaSub D (D.mul (D.star s) (D.mul z s)) y) r
    have hc := of_mul_le_mul_of_nonneg_right F.O hs.1 (D.norm_nonneg r)
    rw [F.O.mul_comm eta (D.norm r)] at hc
    have hd := of_mul_le_mul_of_nonneg_left F.O (F.O.le_trans _ _ _ hb hc) (D.norm_nonneg r)
    rw [← F.O.mul_assoc] at hd
    exact of_lt_of_le_of_lt F.O (F.O.le_trans _ _ _ ha hd) heta_lt
  rw [← he22]
  exact of_lt_of_le_of_lt F.O htri (of_add_lt_add F.O h1 hr)

private theorem purely_infinite_of_asymp {F : StarField} {A : UnitalNormedStarAlg F}
    {B : NormedStarAlg F} (T : TensorProductAlg A B)
    (hasymp : HasAsympCentralIsometries A) : IsPurelyInfinite T.D :=
  ⟨no_characters_of_orth_iso A B T (asymp_to_orth A hasymp),
   properly_infinite_of_asymp T hasymp,
   cuntz_of_in_pos_ideal T hasymp⟩

/-! ## Section 4: Part (3) — Dropping Separability via Directed Unions -/

private theorem directed_union_asymp_iso {F : StarField} (A : UnitalNormedStarAlg F)
    (U : DirectedUnionSubalg A) (hsub : ∀ i : U.Idx, HasAsympCentralIsometries (U.sub i)) :
    HasAsympCentralIsometries A := by
  intro l eps heps
  rcases U.directed l with ⟨i, l0, hl0⟩
  rcases hsub i l0 eps heps with ⟨s1, s2, hs1, hs2, hs12, hn1, hn2, hcomm⟩
  let e := U.emb i
  refine ⟨e.fn s1, e.fn s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e.map_star, ← e.map_mul, hs1, e.map_one]
  · rw [← e.map_star, ← e.map_mul, hs2, e.map_one]
  · rw [← e.map_star, ← e.map_mul, hs12, e.map_zero]
  · exact F.O.le_trans _ _ _ (e.norm_le s1) hn1
  · exact F.O.le_trans _ _ _ (e.norm_le s2) hn2
  · intro a ha
    rcases hl0 a ha with ⟨a0, ha0, rfl⟩
    have hsub1 : nsaSub A.toNormedStarAlg (A.mul (e.fn s1) (e.fn a0)) (A.mul (e.fn a0) (e.fn s1)) =
        e.fn (nsaSub (U.sub i).toNormedStarAlg ((U.sub i).mul s1 a0) ((U.sub i).mul a0 s1)) := by
      unfold nsaSub; rw [e.map_add, e.map_neg, e.map_mul, e.map_mul]
    have hsub2 : nsaSub A.toNormedStarAlg (A.mul (e.fn s2) (e.fn a0)) (A.mul (e.fn a0) (e.fn s2)) =
        e.fn (nsaSub (U.sub i).toNormedStarAlg ((U.sub i).mul s2 a0) ((U.sub i).mul a0 s2)) := by
      unfold nsaSub; rw [e.map_add, e.map_neg, e.map_mul, e.map_mul]
    rw [hsub1, hsub2]
    exact ⟨of_lt_of_le_of_lt F.O (e.norm_le _) (hcomm a0 ha0).1,
           of_lt_of_le_of_lt F.O (e.norm_le _) (hcomm a0 ha0).2⟩

/-! ## Section 5: Part (4) — Dropping Nuclearity via O_∞-Type Tensor Absorption -/

private theorem approx_list_tensors {F : StarField} {O : UnitalNormedStarAlg F}
    {B : NormedStarAlg F} (T0 : TensorProductAlg O B) (d : F.O.R) (hd : ofLt F.O F.O.zero d) :
    ∀ l : List T0.D.V,
      ∃ (lO : List O.V) (M : F.O.R),
        F.O.le F.O.zero M ∧
        (∀ a : T0.D.V, a ∈ l →
          ∃ pa : List (O.V × B.V),
            ofLt F.O (T0.D.norm (nsaSub T0.D a (sumPure T0.pure pa))) d ∧
            (∀ o : O.V, o ∈ pa.map Prod.fst → o ∈ lO) ∧
            F.O.le (listBNormSum (A := O) pa) M) := by
  intro l
  induction l with
  | nil =>
      exact ⟨[], F.O.zero, F.O.le_refl F.O.zero, fun _ h => absurd h ((fun h => by cases h))⟩
  | cons a as ih =>
      rcases ih with ⟨lO, M, hM, has⟩
      rcases T0.dense_tensors a d hd with ⟨pa, hpa⟩
      let M' := F.O.add (listBNormSum (A := O) pa) M
      have hM' : F.O.le F.O.zero M' := by
        have h := of_add_le_add F.O (listBNormSum_nonneg (A := O) pa) hM
        rw [F.O.zero_add] at h
        exact h
      refine ⟨pa.map Prod.fst ++ lO, M', hM', ?_⟩
      intro x hx
      cases hx with
      | head =>
          refine ⟨pa, hpa, fun o ho => List.mem_append_left lO ho, ?_⟩
          have h := F.O.add_le_add_left F.O.zero M (listBNormSum (A := O) pa) hM
          rw [of_add_zero] at h
          exact h
      | tail _ hxs =>
          rcases has x hxs with ⟨px, hpx, hsub, hle⟩
          refine ⟨px, hpx, fun o ho => List.mem_append_right _ (hsub o ho), ?_⟩
          have h1 := of_add_le_add F.O (listBNormSum_nonneg (A := O) pa) hle
          rw [F.O.zero_add] at h1
          exact h1

private theorem tensor_inherits_asymp_iso {F : StarField}
    (O A0 A : UnitalNormedStarAlg F)
    (T0 : TensorProductAlg O A0.toNormedStarAlg)
    (hD : T0.D = A.toNormedStarAlg)
    (hasympO : HasAsympCentralIsometries O) :
    HasAsympCentralIsometries A := by
  cases A with
  | mk D one one_mul mul_one star_one norm_one =>
      cases T0 with
      | mk D' pure lmul rmul pure_norm_le dense_tensors lmul_pure rmul_pure lmul_zero lmul_one
           rmul_one lmul_add rmul_add lmul_neg rmul_neg lmul_mul rmul_mul lmul_rmul_comm
           lmul_norm_le rmul_norm_le lmul_star_mul mul_lmul lmul_mul_left mul_rmul_right
           pure_sub_left hasApproxUnit =>
          dsimp only at hD
          cases hD
          let T0 : TensorProductAlg O A0.toNormedStarAlg :=
            ⟨D, pure, lmul, rmul, pure_norm_le, dense_tensors, lmul_pure, rmul_pure, lmul_zero,
             lmul_one, rmul_one, lmul_add, rmul_add, lmul_neg, rmul_neg, lmul_mul, rmul_mul,
             lmul_rmul_comm, lmul_norm_le, rmul_norm_le, lmul_star_mul, mul_lmul, lmul_mul_left,
             mul_rmul_right, pure_sub_left, hasApproxUnit⟩
          intro l eps heps
          rcases of_half_exists F.O heps with ⟨e2, he2, he22⟩
          rcases of_half_exists F.O he2 with ⟨e4, he4, he44⟩
          rcases approx_list_tensors T0 e4 he4 l with ⟨lO, M, hM, happrox⟩
          rcases of_div_bound F.O hM he2 with ⟨eta, heta, heta_lt⟩
          rcases hasympO lO eta heta with ⟨s1, s2, hs1, hs2, hs12, hn1, hn2, hcommO⟩
          let t1 := lmul s1 one
          let t2 := lmul s2 one
          have ht_iso : ∀ s : O.V, O.mul (O.star s) s = O.one →
              D.mul (D.star (lmul s one)) (lmul s one) = one := by
            intro s hs
            rw [lmul_star_mul, ← lmul_mul, hs, lmul_one, star_one, one_mul]
          have ht12 : D.mul (D.star t1) t2 = D.zero := by
            show D.mul (D.star (lmul s1 one)) (lmul s2 one) = D.zero
            rw [lmul_star_mul, ← lmul_mul, hs12, lmul_zero, nsa_mul_zero]
          have htn : ∀ s : O.V, F.O.le (O.norm s) F.O.one → F.O.le (D.norm (lmul s one)) F.O.one := by
            intro s hs
            have h1 := lmul_norm_le s one
            rw [norm_one, of_mul_one] at h1
            exact F.O.le_trans _ _ _ h1 hs
          have hcomm_t : ∀ s : O.V, F.O.le (O.norm s) F.O.one →
              (∀ o : O.V, o ∈ lO →
                ofLt F.O (O.norm (nsaSub O.toNormedStarAlg (O.mul s o) (O.mul o s))) eta) →
              ∀ a : D.V, a ∈ l →
                ofLt F.O (D.norm (nsaSub D (D.mul (lmul s one) a) (D.mul a (lmul s one)))) eps := by
            intro s hsn hsc a ha
            rw [lmul_mul_left, one_mul, mul_lmul, mul_one]
            rcases happrox a ha with ⟨pa, hpa, hsub, hMle⟩
            let a0 := sumPure pure pa
            have h1 := nsa_norm_sub_triangle D (lmul s a) (lmul s a0) (rmul s a)
            have h2 := nsa_norm_sub_triangle D (lmul s a0) (rmul s a0) (rmul s a)
            have hA : ofLt F.O (D.norm (nsaSub D (lmul s a) (lmul s a0))) e4 := by
              rw [← lmul_sub T0]
              have hm := lmul_norm_le s (nsaSub D a a0)
              have hle := of_mul_le_mul_of_nonneg_right F.O hsn (D.norm_nonneg (nsaSub D a a0))
              rw [F.O.one_mul] at hle
              exact of_lt_of_le_of_lt F.O (F.O.le_trans _ _ _ hm hle) hpa
            have hB : ofLt F.O (D.norm (nsaSub D (lmul s a0) (rmul s a0))) e2 := by
              have hb := lmul_rmul_sumPure_bound T0 s eta heta.1 pa (fun o ho => (hsc o (hsub o ho)).1)
              have hle := of_mul_le_mul_of_nonneg_right F.O hMle heta.1
              exact of_lt_of_le_of_lt F.O (F.O.le_trans _ _ _ hb hle) heta_lt
            have hC : ofLt F.O (D.norm (nsaSub D (rmul s a0) (rmul s a))) e4 := by
              rw [nsa_norm_sub_symm, ← rmul_sub T0]
              have hm := rmul_norm_le s (nsaSub D a a0)
              have hle := of_mul_le_mul_of_nonneg_right F.O hsn (D.norm_nonneg (nsaSub D a a0))
              rw [F.O.one_mul] at hle
              exact of_lt_of_le_of_lt F.O (F.O.le_trans _ _ _ hm hle) hpa
            have h2' := of_lt_of_le_of_lt F.O h2 (of_add_lt_add F.O hB hC)
            have h1' := of_lt_of_le_of_lt F.O h1 (of_add_lt_add F.O hA h2')
            have hsum : F.O.add e4 (F.O.add e2 e4) = eps := by
              rw [F.O.add_comm e2 e4, ← F.O.add_assoc, he44, he22]
            rw [hsum] at h1'
            exact h1'
          refine ⟨t1, t2, ht_iso s1 hs1, ht_iso s2 hs2, ht12, htn s1 hn1, htn s2 hn2, ?_⟩
          intro a ha
          exact ⟨hcomm_t s1 hn1 (fun o ho => (hcommO o ho).1) a ha,
                 hcomm_t s2 hn2 (fun o ho => (hcommO o ho).2) a ha⟩

/-! ## Section 6: Part (5) — Constructive Non-Simple Purely Infinite Witness -/

/-! ### 6.1 Constructive Quotient Rationals and Max Norm -/

private structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

private def qEq (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private theorem qEq_refl (a : QRaw) : qEq a a := rfl

private theorem qEq_symm {a b : QRaw} (h : qEq a b) : qEq b a := h.symm

private theorem qEq_trans {a b c : QRaw} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  unfold qEq at hab hbc ⊢
  have hb_ne : (b.den : Int) ≠ 0 := by
    have := b.den_pos
    omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = b.num * (a.den : Int) * (c.den : Int) := by rw [hab]
  have h2 : c.num * (a.den : Int) * (b.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
    calc c.num * (a.den : Int) * (b.den : Int)
        = c.num * (b.den : Int) * (a.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = b.num * (c.den : Int) * (a.den : Int) := by rw [← hbc]
      _ = b.num * (a.den : Int) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb_ne (h1.trans h2.symm)

private def qSetoid : Setoid QRaw where
  r := qEq
  iseqv := ⟨qEq_refl, qEq_symm, qEq_trans⟩

private def Q : Type := Quotient qSetoid

private def qMk (num : Int) (den : Nat) (h : 0 < den) : Q :=
  Quotient.mk qSetoid ⟨num, den, h⟩

private def qZero : Q := qMk 0 1 (by decide)
private def qOne : Q := qMk 1 1 (by decide)

private def qAddRaw (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def qNegRaw (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

private def qMulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def qInvRaw (a : QRaw) : QRaw :=
  if h : a.num = 0 then ⟨0, 1, by decide⟩
  else if hpos : 0 < a.num then
    ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else
    ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

private def qAbsRaw (a : QRaw) : QRaw :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

private def qLeRaw (a b : QRaw) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private def qLeDecRaw (a b : QRaw) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

private theorem int_mul_le_mul_of_pos_right {x y z : Int} (h : x ≤ y) (hz : 0 < z) :
    x * z ≤ y * z := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hz)

private theorem int_le_of_mul_le_mul_pos_right {x y z : Int} (h : x * z ≤ y * z) (hz : 0 < z) :
    x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · exfalso
    have hyx : y < x := Int.lt_of_not_ge hxy
    have hmul : y * z < x * z := Int.mul_lt_mul_of_pos_right hyx hz
    omega

private theorem qAdd_resp {a1 a2 b1 b2 : QRaw} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qAddRaw a1 b1) (qAddRaw a2 b2) := by
  unfold qEq at ha hb; unfold qEq qAddRaw
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (b1.den : Int),
                Int.mul_comm (b1.den : Int) (a2.den : Int), Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int),
                ← Int.mul_assoc (a1.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
                ← Int.mul_assoc (a1.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int),
                ← Int.mul_assoc (b1.den : Int), Int.mul_comm (b1.den : Int) (a2.den : Int),
                Int.mul_assoc (a2.den : Int), Int.mul_comm (b1.den : Int) (a1.den : Int), ← Int.mul_assoc]
  rw [h1, h2]

private theorem qNeg_resp {a1 a2 : QRaw} (ha : qEq a1 a2) : qEq (qNegRaw a1) (qNegRaw a2) := by
  unfold qEq at ha; unfold qEq qNegRaw
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem qMul_resp {a1 a2 b1 b2 : QRaw} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qMulRaw a1 b1) (qMulRaw a2 b2) := by
  unfold qEq at ha hb; unfold qEq qMulRaw
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc b1.num,
              Int.mul_comm b1.num (a2.den : Int), Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (a1.den : Int),
              Int.mul_comm (a1.den : Int) b2.num, Int.mul_assoc b2.num, ← Int.mul_assoc]

private theorem qInv_resp {a1 a2 : QRaw} (ha : qEq a1 a2) : qEq (qInvRaw a1) (qInvRaw a2) := by
  unfold qEq at ha
  have hd1 : (0 : Int) < (a1.den : Int) := Int.natCast_pos.mpr a1.den_pos
  have hd2 : (0 : Int) < (a2.den : Int) := Int.natCast_pos.mpr a2.den_pos
  unfold qEq qInvRaw
  by_cases h1 : a1.num = 0
  · by_cases h2 : a2.num = 0
    · simp only [h1, h2, ↓reduceDIte]
    · exfalso
      rw [h1, Int.zero_mul] at ha
      have hne : (a1.den : Int) ≠ 0 := by omega
      exact h2 (Int.eq_of_mul_eq_mul_right hne (ha.symm.trans (Int.zero_mul _).symm))
  · by_cases h2 : a2.num = 0
    · exfalso
      rw [h2, Int.zero_mul] at ha
      have hne : (a2.den : Int) ≠ 0 := by omega
      exact h1 (Int.eq_of_mul_eq_mul_right hne (ha.trans (Int.zero_mul _).symm))
    · simp only [h1, h2, ↓reduceDIte]
      split <;> rename_i hp1 <;> split <;> rename_i hp2
      · have he1 : (a1.num.natAbs : Int) = a1.num := by omega
        have he2 : (a2.num.natAbs : Int) = a2.num := by omega
        dsimp only
        rw [he1, he2, Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int)]
        exact ha.symm
      · exfalso
        have hlt : a2.num < 0 := by omega
        have hpos : 0 < a1.num * (a2.den : Int) := Int.mul_pos hp1 hd2
        have hneg : a2.num * (a1.den : Int) < 0 := Int.mul_neg_of_neg_of_pos hlt hd1
        omega
      · exfalso
        have hlt : a1.num < 0 := by omega
        have hpos : 0 < a2.num * (a1.den : Int) := Int.mul_pos hp2 hd1
        have hneg : a1.num * (a2.den : Int) < 0 := Int.mul_neg_of_neg_of_pos hlt hd2
        omega
      · have he1 : (a1.num.natAbs : Int) = -a1.num := by omega
        have he2 : (a2.num.natAbs : Int) = -a2.num := by omega
        dsimp only
        rw [he1, he2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
            Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int)]
        exact ha.symm

private theorem qAbs_resp {a1 a2 : QRaw} (ha : qEq a1 a2) : qEq (qAbsRaw a1) (qAbsRaw a2) := by
  unfold qEq at ha; unfold qEq qAbsRaw
  have h1 : (a1.num * (a2.den : Int)).natAbs = (a2.num * (a1.den : Int)).natAbs := congrArg Int.natAbs ha
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  have h2 := congrArg (fun n : Nat => (n : Int)) h1
  simpa only [Int.natCast_mul] using h2

private theorem qLe_resp {a1 a2 b1 b2 : QRaw} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qLeRaw a1 b1 = qLeRaw a2 b2 := by
  apply propext
  unfold qEq at ha hb; unfold qLeRaw
  have hd1 : (0 : Int) < (a1.den : Int) := Int.natCast_pos.mpr a1.den_pos
  have hd2 : (0 : Int) < (a2.den : Int) := Int.natCast_pos.mpr a2.den_pos
  have he1 : (0 : Int) < (b1.den : Int) := Int.natCast_pos.mpr b1.den_pos
  have he2 : (0 : Int) < (b2.den : Int) := Int.natCast_pos.mpr b2.den_pos
  have hprod1 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos hd2 he2
  have hprod2 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos hd1 he1
  constructor
  · intro h
    have hm := int_mul_le_mul_of_pos_right h hprod1
    have hl : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
        a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
      calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (b1.den : Int),
                  Int.mul_comm (b1.den : Int) (a2.den : Int), Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
        _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
        _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int),
                  ← Int.mul_assoc (a1.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                  Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
    have hr : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
        b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
      calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
                  ← Int.mul_assoc (a1.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                  Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
        _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
        _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int),
                  ← Int.mul_assoc (b1.den : Int), Int.mul_comm (b1.den : Int) (a2.den : Int),
                  Int.mul_assoc (a2.den : Int), Int.mul_comm (b1.den : Int) (a1.den : Int), ← Int.mul_assoc]
    rw [hl, hr] at hm
    exact int_le_of_mul_le_mul_pos_right hm hprod2
  · intro h
    have hm := int_mul_le_mul_of_pos_right h hprod2
    have hl : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
        a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by
      calc a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int))
          = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (b2.den : Int),
                  Int.mul_comm (b2.den : Int) (a1.den : Int), Int.mul_assoc (a1.den : Int),
                  Int.mul_comm (b2.den : Int) (b1.den : Int), ← Int.mul_assoc]
        _ = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [← ha]
        _ = a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (a2.den : Int),
                  Int.mul_comm (a2.den : Int) (b1.den : Int), Int.mul_assoc (b1.den : Int), ← Int.mul_assoc]
    have hr : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
        b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by
      calc b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int))
          = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a1.den : Int) (b1.den : Int),
                  ← Int.mul_assoc (a2.den : Int), Int.mul_comm (a2.den : Int) (b1.den : Int),
                  Int.mul_assoc (b1.den : Int), Int.mul_comm (a2.den : Int) (a1.den : Int), ← Int.mul_assoc]
        _ = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [← hb]
        _ = b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (b2.den : Int),
                  Int.mul_comm (b2.den : Int) (a1.den : Int), Int.mul_assoc (a1.den : Int),
                  Int.mul_comm (b2.den : Int) (a2.den : Int), ← Int.mul_assoc]
    rw [hl, hr] at hm
    exact int_le_of_mul_le_mul_pos_right hm hprod1

private theorem qLeDec_resp {a1 a2 b1 b2 : QRaw} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qLeDecRaw a1 b1 = qLeDecRaw a2 b2 := by
  have h := qLe_resp ha hb
  unfold qLeRaw at h; unfold qLeDecRaw
  cases h1 : decide (a1.num * (b1.den : Int) ≤ b1.num * (a1.den : Int)) <;>
  cases h2 : decide (a2.num * (b2.den : Int) ≤ b2.num * (a2.den : Int))
  · rfl
  · exfalso
    have hp2 : a2.num * (b2.den : Int) ≤ b2.num * (a2.den : Int) := of_decide_eq_true h2
    have hp1 : a1.num * (b1.den : Int) ≤ b1.num * (a1.den : Int) := h.mpr hp2
    rw [decide_eq_true hp1] at h1; cases h1
  · exfalso
    have hp1 : a1.num * (b1.den : Int) ≤ b1.num * (a1.den : Int) := of_decide_eq_true h1
    have hp2 : a2.num * (b2.den : Int) ≤ b2.num * (a2.den : Int) := h.mp hp1
    rw [decide_eq_true hp2] at h2; cases h2
  · rfl

private def qAdd : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qAddRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (qAdd_resp ha hb))

private def qNeg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (qNegRaw a))
    (fun _ _ ha => Quotient.sound (qNeg_resp ha))

private def qMul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qMulRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (qMul_resp ha hb))

private def qInv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (qInvRaw a))
    (fun _ _ ha => Quotient.sound (qInv_resp ha))

private def qAbs : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (qAbsRaw a))
    (fun _ _ ha => Quotient.sound (qAbs_resp ha))

private def qLe : Q → Q → Prop :=
  Quotient.lift₂ qLeRaw (fun _ _ _ _ ha hb => qLe_resp ha hb)

private def qLeDec : Q → Q → Bool :=
  Quotient.lift₂ qLeDecRaw (fun _ _ _ _ ha hb => qLeDec_resp ha hb)

private theorem qLeDec_iff (a b : Q) : qLeDec a b = true ↔ qLe a b := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  show decide (x.num * (y.den : Int) ≤ y.num * (x.den : Int)) = true ↔
       x.num * (y.den : Int) ≤ y.num * (x.den : Int)
  exact decide_eq_true_iff

private def qMax (a b : Q) : Q :=
  if qLeDec a b then b else a

private def ratOrderedField : OrderedField where
  R := Q
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  zero_ne_one := by
    intro h
    have heq : (0 : Int) * (1 : Nat) = (1 : Int) * (1 : Nat) := Quotient.exact h
    omega
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => by
    apply Quotient.sound
    show qEq (qAddRaw (qAddRaw x y) z) (qAddRaw x (qAddRaw y z))
    unfold qEq qAddRaw
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : x.num * (y.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
        x.num * ((y.den : Int) * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
      rw [Int.mul_assoc x.num, Int.mul_assoc (x.den : Int)]
    have h2 : y.num * (x.den : Int) * (z.den : Int) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
        y.num * (z.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
      rw [Int.mul_assoc y.num, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc y.num,
          Int.mul_assoc (x.den : Int)]
    have h3 : z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) =
        z.num * (y.den : Int) * (x.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
      have ha : z.num * ((x.den : Int) * (y.den : Int)) = z.num * (y.den : Int) * (x.den : Int) := by
        rw [Int.mul_comm (x.den : Int) (y.den : Int), Int.mul_assoc]
      have hb : (x.den : Int) * ((y.den : Int) * (z.den : Int)) = (x.den : Int) * (y.den : Int) * (z.den : Int) := by
        rw [Int.mul_assoc]
      rw [ha, hb]
    rw [h1, h2, h3, Int.add_assoc])
  zero_add := fun a => Quotient.inductionOn a (fun x => by
    apply Quotient.sound
    show qEq (qAddRaw ⟨0, 1, by decide⟩ x) x
    unfold qEq qAddRaw
    simp only [Int.zero_mul, Int.zero_add, Int.natCast_one, Int.mul_one, Nat.one_mul])
  add_comm := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    apply Quotient.sound
    show qEq (qAddRaw x y) (qAddRaw y x)
    unfold qEq qAddRaw
    dsimp only
    rw [Int.add_comm, Nat.mul_comm])
  add_left_neg := fun a => Quotient.inductionOn a (fun x => by
    apply Quotient.sound
    show qEq (qAddRaw (qNegRaw x) x) ⟨0, 1, by decide⟩
    unfold qEq qAddRaw qNegRaw
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul])
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => by
    apply Quotient.sound
    show (x.num * y.num) * z.num * ((x.den * (y.den * z.den) : Nat) : Int) =
         x.num * (y.num * z.num) * (((x.den * y.den) * z.den : Nat) : Int)
    rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc x.den y.den z.den])
  one_mul := fun a => Quotient.inductionOn a (fun x => by
    apply Quotient.sound
    show qEq (qMulRaw ⟨1, 1, by decide⟩ x) x
    unfold qEq qMulRaw
    simp only [Int.one_mul, Nat.one_mul])
  mul_comm := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    apply Quotient.sound
    show x.num * y.num * ((y.den * x.den : Nat) : Int) =
         y.num * x.num * ((x.den * y.den : Nat) : Int)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den])
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => by
    apply Quotient.sound
    show qEq (qMulRaw x (qAddRaw y z)) (qAddRaw (qMulRaw x y) (qMulRaw x z))
    unfold qEq qMulRaw qAddRaw
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have h1 : x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
        x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      have ha : x.num * (y.num * (z.den : Int)) = x.num * y.num * (z.den : Int) := (Int.mul_assoc _ _ _).symm
      rw [ha]
      calc x.num * y.num * (z.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
          = x.num * y.num * ((z.den : Int) * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * (z.den : Int))) := by
              rw [Int.mul_assoc (x.num * y.num), Int.mul_assoc (z.den : Int)]
        _ = x.num * y.num * (((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
              congr 1
              rw [Int.mul_comm (z.den : Int) ((x.den : Int) * (y.den : Int)),
                  Int.mul_comm ((x.den : Int) * (y.den : Int) * (z.den : Int)) ((x.den : Int) * (z.den : Int)),
                  Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]
        _ = x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
              rw [← Int.mul_assoc]
    have h2 : x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
        x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      have ha : x.num * (z.num * (y.den : Int)) = x.num * z.num * (y.den : Int) := (Int.mul_assoc _ _ _).symm
      rw [ha]
      calc x.num * z.num * (y.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
          = x.num * z.num * ((y.den : Int) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))) := by
              rw [Int.mul_assoc]
        _ = x.num * z.num * (((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int)))) := by
              congr 1
              rw [← Int.mul_assoc (y.den : Int), Int.mul_comm (y.den : Int) ((x.den : Int) * (y.den : Int)),
                  Int.mul_assoc ((x.den : Int) * (y.den : Int)),
                  Int.mul_comm (y.den : Int) ((x.den : Int) * (z.den : Int)),
                  Int.mul_assoc (x.den : Int) (z.den : Int) (y.den : Int),
                  Int.mul_comm (z.den : Int) (y.den : Int)]
        _ = x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
              rw [← Int.mul_assoc]
    rw [h1, h2])
  mul_inv_cancel := fun a => Quotient.inductionOn a (fun x hx => by
    have hne : x.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      show qEq x ⟨0, 1, by decide⟩
      unfold qEq
      rw [h0, Int.zero_mul, Int.zero_mul]
    apply Quotient.sound
    show qEq (qMulRaw x (qInvRaw x)) ⟨1, 1, by decide⟩
    unfold qEq qMulRaw qInvRaw
    simp only [hne, ↓reduceDIte]
    split <;> rename_i hpos
    · have he : (x.num.natAbs : Int) = x.num := by omega
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, he, Int.mul_comm]
    · have he : (x.num.natAbs : Int) = -x.num := by omega
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, he,
                 Int.mul_neg, Int.mul_comm])
  le_refl := fun a => Quotient.inductionOn a (fun x => Int.le_refl _)
  le_trans := fun a b c => Quotient.inductionOn₃ a b c (fun x y z hxy hyz => by
    show x.num * (z.den : Int) ≤ z.num * (x.den : Int)
    have hxy' : x.num * (y.den : Int) ≤ y.num * (x.den : Int) := hxy
    have hyz' : y.num * (z.den : Int) ≤ z.num * (y.den : Int) := hyz
    have hx : (0 : Int) < (x.den : Int) := Int.natCast_pos.mpr x.den_pos
    have hy : (0 : Int) < (y.den : Int) := Int.natCast_pos.mpr y.den_pos
    have hz : (0 : Int) < (z.den : Int) := Int.natCast_pos.mpr z.den_pos
    have h1 := int_mul_le_mul_of_pos_right hxy' hz
    have h2 := int_mul_le_mul_of_pos_right hyz' hx
    have he1 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
    have h3 : x.num * (y.den : Int) * (z.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
      Int.le_trans h1 (he1 ▸ h2)
    have hl : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
    have hr : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
    rw [hl, hr] at h3
    exact int_le_of_mul_le_mul_pos_right h3 hy)
  le_antisymm := fun a b => Quotient.inductionOn₂ a b (fun x y hxy hyx => by
    apply Quotient.sound
    show x.num * (y.den : Int) = y.num * (x.den : Int)
    have h1 : x.num * (y.den : Int) ≤ y.num * (x.den : Int) := hxy
    have h2 : y.num * (x.den : Int) ≤ x.num * (y.den : Int) := hyx
    omega)
  le_total := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    show x.num * (y.den : Int) ≤ y.num * (x.den : Int) ∨ y.num * (x.den : Int) ≤ x.num * (y.den : Int)
    omega)
  add_le_add_left := fun a b c => Quotient.inductionOn₃ a b c (fun x y z hab => by
    show (z.num * (x.den : Int) + x.num * (z.den : Int)) * ((z.den * y.den : Nat) : Int) ≤
         (z.num * (y.den : Int) + y.num * (z.den : Int)) * ((z.den * x.den : Nat) : Int)
    have hab' : x.num * (y.den : Int) ≤ y.num * (x.den : Int) := hab
    have hz : (0 : Int) < (z.den : Int) * (z.den : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr z.den_pos) (Int.natCast_pos.mpr z.den_pos)
    have hm := int_mul_le_mul_of_pos_right hab' hz
    simp only [Int.natCast_mul, Int.add_mul]
    have he1 : z.num * (x.den : Int) * ((z.den : Int) * (y.den : Int)) =
        z.num * (y.den : Int) * ((z.den : Int) * (x.den : Int)) := by
      rw [Int.mul_assoc z.num, Int.mul_assoc z.num,
          ← Int.mul_assoc (x.den : Int), Int.mul_comm (x.den : Int) (z.den : Int),
          Int.mul_assoc (z.den : Int), Int.mul_comm (x.den : Int) (y.den : Int),
          ← Int.mul_assoc (z.den : Int), Int.mul_comm (z.den : Int) (y.den : Int),
          Int.mul_assoc (y.den : Int)]
    have he2 : x.num * (z.den : Int) * ((z.den : Int) * (y.den : Int)) =
        x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) := by
      rw [Int.mul_assoc x.num, Int.mul_assoc x.num,
          ← Int.mul_assoc (z.den : Int), Int.mul_comm ((z.den : Int) * (z.den : Int)) (y.den : Int)]
    have he3 : y.num * (z.den : Int) * ((z.den : Int) * (x.den : Int)) =
        y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) := by
      rw [Int.mul_assoc y.num, Int.mul_assoc y.num,
          ← Int.mul_assoc (z.den : Int), Int.mul_comm ((z.den : Int) * (z.den : Int)) (x.den : Int)]
    rw [he1, he2, he3]
    exact Int.add_le_add_left hm _)
  mul_nonneg := fun a b => Quotient.inductionOn₂ a b (fun x y ha hb => by
    show (0 : Int) * ((x.den * y.den : Nat) : Int) ≤ x.num * y.num * (1 : Nat)
    have ha' : (0 : Int) * (x.den : Int) ≤ x.num * (1 : Nat) := ha
    have hb' : (0 : Int) * (y.den : Int) ≤ y.num * (1 : Nat) := hb
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at ha' hb' ⊢
    exact Int.mul_nonneg ha' hb')

private def ratStarField : StarField where
  O := ratOrderedField
  K := Q
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  conj := id
  abs := qAbs
  zero_ne_one := ratOrderedField.zero_ne_one
  add_assoc := ratOrderedField.add_assoc
  zero_add := ratOrderedField.zero_add
  add_comm := ratOrderedField.add_comm
  add_left_neg := ratOrderedField.add_left_neg
  mul_assoc := ratOrderedField.mul_assoc
  one_mul := ratOrderedField.one_mul
  mul_comm := ratOrderedField.mul_comm
  left_distrib := ratOrderedField.left_distrib
  mul_eq_zero := fun a b h => of_mul_eq_zero ratOrderedField h
  conj_zero := rfl
  conj_one := rfl
  conj_add := fun _ _ => rfl
  conj_mul := fun _ _ => rfl
  conj_conj := fun _ => rfl
  abs_nonneg := fun a => Quotient.inductionOn a (fun x => by
    show (0 : Int) * (x.den : Int) ≤ (x.num.natAbs : Int) * (1 : Nat)
    omega)
  abs_zero := rfl
  abs_one := rfl
  abs_eq_zero := fun a => Quotient.inductionOn a (fun x h => by
    have heq : (x.num.natAbs : Int) * (1 : Nat) = (0 : Int) * (x.den : Int) := Quotient.exact h
    apply Quotient.sound
    show x.num * (1 : Nat) = (0 : Int) * (x.den : Int)
    omega)
  abs_add_le := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    show ((x.num * (y.den : Int) + y.num * (x.den : Int)).natAbs : Int) * ((x.den * y.den : Nat) : Int) ≤
         ((x.num.natAbs : Int) * (y.den : Int) + (y.num.natAbs : Int) * (x.den : Int)) * ((x.den * y.den : Nat) : Int)
    have hden : (0 : Int) < ((x.den * y.den : Nat) : Int) := Int.natCast_pos.mpr (Nat.mul_pos x.den_pos y.den_pos)
    apply int_mul_le_mul_of_pos_right _ hden
    have hx : (0 : Int) ≤ (x.den : Int) := Int.natCast_nonneg _
    have hy : (0 : Int) ≤ (y.den : Int) := Int.natCast_nonneg _
    have h1 : x.num * (y.den : Int) ≤ (x.num.natAbs : Int) * (y.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hy
    have h2 : -(x.num * (y.den : Int)) ≤ (x.num.natAbs : Int) * (y.den : Int) := by
      rw [← Int.neg_mul]
      exact Int.mul_le_mul_of_nonneg_right (by omega) hy
    have h3 : y.num * (x.den : Int) ≤ (y.num.natAbs : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hx
    have h4 : -(y.num * (x.den : Int)) ≤ (y.num.natAbs : Int) * (x.den : Int) := by
      rw [← Int.neg_mul]
      exact Int.mul_le_mul_of_nonneg_right (by omega) hx
    omega)
  abs_mul := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    apply Quotient.sound
    show qEq (qAbsRaw (qMulRaw x y)) (qMulRaw (qAbsRaw x) (qAbsRaw y))
    unfold qEq qAbsRaw qMulRaw
    rw [Int.natAbs_mul, Int.natCast_mul])
  abs_conj := fun _ => rfl


private theorem qAdd_assoc (a b c : Q) : qAdd (qAdd a b) c = qAdd a (qAdd b c) := ratOrderedField.add_assoc a b c
private theorem qZero_add (a : Q) : qAdd qZero a = a := ratOrderedField.zero_add a
private theorem qAdd_zero (a : Q) : qAdd a qZero = a := of_add_zero ratOrderedField a
private theorem qAdd_comm (a b : Q) : qAdd a b = qAdd b a := ratOrderedField.add_comm a b
private theorem qAdd_left_neg (a : Q) : qAdd (qNeg a) a = qZero := ratOrderedField.add_left_neg a
private theorem qAdd_right_neg (a : Q) : qAdd a (qNeg a) = qZero := of_add_right_neg ratOrderedField a
private theorem qNeg_zero : qNeg qZero = qZero := of_neg_zero ratOrderedField
private theorem qNeg_neg (a : Q) : qNeg (qNeg a) = a := of_neg_neg ratOrderedField a
private theorem qNeg_add (a b : Q) : qNeg (qAdd a b) = qAdd (qNeg a) (qNeg b) := of_neg_add ratOrderedField a b
private theorem qMul_assoc (a b c : Q) : qMul (qMul a b) c = qMul a (qMul b c) := ratOrderedField.mul_assoc a b c
private theorem qOne_mul (a : Q) : qMul qOne a = a := ratOrderedField.one_mul a
private theorem qMul_one (a : Q) : qMul a qOne = a := of_mul_one ratOrderedField a
private theorem qMul_comm (a b : Q) : qMul a b = qMul b a := ratOrderedField.mul_comm a b
private theorem qLeft_distrib (a b c : Q) : qMul a (qAdd b c) = qAdd (qMul a b) (qMul a c) := ratOrderedField.left_distrib a b c
private theorem qRight_distrib (a b c : Q) : qMul (qAdd a b) c = qAdd (qMul a c) (qMul b c) := of_right_distrib ratOrderedField a b c
private theorem qZero_mul (a : Q) : qMul qZero a = qZero := of_zero_mul ratOrderedField a
private theorem qMul_zero (a : Q) : qMul a qZero = qZero := of_mul_zero ratOrderedField a
private theorem qMul_neg (a b : Q) : qMul a (qNeg b) = qNeg (qMul a b) := of_mul_neg ratOrderedField a b
private theorem qAbs_zero : qAbs qZero = qZero := rfl
private theorem qAbs_neg (a : Q) : qAbs (qNeg a) = qAbs a := sf_abs_neg ratStarField a
private theorem qAbs_mul (a b : Q) : qAbs (qMul a b) = qMul (qAbs a) (qAbs b) := ratStarField.abs_mul a b
private theorem qAbs_nonneg (a : Q) : qLe qZero (qAbs a) := ratStarField.abs_nonneg a
private theorem qAbs_add_le (a b : Q) : qLe (qAbs (qAdd a b)) (qAdd (qAbs a) (qAbs b)) := ratStarField.abs_add_le a b
private theorem qAbs_eq_zero (a : Q) : qAbs a = qZero → a = qZero := ratStarField.abs_eq_zero a
private theorem qLe_refl (a : Q) : qLe a a := ratOrderedField.le_refl a
private theorem qLe_trans {a b c : Q} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := ratOrderedField.le_trans a b c h1 h2
private theorem qLe_antisymm {a b : Q} (h1 : qLe a b) (h2 : qLe b a) : a = b := ratOrderedField.le_antisymm a b h1 h2
private theorem qAdd_le_add {a b c d : Q} (h1 : qLe a b) (h2 : qLe c d) : qLe (qAdd a c) (qAdd b d) := of_add_le_add ratOrderedField h1 h2
private theorem qAdd_le_add_left {a b : Q} (c : Q) (h : qLe a b) : qLe (qAdd c a) (qAdd c b) := ratOrderedField.add_le_add_left a b c h
private theorem qMul_nonneg {a b : Q} (ha : qLe qZero a) (hb : qLe qZero b) : qLe qZero (qMul a b) := ratOrderedField.mul_nonneg a b ha hb
private theorem qMul_le_mul_of_nonneg_left {a b c : Q} (h : qLe a b) (hc : qLe qZero c) : qLe (qMul c a) (qMul c b) := of_mul_le_mul_of_nonneg_left ratOrderedField h hc
private theorem qMul_le_mul_of_nonneg_right {a b c : Q} (h : qLe a b) (hc : qLe qZero c) : qLe (qMul a c) (qMul b c) := of_mul_le_mul_of_nonneg_right ratOrderedField h hc

private theorem qLe_max_left (a b : Q) : qLe a (qMax a b) := by
  unfold qMax
  cases h : qLeDec a b
  · exact qLe_refl a
  · exact (qLeDec_iff a b).mp h

private theorem qLe_max_right (a b : Q) : qLe b (qMax a b) := by
  unfold qMax
  cases h : qLeDec a b
  · rcases ratOrderedField.le_total a b with hab | hba
    · exfalso; rw [(qLeDec_iff a b).mpr hab] at h; cases h
    · exact hba
  · exact qLe_refl b

private theorem qMax_le {a b c : Q} (ha : qLe a c) (hb : qLe b c) : qLe (qMax a b) c := by
  unfold qMax
  cases qLeDec a b
  · exact ha
  · exact hb

private theorem qMax_self (a : Q) : qMax a a = a := by
  unfold qMax
  cases qLeDec a a <;> rfl

private theorem qMax_nonneg {a b : Q} (ha : qLe qZero a) : qLe qZero (qMax a b) :=
  qLe_trans ha (qLe_max_left a b)

private theorem qMax_eq_zero {a b : Q} (ha : qLe qZero a) (hb : qLe qZero b) (h : qMax a b = qZero) :
    a = qZero ∧ b = qZero := by
  have ha' : qLe a qZero := h ▸ qLe_max_left a b
  have hb' : qLe b qZero := h ▸ qLe_max_right a b
  exact ⟨qLe_antisymm ha' ha, qLe_antisymm hb' hb⟩

private theorem qMax_add_le (a1 a2 b1 b2 : Q) :
    qLe (qMax (qAdd a1 b1) (qAdd a2 b2)) (qAdd (qMax a1 a2) (qMax b1 b2)) :=
  qMax_le
    (qAdd_le_add (qLe_max_left a1 a2) (qLe_max_left b1 b2))
    (qAdd_le_add (qLe_max_right a1 a2) (qLe_max_right b1 b2))

private theorem qMax_mul_left {c : Q} (hc : qLe qZero c) (a b : Q) :
    qMax (qMul c a) (qMul c b) = qMul c (qMax a b) := by
  apply ratOrderedField.le_antisymm
  · exact qMax_le
      (qMul_le_mul_of_nonneg_left (qLe_max_left a b) hc)
      (qMul_le_mul_of_nonneg_left (qLe_max_right a b) hc)
  · unfold qMax
    cases h : qLeDec a b
    · exact qLe_max_left (qMul c a) (qMul c b)
    · exact qLe_max_right (qMul c a) (qMul c b)

private theorem qMax_mul_le {a1 a2 b1 b2 : Q} (ha1 : qLe qZero a1) (ha2 : qLe qZero a2)
    (hb1 : qLe qZero b1) (_hb2 : qLe qZero b2) :
    qLe (qMax (qMul a1 b1) (qMul a2 b2)) (qMul (qMax a1 a2) (qMax b1 b2)) := by
  have hmb : qLe qZero (qMax b1 b2) := qMax_nonneg hb1
  apply qMax_le
  · have h1 := qMul_le_mul_of_nonneg_left (qLe_max_left b1 b2) ha1
    have h2 := qMul_le_mul_of_nonneg_right (qLe_max_left a1 a2) hmb
    exact qLe_trans h1 h2
  · have h1 := qMul_le_mul_of_nonneg_left (qLe_max_right b1 b2) ha2
    have h2 := qMul_le_mul_of_nonneg_right (qLe_max_right a1 a2) hmb
    exact qLe_trans h1 h2

/-! ### 6.2 Toeplitz-Cuntz Polycyclic Monoid and Infinite Tensor Product Basis -/

private structure TCMon where
  left : List Bool
  right : List Bool
  deriving DecidableEq

private def tcOne : TCMon := ⟨[], []⟩

private def tcStar (m : TCMon) : TCMon := ⟨m.right, m.left⟩

private theorem tcStar_tcStar (m : TCMon) : tcStar (tcStar m) = m := by
  cases m; rfl

/-- Compare two words by stripping their common prefix:
    `some (Sum.inl r)` means `u = v ++ r`, `some (Sum.inr r)` means `v = u ++ r`,
    `none` means they diverge. -/
private def stripPrefix : List Bool → List Bool → Option (Sum (List Bool) (List Bool))
  | [], v => some (Sum.inr v)
  | u, [] => some (Sum.inl u)
  | a :: u, b :: v => if a = b then stripPrefix u v else none


private def tcMul (m1 m2 : TCMon) : Option TCMon :=
  match stripPrefix m1.right m2.left with
  | some (Sum.inl r) => some ⟨m1.left, m2.right ++ r⟩
  | some (Sum.inr r) => some ⟨m1.left ++ r, m2.right⟩
  | none => none

private def tcMulOpt : Option TCMon → Option TCMon → Option TCMon
  | some m1, some m2 => tcMul m1 m2
  | _, _ => none

/-- Faithful partial action of the Toeplitz-Cuntz polycyclic monoid on binary words. -/
private def stripWord : List Bool → List Bool → Option (List Bool)
  | [], w => some w
  | _ :: _, [] => none
  | a :: v, b :: w => if a = b then stripWord v w else none

private theorem stripWord_append (v r : List Bool) : stripWord v (v ++ r) = some r := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.cons_append, stripWord, ↓reduceIte]; exact ih

private theorem stripWord_some_iff (v w r : List Bool) : stripWord v w = some r ↔ w = v ++ r := by
  induction v generalizing w with
  | nil =>
      simp only [stripWord, List.nil_append, Option.some.injEq]
  | cons a v ih =>
      cases w with
      | nil =>
          simp only [stripWord, List.cons_append, reduceCtorEq]
      | cons b w =>
          simp only [stripWord, List.cons_append]
          split <;> rename_i hab
          · subst hab
            rw [ih]
            exact ⟨fun h => by rw [h], fun h => by injection h⟩
          · constructor
            · intro h; cases h
            · intro h; injection h with h1 _; exact absurd h1.symm hab

private def tcAct (m : TCMon) (w : List Bool) : Option (List Bool) :=
  (stripWord m.right w).map (fun r => m.left ++ r)

private def tcActOpt (mo : Option TCMon) (w : List Bool) : Option (List Bool) :=
  mo.bind (fun m => tcAct m w)

private theorem stripPrefix_spec (v u : List Bool) :
    (∀ r, stripPrefix v u = some (Sum.inl r) → v = u ++ r) ∧
    (∀ r, stripPrefix v u = some (Sum.inr r) → u = v ++ r) ∧
    (stripPrefix v u = none → ∀ r1 r2, v ++ r1 ≠ u ++ r2) := by
  induction v generalizing u with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro r h; simp [stripPrefix] at h
      · intro r h; simp [stripPrefix] at h; rw [List.nil_append]; exact h
      · intro h; simp [stripPrefix] at h
  | cons a v ih =>
      cases u with
      | nil =>
          refine ⟨?_, ?_, ?_⟩
          · intro r h; simp [stripPrefix] at h; rw [List.nil_append]; exact h
          · intro r h; simp [stripPrefix] at h
          · intro h; simp [stripPrefix] at h
      | cons b u =>
          simp only [stripPrefix]
          split <;> rename_i hab
          · subst hab
            rcases ih u with ⟨hL, hR, hN⟩
            refine ⟨fun r h => by rw [hL r h]; rfl,
                    fun r h => by rw [hR r h]; rfl,
                    fun h r1 r2 heq => hN h r1 r2 (by injection heq)⟩
          · refine ⟨(fun r h => by cases h),
                    (fun r h => by cases h),
                    (fun _ r1 r2 heq => hab (by injection heq))⟩

private theorem tcAct_tcMul (m1 m2 : TCMon) (w : List Bool) :
    tcActOpt (tcMul m1 m2) w = (tcAct m2 w).bind (tcAct m1) := by
  unfold tcActOpt tcMul
  rcases stripPrefix_spec m1.right m2.left with ⟨hL, hR, hN⟩
  cases hsp : stripPrefix m1.right m2.left with
  | none =>
      dsimp only [Option.bind]
      unfold tcAct
      cases hsw : stripWord m2.right w with
      | none => rfl
      | some r2 =>
          dsimp only [Option.map, Option.bind]
          cases hsw1 : stripWord m1.right (m2.left ++ r2) with
          | none => rfl
          | some r1 =>
              exfalso
              have heq := (stripWord_some_iff m1.right (m2.left ++ r2) r1).mp hsw1
              exact hN hsp r1 r2 heq.symm
  | some s =>
      cases s with
      | inl r =>
          have hv : m1.right = m2.left ++ r := hL r hsp
          dsimp only [Option.bind]
          unfold tcAct
          cases hsw : stripWord m2.right w with
          | none =>
              dsimp only [Option.map, Option.bind]
              cases hsw' : stripWord (m2.right ++ r) w with
              | none => rfl
              | some r' =>
                  exfalso
                  have hw := (stripWord_some_iff (m2.right ++ r) w r').mp hsw'
                  rw [List.append_assoc] at hw
                  rw [(stripWord_some_iff m2.right w (r ++ r')).mpr hw] at hsw
                  cases hsw
          | some r2 =>
              have hw := (stripWord_some_iff m2.right w r2).mp hsw
              dsimp only [Option.map, Option.bind]
              rw [hv]
              cases hswr : stripWord r r2 with
              | none =>
                  have h1 : stripWord (m2.right ++ r) w = none := by
                    cases hc : stripWord (m2.right ++ r) w with
                    | none => rfl
                    | some r' =>
                        exfalso
                        have hw' := (stripWord_some_iff (m2.right ++ r) w r').mp hc
                        rw [hw, List.append_assoc] at hw'
                        have hr2 : r2 = r ++ r' := List.append_cancel_left hw'
                        rw [(stripWord_some_iff r r2 r').mpr hr2] at hswr
                        cases hswr
                  have h2 : stripWord (m2.left ++ r) (m2.left ++ r2) = none := by
                    cases hc : stripWord (m2.left ++ r) (m2.left ++ r2) with
                    | none => rfl
                    | some r' =>
                        exfalso
                        have h' := (stripWord_some_iff (m2.left ++ r) (m2.left ++ r2) r').mp hc
                        rw [List.append_assoc] at h'
                        have hr2 : r2 = r ++ r' := List.append_cancel_left h'
                        rw [(stripWord_some_iff r r2 r').mpr hr2] at hswr
                        cases hswr
                  rw [h1, h2]
              | some r' =>
                  have hr2 := (stripWord_some_iff r r2 r').mp hswr
                  have h1 : stripWord (m2.right ++ r) w = some r' :=
                    (stripWord_some_iff _ _ _).mpr (by rw [hw, hr2, List.append_assoc])
                  have h2 : stripWord (m2.left ++ r) (m2.left ++ r2) = some r' :=
                    (stripWord_some_iff _ _ _).mpr (by rw [hr2, List.append_assoc])
                  rw [h1, h2]
      | inr r =>
          have hu : m2.left = m1.right ++ r := hR r hsp
          dsimp only [Option.bind]
          unfold tcAct
          cases hsw : stripWord m2.right w with
          | none => rfl
          | some r2 =>
              dsimp only [Option.map, Option.bind]
              rw [hu, List.append_assoc m1.right r r2, stripWord_append]
              simp only [List.append_assoc]

private theorem tcActOpt_inj {m1 m2 : Option TCMon}
    (h : ∀ w, tcActOpt m1 w = tcActOpt m2 w) : m1 = m2 := by
  cases m1 with
  | none =>
      cases m2 with
      | none => rfl
      | some m2 =>
          have h0 := h m2.right
          unfold tcActOpt tcAct at h0
          dsimp only [Option.bind] at h0
          have hs : stripWord m2.right m2.right = some [] := by
            have := stripWord_append m2.right []
            rw [List.append_nil] at this
            exact this
          rw [hs] at h0
          cases h0
  | some m1 =>
      cases m2 with
      | none =>
          have h0 := h m1.right
          unfold tcActOpt tcAct at h0
          dsimp only [Option.bind] at h0
          have hs : stripWord m1.right m1.right = some [] := by
            have := stripWord_append m1.right []
            rw [List.append_nil] at this
            exact this
          rw [hs] at h0
          cases h0
      | some m2 =>
          have h1 := h m1.right
          have h2 := h m2.right
          unfold tcActOpt tcAct at h1 h2
          dsimp only [Option.bind] at h1 h2
          have hs1 : stripWord m1.right m1.right = some [] := by
            have := stripWord_append m1.right []; rw [List.append_nil] at this; exact this
          have hs2 : stripWord m2.right m2.right = some [] := by
            have := stripWord_append m2.right []; rw [List.append_nil] at this; exact this
          rw [hs1] at h1
          rw [hs2] at h2
          simp only [Option.map, List.append_nil] at h1 h2
          cases h12 : stripWord m2.right m1.right with
          | none => rw [h12] at h1; cases h1
          | some r1 =>
              cases h21 : stripWord m1.right m2.right with
              | none => rw [h21] at h2; cases h2
              | some r2 =>
                  have he1 := (stripWord_some_iff _ _ _).mp h12
                  have he2 := (stripWord_some_iff _ _ _).mp h21
                  have hlen : r1.length + r2.length = 0 := by
                    have hl1 := congrArg List.length he1
                    have hl2 := congrArg List.length he2
                    simp only [List.length_append] at hl1 hl2
                    omega
                  have hr1 : r1 = [] := List.eq_nil_of_length_eq_zero (by omega)
                  rw [hr1, List.append_nil] at he1
                  rw [h12, hr1] at h1
                  simp only [List.append_nil] at h1
                  have hleft : m1.left = m2.left := Option.some.inj h1
                  cases m1; cases m2
                  dsimp only at hleft he1
                  subst hleft; subst he1; rfl

private theorem tcMulOpt_assoc (a b c : Option TCMon) :
    tcMulOpt (tcMulOpt a b) c = tcMulOpt a (tcMulOpt b c) := by
  apply tcActOpt_inj
  intro w
  cases a with
  | none => rfl
  | some a =>
      cases b with
      | none => rfl
      | some b =>
          cases c with
          | none =>
              dsimp only [tcMulOpt]
              cases tcMul a b <;> rfl
          | some c =>
              dsimp only [tcMulOpt]
              cases hab : tcMul a b with
              | none =>
                  dsimp only [tcMulOpt, tcActOpt, Option.bind]
                  cases hbc : tcMul b c with
                  | none => rfl
                  | some bc =>
                      dsimp only [tcMulOpt]
                      have h1 := tcAct_tcMul a bc w
                      unfold tcActOpt Option.bind at h1
                      rw [h1]
                      have hbc' : tcAct bc w = (tcAct c w).bind (tcAct b) := by
                        have := tcAct_tcMul b c w
                        rw [hbc] at this
                        exact this
                      rw [hbc']
                      cases hcw : tcAct c w with
                      | none => rfl
                      | some w1 =>
                          dsimp only [Option.bind]
                          have hab' := tcAct_tcMul a b w1
                          rw [hab] at hab'
                          exact hab'
              | some ab =>
                  dsimp only [tcMulOpt]
                  rw [tcAct_tcMul]
                  have hab' : tcAct ab = fun u => (tcAct b u).bind (tcAct a) := by
                    funext u
                    have := tcAct_tcMul a b u
                    rw [hab] at this
                    exact this
                  cases hbc : tcMul b c with
                  | none =>
                      dsimp only [tcMulOpt, tcActOpt, Option.bind]
                      rw [hab']
                      cases hcw : tcAct c w with
                      | none => rfl
                      | some w1 =>
                          dsimp only [Option.bind]
                          have hbc' := tcAct_tcMul b c w
                          rw [hbc, hcw] at hbc'
                          dsimp only [tcActOpt, Option.bind] at hbc'
                          rw [← hbc']
                  | some bc =>
                      dsimp only [tcMulOpt]
                      rw [tcAct_tcMul]
                      have hbc' : tcAct bc w = (tcAct c w).bind (tcAct b) := by
                        have := tcAct_tcMul b c w
                        rw [hbc] at this
                        exact this
                      rw [hab', hbc']
                      cases tcAct c w <;> rfl

private theorem tcMul_one_left (m : TCMon) : tcMul tcOne m = some m := by
  unfold tcMul tcOne stripPrefix
  cases m with
  | mk l r =>
      cases l <;> simp

private theorem tcMul_one_right (m : TCMon) : tcMul m tcOne = some m := by
  unfold tcMul tcOne stripPrefix
  cases m with
  | mk l r =>
      cases r <;> simp

private theorem stripPrefix_swap_ne (u v : List Bool) :
    (stripPrefix u v = none ↔ stripPrefix v u = none) ∧
    (∀ r, stripPrefix u v = some (Sum.inl r) → (stripPrefix v u = some (Sum.inr r) ∨ (r = [] ∧ stripPrefix v u = some (Sum.inl [])))) ∧
    (∀ r, stripPrefix u v = some (Sum.inr r) → (stripPrefix v u = some (Sum.inl r) ∨ (r = [] ∧ stripPrefix v u = some (Sum.inr [])))) := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => simp [stripPrefix]
      | cons b v => simp [stripPrefix]
  | cons a u ih =>
      cases v with
      | nil => simp [stripPrefix]
      | cons b v =>
          simp only [stripPrefix]
          by_cases hab : a = b
          · subst hab
            simp only [↓reduceIte]
            exact ih v
          · have hba : b ≠ a := fun h => hab h.symm
            simp only [hab, hba, ↓reduceIte]
            exact ⟨trivial, (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem tcStar_tcMul (m1 m2 : TCMon) :
    (tcMul m1 m2).map tcStar = tcMul (tcStar m2) (tcStar m1) := by
  unfold tcMul tcStar
  dsimp only
  rcases stripPrefix_swap_ne m1.right m2.left with ⟨hN, hL, hR⟩
  cases h : stripPrefix m1.right m2.left with
  | none =>
      rw [hN.mp h]; rfl
  | some s =>
      cases s with
      | inl r =>
          rcases hL r h with h2 | ⟨rfl, h2⟩
          · rw [h2]; rfl
          · rw [h2]; simp
      | inr r =>
          rcases hR r h with h2 | ⟨rfl, h2⟩
          · rw [h2]; rfl
          · rw [h2]; simp

/-- Canonical finite-support product of Toeplitz-Cuntz monomials indexed by `Nat`. -/
private def sortedNonTrivAux (lb : Nat) : List (Nat × TCMon) → Bool
  | [] => true
  | (k, m) :: rest => decide (lb ≤ k) && decide (m ≠ tcOne) && sortedNonTrivAux (k + 1) rest

private structure InfMon where
  pairs : List (Nat × TCMon)
  ok : sortedNonTrivAux 0 pairs = true
  deriving DecidableEq

private def evalPairs (k : Nat) : List (Nat × TCMon) → TCMon
  | [] => tcOne
  | (j, m) :: rest => if k = j then m else evalPairs k rest

private def evalInf (m : InfMon) (k : Nat) : TCMon :=
  evalPairs k m.pairs

private theorem evalPairs_lt {lb k : Nat} {l : List (Nat × TCMon)}
    (hok : sortedNonTrivAux lb l = true) (hk : k < lb) : evalPairs k l = tcOne := by
  induction l generalizing lb with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨j, m⟩
      simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hkj : k ≠ j := by omega
      simp only [evalPairs, hkj, ↓reduceIte]
      exact ih hok.2 (by omega)

private theorem sortedNonTriv_ext {lb : Nat} {l1 l2 : List (Nat × TCMon)}
    (h1 : sortedNonTrivAux lb l1 = true) (h2 : sortedNonTrivAux lb l2 = true)
    (heq : ∀ k, evalPairs k l1 = evalPairs k l2) : l1 = l2 := by
  induction l1 generalizing lb l2 with
  | nil =>
      cases l2 with
      | nil => rfl
      | cons p2 r2 =>
          exfalso
          rcases p2 with ⟨j2, m2⟩
          simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq] at h2
          have h := heq j2
          simp only [evalPairs, ↓reduceIte] at h
          exact h2.1.2 h.symm
  | cons p1 r1 ih =>
      rcases p1 with ⟨j1, m1⟩
      simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq] at h1
      cases l2 with
      | nil =>
          exfalso
          have h := heq j1
          simp only [evalPairs, ↓reduceIte] at h
          exact h1.1.2 h
      | cons p2 r2 =>
          rcases p2 with ⟨j2, m2⟩
          simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq] at h2
          by_cases hlt : j1 < j2
          · exfalso
            have h := heq j1
            simp only [evalPairs, ↓reduceIte] at h
            have hne : j1 ≠ j2 := by omega
            simp only [hne, ↓reduceIte] at h
            rw [evalPairs_lt h2.2 (by omega)] at h
            exact h1.1.2 h
          · by_cases hgt : j2 < j1
            · exfalso
              have h := heq j2
              simp only [evalPairs, ↓reduceIte] at h
              have hne : j2 ≠ j1 := by omega
              simp only [hne, ↓reduceIte] at h
              rw [evalPairs_lt h1.2 (by omega)] at h
              exact h2.1.2 h.symm
            · have hjeq : j1 = j2 := by omega
              subst hjeq
              have hmeq : m1 = m2 := by
                have h := heq j1
                simp only [evalPairs, ↓reduceIte] at h
                exact h
              subst hmeq
              congr 1
              apply ih h1.2 h2.2
              intro k
              by_cases hkj : k < j1 + 1
              · rw [evalPairs_lt h1.2 hkj, evalPairs_lt h2.2 hkj]
              · have hne : k ≠ j1 := by omega
                have h := heq k
                simp only [evalPairs, hne, ↓reduceIte] at h
                exact h

private theorem evalInf_ext {m1 m2 : InfMon} (h : ∀ k, evalInf m1 k = evalInf m2 k) : m1 = m2 := by
  cases m1 with | mk p1 ok1 =>
  cases m2 with | mk p2 ok2 =>
  have hp : p1 = p2 := sortedNonTriv_ext ok1 ok2 h
  subst hp; rfl

private def infOne : InfMon := ⟨[], rfl⟩

private def starPairs : List (Nat × TCMon) → List (Nat × TCMon)
  | [] => []
  | (k, m) :: rest => (k, tcStar m) :: starPairs rest

private theorem sortedNonTriv_starPairs {lb : Nat} {l : List (Nat × TCMon)}
    (h : sortedNonTrivAux lb l = true) : sortedNonTrivAux lb (starPairs l) = true := by
  induction l generalizing lb with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k, m⟩
      simp only [sortedNonTrivAux, starPairs, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      refine ⟨⟨h.1.1, fun hs => h.1.2 ?_⟩, ih h.2⟩
      have := congrArg tcStar hs
      rw [tcStar_tcStar] at this
      exact this

private def infStar (m : InfMon) : InfMon :=
  ⟨starPairs m.pairs, sortedNonTriv_starPairs m.ok⟩

private theorem evalInf_infStar (m : InfMon) (k : Nat) :
    evalInf (infStar m) k = tcStar (evalInf m k) := by
  unfold evalInf infStar
  dsimp only
  induction m.pairs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨j, x⟩
      simp only [starPairs, evalPairs]
      split
      · rfl
      · exact ih

private theorem infStar_infStar (m : InfMon) : infStar (infStar m) = m := by
  apply evalInf_ext
  intro k
  rw [evalInf_infStar, evalInf_infStar, tcStar_tcStar]

private def mergePairs : List (Nat × TCMon) → List (Nat × TCMon) → Option (List (Nat × TCMon))
  | [], l2 => some l2
  | l1, [] => some l1
  | (k1, m1) :: r1, (k2, m2) :: r2 =>
      if k1 < k2 then
        (mergePairs r1 ((k2, m2) :: r2)).map (fun r => (k1, m1) :: r)
      else if k2 < k1 then
        (mergePairs ((k1, m1) :: r1) r2).map (fun r => (k2, m2) :: r)
      else
        match tcMul m1 m2 with
        | none => none
        | some m =>
            if m = tcOne then mergePairs r1 r2
            else (mergePairs r1 r2).map (fun r => (k1, m) :: r)

private theorem mergePairs_spec : ∀ (l1 l2 : List (Nat × TCMon)) (lb : Nat),
    sortedNonTrivAux lb l1 = true → sortedNonTrivAux lb l2 = true →
    (match mergePairs l1 l2 with
     | none => ∃ k, tcMul (evalPairs k l1) (evalPairs k l2) = none
     | some r => sortedNonTrivAux lb r = true ∧
         ∀ k, tcMul (evalPairs k l1) (evalPairs k l2) = some (evalPairs k r))
  | [], l2, lb, _, h2 => by
      rw [mergePairs]
      exact ⟨h2, fun k => tcMul_one_left (evalPairs k l2)⟩
  | (k1, m1) :: r1, [], lb, h1, _ => by
      simp only [mergePairs]
      exact ⟨h1, fun k => tcMul_one_right (evalPairs k ((k1, m1) :: r1))⟩
  | (k1, m1) :: r1, (k2, m2) :: r2, lb, h1, h2 => by
      have h1' := h1
      have h2' := h2
      simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq] at h1' h2'
      rw [mergePairs]
      by_cases hlt : k1 < k2
      · simp only [hlt, ↓reduceIte]
        have h2sub : sortedNonTrivAux (k1 + 1) ((k2, m2) :: r2) = true := by
          simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨by omega, h2'.1.2⟩, h2'.2⟩
        have ih := mergePairs_spec r1 ((k2, m2) :: r2) (k1 + 1) h1'.2 h2sub
        cases hm : mergePairs r1 ((k2, m2) :: r2) with
        | none =>
            rw [hm] at ih
            rcases ih with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            by_cases hkk : k < k1 + 1
            · rw [evalPairs_lt h1'.2 hkk, evalPairs_lt h2sub hkk] at hk
              simp [tcMul_one_left] at hk
            · have hne : k ≠ k1 := by omega
              simp only [evalPairs, hne, ↓reduceIte]
              exact hk
        | some r =>
            rw [hm] at ih
            rcases ih with ⟨hrok, hreval⟩
            refine ⟨?_, ?_⟩
            · simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨h1'.1.1, h1'.1.2⟩, hrok⟩
            · intro k
              by_cases hkk : k = k1
              · subst hkk
                have hne : k ≠ k2 := by omega
                simp only [evalPairs, ↓reduceIte, hne]
                rw [evalPairs_lt h2'.2 (by omega), tcMul_one_right]
              · simp only [evalPairs, hkk, ↓reduceIte]
                exact hreval k
      · simp only [hlt, ↓reduceIte]
        by_cases hgt : k2 < k1
        · simp only [hgt, ↓reduceIte]
          have h1sub : sortedNonTrivAux (k2 + 1) ((k1, m1) :: r1) = true := by
            simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨by omega, h1'.1.2⟩, h1'.2⟩
          have ih := mergePairs_spec ((k1, m1) :: r1) r2 (k2 + 1) h1sub h2'.2
          cases hm : mergePairs ((k1, m1) :: r1) r2 with
          | none =>
              rw [hm] at ih
              rcases ih with ⟨k, hk⟩
              refine ⟨k, ?_⟩
              by_cases hkk : k < k2 + 1
              · rw [evalPairs_lt h1sub hkk, evalPairs_lt h2'.2 hkk] at hk
                simp [tcMul_one_left] at hk
              · have hne : k ≠ k2 := by omega
                simp only [evalPairs, hne, ↓reduceIte]
                exact hk
          | some r =>
              rw [hm] at ih
              rcases ih with ⟨hrok, hreval⟩
              refine ⟨?_, ?_⟩
              · simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨h2'.1.1, h2'.1.2⟩, hrok⟩
              · intro k
                by_cases hkk : k = k2
                · subst hkk
                  have hne : k ≠ k1 := by omega
                  simp only [evalPairs, ↓reduceIte, hne]
                  rw [evalPairs_lt h1'.2 (by omega), tcMul_one_left]
                · simp only [evalPairs, hkk, ↓reduceIte]
                  exact hreval k
        · simp only [hgt, ↓reduceIte]
          have hkeq : k1 = k2 := by omega
          subst hkeq
          cases htm : tcMul m1 m2 with
          | none =>
              refine ⟨k1, ?_⟩
              simp only [evalPairs, ↓reduceIte]
              exact htm
          | some m =>
              dsimp only
              have ih := mergePairs_spec r1 r2 (k1 + 1) h1'.2 h2'.2
              by_cases hm1 : m = tcOne
              · simp only [hm1, ↓reduceIte]
                subst hm1
                cases hm : mergePairs r1 r2 with
                | none =>
                    rw [hm] at ih
                    rcases ih with ⟨k, hk⟩
                    refine ⟨k, ?_⟩
                    by_cases hkk : k < k1 + 1
                    · rw [evalPairs_lt h1'.2 hkk, evalPairs_lt h2'.2 hkk] at hk
                      simp [tcMul_one_left] at hk
                    · have hne : k ≠ k1 := by omega
                      simp only [evalPairs, hne, ↓reduceIte]
                      exact hk
                | some r =>
                    rw [hm] at ih
                    rcases ih with ⟨hrok, hreval⟩
                    have hrok_lb : sortedNonTrivAux lb r = true := by
                      cases r with
                      | nil => rfl
                      | cons p rs =>
                          rcases p with ⟨kp, mp⟩
                          simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq] at hrok ⊢
                          exact ⟨⟨by omega, hrok.1.2⟩, hrok.2⟩
                    refine ⟨hrok_lb, fun k => ?_⟩
                    by_cases hkk : k = k1
                    · subst hkk
                      simp only [evalPairs, ↓reduceIte]
                      rw [evalPairs_lt hrok (by omega)]
                      exact htm
                    · simp only [evalPairs, hkk, ↓reduceIte]
                      exact hreval k
              · simp only [hm1, ↓reduceIte]
                cases hm : mergePairs r1 r2 with
                | none =>
                    rw [hm] at ih
                    rcases ih with ⟨k, hk⟩
                    refine ⟨k, ?_⟩
                    by_cases hkk : k < k1 + 1
                    · rw [evalPairs_lt h1'.2 hkk, evalPairs_lt h2'.2 hkk] at hk
                      simp [tcMul_one_left] at hk
                    · have hne : k ≠ k1 := by omega
                      simp only [evalPairs, hne, ↓reduceIte]
                      exact hk
                | some r =>
                    rw [hm] at ih
                    rcases ih with ⟨hrok, hreval⟩
                    refine ⟨?_, ?_⟩
                    · simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨⟨h1'.1.1, hm1⟩, hrok⟩
                    · intro k
                      by_cases hkk : k = k1
                      · subst hkk
                        simp only [evalPairs, ↓reduceIte]
                        exact htm
                      · simp only [evalPairs, hkk, ↓reduceIte]
                        exact hreval k

private def mkInfOpt : (o : Option (List (Nat × TCMon))) →
    (match o with | none => True | some r => sortedNonTrivAux 0 r = true) → Option InfMon
  | none, _ => none
  | some r, hok => some ⟨r, hok⟩

private def infMul (m1 m2 : InfMon) : Option InfMon :=
  mkInfOpt (mergePairs m1.pairs m2.pairs) (by
    have hspec := mergePairs_spec m1.pairs m2.pairs 0 m1.ok m2.ok
    cases hm : mergePairs m1.pairs m2.pairs with
    | none => trivial
    | some r => rw [hm] at hspec; exact hspec.1)

private def infMulOpt : Option InfMon → Option InfMon → Option InfMon
  | some m1, some m2 => infMul m1 m2
  | _, _ => none

private theorem mkInfOpt_some {o : Option (List (Nat × TCMon))}
    {hok : match o with | none => True | some r => sortedNonTrivAux 0 r = true}
    {r : InfMon} (h : mkInfOpt o hok = some r) : o = some r.pairs := by
  cases o with
  | none => cases h
  | some rp =>
      dsimp only [mkInfOpt] at h
      injection h with hr
      subst hr; rfl

private theorem mkInfOpt_none_iff {o : Option (List (Nat × TCMon))}
    {hok : match o with | none => True | some r => sortedNonTrivAux 0 r = true} :
    mkInfOpt o hok = none ↔ o = none := by
  cases o <;> simp [mkInfOpt]

private theorem infMul_eval_some {m1 m2 r : InfMon} (h : infMul m1 m2 = some r) (k : Nat) :
    tcMul (evalInf m1 k) (evalInf m2 k) = some (evalInf r k) := by
  have hm : mergePairs m1.pairs m2.pairs = some r.pairs := mkInfOpt_some h
  have hspec := mergePairs_spec m1.pairs m2.pairs 0 m1.ok m2.ok
  rw [hm] at hspec
  exact hspec.2 k

private theorem infMul_none_iff (m1 m2 : InfMon) :
    infMul m1 m2 = none ↔ ∃ k, tcMul (evalInf m1 k) (evalInf m2 k) = none := by
  have hiff : infMul m1 m2 = none ↔ mergePairs m1.pairs m2.pairs = none := mkInfOpt_none_iff
  rw [hiff]
  have hspec := mergePairs_spec m1.pairs m2.pairs 0 m1.ok m2.ok
  cases hm : mergePairs m1.pairs m2.pairs with
  | none =>
      rw [hm] at hspec
      exact ⟨fun _ => hspec, fun _ => rfl⟩
  | some rp =>
      rw [hm] at hspec
      exact ⟨(fun h => by cases h), (fun ⟨k, hk⟩ => by unfold evalInf at hk; rw [hspec.2 k] at hk; cases hk)⟩

private theorem infMul_one_left (m : InfMon) : infMul infOne m = some m := by
  cases hm : infMul infOne m with
  | none =>
      rcases (infMul_none_iff infOne m).mp hm with ⟨k, hk⟩
      have h1 : evalInf infOne k = tcOne := rfl
      rw [h1, tcMul_one_left] at hk; cases hk
  | some r =>
      congr 1
      apply evalInf_ext
      intro k
      have hk := infMul_eval_some hm k
      have h1 : evalInf infOne k = tcOne := rfl
      rw [h1, tcMul_one_left] at hk
      exact (Option.some.inj hk).symm

private theorem infMul_one_right (m : InfMon) : infMul m infOne = some m := by
  cases hm : infMul m infOne with
  | none =>
      rcases (infMul_none_iff m infOne).mp hm with ⟨k, hk⟩
      have h1 : evalInf infOne k = tcOne := rfl
      rw [h1, tcMul_one_right] at hk; cases hk
  | some r =>
      congr 1
      apply evalInf_ext
      intro k
      have hk := infMul_eval_some hm k
      have h1 : evalInf infOne k = tcOne := rfl
      rw [h1, tcMul_one_right] at hk
      exact (Option.some.inj hk).symm

private theorem infMulOpt_assoc (a b c : Option InfMon) :
    infMulOpt (infMulOpt a b) c = infMulOpt a (infMulOpt b c) := by
  cases a with
  | none => rfl
  | some a =>
      cases b with
      | none => rfl
      | some b =>
          cases c with
          | none =>
              dsimp only [infMulOpt]
              cases infMul a b <;> rfl
          | some c =>
              dsimp only [infMulOpt]
              cases hab : infMul a b with
              | none =>
                  rcases (infMul_none_iff a b).mp hab with ⟨k, hk⟩
                  cases hbc : infMul b c with
                  | none => rfl
                  | some bc =>
                      dsimp only [infMulOpt]
                      symm
                      apply (infMul_none_iff a bc).mpr
                      refine ⟨k, ?_⟩
                      have h1 := tcMulOpt_assoc (some (evalInf a k)) (some (evalInf b k)) (some (evalInf c k))
                      dsimp only [tcMulOpt] at h1
                      rw [hk, infMul_eval_some hbc k] at h1
                      exact h1.symm
              | some ab =>
                  cases hbc : infMul b c with
                  | none =>
                      rcases (infMul_none_iff b c).mp hbc with ⟨k, hk⟩
                      dsimp only [infMulOpt]
                      apply (infMul_none_iff ab c).mpr
                      refine ⟨k, ?_⟩
                      have h1 := tcMulOpt_assoc (some (evalInf a k)) (some (evalInf b k)) (some (evalInf c k))
                      dsimp only [tcMulOpt] at h1
                      rw [hk, infMul_eval_some hab k] at h1
                      exact h1
                  | some bc =>
                      dsimp only [infMulOpt]
                      cases habc1 : infMul ab c with
                      | none =>
                          rcases (infMul_none_iff ab c).mp habc1 with ⟨k, hk⟩
                          symm
                          apply (infMul_none_iff a bc).mpr
                          refine ⟨k, ?_⟩
                          have h1 := tcMulOpt_assoc (some (evalInf a k)) (some (evalInf b k)) (some (evalInf c k))
                          dsimp only [tcMulOpt] at h1
                          rw [infMul_eval_some hab k, infMul_eval_some hbc k] at h1
                          dsimp only [tcMulOpt] at h1
                          rw [hk] at h1
                          exact h1.symm
                      | some r1 =>
                          cases habc2 : infMul a bc with
                          | none =>
                              rcases (infMul_none_iff a bc).mp habc2 with ⟨k, hk⟩
                              exfalso
                              have h1 := tcMulOpt_assoc (some (evalInf a k)) (some (evalInf b k)) (some (evalInf c k))
                              dsimp only [tcMulOpt] at h1
                              rw [infMul_eval_some hab k, infMul_eval_some hbc k] at h1
                              dsimp only [tcMulOpt] at h1
                              rw [infMul_eval_some habc1 k, hk] at h1
                              cases h1
                          | some r2 =>
                              congr 1
                              apply evalInf_ext
                              intro k
                              have h1 := tcMulOpt_assoc (some (evalInf a k)) (some (evalInf b k)) (some (evalInf c k))
                              dsimp only [tcMulOpt] at h1
                              rw [infMul_eval_some hab k, infMul_eval_some hbc k] at h1
                              dsimp only [tcMulOpt] at h1
                              rw [infMul_eval_some habc1 k, infMul_eval_some habc2 k] at h1
                              exact Option.some.inj h1

private theorem infStar_infMul (m1 m2 : InfMon) :
    (infMul m1 m2).map infStar = infMul (infStar m2) (infStar m1) := by
  cases hm1 : infMul m1 m2 with
  | none =>
      rcases (infMul_none_iff m1 m2).mp hm1 with ⟨k, hk⟩
      symm
      apply (infMul_none_iff (infStar m2) (infStar m1)).mpr
      refine ⟨k, ?_⟩
      rw [evalInf_infStar, evalInf_infStar, ← tcStar_tcMul, hk]
      rfl
  | some r =>
      dsimp only [Option.map]
      cases hm2 : infMul (infStar m2) (infStar m1) with
      | none =>
          rcases (infMul_none_iff (infStar m2) (infStar m1)).mp hm2 with ⟨k, hk⟩
          exfalso
          rw [evalInf_infStar, evalInf_infStar, ← tcStar_tcMul, infMul_eval_some hm1 k] at hk
          cases hk
      | some r' =>
          congr 1
          apply evalInf_ext
          intro k
          have h1 := infMul_eval_some hm1 k
          have h2 := infMul_eval_some hm2 k
          rw [evalInf_infStar, evalInf_infStar, ← tcStar_tcMul, h1] at h2
          dsimp only [Option.map] at h2
          rw [evalInf_infStar]
          exact Option.some.inj h2

/-- Generator isometry s_b^{(k)} at tensor coordinate k. -/
private def infGen (k : Nat) (b : Bool) : InfMon :=
  ⟨[(k, ⟨[b], []⟩)], by
    simp only [sortedNonTrivAux, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨Nat.zero_le k, fun h => by cases h⟩, trivial⟩⟩

private theorem evalInf_infGen (k j : Nat) (b : Bool) :
    evalInf (infGen k b) j = if j = k then ⟨[b], []⟩ else tcOne := by
  unfold evalInf infGen evalPairs
  split <;> rfl

private theorem infGen_star_self (k : Nat) (b : Bool) :
    infMul (infStar (infGen k b)) (infGen k b) = some infOne := by
  cases hm : infMul (infStar (infGen k b)) (infGen k b) with
  | none =>
      rcases (infMul_none_iff _ _).mp hm with ⟨j, hj⟩
      rw [evalInf_infStar, evalInf_infGen] at hj
      split at hj
      · simp [tcStar, tcMul, stripPrefix] at hj
      · simp [tcStar, tcOne, tcMul, stripPrefix] at hj
  | some r =>
      congr 1
      apply evalInf_ext
      intro j
      have hj := infMul_eval_some hm j
      rw [evalInf_infStar, evalInf_infGen] at hj
      split at hj
      · simp [tcStar, tcMul, stripPrefix] at hj
        exact hj.symm
      · simp [tcStar, tcOne, tcMul, stripPrefix] at hj
        exact hj.symm

private theorem infGen_star_orth (k : Nat) :
    infMul (infStar (infGen k false)) (infGen k true) = none := by
  apply (infMul_none_iff _ _).mpr
  refine ⟨k, ?_⟩
  rw [evalInf_infStar, evalInf_infGen, evalInf_infGen]
  simp [tcStar, tcMul, stripPrefix]

private def infMaxKey (m : InfMon) : Nat :=
  m.pairs.foldr (fun p acc => max (p.1 + 1) acc) 0

private theorem evalInf_ge_maxKey (m : InfMon) {k : Nat} (hk : infMaxKey m ≤ k) :
    evalInf m k = tcOne := by
  unfold infMaxKey at hk
  unfold evalInf
  revert hk
  induction m.pairs with
  | nil => intro _; rfl
  | cons p rest ih =>
      intro hk
      rcases p with ⟨j, x⟩
      simp only [List.foldr] at hk
      have hne : k ≠ j := by omega
      simp only [evalPairs, hne, ↓reduceIte]
      exact ih (by omega)

private theorem infGen_comm (k : Nat) (b : Bool) (m : InfMon) (hk : infMaxKey m ≤ k) :
    infMul (infGen k b) m = infMul m (infGen k b) := by
  cases hm1 : infMul (infGen k b) m with
  | none =>
      rcases (infMul_none_iff _ _).mp hm1 with ⟨j, hj⟩
      exfalso
      rw [evalInf_infGen] at hj
      split at hj <;> rename_i hjk
      · subst hjk
        rw [evalInf_ge_maxKey m hk, tcMul_one_right] at hj
        cases hj
      · rw [tcMul_one_left] at hj; cases hj
  | some r1 =>
      cases hm2 : infMul m (infGen k b) with
      | none =>
          rcases (infMul_none_iff _ _).mp hm2 with ⟨j, hj⟩
          exfalso
          rw [evalInf_infGen] at hj
          split at hj <;> rename_i hjk
          · subst hjk
            rw [evalInf_ge_maxKey m hk, tcMul_one_left] at hj
            cases hj
          · rw [tcMul_one_right] at hj; cases hj
      | some r2 =>
          congr 1
          apply evalInf_ext
          intro j
          have h1 := infMul_eval_some hm1 j
          have h2 := infMul_eval_some hm2 j
          rw [evalInf_infGen] at h1 h2
          split at h1 <;> rename_i hjk
          · subst hjk
            simp only [↓reduceIte] at h2
            rw [evalInf_ge_maxKey m hk, tcMul_one_right] at h1
            rw [evalInf_ge_maxKey m hk, tcMul_one_left] at h2
            exact Option.some.inj (h1.symm.trans h2)
          · simp only [hjk, ↓reduceIte] at h2
            rw [tcMul_one_left] at h1
            rw [tcMul_one_right] at h2
            exact Option.some.inj (h1.symm.trans h2)

/-! ### 6.3 Quotient l1-Normed Unital *-Algebra QInfAlg -/

private abbrev InfRaw := List (InfMon × Q)

private def coeff (m : InfMon) : InfRaw → Q
  | [] => qZero
  | (m', c) :: rest => if m = m' then qAdd c (coeff m rest) else coeff m rest

private theorem coeff_append (m : InfMon) (x y : InfRaw) :
    coeff m (x ++ y) = qAdd (coeff m x) (coeff m y) := by
  induction x with
  | nil => exact (qZero_add _).symm
  | cons p rest ih =>
      rcases p with ⟨m', c⟩
      simp only [List.cons_append, coeff]
      split
      · rw [ih, qAdd_assoc]
      · exact ih

private def infRawEq (x y : InfRaw) : Prop :=
  ∀ m : InfMon, coeff m x = coeff m y

private def infSetoid : Setoid InfRaw where
  r := infRawEq
  iseqv := ⟨fun _ _ => rfl, fun h m => (h m).symm, fun h1 h2 m => (h1 m).trans (h2 m)⟩

private def QInfAlg : Type := Quotient infSetoid

private def negRaw (x : InfRaw) : InfRaw :=
  x.map (fun p => (p.1, qNeg p.2))

private def smulRaw (c : Q) (x : InfRaw) : InfRaw :=
  x.map (fun p => (p.1, qMul c p.2))

private def starRaw (x : InfRaw) : InfRaw :=
  x.map (fun p => (infStar p.1, p.2))

private def mulPairRaw (m1 : InfMon) (c1 : Q) : InfRaw → InfRaw
  | [] => []
  | (m2, c2) :: rest =>
      match infMul m1 m2 with
      | none => mulPairRaw m1 c1 rest
      | some m => (m, qMul c1 c2) :: mulPairRaw m1 c1 rest

private def mulRaw : InfRaw → InfRaw → InfRaw
  | [], _ => []
  | (m1, c1) :: rest, y => mulPairRaw m1 c1 y ++ mulRaw rest y

private theorem coeff_negRaw (m : InfMon) (x : InfRaw) :
    coeff m (negRaw x) = qNeg (coeff m x) := by
  induction x with
  | nil =>
      show qZero = qNeg qZero
      exact qNeg_zero.symm
  | cons p rest ih =>
      rcases p with ⟨m', c⟩
      unfold negRaw at ih ⊢
      simp only [List.map, coeff]
      split
      · rw [ih, qNeg_add]
      · exact ih

private theorem coeff_smulRaw (m : InfMon) (c : Q) (x : InfRaw) :
    coeff m (smulRaw c x) = qMul c (coeff m x) := by
  induction x with
  | nil =>
      show qZero = qMul c qZero
      exact (qMul_zero c).symm
  | cons p rest ih =>
      rcases p with ⟨m', d⟩
      unfold smulRaw at ih ⊢
      simp only [List.map, coeff]
      split
      · rw [ih, qLeft_distrib]
      · exact ih

private theorem coeff_starRaw (m : InfMon) (x : InfRaw) :
    coeff m (starRaw x) = coeff (infStar m) x := by
  induction x with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨m', c⟩
      unfold starRaw at ih ⊢
      simp only [List.map, coeff]
      by_cases h : m = infStar m'
      · have h' : infStar m = m' := by rw [h, infStar_infStar]
        rw [if_pos h, if_pos h', ih]
      · have h' : infStar m ≠ m' := fun heq => h (by rw [← heq, infStar_infStar])
        simp only [h, h', ↓reduceIte]
        exact ih

private def insertKey (m : InfMon) : List InfMon → List InfMon
  | [] => [m]
  | k :: rest => if m = k then k :: rest else k :: insertKey m rest

private def dedupKeys : InfRaw → List InfMon
  | [] => []
  | (m, _) :: rest => insertKey m (dedupKeys rest)

private def noDup : List InfMon → Prop
  | [] => True
  | k :: rest => k ∉ rest ∧ noDup rest

private theorem mem_insertKey (m x : InfMon) (s : List InfMon) :
    x ∈ insertKey m s ↔ x = m ∨ x ∈ s := by
  induction s with
  | nil => simp [insertKey]
  | cons k rest ih =>
      simp only [insertKey]
      split <;> rename_i hmk
      · subst hmk
        simp only [List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim Or.inl id⟩
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | hr)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hr)
        · rintro (rfl | rfl | hr)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hr)

private theorem noDup_insertKey (m : InfMon) {s : List InfMon} (hs : noDup s) :
    noDup (insertKey m s) := by
  induction s with
  | nil => exact ⟨(fun h => by cases h), trivial⟩
  | cons k rest ih =>
      simp only [insertKey]
      split
      · exact hs
      · rename_i hne
        refine ⟨?_, ih hs.2⟩
        intro hmem
        rcases (mem_insertKey m k rest).mp hmem with rfl | hr
        · exact hne rfl
        · exact hs.1 hr

private theorem noDup_dedupKeys (x : InfRaw) : noDup (dedupKeys x) := by
  induction x with
  | nil => trivial
  | cons p rest ih => exact noDup_insertKey p.1 ih

private theorem coeff_eq_zero_of_not_mem (x : InfRaw) {m : InfMon} (hm : m ∉ dedupKeys x) :
    coeff m x = qZero := by
  induction x with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨m', c⟩
      simp only [dedupKeys, mem_insertKey, not_or] at hm
      simp only [coeff, hm.1, ↓reduceIte]
      exact ih hm.2

private def sumKeys (f : InfMon → Q) : List InfMon → Q
  | [] => qZero
  | k :: rest => qAdd (f k) (sumKeys f rest)

private theorem sumKeys_zero_of_all_zero (f : InfMon → Q) (s : List InfMon)
    (hz : ∀ m, m ∈ s → f m = qZero) : sumKeys f s = qZero := by
  induction s with
  | nil => rfl
  | cons k rest ih =>
      simp only [sumKeys]
      rw [hz k (List.mem_cons_self), qZero_add]
      exact ih (fun m hm => hz m (List.mem_cons_of_mem _ hm))

private def eraseKey (m : InfMon) : List InfMon → List InfMon
  | [] => []
  | k :: rest => if m = k then rest else k :: eraseKey m rest

private theorem mem_eraseKey {m x : InfMon} {s : List InfMon} (hs : noDup s) :
    x ∈ eraseKey m s ↔ x ≠ m ∧ x ∈ s := by
  induction s with
  | nil => simp [eraseKey]
  | cons k rest ih =>
      simp only [eraseKey]
      split <;> rename_i hmk
      · subst hmk
        constructor
        · intro hr
          refine ⟨fun h => by subst h; exact hs.1 hr, List.mem_cons_of_mem _ hr⟩
        · rintro ⟨hne, hm⟩
          cases hm with
          | head => exact absurd rfl hne
          | tail _ hr => exact hr
      · simp only [List.mem_cons, ih hs.2]
        constructor
        · rintro (rfl | ⟨hne, hr⟩)
          · exact ⟨fun h => hmk h.symm, Or.inl rfl⟩
          · exact ⟨hne, Or.inr hr⟩
        · rintro ⟨hne, rfl | hr⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, hr⟩

private theorem noDup_eraseKey (m : InfMon) {s : List InfMon} (hs : noDup s) :
    noDup (eraseKey m s) := by
  induction s with
  | nil => trivial
  | cons k rest ih =>
      simp only [eraseKey]
      split
      · exact hs.2
      · refine ⟨?_, ih hs.2⟩
        intro hmem
        exact hs.1 ((mem_eraseKey hs.2).mp hmem).2

private theorem sumKeys_erase (f : InfMon → Q) {m : InfMon} {s : List InfMon}
    (hs : noDup s) (hm : m ∈ s) :
    sumKeys f s = qAdd (f m) (sumKeys f (eraseKey m s)) := by
  induction s with
  | nil => cases hm
  | cons k rest ih =>
      simp only [eraseKey]
      split <;> rename_i hmk
      · subst hmk; rfl
      · cases hm with
        | head => exact absurd rfl hmk
        | tail _ hr =>
            simp only [sumKeys]
            rw [ih hs.2 hr, ← qAdd_assoc, qAdd_comm (f k) (f m),
                qAdd_assoc]

private theorem sumKeys_congr_mem {f g : InfMon → Q} {s : List InfMon}
    (h : ∀ m, m ∈ s → f m = g m) : sumKeys f s = sumKeys g s := by
  induction s with
  | nil => rfl
  | cons k rest ih =>
      simp only [sumKeys, h k List.mem_cons_self]
      congr 1
      exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm))

private theorem sumKeys_eq_of_support (f : InfMon → Q) {s1 s2 : List InfMon}
    (h1 : noDup s1) (h2 : noDup s2)
    (hs1 : ∀ m, m ∉ s1 → f m = qZero)
    (hs2 : ∀ m, m ∉ s2 → f m = qZero) :
    sumKeys f s1 = sumKeys f s2 := by
  induction s1 generalizing f s2 with
  | nil =>
      symm
      exact sumKeys_zero_of_all_zero f s2 (fun m _ => hs1 m (fun h => by cases h))
  | cons k rest ih =>
      simp only [sumKeys]
      by_cases hks2 : k ∈ s2
      · rw [sumKeys_erase f h2 hks2]
        congr 1
        let f' : InfMon → Q := fun m => if m = k then qZero else f m
        have hL : sumKeys f rest = sumKeys f' rest :=
          sumKeys_congr_mem (fun m hm => by
            have hne : m ≠ k := fun h => h1.1 (h ▸ hm)
            dsimp only [f']; simp only [hne, ↓reduceIte])
        have hR : sumKeys f (eraseKey k s2) = sumKeys f' (eraseKey k s2) :=
          sumKeys_congr_mem (fun m hm => by
            have hne : m ≠ k := ((mem_eraseKey h2).mp hm).1
            dsimp only [f']; simp only [hne, ↓reduceIte])
        rw [hL, hR]
        apply ih f' h1.2 (noDup_eraseKey k h2)
        · intro m hm
          dsimp only [f']
          split
          · rfl
          · rename_i hne
            exact hs1 m (fun h => by cases h with | head => exact hne rfl | tail _ hr => exact hm hr)
        · intro m hm
          dsimp only [f']
          split
          · rfl
          · rename_i hne
            exact hs2 m (fun h => hm ((mem_eraseKey h2).mpr ⟨hne, h⟩))
      · rw [hs2 k hks2, qZero_add]
        apply ih f h1.2 h2
        · intro m hm
          by_cases hmk : m = k
          · subst hmk; exact hs2 m hks2
          · exact hs1 m (fun h => by cases h with | head => exact hmk rfl | tail _ hr => exact hm hr)
        · exact hs2

private theorem sumKeys_congr {f g : InfMon → Q} (s : List InfMon) (h : ∀ m, f m = g m) :
    sumKeys f s = sumKeys g s := by
  induction s with
  | nil => rfl
  | cons k rest ih => simp only [sumKeys, h k, ih]

private theorem sumKeys_add_le (f g : InfMon → Q) (s : List InfMon) :
    qLe (sumKeys (fun m => qAbs (qAdd (f m) (g m))) s)
        (qAdd (sumKeys (fun m => qAbs (f m)) s) (sumKeys (fun m => qAbs (g m)) s)) := by
  induction s with
  | nil =>
      simp only [sumKeys]
      rw [qZero_add]
      exact qLe_refl qZero
  | cons k rest ih =>
      simp only [sumKeys]
      have h1 := qAbs_add_le (f k) (g k)
      have h2 := qAdd_le_add h1 ih
      have hre : qAdd (qAdd (qAbs (f k)) (qAbs (g k)))
                      (qAdd (sumKeys (fun m => qAbs (f m)) rest) (sumKeys (fun m => qAbs (g m)) rest)) =
                 qAdd (qAdd (qAbs (f k)) (sumKeys (fun m => qAbs (f m)) rest))
                      (qAdd (qAbs (g k)) (sumKeys (fun m => qAbs (g m)) rest)) := by
        rw [qAdd_assoc, qAdd_assoc]
        congr 1
        rw [← qAdd_assoc (qAbs (g k)), qAdd_comm (qAbs (g k)),
            qAdd_assoc]
      rw [hre] at h2
      exact h2

private theorem sumKeys_mul_left (c : Q) (f : InfMon → Q) (s : List InfMon) :
    sumKeys (fun m => qMul c (f m)) s = qMul c (sumKeys f s) := by
  induction s with
  | nil => exact (qMul_zero c).symm
  | cons k rest ih =>
      simp only [sumKeys]
      rw [ih, qLeft_distrib]

private theorem sumKeys_nonneg (f : InfMon → Q) (s : List InfMon) (hf : ∀ m, qLe qZero (f m)) :
    qLe qZero (sumKeys f s) := by
  induction s with
  | nil => exact qLe_refl qZero
  | cons k rest ih =>
      simp only [sumKeys]
      have h := qAdd_le_add (hf k) ih
      rw [qZero_add] at h
      exact h

private theorem sumKeys_eq_zero_iff (f : InfMon → Q) (s : List InfMon) (hf : ∀ m, qLe qZero (f m)) :
    sumKeys f s = qZero → ∀ m, m ∈ s → f m = qZero := by
  induction s with
  | nil => intro _ _ h; cases h
  | cons k rest ih =>
      intro hsum m hm
      simp only [sumKeys] at hsum
      have hfk : f k = qZero := by
        have hle1 : qLe (f k) (qAdd (f k) (sumKeys f rest)) := by
          have := qAdd_le_add_left (f k) (sumKeys_nonneg f rest hf)
          rw [qAdd_zero] at this
          exact this
        rw [hsum] at hle1
        exact qLe_antisymm hle1 (hf k)
      rw [hfk, qZero_add] at hsum
      cases hm with
      | head => exact hfk
      | tail _ hr => exact ih hsum m hr

private def normRaw (x : InfRaw) : Q :=
  sumKeys (fun m => qAbs (coeff m x)) (dedupKeys x)

private theorem normRaw_eq_sumKeys (x : InfRaw) {s : List InfMon} (hs : noDup s)
    (hcov : ∀ m, m ∉ s → coeff m x = qZero) :
    normRaw x = sumKeys (fun m => qAbs (coeff m x)) s := by
  apply sumKeys_eq_of_support _ (noDup_dedupKeys x) hs
  · intro m hm; rw [coeff_eq_zero_of_not_mem x hm]; rfl
  · intro m hm; rw [hcov m hm]; rfl

private theorem normRaw_resp {x y : InfRaw} (h : infRawEq x y) : normRaw x = normRaw y := by
  unfold normRaw
  rw [sumKeys_congr (dedupKeys x) (fun m => congrArg qAbs (h m))]
  apply sumKeys_eq_of_support _ (noDup_dedupKeys x) (noDup_dedupKeys y)
  · intro m hm; rw [← h m, coeff_eq_zero_of_not_mem x hm]; rfl
  · intro m hm; rw [coeff_eq_zero_of_not_mem y hm]; rfl

private def canonRaw (x : InfRaw) : InfRaw :=
  (dedupKeys x).map (fun m => (m, coeff m x))

private theorem coeff_map_self {s : List InfMon} (hs : noDup s) (f : InfMon → Q) (m : InfMon) :
    coeff m (s.map (fun k => (k, f k))) = if m ∈ s then f m else qZero := by
  induction s with
  | nil => rfl
  | cons k rest ih =>
      simp only [List.map, coeff, List.mem_cons]
      by_cases hmk : m = k
      · subst hmk
        simp only [↓reduceIte, true_or]
        rw [ih hs.2]
        simp only [hs.1, ↓reduceIte, qAdd_zero]
      · simp only [hmk, ↓reduceIte, false_or]
        exact ih hs.2

private theorem infRawEq_canonRaw (x : InfRaw) : infRawEq (canonRaw x) x := by
  intro m
  unfold canonRaw
  rw [coeff_map_self (noDup_dedupKeys x) (fun k => coeff k x) m]
  split
  · rfl
  · rename_i hm
    exact (coeff_eq_zero_of_not_mem x hm).symm

private def rawL1 : InfRaw → Q
  | [] => qZero
  | (_, c) :: rest => qAdd (qAbs c) (rawL1 rest)

private theorem rawL1_canonRaw (x : InfRaw) : rawL1 (canonRaw x) = normRaw x := by
  unfold canonRaw normRaw
  induction dedupKeys x with
  | nil => rfl
  | cons k rest ih => simp only [List.map, rawL1, sumKeys, ih]

private theorem rawL1_append (x y : InfRaw) : rawL1 (x ++ y) = qAdd (rawL1 x) (rawL1 y) := by
  induction x with
  | nil => exact (qZero_add _).symm
  | cons p rest ih =>
      rcases p with ⟨m, c⟩
      simp only [List.cons_append, rawL1, ih, qAdd_assoc]

private theorem normRaw_add_le (x y : InfRaw) :
    qLe (normRaw (x ++ y)) (qAdd (normRaw x) (normRaw y)) := by
  let s := dedupKeys (x ++ y)
  have hs : noDup s := noDup_dedupKeys (x ++ y)
  have hcov_x : ∀ m, m ∉ s → coeff m x = qZero := by
    intro m hm
    apply coeff_eq_zero_of_not_mem x
    intro hmx
    have : ∀ l1 l2 : InfRaw, ∀ k, k ∈ dedupKeys l1 → k ∈ dedupKeys (l1 ++ l2) := by
      intro l1 l2 k
      induction l1 with
      | nil => intro h; cases h
      | cons p r ih =>
          rcases p with ⟨m', c'⟩
          simp only [List.cons_append, dedupKeys, mem_insertKey]
          intro h
          rcases h with rfl | hr
          · exact Or.inl rfl
          · exact Or.inr (ih hr)
    exact hm (this x y m hmx)
  have hcov_y : ∀ m, m ∉ s → coeff m y = qZero := by
    intro m hm
    apply coeff_eq_zero_of_not_mem y
    intro hmy
    have : ∀ l1 l2 : InfRaw, ∀ k, k ∈ dedupKeys l2 → k ∈ dedupKeys (l1 ++ l2) := by
      intro l1 l2 k
      induction l1 with
      | nil => exact id
      | cons p r ih =>
          rcases p with ⟨m', c'⟩
          simp only [List.cons_append, dedupKeys, mem_insertKey]
          intro h
          exact Or.inr (ih h)
    exact hm (this x y m hmy)
  rw [normRaw_eq_sumKeys x hs hcov_x, normRaw_eq_sumKeys y hs hcov_y]
  unfold normRaw
  rw [sumKeys_congr s (fun m => congrArg qAbs (coeff_append m x y))]
  exact sumKeys_add_le (fun m => coeff m x) (fun m => coeff m y) s

private theorem normRaw_singleton (m : InfMon) (c : Q) : normRaw [(m, c)] = qAbs c := by
  show qAdd (qAbs (if m = m then qAdd c qZero else qZero)) qZero = qAbs c
  simp only [↓reduceIte, qAdd_zero]

private theorem normRaw_le_rawL1 (x : InfRaw) : qLe (normRaw x) (rawL1 x) := by
  induction x with
  | nil => exact qLe_refl qZero
  | cons p rest ih =>
      rcases p with ⟨m, c⟩
      have h1 : normRaw ((m, c) :: rest) = normRaw ([(m, c)] ++ rest) := rfl
      rw [h1]
      have h2 := normRaw_add_le [(m, c)] rest
      rw [normRaw_singleton] at h2
      exact qLe_trans h2 (ratOrderedField.add_le_add_left _ _ _ ih)

private theorem rawL1_mulPairRaw_le (m1 : InfMon) (c1 : Q) (y : InfRaw) :
    qLe (rawL1 (mulPairRaw m1 c1 y)) (qMul (qAbs c1) (rawL1 y)) := by
  induction y with
  | nil =>
      simp only [mulPairRaw, rawL1, qMul_zero]
      exact qLe_refl qZero
  | cons p rest ih =>
      rcases p with ⟨m2, c2⟩
      simp only [mulPairRaw, rawL1, qLeft_distrib]
      cases infMul m1 m2 with
      | none =>
          have hnn : qLe qZero (qMul (qAbs c1) (qAbs c2)) :=
            qMul_nonneg (qAbs_nonneg c1) (qAbs_nonneg c2)
          have h1 := qAdd_le_add hnn ih
          rw [qZero_add] at h1
          exact h1
      | some m =>
          simp only [rawL1, qAbs_mul]
          exact ratOrderedField.add_le_add_left _ _ _ ih

private theorem rawL1_mulRaw_le (x y : InfRaw) :
    qLe (rawL1 (mulRaw x y)) (qMul (rawL1 x) (rawL1 y)) := by
  induction x with
  | nil =>
      simp only [mulRaw, rawL1, qZero_mul]
      exact qLe_refl qZero
  | cons p rest ih =>
      rcases p with ⟨m1, c1⟩
      simp only [mulRaw, rawL1, rawL1_append, qRight_distrib]
      exact qAdd_le_add (rawL1_mulPairRaw_le m1 c1 y) ih

private theorem coeff_mulPairRaw (m m1 : InfMon) (c1 : Q) (y : InfRaw) :
    coeff m (mulPairRaw m1 c1 y) =
      sumKeys (fun m2 => match infMul m1 m2 with | some r => if m = r then qMul c1 (coeff m2 y) else qZero | none => qZero)
        (dedupKeys y) := by
  have hgen : ∀ (y : InfRaw) (s : List InfMon), noDup s → (∀ k, k ∉ s → coeff k y = qZero) →
      coeff m (mulPairRaw m1 c1 y) =
        sumKeys (fun m2 => match infMul m1 m2 with | some r => if m = r then qMul c1 (coeff m2 y) else qZero | none => qZero) s := by
    intro y
    induction y with
    | nil =>
        intro s _ _
        symm
        apply sumKeys_zero_of_all_zero
        intro k _
        cases infMul m1 k with
        | none => rfl
        | some r =>
            split <;> simp [coeff, qMul_zero]
    | cons p rest ih =>
        intro s hs hcov
        rcases p with ⟨m2, c2⟩
        let f_rest : InfMon → Q := fun k =>
          match infMul m1 k with | some r => if m = r then qMul c1 (coeff k rest) else qZero | none => qZero
        let f_hd : InfMon → Q := fun k =>
          if k = m2 then (match infMul m1 m2 with | some r => if m = r then qMul c1 c2 else qZero | none => qZero) else qZero
        have hstep : ∀ k, (match infMul m1 k with
            | some r => if m = r then qMul c1 (coeff k ((m2, c2) :: rest)) else qZero
            | none => qZero) = qAdd (f_hd k) (f_rest k) := by
          intro k
          dsimp only [f_hd, f_rest]
          by_cases hkm : k = m2
          · subst hkm
            simp only [coeff, ↓reduceIte]
            cases infMul m1 k with
            | none => exact (qZero_add qZero).symm
            | some r =>
                by_cases hmr : m = r
                · simp only [hmr, ↓reduceIte, qLeft_distrib]
                · simp only [hmr, ↓reduceIte, qZero_add]
          · simp only [coeff, hkm, ↓reduceIte, qZero_add]
        rw [sumKeys_congr s hstep]
        have hsum_add : ∀ (g1 g2 : InfMon → Q) (l : List InfMon),
            sumKeys (fun k => qAdd (g1 k) (g2 k)) l = qAdd (sumKeys g1 l) (sumKeys g2 l) := by
          intro g1 g2 l
          induction l with
          | nil => exact (qZero_add qZero).symm
          | cons k r ihr =>
              simp only [sumKeys, ihr, qAdd_assoc]
              congr 1
              rw [← qAdd_assoc (g2 k), qAdd_comm (g2 k),
                  qAdd_assoc]
        rw [hsum_add]
        -- Handle f_hd sum and f_rest sum via insertKey m2 s if needed
        let s' := insertKey m2 s
        have hs' : noDup s' := noDup_insertKey m2 hs
        have hhd_eq : sumKeys f_hd s' =
            match infMul m1 m2 with | some r => if m = r then qMul c1 c2 else qZero | none => qZero := by
          have hmem : m2 ∈ s' := (mem_insertKey m2 m2 s).mpr (Or.inl rfl)
          rw [sumKeys_erase f_hd hs' hmem]
          have hz : sumKeys f_hd (eraseKey m2 s') = qZero := by
            apply sumKeys_zero_of_all_zero
            intro k hk
            have hne := ((mem_eraseKey hs').mp hk).1
            dsimp only [f_hd]
            simp only [hne, ↓reduceIte]
          rw [hz, qAdd_zero]
          dsimp only [f_hd]
          simp only [↓reduceIte]
        have hhd_s : sumKeys f_hd s = if m2 ∈ s then
            (match infMul m1 m2 with | some r => if m = r then qMul c1 c2 else qZero | none => qZero) else qZero := by
          split <;> rename_i hms
          · rw [sumKeys_erase f_hd hs hms]
            have hz : sumKeys f_hd (eraseKey m2 s) = qZero := by
              apply sumKeys_zero_of_all_zero
              intro k hk
              have hne := ((mem_eraseKey hs).mp hk).1
              dsimp only [f_hd]; simp only [hne, ↓reduceIte]
            rw [hz, qAdd_zero]
            dsimp only [f_hd]; simp only [↓reduceIte]
          · apply sumKeys_zero_of_all_zero
            intro k hk
            have hne : k ≠ m2 := fun h => hms (h ▸ hk)
            dsimp only [f_hd]; simp only [hne, ↓reduceIte]
        have hrest_cov : ∀ k, k ∉ s' → coeff k rest = qZero := by
          intro k hk
          have hne : k ≠ m2 := fun h => hk ((mem_insertKey m2 k s).mpr (Or.inl h))
          have hns : k ∉ s := fun h => hk ((mem_insertKey m2 k s).mpr (Or.inr h))
          have h0 := hcov k hns
          simp only [coeff, hne, ↓reduceIte] at h0
          exact h0
        have hrest_eq : coeff m (mulPairRaw m1 c1 rest) = sumKeys f_rest s' := ih s' hs' hrest_cov
        by_cases hms : m2 ∈ s
        · have hs'_eq : sumKeys f_rest s' = sumKeys f_rest s := by
            apply sumKeys_eq_of_support f_rest hs' hs
            · intro k hk
              have h0 := hrest_cov k hk
              dsimp only [f_rest]
              cases infMul m1 k with
              | none => rfl
              | some r => split <;> simp [h0, qMul_zero]
            · intro k hk
              have hns' : k ∉ s' := by
                intro hmem
                rcases (mem_insertKey m2 k s).mp hmem with rfl | hks
                · exact hk hms
                · exact hk hks
              have h0 := hrest_cov k hns'
              dsimp only [f_rest]
              cases infMul m1 k with
              | none => rfl
              | some r => split <;> simp [h0, qMul_zero]
          rw [hhd_s, if_pos hms, ← hs'_eq, ← hrest_eq]
          dsimp only [mulPairRaw]
          cases infMul m1 m2 with
          | none => exact (qZero_add _).symm
          | some r =>
              simp only [coeff]
              split
              · rfl
              · exact (qZero_add _).symm
        · -- m2 ∉ s, so coeff m2 ((m2, c2) :: rest) = qZero, i.e., c2 + coeff m2 rest = 0!
          have h0 := hcov m2 hms
          simp only [coeff, ↓reduceIte] at h0
          have hc2_neg : coeff m2 rest = qNeg c2 := by
            have h := congrArg (qAdd (qNeg c2)) h0
            rw [← qAdd_assoc, qAdd_left_neg, qZero_add,
                qAdd_zero] at h
            exact h
          have hrest_s' : sumKeys f_rest s' = qAdd (f_rest m2) (sumKeys f_rest s) := by
            have hmem : m2 ∈ s' := (mem_insertKey m2 m2 s).mpr (Or.inl rfl)
            have herase : eraseKey m2 s' = s := by
              have haux : ∀ (l : List InfMon), m2 ∉ l → eraseKey m2 (insertKey m2 l) = l := by
                intro l hl
                induction l with
                | nil => simp [insertKey, eraseKey]
                | cons k r ihl =>
                    have hne : m2 ≠ k := fun h => hl (h ▸ List.mem_cons_self)
                    have hnr : m2 ∉ r := fun h => hl (List.mem_cons_of_mem _ h)
                    simp only [insertKey, hne, ↓reduceIte, eraseKey, ihl hnr]
              exact haux s hms
            rw [sumKeys_erase f_rest hs' hmem, herase]
          -- Wait: cleaner to avoid empty branch! Let's just prove coeff_mulPairRaw directly by induction on s? No, hhd_s = 0 and f_hd m2 + f_rest m2 = 0!
          rw [hhd_s, if_neg hms, qZero_add]
          dsimp only [mulPairRaw]
          cases hm12 : infMul m1 m2 with
          | none =>
              rw [hrest_eq, hrest_s']
              dsimp only [f_rest]
              rw [hm12, qZero_add]
          | some r =>
              simp only [coeff]
              rw [hrest_eq, hrest_s']
              dsimp only [f_rest]
              rw [hm12]
              by_cases hmr : m = r
              · simp only [hmr, ↓reduceIte]
                rw [hc2_neg, ← qAdd_assoc, qMul_neg, qAdd_right_neg, qZero_add]
              · simp only [hmr, ↓reduceIte, qZero_add]
  exact hgen y (dedupKeys y) (noDup_dedupKeys y) (fun k hk => coeff_eq_zero_of_not_mem y hk)

private theorem mulRaw_resp_right {x y1 y2 : InfRaw} (hy : infRawEq y1 y2) :
    infRawEq (mulRaw x y1) (mulRaw x y2) := by
  intro m
  induction x with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨m1, c1⟩
      simp only [mulRaw, coeff_append, ih]
      congr 1
      rw [coeff_mulPairRaw, coeff_mulPairRaw]
      rw [sumKeys_congr (dedupKeys y1) (fun k => by rw [hy k])]
      apply sumKeys_eq_of_support _ (noDup_dedupKeys y1) (noDup_dedupKeys y2)
      · intro k hk
        rw [← hy k, coeff_eq_zero_of_not_mem y1 hk]
        cases infMul m1 k with
        | none => rfl
        | some r => split <;> simp [qMul_zero]
      · intro k hk
        rw [coeff_eq_zero_of_not_mem y2 hk]
        cases infMul m1 k with
        | none => rfl
        | some r => split <;> simp [qMul_zero]

private theorem coeff_mulRaw_sum (m : InfMon) (x y : InfRaw) :
    coeff m (mulRaw x y) =
      sumKeys (fun m1 => sumKeys (fun m2 =>
        match infMul m1 m2 with | some r => if m = r then qMul (coeff m1 x) (coeff m2 y) else qZero | none => qZero)
        (dedupKeys y)) (dedupKeys x) := by
  -- Prove by showing both sides are additive in x using the exact same support invariance
  have hstep : ∀ (x : InfRaw) (s : List InfMon), noDup s → (∀ k, k ∉ s → coeff k x = qZero) →
      coeff m (mulRaw x y) =
        sumKeys (fun m1 => sumKeys (fun m2 =>
          match infMul m1 m2 with | some r => if m = r then qMul (coeff m1 x) (coeff m2 y) else qZero | none => qZero)
          (dedupKeys y)) s := by
    intro x
    induction x with
    | nil =>
        intro s _ _
        symm
        apply sumKeys_zero_of_all_zero
        intro m1 _
        apply sumKeys_zero_of_all_zero
        intro m2 _
        cases infMul m1 m2 with
        | none => rfl
        | some r => by_cases hmr : m = r <;> simp [hmr, coeff, qZero_mul]
    | cons p rest ih =>
        intro s hs hcov
        rcases p with ⟨m1, c1⟩
        let G : InfMon → Q → Q := fun k c =>
          sumKeys (fun m2 => match infMul k m2 with | some r => if m = r then qMul c (coeff m2 y) else qZero | none => qZero)
            (dedupKeys y)
        have hG_zero : ∀ k, G k qZero = qZero := fun k => by
          apply sumKeys_zero_of_all_zero
          intro m2 _
          cases infMul k m2 with
          | none => rfl
          | some r => split <;> simp [qZero_mul]
        have hG_add : ∀ k a b, G k (qAdd a b) = qAdd (G k a) (G k b) := fun k a b => by
          dsimp only [G]
          induction dedupKeys y with
          | nil => exact (qZero_add qZero).symm
          | cons m2 r2 ih2 =>
              simp only [sumKeys, ih2]
              cases infMul k m2 with
              | none =>
                  rw [qZero_add, qZero_add, qZero_add]
              | some r =>
                  by_cases hmr : m = r
                  · simp only [hmr, ↓reduceIte]
                    rw [qRight_distrib, qAdd_assoc, qAdd_assoc]
                    congr 1
                    rw [← qAdd_assoc (qMul b _), qAdd_comm (qMul b _), qAdd_assoc]
                  · simp only [hmr, ↓reduceIte, qZero_add]
        have hsum_add : ∀ (g1 g2 : InfMon → Q) (l : List InfMon),
            sumKeys (fun k => qAdd (g1 k) (g2 k)) l = qAdd (sumKeys g1 l) (sumKeys g2 l) := by
          intro g1 g2 l
          induction l with
          | nil => exact (qZero_add qZero).symm
          | cons k r ihr =>
              simp only [sumKeys, ihr, qAdd_assoc]
              congr 1
              rw [← qAdd_assoc (g2 k), qAdd_comm (g2 k),
                  qAdd_assoc]
        let f_hd : InfMon → Q := fun k => if k = m1 then G m1 c1 else qZero
        let f_rest : InfMon → Q := fun k => G k (coeff k rest)
        have hpt : ∀ k, G k (coeff k ((m1, c1) :: rest)) = qAdd (f_hd k) (f_rest k) := by
          intro k
          dsimp only [f_hd, f_rest]
          by_cases hk : k = m1
          · subst hk; simp only [coeff, ↓reduceIte, hG_add]
          · simp only [coeff, hk, ↓reduceIte, qZero_add]
        show coeff m (mulPairRaw m1 c1 y ++ mulRaw rest y) = sumKeys (fun k => G k (coeff k ((m1, c1) :: rest))) s
        rw [coeff_append, coeff_mulPairRaw, sumKeys_congr s hpt, hsum_add]
        let s' := insertKey m1 s
        have hs' : noDup s' := noDup_insertKey m1 hs
        have hrest_cov : ∀ k, k ∉ s' → coeff k rest = qZero := by
          intro k hk
          have hne : k ≠ m1 := fun h => hk ((mem_insertKey m1 k s).mpr (Or.inl h))
          have hns : k ∉ s := fun h => hk ((mem_insertKey m1 k s).mpr (Or.inr h))
          have h0 := hcov k hns
          simp only [coeff, hne, ↓reduceIte] at h0
          exact h0
        have hrest_eq : coeff m (mulRaw rest y) = sumKeys f_rest s' := ih s' hs' hrest_cov
        by_cases hms : m1 ∈ s
        · have hhd : sumKeys f_hd s = G m1 c1 := by
            rw [sumKeys_erase f_hd hs hms]
            have hz : sumKeys f_hd (eraseKey m1 s) = qZero := by
              apply sumKeys_zero_of_all_zero
              intro k hk
              have hne := ((mem_eraseKey hs).mp hk).1
              dsimp only [f_hd]; simp only [hne, ↓reduceIte]
            rw [hz, qAdd_zero]
            dsimp only [f_hd]; simp only [↓reduceIte]
          have hs'_eq : sumKeys f_rest s' = sumKeys f_rest s := by
            apply sumKeys_eq_of_support f_rest hs' hs
            · intro k hk; dsimp only [f_rest]; rw [hrest_cov k hk, hG_zero]
            · intro k hk
              have hns' : k ∉ s' := by
                intro hmem
                rcases (mem_insertKey m1 k s).mp hmem with rfl | hks
                · exact hk hms
                · exact hk hks
              dsimp only [f_rest]; rw [hrest_cov k hns', hG_zero]
          rw [hhd, hrest_eq, hs'_eq]
        · have hhd : sumKeys f_hd s = qZero := by
            apply sumKeys_zero_of_all_zero
            intro k hk
            have hne : k ≠ m1 := fun h => hms (h ▸ hk)
            dsimp only [f_hd]; simp only [hne, ↓reduceIte]
          have h0 := hcov m1 hms
          simp only [coeff, ↓reduceIte] at h0
          have hc1_neg : coeff m1 rest = qNeg c1 := by
            have h := congrArg (qAdd (qNeg c1)) h0
            rw [← qAdd_assoc, qAdd_left_neg, qZero_add,
                qAdd_zero] at h
            exact h
          have hmem : m1 ∈ s' := (mem_insertKey m1 m1 s).mpr (Or.inl rfl)
          have herase : eraseKey m1 s' = s := by
            have haux : ∀ (l : List InfMon), m1 ∉ l → eraseKey m1 (insertKey m1 l) = l := by
              intro l hl
              induction l with
              | nil => simp [insertKey, eraseKey]
              | cons k r ihl =>
                  have hne : m1 ≠ k := fun h => hl (h ▸ List.mem_cons_self)
                  have hnr : m1 ∉ r := fun h => hl (List.mem_cons_of_mem _ h)
                  simp only [insertKey, hne, ↓reduceIte, eraseKey, ihl hnr]
            exact haux s hms
          rw [hhd, qZero_add, hrest_eq, sumKeys_erase f_rest hs' hmem, herase]
          dsimp only [f_rest]
          rw [hc1_neg, ← qAdd_assoc, ← hG_add, qAdd_right_neg,
              hG_zero, qZero_add]
  exact hstep x (dedupKeys x) (noDup_dedupKeys x) (fun k hk => coeff_eq_zero_of_not_mem x hk)

private theorem mulRaw_resp {x1 x2 y1 y2 : InfRaw} (hx : infRawEq x1 x2) (hy : infRawEq y1 y2) :
    infRawEq (mulRaw x1 y1) (mulRaw x2 y2) := by
  intro m
  have h1 : coeff m (mulRaw x1 y1) = coeff m (mulRaw x1 y2) := mulRaw_resp_right hy m
  rw [h1, coeff_mulRaw_sum, coeff_mulRaw_sum]
  rw [sumKeys_congr (dedupKeys x1) (fun m1 => sumKeys_congr (dedupKeys y2) (fun m2 => by rw [hx m1]))]
  apply sumKeys_eq_of_support _ (noDup_dedupKeys x1) (noDup_dedupKeys x2)
  · intro m1 hm1
    apply sumKeys_zero_of_all_zero
    intro m2 _
    rw [← hx m1, coeff_eq_zero_of_not_mem x1 hm1]
    cases infMul m1 m2 with
    | none => rfl
    | some r => split <;> simp [qZero_mul]
  · intro m1 hm1
    apply sumKeys_zero_of_all_zero
    intro m2 _
    rw [coeff_eq_zero_of_not_mem x2 hm1]
    cases infMul m1 m2 with
    | none => rfl
    | some r => split <;> simp [qZero_mul]

private theorem mulPairRaw_append (m1 : InfMon) (c1 : Q) (y1 y2 : InfRaw) :
    mulPairRaw m1 c1 (y1 ++ y2) = mulPairRaw m1 c1 y1 ++ mulPairRaw m1 c1 y2 := by
  induction y1 with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨m2, c2⟩
      simp only [List.cons_append, mulPairRaw]
      cases infMul m1 m2 with
      | none => exact ih
      | some m => simp only [List.cons_append, ih]

private theorem mulRaw_append_left (x1 x2 y : InfRaw) :
    mulRaw (x1 ++ x2) y = mulRaw x1 y ++ mulRaw x2 y := by
  induction x1 with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨m1, c1⟩
      simp only [List.cons_append, mulRaw, ih, List.append_assoc]

private theorem mulRaw_append_right (x y1 y2 : InfRaw) :
    infRawEq (mulRaw x (y1 ++ y2)) (mulRaw x y1 ++ mulRaw x y2) := by
  intro m
  induction x with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨m1, c1⟩
      simp only [mulRaw, mulPairRaw_append, coeff_append, ih]
      rw [qAdd_assoc, qAdd_assoc]
      congr 1
      rw [← qAdd_assoc (coeff m (mulPairRaw m1 c1 y2)),
          qAdd_comm (coeff m (mulPairRaw m1 c1 y2)),
          qAdd_assoc]

private theorem mulPairRaw_assoc_single (m1 m2 : InfMon) (c1 c2 : Q) (z : InfRaw) :
    (match infMul m1 m2 with
     | none => []
     | some m12 => mulPairRaw m12 (qMul c1 c2) z) =
    mulRaw [(m1, c1)] (mulPairRaw m2 c2 z) := by
  induction z with
  | nil =>
      simp only [mulPairRaw, mulRaw, List.append_nil]
      cases infMul m1 m2 <;> rfl
  | cons p rest ih =>
      rcases p with ⟨m3, c3⟩
      simp only [mulPairRaw, mulRaw, List.append_nil] at ih ⊢
      have hassoc := infMulOpt_assoc (some m1) (some m2) (some m3)
      dsimp only [infMulOpt] at hassoc
      cases hm12 : infMul m1 m2 with
      | none =>
          rw [hm12] at hassoc ih
          cases hm23 : infMul m2 m3 with
          | none => exact ih
          | some m23 =>
              rw [hm23] at hassoc
              simp only [mulPairRaw, ← hassoc]
              exact ih
      | some m12 =>
          rw [hm12] at hassoc ih
          cases hm23 : infMul m2 m3 with
          | none =>
              rw [hm23] at hassoc
              simp only [hassoc]
              exact ih
          | some m23 =>
              rw [hm23] at hassoc
              simp only [mulPairRaw, hassoc, qMul_assoc]
              cases infMul m1 m23 with
              | none => exact ih
              | some r => simp only [ih]

private theorem mulRaw_assoc (x y z : InfRaw) :
    infRawEq (mulRaw (mulRaw x y) z) (mulRaw x (mulRaw y z)) := by
  induction x with
  | nil => intro _; rfl
  | cons p rest ih =>
      rcases p with ⟨m1, c1⟩
      intro m
      simp only [mulRaw, mulRaw_append_left, coeff_append, ih m]
      congr 1
      clear ih
      induction y with
      | nil => rfl
      | cons q ry ihy =>
          rcases q with ⟨m2, c2⟩
          simp only [mulPairRaw, mulRaw]
          have h1 : coeff m (mulRaw (mulPairRaw m1 c1 [(m2, c2)] ++ mulPairRaw m1 c1 ry) z) =
              qAdd (coeff m (mulRaw (mulPairRaw m1 c1 [(m2, c2)]) z))
                   (coeff m (mulRaw (mulPairRaw m1 c1 ry) z)) := by
            rw [mulRaw_append_left, coeff_append]
          have h2 : coeff m (mulPairRaw m1 c1 (mulPairRaw m2 c2 z ++ mulRaw ry z)) =
              qAdd (coeff m (mulPairRaw m1 c1 (mulPairRaw m2 c2 z)))
                   (coeff m (mulPairRaw m1 c1 (mulRaw ry z))) := by
            rw [mulPairRaw_append, coeff_append]
          have hhead : mulRaw (mulPairRaw m1 c1 [(m2, c2)]) z = mulPairRaw m1 c1 (mulPairRaw m2 c2 z) := by
            have := mulPairRaw_assoc_single m1 m2 c1 c2 z
            simp only [mulPairRaw, mulRaw, List.append_nil] at this ⊢
            cases hm : infMul m1 m2 <;> simp only [hm, mulRaw, List.append_nil] at this ⊢ <;> exact this
          cases hm : infMul m1 m2 with
          | none =>
              rw [h2, ihy]
              have hzero : mulPairRaw m1 c1 (mulPairRaw m2 c2 z) = [] := by
                rw [← hhead]; simp [mulPairRaw, hm, mulRaw]
              rw [hzero]
              exact (qZero_add _).symm
          | some m12 =>
              simp only [mulRaw, coeff_append, ihy]
              rw [h2]
              congr 1
              rw [← hhead]
              simp only [mulPairRaw, hm, mulRaw, List.append_nil]

private theorem starRaw_mulRaw (x y : InfRaw) :
    infRawEq (starRaw (mulRaw x y)) (mulRaw (starRaw y) (starRaw x)) := by
  intro m
  rw [coeff_starRaw, coeff_mulRaw_sum, coeff_mulRaw_sum]
  -- Swap double sum and reindex via infStar
  have hswap : ∀ (f : InfMon → InfMon → Q) (s1 s2 : List InfMon),
      sumKeys (fun a => sumKeys (fun b => f a b) s2) s1 =
      sumKeys (fun b => sumKeys (fun a => f a b) s1) s2 := by
    intro f s1 s2
    induction s1 with
    | nil =>
        symm
        exact sumKeys_zero_of_all_zero _ s2 (fun _ _ => rfl)
    | cons a r1 ih1 =>
        simp only [sumKeys, ih1]
        clear ih1
        induction s2 with
        | nil => exact qZero_add qZero
        | cons b r2 ih2 =>
            simp only [sumKeys]
            rw [qAdd_assoc (f a b), ← qAdd_assoc (sumKeys (fun b => f a b) r2),
                qAdd_comm (sumKeys (fun b => f a b) r2) (sumKeys (fun a => f a b) r1),
                qAdd_assoc (sumKeys (fun a => f a b) r1), ih2, qAdd_assoc]
  rw [hswap]
  have hmap_noDup : ∀ {s : List InfMon}, noDup s → noDup (s.map infStar) := by
    intro s hs
    induction s with
    | nil => trivial
    | cons k r ih =>
        refine ⟨?_, ih hs.2⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨k', hk', heq⟩
        have hk : k' = k := by
          have := congrArg infStar heq
          rw [infStar_infStar, infStar_infStar] at this
          exact this
        exact hs.1 (hk ▸ hk')
  have hmap_sum : ∀ (g : InfMon → Q) (s : List InfMon),
      sumKeys (fun k => g (infStar k)) s = sumKeys g (s.map infStar) := by
    intro g s
    induction s with
    | nil => rfl
    | cons k r ih => simp only [List.map, sumKeys, ih]
  -- Transform inner and outer sums to star-reindexed sums
  have hinner : ∀ m2,
      sumKeys (fun m1 => match infMul m1 m2 with
        | some r => if infStar m = r then qMul (coeff m1 x) (coeff m2 y) else qZero
        | none => qZero) (dedupKeys x) =
      sumKeys (fun m1' => match infMul (infStar m2) m1' with
        | some r' => if m = r' then qMul (coeff m2 y) (coeff m1' (starRaw x)) else qZero
        | none => qZero) (dedupKeys (starRaw x)) := by
    intro m2
    have heq1 : ∀ m1,
        (match infMul m1 m2 with
         | some r => if infStar m = r then qMul (coeff m1 x) (coeff m2 y) else qZero
         | none => qZero) =
        (match infMul (infStar m2) (infStar m1) with
         | some r' => if m = r' then qMul (coeff m2 y) (coeff (infStar m1) (starRaw x)) else qZero
         | none => qZero) := by
      intro m1
      rw [← infStar_infMul m1 m2, coeff_starRaw, infStar_infStar, qMul_comm]
      cases infMul m1 m2 with
      | none => rfl
      | some r =>
          dsimp only [Option.map]
          by_cases h : infStar m = r
          · have h' : m = infStar r := by rw [← h, infStar_infStar]
            rw [if_pos h, if_pos h']
          · have h' : m ≠ infStar r := fun heq => h (by rw [heq, infStar_infStar])
            rw [if_neg h, if_neg h']
    rw [sumKeys_congr (dedupKeys x) heq1]
    rw [hmap_sum (fun k => match infMul (infStar m2) k with
        | some r' => if m = r' then qMul (coeff m2 y) (coeff k (starRaw x)) else qZero
        | none => qZero) (dedupKeys x)]
    apply sumKeys_eq_of_support _ (hmap_noDup (noDup_dedupKeys x)) (noDup_dedupKeys (starRaw x))
    · intro k hk
      have hkx : infStar k ∉ dedupKeys x := fun hm => hk (List.mem_map.mpr ⟨infStar k, hm, infStar_infStar k⟩)
      rw [coeff_starRaw, coeff_eq_zero_of_not_mem x hkx]
      cases infMul (infStar m2) k with
      | none => rfl
      | some r' => split <;> simp [qMul_zero]
    · intro k hk
      rw [coeff_eq_zero_of_not_mem (starRaw x) hk]
      cases infMul (infStar m2) k with
      | none => rfl
      | some r' => split <;> simp [qMul_zero]
  rw [sumKeys_congr (dedupKeys y) hinner]
  have houter : ∀ m2,
      sumKeys (fun m1' => match infMul (infStar m2) m1' with
        | some r' => if m = r' then qMul (coeff m2 y) (coeff m1' (starRaw x)) else qZero
        | none => qZero) (dedupKeys (starRaw x)) =
      sumKeys (fun m1' => match infMul (infStar m2) m1' with
        | some r' => if m = r' then qMul (coeff (infStar m2) (starRaw y)) (coeff m1' (starRaw x)) else qZero
        | none => qZero) (dedupKeys (starRaw x)) := by
    intro m2
    rw [coeff_starRaw, infStar_infStar]
  rw [sumKeys_congr (dedupKeys y) houter]
  rw [hmap_sum (fun k => sumKeys (fun m1' => match infMul k m1' with
        | some r' => if m = r' then qMul (coeff k (starRaw y)) (coeff m1' (starRaw x)) else qZero
        | none => qZero) (dedupKeys (starRaw x))) (dedupKeys y)]
  apply sumKeys_eq_of_support _ (hmap_noDup (noDup_dedupKeys y)) (noDup_dedupKeys (starRaw y))
  · intro k hk
    have hky : infStar k ∉ dedupKeys y := fun hm => hk (List.mem_map.mpr ⟨infStar k, hm, infStar_infStar k⟩)
    apply sumKeys_zero_of_all_zero
    intro m1' _
    rw [coeff_starRaw, coeff_eq_zero_of_not_mem y hky]
    cases infMul k m1' with
    | none => rfl
    | some r' => split <;> simp [qZero_mul]
  · intro k hk
    apply sumKeys_zero_of_all_zero
    intro m1' _
    rw [coeff_eq_zero_of_not_mem (starRaw y) hk]
    cases infMul k m1' with
    | none => rfl
    | some r' => split <;> simp [qZero_mul]

private def infAlgZero : QInfAlg := Quotient.mk infSetoid []
private def infAlgOne : QInfAlg := Quotient.mk infSetoid [(infOne, qOne)]

private def infAlgAdd : QInfAlg → QInfAlg → QInfAlg :=
  Quotient.lift₂ (fun x y => Quotient.mk infSetoid (x ++ y))
    (fun _ _ _ _ hx hy => Quotient.sound (fun m => by rw [coeff_append, coeff_append, hx m, hy m]))

private def infAlgNeg : QInfAlg → QInfAlg :=
  Quotient.lift (fun x => Quotient.mk infSetoid (negRaw x))
    (fun _ _ hx => Quotient.sound (fun m => by rw [coeff_negRaw, coeff_negRaw, hx m]))

private def infAlgSmul (c : Q) : QInfAlg → QInfAlg :=
  Quotient.lift (fun x => Quotient.mk infSetoid (smulRaw c x))
    (fun _ _ hx => Quotient.sound (fun m => by rw [coeff_smulRaw, coeff_smulRaw, hx m]))

private def infAlgMul : QInfAlg → QInfAlg → QInfAlg :=
  Quotient.lift₂ (fun x y => Quotient.mk infSetoid (mulRaw x y))
    (fun _ _ _ _ hx hy => Quotient.sound (mulRaw_resp hx hy))

private def infAlgStar : QInfAlg → QInfAlg :=
  Quotient.lift (fun x => Quotient.mk infSetoid (starRaw x))
    (fun _ _ hx => Quotient.sound (fun m => by rw [coeff_starRaw, coeff_starRaw, hx (infStar m)]))

private def infAlgNorm : QInfAlg → Q :=
  Quotient.lift normRaw (fun _ _ hx => normRaw_resp hx)

private def infUnitalAlg : UnitalNormedStarAlg ratStarField where
  V := QInfAlg
  zero := infAlgZero
  add := infAlgAdd
  neg := infAlgNeg
  smul := infAlgSmul
  mul := infAlgMul
  star := infAlgStar
  norm := infAlgNorm
  one := infAlgOne
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (fun m => by
      simp only [coeff_append]
      exact qAdd_assoc _ _ _))
  zero_add := fun a => Quotient.inductionOn a (fun x =>
    Quotient.sound (fun m => by
      simp only [coeff_append, coeff]
      exact qZero_add _))
  add_comm := fun a b => Quotient.inductionOn₂ a b (fun x y =>
    Quotient.sound (fun m => by
      simp only [coeff_append]
      exact qAdd_comm _ _))
  add_left_neg := fun a => Quotient.inductionOn a (fun x =>
    Quotient.sound (fun m => by
      simp only [coeff_append, coeff_negRaw, coeff]
      exact qAdd_left_neg _))
  one_smul := fun a => Quotient.inductionOn a (fun x =>
    Quotient.sound (fun m => by
      show coeff m (smulRaw qOne x) = coeff m x
      rw [coeff_smulRaw, qOne_mul]))
  mul_smul := fun (c d : Q) a => Quotient.inductionOn a (fun x =>
    Quotient.sound (fun m => by
      show coeff m (smulRaw (qMul c d) x) = coeff m (smulRaw c (smulRaw d x))
      rw [coeff_smulRaw, coeff_smulRaw, coeff_smulRaw, qMul_assoc]))
  smul_add := fun (c : Q) a b => Quotient.inductionOn₂ a b (fun x y =>
    Quotient.sound (fun m => by
      show coeff m (smulRaw c (x ++ y)) = coeff m (smulRaw c x ++ smulRaw c y)
      rw [coeff_smulRaw, coeff_append, coeff_append, coeff_smulRaw, coeff_smulRaw, qLeft_distrib]))
  add_smul := fun (c d : Q) a => Quotient.inductionOn a (fun x =>
    Quotient.sound (fun m => by
      show coeff m (smulRaw (qAdd c d) x) = coeff m (smulRaw c x ++ smulRaw d x)
      rw [coeff_smulRaw, coeff_append, coeff_smulRaw, coeff_smulRaw, qRight_distrib]))
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (mulRaw_assoc x y z))
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (mulRaw_append_right x y z))
  right_distrib := fun a b c => Quotient.inductionOn₃ a b c (fun x y z =>
    Quotient.sound (fun m => by rw [mulRaw_append_left]))
  smul_mul := fun (c : Q) a b => Quotient.inductionOn₂ a b (fun x y =>
    Quotient.sound (fun m => by
      show coeff m (mulRaw (smulRaw c x) y) = coeff m (smulRaw c (mulRaw x y))
      rw [coeff_smulRaw, coeff_mulRaw_sum, coeff_mulRaw_sum, ← sumKeys_mul_left]
      have h1 : ∀ m1, qMul c (sumKeys (fun m2 => match infMul m1 m2 with
          | some r => if m = r then qMul (coeff m1 x) (coeff m2 y) else qZero | none => qZero) (dedupKeys y)) =
        sumKeys (fun m2 => match infMul m1 m2 with
          | some r => if m = r then qMul (coeff m1 (smulRaw c x)) (coeff m2 y) else qZero | none => qZero) (dedupKeys y) := by
        intro m1
        rw [← sumKeys_mul_left]
        apply sumKeys_congr
        intro m2
        rw [coeff_smulRaw]
        cases infMul m1 m2 with
        | none => exact qMul_zero c
        | some r =>
            by_cases hmr : m = r
            · simp only [hmr, ↓reduceIte, qMul_assoc]
            · simp only [hmr, ↓reduceIte, qMul_zero]
      rw [sumKeys_congr (dedupKeys x) h1]
      apply sumKeys_eq_of_support _ (noDup_dedupKeys (smulRaw c x)) (noDup_dedupKeys x)
      · intro m1 hm1
        apply sumKeys_zero_of_all_zero
        intro m2 _
        rw [coeff_eq_zero_of_not_mem (smulRaw c x) hm1]
        cases infMul m1 m2 with
        | none => rfl
        | some r => split <;> simp [qZero_mul]
      · intro m1 hm1
        apply sumKeys_zero_of_all_zero
        intro m2 _
        rw [coeff_smulRaw, coeff_eq_zero_of_not_mem x hm1, qMul_zero]
        cases infMul m1 m2 with
        | none => rfl
        | some r => split <;> simp [qZero_mul]))
  mul_smul_right := fun (c : Q) a b => Quotient.inductionOn₂ a b (fun x y =>
    Quotient.sound (fun m => by
      show coeff m (mulRaw x (smulRaw c y)) = coeff m (smulRaw c (mulRaw x y))
      rw [coeff_smulRaw, coeff_mulRaw_sum, coeff_mulRaw_sum, ← sumKeys_mul_left]
      apply sumKeys_congr
      intro m1
      rw [← sumKeys_mul_left]
      have h1 : ∀ m2, qMul c (match infMul m1 m2 with
          | some r => if m = r then qMul (coeff m1 x) (coeff m2 y) else qZero | none => qZero) =
        (match infMul m1 m2 with
          | some r => if m = r then qMul (coeff m1 x) (coeff m2 (smulRaw c y)) else qZero | none => qZero) := by
        intro m2
        rw [coeff_smulRaw]
        cases infMul m1 m2 with
        | none => exact qMul_zero c
        | some r =>
            by_cases hmr : m = r
            · simp only [hmr, ↓reduceIte]
              rw [← qMul_assoc, qMul_comm c (coeff m1 x), qMul_assoc]
            · simp only [hmr, ↓reduceIte, qMul_zero]
      rw [sumKeys_congr (dedupKeys y) h1]
      apply sumKeys_eq_of_support _ (noDup_dedupKeys (smulRaw c y)) (noDup_dedupKeys y)
      · intro m2 hm2
        rw [coeff_eq_zero_of_not_mem (smulRaw c y) hm2]
        cases infMul m1 m2 with
        | none => rfl
        | some r => split <;> simp [qMul_zero]
      · intro m2 hm2
        rw [coeff_smulRaw, coeff_eq_zero_of_not_mem y hm2, qMul_zero]
        cases infMul m1 m2 with
        | none => rfl
        | some r => split <;> simp [qMul_zero]))
  star_add := fun a b => Quotient.inductionOn₂ a b (fun x y =>
    Quotient.sound (fun m => by
      rw [coeff_starRaw, coeff_append, coeff_append, coeff_starRaw, coeff_starRaw]))
  star_smul := fun (c : Q) a => Quotient.inductionOn a (fun x =>
    Quotient.sound (fun m => by
      show coeff m (starRaw (smulRaw c x)) = coeff m (smulRaw c (starRaw x))
      rw [coeff_starRaw, coeff_smulRaw, coeff_smulRaw, coeff_starRaw]))
  star_mul := fun a b => Quotient.inductionOn₂ a b (fun x y =>
    Quotient.sound (starRaw_mulRaw x y))
  star_star := fun a => Quotient.inductionOn a (fun x =>
    Quotient.sound (fun m => by
      rw [coeff_starRaw, coeff_starRaw, infStar_infStar]))
  norm_nonneg := fun a => Quotient.inductionOn a (fun x =>
    sumKeys_nonneg (fun m => qAbs (coeff m x)) (dedupKeys x) (fun m => qAbs_nonneg _))
  norm_zero := rfl
  norm_eq_zero := fun a => Quotient.inductionOn a (fun x hx => by
    apply Quotient.sound
    intro m
    show coeff m x = qZero
    by_cases hm : m ∈ dedupKeys x
    · have h0 := sumKeys_eq_zero_iff (fun k => qAbs (coeff k x)) (dedupKeys x)
        (fun k => qAbs_nonneg _) hx m hm
      exact qAbs_eq_zero _ h0
    · exact coeff_eq_zero_of_not_mem x hm)
  norm_neg := fun a => Quotient.inductionOn a (fun x => by
    show normRaw (negRaw x) = normRaw x
    have hpt : ∀ m, qAbs (coeff m (negRaw x)) = qAbs (coeff m x) := by
      intro m
      rw [coeff_negRaw]
      exact qAbs_neg (coeff m x)
    unfold normRaw
    rw [sumKeys_congr (dedupKeys (negRaw x)) hpt]
    apply sumKeys_eq_of_support _ (noDup_dedupKeys (negRaw x)) (noDup_dedupKeys x)
    · intro m hm
      have h0 := coeff_eq_zero_of_not_mem (negRaw x) hm
      rw [coeff_negRaw] at h0
      have h1 : coeff m x = qZero := by
        have := congrArg qNeg h0
        rw [qNeg_neg, qNeg_zero] at this
        exact this
      rw [h1]; rfl
    · intro m hm; rw [coeff_eq_zero_of_not_mem x hm]; rfl)
  norm_add_le := fun a b => Quotient.inductionOn₂ a b (fun x y => normRaw_add_le x y)
  norm_smul := fun (c : Q) a => Quotient.inductionOn a (fun x => by
    show normRaw (smulRaw c x) = qMul (qAbs c) (normRaw x)
    unfold normRaw
    rw [← sumKeys_mul_left]
    have hpt : ∀ m, qAbs (coeff m (smulRaw c x)) = qMul (qAbs c) (qAbs (coeff m x)) := by
      intro m; rw [coeff_smulRaw, qAbs_mul]
    rw [sumKeys_congr (dedupKeys (smulRaw c x)) hpt]
    apply sumKeys_eq_of_support _ (noDup_dedupKeys (smulRaw c x)) (noDup_dedupKeys x)
    · intro m hm
      rw [← hpt m, coeff_eq_zero_of_not_mem (smulRaw c x) hm]; rfl
    · intro m hm
      rw [coeff_eq_zero_of_not_mem x hm, qAbs_zero, qMul_zero])
  norm_mul_le := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    show qLe (normRaw (mulRaw x y)) (qMul (normRaw x) (normRaw y))
    have heq : normRaw (mulRaw x y) = normRaw (mulRaw (canonRaw x) (canonRaw y)) :=
      normRaw_resp (mulRaw_resp (fun m => (infRawEq_canonRaw x m).symm) (fun m => (infRawEq_canonRaw y m).symm))
    rw [heq, ← rawL1_canonRaw x, ← rawL1_canonRaw y]
    exact qLe_trans (normRaw_le_rawL1 _) (rawL1_mulRaw_le _ _))
  norm_star := fun a => Quotient.inductionOn a (fun x => by
    show normRaw (starRaw x) = normRaw x
    have hmap_noDup : ∀ {s : List InfMon}, noDup s → noDup (s.map infStar) := by
      intro s hs
      induction s with
      | nil => trivial
      | cons k r ih =>
          refine ⟨?_, ih hs.2⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨k', hk', heq⟩
          have hk : k' = k := by
            have := congrArg infStar heq
            rw [infStar_infStar, infStar_infStar] at this
            exact this
          exact hs.1 (hk ▸ hk')
    have hmap_sum : ∀ (g : InfMon → Q) (s : List InfMon),
        sumKeys (fun k => g (infStar k)) s = sumKeys g (s.map infStar) := by
      intro g s
      induction s with
      | nil => rfl
      | cons k r ih => simp only [List.map, sumKeys, ih]
    unfold normRaw
    rw [sumKeys_congr (dedupKeys (starRaw x)) (fun m => congrArg qAbs (coeff_starRaw m x))]
    rw [hmap_sum (fun k => qAbs (coeff k x)) (dedupKeys (starRaw x))]
    apply sumKeys_eq_of_support _ (hmap_noDup (noDup_dedupKeys (starRaw x))) (noDup_dedupKeys x)
    · intro k hk
      have hks : infStar k ∉ dedupKeys (starRaw x) :=
        fun hm => hk (List.mem_map.mpr ⟨infStar k, hm, infStar_infStar k⟩)
      have h0 := coeff_eq_zero_of_not_mem (starRaw x) hks
      rw [coeff_starRaw, infStar_infStar] at h0
      rw [h0]; rfl
    · intro k hk; rw [coeff_eq_zero_of_not_mem x hk]; rfl)
  one_mul := fun a => Quotient.inductionOn a (fun x => by
    apply Quotient.sound
    intro m
    show coeff m (mulRaw [(infOne, qOne)] x) = coeff m x
    rw [coeff_mulRaw_sum]
    simp only [dedupKeys, insertKey, sumKeys, coeff, ↓reduceIte, qAdd_zero]
    rw [sumKeys_congr (dedupKeys x) (fun m2 => by
      rw [infMul_one_left, qOne_mul])]
    by_cases hm : m ∈ dedupKeys x
    · rw [sumKeys_erase _ (noDup_dedupKeys x) hm]
      simp only [↓reduceIte]
      have hz : sumKeys (fun m2 => if m = m2 then coeff m2 x else qZero) (eraseKey m (dedupKeys x)) = qZero := by
        apply sumKeys_zero_of_all_zero
        intro k hk
        have hne : m ≠ k := fun h => ((mem_eraseKey (noDup_dedupKeys x)).mp hk).1 h.symm
        simp only [hne, ↓reduceIte]
      rw [hz, qAdd_zero]
    · rw [coeff_eq_zero_of_not_mem x hm]
      apply sumKeys_zero_of_all_zero
      intro k hk
      have hne : m ≠ k := fun h => hm (h ▸ hk)
      simp only [hne, ↓reduceIte])
  mul_one := fun a => Quotient.inductionOn a (fun x => by
    apply Quotient.sound
    intro m
    show coeff m (mulRaw x [(infOne, qOne)]) = coeff m x
    rw [coeff_mulRaw_sum]
    simp only [dedupKeys, insertKey, sumKeys, coeff, ↓reduceIte, qAdd_zero]
    rw [sumKeys_congr (dedupKeys x) (fun m1 => by
      rw [infMul_one_right, qMul_one])]
    by_cases hm : m ∈ dedupKeys x
    · rw [sumKeys_erase _ (noDup_dedupKeys x) hm]
      simp only [↓reduceIte]
      have hz : sumKeys (fun m1 => if m = m1 then coeff m1 x else qZero) (eraseKey m (dedupKeys x)) = qZero := by
        apply sumKeys_zero_of_all_zero
        intro k hk
        have hne : m ≠ k := fun h => ((mem_eraseKey (noDup_dedupKeys x)).mp hk).1 h.symm
        simp only [hne, ↓reduceIte]
      rw [hz, qAdd_zero]
    · rw [coeff_eq_zero_of_not_mem x hm]
      apply sumKeys_zero_of_all_zero
      intro k hk
      have hne : m ≠ k := fun h => hm (h ▸ hk)
      simp only [hne, ↓reduceIte])
  star_one := Quotient.sound (fun m => by
    show coeff m [(infStar infOne, qOne)] = coeff m [(infOne, qOne)]
    have h1 : infStar infOne = infOne := evalInf_ext (fun _ => rfl)
    rw [h1])
  norm_one := by
    show normRaw [(infOne, qOne)] = qOne
    rw [normRaw_singleton]; rfl

private def rawMaxKey : InfRaw → Nat
  | [] => 0
  | (m, _) :: rest => max (infMaxKey m) (rawMaxKey rest)

private theorem infRaw_exists_bound (l : List QInfAlg) :
    ∃ K : Nat, ∀ a : QInfAlg, a ∈ l →
      ∃ x : InfRaw, a = Quotient.mk infSetoid x ∧ rawMaxKey x ≤ K := by
  induction l with
  | nil => exact ⟨0, fun _ h => absurd h ((fun h => by cases h))⟩
  | cons a as ih =>
      rcases ih with ⟨K, hK⟩
      refine Quotient.inductionOn a (fun x => ?_)
      refine ⟨max (rawMaxKey x) K, fun b hb => ?_⟩
      cases hb with
      | head => exact ⟨x, rfl, Nat.le_max_left _ _⟩
      | tail _ hbs =>
          rcases hK b hbs with ⟨y, hy, hle⟩
          exact ⟨y, hy, Nat.le_trans hle (Nat.le_max_right _ _)⟩

private theorem infGen_comm_raw (k : Nat) (b : Bool) (x : InfRaw) (hk : rawMaxKey x ≤ k) :
    infRawEq (mulRaw [(infGen k b, qOne)] x) (mulRaw x [(infGen k b, qOne)]) := by
  induction x with
  | nil => intro _; rfl
  | cons p rest ih =>
      rcases p with ⟨m, c⟩
      simp only [rawMaxKey] at hk
      intro m0
      simp only [mulRaw, mulPairRaw, List.append_nil, coeff_append]
      have hcomm := infGen_comm k b m (Nat.le_trans (Nat.le_max_left _ _) hk)
      have hrest := ih (Nat.le_trans (Nat.le_max_right _ _) hk) m0
      simp only [mulRaw, List.append_nil] at hrest
      rw [hcomm, qOne_mul, qMul_one]
      cases hm : infMul m (infGen k b) with
      | none => dsimp only [coeff]; rw [qZero_add]; exact hrest
      | some r =>
          dsimp only
          simp only [coeff]
          split
          · rw [hrest, qAdd_zero]
          · rw [hrest, qZero_add]

private theorem infUnitalAlg_asymp : HasAsympCentralIsometries infUnitalAlg := by
  intro l eps heps
  rcases infRaw_exists_bound l with ⟨K, hK⟩
  let s1 : QInfAlg := Quotient.mk infSetoid [(infGen K false, qOne)]
  let s2 : QInfAlg := Quotient.mk infSetoid [(infGen K true, qOne)]
  refine ⟨s1, s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Quotient.sound
    intro m
    show coeff m (mulRaw (starRaw [(infGen K false, qOne)]) [(infGen K false, qOne)]) =
         coeff m [(infOne, qOne)]
    simp only [starRaw, List.map, mulRaw, mulPairRaw, infGen_star_self,
               qOne_mul, List.append_nil]
  · apply Quotient.sound
    intro m
    show coeff m (mulRaw (starRaw [(infGen K true, qOne)]) [(infGen K true, qOne)]) =
         coeff m [(infOne, qOne)]
    simp only [starRaw, List.map, mulRaw, mulPairRaw, infGen_star_self,
               qOne_mul, List.append_nil]
  · apply Quotient.sound
    intro m
    show coeff m (mulRaw (starRaw [(infGen K false, qOne)]) [(infGen K true, qOne)]) = coeff m []
    simp only [starRaw, List.map, mulRaw, mulPairRaw, infGen_star_orth, List.append_nil]
  · show qLe (normRaw [(infGen K false, qOne)]) qOne
    rw [normRaw_singleton]; exact qLe_refl qOne
  · show qLe (normRaw [(infGen K true, qOne)]) qOne
    rw [normRaw_singleton]; exact qLe_refl qOne
  · intro a ha
    rcases hK a ha with ⟨x, rfl, hle⟩
    have hc1 : infUnitalAlg.mul s1 (Quotient.mk infSetoid x) =
               infUnitalAlg.mul (Quotient.mk infSetoid x) s1 :=
      Quotient.sound (infGen_comm_raw K false x hle)
    have hc2 : infUnitalAlg.mul s2 (Quotient.mk infSetoid x) =
               infUnitalAlg.mul (Quotient.mk infSetoid x) s2 :=
      Quotient.sound (infGen_comm_raw K true x hle)
    rw [hc1, hc2, nsa_sub_self, nsa_sub_self, infUnitalAlg.norm_zero]
    exact ⟨heps, heps⟩

/-! ### 6.4 Non-Simple Tensor Product Witness and Main Solution -/

private def ratPairAlg : NormedStarAlg ratStarField where
  V := Q × Q
  zero := (qZero, qZero)
  add := fun x y => (qAdd x.1 y.1, qAdd x.2 y.2)
  neg := fun x => (qNeg x.1, qNeg x.2)
  smul := fun c x => (qMul c x.1, qMul c x.2)
  mul := fun x y => (qMul x.1 y.1, qMul x.2 y.2)
  star := id
  norm := fun x => qMax (qAbs x.1) (qAbs x.2)
  add_assoc := fun x y z => Prod.ext (qAdd_assoc _ _ _) (qAdd_assoc _ _ _)
  zero_add := fun x => Prod.ext (qZero_add _) (qZero_add _)
  add_comm := fun x y => Prod.ext (qAdd_comm _ _) (qAdd_comm _ _)
  add_left_neg := fun x => Prod.ext (qAdd_left_neg _) (qAdd_left_neg _)
  one_smul := fun x => Prod.ext (qOne_mul _) (qOne_mul _)
  mul_smul := fun a b x => Prod.ext (qMul_assoc _ _ _) (qMul_assoc _ _ _)
  smul_add := fun a x y => Prod.ext (qLeft_distrib _ _ _) (qLeft_distrib _ _ _)
  add_smul := fun a b x => Prod.ext (qRight_distrib _ _ _) (qRight_distrib _ _ _)
  mul_assoc := fun x y z => Prod.ext (qMul_assoc _ _ _) (qMul_assoc _ _ _)
  left_distrib := fun x y z => Prod.ext (qLeft_distrib _ _ _) (qLeft_distrib _ _ _)
  right_distrib := fun x y z => Prod.ext (qRight_distrib _ _ _) (qRight_distrib _ _ _)
  smul_mul := fun a x y => Prod.ext (qMul_assoc _ _ _) (qMul_assoc _ _ _)
  mul_smul_right := fun (a : Q) x y => Prod.ext
    (by show qMul x.1 (qMul a y.1) = qMul a (qMul x.1 y.1)
        rw [← qMul_assoc, qMul_comm x.1 a, qMul_assoc])
    (by show qMul x.2 (qMul a y.2) = qMul a (qMul x.2 y.2)
        rw [← qMul_assoc, qMul_comm x.2 a, qMul_assoc])
  star_add := fun _ _ => rfl
  star_smul := fun _ _ => rfl
  star_mul := fun x y => Prod.ext (qMul_comm _ _) (qMul_comm _ _)
  star_star := fun _ => rfl
  norm_nonneg := fun x => qMax_nonneg (qAbs_nonneg x.1)
  norm_zero := qMax_self qZero
  norm_eq_zero := fun x hx => by
    rcases qMax_eq_zero (qAbs_nonneg x.1) (qAbs_nonneg x.2) hx with ⟨h1, h2⟩
    exact Prod.ext (qAbs_eq_zero _ h1) (qAbs_eq_zero _ h2)
  norm_neg := fun x => by
    show qMax (qAbs (qNeg x.1)) (qAbs (qNeg x.2)) = qMax (qAbs x.1) (qAbs x.2)
    rw [qAbs_neg, qAbs_neg]
  norm_add_le := fun x y => by
    have h1 := qMax_le
      (qLe_trans (qAbs_add_le x.1 y.1)
        (qAdd_le_add (qLe_max_left (qAbs x.1) (qAbs x.2)) (qLe_max_left (qAbs y.1) (qAbs y.2))))
      (qLe_trans (qAbs_add_le x.2 y.2)
        (qAdd_le_add (qLe_max_right (qAbs x.1) (qAbs x.2)) (qLe_max_right (qAbs y.1) (qAbs y.2))))
    exact h1
  norm_smul := fun (c : Q) x => by
    show qMax (qAbs (qMul c x.1)) (qAbs (qMul c x.2)) = qMul (qAbs c) (qMax (qAbs x.1) (qAbs x.2))
    rw [qAbs_mul, qAbs_mul, qMax_mul_left (qAbs_nonneg c)]
  norm_mul_le := fun x y => by
    show qLe (qMax (qAbs (qMul x.1 y.1)) (qAbs (qMul x.2 y.2)))
             (qMul (qMax (qAbs x.1) (qAbs x.2)) (qMax (qAbs y.1) (qAbs y.2)))
    rw [qAbs_mul, qAbs_mul]
    exact qMax_mul_le (qAbs_nonneg _) (qAbs_nonneg _)
      (qAbs_nonneg _) (qAbs_nonneg _)
  norm_star := fun _ => rfl

private theorem congr2 {α β γ : Type} (f : α → β → γ) {a1 a2 : α} {b1 b2 : β}
    (h1 : a1 = a2) (h2 : b1 = b2) : f a1 b1 = f a2 b2 := by
  subst h1; subst h2; rfl

private def infPairAlg : NormedStarAlg ratStarField where
  V := QInfAlg × QInfAlg
  zero := (infUnitalAlg.zero, infUnitalAlg.zero)
  add := fun x y => (infUnitalAlg.add x.1 y.1, infUnitalAlg.add x.2 y.2)
  neg := fun x => (infUnitalAlg.neg x.1, infUnitalAlg.neg x.2)
  smul := fun c x => (infUnitalAlg.smul c x.1, infUnitalAlg.smul c x.2)
  mul := fun x y => (infUnitalAlg.mul x.1 y.1, infUnitalAlg.mul x.2 y.2)
  star := fun x => (infUnitalAlg.star x.1, infUnitalAlg.star x.2)
  norm := fun x => qMax (infUnitalAlg.norm x.1) (infUnitalAlg.norm x.2)
  add_assoc := fun x y z => Prod.ext (infUnitalAlg.add_assoc _ _ _) (infUnitalAlg.add_assoc _ _ _)
  zero_add := fun x => Prod.ext (infUnitalAlg.zero_add _) (infUnitalAlg.zero_add _)
  add_comm := fun x y => Prod.ext (infUnitalAlg.add_comm _ _) (infUnitalAlg.add_comm _ _)
  add_left_neg := fun x => Prod.ext (infUnitalAlg.add_left_neg _) (infUnitalAlg.add_left_neg _)
  one_smul := fun x => Prod.ext (infUnitalAlg.one_smul _) (infUnitalAlg.one_smul _)
  mul_smul := fun a b x => Prod.ext (infUnitalAlg.mul_smul _ _ _) (infUnitalAlg.mul_smul _ _ _)
  smul_add := fun a x y => Prod.ext (infUnitalAlg.smul_add _ _ _) (infUnitalAlg.smul_add _ _ _)
  add_smul := fun a b x => Prod.ext (infUnitalAlg.add_smul _ _ _) (infUnitalAlg.add_smul _ _ _)
  mul_assoc := fun x y z => Prod.ext (infUnitalAlg.mul_assoc _ _ _) (infUnitalAlg.mul_assoc _ _ _)
  left_distrib := fun x y z => Prod.ext (infUnitalAlg.left_distrib _ _ _) (infUnitalAlg.left_distrib _ _ _)
  right_distrib := fun x y z => Prod.ext (infUnitalAlg.right_distrib _ _ _) (infUnitalAlg.right_distrib _ _ _)
  smul_mul := fun a x y => Prod.ext (infUnitalAlg.smul_mul _ _ _) (infUnitalAlg.smul_mul _ _ _)
  mul_smul_right := fun a x y => Prod.ext (infUnitalAlg.mul_smul_right _ _ _) (infUnitalAlg.mul_smul_right _ _ _)
  star_add := fun x y => Prod.ext (infUnitalAlg.star_add _ _) (infUnitalAlg.star_add _ _)
  star_smul := fun a x => Prod.ext (infUnitalAlg.star_smul _ _) (infUnitalAlg.star_smul _ _)
  star_mul := fun x y => Prod.ext (infUnitalAlg.star_mul _ _) (infUnitalAlg.star_mul _ _)
  star_star := fun x => Prod.ext (infUnitalAlg.star_star _) (infUnitalAlg.star_star _)
  norm_nonneg := fun x => qMax_nonneg (infUnitalAlg.norm_nonneg x.1)
  norm_zero := qMax_self qZero
  norm_eq_zero := fun x hx => by
    rcases qMax_eq_zero (infUnitalAlg.norm_nonneg x.1) (infUnitalAlg.norm_nonneg x.2) hx with ⟨h1, h2⟩
    exact Prod.ext (infUnitalAlg.norm_eq_zero _ h1) (infUnitalAlg.norm_eq_zero _ h2)
  norm_neg := fun x =>
    congr2 qMax (infUnitalAlg.norm_neg x.1) (infUnitalAlg.norm_neg x.2)
  norm_add_le := fun x y =>
    qLe_trans
      (qMax_le
        (qLe_trans (infUnitalAlg.norm_add_le x.1 y.1) (qLe_max_left _ _))
        (qLe_trans (infUnitalAlg.norm_add_le x.2 y.2) (qLe_max_right _ _)))
      (qMax_add_le _ _ _ _)
  norm_smul := fun (c : Q) x => by
    have h1 : infUnitalAlg.norm (infUnitalAlg.smul c x.1) = qMul (qAbs c) (infUnitalAlg.norm x.1) :=
      infUnitalAlg.norm_smul c x.1
    have h2 : infUnitalAlg.norm (infUnitalAlg.smul c x.2) = qMul (qAbs c) (infUnitalAlg.norm x.2) :=
      infUnitalAlg.norm_smul c x.2
    exact (congr2 qMax h1 h2).trans (qMax_mul_left (qAbs_nonneg c) _ _)
  norm_mul_le := fun x y =>
    qLe_trans
      (qMax_le
        (qLe_trans (infUnitalAlg.norm_mul_le x.1 y.1) (qLe_max_left _ _))
        (qLe_trans (infUnitalAlg.norm_mul_le x.2 y.2) (qLe_max_right _ _)))
      (qMax_mul_le (infUnitalAlg.norm_nonneg _) (infUnitalAlg.norm_nonneg _)
        (infUnitalAlg.norm_nonneg _) (infUnitalAlg.norm_nonneg _))
  norm_star := fun x =>
    congr2 qMax (infUnitalAlg.norm_star x.1) (infUnitalAlg.norm_star x.2)

private def infPairTensor : TensorProductAlg infUnitalAlg ratPairAlg where
  D := infPairAlg
  pure := fun a b => (infUnitalAlg.smul b.1 a, infUnitalAlg.smul b.2 a)
  lmul := fun a x => (infUnitalAlg.mul a x.1, infUnitalAlg.mul a x.2)
  rmul := fun a x => (infUnitalAlg.mul x.1 a, infUnitalAlg.mul x.2 a)
  pure_norm_le := fun a b => by
    have h1 : infUnitalAlg.norm (infUnitalAlg.smul b.1 a) = qMul (infUnitalAlg.norm a) (qAbs b.1) :=
      (infUnitalAlg.norm_smul b.1 a).trans (qMul_comm _ _)
    have h2 : infUnitalAlg.norm (infUnitalAlg.smul b.2 a) = qMul (infUnitalAlg.norm a) (qAbs b.2) :=
      (infUnitalAlg.norm_smul b.2 a).trans (qMul_comm _ _)
    have h3 : qMax (infUnitalAlg.norm (infUnitalAlg.smul b.1 a)) (infUnitalAlg.norm (infUnitalAlg.smul b.2 a)) =
              qMul (infUnitalAlg.norm a) (qMax (qAbs b.1) (qAbs b.2)) :=
      (congr2 qMax h1 h2).trans (qMax_mul_left (infUnitalAlg.norm_nonneg a) _ _)
    show qLe (qMax (infUnitalAlg.norm (infUnitalAlg.smul b.1 a)) (infUnitalAlg.norm (infUnitalAlg.smul b.2 a)))
             (qMul (infUnitalAlg.norm a) (qMax (qAbs b.1) (qAbs b.2)))
    rw [h3]
    exact qLe_refl _
  dense_tensors := fun x eps heps => by
    refine ⟨[(x.1, (qOne, qZero)), (x.2, (qZero, qOne))], ?_⟩
    have hsum : sumPure (A := infUnitalAlg) (B := ratPairAlg) (D := infPairAlg)
        (fun a b => (infUnitalAlg.smul b.1 a, infUnitalAlg.smul b.2 a))
        [(x.1, (qOne, qZero)), (x.2, (qZero, qOne))] = x := by
      unfold sumPure
      dsimp only [List.foldr]
      apply Prod.ext
      · have h1 := infUnitalAlg.one_smul x.1
        have h2 := nsa_zero_smul infUnitalAlg.toNormedStarAlg x.2
        have h3 := infUnitalAlg.zero_add infUnitalAlg.zero
        have h4 := nsa_add_zero infUnitalAlg.toNormedStarAlg x.1
        exact (congr2 infUnitalAlg.add h1 ((congr2 infUnitalAlg.add h2 rfl).trans h3)).trans h4
      · have h1 := nsa_zero_smul infUnitalAlg.toNormedStarAlg x.1
        have h2 := infUnitalAlg.one_smul x.2
        have h3 := nsa_add_zero infUnitalAlg.toNormedStarAlg x.2
        have h4 := infUnitalAlg.zero_add x.2
        exact (congr2 infUnitalAlg.add h1 ((congr2 infUnitalAlg.add h2 rfl).trans h3)).trans h4
    rw [hsum, nsa_sub_self, infPairAlg.norm_zero]
    exact heps
  lmul_pure := fun a a' b => Prod.ext (infUnitalAlg.mul_smul_right _ _ _) (infUnitalAlg.mul_smul_right _ _ _)
  rmul_pure := fun a a' b => Prod.ext (infUnitalAlg.smul_mul _ _ _) (infUnitalAlg.smul_mul _ _ _)
  lmul_zero := fun x => Prod.ext (nsa_zero_mul infUnitalAlg.toNormedStarAlg _) (nsa_zero_mul infUnitalAlg.toNormedStarAlg _)
  lmul_one := fun x => Prod.ext (infUnitalAlg.one_mul _) (infUnitalAlg.one_mul _)
  rmul_one := fun x => Prod.ext (infUnitalAlg.mul_one _) (infUnitalAlg.mul_one _)
  lmul_add := fun a x y => Prod.ext (infUnitalAlg.left_distrib _ _ _) (infUnitalAlg.left_distrib _ _ _)
  rmul_add := fun a x y => Prod.ext (infUnitalAlg.right_distrib _ _ _) (infUnitalAlg.right_distrib _ _ _)
  lmul_neg := fun a x => Prod.ext (nsa_mul_neg infUnitalAlg.toNormedStarAlg _ _) (nsa_mul_neg infUnitalAlg.toNormedStarAlg _ _)
  rmul_neg := fun a x => Prod.ext (nsa_neg_mul infUnitalAlg.toNormedStarAlg _ _) (nsa_neg_mul infUnitalAlg.toNormedStarAlg _ _)
  lmul_mul := fun a1 a2 x => Prod.ext (infUnitalAlg.mul_assoc _ _ _) (infUnitalAlg.mul_assoc _ _ _)
  rmul_mul := fun a1 a2 x => Prod.ext (infUnitalAlg.mul_assoc _ _ _).symm (infUnitalAlg.mul_assoc _ _ _).symm
  lmul_rmul_comm := fun a1 a2 x => Prod.ext (infUnitalAlg.mul_assoc _ _ _).symm (infUnitalAlg.mul_assoc _ _ _).symm
  lmul_norm_le := fun a x => by
    show qLe (qMax (infUnitalAlg.norm (infUnitalAlg.mul a x.1)) (infUnitalAlg.norm (infUnitalAlg.mul a x.2)))
             (qMul (infUnitalAlg.norm a) (qMax (infUnitalAlg.norm x.1) (infUnitalAlg.norm x.2)))
    have hnn : qLe qZero (infUnitalAlg.norm a) := infUnitalAlg.norm_nonneg a
    rw [← qMax_mul_left hnn (infUnitalAlg.norm x.1) (infUnitalAlg.norm x.2)]
    exact qMax_le
      (qLe_trans (infUnitalAlg.norm_mul_le a x.1) (qLe_max_left _ _))
      (qLe_trans (infUnitalAlg.norm_mul_le a x.2) (qLe_max_right _ _))
  rmul_norm_le := fun a x => by
    show qLe (qMax (infUnitalAlg.norm (infUnitalAlg.mul x.1 a)) (infUnitalAlg.norm (infUnitalAlg.mul x.2 a)))
             (qMul (infUnitalAlg.norm a) (qMax (infUnitalAlg.norm x.1) (infUnitalAlg.norm x.2)))
    have hnn : qLe qZero (infUnitalAlg.norm a) := infUnitalAlg.norm_nonneg a
    rw [← qMax_mul_left hnn (infUnitalAlg.norm x.1) (infUnitalAlg.norm x.2)]
    have h1 : qLe (infUnitalAlg.norm (infUnitalAlg.mul x.1 a)) (qMul (infUnitalAlg.norm a) (infUnitalAlg.norm x.1)) := by
      have hm : qLe (infUnitalAlg.norm (infUnitalAlg.mul x.1 a)) (qMul (infUnitalAlg.norm x.1) (infUnitalAlg.norm a)) :=
        infUnitalAlg.norm_mul_le x.1 a
      have hc : qMul (infUnitalAlg.norm x.1) (infUnitalAlg.norm a) = qMul (infUnitalAlg.norm a) (infUnitalAlg.norm x.1) :=
        qMul_comm (infUnitalAlg.norm x.1) (infUnitalAlg.norm a)
      rw [hc] at hm; exact hm
    have h2 : qLe (infUnitalAlg.norm (infUnitalAlg.mul x.2 a)) (qMul (infUnitalAlg.norm a) (infUnitalAlg.norm x.2)) := by
      have hm : qLe (infUnitalAlg.norm (infUnitalAlg.mul x.2 a)) (qMul (infUnitalAlg.norm x.2) (infUnitalAlg.norm a)) :=
        infUnitalAlg.norm_mul_le x.2 a
      have hc : qMul (infUnitalAlg.norm x.2) (infUnitalAlg.norm a) = qMul (infUnitalAlg.norm a) (infUnitalAlg.norm x.2) :=
        qMul_comm (infUnitalAlg.norm x.2) (infUnitalAlg.norm a)
      rw [hc] at hm; exact hm
    exact qMax_le (qLe_trans h1 (qLe_max_left _ _)) (qLe_trans h2 (qLe_max_right _ _))
  lmul_star_mul := fun a x y => Prod.ext
    ((congrArg (fun t => infUnitalAlg.mul t y.1) (infUnitalAlg.star_mul a x.1)).trans
      (infUnitalAlg.mul_assoc (infUnitalAlg.star x.1) (infUnitalAlg.star a) y.1))
    ((congrArg (fun t => infUnitalAlg.mul t y.2) (infUnitalAlg.star_mul a x.2)).trans
      (infUnitalAlg.mul_assoc (infUnitalAlg.star x.2) (infUnitalAlg.star a) y.2))
  mul_lmul := fun a x y => Prod.ext (infUnitalAlg.mul_assoc _ _ _).symm (infUnitalAlg.mul_assoc _ _ _).symm
  lmul_mul_left := fun a x y => Prod.ext (infUnitalAlg.mul_assoc _ _ _) (infUnitalAlg.mul_assoc _ _ _)
  mul_rmul_right := fun a x y => Prod.ext (infUnitalAlg.mul_assoc _ _ _).symm (infUnitalAlg.mul_assoc _ _ _).symm
  pure_sub_left := fun a1 a2 b => Prod.ext
    (((congrArg (fun t => infUnitalAlg.add (infUnitalAlg.smul b.1 a1) t)
        (nsa_smul_neg infUnitalAlg.toNormedStarAlg b.1 a2).symm).trans
      (infUnitalAlg.smul_add b.1 a1 (infUnitalAlg.neg a2)).symm))
    (((congrArg (fun t => infUnitalAlg.add (infUnitalAlg.smul b.2 a1) t)
        (nsa_smul_neg infUnitalAlg.toNormedStarAlg b.2 a2).symm).trans
      (infUnitalAlg.smul_add b.2 a1 (infUnitalAlg.neg a2)).symm))
  hasApproxUnit := fun x eps heps => by
    refine ⟨(infUnitalAlg.one, infUnitalAlg.one), ?_, ?_, ?_, ?_⟩
    · exact Prod.ext infUnitalAlg.star_one infUnitalAlg.star_one
    · show qLe (qMax (infUnitalAlg.norm infUnitalAlg.one) (infUnitalAlg.norm infUnitalAlg.one)) qOne
      have h1 : infUnitalAlg.norm infUnitalAlg.one = qOne := infUnitalAlg.norm_one
      rw [h1, qMax_self]
      exact qLe_refl qOne
    · have hm : infPairAlg.mul (infUnitalAlg.one, infUnitalAlg.one) x = x :=
        Prod.ext (infUnitalAlg.one_mul _) (infUnitalAlg.one_mul _)
      rw [hm, nsa_sub_self, infPairAlg.norm_zero]
      exact heps
    · have hm : infPairAlg.mul x (infUnitalAlg.one, infUnitalAlg.one) = x :=
        Prod.ext (infUnitalAlg.mul_one _) (infUnitalAlg.mul_one _)
      rw [hm, nsa_sub_self, infPairAlg.norm_zero]
      exact heps

private theorem infPair_zero_divisors :
    ∃ x y : infPairTensor.D.V,
      x ≠ infPairTensor.D.zero ∧ y ≠ infPairTensor.D.zero ∧
      infPairTensor.D.mul x y = infPairTensor.D.zero := by
  have hne1 : infUnitalAlg.one ≠ infUnitalAlg.zero := by
    intro h
    have hn := congrArg infUnitalAlg.norm h
    rw [infUnitalAlg.norm_one, infUnitalAlg.norm_zero] at hn
    exact ratOrderedField.zero_ne_one hn.symm
  refine ⟨(infUnitalAlg.one, infUnitalAlg.zero), (infUnitalAlg.zero, infUnitalAlg.one), ?_, ?_, ?_⟩
  · intro h; exact hne1 (congrArg Prod.fst h)
  · intro h; exact hne1 (congrArg Prod.snd h)
  · apply Prod.ext
    · exact nsa_mul_zero infUnitalAlg.toNormedStarAlg infUnitalAlg.one
    · exact nsa_zero_mul infUnitalAlg.toNormedStarAlg infUnitalAlg.one

theorem OMA.solution : type_of% @OMA.S_mo_302027.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F A B T horth
    exact no_characters_of_orth_iso A B T horth
  · intro F A B T hasymp
    exact ⟨purely_infinite_of_asymp T hasymp,
           properly_infinite_n T hasymp,
           cuntz_refl T.D T.hasApproxUnit,
           fun _ _ _ hxy hyz => cuntz_trans T.D hxy hyz⟩
  · intro F A U hsub
    have hA := directed_union_asymp_iso A U hsub
    exact ⟨hA, fun B T => purely_infinite_of_asymp T hA⟩
  · intro F O A0 A T0 hD hasympO
    have hA := tensor_inherits_asymp_iso O A0 A T0 hD hasympO
    exact ⟨hA, fun B T => purely_infinite_of_asymp T hA⟩
  · exact ⟨ratStarField, infUnitalAlg, ratPairAlg, infPairTensor,
           infUnitalAlg_asymp, purely_infinite_of_asymp infPairTensor infUnitalAlg_asymp,
           infPair_zero_divisors⟩
