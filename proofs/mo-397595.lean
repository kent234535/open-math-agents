import OMAStatements.S_mo_397595

namespace OMA.P_mo_397595

open OMA.S_mo_397595

/-! ### Section 1: Ordered Archimedean Field Arithmetic on `K.R` -/

private theorem r_add_zero (K : ComplexExpSystem) (a : K.R) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem r_add_right_neg (K : ComplexExpSystem) (a : K.R) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem r_add_left_cancel (K : ComplexExpSystem) {a b c : K.R}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem r_neg_unique (K : ComplexExpSystem) {a b : K.R}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply r_add_left_cancel K (a := a)
  rw [h, r_add_right_neg]

private theorem r_neg_zero (K : ComplexExpSystem) : K.neg K.zero = K.zero := by
  symm
  exact r_neg_unique K (K.zero_add K.zero)

private theorem r_neg_neg (K : ComplexExpSystem) (a : K.R) : K.neg (K.neg a) = a := by
  symm
  exact r_neg_unique K (K.add_left_neg a)

private theorem r_neg_add (K : ComplexExpSystem) (a b : K.R) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply r_neg_unique K
  calc K.add (K.add a b) (K.add (K.neg a) (K.neg b))
      = K.add a (K.add b (K.add (K.neg a) (K.neg b))) := K.add_assoc _ _ _
    _ = K.add a (K.add (K.neg a) (K.add b (K.neg b))) := by
          rw [← K.add_assoc b, K.add_comm b (K.neg a), K.add_assoc]
    _ = K.add a (K.add (K.neg a) K.zero) := by rw [r_add_right_neg]
    _ = K.add a (K.neg a) := by rw [r_add_zero]
    _ = K.zero := r_add_right_neg K a

private theorem r_mul_one (K : ComplexExpSystem) (a : K.R) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem r_right_distrib (K : ComplexExpSystem) (a b c : K.R) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem r_mul_zero (K : ComplexExpSystem) (a : K.R) : K.mul a K.zero = K.zero := by
  apply r_add_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, r_add_zero]

private theorem r_zero_mul (K : ComplexExpSystem) (a : K.R) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, r_mul_zero]

private theorem r_mul_neg (K : ComplexExpSystem) (a b : K.R) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply r_neg_unique K
  rw [← K.left_distrib, r_add_right_neg, r_mul_zero]

private theorem r_neg_mul (K : ComplexExpSystem) (a b : K.R) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, r_mul_neg, K.mul_comm]

private theorem r_neg_mul_neg (K : ComplexExpSystem) (a b : K.R) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

private theorem r_inv_mul_cancel (K : ComplexExpSystem) {a : K.R} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem r_add_le_add_right (K : ComplexExpSystem) {a b : K.R} (c : K.R)
    (h : K.le a b) : K.le (K.add a c) (K.add b c) := by
  rw [K.add_comm a c, K.add_comm b c]
  exact K.add_le_add_left a b c h

private theorem r_add_le_add (K : ComplexExpSystem) {a b c d : K.R}
    (h1 : K.le a b) (h2 : K.le c d) : K.le (K.add a c) (K.add b d) :=
  K.le_trans _ _ _ (r_add_le_add_right K c h1) (K.add_le_add_left c d b h2)

private theorem r_le_of_add_le_add_left (K : ComplexExpSystem) {a b c : K.R}
    (h : K.le (K.add c a) (K.add c b)) : K.le a b := by
  have h1 := K.add_le_add_left _ _ (K.neg c) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem r_neg_le_neg (K : ComplexExpSystem) {a b : K.R}
    (h : K.le a b) : K.le (K.neg b) (K.neg a) := by
  have h1 := K.add_le_add_left a b (K.add (K.neg a) (K.neg b)) h
  have hl : K.add (K.add (K.neg a) (K.neg b)) a = K.neg b := by
    rw [K.add_comm (K.neg a) (K.neg b), K.add_assoc, K.add_left_neg, r_add_zero]
  have hr : K.add (K.add (K.neg a) (K.neg b)) b = K.neg a := by
    rw [K.add_assoc, K.add_left_neg, r_add_zero]
  rw [hl, hr] at h1
  exact h1

private theorem r_neg_nonneg (K : ComplexExpSystem) {a : K.R}
    (h : K.le a K.zero) : K.le K.zero (K.neg a) := by
  rw [← r_neg_zero K]
  exact r_neg_le_neg K h

private theorem r_sq_nonneg (K : ComplexExpSystem) (a : K.R) :
    K.le K.zero (K.mul a a) := by
  cases K.le_total K.zero a with
  | inl h => exact K.mul_nonneg a a h h
  | inr h =>
      have hn : K.le K.zero (K.neg a) := r_neg_nonneg K h
      rw [← r_neg_mul_neg K a a]
      exact K.mul_nonneg (K.neg a) (K.neg a) hn hn

private theorem r_zero_le_one (K : ComplexExpSystem) : K.le K.zero K.one := by
  have h := r_sq_nonneg K K.one
  rw [K.one_mul] at h
  exact h

private theorem r_zero_lt_one (K : ComplexExpSystem) : K.lt K.zero K.one :=
  ⟨r_zero_le_one K, K.zero_ne_one⟩

private theorem r_le_add_of_nonneg_right (K : ComplexExpSystem) {a b : K.R}
    (hb : K.le K.zero b) : K.le a (K.add a b) := by
  have h := K.add_le_add_left K.zero b a hb
  rw [r_add_zero] at h
  exact h

private theorem r_le_add_of_nonneg_left (K : ComplexExpSystem) {a b : K.R}
    (ha : K.le K.zero a) : K.le b (K.add a b) := by
  rw [K.add_comm]
  exact r_le_add_of_nonneg_right K ha

private theorem r_add_pos_of_nonneg_of_pos (K : ComplexExpSystem) {a b : K.R}
    (ha : K.le K.zero a) (hb : K.lt K.zero b) : K.lt K.zero (K.add a b) := by
  refine ⟨K.le_trans _ _ _ hb.1 (r_le_add_of_nonneg_left K ha), ?_⟩
  intro heq
  have h1 : K.le b K.zero := by
    have h2 := r_le_add_of_nonneg_left K (b := b) ha
    rw [← heq] at h2
    exact h2
  exact hb.2 (K.le_antisymm _ _ hb.1 h1)

private theorem r_add_pos_of_pos_of_nonneg (K : ComplexExpSystem) {a b : K.R}
    (ha : K.lt K.zero a) (hb : K.le K.zero b) : K.lt K.zero (K.add a b) := by
  rw [K.add_comm]
  exact r_add_pos_of_nonneg_of_pos K hb ha

private theorem r_zero_lt_two (K : ComplexExpSystem) : K.lt K.zero K.two :=
  r_add_pos_of_pos_of_nonneg K (r_zero_lt_one K) (r_zero_le_one K)

private theorem r_two_ne_zero (K : ComplexExpSystem) : K.two ≠ K.zero :=
  fun h => (r_zero_lt_two K).2 h.symm

private theorem r_mul_ne_zero (K : ComplexExpSystem) {a b : K.R}
    (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro hab
  have h1 : b = K.zero := by
    calc b = K.mul K.one b := (K.one_mul b).symm
      _ = K.mul (K.mul (K.inv a) a) b := by rw [r_inv_mul_cancel K ha]
      _ = K.mul (K.inv a) (K.mul a b) := K.mul_assoc _ _ _
      _ = K.mul (K.inv a) K.zero := by rw [hab]
      _ = K.zero := r_mul_zero K _
  exact hb h1

private theorem r_mul_pos (K : ComplexExpSystem) {a b : K.R}
    (ha : K.lt K.zero a) (hb : K.lt K.zero b) : K.lt K.zero (K.mul a b) :=
  ⟨K.mul_nonneg a b ha.1 hb.1, fun h => r_mul_ne_zero K ha.2.symm hb.2.symm h.symm⟩

private theorem r_mul_le_mul_of_nonneg_left (K : ComplexExpSystem) {a b c : K.R}
    (hc : K.le K.zero c) (hab : K.le a b) : K.le (K.mul c a) (K.mul c b) := by
  have hba : K.le K.zero (K.add b (K.neg a)) := by
    have h1 := r_add_le_add_right K (K.neg a) hab
    rw [r_add_right_neg] at h1
    exact h1
  have hmul : K.le K.zero (K.mul c (K.add b (K.neg a))) := K.mul_nonneg _ _ hc hba
  rw [K.left_distrib, r_mul_neg] at hmul
  have h2 := r_add_le_add_right K (K.mul c a) hmul
  rw [K.zero_add, K.add_assoc, K.add_left_neg, r_add_zero] at h2
  exact h2

private theorem r_mul_le_mul_of_nonneg_right (K : ComplexExpSystem) {a b c : K.R}
    (hc : K.le K.zero c) (hab : K.le a b) : K.le (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm a c, K.mul_comm b c]
  exact r_mul_le_mul_of_nonneg_left K hc hab

private theorem r_inv_pos (K : ComplexExpSystem) {a : K.R}
    (ha : K.lt K.zero a) : K.lt K.zero (K.inv a) := by
  cases K.le_total K.zero (K.inv a) with
  | inl h =>
      refine ⟨h, ?_⟩
      intro h0
      have h1 := K.mul_inv_cancel a ha.2.symm
      rw [← h0, r_mul_zero] at h1
      exact K.zero_ne_one h1
  | inr h =>
      have hn : K.le K.zero (K.neg (K.inv a)) := r_neg_nonneg K h
      have hp : K.le K.zero (K.mul a (K.neg (K.inv a))) := K.mul_nonneg _ _ ha.1 hn
      rw [r_mul_neg, K.mul_inv_cancel a ha.2.symm] at hp
      have h10 : K.le K.one K.zero := by
        have h2 := r_neg_le_neg K hp
        rw [r_neg_zero, r_neg_neg] at h2
        exact h2
      exact False.elim (K.zero_ne_one (K.le_antisymm _ _ (r_zero_le_one K) h10))

private theorem r_sq_pos (K : ComplexExpSystem) {a : K.R} (ha : a ≠ K.zero) :
    K.lt K.zero (K.mul a a) :=
  ⟨r_sq_nonneg K a, fun h => r_mul_ne_zero K ha ha h.symm⟩

private theorem r_natCast_add (K : ComplexExpSystem) (m n : Nat) :
    K.natCast (m + n) = K.add (K.natCast m) (K.natCast n) := by
  induction n with
  | zero =>
      change K.natCast m = K.add (K.natCast m) K.zero
      rw [r_add_zero]
  | succ n ih =>
      change K.add (K.natCast (m + n)) K.one = K.add (K.natCast m) (K.add (K.natCast n) K.one)
      rw [ih, K.add_assoc]

private theorem r_natCast_mul (K : ComplexExpSystem) (m n : Nat) :
    K.natCast (m * n) = K.mul (K.natCast m) (K.natCast n) := by
  induction n with
  | zero =>
      change K.zero = K.mul (K.natCast m) K.zero
      rw [r_mul_zero]
  | succ n ih =>
      rw [Nat.mul_succ, r_natCast_add, ih]
      change K.add (K.mul (K.natCast m) (K.natCast n)) (K.natCast m) =
        K.mul (K.natCast m) (K.add (K.natCast n) K.one)
      rw [K.left_distrib, r_mul_one]

private theorem r_intCast_ofNat (K : ComplexExpSystem) (n : Nat) :
    K.intCast (Int.ofNat n) = K.natCast n := rfl

private theorem r_intCast_neg (K : ComplexExpSystem) (z : Int) :
    K.intCast (-z) = K.neg (K.intCast z) := by
  cases z with
  | ofNat n =>
      cases n with
      | zero =>
          change K.zero = K.neg K.zero
          rw [r_neg_zero]
      | succ k =>
          rfl
  | negSucc n =>
      change K.natCast (n + 1) = K.neg (K.neg (K.natCast (n + 1)))
      rw [r_neg_neg]

private theorem r_intCast_add_nat (K : ComplexExpSystem) (m n : Nat) :
    K.intCast (Int.ofNat m + Int.negSucc n) =
      K.add (K.natCast m) (K.neg (K.natCast (n + 1))) := by
  have hofAdd : ∀ a b : Nat, Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := fun _ _ => rfl
  by_cases h : n + 1 ≤ m
  · have hm : m = (m - (n + 1)) + (n + 1) := (Nat.sub_add_cancel h).symm
    have hsub : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
      have hc : Int.ofNat (n + 1) + Int.negSucc n = 0 := Int.add_right_neg (Int.ofNat (n + 1))
      calc Int.ofNat m + Int.negSucc n
          = Int.ofNat ((m - (n + 1)) + (n + 1)) + Int.negSucc n := by rw [← hm]
        _ = Int.ofNat (m - (n + 1)) + (Int.ofNat (n + 1) + Int.negSucc n) := by rw [hofAdd, Int.add_assoc]
        _ = Int.ofNat (m - (n + 1)) := by rw [hc, Int.add_zero]
    rw [hsub, r_intCast_ofNat]
    calc K.natCast (m - (n + 1))
        = K.add (K.natCast (m - (n + 1))) K.zero := (r_add_zero K _).symm
      _ = K.add (K.natCast (m - (n + 1))) (K.add (K.natCast (n + 1)) (K.neg (K.natCast (n + 1)))) := by
            rw [r_add_right_neg]
      _ = K.add (K.add (K.natCast (m - (n + 1))) (K.natCast (n + 1))) (K.neg (K.natCast (n + 1))) :=
            (K.add_assoc _ _ _).symm
      _ = K.add (K.natCast m) (K.neg (K.natCast (n + 1))) := by
            rw [← r_natCast_add, ← hm]
  · have hle : m ≤ n + 1 := by omega
    have hn : n + 1 = m + (n + 1 - m) := (Nat.add_sub_of_le hle).symm
    have hnm : n + 1 - m = (n - m) + 1 := by omega
    have hn2 : n + 1 = m + ((n - m) + 1) := by rw [hn, hnm]
    have hsub : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
      have h1 : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
      have h2 : Int.negSucc (n - m) = -(Int.ofNat ((n - m) + 1)) := rfl
      rw [h1, h2, hn2, hofAdd, Int.neg_add, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    rw [hsub]
    change K.neg (K.natCast (n - m + 1)) = K.add (K.natCast m) (K.neg (K.natCast (n + 1)))
    calc K.neg (K.natCast (n - m + 1))
        = K.add K.zero (K.neg (K.natCast (n - m + 1))) := (K.zero_add _).symm
      _ = K.add (K.add (K.natCast m) (K.neg (K.natCast m))) (K.neg (K.natCast (n - m + 1))) := by
            rw [r_add_right_neg]
      _ = K.add (K.natCast m) (K.add (K.neg (K.natCast m)) (K.neg (K.natCast (n - m + 1)))) :=
            K.add_assoc _ _ _
      _ = K.add (K.natCast m) (K.neg (K.natCast (n + 1))) := by
            rw [← r_neg_add, ← r_natCast_add, ← hn2]

private theorem r_intCast_add (K : ComplexExpSystem) (a b : Int) :
    K.intCast (a + b) = K.add (K.intCast a) (K.intCast b) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          exact r_natCast_add K m n
      | negSucc n =>
          exact r_intCast_add_nat K m n
  | negSucc m =>
      cases b with
      | ofNat n =>
          rw [Int.add_comm, r_intCast_add_nat, K.add_comm]
          rfl
      | negSucc n =>
          have hofAdd : ∀ a b : Nat, Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := fun _ _ => rfl
          have h1 : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
          have h2 : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
          rw [h1, h2, ← Int.neg_add, ← hofAdd, r_intCast_neg, r_intCast_ofNat,
              r_natCast_add, r_neg_add]
          rfl

private theorem r_intCast_mul (K : ComplexExpSystem) (a b : Int) :
    K.intCast (a * b) = K.mul (K.intCast a) (K.intCast b) := by
  have hofMul : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          exact r_natCast_mul K m n
      | negSucc n =>
          have hb : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
          rw [hb, Int.mul_neg, r_intCast_neg, ← hofMul, r_intCast_ofNat, r_natCast_mul]
          change K.neg (K.mul (K.natCast m) (K.natCast (n + 1))) =
            K.mul (K.natCast m) (K.neg (K.natCast (n + 1)))
          rw [r_mul_neg]
  | negSucc m =>
      cases b with
      | ofNat n =>
          have ha : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
          rw [ha, Int.neg_mul, r_intCast_neg, ← hofMul, r_intCast_ofNat, r_natCast_mul]
          change K.neg (K.mul (K.natCast (m + 1)) (K.natCast n)) =
            K.mul (K.neg (K.natCast (m + 1))) (K.natCast n)
          rw [r_neg_mul]
      | negSucc n =>
          have ha : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
          have hb : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
          rw [ha, hb, Int.neg_mul_neg, ← hofMul, r_intCast_ofNat, r_natCast_mul]
          change K.mul (K.natCast (m + 1)) (K.natCast (n + 1)) =
            K.mul (K.neg (K.natCast (m + 1))) (K.neg (K.natCast (n + 1)))
          rw [r_neg_mul_neg]

/-! ### Section 2: Complex Arithmetic and Exponential Identities on `K.R x K.R` -/

private theorem c_add_assoc (K : ComplexExpSystem) (u v w : K.R × K.R) :
    K.cAdd (K.cAdd u v) w = K.cAdd u (K.cAdd v w) := by
  cases u; cases v; cases w
  exact Prod.ext (K.add_assoc _ _ _) (K.add_assoc _ _ _)

private theorem c_zero_add (K : ComplexExpSystem) (u : K.R × K.R) :
    K.cAdd K.cZero u = u := by
  cases u
  exact Prod.ext (K.zero_add _) (K.zero_add _)

private theorem c_add_zero (K : ComplexExpSystem) (u : K.R × K.R) :
    K.cAdd u K.cZero = u := by
  cases u
  exact Prod.ext (r_add_zero K _) (r_add_zero K _)

private theorem c_add_comm (K : ComplexExpSystem) (u v : K.R × K.R) :
    K.cAdd u v = K.cAdd v u := by
  cases u; cases v
  exact Prod.ext (K.add_comm _ _) (K.add_comm _ _)

private theorem c_add_left_neg (K : ComplexExpSystem) (u : K.R × K.R) :
    K.cAdd (K.cNeg u) u = K.cZero := by
  cases u
  exact Prod.ext (K.add_left_neg _) (K.add_left_neg _)

private theorem c_add_right_neg (K : ComplexExpSystem) (u : K.R × K.R) :
    K.cAdd u (K.cNeg u) = K.cZero := by
  rw [c_add_comm, c_add_left_neg]

private theorem c_neg_zero (K : ComplexExpSystem) : K.cNeg K.cZero = K.cZero :=
  Prod.ext (r_neg_zero K) (r_neg_zero K)

private theorem c_neg_neg (K : ComplexExpSystem) (u : K.R × K.R) :
    K.cNeg (K.cNeg u) = u := by
  cases u
  exact Prod.ext (r_neg_neg K _) (r_neg_neg K _)

private theorem c_neg_add (K : ComplexExpSystem) (u v : K.R × K.R) :
    K.cNeg (K.cAdd u v) = K.cAdd (K.cNeg u) (K.cNeg v) := by
  cases u; cases v
  exact Prod.ext (r_neg_add K _ _) (r_neg_add K _ _)

private theorem c_one_mul (K : ComplexExpSystem) (u : K.R × K.R) :
    K.cMul K.cOne u = u := by
  cases u with | mk x y =>
    apply Prod.ext
    · change K.add (K.mul K.one x) (K.neg (K.mul K.zero y)) = x
      rw [K.one_mul, r_zero_mul, r_neg_zero, r_add_zero]
    · change K.add (K.mul K.one y) (K.mul K.zero x) = y
      rw [K.one_mul, r_zero_mul, r_add_zero]

private theorem c_mul_comm (K : ComplexExpSystem) (u v : K.R × K.R) :
    K.cMul u v = K.cMul v u := by
  cases u with | mk x1 y1 =>
  cases v with | mk x2 y2 =>
    apply Prod.ext
    · change K.add (K.mul x1 x2) (K.neg (K.mul y1 y2)) =
        K.add (K.mul x2 x1) (K.neg (K.mul y2 y1))
      rw [K.mul_comm x1 x2, K.mul_comm y1 y2]
    · change K.add (K.mul x1 y2) (K.mul y1 x2) = K.add (K.mul x2 y1) (K.mul y2 x1)
      rw [K.mul_comm x1 y2, K.mul_comm y1 x2, K.add_comm]

private theorem c_mul_one (K : ComplexExpSystem) (u : K.R × K.R) :
    K.cMul u K.cOne = u := by
  rw [c_mul_comm, c_one_mul]

private theorem c_mul_zero (K : ComplexExpSystem) (u : K.R × K.R) :
    K.cMul u K.cZero = K.cZero := by
  cases u with | mk x y =>
    apply Prod.ext
    · change K.add (K.mul x K.zero) (K.neg (K.mul y K.zero)) = K.zero
      rw [r_mul_zero, r_mul_zero, r_neg_zero, K.zero_add]
    · change K.add (K.mul x K.zero) (K.mul y K.zero) = K.zero
      rw [r_mul_zero, r_mul_zero, K.zero_add]

private theorem c_zero_mul (K : ComplexExpSystem) (u : K.R × K.R) :
    K.cMul K.cZero u = K.cZero := by
  rw [c_mul_comm, c_mul_zero]

private theorem r_add4 (K : ComplexExpSystem) (a b c d : K.R) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]

private theorem c_add4 (K : ComplexExpSystem) (a b c d : K.R × K.R) :
    K.cAdd (K.cAdd a b) (K.cAdd c d) = K.cAdd (K.cAdd a c) (K.cAdd b d) := by
  rw [c_add_assoc, ← c_add_assoc K b c d, c_add_comm K b c, c_add_assoc K c b d, ← c_add_assoc]

private theorem c_left_distrib (K : ComplexExpSystem) (u v w : K.R × K.R) :
    K.cMul u (K.cAdd v w) = K.cAdd (K.cMul u v) (K.cMul u w) := by
  cases u with | mk x1 y1 =>
  cases v with | mk x2 y2 =>
  cases w with | mk x3 y3 =>
    apply Prod.ext
    · change K.add (K.mul x1 (K.add x2 x3)) (K.neg (K.mul y1 (K.add y2 y3))) =
        K.add (K.add (K.mul x1 x2) (K.neg (K.mul y1 y2)))
              (K.add (K.mul x1 x3) (K.neg (K.mul y1 y3)))
      rw [K.left_distrib, K.left_distrib, r_neg_add, r_add4]
    · change K.add (K.mul x1 (K.add y2 y3)) (K.mul y1 (K.add x2 x3)) =
        K.add (K.add (K.mul x1 y2) (K.mul y1 x2))
              (K.add (K.mul x1 y3) (K.mul y1 x3))
      rw [K.left_distrib, K.left_distrib, r_add4]

private theorem c_right_distrib (K : ComplexExpSystem) (u v w : K.R × K.R) :
    K.cMul (K.cAdd u v) w = K.cAdd (K.cMul u w) (K.cMul v w) := by
  rw [c_mul_comm, c_left_distrib, c_mul_comm K w u, c_mul_comm K w v]

private theorem c_mul_assoc (K : ComplexExpSystem) (u v w : K.R × K.R) :
    K.cMul (K.cMul u v) w = K.cMul u (K.cMul v w) := by
  cases u with | mk x1 y1 =>
  cases v with | mk x2 y2 =>
  cases w with | mk x3 y3 =>
    apply Prod.ext
    · change K.add (K.mul (K.add (K.mul x1 x2) (K.neg (K.mul y1 y2))) x3)
                   (K.neg (K.mul (K.add (K.mul x1 y2) (K.mul y1 x2)) y3)) =
             K.add (K.mul x1 (K.add (K.mul x2 x3) (K.neg (K.mul y2 y3))))
                   (K.neg (K.mul y1 (K.add (K.mul x2 y3) (K.mul y2 x3))))
      rw [r_right_distrib, r_right_distrib, K.left_distrib, K.left_distrib,
          r_neg_mul, r_mul_neg, r_neg_add, r_neg_add,
          K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc,
          r_add4 K (K.mul x1 (K.mul x2 x3)) (K.neg (K.mul y1 (K.mul y2 x3)))
                   (K.neg (K.mul x1 (K.mul y2 y3))) (K.neg (K.mul y1 (K.mul x2 y3)))]
      rw [K.add_comm (K.neg (K.mul y1 (K.mul y2 x3))) (K.neg (K.mul y1 (K.mul x2 y3)))]
    · change K.add (K.mul (K.add (K.mul x1 x2) (K.neg (K.mul y1 y2))) y3)
                   (K.mul (K.add (K.mul x1 y2) (K.mul y1 x2)) x3) =
             K.add (K.mul x1 (K.add (K.mul x2 y3) (K.mul y2 x3)))
                   (K.mul y1 (K.add (K.mul x2 x3) (K.neg (K.mul y2 y3))))
      rw [r_right_distrib, r_right_distrib, K.left_distrib, K.left_distrib,
          r_neg_mul, r_mul_neg,
          K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc,
          r_add4 K (K.mul x1 (K.mul x2 y3)) (K.neg (K.mul y1 (K.mul y2 y3)))
                   (K.mul x1 (K.mul y2 x3)) (K.mul y1 (K.mul x2 x3))]
      rw [K.add_comm (K.neg (K.mul y1 (K.mul y2 y3))) (K.mul y1 (K.mul x2 x3))]

private theorem c_mul4 (K : ComplexExpSystem) (a b c d : K.R × K.R) :
    K.cMul (K.cMul a b) (K.cMul c d) = K.cMul (K.cMul a c) (K.cMul b d) := by
  rw [c_mul_assoc, ← c_mul_assoc K b c d, c_mul_comm K b c, c_mul_assoc K c b d, ← c_mul_assoc]

private theorem c_mul_neg (K : ComplexExpSystem) (u v : K.R × K.R) :
    K.cMul u (K.cNeg v) = K.cNeg (K.cMul u v) := by
  cases u with | mk x1 y1 =>
  cases v with | mk x2 y2 =>
    apply Prod.ext
    · change K.add (K.mul x1 (K.neg x2)) (K.neg (K.mul y1 (K.neg y2))) =
        K.neg (K.add (K.mul x1 x2) (K.neg (K.mul y1 y2)))
      rw [r_mul_neg, r_mul_neg, r_neg_add]
    · change K.add (K.mul x1 (K.neg y2)) (K.mul y1 (K.neg x2)) =
        K.neg (K.add (K.mul x1 y2) (K.mul y1 x2))
      rw [r_mul_neg, r_mul_neg, r_neg_add]

private theorem c_neg_mul (K : ComplexExpSystem) (u v : K.R × K.R) :
    K.cMul (K.cNeg u) v = K.cNeg (K.cMul u v) := by
  rw [c_mul_comm, c_mul_neg, c_mul_comm]

private theorem c_conj_add (K : ComplexExpSystem) (u v : K.R × K.R) :
    K.cConj (K.cAdd u v) = K.cAdd (K.cConj u) (K.cConj v) := by
  cases u; cases v
  exact Prod.ext rfl (r_neg_add K _ _)

private theorem c_conj_mul (K : ComplexExpSystem) (u v : K.R × K.R) :
    K.cConj (K.cMul u v) = K.cMul (K.cConj u) (K.cConj v) := by
  cases u with | mk x1 y1 =>
  cases v with | mk x2 y2 =>
    apply Prod.ext
    · change K.add (K.mul x1 x2) (K.neg (K.mul y1 y2)) =
        K.add (K.mul x1 x2) (K.neg (K.mul (K.neg y1) (K.neg y2)))
      rw [r_neg_mul_neg]
    · change K.neg (K.add (K.mul x1 y2) (K.mul y1 x2)) =
        K.add (K.mul x1 (K.neg y2)) (K.mul (K.neg y1) x2)
      rw [r_neg_add, r_mul_neg, r_neg_mul]

private theorem c_conj_conj (K : ComplexExpSystem) (u : K.R × K.R) :
    K.cConj (K.cConj u) = u := by
  cases u
  exact Prod.ext rfl (r_neg_neg K _)

private theorem c_real_one (K : ComplexExpSystem) : K.cReal K.one = K.cOne := rfl

private theorem c_real_add (K : ComplexExpSystem) (a b : K.R) :
    K.cReal (K.add a b) = K.cAdd (K.cReal a) (K.cReal b) :=
  Prod.ext rfl (K.zero_add K.zero).symm

private theorem c_real_neg (K : ComplexExpSystem) (a : K.R) :
    K.cReal (K.neg a) = K.cNeg (K.cReal a) :=
  Prod.ext rfl (r_neg_zero K).symm

private theorem c_real_mul (K : ComplexExpSystem) (a b : K.R) :
    K.cReal (K.mul a b) = K.cMul (K.cReal a) (K.cReal b) := by
  apply Prod.ext
  · change K.mul a b = K.add (K.mul a b) (K.neg (K.mul K.zero K.zero))
    rw [r_mul_zero, r_neg_zero, r_add_zero]
  · change K.zero = K.add (K.mul a K.zero) (K.mul K.zero b)
    rw [r_mul_zero, r_zero_mul, K.zero_add]

private theorem c_real_mul_pair (K : ComplexExpSystem) (r : K.R) (u : K.R × K.R) :
    K.cMul (K.cReal r) u = (K.mul r u.1, K.mul r u.2) := by
  cases u with | mk x y =>
    apply Prod.ext
    · change K.add (K.mul r x) (K.neg (K.mul K.zero y)) = K.mul r x
      rw [r_zero_mul, r_neg_zero, r_add_zero]
    · change K.add (K.mul r y) (K.mul K.zero x) = K.mul r y
      rw [r_zero_mul, r_add_zero]

private theorem c_i_mul (K : ComplexExpSystem) (u : K.R × K.R) :
    K.cMul K.cI u = (K.neg u.2, u.1) := by
  cases u with | mk x y =>
    apply Prod.ext
    · change K.add (K.mul K.zero x) (K.neg (K.mul K.one y)) = K.neg y
      rw [r_zero_mul, K.one_mul, K.zero_add]
    · change K.add (K.mul K.zero y) (K.mul K.one x) = x
      rw [r_zero_mul, K.one_mul, K.zero_add]

private theorem c_i_mul_i (K : ComplexExpSystem) :
    K.cMul K.cI K.cI = K.cNeg K.cOne := by
  rw [c_i_mul]
  exact Prod.ext rfl (r_neg_zero K).symm

private theorem c_normSq_nonneg (K : ComplexExpSystem) (u : K.R × K.R) :
    K.le K.zero (K.cNormSq u) := by
  have h1 := r_sq_nonneg K u.1
  have h2 := r_sq_nonneg K u.2
  have h3 := r_add_le_add K h1 h2
  rw [K.zero_add] at h3
  exact h3

private theorem c_normSq_pos (K : ComplexExpSystem) {u : K.R × K.R}
    (hu : u ≠ K.cZero) : K.lt K.zero (K.cNormSq u) := by
  cases u with | mk x y =>
  by_cases hx : x = K.zero
  · have hy : y ≠ K.zero := by
      intro hy0
      exact hu (Prod.ext hx hy0)
    exact r_add_pos_of_nonneg_of_pos K (r_sq_nonneg K x) (r_sq_pos K hy)
  · exact r_add_pos_of_pos_of_nonneg K (r_sq_pos K hx) (r_sq_nonneg K y)

private theorem c_mul_inv_cancel (K : ComplexExpSystem) {u : K.R × K.R}
    (hu : u ≠ K.cZero) : K.cMul u (K.cInv u) = K.cOne := by
  have hpos := c_normSq_pos K hu
  have hne : K.cNormSq u ≠ K.zero := hpos.2.symm
  cases u with | mk x y =>
    apply Prod.ext
    · change K.add (K.mul x (K.mul x (K.inv (K.cNormSq (x, y)))))
                   (K.neg (K.mul y (K.mul (K.neg y) (K.inv (K.cNormSq (x, y)))))) = K.one
      rw [← K.mul_assoc, r_neg_mul, r_mul_neg, r_neg_neg, ← K.mul_assoc, ← r_right_distrib]
      exact K.mul_inv_cancel (K.cNormSq (x, y)) hne
    · change K.add (K.mul x (K.mul (K.neg y) (K.inv (K.cNormSq (x, y)))))
                   (K.mul y (K.mul x (K.inv (K.cNormSq (x, y))))) = K.zero
      rw [r_neg_mul, r_mul_neg, ← K.mul_assoc, ← K.mul_assoc, K.mul_comm y x, K.add_left_neg]

private theorem c_inv_mul_cancel (K : ComplexExpSystem) {u : K.R × K.R}
    (hu : u ≠ K.cZero) : K.cMul (K.cInv u) u = K.cOne := by
  rw [c_mul_comm, c_mul_inv_cancel K hu]

private theorem c_zero_ne_one (K : ComplexExpSystem) : K.cZero ≠ K.cOne :=
  fun h => K.zero_ne_one (congrArg Prod.fst h)

private theorem c_mul_ne_zero (K : ComplexExpSystem) {u v : K.R × K.R}
    (hu : u ≠ K.cZero) (hv : v ≠ K.cZero) : K.cMul u v ≠ K.cZero := by
  intro huv
  have h1 : v = K.cZero := by
    calc v = K.cMul K.cOne v := (c_one_mul K v).symm
      _ = K.cMul (K.cMul (K.cInv u) u) v := by rw [c_inv_mul_cancel K hu]
      _ = K.cMul (K.cInv u) (K.cMul u v) := c_mul_assoc K _ _ _
      _ = K.cMul (K.cInv u) K.cZero := by rw [huv]
      _ = K.cZero := c_mul_zero K _
  exact hv h1

private theorem c_inv_unique (K : ComplexExpSystem) {u v : K.R × K.R}
    (hu : u ≠ K.cZero) (h : K.cMul u v = K.cOne) : v = K.cInv u := by
  calc v = K.cMul K.cOne v := (c_one_mul K v).symm
    _ = K.cMul (K.cMul (K.cInv u) u) v := by rw [c_inv_mul_cancel K hu]
    _ = K.cMul (K.cInv u) (K.cMul u v) := c_mul_assoc K _ _ _
    _ = K.cMul (K.cInv u) K.cOne := by rw [h]
    _ = K.cInv u := c_mul_one K _

private theorem c_inv_mul (K : ComplexExpSystem) {u v : K.R × K.R}
    (hu : u ≠ K.cZero) (hv : v ≠ K.cZero) :
    K.cInv (K.cMul u v) = K.cMul (K.cInv u) (K.cInv v) := by
  symm
  apply c_inv_unique K (c_mul_ne_zero K hu hv)
  rw [c_mul4, c_mul_inv_cancel K hu, c_mul_inv_cancel K hv, c_one_mul]

private theorem c_unit_ne_zero (K : ComplexExpSystem) {u : K.R × K.R}
    (hu : K.isUnitCircle u) : u ≠ K.cZero := by
  intro h0
  unfold ComplexExpSystem.isUnitCircle at hu
  rw [h0, c_zero_mul] at hu
  exact c_zero_ne_one K hu

private theorem c_unit_mul (K : ComplexExpSystem) {u v : K.R × K.R}
    (hu : K.isUnitCircle u) (hv : K.isUnitCircle v) : K.isUnitCircle (K.cMul u v) := by
  unfold ComplexExpSystem.isUnitCircle at *
  rw [c_conj_mul, c_mul4, hu, hv, c_one_mul]

private theorem c_exp_zero (K : ComplexExpSystem) : K.exp K.cZero = K.cOne := K.exp_zero

private theorem c_exp_add (K : ComplexExpSystem) (z w : K.R × K.R) :
    K.exp (K.cAdd z w) = K.cMul (K.exp z) (K.exp w) := K.exp_add z w

private theorem c_exp_ne_zero (K : ComplexExpSystem) (z : K.R × K.R) :
    K.exp z ≠ K.cZero := by
  intro h0
  have h1 : K.cOne = K.cZero := by
    calc K.cOne = K.exp K.cZero := (c_exp_zero K).symm
      _ = K.exp (K.cAdd z (K.cNeg z)) := by rw [c_add_right_neg]
      _ = K.cMul (K.exp z) (K.exp (K.cNeg z)) := c_exp_add K z (K.cNeg z)
      _ = K.cMul K.cZero (K.exp (K.cNeg z)) := by rw [h0]
      _ = K.cZero := c_zero_mul K _
  exact c_zero_ne_one K h1.symm

private theorem c_exp_neg (K : ComplexExpSystem) (z : K.R × K.R) :
    K.exp (K.cNeg z) = K.cInv (K.exp z) := by
  apply c_inv_unique K (c_exp_ne_zero K z)
  rw [← c_exp_add, c_add_right_neg, c_exp_zero]

private theorem c_exp_natPow (K : ComplexExpSystem) (z : K.R × K.R) (n : Nat) :
    K.cNatPow (K.exp z) n = K.exp (K.cMul (K.cReal (K.natCast n)) z) := by
  induction n with
  | zero =>
      change K.cOne = K.exp (K.cMul K.cZero z)
      rw [c_zero_mul, c_exp_zero]
  | succ n ih =>
      change K.cMul (K.cNatPow (K.exp z) n) (K.exp z) =
        K.exp (K.cMul (K.cReal (K.add (K.natCast n) K.one)) z)
      rw [ih, c_real_add, c_right_distrib, c_real_one, c_one_mul, c_exp_add]

private theorem c_exp_intPow (K : ComplexExpSystem) (z : K.R × K.R) (k : Int) :
    K.cIntPow (K.exp z) k = K.exp (K.cMul (K.cReal (K.intCast k)) z) := by
  cases k with
  | ofNat n =>
      exact c_exp_natPow K z n
  | negSucc n =>
      change K.cInv (K.cNatPow (K.exp z) (n + 1)) =
        K.exp (K.cMul (K.cReal (K.neg (K.natCast (n + 1)))) z)
      rw [c_exp_natPow, ← c_exp_neg, c_real_neg, c_neg_mul]

private theorem c_exp_two_pi_i (K : ComplexExpSystem) :
    K.exp (K.zero, K.mul K.two K.pi) = K.cOne := by
  have h2 : (K.zero, K.mul K.two K.pi) = K.cAdd (K.zero, K.pi) (K.zero, K.pi) := by
    apply Prod.ext
    · exact (K.zero_add K.zero).symm
    · change K.mul (K.add K.one K.one) K.pi = K.add K.pi K.pi
      rw [r_right_distrib, K.one_mul]
  rw [h2, c_exp_add, K.exp_i_pi]
  apply Prod.ext
  · change K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.neg (K.mul K.zero K.zero)) = K.one
    rw [r_neg_mul_neg, K.one_mul, r_mul_zero, r_neg_zero, r_add_zero]
  · change K.add (K.mul (K.neg K.one) K.zero) (K.mul K.zero (K.neg K.one)) = K.zero
    rw [r_mul_zero, r_zero_mul, K.zero_add]

private theorem c_natPow_one (K : ComplexExpSystem) (n : Nat) :
    K.cNatPow K.cOne n = K.cOne := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change K.cMul (K.cNatPow K.cOne n) K.cOne = K.cOne
      rw [ih, c_mul_one]

private theorem c_inv_one (K : ComplexExpSystem) : K.cInv K.cOne = K.cOne := by
  symm
  exact c_inv_unique K (c_zero_ne_one K).symm (c_one_mul K K.cOne)

private theorem c_intPow_one (K : ComplexExpSystem) (k : Int) :
    K.cIntPow K.cOne k = K.cOne := by
  cases k with
  | ofNat n => exact c_natPow_one K n
  | negSucc n =>
      change K.cInv (K.cNatPow K.cOne (n + 1)) = K.cOne
      rw [c_natPow_one, c_inv_one]

private theorem c_exp_two_pi_i_int (K : ComplexExpSystem) (m : Int) :
    K.exp (K.zero, K.mul (K.mul K.two K.pi) (K.intCast m)) = K.cOne := by
  have h1 : (K.zero, K.mul (K.mul K.two K.pi) (K.intCast m)) =
      K.cMul (K.cReal (K.intCast m)) (K.zero, K.mul K.two K.pi) := by
    rw [c_real_mul_pair, r_mul_zero, K.mul_comm]
  rw [h1, ← c_exp_intPow, c_exp_two_pi_i, c_intPow_one]

private theorem c_exp_pi_i_int_neg (K : ComplexExpSystem) (m : Int) :
    K.exp (K.zero, K.neg (K.mul K.pi (K.intCast m))) =
      K.exp (K.zero, K.mul K.pi (K.intCast m)) := by
  have hsq : K.cMul (K.exp (K.zero, K.mul K.pi (K.intCast m)))
                    (K.exp (K.zero, K.mul K.pi (K.intCast m))) = K.cOne := by
    rw [← c_exp_add]
    have hadd : K.cAdd (K.zero, K.mul K.pi (K.intCast m)) (K.zero, K.mul K.pi (K.intCast m)) =
        (K.zero, K.mul (K.mul K.two K.pi) (K.intCast m)) := by
      apply Prod.ext
      · exact K.zero_add K.zero
      · change K.add (K.mul K.pi (K.intCast m)) (K.mul K.pi (K.intCast m)) =
          K.mul (K.mul (K.add K.one K.one) K.pi) (K.intCast m)
        rw [r_right_distrib, K.one_mul, r_right_distrib]
    rw [hadd, c_exp_two_pi_i_int]
  have hinv := c_inv_unique K (c_exp_ne_zero K _) hsq
  rw [← c_exp_neg] at hinv
  have hneg : K.cNeg (K.zero, K.mul K.pi (K.intCast m)) =
      (K.zero, K.neg (K.mul K.pi (K.intCast m))) :=
    Prod.ext (r_neg_zero K) rfl
  rw [hneg] at hinv
  exact hinv.symm

private theorem c_natPow_mul (K : ComplexExpSystem) (u v : K.R × K.R) (n : Nat) :
    K.cNatPow (K.cMul u v) n = K.cMul (K.cNatPow u n) (K.cNatPow v n) := by
  induction n with
  | zero =>
      change K.cOne = K.cMul K.cOne K.cOne
      rw [c_one_mul]
  | succ n ih =>
      change K.cMul (K.cNatPow (K.cMul u v) n) (K.cMul u v) =
        K.cMul (K.cMul (K.cNatPow u n) u) (K.cMul (K.cNatPow v n) v)
      rw [ih, c_mul4]

private theorem c_natPow_ne_zero (K : ComplexExpSystem) {u : K.R × K.R}
    (hu : u ≠ K.cZero) (n : Nat) : K.cNatPow u n ≠ K.cZero := by
  induction n with
  | zero => exact (c_zero_ne_one K).symm
  | succ n ih => exact c_mul_ne_zero K ih hu

private theorem c_intPow_mul (K : ComplexExpSystem) {u v : K.R × K.R}
    (hu : u ≠ K.cZero) (hv : v ≠ K.cZero) (k : Int) :
    K.cIntPow (K.cMul u v) k = K.cMul (K.cIntPow u k) (K.cIntPow v k) := by
  cases k with
  | ofNat n => exact c_natPow_mul K u v n
  | negSucc n =>
      change K.cInv (K.cNatPow (K.cMul u v) (n + 1)) =
        K.cMul (K.cInv (K.cNatPow u (n + 1))) (K.cInv (K.cNatPow v (n + 1)))
      rw [c_natPow_mul, c_inv_mul K (c_natPow_ne_zero K hu _) (c_natPow_ne_zero K hv _)]

/-! ### Section 3: Vector Space & Hermitian Form Helpers -/

private theorem vecSmul_smul (K : ComplexExpSystem) {g : Nat} (a b : K.R × K.R)
    (v : Fin g → K.R × K.R) :
    vecSmul K a (vecSmul K b v) = vecSmul K (K.cMul a b) v := by
  funext i; exact (c_mul_assoc K a b (v i)).symm

private theorem vecSmul_add_left (K : ComplexExpSystem) {g : Nat} (a b : K.R × K.R)
    (v : Fin g → K.R × K.R) :
    vecSmul K (K.cAdd a b) v = vecAdd K (vecSmul K a v) (vecSmul K b v) := by
  funext i; exact c_right_distrib K a b (v i)

private theorem vecSmul_neg_one (K : ComplexExpSystem) {g : Nat} (v : Fin g → K.R × K.R) :
    vecSmul K (K.cNeg K.cOne) v = vecNeg K v := by
  funext i
  change K.cMul (K.cNeg K.cOne) (v i) = K.cNeg (v i)
  rw [c_neg_mul, c_one_mul]

private theorem herm_add_right (K : ComplexExpSystem) {g : Nat} (H : HermitianForm K g)
    (u v w : Fin g → K.R × K.R) :
    H.eval u (vecAdd K v w) = K.cAdd (H.eval u v) (H.eval u w) := by
  rw [← c_conj_conj K (H.eval u (vecAdd K v w)), ← H.conj_symm, H.add_left,
      c_conj_add, ← H.conj_symm, ← H.conj_symm]

private theorem herm_zero_left (K : ComplexExpSystem) {g : Nat} (H : HermitianForm K g)
    (w : Fin g → K.R × K.R) : H.eval (vecZero K g) w = K.cZero := by
  have h : vecZero K g = vecSmul K K.cZero (vecZero K g) := by
    funext i; exact (c_zero_mul K K.cZero).symm
  rw [h, H.smul_left, c_zero_mul]

private theorem herm_smul_right (K : ComplexExpSystem) {g : Nat} (H : HermitianForm K g)
    (c : K.R × K.R) (v w : Fin g → K.R × K.R) :
    H.eval v (vecSmul K c w) = K.cMul (K.cConj c) (H.eval v w) := by
  rw [← c_conj_conj K (H.eval v (vecSmul K c w)), ← H.conj_symm, H.smul_left,
      c_conj_mul, ← H.conj_symm]

/-! ### Section 4: Part (1) — Hermitian-Riemann Correspondence -/

private theorem part1_herm_riemann (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g) :
    (∀ H : IntegralHermitianForm K g Γ,
      ∃ E : RiemannForm K g Γ,
        (∀ v w, E.eval v w = hermImEval K H.toHermitianForm v w) ∧
        (∀ v w, riemannHermEval K E v w = H.eval v w)) ∧
    (∀ E : RiemannForm K g Γ,
      ∃ H : IntegralHermitianForm K g Γ,
        (∀ v w, H.eval v w = riemannHermEval K E v w) ∧
        (∀ v w, hermImEval K H.toHermitianForm v w = E.eval v w)) := by
  constructor
  · intro H
    let E : RiemannForm K g Γ := {
      eval := fun v w => (H.eval v w).2
      add_left := fun u v w => by rw [H.add_left]; rfl
      smul_real_left := fun r v w => by rw [H.smul_left, c_real_mul_pair]
      skew := fun v w => by rw [H.conj_symm]; rfl
      cplx_compat := fun v w => by
        rw [H.smul_left, herm_smul_right, ← c_mul_assoc]
        have hi : K.cMul K.cI (K.cConj K.cI) = K.cOne := by
          rw [c_i_mul]
          exact Prod.ext (r_neg_neg K K.one) rfl
        rw [hi, c_one_mul]
      int_on_lattice := H.im_int
    }
    refine ⟨E, fun _ _ => rfl, fun v w => ?_⟩
    unfold riemannHermEval
    apply Prod.ext
    · change (H.eval (vecSmul K K.cI v) w).2 = (H.eval v w).1
      rw [H.smul_left, c_i_mul]
    · rfl
  · intro E
    have riemann_neg_left : ∀ v w, E.eval (vecNeg K v) w = K.neg (E.eval v w) := by
      intro v w
      rw [← vecSmul_neg_one, ← c_real_one, ← c_real_neg, E.smul_real_left, r_neg_mul, K.one_mul]
    let H : IntegralHermitianForm K g Γ := {
      eval := riemannHermEval K E
      add_left := fun u v w => by
        unfold riemannHermEval
        apply Prod.ext
        · have hsm : vecSmul K K.cI (vecAdd K u v) =
              vecAdd K (vecSmul K K.cI u) (vecSmul K K.cI v) := by
            funext i; exact c_left_distrib K K.cI (u i) (v i)
          exact (congrArg (fun x => E.eval x w) hsm).trans (E.add_left _ _ w)
        · exact E.add_left u v w
      smul_left := fun c v w => by
        cases c with | mk a b =>
        have hdecomp : (a, b) = K.cAdd (K.cReal a) (K.cMul (K.cReal b) K.cI) := by
          rw [c_real_mul_pair]
          apply Prod.ext
          · change a = K.add a (K.mul b K.zero)
            rw [r_mul_zero, r_add_zero]
          · change b = K.add K.zero (K.mul b K.one)
            rw [r_mul_one, K.zero_add]
        have hv : vecSmul K (a, b) v =
            vecAdd K (vecSmul K (K.cReal a) v)
                     (vecSmul K (K.cReal b) (vecSmul K K.cI v)) := by
          rw [hdecomp, vecSmul_add_left, vecSmul_smul]
        have hsm : vecSmul K K.cI (vecSmul K (a, b) v) =
            vecAdd K (vecSmul K (K.cReal a) (vecSmul K K.cI v))
                     (vecSmul K (K.cReal b) (vecNeg K v)) := by
          funext i
          change K.cMul K.cI (K.cMul (a, b) (v i)) =
            K.cAdd (K.cMul (K.cReal a) (K.cMul K.cI (v i)))
                   (K.cMul (K.cReal b) (K.cNeg (v i)))
          rw [hdecomp, c_right_distrib, c_left_distrib]
          congr 1
          · rw [← c_mul_assoc, c_mul_comm K K.cI (K.cReal a), c_mul_assoc]
          · rw [← c_mul_assoc, ← c_mul_assoc, c_mul_comm K K.cI (K.cReal b),
                c_mul_assoc K (K.cReal b) K.cI, c_i_mul_i, c_mul_assoc, c_neg_mul, c_one_mul]
        unfold riemannHermEval
        apply Prod.ext
        · change E.eval (vecSmul K K.cI (vecSmul K (a, b) v)) w =
            K.add (K.mul a (E.eval (vecSmul K K.cI v) w))
                  (K.neg (K.mul b (E.eval v w)))
          rw [hsm, E.add_left, E.smul_real_left, E.smul_real_left, riemann_neg_left, r_mul_neg]
        · change E.eval (vecSmul K (a, b) v) w =
            K.add (K.mul a (E.eval v w)) (K.mul b (E.eval (vecSmul K K.cI v) w))
          rw [hv, E.add_left, E.smul_real_left, E.smul_real_left]
      conj_symm := fun v w => by
        unfold riemannHermEval
        apply Prod.ext
        · change E.eval (vecSmul K K.cI w) v = E.eval (vecSmul K K.cI v) w
          have h1 : E.eval (vecSmul K K.cI w) v =
              E.eval (vecSmul K K.cI (vecSmul K K.cI w)) (vecSmul K K.cI v) :=
            (E.cplx_compat _ _).symm
          have hi2 : vecSmul K K.cI (vecSmul K K.cI w) = vecNeg K w := by
            rw [vecSmul_smul, c_i_mul_i, vecSmul_neg_one]
          rw [h1, hi2, riemann_neg_left, E.skew, r_neg_neg]
        · exact E.skew v w
      im_int := E.int_on_lattice
    }
    exact ⟨H, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ### Section 5: Part (2) — Appell-Humbert Group & Canonical Cocycles -/

private def datumAdd (K : ComplexExpSystem) {g : Nat} {Γ : Lattice K g}
    (D1 D2 : AppellHumbertDatum K g Γ) : AppellHumbertDatum K g Γ :=
  { H := {
      eval := fun v w => K.cAdd (D1.H.eval v w) (D2.H.eval v w)
      add_left := fun u v w => by
        rw [D1.H.add_left, D2.H.add_left, c_add4]
      smul_left := fun c v w => by
        rw [D1.H.smul_left, D2.H.smul_left, c_left_distrib]
      conj_symm := fun v w => by
        rw [D1.H.conj_symm, D2.H.conj_symm, c_conj_add]
      im_int := fun v w hv hw => by
        rcases D1.H.im_int v w hv hw with ⟨m1, hm1⟩
        rcases D2.H.im_int v w hv hw with ⟨m2, hm2⟩
        exact ⟨m1 + m2, by
          change K.add (D1.H.eval v w).2 (D2.H.eval v w).2 = K.intCast (m1 + m2)
          rw [hm1, hm2, r_intCast_add]⟩
    }
    α := {
      val := fun l => K.cMul (D1.α.val l) (D2.α.val l)
      unit := fun l hl => c_unit_mul K (D1.α.unit l hl) (D2.α.unit l hl)
      mul_law := fun l m hl hm => by
        rw [D1.α.mul_law l m hl hm, D2.α.mul_law l m hl hm]
        have hexp : K.exp (K.zero, K.mul K.pi (K.cAdd (D1.H.eval l m) (D2.H.eval l m)).2) =
            K.cMul (K.exp (K.zero, K.mul K.pi (D1.H.eval l m).2))
                   (K.exp (K.zero, K.mul K.pi (D2.H.eval l m).2)) := by
          rw [← c_exp_add]
          apply congrArg K.exp
          apply Prod.ext
          · exact (K.zero_add K.zero).symm
          · exact K.left_distrib K.pi (D1.H.eval l m).2 (D2.H.eval l m).2
        rw [hexp, c_mul4, c_mul4 K (D1.α.val l) (D1.α.val m) (D2.α.val l) (D2.α.val m)]
    }
  }

private theorem canonicalCocycle_datumAdd (K : ComplexExpSystem) {g : Nat} {Γ : Lattice K g}
    (D1 D2 : AppellHumbertDatum K g Γ) (l v : Fin g → K.R × K.R) :
    canonicalCocycle K (datumAdd K D1 D2) l v =
      mulCocycle K (canonicalCocycle K D1) (canonicalCocycle K D2) l v := by
  unfold canonicalCocycle mulCocycle datumAdd
  dsimp only
  rw [c_left_distrib, c_left_distrib, c_add4, c_exp_add, c_mul4]

private theorem canonicalCocycle_is_factor (K : ComplexExpSystem) {g : Nat} {Γ : Lattice K g}
    (D : AppellHumbertDatum K g Γ) :
    IsFactorOfAutomorphy K g Γ (canonicalCocycle K D) := by
  constructor
  · intro l v hl
    exact c_mul_ne_zero K (c_unit_ne_zero K (D.α.unit l hl)) (c_exp_ne_zero K _)
  · intro l m v hl hm
    unfold canonicalCocycle
    dsimp only
    let hp := K.mul K.pi (K.inv K.two)
    rw [D.α.mul_law l m hl hm]
    have h2hp : K.mul K.two hp = K.pi := by
      show K.mul K.two (K.mul K.pi (K.inv K.two)) = K.pi
      rw [K.mul_comm K.pi, ← K.mul_assoc, K.mul_inv_cancel _ (r_two_ne_zero K), K.one_mul]
    have hdiff : K.cSub (K.cMul (K.cReal K.pi) (D.H.eval m l))
                        (K.cMul (K.cReal hp) (K.cAdd (D.H.eval l m) (D.H.eval m l))) =
                 (K.zero, K.neg (K.mul K.pi (D.H.eval l m).2)) := by
      have hconj : D.H.eval m l = K.cConj (D.H.eval l m) := D.H.conj_symm l m
      rw [hconj]
      cases D.H.eval l m with | mk re im =>
      rw [c_real_mul_pair, c_real_mul_pair]
      apply Prod.ext
      · change K.add (K.mul K.pi re) (K.neg (K.mul hp (K.add re re))) = K.zero
        have hrr : K.add re re = K.mul K.two re := by
          show K.add re re = K.mul (K.add K.one K.one) re
          rw [r_right_distrib, K.one_mul]
        rw [hrr, ← K.mul_assoc, K.mul_comm hp K.two, h2hp, r_add_right_neg]
      · change K.add (K.mul K.pi (K.neg im)) (K.neg (K.mul hp (K.add im (K.neg im)))) =
          K.neg (K.mul K.pi im)
        rw [r_add_right_neg, r_mul_zero, r_neg_zero, r_add_zero, r_mul_neg]
    have hexp_eq :
        K.cAdd (K.cAdd (K.cMul (K.cReal K.pi) (D.H.eval (vecAdd K v m) l))
                       (K.cMul (K.cReal hp) (D.H.eval l l)))
               (K.cAdd (K.cMul (K.cReal K.pi) (D.H.eval v m))
                       (K.cMul (K.cReal hp) (D.H.eval m m))) =
        K.cAdd (K.zero, K.neg (K.mul K.pi (D.H.eval l m).2))
               (K.cAdd (K.cMul (K.cReal K.pi) (D.H.eval v (vecAdd K l m)))
                       (K.cMul (K.cReal hp) (D.H.eval (vecAdd K l m) (vecAdd K l m)))) := by
      rw [D.H.add_left v m l, herm_add_right K D.H.toHermitianForm v l m,
          D.H.add_left l m (vecAdd K l m),
          herm_add_right K D.H.toHermitianForm l l m,
          herm_add_right K D.H.toHermitianForm m l m,
          c_left_distrib, c_left_distrib, c_left_distrib, c_left_distrib, c_left_distrib]
      rw [← hdiff]
      have hXY : K.cMul (K.cReal hp) (K.cAdd (D.H.eval l m) (D.H.eval m l)) =
          K.cAdd (K.cMul (K.cReal hp) (D.H.eval l m)) (K.cMul (K.cReal hp) (D.H.eval m l)) :=
        c_left_distrib K _ _ _
      rw [hXY]
      unfold ComplexExpSystem.cSub
      let A := K.cMul (K.cReal K.pi) (D.H.eval v l)
      let B := K.cMul (K.cReal K.pi) (D.H.eval m l)
      let C := K.cMul (K.cReal hp) (D.H.eval l l)
      let P := K.cMul (K.cReal K.pi) (D.H.eval v m)
      let Q := K.cMul (K.cReal hp) (D.H.eval m m)
      let X := K.cMul (K.cReal hp) (D.H.eval l m)
      let Y := K.cMul (K.cReal hp) (D.H.eval m l)
      change K.cAdd (K.cAdd (K.cAdd A B) C) (K.cAdd P Q) =
             K.cAdd (K.cAdd B (K.cNeg (K.cAdd X Y)))
                    (K.cAdd (K.cAdd A P) (K.cAdd (K.cAdd C X) (K.cAdd Y Q)))
      have h1 : K.cAdd (K.cAdd (K.cAdd A B) C) (K.cAdd P Q) =
                K.cAdd B (K.cAdd (K.cAdd A P) (K.cAdd C Q)) := by
        rw [c_add_assoc K A B C, c_add_comm K B C, ← c_add_assoc K A C B,
            c_add_assoc K (K.cAdd A C) B, c_add_comm K B (K.cAdd P Q),
            ← c_add_assoc K (K.cAdd A C) (K.cAdd P Q) B, c_add_comm K _ B, c_add4]
      have h2 : K.cAdd (K.cAdd C X) (K.cAdd Y Q) = K.cAdd (K.cAdd X Y) (K.cAdd C Q) := by
        rw [c_add4, c_add_comm K C Y, c_add4, c_add_comm K Y X]
      rw [h1, h2]
      calc K.cAdd B (K.cAdd (K.cAdd A P) (K.cAdd C Q))
          = K.cAdd (K.cAdd B K.cZero) (K.cAdd (K.cAdd A P) (K.cAdd C Q)) := by rw [c_add_zero]
        _ = K.cAdd (K.cAdd B (K.cAdd (K.cNeg (K.cAdd X Y)) (K.cAdd X Y)))
                   (K.cAdd (K.cAdd A P) (K.cAdd C Q)) := by rw [c_add_left_neg]
        _ = K.cAdd (K.cAdd B (K.cNeg (K.cAdd X Y)))
                   (K.cAdd (K.cAdd X Y) (K.cAdd (K.cAdd A P) (K.cAdd C Q))) := by
              rw [← c_add_assoc K B, c_add_assoc]
        _ = K.cAdd (K.cAdd B (K.cNeg (K.cAdd X Y)))
                   (K.cAdd (K.cAdd A P) (K.cAdd (K.cAdd X Y) (K.cAdd C Q))) := by
              congr 1
              rw [← c_add_assoc K (K.cAdd X Y), c_add_comm K (K.cAdd X Y) (K.cAdd A P), c_add_assoc]
    rcases D.H.im_int l m hl hm with ⟨k_int, hk_int⟩
    have hexp_sign : K.exp (K.zero, K.neg (K.mul K.pi (D.H.eval l m).2)) =
        K.exp (K.zero, K.mul K.pi (D.H.eval l m).2) := by
      rw [hk_int]
      exact c_exp_pi_i_int_neg K k_int
    calc K.cMul (K.cMul (K.cMul (D.α.val l) (D.α.val m)) (K.exp (K.zero, K.mul K.pi (D.H.eval l m).2)))
                (K.exp (K.cAdd (K.cMul (K.cReal K.pi) (D.H.eval v (vecAdd K l m)))
                               (K.cMul (K.cReal hp) (D.H.eval (vecAdd K l m) (vecAdd K l m)))))
        = K.cMul (K.cMul (D.α.val l) (D.α.val m))
                 (K.cMul (K.exp (K.zero, K.neg (K.mul K.pi (D.H.eval l m).2)))
                         (K.exp (K.cAdd (K.cMul (K.cReal K.pi) (D.H.eval v (vecAdd K l m)))
                                        (K.cMul (K.cReal hp) (D.H.eval (vecAdd K l m) (vecAdd K l m)))))) := by
            rw [hexp_sign, c_mul_assoc]
      _ = K.cMul (K.cMul (D.α.val l) (D.α.val m))
                 (K.exp (K.cAdd (K.cAdd (K.cMul (K.cReal K.pi) (D.H.eval (vecAdd K v m) l))
                                        (K.cMul (K.cReal hp) (D.H.eval l l)))
                                (K.cAdd (K.cMul (K.cReal K.pi) (D.H.eval v m))
                                        (K.cMul (K.cReal hp) (D.H.eval m m))))) := by
            rw [← c_exp_add, hexp_eq]
      _ = K.cMul (K.cMul (D.α.val l)
                         (K.exp (K.cAdd (K.cMul (K.cReal K.pi) (D.H.eval (vecAdd K v m) l))
                                        (K.cMul (K.cReal hp) (D.H.eval l l)))))
                 (K.cMul (D.α.val m)
                         (K.exp (K.cAdd (K.cMul (K.cReal K.pi) (D.H.eval v m))
                                        (K.cMul (K.cReal hp) (D.H.eval m m))))) := by
            rw [c_exp_add, c_mul4]

private def datumZero (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g) :
    AppellHumbertDatum K g Γ :=
  { H := {
      eval := fun _ _ => K.cZero
      add_left := fun _ _ _ => (c_zero_add K K.cZero).symm
      smul_left := fun c _ _ => (c_mul_zero K c).symm
      conj_symm := fun _ _ => Prod.ext rfl (r_neg_zero K).symm
      im_int := fun _ _ _ _ => ⟨0, rfl⟩
    }
    α := {
      val := fun _ => K.cOne
      unit := fun _ _ => by
        unfold ComplexExpSystem.isUnitCircle
        rw [c_one_mul]
        exact Prod.ext rfl (r_neg_zero K)
      mul_law := fun _ _ _ _ => by
        change K.cOne = K.cMul (K.cMul K.cOne K.cOne) (K.exp (K.zero, K.mul K.pi K.zero))
        rw [c_one_mul, r_mul_zero]
        change K.cOne = K.cMul K.cOne (K.exp K.cZero)
        rw [c_exp_zero, c_one_mul]
    }
  }

private theorem part2_appell_humbert (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g) :
    (∀ D : AppellHumbertDatum K g Γ,
      IsFactorOfAutomorphy K g Γ (canonicalCocycle K D)) ∧
    (∀ D1 D2 : AppellHumbertDatum K g Γ,
      ∃ D12 : AppellHumbertDatum K g Γ,
        (∀ v w, D12.H.eval v w = K.cAdd (D1.H.eval v w) (D2.H.eval v w)) ∧
        (∀ l v, Γ.mem l →
          canonicalCocycle K D12 l v =
            mulCocycle K (canonicalCocycle K D1) (canonicalCocycle K D2) l v)) ∧
    (∀ χ : LatticeChar K g Γ,
      ∃ D : AppellHumbertDatum K g Γ,
        (∀ v w, D.H.eval v w = K.cZero) ∧
        (∀ l v, Γ.mem l → canonicalCocycle K D l v = χ.val l)) := by
  refine ⟨fun D => canonicalCocycle_is_factor K D, ?_, ?_⟩
  · intro D1 D2
    exact ⟨datumAdd K D1 D2, fun _ _ => rfl, fun l v _ => canonicalCocycle_datumAdd K D1 D2 l v⟩
  · intro χ
    let H0 := (datumZero K g Γ).H
    let αχ : SemiCharacter K g Γ H0 := {
      val := χ.val
      unit := χ.unit
      mul_law := fun l m hl hm => by
        rw [χ.map_add l m hl hm]
        change K.cMul (χ.val l) (χ.val m) =
          K.cMul (K.cMul (χ.val l) (χ.val m)) (K.exp (K.zero, K.mul K.pi K.zero))
        rw [r_mul_zero]
        change K.cMul (χ.val l) (χ.val m) =
          K.cMul (K.cMul (χ.val l) (χ.val m)) (K.exp K.cZero)
        rw [c_exp_zero, c_mul_one]
    }
    refine ⟨⟨H0, αχ⟩, fun _ _ => rfl, fun l v _ => ?_⟩
    unfold canonicalCocycle
    change K.cMul (χ.val l)
      (K.exp (K.cAdd (K.cMul (K.cReal K.pi) K.cZero)
                     (K.cMul (K.cReal (K.mul K.pi (K.inv K.two))) K.cZero))) = χ.val l
    rw [c_mul_zero, c_mul_zero, c_zero_add, c_exp_zero, c_mul_one]

/-! ### Section 6: Part (3) — Polarization Decomposition into Ample Data -/

private def datumNatPow (K : ComplexExpSystem) {g : Nat} {Γ : Lattice K g}
    (D0 : AppellHumbertDatum K g Γ) : Nat → AppellHumbertDatum K g Γ
  | 0 => datumZero K g Γ
  | n + 1 => datumAdd K (datumNatPow K D0 n) D0

private theorem datumNatPow_H (K : ComplexExpSystem) {g : Nat} {Γ : Lattice K g}
    (D0 : AppellHumbertDatum K g Γ) (n : Nat) (v w : Fin g → K.R × K.R) :
    (datumNatPow K D0 n).H.eval v w = K.cMul (K.cReal (K.natCast n)) (D0.H.eval v w) := by
  induction n with
  | zero =>
      change K.cZero = K.cMul K.cZero (D0.H.eval v w)
      rw [c_zero_mul]
  | succ n ih =>
      change K.cAdd ((datumNatPow K D0 n).H.eval v w) (D0.H.eval v w) =
        K.cMul (K.cReal (K.add (K.natCast n) K.one)) (D0.H.eval v w)
      rw [ih, c_real_add, c_right_distrib, c_real_one, c_one_mul]

private def stdBasis (K : ComplexExpSystem) (g : Nat) (i : Fin g) : Fin g → K.R × K.R :=
  fun j => if j = i then K.cOne else K.cZero

private def finSumC (K : ComplexExpSystem) : {g : Nat} → (Fin g → K.R × K.R) → K.R × K.R
  | 0, _ => K.cZero
  | _ + 1, f => K.cAdd (finSumC K (fun i => f i.castSucc)) (f (Fin.last _))

private def finSumVec (K : ComplexExpSystem) {g : Nat} :
    {m : Nat} → (Fin m → (Fin g → K.R × K.R)) → (Fin g → K.R × K.R)
  | 0, _ => vecZero K g
  | _ + 1, f => vecAdd K (finSumVec K (fun i => f i.castSucc)) (f (Fin.last _))

private theorem finSumR_fst (K : ComplexExpSystem) :
    {g : Nat} → (f : Fin g → K.R × K.R) → (finSumC K f).1 = finSumR K (fun i => (f i).1)
  | 0, _ => rfl
  | _ + 1, f => by
      change K.add (finSumC K (fun i => f i.castSucc)).1 (f (Fin.last _)).1 =
        K.add (finSumR K (fun i => (f i.castSucc).1)) (f (Fin.last _)).1
      rw [finSumR_fst K (fun i => f i.castSucc)]

private theorem finSumR_nonneg (K : ComplexExpSystem) :
    {g : Nat} → (f : Fin g → K.R) → (∀ i, K.le K.zero (f i)) → K.le K.zero (finSumR K f)
  | 0, _, _ => K.le_refl K.zero
  | _ + 1, f, hf => by
      have h1 := finSumR_nonneg K (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 := hf (Fin.last _)
      have h3 := r_add_le_add K h1 h2
      rw [K.zero_add] at h3
      exact h3

private theorem finSumR_le (K : ComplexExpSystem) :
    {g : Nat} → (f h : Fin g → K.R) → (∀ i, K.le (f i) (h i)) →
    K.le (finSumR K f) (finSumR K h)
  | 0, _, _, _ => K.le_refl K.zero
  | _ + 1, _, _, hle =>
      r_add_le_add K (finSumR_le K _ _ (fun i => hle i.castSucc)) (hle (Fin.last _))

private theorem finSumR_neg (K : ComplexExpSystem) :
    {g : Nat} → (f : Fin g → K.R) →
    finSumR K (fun i => K.neg (f i)) = K.neg (finSumR K f)
  | 0, _ => (r_neg_zero K).symm
  | _ + 1, f => by
      change K.add (finSumR K (fun i => K.neg (f i.castSucc))) (K.neg (f (Fin.last _))) =
        K.neg (K.add (finSumR K (fun i => f i.castSucc)) (f (Fin.last _)))
      rw [finSumR_neg K (fun i => f i.castSucc), r_neg_add]

private theorem finSumR_mul_right (K : ComplexExpSystem) (c : K.R) :
    {g : Nat} → (f : Fin g → K.R) →
    finSumR K (fun i => K.mul (f i) c) = K.mul (finSumR K f) c
  | 0, _ => (r_zero_mul K c).symm
  | _ + 1, f => by
      change K.add (finSumR K (fun i => K.mul (f i.castSucc) c)) (K.mul (f (Fin.last _)) c) =
        K.mul (K.add (finSumR K (fun i => f i.castSucc)) (f (Fin.last _))) c
      rw [finSumR_mul_right K c (fun i => f i.castSucc), r_right_distrib]

private theorem finSumR_le_of_nonneg (K : ComplexExpSystem) :
    {g : Nat} → (f : Fin g → K.R) → (∀ i, K.le K.zero (f i)) → (j : Fin g) →
    K.le (f j) (finSumR K f)
  | 0, _, _, j => Fin.elim0 j
  | n + 1, f, hf, j => by
      refine Fin.lastCases ?_ ?_ j
      · exact r_le_add_of_nonneg_left K
          (finSumR_nonneg K (fun i => f i.castSucc) (fun i => hf i.castSucc))
      · intro i
        exact K.le_trans _ _ _
          (finSumR_le_of_nonneg K (fun k => f k.castSucc) (fun k => hf k.castSucc) i)
          (r_le_add_of_nonneg_right K (hf (Fin.last n)))

private theorem finSumR_pos_of_exists (K : ComplexExpSystem) :
    {g : Nat} → (f : Fin g → K.R) → (∀ i, K.le K.zero (f i)) →
    (∃ j, K.lt K.zero (f j)) → K.lt K.zero (finSumR K f)
  | 0, _, _, ⟨j, _⟩ => Fin.elim0 j
  | _ + 1, f, hf, ⟨j, hj⟩ => by
      have hle := finSumR_le_of_nonneg K f hf j
      refine ⟨K.le_trans _ _ _ hj.1 hle, ?_⟩
      intro heq
      rw [← heq] at hle
      exact hj.2 (K.le_antisymm _ _ hj.1 hle)

private theorem vecNormSq_pos (K : ComplexExpSystem) {g : Nat} {v : Fin g → K.R × K.R}
    (hv : ∃ i : Fin g, v i ≠ K.cZero) : K.lt K.zero (vecNormSq K v) := by
  rcases hv with ⟨i, hi⟩
  exact finSumR_pos_of_exists K (fun j => K.cNormSq (v j))
    (fun j => c_normSq_nonneg K (v j)) ⟨i, c_normSq_pos K hi⟩

private theorem finSumVec_eval (K : ComplexExpSystem) {g : Nat} :
    {m : Nat} → (f : Fin m → (Fin g → K.R × K.R)) → (j : Fin g) →
    finSumVec K f j = finSumC K (fun i => f i j)
  | 0, _, _ => rfl
  | _ + 1, f, j => by
      change K.cAdd (finSumVec K (fun i => f i.castSucc) j) (f (Fin.last _) j) =
        K.cAdd (finSumC K (fun i => f i.castSucc j)) (f (Fin.last _) j)
      rw [finSumVec_eval K (fun i => f i.castSucc) j]

private theorem finSumC_single (K : ComplexExpSystem) :
    {g : Nat} → (j : Fin g) → (c : K.R × K.R) →
    finSumC K (fun i => if j = i then c else K.cZero) = c
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, c => by
      refine Fin.lastCases ?_ ?_ j
      · have hz : ∀ {m : Nat}, finSumC K (fun (_ : Fin m) => K.cZero) = K.cZero := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
              change K.cAdd (finSumC K (fun _ => K.cZero)) K.cZero = K.cZero
              rw [ih, c_zero_add]
        have hfn : (fun i : Fin n => if Fin.last n = i.castSucc then c else K.cZero) =
            fun _ => K.cZero := by
          funext i
          have hne : Fin.last n ≠ i.castSucc := fun h => by
            have := congrArg Fin.val h
            exact Nat.ne_of_gt i.isLt this
          simp [hne]
        change K.cAdd (finSumC K (fun i : Fin n => if Fin.last n = i.castSucc then c else K.cZero))
                      (if Fin.last n = Fin.last n then c else K.cZero) = c
        rw [hfn, hz, if_pos rfl, c_zero_add]
      · intro k
        have hne : k.castSucc ≠ Fin.last n := fun h => by
          have := congrArg Fin.val h
          exact Nat.ne_of_lt k.isLt this
        have hfn : (fun i : Fin n => if k.castSucc = i.castSucc then c else K.cZero) =
            (fun i : Fin n => if k = i then c else K.cZero) := by
          funext i
          by_cases h : k = i
          · subst h; simp
          · have h2 : k.castSucc ≠ i.castSucc := fun hc => h (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) hc))
            simp [h, h2]
        change K.cAdd (finSumC K (fun i : Fin n => if k.castSucc = i.castSucc then c else K.cZero))
                      (if k.castSucc = Fin.last n then c else K.cZero) = c
        rw [hfn, if_neg hne, c_add_zero]
        exact finSumC_single K k c

private theorem vec_eq_finSum_stdBasis (K : ComplexExpSystem) {g : Nat} (v : Fin g → K.R × K.R) :
    v = finSumVec K (fun i => vecSmul K (v i) (stdBasis K g i)) := by
  funext j
  rw [finSumVec_eval]
  have hfn : (fun i : Fin g => vecSmul K (v i) (stdBasis K g i) j) =
      (fun i : Fin g => if j = i then v j else K.cZero) := by
    funext i
    unfold vecSmul stdBasis
    by_cases h : j = i
    · subst h; rw [if_pos rfl, if_pos rfl, c_mul_one]
    · rw [if_neg h, if_neg h, c_mul_zero]
  rw [hfn, finSumC_single]

private theorem herm_finSumVec_left (K : ComplexExpSystem) {g : Nat} (H : HermitianForm K g)
    (w : Fin g → K.R × K.R) :
    {m : Nat} → (f : Fin m → (Fin g → K.R × K.R)) →
    H.eval (finSumVec K f) w = finSumC K (fun i => H.eval (f i) w)
  | 0, _ => herm_zero_left K H w
  | _ + 1, f => by
      change H.eval (vecAdd K (finSumVec K (fun i => f i.castSucc)) (f (Fin.last _))) w =
        K.cAdd (finSumC K (fun i => H.eval (f i.castSucc) w)) (H.eval (f (Fin.last _)) w)
      rw [H.add_left, herm_finSumVec_left K H w (fun i => f i.castSucc)]

private theorem herm_finSumVec_right (K : ComplexExpSystem) {g : Nat} (H : HermitianForm K g)
    (v : Fin g → K.R × K.R) :
    {m : Nat} → (f : Fin m → (Fin g → K.R × K.R)) →
    H.eval v (finSumVec K f) = finSumC K (fun i => H.eval v (f i))
  | 0, _ => by
      change H.eval v (vecZero K g) = K.cZero
      rw [← c_conj_conj K (H.eval v (vecZero K g)), ← H.conj_symm, herm_zero_left]
      exact Prod.ext rfl (r_neg_zero K)
  | _ + 1, f => by
      change H.eval v (vecAdd K (finSumVec K (fun i => f i.castSucc)) (f (Fin.last _))) =
        K.cAdd (finSumC K (fun i => H.eval v (f i.castSucc))) (H.eval v (f (Fin.last _)))
      rw [herm_add_right, herm_finSumVec_right K H v (fun i => f i.castSucc)]

private def coeffBound (K : ComplexExpSystem) (c : K.R) : K.R :=
  K.mul (K.add (K.mul c c) K.one) (K.inv K.two)

private theorem coeffBound_nonneg (K : ComplexExpSystem) (c : K.R) :
    K.le K.zero (coeffBound K c) := by
  unfold coeffBound
  have h1 : K.le K.zero (K.add (K.mul c c) K.one) :=
    (r_add_pos_of_nonneg_of_pos K (r_sq_nonneg K c) (r_zero_lt_one K)).1
  exact K.mul_nonneg _ _ h1 (r_inv_pos K (r_zero_lt_two K)).1

private theorem amgm_bilinear_bound (K : ComplexExpSystem) (c p q : K.R) :
    K.le (K.neg (K.mul (coeffBound K c) (K.add (K.mul p p) (K.mul q q))))
         (K.mul c (K.mul p q)) := by
  have hsq : K.le K.zero (K.mul (K.add (K.mul c p) q) (K.add (K.mul c p) q)) :=
    r_sq_nonneg K _
  have hexp : K.mul (K.add (K.mul c p) q) (K.add (K.mul c p) q) =
      K.add (K.add (K.mul (K.mul c c) (K.mul p p)) (K.mul q q))
            (K.mul K.two (K.mul c (K.mul p q))) := by
    rw [r_right_distrib, K.left_distrib, K.left_distrib]
    have h1 : K.mul (K.mul c p) (K.mul c p) = K.mul (K.mul c c) (K.mul p p) := by
      rw [K.mul_assoc, ← K.mul_assoc p c p, K.mul_comm p c, K.mul_assoc c p p, ← K.mul_assoc]
    have h2 : K.mul q (K.mul c p) = K.mul c (K.mul p q) := by
      rw [K.mul_comm q, K.mul_assoc]
    have h3 : K.mul (K.mul c p) q = K.mul c (K.mul p q) := K.mul_assoc c p q
    have h4 : K.add (K.mul c (K.mul p q)) (K.mul c (K.mul p q)) =
        K.mul K.two (K.mul c (K.mul p q)) := by
      show K.add _ _ = K.mul (K.add K.one K.one) _
      rw [r_right_distrib, K.one_mul]
    rw [h1, h2, h3, r_add4, K.add_comm (K.mul c (K.mul p q)) (K.mul q q),
        r_add4, h4]
  rw [hexp] at hsq
  have hcc : K.le (K.mul c c) (K.add (K.mul c c) K.one) :=
    r_le_add_of_nonneg_right K (r_zero_le_one K)
  have h1c : K.le K.one (K.add (K.mul c c) K.one) :=
    r_le_add_of_nonneg_left K (r_sq_nonneg K c)
  have hdom : K.le (K.add (K.mul (K.mul c c) (K.mul p p)) (K.mul q q))
                   (K.mul (K.add (K.mul c c) K.one) (K.add (K.mul p p) (K.mul q q))) := by
    rw [K.left_distrib]
    refine r_add_le_add K (r_mul_le_mul_of_nonneg_right K (r_sq_nonneg K p) hcc) ?_
    have hq := r_mul_le_mul_of_nonneg_right K (r_sq_nonneg K q) h1c
    rw [K.one_mul] at hq
    exact hq
  have hcomb : K.le K.zero
      (K.add (K.mul (K.add (K.mul c c) K.one) (K.add (K.mul p p) (K.mul q q)))
             (K.mul K.two (K.mul c (K.mul p q)))) :=
    K.le_trans _ _ _ hsq (r_add_le_add_right K _ hdom)
  have hinv := r_mul_le_mul_of_nonneg_left K (r_inv_pos K (r_zero_lt_two K)).1 hcomb
  rw [r_mul_zero, K.left_distrib, ← K.mul_assoc, ← K.mul_assoc,
      r_inv_mul_cancel K (r_two_ne_zero K), K.one_mul, K.mul_comm (K.inv K.two)] at hinv
  have hfin := K.add_le_add_left _ _
    (K.neg (K.mul (coeffBound K c) (K.add (K.mul p p) (K.mul q q)))) hinv
  rw [r_add_zero, ← K.add_assoc] at hfin
  unfold coeffBound at hfin ⊢
  rw [K.add_left_neg, K.zero_add] at hfin
  exact hfin

private theorem herm_term_lower_bound (K : ComplexExpSystem) (m u v : K.R × K.R) :
    K.le (K.neg (K.mul (K.add (coeffBound K m.1) (coeffBound K m.2))
                       (K.add (K.cNormSq u) (K.cNormSq v))))
         (K.cMul u (K.cMul (K.cConj v) m)).1 := by
  cases m with | mk a b =>
  cases u with | mk x1 y1 =>
  cases v with | mk x2 y2 =>
    have h1 := amgm_bilinear_bound K a x1 x2
    have h2 := amgm_bilinear_bound K a y1 y2
    have h3 := amgm_bilinear_bound K (K.neg b) y1 x2
    have h4 := amgm_bilinear_bound K b x1 y2
    have hcb : coeffBound K (K.neg b) = coeffBound K b := by
      unfold coeffBound; rw [r_neg_mul_neg]
    rw [hcb] at h3
    have hsum := r_add_le_add K (r_add_le_add K h1 h2) (r_add_le_add K h3 h4)
    have hlhs :
        K.add (K.add (K.neg (K.mul (coeffBound K a) (K.add (K.mul x1 x1) (K.mul x2 x2))))
                     (K.neg (K.mul (coeffBound K a) (K.add (K.mul y1 y1) (K.mul y2 y2)))))
              (K.add (K.neg (K.mul (coeffBound K b) (K.add (K.mul y1 y1) (K.mul x2 x2))))
                     (K.neg (K.mul (coeffBound K b) (K.add (K.mul x1 x1) (K.mul y2 y2))))) =
        K.neg (K.mul (K.add (coeffBound K a) (coeffBound K b))
                     (K.add (K.cNormSq (x1, y1)) (K.cNormSq (x2, y2)))) := by
      rw [← r_neg_add, ← r_neg_add, ← r_neg_add, ← K.left_distrib, ← K.left_distrib]
      have ha_eq : K.add (K.add (K.mul x1 x1) (K.mul x2 x2)) (K.add (K.mul y1 y1) (K.mul y2 y2)) =
          K.add (K.cNormSq (x1, y1)) (K.cNormSq (x2, y2)) := r_add4 K _ _ _ _
      have hb_eq : K.add (K.add (K.mul y1 y1) (K.mul x2 x2)) (K.add (K.mul x1 x1) (K.mul y2 y2)) =
          K.add (K.cNormSq (x1, y1)) (K.cNormSq (x2, y2)) := by
        rw [r_add4 K (K.mul y1 y1) (K.mul x2 x2) (K.mul x1 x1) (K.mul y2 y2),
            K.add_comm (K.mul y1 y1) (K.mul x1 x1)]
        rfl
      rw [ha_eq, hb_eq, ← r_right_distrib]
    have hrhs :
        K.add (K.add (K.mul a (K.mul x1 x2)) (K.mul a (K.mul y1 y2)))
              (K.add (K.mul (K.neg b) (K.mul y1 x2)) (K.mul b (K.mul x1 y2))) =
        (K.cMul (x1, y1) (K.cMul (K.cConj (x2, y2)) (a, b))).1 := by
      change K.add (K.add (K.mul a (K.mul x1 x2)) (K.mul a (K.mul y1 y2)))
                   (K.add (K.mul (K.neg b) (K.mul y1 x2)) (K.mul b (K.mul x1 y2))) =
        K.add (K.mul x1 (K.add (K.mul x2 a) (K.neg (K.mul (K.neg y2) b))))
              (K.neg (K.mul y1 (K.add (K.mul x2 b) (K.mul (K.neg y2) a))))
      rw [r_neg_mul, r_neg_mul, r_neg_mul, r_neg_neg, K.left_distrib, K.left_distrib,
          r_neg_add, r_mul_neg, r_neg_neg]
      have t1 : K.mul a (K.mul x1 x2) = K.mul x1 (K.mul x2 a) := by
        rw [K.mul_comm a, K.mul_assoc]
      have t2 : K.mul a (K.mul y1 y2) = K.mul y1 (K.mul y2 a) := by
        rw [K.mul_comm a, K.mul_assoc]
      have t3 : K.neg (K.mul b (K.mul y1 x2)) = K.neg (K.mul y1 (K.mul x2 b)) := by
        rw [K.mul_comm b, K.mul_assoc]
      have t4 : K.mul b (K.mul x1 y2) = K.mul x1 (K.mul y2 b) := by
        rw [K.mul_comm b, K.mul_assoc]
      rw [t1, t2, t3, t4,
          r_add4 K (K.mul x1 (K.mul x2 a)) (K.mul y1 (K.mul y2 a))
                   (K.neg (K.mul y1 (K.mul x2 b))) (K.mul x1 (K.mul y2 b)),
          K.add_comm (K.mul y1 (K.mul y2 a)) (K.mul x1 (K.mul y2 b)),
          K.add_comm (K.neg (K.mul y1 (K.mul x2 b))) (K.mul y1 (K.mul y2 a)),
          r_add4 K (K.mul x1 (K.mul x2 a)) (K.neg (K.mul y1 (K.mul x2 b)))
                   (K.mul x1 (K.mul y2 b)) (K.mul y1 (K.mul y2 a)),
          K.add_comm (K.neg (K.mul y1 (K.mul x2 b))) (K.mul y1 (K.mul y2 a))]
    rw [hlhs, hrhs] at hsum
    exact hsum

private theorem herm_global_lower_bound (K : ComplexExpSystem) {g : Nat} (H : HermitianForm K g) :
    ∃ B : K.R, K.le K.zero B ∧
      ∀ v : Fin g → K.R × K.R, K.le (K.neg (K.mul B (vecNormSq K v))) (H.eval v v).1 := by
  let M : Fin g → Fin g → K.R := fun i j =>
    K.add (coeffBound K (H.eval (stdBasis K g i) (stdBasis K g j)).1)
          (coeffBound K (H.eval (stdBasis K g i) (stdBasis K g j)).2)
  have hM : ∀ i j, K.le K.zero (M i j) := fun i j => by
    have h := r_add_le_add K
      (coeffBound_nonneg K (H.eval (stdBasis K g i) (stdBasis K g j)).1)
      (coeffBound_nonneg K (H.eval (stdBasis K g i) (stdBasis K g j)).2)
    rw [K.zero_add] at h; exact h
  let C : K.R := finSumR K (fun i => finSumR K (fun j => M i j))
  have hC : K.le K.zero C := finSumR_nonneg K _ (fun i => finSumR_nonneg K _ (fun j => hM i j))
  refine ⟨K.mul C K.two, K.mul_nonneg _ _ hC (r_zero_lt_two K).1, fun v => ?_⟩
  have hdecomp : H.eval v v =
      finSumC K (fun i => finSumC K (fun j =>
        K.cMul (v i) (K.cMul (K.cConj (v j)) (H.eval (stdBasis K g i) (stdBasis K g j))))) := by
    have hv := vec_eq_finSum_stdBasis K v
    calc H.eval v v
        = H.eval (finSumVec K (fun i => vecSmul K (v i) (stdBasis K g i)))
                 (finSumVec K (fun j => vecSmul K (v j) (stdBasis K g j))) := by
            rw [← hv]
      _ = finSumC K (fun i => H.eval (vecSmul K (v i) (stdBasis K g i))
                                     (finSumVec K (fun j => vecSmul K (v j) (stdBasis K g j)))) :=
            herm_finSumVec_left K H _ _
      _ = finSumC K (fun i => finSumC K (fun j =>
            H.eval (vecSmul K (v i) (stdBasis K g i)) (vecSmul K (v j) (stdBasis K g j)))) := by
            congr 1; funext i; exact herm_finSumVec_right K H _ _
      _ = finSumC K (fun i => finSumC K (fun j =>
            K.cMul (v i) (K.cMul (K.cConj (v j)) (H.eval (stdBasis K g i) (stdBasis K g j))))) := by
            congr 1; funext i; congr 1; funext j
            rw [H.smul_left, herm_smul_right]
  rw [hdecomp, finSumR_fst]
  have hinner : ∀ i : Fin g,
      (finSumC K (fun j =>
        K.cMul (v i) (K.cMul (K.cConj (v j)) (H.eval (stdBasis K g i) (stdBasis K g j))))).1 =
      finSumR K (fun j =>
        (K.cMul (v i) (K.cMul (K.cConj (v j)) (H.eval (stdBasis K g i) (stdBasis K g j)))).1) :=
    fun i => finSumR_fst K _
  simp only [hinner]
  have hterm : ∀ i j : Fin g,
      K.le (K.neg (K.mul (M i j) (K.mul K.two (vecNormSq K v))))
           (K.cMul (v i) (K.cMul (K.cConj (v j)) (H.eval (stdBasis K g i) (stdBasis K g j)))).1 := by
    intro i j
    have hvi : K.le (K.cNormSq (v i)) (vecNormSq K v) :=
      finSumR_le_of_nonneg K (fun k => K.cNormSq (v k)) (fun k => c_normSq_nonneg K (v k)) i
    have hvj : K.le (K.cNormSq (v j)) (vecNormSq K v) :=
      finSumR_le_of_nonneg K (fun k => K.cNormSq (v k)) (fun k => c_normSq_nonneg K (v k)) j
    have hsum : K.le (K.add (K.cNormSq (v i)) (K.cNormSq (v j)))
                     (K.mul K.two (vecNormSq K v)) := by
      have h := r_add_le_add K hvi hvj
      have h2 : K.add (vecNormSq K v) (vecNormSq K v) = K.mul K.two (vecNormSq K v) := by
        show K.add _ _ = K.mul (K.add K.one K.one) _
        rw [r_right_distrib, K.one_mul]
      rw [h2] at h; exact h
    have hmul := r_mul_le_mul_of_nonneg_left K (hM i j) hsum
    exact K.le_trans _ _ _ (r_neg_le_neg K hmul) (herm_term_lower_bound K _ (v i) (v j))
  have htot := finSumR_le K _ _ (fun i => finSumR_le K _ _ (fun j => hterm i j))
  have hsimp :
      finSumR K (fun i => finSumR K (fun j => K.neg (K.mul (M i j) (K.mul K.two (vecNormSq K v))))) =
      K.neg (K.mul (K.mul C K.two) (vecNormSq K v)) := by
    have h1 : ∀ i, finSumR K (fun j => K.neg (K.mul (M i j) (K.mul K.two (vecNormSq K v)))) =
        K.neg (K.mul (finSumR K (fun j => M i j)) (K.mul K.two (vecNormSq K v))) := by
      intro i
      rw [finSumR_neg, finSumR_mul_right]
    simp only [h1]
    rw [finSumR_neg, finSumR_mul_right, K.mul_assoc]
  rw [hsimp] at htot
  exact htot

private theorem part3_polarization_decomp (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
    (D0 : AppellHumbertDatum K g Γ) (hpol : IsCoercivePolarization K g Γ D0.H)
    (D : AppellHumbertDatum K g Γ) :
    ∃ D1 D2 : AppellHumbertDatum K g Γ,
      IsPositiveDefinite K g D1.H.toHermitianForm ∧
      IsPositiveDefinite K g D2.H.toHermitianForm ∧
      ∀ l v, Γ.mem l →
        canonicalCocycle K D l v =
          mulCocycle K (canonicalCocycle K D1) (invCocycle K (canonicalCocycle K D2)) l v := by
  rcases hpol with ⟨c, hcpos, hcoerc⟩
  rcases herm_global_lower_bound K D.H.toHermitianForm with ⟨B, _, hB⟩
  rcases K.archimedean (K.mul B (K.inv c)) with ⟨n, hn⟩
  let k : Nat := n + 1
  let D2 := datumNatPow K D0 k
  let D1 := datumAdd K D D2
  have hk_gt : K.lt B (K.mul (K.natCast k) c) := by
    have h1 : K.lt (K.mul B (K.inv c)) (K.natCast k) := by
      change K.lt (K.mul B (K.inv c)) (K.add (K.natCast n) K.one)
      have hle : K.le (K.mul B (K.inv c)) (K.add (K.natCast n) K.one) :=
        K.le_trans _ _ _ hn (r_le_add_of_nonneg_right K (r_zero_le_one K))
      refine ⟨hle, ?_⟩
      intro heq
      have hle2 : K.le (K.add (K.natCast n) K.one) (K.natCast n) := by
        rw [← heq]; exact hn
      have h10 : K.le K.one K.zero :=
        r_le_of_add_le_add_left K (c := K.natCast n) (by rw [r_add_zero]; exact hle2)
      exact K.zero_ne_one (K.le_antisymm _ _ (r_zero_le_one K) h10)
    have hmul_le : K.le (K.mul (K.mul B (K.inv c)) c) (K.mul (K.natCast k) c) :=
      r_mul_le_mul_of_nonneg_right K hcpos.1 h1.1
    rw [K.mul_assoc, r_inv_mul_cancel K hcpos.2.symm, r_mul_one] at hmul_le
    refine ⟨hmul_le, ?_⟩
    intro heq
    have h2 : K.mul B (K.inv c) = K.natCast k := by
      rw [heq, K.mul_assoc, K.mul_inv_cancel c hcpos.2.symm, r_mul_one]
    exact h1.2 h2
  have hk_pos : K.lt K.zero (K.natCast k) := by
    have hnat_nonneg : ∀ m : Nat, K.le K.zero (K.natCast m) := by
      intro m; induction m with
      | zero => exact K.le_refl K.zero
      | succ m ih => exact (r_add_pos_of_nonneg_of_pos K ih (r_zero_lt_one K)).1
    exact r_add_pos_of_nonneg_of_pos K (hnat_nonneg n) (r_zero_lt_one K)
  have hD2_pos : IsPositiveDefinite K g D2.H.toHermitianForm := by
    intro v hv
    have hvpos := vecNormSq_pos K hv
    have heq : (D2.H.eval v v).1 = K.mul (K.natCast k) (D0.H.eval v v).1 := by
      change ((datumNatPow K D0 k).H.eval v v).1 = _
      rw [datumNatPow_H, c_real_mul_pair]
    rw [heq]
    have hkc := r_mul_pos K hk_pos (r_mul_pos K hcpos hvpos)
    have hle := r_mul_le_mul_of_nonneg_left K hk_pos.1 (hcoerc v)
    refine ⟨K.le_trans _ _ _ hkc.1 hle, ?_⟩
    intro h0
    rw [← h0] at hle
    exact hkc.2 (K.le_antisymm _ _ hkc.1 hle)
  have hD1_pos : IsPositiveDefinite K g D1.H.toHermitianForm := by
    intro v hv
    have hvpos := vecNormSq_pos K hv
    have heq : (D1.H.eval v v).1 = K.add (D.H.eval v v).1 (K.mul (K.natCast k) (D0.H.eval v v).1) := by
      change K.add (D.H.eval v v).1 ((datumNatPow K D0 k).H.eval v v).1 = _
      rw [datumNatPow_H, c_real_mul_pair]
    rw [heq]
    have hdiff_pos : K.lt K.zero (K.add (K.mul (K.natCast k) c) (K.neg B)) := by
      have h1 := r_add_le_add_right K (K.neg B) hk_gt.1
      rw [r_add_right_neg] at h1
      refine ⟨h1, ?_⟩
      intro h0
      have heqB : B = K.mul (K.natCast k) c := by
        apply r_add_left_cancel K (a := K.neg B)
        rw [K.add_left_neg, K.add_comm, ← h0]
      exact hk_gt.2 heqB
    have hprod_pos := r_mul_pos K hdiff_pos hvpos
    have hbound : K.le (K.mul (K.add (K.mul (K.natCast k) c) (K.neg B)) (vecNormSq K v))
                       (K.add (D.H.eval v v).1 (K.mul (K.natCast k) (D0.H.eval v v).1)) := by
      rw [r_right_distrib, r_neg_mul, K.add_comm, K.mul_assoc]
      exact r_add_le_add K (hB v) (r_mul_le_mul_of_nonneg_left K hk_pos.1 (hcoerc v))
    refine ⟨K.le_trans _ _ _ hprod_pos.1 hbound, ?_⟩
    intro h0
    rw [← h0] at hbound
    exact hprod_pos.2 (K.le_antisymm _ _ hprod_pos.1 hbound)
  refine ⟨D1, D2, hD1_pos, hD2_pos, fun l v hl => ?_⟩
  unfold mulCocycle invCocycle
  rw [canonicalCocycle_datumAdd]
  unfold mulCocycle
  have hne : canonicalCocycle K D2 l v ≠ K.cZero :=
    (canonicalCocycle_is_factor K D2).1 l v hl
  rw [c_mul_assoc, c_mul_inv_cancel K hne, c_mul_one]

/-! ### Section 7: Part (4) — Cohomology Invariance and Meromorphic Quotients -/

private theorem part4_theta_cohomology (K : ComplexExpSystem) (g : Nat) (Γ : Lattice K g)
    (a1 a2 : (Fin g → K.R × K.R) → (Fin g → K.R × K.R) → K.R × K.R) :
    (IsCohomologous K g Γ a1 a2 →
      ∃ Φ : ((Fin g → K.R × K.R) → K.R × K.R) → ((Fin g → K.R × K.R) → K.R × K.R),
        (∀ θ, IsThetaFunction K g Γ a1 θ → IsThetaFunction K g Γ a2 (Φ θ)) ∧
        (∀ θ v, θ v = K.cZero ↔ Φ θ v = K.cZero)) ∧
    (∀ θ1 θ2, IsThetaFunction K g Γ a1 θ1 → IsThetaFunction K g Γ a2 θ2 →
      (∀ l v, Γ.mem l → a2 l v ≠ K.cZero → θ2 v ≠ K.cZero →
        K.cMul (θ1 (vecAdd K v l)) (K.cInv (θ2 (vecAdd K v l))) =
          K.cMul (mulCocycle K a1 (invCocycle K a2) l v)
                 (K.cMul (θ1 v) (K.cInv (θ2 v)))) ∧
      (a1 = a2 → ∀ l v, Γ.mem l → a1 l v ≠ K.cZero → θ2 v ≠ K.cZero →
        K.cMul (θ1 (vecAdd K v l)) (K.cInv (θ2 (vecAdd K v l))) =
          K.cMul (θ1 v) (K.cInv (θ2 v)))) := by
  constructor
  · intro ⟨h, hne, hcoh⟩
    refine ⟨fun θ v => K.cMul (h v) (θ v), ?_, ?_⟩
    · intro θ hθ l v hl
      dsimp only
      rw [hθ l v hl, hcoh l v hl]
      calc K.cMul (h (vecAdd K v l)) (K.cMul (a1 l v) (θ v))
          = K.cMul (K.cMul (a1 l v) (h (vecAdd K v l))) (θ v) := by
              rw [← c_mul_assoc, c_mul_comm K (h (vecAdd K v l)) (a1 l v)]
        _ = K.cMul (K.cMul (a1 l v) (h (vecAdd K v l))) (K.cMul K.cOne (θ v)) := by
              rw [c_one_mul]
        _ = K.cMul (K.cMul (a1 l v) (h (vecAdd K v l)))
                   (K.cMul (K.cMul (K.cInv (h v)) (h v)) (θ v)) := by
              rw [c_inv_mul_cancel K (hne v)]
        _ = K.cMul (K.cMul (a1 l v) (K.cMul (h (vecAdd K v l)) (K.cInv (h v))))
                   (K.cMul (h v) (θ v)) := by
              rw [c_mul_assoc K (K.cInv (h v)) (h v) (θ v),
                  ← c_mul_assoc K (K.cMul (a1 l v) (h (vecAdd K v l))) (K.cInv (h v)),
                  c_mul_assoc K (a1 l v) (h (vecAdd K v l)) (K.cInv (h v))]
    · intro θ v
      constructor
      · intro h0; dsimp only; rw [h0, c_mul_zero]
      · intro h0
        dsimp only at h0
        calc θ v = K.cMul K.cOne (θ v) := (c_one_mul K _).symm
          _ = K.cMul (K.cMul (K.cInv (h v)) (h v)) (θ v) := by rw [c_inv_mul_cancel K (hne v)]
          _ = K.cMul (K.cInv (h v)) (K.cMul (h v) (θ v)) := c_mul_assoc K _ _ _
          _ = K.cMul (K.cInv (h v)) K.cZero := by rw [h0]
          _ = K.cZero := c_mul_zero K _
  · intro θ1 θ2 hθ1 hθ2
    have hq : ∀ l v, Γ.mem l → a2 l v ≠ K.cZero → θ2 v ≠ K.cZero →
        K.cMul (θ1 (vecAdd K v l)) (K.cInv (θ2 (vecAdd K v l))) =
          K.cMul (mulCocycle K a1 (invCocycle K a2) l v)
                 (K.cMul (θ1 v) (K.cInv (θ2 v))) := by
      intro l v hl ha2 hθ2v
      rw [hθ1 l v hl, hθ2 l v hl, c_inv_mul K ha2 hθ2v]
      unfold mulCocycle invCocycle
      exact c_mul4 K (a1 l v) (θ1 v) (K.cInv (a2 l v)) (K.cInv (θ2 v))
    refine ⟨hq, ?_⟩
    intro heq l v hl ha1 hθ2v
    subst heq
    rw [hq l v hl ha1 hθ2v]
    unfold mulCocycle invCocycle
    rw [c_mul_inv_cancel K ha1, c_one_mul]

/-! ### Section 8: Part (5) — Explicit Elliptic Curve Divisor-Cocycle Dictionary -/

private theorem ell_twoPiI_int (K : ComplexExpSystem) (k : Int) :
    K.exp (K.cMul (K.cMul (K.cReal (K.mul K.two K.pi)) K.cI) (K.cReal (K.intCast k))) = K.cOne := by
  have h1 : K.cMul (K.cMul (K.cReal (K.mul K.two K.pi)) K.cI) (K.cReal (K.intCast k)) =
      (K.zero, K.mul (K.mul K.two K.pi) (K.intCast k)) := by
    change K.cMul (K.cMul (K.cReal (K.mul K.two K.pi)) (K.zero, K.one)) (K.cReal (K.intCast k)) = _
    rw [c_real_mul_pair, r_mul_zero, r_mul_one, c_mul_comm, c_real_mul_pair,
        r_mul_zero, K.mul_comm]
  rw [h1, c_exp_two_pi_i_int]

private theorem ellipticCocycle_mul (K : ComplexExpSystem) (τ : K.R × K.R)
    (d1 d2 : Int) (c1 c2 : K.R × K.R) (mn : Int × Int) (z : K.R × K.R) :
    K.cMul (ellipticCocycle K τ d1 c1 mn z) (ellipticCocycle K τ d2 c2 mn z) =
      ellipticCocycle K τ (d1 + d2) (K.cAdd c1 c2) mn z := by
  unfold ellipticCocycle
  dsimp only
  rw [← c_exp_add]
  apply congrArg K.exp
  have hd : K.cReal (K.intCast (d1 + d2)) =
      K.cAdd (K.cReal (K.intCast d1)) (K.cReal (K.intCast d2)) := by
    rw [r_intCast_add, c_real_add]
  have hdn : K.cReal (K.intCast ((d1 + d2) * mn.2 * mn.2)) =
      K.cAdd (K.cReal (K.intCast (d1 * mn.2 * mn.2)))
             (K.cReal (K.intCast (d2 * mn.2 * mn.2))) := by
    have h : (d1 + d2) * mn.2 * mn.2 = d1 * mn.2 * mn.2 + d2 * mn.2 * mn.2 := by
      rw [Int.add_mul, Int.add_mul]
    rw [h, r_intCast_add, c_real_add]
  rw [hd, hdn]
  unfold ComplexExpSystem.cSub
  rw [c_add4]
  congr 1
  · rw [c_right_distrib, c_neg_add, c_add4,
        c_left_distrib K (K.cReal (K.intCast mn.2)) (K.cAdd (K.cMul (K.cReal (K.intCast d1)) z) (K.cNeg c1)),
        c_left_distrib K (K.cMul (K.cReal (K.mul K.two K.pi)) K.cI), c_neg_add]
  · rw [c_right_distrib K _ _ τ, c_left_distrib K (K.cMul (K.cReal K.pi) K.cI), c_neg_add]

private theorem ellipticCocycle_intPow (K : ComplexExpSystem) (τ : K.R × K.R)
    (d : Int) (c : K.R × K.R) (k : Int) (mn : Int × Int) (z : K.R × K.R) :
    K.cIntPow (ellipticCocycle K τ d c mn z) k =
      ellipticCocycle K τ (k * d) (K.cMul (K.cReal (K.intCast k)) c) mn z := by
  unfold ellipticCocycle
  dsimp only
  rw [c_exp_intPow]
  apply congrArg K.exp
  have hkd : K.cReal (K.intCast (k * d)) =
      K.cMul (K.cReal (K.intCast k)) (K.cReal (K.intCast d)) := by
    rw [r_intCast_mul, c_real_mul]
  have hkdn : K.cReal (K.intCast (k * d * mn.2 * mn.2)) =
      K.cMul (K.cReal (K.intCast k)) (K.cReal (K.intCast (d * mn.2 * mn.2))) := by
    have h : k * d * mn.2 * mn.2 = k * (d * mn.2 * mn.2) := by
      rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc d]
    rw [h, r_intCast_mul, c_real_mul]
  rw [hkd, hkdn]
  unfold ComplexExpSystem.cSub
  let twoPiI := K.cMul (K.cReal (K.mul K.two K.pi)) K.cI
  let piI := K.cMul (K.cReal K.pi) K.cI
  let kR := K.cReal (K.intCast k)
  let nR := K.cReal (K.intCast mn.2)
  let dR := K.cReal (K.intCast d)
  change K.cMul kR
           (K.cAdd (K.cNeg (K.cMul twoPiI (K.cMul nR (K.cAdd (K.cMul dR z) (K.cNeg c)))))
                   (K.cNeg (K.cMul piI (K.cMul (K.cReal (K.intCast (d * mn.2 * mn.2))) τ)))) =
         K.cAdd (K.cNeg (K.cMul twoPiI (K.cMul nR (K.cAdd (K.cMul (K.cMul kR dR) z) (K.cNeg (K.cMul kR c))))))
                (K.cNeg (K.cMul piI (K.cMul (K.cMul kR (K.cReal (K.intCast (d * mn.2 * mn.2)))) τ)))
  rw [c_left_distrib K kR, c_mul_neg, c_mul_neg]
  congr 1
  · congr 1
    rw [← c_mul_assoc K kR twoPiI, c_mul_comm K kR twoPiI, c_mul_assoc K twoPiI kR,
        ← c_mul_assoc K kR nR, c_mul_comm K kR nR, c_mul_assoc K nR kR,
        c_left_distrib K kR, c_mul_neg, ← c_mul_assoc K kR dR z]
  · congr 1
    rw [← c_mul_assoc K kR piI, c_mul_comm K kR piI, c_mul_assoc K piI kR, ← c_mul_assoc K kR _ τ]

private theorem ellipticCocycle_cocycle (K : ComplexExpSystem) (τ : K.R × K.R)
    (d : Int) (c : K.R × K.R) (mn1 mn2 : Int × Int) (z : K.R × K.R) :
    ellipticCocycle K τ d c (mn1.1 + mn2.1, mn1.2 + mn2.2) z =
      K.cMul (ellipticCocycle K τ d c mn1 (ellShift K τ mn2 z))
             (ellipticCocycle K τ d c mn2 z) := by
  unfold ellipticCocycle ellShift
  dsimp only
  rw [← c_exp_add]
  let twoPiI := K.cMul (K.cReal (K.mul K.two K.pi)) K.cI
  let piI := K.cMul (K.cReal K.pi) K.cI
  let n1R := K.cReal (K.intCast mn1.2)
  let n2R := K.cReal (K.intCast mn2.2)
  let m2R := K.cReal (K.intCast mn2.1)
  let dR := K.cReal (K.intCast d)
  have h1 : K.exp (K.cNeg (K.cMul twoPiI (K.cReal (K.intCast (d * mn1.2 * mn2.1))))) = K.cOne := by
    rw [c_exp_neg, ell_twoPiI_int, c_inv_one]
  rw [← c_mul_one K (K.exp _), ← h1, ← c_exp_add]
  apply congrArg K.exp
  have hn : K.cReal (K.intCast (mn1.2 + mn2.2)) = K.cAdd n1R n2R := by
    rw [r_intCast_add, c_real_add]
  have hsq : K.cReal (K.intCast (d * (mn1.2 + mn2.2) * (mn1.2 + mn2.2))) =
      K.cAdd (K.cAdd (K.cReal (K.intCast (d * mn1.2 * mn1.2)))
                     (K.cReal (K.intCast (d * mn2.2 * mn2.2))))
             (K.cMul (K.cReal K.two) (K.cMul dR (K.cMul n1R n2R))) := by
    have hi : d * (mn1.2 + mn2.2) * (mn1.2 + mn2.2) =
        (d * mn1.2 * mn1.2 + d * mn2.2 * mn2.2) + 2 * (d * (mn1.2 * mn2.2)) := by
      have e1 : d * (mn1.2 + mn2.2) = d * mn1.2 + d * mn2.2 := Int.mul_add _ _ _
      rw [e1, Int.add_mul, Int.mul_add, Int.mul_add]
      have e2 : d * mn2.2 * mn1.2 = d * mn1.2 * mn2.2 := by
        rw [Int.mul_assoc, Int.mul_comm mn2.2 mn1.2, ← Int.mul_assoc]
      have e3 : d * (mn1.2 * mn2.2) = d * mn1.2 * mn2.2 := (Int.mul_assoc _ _ _).symm
      rw [e2, e3]; omega
    have h2t : K.cReal (K.intCast (2 * (d * (mn1.2 * mn2.2)))) =
        K.cMul (K.cReal K.two) (K.cMul dR (K.cMul n1R n2R)) := by
      rw [r_intCast_mul, c_real_mul, r_intCast_mul, c_real_mul, r_intCast_mul, c_real_mul]
      have h2 : K.intCast 2 = K.two := by
        change K.add (K.add K.zero K.one) K.one = K.add K.one K.one
        rw [K.zero_add]
      rw [h2]
    rw [hi, r_intCast_add, c_real_add, r_intCast_add, c_real_add, h2t]
  have hdm : K.cReal (K.intCast (d * mn1.2 * mn2.1)) = K.cMul n1R (K.cMul dR m2R) := by
    rw [r_intCast_mul, c_real_mul, r_intCast_mul, c_real_mul, c_mul_comm K dR n1R, c_mul_assoc]
  have h2pi : K.cMul piI (K.cMul (K.cReal K.two) (K.cMul dR (K.cMul n1R n2R))) =
      K.cMul twoPiI (K.cMul n1R (K.cMul dR n2R)) := by
    change K.cMul (K.cMul (K.cReal K.pi) K.cI) _ =
      K.cMul (K.cMul (K.cReal (K.mul K.two K.pi)) K.cI) _
    rw [c_real_mul, ← c_mul_assoc K (K.cMul (K.cReal K.pi) K.cI) (K.cReal K.two),
        c_mul_comm K (K.cMul (K.cReal K.pi) K.cI) (K.cReal K.two),
        ← c_mul_assoc K (K.cReal K.two) (K.cReal K.pi) K.cI]
    congr 1
    rw [← c_mul_assoc K dR n1R n2R, c_mul_comm K dR n1R, c_mul_assoc]
  rw [hn, hsq, hdm]
  unfold ComplexExpSystem.cSub
  change K.cAdd (K.cAdd (K.cNeg (K.cMul twoPiI (K.cMul (K.cAdd n1R n2R) (K.cAdd (K.cMul dR z) (K.cNeg c)))))
                        (K.cNeg (K.cMul piI (K.cMul (K.cAdd (K.cAdd (K.cReal (K.intCast (d * mn1.2 * mn1.2)))
                                                                    (K.cReal (K.intCast (d * mn2.2 * mn2.2))))
                                                            (K.cMul (K.cReal K.two) (K.cMul dR (K.cMul n1R n2R)))) τ))))
                (K.cNeg (K.cMul twoPiI (K.cMul n1R (K.cMul dR m2R)))) =
         K.cAdd (K.cAdd (K.cNeg (K.cMul twoPiI (K.cMul n1R (K.cAdd (K.cMul dR (K.cAdd z (K.cAdd m2R (K.cMul n2R τ)))) (K.cNeg c)))))
                        (K.cNeg (K.cMul piI (K.cMul (K.cReal (K.intCast (d * mn1.2 * mn1.2))) τ))))
                (K.cAdd (K.cNeg (K.cMul twoPiI (K.cMul n2R (K.cAdd (K.cMul dR z) (K.cNeg c)))))
                        (K.cNeg (K.cMul piI (K.cMul (K.cReal (K.intCast (d * mn2.2 * mn2.2))) τ))))
  rw [c_right_distrib K n1R n2R, c_left_distrib K twoPiI, c_neg_add]
  rw [c_right_distrib K _ _ τ, c_right_distrib K _ _ τ, c_left_distrib K piI, c_left_distrib K piI,
      c_neg_add, c_neg_add]
  have hcross : K.cMul piI (K.cMul (K.cMul (K.cReal K.two) (K.cMul dR (K.cMul n1R n2R))) τ) =
      K.cMul twoPiI (K.cMul n1R (K.cMul dR (K.cMul n2R τ))) := by
    rw [← c_mul_assoc K piI, h2pi, c_mul_assoc K twoPiI, c_mul_assoc K n1R, c_mul_assoc K dR]
  rw [hcross, c_left_distrib K dR z, c_left_distrib K dR m2R]
  let T1 := K.cNeg (K.cMul twoPiI (K.cMul n1R (K.cAdd (K.cMul dR z) (K.cNeg c))))
  let T2 := K.cNeg (K.cMul twoPiI (K.cMul n2R (K.cAdd (K.cMul dR z) (K.cNeg c))))
  let S1 := K.cNeg (K.cMul piI (K.cMul (K.cReal (K.intCast (d * mn1.2 * mn1.2))) τ))
  let S2 := K.cNeg (K.cMul piI (K.cMul (K.cReal (K.intCast (d * mn2.2 * mn2.2))) τ))
  let X := K.cNeg (K.cMul twoPiI (K.cMul n1R (K.cMul dR (K.cMul n2R τ))))
  let Y := K.cNeg (K.cMul twoPiI (K.cMul n1R (K.cMul dR m2R)))
  have hmid :
      K.cNeg (K.cMul twoPiI (K.cMul n1R (K.cAdd (K.cAdd (K.cMul dR z)
        (K.cAdd (K.cMul dR m2R) (K.cMul dR (K.cMul n2R τ)))) (K.cNeg c)))) =
      K.cAdd T1 (K.cAdd Y X) := by
    have hrearr :
        K.cAdd (K.cAdd (K.cMul dR z) (K.cAdd (K.cMul dR m2R) (K.cMul dR (K.cMul n2R τ)))) (K.cNeg c) =
        K.cAdd (K.cAdd (K.cMul dR z) (K.cNeg c))
               (K.cAdd (K.cMul dR m2R) (K.cMul dR (K.cMul n2R τ))) := by
      rw [c_add_assoc K (K.cMul dR z), c_add_comm K (K.cAdd (K.cMul dR m2R) _) (K.cNeg c),
          ← c_add_assoc K (K.cMul dR z)]
    rw [hrearr, c_left_distrib K n1R (K.cAdd (K.cMul dR z) (K.cNeg c)),
        c_left_distrib K n1R (K.cMul dR m2R),
        c_left_distrib K twoPiI, c_left_distrib K twoPiI, c_neg_add, c_neg_add]
  rw [hmid]
  change K.cAdd (K.cAdd (K.cAdd T1 T2) (K.cAdd (K.cAdd S1 S2) X)) Y =
         K.cAdd (K.cAdd (K.cAdd T1 (K.cAdd Y X)) S1) (K.cAdd T2 S2)
  calc K.cAdd (K.cAdd (K.cAdd T1 T2) (K.cAdd (K.cAdd S1 S2) X)) Y
      = K.cAdd (K.cAdd (K.cAdd T1 T2) (K.cAdd S1 S2)) (K.cAdd X Y) := by
          rw [← c_add_assoc K (K.cAdd T1 T2), c_add_assoc]
    _ = K.cAdd (K.cAdd (K.cAdd T1 S1) (K.cAdd T2 S2)) (K.cAdd Y X) := by
          rw [c_add_comm K X Y, c_add4 K T1 T2 S1 S2]
    _ = K.cAdd (K.cAdd (K.cAdd T1 (K.cAdd Y X)) S1) (K.cAdd T2 S2) := by
          rw [c_add_assoc K (K.cAdd T1 S1), c_add_comm K (K.cAdd T2 S2) (K.cAdd Y X),
              ← c_add_assoc K (K.cAdd T1 S1) (K.cAdd Y X),
              c_add_assoc K T1 S1 (K.cAdd Y X), c_add_comm K S1 (K.cAdd Y X),
              ← c_add_assoc K T1 (K.cAdd Y X) S1]

private theorem ellipticCocycle_shift_c (K : ComplexExpSystem) (τ : K.R × K.R)
    (d : Int) (c : K.R × K.R) (k l : Int) (mn : Int × Int) (z : K.R × K.R) :
    let c' := K.cAdd c (K.cAdd (K.cReal (K.intCast k)) (K.cMul (K.cReal (K.intCast l)) τ))
    let h := fun z =>
      K.exp (K.cMul (K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI) z)
    ellipticCocycle K τ d c' mn z =
      K.cMul (ellipticCocycle K τ d c mn z)
             (K.cMul (h (ellShift K τ mn z)) (K.cInv (h z))) := by
  intro c' h
  have hcob : K.cMul (h (ellShift K τ mn z)) (K.cInv (h z)) =
      K.exp (K.cMul (K.cMul (K.cReal (K.mul K.two K.pi)) K.cI)
                    (K.cMul (K.cReal (K.intCast mn.2)) (K.cMul (K.cReal (K.intCast l)) τ))) := by
    show K.cMul (K.exp _) (K.cInv (K.exp _)) = _
    rw [← c_exp_neg, ← c_exp_add]
    unfold ellShift
    let α := K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI
    have hsub : K.cAdd (K.cMul α (K.cAdd z (K.cAdd (K.cReal (K.intCast mn.1))
                  (K.cMul (K.cReal (K.intCast mn.2)) τ))))
                       (K.cNeg (K.cMul α z)) =
        K.cAdd (K.cMul (K.cMul (K.cReal (K.mul K.two K.pi)) K.cI)
                       (K.cReal (K.intCast (l * mn.1))))
               (K.cMul (K.cMul (K.cReal (K.mul K.two K.pi)) K.cI)
                       (K.cMul (K.cReal (K.intCast mn.2)) (K.cMul (K.cReal (K.intCast l)) τ))) := by
      rw [c_left_distrib K α z, c_add_comm K (K.cMul α z), c_add_assoc, c_add_right_neg, c_add_zero,
          c_left_distrib K α]
      have hα : α = K.cMul (K.cMul (K.cReal (K.mul K.two K.pi)) K.cI) (K.cReal (K.intCast l)) := by
        show K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI = _
        rw [← K.mul_assoc, c_real_mul, c_mul_assoc, c_mul_comm K (K.cReal (K.intCast l)) K.cI,
            ← c_mul_assoc]
      rw [hα]
      congr 1
      · rw [c_mul_assoc, ← c_real_mul, ← r_intCast_mul]
      · rw [c_mul_assoc]
        congr 1
        rw [← c_mul_assoc K (K.cReal (K.intCast l)), c_mul_comm K (K.cReal (K.intCast l)),
            c_mul_assoc]
    rw [hsub, c_exp_add, ell_twoPiI_int, c_one_mul]
  rw [hcob]
  unfold ellipticCocycle
  dsimp only
  rw [← c_exp_add]
  let twoPiI := K.cMul (K.cReal (K.mul K.two K.pi)) K.cI
  have hk1 : K.exp (K.cMul twoPiI (K.cReal (K.intCast (mn.2 * k)))) = K.cOne :=
    ell_twoPiI_int K (mn.2 * k)
  symm
  rw [← c_mul_one K (K.exp _), ← hk1, ← c_exp_add]
  symm
  apply congrArg K.exp
  unfold ComplexExpSystem.cSub
  let nR := K.cReal (K.intCast mn.2)
  let dR := K.cReal (K.intCast d)
  let piI := K.cMul (K.cReal K.pi) K.cI
  have hnk : K.cReal (K.intCast (mn.2 * k)) = K.cMul nR (K.cReal (K.intCast k)) := by
    rw [r_intCast_mul, c_real_mul]
  rw [hnk]
  change K.cAdd (K.cNeg (K.cMul twoPiI (K.cMul nR (K.cAdd (K.cMul dR z)
                  (K.cNeg (K.cAdd c (K.cAdd (K.cReal (K.intCast k))
                                            (K.cMul (K.cReal (K.intCast l)) τ))))))))
                (K.cNeg (K.cMul piI (K.cMul (K.cReal (K.intCast (d * mn.2 * mn.2))) τ))) =
         K.cAdd (K.cAdd (K.cAdd (K.cNeg (K.cMul twoPiI (K.cMul nR (K.cAdd (K.cMul dR z) (K.cNeg c)))))
                                (K.cNeg (K.cMul piI (K.cMul (K.cReal (K.intCast (d * mn.2 * mn.2))) τ))))
                        (K.cMul twoPiI (K.cMul nR (K.cMul (K.cReal (K.intCast l)) τ))))
                (K.cMul twoPiI (K.cMul nR (K.cReal (K.intCast k))))
  rw [c_neg_add K c, ← c_add_assoc K (K.cMul dR z),
      c_left_distrib K nR (K.cAdd (K.cMul dR z) (K.cNeg c)),
      c_left_distrib K twoPiI (K.cMul nR (K.cAdd (K.cMul dR z) (K.cNeg c))),
      c_neg_add, c_mul_neg K nR, c_mul_neg K twoPiI, c_neg_neg,
      c_left_distrib K nR (K.cReal (K.intCast k)),
      c_left_distrib K twoPiI (K.cMul nR (K.cReal (K.intCast k)))]
  let A := K.cNeg (K.cMul twoPiI (K.cMul nR (K.cAdd (K.cMul dR z) (K.cNeg c))))
  let B := K.cNeg (K.cMul piI (K.cMul (K.cReal (K.intCast (d * mn.2 * mn.2))) τ))
  let U := K.cMul twoPiI (K.cMul nR (K.cReal (K.intCast k)))
  let V := K.cMul twoPiI (K.cMul nR (K.cMul (K.cReal (K.intCast l)) τ))
  change K.cAdd (K.cAdd A (K.cAdd U V)) B = K.cAdd (K.cAdd (K.cAdd A B) V) U
  calc K.cAdd (K.cAdd A (K.cAdd U V)) B
      = K.cAdd (K.cAdd A B) (K.cAdd V U) := by
          rw [c_add_assoc K A, c_add_comm K (K.cAdd U V) B, ← c_add_assoc K A B, c_add_comm K U V]
    _ = K.cAdd (K.cAdd (K.cAdd A B) V) U := (c_add_assoc K _ _ _).symm

private theorem ellipticCocycle_shift_z (K : ComplexExpSystem) (τ : K.R × K.R)
    (mn : Int × Int) (z p : K.R × K.R) :
    ellipticCocycle K τ 1 K.cZero mn (K.cSub z p) = ellipticCocycle K τ 1 p mn z := by
  unfold ellipticCocycle
  dsimp only
  apply congrArg K.exp
  have h1 : K.cReal (K.intCast 1) = K.cOne := by
    change K.cReal (K.add K.zero K.one) = K.cOne
    rw [K.zero_add]; rfl
  rw [h1, c_one_mul, c_one_mul]
  unfold ComplexExpSystem.cSub
  rw [c_neg_zero, c_add_zero]

private theorem ellShift_sub (K : ComplexExpSystem) (τ : K.R × K.R)
    (mn : Int × Int) (z p : K.R × K.R) :
    K.cSub (ellShift K τ mn z) p = ellShift K τ mn (K.cSub z p) := by
  unfold ellShift ComplexExpSystem.cSub
  rw [c_add_assoc, c_add_comm K (K.cAdd (K.cReal (K.intCast mn.1)) (K.cMul (K.cReal (K.intCast mn.2)) τ)) (K.cNeg p),
      ← c_add_assoc]

private theorem ellipticCocycle_zero_zero (K : ComplexExpSystem) (τ : K.R × K.R)
    (mn : Int × Int) (z : K.R × K.R) :
    ellipticCocycle K τ 0 K.cZero mn z = K.cOne := by
  unfold ellipticCocycle
  dsimp only
  have h0 : K.cReal (K.intCast 0) = K.cZero := rfl
  have h00 : (0 : Int) * mn.2 * mn.2 = 0 := by omega
  rw [h00, h0, c_zero_mul, c_zero_mul]
  unfold ComplexExpSystem.cSub
  rw [c_neg_zero, c_zero_add, c_mul_zero, c_mul_zero, c_neg_zero,
      c_mul_zero, c_neg_zero, c_zero_add, c_exp_zero]

private theorem ellipticCocycle_ne_zero (K : ComplexExpSystem) (τ : K.R × K.R)
    (d : Int) (c : K.R × K.R) (mn : Int × Int) (z : K.R × K.R) :
    ellipticCocycle K τ d c mn z ≠ K.cZero :=
  c_exp_ne_zero K _

private theorem thetaProduct_transform (K : ComplexExpSystem) (τ : K.R × K.R)
    (ϑ : (K.R × K.R) → K.R × K.R)
    (hϑ : ∀ mn z, ϑ (ellShift K τ mn z) = K.cMul (ellipticCocycle K τ 1 K.cZero mn z) (ϑ z)) :
    ∀ (D : EllipticDivisor K) (mn : Int × Int) (z : K.R × K.R),
      (∀ kp ∈ D, ϑ (K.cSub z kp.2) ≠ K.cZero) →
      thetaProduct K ϑ D (ellShift K τ mn z) =
        K.cMul (ellipticCocycle K τ (divDeg D) (divAJ K D) mn z)
               (thetaProduct K ϑ D z) := by
  intro D
  induction D with
  | nil =>
      intro mn z _
      change K.cOne = K.cMul (ellipticCocycle K τ 0 K.cZero mn z) K.cOne
      rw [ellipticCocycle_zero_zero, c_one_mul]
  | cons kp rest ih =>
      rcases kp with ⟨k, p⟩
      intro mn z hnz
      have hp : ϑ (K.cSub z p) ≠ K.cZero := hnz (k, p) (List.Mem.head _)
      have hrest : ∀ x ∈ rest, ϑ (K.cSub z x.2) ≠ K.cZero :=
        fun x hx => hnz x (List.Mem.tail _ hx)
      change K.cMul (K.cIntPow (ϑ (K.cSub (ellShift K τ mn z) p)) k)
                    (thetaProduct K ϑ rest (ellShift K τ mn z)) =
             K.cMul (ellipticCocycle K τ (k + divDeg rest)
                      (K.cAdd (K.cMul (K.cReal (K.intCast k)) p) (divAJ K rest)) mn z)
                    (K.cMul (K.cIntPow (ϑ (K.cSub z p)) k) (thetaProduct K ϑ rest z))
      rw [ellShift_sub, hϑ mn (K.cSub z p), ellipticCocycle_shift_z,
          c_intPow_mul K (ellipticCocycle_ne_zero K τ 1 p mn z) hp,
          ellipticCocycle_intPow, ih mn z hrest, ← ellipticCocycle_mul]
      have hk1 : k * 1 = k := Int.mul_one k
      rw [hk1, c_mul4]

private theorem part5_elliptic_dictionary (K : ComplexExpSystem) (τ : K.R × K.R) :
    (∀ (d : Int) (c : K.R × K.R) (mn1 mn2 : Int × Int) (z : K.R × K.R),
      ellipticCocycle K τ d c (mn1.1 + mn2.1, mn1.2 + mn2.2) z =
        K.cMul (ellipticCocycle K τ d c mn1 (ellShift K τ mn2 z))
               (ellipticCocycle K τ d c mn2 z)) ∧
    (∀ (d : Int) (c : K.R × K.R) (k l : Int),
      let c' := K.cAdd c (K.cAdd (K.cReal (K.intCast k)) (K.cMul (K.cReal (K.intCast l)) τ))
      let h := fun z =>
        K.exp (K.cMul (K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI) z)
      ∀ mn z, ellipticCocycle K τ d c' mn z =
        K.cMul (ellipticCocycle K τ d c mn z)
               (K.cMul (h (ellShift K τ mn z)) (K.cInv (h z)))) ∧
    (∀ (ϑ : (K.R × K.R) → K.R × K.R),
      (∀ mn z, ϑ (ellShift K τ mn z) = K.cMul (ellipticCocycle K τ 1 K.cZero mn z) (ϑ z)) →
      (∀ (D : EllipticDivisor K) (mn : Int × Int) (z : K.R × K.R),
        (∀ kp ∈ D, ϑ (K.cSub z kp.2) ≠ K.cZero) →
        thetaProduct K ϑ D (ellShift K τ mn z) =
          K.cMul (ellipticCocycle K τ (divDeg D) (divAJ K D) mn z)
                 (thetaProduct K ϑ D z)) ∧
      (∀ (d : Int) (c : K.R × K.R),
        ∃ D : EllipticDivisor K,
          divDeg D = d ∧
          divAJ K D = c ∧
          ∀ mn z, ϑ z ≠ K.cZero → ϑ (K.cSub z c) ≠ K.cZero →
            thetaProduct K ϑ D (ellShift K τ mn z) =
              K.cMul (ellipticCocycle K τ d c mn z) (thetaProduct K ϑ D z)) ∧
      (∀ (D : EllipticDivisor K) (k l : Int),
        divDeg D = 0 →
        divAJ K D = K.cAdd (K.cReal (K.intCast k)) (K.cMul (K.cReal (K.intCast l)) τ) →
        let f := fun z =>
          K.cMul
            (K.exp (K.cNeg (K.cMul (K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI) z)))
            (thetaProduct K ϑ D z)
        ∀ mn z, (∀ kp ∈ D, ϑ (K.cSub z kp.2) ≠ K.cZero) →
          f (ellShift K τ mn z) = f z)) := by
  refine ⟨ellipticCocycle_cocycle K τ, ellipticCocycle_shift_c K τ, fun ϑ hϑ => ?_⟩
  refine ⟨thetaProduct_transform K τ ϑ hϑ, ?_, ?_⟩
  · intro d c
    let D : EllipticDivisor K := [(d - 1, K.cZero), (1, c)]
    have hdeg : divDeg D = d := by
      change (d - 1) + (1 + 0) = d
      omega
    have haj : divAJ K D = c := by
      change K.cAdd (K.cMul (K.cReal (K.intCast (d - 1))) K.cZero)
                    (K.cAdd (K.cMul (K.cReal (K.intCast 1)) c) K.cZero) = c
      have h1 : K.cReal (K.intCast 1) = K.cOne := by
        change K.cReal (K.add K.zero K.one) = K.cOne
        rw [K.zero_add]; rfl
      rw [c_mul_zero, c_zero_add, h1, c_one_mul, c_add_zero]
    refine ⟨D, hdeg, haj, fun mn z hz hzc => ?_⟩
    have hnz : ∀ kp ∈ D, ϑ (K.cSub z kp.2) ≠ K.cZero := by
      intro kp hkp
      dsimp only [D] at hkp
      cases hkp with
      | head =>
          unfold ComplexExpSystem.cSub
          rw [c_neg_zero, c_add_zero]
          exact hz
      | tail _ hkp2 =>
          cases hkp2 with
          | head => exact hzc
          | tail _ hkp3 => cases hkp3
    have htr := thetaProduct_transform K τ ϑ hϑ D mn z hnz
    rw [hdeg, haj] at htr
    exact htr
  · intro D k l hdeg haj f mn z hnz
    show K.cMul _ (thetaProduct K ϑ D (ellShift K τ mn z)) = K.cMul _ (thetaProduct K ϑ D z)
    rw [thetaProduct_transform K τ ϑ hϑ D mn z hnz, hdeg, haj]
    let h := fun w =>
      K.exp (K.cMul (K.cMul (K.cReal (K.mul K.two (K.mul K.pi (K.intCast l)))) K.cI) w)
    have hshift := ellipticCocycle_shift_c K τ 0 K.cZero k l mn z
    dsimp only at hshift
    rw [c_zero_add, ellipticCocycle_zero_zero, c_one_mul] at hshift
    rw [hshift, c_exp_neg, c_exp_neg]
    change K.cMul (K.cInv (h (ellShift K τ mn z)))
                  (K.cMul (K.cMul (h (ellShift K τ mn z)) (K.cInv (h z))) (thetaProduct K ϑ D z)) =
           K.cMul (K.cInv (h z)) (thetaProduct K ϑ D z)
    rw [← c_mul_assoc, ← c_mul_assoc, c_inv_mul_cancel K (c_exp_ne_zero K _), c_one_mul]

end OMA.P_mo_397595

theorem OMA.solution : type_of% @OMA.S_mo_397595.main :=
  ⟨OMA.P_mo_397595.part1_herm_riemann,
   OMA.P_mo_397595.part2_appell_humbert,
   OMA.P_mo_397595.part3_polarization_decomp,
   OMA.P_mo_397595.part4_theta_cohomology,
   OMA.P_mo_397595.part5_elliptic_dictionary⟩
