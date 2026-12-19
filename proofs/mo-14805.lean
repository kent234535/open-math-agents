import OMAStatements.S_mo_14805

open OMA.S_mo_14805

namespace OMA.P_mo_14805

/-! ### Section 1: Basic `CharZeroField`, `KVec`, `kIntCast`, `kSum`, and `vecSum` Lemmas -/

private theorem k_add_zero (K : CharZeroField) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem k_neg_add (K : CharZeroField) (a : K.carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem k_add_four (K : CharZeroField) (a b c d : K.carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]

private theorem k_add_right_cancel (K : CharZeroField) {a b c : K.carrier}
    (h : K.add a c = K.add b c) : a = b := by
  have h1 := congrArg (fun z => K.add z (K.neg c)) h
  rw [K.add_assoc, K.add_neg, k_add_zero, K.add_assoc, K.add_neg, k_add_zero] at h1
  exact h1

private theorem k_neg_eq_of_add_eq_zero (K : CharZeroField) {a b : K.carrier}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply k_add_right_cancel K (c := a)
  rw [K.add_comm b a, h, k_neg_add]

private theorem k_neg_zero (K : CharZeroField) : K.neg K.zero = K.zero :=
  (k_neg_eq_of_add_eq_zero K (K.zero_add K.zero)).symm

private theorem k_neg_neg (K : CharZeroField) (a : K.carrier) : K.neg (K.neg a) = a :=
  (k_neg_eq_of_add_eq_zero K (k_neg_add K a)).symm

private theorem k_neg_add_distrib (K : CharZeroField) (a b : K.carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply k_neg_eq_of_add_eq_zero K
  rw [k_add_four, K.add_neg, K.add_neg, K.zero_add]

private theorem k_mul_one (K : CharZeroField) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem k_right_distrib (K : CharZeroField) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem k_mul_zero (K : CharZeroField) (a : K.carrier) : K.mul a K.zero = K.zero := by
  apply k_add_right_cancel K (c := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, K.zero_add]

private theorem k_zero_mul (K : CharZeroField) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

private theorem k_mul_neg (K : CharZeroField) (a b : K.carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply k_neg_eq_of_add_eq_zero K
  rw [← K.left_distrib, K.add_neg, k_mul_zero]

private theorem k_neg_mul (K : CharZeroField) (a b : K.carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_mul_neg, K.mul_comm]

private theorem k_mul_eq_zero_right (K : CharZeroField) {a b : K.carrier}
    (ha : a ≠ K.zero) (h : K.mul a b = K.zero) : b = K.zero := by
  have h1 := congrArg (fun z => K.mul (K.inv a) z) h
  rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv a ha, K.one_mul, k_mul_zero] at h1
  exact h1

private theorem natCastAux_add (K : CharZeroField) (m : Nat) :
    ∀ n : Nat,
      natCastAux K.zero K.one K.add (m + n) =
        K.add (natCastAux K.zero K.one K.add m) (natCastAux K.zero K.one K.add n)
  | 0 => by rw [Nat.add_zero, natCastAux, k_add_zero]
  | n + 1 => by
    change natCastAux K.zero K.one K.add ((m + n) + 1) =
      K.add (natCastAux K.zero K.one K.add m) (K.add (natCastAux K.zero K.one K.add n) K.one)
    rw [natCastAux, natCastAux_add K m n, K.add_assoc]

private theorem kIntCast_zero (K : CharZeroField) : kIntCast K 0 = K.zero := rfl

private theorem kIntCast_one (K : CharZeroField) : kIntCast K 1 = K.one := by
  change K.add K.zero K.one = K.one
  exact K.zero_add K.one

private theorem kIntCast_neg (K : CharZeroField) (d : Int) :
    kIntCast K (-d) = K.neg (kIntCast K d) := by
  cases d with
  | ofNat n =>
    cases n with
    | zero => exact (k_neg_zero K).symm
    | succ _ => rfl
  | negSucc k =>
    change natCastAux K.zero K.one K.add (k + 1) =
      K.neg (K.neg (natCastAux K.zero K.one K.add (k + 1)))
    exact (k_neg_neg K _).symm

private theorem kIntCast_sub_nat (K : CharZeroField) (a b : Nat) :
    kIntCast K ((a : Int) - (b : Int)) =
      K.add (natCastAux K.zero K.one K.add a) (K.neg (natCastAux K.zero K.one K.add b)) := by
  by_cases h : b ≤ a
  · have hsub : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    rw [hsub]
    change natCastAux K.zero K.one K.add (a - b) = _
    apply k_add_right_cancel K (c := natCastAux K.zero K.one K.add b)
    rw [← natCastAux_add, Nat.sub_add_cancel h, K.add_assoc, k_neg_add, k_add_zero]
  · have hlt : a < b := by omega
    have hsub : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by omega
    rw [hsub]
    change K.neg (natCastAux K.zero K.one K.add (b - a - 1 + 1)) = _
    have hba : b - a - 1 + 1 = b - a := by omega
    rw [hba]
    apply k_add_right_cancel K (c := natCastAux K.zero K.one K.add b)
    rw [K.add_assoc, k_neg_add, k_add_zero]
    have hsplit : natCastAux K.zero K.one K.add b =
        K.add (natCastAux K.zero K.one K.add (b - a)) (natCastAux K.zero K.one K.add a) := by
      rw [← natCastAux_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    rw [hsplit, ← K.add_assoc, k_neg_add, K.zero_add]

private theorem kIntCast_add (K : CharZeroField) (x y : Int) :
    kIntCast K (x + y) = K.add (kIntCast K x) (kIntCast K y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      exact natCastAux_add K a b
    | negSucc b =>
      have hxy : (a : Int) + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by omega
      change kIntCast K ((a : Int) + Int.negSucc b) = _
      rw [hxy]
      exact kIntCast_sub_nat K a (b + 1)
  | negSucc a =>
    cases y with
    | ofNat b =>
      have hxy : Int.negSucc a + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int) := by omega
      change kIntCast K (Int.negSucc a + (b : Int)) = _
      rw [hxy, kIntCast_sub_nat K b (a + 1), K.add_comm]
      rfl
    | negSucc b =>
      have hxy : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
      rw [hxy]
      change K.neg (natCastAux K.zero K.one K.add (a + b + 1 + 1)) =
        K.add (K.neg (natCastAux K.zero K.one K.add (a + 1)))
          (K.neg (natCastAux K.zero K.one K.add (b + 1)))
      have hadd : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [hadd, natCastAux_add, k_neg_add_distrib]

private theorem kIntCast_sub (K : CharZeroField) (x y : Int) :
    kIntCast K (x - y) = K.add (kIntCast K x) (K.neg (kIntCast K y)) := by
  have h : x - y = x + (-y) := by omega
  rw [h, kIntCast_add, kIntCast_neg]

private theorem kIntCast_ne_zero (K : CharZeroField) {d : Int} (hd : d ≠ 0) :
    kIntCast K d ≠ K.zero := by
  cases d with
  | ofNat n =>
    have hn : n ≠ 0 := fun h0 => hd (by rw [h0]; rfl)
    exact K.char_zero n hn
  | negSucc n =>
    intro h
    change K.neg (natCastAux K.zero K.one K.add (n + 1)) = K.zero at h
    have h0 : natCastAux K.zero K.one K.add (n + 1) = K.zero := by
      have h1 := congrArg K.neg h
      rw [k_neg_neg, k_neg_zero] at h1
      exact h1
    exact K.char_zero (n + 1) (Nat.succ_ne_zero n) h0

private theorem v_add_zero {K : CharZeroField} (V : KVec K) (u : V.carrier) :
    V.add u V.zero = u := by
  rw [V.add_comm, V.zero_add]

private theorem v_neg_add {K : CharZeroField} (V : KVec K) (u : V.carrier) :
    V.add (V.neg u) u = V.zero := by
  rw [V.add_comm, V.add_neg]

private theorem v_add_four {K : CharZeroField} (V : KVec K) (a b c d : V.carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private theorem v_add_right_cancel {K : CharZeroField} (V : KVec K) {a b c : V.carrier}
    (h : V.add a c = V.add b c) : a = b := by
  have h1 := congrArg (fun z => V.add z (V.neg c)) h
  rw [V.add_assoc, V.add_neg, v_add_zero, V.add_assoc, V.add_neg, v_add_zero] at h1
  exact h1

private theorem v_neg_eq_of_add_eq_zero {K : CharZeroField} (V : KVec K) {a b : V.carrier}
    (h : V.add a b = V.zero) : b = V.neg a := by
  apply v_add_right_cancel V (c := a)
  rw [V.add_comm b a, h, v_neg_add]

private theorem v_smul_zero {K : CharZeroField} (V : KVec K) (a : K.carrier) :
    V.smul a V.zero = V.zero := by
  apply v_add_right_cancel V (c := V.smul a V.zero)
  rw [← V.smul_add, V.zero_add, V.zero_add]

private theorem v_zero_smul {K : CharZeroField} (V : KVec K) (u : V.carrier) :
    V.smul K.zero u = V.zero := by
  apply v_add_right_cancel V (c := V.smul K.zero u)
  rw [← V.add_smul, K.zero_add, V.zero_add]

private theorem v_neg_smul {K : CharZeroField} (V : KVec K) (a : K.carrier) (u : V.carrier) :
    V.smul (K.neg a) u = V.neg (V.smul a u) := by
  apply v_neg_eq_of_add_eq_zero V
  rw [← V.add_smul, K.add_neg, v_zero_smul]

private theorem v_smul_eq_zero_right {K : CharZeroField} (V : KVec K) {a : K.carrier}
    {u : V.carrier} (ha : a ≠ K.zero) (h : V.smul a u = V.zero) : u = V.zero := by
  have h1 := congrArg (fun z => V.smul (K.inv a) z) h
  rw [← V.mul_smul, K.mul_comm (K.inv a) a, K.mul_inv a ha, V.one_smul, v_smul_zero] at h1
  exact h1

private theorem linEndo_zero {K : CharZeroField} {V : KVec K} (E : KLinEndo V) :
    E.toFun V.zero = V.zero := by
  apply v_add_right_cancel V (c := E.toFun V.zero)
  rw [← E.map_add, V.zero_add, V.zero_add]

private theorem kSum_congr (K : CharZeroField) (n : Nat) {f g : Nat → K.carrier}
    (h : ∀ i, i < n → f i = g i) : kSum K n f = kSum K n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [kSum, kSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem kSum_zero (K : CharZeroField) (n : Nat) :
    kSum K n (fun _ => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ k ih => rw [kSum, ih, K.zero_add]

private theorem kSum_add (K : CharZeroField) (n : Nat) (f g : Nat → K.carrier) :
    kSum K n (fun i => K.add (f i) (g i)) = K.add (kSum K n f) (kSum K n g) := by
  induction n with
  | zero => exact (K.zero_add K.zero).symm
  | succ k ih => rw [kSum, kSum, kSum, ih, k_add_four]

private theorem kSum_mul_left (K : CharZeroField) (n : Nat) (c : K.carrier) (f : Nat → K.carrier) :
    K.mul c (kSum K n f) = kSum K n (fun i => K.mul c (f i)) := by
  induction n with
  | zero => exact k_mul_zero K c
  | succ k ih => rw [kSum, kSum, K.left_distrib, ih]

private theorem kSum_mul_right (K : CharZeroField) (n : Nat) (f : Nat → K.carrier) (c : K.carrier) :
    K.mul (kSum K n f) c = kSum K n (fun i => K.mul (f i) c) := by
  induction n with
  | zero => exact k_zero_mul K c
  | succ k ih => rw [kSum, kSum, k_right_distrib, ih]

private theorem kSum_single (K : CharZeroField) (n j : Nat) (f : Nat → K.carrier)
    (hj : j < n) (hzero : ∀ i, i < n → i ≠ j → f i = K.zero) :
    kSum K n f = f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [kSum]
    by_cases hjk : j = k
    · subst hjk
      have hprev : kSum K j f = K.zero := by
        rw [kSum_congr K j (g := fun _ => K.zero)
          (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact kSum_zero K j
      rw [hprev, K.zero_add]
    · have hjlt : j < k := by omega
      rw [ih hjlt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne),
          hzero k (Nat.lt_succ_self k) (Ne.symm hjk), k_add_zero]

private theorem kSum_triangle (K : CharZeroField) (n : Nat) (f : Nat → Nat → K.carrier) :
    kSum K (n + 1) (fun i => kSum K (i + 1) (fun j => f j (i - j))) =
      kSum K (n + 1) (fun j => kSum K (n + 1 - j) (fun t => f j t)) := by
  induction n with
  | zero =>
    simp [kSum, K.zero_add]
  | succ m ih =>
    have hsplit :
        kSum K (m + 2) (fun j => kSum K (m + 2 - j) (fun t => f j t)) =
          K.add (kSum K (m + 1) (fun j => kSum K (m + 1 - j) (fun t => f j t)))
            (kSum K (m + 2) (fun j => f j (m + 1 - j))) := by
      have hlast : kSum K (m + 2) (fun j => kSum K (m + 2 - j) (fun t => f j t)) =
          K.add (kSum K (m + 1) (fun j => kSum K (m + 2 - j) (fun t => f j t)))
            (kSum K (m + 2 - (m + 1)) (fun t => f (m + 1) t)) := rfl
      rw [hlast]
      have hstep : kSum K (m + 1) (fun j => kSum K (m + 2 - j) (fun t => f j t)) =
          kSum K (m + 1) (fun j =>
            K.add (kSum K (m + 1 - j) (fun t => f j t)) (f j (m + 1 - j))) := by
        apply kSum_congr
        intro j hj
        have heq : m + 2 - j = (m + 1 - j) + 1 := by omega
        rw [heq, kSum]
      rw [hstep, kSum_add, K.add_assoc]
      have h1 : m + 2 - (m + 1) = 1 := by omega
      have h2 : m + 1 - (m + 1) = 0 := by omega
      rw [h1]
      change K.add _ (K.add _ (K.add K.zero (f (m + 1) 0))) =
        K.add _ (K.add _ (f (m + 1) (m + 1 - (m + 1))))
      rw [K.zero_add, h2]
    rw [hsplit, ← ih]
    rfl

private theorem vecSum_congr {K : CharZeroField} (V : KVec K) (n : Nat) {f g : Nat → V.carrier}
    (h : ∀ i, i < n → f i = g i) : vecSum V n f = vecSum V n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [vecSum, vecSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem vecSum_zero {K : CharZeroField} (V : KVec K) (n : Nat) :
    vecSum V n (fun _ => V.zero) = V.zero := by
  induction n with
  | zero => rfl
  | succ k ih => rw [vecSum, ih, V.zero_add]

private theorem vecSum_add {K : CharZeroField} (V : KVec K) (n : Nat) (f g : Nat → V.carrier) :
    vecSum V n (fun i => V.add (f i) (g i)) = V.add (vecSum V n f) (vecSum V n g) := by
  induction n with
  | zero => exact (V.zero_add V.zero).symm
  | succ k ih => rw [vecSum, vecSum, vecSum, ih, v_add_four]

private theorem vecSum_smul {K : CharZeroField} (V : KVec K) (n : Nat) (c : K.carrier)
    (f : Nat → V.carrier) :
    V.smul c (vecSum V n f) = vecSum V n (fun i => V.smul c (f i)) := by
  induction n with
  | zero => exact v_smul_zero V c
  | succ k ih => rw [vecSum, vecSum, V.smul_add, ih]

private theorem vecSum_single {K : CharZeroField} (V : KVec K) (n j : Nat) (f : Nat → V.carrier)
    (hj : j < n) (hzero : ∀ i, i < n → i ≠ j → f i = V.zero) :
    vecSum V n f = f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [vecSum]
    by_cases hjk : j = k
    · subst hjk
      have hprev : vecSum V j f = V.zero := by
        rw [vecSum_congr V j (g := fun _ => V.zero)
          (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact vecSum_zero V j
      rw [hprev, V.zero_add]
    · have hjlt : j < k := by omega
      rw [ih hjlt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne),
          hzero k (Nat.lt_succ_self k) (Ne.symm hjk), v_add_zero]

/-! ### Section 2: Constructive Rational Field `ℚ` (Zero `Classical.choice`) -/

private def RatRel (p q : Int × Nat) : Prop :=
  p.1 * ((q.2 : Int) + 1) = q.1 * ((p.2 : Int) + 1)

private def RatQ : Type := Quot RatRel

private def ratZeroRaw : Int × Nat := (0, 0)
private def ratOneRaw : Int × Nat := (1, 0)

private def ratAddRaw (p q : Int × Nat) : Int × Nat :=
  (p.1 * ((q.2 : Int) + 1) + q.1 * ((p.2 : Int) + 1), (p.2 + 1) * (q.2 + 1) - 1)

private def ratNegRaw (p : Int × Nat) : Int × Nat :=
  (-p.1, p.2)

private def ratMulRaw (p q : Int × Nat) : Int × Nat :=
  (p.1 * q.1, (p.2 + 1) * (q.2 + 1) - 1)

private def ratInvRaw (p : Int × Nat) : Int × Nat :=
  if p.1 > 0 then ((p.2 : Int) + 1, p.1.toNat - 1)
  else if p.1 < 0 then (-((p.2 : Int) + 1), (-p.1).toNat - 1)
  else (0, 0)

private theorem rat_den_mul (a b : Nat) :
    (((a + 1) * (b + 1) - 1 : Nat) : Int) + 1 = ((a : Int) + 1) * ((b : Int) + 1) := by
  have h1 : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
  have h2 : (((a + 1) * (b + 1) - 1 : Nat) : Int) + 1 = (((a + 1) * (b + 1) : Nat) : Int) := by
    omega
  rw [h2, Int.natCast_mul]
  rfl

private theorem ratRel_symm {p q : Int × Nat} (h : RatRel p q) : RatRel q p := h.symm

private theorem ratRel_trans {p q r : Int × Nat} (hpq : RatRel p q) (hqr : RatRel q r) :
    RatRel p r := by
  unfold RatRel at *
  have hq : ((q.2 : Int) + 1) ≠ 0 := by omega
  have h1 : p.1 * ((r.2 : Int) + 1) * ((q.2 : Int) + 1) =
      r.1 * ((p.2 : Int) + 1) * ((q.2 : Int) + 1) := by
    calc
      p.1 * ((r.2 : Int) + 1) * ((q.2 : Int) + 1)
          = (p.1 * ((q.2 : Int) + 1)) * ((r.2 : Int) + 1) := by
            rw [Int.mul_assoc, Int.mul_comm ((r.2 : Int) + 1), ← Int.mul_assoc]
      _ = (q.1 * ((p.2 : Int) + 1)) * ((r.2 : Int) + 1) := by rw [hpq]
      _ = (q.1 * ((r.2 : Int) + 1)) * ((p.2 : Int) + 1) := by
            rw [Int.mul_assoc, Int.mul_comm ((p.2 : Int) + 1), ← Int.mul_assoc]
      _ = (r.1 * ((q.2 : Int) + 1)) * ((p.2 : Int) + 1) := by rw [hqr]
      _ = r.1 * ((p.2 : Int) + 1) * ((q.2 : Int) + 1) := by
            rw [Int.mul_assoc, Int.mul_comm ((q.2 : Int) + 1), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hq h1

private theorem ratQ_exact {p q : Int × Nat} (h : Quot.mk RatRel p = Quot.mk RatRel q) :
    RatRel p q := by
  let P : RatQ → Prop :=
    Quot.lift (fun r => RatRel p r)
      (fun a b hab => propext ⟨fun hpa => ratRel_trans hpa hab,
                               fun hpb => ratRel_trans hpb (ratRel_symm hab)⟩)
  have hp : P (Quot.mk RatRel p) := rfl
  rw [h] at hp
  exact hp

private theorem ratAdd_compat_left {p₁ p₂ : Int × Nat} (q : Int × Nat) (h : RatRel p₁ p₂) :
    RatRel (ratAddRaw p₁ q) (ratAddRaw p₂ q) := by
  unfold RatRel ratAddRaw
  rw [rat_den_mul, rat_den_mul]
  have hp : p₁.1 * ((p₂.2 : Int) + 1) = p₂.1 * ((p₁.2 : Int) + 1) := h
  have hL :
      (p₁.1 * ((q.2 : Int) + 1) + q.1 * ((p₁.2 : Int) + 1)) *
        (((p₂.2 : Int) + 1) * ((q.2 : Int) + 1)) =
      (p₁.1 * ((p₂.2 : Int) + 1)) * (((q.2 : Int) + 1) * ((q.2 : Int) + 1)) +
        q.1 * (((p₁.2 : Int) + 1) * (((p₂.2 : Int) + 1) * ((q.2 : Int) + 1))) := by
    rw [Int.add_mul]
    congr 1
    · rw [Int.mul_assoc, ← Int.mul_assoc ((q.2 : Int) + 1),
          Int.mul_comm ((q.2 : Int) + 1) ((p₂.2 : Int) + 1),
          Int.mul_assoc ((p₂.2 : Int) + 1), ← Int.mul_assoc]
    · rw [Int.mul_assoc]
  have hR :
      (p₂.1 * ((q.2 : Int) + 1) + q.1 * ((p₂.2 : Int) + 1)) *
        (((p₁.2 : Int) + 1) * ((q.2 : Int) + 1)) =
      (p₂.1 * ((p₁.2 : Int) + 1)) * (((q.2 : Int) + 1) * ((q.2 : Int) + 1)) +
        q.1 * (((p₂.2 : Int) + 1) * (((p₁.2 : Int) + 1) * ((q.2 : Int) + 1))) := by
    rw [Int.add_mul]
    congr 1
    · rw [Int.mul_assoc, ← Int.mul_assoc ((q.2 : Int) + 1),
          Int.mul_comm ((q.2 : Int) + 1) ((p₁.2 : Int) + 1),
          Int.mul_assoc ((p₁.2 : Int) + 1), ← Int.mul_assoc]
    · rw [Int.mul_assoc]
  rw [hL, hR, hp]
  congr 2
  rw [← Int.mul_assoc, Int.mul_comm ((p₁.2 : Int) + 1) ((p₂.2 : Int) + 1), Int.mul_assoc]

private theorem ratAdd_comm_raw (p q : Int × Nat) : RatRel (ratAddRaw p q) (ratAddRaw q p) := by
  unfold RatRel ratAddRaw
  rw [rat_den_mul, rat_den_mul, Int.add_comm (p.1 * _),
      Int.mul_comm ((p.2 : Int) + 1) ((q.2 : Int) + 1)]

private theorem ratAdd_compat_right (p : Int × Nat) {q₁ q₂ : Int × Nat} (h : RatRel q₁ q₂) :
    RatRel (ratAddRaw p q₁) (ratAddRaw p q₂) :=
  ratRel_trans (ratAdd_comm_raw p q₁) (ratRel_trans (ratAdd_compat_left p h) (ratAdd_comm_raw q₂ p))

private def ratAdd (x y : RatQ) : RatQ :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk RatRel (ratAddRaw p q))
      (fun _ _ h => Quot.sound (ratAdd_compat_right p h)) y)
    (fun _ _ h => by
      induction y using Quot.ind with | _ q =>
      exact Quot.sound (ratAdd_compat_left q h))
    x

private theorem ratNeg_compat {p q : Int × Nat} (h : RatRel p q) :
    RatRel (ratNegRaw p) (ratNegRaw q) := by
  unfold RatRel ratNegRaw at *
  rw [Int.neg_mul, Int.neg_mul, h]

private def ratNeg (x : RatQ) : RatQ :=
  Quot.lift (fun p => Quot.mk RatRel (ratNegRaw p))
    (fun _ _ h => Quot.sound (ratNeg_compat h)) x

private theorem ratMul_compat_left {p₁ p₂ : Int × Nat} (q : Int × Nat) (h : RatRel p₁ p₂) :
    RatRel (ratMulRaw p₁ q) (ratMulRaw p₂ q) := by
  unfold RatRel ratMulRaw at *
  rw [rat_den_mul, rat_den_mul]
  have h1 : p₁.1 * q.1 * (((p₂.2 : Int) + 1) * ((q.2 : Int) + 1)) =
      (p₁.1 * ((p₂.2 : Int) + 1)) * (q.1 * ((q.2 : Int) + 1)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc q.1, Int.mul_comm q.1 ((p₂.2 : Int) + 1),
        Int.mul_assoc ((p₂.2 : Int) + 1), ← Int.mul_assoc]
  have h2 : p₂.1 * q.1 * (((p₁.2 : Int) + 1) * ((q.2 : Int) + 1)) =
      (p₂.1 * ((p₁.2 : Int) + 1)) * (q.1 * ((q.2 : Int) + 1)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc q.1, Int.mul_comm q.1 ((p₁.2 : Int) + 1),
        Int.mul_assoc ((p₁.2 : Int) + 1), ← Int.mul_assoc]
  rw [h1, h2, h]

private theorem ratMul_comm_raw (p q : Int × Nat) : RatRel (ratMulRaw p q) (ratMulRaw q p) := by
  unfold RatRel ratMulRaw
  rw [rat_den_mul, rat_den_mul, Int.mul_comm p.1 q.1,
      Int.mul_comm ((p.2 : Int) + 1) ((q.2 : Int) + 1)]

private theorem ratMul_compat_right (p : Int × Nat) {q₁ q₂ : Int × Nat} (h : RatRel q₁ q₂) :
    RatRel (ratMulRaw p q₁) (ratMulRaw p q₂) :=
  ratRel_trans (ratMul_comm_raw p q₁) (ratRel_trans (ratMul_compat_left p h) (ratMul_comm_raw q₂ p))

private def ratMul (x y : RatQ) : RatQ :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk RatRel (ratMulRaw p q))
      (fun _ _ h => Quot.sound (ratMul_compat_right p h)) y)
    (fun _ _ h => by
      induction y using Quot.ind with | _ q =>
      exact Quot.sound (ratMul_compat_left q h))
    x

private theorem ratInv_compat {p q : Int × Nat} (h : RatRel p q) :
    RatRel (ratInvRaw p) (ratInvRaw q) := by
  unfold RatRel at h
  have hp_pos : (0 : Int) < ((p.2 : Int) + 1) := by omega
  have hq_pos : (0 : Int) < ((q.2 : Int) + 1) := by omega
  by_cases h1 : p.1 > 0
  · have hq1 : q.1 > 0 := by
      have hmul : 0 < p.1 * ((q.2 : Int) + 1) := Int.mul_pos h1 hq_pos
      rw [h] at hmul
      by_cases hqle : q.1 ≤ 0
      · have : q.1 * ((p.2 : Int) + 1) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hqle (by omega)
        omega
      · omega
    unfold RatRel ratInvRaw
    rw [if_pos h1, if_pos hq1]
    have hdp : ((p.1.toNat - 1 : Nat) : Int) + 1 = p.1 := by omega
    have hdq : ((q.1.toNat - 1 : Nat) : Int) + 1 = q.1 := by omega
    rw [hdp, hdq, Int.mul_comm _ q.1, Int.mul_comm _ p.1, h]
  · by_cases h2 : p.1 < 0
    · have hq2 : q.1 < 0 := by
        have hmul : p.1 * ((q.2 : Int) + 1) < 0 := Int.mul_neg_of_neg_of_pos h2 hq_pos
        rw [h] at hmul
        by_cases hqge : 0 ≤ q.1
        · have : 0 ≤ q.1 * ((p.2 : Int) + 1) := Int.mul_nonneg hqge (by omega)
          omega
        · omega
      have hq1n : ¬ (q.1 > 0) := by omega
      unfold RatRel ratInvRaw
      rw [if_neg h1, if_pos h2, if_neg hq1n, if_pos hq2]
      have hdp : (((-p.1).toNat - 1 : Nat) : Int) + 1 = -p.1 := by omega
      have hdq : (((-q.1).toNat - 1 : Nat) : Int) + 1 = -q.1 := by omega
      rw [hdp, hdq, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm _ q.1, Int.mul_comm _ p.1, h]
    · have hp0 : p.1 = 0 := by omega
      have hq0 : q.1 = 0 := by
        rw [hp0, Int.zero_mul] at h
        exact Int.eq_of_mul_eq_mul_right (by omega : ((p.2 : Int) + 1) ≠ 0)
          (by rw [Int.zero_mul]; exact h.symm)
      have hq1n : ¬ (q.1 > 0) := by omega
      have hq2n : ¬ (q.1 < 0) := by omega
      unfold RatRel ratInvRaw
      rw [if_neg h1, if_neg h2, if_neg hq1n, if_neg hq2n]

private def ratInv (x : RatQ) : RatQ :=
  Quot.lift (fun p => Quot.mk RatRel (ratInvRaw p))
    (fun _ _ h => Quot.sound (ratInv_compat h)) x

private def ratZero : RatQ := Quot.mk RatRel ratZeroRaw
private def ratOne : RatQ := Quot.mk RatRel ratOneRaw

private theorem ratNatCast_eq (n : Nat) :
    natCastAux ratZero ratOne ratAdd n = Quot.mk RatRel ((n : Int), 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [natCastAux, ih]
    apply Quot.sound
    unfold RatRel ratAddRaw ratOneRaw
    rw [rat_den_mul]
    simp only [Int.ofNat_zero, Int.zero_add, Int.mul_one]
    omega

private def ratField : CharZeroField where
  carrier := RatQ
  zero := ratZero
  one := ratOne
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  inv := ratInv
  add_assoc := by
    intro x y z
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    apply Quot.sound
    unfold RatRel ratAddRaw
    dsimp only
    rw [rat_den_mul, rat_den_mul, rat_den_mul, rat_den_mul]
    let dp : Int := (p.2 : Int) + 1
    let dq : Int := (q.2 : Int) + 1
    let dr : Int := (r.2 : Int) + 1
    change ((p.1 * dq + q.1 * dp) * dr + r.1 * (dp * dq)) * (dp * (dq * dr)) =
      (p.1 * (dq * dr) + (q.1 * dr + r.1 * dq) * dp) * (dp * dq * dr)
    have hL : (p.1 * dq + q.1 * dp) * dr + r.1 * (dp * dq) =
        p.1 * (dq * dr) + (q.1 * dr + r.1 * dq) * dp := by
      rw [Int.add_mul (p.1 * dq), Int.add_mul (q.1 * dr), Int.mul_assoc p.1 dq dr, Int.add_assoc]
      congr 1; congr 1
      · rw [Int.mul_assoc q.1 dp dr, Int.mul_comm dp dr, ← Int.mul_assoc q.1 dr dp]
      · rw [Int.mul_comm dp dq, ← Int.mul_assoc r.1 dq dp]
    rw [hL, Int.mul_assoc dp dq dr]
  zero_add := by
    intro x
    induction x using Quot.ind with | _ p =>
    apply Quot.sound
    unfold RatRel ratAddRaw ratZeroRaw
    rw [rat_den_mul]
    simp only [Int.ofNat_zero, Int.zero_add, Int.zero_mul, Int.one_mul, Int.mul_one]
  add_comm := by
    intro x y
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    exact Quot.sound (ratAdd_comm_raw p q)
  add_neg := by
    intro x
    induction x using Quot.ind with | _ p =>
    apply Quot.sound
    unfold RatRel ratAddRaw ratNegRaw ratZeroRaw
    rw [rat_den_mul, Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := by
    intro x y z
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    apply Quot.sound
    unfold RatRel ratMulRaw
    dsimp only
    rw [rat_den_mul, rat_den_mul, rat_den_mul, rat_den_mul]
    rw [Int.mul_assoc p.1 q.1 r.1, Int.mul_assoc ((p.2 : Int) + 1) ((q.2 : Int) + 1) ((r.2 : Int) + 1)]
  one_mul := by
    intro x
    induction x using Quot.ind with | _ p =>
    apply Quot.sound
    unfold RatRel ratMulRaw ratOneRaw
    rw [rat_den_mul]
    simp only [Int.ofNat_zero, Int.zero_add, Int.one_mul]
  mul_comm := by
    intro x y
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    exact Quot.sound (ratMul_comm_raw p q)
  left_distrib := by
    intro x y z
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    induction z using Quot.ind with | _ r =>
    apply Quot.sound
    unfold RatRel ratAddRaw ratMulRaw
    dsimp only
    rw [rat_den_mul, rat_den_mul, rat_den_mul, rat_den_mul, rat_den_mul]
    let dp : Int := (p.2 : Int) + 1
    let dq : Int := (q.2 : Int) + 1
    let dr : Int := (r.2 : Int) + 1
    change p.1 * (q.1 * dr + r.1 * dq) * (dp * dq * (dp * dr)) =
      (p.1 * q.1 * (dp * dr) + p.1 * r.1 * (dp * dq)) * (dp * (dq * dr))
    rw [Int.mul_add p.1, Int.add_mul (p.1 * (q.1 * dr)), Int.add_mul (p.1 * q.1 * (dp * dr))]
    congr 1
    · calc
        p.1 * (q.1 * dr) * (dp * dq * (dp * dr))
            = (p.1 * q.1) * (dr * (dp * dq * (dp * dr))) := by
              rw [← Int.mul_assoc p.1 q.1 dr, Int.mul_assoc (p.1 * q.1) dr]
        _ = (p.1 * q.1) * ((dp * dr) * (dp * (dq * dr))) := by
            congr 1
            calc
              dr * (dp * dq * (dp * dr))
                  = (dp * dr) * (dp * dq * dr) := by
                    rw [Int.mul_comm dr (dp * dq * (dp * dr)),
                        Int.mul_assoc (dp * dq) (dp * dr) dr,
                        Int.mul_comm (dp * dq) ((dp * dr) * dr),
                        Int.mul_assoc (dp * dr) dr (dp * dq),
                        Int.mul_comm dr (dp * dq)]
              _ = (dp * dr) * (dp * (dq * dr)) := by rw [Int.mul_assoc dp dq dr]
        _ = p.1 * q.1 * (dp * dr) * (dp * (dq * dr)) := by rw [← Int.mul_assoc]
    · calc
        p.1 * (r.1 * dq) * (dp * dq * (dp * dr))
            = (p.1 * r.1) * (dq * (dp * dq * (dp * dr))) := by
              rw [← Int.mul_assoc p.1 r.1 dq, Int.mul_assoc (p.1 * r.1) dq]
        _ = (p.1 * r.1) * ((dp * dq) * (dp * (dq * dr))) := by
            congr 1
            calc
              dq * (dp * dq * (dp * dr))
                  = (dp * dq) * (dq * (dp * dr)) := by
                    rw [← Int.mul_assoc dq (dp * dq) (dp * dr),
                        Int.mul_comm dq (dp * dq),
                        Int.mul_assoc (dp * dq) dq (dp * dr)]
              _ = (dp * dq) * (dp * (dq * dr)) := by
                    congr 1
                    rw [← Int.mul_assoc dq dp dr, Int.mul_comm dq dp, Int.mul_assoc dp dq dr]
        _ = p.1 * r.1 * (dp * dq) * (dp * (dq * dr)) := by rw [← Int.mul_assoc]
  one_ne_zero := by
    intro h
    have hr := ratQ_exact h
    unfold RatRel ratOneRaw ratZeroRaw at hr
    omega
  mul_inv := by
    intro x hx
    induction x using Quot.ind with | _ p =>
    have hp0 : p.1 ≠ 0 := by
      intro h0
      apply hx
      apply Quot.sound
      unfold RatRel ratZeroRaw
      rw [h0, Int.zero_mul, Int.zero_mul]
    apply Quot.sound
    unfold RatRel ratMulRaw ratInvRaw ratOneRaw
    by_cases h1 : p.1 > 0
    · rw [if_pos h1, rat_den_mul]
      have hdp : ((p.1.toNat - 1 : Nat) : Int) + 1 = p.1 := by omega
      rw [hdp]
      simp only [Int.ofNat_zero, Int.zero_add, Int.one_mul, Int.mul_comm]
    · have h2 : p.1 < 0 := by omega
      rw [if_neg h1, if_pos h2, rat_den_mul]
      have hdp : (((-p.1).toNat - 1 : Nat) : Int) + 1 = -p.1 := by omega
      rw [hdp, Int.mul_neg, Int.mul_neg]
      simp only [Int.ofNat_zero, Int.zero_add, Int.one_mul, Int.mul_comm]
  char_zero := by
    intro n hn h0
    rw [ratNatCast_eq] at h0
    have hr := ratQ_exact h0
    unfold RatRel ratZeroRaw at hr
    omega

/-! ### Section 3: Eigenspace Linear Independence (Shared by Parts 1c and 2a) -/

private theorem vecListSum_map_smul {K : CharZeroField} (V : KVec K) (c : K.carrier)
    (xs : List V.carrier) :
    V.smul c (vecListSum V xs) = vecListSum V (xs.map (V.smul c)) := by
  induction xs with
  | nil => exact v_smul_zero V c
  | cons x xs ih => rw [List.map_cons, vecListSum, vecListSum, V.smul_add, ih]

private theorem vecListSum_map_endo {K : CharZeroField} (V : KVec K) (E : KLinEndo V)
    (xs : List V.carrier) :
    E.toFun (vecListSum V xs) = vecListSum V (xs.map E.toFun) := by
  induction xs with
  | nil => exact linEndo_zero E
  | cons x xs ih => rw [List.map_cons, vecListSum, vecListSum, E.map_add, ih]

private theorem vecListSum_add_zip {K : CharZeroField} (V : KVec K)
    (terms : List (Int × V.carrier)) (d : Int) :
    V.add (vecListSum V (terms.map (fun p => intSmul V p.1 p.2)))
      (V.neg (vecListSum V (terms.map (fun p => intSmul V d p.2)))) =
      vecListSum V (terms.map (fun p => intSmul V (p.1 - d) p.2)) := by
  induction terms with
  | nil =>
    simp only [List.map_nil, vecListSum]
    have hnz : V.neg V.zero = V.zero := (v_neg_eq_of_add_eq_zero V (V.zero_add V.zero)).symm
    rw [hnz, V.zero_add]
  | cons p ps ih =>
    simp only [List.map_cons, vecListSum]
    have hneg_add : ∀ a b : V.carrier, V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := by
      intro a b
      symm
      apply v_neg_eq_of_add_eq_zero V
      rw [v_add_four, V.add_neg, V.add_neg, V.zero_add]
    rw [hneg_add, v_add_four, ih]
    congr 1
    unfold intSmul
    rw [kIntCast_sub, V.add_smul, v_neg_smul]

private theorem list_map_congr_mem {α β : Type} {f g : α → β} :
    ∀ (xs : List α), (∀ x, x ∈ xs → f x = g x) → xs.map f = xs.map g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons]
    rw [h x (List.Mem.head xs), list_map_congr_mem xs (fun y hy => h y (List.Mem.tail _ hy))]

private theorem vecListSum_eq_zero_of_all_zero {K : CharZeroField} (V : KVec K) :
    ∀ (xs : List V.carrier), (∀ x, x ∈ xs → x = V.zero) → vecListSum V xs = V.zero
  | [], _ => rfl
  | x :: xs, h => by
    rw [vecListSum, h x (List.Mem.head xs), V.zero_add,
        vecListSum_eq_zero_of_all_zero V xs (fun y hy => h y (List.Mem.tail _ hy))]

private theorem eigenspace_lin_indep_aux (K : CharZeroField) (V : KVec K) (E : KLinEndo V) :
    ∀ (n : Nat) (terms : List (Int × V.carrier)),
      terms.length = n →
      PairwiseDistinct (terms.map Prod.fst) →
      (∀ p, p ∈ terms → E.toFun p.2 = intSmul V p.1 p.2) →
      vecListSum V (terms.map Prod.snd) = V.zero →
      ∀ p, p ∈ terms → p.2 = V.zero
  | 0, [], _, _, _, _, _, hp => nomatch hp
  | 0, _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | _ + 1, [], hlen, _, _, _, _, _ => by simp at hlen
  | n + 1, (d, v) :: rest, hlen, hdist, heig, hsum, p, hp => by
    have hrest_len : rest.length = n := by simp at hlen; exact hlen
    simp only [List.map_cons, PairwiseDistinct] at hdist
    rcases hdist with ⟨hneq, hdist_rest⟩
    simp only [List.map_cons, vecListSum] at hsum
    have hv_eig : E.toFun v = intSmul V d v := heig (d, v) (List.Mem.head rest)
    have hrest_eig : ∀ q, q ∈ rest → E.toFun q.2 = intSmul V q.1 q.2 :=
      fun q hq => heig q (List.Mem.tail _ hq)
    have hEsum : E.toFun (V.add v (vecListSum V (rest.map Prod.snd))) = V.zero := by
      rw [hsum, linEndo_zero]
    rw [E.map_add, hv_eig, vecListSum_map_endo, List.map_map] at hEsum
    have hmapE : rest.map (E.toFun ∘ Prod.snd) = rest.map (fun q => intSmul V q.1 q.2) :=
      list_map_congr_mem rest (fun q hq => hrest_eig q hq)
    rw [hmapE] at hEsum
    have hdsum : intSmul V d (V.add v (vecListSum V (rest.map Prod.snd))) = V.zero := by
      rw [hsum]; exact v_smul_zero V _
    unfold intSmul at hdsum
    rw [V.smul_add, vecListSum_map_smul, List.map_map] at hdsum
    have hmapD : rest.map (V.smul (kIntCast K d) ∘ Prod.snd) =
        rest.map (fun q => intSmul V d q.2) :=
      list_map_congr_mem rest (fun _ _ => rfl)
    rw [hmapD] at hdsum
    have hdiff : vecListSum V (rest.map (fun q => intSmul V (q.1 - d) q.2)) = V.zero := by
      rw [← vecListSum_add_zip V rest d]
      have h1 : V.add (V.add (intSmul V d v) (vecListSum V (rest.map (fun q => intSmul V q.1 q.2))))
          (V.neg (V.add (intSmul V d v) (vecListSum V (rest.map (fun q => intSmul V d q.2))))) =
          V.zero := by
        rw [hEsum]
        change V.add V.zero (V.neg (V.add (V.smul (kIntCast K d) v) _)) = V.zero
        rw [hdsum]
        have hnz : V.neg V.zero = V.zero := (v_neg_eq_of_add_eq_zero V (V.zero_add V.zero)).symm
        rw [hnz, V.zero_add]
      have hneg_add : ∀ a b : V.carrier, V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := by
        intro a b
        symm
        apply v_neg_eq_of_add_eq_zero V
        rw [v_add_four, V.add_neg, V.add_neg, V.zero_add]
      rw [hneg_add, v_add_four, V.add_neg, V.zero_add] at h1
      exact h1
    let rest' : List (Int × V.carrier) := rest.map (fun q => (q.1, intSmul V (q.1 - d) q.2))
    have hlen' : rest'.length = n := by rw [List.length_map, hrest_len]
    have hfst : rest'.map Prod.fst = rest.map Prod.fst := by
      rw [List.map_map]; rfl
    have hsnd : rest'.map Prod.snd = rest.map (fun q => intSmul V (q.1 - d) q.2) := by
      rw [List.map_map]; rfl
    have hrest'_eig : ∀ r, r ∈ rest' → E.toFun r.2 = intSmul V r.1 r.2 := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
      simp only [intSmul]
      rw [E.map_smul, hrest_eig q hq]
      unfold intSmul
      rw [← V.mul_smul, K.mul_comm, V.mul_smul]
    have hrest'_zero : ∀ r, r ∈ rest' → r.2 = V.zero :=
      eigenspace_lin_indep_aux K V E n rest' hlen' (hfst ▸ hdist_rest) hrest'_eig (hsnd ▸ hdiff)
    have hrest_zero : ∀ q, q ∈ rest → q.2 = V.zero := by
      intro q hq
      have hq' : intSmul V (q.1 - d) q.2 = V.zero :=
        hrest'_zero (q.1, intSmul V (q.1 - d) q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hq_mem_fst : q.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨q, hq, rfl⟩
      have hne : q.1 - d ≠ 0 := by
        have := hneq q.1 hq_mem_fst
        omega
      exact v_smul_eq_zero_right V (kIntCast_ne_zero K hne) hq'
    cases hp with
    | head =>
      have hsum_rest_zero : vecListSum V (rest.map Prod.snd) = V.zero :=
        vecListSum_eq_zero_of_all_zero V (rest.map Prod.snd) (fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact hrest_zero q hq)
      rw [hsum_rest_zero, v_add_zero] at hsum
      exact hsum
    | tail _ hq => exact hrest_zero p hq

private theorem eigenspace_lin_indep (K : CharZeroField) (V : KVec K) (E : KLinEndo V)
    (terms : List (Int × V.carrier))
    (hdist : PairwiseDistinct (terms.map Prod.fst))
    (heig : ∀ p, p ∈ terms → E.toFun p.2 = intSmul V p.1 p.2)
    (hsum : vecListSum V (terms.map Prod.snd) = V.zero) :
    ∀ p, p ∈ terms → p.2 = V.zero :=
  eigenspace_lin_indep_aux K V E terms.length terms rfl hdist heig hsum

/-! ### Section 4: Part 1 Proof (Non-Integral & Jordan Obstructions vs. Algebraic Semisimplicity) -/

private def fpsVec (K : CharZeroField) : KVec K where
  carrier := FPS K
  zero := fun _ => K.zero
  add := fpsAdd K
  neg := fun f n => K.neg (f n)
  smul := fpsSmul K
  add_assoc := fun f g h => funext fun n => K.add_assoc (f n) (g n) (h n)
  zero_add := fun f => funext fun n => K.zero_add (f n)
  add_comm := fun f g => funext fun n => K.add_comm (f n) (g n)
  add_neg := fun f => funext fun n => K.add_neg (f n)
  smul_add := fun a f g => funext fun n => K.left_distrib a (f n) (g n)
  add_smul := fun a b f => funext fun n => k_right_distrib K a b (f n)
  mul_smul := fun a b f => funext fun n => K.mul_assoc a b (f n)
  one_smul := fun f => funext fun n => K.one_mul (f n)

private theorem fpsMul_add_left (K : CharZeroField) (f g h : FPS K) :
    fpsMul K (fpsAdd K f g) h = fpsAdd K (fpsMul K f h) (fpsMul K g h) := by
  funext n
  unfold fpsMul fpsAdd
  rw [← kSum_add]
  apply kSum_congr
  intro i _
  exact k_right_distrib K (f i) (g i) (h (n - i))

private theorem fpsMul_add_right (K : CharZeroField) (f g h : FPS K) :
    fpsMul K f (fpsAdd K g h) = fpsAdd K (fpsMul K f g) (fpsMul K f h) := by
  funext n
  unfold fpsMul fpsAdd
  rw [← kSum_add]
  apply kSum_congr
  intro i _
  exact K.left_distrib (f i) (g (n - i)) (h (n - i))

private theorem fpsMul_smul_left (K : CharZeroField) (a : K.carrier) (f g : FPS K) :
    fpsMul K (fpsSmul K a f) g = fpsSmul K a (fpsMul K f g) := by
  funext n
  unfold fpsMul fpsSmul
  rw [kSum_mul_left]
  apply kSum_congr
  intro i _
  exact K.mul_assoc a (f i) (g (n - i))

private theorem fpsMul_smul_right (K : CharZeroField) (f : FPS K) (a : K.carrier) (g : FPS K) :
    fpsMul K f (fpsSmul K a g) = fpsSmul K a (fpsMul K f g) := by
  funext n
  unfold fpsMul fpsSmul
  rw [kSum_mul_left]
  apply kSum_congr
  intro i _
  rw [← K.mul_assoc, K.mul_comm (f i) a, K.mul_assoc]

private theorem fpsMul_assoc (K : CharZeroField) (f g h : FPS K) :
    fpsMul K (fpsMul K f g) h = fpsMul K f (fpsMul K g h) := by
  funext n
  unfold fpsMul
  have hL :
      kSum K (n + 1) (fun i => K.mul (kSum K (i + 1) (fun j => K.mul (f j) (g (i - j)))) (h (n - i))) =
      kSum K (n + 1) (fun i => kSum K (i + 1) (fun j => K.mul (K.mul (f j) (g (i - j))) (h (n - i)))) := by
    apply kSum_congr
    intro i _
    exact kSum_mul_right K (i + 1) _ _
  rw [hL]
  have hT := kSum_triangle K n (fun j t => K.mul (K.mul (f j) (g t)) (h (n - (j + t))))
  have hEqL :
      kSum K (n + 1) (fun i => kSum K (i + 1) (fun j => K.mul (K.mul (f j) (g (i - j))) (h (n - i)))) =
      kSum K (n + 1) (fun i => kSum K (i + 1) (fun j => K.mul (K.mul (f j) (g (i - j))) (h (n - (j + (i - j)))))) := by
    apply kSum_congr
    intro i _
    apply kSum_congr
    intro j hj
    have hji : j + (i - j) = i := by omega
    rw [hji]
  rw [hEqL, hT]
  apply kSum_congr
  intro j hj
  rw [kSum_mul_left]
  have hlen : n + 1 - j = n - j + 1 := by omega
  rw [hlen]
  apply kSum_congr
  intro t _
  have hsub : n - (j + t) = n - j - t := by omega
  rw [hsub, K.mul_assoc]

private theorem fpsEuler_leibniz (K : CharZeroField) (f g : FPS K) :
    fpsEuler K (fpsMul K f g) =
      fpsAdd K (fpsMul K (fpsEuler K f) g) (fpsMul K f (fpsEuler K g)) := by
  funext n
  unfold fpsEuler fpsMul fpsAdd
  rw [kSum_mul_left, ← kSum_add]
  apply kSum_congr
  intro i hi
  have hni : (n : Int) = (i : Int) + ((n - i : Nat) : Int) := by omega
  rw [hni, kIntCast_add, k_right_distrib]
  congr 1
  · rw [← K.mul_assoc]
  · rw [← K.mul_assoc, K.mul_comm (kIntCast K _) (f i), K.mul_assoc]

private def twistedEulerMod (K : CharZeroField) : FormalGmMod K where
  vec := fpsVec K
  act := fpsMul K
  act_add_left := fpsMul_add_left K
  act_add_right := fpsMul_add_right K
  act_smul_left := fpsMul_smul_left K
  act_smul_right := fpsMul_smul_right K
  act_mul := fpsMul_assoc K
  euler := {
    toFun := fun f => fpsAdd K (fpsEuler K f) (fpsSmul K (K.inv (kIntCast K 2)) f)
    map_add := fun f g => by
      funext n
      change K.add (K.mul (kIntCast K (n : Int)) (K.add (f n) (g n)))
        (K.mul (K.inv (kIntCast K 2)) (K.add (f n) (g n))) =
        K.add (K.add (K.mul (kIntCast K (n : Int)) (f n)) (K.mul (K.inv (kIntCast K 2)) (f n)))
          (K.add (K.mul (kIntCast K (n : Int)) (g n)) (K.mul (K.inv (kIntCast K 2)) (g n)))
      rw [K.left_distrib, K.left_distrib, k_add_four]
    map_smul := fun a f => by
      funext n
      change K.add (K.mul (kIntCast K (n : Int)) (K.mul a (f n)))
        (K.mul (K.inv (kIntCast K 2)) (K.mul a (f n))) =
        K.mul a (K.add (K.mul (kIntCast K (n : Int)) (f n)) (K.mul (K.inv (kIntCast K 2)) (f n)))
      rw [K.left_distrib]
      congr 1
      · rw [← K.mul_assoc, K.mul_comm (kIntCast K _) a, K.mul_assoc]
      · rw [← K.mul_assoc, K.mul_comm (K.inv _) a, K.mul_assoc]
  }
  leibniz := fun f m => by
    change fpsAdd K (fpsEuler K (fpsMul K f m)) (fpsSmul K (K.inv (kIntCast K 2)) (fpsMul K f m)) =
      fpsAdd K (fpsMul K (fpsEuler K f) m)
        (fpsMul K f (fpsAdd K (fpsEuler K m) (fpsSmul K (K.inv (kIntCast K 2)) m)))
    rw [fpsEuler_leibniz K f m, fpsMul_add_right K, fpsMul_smul_right K f (K.inv (kIntCast K 2)) m]
    funext n
    exact K.add_assoc _ _ _

private theorem twistedEuler_no_int_eig (K : CharZeroField) (d : Int) (f : FPS K)
    (h : IsWeightVec (twistedEulerMod K) d f) : f = (twistedEulerMod K).vec.zero := by
  funext n
  have hn := congrFun h n
  change K.add (K.mul (kIntCast K (n : Int)) (f n)) (K.mul (K.inv (kIntCast K 2)) (f n)) =
    K.mul (kIntCast K d) (f n) at hn
  have h2ne : kIntCast K 2 ≠ K.zero := kIntCast_ne_zero K (by omega)
  have h2 := congrArg (K.mul (kIntCast K 2)) hn
  rw [K.left_distrib, ← K.mul_assoc, ← K.mul_assoc, K.mul_inv _ h2ne, K.one_mul, ← K.mul_assoc] at h2
  have h2n : K.mul (kIntCast K 2) (kIntCast K (n : Int)) = kIntCast K (2 * (n : Int)) := by
    have h2eq : kIntCast K 2 = K.add K.one K.one := by
      change K.add (K.add K.zero K.one) K.one = K.add K.one K.one
      rw [K.zero_add]
    rw [h2eq, k_right_distrib, K.one_mul, ← kIntCast_add]
    congr 1; omega
  have h2d : K.mul (kIntCast K 2) (kIntCast K d) = kIntCast K (2 * d) := by
    have h2eq : kIntCast K 2 = K.add K.one K.one := by
      change K.add (K.add K.zero K.one) K.one = K.add K.one K.one
      rw [K.zero_add]
    rw [h2eq, k_right_distrib, K.one_mul, ← kIntCast_add]
    congr 1; omega
  rw [h2n, h2d] at h2
  have hLHS : K.add (K.mul (kIntCast K (2 * (n : Int))) (f n)) (f n) =
      K.mul (kIntCast K (2 * (n : Int) + 1)) (f n) := by
    rw [kIntCast_add, kIntCast_one, k_right_distrib, K.one_mul]
  rw [hLHS] at h2
  have hdiff : K.mul (kIntCast K (2 * (n : Int) + 1 - 2 * d)) (f n) = K.zero := by
    rw [kIntCast_sub, k_right_distrib, k_neg_mul, h2, K.add_neg]
  exact k_mul_eq_zero_right K (kIntCast_ne_zero K (by omega)) hdiff

private def fpsProdVec (K : CharZeroField) : KVec K where
  carrier := FPS K × FPS K
  zero := (fun _ => K.zero, fun _ => K.zero)
  add := fun p q => (fpsAdd K p.1 q.1, fpsAdd K p.2 q.2)
  neg := fun p => (fun n => K.neg (p.1 n), fun n => K.neg (p.2 n))
  smul := fun a p => (fpsSmul K a p.1, fpsSmul K a p.2)
  add_assoc := fun _ _ _ => Prod.ext (funext fun _ => K.add_assoc _ _ _) (funext fun _ => K.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (funext fun _ => K.zero_add _) (funext fun _ => K.zero_add _)
  add_comm := fun _ _ => Prod.ext (funext fun _ => K.add_comm _ _) (funext fun _ => K.add_comm _ _)
  add_neg := fun _ => Prod.ext (funext fun _ => K.add_neg _) (funext fun _ => K.add_neg _)
  smul_add := fun _ _ _ => Prod.ext (funext fun _ => K.left_distrib _ _ _) (funext fun _ => K.left_distrib _ _ _)
  add_smul := fun _ _ _ => Prod.ext (funext fun _ => k_right_distrib K _ _ _) (funext fun _ => k_right_distrib K _ _ _)
  mul_smul := fun _ _ _ => Prod.ext (funext fun _ => K.mul_assoc _ _ _) (funext fun _ => K.mul_assoc _ _ _)
  one_smul := fun _ => Prod.ext (funext fun _ => K.one_mul _) (funext fun _ => K.one_mul _)

private def jordanMod (K : CharZeroField) : FormalGmMod K where
  vec := fpsProdVec K
  act := fun f p => (fpsMul K f p.1, fpsMul K f p.2)
  act_add_left := fun f g p => Prod.ext (fpsMul_add_left K f g p.1) (fpsMul_add_left K f g p.2)
  act_add_right := fun f p q => Prod.ext (fpsMul_add_right K f p.1 q.1) (fpsMul_add_right K f p.2 q.2)
  act_smul_left := fun a f p => Prod.ext (fpsMul_smul_left K a f p.1) (fpsMul_smul_left K a f p.2)
  act_smul_right := fun f a p => Prod.ext (fpsMul_smul_right K f a p.1) (fpsMul_smul_right K f a p.2)
  act_mul := fun f g p => Prod.ext (fpsMul_assoc K f g p.1) (fpsMul_assoc K f g p.2)
  euler := {
    toFun := fun p => (fpsAdd K (fpsEuler K p.1) p.2, fpsEuler K p.2)
    map_add := fun p q => Prod.ext
      (funext fun n => by
        change K.add (K.mul (kIntCast K (n : Int)) (K.add (p.1 n) (q.1 n))) (K.add (p.2 n) (q.2 n)) =
          K.add (K.add (K.mul (kIntCast K (n : Int)) (p.1 n)) (p.2 n))
            (K.add (K.mul (kIntCast K (n : Int)) (q.1 n)) (q.2 n))
        rw [K.left_distrib, k_add_four])
      (funext fun n => by
        change K.mul (kIntCast K (n : Int)) (K.add (p.2 n) (q.2 n)) =
          K.add (K.mul (kIntCast K (n : Int)) (p.2 n)) (K.mul (kIntCast K (n : Int)) (q.2 n))
        exact K.left_distrib _ _ _)
    map_smul := fun a p => Prod.ext
      (funext fun n => by
        change K.add (K.mul (kIntCast K (n : Int)) (K.mul a (p.1 n))) (K.mul a (p.2 n)) =
          K.mul a (K.add (K.mul (kIntCast K (n : Int)) (p.1 n)) (p.2 n))
        rw [K.left_distrib]
        congr 1
        rw [← K.mul_assoc, K.mul_comm (kIntCast K _) a, K.mul_assoc])
      (funext fun n => by
        change K.mul (kIntCast K (n : Int)) (K.mul a (p.2 n)) =
          K.mul a (K.mul (kIntCast K (n : Int)) (p.2 n))
        rw [← K.mul_assoc, K.mul_comm (kIntCast K _) a, K.mul_assoc])
  }
  leibniz := fun f p => Prod.ext
    (by
      change fpsAdd K (fpsEuler K (fpsMul K f p.1)) (fpsMul K f p.2) =
        fpsAdd K (fpsMul K (fpsEuler K f) p.1) (fpsMul K f (fpsAdd K (fpsEuler K p.1) p.2))
      rw [fpsEuler_leibniz, fpsMul_add_right]
      funext n
      exact K.add_assoc _ _ _)
    (fpsEuler_leibniz K f p.2)

private def oneFPS (K : CharZeroField) : FPS K :=
  fun n => if n = 0 then K.one else K.zero

private theorem fpsEuler_oneFPS (K : CharZeroField) :
    fpsEuler K (oneFPS K) = fun _ => K.zero := by
  funext n
  unfold fpsEuler oneFPS
  cases n with
  | zero =>
    rw [if_pos rfl]
    change K.mul K.zero K.one = K.zero
    exact k_zero_mul K K.one
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k), k_mul_zero]

private theorem jordan_nilpotent_witness (K : CharZeroField) :
    ∃ (M : FormalGmMod K) (v : M.vec.carrier),
      M.euler.toFun (M.euler.toFun v) = M.vec.zero ∧
      M.euler.toFun v ≠ M.vec.zero := by
  refine ⟨jordanMod K, (fun _ => K.zero, oneFPS K), ?_, ?_⟩
  · apply Prod.ext
    · funext n
      change K.add (fpsEuler K (fpsAdd K (fpsEuler K (fun _ => K.zero)) (oneFPS K)) n)
        (fpsEuler K (oneFPS K) n) = K.zero
      have h0 : fpsEuler K (fun _ => K.zero) = fun _ => K.zero := by
        funext k; exact k_mul_zero K _
      have hadd : fpsAdd K (fun _ => K.zero) (oneFPS K) = oneFPS K := by
        funext k; exact K.zero_add _
      rw [h0, hadd, fpsEuler_oneFPS, K.zero_add]
    · change fpsEuler K (fpsEuler K (oneFPS K)) = fun _ => K.zero
      rw [fpsEuler_oneFPS]
      funext k
      exact k_mul_zero K _
  · intro h
    have h1 := congrFun (congrArg Prod.fst h) 0
    change K.add (K.mul (kIntCast K 0) K.zero) (oneFPS K 0) = K.zero at h1
    rw [k_mul_zero, K.zero_add] at h1
    exact K.one_ne_zero h1

/-- Merge a `(d, v)` eigenvector into a list with pairwise distinct integer weights. -/
private def mergeWeight {K : CharZeroField} (V : KVec K) (d : Int) (v : V.carrier) :
    List (Int × V.carrier) → List (Int × V.carrier)
  | [] => [(d, v)]
  | (d', w) :: rest =>
    if d = d' then (d', V.add v w) :: rest
    else (d', w) :: mergeWeight V d v rest

private theorem mergeWeight_distinct {K : CharZeroField} (V : KVec K) (d : Int) (v : V.carrier) :
    ∀ xs : List (Int × V.carrier),
      PairwiseDistinct (xs.map Prod.fst) →
      PairwiseDistinct ((mergeWeight V d v xs).map Prod.fst)
  | [], _ => ⟨(fun _ h => nomatch h), trivial⟩
  | (d', w) :: rest, ⟨hneq, hrest⟩ => by
    unfold mergeWeight
    by_cases h : d = d'
    · rw [if_pos h]
      exact ⟨hneq, hrest⟩
    · rw [if_neg h]
      refine ⟨?_, mergeWeight_distinct V d v rest hrest⟩
      intro x hx
      have hmem : x = d ∨ x ∈ rest.map Prod.fst := by
        clear hneq hrest
        induction rest with
        | nil =>
          simp only [mergeWeight, List.map_cons, List.map_nil] at hx
          cases hx with
          | head => exact Or.inl rfl
          | tail _ h0 => exact nomatch h0
        | cons r rs ih =>
          unfold mergeWeight at hx
          by_cases hr : d = r.1
          · rw [if_pos hr] at hx
            exact Or.inr hx
          · rw [if_neg hr] at hx
            cases hx with
            | head => exact Or.inr (List.Mem.head _)
            | tail _ ht =>
              cases ih ht with
              | inl heq => exact Or.inl heq
              | inr hm => exact Or.inr (List.Mem.tail _ hm)
      cases hmem with
      | inl heq => subst heq; exact Ne.symm h
      | inr hm => exact hneq x hm

private theorem mergeWeight_eig {K : CharZeroField} (V : KVec K) (E : KLinEndo V)
    (d : Int) (v : V.carrier) (hv : E.toFun v = intSmul V d v) :
    ∀ xs : List (Int × V.carrier),
      (∀ p, p ∈ xs → E.toFun p.2 = intSmul V p.1 p.2) →
      ∀ p, p ∈ mergeWeight V d v xs → E.toFun p.2 = intSmul V p.1 p.2
  | [], _, p, hp => by
    cases hp with
    | head => exact hv
    | tail _ h0 => exact nomatch h0
  | (d', w) :: rest, hxs, p, hp => by
    unfold mergeWeight at hp
    by_cases h : d = d'
    · rw [if_pos h] at hp
      cases hp with
      | head =>
        rw [E.map_add, hv, hxs (d', w) (List.Mem.head rest), h]
        exact (V.smul_add (kIntCast K d') v w).symm
      | tail _ ht => exact hxs p (List.Mem.tail _ ht)
    · rw [if_neg h] at hp
      cases hp with
      | head => exact hxs (d', w) (List.Mem.head rest)
      | tail _ ht =>
        exact mergeWeight_eig V E d v hv rest (fun q hq => hxs q (List.Mem.tail _ hq)) p ht

private theorem mergeWeight_sum {K : CharZeroField} (V : KVec K) (d : Int) (v : V.carrier) :
    ∀ xs : List (Int × V.carrier),
      vecListSum V ((mergeWeight V d v xs).map Prod.snd) =
        V.add v (vecListSum V (xs.map Prod.snd))
  | [] => rfl
  | (d', w) :: rest => by
    unfold mergeWeight
    by_cases h : d = d'
    · rw [if_pos h]
      simp only [List.map_cons, vecListSum, V.add_assoc]
    · rw [if_neg h]
      simp only [List.map_cons, vecListSum]
      rw [mergeWeight_sum V d v rest, ← V.add_assoc, V.add_comm w v, V.add_assoc]

private def coalesceWeights {K : CharZeroField} (V : KVec K) :
    List (Int × V.carrier) → List (Int × V.carrier)
  | [] => []
  | (d, v) :: rest => mergeWeight V d v (coalesceWeights V rest)

private theorem alg_semisimple (K : CharZeroField) (V : KVec K) (E : KLinEndo V) (v : V.carrier)
    (halg : IsAlgWeightSum V E v) (hE2 : E.toFun (E.toFun v) = V.zero) :
    E.toFun v = V.zero := by
  rcases halg with ⟨terms, heig, rfl⟩
  have hcoal : ∀ ts : List (Int × V.carrier),
      (∀ p, p ∈ ts → E.toFun p.2 = intSmul V p.1 p.2) →
      PairwiseDistinct ((coalesceWeights V ts).map Prod.fst) ∧
      (∀ p, p ∈ coalesceWeights V ts → E.toFun p.2 = intSmul V p.1 p.2) ∧
      vecListSum V ((coalesceWeights V ts).map Prod.snd) = vecListSum V (ts.map Prod.snd) := by
    intro ts hts
    induction ts with
    | nil => exact ⟨trivial, (fun _ h => nomatch h), rfl⟩
    | cons p ps ih =>
      rcases ih (fun q hq => hts q (List.Mem.tail _ hq)) with ⟨hd, he, hs⟩
      refine ⟨mergeWeight_distinct V p.1 p.2 _ hd,
              mergeWeight_eig V E p.1 p.2 (hts p (List.Mem.head ps)) _ he, ?_⟩
      change vecListSum V ((mergeWeight V p.1 p.2 (coalesceWeights V ps)).map Prod.snd) =
        V.add p.2 (vecListSum V (ps.map Prod.snd))
      rw [mergeWeight_sum, hs]
  rcases hcoal terms heig with ⟨hdist, hxeig, hxsum⟩
  rw [← hxsum] at hE2 ⊢
  let xs := coalesceWeights V terms
  have hE1 : E.toFun (vecListSum V (xs.map Prod.snd)) =
      vecListSum V (xs.map (fun p => intSmul V p.1 p.2)) := by
    rw [vecListSum_map_endo, List.map_map]
    congr 1
    exact list_map_congr_mem xs (fun p hp => hxeig p hp)
  have hE2' : E.toFun (E.toFun (vecListSum V (xs.map Prod.snd))) =
      vecListSum V (xs.map (fun p => intSmul V p.1 (intSmul V p.1 p.2))) := by
    rw [hE1, vecListSum_map_endo, List.map_map]
    congr 1
    exact list_map_congr_mem xs (fun p hp => by
      change E.toFun (intSmul V p.1 p.2) = intSmul V p.1 (intSmul V p.1 p.2)
      unfold intSmul
      rw [E.map_smul, hxeig p hp]; rfl)
  rw [hE2'] at hE2
  let ys : List (Int × V.carrier) := xs.map (fun p => (p.1, intSmul V p.1 (intSmul V p.1 p.2)))
  have hfst : ys.map Prod.fst = xs.map Prod.fst := by
    rw [List.map_map]; rfl
  have hsnd : ys.map Prod.snd = xs.map (fun p => intSmul V p.1 (intSmul V p.1 p.2)) := by
    rw [List.map_map]; rfl
  have hyeig : ∀ q, q ∈ ys → E.toFun q.2 = intSmul V q.1 q.2 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    unfold intSmul
    rw [E.map_smul, E.map_smul, hxeig p hp]; rfl
  have hy0 := eigenspace_lin_indep K V E ys (hfst ▸ hdist) hyeig (hsnd ▸ hE2)
  rw [hE1]
  exact vecListSum_eq_zero_of_all_zero V (xs.map (fun p => intSmul V p.1 p.2)) (fun x hx => by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have hsq : intSmul V p.1 (intSmul V p.1 p.2) = V.zero :=
      hy0 (p.1, intSmul V p.1 (intSmul V p.1 p.2)) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    by_cases hd0 : p.1 = 0
    · rw [hd0]; exact v_zero_smul V p.2
    · exact v_smul_eq_zero_right V (kIntCast_ne_zero K hd0) hsq)

private theorem part1_proof : Part1Obstructions :=
  ⟨⟨ratField⟩,
   fun K => ⟨twistedEulerMod K, rfl, twistedEuler_no_int_eig K⟩,
   jordan_nilpotent_witness,
   alg_semisimple⟩

/-! ### Section 5: Part 2 Proof (Contracting `𝔾_m`-Action, Recovery & Full Faithfulness) -/

private theorem ndrec_smul {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    {t₁ t₂ : Nat} (h : t₁ = t₂) (c : K.carrier) (x : (M.deg t₁).carrier) :
    (M.deg t₂).smul c (Eq.ndrec (motive := fun t => (M.deg t).carrier) x h) =
      Eq.ndrec (motive := fun t => (M.deg t).carrier) ((M.deg t₁).smul c x) h := by
  subst h; rfl

private theorem ndrec_add {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    {t₁ t₂ : Nat} (h : t₁ = t₂) (x y : (M.deg t₁).carrier) :
    (M.deg t₂).add (Eq.ndrec (motive := fun t => (M.deg t).carrier) x h)
      (Eq.ndrec (motive := fun t => (M.deg t).carrier) y h) =
      Eq.ndrec (motive := fun t => (M.deg t).carrier) ((M.deg t₁).add x y) h := by
  subst h; rfl

private theorem ndrec_zero {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    {t₁ t₂ : Nat} (h : t₁ = t₂) :
    Eq.ndrec (motive := fun t => (M.deg t).carrier) (M.deg t₁).zero h = (M.deg t₂).zero := by
  subst h; rfl

private theorem ndrec_hom {K : CharZeroField} {A : NGradedAlg K} {M N : GmModule A}
    (f : GmHom M N) {t₁ t₂ : Nat} (h : t₁ = t₂) (x : (M.deg t₁).carrier) :
    f.toFun t₂ (Eq.ndrec (motive := fun t => (M.deg t).carrier) x h) =
      Eq.ndrec (motive := fun t => (N.deg t).carrier) (f.toFun t₁ x) h := by
  subst h; rfl

private theorem gm_act_zero_left {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    {n d : Nat} (m : (M.deg d).carrier) :
    M.act (A.deg n).zero m = (M.deg (d + n)).zero := by
  have h : (A.deg n).zero = (A.deg n).smul K.zero (A.deg n).zero := (v_zero_smul _ _).symm
  rw [h, M.act_smul_left, v_zero_smul]

private theorem gm_act_zero_right {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    {n d : Nat} (a : (A.deg n).carrier) :
    M.act a (M.deg d).zero = (M.deg (d + n)).zero := by
  have h : (M.deg d).zero = (M.deg d).smul K.zero (M.deg d).zero := (v_zero_smul _ _).symm
  rw [h, M.act_smul_right, v_zero_smul]

private theorem hatEuler_leibniz (K : CharZeroField) (A : NGradedAlg K) (M : GmModule A)
    (a : HatAlg A) (m : HatMod M) :
    hatEuler M (hatAct M a m) =
      hatAdd M (hatAct M (algEuler A a) m) (hatAct M a (hatEuler M m)) := by
  funext k
  unfold hatEuler hatAct hatAdd intSmul
  rw [vecSum_smul, ← vecSum_add]
  apply vecSum_congr
  intro p hp
  have hpk : p ≤ k := by omega
  rw [dif_pos hpk, dif_pos hpk, dif_pos hpk, ndrec_smul, ndrec_add M (Nat.sub_add_cancel hpk)]
  have hk : (k : Int) = (p : Int) + ((k - p : Nat) : Int) := by omega
  rw [hk, kIntCast_add, (M.deg (k - p + p)).add_smul, ← M.act_smul_left, ← M.act_smul_right]
  rfl

private theorem hatEuler_weight_iff (K : CharZeroField) (A : NGradedAlg K) (M : GmModule A)
    (d : Nat) (m : HatMod M) :
    hatEuler M m = hatSmul M (kIntCast K (d : Int)) m ↔
      ∀ k : Nat, k ≠ d → m k = (M.deg k).zero := by
  constructor
  · intro h k hne
    have hk := congrFun h k
    change (M.deg k).smul (kIntCast K (k : Int)) (m k) =
      (M.deg k).smul (kIntCast K (d : Int)) (m k) at hk
    have hdiff : (M.deg k).smul (kIntCast K ((k : Int) - (d : Int))) (m k) = (M.deg k).zero := by
      rw [kIntCast_sub, (M.deg k).add_smul, v_neg_smul, hk, (M.deg k).add_neg]
    exact v_smul_eq_zero_right (M.deg k) (kIntCast_ne_zero K (by omega)) hdiff
  · intro h
    funext k
    unfold hatEuler hatSmul intSmul
    by_cases hkd : k = d
    · subst hkd; rfl
    · rw [h k hkd, v_smul_zero, v_smul_zero]

private theorem gmHom_zero {K : CharZeroField} {A : NGradedAlg K} {M N : GmModule A}
    (f : GmHom M N) (d : Nat) : f.toFun d (M.deg d).zero = (N.deg d).zero := by
  have h : (M.deg d).zero = (M.deg d).smul K.zero (M.deg d).zero := (v_zero_smul _ _).symm
  rw [h, f.map_smul, v_zero_smul]

private theorem gmHom_vecSum {K : CharZeroField} {A : NGradedAlg K} {M N : GmModule A}
    (f : GmHom M N) (d n : Nat) (g : Nat → (M.deg d).carrier) :
    f.toFun d (vecSum (M.deg d) n g) = vecSum (N.deg d) n (fun i => f.toFun d (g i)) := by
  induction n with
  | zero => exact gmHom_zero f d
  | succ k ih => rw [vecSum, vecSum, f.map_add, ih]

private def jStarHom {K : CharZeroField} {A : NGradedAlg K} {M N : GmModule A}
    (f : GmHom M N) : FormalHom M N where
  toFun := jStarMap f
  map_add := fun m₁ m₂ => funext fun d => f.map_add d (m₁ d) (m₂ d)
  map_smul := fun c m => funext fun d => f.map_smul d c (m d)
  map_act := fun a m => by
    funext k
    unfold jStarMap hatAct
    rw [gmHom_vecSum]
    apply vecSum_congr
    intro p hp
    have hpk : p ≤ k := by omega
    rw [dif_pos hpk, dif_pos hpk, ndrec_hom, f.map_act]
  map_euler := fun m => funext fun d => f.map_smul d (kIntCast K (d : Int)) (m d)
  continuous := fun k _ _ h => by
    unfold jStarMap
    rw [h k (Nat.le_refl k)]

private def singleMod {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    (d : Nat) (v : (M.deg d).carrier) : HatMod M :=
  fun k => if h : d = k then Eq.ndrec (motive := fun t => (M.deg t).carrier) v h else (M.deg k).zero

private def singleAlg {K : CharZeroField} (A : NGradedAlg K)
    (n : Nat) (a : (A.deg n).carrier) : HatAlg A :=
  fun k => if h : n = k then Eq.ndrec (motive := fun t => (A.deg t).carrier) a h else (A.deg k).zero

private theorem singleMod_self {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    (d : Nat) (v : (M.deg d).carrier) : singleMod M d v d = v := by
  unfold singleMod
  rw [dif_pos rfl]

private theorem singleMod_ne {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    (d k : Nat) (v : (M.deg d).carrier) (h : k ≠ d) :
    singleMod M d v k = (M.deg k).zero := by
  unfold singleMod
  rw [dif_neg (Ne.symm h)]

private theorem singleMod_add {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    (d : Nat) (u v : (M.deg d).carrier) :
    singleMod M d ((M.deg d).add u v) = hatAdd M (singleMod M d u) (singleMod M d v) := by
  funext k
  unfold hatAdd
  by_cases h : d = k
  · subst h
    rw [singleMod_self, singleMod_self, singleMod_self]
  · rw [singleMod_ne M d k _ (Ne.symm h), singleMod_ne M d k _ (Ne.symm h),
        singleMod_ne M d k _ (Ne.symm h), (M.deg k).zero_add]

private theorem singleMod_smul {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    (d : Nat) (c : K.carrier) (u : (M.deg d).carrier) :
    singleMod M d ((M.deg d).smul c u) = hatSmul M c (singleMod M d u) := by
  funext k
  unfold hatSmul
  by_cases h : d = k
  · subst h
    rw [singleMod_self, singleMod_self]
  · rw [singleMod_ne M d k _ (Ne.symm h), singleMod_ne M d k _ (Ne.symm h), v_smul_zero]

private theorem singleAlg_act_singleMod {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    (n d : Nat) (a : (A.deg n).carrier) (m : (M.deg d).carrier) :
    hatAct M (singleAlg A n a) (singleMod M d m) = singleMod M (d + n) (M.act a m) := by
  funext k
  unfold hatAct
  by_cases hk : d + n = k
  · subst hk
    rw [singleMod_self]
    have hnlt : n < d + n + 1 := by omega
    rw [vecSum_single (M.deg (d + n)) (d + n + 1) n _ hnlt]
    · have hle : n ≤ d + n := by omega
      rw [dif_pos hle]
      have hsub : d + n - n = d := by omega
      have ha : singleAlg A n a n = a := by unfold singleAlg; rw [dif_pos rfl]
      rw [ha]
      have harg : ∀ (t : Nat) (ht : d = t) (hadd : t + n = d + n),
          Eq.ndrec (motive := fun r => (M.deg r).carrier)
            (M.act a (Eq.ndrec (motive := fun r => (M.deg r).carrier) m ht)) hadd =
          M.act a m := by
        intro t ht hadd
        subst ht
        rfl
      have hmd : singleMod M d m (d + n - n) =
          Eq.ndrec (motive := fun r => (M.deg r).carrier) m hsub.symm := by
        unfold singleMod
        rw [dif_pos hsub.symm]
      rw [hmd]
      exact harg (d + n - n) hsub.symm (Nat.sub_add_cancel hle)
    · intro p hp hne
      have hle : p ≤ d + n := by omega
      rw [dif_pos hle]
      have hap : singleAlg A n a p = (A.deg p).zero := by
        unfold singleAlg; rw [dif_neg (Ne.symm hne)]
      rw [hap, gm_act_zero_left, ndrec_zero]
  · rw [singleMod_ne M (d + n) k _ (Ne.symm hk)]
    rw [vecSum_congr (M.deg k) (k + 1) (g := fun _ => (M.deg k).zero)]
    · exact vecSum_zero (M.deg k) (k + 1)
    · intro p hp
      have hle : p ≤ k := by omega
      rw [dif_pos hle]
      by_cases hpn : n = p
      · subst hpn
        have hkne : k - n ≠ d := by omega
        rw [singleMod_ne M d (k - n) m hkne, gm_act_zero_right, ndrec_zero]
      · have hap : singleAlg A n a p = (A.deg p).zero := by
          unfold singleAlg; rw [dif_neg hpn]
        rw [hap, gm_act_zero_left, ndrec_zero]

private def truncMod {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    (m : HatMod M) : Nat → HatMod M
  | 0 => fun d => (M.deg d).zero
  | r + 1 => hatAdd M (truncMod M m r) (singleMod M r (m r))

private theorem truncMod_eq {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A)
    (m : HatMod M) : ∀ (r d : Nat), d < r → truncMod M m r d = m d
  | 0, _, hd => by omega
  | r + 1, d, hd => by
    unfold truncMod hatAdd
    by_cases hdr : d < r
    · rw [truncMod_eq M m r d hdr, singleMod_ne M r d (m r) (Nat.ne_of_lt hdr), v_add_zero]
    · have hdeq : d = r := by omega
      subst hdeq
      have hzero_ge : ∀ r' d', r' ≤ d' → truncMod M m r' d' = (M.deg d').zero := by
        intro r'
        induction r' with
        | zero => intro d' _; rfl
        | succ j ihj =>
          intro d' hjd
          unfold truncMod hatAdd
          rw [ihj d' (by omega), singleMod_ne M j d' (m j) (by omega), (M.deg d').zero_add]
      rw [hzero_ge d d (Nat.le_refl d), singleMod_self, (M.deg d).zero_add]

private theorem formalHom_zero {K : CharZeroField} {A : NGradedAlg K} {M N : GmModule A}
    (Φ : FormalHom M N) : Φ.toFun (fun d => (M.deg d).zero) = fun d => (N.deg d).zero := by
  have h : (fun d => (M.deg d).zero) = hatSmul M K.zero (fun d => (M.deg d).zero) :=
    funext fun d => (v_zero_smul (M.deg d) _).symm
  rw [h, Φ.map_smul]
  exact funext fun d => v_zero_smul (N.deg d) _

private theorem formalHom_single_offdiag {K : CharZeroField} {A : NGradedAlg K} {M N : GmModule A}
    (Φ : FormalHom M N) (d : Nat) (v : (M.deg d).carrier) (k : Nat) (hne : k ≠ d) :
    Φ.toFun (singleMod M d v) k = (N.deg k).zero := by
  have heig_in : hatEuler M (singleMod M d v) =
      hatSmul M (kIntCast K (d : Int)) (singleMod M d v) :=
    (hatEuler_weight_iff K A M d (singleMod M d v)).mpr (fun j hj => singleMod_ne M d j v hj)
  have heig_out : hatEuler N (Φ.toFun (singleMod M d v)) =
      hatSmul N (kIntCast K (d : Int)) (Φ.toFun (singleMod M d v)) := by
    rw [← Φ.map_euler, heig_in, Φ.map_smul]
  exact (hatEuler_weight_iff K A N d (Φ.toFun (singleMod M d v))).mp heig_out k hne

private theorem formalHom_trunc {K : CharZeroField} {A : NGradedAlg K} {M N : GmModule A}
    (Φ : FormalHom M N) (m : HatMod M) :
    ∀ (r k : Nat), k < r →
      Φ.toFun (truncMod M m r) k = Φ.toFun (singleMod M k (m k)) k
  | 0, _, hk => by omega
  | r + 1, k, hk => by
    unfold truncMod
    rw [Φ.map_add]
    unfold hatAdd
    by_cases hkr : k < r
    · rw [formalHom_trunc Φ m r k hkr,
          formalHom_single_offdiag Φ r (m r) k (Nat.ne_of_lt hkr), v_add_zero]
    · have hkeq : k = r := by omega
      subst hkeq
      have hprev_zero : ∀ j, j ≤ k → Φ.toFun (truncMod M m j) k = (N.deg k).zero := by
        intro j
        induction j with
        | zero =>
          intro _
          exact congrFun (formalHom_zero Φ) k
        | succ t iht =>
          intro htk
          unfold truncMod
          rw [Φ.map_add]
          unfold hatAdd
          rw [iht (by omega), formalHom_single_offdiag Φ t (m t) k (by omega), (N.deg k).zero_add]
      rw [hprev_zero k (Nat.le_refl k), (N.deg k).zero_add]

private theorem formalHom_full (K : CharZeroField) (A : NGradedAlg K) (M N : GmModule A)
    (Φ : FormalHom M N) : ∃ f : GmHom M N, ∀ m d, Φ.toFun m d = jStarMap f m d := by
  let f : GmHom M N := {
    toFun := fun d v => Φ.toFun (singleMod M d v) d
    map_add := fun d u v => by
      rw [singleMod_add, Φ.map_add]; rfl
    map_smul := fun d c u => by
      rw [singleMod_smul, Φ.map_smul]; rfl
    map_act := fun {n d} a m => by
      rw [← singleAlg_act_singleMod, Φ.map_act]
      unfold hatAct
      have hnlt : n < d + n + 1 := by omega
      rw [vecSum_single (N.deg (d + n)) (d + n + 1) n _ hnlt]
      · have hle : n ≤ d + n := by omega
        rw [dif_pos hle]
        have ha : singleAlg A n a n = a := by unfold singleAlg; rw [dif_pos rfl]
        rw [ha]
        have hsub : d + n - n = d := by omega
        have harg : ∀ (t : Nat) (ht : t = d) (hadd : t + n = d + n)
            (w : (N.deg t).carrier),
            w = Eq.ndrec (motive := fun r => (N.deg r).carrier) (Φ.toFun (singleMod M d m) d) ht.symm →
            Eq.ndrec (motive := fun r => (N.deg r).carrier) (N.act a w) hadd =
              N.act a (Φ.toFun (singleMod M d m) d) := by
          intro t ht hadd w hw
          subst ht
          rw [hw]
        apply harg (d + n - n) hsub (Nat.sub_add_cancel hle)
        revert hsub
        generalize d + n - n = t
        intro ht
        subst ht
        rfl
      · intro p hp hne
        have hle : p ≤ d + n := by omega
        rw [dif_pos hle]
        have hap : singleAlg A n a p = (A.deg p).zero := by
          unfold singleAlg; rw [dif_neg (Ne.symm hne)]
        rw [hap, gm_act_zero_left, ndrec_zero]
  }
  refine ⟨f, fun m d => ?_⟩
  have hcont := Φ.continuous d m (truncMod M m (d + 1))
    (fun k hk => (truncMod_eq M m (d + 1) k (by omega)).symm)
  rw [hcont, formalHom_trunc Φ m (d + 1) d (Nat.lt_succ_self d)]
  rfl

private theorem part2_proof : Part2ContractingEquivalence :=
  ⟨eigenspace_lin_indep,
   hatEuler_leibniz,
   hatEuler_weight_iff,
   fun _ _ _ _ f => ⟨jStarHom f, fun _ _ => rfl⟩,
   fun _ _ M _ f g h d v => by
     have h1 := h (singleMod M d v) d
     unfold jStarMap at h1
     rw [singleMod_self] at h1
     exact h1,
   formalHom_full⟩

/-! ### Section 6: Part 3 Proof (Positive-Weight Discreteness vs. Hyperbolic Counterexample) -/

private theorem ideal_power_vanish (K : CharZeroField) (A : NGradedAlg K) (M : GmModule A)
    (r : Nat) (m : HatMod M) (hm : InIdealPowerMod M r m) :
    ∀ d : Nat, d < r → m d = (M.deg d).zero := by
  induction hm with
  | base _ =>
    intro d hd; omega
  | zero _ =>
    intro _ _; rfl
  | add _ _ ih1 ih2 =>
    intro d hd
    unfold hatAdd
    rw [ih1 d hd, ih2 d hd, (M.deg d).zero_add]
  | @step r' a _ ha _ ih =>
    intro d hd
    unfold hatAct
    rw [vecSum_congr (M.deg d) (d + 1) (g := fun _ => (M.deg d).zero)]
    · exact vecSum_zero (M.deg d) (d + 1)
    · intro p hp
      have hle : p ≤ d := by omega
      rw [dif_pos hle]
      cases p with
      | zero =>
        rw [ha, gm_act_zero_left]
        exact ndrec_zero M (Nat.sub_add_cancel hle)
      | succ p' =>
        have hlt : d - (p' + 1) < r' := by omega
        rw [ih (d - (p' + 1)) hlt, gm_act_zero_right]
        exact ndrec_zero M (Nat.sub_add_cancel hle)

private theorem hypEuler_leibniz (K : CharZeroField) (f g : BiFPS K) :
    hypEuler K (biMul K f g) =
      biAdd K (biMul K (hypEuler K f) g) (biMul K f (hypEuler K g)) := by
  funext i j
  unfold hypEuler biMul biAdd
  rw [kSum_mul_left, ← kSum_add]
  apply kSum_congr
  intro a ha
  rw [kSum_mul_left, ← kSum_add]
  apply kSum_congr
  intro b hb
  have hij : ((i : Int) - (j : Int)) =
      ((a : Int) - (b : Int)) + (((i - a : Nat) : Int) - ((j - b : Nat) : Int)) := by omega
  rw [hij, kIntCast_add, k_right_distrib]
  congr 1
  · rw [← K.mul_assoc]
  · rw [← K.mul_assoc, K.mul_comm (kIntCast K _) (f a b), K.mul_assoc]

private theorem hyperbolic_nondiscrete (K : CharZeroField) (m : Nat) :
    ∃ u : BiFPS K,
      IsBiPoly K u ∧
      u m m ≠ K.zero ∧
      (∀ i j, hypEuler K u i j = K.zero) ∧
      (∀ i j, i + j < 2 * m → u i j = K.zero) := by
  let u : BiFPS K := fun i j => if i = m ∧ j = m then K.one else K.zero
  refine ⟨u, ⟨m + 1, fun i j hij => ?_⟩, ?_, ?_, ?_⟩
  · have hne : ¬ (i = m ∧ j = m) := by omega
    exact if_neg hne
  · change (if m = m ∧ m = m then K.one else K.zero) ≠ K.zero
    rw [if_pos ⟨rfl, rfl⟩]
    exact K.one_ne_zero
  · intro i j
    unfold hypEuler
    by_cases h : i = m ∧ j = m
    · rcases h with ⟨hi, hj⟩
      rw [hi, hj, Int.sub_self, kIntCast_zero, k_zero_mul]
    · change K.mul _ (if i = m ∧ j = m then K.one else K.zero) = K.zero
      rw [if_neg h, k_mul_zero]
  · intro i j hij
    have hne : ¬ (i = m ∧ j = m) := by omega
    exact if_neg hne

private def hypGeomSeries (K : CharZeroField) : BiFPS K :=
  fun i j => if i = j then K.one else K.zero

private def oneMinusXY (K : CharZeroField) : BiFPS K :=
  fun i j =>
    if i = 0 ∧ j = 0 then K.one
    else if i = 1 ∧ j = 1 then K.neg K.one
    else K.zero

private theorem biMul_oneMinusXY_geom (K : CharZeroField) (i j : Nat) :
    biMul K (oneMinusXY K) (hypGeomSeries K) i j = biOne K i j := by
  unfold biMul oneMinusXY hypGeomSeries biOne
  have hinner0 :
      kSum K (j + 1) (fun b =>
        K.mul (if 0 = 0 ∧ b = 0 then K.one else if 0 = 1 ∧ b = 1 then K.neg K.one else K.zero)
          (if i - 0 = j - b then K.one else K.zero)) =
      (if i = j then K.one else K.zero) := by
    rw [kSum_single K (j + 1) 0 _ (Nat.succ_pos j)]
    · rw [if_pos ⟨rfl, rfl⟩, K.one_mul, Nat.sub_zero, Nat.sub_zero]
    · intro b _ hb
      have h1 : ¬ (0 = 0 ∧ b = 0) := fun h => hb h.2
      have h2 : ¬ (0 = 1 ∧ b = 1) := by omega
      rw [if_neg h1, if_neg h2, k_zero_mul]
  cases i with
  | zero =>
    change K.add K.zero (kSum K (j + 1) (fun b =>
      K.mul (if 0 = 0 ∧ b = 0 then K.one else if 0 = 1 ∧ b = 1 then K.neg K.one else K.zero)
        (if 0 - 0 = j - b then K.one else K.zero))) = _
    rw [K.zero_add, hinner0]
    cases j with
    | zero => rw [if_pos rfl, if_pos ⟨rfl, rfl⟩]
    | succ j' =>
      rw [if_neg (Nat.succ_ne_zero j').symm, if_neg (fun h => Nat.succ_ne_zero j' h.2)]
  | succ i' =>
    have hinner1 :
        kSum K (j + 1) (fun b =>
          K.mul (if 1 = 0 ∧ b = 0 then K.one else if 1 = 1 ∧ b = 1 then K.neg K.one else K.zero)
            (if i' + 1 - 1 = j - b then K.one else K.zero)) =
        (if i' + 1 = j then K.neg K.one else K.zero) := by
      cases j with
      | zero =>
        change K.add K.zero
          (K.mul (if 1 = 0 ∧ 0 = 0 then K.one else if 1 = 1 ∧ 0 = 1 then K.neg K.one else K.zero)
            (if i' + 1 - 1 = 0 - 0 then K.one else K.zero)) =
          (if i' + 1 = 0 then K.neg K.one else K.zero)
        have h10 : ¬ (1 = 0 ∧ 0 = 0) := by omega
        have h11 : ¬ (1 = 1 ∧ 0 = 1) := by omega
        have hi0 : ¬ (i' + 1 = 0) := Nat.succ_ne_zero i'
        rw [K.zero_add, if_neg h10, if_neg h11, k_zero_mul, if_neg hi0]
      | succ j' =>
        rw [kSum_single K (j' + 2) 1 _ (by omega)]
        · rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩, Nat.add_sub_cancel, Nat.add_sub_cancel]
          by_cases heq : i' = j'
          · subst heq
            rw [if_pos rfl, if_pos rfl, k_mul_one]
          · have heq2 : i' + 1 ≠ j' + 1 := by omega
            rw [if_neg heq, if_neg heq2, k_mul_zero]
        · intro b _ hb
          have h1 : ¬ (1 = 0 ∧ b = 0) := by omega
          have h2 : ¬ (1 = 1 ∧ b = 1) := fun h => hb h.2
          rw [if_neg h1, if_neg h2, k_zero_mul]
    have houter :
        ∀ n, 2 ≤ n →
          kSum K n (fun a =>
            kSum K (j + 1) (fun b =>
              K.mul (if a = 0 ∧ b = 0 then K.one else if a = 1 ∧ b = 1 then K.neg K.one else K.zero)
                (if i' + 1 - a = j - b then K.one else K.zero))) =
          K.add (if i' + 1 = j then K.one else K.zero)
            (if i' + 1 = j then K.neg K.one else K.zero) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 1
        · subst hm
          change K.add (K.add K.zero (kSum K (j + 1) (fun b =>
            K.mul (if 0 = 0 ∧ b = 0 then K.one else if 0 = 1 ∧ b = 1 then K.neg K.one else K.zero)
              (if i' + 1 - 0 = j - b then K.one else K.zero))))
            (kSum K (j + 1) (fun b =>
              K.mul (if 1 = 0 ∧ b = 0 then K.one else if 1 = 1 ∧ b = 1 then K.neg K.one else K.zero)
                (if i' + 1 - 1 = j - b then K.one else K.zero))) = _
          rw [K.zero_add, hinner0, hinner1]
        · have hm2 : 2 ≤ m := by omega
          rw [kSum, ih hm2]
          have hmz :
              kSum K (j + 1) (fun b =>
                K.mul (if m = 0 ∧ b = 0 then K.one else if m = 1 ∧ b = 1 then K.neg K.one else K.zero)
                  (if i' + 1 - m = j - b then K.one else K.zero)) = K.zero := by
            rw [kSum_congr K (j + 1) (g := fun _ => K.zero)]
            · exact kSum_zero K (j + 1)
            · intro b _
              have h1 : ¬ (m = 0 ∧ b = 0) := by omega
              have h2 : ¬ (m = 1 ∧ b = 1) := by omega
              rw [if_neg h1, if_neg h2, k_zero_mul]
          rw [hmz, k_add_zero]
    rw [houter (i' + 2) (by omega)]
    have hi0 : ¬ (i' + 1 = 0 ∧ j = 0) := fun h => Nat.succ_ne_zero i' h.1
    rw [if_neg hi0]
    by_cases hij : i' + 1 = j
    · rw [if_pos hij, if_pos hij, K.add_neg]
    · rw [if_neg hij, if_neg hij, K.zero_add]

private theorem biMul_comm (K : CharZeroField) (f g : BiFPS K) (i j : Nat) :
    biMul K f g i j = biMul K g f i j := by
  have kSum_rev : ∀ (n : Nat) (h : Nat → K.carrier),
      kSum K (n + 1) (fun a => h (n - a)) = kSum K (n + 1) h := by
    intro n
    induction n with
    | zero => intro h; rfl
    | succ m ih =>
      intro h
      have hL : kSum K (m + 2) (fun a => h (m + 1 - a)) =
          K.add (h (m + 1)) (kSum K (m + 1) (fun a => h (m - a))) := by
        have hstep : ∀ k (t : Nat → K.carrier),
            kSum K (k + 1) t = K.add (t 0) (kSum K k (fun a => t (a + 1))) := by
          intro k
          induction k with
          | zero => intro t; simp only [kSum, K.zero_add, k_add_zero]
          | succ r ihr =>
            intro t
            rw [kSum, ihr t, K.add_assoc]
            rfl
        rw [hstep (m + 1) (fun a => h (m + 1 - a)), Nat.sub_zero]
        congr 1
        apply kSum_congr
        intro a _
        have : m + 1 - (a + 1) = m - a := by omega
        rw [this]
      rw [hL, ih h, K.add_comm]
      rfl
  unfold biMul
  rw [← kSum_rev i (fun a => kSum K (j + 1) (fun b => K.mul (g a b) (f (i - a) (j - b))))]
  apply kSum_congr
  intro a ha
  rw [← kSum_rev j (fun b => K.mul (g (i - a) b) (f (i - (i - a)) (j - b)))]
  apply kSum_congr
  intro b hb
  have hai : i - (i - a) = a := by omega
  have hbj : j - (j - b) = b := by omega
  rw [hai, hbj, K.mul_comm]

private theorem hyperbolic_failure (K : CharZeroField) :
    ∃ (s invS : BiFPS K),
      (∀ i j, hypEuler K s i j = K.zero) ∧
      (∀ i j, hypEuler K invS i j = K.zero) ∧
      (∀ i j, biMul K invS s i j = biOne K i j) ∧
      (∀ i j, biMul K s invS i j = biOne K i j) ∧
      ¬ IsBiPoly K s := by
  refine ⟨hypGeomSeries K, oneMinusXY K, ?_, ?_, biMul_oneMinusXY_geom K, ?_, ?_⟩
  · intro i j
    unfold hypEuler hypGeomSeries
    by_cases h : i = j
    · subst h
      have h0 : (i : Int) - (i : Int) = 0 := by omega
      rw [h0, kIntCast_zero, k_zero_mul]
    · rw [if_neg h, k_mul_zero]
  · intro i j
    unfold hypEuler oneMinusXY
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      have hz : ((0 : Nat) : Int) - ((0 : Nat) : Int) = 0 := rfl
      rw [hz, kIntCast_zero, k_zero_mul]
    · rw [if_neg h0]
      by_cases h1 : i = 1 ∧ j = 1
      · rcases h1 with ⟨rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl⟩]
        have hz : ((1 : Nat) : Int) - ((1 : Nat) : Int) = 0 := rfl
        rw [hz, kIntCast_zero, k_zero_mul]
      · rw [if_neg h1, k_mul_zero]
  · intro i j
    rw [biMul_comm]
    exact biMul_oneMinusXY_geom K i j
  · intro hpoly
    rcases hpoly with ⟨N, hN⟩
    have hNN := hN N N (Or.inl (Nat.le_refl N))
    unfold hypGeomSeries at hNN
    rw [if_pos rfl] at hNN
    exact K.one_ne_zero hNN

private theorem part3_proof : Part3DiscretenessAndHyperbolicFailure :=
  ⟨ideal_power_vanish,
   hypEuler_leibniz,
   hyperbolic_nondiscrete,
   hyperbolic_failure⟩

end OMA.P_mo_14805

theorem OMA.solution : type_of% @OMA.S_mo_14805.main :=
  ⟨OMA.P_mo_14805.part1_proof,
   OMA.P_mo_14805.part2_proof,
   OMA.P_mo_14805.part3_proof⟩
