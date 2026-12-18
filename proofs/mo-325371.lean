import OMAStatements.S_mo_325371

/-!
# Proof of MathOverflow 325371: Core of the Jordan Quiver Variety

Complete, first-principles proof of the central fiber theorem for Jordan quiver varieties.
-/

open OMA.S_mo_325371

/-! ## Section 1: Field Arithmetic and `finSum` Algebra -/

private theorem add_zero (K : FieldData) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem neg_add (K : FieldData) (a : K.carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem add_left_cancel (K : FieldData) {a b c : K.carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem add_right_cancel (K : FieldData) {a b c : K.carrier}
    (h : K.add a c = K.add b c) : a = b := by
  rw [K.add_comm a c, K.add_comm b c] at h
  exact add_left_cancel K h

private theorem eq_neg_of_add_eq_zero (K : FieldData) {a b : K.carrier}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply add_left_cancel K (a := a)
  rw [h, K.add_neg]

private theorem eq_of_add_neg_eq_zero (K : FieldData) {a b : K.carrier}
    (h : K.add a (K.neg b) = K.zero) : a = b := by
  apply add_right_cancel K (c := K.neg b)
  rw [h, K.add_neg]

private theorem neg_zero (K : FieldData) : K.neg K.zero = K.zero := by
  symm
  exact eq_neg_of_add_eq_zero K (K.zero_add K.zero)

private theorem neg_add_rev (K : FieldData) (a b : K.carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply eq_neg_of_add_eq_zero K
  calc
    K.add (K.add a b) (K.add (K.neg a) (K.neg b))
        = K.add a (K.add b (K.add (K.neg a) (K.neg b))) := K.add_assoc _ _ _
    _ = K.add a (K.add (K.neg a) (K.add b (K.neg b))) := by
          rw [← K.add_assoc b, K.add_comm b (K.neg a), K.add_assoc]
    _ = K.add a (K.add (K.neg a) K.zero) := by rw [K.add_neg]
    _ = K.add a (K.neg a) := by rw [add_zero]
    _ = K.zero := K.add_neg a

private theorem mul_one (K : FieldData) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem mul_comm_left (K : FieldData) (a b c : K.carrier) :
    K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

private theorem right_distrib (K : FieldData) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem mul_zero (K : FieldData) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, add_zero]
  exact add_left_cancel K h

private theorem zero_mul (K : FieldData) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

private theorem mul_neg (K : FieldData) (a b : K.carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply eq_neg_of_add_eq_zero K
  rw [← K.left_distrib, K.add_neg, mul_zero]

private theorem neg_mul (K : FieldData) (a b : K.carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, mul_neg, K.mul_comm]

private theorem inv_mul (K : FieldData) {a : K.carrier} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv a ha]

private theorem ne_zero_of_mul_eq_one_left (K : FieldData) {a b : K.carrier}
    (h : K.mul a b = K.one) : a ≠ K.zero := by
  intro ha
  rw [ha, zero_mul] at h
  exact K.zero_ne_one h

private theorem eq_zero_of_mul_eq_zero_left (K : FieldData) {a b : K.carrier}
    (ha : a ≠ K.zero) (h : K.mul a b = K.zero) : b = K.zero := by
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, inv_mul K ha, K.one_mul, mul_zero] at h1
  exact h1

private theorem finSum_congr (K : FieldData) {n : Nat} {f g : Fin n → K.carrier}
    (h : ∀ i, f i = g i) : finSum K n f = finSum K n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_zero (K : FieldData) (n : Nat) :
    finSum K n (fun _ => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih, K.zero_add]

private theorem finSum_add (K : FieldData) (n : Nat) (f g : Fin n → K.carrier) :
    finSum K n (fun i => K.add (f i) (g i)) = K.add (finSum K n f) (finSum K n g) := by
  induction n with
  | zero =>
      simp only [finSum]
      rw [K.zero_add]
  | succ n ih =>
      simp only [finSum]
      rw [ih]
      calc
        K.add (K.add (finSum K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (finSum K n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
              (K.add (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩))
            = K.add (finSum K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (K.add (finSum K n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                  (K.add (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩))) := K.add_assoc _ _ _
        _ = K.add (finSum K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (K.add (f ⟨n, Nat.lt_succ_self n⟩)
                  (K.add (finSum K n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (g ⟨n, Nat.lt_succ_self n⟩))) := by
              rw [← K.add_assoc (finSum K n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
                  K.add_comm (finSum K n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                             (f ⟨n, Nat.lt_succ_self n⟩),
                  K.add_assoc]
        _ = K.add (K.add (finSum K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (f ⟨n, Nat.lt_succ_self n⟩))
                  (K.add (finSum K n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (g ⟨n, Nat.lt_succ_self n⟩)) := (K.add_assoc _ _ _).symm

private theorem finSum_neg (K : FieldData) (n : Nat) (f : Fin n → K.carrier) :
    finSum K n (fun i => K.neg (f i)) = K.neg (finSum K n f) := by
  induction n with
  | zero =>
      simp only [finSum]
      exact (neg_zero K).symm
  | succ n ih =>
      simp only [finSum]
      rw [ih, neg_add_rev]

private theorem finSum_mul_left (K : FieldData) (n : Nat) (c : K.carrier) (f : Fin n → K.carrier) :
    K.mul c (finSum K n f) = finSum K n (fun i => K.mul c (f i)) := by
  induction n with
  | zero =>
      simp only [finSum]
      exact mul_zero K c
  | succ n ih =>
      simp only [finSum]
      rw [K.left_distrib, ih]

private theorem finSum_mul_right (K : FieldData) (n : Nat) (f : Fin n → K.carrier) (c : K.carrier) :
    K.mul (finSum K n f) c = finSum K n (fun i => K.mul (f i) c) := by
  rw [K.mul_comm, finSum_mul_left]
  exact finSum_congr K (fun i => K.mul_comm c (f i))

private theorem finSum_swap (K : FieldData) (m n : Nat) (f : Fin m → Fin n → K.carrier) :
    finSum K m (fun i => finSum K n (fun j => f i j)) =
    finSum K n (fun j => finSum K m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [finSum]
      exact (finSum_zero K n).symm
  | succ m ih =>
      simp only [finSum]
      rw [ih, ← finSum_add]

private theorem finSum_single (K : FieldData) {n : Nat} (f : Fin n → K.carrier) (k : Fin n)
    (h : ∀ i : Fin n, i.val ≠ k.val → f i = K.zero) :
    finSum K n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finSum]
      by_cases hk : k.val = n
      · have hzero : finSum K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = K.zero := by
          rw [finSum_congr K (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (by dsimp; omega))]
          exact finSum_zero K n
        rw [hzero, K.zero_add]
        have hkeq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k := Fin.ext hk.symm
        rw [hkeq]
      · have hklt : k.val < n := by omega
        have hlast : f ⟨n, Nat.lt_succ_self n⟩ = K.zero := h ⟨n, Nat.lt_succ_self n⟩ (by dsimp; omega)
        rw [hlast, add_zero]
        exact ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hklt⟩
          (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)

private theorem finSum_split_last (K : FieldData) {n : Nat} (hn : 1 ≤ n) (f : Fin n → K.carrier) :
    finSum K n f =
    K.add (finSum K (n - 1) (fun i => f ⟨i.val, by omega⟩)) (f ⟨n - 1, by omega⟩) := by
  cases n with
  | zero => omega
  | succ m => rfl

private theorem finSum_eq_of_prefix (K : FieldData) {n m : Nat} (hm : m ≤ n)
    (f : Fin n → K.carrier) (hzero : ∀ i : Fin n, m ≤ i.val → f i = K.zero) :
    finSum K n f = finSum K m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) := by
  induction n with
  | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      rfl
  | succ n ih =>
      by_cases hmeq : m = n + 1
      · subst hmeq
        exact finSum_congr K (fun _ => rfl)
      · have hmle : m ≤ n := by omega
        simp only [finSum]
        have hlast : f ⟨n, Nat.lt_succ_self n⟩ = K.zero := hzero ⟨n, Nat.lt_succ_self n⟩ hmle
        rw [hlast, add_zero]
        exact ih hmle (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i hi => hzero ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)

private theorem finSum_reverse (K : FieldData) (n : Nat) (f : Fin n → K.carrier) :
    finSum K n (fun i => f ⟨n - 1 - i.val, by omega⟩) = finSum K n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero =>
          simp only [finSum]
      | succ m =>
          -- Pull off index 0 from LHS and index (m+1) from RHS
          have hlhs : ∀ (k : Nat) (g : Fin (k + 1) → K.carrier),
              finSum K (k + 1) g =
              K.add (g ⟨0, Nat.zero_lt_succ k⟩)
                    (finSum K k (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
            intro k
            induction k with
            | zero =>
                intro g
                simp only [finSum, K.zero_add, add_zero]
            | succ k ihk =>
                intro g
                change K.add (finSum K (k + 1) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                             (g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = _
                rw [ihk (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), K.add_assoc]
                rfl
          rw [hlhs (m + 1) (fun i => f ⟨m + 1 + 1 - 1 - i.val, by omega⟩)]
          have h0 : (⟨m + 1 + 1 - 1 - 0, by omega⟩ : Fin (m + 2)) = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
            Fin.ext rfl
          rw [h0]
          have htail :
              finSum K (m + 1) (fun i => f ⟨m + 1 + 1 - 1 - (i.val + 1), by omega⟩) =
              finSum K (m + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
            have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            rw [← h1]
            exact finSum_congr K (fun i => congrArg f (Fin.ext (by dsimp; omega)))
          rw [htail, K.add_comm]
          rfl

private theorem finSum_cast (K : FieldData) {m n : Nat} (h : m = n) (f : Fin m → K.carrier) :
    finSum K m f = finSum K n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h
  rfl

private theorem finSum_two (K : FieldData) (f : Fin 2 → K.carrier) :
    finSum K 2 f = K.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
  simp only [finSum, K.zero_add]

private theorem fin2_forall {P : Fin 2 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) : ∀ i : Fin 2, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | _ + 2, h => omega

private theorem fin2_forall2 {P : Fin 2 → Fin 2 → Prop}
    (h00 : P ⟨0, by omega⟩ ⟨0, by omega⟩) (h01 : P ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h10 : P ⟨1, by omega⟩ ⟨0, by omega⟩) (h11 : P ⟨1, by omega⟩ ⟨1, by omega⟩) :
    ∀ a b : Fin 2, P a b :=
  fin2_forall (fin2_forall h00 h01) (fin2_forall h10 h11)

private theorem fin2_fin1_forall {P : Fin 2 → Fin 1 → Prop}
    (h00 : P ⟨0, by omega⟩ ⟨0, Nat.zero_lt_one⟩)
    (h10 : P ⟨1, by omega⟩ ⟨0, Nat.zero_lt_one⟩) :
    ∀ (a : Fin 2) (b : Fin 1), P a b := by
  intro a ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact fin2_forall (P := fun x => P x ⟨0, Nat.zero_lt_one⟩) h00 h10 a
  | _ + 1, h => omega

private theorem two_le_sq {n : Nat} (hn : 2 ≤ n) : 2 ≤ n * n := by
  have h1 : 2 * 2 ≤ n * n := Nat.mul_le_mul hn hn
  omega

private theorem pair_lt_sq {n a b : Nat} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have ha1 : a + 1 ≤ n := ha
  calc
    a * n + b < a * n + n := Nat.add_lt_add_left hb _
    _ = (a + 1) * n := by rw [Nat.succ_mul]
    _ ≤ n * n := Nat.mul_le_mul_right n ha1

private theorem pair_lt_sq_sub_one {n a b : Nat} (hn : 2 ≤ n) (ha : a < n) (hb : b < n)
    (hnl : ¬ (a = n - 1 ∧ b = n - 1)) : a * n + b < n * n - 1 := by
  have hlt := pair_lt_sq ha hb
  have hne : a * n + b ≠ n * n - 1 := by
    intro heq
    have hnn : 2 ≤ n * n := two_le_sq hn
    by_cases ha1 : a = n - 1
    · have hb1 : b ≠ n - 1 := fun h => hnl ⟨ha1, h⟩
      have hb2 : b + 1 ≤ n - 1 := by omega
      have hcalc : (n - 1) * n + (n - 1) = n * n - 1 := by
        cases n with
        | zero => omega
        | succ n' =>
            simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.succ_mul]
            omega
      rw [ha1] at heq
      omega
    · have ha2 : a + 1 ≤ n - 1 := by omega
      have h1 : a * n + b < (a + 1) * n := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left hb _
      have h2 : (a + 1) * n ≤ (n - 1) * n := Nat.mul_le_mul_right n ha2
      have h3 : (n - 1) * n + n = n * n := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega
  omega

private theorem diag_lt_sq_sub_one {n t : Nat} (hn : 2 ≤ n) (ht : t < n - 1) :
    t * n + t < n * n - 1 :=
  pair_lt_sq_sub_one hn (by omega) (by omega) (by omega)

/-! ## Section 2: Matrix and Vector Algebra -/

private theorem matAdd_zero (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matAdd K A (matZero K m n) = A := by
  funext a b
  exact add_zero K (A a b)

private theorem matNeg_zero (K : FieldData) (m n : Nat) :
    matNeg K (matZero K m n) = matZero K m n := by
  funext _ _
  exact neg_zero K

private theorem matMul_zero (K : FieldData) {l m n : Nat} (A : Mat K l m) :
    matMul K A (matZero K m n) = matZero K l n := by
  funext a c
  simp only [matMul, matZero]
  rw [finSum_congr K (fun b => mul_zero K (A a b))]
  exact finSum_zero K m

private theorem zero_matMul (K : FieldData) {l m n : Nat} (B : Mat K m n) :
    matMul K (matZero K l m) B = matZero K l n := by
  funext a c
  simp only [matMul, matZero]
  rw [finSum_congr K (fun b => zero_mul K (B b c))]
  exact finSum_zero K m

private theorem matMul_id (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matMul K A (matId K n) = A := by
  funext a c
  simp only [matMul, matId]
  rw [finSum_single K (fun b => K.mul (A a b) (if b.val = c.val then K.one else K.zero)) c]
  · simp only [if_true]
    exact mul_one K (A a c)
  · intro b hb
    simp only [if_neg hb]
    exact mul_zero K (A a b)

private theorem id_matMul (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matMul K (matId K m) A = A := by
  funext a c
  simp only [matMul, matId]
  rw [finSum_single K (fun b => K.mul (if a.val = b.val then K.one else K.zero) (A b c)) a]
  · simp only [if_true]
    exact K.one_mul (A a c)
  · intro b hb
    have hne : a.val ≠ b.val := Ne.symm hb
    simp only [if_neg hne]
    exact zero_mul K (A b c)

private theorem matMul_assoc (K : FieldData) {l m n p : Nat}
    (A : Mat K l m) (B : Mat K m n) (C : Mat K n p) :
    matMul K (matMul K A B) C = matMul K A (matMul K B C) := by
  funext a d
  simp only [matMul]
  calc
    finSum K n (fun c => K.mul (finSum K m (fun b => K.mul (A a b) (B b c))) (C c d))
        = finSum K n (fun c => finSum K m (fun b => K.mul (K.mul (A a b) (B b c)) (C c d))) :=
          finSum_congr K (fun c => finSum_mul_right K m _ (C c d))
    _ = finSum K m (fun b => finSum K n (fun c => K.mul (K.mul (A a b) (B b c)) (C c d))) :=
          finSum_swap K n m _
    _ = finSum K m (fun b => finSum K n (fun c => K.mul (A a b) (K.mul (B b c) (C c d)))) :=
          finSum_congr K (fun b => finSum_congr K (fun c => K.mul_assoc _ _ _))
    _ = finSum K m (fun b => K.mul (A a b) (finSum K n (fun c => K.mul (B b c) (C c d)))) :=
          finSum_congr K (fun b => (finSum_mul_left K n (A a b) _).symm)

private theorem matMul_add (K : FieldData) {l m n : Nat}
    (A : Mat K l m) (B C : Mat K m n) :
    matMul K A (matAdd K B C) = matAdd K (matMul K A B) (matMul K A C) := by
  funext a c
  simp only [matMul, matAdd]
  rw [finSum_congr K (fun b => K.left_distrib (A a b) (B b c) (C b c)), finSum_add]

private theorem add_matMul (K : FieldData) {l m n : Nat}
    (A B : Mat K l m) (C : Mat K m n) :
    matMul K (matAdd K A B) C = matAdd K (matMul K A C) (matMul K B C) := by
  funext a c
  simp only [matMul, matAdd]
  rw [finSum_congr K (fun b => right_distrib K (A a b) (B a b) (C b c)), finSum_add]

private theorem matMul_neg (K : FieldData) {l m n : Nat}
    (A : Mat K l m) (B : Mat K m n) :
    matMul K A (matNeg K B) = matNeg K (matMul K A B) := by
  funext a c
  simp only [matMul, matNeg]
  rw [finSum_congr K (fun b => mul_neg K (A a b) (B b c)), finSum_neg]

private theorem neg_matMul (K : FieldData) {l m n : Nat}
    (A : Mat K l m) (B : Mat K m n) :
    matMul K (matNeg K A) B = matNeg K (matMul K A B) := by
  funext a c
  simp only [matMul, matNeg]
  rw [finSum_congr K (fun b => neg_mul K (A a b) (B b c)), finSum_neg]

private theorem matMul_smul (K : FieldData) {l m n : Nat} (c : K.carrier)
    (A : Mat K l m) (B : Mat K m n) :
    matMul K A (matSmul K c B) = matSmul K c (matMul K A B) := by
  funext a d
  simp only [matMul, matSmul]
  rw [finSum_mul_left]
  exact finSum_congr K (fun b => by
    rw [← K.mul_assoc, K.mul_comm (A a b) c, K.mul_assoc])

private theorem smul_matMul (K : FieldData) {l m n : Nat} (c : K.carrier)
    (A : Mat K l m) (B : Mat K m n) :
    matMul K (matSmul K c A) B = matSmul K c (matMul K A B) := by
  funext a d
  simp only [matMul, matSmul]
  rw [finSum_mul_left]
  exact finSum_congr K (fun b => K.mul_assoc c (A a b) (B b d))

private theorem matComm_zero_left (K : FieldData) {n : Nat} (B : Mat K n n) :
    matComm K (matZero K n n) B = matZero K n n := by
  simp only [matComm, zero_matMul, matMul_zero, matNeg_zero, matAdd_zero]

private theorem matComm_zero_right (K : FieldData) {n : Nat} (A : Mat K n n) :
    matComm K A (matZero K n n) = matZero K n n := by
  simp only [matComm, matMul_zero, zero_matMul, matNeg_zero, matAdd_zero]

private theorem matComm_eq_zero_of_comm (K : FieldData) {n : Nat} {A B : Mat K n n}
    (h : matMul K A B = matMul K B A) : matComm K A B = matZero K n n := by
  funext a b
  simp only [matComm, matAdd, matNeg, matZero]
  rw [h]
  exact K.add_neg _

private theorem matTrace_zero (K : FieldData) (n : Nat) :
    matTrace K (matZero K n n) = K.zero :=
  finSum_zero K n

private theorem matTrace_mul_comm (K : FieldData) {m n : Nat}
    (A : Mat K m n) (B : Mat K n m) :
    matTrace K (matMul K A B) = matTrace K (matMul K B A) := by
  simp only [matTrace, matMul]
  rw [finSum_swap]
  exact finSum_congr K (fun b => finSum_congr K (fun a => K.mul_comm (A a b) (B b a)))

private theorem matVec_zero (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matVec K A (fun _ => K.zero) = fun _ => K.zero := by
  funext a
  simp only [matVec]
  rw [finSum_congr K (fun b => mul_zero K (A a b))]
  exact finSum_zero K n

private theorem zero_matVec (K : FieldData) {m n : Nat} (v : Fin n → K.carrier) :
    matVec K (matZero K m n) v = fun _ => K.zero := by
  funext a
  simp only [matVec, matZero]
  rw [finSum_congr K (fun b => zero_mul K (v b))]
  exact finSum_zero K n

private theorem matVec_add (K : FieldData) {m n : Nat} (A : Mat K m n)
    (u v : Fin n → K.carrier) :
    matVec K A (fun b => K.add (u b) (v b)) =
    fun a => K.add (matVec K A u a) (matVec K A v a) := by
  funext a
  simp only [matVec]
  rw [finSum_congr K (fun b => K.left_distrib (A a b) (u b) (v b)), finSum_add]

private theorem matVec_smul (K : FieldData) {m n : Nat} (A : Mat K m n)
    (c : K.carrier) (v : Fin n → K.carrier) :
    matVec K A (fun b => K.mul c (v b)) =
    fun a => K.mul c (matVec K A v a) := by
  funext a
  simp only [matVec]
  rw [finSum_mul_left]
  exact finSum_congr K (fun b => by
    rw [← K.mul_assoc, K.mul_comm (A a b) c, K.mul_assoc])

private theorem matVec_id (K : FieldData) {n : Nat} (v : Fin n → K.carrier) :
    matVec K (matId K n) v = v := by
  funext a
  simp only [matVec, matId]
  rw [finSum_single K (fun b => K.mul (if a.val = b.val then K.one else K.zero) (v b)) a]
  · simp only [if_true]
    exact K.one_mul (v a)
  · intro b hb
    have hne : a.val ≠ b.val := Ne.symm hb
    simp only [if_neg hne]
    exact zero_mul K (v b)

private theorem matVec_matMul (K : FieldData) {l m n : Nat}
    (A : Mat K l m) (B : Mat K m n) (v : Fin n → K.carrier) :
    matVec K (matMul K A B) v = matVec K A (matVec K B v) := by
  funext a
  simp only [matVec, matMul]
  calc
    finSum K n (fun c => K.mul (finSum K m (fun b => K.mul (A a b) (B b c))) (v c))
        = finSum K n (fun c => finSum K m (fun b => K.mul (K.mul (A a b) (B b c)) (v c))) :=
          finSum_congr K (fun c => finSum_mul_right K m _ (v c))
    _ = finSum K m (fun b => finSum K n (fun c => K.mul (K.mul (A a b) (B b c)) (v c))) :=
          finSum_swap K n m _
    _ = finSum K m (fun b => finSum K n (fun c => K.mul (A a b) (K.mul (B b c) (v c)))) :=
          finSum_congr K (fun b => finSum_congr K (fun c => K.mul_assoc _ _ _))
    _ = finSum K m (fun b => K.mul (A a b) (finSum K n (fun c => K.mul (B b c) (v c)))) :=
          finSum_congr K (fun b => (finSum_mul_left K n (A a b) _).symm)

private def stdBasis (K : FieldData) (n : Nat) (k : Fin n) : Fin n → K.carrier :=
  fun a => if a.val = k.val then K.one else K.zero

private theorem matVec_stdBasis (K : FieldData) {m n : Nat} (A : Mat K m n) (k : Fin n) :
    matVec K A (stdBasis K n k) = fun a => A a k := by
  funext a
  simp only [matVec, stdBasis]
  rw [finSum_single K (fun b => K.mul (A a b) (if b.val = k.val then K.one else K.zero)) k]
  · simp only [if_true]
    exact mul_one K (A a k)
  · intro b hb
    simp only [if_neg hb]
    exact mul_zero K (A a b)

private theorem subspace_all_of_stdBasis (K : FieldData) (n : Nat)
    {S : (Fin n → K.carrier) → Prop} (hS : IsSubspace K n S)
    (hbasis : ∀ k : Fin n, S (stdBasis K n k)) :
    ∀ v : Fin n → K.carrier, S v := by
  intro v
  have hprefix : ∀ m : Nat, m ≤ n →
      S (fun a : Fin n => if a.val < m then v a else K.zero) := by
    intro m
    induction m with
    | zero =>
        intro _
        have heq : (fun a : Fin n => if a.val < 0 then v a else K.zero) = fun _ => K.zero := by
          funext a
          simp only [Nat.not_lt_zero, if_false]
        rw [heq]
        exact hS.1
    | succ m ih =>
        intro hm
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 := hS.2.2 (v ⟨m, hm⟩) (stdBasis K n ⟨m, hm⟩) (hbasis ⟨m, hm⟩)
        have h3 := hS.2.1 _ _ h1 h2
        have heq :
            (fun a : Fin n =>
              K.add (if a.val < m then v a else K.zero)
                    (K.mul (v ⟨m, hm⟩) (stdBasis K n ⟨m, hm⟩ a))) =
            (fun a : Fin n => if a.val < m + 1 then v a else K.zero) := by
          funext a
          simp only [stdBasis]
          by_cases ha : a.val < m
          · have ha1 : a.val < m + 1 := Nat.lt_succ_of_lt ha
            have hne : a.val ≠ m := by omega
            simp only [if_pos ha, if_pos ha1, if_neg hne, mul_zero, add_zero]
          · by_cases ham : a.val = m
            · have ha1 : a.val < m + 1 := by omega
              have haeq : a = ⟨m, hm⟩ := Fin.ext ham
              simp only [if_neg ha, if_pos ha1, if_pos ham, mul_one, K.zero_add]
              rw [haeq]
            · have ha1 : ¬ (a.val < m + 1) := by omega
              simp only [if_neg ha, if_neg ha1, if_neg ham, mul_zero, add_zero]
        rw [heq] at h3
        exact h3
  have hfull := hprefix n (Nat.le_refl n)
  have heq : (fun a : Fin n => if a.val < n then v a else K.zero) = v := by
    funext a
    simp only [if_pos a.isLt]
  rw [heq] at hfull
  exact hfull

private theorem wordEval_append_false (K : FieldData) {n : Nat}
    (B1 B2 : Mat K n n) (w : List Bool) :
    wordEval K B1 B2 (w ++ [false]) = matMul K (wordEval K B1 B2 w) B1 := by
  induction w with
  | nil =>
      simp only [List.nil_append, wordEval, matMul_id, id_matMul]
  | cons b ws ih =>
      cases b with
      | false =>
          simp only [List.cons_append, wordEval, ih, matMul_assoc]
      | true =>
          simp only [List.cons_append, wordEval, ih, matMul_assoc]

private theorem wordEval_append_true (K : FieldData) {n : Nat}
    (B1 B2 : Mat K n n) (w : List Bool) :
    wordEval K B1 B2 (w ++ [true]) = matMul K (wordEval K B1 B2 w) B2 := by
  induction w with
  | nil =>
      simp only [List.nil_append, wordEval, matMul_id, id_matMul]
  | cons b ws ih =>
      cases b with
      | false =>
          simp only [List.cons_append, wordEval, ih, matMul_assoc]
      | true =>
          simp only [List.cons_append, wordEval, ih, matMul_assoc]

private theorem wordEval_conj (K : FieldData) {n : Nat} (g : GLMat K n)
    (B1 B2 : Mat K n n) (w : List Bool) :
    wordEval K (matMul K (matMul K g.val B1) g.inv) (matMul K (matMul K g.val B2) g.inv) w =
    matMul K (matMul K g.val (wordEval K B1 B2 w)) g.inv := by
  induction w with
  | nil =>
      simp only [wordEval, matMul_id, g.mul_inv]
  | cons b ws ih =>
      cases b with
      | false =>
          simp only [wordEval, ih]
          calc
            matMul K (matMul K (matMul K g.val B1) g.inv)
                     (matMul K (matMul K g.val (wordEval K B1 B2 ws)) g.inv)
                = matMul K (matMul K g.val B1)
                    (matMul K (matMul K g.inv g.val)
                      (matMul K (wordEval K B1 B2 ws) g.inv)) := by
                  simp only [matMul_assoc]
            _ = matMul K (matMul K g.val (matMul K B1 (wordEval K B1 B2 ws))) g.inv := by
                  rw [g.inv_mul, id_matMul]
                  simp only [matMul_assoc]
      | true =>
          simp only [wordEval, ih]
          calc
            matMul K (matMul K (matMul K g.val B2) g.inv)
                     (matMul K (matMul K g.val (wordEval K B1 B2 ws)) g.inv)
                = matMul K (matMul K g.val B2)
                    (matMul K (matMul K g.inv g.val)
                      (matMul K (wordEval K B1 B2 ws) g.inv)) := by
                  simp only [matMul_assoc]
            _ = matMul K (matMul K g.val (matMul K B2 (wordEval K B1 B2 ws))) g.inv := by
                  rw [g.inv_mul, id_matMul]
                  simp only [matMul_assoc]

/-! ## Section 3: Pillar 1 — Punctual Quot Identification, `GL_n`-Invariance & Free Action -/

private theorem pillar1_j_and_comm (K : FieldData) (n r : Nat) (Q : ADHMQuadruple K n r)
    (hQ : IsCentralPoint Q) :
    Q.j = matZero K r n ∧ matComm K Q.B1 Q.B2 = matZero K n n := by
  rcases hQ with ⟨hMom, hStab, hCent⟩
  let S : (Fin n → K.carrier) → Prop :=
    fun v => ∀ w : List Bool,
      matVec K Q.j (matVec K (wordEval K Q.B1 Q.B2 w) v) = fun _ => K.zero
  have hS : IsSubspace K n S := by
    refine ⟨?_, ?_, ?_⟩
    · intro w
      rw [matVec_zero, matVec_zero]
    · intro u v hu hv w
      rw [matVec_add, matVec_add, hu w, hv w]
      funext _
      exact K.zero_add K.zero
    · intro c v hv w
      rw [matVec_smul, matVec_smul, hv w]
      funext _
      exact mul_zero K c
  have hB1 : ∀ v, S v → S (matVec K Q.B1 v) := by
    intro v hv w
    rw [← matVec_matMul K (wordEval K Q.B1 Q.B2 w) Q.B1, ← wordEval_append_false]
    exact hv (w ++ [false])
  have hB2 : ∀ v, S v → S (matVec K Q.B2 v) := by
    intro v hv w
    rw [← matVec_matMul K (wordEval K Q.B1 Q.B2 w) Q.B2, ← wordEval_append_true]
    exact hv (w ++ [true])
  have hi : ∀ b : Fin r, S (fun a => Q.i a b) := by
    intro b w
    rw [← matVec_stdBasis K Q.i b, ← matVec_matMul K (wordEval K Q.B1 Q.B2 w) Q.i,
        ← matVec_matMul K Q.j, hCent.1 w, zero_matVec]
  have hall : ∀ v, S v := hStab S hS hB1 hB2 hi
  have hj : Q.j = matZero K r n := by
    funext a c
    have h0 := hall (stdBasis K n c) []
    simp only [wordEval] at h0
    rw [matVec_id, matVec_stdBasis] at h0
    exact congrFun h0 a
  have hcomm : matComm K Q.B1 Q.B2 = matZero K n n := by
    unfold IsMomentZero at hMom
    rw [hj, matMul_zero, matAdd_zero] at hMom
    exact hMom
  exact ⟨hj, hcomm⟩

private theorem pillar1_glAct_preserves (K : FieldData) (n r : Nat) (Q : ADHMQuadruple K n r)
    (g : GLMat K n) (hQ : IsCentralPoint Q) : IsCentralPoint (glAct g Q) := by
  rcases hQ with ⟨hMom, hStab, hCent⟩
  refine ⟨?_, ?_, ?_⟩
  · -- IsMomentZero
    unfold IsMomentZero glAct at *
    simp only [matComm] at hMom ⊢
    have h1 :
        matMul K (matMul K (matMul K g.val Q.B1) g.inv)
                 (matMul K (matMul K g.val Q.B2) g.inv) =
        matMul K (matMul K g.val (matMul K Q.B1 Q.B2)) g.inv := by
      calc
        matMul K (matMul K (matMul K g.val Q.B1) g.inv)
                 (matMul K (matMul K g.val Q.B2) g.inv)
            = matMul K (matMul K g.val Q.B1)
                (matMul K (matMul K g.inv g.val) (matMul K Q.B2 g.inv)) := by
              simp only [matMul_assoc]
        _ = matMul K (matMul K g.val (matMul K Q.B1 Q.B2)) g.inv := by
              rw [g.inv_mul, id_matMul]
              simp only [matMul_assoc]
    have h2 :
        matMul K (matMul K (matMul K g.val Q.B2) g.inv)
                 (matMul K (matMul K g.val Q.B1) g.inv) =
        matMul K (matMul K g.val (matMul K Q.B2 Q.B1)) g.inv := by
      calc
        matMul K (matMul K (matMul K g.val Q.B2) g.inv)
                 (matMul K (matMul K g.val Q.B1) g.inv)
            = matMul K (matMul K g.val Q.B2)
                (matMul K (matMul K g.inv g.val) (matMul K Q.B1 g.inv)) := by
              simp only [matMul_assoc]
        _ = matMul K (matMul K g.val (matMul K Q.B2 Q.B1)) g.inv := by
              rw [g.inv_mul, id_matMul]
              simp only [matMul_assoc]
    have h3 :
        matMul K (matMul K g.val Q.i) (matMul K Q.j g.inv) =
        matMul K (matMul K g.val (matMul K Q.i Q.j)) g.inv := by
      simp only [matMul_assoc]
    rw [h1, h2, h3, ← neg_matMul K _ g.inv, ← matMul_neg K g.val, ← add_matMul, ← matMul_add,
        ← add_matMul, ← matMul_add, hMom, matMul_zero, zero_matMul]
  · -- IsStable
    intro S hS hB1 hB2 hi v
    let S' : (Fin n → K.carrier) → Prop := fun u => S (matVec K g.val u)
    have hS' : IsSubspace K n S' := by
      refine ⟨?_, ?_, ?_⟩
      · show S (matVec K g.val (fun _ => K.zero))
        rw [matVec_zero]
        exact hS.1
      · intro u1 u2 hu1 hu2
        show S (matVec K g.val (fun a => K.add (u1 a) (u2 a)))
        rw [matVec_add]
        exact hS.2.1 _ _ hu1 hu2
      · intro c u hu
        show S (matVec K g.val (fun a => K.mul c (u a)))
        rw [matVec_smul]
        exact hS.2.2 c _ hu
    have hB1' : ∀ u, S' u → S' (matVec K Q.B1 u) := by
      intro u hu
      show S (matVec K g.val (matVec K Q.B1 u))
      have heq : matVec K g.val (matVec K Q.B1 u) =
          matVec K (glAct g Q).B1 (matVec K g.val u) := by
        simp only [glAct, ← matVec_matMul, matMul_assoc, g.inv_mul, matMul_id]
      rw [heq]
      exact hB1 _ hu
    have hB2' : ∀ u, S' u → S' (matVec K Q.B2 u) := by
      intro u hu
      show S (matVec K g.val (matVec K Q.B2 u))
      have heq : matVec K g.val (matVec K Q.B2 u) =
          matVec K (glAct g Q).B2 (matVec K g.val u) := by
        simp only [glAct, ← matVec_matMul, matMul_assoc, g.inv_mul, matMul_id]
      rw [heq]
      exact hB2 _ hu
    have hi' : ∀ b : Fin r, S' (fun a => Q.i a b) := by
      intro b
      show S (matVec K g.val (fun a => Q.i a b))
      have heq : matVec K g.val (fun a => Q.i a b) = fun a => (glAct g Q).i a b := by
        rw [← matVec_stdBasis K Q.i b, ← matVec_matMul, matVec_stdBasis]
        rfl
      rw [heq]
      exact hi b
    have hall := hStab S' hS' hB1' hB2' hi' (matVec K g.inv v)
    change S (matVec K g.val (matVec K g.inv v)) at hall
    rw [← matVec_matMul, g.mul_inv, matVec_id] at hall
    exact hall
  · -- InCentralFiber
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w
      simp only [glAct, wordEval_conj]
      calc
        matMul K (matMul K Q.j g.inv)
                 (matMul K (matMul K (matMul K g.val (wordEval K Q.B1 Q.B2 w)) g.inv)
                           (matMul K g.val Q.i))
            = matMul K Q.j
                (matMul K (matMul K g.inv g.val)
                  (matMul K (wordEval K Q.B1 Q.B2 w)
                    (matMul K (matMul K g.inv g.val) Q.i))) := by
              simp only [matMul_assoc]
        _ = matMul K Q.j (matMul K (wordEval K Q.B1 Q.B2 w) Q.i) := by
              rw [g.inv_mul, id_matMul, id_matMul]
        _ = matZero K r r := hCent.1 w
    · simp only [glAct]
      rw [matTrace_mul_comm, ← matMul_assoc, g.inv_mul, id_matMul]
      exact hCent.2.1
    · simp only [glAct]
      rw [matTrace_mul_comm, ← matMul_assoc, g.inv_mul, id_matMul]
      exact hCent.2.2.1
    · intro w hw
      simp only [glAct, wordEval_conj, hCent.2.2.2 w hw, matMul_zero, zero_matMul]

private theorem pillar1_free_action (K : FieldData) (n r : Nat) (Q : ADHMQuadruple K n r)
    (hStab : IsStable Q) (g : GLMat K n) (hfix : glAct g Q = Q) :
    g.val = matId K n := by
  have hB1eq : matMul K (matMul K g.val Q.B1) g.inv = Q.B1 := congrArg ADHMQuadruple.B1 hfix
  have hB2eq : matMul K (matMul K g.val Q.B2) g.inv = Q.B2 := congrArg ADHMQuadruple.B2 hfix
  have hieq : matMul K g.val Q.i = Q.i := congrArg ADHMQuadruple.i hfix
  let S : (Fin n → K.carrier) → Prop := fun v => matVec K g.val v = v
  have hS : IsSubspace K n S := by
    refine ⟨matVec_zero K g.val, ?_, ?_⟩
    · intro u v hu hv
      show matVec K g.val (fun a => K.add (u a) (v a)) = fun a => K.add (u a) (v a)
      rw [matVec_add, hu, hv]
    · intro c v hv
      show matVec K g.val (fun a => K.mul c (v a)) = fun a => K.mul c (v a)
      rw [matVec_smul, hv]
  have hB1 : ∀ v, S v → S (matVec K Q.B1 v) := by
    intro v hv
    show matVec K g.val (matVec K Q.B1 v) = matVec K Q.B1 v
    calc
      matVec K g.val (matVec K Q.B1 v)
          = matVec K (matMul K (matMul K g.val Q.B1) (matMul K g.inv g.val)) v := by
            rw [g.inv_mul, matMul_id, matVec_matMul]
      _ = matVec K (matMul K (matMul K g.val Q.B1) g.inv) (matVec K g.val v) := by
            rw [← matMul_assoc, matVec_matMul]
      _ = matVec K Q.B1 v := by rw [hB1eq, hv]
  have hB2 : ∀ v, S v → S (matVec K Q.B2 v) := by
    intro v hv
    show matVec K g.val (matVec K Q.B2 v) = matVec K Q.B2 v
    calc
      matVec K g.val (matVec K Q.B2 v)
          = matVec K (matMul K (matMul K g.val Q.B2) (matMul K g.inv g.val)) v := by
            rw [g.inv_mul, matMul_id, matVec_matMul]
      _ = matVec K (matMul K (matMul K g.val Q.B2) g.inv) (matVec K g.val v) := by
            rw [← matMul_assoc, matVec_matMul]
      _ = matVec K Q.B2 v := by rw [hB2eq, hv]
  have hi : ∀ b : Fin r, S (fun a => Q.i a b) := by
    intro b
    show matVec K g.val (fun a => Q.i a b) = fun a => Q.i a b
    rw [← matVec_stdBasis K Q.i b, ← matVec_matMul, hieq, matVec_stdBasis]
  have hall := hStab S hS hB1 hB2 hi
  funext a c
  have hc := hall (stdBasis K n c)
  have hca := congrFun hc a
  rw [matVec_stdBasis] at hca
  exact hca

/-! ## Section 4: Pillar 2 — Exact Structure of `Λ(1, r) ≅ ℙ^{r-1}` -/

private theorem pillar2_char (K : FieldData) (r : Nat) (Q : ADHMQuadruple K 1 r)
    (hQ : IsCentralPoint Q) :
    Q.B1 = matZero K 1 1 ∧ Q.B2 = matZero K 1 1 ∧ Q.j = matZero K r 1 ∧
    ∃ a : Fin r, Q.i ⟨0, Nat.zero_lt_one⟩ a ≠ K.zero := by
  have hj := (pillar1_j_and_comm K 1 r Q hQ).1
  rcases hQ with ⟨_, hStab, hCent⟩
  have hB1 : Q.B1 = matZero K 1 1 := by
    funext a b
    have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst ha; subst hb
    have ht := hCent.2.1
    simp only [matTrace, finSum, K.zero_add] at ht
    exact ht
  have hB2 : Q.B2 = matZero K 1 1 := by
    funext a b
    have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst ha; subst hb
    have ht := hCent.2.2.1
    simp only [matTrace, finSum, K.zero_add] at ht
    exact ht
  have hi : ∃ a : Fin r, Q.i ⟨0, Nat.zero_lt_one⟩ a ≠ K.zero := by
    cases Classical.em (∃ a : Fin r, Q.i ⟨0, Nat.zero_lt_one⟩ a ≠ K.zero) with
    | inl h => exact h
    | inr hnot =>
        exfalso
        have hall0 : ∀ a : Fin r, Q.i ⟨0, Nat.zero_lt_one⟩ a = K.zero := by
          intro a
          cases Classical.em (Q.i ⟨0, Nat.zero_lt_one⟩ a = K.zero) with
          | inl hz => exact hz
          | inr hnz => exact False.elim (hnot ⟨a, hnz⟩)
        let S : (Fin 1 → K.carrier) → Prop := fun v => v = fun _ => K.zero
        have hS : IsSubspace K 1 S := by
          refine ⟨rfl, ?_, ?_⟩
          · intro u v hu hv
            subst hu; subst hv
            funext _
            exact K.zero_add K.zero
          · intro c v hv
            subst hv
            funext _
            exact mul_zero K c
        have h1 := hStab S hS
          (fun v _ => by rw [hB1, zero_matVec])
          (fun v _ => by rw [hB2, zero_matVec])
          (fun b => by
            funext a
            have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
            subst ha
            exact hall0 b)
          (fun _ => K.one)
        exact K.zero_ne_one (congrFun h1 ⟨0, Nat.zero_lt_one⟩).symm
  exact ⟨hB1, hB2, hj, hi⟩

private theorem pillar2_orbit_iff (K : FieldData) (r : Nat)
    (Q1 Q2 : ADHMQuadruple K 1 r) (hQ1 : IsCentralPoint Q1) (hQ2 : IsCentralPoint Q2) :
    GLOrbitEquiv Q1 Q2 ↔
    ProjEquiv K (Q1.i ⟨0, Nat.zero_lt_one⟩) (Q2.i ⟨0, Nat.zero_lt_one⟩) := by
  have hc1 := pillar2_char K r Q1 hQ1
  have hc2 := pillar2_char K r Q2 hQ2
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
    · have hmul := congrFun (congrFun g.mul_inv ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩
      simp only [matMul, matId, finSum, K.zero_add, if_true] at hmul
      exact ne_zero_of_mul_eq_one_left K hmul
    · intro a
      have hieq := congrFun (congrFun (congrArg ADHMQuadruple.i hg) ⟨0, Nat.zero_lt_one⟩) a
      simp only [glAct, matMul, finSum, K.zero_add] at hieq
      exact hieq.symm
  · rintro ⟨c, hc, hprop⟩
    let g : GLMat K 1 :=
      { val := fun _ _ => c
        inv := fun _ _ => K.inv c
        mul_inv := by
          funext a b
          have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          subst ha; subst hb
          simp only [matMul, matId, finSum, K.zero_add, if_true]
          exact K.mul_inv c hc
        inv_mul := by
          funext a b
          have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          subst ha; subst hb
          simp only [matMul, matId, finSum, K.zero_add, if_true]
          exact inv_mul K hc }
    refine ⟨g, ?_⟩
    cases Q1; cases Q2
    simp only [glAct] at *
    rcases hc1 with ⟨hB11, hB12, hj1, _⟩
    rcases hc2 with ⟨hB21, hB22, hj2, _⟩
    subst hB11; subst hB12; subst hj1; subst hB21; subst hB22; subst hj2
    congr 1
    · rw [matMul_zero, zero_matMul]
    · rw [matMul_zero, zero_matMul]
    · funext a b
      have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst ha
      simp only [matMul, finSum, K.zero_add, g]
      exact (hprop b).symm
    · rw [zero_matMul]

private theorem pillar2_surj (K : FieldData) (r : Nat) (v : Fin r → K.carrier)
    (hv : ∃ a : Fin r, v a ≠ K.zero) :
    ∃ Q : ADHMQuadruple K 1 r, IsCentralPoint Q ∧ Q.i ⟨0, Nat.zero_lt_one⟩ = v := by
  let Q : ADHMQuadruple K 1 r :=
    { B1 := matZero K 1 1
      B2 := matZero K 1 1
      i := fun _ b => v b
      j := matZero K r 1 }
  refine ⟨Q, ⟨?_, ?_, ?_⟩, rfl⟩
  · unfold IsMomentZero
    simp only [Q, matComm_zero_left, matMul_zero, matAdd_zero]
  · intro S hS _ _ hi u
    rcases hv with ⟨a, ha⟩
    have hcol : S (fun _ => v a) := hi a
    have hsc := hS.2.2 (K.mul (u ⟨0, Nat.zero_lt_one⟩) (K.inv (v a))) _ hcol
    have heq : (fun _ : Fin 1 => K.mul (K.mul (u ⟨0, Nat.zero_lt_one⟩) (K.inv (v a))) (v a)) = u := by
      funext x
      have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hx
      rw [K.mul_assoc, inv_mul K ha, mul_one]
    rw [heq] at hsc
    exact hsc
  · refine ⟨?_, matTrace_zero K 1, matTrace_zero K 1, ?_⟩
    · intro w
      simp only [Q, zero_matMul]
    · intro w hw
      cases w with
      | nil => simp at hw
      | cons b ws =>
          cases b <;> simp only [Q, wordEval, zero_matMul]

/-! ## Section 5: Pillar 3 — Regular Nilpotent Chart `Λ^{reg}_{a₀}(n, r) ≃ 𝔸^{nr - 1}` -/

private def upperToeplitz (K : FieldData) (n : Nat) (d : Fin n → K.carrier) : Mat K n n :=
  fun a b =>
    if h : a.val ≤ b.val then
      d ⟨b.val - a.val, by omega⟩
    else
      K.zero

private def toeplitzConv (K : FieldData) (n : Nat) (d1 d2 : Fin n → K.carrier) :
    Fin n → K.carrier :=
  fun k =>
    finSum K (k.val + 1) (fun m =>
      K.mul (d1 ⟨m.val, by omega⟩) (d2 ⟨k.val - m.val, by omega⟩))

private theorem toeplitzConv_comm (K : FieldData) (n : Nat) (d1 d2 : Fin n → K.carrier) :
    toeplitzConv K n d1 d2 = toeplitzConv K n d2 d1 := by
  funext k
  simp only [toeplitzConv]
  rw [← finSum_reverse K (k.val + 1)
    (fun m => K.mul (d2 ⟨m.val, by omega⟩) (d1 ⟨k.val - m.val, by omega⟩))]
  refine finSum_congr K (fun m => ?_)
  have h1 : k.val + 1 - 1 - m.val = k.val - m.val := by omega
  have h2 : k.val - (k.val + 1 - 1 - m.val) = m.val := by omega
  have hf1 : (⟨k.val + 1 - 1 - m.val, by omega⟩ : Fin n) = ⟨k.val - m.val, by omega⟩ :=
    Fin.ext h1
  have hf2 : (⟨k.val - (k.val + 1 - 1 - m.val), by omega⟩ : Fin n) = ⟨m.val, by omega⟩ :=
    Fin.ext h2
  rw [hf1, hf2, K.mul_comm]

private theorem upperToeplitz_mul (K : FieldData) (n : Nat) (d1 d2 : Fin n → K.carrier) :
    matMul K (upperToeplitz K n d1) (upperToeplitz K n d2) =
    upperToeplitz K n (toeplitzConv K n d1 d2) := by
  funext a c
  simp only [matMul, upperToeplitz, toeplitzConv]
  by_cases hac : a.val ≤ c.val
  · simp only [dif_pos hac]
    -- Show the sum over b : Fin n reduces to b ∈ [a, c]
    have hprefix :
        finSum K n (fun b =>
          K.mul (if h1 : a.val ≤ b.val then d1 ⟨b.val - a.val, by omega⟩ else K.zero)
                (if h2 : b.val ≤ c.val then d2 ⟨c.val - b.val, by omega⟩ else K.zero)) =
        finSum K (c.val + 1) (fun b =>
          K.mul (if h1 : a.val ≤ b.val then d1 ⟨b.val - a.val, by omega⟩ else K.zero)
                (d2 ⟨c.val - b.val, by omega⟩)) := by
      rw [finSum_eq_of_prefix K (m := c.val + 1) (by omega)]
      · refine finSum_congr K (fun b => ?_)
        have hb : b.val ≤ c.val := by omega
        simp only [dif_pos hb]
      · intro b hb
        have hnot : ¬ (b.val ≤ c.val) := by omega
        simp only [dif_neg hnot, mul_zero]
    rw [hprefix]
    -- Split off the first a.val zero terms
    have hshift : ∀ (k p : Nat) (g : Fin (p + k) → K.carrier),
        (∀ i : Fin (p + k), i.val < p → g i = K.zero) →
        finSum K (p + k) g = finSum K k (fun j => g ⟨p + j.val, by omega⟩) := by
      intro k
      induction k with
      | zero =>
          intro p g hg
          exact (finSum_congr K (n := p) (g := fun _ => K.zero) (fun i => hg i i.isLt)).trans
            (finSum_zero K p)
      | succ k ih =>
          intro p g hg
          change K.add (finSum K (p + k) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                       (g ⟨p + k, Nat.lt_succ_self (p + k)⟩) = _
          rw [ih p (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                (fun i hi => hg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)]
          rfl
    have heqdim : c.val + 1 = a.val + (c.val - a.val + 1) := by omega
    rw [finSum_cast K heqdim]
    rw [hshift (c.val - a.val + 1) a.val]
    · refine finSum_congr K (fun m => ?_)
      have hge : a.val ≤ a.val + m.val := by omega
      dsimp only
      rw [dif_pos hge]
      have hf1 : (⟨a.val + m.val - a.val, by omega⟩ : Fin n) = ⟨m.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hf2 : (⟨c.val - (a.val + m.val), by omega⟩ : Fin n) = ⟨c.val - a.val - m.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hf1, hf2]
    · intro i hi
      dsimp only
      have hnot : ¬ (a.val ≤ i.val) := by omega
      rw [dif_neg hnot, zero_mul]
  · simp only [dif_neg hac]
    rw [finSum_congr K (g := fun _ => K.zero) (fun b => by
      by_cases h1 : a.val ≤ b.val
      · have h2 : ¬ (b.val ≤ c.val) := by omega
        simp only [dif_pos h1, dif_neg h2, mul_zero]
      · simp only [dif_neg h1, zero_mul])]
    exact finSum_zero K n

private theorem upperToeplitz_mul_comm (K : FieldData) (n : Nat) (d1 d2 : Fin n → K.carrier) :
    matMul K (upperToeplitz K n d1) (upperToeplitz K n d2) =
    matMul K (upperToeplitz K n d2) (upperToeplitz K n d1) := by
  rw [upperToeplitz_mul, upperToeplitz_mul, toeplitzConv_comm]

private theorem jordanBlock_eq_upperToeplitz (K : FieldData) (n : Nat) :
    jordanBlock K n = upperToeplitz K n (fun k => if k.val = 1 then K.one else K.zero) := by
  funext a b
  simp only [jordanBlock, upperToeplitz]
  by_cases h : a.val ≤ b.val
  · simp only [dif_pos h]
    by_cases h1 : a.val + 1 = b.val
    · have h2 : b.val - a.val = 1 := by omega
      simp only [if_pos h1, if_pos h2]
    · have h2 : b.val - a.val ≠ 1 := by omega
      simp only [if_neg h1, if_neg h2]
  · have h1 : a.val + 1 ≠ b.val := by omega
    simp only [dif_neg h, if_neg h1]

private theorem nilpToeplitz_eq_upperToeplitz (K : FieldData) (n : Nat)
    (c : Fin (n - 1) → K.carrier) :
    nilpToeplitz K n c =
    upperToeplitz K n (fun k => if hk : k.val = 0 then K.zero else c ⟨k.val - 1, by omega⟩) := by
  funext a b
  simp only [nilpToeplitz, upperToeplitz]
  by_cases hlt : a.val < b.val
  · have hle : a.val ≤ b.val := by omega
    have hne : b.val - a.val ≠ 0 := by omega
    simp only [dif_pos hlt, dif_pos hle, dif_neg hne]
  · by_cases hle : a.val ≤ b.val
    · have heq : b.val - a.val = 0 := by omega
      simp only [dif_neg hlt, dif_pos hle, dif_pos heq]
    · simp only [dif_neg hlt, dif_neg hle]

private theorem matId_eq_upperToeplitz (K : FieldData) (n : Nat) :
    matId K n = upperToeplitz K n (fun k => if k.val = 0 then K.one else K.zero) := by
  funext a b
  simp only [matId, upperToeplitz]
  by_cases hle : a.val ≤ b.val
  · simp only [dif_pos hle]
    by_cases heq : a.val = b.val
    · have h0 : b.val - a.val = 0 := by omega
      simp only [if_pos heq, if_pos h0]
    · have h0 : b.val - a.val ≠ 0 := by omega
      simp only [if_neg heq, if_neg h0]
  · have heq : a.val ≠ b.val := by omega
    simp only [dif_neg hle, if_neg heq]

private def isStrictUpper (K : FieldData) {n : Nat} (A : Mat K n n) : Prop :=
  ∀ a b : Fin n, b.val ≤ a.val → A a b = K.zero

private theorem jordanBlock_strictUpper (K : FieldData) (n : Nat) :
    isStrictUpper K (jordanBlock K n) := by
  intro a b hab
  simp only [jordanBlock]
  have hne : a.val + 1 ≠ b.val := by omega
  simp only [if_neg hne]

private theorem nilpToeplitz_strictUpper (K : FieldData) (n : Nat) (c : Fin (n - 1) → K.carrier) :
    isStrictUpper K (nilpToeplitz K n c) := by
  intro a b hab
  simp only [nilpToeplitz]
  have hnot : ¬ (a.val < b.val) := by omega
  simp only [dif_neg hnot]

private theorem wordEval_strictUpper_vanish (K : FieldData) {n : Nat}
    {B1 B2 : Mat K n n} (h1 : isStrictUpper K B1) (h2 : isStrictUpper K B2)
    (w : List Bool) :
    ∀ a b : Fin n, b.val < a.val + w.length → wordEval K B1 B2 w a b = K.zero := by
  induction w with
  | nil =>
      intro a b hab
      simp only [List.length_nil, Nat.add_zero] at hab
      simp only [wordEval, matId]
      have hne : a.val ≠ b.val := by omega
      simp only [if_neg hne]
  | cons x ws ih =>
      intro a b hab
      simp only [List.length_cons] at hab
      cases x with
      | false =>
          simp only [wordEval, matMul]
          rw [finSum_congr K (fun c => by
            by_cases hac : c.val ≤ a.val
            · rw [h1 a c hac, zero_mul]
            · have hcb : b.val < c.val + ws.length := by omega
              rw [ih c b hcb, mul_zero])]
          exact finSum_zero K n
      | true =>
          simp only [wordEval, matMul]
          rw [finSum_congr K (fun c => by
            by_cases hac : c.val ≤ a.val
            · rw [h2 a c hac, zero_mul]
            · have hcb : b.val < c.val + ws.length := by omega
              rw [ih c b hcb, mul_zero])]
          exact finSum_zero K n

private theorem matVec_jordanBlock_stdBasis (K : FieldData) {n : Nat}
    (k : Nat) (hk : k + 1 < n) :
    matVec K (jordanBlock K n) (stdBasis K n ⟨k + 1, hk⟩) =
    stdBasis K n ⟨k, by omega⟩ := by
  rw [matVec_stdBasis]
  funext a
  simp only [jordanBlock, stdBasis]
  by_cases ha : a.val = k
  · have h1 : a.val + 1 = k + 1 := by omega
    simp only [if_pos h1, if_pos ha]
  · have h1 : a.val + 1 ≠ k + 1 := by omega
    simp only [if_neg h1, if_neg ha]

private theorem pillar3_mem (K : FieldData) (n r : Nat) (hn : 1 ≤ n) (a0 : Fin r)
    (c : Fin (n - 1) → K.carrier) (M : Fin n → Fin (r - 1) → K.carrier) :
    IsCentralPoint (regChartMap K n r a0 c M) := by
  refine ⟨?_, ?_, ?_⟩
  · -- IsMomentZero
    dsimp only [IsMomentZero, regChartMap]
    rw [matMul_zero, matAdd_zero]
    apply matComm_eq_zero_of_comm
    rw [jordanBlock_eq_upperToeplitz, nilpToeplitz_eq_upperToeplitz]
    exact upperToeplitz_mul_comm K n _ _
  · -- IsStable
    intro S hS hB1 _ hi
    have hlast : S (stdBasis K n ⟨n - 1, by omega⟩) := by
      have hcol := hi a0
      have heq : (fun a => (regChartMap K n r a0 c M).i a a0) =
          stdBasis K n ⟨n - 1, by omega⟩ := by
        funext a
        simp only [regChartMap, insertCol, dif_pos rfl, lastBasisVec, stdBasis]
        by_cases ha : a.val + 1 = n
        · have h1 : a.val = n - 1 := by omega
          simp only [if_pos ha, if_pos h1]
        · have h1 : a.val ≠ n - 1 := by omega
          simp only [if_neg ha, if_neg h1]
      rw [heq] at hcol
      exact hcol
    have hdown : ∀ d : Nat, d < n → S (stdBasis K n ⟨n - 1 - d, by omega⟩) := by
      intro d
      induction d with
      | zero =>
          intro _
          exact hlast
      | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hshift := hB1 _ hprev
          have hidx : n - 1 - d = (n - 1 - (d + 1)) + 1 := by omega
          have hfin : (⟨n - 1 - d, by omega⟩ : Fin n) = ⟨(n - 1 - (d + 1)) + 1, by omega⟩ :=
            Fin.ext hidx
          rw [hfin] at hshift
          simp only [regChartMap] at hshift
          rw [matVec_jordanBlock_stdBasis K (n - 1 - (d + 1)) (by omega)] at hshift
          exact hshift
    apply subspace_all_of_stdBasis K n hS
    intro k
    have hk := hdown (n - 1 - k.val) (by omega)
    have hfin : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    rw [hfin] at hk
    exact hk
  · -- InCentralFiber
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w
      simp only [regChartMap, zero_matMul]
    · simp only [regChartMap, matTrace]
      rw [finSum_congr K (fun a => jordanBlock_strictUpper K n a a (Nat.le_refl _))]
      exact finSum_zero K n
    · simp only [regChartMap, matTrace]
      rw [finSum_congr K (fun a => nilpToeplitz_strictUpper K n c a a (Nat.le_refl _))]
      exact finSum_zero K n
    · intro w hw
      funext a b
      exact wordEval_strictUpper_vanish K (jordanBlock_strictUpper K n)
        (nilpToeplitz_strictUpper K n c) w a b (by omega)

private theorem matMul_jordanBlock_entry (K : FieldData) {n : Nat}
    (A : Mat K n n) (a b : Fin n) :
    matMul K A (jordanBlock K n) a b =
    if hb : 0 < b.val then A a ⟨b.val - 1, by omega⟩ else K.zero := by
  simp only [matMul, jordanBlock]
  by_cases hb : 0 < b.val
  · simp only [dif_pos hb]
    rw [finSum_single K (fun c => K.mul (A a c) (if c.val + 1 = b.val then K.one else K.zero))
      ⟨b.val - 1, by omega⟩]
    · have h1 : b.val - 1 + 1 = b.val := by omega
      simp only [if_pos h1, mul_one]
    · intro c hc
      have h1 : c.val + 1 ≠ b.val := by dsimp at hc; omega
      simp only [if_neg h1, mul_zero]
  · simp only [dif_neg hb]
    rw [finSum_congr K (g := fun _ => K.zero) (fun c => by
      have h1 : c.val + 1 ≠ b.val := by omega
      simp only [if_neg h1, mul_zero])]
    exact finSum_zero K n

private theorem jordanBlock_matMul_entry (K : FieldData) {n : Nat}
    (A : Mat K n n) (a b : Fin n) :
    matMul K (jordanBlock K n) A a b =
    if ha : a.val + 1 < n then A ⟨a.val + 1, ha⟩ b else K.zero := by
  simp only [matMul, jordanBlock]
  by_cases ha : a.val + 1 < n
  · simp only [dif_pos ha]
    rw [finSum_single K (fun c => K.mul (if a.val + 1 = c.val then K.one else K.zero) (A c b))
      ⟨a.val + 1, ha⟩]
    · simp only [if_true, K.one_mul]
    · intro c hc
      have h1 : a.val + 1 ≠ c.val := by dsimp at hc; omega
      simp only [if_neg h1, zero_mul]
  · simp only [dif_neg ha]
    rw [finSum_congr K (g := fun _ => K.zero) (fun c => by
      have h1 : a.val + 1 ≠ c.val := by omega
      simp only [if_neg h1, zero_mul])]
    exact finSum_zero K n

private theorem comm_jordanBlock_eq_id_of_lastCol (K : FieldData) {n : Nat} (hn : 1 ≤ n)
    (A : Mat K n n)
    (hcomm : matMul K A (jordanBlock K n) = matMul K (jordanBlock K n) A)
    (hlast : ∀ a : Fin n, A a ⟨n - 1, by omega⟩ = lastBasisVec K n a) :
    A = matId K n := by
  have hshift : ∀ a b : Fin n, (ha : a.val + 1 < n) → 0 < b.val →
      A a ⟨b.val - 1, by omega⟩ = A ⟨a.val + 1, ha⟩ b := by
    intro a b ha hb
    have h := congrFun (congrFun hcomm a) b
    rw [matMul_jordanBlock_entry, jordanBlock_matMul_entry, dif_pos hb, dif_pos ha] at h
    exact h
  have hbot : ∀ b : Fin n, 0 < b.val → A ⟨n - 1, by omega⟩ ⟨b.val - 1, by omega⟩ = K.zero := by
    intro b hb
    have h := congrFun (congrFun hcomm ⟨n - 1, by omega⟩) b
    have hna : ¬ (n - 1 + 1 < n) := by omega
    rw [matMul_jordanBlock_entry, jordanBlock_matMul_entry, dif_pos hb, dif_neg hna] at h
    exact h
  -- Induction on d = (n - 1) - b.val
  have hcol : ∀ d : Nat, d < n → ∀ a : Fin n,
      A a ⟨n - 1 - d, by omega⟩ = matId K n a ⟨n - 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
        intro _ a
        simp only [Nat.sub_zero, hlast a, lastBasisVec, matId]
        by_cases ha : a.val + 1 = n
        · have h1 : a.val = n - 1 := by omega
          simp only [if_pos ha, if_pos h1]
        · have h1 : a.val ≠ n - 1 := by omega
          simp only [if_neg ha, if_neg h1]
    | succ d ih =>
        intro hd a
        by_cases ha : a.val + 1 < n
        · have hbpos : 0 < n - 1 - d := by omega
          have hs := hshift a ⟨n - 1 - d, by omega⟩ ha hbpos
          have hfin : (⟨n - 1 - d - 1, by omega⟩ : Fin n) = ⟨n - 1 - (d + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin] at hs
          rw [hs, ih (by omega) ⟨a.val + 1, ha⟩]
          simp only [matId]
          by_cases heq : a.val + 1 = n - 1 - d
          · have h1 : a.val = n - 1 - (d + 1) := by omega
            simp only [if_pos heq, if_pos h1]
          · have h1 : a.val ≠ n - 1 - (d + 1) := by omega
            simp only [if_neg heq, if_neg h1]
        · have haeq : a = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [haeq]
          have hbpos : 0 < n - 1 - d := by omega
          have hb0 := hbot ⟨n - 1 - d, by omega⟩ hbpos
          have hfin : (⟨n - 1 - d - 1, by omega⟩ : Fin n) = ⟨n - 1 - (d + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin] at hb0
          rw [hb0]
          simp only [matId]
          have hne : n - 1 ≠ n - 1 - (d + 1) := by omega
          simp only [if_neg hne]
  funext a b
  have h := hcol (n - 1 - b.val) (by omega) a
  have hfin : (⟨n - 1 - (n - 1 - b.val), by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
  rw [hfin] at h
  exact h

private theorem pillar3_inj (K : FieldData) (n r : Nat) (hn : 1 ≤ n) (a0 : Fin r)
    (c1 : Fin (n - 1) → K.carrier) (M1 : Fin n → Fin (r - 1) → K.carrier)
    (c2 : Fin (n - 1) → K.carrier) (M2 : Fin n → Fin (r - 1) → K.carrier)
    (horb : GLOrbitEquiv (regChartMap K n r a0 c1 M1) (regChartMap K n r a0 c2 M2)) :
    c1 = c2 ∧ M1 = M2 := by
  rcases horb with ⟨g, hg⟩
  have hB1 : matMul K (matMul K g.val (jordanBlock K n)) g.inv = jordanBlock K n :=
    congrArg ADHMQuadruple.B1 hg
  have hB2 : matMul K (matMul K g.val (nilpToeplitz K n c1)) g.inv = nilpToeplitz K n c2 :=
    congrArg ADHMQuadruple.B2 hg
  have hi : matMul K g.val (insertCol a0 (lastBasisVec K n) M1) =
      insertCol a0 (lastBasisVec K n) M2 :=
    congrArg ADHMQuadruple.i hg
  have hcomm : matMul K g.val (jordanBlock K n) = matMul K (jordanBlock K n) g.val := by
    have h1 := congrArg (fun X => matMul K X g.val) hB1
    simp only [matMul_assoc, g.inv_mul, matMul_id] at h1
    exact h1
  have hlast : ∀ a : Fin n, g.val a ⟨n - 1, by omega⟩ = lastBasisVec K n a := by
    intro a
    have hcol := congrFun (congrFun hi a) a0
    simp only [insertCol, dite_true] at hcol
    have hmv : matMul K g.val (insertCol a0 (lastBasisVec K n) M1) a a0 =
        matVec K g.val (lastBasisVec K n) a := by
      simp only [matMul, matVec]
      refine finSum_congr K (fun b => ?_)
      simp only [insertCol, dite_true]
    rw [hmv] at hcol
    have hvec : matVec K g.val (lastBasisVec K n) = fun x => g.val x ⟨n - 1, by omega⟩ := by
      have heq : lastBasisVec K n = stdBasis K n ⟨n - 1, by omega⟩ := by
        funext x
        simp only [lastBasisVec, stdBasis]
        by_cases hx : x.val + 1 = n
        · have hx1 : x.val = n - 1 := by omega
          simp only [if_pos hx, if_pos hx1]
        · have hx1 : x.val ≠ n - 1 := by omega
          simp only [if_neg hx, if_neg hx1]
      rw [heq, matVec_stdBasis]
    rw [hvec] at hcol
    exact hcol
  have hgid : g.val = matId K n := comm_jordanBlock_eq_id_of_lastCol K hn g.val hcomm hlast
  have hginv : g.inv = matId K n := by
    have h1 := g.mul_inv
    rw [hgid, id_matMul] at h1
    exact h1
  have hc : c1 = c2 := by
    rw [hgid, hginv, id_matMul, matMul_id] at hB2
    funext k
    have h := congrFun (congrFun hB2 ⟨0, by omega⟩) ⟨k.val + 1, by omega⟩
    simp only [nilpToeplitz, Nat.zero_lt_succ, dif_pos] at h
    have hfin : (⟨k.val + 1 - 0 - 1, by omega⟩ : Fin (n - 1)) = k := Fin.ext rfl
    rw [hfin] at h
    exact h
  have hM : M1 = M2 := by
    rw [hgid, id_matMul] at hi
    funext a b
    by_cases hb : b.val < a0.val
    · have h := congrFun (congrFun hi a) ⟨b.val, by omega⟩
      have hne : b.val ≠ a0.val := by omega
      simp only [insertCol, dif_neg hne, dif_pos hb] at h
      exact h
    · have h := congrFun (congrFun hi a) ⟨b.val + 1, by omega⟩
      have hne : b.val + 1 ≠ a0.val := by omega
      have hnot : ¬ (b.val + 1 < a0.val) := by omega
      simp only [insertCol, dif_neg hne, dif_neg hnot] at h
      have hfin : (⟨b.val + 1 - 1, by omega⟩ : Fin (r - 1)) = b := Fin.ext rfl
      rw [hfin] at h
      exact h
  exact ⟨hc, hM⟩

private def toeplitzInvCoeff (K : FieldData) (n : Nat) (d : Fin n → K.carrier) :
    (k : Nat) → k < n → K.carrier
  | 0, hk => K.inv (d ⟨0, hk⟩)
  | k + 1, hk =>
      K.neg (K.mul (K.inv (d ⟨0, by omega⟩))
        (finSum K (k + 1) (fun m =>
          K.mul (d ⟨m.val + 1, by omega⟩)
                (toeplitzInvCoeff K n d (k - m.val) (by omega)))))

private theorem toeplitzConv_inv (K : FieldData) {n : Nat} (hn : 1 ≤ n)
    (d : Fin n → K.carrier) (hd0 : d ⟨0, hn⟩ ≠ K.zero) :
    toeplitzConv K n d (fun k => toeplitzInvCoeff K n d k.val k.isLt) =
    fun k => if k.val = 0 then K.one else K.zero := by
  funext ⟨kv, hkv⟩
  cases kv with
  | zero =>
      simp only [toeplitzConv, if_true, finSum, K.zero_add, Nat.sub_zero, toeplitzInvCoeff]
      exact K.mul_inv (d ⟨0, hn⟩) hd0
  | succ m =>
      simp only [toeplitzConv, if_neg (Nat.succ_ne_zero m)]
      have hpull0 : ∀ (p : Nat) (f : Fin (p + 1) → K.carrier),
          finSum K (p + 1) f =
          K.add (f ⟨0, Nat.zero_lt_succ p⟩)
                (finSum K p (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) := by
        intro p
        induction p with
        | zero =>
            intro f
            simp only [finSum, K.zero_add, add_zero]
        | succ p ih =>
            intro f
            change K.add (finSum K (p + 1) (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                         (f ⟨p + 1, Nat.lt_succ_self (p + 1)⟩) = _
            rw [ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), K.add_assoc]
            rfl
      rw [hpull0 (m + 1)]
      simp only [Nat.sub_zero, toeplitzInvCoeff]
      have h0 :
          K.mul (d ⟨0, by omega⟩)
            (K.neg (K.mul (K.inv (d ⟨0, by omega⟩))
              (finSum K (m + 1) (fun j =>
                K.mul (d ⟨j.val + 1, by omega⟩)
                      (toeplitzInvCoeff K n d (m - j.val) (by omega)))))) =
          K.neg (finSum K (m + 1) (fun j =>
            K.mul (d ⟨j.val + 1, by omega⟩)
                  (toeplitzInvCoeff K n d (m - j.val) (by omega)))) := by
        rw [mul_neg, ← K.mul_assoc, K.mul_inv (d ⟨0, hn⟩) hd0, K.one_mul]
      rw [h0]
      have htail :
          finSum K (m + 1) (fun j =>
            K.mul (d ⟨j.val + 1, by omega⟩)
                  (toeplitzInvCoeff K n d (m + 1 - (j.val + 1)) (by omega))) =
          finSum K (m + 1) (fun j =>
            K.mul (d ⟨j.val + 1, by omega⟩)
                  (toeplitzInvCoeff K n d (m - j.val) (by omega))) := by
        refine finSum_congr K (fun j => ?_)
        have hsub : m + 1 - (j.val + 1) = m - j.val := by omega
        simp only [hsub]
      rw [htail, neg_add]

private theorem pillar3_surj (K : FieldData) (n r : Nat) (hn : 1 ≤ n) (a0 : Fin r)
    (c : Fin (n - 1) → K.carrier) (i : Mat K n r)
    (hi : i ⟨n - 1, by omega⟩ a0 ≠ K.zero) :
    ∃ M : Fin n → Fin (r - 1) → K.carrier,
      GLOrbitEquiv ⟨jordanBlock K n, nilpToeplitz K n c, i, matZero K r n⟩
                   (regChartMap K n r a0 c M) := by
  let d : Fin n → K.carrier := fun k => i ⟨n - 1 - k.val, by omega⟩ a0
  have hd0 : d ⟨0, hn⟩ ≠ K.zero := by
    simp only [d, Nat.sub_zero]
    exact hi
  let e : Fin n → K.carrier := fun k => toeplitzInvCoeff K n d k.val k.isLt
  let gMat : Mat K n n := upperToeplitz K n e
  let hMat : Mat K n n := upperToeplitz K n d
  have hgh : matMul K gMat hMat = matId K n := by
    rw [upperToeplitz_mul_comm, upperToeplitz_mul, toeplitzConv_inv K hn d hd0,
        ← matId_eq_upperToeplitz]
  have hhg : matMul K hMat gMat = matId K n := by
    rw [upperToeplitz_mul, toeplitzConv_inv K hn d hd0, ← matId_eq_upperToeplitz]
  let g : GLMat K n := ⟨gMat, hMat, hgh, hhg⟩
  let i' : Mat K n r := matMul K gMat i
  let M : Fin n → Fin (r - 1) → K.carrier := fun a b =>
    if hb : b.val < a0.val then i' a ⟨b.val, by omega⟩
    else i' a ⟨b.val + 1, by omega⟩
  refine ⟨M, g, ?_⟩
  simp only [glAct, regChartMap]
  congr 1
  · -- g J_n g⁻¹ = J_n
    calc
      matMul K (matMul K gMat (jordanBlock K n)) hMat
          = matMul K (matMul K (jordanBlock K n) gMat) hMat := by
            rw [jordanBlock_eq_upperToeplitz, upperToeplitz_mul_comm]
      _ = jordanBlock K n := by
            rw [matMul_assoc, hgh, matMul_id]
  · -- g nilpToeplitz c g⁻¹ = nilpToeplitz c
    calc
      matMul K (matMul K gMat (nilpToeplitz K n c)) hMat
          = matMul K (matMul K (nilpToeplitz K n c) gMat) hMat := by
            rw [nilpToeplitz_eq_upperToeplitz, upperToeplitz_mul_comm]
      _ = nilpToeplitz K n c := by
            rw [matMul_assoc, hgh, matMul_id]
  · -- g i = insertCol a0 e_{n-1} M
    funext a b
    by_cases hb1 : b.val = a0.val
    · have hbeq : b = a0 := Fin.ext hb1
      rw [hbeq]
      simp only [insertCol, dite_true]
      have hcol : (fun x => i x a0) = matVec K hMat (lastBasisVec K n) := by
        funext x
        have heq : lastBasisVec K n = stdBasis K n ⟨n - 1, by omega⟩ := by
          funext y
          simp only [lastBasisVec, stdBasis]
          by_cases hy : y.val + 1 = n
          · have hy1 : y.val = n - 1 := by omega
            simp only [if_pos hy, if_pos hy1]
          · have hy1 : y.val ≠ n - 1 := by omega
            simp only [if_neg hy, if_neg hy1]
        rw [heq, matVec_stdBasis]
        simp only [hMat, upperToeplitz]
        have hxle : x.val ≤ n - 1 := by omega
        simp only [dif_pos hxle, d]
        have hfin : (⟨n - 1 - (n - 1 - x.val), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
        rw [hfin]
      have hmul : matMul K gMat i a a0 = matVec K gMat (fun x => i x a0) a := rfl
      rw [hmul, hcol, ← matVec_matMul, hgh, matVec_id]
    · by_cases hb2 : b.val < a0.val
      · simp only [insertCol, dif_neg hb1, dif_pos hb2, M, i']
        rfl
      · simp only [insertCol, dif_neg hb1, dif_neg hb2, M, i']
        have hnot : ¬ (b.val - 1 < a0.val) := by omega
        simp only [dif_neg hnot]
        have hfin : (⟨b.val - 1 + 1, by omega⟩ : Fin r) = b := Fin.ext (by dsimp; omega)
        rw [hfin]
  · rw [zero_matMul]

private theorem pillar3_dim (n r : Nat) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (n - 1) + n * (r - 1) = n * r - 1 ∧ 2 * (n * r - 1) + 2 = 2 * n * r := by
  cases n with
  | zero => omega
  | succ n' =>
      cases r with
      | zero => omega
      | succ r' =>
          simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.succ_mul, Nat.add_mul]
          omega

/-! ## Section 6: Pillar 4a — Smoothness & `Λ(2, 1) ≅ ℙ¹(K)` -/

private theorem pillar4a_no_zero (K : FieldData) (Q : ADHMQuadruple K 2 1)
    (hQ : IsCentralPoint Q) :
    ¬ (Q.B1 = matZero K 2 2 ∧ Q.B2 = matZero K 2 2) := by
  rintro ⟨hB1, hB2⟩
  rcases hQ with ⟨_, hStab, _⟩
  let v : Fin 2 → K.carrier := fun a => Q.i a ⟨0, Nat.zero_lt_one⟩
  let S : (Fin 2 → K.carrier) → Prop := fun u => ∃ c : K.carrier, u = fun a => K.mul c (v a)
  have hS : IsSubspace K 2 S := by
    refine ⟨⟨K.zero, by funext a; exact (zero_mul K (v a)).symm⟩, ?_, ?_⟩
    · rintro u1 u2 ⟨c1, rfl⟩ ⟨c2, rfl⟩
      refine ⟨K.add c1 c2, ?_⟩
      funext a
      exact (right_distrib K c1 c2 (v a)).symm
    · rintro c u ⟨c1, rfl⟩
      refine ⟨K.mul c c1, ?_⟩
      funext a
      exact (K.mul_assoc c c1 (v a)).symm
  have h1 : ∀ u, S u → S (matVec K Q.B1 u) := by
    intro u _
    rw [hB1, zero_matVec]
    exact hS.1
  have h2 : ∀ u, S u → S (matVec K Q.B2 u) := by
    intro u _
    rw [hB2, zero_matVec]
    exact hS.1
  have hi : ∀ b : Fin 1, S (fun a => Q.i a b) := by
    intro b
    have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hb
    refine ⟨K.one, ?_⟩
    funext a
    exact (K.one_mul (v a)).symm
  have he0 := hStab S hS h1 h2 hi (stdBasis K 2 ⟨0, by omega⟩)
  have he1 := hStab S hS h1 h2 hi (stdBasis K 2 ⟨1, by omega⟩)
  rcases he0 with ⟨c0, hc0⟩
  rcases he1 with ⟨c1, hc1⟩
  have h00 := congrFun hc0 ⟨0, by omega⟩
  have h01 := congrFun hc0 ⟨1, by omega⟩
  have h11 := congrFun hc1 ⟨1, by omega⟩
  simp only [stdBasis, if_true, show ¬ (1 = 0) by omega, if_false] at h00 h01 h11
  have hc0nz : c0 ≠ K.zero := ne_zero_of_mul_eq_one_left K h00.symm
  have hv1 : v ⟨1, by omega⟩ = K.zero := eq_zero_of_mul_eq_zero_left K hc0nz h01.symm
  rw [hv1, mul_zero] at h11
  exact K.zero_ne_one h11.symm

private theorem jordan2_sq (K : FieldData) :
    matMul K (jordanBlock K 2) (jordanBlock K 2) = matZero K 2 2 := by
  funext a b
  have h := wordEval_strictUpper_vanish K (jordanBlock_strictUpper K 2)
    (jordanBlock_strictUpper K 2) [false, false] a b
    (by simp only [List.length_cons, List.length_nil]; omega)
  simp only [wordEval, matMul_id] at h
  exact h

private theorem pillar4a_mem (K : FieldData) (lam mu : K.carrier)
    (h : lam ≠ K.zero ∨ mu ≠ K.zero) :
    IsCentralPoint
      ⟨matSmul K lam (jordanBlock K 2), matSmul K mu (jordanBlock K 2),
       fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsMomentZero
    simp only [matMul_zero, matAdd_zero]
    apply matComm_eq_zero_of_comm
    rw [smul_matMul, matMul_smul, smul_matMul, matMul_smul, jordan2_sq]
    funext _ _
    simp only [matSmul, matZero, mul_zero]
  · intro S hS hB1 hB2 hi
    have he1 : S (stdBasis K 2 ⟨1, by omega⟩) := by
      have hcol := hi ⟨0, Nat.zero_lt_one⟩
      have heq : (fun a => lastBasisVec K 2 a) = stdBasis K 2 ⟨1, by omega⟩ := by
        funext a
        simp only [lastBasisVec, stdBasis]
        by_cases ha : a.val = 1
        · have h1 : a.val + 1 = 2 := by omega
          simp only [if_pos h1, if_pos ha]
        · have h1 : a.val + 1 ≠ 2 := by omega
          simp only [if_neg h1, if_neg ha]
      rw [heq] at hcol
      exact hcol
    have he0 : S (stdBasis K 2 ⟨0, by omega⟩) := by
      cases h with
      | inl hlam =>
          have hv := hB1 _ he1
          have hmv : matVec K (matSmul K lam (jordanBlock K 2)) (stdBasis K 2 ⟨1, by omega⟩) =
              fun a => K.mul lam (stdBasis K 2 ⟨0, by omega⟩ a) := by
            rw [matVec_stdBasis]
            funext a
            simp only [matSmul, jordanBlock, stdBasis]
            by_cases ha : a.val = 0
            · have h1 : a.val + 1 = 1 := by omega
              simp only [if_pos h1, if_pos ha]
            · have h1 : a.val + 1 ≠ 1 := by omega
              simp only [if_neg h1, if_neg ha]
          rw [hmv] at hv
          have hsc := hS.2.2 (K.inv lam) _ hv
          have heq : (fun a => K.mul (K.inv lam) (K.mul lam (stdBasis K 2 ⟨0, by omega⟩ a))) =
              stdBasis K 2 ⟨0, by omega⟩ := by
            funext a
            rw [← K.mul_assoc, inv_mul K hlam, K.one_mul]
          rw [heq] at hsc
          exact hsc
      | inr hmu =>
          have hv := hB2 _ he1
          have hmv : matVec K (matSmul K mu (jordanBlock K 2)) (stdBasis K 2 ⟨1, by omega⟩) =
              fun a => K.mul mu (stdBasis K 2 ⟨0, by omega⟩ a) := by
            rw [matVec_stdBasis]
            funext a
            simp only [matSmul, jordanBlock, stdBasis]
            by_cases ha : a.val = 0
            · have h1 : a.val + 1 = 1 := by omega
              simp only [if_pos h1, if_pos ha]
            · have h1 : a.val + 1 ≠ 1 := by omega
              simp only [if_neg h1, if_neg ha]
          rw [hmv] at hv
          have hsc := hS.2.2 (K.inv mu) _ hv
          have heq : (fun a => K.mul (K.inv mu) (K.mul mu (stdBasis K 2 ⟨0, by omega⟩ a))) =
              stdBasis K 2 ⟨0, by omega⟩ := by
            funext a
            rw [← K.mul_assoc, inv_mul K hmu, K.one_mul]
          rw [heq] at hsc
          exact hsc
    exact subspace_all_of_stdBasis K 2 hS (fin2_forall he0 he1)
  · refine ⟨fun _ => zero_matMul K _, ?_, ?_, ?_⟩
    · simp only [matTrace, finSum_two, matSmul, jordanBlock, show ¬ (0 + 1 = 0) by omega,
        show ¬ (1 + 1 = 1) by omega, if_false, mul_zero, K.zero_add]
    · simp only [matTrace, finSum_two, matSmul, jordanBlock, show ¬ (0 + 1 = 0) by omega,
        show ¬ (1 + 1 = 1) by omega, if_false, mul_zero, K.zero_add]
    · intro w hw
      have hsu : ∀ s : K.carrier, isStrictUpper K (matSmul K s (jordanBlock K 2)) := by
        intro s a b hab
        simp only [matSmul, jordanBlock_strictUpper K 2 a b hab, mul_zero]
      funext a b
      exact wordEval_strictUpper_vanish K (hsu lam) (hsu mu) w a b (by omega)

private theorem pillar4a_orbit_iff (K : FieldData)
    (lam1 mu1 lam2 mu2 : K.carrier) :
    GLOrbitEquiv
      ⟨matSmul K lam1 (jordanBlock K 2), matSmul K mu1 (jordanBlock K 2),
       fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩
      ⟨matSmul K lam2 (jordanBlock K 2), matSmul K mu2 (jordanBlock K 2),
       fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩ ↔
    ∃ c : K.carrier, c ≠ K.zero ∧ lam2 = K.mul c lam1 ∧ mu2 = K.mul c mu1 := by
  constructor
  · rintro ⟨g, hg⟩
    have hB1 : matMul K (matMul K g.val (matSmul K lam1 (jordanBlock K 2))) g.inv =
        matSmul K lam2 (jordanBlock K 2) := congrArg ADHMQuadruple.B1 hg
    have hB2 : matMul K (matMul K g.val (matSmul K mu1 (jordanBlock K 2))) g.inv =
        matSmul K mu2 (jordanBlock K 2) := congrArg ADHMQuadruple.B2 hg
    have hi : matMul K g.val (fun a _ => lastBasisVec K 2 a) =
        fun a _ => lastBasisVec K 2 a := congrArg ADHMQuadruple.i hg
    -- g * e_1 = e_1 gives g 0 1 = 0 and g 1 1 = 1
    have hg01 : g.val ⟨0, by omega⟩ ⟨1, by omega⟩ = K.zero := by
      have h := congrFun (congrFun hi ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [matMul, finSum_two, lastBasisVec, show ¬ (0 + 1 = 2) by omega,
        show (1 + 1 = 2) by omega, if_false, if_true, mul_zero, mul_one, K.zero_add] at h
      exact h
    have hg11 : g.val ⟨1, by omega⟩ ⟨1, by omega⟩ = K.one := by
      have h := congrFun (congrFun hi ⟨1, by omega⟩) ⟨0, by omega⟩
      simp only [matMul, finSum_two, lastBasisVec, show ¬ (0 + 1 = 2) by omega,
        show (1 + 1 = 2) by omega, if_false, if_true, mul_zero, mul_one, K.zero_add] at h
      exact h
    have hmul00 := congrFun (congrFun g.mul_inv ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [matMul, matId, finSum_two, if_true, hg01, zero_mul, add_zero] at hmul00
    have hg00nz : g.val ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ K.zero :=
      ne_zero_of_mul_eq_one_left K hmul00
    have hmul01 := congrFun (congrFun g.mul_inv ⟨0, by omega⟩) ⟨1, by omega⟩
    simp only [matMul, matId, finSum_two, show ¬ (0 = 1) by omega, if_false,
      hg01, zero_mul, add_zero] at hmul01
    have hgi01 : g.inv ⟨0, by omega⟩ ⟨1, by omega⟩ = K.zero :=
      eq_zero_of_mul_eq_zero_left K hg00nz hmul01
    have hmul11 := congrFun (congrFun g.mul_inv ⟨1, by omega⟩) ⟨1, by omega⟩
    simp only [matMul, matId, finSum_two, if_true, hgi01, mul_zero, K.zero_add,
      hg11, K.one_mul] at hmul11
    -- Now read entry (0, 1) of hB1 and hB2
    have hstep : ∀ (s1 s2 : K.carrier),
        matMul K (matMul K g.val (matSmul K s1 (jordanBlock K 2))) g.inv =
        matSmul K s2 (jordanBlock K 2) →
        s2 = K.mul (g.val ⟨0, by omega⟩ ⟨0, by omega⟩) s1 := by
      intro s1 s2 heq
      have h := congrFun (congrFun heq ⟨0, by omega⟩) ⟨1, by omega⟩
      simp only [matMul, matSmul, jordanBlock, finSum_two,
        show ¬ (0 + 1 = 0) by omega, show (0 + 1 = 1) by omega,
        show ¬ (1 + 1 = 0) by omega, show ¬ (1 + 1 = 1) by omega,
        if_false, if_true, mul_zero, zero_mul, mul_one, add_zero, K.zero_add,
        hmul11] at h
      exact h.symm
    exact ⟨g.val ⟨0, by omega⟩ ⟨0, by omega⟩, hg00nz, hstep lam1 lam2 hB1, hstep mu1 mu2 hB2⟩
  · rintro ⟨c, hc, hlam, hmu⟩
    let gVal : Mat K 2 2 := fun a b =>
      if a.val = 0 ∧ b.val = 0 then c
      else if a.val = 1 ∧ b.val = 1 then K.one
      else K.zero
    let gInv : Mat K 2 2 := fun a b =>
      if a.val = 0 ∧ b.val = 0 then K.inv c
      else if a.val = 1 ∧ b.val = 1 then K.one
      else K.zero
    let g : GLMat K 2 :=
      { val := gVal
        inv := gInv
        mul_inv := by
          funext a b
          revert a b
          refine fin2_forall2 ?_ ?_ ?_ ?_ <;>
            simp [gVal, gInv, matMul, matId, finSum_two, mul_zero, zero_mul, add_zero,
              K.zero_add, K.one_mul, K.mul_inv c hc]
        inv_mul := by
          funext a b
          revert a b
          refine fin2_forall2 ?_ ?_ ?_ ?_ <;>
            simp [gVal, gInv, matMul, matId, finSum_two, mul_zero, zero_mul, add_zero,
              K.zero_add, K.one_mul, inv_mul K hc] }
    refine ⟨g, ?_⟩
    simp only [glAct]
    congr 1
    · funext a b
      revert a b
      refine fin2_forall2 ?_ ?_ ?_ ?_ <;>
        simp [g, gVal, gInv, matMul, matSmul, jordanBlock, finSum_two,
          mul_zero, zero_mul, add_zero, K.zero_add, mul_one, hlam]
    · funext a b
      revert a b
      refine fin2_forall2 ?_ ?_ ?_ ?_ <;>
        simp [g, gVal, gInv, matMul, matSmul, jordanBlock, finSum_two,
          mul_zero, zero_mul, add_zero, K.zero_add, mul_one, hmu]
    · funext a b
      revert a b
      refine fin2_fin1_forall ?_ ?_ <;>
        simp [g, gVal, matMul, lastBasisVec, finSum_two, mul_zero, zero_mul, K.zero_add, K.one_mul]
    · rw [zero_matMul]

private theorem pillar4a_surj (K : FieldData)
    (hdec : ∀ a b : K.carrier, Decidable (a = b))
    (Q : ADHMQuadruple K 2 1) (hQ : IsCentralPoint Q) :
    ∃ lam mu : K.carrier, (lam ≠ K.zero ∨ mu ≠ K.zero) ∧
      GLOrbitEquiv Q
        ⟨matSmul K lam (jordanBlock K 2), matSmul K mu (jordanBlock K 2),
         fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩ := by
  have : DecidableEq K.carrier := hdec
  have hj := (pillar1_j_and_comm K 2 1 Q hQ).1
  rcases hQ with ⟨_, hStab, hCent⟩
  let v : Fin 2 → K.carrier := fun a => Q.i a ⟨0, Nat.zero_lt_one⟩
  let u1 : Fin 2 → K.carrier := matVec K Q.B1 v
  let u2 : Fin 2 → K.carrier := matVec K Q.B2 v
  have hB1sq : matMul K Q.B1 Q.B1 = matZero K 2 2 := by
    have h := hCent.2.2.2 [false, false] rfl
    simp only [wordEval, matMul_id] at h
    exact h
  have hB2sq : matMul K Q.B2 Q.B2 = matZero K 2 2 := by
    have h := hCent.2.2.2 [true, true] rfl
    simp only [wordEval, matMul_id] at h
    exact h
  have hB1B2 : matMul K Q.B1 Q.B2 = matZero K 2 2 := by
    have h := hCent.2.2.2 [false, true] rfl
    simp only [wordEval, matMul_id] at h
    exact h
  have hB2B1 : matMul K Q.B2 Q.B1 = matZero K 2 2 := by
    have h := hCent.2.2.2 [true, false] rfl
    simp only [wordEval, matMul_id] at h
    exact h
  -- Helper: given a nonzero vector u ∈ {u1, u2} killed by both B1 and B2, construct GL_2 base change
  have hbuild : ∀ (u : Fin 2 → K.carrier),
      (u ⟨0, by omega⟩ ≠ K.zero ∨ u ⟨1, by omega⟩ ≠ K.zero) →
      matVec K Q.B1 u = (fun _ => K.zero) →
      matVec K Q.B2 u = (fun _ => K.zero) →
      (u = u1 ∨ u = u2) →
      ∃ lam mu : K.carrier, (lam ≠ K.zero ∨ mu ≠ K.zero) ∧
        GLOrbitEquiv Q
          ⟨matSmul K lam (jordanBlock K 2), matSmul K mu (jordanBlock K 2),
           fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩ := by
    intro u hunz hB1u hB2u huor
    -- Show det = u 0 * v 1 - u 1 * v 0 ≠ 0
    let det := K.add (K.mul (u ⟨0, by omega⟩) (v ⟨1, by omega⟩))
                     (K.neg (K.mul (u ⟨1, by omega⟩) (v ⟨0, by omega⟩)))
    have hdet : det ≠ K.zero := by
      intro hdet0
      have hcross : K.mul (u ⟨0, by omega⟩) (v ⟨1, by omega⟩) =
          K.mul (u ⟨1, by omega⟩) (v ⟨0, by omega⟩) :=
        eq_of_add_neg_eq_zero K hdet0
      have hprop : ∃ c : K.carrier, v = fun a => K.mul c (u a) := by
        cases hunz with
        | inl hu0 =>
            refine ⟨K.mul (v ⟨0, by omega⟩) (K.inv (u ⟨0, by omega⟩)), ?_⟩
            funext a
            revert a
            refine fin2_forall ?_ ?_
            · rw [K.mul_assoc, inv_mul K hu0, mul_one]
            · calc
                v ⟨1, by omega⟩
                    = K.mul (K.inv (u ⟨0, by omega⟩))
                        (K.mul (u ⟨0, by omega⟩) (v ⟨1, by omega⟩)) := by
                      rw [← K.mul_assoc, inv_mul K hu0, K.one_mul]
                _ = K.mul (K.inv (u ⟨0, by omega⟩))
                        (K.mul (u ⟨1, by omega⟩) (v ⟨0, by omega⟩)) := by rw [hcross]
                _ = K.mul (K.mul (v ⟨0, by omega⟩) (K.inv (u ⟨0, by omega⟩)))
                        (u ⟨1, by omega⟩) := by
                      rw [K.mul_comm (u ⟨1, by omega⟩) (v ⟨0, by omega⟩),
                          ← K.mul_assoc, K.mul_comm (K.inv _) (v _), K.mul_assoc,
                          K.mul_comm (K.inv _) (u _), ← K.mul_assoc,
                          K.mul_comm (v _) (u _), K.mul_assoc]
        | inr hu1 =>
            refine ⟨K.mul (v ⟨1, by omega⟩) (K.inv (u ⟨1, by omega⟩)), ?_⟩
            funext a
            revert a
            refine fin2_forall ?_ ?_
            · calc
                v ⟨0, by omega⟩
                    = K.mul (K.inv (u ⟨1, by omega⟩))
                        (K.mul (u ⟨1, by omega⟩) (v ⟨0, by omega⟩)) := by
                      rw [← K.mul_assoc, inv_mul K hu1, K.one_mul]
                _ = K.mul (K.inv (u ⟨1, by omega⟩))
                        (K.mul (u ⟨0, by omega⟩) (v ⟨1, by omega⟩)) := by rw [← hcross]
                _ = K.mul (K.mul (v ⟨1, by omega⟩) (K.inv (u ⟨1, by omega⟩)))
                        (u ⟨0, by omega⟩) := by
                      rw [K.mul_comm (u ⟨0, by omega⟩) (v ⟨1, by omega⟩),
                          ← K.mul_assoc, K.mul_comm (K.inv _) (v _), K.mul_assoc,
                          K.mul_comm (K.inv _) (u _), ← K.mul_assoc,
                          K.mul_comm (v _) (u _), K.mul_assoc]
            · rw [K.mul_assoc, inv_mul K hu1, mul_one]
      rcases hprop with ⟨c, hvc⟩
      have hu0eq : u = fun _ => K.zero := by
        cases huor with
        | inl h =>
            rw [h]
            show matVec K Q.B1 v = fun _ => K.zero
            rw [hvc, matVec_smul, hB1u]
            funext _
            exact mul_zero K c
        | inr h =>
            rw [h]
            show matVec K Q.B2 v = fun _ => K.zero
            rw [hvc, matVec_smul, hB2u]
            funext _
            exact mul_zero K c
      cases hunz with
      | inl h0 => exact h0 (congrFun hu0eq ⟨0, by omega⟩)
      | inr h1 => exact h1 (congrFun hu0eq ⟨1, by omega⟩)
    -- Construct h = [u | v] and g = h⁻¹
    let hMat : Mat K 2 2 := fun a b => if b.val = 0 then u a else v a
    let idet := K.inv det
    let gMat : Mat K 2 2 := fun a b =>
      if a.val = 0 then
        if b.val = 0 then K.mul idet (v ⟨1, by omega⟩)
        else K.mul idet (K.neg (v ⟨0, by omega⟩))
      else
        if b.val = 0 then K.mul idet (K.neg (u ⟨1, by omega⟩))
        else K.mul idet (u ⟨0, by omega⟩)
    have hhg : matMul K hMat gMat = matId K 2 := by
      funext a b
      revert a b
      refine fin2_forall2 ?_ ?_ ?_ ?_
      · simp only [matMul, hMat, gMat, matId, finSum_two, if_true, show ¬ (1 = 0) by omega, if_false]
        calc
          K.add (K.mul (u ⟨0, by omega⟩) (K.mul idet (v ⟨1, by omega⟩)))
                (K.mul (v ⟨0, by omega⟩) (K.mul idet (K.neg (u ⟨1, by omega⟩))))
              = K.mul idet (K.add (K.mul (u ⟨0, by omega⟩) (v ⟨1, by omega⟩))
                                  (K.neg (K.mul (u ⟨1, by omega⟩) (v ⟨0, by omega⟩)))) := by
                rw [mul_comm_left K (u ⟨0, by omega⟩) idet,
                    mul_comm_left K (v ⟨0, by omega⟩) idet,
                    mul_neg, K.mul_comm (v ⟨0, by omega⟩) (u ⟨1, by omega⟩),
                    ← K.left_distrib]
          _ = K.one := inv_mul K hdet
      · simp only [matMul, hMat, gMat, matId, finSum_two, if_true, show ¬ (1 = 0) by omega,
          show ¬ (0 = 1) by omega, if_false]
        rw [mul_comm_left K (u ⟨0, by omega⟩) idet,
            mul_comm_left K (v ⟨0, by omega⟩) idet,
            ← K.left_distrib, mul_neg, K.mul_comm (v ⟨0, by omega⟩) (u ⟨0, by omega⟩),
            neg_add, mul_zero]
      · simp only [matMul, hMat, gMat, matId, finSum_two, if_true, show ¬ (1 = 0) by omega, if_false]
        rw [mul_comm_left K (u ⟨1, by omega⟩) idet,
            mul_comm_left K (v ⟨1, by omega⟩) idet,
            ← K.left_distrib, mul_neg, K.mul_comm (v ⟨1, by omega⟩) (u ⟨1, by omega⟩),
            K.add_neg, mul_zero]
      · simp only [matMul, hMat, gMat, matId, finSum_two, if_true, show ¬ (1 = 0) by omega, if_false]
        calc
          K.add (K.mul (u ⟨1, by omega⟩) (K.mul idet (K.neg (v ⟨0, by omega⟩))))
                (K.mul (v ⟨1, by omega⟩) (K.mul idet (u ⟨0, by omega⟩)))
              = K.mul idet (K.add (K.mul (u ⟨0, by omega⟩) (v ⟨1, by omega⟩))
                                  (K.neg (K.mul (u ⟨1, by omega⟩) (v ⟨0, by omega⟩)))) := by
                rw [K.add_comm,
                    mul_comm_left K (v ⟨1, by omega⟩) idet,
                    mul_comm_left K (u ⟨1, by omega⟩) idet,
                    K.mul_comm (v ⟨1, by omega⟩) (u ⟨0, by omega⟩),
                    mul_neg, ← K.left_distrib]
          _ = K.one := inv_mul K hdet
    have hgh : matMul K gMat hMat = matId K 2 := by
      funext a b
      revert a b
      refine fin2_forall2 ?_ ?_ ?_ ?_
      · simp only [matMul, hMat, gMat, matId, finSum_two, if_true, show ¬ (1 = 0) by omega, if_false]
        calc
          K.add (K.mul (K.mul idet (v ⟨1, by omega⟩)) (u ⟨0, by omega⟩))
                (K.mul (K.mul idet (K.neg (v ⟨0, by omega⟩))) (u ⟨1, by omega⟩))
              = K.mul idet (K.add (K.mul (u ⟨0, by omega⟩) (v ⟨1, by omega⟩))
                                  (K.neg (K.mul (u ⟨1, by omega⟩) (v ⟨0, by omega⟩)))) := by
                rw [K.left_distrib, K.mul_assoc, K.mul_comm (v ⟨1, by omega⟩) (u ⟨0, by omega⟩),
                    K.mul_assoc, neg_mul, K.mul_comm (v ⟨0, by omega⟩) (u ⟨1, by omega⟩)]
          _ = K.one := inv_mul K hdet
      · simp only [matMul, hMat, gMat, matId, finSum_two, if_true, show ¬ (1 = 0) by omega,
          show ¬ (0 = 1) by omega, if_false]
        rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, neg_mul,
            K.mul_comm (v ⟨1, by omega⟩) (v ⟨0, by omega⟩), K.add_neg, mul_zero]
      · simp only [matMul, hMat, gMat, matId, finSum_two, if_true, show ¬ (1 = 0) by omega, if_false]
        rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, neg_mul,
            K.mul_comm (u ⟨1, by omega⟩) (u ⟨0, by omega⟩), neg_add, mul_zero]
      · simp only [matMul, hMat, gMat, matId, finSum_two, if_true, show ¬ (1 = 0) by omega, if_false]
        calc
          K.add (K.mul (K.mul idet (K.neg (u ⟨1, by omega⟩))) (v ⟨0, by omega⟩))
                (K.mul (K.mul idet (u ⟨0, by omega⟩)) (v ⟨1, by omega⟩))
              = K.mul idet (K.add (K.mul (u ⟨0, by omega⟩) (v ⟨1, by omega⟩))
                                  (K.neg (K.mul (u ⟨1, by omega⟩) (v ⟨0, by omega⟩)))) := by
                rw [K.add_comm, K.left_distrib, K.mul_assoc, K.mul_assoc, neg_mul]
          _ = K.one := inv_mul K hdet
    let g : GLMat K 2 := ⟨gMat, hMat, hgh, hhg⟩
    -- Compute Q' = glAct g Q
    let B1' := matMul K (matMul K gMat Q.B1) hMat
    let B2' := matMul K (matMul K gMat Q.B2) hMat
    have hB1'col0 : ∀ a : Fin 2, B1' a ⟨0, by omega⟩ = K.zero := by
      intro a
      have h1 : B1' a ⟨0, by omega⟩ = matVec K gMat (matVec K Q.B1 (fun x => hMat x ⟨0, by omega⟩)) a := by
        rw [← matVec_stdBasis K hMat ⟨0, by omega⟩, ← matVec_matMul K Q.B1 hMat,
            ← matVec_matMul K gMat, matVec_stdBasis, ← matMul_assoc]
      rw [h1]
      have hcol : (fun x => hMat x ⟨0, by omega⟩) = u := by funext x; rfl
      rw [hcol, hB1u, matVec_zero]
    have hB2'col0 : ∀ a : Fin 2, B2' a ⟨0, by omega⟩ = K.zero := by
      intro a
      have h1 : B2' a ⟨0, by omega⟩ = matVec K gMat (matVec K Q.B2 (fun x => hMat x ⟨0, by omega⟩)) a := by
        rw [← matVec_stdBasis K hMat ⟨0, by omega⟩, ← matVec_matMul K Q.B2 hMat,
            ← matVec_matMul K gMat, matVec_stdBasis, ← matMul_assoc]
      rw [h1]
      have hcol : (fun x => hMat x ⟨0, by omega⟩) = u := by funext x; rfl
      rw [hcol, hB2u, matVec_zero]
    have htr1 : matTrace K B1' = K.zero := by
      rw [matTrace_mul_comm, ← matMul_assoc, hhg, id_matMul]
      exact hCent.2.1
    have htr2 : matTrace K B2' = K.zero := by
      rw [matTrace_mul_comm, ← matMul_assoc, hhg, id_matMul]
      exact hCent.2.2.1
    have hB1'11 : B1' ⟨1, by omega⟩ ⟨1, by omega⟩ = K.zero := by
      simp only [matTrace, finSum_two, hB1'col0 ⟨0, by omega⟩, K.zero_add] at htr1
      exact htr1
    have hB2'11 : B2' ⟨1, by omega⟩ ⟨1, by omega⟩ = K.zero := by
      simp only [matTrace, finSum_two, hB2'col0 ⟨0, by omega⟩, K.zero_add] at htr2
      exact htr2
    let lam := B1' ⟨0, by omega⟩ ⟨1, by omega⟩
    let mu := B2' ⟨0, by omega⟩ ⟨1, by omega⟩
    have hB1'eq : B1' = matSmul K lam (jordanBlock K 2) := by
      funext a b
      revert a b
      refine fin2_forall2 ?_ ?_ ?_ ?_
      · simp only [matSmul, jordanBlock, show ¬ (0 + 1 = 0) by omega, if_false, mul_zero]
        exact hB1'col0 ⟨0, by omega⟩
      · simp only [matSmul, jordanBlock, show (0 + 1 = 1) by omega, if_true, mul_one, lam]
      · simp only [matSmul, jordanBlock, show ¬ (1 + 1 = 0) by omega, if_false, mul_zero]
        exact hB1'col0 ⟨1, by omega⟩
      · simp only [matSmul, jordanBlock, show ¬ (1 + 1 = 1) by omega, if_false, mul_zero]
        exact hB1'11
    have hB2'eq : B2' = matSmul K mu (jordanBlock K 2) := by
      funext a b
      revert a b
      refine fin2_forall2 ?_ ?_ ?_ ?_
      · simp only [matSmul, jordanBlock, show ¬ (0 + 1 = 0) by omega, if_false, mul_zero]
        exact hB2'col0 ⟨0, by omega⟩
      · simp only [matSmul, jordanBlock, show (0 + 1 = 1) by omega, if_true, mul_one, mu]
      · simp only [matSmul, jordanBlock, show ¬ (1 + 1 = 0) by omega, if_false, mul_zero]
        exact hB2'col0 ⟨1, by omega⟩
      · simp only [matSmul, jordanBlock, show ¬ (1 + 1 = 1) by omega, if_false, mul_zero]
        exact hB2'11
    have hnz : lam ≠ K.zero ∨ mu ≠ K.zero := by
      cases huor with
      | inl hu1 =>
          left
          have h1 : lam = K.one := by
            have hcol : (fun x => hMat x ⟨1, by omega⟩) = v := by funext x; rfl
            have h2 : B1' ⟨0, by omega⟩ ⟨1, by omega⟩ =
                matVec K gMat (matVec K Q.B1 v) ⟨0, by omega⟩ := by
              rw [← hcol, ← matVec_stdBasis K hMat ⟨1, by omega⟩,
                  ← matVec_matMul K Q.B1 hMat, ← matVec_matMul K gMat, matVec_stdBasis,
                  ← matMul_assoc]
            have h3 : matVec K gMat u ⟨0, by omega⟩ = K.one := by
              have hucol : u = fun x => hMat x ⟨0, by omega⟩ := by funext x; rfl
              rw [hucol, ← matVec_stdBasis K hMat ⟨0, by omega⟩, ← matVec_matMul, hgh,
                  matVec_id]
              rfl
            change B1' ⟨0, by omega⟩ ⟨1, by omega⟩ = K.one
            rw [h2]
            change matVec K gMat u1 ⟨0, by omega⟩ = K.one
            rw [← hu1]
            exact h3
          rw [h1]
          exact Ne.symm K.zero_ne_one
      | inr hu2 =>
          right
          have h1 : mu = K.one := by
            have hcol : (fun x => hMat x ⟨1, by omega⟩) = v := by funext x; rfl
            have h2 : B2' ⟨0, by omega⟩ ⟨1, by omega⟩ =
                matVec K gMat (matVec K Q.B2 v) ⟨0, by omega⟩ := by
              rw [← hcol, ← matVec_stdBasis K hMat ⟨1, by omega⟩,
                  ← matVec_matMul K Q.B2 hMat, ← matVec_matMul K gMat, matVec_stdBasis,
                  ← matMul_assoc]
            have h3 : matVec K gMat u ⟨0, by omega⟩ = K.one := by
              have hucol : u = fun x => hMat x ⟨0, by omega⟩ := by funext x; rfl
              rw [hucol, ← matVec_stdBasis K hMat ⟨0, by omega⟩, ← matVec_matMul, hgh,
                  matVec_id]
              rfl
            change B2' ⟨0, by omega⟩ ⟨1, by omega⟩ = K.one
            rw [h2]
            change matVec K gMat u2 ⟨0, by omega⟩ = K.one
            rw [← hu2]
            exact h3
          rw [h1]
          exact Ne.symm K.zero_ne_one
    have hi' : matMul K gMat Q.i = fun a _ => lastBasisVec K 2 a := by
      funext a b
      have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hb
      have hcol : (fun x => Q.i x ⟨0, Nat.zero_lt_one⟩) = fun x => hMat x ⟨1, by omega⟩ := by
        funext x; rfl
      have h1 : matMul K gMat Q.i a ⟨0, Nat.zero_lt_one⟩ =
          matVec K gMat (fun x => hMat x ⟨1, by omega⟩) a := by
        rw [← hcol]
        rfl
      rw [h1, ← matVec_stdBasis K hMat ⟨1, by omega⟩, ← matVec_matMul, hgh, matVec_id]
      clear h1
      revert a
      exact fin2_forall rfl rfl
    have hj' : matMul K Q.j hMat = matZero K 1 2 := by
      rw [hj, zero_matMul]
    exact ⟨lam, mu, hnz, g,
      congr (congr (congr (congrArg ADHMQuadruple.mk hB1'eq) hB2'eq) hi') hj'⟩
  -- Case split on whether u1 ≠ 0 or u2 ≠ 0 using DecidableEq
  by_cases hu10 : u1 ⟨0, by omega⟩ ≠ K.zero
  · exact hbuild u1 (Or.inl hu10)
      (by simp only [u1, ← matVec_matMul, hB1sq, zero_matVec])
      (by simp only [u1, ← matVec_matMul, hB2B1, zero_matVec])
      (Or.inl rfl)
  · by_cases hu11 : u1 ⟨1, by omega⟩ ≠ K.zero
    · exact hbuild u1 (Or.inr hu11)
        (by simp only [u1, ← matVec_matMul, hB1sq, zero_matVec])
        (by simp only [u1, ← matVec_matMul, hB2B1, zero_matVec])
        (Or.inl rfl)
    · by_cases hu20 : u2 ⟨0, by omega⟩ ≠ K.zero
      · exact hbuild u2 (Or.inl hu20)
          (by simp only [u2, ← matVec_matMul, hB1B2, zero_matVec])
          (by simp only [u2, ← matVec_matMul, hB2sq, zero_matVec])
          (Or.inr rfl)
      · by_cases hu21 : u2 ⟨1, by omega⟩ ≠ K.zero
        · exact hbuild u2 (Or.inr hu21)
            (by simp only [u2, ← matVec_matMul, hB1B2, zero_matVec])
            (by simp only [u2, ← matVec_matMul, hB2sq, zero_matVec])
            (Or.inr rfl)
        · -- Both u1 = 0 and u2 = 0 contradicts stability!
          exfalso
          have hu1z : u1 = fun _ => K.zero := by
            funext a
            revert a
            refine fin2_forall ?_ ?_
            · exact Decidable.of_not_not hu10
            · exact Decidable.of_not_not hu11
          have hu2z : u2 = fun _ => K.zero := by
            funext a
            revert a
            refine fin2_forall ?_ ?_
            · exact Decidable.of_not_not hu20
            · exact Decidable.of_not_not hu21
          let S : (Fin 2 → K.carrier) → Prop :=
            fun w => ∃ c : K.carrier, w = fun a => K.mul c (v a)
          have hS : IsSubspace K 2 S := by
            refine ⟨⟨K.zero, by funext a; exact (zero_mul K (v a)).symm⟩, ?_, ?_⟩
            · rintro w1 w2 ⟨c1, rfl⟩ ⟨c2, rfl⟩
              exact ⟨K.add c1 c2, by funext a; exact (right_distrib K c1 c2 (v a)).symm⟩
            · rintro c w ⟨c1, rfl⟩
              exact ⟨K.mul c c1, by funext a; exact (K.mul_assoc c c1 (v a)).symm⟩
          have h1 : ∀ w, S w → S (matVec K Q.B1 w) := by
            rintro w ⟨c, rfl⟩
            rw [matVec_smul]
            change S (fun a => K.mul c (u1 a))
            rw [hu1z]
            have h0 : (fun _ : Fin 2 => K.mul c K.zero) = fun _ => K.zero := by
              funext _; exact mul_zero K c
            rw [h0]
            exact hS.1
          have h2 : ∀ w, S w → S (matVec K Q.B2 w) := by
            rintro w ⟨c, rfl⟩
            rw [matVec_smul]
            change S (fun a => K.mul c (u2 a))
            rw [hu2z]
            have h0 : (fun _ : Fin 2 => K.mul c K.zero) = fun _ => K.zero := by
              funext _; exact mul_zero K c
            rw [h0]
            exact hS.1
          have hi : ∀ b : Fin 1, S (fun a => Q.i a b) := by
            intro b
            have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
            subst hb
            exact ⟨K.one, by funext a; exact (K.one_mul (v a)).symm⟩
          rcases hStab S hS h1 h2 hi (stdBasis K 2 ⟨0, by omega⟩) with ⟨c0, hc0⟩
          rcases hStab S hS h1 h2 hi (stdBasis K 2 ⟨1, by omega⟩) with ⟨c1, hc1⟩
          have h00 := congrFun hc0 ⟨0, by omega⟩
          have h01 := congrFun hc0 ⟨1, by omega⟩
          have h11 := congrFun hc1 ⟨1, by omega⟩
          simp only [stdBasis, if_true, show ¬ (1 = 0) by omega, if_false] at h00 h01 h11
          have hc0nz : c0 ≠ K.zero := ne_zero_of_mul_eq_one_left K h00.symm
          have hv1 : v ⟨1, by omega⟩ = K.zero := eq_zero_of_mul_eq_zero_left K hc0nz h01.symm
          rw [hv1, mul_zero] at h11
          exact K.zero_ne_one h11.symm

/-! ## Section 7: Pillar 4b — Singularity at `p₀(n, r)` for `n ≥ 2, r ≥ n` -/

private theorem pillar4b_origin_mem (K : FieldData) (n r : Nat) (hn : 2 ≤ n) (hnr : n ≤ r) :
    IsCentralPoint (originQuad K n r) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsMomentZero originQuad
    simp only [matComm_zero_left, matMul_zero, matAdd_zero]
  · intro S hS _ _ hi
    apply subspace_all_of_stdBasis K n hS
    intro k
    have hcol := hi ⟨k.val, by omega⟩
    exact hcol
  · refine ⟨fun _ => zero_matMul K _, matTrace_zero K n, matTrace_zero K n, ?_⟩
    intro w hw
    cases w with
    | nil => simp at hw; omega
    | cons b ws =>
        cases b <;> simp only [originQuad, wordEval, zero_matMul]

private theorem pillar4b_dj_zero (K : FieldData) {n r : Nat} (hnr : n ≤ r)
    (v : CentralFiberTangent K (originQuad K n r)) :
    v.dj = matZero K r n := by
  have hji := v.lin_ji
  simp only [originQuad, zero_matMul, matAdd_zero] at hji
  funext b a
  have h := congrFun (congrFun hji b) ⟨a.val, by omega⟩
  simp only [matMul, stdFraming, matZero] at h
  rw [finSum_single K (fun c => K.mul (v.dj b c) (if c.val = a.val then K.one else K.zero)) a] at h
  · simp only [if_true, mul_one] at h
    exact h
  · intro c hc
    simp only [if_neg hc, mul_zero]

private theorem pillar4b_gauge_iff (K : FieldData) {n r : Nat} (hnr : n ≤ r)
    (v1 v2 : CentralFiberTangent K (originQuad K n r)) :
    TangentGaugeEquiv v1 v2 ↔
    v1.dB1 = v2.dB1 ∧ v1.dB2 = v2.dB2 ∧
    (∀ (a : Fin n) (b : Fin (r - n)),
      v1.di a ⟨n + b.val, by omega⟩ = v2.di a ⟨n + b.val, by omega⟩) := by
  constructor
  · rintro ⟨A, hB1, hB2, hdi, _⟩
    simp only [originQuad, matComm_zero_right, matAdd_zero] at hB1 hB2
    refine ⟨hB1.symm, hB2.symm, ?_⟩
    intro a b
    have h := congrFun (congrFun hdi a) ⟨n + b.val, by omega⟩
    simp only [originQuad, matAdd, matMul, stdFraming] at h
    have h0 : finSum K n (fun c =>
        K.mul (A a c) (if c.val = n + b.val then K.one else K.zero)) = K.zero := by
      rw [finSum_congr K (g := fun _ => K.zero) (fun c => by
        have hne : c.val ≠ n + b.val := by omega
        simp only [if_neg hne, mul_zero])]
      exact finSum_zero K n
    rw [h0, add_zero] at h
    exact h.symm
  · rintro ⟨hB1, hB2, htail⟩
    let A : Mat K n n := fun a c => K.add (v2.di a ⟨c.val, by omega⟩) (K.neg (v1.di a ⟨c.val, by omega⟩))
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · simp only [originQuad, matComm_zero_right, matAdd_zero, hB1]
    · simp only [originQuad, matComm_zero_right, matAdd_zero, hB2]
    · funext a b
      simp only [originQuad, matAdd, matMul, stdFraming]
      by_cases hb : b.val < n
      · rw [finSum_single K (fun c => K.mul (A a c) (if c.val = b.val then K.one else K.zero))
          ⟨b.val, hb⟩]
        · simp only [if_true, mul_one, A]
          rw [K.add_comm (v2.di a b) (K.neg (v1.di a b)), ← K.add_assoc, K.add_neg, K.zero_add]
        · intro c hc
          simp only [if_neg hc, mul_zero]
      · have h0 : finSum K n (fun c =>
            K.mul (A a c) (if c.val = b.val then K.one else K.zero)) = K.zero := by
          rw [finSum_congr K (g := fun _ => K.zero) (fun c => by
            have hne : c.val ≠ b.val := by omega
            simp only [if_neg hne, mul_zero])]
          exact finSum_zero K n
        rw [h0, add_zero]
        have h1 := htail a ⟨b.val - n, by omega⟩
        have hfin : (⟨n + (b.val - n), by omega⟩ : Fin r) = b := Fin.ext (by dsimp; omega)
        rw [hfin] at h1
        exact h1.symm
    · simp only [originQuad, zero_matMul, matNeg_zero, matAdd_zero,
        pillar4b_dj_zero K hnr v1, pillar4b_dj_zero K hnr v2]

private theorem trace_zero_last_entry (K : FieldData) {n : Nat} (hn : 1 ≤ n)
    (A : Mat K n n) (htr : matTrace K A = K.zero) :
    A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
    K.neg (finSum K (n - 1) (fun t => A ⟨t.val, by omega⟩ ⟨t.val, by omega⟩)) := by
  unfold matTrace at htr
  rw [finSum_split_last K hn] at htr
  exact eq_neg_of_add_eq_zero K htr

private theorem pillar4b_tangent_bijection (K : FieldData) (n r : Nat) (hn : 2 ≤ n) (hnr : n ≤ r) :
    ∃ (toCoord : CentralFiberTangent K (originQuad K n r) →
          (Fin (tangentCoordDim n r) → K.carrier))
      (fromCoord : (Fin (tangentCoordDim n r) → K.carrier) →
          CentralFiberTangent K (originQuad K n r)),
      (∀ v1 v2, TangentGaugeEquiv v1 v2 ↔ toCoord v1 = toCoord v2) ∧
      (∀ x, toCoord (fromCoord x) = x) := by
  have hn1 : 1 ≤ n := by omega
  have hnn : 1 ≤ n * n := Nat.le_trans (by omega) (two_le_sq hn)
  let m := n * n - 1
  have hm_eq : m + 1 = n * n := by omega
  let toCoord : CentralFiberTangent K (originQuad K n r) →
      (Fin (tangentCoordDim n r) → K.carrier) := fun v idx =>
    if h1 : idx.val < m then
      v.dB1 ⟨idx.val / n, by
        have : idx.val < n * n := by omega
        exact Nat.div_lt_of_lt_mul this⟩
            ⟨idx.val % n, Nat.mod_lt _ (by omega)⟩
    else if h2 : idx.val < 2 * m then
      let j := idx.val - m
      v.dB2 ⟨j / n, by
        have : j < n * n := by omega
        exact Nat.div_lt_of_lt_mul this⟩
            ⟨j % n, Nat.mod_lt _ (by omega)⟩
    else
      let k := idx.val - 2 * m
      have hrn : 0 < r - n := by
        have hlt : idx.val < 2 * (n * n - 1) + n * (r - n) := idx.isLt
        rcases Nat.eq_zero_or_pos (r - n) with h0 | hpos
        · rw [h0, Nat.mul_zero, Nat.add_zero] at hlt
          omega
        · exact hpos
      v.di ⟨k / (r - n), by
        have hlt := idx.isLt
        unfold tangentCoordDim at hlt
        have hk : k < n * (r - n) := by omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)⟩
           ⟨n + k % (r - n), by
        have := Nat.mod_lt k hrn
        omega⟩
  let fromCoord : (Fin (tangentCoordDim n r) → K.carrier) →
      CentralFiberTangent K (originQuad K n r) := fun x =>
    { dB1 := fun a b =>
        if hlast : a.val = n - 1 ∧ b.val = n - 1 then
          K.neg (finSum K (n - 1) (fun t =>
            x ⟨t.val * n + t.val, by
              have hlt : t.val * n + t.val < m := diag_lt_sq_sub_one hn t.isLt
              unfold tangentCoordDim
              omega⟩))
        else
          x ⟨a.val * n + b.val, by
            have hlt : a.val * n + b.val < m := pair_lt_sq_sub_one hn a.isLt b.isLt hlast
            unfold tangentCoordDim
            omega⟩
      dB2 := fun a b =>
        if hlast : a.val = n - 1 ∧ b.val = n - 1 then
          K.neg (finSum K (n - 1) (fun t =>
            x ⟨m + (t.val * n + t.val), by
              have hlt : t.val * n + t.val < m := diag_lt_sq_sub_one hn t.isLt
              unfold tangentCoordDim
              omega⟩))
        else
          x ⟨m + (a.val * n + b.val), by
            have hlt : a.val * n + b.val < m := pair_lt_sq_sub_one hn a.isLt b.isLt hlast
            unfold tangentCoordDim
            omega⟩
      di := fun a b =>
        if hb : b.val < n then K.zero
        else
          x ⟨2 * m + a.val * (r - n) + (b.val - n), by
            have hlt : a.val * (r - n) + (b.val - n) < n * (r - n) := by
              have hb1 : b.val - n < r - n := by omega
              have ha1 : a.val + 1 ≤ n := a.isLt
              calc
                a.val * (r - n) + (b.val - n)
                    < a.val * (r - n) + (r - n) := Nat.add_lt_add_left hb1 _
                _ = (a.val + 1) * (r - n) := by rw [Nat.succ_mul]
                _ ≤ n * (r - n) := Nat.mul_le_mul_right (r - n) ha1
            unfold tangentCoordDim
            omega⟩
      dj := matZero K r n
      lin_moment := by
        simp only [originQuad, matComm_zero_left, matComm_zero_right, matMul_zero, matAdd_zero]
      lin_trace1 := by
        unfold matTrace
        rw [finSum_split_last K hn1]
        have hpre :
            finSum K (n - 1) (fun t =>
              if h : t.val = n - 1 ∧ t.val = n - 1 then
                K.neg (finSum K (n - 1) (fun u => x ⟨u.val * n + u.val, by
                  have : u.val * n + u.val < m := diag_lt_sq_sub_one hn u.isLt
                  unfold tangentCoordDim; omega⟩))
              else
                x ⟨t.val * n + t.val, by
                  have : t.val * n + t.val < m := diag_lt_sq_sub_one hn t.isLt
                  unfold tangentCoordDim; omega⟩) =
            finSum K (n - 1) (fun t => x ⟨t.val * n + t.val, by
              have : t.val * n + t.val < m := diag_lt_sq_sub_one hn t.isLt
              unfold tangentCoordDim; omega⟩) := by
          refine finSum_congr K (fun t => ?_)
          have hne : ¬ (t.val = n - 1 ∧ t.val = n - 1) := by omega
          simp only [dif_neg hne]
        rw [hpre]
        dsimp only
        rw [dif_pos ⟨rfl, rfl⟩, K.add_neg]
      lin_trace2 := by
        unfold matTrace
        rw [finSum_split_last K hn1]
        have hpre :
            finSum K (n - 1) (fun t =>
              if h : t.val = n - 1 ∧ t.val = n - 1 then
                K.neg (finSum K (n - 1) (fun u => x ⟨m + (u.val * n + u.val), by
                  have : u.val * n + u.val < m := diag_lt_sq_sub_one hn u.isLt
                  unfold tangentCoordDim; omega⟩))
              else
                x ⟨m + (t.val * n + t.val), by
                  have : t.val * n + t.val < m := diag_lt_sq_sub_one hn t.isLt
                  unfold tangentCoordDim; omega⟩) =
            finSum K (n - 1) (fun t => x ⟨m + (t.val * n + t.val), by
              have : t.val * n + t.val < m := diag_lt_sq_sub_one hn t.isLt
              unfold tangentCoordDim; omega⟩) := by
          refine finSum_congr K (fun t => ?_)
          have hne : ¬ (t.val = n - 1 ∧ t.val = n - 1) := by omega
          simp only [dif_neg hne]
        rw [hpre]
        dsimp only
        rw [dif_pos ⟨rfl, rfl⟩, K.add_neg]
      lin_ji := by
        simp only [originQuad, zero_matMul, matAdd_zero] }
  refine ⟨toCoord, fromCoord, ?_, ?_⟩
  · intro v1 v2
    rw [pillar4b_gauge_iff K hnr]
    constructor
    · rintro ⟨hB1, hB2, htail⟩
      funext idx
      simp only [toCoord]
      by_cases h1 : idx.val < m
      · simp only [dif_pos h1, hB1]
      · by_cases h2 : idx.val < 2 * m
        · simp only [dif_neg h1, dif_pos h2, hB2]
        · simp only [dif_neg h1, dif_neg h2]
          have hrn : 0 < r - n := by
            have hlt : idx.val < 2 * (n * n - 1) + n * (r - n) := idx.isLt
            rcases Nat.eq_zero_or_pos (r - n) with h0 | hpos
            · rw [h0, Nat.mul_zero, Nat.add_zero] at hlt
              omega
            · exact hpos
          exact htail _ ⟨(idx.val - 2 * m) % (r - n), Nat.mod_lt _ hrn⟩
    · intro hcoord
      have hB1 : v1.dB1 = v2.dB1 := by
        have hnonlast : ∀ a b : Fin n, ¬ (a.val = n - 1 ∧ b.val = n - 1) →
            v1.dB1 a b = v2.dB1 a b := by
          intro a b hnl
          have hlt : a.val * n + b.val < m := pair_lt_sq_sub_one hn a.isLt b.isLt hnl
          have hc := congrFun hcoord ⟨a.val * n + b.val, by unfold tangentCoordDim; omega⟩
          simp only [toCoord, dif_pos hlt] at hc
          have hdiv : (a.val * n + b.val) / n = a.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
                Nat.div_eq_of_lt b.isLt, Nat.zero_add]
          have hmod : (a.val * n + b.val) % n = b.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
          have haeq : (⟨(a.val * n + b.val) / n, by
            have : a.val * n + b.val < n * n := by omega
            exact Nat.div_lt_of_lt_mul this⟩ : Fin n) = a := Fin.ext hdiv
          have hbeq : (⟨(a.val * n + b.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b :=
            Fin.ext hmod
          rw [haeq, hbeq] at hc
          exact hc
        funext a b
        by_cases hlast : a.val = n - 1 ∧ b.val = n - 1
        · have ha : a = ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext hlast.1
          have hb : b = ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext hlast.2
          rw [ha, hb]
          rw [trace_zero_last_entry K hn1 v1.dB1 v1.lin_trace1,
              trace_zero_last_entry K hn1 v2.dB1 v2.lin_trace1]
          congr 1
          exact finSum_congr K (fun t => hnonlast ⟨t.val, by omega⟩ ⟨t.val, by omega⟩ (by dsimp; omega))
        · exact hnonlast a b hlast
      have hB2 : v1.dB2 = v2.dB2 := by
        have hnonlast : ∀ a b : Fin n, ¬ (a.val = n - 1 ∧ b.val = n - 1) →
            v1.dB2 a b = v2.dB2 a b := by
          intro a b hnl
          have hlt : a.val * n + b.val < m := pair_lt_sq_sub_one hn a.isLt b.isLt hnl
          have h1 : ¬ (m + (a.val * n + b.val) < m) := by omega
          have h2 : m + (a.val * n + b.val) < 2 * m := by omega
          have hc := congrFun hcoord ⟨m + (a.val * n + b.val), by unfold tangentCoordDim; omega⟩
          simp only [toCoord, dif_neg h1, dif_pos h2, Nat.add_sub_cancel_left] at hc
          have hdiv : (a.val * n + b.val) / n = a.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
                Nat.div_eq_of_lt b.isLt, Nat.zero_add]
          have hmod : (a.val * n + b.val) % n = b.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
          have haeq : (⟨(a.val * n + b.val) / n, by
            have : a.val * n + b.val < n * n := by omega
            exact Nat.div_lt_of_lt_mul this⟩ : Fin n) = a := Fin.ext hdiv
          have hbeq : (⟨(a.val * n + b.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b :=
            Fin.ext hmod
          rw [haeq, hbeq] at hc
          exact hc
        funext a b
        by_cases hlast : a.val = n - 1 ∧ b.val = n - 1
        · have ha : a = ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext hlast.1
          have hb : b = ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext hlast.2
          rw [ha, hb]
          rw [trace_zero_last_entry K hn1 v1.dB2 v1.lin_trace2,
              trace_zero_last_entry K hn1 v2.dB2 v2.lin_trace2]
          congr 1
          exact finSum_congr K (fun t => hnonlast ⟨t.val, by omega⟩ ⟨t.val, by omega⟩ (by dsimp; omega))
        · exact hnonlast a b hlast
      have htail : ∀ (a : Fin n) (b : Fin (r - n)),
          v1.di a ⟨n + b.val, by omega⟩ = v2.di a ⟨n + b.val, by omega⟩ := by
        intro a b
        have hrn : 0 < r - n := Nat.lt_of_le_of_lt (Nat.zero_le b.val) b.isLt
        have hlt : a.val * (r - n) + b.val < n * (r - n) := by
          have ha1 : a.val + 1 ≤ n := a.isLt
          calc
            a.val * (r - n) + b.val
                < a.val * (r - n) + (r - n) := Nat.add_lt_add_left b.isLt _
            _ = (a.val + 1) * (r - n) := by rw [Nat.succ_mul]
            _ ≤ n * (r - n) := Nat.mul_le_mul_right (r - n) ha1
        have h1 : ¬ (2 * m + (a.val * (r - n) + b.val) < m) := by omega
        have h2 : ¬ (2 * m + (a.val * (r - n) + b.val) < 2 * m) := by omega
        have hc := congrFun hcoord
          ⟨2 * m + (a.val * (r - n) + b.val), by unfold tangentCoordDim; omega⟩
        simp only [toCoord, dif_neg h1, dif_neg h2, Nat.add_sub_cancel_left] at hc
        have hdiv : (a.val * (r - n) + b.val) / (r - n) = a.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hrn,
              Nat.div_eq_of_lt b.isLt, Nat.zero_add]
        have hmod : (a.val * (r - n) + b.val) % (r - n) = b.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
        have haeq : (⟨(a.val * (r - n) + b.val) / (r - n), by
          have hlt' : a.val * (r - n) + b.val < (r - n) * n := by
            rw [Nat.mul_comm (r - n) n]
            exact hlt
          exact Nat.div_lt_of_lt_mul hlt'⟩ : Fin n) = a :=
          Fin.ext hdiv
        have hbeq : (⟨n + (a.val * (r - n) + b.val) % (r - n), by
          have := Nat.mod_lt (a.val * (r - n) + b.val) hrn
          omega⟩ : Fin r) = ⟨n + b.val, by omega⟩ := Fin.ext (by dsimp; rw [hmod])
        rw [haeq, hbeq] at hc
        exact hc
      exact ⟨hB1, hB2, htail⟩
  · intro x
    funext idx
    simp only [toCoord, fromCoord]
    by_cases h1 : idx.val < m
    · simp only [dif_pos h1]
      have hnl : ¬ (idx.val / n = n - 1 ∧ idx.val % n = n - 1) := by
        rintro ⟨hd, hmo⟩
        have hdm := Nat.div_add_mod idx.val n
        rw [hd, hmo] at hdm
        have hcalc : n * (n - 1) + (n - 1) = n * n - 1 := by
          cases n with
          | zero => omega
          | succ n' =>
              simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.succ_mul]
              omega
        omega
      simp only [dif_neg hnl]
      congr 1
      apply Fin.ext
      have hdm := Nat.div_add_mod idx.val n
      rw [Nat.mul_comm] at hdm
      exact hdm
    · by_cases h2 : idx.val < 2 * m
      · simp only [dif_neg h1, dif_pos h2]
        have hnl : ¬ ((idx.val - m) / n = n - 1 ∧ (idx.val - m) % n = n - 1) := by
          rintro ⟨hd, hmo⟩
          have hdm := Nat.div_add_mod (idx.val - m) n
          rw [hd, hmo] at hdm
          have hcalc : n * (n - 1) + (n - 1) = n * n - 1 := by
            cases n with
            | zero => omega
            | succ n' =>
                simp only [Nat.add_sub_cancel, Nat.mul_succ, Nat.succ_mul]
                omega
          omega
        simp only [dif_neg hnl]
        congr 1
        apply Fin.ext
        dsimp only
        have hdm := Nat.div_add_mod (idx.val - m) n
        rw [Nat.mul_comm] at hdm
        omega
      · simp only [dif_neg h1, dif_neg h2]
        have hnb : ¬ (n + (idx.val - 2 * m) % (r - n) < n) := by omega
        simp only [dif_neg hnb]
        congr 1
        apply Fin.ext
        dsimp only
        have hdm := Nat.div_add_mod (idx.val - 2 * m) (r - n)
        rw [Nat.mul_comm] at hdm
        omega

private theorem pillar4b_dim (n r : Nat) (hn : 2 ≤ n) (hnr : n ≤ r) :
    tangentCoordDim n r = n * n + n * r - 2 ∧ n * r - 1 < tangentCoordDim n r := by
  unfold tangentCoordDim
  have hmul : n * (r - n) + n * n = n * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hnr]
  have hnn : 2 ≤ n * n := two_le_sq hn
  have h1 : 2 * (n * n - 1) + n * (r - n) = n * n + n * r - 2 := by omega
  have h2 : n * r - 1 < 2 * (n * n - 1) + n * (r - n) := by omega
  exact ⟨h1, h2⟩

/-! ## Section 8: Non-Vacuity (`𝔽₂`) and Assembly of `OMA.solution` -/

private def fieldF2 : FieldData where
  carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  zero_ne_one := by decide
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide
  mul_inv := by decide

theorem OMA.solution : type_of% @OMA.S_mo_325371.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K n r Q
    exact ⟨pillar1_j_and_comm K n r Q,
           pillar1_glAct_preserves K n r Q,
           pillar1_free_action K n r Q⟩
  · intro K r _
    exact ⟨pillar2_char K r, pillar2_orbit_iff K r, pillar2_surj K r⟩
  · intro K n r hn hr a0
    exact ⟨pillar3_mem K n r hn a0,
           pillar3_inj K n r hn a0,
           pillar3_surj K n r hn a0,
           pillar3_dim n r hn hr⟩
  · intro K
    refine ⟨pillar4a_no_zero K, fun hdec => ?_⟩
    exact ⟨pillar4a_mem K,
           fun lam1 mu1 lam2 mu2 _ _ => pillar4a_orbit_iff K lam1 mu1 lam2 mu2,
           pillar4a_surj K hdec⟩
  · intro K n r hn hnr
    have hdim := pillar4b_dim n r hn hnr
    exact ⟨pillar4b_origin_mem K n r hn hnr,
           pillar4b_tangent_bijection K n r hn hnr,
           hdim.1, hdim.2⟩
  · exact ⟨fieldF2, ⟨Bool.decEq⟩⟩

