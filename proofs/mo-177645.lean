import OMAStatements.S_mo_177645

namespace OMA.P_mo_177645

open OMA.S_mo_177645

/-!
## 1. Basic Field and Commutative `K`-Algebra Lemmas
-/

private theorem K_add_left_cancel (K : CharZeroFieldData) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.neg_add_cancel, K.zero_add, K.zero_add] at h1
  exact h1

private theorem K_add_neg_cancel (K : CharZeroFieldData) (a : K.Carrier) :
    K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.neg_add_cancel]

private theorem K_neg_zero (K : CharZeroFieldData) : K.neg K.zero = K.zero := by
  have h := K.neg_add_cancel K.zero
  rw [K.add_zero] at h
  exact h

private theorem K_neg_unique (K : CharZeroFieldData) {a b : K.Carrier}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply K_add_left_cancel K (a := a)
  rw [h, K_add_neg_cancel]

private theorem K_neg_neg (K : CharZeroFieldData) (a : K.Carrier) :
    K.neg (K.neg a) = a :=
  (K_neg_unique K (K.neg_add_cancel a)).symm

private theorem K_neg_add (K : CharZeroFieldData) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply K_neg_unique K
  calc K.add (K.add a b) (K.add (K.neg a) (K.neg b))
      = K.add a (K.add (K.add b (K.neg b)) (K.neg a)) := by
          rw [K.add_assoc, K.add_assoc]; congr 1
          rw [K.add_comm (K.neg a) (K.neg b)]
    _ = K.add a (K.neg a) := by rw [K_add_neg_cancel, K.zero_add]
    _ = K.zero := K_add_neg_cancel K a

private theorem K_mul_zero (K : CharZeroFieldData) (a : K.Carrier) :
    K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.add_zero, K.add_zero]
  exact K_add_left_cancel K h1

private theorem K_zero_mul (K : CharZeroFieldData) (a : K.Carrier) :
    K.mul K.zero a = K.zero := by
  rw [K.mul_comm]
  exact K_mul_zero K a

private theorem K_mul_neg (K : CharZeroFieldData) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply K_neg_unique K
  rw [← K.left_distrib, K_add_neg_cancel, K_mul_zero]

private theorem K_neg_mul (K : CharZeroFieldData) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, K_mul_neg, K.mul_comm]

private theorem K_add_four_swap (K : CharZeroFieldData) (a b c d : K.Carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, K.add_assoc]
  congr 1
  rw [← K.add_assoc, K.add_comm b c, K.add_assoc]

private theorem K_add3_rot (K : CharZeroFieldData) (a b c : K.Carrier) :
    K.add (K.add a b) c = K.add (K.add b c) a := by
  rw [K.add_assoc, K.add_comm a (K.add b c)]

private theorem K_add_pairs3 (K : CharZeroFieldData) (a1 b1 a2 b2 a3 b3 : K.Carrier) :
    K.add (K.add (K.add a1 b1) (K.add a2 b2)) (K.add a3 b3) =
    K.add (K.add (K.add a1 a2) a3) (K.add (K.add b1 b2) b3) := by
  rw [K_add_four_swap K a1 b1 a2 b2, K_add_four_swap K (K.add a1 a2) (K.add b1 b2) a3 b3]

private theorem K_mul_eq_zero_right (K : CharZeroFieldData) {a b : K.Carrier}
    (ha : a ≠ K.zero) (hab : K.mul a b = K.zero) : b = K.zero := by
  have h1 := congrArg (K.mul (K.inv a)) hab
  rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv_cancel a ha, K.one_mul, K_mul_zero] at h1
  exact h1

private theorem K_two_ne_zero (K : CharZeroFieldData) :
    K.add K.one K.one ≠ K.zero := by
  have h := K.nat_ne_zero 1
  dsimp [ofNatAux] at h
  rw [K.zero_add] at h
  exact h

private theorem K_eq_zero_of_add_self (K : CharZeroFieldData) {a : K.Carrier}
    (h : K.add a a = K.zero) : a = K.zero := by
  have h1 : K.mul (K.add K.one K.one) a = K.zero := by
    rw [K.right_distrib, K.one_mul, h]
  exact K_mul_eq_zero_right K (K_two_ne_zero K) h1

private def K_half (K : CharZeroFieldData) : K.Carrier :=
  K.inv (K.add K.one K.one)

private theorem K_two_mul_half (K : CharZeroFieldData) (a : K.Carrier) :
    K.mul (K.add a a) (K_half K) = a := by
  have h2 : K.mul (K.add K.one K.one) (K_half K) = K.one :=
    K.mul_inv_cancel _ (K_two_ne_zero K)
  calc K.mul (K.add a a) (K_half K)
      = K.mul (K.mul a (K.add K.one K.one)) (K_half K) := by
          rw [K.left_distrib, K.mul_one]
    _ = K.mul a (K.mul (K.add K.one K.one) (K_half K)) := K.mul_assoc _ _ _
    _ = a := by rw [h2, K.mul_one]

private theorem K_ofNat_zero (K : CharZeroFieldData) :
    ofNatAux K.zero K.one K.add 0 = K.zero := rfl

private theorem K_ofNat_succ (K : CharZeroFieldData) (n : Nat) :
    ofNatAux K.zero K.one K.add (n + 1) = K.add (ofNatAux K.zero K.one K.add n) K.one := rfl

private theorem K_ofNat_add (K : CharZeroFieldData) (a b : Nat) :
    ofNatAux K.zero K.one K.add (a + b) =
      K.add (ofNatAux K.zero K.one K.add a) (ofNatAux K.zero K.one K.add b) := by
  induction b with
  | zero => rw [Nat.add_zero, K_ofNat_zero, K.add_zero]
  | succ b ih =>
      rw [Nat.add_succ, K_ofNat_succ, K_ofNat_succ, ih, K.add_assoc]

/-!
## 2. Commutative `K`-Algebra Helpers
-/

private theorem R_add_left_cancel {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  rcases hR with ⟨h_aa, h_za, _, _, h_na, _⟩
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← h_aa, ← h_aa, h_na, h_za, h_za] at h1
  exact h1

private theorem R_add_neg_cancel {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [hR.2.2.2.1, hR.2.2.2.2.1]

private theorem R_neg_unique {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) {a b : R.Carrier} (h : R.add a b = R.zero) : b = R.neg a := by
  apply R_add_left_cancel hR (a := a)
  rw [h, R_add_neg_cancel hR]

private theorem R_neg_zero {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) : R.neg R.zero = R.zero := by
  have h := hR.2.2.2.2.1 R.zero
  rw [hR.2.2.1] at h
  exact h

private theorem R_neg_neg {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (R_neg_unique hR (hR.2.2.2.2.1 a)).symm

private theorem R_neg_add {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply R_neg_unique hR
  calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
      = R.add a (R.add (R.add b (R.neg b)) (R.neg a)) := by
          rw [hR.1, hR.1]; congr 1
          rw [hR.2.2.2.1 (R.neg a) (R.neg b)]
    _ = R.add a (R.neg a) := by rw [R_add_neg_cancel hR, hR.2.1]
    _ = R.zero := R_add_neg_cancel hR a

private theorem R_right_distrib {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.2.2.1 c a, hR.2.2.2.2.2.2.2.2.1 c b]

private theorem R_mul_zero {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← hR.2.2.2.2.2.2.2.2.2.1, hR.2.2.1, hR.2.2.1]
  exact R_add_left_cancel hR h1

private theorem R_zero_mul {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [hR.2.2.2.2.2.2.2.2.1]
  exact R_mul_zero hR a

private theorem R_mul_neg {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R_neg_unique hR
  rw [← hR.2.2.2.2.2.2.2.2.2.1, R_add_neg_cancel hR, R_mul_zero hR]

private theorem R_neg_mul {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [hR.2.2.2.2.2.2.2.2.1, R_mul_neg hR, hR.2.2.2.2.2.2.2.2.1]

private theorem R_smul_zero {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (c : K.Carrier) : R.smul c R.zero = R.zero := by
  have h1 : R.add (R.smul c R.zero) (R.smul c R.zero) = R.add (R.smul c R.zero) R.zero := by
    rw [← hR.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.1, hR.2.2.1]
  exact R_add_left_cancel hR h1

private theorem R_smul_neg {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (c : K.Carrier) (a : R.Carrier) :
    R.smul c (R.neg a) = R.neg (R.smul c a) := by
  apply R_neg_unique hR
  rw [← hR.2.2.2.2.2.2.2.2.2.2.1, R_add_neg_cancel hR, R_smul_zero hR]

private theorem R_mul_smul_right {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (c : K.Carrier) (a b : R.Carrier) :
    R.mul a (R.smul c b) = R.smul c (R.mul a b) := by
  rw [hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hR.2.2.2.2.2.2.2.2.1]

private theorem R_add_four_swap {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [hR.1, hR.1]
  congr 1
  rw [← hR.1, hR.2.2.2.1 b c, hR.1]

private theorem R_add_pairs3 {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (a1 b1 a2 b2 a3 b3 : R.Carrier) :
    R.add (R.add (R.add a1 b1) (R.add a2 b2)) (R.add a3 b3) =
    R.add (R.add (R.add a1 a2) a3) (R.add (R.add b1 b2) b3) := by
  rw [R_add_four_swap hR a1 b1 a2 b2, R_add_four_swap hR (R.add a1 a2) (R.add b1 b2) a3 b3]

private theorem R_cyclic_cancel {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (u v w : R.Carrier) :
    R.add (R.add (R.add u (R.neg v)) (R.add v (R.neg w))) (R.add w (R.neg u)) = R.zero := by
  have h1 : R.add (R.add u (R.neg v)) (R.add v (R.neg w)) = R.add u (R.neg w) := by
    rw [hR.1, ← hR.1 (R.neg v) v (R.neg w), hR.2.2.2.2.1, hR.2.1]
  rw [h1, hR.1, ← hR.1 (R.neg w) w (R.neg u), hR.2.2.2.2.1, hR.2.1, R_add_neg_cancel hR]

private theorem baseAlg_isCommAlg (K : CharZeroFieldData) : IsCommAlg (baseAlgOps K) := by
  refine ⟨K.add_assoc, K.zero_add, K.add_zero, K.add_comm, K.neg_add_cancel,
          K.mul_assoc, K.one_mul, K.mul_one, K.mul_comm, K.left_distrib,
          K.left_distrib, K.right_distrib, K.mul_assoc, K.one_mul, K.mul_assoc⟩

/-!
## 3. `finSum` Machinery & Polynomial Algebras `K[T]` and `K[T₁, T₂]`
-/

private theorem finSum_congr (K : CharZeroFieldData) {f g : Nat → K.Carrier} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : finSum K f n = finSum K g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp [finSum]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem finSum_zero (K : CharZeroFieldData) {f : Nat → K.Carrier} {n : Nat}
    (h : ∀ i, i < n → f i = K.zero) : finSum K f n = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp [finSum]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), K.zero_add]

private theorem finSum_add (K : CharZeroFieldData) (f g : Nat → K.Carrier) (n : Nat) :
    finSum K (fun i => K.add (f i) (g i)) n = K.add (finSum K f n) (finSum K g n) := by
  induction n with
  | zero => dsimp [finSum]; rw [K.add_zero]
  | succ n ih =>
      dsimp [finSum]
      rw [ih, K_add_four_swap]

private theorem finSum_mul_left (K : CharZeroFieldData) (c : K.Carrier)
    (f : Nat → K.Carrier) (n : Nat) :
    finSum K (fun i => K.mul c (f i)) n = K.mul c (finSum K f n) := by
  induction n with
  | zero => dsimp [finSum]; rw [K_mul_zero]
  | succ n ih =>
      dsimp [finSum]
      rw [ih, K.left_distrib]

private theorem finSum_mul_right (K : CharZeroFieldData) (c : K.Carrier)
    (f : Nat → K.Carrier) (n : Nat) :
    finSum K (fun i => K.mul (f i) c) n = K.mul (finSum K f n) c := by
  induction n with
  | zero => dsimp [finSum]; rw [K_zero_mul]
  | succ n ih =>
      dsimp [finSum]
      rw [ih, K.right_distrib]

private theorem finSum_comm (K : CharZeroFieldData) (f : Nat → Nat → K.Carrier) (m n : Nat) :
    finSum K (fun i => finSum K (fun j => f i j) n) m =
    finSum K (fun j => finSum K (fun i => f i j) m) n := by
  induction m with
  | zero =>
      dsimp [finSum]
      symm
      exact finSum_zero K (fun _ _ => rfl)
  | succ m ih =>
      dsimp [finSum]
      rw [ih, ← finSum_add]

private theorem finSum_succ_shift (K : CharZeroFieldData) (f : Nat → K.Carrier) (n : Nat) :
    finSum K f (n + 1) = K.add (f 0) (finSum K (fun i => f (i + 1)) n) := by
  induction n with
  | zero =>
      dsimp [finSum]
      rw [K.zero_add, K.add_zero]
  | succ n ih =>
      change K.add (finSum K f (n + 1)) (f (n + 1)) =
             K.add (f 0) (K.add (finSum K (fun i => f (i + 1)) n) (f (n + 1)))
      rw [ih, K.add_assoc]

private theorem finSum_rev (K : CharZeroFieldData) (f : Nat → K.Carrier) (n : Nat) :
    finSum K (fun i => f (n - i)) (n + 1) = finSum K f (n + 1) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      rw [finSum_succ_shift]
      have h0 : n + 1 - 0 = n + 1 := rfl
      rw [h0]
      have h1 : finSum K (fun i => f (n + 1 - (i + 1))) (n + 1) = finSum K f (n + 1) := by
        have hcongr : finSum K (fun i => f (n + 1 - (i + 1))) (n + 1) =
                      finSum K (fun i => f (n - i)) (n + 1) :=
          finSum_congr K (fun i _ => by rw [Nat.succ_sub_succ])
        rw [hcongr, ih f]
      rw [h1, K.add_comm]
      rfl

private theorem finSum_single (K : CharZeroFieldData) (f : Nat → K.Carrier) {n k : Nat}
    (hk : k < n) (hz : ∀ i, i < n → i ≠ k → f i = K.zero) :
    finSum K f n = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
      dsimp [finSum]
      by_cases hkn : k = n
      · subst hkn
        rw [finSum_zero K (fun i hi => hz i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), K.zero_add]
      · have hk' : k < n := by omega
        rw [ih hk' (fun i hi hine => hz i (Nat.lt_succ_of_lt hi) hine),
            hz n (Nat.lt_succ_self n) (Ne.symm hkn), K.add_zero]

private theorem finSum_triangle (K : CharZeroFieldData) (f : Nat → Nat → Nat → K.Carrier) (n : Nat) :
    finSum K (fun a => finSum K (fun b => f b (a - b) (n - a)) (a + 1)) (n + 1) =
    finSum K (fun b => finSum K (fun c => f b c (n - b - c)) (n - b + 1)) (n + 1) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      rw [finSum_succ_shift K (fun b => finSum K (fun c => f b c (n + 1 - b - c)) (n + 1 - b + 1)) (n + 1)]
      have h_b0 : finSum K (fun c => f 0 c (n + 1 - 0 - c)) (n + 1 - 0 + 1) =
                  finSum K (fun a => f 0 a (n + 1 - a)) (n + 2) :=
        finSum_congr K (fun c _ => by simp)
      rw [h_b0]
      have h_shift_inner : ∀ a, a < n + 2 →
          finSum K (fun b => f b (a - b) (n + 1 - a)) (a + 1) =
          K.add (f 0 a (n + 1 - a))
                (finSum K (fun b => f (b + 1) (a - (b + 1)) (n + 1 - a)) a) := by
        intro a _
        rw [finSum_succ_shift]
        simp
      rw [finSum_congr K h_shift_inner, finSum_add]
      congr 1
      rw [finSum_succ_shift K (fun a => finSum K (fun b => f (b + 1) (a - (b + 1)) (n + 1 - a)) a) (n + 1)]
      have h0z : finSum K (fun b => f (b + 1) (0 - (b + 1)) (n + 1 - 0)) 0 = K.zero := rfl
      rw [h0z, K.zero_add]
      have h_lhs :
          finSum K (fun a => finSum K (fun b => f (b + 1) (a + 1 - (b + 1)) (n + 1 - (a + 1))) (a + 1)) (n + 1) =
          finSum K (fun a => finSum K (fun b => f (b + 1) (a - b) (n - a)) (a + 1)) (n + 1) :=
        finSum_congr K (fun a _ => finSum_congr K (fun b _ => by rw [Nat.succ_sub_succ, Nat.succ_sub_succ]))
      have h_rhs :
          finSum K (fun b => finSum K (fun c => f (b + 1) c (n + 1 - (b + 1) - c)) (n + 1 - (b + 1) + 1)) (n + 1) =
          finSum K (fun b => finSum K (fun c => f (b + 1) c (n - b - c)) (n - b + 1)) (n + 1) :=
        finSum_congr K (fun b _ => by rw [Nat.succ_sub_succ])
      rw [h_lhs, h_rhs]
      exact ih (fun b c d => f (b + 1) c d)

private theorem poly1Alg_isCommAlg (K : CharZeroFieldData) : IsCommAlg (poly1AlgOps K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; apply Subtype.ext; funext n; exact K.add_assoc (a.1 n) (b.1 n) (c.1 n)
  · intro a; apply Subtype.ext; funext n; dsimp [poly1Add, poly1Const]
    split <;> exact K.zero_add (a.1 n)
  · intro a; apply Subtype.ext; funext n; dsimp [poly1Add, poly1Const]
    split <;> exact K.add_zero (a.1 n)
  · intro a b; apply Subtype.ext; funext n; exact K.add_comm (a.1 n) (b.1 n)
  · intro a; apply Subtype.ext; funext n; dsimp [poly1Add, poly1Neg, poly1Const]
    rw [K.neg_add_cancel]; split <;> rfl
  · intro p q r; apply Subtype.ext; funext n; dsimp [poly1Mul]
    have hL :
        finSum K (fun a => K.mul (finSum K (fun b => K.mul (p.1 b) (q.1 (a - b))) (a + 1)) (r.1 (n - a))) (n + 1) =
        finSum K (fun a => finSum K (fun b => K.mul (K.mul (p.1 b) (q.1 (a - b))) (r.1 (n - a))) (a + 1)) (n + 1) :=
      finSum_congr K (fun a _ => (finSum_mul_right K (r.1 (n - a)) _ (a + 1)).symm)
    have hR :
        finSum K (fun b => K.mul (p.1 b) (finSum K (fun c => K.mul (q.1 c) (r.1 (n - b - c))) (n - b + 1))) (n + 1) =
        finSum K (fun b => finSum K (fun c => K.mul (p.1 b) (K.mul (q.1 c) (r.1 (n - b - c)))) (n - b + 1)) (n + 1) :=
      finSum_congr K (fun b _ => (finSum_mul_left K (p.1 b) _ (n - b + 1)).symm)
    rw [hL, hR, finSum_triangle K (fun b c d => K.mul (K.mul (p.1 b) (q.1 c)) (r.1 d)) n]
    exact finSum_congr K (fun b _ => finSum_congr K (fun c _ => K.mul_assoc _ _ _))
  · intro p; apply Subtype.ext; funext n; dsimp [poly1Mul, poly1Const]
    rw [finSum_single K _ (Nat.zero_lt_succ n) (fun i _ hi => by simp [hi, K_zero_mul])]
    simp [K.one_mul]
  · intro p; apply Subtype.ext; funext n; dsimp [poly1Mul, poly1Const]
    rw [finSum_single K _ (Nat.lt_succ_self n) (fun i hi hine => by
      have hne : n - i ≠ 0 := by omega
      simp [hne, K_mul_zero])]
    simp [K.mul_one]
  · intro p q; apply Subtype.ext; funext n; dsimp [poly1Mul]
    rw [← finSum_rev K (fun i => K.mul (q.1 i) (p.1 (n - i))) n]
    exact finSum_congr K (fun i hi => by
      have hsub : n - (n - i) = i := by omega
      rw [hsub, K.mul_comm])
  · intro p q r; apply Subtype.ext; funext n; dsimp [poly1Mul, poly1Add]
    rw [← finSum_add]
    exact finSum_congr K (fun i _ => K.left_distrib _ _ _)
  · intro c p q; apply Subtype.ext; funext n; exact K.left_distrib c (p.1 n) (q.1 n)
  · intro c d p; apply Subtype.ext; funext n; exact K.right_distrib c d (p.1 n)
  · intro c d p; apply Subtype.ext; funext n; exact K.mul_assoc c d (p.1 n)
  · intro p; apply Subtype.ext; funext n; exact K.one_mul (p.1 n)
  · intro c p q; apply Subtype.ext; funext n; dsimp [poly1Mul, poly1Smul]
    rw [← finSum_mul_left]
    exact finSum_congr K (fun i _ => K.mul_assoc _ _ _)

private theorem poly2Alg_isCommAlg (K : CharZeroFieldData) : IsCommAlg (poly2AlgOps K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; apply Subtype.ext; funext i j; exact K.add_assoc (a.1 i j) (b.1 i j) (c.1 i j)
  · intro a; apply Subtype.ext; funext i j; dsimp [poly2Add, poly2Const]
    split <;> exact K.zero_add (a.1 i j)
  · intro a; apply Subtype.ext; funext i j; dsimp [poly2Add, poly2Const]
    split <;> exact K.add_zero (a.1 i j)
  · intro a b; apply Subtype.ext; funext i j; exact K.add_comm (a.1 i j) (b.1 i j)
  · intro a; apply Subtype.ext; funext i j; dsimp [poly2Add, poly2Neg, poly2Const]
    rw [K.neg_add_cancel]; split <;> rfl
  · intro p q r; apply Subtype.ext; funext i j; dsimp [poly2Mul]
    have hL :
        finSum K (fun a => finSum K (fun b =>
          K.mul (finSum K (fun a1 => finSum K (fun b1 => K.mul (p.1 a1 b1) (q.1 (a - a1) (b - b1))) (b + 1)) (a + 1))
                (r.1 (i - a) (j - b))) (j + 1)) (i + 1) =
        finSum K (fun a => finSum K (fun a1 =>
          finSum K (fun b => finSum K (fun b1 =>
            K.mul (K.mul (p.1 a1 b1) (q.1 (a - a1) (b - b1))) (r.1 (i - a) (j - b))) (b + 1)) (j + 1)) (a + 1)) (i + 1) := by
      apply finSum_congr K; intro a _
      rw [← finSum_comm K (fun b a1 => finSum K (fun b1 =>
            K.mul (K.mul (p.1 a1 b1) (q.1 (a - a1) (b - b1))) (r.1 (i - a) (j - b))) (b + 1)) (j + 1) (a + 1)]
      apply finSum_congr K; intro b _
      rw [← finSum_mul_right]
      apply finSum_congr K; intro a1 _
      rw [← finSum_mul_right]
    have hR :
        finSum K (fun a1 => finSum K (fun b1 =>
          K.mul (p.1 a1 b1)
                (finSum K (fun a2 => finSum K (fun b2 => K.mul (q.1 a2 b2) (r.1 (i - a1 - a2) (j - b1 - b2))) (j - b1 + 1)) (i - a1 + 1))) (j + 1)) (i + 1) =
        finSum K (fun a1 => finSum K (fun a2 =>
          finSum K (fun b1 => finSum K (fun b2 =>
            K.mul (p.1 a1 b1) (K.mul (q.1 a2 b2) (r.1 (i - a1 - a2) (j - b1 - b2)))) (j - b1 + 1)) (j + 1)) (i - a1 + 1)) (i + 1) := by
      apply finSum_congr K; intro a1 _
      rw [← finSum_comm K (fun b1 a2 => finSum K (fun b2 =>
            K.mul (p.1 a1 b1) (K.mul (q.1 a2 b2) (r.1 (i - a1 - a2) (j - b1 - b2)))) (j - b1 + 1)) (j + 1) (i - a1 + 1)]
      apply finSum_congr K; intro b1 _
      rw [← finSum_mul_left]
      apply finSum_congr K; intro a2 _
      rw [← finSum_mul_left]
    rw [hL, hR]
    rw [finSum_triangle K (fun a1 a2 a3 =>
          finSum K (fun b => finSum K (fun b1 =>
            K.mul (K.mul (p.1 a1 b1) (q.1 a2 (b - b1))) (r.1 a3 (j - b))) (b + 1)) (j + 1)) i]
    apply finSum_congr K; intro a1 _
    apply finSum_congr K; intro a2 _
    rw [finSum_triangle K (fun b1 b2 b3 =>
          K.mul (K.mul (p.1 a1 b1) (q.1 a2 b2)) (r.1 (i - a1 - a2) b3)) j]
    apply finSum_congr K; intro b1 _
    apply finSum_congr K; intro b2 _
    exact K.mul_assoc _ _ _
  · intro p; apply Subtype.ext; funext i j; dsimp [poly2Mul, poly2Const]
    rw [finSum_single K _ (Nat.zero_lt_succ i) (fun a _ ha => by
      apply finSum_zero K; intro b _; simp [ha, K_zero_mul])]
    rw [finSum_single K _ (Nat.zero_lt_succ j) (fun b _ hb => by simp [hb, K_zero_mul])]
    simp [K.one_mul]
  · intro p; apply Subtype.ext; funext i j; dsimp [poly2Mul, poly2Const]
    rw [finSum_single K _ (Nat.lt_succ_self i) (fun a ha hane => by
      apply finSum_zero K; intro b _
      have hne : i - a ≠ 0 := by omega
      simp [hne, K_mul_zero])]
    rw [finSum_single K _ (Nat.lt_succ_self j) (fun b hb hbne => by
      have hne : j - b ≠ 0 := by omega
      simp [hne, K_mul_zero])]
    simp [K.mul_one]
  · intro p q; apply Subtype.ext; funext i j; dsimp [poly2Mul]
    rw [← finSum_rev K (fun a => finSum K (fun b => K.mul (q.1 a b) (p.1 (i - a) (j - b))) (j + 1)) i]
    apply finSum_congr K; intro a ha
    rw [← finSum_rev K (fun b => K.mul (q.1 (i - a) b) (p.1 (i - (i - a)) (j - b))) j]
    apply finSum_congr K; intro b hb
    have ha' : i - (i - a) = a := by omega
    have hb' : j - (j - b) = b := by omega
    rw [ha', hb', K.mul_comm]
  · intro p q r; apply Subtype.ext; funext i j; dsimp [poly2Mul, poly2Add]
    rw [← finSum_add]
    apply finSum_congr K; intro a _
    rw [← finSum_add]
    apply finSum_congr K; intro b _
    exact K.left_distrib _ _ _
  · intro c p q; apply Subtype.ext; funext i j; exact K.left_distrib c (p.1 i j) (q.1 i j)
  · intro c d p; apply Subtype.ext; funext i j; exact K.right_distrib c d (p.1 i j)
  · intro c d p; apply Subtype.ext; funext i j; exact K.mul_assoc c d (p.1 i j)
  · intro p; apply Subtype.ext; funext i j; exact K.one_mul (p.1 i j)
  · intro c p q; apply Subtype.ext; funext i j; dsimp [poly2Mul, poly2Smul]
    rw [← finSum_mul_left]
    apply finSum_congr K; intro a _
    rw [← finSum_mul_left]
    apply finSum_congr K; intro b _
    exact K.mul_assoc _ _ _

/-!
## 4. Lie Algebra Axioms for `sl₂(R)`, `b₂(R)`, and `sl₂ ⊗ T·K[T]`
-/

private theorem sl2_jacobi_comp1 {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (a1 b1 c1 a2 b2 c2 a3 b3 c3 : R.Carrier) :
    let da := fun (x1 y1 x2 y2 : R.Carrier) => R.add (R.add (R.mul y1 x2) (R.neg (R.mul x1 y2)))
                                                     (R.add (R.mul y1 x2) (R.neg (R.mul x1 y2)))
    let db := fun (x1 z1 x2 z2 : R.Carrier) => R.add (R.mul x1 z2) (R.neg (R.mul z1 x2))
    R.add
      (R.add (da a1 b1 (da a2 b2 a3 b3) (db a2 c2 a3 c3))
             (da a2 b2 (da a3 b3 a1 b1) (db a3 c3 a1 c1)))
      (da a3 b3 (da a1 b1 a2 b2) (db a1 c1 a2 c2)) = R.zero := by
  dsimp only
  have hmul_comm := hR.2.2.2.2.2.2.2.2.1
  have hmul_assoc := hR.2.2.2.2.2.1
  have hld := hR.2.2.2.2.2.2.2.2.2.1
  have hterm : ∀ (x1 y1 x2 y2 z2 x3 y3 z3 : R.Carrier),
      R.add (R.mul y1 (R.add (R.add (R.mul y2 x3) (R.neg (R.mul x2 y3)))
                             (R.add (R.mul y2 x3) (R.neg (R.mul x2 y3)))))
            (R.neg (R.mul x1 (R.add (R.mul x2 z3) (R.neg (R.mul z2 x3))))) =
      R.add
        (R.add (R.add (R.mul (R.mul y1 y2) x3) (R.neg (R.mul (R.mul y1 y3) x2)))
               (R.add (R.mul (R.mul y1 y2) x3) (R.neg (R.mul (R.mul y1 y3) x2))))
        (R.add (R.mul (R.mul x1 x3) z2) (R.neg (R.mul (R.mul x1 x2) z3))) := by
    intro x1 y1 x2 y2 z2 x3 y3 z3
    rw [hld, hld, R_mul_neg hR, hld, R_mul_neg hR, R_neg_add hR, R_neg_neg hR]
    rw [← hmul_assoc y1 y2 x3, ← hmul_assoc y1 x2 y3,
        hmul_assoc y1 x2 y3, hmul_comm x2 y3, ← hmul_assoc y1 y3 x2]
    rw [← hmul_assoc x1 x2 z3, ← hmul_assoc x1 z2 x3,
        hmul_assoc x1 z2 x3, hmul_comm z2 x3, ← hmul_assoc x1 x3 z2]
    rw [hR.2.2.2.1 (R.neg (R.mul (R.mul x1 x2) z3))]
  have hsum_dbl : ∀ (u v w : R.Carrier),
      R.add (R.add u v) w = R.zero →
      R.add (R.add (R.add u u) (R.add v v)) (R.add w w) = R.zero := by
    intro u v w h
    rw [R_add_four_swap hR u u v v, R_add_four_swap hR (R.add u v) (R.add u v) w w, h, hR.2.1]
  apply hsum_dbl
  rw [hterm a1 b1 a2 b2 c2 a3 b3 c3, hterm a2 b2 a3 b3 c3 a1 b1 c1, hterm a3 b3 a1 b1 c1 a2 b2 c2]
  rw [R_add_pairs3 hR]
  have hB :
      R.add
        (R.add (R.add (R.mul (R.mul b1 b2) a3) (R.neg (R.mul (R.mul b1 b3) a2)))
               (R.add (R.mul (R.mul b2 b3) a1) (R.neg (R.mul (R.mul b2 b1) a3))))
        (R.add (R.mul (R.mul b3 b1) a2) (R.neg (R.mul (R.mul b3 b2) a1))) = R.zero := by
    rw [hmul_comm b2 b1, hmul_comm b3 b1, hmul_comm b3 b2]
    have hc := R_cyclic_cancel hR (R.mul (R.mul b1 b2) a3) (R.mul (R.mul b1 b3) a2) (R.mul (R.mul b2 b3) a1)
    rw [hR.1, hR.2.2.2.1 (R.add (R.mul (R.mul b2 b3) a1) (R.neg (R.mul (R.mul b1 b2) a3)))]
    rw [← hR.1]
    exact hc
  have hA :
      R.add
        (R.add (R.add (R.mul (R.mul a1 a3) c2) (R.neg (R.mul (R.mul a1 a2) c3)))
               (R.add (R.mul (R.mul a2 a1) c3) (R.neg (R.mul (R.mul a2 a3) c1))))
        (R.add (R.mul (R.mul a3 a2) c1) (R.neg (R.mul (R.mul a3 a1) c2))) = R.zero := by
    rw [hmul_comm a2 a1, hmul_comm a3 a2, hmul_comm a3 a1]
    exact R_cyclic_cancel hR (R.mul (R.mul a1 a3) c2) (R.mul (R.mul a1 a2) c3) (R.mul (R.mul a2 a3) c1)
  rw [hsum_dbl _ _ _ hB, hA, hR.2.1]

private theorem sl2_jacobi_comp2 {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (a1 b1 c1 a2 b2 c2 a3 b3 c3 : R.Carrier) :
    let da := fun (x1 y1 x2 y2 : R.Carrier) => R.add (R.add (R.mul y1 x2) (R.neg (R.mul x1 y2)))
                                                     (R.add (R.mul y1 x2) (R.neg (R.mul x1 y2)))
    let dc := fun (y1 z1 y2 z2 : R.Carrier) => R.add (R.add (R.mul z1 y2) (R.neg (R.mul y1 z2)))
                                                     (R.add (R.mul z1 y2) (R.neg (R.mul y1 z2)))
    let db := fun (x1 z1 x2 z2 : R.Carrier) => R.add (R.mul x1 z2) (R.neg (R.mul z1 x2))
    R.add
      (R.add (db a1 c1 (da a2 b2 a3 b3) (dc b2 c2 b3 c3))
             (db a2 c2 (da a3 b3 a1 b1) (dc b3 c3 b1 c1)))
      (db a3 c3 (da a1 b1 a2 b2) (dc b1 c1 b2 c2)) = R.zero := by
  dsimp only
  have hmul_comm := hR.2.2.2.2.2.2.2.2.1
  have hmul_assoc := hR.2.2.2.2.2.1
  have hld := hR.2.2.2.2.2.2.2.2.2.1
  have hterm : ∀ (x1 z1 x2 y2 z2 x3 y3 z3 : R.Carrier),
      R.add (R.mul x1 (R.add (R.add (R.mul z2 y3) (R.neg (R.mul y2 z3)))
                             (R.add (R.mul z2 y3) (R.neg (R.mul y2 z3)))))
            (R.neg (R.mul z1 (R.add (R.add (R.mul y2 x3) (R.neg (R.mul x2 y3)))
                                    (R.add (R.mul y2 x3) (R.neg (R.mul x2 y3)))))) =
      let t := R.add (R.add (R.mul (R.mul x1 z2) y3) (R.neg (R.mul (R.mul x1 z3) y2)))
                     (R.add (R.mul (R.mul x2 z1) y3) (R.neg (R.mul (R.mul x3 z1) y2)))
      R.add t t := by
    intro x1 z1 x2 y2 z2 x3 y3 z3
    dsimp only
    rw [hld, hld, R_mul_neg hR, hld, hld, R_mul_neg hR, R_neg_add hR, R_neg_add hR, R_neg_neg hR]
    rw [← hmul_assoc x1 z2 y3, hmul_comm y2 z3, ← hmul_assoc x1 z3 y2]
    rw [hmul_comm y2 x3, ← hmul_assoc z1 x3 y2, hmul_comm z1 x3]
    rw [← hmul_assoc z1 x2 y3, hmul_comm z1 x2]
    rw [R_add_four_swap hR, hR.2.2.2.1 (R.neg (R.mul (R.mul x3 z1) y2))]
  rw [hterm a1 c1 a2 b2 c2 a3 b3 c3, hterm a2 c2 a3 b3 c3 a1 b1 c1, hterm a3 c3 a1 b1 c1 a2 b2 c2]
  have hsum_dbl : ∀ (u v w : R.Carrier),
      R.add (R.add u v) w = R.zero →
      R.add (R.add (R.add u u) (R.add v v)) (R.add w w) = R.zero := by
    intro u v w h
    rw [R_add_four_swap hR u u v v, R_add_four_swap hR (R.add u v) (R.add u v) w w, h, hR.2.1]
  apply hsum_dbl
  rw [R_add_pairs3 hR]
  have h1 :
      R.add
        (R.add (R.add (R.mul (R.mul a1 c2) b3) (R.neg (R.mul (R.mul a1 c3) b2)))
               (R.add (R.mul (R.mul a2 c3) b1) (R.neg (R.mul (R.mul a2 c1) b3))))
        (R.add (R.mul (R.mul a3 c1) b2) (R.neg (R.mul (R.mul a3 c2) b1))) =
      R.neg
        (R.add
          (R.add (R.add (R.mul (R.mul a2 c1) b3) (R.neg (R.mul (R.mul a3 c1) b2)))
                 (R.add (R.mul (R.mul a3 c2) b1) (R.neg (R.mul (R.mul a1 c2) b3))))
          (R.add (R.mul (R.mul a1 c3) b2) (R.neg (R.mul (R.mul a2 c3) b1)))) := by
    rw [R_neg_add hR, R_neg_add hR, R_neg_add hR, R_neg_add hR, R_neg_add hR,
        R_neg_neg hR, R_neg_neg hR, R_neg_neg hR]
    have h6 : ∀ p1 p2 p3 q1 q2 q3 : R.Carrier,
        R.add (R.add (R.add p1 (R.neg q1)) (R.add p2 (R.neg q2))) (R.add p3 (R.neg q3)) =
        R.add (R.add (R.add (R.neg q2) p3) (R.add (R.neg q3) p1)) (R.add (R.neg q1) p2) := by
      intro p1 p2 p3 q1 q2 q3
      rw [R_add_four_swap hR p1 (R.neg q1) p2 (R.neg q2),
          R_add_four_swap hR (R.add p1 p2) (R.add (R.neg q1) (R.neg q2)) p3 (R.neg q3)]
      rw [R_add_four_swap hR (R.neg q2) p3 (R.neg q3) p1,
          R_add_four_swap hR (R.add (R.neg q2) (R.neg q3)) (R.add p3 p1) (R.neg q1) p2]
      rw [hR.2.2.2.1 (R.add (R.add (R.neg q2) (R.neg q3)) (R.neg q1))]
      congr 1
      · rw [hR.1, hR.2.2.2.1 p2 p3, ← hR.1, hR.2.2.2.1 p1 p3]
      · rw [hR.1, hR.2.2.2.1 (R.neg q1) (R.add (R.neg q2) (R.neg q3)), hR.1]
    exact h6 _ _ _ _ _ _
  rw [h1, hR.2.2.2.2.1]

private theorem sl2_isLieAlg {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R) :
    IsLieAlg (sl2Ops R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; exact Prod.ext (hR.1 _ _ _) (Prod.ext (hR.1 _ _ _) (hR.1 _ _ _))
  · intro x; exact Prod.ext (hR.2.1 _) (Prod.ext (hR.2.1 _) (hR.2.1 _))
  · intro x; exact Prod.ext (hR.2.2.1 _) (Prod.ext (hR.2.2.1 _) (hR.2.2.1 _))
  · intro x y; exact Prod.ext (hR.2.2.2.1 _ _) (Prod.ext (hR.2.2.2.1 _ _) (hR.2.2.2.1 _ _))
  · intro x; exact Prod.ext (hR.2.2.2.2.1 _) (Prod.ext (hR.2.2.2.2.1 _) (hR.2.2.2.2.1 _))
  · intro c x y
    exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
      (Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.1 _ _ _))
  · intro c d x
    exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
      (Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _))
  · intro c d x
    exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
      (Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _))
  · intro x
    exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _)
      (Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _) (hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _))
  · intro x y z
    have hsub : ∀ p1 p2 q1 q2 u v : R.Carrier,
        R.add (R.mul (R.add p1 p2) u) (R.neg (R.mul (R.add q1 q2) v)) =
        R.add (R.add (R.mul p1 u) (R.neg (R.mul q1 v)))
              (R.add (R.mul p2 u) (R.neg (R.mul q2 v))) := by
      intro p1 p2 q1 q2 u v
      rw [R_right_distrib hR, R_right_distrib hR, R_neg_add hR, R_add_four_swap hR]
    apply Prod.ext
    · dsimp [sl2Ops]; rw [hsub, R_add_four_swap hR]
    · apply Prod.ext
      · dsimp [sl2Ops]; exact hsub _ _ _ _ _ _
      · dsimp [sl2Ops]; rw [hsub, R_add_four_swap hR]
  · intro c x y
    have hsm : ∀ p q u v : R.Carrier,
        R.add (R.mul (R.smul c p) u) (R.neg (R.mul (R.smul c q) v)) =
        R.smul c (R.add (R.mul p u) (R.neg (R.mul q v))) := by
      intro p q u v
      rw [hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          hR.2.2.2.2.2.2.2.2.2.2.1, R_smul_neg hR]
    apply Prod.ext
    · dsimp [sl2Ops]; rw [hsm, ← hR.2.2.2.2.2.2.2.2.2.2.1]
    · apply Prod.ext
      · dsimp [sl2Ops]; exact hsm _ _ _ _
      · dsimp [sl2Ops]; rw [hsm, ← hR.2.2.2.2.2.2.2.2.2.2.1]
  · intro x y z
    have hsub : ∀ u v p1 p2 q1 q2 : R.Carrier,
        R.add (R.mul u (R.add p1 p2)) (R.neg (R.mul v (R.add q1 q2))) =
        R.add (R.add (R.mul u p1) (R.neg (R.mul v q1)))
              (R.add (R.mul u p2) (R.neg (R.mul v q2))) := by
      intro u v p1 p2 q1 q2
      rw [hR.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.1, R_neg_add hR, R_add_four_swap hR]
    apply Prod.ext
    · dsimp [sl2Ops]; rw [hsub, R_add_four_swap hR]
    · apply Prod.ext
      · dsimp [sl2Ops]; exact hsub _ _ _ _ _ _
      · dsimp [sl2Ops]; rw [hsub, R_add_four_swap hR]
  · intro c x y
    have hsm : ∀ u v p q : R.Carrier,
        R.add (R.mul u (R.smul c p)) (R.neg (R.mul v (R.smul c q))) =
        R.smul c (R.add (R.mul u p) (R.neg (R.mul v q))) := by
      intro u v p q
      rw [R_mul_smul_right hR, R_mul_smul_right hR, hR.2.2.2.2.2.2.2.2.2.2.1, R_smul_neg hR]
    apply Prod.ext
    · dsimp [sl2Ops]; rw [hsm, ← hR.2.2.2.2.2.2.2.2.2.2.1]
    · apply Prod.ext
      · dsimp [sl2Ops]; exact hsm _ _ _ _
      · dsimp [sl2Ops]; rw [hsm, ← hR.2.2.2.2.2.2.2.2.2.2.1]
  · intro x
    have h0 : ∀ p q : R.Carrier, R.add (R.mul p q) (R.neg (R.mul q p)) = R.zero := by
      intro p q; rw [hR.2.2.2.2.2.2.2.2.1 q p, R_add_neg_cancel hR]
    apply Prod.ext
    · dsimp [sl2Ops]; rw [h0, hR.2.1]
    · apply Prod.ext
      · dsimp [sl2Ops]; exact h0 _ _
      · dsimp [sl2Ops]; rw [h0, hR.2.1]
  · intro x y z
    apply Prod.ext
    · exact sl2_jacobi_comp1 hR x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2
    · apply Prod.ext
      · exact sl2_jacobi_comp2 hR x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2
      · have h3 := sl2_jacobi_comp1 hR x.2.2 (R.neg x.2.1) x.1 y.2.2 (R.neg y.2.1) y.1 z.2.2 (R.neg z.2.1) z.1
        have hneg_da : ∀ (u1 v1 u2 v2 : R.Carrier),
            R.add (R.mul (R.neg v1) u2) (R.neg (R.mul u1 (R.neg v2))) =
            R.add (R.mul u1 v2) (R.neg (R.mul v1 u2)) := by
          intro u1 v1 u2 v2
          rw [R_neg_mul hR, R_mul_neg hR, R_neg_neg hR, hR.2.2.2.1]
        have hneg_db : ∀ (u1 w1 u2 w2 : R.Carrier),
            R.add (R.mul u1 w2) (R.neg (R.mul w1 u2)) =
            R.neg (R.add (R.mul w1 u2) (R.neg (R.mul u1 w2))) := by
          intro u1 w1 u2 w2
          rw [R_neg_add hR, R_neg_neg hR, hR.2.2.2.1]
        dsimp [sl2Ops] at h3 ⊢
        rw [hneg_da x.2.2 x.2.1 y.2.2 y.2.1, hneg_da y.2.2 y.2.1 z.2.2 z.2.1,
            hneg_da z.2.2 z.2.1 x.2.2 x.2.1] at h3
        rw [hneg_db x.2.2 x.1 y.2.2 y.1, hneg_db y.2.2 y.1 z.2.2 z.1,
            hneg_db z.2.2 z.1 x.2.2 x.1] at h3
        rw [hneg_da x.2.2 x.2.1, hneg_da y.2.2 y.2.1, hneg_da z.2.2 z.2.1] at h3
        exact h3

private theorem b2_isLieAlg {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R) :
    IsLieAlg (b2Ops R) := by
  have hsl := sl2_isLieAlg hR
  have hemb : ∀ x y : (b2Ops R).Carrier,
      ((sl2Ops R).bracket (x.1, x.2, R.zero) (y.1, y.2, R.zero)) =
      (((b2Ops R).bracket x y).1, ((b2Ops R).bracket x y).2, R.zero) := by
    intro x y
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · dsimp [sl2Ops, b2Ops]; rw [R_mul_zero hR, R_zero_mul hR, R_neg_zero hR, hR.2.1]
      · dsimp [sl2Ops, b2Ops]; rw [R_zero_mul hR, R_mul_zero hR, R_neg_zero hR, hR.2.1, hR.2.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; exact Prod.ext (hR.1 _ _ _) (hR.1 _ _ _)
  · intro x; exact Prod.ext (hR.2.1 _) (hR.2.1 _)
  · intro x; exact Prod.ext (hR.2.2.1 _) (hR.2.2.1 _)
  · intro x y; exact Prod.ext (hR.2.2.2.1 _ _) (hR.2.2.2.1 _ _)
  · intro x; exact Prod.ext (hR.2.2.2.2.1 _) (hR.2.2.2.2.1 _)
  · intro c x y
    exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
  · intro c d x
    exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
  · intro c d x
    exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
  · intro x
    exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _) (hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _)
  · intro x y z
    have h := hsl.2.2.2.2.2.2.2.2.2.1 (x.1, x.2, R.zero) (y.1, y.2, R.zero) (z.1, z.2, R.zero)
    have hadd : (sl2Ops R).add (x.1, x.2, R.zero) (y.1, y.2, R.zero) =
                (((b2Ops R).add x y).1, ((b2Ops R).add x y).2, R.zero) := by
      apply Prod.ext; rfl; apply Prod.ext; rfl; exact hR.2.1 R.zero
    rw [hadd, hemb, hemb, hemb] at h
    exact Prod.ext (congrArg (fun p : (sl2Ops R).Carrier => p.1) h) (congrArg (fun p : (sl2Ops R).Carrier => p.2.1) h)
  · intro c x y
    have h := hsl.2.2.2.2.2.2.2.2.2.2.1 c (x.1, x.2, R.zero) (y.1, y.2, R.zero)
    have hsm : (sl2Ops R).smul c (x.1, x.2, R.zero) =
               (((b2Ops R).smul c x).1, ((b2Ops R).smul c x).2, R.zero) := by
      apply Prod.ext; rfl; apply Prod.ext; rfl; exact R_smul_zero hR c
    rw [hsm, hemb, hemb] at h
    exact Prod.ext (congrArg (fun p : (sl2Ops R).Carrier => p.1) h) (congrArg (fun p : (sl2Ops R).Carrier => p.2.1) h)
  · intro x y z
    have h := hsl.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, x.2, R.zero) (y.1, y.2, R.zero) (z.1, z.2, R.zero)
    have hadd : (sl2Ops R).add (y.1, y.2, R.zero) (z.1, z.2, R.zero) =
                (((b2Ops R).add y z).1, ((b2Ops R).add y z).2, R.zero) := by
      apply Prod.ext; rfl; apply Prod.ext; rfl; exact hR.2.1 R.zero
    rw [hadd, hemb, hemb, hemb] at h
    exact Prod.ext (congrArg (fun p : (sl2Ops R).Carrier => p.1) h) (congrArg (fun p : (sl2Ops R).Carrier => p.2.1) h)
  · intro c x y
    have h := hsl.2.2.2.2.2.2.2.2.2.2.2.2.1 c (x.1, x.2, R.zero) (y.1, y.2, R.zero)
    have hsm : (sl2Ops R).smul c (y.1, y.2, R.zero) =
               (((b2Ops R).smul c y).1, ((b2Ops R).smul c y).2, R.zero) := by
      apply Prod.ext; rfl; apply Prod.ext; rfl; exact R_smul_zero hR c
    rw [hsm, hemb, hemb] at h
    exact Prod.ext (congrArg (fun p : (sl2Ops R).Carrier => p.1) h) (congrArg (fun p : (sl2Ops R).Carrier => p.2.1) h)
  · intro x
    have h := hsl.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (x.1, x.2, R.zero)
    rw [hemb] at h
    exact Prod.ext (congrArg (fun p : (sl2Ops R).Carrier => p.1) h) (congrArg (fun p : (sl2Ops R).Carrier => p.2.1) h)
  · intro x y z
    have h := hsl.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (x.1, x.2, R.zero) (y.1, y.2, R.zero) (z.1, z.2, R.zero)
    rw [hemb, hemb, hemb, hemb, hemb, hemb] at h
    exact Prod.ext (congrArg (fun p : (sl2Ops R).Carrier => p.1) h) (congrArg (fun p : (sl2Ops R).Carrier => p.2.1) h)

private theorem sl2Plus_isLieAlg (K : CharZeroFieldData) : IsLieAlg (sl2PlusOps K) := by
  have hsl := sl2_isLieAlg (poly1Alg_isCommAlg K)
  let emb : (sl2PlusOps K).Carrier → (sl2Ops (poly1AlgOps K)).Carrier :=
    fun x => (x.1.1, x.2.1.1, x.2.2.1)
  have hemb_inj : ∀ x y : (sl2PlusOps K).Carrier, emb x = emb y → x = y := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Prod.ext (Subtype.ext (congrArg (fun p => p.2.1) h))
                (Subtype.ext (congrArg (fun p => p.2.2) h)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; exact hemb_inj _ _ (hsl.1 (emb x) (emb y) (emb z))
  · intro x; exact hemb_inj _ _ (hsl.2.1 (emb x))
  · intro x; exact hemb_inj _ _ (hsl.2.2.1 (emb x))
  · intro x y; exact hemb_inj _ _ (hsl.2.2.2.1 (emb x) (emb y))
  · intro x; exact hemb_inj _ _ (hsl.2.2.2.2.1 (emb x))
  · intro c x y; exact hemb_inj _ _ (hsl.2.2.2.2.2.1 c (emb x) (emb y))
  · intro c d x; exact hemb_inj _ _ (hsl.2.2.2.2.2.2.1 c d (emb x))
  · intro c d x; exact hemb_inj _ _ (hsl.2.2.2.2.2.2.2.1 c d (emb x))
  · intro x; exact hemb_inj _ _ (hsl.2.2.2.2.2.2.2.2.1 (emb x))
  · intro x y z; exact hemb_inj _ _ (hsl.2.2.2.2.2.2.2.2.2.1 (emb x) (emb y) (emb z))
  · intro c x y; exact hemb_inj _ _ (hsl.2.2.2.2.2.2.2.2.2.2.1 c (emb x) (emb y))
  · intro x y z; exact hemb_inj _ _ (hsl.2.2.2.2.2.2.2.2.2.2.2.1 (emb x) (emb y) (emb z))
  · intro c x y; exact hemb_inj _ _ (hsl.2.2.2.2.2.2.2.2.2.2.2.2.1 c (emb x) (emb y))
  · intro x; exact hemb_inj _ _ (hsl.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (emb x))
  · intro x y z; exact hemb_inj _ _ (hsl.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (emb x) (emb y) (emb z))

/-!
## 5. Vanishing of `H¹(sl₂(R), K)` and Failure of the Lie-Algebra Amalgam Decomposition
-/

private theorem sl2_H1_zero {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (β : (sl2Ops R).Carrier → K.Carrier) (hβ : IsCE1Cocycle (sl2Ops R) β)
    (x : (sl2Ops R).Carrier) : β x = K.zero := by
  rcases hβ with ⟨⟨hadd, _⟩, hbr⟩
  rcases x with ⟨a, b, c⟩
  have he : (sl2Ops R).bracket (R.zero, R.one, R.zero) (a, R.zero, R.zero) =
            (R.add a a, R.zero, R.zero) := by
    apply Prod.ext
    · dsimp [sl2Ops]; rw [hR.2.2.2.2.2.2.1, R_zero_mul hR, R_neg_zero hR, hR.2.2.1]
    · apply Prod.ext
      · dsimp [sl2Ops]; rw [R_zero_mul hR, R_zero_mul hR, R_neg_zero hR, hR.2.1]
      · dsimp [sl2Ops]; rw [R_zero_mul hR, R_mul_zero hR, R_neg_zero hR, hR.2.1, hR.2.1]
  have hh : (sl2Ops R).bracket (b, R.zero, R.zero) (R.zero, R.zero, R.one) =
            (R.zero, b, R.zero) := by
    apply Prod.ext
    · dsimp [sl2Ops]; rw [R_zero_mul hR, R_mul_zero hR, R_neg_zero hR, hR.2.1, hR.2.1]
    · apply Prod.ext
      · dsimp [sl2Ops]; rw [hR.2.2.2.2.2.2.2.1, R_zero_mul hR, R_neg_zero hR, hR.2.2.1]
      · dsimp [sl2Ops]; rw [R_zero_mul hR, R_zero_mul hR, R_neg_zero hR, hR.2.1, hR.2.1]
  have hf : (sl2Ops R).bracket (R.zero, R.zero, c) (R.zero, R.one, R.zero) =
            (R.zero, R.zero, R.add c c) := by
    apply Prod.ext
    · dsimp [sl2Ops]; rw [R_zero_mul hR, R_zero_mul hR, R_neg_zero hR, hR.2.1, hR.2.1]
    · apply Prod.ext
      · dsimp [sl2Ops]; rw [R_zero_mul hR, R_mul_zero hR, R_neg_zero hR, hR.2.1]
      · dsimp [sl2Ops]; rw [hR.2.2.2.2.2.2.2.1, R_zero_mul hR, R_neg_zero hR, hR.2.2.1]
  have hβe : β (a, R.zero, R.zero) = K.zero := by
    apply K_eq_zero_of_add_self K
    have h1 := hbr (R.zero, R.one, R.zero) (a, R.zero, R.zero)
    rw [he] at h1
    have h2 : (R.add a a, R.zero, R.zero) =
              (sl2Ops R).add (a, R.zero, R.zero) (a, R.zero, R.zero) := by
      apply Prod.ext; rfl; apply Prod.ext; exact (hR.2.1 R.zero).symm; exact (hR.2.1 R.zero).symm
    rw [h2, hadd] at h1
    exact h1
  have hβh : β (R.zero, b, R.zero) = K.zero := by
    have h1 := hbr (b, R.zero, R.zero) (R.zero, R.zero, R.one)
    rw [hh] at h1
    exact h1
  have hβf : β (R.zero, R.zero, c) = K.zero := by
    apply K_eq_zero_of_add_self K
    have h1 := hbr (R.zero, R.zero, c) (R.zero, R.one, R.zero)
    rw [hf] at h1
    have h2 : (R.zero, R.zero, R.add c c) =
              (sl2Ops R).add (R.zero, R.zero, c) (R.zero, R.zero, c) := by
      apply Prod.ext; exact (hR.2.1 R.zero).symm; apply Prod.ext; exact (hR.2.1 R.zero).symm; rfl
    rw [h2, hadd] at h1
    exact h1
  have hdecomp : (a, b, c) =
      (sl2Ops R).add ((sl2Ops R).add (a, R.zero, R.zero) (R.zero, b, R.zero)) (R.zero, R.zero, c) := by
    apply Prod.ext
    · dsimp [sl2Ops]; rw [hR.2.2.1, hR.2.2.1]
    · apply Prod.ext
      · dsimp [sl2Ops]; rw [hR.2.1, hR.2.2.1]
      · dsimp [sl2Ops]; rw [hR.2.1, hR.2.1]
  rw [hdecomp, hadd, hadd, hβe, hβh, hβf, K.add_zero, K.add_zero]

private abbrev abLieOps (K : CharZeroFieldData) : LieAlgOps K where
  Carrier := K.Carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  bracket _ _ := K.zero

private theorem abLie_isLieAlg (K : CharZeroFieldData) : IsLieAlg (abLieOps K) := by
  refine ⟨K.add_assoc, K.zero_add, K.add_zero, K.add_comm, K.neg_add_cancel,
          K.left_distrib, K.right_distrib, K.mul_assoc, K.one_mul, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _; exact (K.add_zero K.zero).symm
  · intro c _ _; exact (K_mul_zero K c).symm
  · intro _ _ _; exact (K.add_zero K.zero).symm
  · intro c _ _; exact (K_mul_zero K c).symm
  · intro _; rfl
  · intro _ _ _; dsimp [abLieOps]; rw [K.add_zero, K.add_zero]

private def poly1Mono (K : CharZeroFieldData) (d : Nat) : Poly1 K :=
  ⟨fun n => if n = d then K.one else K.zero,
   ⟨d + 1, fun n hn => by
     have hne : n ≠ d := by omega
     simp [hne]⟩⟩

private theorem amalgam_cocone_to_ab (K : CharZeroFieldData) :
    ∃ (f₁ : (sl2Ops (baseAlgOps K)).Carrier → (abLieOps K).Carrier)
      (f₂ : (b2Ops (poly1AlgOps K)).Carrier → (abLieOps K).Carrier),
      IsLieHom f₁ ∧ IsLieHom f₂ ∧
      (∀ a, f₁ (b2InclSl2 K a) = f₂ (b2ConstIncl K a)) ∧
      f₂ (poly1Const K K.zero, poly1Mono K 1) = K.one := by
  refine ⟨fun _ => K.zero, fun y => y.2.1 1, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => (K.add_zero K.zero).symm, fun c _ => (K_mul_zero K c).symm, fun _ _ => rfl⟩
  · refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro a; rfl
  · rfl

private theorem sl2Poly_not_pushout (K : CharZeroFieldData) :
    ¬ IsLiePushout (b2InclSl2 K) (b2ConstIncl K) (sl2ConstIncl K) (b2PolyInclSl2Poly K) := by
  intro hpo
  rcases amalgam_cocone_to_ab K with ⟨f₁, f₂, hf₁, hf₂, hcomm, hf₂_one⟩
  rcases hpo.2.2.2.2 (abLieOps K) f₁ f₂ (abLie_isLieAlg K) hf₁ hf₂ hcomm with
    ⟨h, hh_hom, _, hh_j2, _⟩
  have hce : IsCE1Cocycle (sl2Ops (poly1AlgOps K)) h :=
    ⟨⟨hh_hom.1, hh_hom.2.1⟩, hh_hom.2.2⟩
  have hzero := sl2_H1_zero (poly1Alg_isCommAlg K) h hce
    (b2PolyInclSl2Poly K (poly1Const K K.zero, poly1Mono K 1))
  rw [hh_j2, hf₂_one] at hzero
  exact K.zero_ne_one hzero.symm

private theorem amalgam_map_not_iso (K : CharZeroFieldData)
    (P : LieAlgOps K)
    (ι₁ : (sl2Ops (baseAlgOps K)).Carrier → P.Carrier)
    (ι₂ : (b2Ops (poly1AlgOps K)).Carrier → P.Carrier)
    (Ψ : P.Carrier → (sl2Ops (poly1AlgOps K)).Carrier)
    (hpo : IsLiePushout (b2InclSl2 K) (b2ConstIncl K) ι₁ ι₂)
    (_hΨ : IsLieHom Ψ)
    (_hΨ1 : ∀ x, Ψ (ι₁ x) = sl2ConstIncl K x)
    (hΨ2 : ∀ y, Ψ (ι₂ y) = b2PolyInclSl2Poly K y) :
    ¬ IsLieIso Ψ := by
  intro ⟨_, g, hg_hom, hgΨ, _⟩
  rcases amalgam_cocone_to_ab K with ⟨f₁, f₂, hf₁, hf₂, hcomm, hf₂_one⟩
  rcases hpo.2.2.2.2 (abLieOps K) f₁ f₂ (abLie_isLieAlg K) hf₁ hf₂ hcomm with
    ⟨h, hh_hom, _, hh_ι2, _⟩
  have hcomp : IsCE1Cocycle (sl2Ops (poly1AlgOps K)) (fun x => h (g x)) := by
    refine ⟨⟨fun x y => by dsimp only; rw [hg_hom.1, hh_hom.1],
             fun c x => by dsimp only; rw [hg_hom.2.1, hh_hom.2.1]⟩,
            fun x y => by dsimp only; rw [hg_hom.2.2, hh_hom.2.2]⟩
  let y0 : (b2Ops (poly1AlgOps K)).Carrier := (poly1Const K K.zero, poly1Mono K 1)
  have hzero := sl2_H1_zero (poly1Alg_isCommAlg K) (fun x => h (g x)) hcomp (b2PolyInclSl2Poly K y0)
  rw [← hΨ2 y0, hgΨ (ι₂ y0), hh_ι2 y0, hf₂_one] at hzero
  exact K.zero_ne_one hzero.symm

/-!
## 6. Chevalley–Eilenberg Cohomology of `sl₂(K)`: `H² = 0` and Cartan `3`-Cocycle
-/

private theorem altBilin_skew {K : CharZeroFieldData} {L : LieAlgOps K}
    {ω : L.Carrier → L.Carrier → K.Carrier} (hω : IsAltBilinear L ω) (x y : L.Carrier) :
    ω y x = K.neg (ω x y) := by
  rcases hω with ⟨haddL, _, haddR, _, halt⟩
  have h := halt (L.add x y)
  rw [haddL, haddR, haddR, halt x, halt y, K.zero_add, K.add_zero] at h
  exact K_neg_unique K h

private theorem sl2Base_decomp (K : CharZeroFieldData)
    (x : (sl2Ops (baseAlgOps K)).Carrier) :
    x = (sl2Ops (baseAlgOps K)).add
          ((sl2Ops (baseAlgOps K)).add
            ((sl2Ops (baseAlgOps K)).smul x.1 (K.one, K.zero, K.zero))
            ((sl2Ops (baseAlgOps K)).smul x.2.1 (K.zero, K.one, K.zero)))
          ((sl2Ops (baseAlgOps K)).smul x.2.2 (K.zero, K.zero, K.one)) := by
  apply Prod.ext
  · dsimp [sl2Ops]; rw [K.mul_one, K_mul_zero, K_mul_zero, K.add_zero, K.add_zero]
  · apply Prod.ext
    · dsimp [sl2Ops]; rw [K_mul_zero, K.mul_one, K_mul_zero, K.zero_add, K.add_zero]
    · dsimp [sl2Ops]; rw [K_mul_zero, K_mul_zero, K.mul_one, K.zero_add, K.zero_add]

private theorem sl2_H2_zero (K : CharZeroFieldData)
    (ω : (sl2Ops (baseAlgOps K)).Carrier → (sl2Ops (baseAlgOps K)).Carrier → K.Carrier)
    (hω : IsCE2Cocycle (sl2Ops (baseAlgOps K)) ω) :
    IsCE2Coboundary (sl2Ops (baseAlgOps K)) ω := by
  rcases hω with ⟨hbil, _⟩
  rcases hbil with ⟨haddL, hsmulL, haddR, hsmulR, halt⟩
  have hskew : ∀ x y, ω y x = K.neg (ω x y) :=
    altBilin_skew ⟨haddL, hsmulL, haddR, hsmulR, halt⟩
  let e : (sl2Ops (baseAlgOps K)).Carrier := (K.one, K.zero, K.zero)
  let h : (sl2Ops (baseAlgOps K)).Carrier := (K.zero, K.one, K.zero)
  let f : (sl2Ops (baseAlgOps K)).Carrier := (K.zero, K.zero, K.one)
  let half := K_half K
  let β : (sl2Ops (baseAlgOps K)).Carrier → K.Carrier := fun x =>
    K.add (K.add (K.mul x.1 (K.mul half (ω h e))) (K.mul x.2.1 (ω e f)))
          (K.mul x.2.2 (K.neg (K.mul half (ω h f))))
  refine ⟨β, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    dsimp [β, sl2Ops]
    rw [K.right_distrib, K.right_distrib, K.right_distrib, K_add_pairs3]
  · intro c x
    dsimp [β, sl2Ops]
    rw [K.left_distrib, K.left_distrib, K.mul_assoc, K.mul_assoc, K.mul_assoc]
  · intro x y
    rcases x with ⟨a1, b1, c1⟩
    rcases y with ⟨a2, b2, c2⟩
    have hL := sl2Base_decomp K (a1, b1, c1)
    have hR := sl2Base_decomp K (a2, b2, c2)
    have hstep : ω (a1, b1, c1) (a2, b2, c2) =
        ω ((sl2Ops (baseAlgOps K)).add
             ((sl2Ops (baseAlgOps K)).add ((sl2Ops (baseAlgOps K)).smul a1 e)
                                          ((sl2Ops (baseAlgOps K)).smul b1 h))
             ((sl2Ops (baseAlgOps K)).smul c1 f))
          ((sl2Ops (baseAlgOps K)).add
             ((sl2Ops (baseAlgOps K)).add ((sl2Ops (baseAlgOps K)).smul a2 e)
                                          ((sl2Ops (baseAlgOps K)).smul b2 h))
             ((sl2Ops (baseAlgOps K)).smul c2 f)) := by
      rw [← hL, ← hR]
    rw [hstep]
    rw [haddL, haddL, haddR, haddR, haddR, haddR, haddR, haddR]
    rw [hsmulL, hsmulL, hsmulL, hsmulL, hsmulL, hsmulL, hsmulL, hsmulL, hsmulL]
    rw [hsmulR, hsmulR, hsmulR, hsmulR, hsmulR, hsmulR, hsmulR, hsmulR, hsmulR]
    change K.add
      (K.add
        (K.add (K.add (K.mul a1 (K.mul a2 (ω e e))) (K.mul a1 (K.mul b2 (ω e h)))) (K.mul a1 (K.mul c2 (ω e f))))
        (K.add (K.add (K.mul b1 (K.mul a2 (ω h e))) (K.mul b1 (K.mul b2 (ω h h)))) (K.mul b1 (K.mul c2 (ω h f)))))
      (K.add (K.add (K.mul c1 (K.mul a2 (ω f e))) (K.mul c1 (K.mul b2 (ω f h)))) (K.mul c1 (K.mul c2 (ω f f)))) =
      β ((sl2Ops (baseAlgOps K)).bracket (a1, b1, c1) (a2, b2, c2))
    rw [halt e, halt h, halt f, K_mul_zero, K_mul_zero, K_mul_zero, K_mul_zero, K_mul_zero, K_mul_zero]
    rw [K.zero_add, K.add_zero, K.add_zero]
    rw [hskew e h, hskew e f, hskew h f]
    rw [K_mul_neg, K_mul_neg, K_mul_neg, K_mul_neg]
    dsimp [β, sl2Ops]
    have h2he : K.mul (K.add (K.add (K.mul b1 a2) (K.neg (K.mul a1 b2)))
                             (K.add (K.mul b1 a2) (K.neg (K.mul a1 b2))))
                      (K.mul half (ω h e)) =
                K.mul (K.add (K.mul b1 a2) (K.neg (K.mul a1 b2))) (ω h e) := by
      rw [← K.mul_assoc, K_two_mul_half]
    have h2hf : K.mul (K.add (K.add (K.mul c1 b2) (K.neg (K.mul b1 c2)))
                             (K.add (K.mul c1 b2) (K.neg (K.mul b1 c2))))
                      (K.neg (K.mul half (ω h f))) =
                K.neg (K.mul (K.add (K.mul c1 b2) (K.neg (K.mul b1 c2))) (ω h f)) := by
      rw [K_mul_neg, ← K.mul_assoc, K_two_mul_half]
    rw [h2he, h2hf]
    rw [K.right_distrib, K_neg_mul, K.right_distrib, K_neg_mul, K.right_distrib, K_neg_mul,
        K_neg_add, K_neg_neg]
    rw [← K.mul_assoc, ← K.mul_assoc, ← K.mul_assoc, ← K.mul_assoc, ← K.mul_assoc, ← K.mul_assoc]
    have heh : ω e h = K.neg (ω h e) := hskew h e
    rw [heh, K_mul_neg, K_mul_neg]
    have h6 : ∀ p1 p2 q1 q2 r1 r2 : K.Carrier,
        K.add (K.add (K.add p1 q1) (K.add p2 r1)) (K.add q2 r2) =
        K.add (K.add (K.add p2 p1) (K.add q1 q2)) (K.add r2 r1) := by
      intro p1 p2 q1 q2 r1 r2
      calc K.add (K.add (K.add p1 q1) (K.add p2 r1)) (K.add q2 r2)
          = K.add (K.add (K.add p1 p2) (K.add q1 r1)) (K.add q2 r2) := by
              rw [K_add_four_swap K p1 q1 p2 r1]
        _ = K.add (K.add p2 p1) (K.add (K.add q1 r1) (K.add q2 r2)) := by
              rw [K.add_comm p1 p2, K.add_assoc]
        _ = K.add (K.add p2 p1) (K.add (K.add q1 q2) (K.add r2 r1)) := by
              rw [K_add_four_swap K q1 r1 q2 r2, K.add_comm r1 r2]
        _ = K.add (K.add (K.add p2 p1) (K.add q1 q2)) (K.add r2 r1) := by
              rw [← K.add_assoc]
    rw [K_neg_neg, K_mul_neg]
    exact h6 _ _ _ _ _ _

private theorem killingForm_symm (K : CharZeroFieldData)
    (x y : (sl2Ops (baseAlgOps K)).Carrier) :
    killingForm K x y = killingForm K y x := by
  dsimp [killingForm]
  rw [K.mul_comm x.2.1 y.2.1, K.mul_comm x.1 y.2.2, K.mul_comm x.2.2 y.1,
      K.add_comm (K.mul y.2.2 x.1)]

private theorem killingForm_add_left (K : CharZeroFieldData)
    (x1 x2 y : (sl2Ops (baseAlgOps K)).Carrier) :
    killingForm K ((sl2Ops (baseAlgOps K)).add x1 x2) y =
      K.add (killingForm K x1 y) (killingForm K x2 y) := by
  dsimp [killingForm, sl2Ops]
  rw [K.right_distrib, K.right_distrib, K.right_distrib]
  rw [K_add_four_swap K (K.mul x1.2.1 y.2.1) (K.mul x2.2.1 y.2.1)
                        (K.mul x1.2.1 y.2.1) (K.mul x2.2.1 y.2.1)]
  rw [K_add_four_swap K (K.mul x1.1 y.2.2) (K.mul x2.1 y.2.2)
                        (K.mul x1.2.2 y.1) (K.mul x2.2.2 y.1)]
  rw [K_add_four_swap]

private theorem killingForm_smul_left (K : CharZeroFieldData)
    (c : K.Carrier) (x y : (sl2Ops (baseAlgOps K)).Carrier) :
    killingForm K ((sl2Ops (baseAlgOps K)).smul c x) y = K.mul c (killingForm K x y) := by
  dsimp [killingForm, sl2Ops]
  rw [K.left_distrib, K.left_distrib, K.left_distrib,
      K.mul_assoc, K.mul_assoc, K.mul_assoc]

private theorem killingForm_zero_right (K : CharZeroFieldData)
    (x : (sl2Ops (baseAlgOps K)).Carrier) :
    killingForm K x (sl2Ops (baseAlgOps K)).zero = K.zero := by
  dsimp [killingForm, sl2Ops]
  rw [K_mul_zero, K_mul_zero, K_mul_zero, K.add_zero, K.add_zero]

private theorem killingForm_add_right (K : CharZeroFieldData)
    (x y1 y2 : (sl2Ops (baseAlgOps K)).Carrier) :
    killingForm K x ((sl2Ops (baseAlgOps K)).add y1 y2) =
      K.add (killingForm K x y1) (killingForm K x y2) := by
  rw [killingForm_symm, killingForm_add_left, killingForm_symm K y1 x, killingForm_symm K y2 x]

private theorem killingForm_smul_right (K : CharZeroFieldData)
    (c : K.Carrier) (x y : (sl2Ops (baseAlgOps K)).Carrier) :
    killingForm K x ((sl2Ops (baseAlgOps K)).smul c y) = K.mul c (killingForm K x y) := by
  rw [killingForm_symm, killingForm_smul_left, killingForm_symm]

private theorem killingForm_invar (K : CharZeroFieldData)
    (x y z : (sl2Ops (baseAlgOps K)).Carrier) :
    killingForm K ((sl2Ops (baseAlgOps K)).bracket x y) z =
      killingForm K x ((sl2Ops (baseAlgOps K)).bracket y z) := by
  rcases x with ⟨a1, b1, c1⟩
  rcases y with ⟨a2, b2, c2⟩
  rcases z with ⟨a3, b3, c3⟩
  dsimp [killingForm, sl2Ops]
  simp only [K.right_distrib, K.left_distrib, K_neg_mul, K_mul_neg, K.mul_assoc]
  have hterm : ∀ p1 p2 p3 q1 q2 q3 : K.Carrier,
      let A := K.add (K.add (K.add p1 (K.neg q1)) (K.add p2 (K.neg q2))) (K.add p3 (K.neg q3))
      K.add (K.add (K.add p1 (K.neg q1)) (K.add p1 (K.neg q1)))
            (K.add (K.add (K.add p2 (K.neg q2)) (K.add p2 (K.neg q2)))
                   (K.add (K.add p3 (K.neg q3)) (K.add p3 (K.neg q3)))) = K.add A A := by
    intro p1 p2 p3 q1 q2 q3
    dsimp only
    rw [← K.add_assoc, K_add_pairs3]
  have hcomm :
      K.add (K.add (K.add (K.mul a1 (K.mul c2 b3)) (K.neg (K.mul c1 (K.mul a2 b3))))
                   (K.add (K.mul b1 (K.mul a2 c3)) (K.neg (K.mul a1 (K.mul b2 c3)))))
            (K.add (K.mul c1 (K.mul b2 a3)) (K.neg (K.mul b1 (K.mul c2 a3)))) =
      K.add (K.add (K.add (K.mul b1 (K.mul a2 c3)) (K.neg (K.mul b1 (K.mul c2 a3))))
                   (K.add (K.mul a1 (K.mul c2 b3)) (K.neg (K.mul a1 (K.mul b2 c3)))))
            (K.add (K.mul c1 (K.mul b2 a3)) (K.neg (K.mul c1 (K.mul a2 b3)))) := by
    have h6 : ∀ u1 v1 u2 v2 u3 v3 : K.Carrier,
        K.add (K.add (K.add u1 v1) (K.add u2 v2)) (K.add u3 v3) =
        K.add (K.add (K.add u2 v3) (K.add u1 v2)) (K.add u3 v1) := by
      intro u1 v1 u2 v2 u3 v3
      have hmid : K.add (K.add v1 v2) (K.add u3 v3) = K.add (K.add v3 v2) (K.add u3 v1) := by
        calc K.add (K.add v1 v2) (K.add u3 v3)
            = K.add (K.add v1 u3) (K.add v2 v3) := K_add_four_swap K v1 v2 u3 v3
          _ = K.add (K.add u3 v1) (K.add v3 v2) := by rw [K.add_comm v1 u3, K.add_comm v2 v3]
          _ = K.add (K.add v3 v2) (K.add u3 v1) := K.add_comm _ _
      calc K.add (K.add (K.add u1 v1) (K.add u2 v2)) (K.add u3 v3)
          = K.add (K.add (K.add u1 u2) (K.add v1 v2)) (K.add u3 v3) := by rw [K_add_four_swap K u1 v1 u2 v2]
        _ = K.add (K.add u2 u1) (K.add (K.add v1 v2) (K.add u3 v3)) := by
              rw [K.add_comm u1 u2, K.add_assoc]
        _ = K.add (K.add u2 u1) (K.add (K.add v3 v2) (K.add u3 v1)) := by rw [hmid]
        _ = K.add (K.add (K.add u2 u1) (K.add v3 v2)) (K.add u3 v1) := by rw [← K.add_assoc]
        _ = K.add (K.add (K.add u2 v3) (K.add u1 v2)) (K.add u3 v1) := by rw [K_add_four_swap K u2 u1 v3 v2]
    exact h6 _ _ _ _ _ _
  rw [hterm, hterm, hcomm]

private theorem sl2_bracket_skew {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (x y : (sl2Ops R).Carrier) :
    (sl2Ops R).bracket y x = (sl2Ops R).neg ((sl2Ops R).bracket x y) := by
  have hsub : ∀ u v : R.Carrier,
      R.add u (R.neg v) = R.neg (R.add v (R.neg u)) := by
    intro u v; rw [R_neg_add hR, R_neg_neg hR, hR.2.2.2.1]
  have hmul_comm := hR.2.2.2.2.2.2.2.2.1
  apply Prod.ext
  · dsimp [sl2Ops]
    rw [hmul_comm y.2.1 x.1, hmul_comm y.1 x.2.1, R_neg_add hR, hsub]
  · apply Prod.ext
    · dsimp [sl2Ops]
      rw [hmul_comm y.1 x.2.2, hmul_comm y.2.2 x.1, hsub]
    · dsimp [sl2Ops]
      rw [hmul_comm y.2.2 x.2.1, hmul_comm y.2.1 x.2.2, R_neg_add hR, hsub]

private theorem cartan3_isCocycle_and_not_coboundary (K : CharZeroFieldData) :
    IsCE3Cocycle (sl2Ops (baseAlgOps K)) (cartan3Form K) ∧
    ¬ IsCE3Coboundary (sl2Ops (baseAlgOps K)) (cartan3Form K) := by
  have hbase := baseAlg_isCommAlg K
  have hsl := sl2_isLieAlg hbase
  constructor
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x1 x2 y z; exact killingForm_add_left K x1 x2 _
    · intro c x y z; exact killingForm_smul_left K c x _
    · intro x y1 y2 z
      unfold cartan3Form
      rw [hsl.2.2.2.2.2.2.2.2.2.1, killingForm_add_right]
    · intro c x y z
      unfold cartan3Form
      rw [hsl.2.2.2.2.2.2.2.2.2.2.1, killingForm_smul_right]
    · intro x y z1 z2
      unfold cartan3Form
      rw [hsl.2.2.2.2.2.2.2.2.2.2.2.1, killingForm_add_right]
    · intro c x y z
      unfold cartan3Form
      rw [hsl.2.2.2.2.2.2.2.2.2.2.2.2.1, killingForm_smul_right]
    · intro x y
      unfold cartan3Form
      rw [← killingForm_invar K x x y, hsl.2.2.2.2.2.2.2.2.2.2.2.2.2.1, killingForm_symm,
          killingForm_zero_right]
    · intro x y
      unfold cartan3Form
      rw [hsl.2.2.2.2.2.2.2.2.2.2.2.2.2.1, killingForm_zero_right]
    · intro x y z w
      unfold cartan3Form
      have hsym := killingForm_symm K
      have hneg_r : ∀ u v, killingForm K u ((sl2Ops (baseAlgOps K)).neg v) = K.neg (killingForm K u v) := by
        intro u v
        apply K_neg_unique K
        rw [← killingForm_add_right, hsl.2.2.2.1, hsl.2.2.2.2.1, killingForm_zero_right]
      have h1 : killingForm K ((sl2Ops (baseAlgOps K)).bracket y z) ((sl2Ops (baseAlgOps K)).bracket x w) =
                killingForm K ((sl2Ops (baseAlgOps K)).bracket x w) ((sl2Ops (baseAlgOps K)).bracket y z) :=
        hsym _ _
      have h2 : K.neg (killingForm K ((sl2Ops (baseAlgOps K)).bracket y w) ((sl2Ops (baseAlgOps K)).bracket x z)) =
                K.neg (killingForm K ((sl2Ops (baseAlgOps K)).bracket x z) ((sl2Ops (baseAlgOps K)).bracket y w)) := by
        rw [hsym]
      have h3 : killingForm K ((sl2Ops (baseAlgOps K)).bracket z w) ((sl2Ops (baseAlgOps K)).bracket x y) =
                killingForm K ((sl2Ops (baseAlgOps K)).bracket x y) ((sl2Ops (baseAlgOps K)).bracket z w) :=
        hsym _ _
      rw [h1, h2, h3]
      have htriple :
          K.add (K.add (killingForm K ((sl2Ops (baseAlgOps K)).bracket x y) ((sl2Ops (baseAlgOps K)).bracket z w))
                       (K.neg (killingForm K ((sl2Ops (baseAlgOps K)).bracket x z) ((sl2Ops (baseAlgOps K)).bracket y w))))
                (killingForm K ((sl2Ops (baseAlgOps K)).bracket x w) ((sl2Ops (baseAlgOps K)).bracket y z)) = K.zero := by
        rw [killingForm_invar K x y _, killingForm_invar K x z _, killingForm_invar K x w _]
        rw [← hneg_r, ← killingForm_add_right, ← killingForm_add_right]
        have hskew_yw : (sl2Ops (baseAlgOps K)).neg ((sl2Ops (baseAlgOps K)).bracket z ((sl2Ops (baseAlgOps K)).bracket y w)) =
                        (sl2Ops (baseAlgOps K)).bracket z ((sl2Ops (baseAlgOps K)).bracket w y) := by
          rw [sl2_bracket_skew hbase y w]
          have hneg_br : ∀ u v, (sl2Ops (baseAlgOps K)).bracket u ((sl2Ops (baseAlgOps K)).neg v) =
                                (sl2Ops (baseAlgOps K)).neg ((sl2Ops (baseAlgOps K)).bracket u v) := by
            intro u v
            have hadd0 : (sl2Ops (baseAlgOps K)).add ((sl2Ops (baseAlgOps K)).bracket u v)
                           ((sl2Ops (baseAlgOps K)).bracket u ((sl2Ops (baseAlgOps K)).neg v)) =
                         (sl2Ops (baseAlgOps K)).zero := by
              rw [← hsl.2.2.2.2.2.2.2.2.2.2.2.1, hsl.2.2.2.1, hsl.2.2.2.2.1]
              have e := hsl.2.2.2.2.2.2.2.2.2.2.2.2.1 K.zero u (sl2Ops (baseAlgOps K)).zero
              have hsm0 : ∀ a, (sl2Ops (baseAlgOps K)).smul K.zero a = (sl2Ops (baseAlgOps K)).zero := fun a => by
                apply Prod.ext; exact K_zero_mul K _; apply Prod.ext; exact K_zero_mul K _; exact K_zero_mul K _
              rw [hsm0, hsm0] at e
              exact e
            have hinv := congrArg ((sl2Ops (baseAlgOps K)).add ((sl2Ops (baseAlgOps K)).neg ((sl2Ops (baseAlgOps K)).bracket u v))) hadd0
            rw [← hsl.1, hsl.2.2.2.2.1, hsl.2.1, hsl.2.2.1] at hinv
            exact hinv
          rw [hneg_br]
        rw [hskew_yw, hsl.2.2.2.2.2.2.2.2.2.2.2.2.2.2 y z w, killingForm_zero_right]
      have hrearr : ∀ u v w : K.Carrier,
          K.add (K.add (K.add u v) (K.add w w)) (K.add v u) =
          K.add (K.add (K.add u v) w) (K.add (K.add u v) w) := by
        intro u v w
        rw [K.add_comm v u]
        calc K.add (K.add (K.add u v) (K.add w w)) (K.add u v)
            = K.add (K.add (K.add u v) (K.add u v)) (K.add w w) := by
                rw [K.add_assoc, K.add_comm (K.add w w) (K.add u v), ← K.add_assoc]
          _ = K.add (K.add (K.add u v) w) (K.add (K.add u v) w) := K_add_four_swap K _ _ _ _
      rw [hrearr, htriple, K.add_zero]
  · intro ⟨α, hα, hη⟩
    let e : (sl2Ops (baseAlgOps K)).Carrier := (K.one, K.zero, K.zero)
    let h : (sl2Ops (baseAlgOps K)).Carrier := (K.zero, K.one, K.zero)
    let f : (sl2Ops (baseAlgOps K)).Carrier := (K.zero, K.zero, K.one)
    have heval := hη e h f
    have hbr_eh : (sl2Ops (baseAlgOps K)).bracket e h =
                  (sl2Ops (baseAlgOps K)).smul (K.neg (K.add K.one K.one)) e := by
      apply Prod.ext
      · dsimp [sl2Ops, e, h]; rw [K_zero_mul, K.one_mul, K.zero_add, K_neg_add, K.mul_one]
      · apply Prod.ext
        · dsimp [sl2Ops, e, h]; rw [K_mul_zero, K_zero_mul, K_neg_zero, K.add_zero, K_mul_zero]
        · dsimp [sl2Ops, e, h]; rw [K_zero_mul, K_mul_zero, K_neg_zero, K.add_zero, K.add_zero, K_mul_zero]
    have hbr_hf : (sl2Ops (baseAlgOps K)).bracket h f =
                  (sl2Ops (baseAlgOps K)).smul (K.neg (K.add K.one K.one)) f := by
      apply Prod.ext
      · dsimp [sl2Ops, h, f]; rw [K_mul_zero, K_zero_mul, K_neg_zero, K.add_zero, K.add_zero, K_mul_zero]
      · apply Prod.ext
        · dsimp [sl2Ops, h, f]; rw [K_zero_mul, K_zero_mul, K_neg_zero, K.add_zero, K_mul_zero]
        · dsimp [sl2Ops, h, f]; rw [K_zero_mul, K.one_mul, K.zero_add, K_neg_add, K.mul_one]
    have hbr_fe : (sl2Ops (baseAlgOps K)).bracket f e =
                  (sl2Ops (baseAlgOps K)).smul (K.neg K.one) h := by
      apply Prod.ext
      · dsimp [sl2Ops, f, e, h]; rw [K_zero_mul, K_zero_mul, K_neg_zero, K.add_zero, K.add_zero, K_mul_zero]
      · apply Prod.ext
        · dsimp [sl2Ops, f, e, h]; rw [K_zero_mul, K.one_mul, K.zero_add, K.mul_one]
        · dsimp [sl2Ops, f, e, h]; rw [K_mul_zero, K_zero_mul, K_neg_zero, K.add_zero, K.add_zero, K_mul_zero]
    have hlhs : cartan3Form K e h f = K.neg (K.add K.one K.one) := by
      unfold cartan3Form
      rw [hbr_hf, killingForm_smul_right]
      have hkef : killingForm K e f = K.one := by
        dsimp [killingForm, e, f]; rw [K_zero_mul, K.add_zero, K.one_mul, K.add_zero, K.zero_add]
      rw [hkef, K.mul_one]
    have hrhs : K.add (K.add (α ((sl2Ops (baseAlgOps K)).bracket e h) f)
                             (α ((sl2Ops (baseAlgOps K)).bracket h f) e))
                      (α ((sl2Ops (baseAlgOps K)).bracket f e) h) = K.zero := by
      rw [hbr_eh, hbr_hf, hbr_fe, hα.2.1, hα.2.1, hα.2.1, hα.2.2.2.2 h, K_mul_zero, K.add_zero]
      rw [altBilin_skew hα e f, K_mul_neg, K_add_neg_cancel]
    rw [hlhs, hrhs] at heval
    have h20 : K.add K.one K.one = K.zero := by
      have hneg := congrArg K.neg heval
      rw [K_neg_neg, K_neg_zero] at hneg
      exact hneg
    exact K_two_ne_zero K h20

/-!
## 7. Kassel `2`-Cocycles & Exact Coboundary Criterion
-/

private theorem cyclic_skew {K : CharZeroFieldData} {R : CommAlgOps K}
    {α : R.Carrier → R.Carrier → K.Carrier} (hα : IsCyclic1Cocycle R α) (f g : R.Carrier) :
    α g f = K.neg (α f g) := by
  rcases hα with ⟨haddL, _, haddR, _, halt, _⟩
  have h := halt (R.add f g)
  rw [haddL, haddR, haddR, halt f, halt g, K.zero_add, K.add_zero] at h
  exact K_neg_unique K h

private theorem cyclic_neg_left {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    {α : R.Carrier → R.Carrier → K.Carrier} (hα : IsCyclic1Cocycle R α) (f g : R.Carrier) :
    α (R.neg f) g = K.neg (α f g) := by
  apply K_neg_unique K
  rw [← hα.1, R_add_neg_cancel hR]
  have h1 : K.add (α R.zero g) (α R.zero g) = K.add (α R.zero g) K.zero := by
    rw [← hα.1, hR.2.1, K.add_zero]
  exact K_add_left_cancel K h1

private theorem K_nine_rearr (K : CharZeroFieldData)
    (u1 v1 w1 u2 v2 w2 u3 v3 w3 : K.Carrier) :
    K.add (K.add (K.add (K.add u1 v1) w1) (K.add (K.add u2 v2) w2)) (K.add (K.add u3 v3) w3) =
    K.add (K.add (K.add (K.add u1 w2) v3) (K.add (K.add u2 w3) v1)) (K.add (K.add u3 w1) v2) := by
  have hl : ∀ a1 b1 c1 a2 b2 c2 a3 b3 c3 : K.Carrier,
      K.add (K.add (K.add (K.add a1 b1) c1) (K.add (K.add a2 b2) c2)) (K.add (K.add a3 b3) c3) =
      K.add (K.add (K.add (K.add a1 a2) a3) (K.add (K.add b1 b2) b3)) (K.add (K.add c1 c2) c3) := by
    intro a1 b1 c1 a2 b2 c2 a3 b3 c3
    rw [K_add_four_swap K (K.add a1 b1) c1 (K.add a2 b2) c2,
        K_add_four_swap K a1 b1 a2 b2,
        K_add_four_swap K (K.add (K.add a1 a2) (K.add b1 b2)) (K.add c1 c2) (K.add a3 b3) c3,
        K_add_four_swap K (K.add a1 a2) (K.add b1 b2) a3 b3]
  rw [hl u1 v1 w1 u2 v2 w2 u3 v3 w3, hl u1 w2 v3 u2 w3 v1 u3 w1 v2]
  rw [K.add_assoc (K.add (K.add u1 u2) u3), K.add_assoc (K.add (K.add u1 u2) u3)]
  congr 1
  rw [K.add_comm (K.add (K.add v1 v2) v3) (K.add (K.add w1 w2) w3)]
  congr 1
  · exact K_add3_rot K w1 w2 w3
  · rw [K_add3_rot K v1 v2 v3, K_add3_rot K v2 v3 v1]

private theorem kassel2_cocycle_and_criterion {K : CharZeroFieldData} {R : CommAlgOps K}
    (hR : IsCommAlg R) (α : R.Carrier → R.Carrier → K.Carrier) (hα : IsCyclic1Cocycle R α) :
    IsCE2Cocycle (sl2Ops R) (kassel2Form R α) ∧
    (IsCE2Coboundary (sl2Ops R) (kassel2Form R α) ↔ ∀ f g, α f g = K.zero) := by
  have hskew := cyclic_skew hα
  have hnegL := cyclic_neg_left hR hα
  constructor
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x y z
      dsimp [kassel2Form, sl2Ops]
      rw [hα.1, hα.1, hα.1]
      rw [K_add_four_swap K (α x.2.1 z.2.1) (α y.2.1 z.2.1) (α x.2.1 z.2.1) (α y.2.1 z.2.1)]
      rw [K_add_four_swap K (α x.1 z.2.2) (α y.1 z.2.2) (α x.2.2 z.1) (α y.2.2 z.1)]
      rw [K_add_four_swap]
    · intro c x y
      dsimp [kassel2Form, sl2Ops]
      rw [hα.2.1, hα.2.1, hα.2.1, K.left_distrib, K.left_distrib, K.left_distrib]
    · intro x y z
      dsimp [kassel2Form, sl2Ops]
      rw [hα.2.2.1, hα.2.2.1, hα.2.2.1]
      rw [K_add_four_swap K (α x.2.1 y.2.1) (α x.2.1 z.2.1) (α x.2.1 y.2.1) (α x.2.1 z.2.1)]
      rw [K_add_four_swap K (α x.1 y.2.2) (α x.1 z.2.2) (α x.2.2 y.1) (α x.2.2 z.1)]
      rw [K_add_four_swap]
    · intro c x y
      dsimp [kassel2Form, sl2Ops]
      rw [hα.2.2.2.1, hα.2.2.2.1, hα.2.2.2.1, K.left_distrib, K.left_distrib, K.left_distrib]
    · intro x
      dsimp [kassel2Form]
      rw [hα.2.2.2.2.1, K.add_zero, hskew x.1 x.2.2, K_add_neg_cancel, K.zero_add]
    · intro x y z
      rcases x with ⟨a1, b1, c1⟩
      rcases y with ⟨a2, b2, c2⟩
      rcases z with ⟨a3, b3, c3⟩
      have hterm : ∀ (p1 q1 r1 p2 q2 r2 p3 q3 r3 : R.Carrier),
          kassel2Form R α ((sl2Ops R).bracket (p1, q1, r1) (p2, q2, r2)) (p3, q3, r3) =
          let u := K.add (K.add (K.add (α (R.mul p1 r2) q3) (K.neg (α (R.mul r1 p2) q3)))
                                (K.add (α (R.mul q1 p2) r3) (K.neg (α (R.mul p1 q2) r3))))
                         (K.add (α (R.mul r1 q2) p3) (K.neg (α (R.mul q1 r2) p3)))
          K.add u u := by
        intro p1 q1 r1 p2 q2 r2 p3 q3 r3
        dsimp [kassel2Form, sl2Ops]
        rw [hα.1, hα.1, hα.1, hα.1, hα.1, hnegL, hnegL, hnegL]
        rw [← K.add_assoc, K_add_pairs3]
      rw [hterm a1 b1 c1 a2 b2 c2 a3 b3 c3, hterm a2 b2 c2 a3 b3 c3 a1 b1 c1,
          hterm a3 b3 c3 a1 b1 c1 a2 b2 c2]
      have hsum_dbl : ∀ u v w : K.Carrier,
          K.add (K.add u v) w = K.zero →
          K.add (K.add (K.add u u) (K.add v v)) (K.add w w) = K.zero := by
        intro u v w h
        rw [K_add_four_swap K u u v v, K_add_four_swap K (K.add u v) (K.add u v) w w, h, K.zero_add]
      apply hsum_dbl
      have hcyc := hα.2.2.2.2.2
      have hsplit : ∀ (x1 y1 x2 y2 x3 y3 : K.Carrier),
          K.add (K.add (K.add x1 (K.neg y1)) (K.add x2 (K.neg y2))) (K.add x3 (K.neg y3)) =
          K.add (K.add (K.add x1 x2) x3) (K.neg (K.add (K.add y1 y2) y3)) := by
        intro x1 y1 x2 y2 x3 y3
        rw [K_add_four_swap K x1 (K.neg y1) x2 (K.neg y2),
            K_add_four_swap K (K.add x1 x2) (K.add (K.neg y1) (K.neg y2)) x3 (K.neg y3),
            K_neg_add, K_neg_add]
      rw [hsplit, hsplit, hsplit, K_add_pairs3, ← K_neg_add, ← K_neg_add]
      have hpos :
          K.add
            (K.add (K.add (K.add (α (R.mul a1 c2) b3) (α (R.mul b1 a2) c3)) (α (R.mul c1 b2) a3))
                   (K.add (K.add (α (R.mul a2 c3) b1) (α (R.mul b2 a3) c1)) (α (R.mul c2 b3) a1)))
            (K.add (K.add (α (R.mul a3 c1) b2) (α (R.mul b3 a1) c2)) (α (R.mul c3 b1) a2)) = K.zero := by
        rw [K_nine_rearr K, hcyc a1 c2 b3, hcyc a2 c3 b1, hcyc a3 c1 b2, K.add_zero, K.add_zero]
      have hneg :
          K.add
            (K.add (K.add (K.add (α (R.mul c1 a2) b3) (α (R.mul a1 b2) c3)) (α (R.mul b1 c2) a3))
                   (K.add (K.add (α (R.mul c2 a3) b1) (α (R.mul a2 b3) c1)) (α (R.mul b2 c3) a1)))
            (K.add (K.add (α (R.mul c3 a1) b2) (α (R.mul a3 b1) c2)) (α (R.mul b3 c1) a2)) = K.zero := by
        -- Notice the negative terms pair with cyclic triples in the opposite order:
        -- (c1 a2, b3) + (a2 b3, c1) + (b3 c1, a2) = 0, etc.
        have h9' : ∀ u1 v1 w1 u2 v2 w2 u3 v3 w3 : K.Carrier,
            K.add (K.add (K.add (K.add u1 v1) w1) (K.add (K.add u2 v2) w2)) (K.add (K.add u3 v3) w3) =
            K.add (K.add (K.add (K.add u1 v2) w3) (K.add (K.add u2 v3) w1)) (K.add (K.add u3 v1) w2) := by
          intro u1 v1 w1 u2 v2 w2 u3 v3 w3
          have hl : ∀ a1 b1 c1 a2 b2 c2 a3 b3 c3 : K.Carrier,
              K.add (K.add (K.add (K.add a1 b1) c1) (K.add (K.add a2 b2) c2)) (K.add (K.add a3 b3) c3) =
              K.add (K.add (K.add (K.add a1 a2) a3) (K.add (K.add b1 b2) b3)) (K.add (K.add c1 c2) c3) := by
            intro a1 b1 c1 a2 b2 c2 a3 b3 c3
            rw [K_add_four_swap K (K.add a1 b1) c1 (K.add a2 b2) c2,
                K_add_four_swap K a1 b1 a2 b2,
                K_add_four_swap K (K.add (K.add a1 a2) (K.add b1 b2)) (K.add c1 c2) (K.add a3 b3) c3,
                K_add_four_swap K (K.add a1 a2) (K.add b1 b2) a3 b3]
          rw [hl u1 v1 w1 u2 v2 w2 u3 v3 w3, hl u1 v2 w3 u2 v3 w1 u3 v1 w2]
          congr 1
          · congr 1
            exact K_add3_rot K v1 v2 v3
          · rw [K_add3_rot K w1 w2 w3, K_add3_rot K w2 w3 w1]
        rw [h9', hcyc c1 a2 b3, hcyc c2 a3 b1, hcyc c3 a1 b2, K.add_zero, K.add_zero]
      rw [hpos, hneg, K_neg_zero, K.add_zero]
  · constructor
    · intro ⟨β, ⟨haddβ, _⟩, hβ⟩ f g
      apply K_eq_zero_of_add_self K
      have h0 : (sl2Ops R).bracket (R.zero, f, R.zero) (R.zero, g, R.zero) = (sl2Ops R).zero := by
        apply Prod.ext
        · dsimp [sl2Ops]; rw [R_mul_zero hR, R_zero_mul hR, R_neg_zero hR, hR.2.1, hR.2.1]
        · apply Prod.ext
          · dsimp [sl2Ops]; rw [R_zero_mul hR, R_neg_zero hR, hR.2.1]
          · dsimp [sl2Ops]; rw [R_zero_mul hR, R_mul_zero hR, R_neg_zero hR, hR.2.1, hR.2.1]
      have hβ0 : β (sl2Ops R).zero = K.zero := by
        have e : K.add (β (sl2Ops R).zero) (β (sl2Ops R).zero) = K.add (β (sl2Ops R).zero) K.zero := by
          have hz : (sl2Ops R).add (sl2Ops R).zero (sl2Ops R).zero = (sl2Ops R).zero :=
            (sl2_isLieAlg hR).2.1 _
          rw [← haddβ, hz, K.add_zero]
        exact K_add_left_cancel K e
      have heval := hβ (R.zero, f, R.zero) (R.zero, g, R.zero)
      rw [h0, hβ0] at heval
      dsimp [kassel2Form] at heval
      rw [hα.2.2.2.2.1 R.zero, K.add_zero, K.add_zero] at heval
      exact heval
    · intro hzero
      refine ⟨fun _ => K.zero, ⟨fun _ _ => (K.add_zero K.zero).symm, fun c _ => (K_mul_zero K c).symm⟩, ?_⟩
      intro x y
      dsimp [kassel2Form]
      rw [hzero, hzero, hzero, K.add_zero, K.add_zero]

/-!
## 8. One-Variable Cyclic `1`-Cocycles Vanish (`HC¹(K[T]) = 0`) and `sl₂ ⊗ T·K[T]`
-/

private theorem poly1Mono_mul (K : CharZeroFieldData) (a b : Nat) :
    poly1Mul K (poly1Mono K a) (poly1Mono K b) = poly1Mono K (a + b) := by
  apply Subtype.ext
  funext n
  dsimp [poly1Mul, poly1Mono]
  by_cases h : n = a + b
  · subst h
    rw [finSum_single K _ (by omega : a < a + b + 1) (fun i _ hi => by simp [hi, K_zero_mul])]
    have hsub : a + b - a = b := by omega
    simp [hsub, K.one_mul]
  · simp only [h, ↓reduceIte]
    apply finSum_zero K
    intro i hi
    by_cases hia : i = a
    · subst hia
      have hne : n - i ≠ b := by omega
      simp [hne, K_mul_zero]
    · simp [hia, K_zero_mul]

private def poly1Trunc (K : CharZeroFieldData) (p : Poly1 K) : Nat → Poly1 K
  | 0 => poly1Const K K.zero
  | n + 1 => poly1Add K (poly1Trunc K p n) (poly1Smul K (p.1 n) (poly1Mono K n))

private theorem poly1Trunc_coeff (K : CharZeroFieldData) (p : Poly1 K) (N n : Nat) :
    (poly1Trunc K p N).1 n = if n < N then p.1 n else K.zero := by
  induction N with
  | zero =>
      dsimp [poly1Trunc, poly1Const]
      split <;> rfl
  | succ N ih =>
      dsimp [poly1Trunc, poly1Add, poly1Smul, poly1Mono]
      rw [ih]
      by_cases hlt : n < N
      · have hlt' : n < N + 1 := Nat.lt_succ_of_lt hlt
        have hne : n ≠ N := Nat.ne_of_lt hlt
        simp [hlt, hlt', hne, K_mul_zero, K.add_zero]
      · by_cases heq : n = N
        · subst heq
          have hlt' : n < n + 1 := Nat.lt_succ_self n
          simp [hlt, hlt', K.mul_one, K.zero_add]
        · have hge : ¬ (n < N + 1) := by omega
          simp [hlt, heq, hge, K_mul_zero, K.add_zero]

private theorem poly1_eq_trunc (K : CharZeroFieldData) (p : Poly1 K) (N : Nat)
    (hN : ∀ n, N ≤ n → p.1 n = K.zero) :
    p = poly1Trunc K p N := by
  apply Subtype.ext
  funext n
  rw [poly1Trunc_coeff]
  by_cases hlt : n < N
  · simp [hlt]
  · simp [hlt]
    exact hN n (by omega)

private theorem poly1_cyclic_zero (K : CharZeroFieldData)
    (α : Poly1 K → Poly1 K → K.Carrier) (hα : IsCyclic1Cocycle (poly1AlgOps K) α)
    (f g : Poly1 K) : α f g = K.zero := by
  have hR := poly1Alg_isCommAlg K
  have hskew := cyclic_skew hα
  have hcyc := hα.2.2.2.2.2
  have h1_eq : poly1Mono K 0 = (poly1AlgOps K).one := rfl
  have h_one : ∀ p : Poly1 K, α (poly1Mono K 0) p = K.zero := by
    intro p
    have h := hcyc (poly1AlgOps K).one (poly1AlgOps K).one p
    rw [hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.1,
        hskew (poly1AlgOps K).one p, K_add_neg_cancel, K.zero_add] at h
    have hneg := congrArg K.neg h
    rw [K_neg_neg, K_neg_zero] at hneg
    rw [h1_eq]
    exact hneg
  have h_step : ∀ m n : Nat,
      α (poly1Mono K (m + 1)) (poly1Mono K n) =
        K.add (α (poly1Mono K m) (poly1Mono K (n + 1)))
              (α (poly1Mono K 1) (poly1Mono K (m + n))) := by
    intro m n
    have h := hcyc (poly1Mono K 1) (poly1Mono K m) (poly1Mono K n)
    change K.add (K.add (α (poly1Mul K (poly1Mono K 1) (poly1Mono K m)) (poly1Mono K n))
                        (α (poly1Mul K (poly1Mono K m) (poly1Mono K n)) (poly1Mono K 1)))
                 (α (poly1Mul K (poly1Mono K n) (poly1Mono K 1)) (poly1Mono K m)) = K.zero at h
    rw [poly1Mono_mul, poly1Mono_mul, poly1Mono_mul] at h
    have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
    rw [h1m] at h
    rw [hskew (poly1Mono K 1) (poly1Mono K (m + n)),
        hskew (poly1Mono K m) (poly1Mono K (n + 1))] at h
    have hneg_sum := congrArg (K.add (K.add (α (poly1Mono K m) (poly1Mono K (n + 1)))
                                            (α (poly1Mono K 1) (poly1Mono K (m + n))))) h
    rw [K.add_zero] at hneg_sum
    have hcancel : ∀ x y z : K.Carrier,
        K.add (K.add y z) (K.add (K.add x (K.neg z)) (K.neg y)) = x := by
      intro x y z
      calc K.add (K.add y z) (K.add (K.add x (K.neg z)) (K.neg y))
          = K.add (K.add (K.add y (K.neg y)) (K.add z (K.neg z))) x := by
              rw [K.add_comm (K.add x (K.neg z)) (K.neg y),
                  K_add_four_swap K y z (K.neg y) (K.add x (K.neg z)),
                  K.add_comm x (K.neg z), ← K.add_assoc z (K.neg z) x, ← K.add_assoc]
        _ = x := by rw [K_add_neg_cancel, K_add_neg_cancel, K.add_zero, K.zero_add]
    rw [hcancel] at hneg_sum
    exact hneg_sum
  have h_mul : ∀ m n : Nat,
      α (poly1Mono K m) (poly1Mono K n) =
        K.mul (ofNatAux K.zero K.one K.add m) (α (poly1Mono K 1) (poly1Mono K (m + n - 1))) := by
    intro m
    induction m with
    | zero =>
        intro n
        rw [h_one, K_ofNat_zero, K_zero_mul]
    | succ m ih =>
        intro n
        rw [h_step m n, ih (n + 1)]
        have hsub1 : m + (n + 1) - 1 = m + n := by omega
        have hsub2 : m + 1 + n - 1 = m + n := by omega
        rw [hsub1, hsub2, K_ofNat_succ, K.right_distrib, K.one_mul]
  have h_one_k : ∀ k : Nat, α (poly1Mono K 1) (poly1Mono K k) = K.zero := by
    intro k
    cases k with
    | zero =>
        rw [hskew (poly1Mono K 0) (poly1Mono K 1), h_one, K_neg_zero]
    | succ k =>
        have hm := h_mul (k + 1) 1
        have hsub : k + 1 + 1 - 1 = k + 1 := by omega
        rw [hsub, hskew (poly1Mono K 1) (poly1Mono K (k + 1))] at hm
        have hsum : K.mul (ofNatAux K.zero K.one K.add (k + 2))
                          (α (poly1Mono K 1) (poly1Mono K (k + 1))) = K.zero := by
          rw [K_ofNat_succ, K.right_distrib, K.one_mul, ← hm, K.neg_add_cancel]
        exact K_mul_eq_zero_right K (K.nat_ne_zero (k + 1)) hsum
  have h_mono : ∀ m n : Nat, α (poly1Mono K m) (poly1Mono K n) = K.zero := by
    intro m n
    rw [h_mul m n, h_one_k, K_mul_zero]
  have h_trunc_left : ∀ (p q : Poly1 K) (N : Nat),
      (∀ m, α (poly1Mono K m) q = K.zero) → α (poly1Trunc K p N) q = K.zero := by
    intro p q N hq
    induction N with
    | zero =>
        have hz : poly1Trunc K p 0 = (poly1AlgOps K).zero := rfl
        rw [hz]
        have h1 : K.add (α (poly1AlgOps K).zero q) (α (poly1AlgOps K).zero q) =
                  K.add (α (poly1AlgOps K).zero q) K.zero := by
          rw [← hα.1, hR.2.1, K.add_zero]
        exact K_add_left_cancel K h1
    | succ N ih =>
        change α ((poly1AlgOps K).add (poly1Trunc K p N) ((poly1AlgOps K).smul (p.1 N) (poly1Mono K N))) q = K.zero
        rw [hα.1, ih, hα.2.1, hq N, K_mul_zero, K.add_zero]
  have h_mono_right : ∀ (m : Nat) (q : Poly1 K), α (poly1Mono K m) q = K.zero := by
    intro m q
    rcases q.2 with ⟨N, hN⟩
    rw [poly1_eq_trunc K q N hN]
    clear hN
    induction N with
    | zero =>
        have hz : poly1Trunc K q 0 = (poly1AlgOps K).zero := rfl
        rw [hz]
        have h1 : K.add (α (poly1Mono K m) (poly1AlgOps K).zero) (α (poly1Mono K m) (poly1AlgOps K).zero) =
                  K.add (α (poly1Mono K m) (poly1AlgOps K).zero) K.zero := by
          rw [← hα.2.2.1, hR.2.1, K.add_zero]
        exact K_add_left_cancel K h1
    | succ N ih =>
        change α (poly1Mono K m) ((poly1AlgOps K).add (poly1Trunc K q N) ((poly1AlgOps K).smul (q.1 N) (poly1Mono K N))) = K.zero
        rw [hα.2.2.1, ih, hα.2.2.2.1, h_mono m N, K_mul_zero, K.add_zero]
  rcases f.2 with ⟨N, hN⟩
  rw [poly1_eq_trunc K f N hN]
  exact h_trunc_left f g N (fun m => h_mono_right m g)

private theorem sl2Plus_H1_dim_ge_3 (K : CharZeroFieldData) :
    ∃ (β₁ β₂ β₃ : (sl2PlusOps K).Carrier → K.Carrier),
      IsCE1Cocycle (sl2PlusOps K) β₁ ∧
      IsCE1Cocycle (sl2PlusOps K) β₂ ∧
      IsCE1Cocycle (sl2PlusOps K) β₃ ∧
      ∀ c₁ c₂ c₃ : K.Carrier,
        (∀ x, K.add (K.add (K.mul c₁ (β₁ x)) (K.mul c₂ (β₂ x)))
                    (K.mul c₃ (β₃ x)) = K.zero) →
        c₁ = K.zero ∧ c₂ = K.zero ∧ c₃ = K.zero := by
  let β₁ : (sl2PlusOps K).Carrier → K.Carrier := fun x => x.1.1.1 1
  let β₂ : (sl2PlusOps K).Carrier → K.Carrier := fun x => x.2.1.1.1 1
  let β₃ : (sl2PlusOps K).Carrier → K.Carrier := fun x => x.2.2.1.1 1
  have hmul1 : ∀ p q : Poly1Plus K, (poly1PlusMul K p q).1.1 1 = K.zero := by
    intro p q
    dsimp [poly1PlusMul, poly1Mul, finSum]
    rw [p.2, q.2, K_zero_mul, K_mul_zero, K.zero_add, K.add_zero]
  have hbr1 : ∀ p1 q1 p2 q2 : Poly1Plus K,
      (poly1PlusAdd K (poly1PlusMul K p1 q1) (poly1PlusNeg K (poly1PlusMul K p2 q2))).1.1 1 = K.zero := by
    intro p1 q1 p2 q2
    dsimp [poly1PlusAdd, poly1PlusNeg, poly1Add, poly1Neg]
    rw [hmul1 p1 q1, hmul1 p2 q2, K_neg_zero, K.add_zero]
  refine ⟨β₁, β₂, β₃, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun x y => ?_⟩
    change K.add ((poly1PlusAdd K (poly1PlusMul K x.2.1 y.1) (poly1PlusNeg K (poly1PlusMul K x.1 y.2.1))).1.1 1)
                 ((poly1PlusAdd K (poly1PlusMul K x.2.1 y.1) (poly1PlusNeg K (poly1PlusMul K x.1 y.2.1))).1.1 1) = K.zero
    rw [hbr1, K.add_zero]
  · refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun x y => ?_⟩
    dsimp [β₂, sl2PlusOps]
    exact hbr1 _ _ _ _
  · refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun x y => ?_⟩
    change K.add ((poly1PlusAdd K (poly1PlusMul K x.2.2 y.2.1) (poly1PlusNeg K (poly1PlusMul K x.2.1 y.2.2))).1.1 1)
                 ((poly1PlusAdd K (poly1PlusMul K x.2.2 y.2.1) (poly1PlusNeg K (poly1PlusMul K x.2.1 y.2.2))).1.1 1) = K.zero
    rw [hbr1, K.add_zero]
  · intro c₁ c₂ c₃ hlin
    let z : Poly1Plus K := ⟨poly1Const K K.zero, rfl⟩
    let T : Poly1Plus K := ⟨poly1Mono K 1, rfl⟩
    have h1 := hlin (T, z, z)
    have h2 := hlin (z, T, z)
    have h3 := hlin (z, z, T)
    dsimp [β₁, β₂, β₃, T, z, poly1Mono, poly1Const] at h1 h2 h3
    rw [K.mul_one, K_mul_zero, K_mul_zero, K.add_zero, K.add_zero] at h1
    rw [K_mul_zero, K.mul_one, K_mul_zero, K.zero_add, K.add_zero] at h2
    rw [K_mul_zero, K_mul_zero, K.mul_one, K.zero_add, K.zero_add] at h3
    exact ⟨h1, h2, h3⟩

/-!
## 9. Two-Variable Current Algebra `sl₂(K[T₁, T₂])`: Jacobian Cyclic `1`-Cocycles & `dim H² = ∞`
-/

private theorem poly2D1_add (K : CharZeroFieldData) (p q : Poly2 K) :
    poly2D1 K (poly2Add K p q) = poly2Add K (poly2D1 K p) (poly2D1 K q) := by
  apply Subtype.ext; funext i j; dsimp [poly2D1, poly2Add]; exact K.left_distrib _ _ _

private theorem poly2D1_smul (K : CharZeroFieldData) (c : K.Carrier) (p : Poly2 K) :
    poly2D1 K (poly2Smul K c p) = poly2Smul K c (poly2D1 K p) := by
  apply Subtype.ext; funext i j; dsimp [poly2D1, poly2Smul]
  rw [← K.mul_assoc, K.mul_comm (ofNatAux K.zero K.one K.add (i + 1)) c, K.mul_assoc]

private theorem poly2D2_add (K : CharZeroFieldData) (p q : Poly2 K) :
    poly2D2 K (poly2Add K p q) = poly2Add K (poly2D2 K p) (poly2D2 K q) := by
  apply Subtype.ext; funext i j; dsimp [poly2D2, poly2Add]; exact K.left_distrib _ _ _

private theorem poly2D2_smul (K : CharZeroFieldData) (c : K.Carrier) (p : Poly2 K) :
    poly2D2 K (poly2Smul K c p) = poly2Smul K c (poly2D2 K p) := by
  apply Subtype.ext; funext i j; dsimp [poly2D2, poly2Smul]
  rw [← K.mul_assoc, K.mul_comm (ofNatAux K.zero K.one K.add (j + 1)) c, K.mul_assoc]

private theorem poly2D1_leibniz (K : CharZeroFieldData) (p q : Poly2 K) :
    poly2D1 K (poly2Mul K p q) =
      poly2Add K (poly2Mul K (poly2D1 K p) q) (poly2Mul K p (poly2D1 K q)) := by
  apply Subtype.ext
  funext i j
  dsimp [poly2D1, poly2Mul, poly2Add]
  rw [← finSum_mul_left]
  have hsplit :
      finSum K (fun a => K.mul (ofNatAux K.zero K.one K.add (i + 1))
        (finSum K (fun b => K.mul (p.1 a b) (q.1 (i + 1 - a) (j - b))) (j + 1))) (i + 2) =
      K.add
        (finSum K (fun a => K.mul (ofNatAux K.zero K.one K.add a)
          (finSum K (fun b => K.mul (p.1 a b) (q.1 (i + 1 - a) (j - b))) (j + 1))) (i + 2))
        (finSum K (fun a => K.mul (ofNatAux K.zero K.one K.add (i + 1 - a))
          (finSum K (fun b => K.mul (p.1 a b) (q.1 (i + 1 - a) (j - b))) (j + 1))) (i + 2)) := by
    rw [← finSum_add]
    apply finSum_congr K; intro a ha
    have hadd_nat : a + (i + 1 - a) = i + 1 := by omega
    rw [← K.right_distrib, ← K_ofNat_add, hadd_nat]
  rw [hsplit]
  congr 1
  · rw [finSum_succ_shift, K_ofNat_zero, K_zero_mul, K.zero_add]
    apply finSum_congr K; intro a _
    rw [← finSum_mul_left]
    apply finSum_congr K; intro b _
    rw [Nat.succ_sub_succ, K.mul_assoc]
  · change K.add
        (finSum K (fun a => K.mul (ofNatAux K.zero K.one K.add (i + 1 - a))
          (finSum K (fun b => K.mul (p.1 a b) (q.1 (i + 1 - a) (j - b))) (j + 1))) (i + 1))
        (K.mul (ofNatAux K.zero K.one K.add (i + 1 - (i + 1)))
          (finSum K (fun b => K.mul (p.1 (i + 1) b) (q.1 (i + 1 - (i + 1)) (j - b))) (j + 1))) = _
    have hzero : i + 1 - (i + 1) = 0 := Nat.sub_self (i + 1)
    rw [hzero, K_ofNat_zero, K_zero_mul, K.add_zero]
    apply finSum_congr K; intro a ha
    rw [← finSum_mul_left]
    apply finSum_congr K; intro b _
    have hsub : i + 1 - a = i - a + 1 := by omega
    rw [hsub, ← K.mul_assoc, K.mul_comm (ofNatAux K.zero K.one K.add (i - a + 1)) (p.1 a b), K.mul_assoc]

private theorem poly2D2_leibniz (K : CharZeroFieldData) (p q : Poly2 K) :
    poly2D2 K (poly2Mul K p q) =
      poly2Add K (poly2Mul K (poly2D2 K p) q) (poly2Mul K p (poly2D2 K q)) := by
  apply Subtype.ext
  funext i j
  dsimp [poly2D2, poly2Mul, poly2Add]
  rw [← finSum_mul_left, ← finSum_add]
  apply finSum_congr K; intro a _
  rw [← finSum_mul_left]
  have hsplit :
      finSum K (fun b => K.mul (ofNatAux K.zero K.one K.add (j + 1))
        (K.mul (p.1 a b) (q.1 (i - a) (j + 1 - b)))) (j + 2) =
      K.add
        (finSum K (fun b => K.mul (ofNatAux K.zero K.one K.add b)
          (K.mul (p.1 a b) (q.1 (i - a) (j + 1 - b)))) (j + 2))
        (finSum K (fun b => K.mul (ofNatAux K.zero K.one K.add (j + 1 - b))
          (K.mul (p.1 a b) (q.1 (i - a) (j + 1 - b)))) (j + 2)) := by
    rw [← finSum_add]
    apply finSum_congr K; intro b hb
    have hadd_nat : b + (j + 1 - b) = j + 1 := by omega
    rw [← K.right_distrib, ← K_ofNat_add, hadd_nat]
  rw [hsplit]
  congr 1
  · rw [finSum_succ_shift, K_ofNat_zero, K_zero_mul, K.zero_add]
    apply finSum_congr K; intro b _
    rw [Nat.succ_sub_succ, K.mul_assoc]
  · change K.add
        (finSum K (fun b => K.mul (ofNatAux K.zero K.one K.add (j + 1 - b))
          (K.mul (p.1 a b) (q.1 (i - a) (j + 1 - b)))) (j + 1))
        (K.mul (ofNatAux K.zero K.one K.add (j + 1 - (j + 1)))
          (K.mul (p.1 a (j + 1)) (q.1 (i - a) (j + 1 - (j + 1))))) = _
    have hzero : j + 1 - (j + 1) = 0 := Nat.sub_self (j + 1)
    rw [hzero, K_ofNat_zero, K_zero_mul, K.add_zero]
    apply finSum_congr K; intro b hb
    have hsub : j + 1 - b = j - b + 1 := by omega
    rw [hsub, ← K.mul_assoc, K.mul_comm (ofNatAux K.zero K.one K.add (j - b + 1)) (p.1 a b), K.mul_assoc]

private theorem jacobianForm_isCyclic1Cocycle (K : CharZeroFieldData) (m n : Nat) :
    IsCyclic1Cocycle (poly2AlgOps K) (jacobianForm K m n) := by
  let R := poly2AlgOps K
  have hR : IsCommAlg R := poly2Alg_isCommAlg K
  have hmul_comm := hR.2.2.2.2.2.2.2.2.1
  have hmul_assoc := hR.2.2.2.2.2.1
  have hld := hR.2.2.2.2.2.2.2.2.2.1
  let J : R.Carrier → R.Carrier → R.Carrier := fun u v =>
    R.add (R.mul (poly2D1 K u) (poly2D2 K v)) (R.neg (R.mul (poly2D2 K u) (poly2D1 K v)))
  have hJ_val : ∀ u v, jacobianForm K m n u v = (J u v).1 m n := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f1 f2 g
    rw [hJ_val, hJ_val, hJ_val]
    have heq : J (R.add f1 f2) g = R.add (J f1 g) (J f2 g) := by
      dsimp [J]
      have hd1 : poly2D1 K (R.add f1 f2) = R.add (poly2D1 K f1) (poly2D1 K f2) := poly2D1_add K f1 f2
      have hd2 : poly2D2 K (R.add f1 f2) = R.add (poly2D2 K f1) (poly2D2 K f2) := poly2D2_add K f1 f2
      rw [hd1, hd2, R_right_distrib hR, R_right_distrib hR, R_neg_add hR, R_add_four_swap hR]
    rw [heq]; rfl
  · intro c f g
    rw [hJ_val, hJ_val]
    have heq : J (R.smul c f) g = R.smul c (J f g) := by
      dsimp [J]
      have hd1 : poly2D1 K (R.smul c f) = R.smul c (poly2D1 K f) := poly2D1_smul K c f
      have hd2 : poly2D2 K (R.smul c f) = R.smul c (poly2D2 K f) := poly2D2_smul K c f
      rw [hd1, hd2, hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hR.2.2.2.2.2.2.2.2.2.2.1, R_smul_neg hR]
    rw [heq]; rfl
  · intro f g1 g2
    rw [hJ_val, hJ_val, hJ_val]
    have heq : J f (R.add g1 g2) = R.add (J f g1) (J f g2) := by
      dsimp [J]
      have hd1 : poly2D1 K (R.add g1 g2) = R.add (poly2D1 K g1) (poly2D1 K g2) := poly2D1_add K g1 g2
      have hd2 : poly2D2 K (R.add g1 g2) = R.add (poly2D2 K g1) (poly2D2 K g2) := poly2D2_add K g1 g2
      rw [hd1, hd2, hld, hld, R_neg_add hR, R_add_four_swap hR]
    rw [heq]; rfl
  · intro c f g
    rw [hJ_val, hJ_val]
    have heq : J f (R.smul c g) = R.smul c (J f g) := by
      dsimp [J]
      have hd1 : poly2D1 K (R.smul c g) = R.smul c (poly2D1 K g) := poly2D1_smul K c g
      have hd2 : poly2D2 K (R.smul c g) = R.smul c (poly2D2 K g) := poly2D2_smul K c g
      rw [hd1, hd2, R_mul_smul_right hR, R_mul_smul_right hR,
          hR.2.2.2.2.2.2.2.2.2.2.1, R_smul_neg hR]
    rw [heq]; rfl
  · intro f
    rw [hJ_val]
    have heq : J f f = R.zero := by
      dsimp [J]
      rw [hmul_comm (poly2D2 K f) (poly2D1 K f)]
      exact R_add_neg_cancel hR _
    rw [heq]
    dsimp [R, poly2Const]
    split <;> rfl
  · intro f g h
    have hJ_skew : ∀ u v, J v u = R.neg (J u v) := by
      intro u v
      dsimp [J]
      rw [R_neg_add hR, R_neg_neg hR, hmul_comm (poly2D1 K v) (poly2D2 K u),
          hmul_comm (poly2D2 K v) (poly2D1 K u), hR.2.2.2.1]
    have hJ_leib : ∀ u v w,
        J (R.mul u v) w = R.add (R.mul u (J v w)) (R.mul v (J u w)) := by
      intro u v w
      dsimp [J]
      have hl1 : poly2D1 K (R.mul u v) = R.add (R.mul (poly2D1 K u) v) (R.mul u (poly2D1 K v)) :=
        poly2D1_leibniz K u v
      have hl2 : poly2D2 K (R.mul u v) = R.add (R.mul (poly2D2 K u) v) (R.mul u (poly2D2 K v)) :=
        poly2D2_leibniz K u v
      rw [hl1, hl2, R_right_distrib hR, R_right_distrib hR, R_neg_add hR]
      rw [hld, hld, R_mul_neg hR, R_mul_neg hR]
      rw [hmul_assoc u (poly2D1 K v) (poly2D2 K w), hmul_assoc u (poly2D2 K v) (poly2D1 K w)]
      rw [hmul_comm (poly2D1 K u) v, hmul_assoc v (poly2D1 K u) (poly2D2 K w)]
      rw [hmul_comm (poly2D2 K u) v, hmul_assoc v (poly2D2 K u) (poly2D1 K w)]
      rw [R_add_four_swap hR, hR.2.2.2.1]
    have hJ_cyc :
        R.add (R.add (J (R.mul f g) h) (J (R.mul g h) f)) (J (R.mul h f) g) = R.zero := by
      rw [hJ_leib f g h, hJ_leib g h f, hJ_leib h f g]
      rw [hJ_skew h f, hJ_skew f g, hJ_skew g h,
          R_mul_neg hR, R_mul_neg hR, R_mul_neg hR]
      have hpair : ∀ x y z : R.Carrier,
          R.add (R.add (R.add x (R.neg y)) (R.add y (R.neg z))) (R.add z (R.neg x)) = R.zero := by
        intro x y z
        have h1 : R.add (R.add x (R.neg y)) (R.add y (R.neg z)) = R.add x (R.neg z) := by
          rw [hR.1, ← hR.1 (R.neg y) y (R.neg z), hR.2.2.2.2.1, hR.2.1]
        rw [h1, hR.1, ← hR.1 (R.neg z) z (R.neg x), hR.2.2.2.2.1, hR.2.1, R_add_neg_cancel hR]
      exact hpair (R.mul f (J g h)) (R.mul g (J h f)) (R.mul h (J f g))
    have hcoeff := congrArg (fun p : Poly2 K => p.1 m n) hJ_cyc
    change K.add (K.add (jacobianForm K m n (R.mul f g) h) (jacobianForm K m n (R.mul g h) f))
                 (jacobianForm K m n (R.mul h f) g) = (R.zero).1 m n at hcoeff
    rw [hcoeff]
    dsimp [R, poly2Const]
    split <;> rfl

private def poly2Mono (K : CharZeroFieldData) (a b : Nat) : Poly2 K :=
  ⟨fun i j => if i = a ∧ j = b then K.one else K.zero,
   ⟨a + b + 1, fun i j hij => by
     have hne : ¬ (i = a ∧ j = b) := by omega
     simp [hne]⟩⟩

private theorem jacobianForm_eval_monos (K : CharZeroFieldData) (m n m0 n0 : Nat) :
    jacobianForm K m n (poly2Mono K (m0 + 1) 0) (poly2Mono K 0 (n0 + 1)) =
      if m = m0 ∧ n = n0 then
        K.mul (ofNatAux K.zero K.one K.add (m0 + 1)) (ofNatAux K.zero K.one K.add (n0 + 1))
      else K.zero := by
  dsimp [jacobianForm, poly2Add, poly2Neg, poly2Mul, poly2D1, poly2D2, poly2Mono]
  have h2 :
      finSum K (fun a => finSum K (fun b =>
        K.mul (K.mul (ofNatAux K.zero K.one K.add (b + 1))
                     (if a = m0 + 1 ∧ b + 1 = 0 then K.one else K.zero))
              (K.mul (ofNatAux K.zero K.one K.add (m - a + 1)) K.zero)) (n + 1)) (m + 1) = K.zero := by
    apply finSum_zero K; intro a _
    apply finSum_zero K; intro b _
    simp [K_mul_zero]
  rw [h2, K_neg_zero, K.add_zero]
  by_cases hmn : m = m0 ∧ n = n0
  · rcases hmn with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [finSum_single K _ (Nat.lt_succ_self m) (fun a ha hane => by
      apply finSum_zero K; intro b _
      have hne : ¬ (a + 1 = m + 1 ∧ b = 0) := by omega
      rw [if_neg hne, K_mul_zero, K_zero_mul])]
    rw [finSum_single K _ (Nat.zero_lt_succ n) (fun b _ hb => by
      have hne : ¬ (m + 1 = m + 1 ∧ b = 0) := by omega
      rw [if_neg hne, K_mul_zero, K_zero_mul])]
    simp [K.mul_one]
  · simp only [hmn, ↓reduceIte]
    apply finSum_zero K; intro a ha
    apply finSum_zero K; intro b hb
    by_cases h1 : a + 1 = m0 + 1 ∧ b = 0
    · rcases h1 with ⟨ha1, rfl⟩
      have haeq : a = m0 := by omega
      subst haeq
      have hne : ¬ (m - a = 0 ∧ n - 0 + 1 = n0 + 1) := by omega
      rw [if_neg hne, K_mul_zero, K_mul_zero]
    · rw [if_neg h1, K_mul_zero, K_zero_mul]

private theorem jacobianKasselCombo_eval (K : CharZeroFieldData)
    (terms : List (K.Carrier × Nat × Nat)) (m0 n0 : Nat)
    (hdist : PairwiseDistinctPairs terms)
    (t0 : K.Carrier × Nat × Nat) (ht0 : t0 ∈ terms) (hpair : t0.2 = (m0, n0)) :
    jacobianKasselCombo K terms
      (poly2Const K K.zero, poly2Mono K (m0 + 1) 0, poly2Const K K.zero)
      (poly2Const K K.zero, poly2Mono K 0 (n0 + 1), poly2Const K K.zero) =
    K.mul t0.1
      (K.add
        (K.mul (ofNatAux K.zero K.one K.add (m0 + 1)) (ofNatAux K.zero K.one K.add (n0 + 1)))
        (K.mul (ofNatAux K.zero K.one K.add (m0 + 1)) (ofNatAux K.zero K.one K.add (n0 + 1)))) := by
  have hkassel_term : ∀ m n : Nat,
      kassel2Form (poly2AlgOps K) (jacobianForm K m n)
        (poly2Const K K.zero, poly2Mono K (m0 + 1) 0, poly2Const K K.zero)
        (poly2Const K K.zero, poly2Mono K 0 (n0 + 1), poly2Const K K.zero) =
      if m = m0 ∧ n = n0 then
        K.add (K.mul (ofNatAux K.zero K.one K.add (m0 + 1)) (ofNatAux K.zero K.one K.add (n0 + 1)))
              (K.mul (ofNatAux K.zero K.one K.add (m0 + 1)) (ofNatAux K.zero K.one K.add (n0 + 1)))
      else K.zero := by
    intro m n
    dsimp [kassel2Form]
    have hz : jacobianForm K m n (poly2Const K K.zero) (poly2Const K K.zero) = K.zero :=
      (jacobianForm_isCyclic1Cocycle K m n).2.2.2.2.1 _
    rw [hz, K.add_zero, K.add_zero, jacobianForm_eval_monos]
    split
    · rfl
    · exact K.add_zero K.zero
  have hzero_rest : ∀ (ls : List (K.Carrier × Nat × Nat)),
      (∀ u, u ∈ ls → u.2 ≠ (m0, n0)) →
      jacobianKasselCombo K ls
        (poly2Const K K.zero, poly2Mono K (m0 + 1) 0, poly2Const K K.zero)
        (poly2Const K K.zero, poly2Mono K 0 (n0 + 1), poly2Const K K.zero) = K.zero := by
    intro ls hls
    induction ls with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨c, m, n⟩
        dsimp [jacobianKasselCombo]
        rw [hkassel_term m n]
        have hne_pair : (m, n) ≠ (m0, n0) := hls (c, m, n) (List.Mem.head tl)
        have hne : ¬ (m = m0 ∧ n = n0) := by
          intro ⟨hm, hn⟩; subst hm; subst hn; exact hne_pair rfl
        simp only [hne, ↓reduceIte]
        rw [K_mul_zero, K.zero_add]
        exact ih (fun u hu => hls u (List.Mem.tail _ hu))
  induction terms with
  | nil => cases ht0
  | cons hd tl ih =>
      rcases hd with ⟨c, m, n⟩
      rcases hdist with ⟨hhead_dist, htl_dist⟩
      cases ht0 with
      | head =>
          dsimp at hpair
          have hm : m = m0 := congrArg Prod.fst hpair
          have hn : n = n0 := congrArg Prod.snd hpair
          subst hm; subst hn
          dsimp [jacobianKasselCombo]
          rw [hkassel_term m n]
          simp only [and_self, ↓reduceIte]
          rw [hzero_rest tl hhead_dist, K.add_zero]
      | tail _ hmem =>
          dsimp [jacobianKasselCombo]
          rw [hkassel_term m n]
          have hne_pair : (m, n) ≠ (m0, n0) := by
            have h1 := hhead_dist t0 hmem
            rw [hpair] at h1
            exact Ne.symm h1
          have hne : ¬ (m = m0 ∧ n = n0) := by
            intro ⟨hm, hn⟩; subst hm; subst hn; exact hne_pair rfl
          simp only [hne, ↓reduceIte]
          rw [K_mul_zero, K.zero_add]
          exact ih htl_dist hmem

private theorem jacobianKasselCombo_linindep (K : CharZeroFieldData)
    (terms : List (K.Carrier × Nat × Nat))
    (hdist : PairwiseDistinctPairs terms)
    (hcob : IsCE2Coboundary (sl2Ops (poly2AlgOps K)) (jacobianKasselCombo K terms)) :
    ∀ t, t ∈ terms → t.1 = K.zero := by
  have hR := poly2Alg_isCommAlg K
  rcases hcob with ⟨β, ⟨haddβ, _⟩, hβ⟩
  have hβ0 : β (sl2Ops (poly2AlgOps K)).zero = K.zero := by
    have e : K.add (β (sl2Ops (poly2AlgOps K)).zero) (β (sl2Ops (poly2AlgOps K)).zero) =
             K.add (β (sl2Ops (poly2AlgOps K)).zero) K.zero := by
      have hz : (sl2Ops (poly2AlgOps K)).add (sl2Ops (poly2AlgOps K)).zero (sl2Ops (poly2AlgOps K)).zero =
                (sl2Ops (poly2AlgOps K)).zero := (sl2_isLieAlg hR).2.1 _
      rw [← haddβ, hz, K.add_zero]
    exact K_add_left_cancel K e
  intro t ht
  rcases t with ⟨c0, m0, n0⟩
  let X : (sl2Ops (poly2AlgOps K)).Carrier :=
    (poly2Const K K.zero, poly2Mono K (m0 + 1) 0, poly2Const K K.zero)
  let Y : (sl2Ops (poly2AlgOps K)).Carrier :=
    (poly2Const K K.zero, poly2Mono K 0 (n0 + 1), poly2Const K K.zero)
  have hbr0 : (sl2Ops (poly2AlgOps K)).bracket X Y = (sl2Ops (poly2AlgOps K)).zero := by
    let R := poly2AlgOps K
    have hR' : IsCommAlg R := hR
    change (sl2Ops R).bracket (R.zero, poly2Mono K (m0 + 1) 0, R.zero)
                              (R.zero, poly2Mono K 0 (n0 + 1), R.zero) = (sl2Ops R).zero
    apply Prod.ext
    · dsimp [sl2Ops]; rw [R_mul_zero hR', R_zero_mul hR', R_neg_zero hR', hR'.2.1, hR'.2.1]
    · apply Prod.ext
      · dsimp [sl2Ops]; rw [R_zero_mul hR', R_neg_zero hR', hR'.2.1]
      · dsimp [sl2Ops]; rw [R_zero_mul hR', R_mul_zero hR', R_neg_zero hR', hR'.2.1, hR'.2.1]
  have heval := hβ X Y
  rw [hbr0, hβ0] at heval
  rw [jacobianKasselCombo_eval K terms m0 n0 hdist (c0, m0, n0) ht rfl] at heval
  dsimp only at heval
  rw [K.left_distrib] at heval
  have h1 := K_eq_zero_of_add_self K heval
  rw [← K.mul_assoc, K.mul_comm c0, K.mul_assoc] at h1
  have h2 := K_mul_eq_zero_right K (K.nat_ne_zero m0) h1
  rw [K.mul_comm] at h2
  exact K_mul_eq_zero_right K (K.nat_ne_zero n0) h2

end OMA.P_mo_177645

theorem OMA.solution : type_of% @OMA.S_mo_177645.main := by
  intro K
  refine ⟨OMA.P_mo_177645.poly1Alg_isCommAlg K,
          OMA.P_mo_177645.poly2Alg_isCommAlg K,
          fun R hR => ⟨OMA.P_mo_177645.sl2_isLieAlg hR, OMA.P_mo_177645.b2_isLieAlg hR⟩,
          OMA.P_mo_177645.sl2Plus_isLieAlg K,
          OMA.P_mo_177645.sl2Poly_not_pushout K,
          OMA.P_mo_177645.amalgam_map_not_iso K,
          fun β hβ => OMA.P_mo_177645.sl2_H1_zero (OMA.P_mo_177645.baseAlg_isCommAlg K) β hβ,
          OMA.P_mo_177645.sl2_H2_zero K,
          OMA.P_mo_177645.cartan3_isCocycle_and_not_coboundary K,
          fun R α hR hα => OMA.P_mo_177645.kassel2_cocycle_and_criterion hR α hα,
          fun β hβ => OMA.P_mo_177645.sl2_H1_zero (OMA.P_mo_177645.poly1Alg_isCommAlg K) β hβ,
          OMA.P_mo_177645.poly1_cyclic_zero K,
          OMA.P_mo_177645.sl2Plus_H1_dim_ge_3 K,
          OMA.P_mo_177645.jacobianForm_isCyclic1Cocycle K,
          OMA.P_mo_177645.jacobianKasselCombo_linindep K⟩
