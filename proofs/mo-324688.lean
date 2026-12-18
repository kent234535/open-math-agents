/-
  Proof of MathOverflow 324688:
  Is there some nice Nakayama-like method to test whether a holonomic D-module is 0?
  Pure Mathlib.Init, zero Classical.choice (axioms: [propext, Quot.sound]).
-/

import OMAStatements.S_mo_324688
import Mathlib.Init

open OMA.S_mo_324688

/-! ## Section 1: Elementary Field Arithmetic over FieldChar0 -/

private theorem f_add_zero (K : FieldChar0) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem f_neg_add (K : FieldChar0) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem f_neg_zero (K : FieldChar0) : K.neg K.zero = K.zero := by
  have h := K.add_neg K.zero
  rw [K.zero_add] at h
  exact h

private theorem f_mul_zero (K : FieldChar0) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h1 := K.left_distrib a K.zero K.zero
  rw [K.zero_add] at h1
  have h2 := congrArg (fun u => K.add u (K.neg (K.mul a K.zero))) h1
  rw [K.add_neg, K.add_assoc, K.add_neg, f_add_zero] at h2
  exact h2.symm

private theorem f_zero_mul (K : FieldChar0) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

private theorem f_mul_one (K : FieldChar0) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem f_right_distrib (K : FieldChar0) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem f_neg_add_distrib (K : FieldChar0) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h : K.add (K.add a b) (K.add (K.neg a) (K.neg b)) = K.zero := by
    rw [K.add_assoc, K.add_comm b, ← K.add_assoc, ← K.add_assoc a (K.neg a),
        K.add_neg, K.zero_add, K.add_comm (K.neg b), K.add_neg]
  have h2 := congrArg (fun u => K.add (K.neg (K.add a b)) u) h
  rw [← K.add_assoc, f_neg_add, K.zero_add, f_add_zero] at h2
  exact h2.symm

private theorem f_neg_neg (K : FieldChar0) (a : K.Carrier) : K.neg (K.neg a) = a := by
  have h := congrArg (fun u => K.add a u) (f_neg_add K (K.neg a))
  rw [← K.add_assoc, K.add_comm a (K.neg (K.neg a)), K.add_assoc, K.add_neg,
      f_add_zero, f_add_zero] at h
  exact h

private theorem f_mul_neg (K : FieldChar0) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul a (K.neg b)) = K.zero := by
    rw [← K.left_distrib, K.add_neg, f_mul_zero]
  have h2 := congrArg (fun u => K.add (K.neg (K.mul a b)) u) h
  rw [← K.add_assoc, f_neg_add, K.zero_add, f_add_zero] at h2
  exact h2

private theorem f_neg_mul (K : FieldChar0) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg, K.mul_comm]

private theorem f_sub_eq_zero_iff (K : FieldChar0) (a b : K.Carrier) :
    K.add a (K.neg b) = K.zero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun u => K.add u b) h
    rw [K.add_assoc, f_neg_add, f_add_zero, K.zero_add] at h2
    exact h2
  · intro h; subst h; exact K.add_neg a

private theorem f_mul_eq_zero (K : FieldChar0) {a b : K.Carrier}
    (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  match K.decEq a K.zero with
  | isTrue ha => exact Or.inl ha
  | isFalse ha =>
    right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv a ha, K.one_mul, f_mul_zero] at h1
    exact h1

private theorem f_ofNat_eq_rec (K : FieldChar0) (n : Nat) :
    fieldOfNat K n = Nat.rec K.zero (fun _ acc => K.add acc K.one) n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    change K.add (fieldOfNat K n') K.one = K.add (Nat.rec K.zero (fun _ acc => K.add acc K.one) n') K.one
    rw [ih]

private theorem f_ofNat_ne_zero (K : FieldChar0) {n : Nat} (hn : n ≠ 0) :
    fieldOfNat K n ≠ K.zero := by
  rw [f_ofNat_eq_rec]
  exact K.nat_ne_zero n hn

private theorem f_ofNat_add (K : FieldChar0) (m n : Nat) :
    fieldOfNat K (m + n) = K.add (fieldOfNat K m) (fieldOfNat K n) := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (f_add_zero K _).symm
  | succ n' ih =>
    rw [← Nat.add_assoc]
    change K.add (fieldOfNat K (m + n')) K.one =
           K.add (fieldOfNat K m) (K.add (fieldOfNat K n') K.one)
    rw [ih, K.add_assoc]

private theorem f_ofNat_inj (K : FieldChar0) {m n : Nat}
    (h : fieldOfNat K m = fieldOfNat K n) : m = n := by
  by_cases hlt : m < n
  · obtain ⟨k, hk⟩ : ∃ k, m + (k + 1) = n := ⟨n - m - 1, by omega⟩
    rw [← hk, f_ofNat_add] at h
    have h2 := congrArg (fun u => K.add (K.neg (fieldOfNat K m)) u) h
    rw [f_neg_add, ← K.add_assoc, f_neg_add, K.zero_add] at h2
    exact absurd h2.symm (f_ofNat_ne_zero K (Nat.succ_ne_zero k))
  · by_cases hgt : n < m
    · obtain ⟨k, hk⟩ : ∃ k, n + (k + 1) = m := ⟨m - n - 1, by omega⟩
      rw [← hk, f_ofNat_add] at h
      have h2 := congrArg (fun u => K.add (K.neg (fieldOfNat K n)) u) h
      rw [← K.add_assoc, f_neg_add, K.zero_add] at h2
      exact absurd h2 (f_ofNat_ne_zero K (Nat.succ_ne_zero k))
    · omega

private theorem f_add_four (K : FieldChar0) (a b c d : K.Carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]

/-! ## Section 2: Univariate Polynomial Ring K[x], Derivatives, and Non-Roots -/

private theorem polyEq_refl (K : FieldChar0) (p : Poly K) : PolyEq K p p := fun _ => rfl

private theorem polyEq_symm (K : FieldChar0) {p q : Poly K} (h : PolyEq K p q) : PolyEq K q p :=
  fun n => (h n).symm

private theorem polyEq_trans (K : FieldChar0) {p q r : Poly K}
    (h1 : PolyEq K p q) (h2 : PolyEq K q r) : PolyEq K p r :=
  fun n => (h1 n).trans (h2 n)

private theorem polyCoeff_add (K : FieldChar0) (p q : Poly K) (n : Nat) :
    polyCoeff K (polyAdd K p q) n = K.add (polyCoeff K p n) (polyCoeff K q n) := by
  induction p generalizing q n with
  | nil => exact (K.zero_add _).symm
  | cons a ps ih =>
    cases q with
    | nil => exact (f_add_zero K _).symm
    | cons b qs =>
      cases n with
      | zero => rfl
      | succ n' => exact ih qs n'

private theorem polyCoeff_neg (K : FieldChar0) (p : Poly K) (n : Nat) :
    polyCoeff K (polyNeg K p) n = K.neg (polyCoeff K p n) := by
  induction p generalizing n with
  | nil => exact (f_neg_zero K).symm
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ n' => exact ih n'

private theorem polyCoeff_scale (K : FieldChar0) (c : K.Carrier) (p : Poly K) (n : Nat) :
    polyCoeff K (polyScale K c p) n = K.mul c (polyCoeff K p n) := by
  induction p generalizing n with
  | nil => exact (f_mul_zero K c).symm
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ n' => exact ih n'

private theorem polyAdd_congr (K : FieldChar0) {p1 p2 q1 q2 : Poly K}
    (hp : PolyEq K p1 p2) (hq : PolyEq K q1 q2) :
    PolyEq K (polyAdd K p1 q1) (polyAdd K p2 q2) := fun n => by
  rw [polyCoeff_add, polyCoeff_add, hp n, hq n]

private theorem polyNeg_congr (K : FieldChar0) {p1 p2 : Poly K} (hp : PolyEq K p1 p2) :
    PolyEq K (polyNeg K p1) (polyNeg K p2) := fun n => by
  rw [polyCoeff_neg, polyCoeff_neg, hp n]

private theorem polyScale_congr (K : FieldChar0) (c : K.Carrier) {p1 p2 : Poly K}
    (hp : PolyEq K p1 p2) : PolyEq K (polyScale K c p1) (polyScale K c p2) := fun n => by
  rw [polyCoeff_scale, polyCoeff_scale, hp n]

private theorem polyAdd_comm (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyAdd K p q) (polyAdd K q p) := fun n => by
  rw [polyCoeff_add, polyCoeff_add, K.add_comm]

private theorem polyAdd_assoc (K : FieldChar0) (p q r : Poly K) :
    PolyEq K (polyAdd K (polyAdd K p q) r) (polyAdd K p (polyAdd K q r)) := fun n => by
  rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add, K.add_assoc]

private theorem polyAdd_zero_left (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyAdd K [] p) p := fun _ => rfl

private theorem polyAdd_neg (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyAdd K p (polyNeg K p)) [] := fun n => by
  rw [polyCoeff_add, polyCoeff_neg, K.add_neg]; rfl

private theorem polyMul_zero_right (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyMul K p []) [] := by
  induction p with
  | nil => exact polyEq_refl K []
  | cons a ps ih =>
    intro n
    change polyCoeff K (polyAdd K (polyScale K a []) (K.zero :: polyMul K ps [])) n = K.zero
    rw [polyCoeff_add, polyCoeff_scale]; change K.add (K.mul a K.zero) _ = K.zero; rw [f_mul_zero, K.zero_add]
    cases n with
    | zero => rfl
    | succ n' => exact ih n'

private theorem polyMul_right_distrib (K : FieldChar0) (p1 p2 q : Poly K) :
    PolyEq K (polyMul K (polyAdd K p1 p2) q) (polyAdd K (polyMul K p1 q) (polyMul K p2 q)) := by
  induction p1 generalizing p2 with
  | nil =>
    intro n; rw [polyCoeff_add]; exact (K.zero_add _).symm
  | cons a ps ih =>
    cases p2 with
    | nil =>
      intro n; rw [polyCoeff_add]; exact (f_add_zero K _).symm
    | cons b qs =>
      intro n
      change polyCoeff K (polyAdd K (polyScale K (K.add a b) q)
               (K.zero :: polyMul K (polyAdd K ps qs) q)) n =
             polyCoeff K (polyAdd K
               (polyAdd K (polyScale K a q) (K.zero :: polyMul K ps q))
               (polyAdd K (polyScale K b q) (K.zero :: polyMul K qs q))) n
      rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add,
          polyCoeff_scale, polyCoeff_scale, polyCoeff_scale, f_right_distrib]
      rw [f_add_four]
      congr 1
      cases n with
      | zero => exact (f_add_zero K K.zero).symm
      | succ n' =>
        change polyCoeff K (polyMul K (polyAdd K ps qs) q) n' =
               K.add (polyCoeff K (polyMul K ps q) n') (polyCoeff K (polyMul K qs q) n')
        rw [ih qs n', polyCoeff_add]

private theorem polyMul_left_distrib (K : FieldChar0) (p q1 q2 : Poly K) :
    PolyEq K (polyMul K p (polyAdd K q1 q2)) (polyAdd K (polyMul K p q1) (polyMul K p q2)) := by
  induction p with
  | nil =>
    intro n; rw [polyCoeff_add]; exact (K.zero_add _).symm
  | cons a ps ih =>
    intro n
    change polyCoeff K (polyAdd K (polyScale K a (polyAdd K q1 q2))
             (K.zero :: polyMul K ps (polyAdd K q1 q2))) n =
           polyCoeff K (polyAdd K
             (polyAdd K (polyScale K a q1) (K.zero :: polyMul K ps q1))
             (polyAdd K (polyScale K a q2) (K.zero :: polyMul K ps q2))) n
    rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add,
        polyCoeff_scale, polyCoeff_scale, polyCoeff_scale, polyCoeff_add, K.left_distrib]
    rw [f_add_four]
    congr 1
    cases n with
    | zero => exact (f_add_zero K K.zero).symm
    | succ n' =>
      change polyCoeff K (polyMul K ps (polyAdd K q1 q2)) n' =
             K.add (polyCoeff K (polyMul K ps q1) n') (polyCoeff K (polyMul K ps q2) n')
      rw [ih n', polyCoeff_add]

private theorem polyMul_scale_left (K : FieldChar0) (c : K.Carrier) (p q : Poly K) :
    PolyEq K (polyMul K (polyScale K c p) q) (polyScale K c (polyMul K p q)) := by
  induction p with
  | nil => intro n; rw [polyCoeff_scale]; change K.zero = K.mul c K.zero; rw [f_mul_zero]
  | cons a ps ih =>
    intro n
    change polyCoeff K (polyAdd K (polyScale K (K.mul c a) q)
             (K.zero :: polyMul K (polyScale K c ps) q)) n =
           polyCoeff K (polyScale K c (polyAdd K (polyScale K a q) (K.zero :: polyMul K ps q))) n
    rw [polyCoeff_add, polyCoeff_scale, polyCoeff_scale, polyCoeff_add,
        polyCoeff_scale, K.left_distrib, K.mul_assoc]
    congr 1
    cases n with
    | zero => exact (f_mul_zero K c).symm
    | succ n' =>
      change polyCoeff K (polyMul K (polyScale K c ps) q) n' =
             K.mul c (polyCoeff K (polyMul K ps q) n')
      rw [ih n', polyCoeff_scale]

private theorem polyMul_cons_zero_left (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyMul K (K.zero :: p) q) (K.zero :: polyMul K p q) := fun n => by
  change polyCoeff K (polyAdd K (polyScale K K.zero q) (K.zero :: polyMul K p q)) n = _
  rw [polyCoeff_add, polyCoeff_scale, f_zero_mul, K.zero_add]

private theorem polyMul_cons_zero_right (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyMul K p (K.zero :: q)) (K.zero :: polyMul K p q) := by
  induction p with
  | nil => intro n; cases n <;> rfl
  | cons a ps ih =>
    intro n
    change polyCoeff K (polyAdd K (polyScale K a (K.zero :: q))
             (K.zero :: polyMul K ps (K.zero :: q))) n =
           polyCoeff K (K.zero :: polyAdd K (polyScale K a q) (K.zero :: polyMul K ps q)) n
    cases n with
    | zero =>
      rw [polyCoeff_add, polyCoeff_scale]
      change K.add (K.mul a K.zero) K.zero = K.zero
      rw [f_mul_zero, K.zero_add]
    | succ n' =>
      rw [polyCoeff_add, polyCoeff_scale]
      change K.add (K.mul a (polyCoeff K q n')) (polyCoeff K (polyMul K ps (K.zero :: q)) n') =
             polyCoeff K (polyAdd K (polyScale K a q) (K.zero :: polyMul K ps q)) n'
      rw [polyCoeff_add, polyCoeff_scale, ih n']

private theorem polyMul_congr_right (K : FieldChar0) (p : Poly K) {q1 q2 : Poly K}
    (hq : PolyEq K q1 q2) : PolyEq K (polyMul K p q1) (polyMul K p q2) := by
  induction p with
  | nil => exact polyEq_refl K []
  | cons a ps ih =>
    intro n
    change polyCoeff K (polyAdd K (polyScale K a q1) (K.zero :: polyMul K ps q1)) n =
           polyCoeff K (polyAdd K (polyScale K a q2) (K.zero :: polyMul K ps q2)) n
    rw [polyCoeff_add, polyCoeff_add, polyCoeff_scale, polyCoeff_scale, hq n]
    congr 1
    cases n with
    | zero => rfl
    | succ n' => exact ih n'

private theorem polyMul_comm (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyMul K p q) (polyMul K q p) := by
  induction p with
  | nil => exact polyEq_symm K (polyMul_zero_right K q)
  | cons a ps ih =>
    have hq : PolyEq K (polyMul K q (a :: ps))
        (polyAdd K (polyScale K a q) (K.zero :: polyMul K q ps)) := by
      have hsplit : PolyEq K (a :: ps) (polyAdd K [a] (K.zero :: ps)) := by
        intro n
        cases n with
        | zero => rw [polyCoeff_add]; exact (f_add_zero K a).symm
        | succ n' => rw [polyCoeff_add]; exact (K.zero_add _).symm
      have h1 := polyMul_congr_right K q hsplit
      have h2 := polyMul_left_distrib K q [a] (K.zero :: ps)
      have h3 : ∀ r : Poly K, PolyEq K (polyMul K r [a]) (polyScale K a r) := by
        intro r
        induction r with
        | nil => exact polyEq_refl K []
        | cons b rs ihr =>
          intro n
          change polyCoeff K (polyAdd K (polyScale K b [a]) (K.zero :: polyMul K rs [a])) n =
                 polyCoeff K (polyScale K a (b :: rs)) n
          cases n with
          | zero =>
            rw [polyCoeff_add, polyCoeff_scale, polyCoeff_scale]
            change K.add (K.mul b a) K.zero = K.mul a b
            rw [f_add_zero, K.mul_comm]
          | succ n' =>
            rw [polyCoeff_add, polyCoeff_scale, polyCoeff_scale]
            change K.add (K.mul b K.zero) (polyCoeff K (polyMul K rs [a]) n') = K.mul a (polyCoeff K rs n')
            rw [f_mul_zero, K.zero_add, ihr n', polyCoeff_scale]
      have h3 := h3 q
      have h4 := polyMul_cons_zero_right K q ps
      exact polyEq_trans K h1 (polyEq_trans K h2 (polyAdd_congr K h3 h4))
    refine polyEq_trans K ?_ (polyEq_symm K hq)
    intro n
    change polyCoeff K (polyAdd K (polyScale K a q) (K.zero :: polyMul K ps q)) n =
           polyCoeff K (polyAdd K (polyScale K a q) (K.zero :: polyMul K q ps)) n
    rw [polyCoeff_add, polyCoeff_add]
    congr 1
    cases n with
    | zero => rfl
    | succ n' => exact ih n'

private theorem polyMul_congr_left (K : FieldChar0) {p1 p2 : Poly K} (hp : PolyEq K p1 p2)
    (q : Poly K) : PolyEq K (polyMul K p1 q) (polyMul K p2 q) :=
  polyEq_trans K (polyMul_comm K p1 q)
    (polyEq_trans K (polyMul_congr_right K q hp) (polyMul_comm K q p2))

private theorem polyMul_congr (K : FieldChar0) {p1 p2 q1 q2 : Poly K}
    (hp : PolyEq K p1 p2) (hq : PolyEq K q1 q2) :
    PolyEq K (polyMul K p1 q1) (polyMul K p2 q2) :=
  polyEq_trans K (polyMul_congr_left K hp q1) (polyMul_congr_right K p2 hq)

private theorem polyMul_assoc (K : FieldChar0) (p q r : Poly K) :
    PolyEq K (polyMul K (polyMul K p q) r) (polyMul K p (polyMul K q r)) := by
  induction p with
  | nil => exact polyEq_refl K []
  | cons a ps ih =>
    have h1 := polyMul_right_distrib K (polyScale K a q) (K.zero :: polyMul K ps q) r
    have h2 := polyMul_scale_left K a q r
    have h3 : PolyEq K (polyMul K (K.zero :: polyMul K ps q) r) (K.zero :: polyMul K ps (polyMul K q r)) := by
      refine polyEq_trans K (polyMul_cons_zero_left K (polyMul K ps q) r) ?_
      intro n
      cases n with
      | zero => rfl
      | succ n' => exact ih n'
    exact polyEq_trans K h1 (polyAdd_congr K h2 h3)

private theorem polyMul_one_left (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyMul K [K.one] p) p := fun n => by
  change polyCoeff K (polyAdd K (polyScale K K.one p) [K.zero]) n = polyCoeff K p n
  rw [polyCoeff_add, polyCoeff_scale, K.one_mul]
  cases n with
  | zero => exact f_add_zero K _
  | succ n' => exact f_add_zero K _

private theorem polyMul_one_right (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyMul K p [K.one]) p :=
  polyEq_trans K (polyMul_comm K p [K.one]) (polyMul_one_left K p)

private theorem polyMul_neg_left (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyMul K (polyNeg K p) q) (polyNeg K (polyMul K p q)) := by
  have hneg : PolyEq K (polyNeg K p) (polyScale K (K.neg K.one) p) := fun n => by
    rw [polyCoeff_neg, polyCoeff_scale, f_neg_mul, K.one_mul]
  have h1 := polyMul_congr_left K hneg q
  have h2 := polyMul_scale_left K (K.neg K.one) p q
  have h3 : PolyEq K (polyScale K (K.neg K.one) (polyMul K p q)) (polyNeg K (polyMul K p q)) := fun n => by
    rw [polyCoeff_scale, polyCoeff_neg, f_neg_mul, K.one_mul]
  exact polyEq_trans K h1 (polyEq_trans K h2 h3)

private theorem polyPow_add (K : FieldChar0) (D : Poly K) (a b : Nat) :
    PolyEq K (polyPow K D (a + b)) (polyMul K (polyPow K D a) (polyPow K D b)) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact polyEq_symm K (polyMul_one_left K (polyPow K D b))
  | succ a' ih =>
    rw [Nat.succ_add]
    exact polyEq_trans K (polyMul_congr_right K D ih) (polyEq_symm K (polyMul_assoc K D _ _))

-- Highest nonzero coefficient index (constructive via K.decEq)
private def polyLeadIdx (K : FieldChar0) : Poly K → Option Nat
  | [] => none
  | c :: cs =>
    match polyLeadIdx K cs with
    | some k => some (k + 1)
    | none =>
      match K.decEq c K.zero with
      | isTrue _ => none
      | isFalse _ => some 0

private theorem polyLeadIdx_none_of_zero (K : FieldChar0) (p : Poly K)
    (h : polyLeadIdx K p = none) (n : Nat) : polyCoeff K p n = K.zero := by
  induction p generalizing n with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [polyLeadIdx] at h
    cases hcs : polyLeadIdx K cs with
    | some _ => rw [hcs] at h; cases h
    | none =>
      rw [hcs] at h
      match hdec : K.decEq c K.zero with
      | isTrue hc =>
        cases n with
        | zero => exact hc
        | succ n' => exact ih hcs n'
      | isFalse _ => rw [hdec] at h; cases h

private theorem polyLeadIdx_some (K : FieldChar0) (p : Poly K) {d : Nat}
    (h : polyLeadIdx K p = some d) :
    polyCoeff K p d ≠ K.zero ∧ ∀ k, d < k → polyCoeff K p k = K.zero := by
  induction p generalizing d with
  | nil => cases h
  | cons c cs ih =>
    dsimp only [polyLeadIdx] at h
    cases hcs : polyLeadIdx K cs with
    | some k =>
      rw [hcs] at h
      cases h
      rcases ih hcs with ⟨hne, hgt⟩
      exact ⟨hne, fun m hm => by
        cases m with
        | zero => omega
        | succ m' => exact hgt m' (by omega)⟩
    | none =>
      rw [hcs] at h
      have hcs0 : ∀ m, polyCoeff K cs m = K.zero := polyLeadIdx_none_of_zero K cs hcs
      match hdec : K.decEq c K.zero with
      | isTrue _ => rw [hdec] at h; cases h
      | isFalse hc =>
        rw [hdec] at h
        cases h
        exact ⟨hc, fun m hm => by
          cases m with
          | zero => omega
          | succ m' => exact hcs0 m'⟩



private theorem polyNonZero_leadIdx (K : FieldChar0) {p : Poly K} (hp : PolyNonZero K p) :
    ∃ d : Nat, polyCoeff K p d ≠ K.zero ∧ ∀ k, d < k → polyCoeff K p k = K.zero := by
  cases h : polyLeadIdx K p with
  | some d => exact ⟨d, polyLeadIdx_some K p h⟩
  | none =>
    rcases hp with ⟨n, hn⟩
    exact absurd (polyLeadIdx_none_of_zero K p h n) hn

private theorem polyCoeff_mul_above (K : FieldChar0) (p q : Poly K) (dp dq : Nat)
    (hp : ∀ k, dp < k → polyCoeff K p k = K.zero)
    (hq : ∀ k, dq < k → polyCoeff K q k = K.zero) :
    (∀ k, dp + dq < k → polyCoeff K (polyMul K p q) k = K.zero) ∧
    polyCoeff K (polyMul K p q) (dp + dq) = K.mul (polyCoeff K p dp) (polyCoeff K q dq) := by
  induction p generalizing dp with
  | nil =>
    constructor
    · intro _ _; rfl
    · exact (f_zero_mul K _).symm
  | cons a ps ih =>
    cases dp with
    | zero =>
      have hps : ∀ m, polyCoeff K ps m = K.zero := fun m => hp (m + 1) (by omega)
      have hmul0 : ∀ m, polyCoeff K (polyMul K ps q) m = K.zero := by
        have hz : PolyEq K ps [] := hps
        intro m
        exact (polyMul_congr_left K hz q m)
      constructor
      · intro k hk
        change polyCoeff K (polyAdd K (polyScale K a q) (K.zero :: polyMul K ps q)) k = K.zero
        rw [polyCoeff_add, polyCoeff_scale, hq k (by omega), f_mul_zero, K.zero_add]
        cases k with
        | zero => rfl
        | succ k' => exact hmul0 k'
      · rw [Nat.zero_add]
        change polyCoeff K (polyAdd K (polyScale K a q) (K.zero :: polyMul K ps q)) dq =
               K.mul a (polyCoeff K q dq)
        rw [polyCoeff_add, polyCoeff_scale]
        cases dq with
        | zero => exact f_add_zero K _
        | succ dq' =>
          change K.add (K.mul a (polyCoeff K q (dq' + 1))) (polyCoeff K (polyMul K ps q) dq') = _
          rw [hmul0 dq', f_add_zero]
    | succ dp' =>
      have hps : ∀ m, dp' < m → polyCoeff K ps m = K.zero := fun m hm => hp (m + 1) (by omega)
      rcases ih dp' hps with ⟨hgt, heq⟩
      constructor
      · intro k hk
        change polyCoeff K (polyAdd K (polyScale K a q) (K.zero :: polyMul K ps q)) k = K.zero
        rw [polyCoeff_add, polyCoeff_scale, hq k (by omega), f_mul_zero, K.zero_add]
        cases k with
        | zero => omega
        | succ k' => exact hgt k' (by omega)
      · have hidx : dp' + 1 + dq = (dp' + dq) + 1 := by omega
        rw [hidx]
        change polyCoeff K (polyAdd K (polyScale K a q) (K.zero :: polyMul K ps q)) ((dp' + dq) + 1) =
               K.mul (polyCoeff K ps dp') (polyCoeff K q dq)
        rw [polyCoeff_add, polyCoeff_scale, hq ((dp' + dq) + 1) (by omega), f_mul_zero, K.zero_add]
        exact heq

private theorem polyMul_nonzero (K : FieldChar0) {p q : Poly K}
    (hp : PolyNonZero K p) (hq : PolyNonZero K q) :
    PolyNonZero K (polyMul K p q) := by
  rcases polyNonZero_leadIdx K hp with ⟨dp, hdp, hpgt⟩
  rcases polyNonZero_leadIdx K hq with ⟨dq, hdq, hqgt⟩
  refine ⟨dp + dq, ?_⟩
  rw [(polyCoeff_mul_above K p q dp dq hpgt hqgt).2]
  intro h0
  rcases f_mul_eq_zero K h0 with h1 | h2
  · exact hdp h1
  · exact hdq h2

private theorem polyPow_nonzero (K : FieldChar0) {D : Poly K} (hD : PolyNonZero K D) (k : Nat) :
    PolyNonZero K (polyPow K D k) := by
  induction k with
  | zero => exact ⟨0, K.one_ne_zero⟩
  | succ k' ih => exact polyMul_nonzero K hD ih

private theorem polyMul_cancel_right (K : FieldChar0) {p q r : Poly K}
    (hr : PolyNonZero K r) (h : PolyEq K (polyMul K p r) (polyMul K q r)) :
    PolyEq K p q := by
  intro n
  match K.decEq (polyCoeff K p n) (polyCoeff K q n) with
  | isTrue heq => exact heq
  | isFalse hne =>
    have hdiff_nz : PolyNonZero K (polyAdd K p (polyNeg K q)) := by
      refine ⟨n, ?_⟩
      rw [polyCoeff_add, polyCoeff_neg]
      intro h0
      exact hne ((f_sub_eq_zero_iff K _ _).mp h0)
    have hprod_nz := polyMul_nonzero K hdiff_nz hr
    rcases hprod_nz with ⟨m, hm⟩
    have hprod_zero : polyCoeff K (polyMul K (polyAdd K p (polyNeg K q)) r) m = K.zero := by
      rw [polyMul_right_distrib K p (polyNeg K q) r m, polyCoeff_add,
          polyMul_neg_left K q r m, polyCoeff_neg, h m, K.add_neg]
    exact absurd hprod_zero hm

/-! ### Polynomial Evaluation and Non-Root Existence -/

private theorem polyEval_add (K : FieldChar0) (p q : Poly K) (a : K.Carrier) :
    polyEval K (polyAdd K p q) a = K.add (polyEval K p a) (polyEval K q a) := by
  induction p generalizing q with
  | nil => exact (K.zero_add _).symm
  | cons c cs ih =>
    cases q with
    | nil => exact (f_add_zero K _).symm
    | cons d ds =>
      change K.add (K.add c d) (K.mul a (polyEval K (polyAdd K cs ds) a)) =
             K.add (K.add c (K.mul a (polyEval K cs a))) (K.add d (K.mul a (polyEval K ds a)))
      rw [ih ds, K.left_distrib, f_add_four]

private theorem polyEval_scale (K : FieldChar0) (c : K.Carrier) (p : Poly K) (a : K.Carrier) :
    polyEval K (polyScale K c p) a = K.mul c (polyEval K p a) := by
  induction p with
  | nil => exact (f_mul_zero K c).symm
  | cons b bs ih =>
    change K.add (K.mul c b) (K.mul a (polyEval K (polyScale K c bs) a)) =
           K.mul c (K.add b (K.mul a (polyEval K bs a)))
    rw [ih, K.left_distrib, ← K.mul_assoc, K.mul_comm a c, K.mul_assoc]

private theorem polyEval_mul (K : FieldChar0) (p q : Poly K) (a : K.Carrier) :
    polyEval K (polyMul K p q) a = K.mul (polyEval K p a) (polyEval K q a) := by
  induction p with
  | nil => exact (f_zero_mul K _).symm
  | cons c cs ih =>
    change polyEval K (polyAdd K (polyScale K c q) (K.zero :: polyMul K cs q)) a =
           K.mul (K.add c (K.mul a (polyEval K cs a))) (polyEval K q a)
    rw [polyEval_add, polyEval_scale]
    change K.add (K.mul c (polyEval K q a)) (K.add K.zero (K.mul a (polyEval K (polyMul K cs q) a))) = _
    rw [K.zero_add, ih, f_right_distrib, K.mul_assoc]

private theorem polyEval_pow (K : FieldChar0) (p : Poly K) (k : Nat) (a : K.Carrier) :
    polyEval K (polyPow K p k) a = Nat.rec K.one (fun _ acc => K.mul (polyEval K p a) acc) k := by
  induction k with
  | zero =>
    change K.add K.one (K.mul a K.zero) = K.one
    rw [f_mul_zero, f_add_zero]
  | succ k' ih =>
    change polyEval K (polyMul K p (polyPow K p k')) a = _
    rw [polyEval_mul, ih]

private theorem polyEval_xSub (K : FieldChar0) (p a : K.Carrier) :
    polyEval K (polyXSub K p) a = K.add a (K.neg p) := by
  change K.add (K.neg p) (K.mul a (K.add K.one (K.mul a K.zero))) = K.add a (K.neg p)
  rw [f_mul_zero, f_add_zero, f_mul_one, K.add_comm]

private theorem polyEval_congr (K : FieldChar0) {p q : Poly K} (h : PolyEq K p q) (a : K.Carrier) :
    polyEval K p a = polyEval K q a := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons d ds ihq =>
      have hd : d = K.zero := (h 0).symm
      have hds : PolyEq K [] ds := fun n => h (n + 1)
      change K.zero = K.add d (K.mul a (polyEval K ds a))
      rw [hd, ← ihq hds]; change K.zero = K.add K.zero (K.mul a K.zero); rw [f_mul_zero, K.zero_add]
  | cons c cs ih =>
    cases q with
    | nil =>
      have hc : c = K.zero := h 0
      have hcs : PolyEq K cs [] := fun n => h (n + 1)
      change K.add c (K.mul a (polyEval K cs a)) = K.zero
      rw [hc, ih hcs]; change K.add K.zero (K.mul a K.zero) = K.zero; rw [f_mul_zero, K.zero_add]
    | cons d ds =>
      have hc : c = d := h 0
      have hcs : PolyEq K cs ds := fun n => h (n + 1)
      change K.add c (K.mul a (polyEval K cs a)) = K.add d (K.mul a (polyEval K ds a))
      rw [hc, ih hcs]

private def polyDivXSub (K : FieldChar0) (a : K.Carrier) : Poly K → Poly K
  | [] => []
  | [_] => []
  | _ :: c' :: cs => polyEval K (c' :: cs) a :: polyDivXSub K a (c' :: cs)

private theorem polyDivXSub_len (K : FieldChar0) (a : K.Carrier) (p : Poly K) :
    (polyDivXSub K a p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons _ cs ih =>
    cases cs with
    | nil => rfl
    | cons c' cs' =>
      change (polyDivXSub K a (c' :: cs')).length + 1 = (cs'.length + 1 + 1) - 1
      rw [ih]; dsimp only [List.length]; omega

private theorem polyDivXSub_spec (K : FieldChar0) (a : K.Carrier) (p : Poly K) :
    PolyEq K p (polyAdd K [polyEval K p a] (polyMul K (polyXSub K a) (polyDivXSub K a p))) := by
  have hmul_xsub : ∀ (q : Poly K) (m : Nat),
      polyCoeff K (polyMul K (polyXSub K a) q) m =
      K.add (K.mul (K.neg a) (polyCoeff K q m))
            (match m with | 0 => K.zero | m' + 1 => polyCoeff K q m') := by
    intro q m
    change polyCoeff K (polyAdd K (polyScale K (K.neg a) q)
             (K.zero :: polyMul K [K.one] q)) m = _
    rw [polyCoeff_add, polyCoeff_scale]
    congr 1
    cases m with
    | zero => rfl
    | succ m' => exact polyMul_one_left K q m'
  induction p with
  | nil =>
    intro n
    rw [polyCoeff_add, hmul_xsub]
    cases n with
    | zero =>
      change K.zero = K.add K.zero (K.add (K.mul (K.neg a) K.zero) K.zero)
      rw [f_mul_zero, K.zero_add, K.zero_add]
    | succ _ =>
      change K.zero = K.add K.zero (K.add (K.mul (K.neg a) K.zero) K.zero)
      rw [f_mul_zero, K.zero_add, K.zero_add]
  | cons c cs ih =>
    cases cs with
    | nil =>
      intro n
      rw [polyCoeff_add, hmul_xsub]
      cases n with
      | zero =>
        change c = K.add (K.add c (K.mul a K.zero)) (K.add (K.mul (K.neg a) K.zero) K.zero)
        rw [f_mul_zero, f_mul_zero, f_add_zero, K.zero_add, f_add_zero]
      | succ _ =>
        change K.zero = K.add K.zero (K.add (K.mul (K.neg a) K.zero) K.zero)
        rw [f_mul_zero, K.zero_add, K.zero_add]
    | cons c' cs' =>
      intro n
      rw [polyCoeff_add, hmul_xsub]
      cases n with
      | zero =>
        change c = K.add (K.add c (K.mul a (polyEval K (c' :: cs') a)))
                         (K.add (K.mul (K.neg a) (polyEval K (c' :: cs') a)) K.zero)
        rw [f_add_zero, f_neg_mul, K.add_assoc, K.add_neg, f_add_zero]
      | succ n' =>
        have hcs := ih n'
        rw [polyCoeff_add, hmul_xsub] at hcs
        cases n' with
        | zero =>
          change polyCoeff K (c' :: cs') 0 =
                 K.add K.zero (K.add (K.mul (K.neg a) (polyCoeff K (polyDivXSub K a (c' :: cs')) 0))
                                     (polyEval K (c' :: cs') a))
          rw [K.zero_add, K.add_comm]
          change polyCoeff K (c' :: cs') 0 =
                 K.add (polyEval K (c' :: cs') a)
                       (K.add (K.mul (K.neg a) (polyCoeff K (polyDivXSub K a (c' :: cs')) 0)) K.zero) at hcs
          rw [f_add_zero] at hcs
          exact hcs
        | succ n'' =>
          change polyCoeff K (c' :: cs') (n'' + 1) =
                 K.add K.zero
                   (K.add (K.mul (K.neg a) (polyCoeff K (polyDivXSub K a (c' :: cs')) (n'' + 1)))
                          (polyCoeff K (polyDivXSub K a (c' :: cs')) n''))
          rw [K.zero_add]
          change polyCoeff K (c' :: cs') (n'' + 1) =
                 K.add K.zero
                   (K.add (K.mul (K.neg a) (polyCoeff K (polyDivXSub K a (c' :: cs')) (n'' + 1)))
                          (polyCoeff K (polyDivXSub K a (c' :: cs')) n'')) at hcs
          rw [K.zero_add] at hcs
          exact hcs

private theorem poly_exists_nonroot_aux (K : FieldChar0) :
    ∀ (bound : Nat) (p : Poly K) (m : Nat),
      p.length ≤ bound → PolyNonZero K p →
      ∃ k : Nat, m ≤ k ∧ polyEval K p (fieldOfNat K k) ≠ K.zero := by
  intro bound
  induction bound with
  | zero =>
    intro p _ hlen hnz
    cases p with
    | nil => rcases hnz with ⟨n, hn⟩; exact absurd rfl hn
    | cons _ _ => dsimp only [List.length] at hlen; omega
  | succ b' ih =>
    intro p m hlen hnz
    match K.decEq (polyEval K p (fieldOfNat K m)) K.zero with
    | isFalse hne => exact ⟨m, Nat.le_refl m, hne⟩
    | isTrue hev0 =>
      let q := polyDivXSub K (fieldOfNat K m) p
      have hspec := polyDivXSub_spec K (fieldOfNat K m) p
      have hp_eq : PolyEq K p (polyMul K (polyXSub K (fieldOfNat K m)) q) := by
        intro n
        have hn := hspec n
        rw [hev0, polyCoeff_add] at hn
        have h0 : polyCoeff K [K.zero] n = K.zero := by cases n <;> rfl
        rw [h0, K.zero_add] at hn
        exact hn
      have hq_nz : PolyNonZero K q := by
        rcases hnz with ⟨n, hn⟩
        match hqlead : polyLeadIdx K q with
        | some d => exact ⟨d, (polyLeadIdx_some K q hqlead).1⟩
        | none =>
          have hq0 : PolyEq K q [] := polyLeadIdx_none_of_zero K q hqlead
          have hp0 : polyCoeff K p n = K.zero :=
            (hp_eq n).trans ((polyMul_congr_right K _ hq0 n).trans (polyMul_zero_right K _ n))
          exact absurd hp0 hn
      have hq_len : q.length ≤ b' := by
        dsimp only [q]
        rw [polyDivXSub_len]
        omega
      rcases ih q (m + 1) hq_len hq_nz with ⟨k, hkm, hqk⟩
      refine ⟨k, by omega, ?_⟩
      rw [polyEval_congr K hp_eq, polyEval_mul, polyEval_xSub]
      intro h0
      rcases f_mul_eq_zero K h0 with hlin | hq0
      · have hmk : fieldOfNat K k = fieldOfNat K m := (f_sub_eq_zero_iff K _ _).mp hlin
        have hkeq := f_ofNat_inj K hmk
        omega
      · exact hqk hq0

private theorem poly_exists_nonroot (K : FieldChar0) (p : Poly K) (hp : PolyNonZero K p) :
    ∃ a : K.Carrier, polyEval K p a ≠ K.zero := by
  rcases poly_exists_nonroot_aux K p.length p 0 (Nat.le_refl _) hp with ⟨k, _, hk⟩
  exact ⟨fieldOfNat K k, hk⟩

private theorem polyEval_pow_ne_zero (K : FieldChar0) (D : Poly K) (k : Nat) (a : K.Carrier)
    (h : polyEval K D a ≠ K.zero) : polyEval K (polyPow K D k) a ≠ K.zero := by
  rw [polyEval_pow]
  induction k with
  | zero => exact K.one_ne_zero
  | succ k' ih =>
    intro h0
    rcases f_mul_eq_zero K h0 with h1 | h2
    · exact h h1
    · exact ih h2

/-! ### Formal Derivative Properties and Leibniz Rule -/

private theorem polyCoeff_derivAux (K : FieldChar0) (k : Nat) (p : Poly K) (n : Nat) :
    polyCoeff K (polyDerivAux K k p) n = K.mul (fieldOfNat K (k + n)) (polyCoeff K p n) := by
  induction p generalizing k n with
  | nil => exact (f_mul_zero K _).symm
  | cons c cs ih =>
    cases n with
    | zero => rw [Nat.add_zero]; rfl
    | succ n' =>
      have hidx : k + 1 + n' = k + (n' + 1) := by omega
      change polyCoeff K (polyDerivAux K (k + 1) cs) n' =
             K.mul (fieldOfNat K (k + (n' + 1))) (polyCoeff K cs n')
      rw [ih (k + 1) n', hidx]

private theorem polyCoeff_deriv (K : FieldChar0) (p : Poly K) (n : Nat) :
    polyCoeff K (polyDeriv K p) n = K.mul (fieldOfNat K (n + 1)) (polyCoeff K p (n + 1)) := by
  cases p with
  | nil => exact (f_mul_zero K _).symm
  | cons _ cs =>
    change polyCoeff K (polyDerivAux K 1 cs) n = _
    rw [polyCoeff_derivAux, Nat.add_comm 1 n]; rfl

private theorem polyDeriv_congr (K : FieldChar0) {p q : Poly K} (h : PolyEq K p q) :
    PolyEq K (polyDeriv K p) (polyDeriv K q) := fun n => by
  rw [polyCoeff_deriv, polyCoeff_deriv, h (n + 1)]

private theorem polyDeriv_add (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyDeriv K (polyAdd K p q)) (polyAdd K (polyDeriv K p) (polyDeriv K q)) := fun n => by
  rw [polyCoeff_deriv, polyCoeff_add, polyCoeff_add, polyCoeff_deriv, polyCoeff_deriv, K.left_distrib]

private theorem polyDeriv_neg (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyDeriv K (polyNeg K p)) (polyNeg K (polyDeriv K p)) := fun n => by
  rw [polyCoeff_deriv, polyCoeff_neg, polyCoeff_neg, polyCoeff_deriv, f_mul_neg]

private theorem polyDeriv_scale (K : FieldChar0) (c : K.Carrier) (p : Poly K) :
    PolyEq K (polyDeriv K (polyScale K c p)) (polyScale K c (polyDeriv K p)) := fun n => by
  rw [polyCoeff_deriv, polyCoeff_scale, polyCoeff_scale, polyCoeff_deriv,
      ← K.mul_assoc, K.mul_comm (fieldOfNat K (n + 1)) c, K.mul_assoc]

private theorem polyDeriv_cons_zero (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyDeriv K (K.zero :: p)) (polyAdd K p (K.zero :: polyDeriv K p)) := fun n => by
  rw [polyCoeff_deriv, polyCoeff_add]
  change K.mul (fieldOfNat K (n + 1)) (polyCoeff K p n) =
         K.add (polyCoeff K p n) (polyCoeff K (K.zero :: polyDeriv K p) n)
  cases n with
  | zero =>
    change K.mul (K.add K.zero K.one) (polyCoeff K p 0) = K.add (polyCoeff K p 0) K.zero
    rw [K.zero_add, K.one_mul, f_add_zero]
  | succ n' =>
    change K.mul (K.add (fieldOfNat K (n' + 1)) K.one) (polyCoeff K p (n' + 1)) =
           K.add (polyCoeff K p (n' + 1)) (polyCoeff K (polyDeriv K p) n')
    rw [f_right_distrib, K.one_mul, polyCoeff_deriv, K.add_comm]

private theorem polyDeriv_mul (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyDeriv K (polyMul K p q))
             (polyAdd K (polyMul K (polyDeriv K p) q) (polyMul K p (polyDeriv K q))) := by
  induction p with
  | nil =>
    intro n
    rw [polyCoeff_add, polyCoeff_deriv]
    change K.mul (fieldOfNat K (n + 1)) K.zero = K.add K.zero K.zero
    rw [f_mul_zero, K.zero_add]
  | cons a ps ih =>
    have hsplit : PolyEq K (a :: ps) (polyAdd K [a] (K.zero :: ps)) := fun n => by
      cases n with
      | zero => rw [polyCoeff_add]; exact (f_add_zero K a).symm
      | succ n' => rw [polyCoeff_add]; exact (K.zero_add _).symm
    have hL : PolyEq K (polyDeriv K (polyMul K (a :: ps) q))
        (polyAdd K (polyScale K a (polyDeriv K q))
                   (polyAdd K (polyMul K ps q) (K.zero :: polyDeriv K (polyMul K ps q)))) := by
      have h1 := polyDeriv_add K (polyScale K a q) (K.zero :: polyMul K ps q)
      have h2 := polyDeriv_scale K a q
      have h3 := polyDeriv_cons_zero K (polyMul K ps q)
      exact polyEq_trans K h1 (polyAdd_congr K h2 h3)
    have hL2 : PolyEq K (polyDeriv K (polyMul K (a :: ps) q))
        (polyAdd K (polyScale K a (polyDeriv K q))
          (polyAdd K (polyMul K ps q)
            (polyAdd K (K.zero :: polyMul K (polyDeriv K ps) q)
                       (K.zero :: polyMul K ps (polyDeriv K q))))) := by
      refine polyEq_trans K hL (polyAdd_congr K (polyEq_refl K _) (polyAdd_congr K (polyEq_refl K _) ?_))
      intro n
      cases n with
      | zero => rw [polyCoeff_add]; exact (K.zero_add K.zero).symm
      | succ n' =>
        change polyCoeff K (polyDeriv K (polyMul K ps q)) n' = _
        rw [ih n', polyCoeff_add, polyCoeff_add]; rfl
    have hdp : PolyEq K (polyDeriv K (a :: ps)) (polyAdd K ps (K.zero :: polyDeriv K ps)) := by
      have h1 := polyDeriv_congr K hsplit
      have h2 := polyDeriv_add K [a] (K.zero :: ps)
      have h3 : PolyEq K (polyDeriv K [a]) [] := fun _ => rfl
      have h4 := polyDeriv_cons_zero K ps
      exact polyEq_trans K h1 (polyEq_trans K h2 (polyEq_trans K (polyAdd_congr K h3 h4) (polyAdd_zero_left K _)))
    have hR1 : PolyEq K (polyMul K (polyDeriv K (a :: ps)) q)
        (polyAdd K (polyMul K ps q) (K.zero :: polyMul K (polyDeriv K ps) q)) := by
      exact polyEq_trans K (polyMul_congr_left K hdp q)
        (polyEq_trans K (polyMul_right_distrib K ps (K.zero :: polyDeriv K ps) q)
          (polyAdd_congr K (polyEq_refl K _) (polyMul_cons_zero_left K (polyDeriv K ps) q)))
    refine polyEq_trans K hL2 ?_
    intro n
    rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add, hR1 n, polyCoeff_add]
    change K.add (polyCoeff K (polyScale K a (polyDeriv K q)) n)
             (K.add (polyCoeff K (polyMul K ps q) n)
               (K.add (polyCoeff K (K.zero :: polyMul K (polyDeriv K ps) q) n)
                      (polyCoeff K (K.zero :: polyMul K ps (polyDeriv K q)) n))) =
           K.add (K.add (polyCoeff K (polyMul K ps q) n)
                        (polyCoeff K (K.zero :: polyMul K (polyDeriv K ps) q) n))
                 (polyCoeff K (polyAdd K (polyScale K a (polyDeriv K q))
                                         (K.zero :: polyMul K ps (polyDeriv K q))) n)
    rw [polyCoeff_add]
    let x1 := polyCoeff K (polyScale K a (polyDeriv K q)) n
    let x2 := polyCoeff K (polyMul K ps q) n
    let x3 := polyCoeff K (K.zero :: polyMul K (polyDeriv K ps) q) n
    let x4 := polyCoeff K (K.zero :: polyMul K ps (polyDeriv K q)) n
    change K.add x1 (K.add x2 (K.add x3 x4)) = K.add (K.add x2 x3) (K.add x1 x4)
    rw [← K.add_assoc x1 x2, K.add_comm x1 x2, K.add_assoc x2 x1,
        ← K.add_assoc x1 x3 x4, K.add_comm x1 x3, K.add_assoc x3 x1 x4, ← K.add_assoc x2 x3]

/-! ## Section 3: Part 1 — Dirac Delta Holonomic D-Module M_delta -/

private def polyQuot (K : FieldChar0) : Type := Quot (PolyEq K)

private def polyMk (K : FieldChar0) (p : Poly K) : polyQuot K := Quot.mk (PolyEq K) p

private theorem polyMk_exact (K : FieldChar0) {p q : Poly K}
    (h : polyMk K p = polyMk K q) : PolyEq K p q := by
  let P : polyQuot K → Prop :=
    Quot.lift (fun r => PolyEq K p r) (fun r1 r2 hr =>
      propext ⟨fun h1 => polyEq_trans K h1 hr,
               fun h2 => polyEq_trans K h2 (polyEq_symm K hr)⟩)
  have hp : P (polyMk K p) := polyEq_refl K p
  rw [h] at hp
  exact hp

private def deltaAdd (K : FieldChar0) : polyQuot K → polyQuot K → polyQuot K :=
  Quot.lift
    (fun p => Quot.lift (fun q => polyMk K (polyAdd K p q))
      (fun _ _ hq => Quot.sound (polyAdd_congr K (polyEq_refl K p) hq)))
    (fun _ _ hp => funext fun u => Quot.inductionOn u fun q =>
      Quot.sound (polyAdd_congr K hp (polyEq_refl K q)))

private def deltaNeg (K : FieldChar0) : polyQuot K → polyQuot K :=
  Quot.lift (fun p => polyMk K (polyNeg K p)) (fun _ _ hp => Quot.sound (polyNeg_congr K hp))

private def deltaSmul (K : FieldChar0) (a : K.Carrier) : polyQuot K → polyQuot K :=
  Quot.lift (fun p => polyMk K (polyScale K a p)) (fun _ _ hp => Quot.sound (polyScale_congr K a hp))

private def deltaActX (K : FieldChar0) : polyQuot K → polyQuot K :=
  Quot.lift (fun p => polyMk K (polyNeg K (polyDeriv K p)))
    (fun _ _ hp => Quot.sound (polyNeg_congr K (polyDeriv_congr K hp)))

private def deltaActD (K : FieldChar0) : polyQuot K → polyQuot K :=
  Quot.lift (fun p => polyMk K (K.zero :: p))
    (fun _ _ hp => Quot.sound fun n => by cases n with | zero => rfl | succ n' => exact hp n')

private def deltaMod (K : FieldChar0) : WeylMod K where
  Carrier := polyQuot K
  zero := polyMk K []
  add := deltaAdd K
  neg := deltaNeg K
  smul := deltaSmul K
  add_assoc u v w := Quot.inductionOn u fun p => Quot.inductionOn v fun q =>
    Quot.inductionOn w fun r => Quot.sound (polyAdd_assoc K p q r)
  add_comm u v := Quot.inductionOn u fun p => Quot.inductionOn v fun q =>
    Quot.sound (polyAdd_comm K p q)
  zero_add v := Quot.inductionOn v fun p => Quot.sound (polyAdd_zero_left K p)
  add_neg v := Quot.inductionOn v fun p => Quot.sound (polyAdd_neg K p)
  smul_add a u v := Quot.inductionOn u fun p => Quot.inductionOn v fun q =>
    Quot.sound fun n => by
      rw [polyCoeff_scale, polyCoeff_add, polyCoeff_add, polyCoeff_scale, polyCoeff_scale, K.left_distrib]
  add_smul a b v := Quot.inductionOn v fun p =>
    Quot.sound fun n => by
      rw [polyCoeff_scale, polyCoeff_add, polyCoeff_scale, polyCoeff_scale, f_right_distrib]
  mul_smul a b v := Quot.inductionOn v fun p =>
    Quot.sound fun n => by
      rw [polyCoeff_scale, polyCoeff_scale, polyCoeff_scale, K.mul_assoc]
  one_smul v := Quot.inductionOn v fun p =>
    Quot.sound fun n => by rw [polyCoeff_scale, K.one_mul]
  actX := deltaActX K
  actX_add u v := Quot.inductionOn u fun p => Quot.inductionOn v fun q =>
    Quot.sound fun n => by
      rw [polyCoeff_neg, polyDeriv_add K p q n, polyCoeff_add, f_neg_add_distrib,
          polyCoeff_add, polyCoeff_neg, polyCoeff_neg]
  actX_smul a v := Quot.inductionOn v fun p =>
    Quot.sound fun n => by
      rw [polyCoeff_neg, polyDeriv_scale K a p n, polyCoeff_scale, polyCoeff_scale,
          polyCoeff_neg, f_mul_neg]
  actD := deltaActD K
  actD_add u v := Quot.inductionOn u fun p => Quot.inductionOn v fun q =>
    Quot.sound fun n => by
      cases n with
      | zero => rw [polyCoeff_add]; exact (K.zero_add K.zero).symm
      | succ n' =>
        change polyCoeff K (polyAdd K p q) n' = polyCoeff K (polyAdd K (K.zero :: p) (K.zero :: q)) (n' + 1)
        rw [polyCoeff_add, polyCoeff_add]; rfl
  actD_smul a v := Quot.inductionOn v fun p =>
    Quot.sound fun n => by
      cases n with
      | zero => rw [polyCoeff_scale]; exact (f_mul_zero K a).symm
      | succ n' =>
        change polyCoeff K (polyScale K a p) n' = polyCoeff K (polyScale K a (K.zero :: p)) (n' + 1)
        rw [polyCoeff_scale, polyCoeff_scale]; rfl
  weyl_comm v := Quot.inductionOn v fun p =>
    Quot.sound fun n => by
      rw [polyCoeff_add, polyCoeff_neg, polyCoeff_neg, f_neg_neg,
          polyDeriv_cons_zero K p n, polyCoeff_add]
      cases n with
      | zero =>
        change K.add K.zero (K.add (polyCoeff K p 0) K.zero) = polyCoeff K p 0
        rw [K.zero_add, f_add_zero]
      | succ n' =>
        change K.add (polyCoeff K (polyNeg K (polyDeriv K p)) n')
                 (K.add (polyCoeff K p (n' + 1)) (polyCoeff K (polyDeriv K p) n')) =
               polyCoeff K p (n' + 1)
        rw [polyCoeff_neg, K.add_comm (polyCoeff K p (n' + 1)), ← K.add_assoc,
            f_neg_add, K.zero_add]

private def polyIntegAux (K : FieldChar0) (k : Nat) : Poly K → Poly K
  | [] => []
  | c :: cs => K.mul (K.neg (K.inv (fieldOfNat K k))) c :: polyIntegAux K (k + 1) cs

private def polyInteg (K : FieldChar0) (p : Poly K) : Poly K :=
  K.zero :: polyIntegAux K 1 p

private theorem polyCoeff_integAux (K : FieldChar0) (k : Nat) (p : Poly K) (n : Nat) :
    polyCoeff K (polyIntegAux K k p) n =
    K.mul (K.neg (K.inv (fieldOfNat K (k + n)))) (polyCoeff K p n) := by
  induction p generalizing k n with
  | nil => exact (f_mul_zero K _).symm
  | cons c cs ih =>
    cases n with
    | zero => rw [Nat.add_zero]; rfl
    | succ n' =>
      have hidx : k + 1 + n' = k + (n' + 1) := by omega
      change polyCoeff K (polyIntegAux K (k + 1) cs) n' = _
      rw [ih (k + 1) n', hidx]; rfl

private theorem delta_actX_integ (K : FieldChar0) (p : Poly K) :
    (deltaMod K).actX (polyMk K (polyInteg K p)) = polyMk K p := by
  apply Quot.sound
  intro n
  rw [polyCoeff_neg, polyCoeff_deriv]
  change K.neg (K.mul (fieldOfNat K (n + 1)) (polyCoeff K (polyIntegAux K 1 p) n)) = polyCoeff K p n
  rw [polyCoeff_integAux, Nat.add_comm 1 n, f_neg_mul, f_mul_neg, f_neg_neg, ← K.mul_assoc,
      K.mul_inv _ (f_ofNat_ne_zero K (Nat.succ_ne_zero n)), K.one_mul]

private def deltaIterX (K : FieldChar0) : Nat → Poly K → Poly K
  | 0, p => p
  | n + 1, p => polyNeg K (polyDeriv K (deltaIterX K n p))

private theorem polyDeriv_len (K : FieldChar0) (p : Poly K) :
    (polyDeriv K p).length = p.length - 1 := by
  cases p with
  | nil => rfl
  | cons _ cs =>
    have hlen : ∀ (k : Nat) (l : Poly K), (polyDerivAux K k l).length = l.length := by
      intro k l
      induction l generalizing k with
      | nil => rfl
      | cons _ xs ih => exact congrArg Nat.succ (ih (k + 1))
    change (polyDerivAux K 1 cs).length = (cs.length + 1) - 1
    rw [hlen]; omega

private theorem deltaIterX_len (K : FieldChar0) (n : Nat) (p : Poly K) :
    (deltaIterX K n p).length = p.length - n := by
  induction n with
  | zero => exact (Nat.sub_zero _).symm
  | succ n' ih =>
    change (polyNeg K (polyDeriv K (deltaIterX K n' p))).length = _
    dsimp only [polyNeg]
    rw [List.length_map, polyDeriv_len, ih, Nat.sub_sub]

private theorem deltaIterX_nil (K : FieldChar0) (p : Poly K) :
    deltaIterX K p.length p = [] := by
  have h := deltaIterX_len K p.length p
  rw [Nat.sub_self] at h
  exact List.eq_nil_of_length_eq_zero h

private def deltaNeumann (K : FieldChar0) (a : K.Carrier) : Nat → Poly K → Poly K
  | 0, _ => []
  | n + 1, p => polyAdd K (polyScale K (K.neg (K.inv a)) p)
                  (polyScale K (K.inv a) (deltaNeumann K a n (polyNeg K (polyDeriv K p))))

private theorem delta_actXSub_neumann (K : FieldChar0) (a : K.Carrier) (ha : a ≠ K.zero) :
    ∀ (n : Nat) (p : Poly K),
      actXSub (deltaMod K) a (polyMk K (deltaNeumann K a n p)) =
      polyMk K (polyAdd K p (polyNeg K (polyScale K (Nat.rec K.one (fun _ acc => K.mul (K.inv a) acc) n)
                                                    (deltaIterX K n p)))) := by
  intro n
  induction n with
  | zero =>
    intro p
    apply Quot.sound
    intro m
    change polyCoeff K (polyAdd K (polyNeg K (polyDeriv K [])) (polyNeg K (polyScale K a []))) m =
           polyCoeff K (polyAdd K p (polyNeg K (polyScale K K.one p))) m
    have hR : polyCoeff K (polyAdd K p (polyNeg K (polyScale K K.one p))) m = K.zero := by
      rw [polyCoeff_add, polyCoeff_neg, polyCoeff_scale, K.one_mul, K.add_neg]
    rw [hR, polyCoeff_add, polyCoeff_neg, polyCoeff_neg, polyCoeff_deriv, polyCoeff_scale]
    change K.add (K.neg (K.mul (fieldOfNat K (m + 1)) K.zero)) (K.neg (K.mul a K.zero)) = K.zero
    rw [f_mul_zero, f_mul_zero, f_neg_zero, K.zero_add]
  | succ n' ih =>
    intro p
    let p' := polyNeg K (polyDeriv K p)
    have hstep := ih p'
    have hne : (deltaMod K).add ((deltaMod K).actX (polyMk K (deltaNeumann K a (n' + 1) p)))
                 ((deltaMod K).neg ((deltaMod K).smul a (polyMk K (deltaNeumann K a (n' + 1) p)))) =
               (deltaMod K).add
                 (actXSub (deltaMod K) a (polyMk K (polyScale K (K.neg (K.inv a)) p)))
                 ((deltaMod K).smul (K.inv a) (actXSub (deltaMod K) a (polyMk K (deltaNeumann K a n' p')))) := by
      let u1 : (deltaMod K).Carrier := polyMk K (polyScale K (K.neg (K.inv a)) p)
      let u2 : (deltaMod K).Carrier := polyMk K (deltaNeumann K a n' p')
      have hdecom : polyMk K (deltaNeumann K a (n' + 1) p) =
          (deltaMod K).add u1 ((deltaMod K).smul (K.inv a) u2) := rfl
      rw [hdecom]
      dsimp only [actXSub]
      rw [(deltaMod K).actX_add, (deltaMod K).actX_smul,
          (deltaMod K).smul_add, ← (deltaMod K).mul_smul, K.mul_comm a (K.inv a),
          (deltaMod K).mul_smul]
      dsimp only [u1, u2]
      apply Quot.sound
      intro m
      repeat rw [polyCoeff_add]
      repeat rw [polyCoeff_neg]
      repeat rw [polyCoeff_add]
      repeat rw [polyCoeff_scale]
      rw [polyCoeff_add, polyCoeff_neg, polyCoeff_neg, polyCoeff_scale, f_neg_add_distrib, f_add_four, K.left_distrib, f_mul_neg, f_mul_neg]
    change (deltaMod K).add ((deltaMod K).actX (polyMk K (deltaNeumann K a (n' + 1) p)))
             ((deltaMod K).neg ((deltaMod K).smul a (polyMk K (deltaNeumann K a (n' + 1) p)))) = _
    rw [hne, hstep]
    have hiter : deltaIterX K n' p' = deltaIterX K (n' + 1) p := by
      clear hstep hne ih
      induction n' with
      | zero => rfl
      | succ k ihk =>
        change polyNeg K (polyDeriv K (deltaIterX K k p')) =
               polyNeg K (polyDeriv K (deltaIterX K (k + 1) p))
        rw [ihk]
    rw [hiter]
    apply Quot.sound
    intro m
    change polyCoeff K (polyAdd K
             (polyAdd K (polyNeg K (polyDeriv K (polyScale K (K.neg (K.inv a)) p)))
                        (polyNeg K (polyScale K a (polyScale K (K.neg (K.inv a)) p))))
             (polyScale K (K.inv a)
               (polyAdd K p' (polyNeg K (polyScale K (Nat.rec K.one (fun _ acc => K.mul (K.inv a) acc) n')
                                                    (deltaIterX K (n' + 1) p)))))) m =
           polyCoeff K (polyAdd K p
             (polyNeg K (polyScale K (K.mul (K.inv a) (Nat.rec K.one (fun _ acc => K.mul (K.inv a) acc) n'))
                                   (deltaIterX K (n' + 1) p)))) m
    rw [polyCoeff_add, polyCoeff_add, polyCoeff_neg, polyDeriv_scale K (K.neg (K.inv a)) p m,
        polyCoeff_neg, polyCoeff_scale, polyCoeff_scale,
        polyCoeff_scale, polyCoeff_add, polyCoeff_neg, polyCoeff_scale,
        polyCoeff_add, polyCoeff_neg, polyCoeff_scale]
    rw [polyCoeff_neg]
    rw [polyCoeff_scale, ← K.mul_assoc a (K.neg (K.inv a)), f_mul_neg, K.mul_inv a ha, f_neg_mul, f_neg_mul, K.one_mul, f_neg_neg, f_neg_neg]
    rw [K.left_distrib, f_mul_neg, f_mul_neg, ← K.mul_assoc]
    rw [K.add_comm (K.mul (K.inv a) (polyCoeff K (polyDeriv K p) m)) (polyCoeff K p m),
        K.add_assoc (polyCoeff K p m), ← K.add_assoc (K.mul (K.inv a) (polyCoeff K (polyDeriv K p) m)),
        K.add_neg, K.zero_add]

private theorem delta_actXSub_inj_of_ne_zero (K : FieldChar0) (a : K.Carrier) (ha : a ≠ K.zero) :
    HNeg1ZeroAt (deltaMod K) a := by
  intro u hu
  refine Quot.inductionOn u (fun p hu => ?_) hu
  have hiter0 : ∀ (n : Nat) (q : Poly K),
      actXSub (deltaMod K) a (polyMk K q) = (deltaMod K).zero →
      polyMk K q = polyMk K (polyScale K (Nat.rec K.one (fun _ acc => K.mul (K.inv a) acc) n)
                                       (deltaIterX K n q)) := by
    intro n
    induction n with
    | zero =>
      intro q _
      apply Quot.sound
      intro m; rw [polyCoeff_scale]; exact (K.one_mul _).symm
    | succ n' ih =>
      intro q hq
      have hq' : polyMk K q = polyMk K (polyScale K (K.inv a) (polyNeg K (polyDeriv K q))) := by
        have hrel := polyMk_exact K hq
        apply Quot.sound
        intro m
        have hm := hrel m
        rw [polyCoeff_add, polyCoeff_neg, polyCoeff_neg, polyCoeff_scale] at hm
        have heq := (f_sub_eq_zero_iff K _ _).mp hm
        have hmul := congrArg (K.mul (K.inv a)) heq
        rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv a ha, K.one_mul] at hmul
        rw [polyCoeff_scale, polyCoeff_neg]
        exact hmul.symm
      have hstep : actXSub (deltaMod K) a (polyMk K (polyNeg K (polyDeriv K q))) = (deltaMod K).zero := by
        have hcomm : (deltaMod K).actX (actXSub (deltaMod K) a (polyMk K q)) =
                     actXSub (deltaMod K) a ((deltaMod K).actX (polyMk K q)) := by
          apply Quot.sound
          intro m
          rw [polyCoeff_neg, polyDeriv_add K _ _ m, polyCoeff_add, f_neg_add_distrib,
              polyCoeff_add, polyCoeff_neg, polyCoeff_neg, polyDeriv_neg K _ m,
              polyCoeff_neg, polyDeriv_neg K _ m, polyCoeff_neg, polyDeriv_scale K a q m,
              polyCoeff_scale, polyCoeff_scale, polyCoeff_neg, f_mul_neg]
        change actXSub (deltaMod K) a ((deltaMod K).actX (polyMk K q)) = (deltaMod K).zero
        rw [← hcomm, hq]
        apply Quot.sound
        intro m
        change polyCoeff K (polyNeg K (polyDeriv K [])) m = K.zero
        rw [polyCoeff_neg, polyCoeff_deriv]
        change K.neg (K.mul (fieldOfNat K (m + 1)) K.zero) = K.zero
        rw [f_mul_zero, f_neg_zero]
      have ihq := ih (polyNeg K (polyDeriv K q)) hstep
      have hiter : deltaIterX K n' (polyNeg K (polyDeriv K q)) = deltaIterX K (n' + 1) q := by
        clear hq hq' hstep ih ihq
        induction n' with
        | zero => rfl
        | succ k ihk =>
          change polyNeg K (polyDeriv K (deltaIterX K k (polyNeg K (polyDeriv K q)))) =
                 polyNeg K (polyDeriv K (deltaIterX K (k + 1) q))
          rw [ihk]
      rw [hiter] at ihq
      have hsc : (deltaMod K).smul (K.inv a) (polyMk K (polyNeg K (polyDeriv K q))) =
                 (deltaMod K).smul (K.inv a)
                   (polyMk K (polyScale K (Nat.rec K.one (fun _ acc => K.mul (K.inv a) acc) n')
                                        (deltaIterX K (n' + 1) q))) :=
        congrArg ((deltaMod K).smul (K.inv a)) ihq
      refine hq'.trans (hsc.trans ?_)
      apply Quot.sound
      intro m
      rw [polyCoeff_scale, polyCoeff_scale, polyCoeff_scale, K.mul_assoc]
  have hfinal := hiter0 p.length p hu
  rw [deltaIterX_nil K p] at hfinal
  refine hfinal.trans ?_
  apply Quot.sound
  intro m
  rw [polyCoeff_scale]; change K.mul _ K.zero = K.zero; rw [f_mul_zero]

private theorem part1_delta_module (K : FieldChar0) :
    ∃ M : WeylMod K,
      (∃ v : M.Carrier, v ≠ M.zero) ∧
      IsFinitelyGenerated M ∧
      (∀ p : K.Carrier, H0ZeroAt M p) ∧
      ¬ HNeg1ZeroAt M K.zero ∧
      (∀ p : K.Carrier, p ≠ K.zero → DerivedFiberZeroAt M p) := by
  refine ⟨deltaMod K, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨polyMk K [K.one], fun h => ?_⟩
    have h0 := polyMk_exact K h 0
    exact K.one_ne_zero h0
  · refine ⟨1, fun _ => polyMk K [K.one], fun v => ?_⟩
    refine Quot.inductionOn v fun p => ?_
    induction p with
    | nil => exact InWeylSubmod.zero
    | cons c cs ih =>
      have hsplit : polyMk K (c :: cs) =
          (deltaMod K).add ((deltaMod K).smul c (polyMk K [K.one]))
            ((deltaMod K).actD (polyMk K cs)) := by
        apply Quot.sound
        intro n
        cases n with
        | zero =>
          rw [polyCoeff_add, polyCoeff_scale]
          change c = K.add (K.mul c K.one) K.zero
          rw [f_mul_one, f_add_zero]
        | succ n' =>
          rw [polyCoeff_add, polyCoeff_scale]
          change polyCoeff K cs n' = K.add (K.mul c K.zero) (polyCoeff K cs n')
          rw [f_mul_zero, K.zero_add]
      change InWeylSubmod (deltaMod K) (fun x => ∃ i : Fin 1, (fun _ => polyMk K [K.one]) i = x) (polyMk K (c :: cs))
      rw [hsplit]
      exact InWeylSubmod.add (InWeylSubmod.smul c (InWeylSubmod.gen ⟨0, rfl⟩)) (InWeylSubmod.actD ih)
  · intro a v
    refine Quot.inductionOn v fun p => ?_
    match K.decEq a K.zero with
    | isTrue ha =>
      subst ha
      refine ⟨polyMk K (polyInteg K p), ?_⟩
      dsimp only [actXSub]
      have h0 : (deltaMod K).neg ((deltaMod K).smul K.zero (polyMk K (polyInteg K p))) = (deltaMod K).zero := by
        apply Quot.sound
        intro m
        rw [polyCoeff_neg, polyCoeff_scale, f_zero_mul, f_neg_zero]; rfl
      rw [h0, (deltaMod K).add_comm, (deltaMod K).zero_add]
      exact delta_actX_integ K p
    | isFalse ha =>
      refine ⟨polyMk K (deltaNeumann K a p.length p), ?_⟩
      rw [delta_actXSub_neumann K a ha p.length p, deltaIterX_nil K p]
      apply Quot.sound
      intro m
      rw [polyCoeff_add, polyCoeff_neg, polyCoeff_scale]
      change K.add (polyCoeff K p m) (K.neg (K.mul _ K.zero)) = polyCoeff K p m
      rw [f_mul_zero, f_neg_zero, f_add_zero]
  · intro hinj
    have h1 : actXSub (deltaMod K) K.zero (polyMk K [K.one]) = (deltaMod K).zero := by
      apply Quot.sound
      intro m
      rw [polyCoeff_add, polyCoeff_neg, polyCoeff_neg, polyCoeff_scale, f_zero_mul, f_neg_zero]
      rw [polyCoeff_deriv]
      have hc : polyCoeff K [K.one] (m + 1) = K.zero := rfl
      rw [hc, f_mul_zero, f_neg_zero, K.zero_add]
      rfl
    have h0 := polyMk_exact K (hinj _ h1) 0
    exact K.one_ne_zero h0
  · intro a ha
    refine ⟨delta_actXSub_inj_of_ne_zero K a ha, fun v => ?_⟩
    refine Quot.inductionOn v fun p => ?_
    refine ⟨polyMk K (deltaNeumann K a p.length p), ?_⟩
    rw [delta_actXSub_neumann K a ha p.length p, deltaIterX_nil K p]
    apply Quot.sound
    intro m
    rw [polyCoeff_add, polyCoeff_neg, polyCoeff_scale]
    change K.add (polyCoeff K p m) (K.neg (K.mul _ K.zero)) = polyCoeff K p m
    rw [f_mul_zero, f_neg_zero, f_add_zero]

/-! ## Section 4: Part 3a (Derived Point-Fiber Nakayama for Finite-Rank Connections) -/

private theorem fracEq_refl (K : FieldChar0) (u : Frac K) : fracEq K u u := polyEq_refl K _

private theorem fracEq_symm (K : FieldChar0) {u v : Frac K} (h : fracEq K u v) : fracEq K v u :=
  polyEq_symm K h

private theorem fracEq_trans (K : FieldChar0) {u v w : Frac K}
    (hv : PolyNonZero K v.2) (h1 : fracEq K u v) (h2 : fracEq K v w) :
    fracEq K u w := by
  apply polyMul_cancel_right K hv
  have hA : PolyEq K (polyMul K (polyMul K u.1 w.2) v.2) (polyMul K (polyMul K u.1 v.2) w.2) :=
    polyEq_trans K (polyMul_assoc K u.1 w.2 v.2)
      (polyEq_trans K (polyMul_congr_right K u.1 (polyMul_comm K w.2 v.2))
        (polyEq_symm K (polyMul_assoc K u.1 v.2 w.2)))
  have hB : PolyEq K (polyMul K (polyMul K u.1 v.2) w.2) (polyMul K (polyMul K v.1 u.2) w.2) :=
    polyMul_congr_left K h1 w.2
  have hC : PolyEq K (polyMul K (polyMul K v.1 u.2) w.2) (polyMul K (polyMul K v.1 w.2) u.2) :=
    polyEq_trans K (polyMul_assoc K v.1 u.2 w.2)
      (polyEq_trans K (polyMul_congr_right K v.1 (polyMul_comm K u.2 w.2))
        (polyEq_symm K (polyMul_assoc K v.1 w.2 u.2)))
  have hD : PolyEq K (polyMul K (polyMul K v.1 w.2) u.2) (polyMul K (polyMul K w.1 v.2) u.2) :=
    polyMul_congr_left K h2 u.2
  have hE : PolyEq K (polyMul K (polyMul K w.1 v.2) u.2) (polyMul K (polyMul K w.1 u.2) v.2) :=
    polyEq_trans K (polyMul_assoc K w.1 v.2 u.2)
      (polyEq_trans K (polyMul_congr_right K w.1 (polyMul_comm K v.2 u.2))
        (polyEq_symm K (polyMul_assoc K w.1 u.2 v.2)))
  exact polyEq_trans K hA (polyEq_trans K hB (polyEq_trans K hC (polyEq_trans K hD hE)))

private def HasDenomPow (K : FieldChar0) (D : Poly K) (u : Frac K) : Prop :=
  ∃ (k : Nat) (num : Poly K), fracEq K u (num, polyPow K D k)

private theorem hasDenomPow_congr (K : FieldChar0) (D : Poly K) {u v : Frac K}
    (hv : PolyNonZero K v.2) (huv : fracEq K u v) (h : HasDenomPow K D v) :
    HasDenomPow K D u := by
  rcases h with ⟨k, num, hnum⟩
  exact ⟨k, num, fracEq_trans K hv huv hnum⟩

private theorem hasDenomPow_zero (K : FieldChar0) (D : Poly K) :
    HasDenomPow K D (fracZero K) :=
  ⟨0, [], polyEq_refl K _⟩

private theorem hasDenomPow_add (K : FieldChar0) (D : Poly K) (hD : PolyNonZero K D)
    {u v : Frac K} (hu : HasDenomPow K D u) (hv : HasDenomPow K D v) :
    HasDenomPow K D (fracAdd K u v) := by
  rcases hu with ⟨ku, nu, hnu⟩
  rcases hv with ⟨kv, nv, hnv⟩
  refine ⟨ku + kv, polyAdd K (polyMul K nu (polyPow K D kv)) (polyMul K nv (polyPow K D ku)), ?_⟩
  have hpow := polyPow_add K D ku kv
  have h1 : PolyEq K (polyMul K (polyAdd K (polyMul K u.1 v.2) (polyMul K v.1 u.2))
                       (polyPow K D (ku + kv)))
                     (polyAdd K (polyMul K (polyMul K u.1 v.2) (polyMul K (polyPow K D ku) (polyPow K D kv)))
                                (polyMul K (polyMul K v.1 u.2) (polyMul K (polyPow K D ku) (polyPow K D kv)))) :=
    polyEq_trans K (polyMul_congr_right K _ hpow) (polyMul_right_distrib K _ _ _)
  have hL1 : PolyEq K (polyMul K (polyMul K u.1 v.2) (polyMul K (polyPow K D ku) (polyPow K D kv)))
                      (polyMul K (polyMul K nu (polyPow K D kv)) (polyMul K u.2 v.2)) := by
    have t1 : PolyEq K (polyMul K (polyMul K u.1 v.2) (polyMul K (polyPow K D ku) (polyPow K D kv)))
                       (polyMul K (polyMul K u.1 (polyPow K D ku)) (polyMul K v.2 (polyPow K D kv))) :=
      polyEq_trans K (polyMul_assoc K u.1 v.2 _)
        (polyEq_trans K (polyMul_congr_right K u.1
          (polyEq_trans K (polyEq_symm K (polyMul_assoc K v.2 _ _))
            (polyEq_trans K (polyMul_congr_left K (polyMul_comm K v.2 _) _)
              (polyMul_assoc K _ v.2 _))))
          (polyEq_symm K (polyMul_assoc K u.1 _ _)))
    have t2 := polyMul_congr_left K hnu (polyMul K v.2 (polyPow K D kv))
    have t3 : PolyEq K (polyMul K (polyMul K nu u.2) (polyMul K v.2 (polyPow K D kv)))
                       (polyMul K (polyMul K nu (polyPow K D kv)) (polyMul K u.2 v.2)) :=
      polyEq_trans K (polyMul_assoc K nu u.2 _)
        (polyEq_trans K (polyMul_congr_right K nu
          (polyEq_trans K (polyMul_comm K u.2 _)
            (polyEq_trans K (polyMul_assoc K v.2 _ u.2)
              (polyEq_trans K (polyMul_comm K v.2 _)
                (polyEq_trans K (polyMul_assoc K _ u.2 v.2) (polyEq_refl K _))))))
          (polyEq_symm K (polyMul_assoc K nu _ _)))
    exact polyEq_trans K t1 (polyEq_trans K t2 t3)
  have hL2 : PolyEq K (polyMul K (polyMul K v.1 u.2) (polyMul K (polyPow K D ku) (polyPow K D kv)))
                      (polyMul K (polyMul K nv (polyPow K D ku)) (polyMul K u.2 v.2)) := by
    have t1 : PolyEq K (polyMul K (polyMul K v.1 u.2) (polyMul K (polyPow K D ku) (polyPow K D kv)))
                       (polyMul K (polyMul K v.1 (polyPow K D kv)) (polyMul K u.2 (polyPow K D ku))) :=
      polyEq_trans K (polyMul_assoc K v.1 u.2 _)
        (polyEq_trans K (polyMul_congr_right K v.1
          (polyEq_trans K (polyMul_congr_right K u.2 (polyMul_comm K _ _))
            (polyEq_trans K (polyEq_symm K (polyMul_assoc K u.2 _ _))
              (polyEq_trans K (polyMul_congr_left K (polyMul_comm K u.2 _) _)
                (polyMul_assoc K _ u.2 _)))))
          (polyEq_symm K (polyMul_assoc K v.1 _ _)))
    have t2 := polyMul_congr_left K hnv (polyMul K u.2 (polyPow K D ku))
    have t3 : PolyEq K (polyMul K (polyMul K nv v.2) (polyMul K u.2 (polyPow K D ku)))
                       (polyMul K (polyMul K nv (polyPow K D ku)) (polyMul K u.2 v.2)) :=
      polyEq_trans K (polyMul_assoc K nv v.2 _)
        (polyEq_trans K (polyMul_congr_right K nv
          (polyEq_trans K (polyMul_comm K v.2 _)
            (polyEq_trans K (polyMul_assoc K u.2 _ v.2)
              (polyEq_trans K (polyMul_congr_right K u.2 (polyMul_comm K _ v.2))
                (polyEq_trans K (polyEq_symm K (polyMul_assoc K u.2 v.2 _))
                  (polyMul_comm K _ _))))))
          (polyEq_symm K (polyMul_assoc K nv _ _)))
    exact polyEq_trans K t1 (polyEq_trans K t2 t3)
  have _ := hD
  exact polyEq_trans K h1 (polyEq_trans K (polyAdd_congr K hL1 hL2)
    (polyEq_symm K (polyMul_right_distrib K _ _ _)))

private theorem hasDenomPow_neg (K : FieldChar0) (D : Poly K) {u : Frac K}
    (hu : HasDenomPow K D u) : HasDenomPow K D (fracNeg K u) := by
  rcases hu with ⟨k, nu, hnu⟩
  refine ⟨k, polyNeg K nu, ?_⟩
  exact polyEq_trans K (polyMul_neg_left K u.1 _)
    (polyEq_trans K (polyNeg_congr K hnu) (polyEq_symm K (polyMul_neg_left K nu u.2)))

private theorem hasDenomPow_smul (K : FieldChar0) (D : Poly K) (a : K.Carrier) {u : Frac K}
    (hu : HasDenomPow K D u) : HasDenomPow K D (fracSmul K a u) := by
  rcases hu with ⟨k, nu, hnu⟩
  refine ⟨k, polyScale K a nu, ?_⟩
  exact polyEq_trans K (polyMul_scale_left K a u.1 _)
    (polyEq_trans K (polyScale_congr K a hnu) (polyEq_symm K (polyMul_scale_left K a nu u.2)))

private theorem hasDenomPow_mulX (K : FieldChar0) (D : Poly K) {u : Frac K}
    (hu : HasDenomPow K D u) : HasDenomPow K D (fracMulX K u) := by
  rcases hu with ⟨k, nu, hnu⟩
  refine ⟨k, K.zero :: nu, ?_⟩
  refine polyEq_trans K (polyMul_cons_zero_left K u.1 _)
    (polyEq_trans K ?_ (polyEq_symm K (polyMul_cons_zero_left K nu u.2)))
  intro n; cases n with | zero => rfl | succ n' => exact hnu n'

private theorem hasDenomPow_mul (K : FieldChar0) (D : Poly K) {u v : Frac K}
    (hu : HasDenomPow K D u) (hv : HasDenomPow K D v) :
    HasDenomPow K D (fracMul K u v) := by
  rcases hu with ⟨ku, nu, hnu⟩
  rcases hv with ⟨kv, nv, hnv⟩
  refine ⟨ku + kv, polyMul K nu nv, ?_⟩
  have h1 := polyMul_congr_right K (polyMul K u.1 v.1) (polyPow_add K D ku kv)
  have h2 : PolyEq K (polyMul K (polyMul K u.1 v.1) (polyMul K (polyPow K D ku) (polyPow K D kv)))
                     (polyMul K (polyMul K u.1 (polyPow K D ku)) (polyMul K v.1 (polyPow K D kv))) :=
    polyEq_trans K (polyMul_assoc K u.1 v.1 _)
      (polyEq_trans K (polyMul_congr_right K u.1
        (polyEq_trans K (polyEq_symm K (polyMul_assoc K v.1 _ _))
          (polyEq_trans K (polyMul_congr_left K (polyMul_comm K v.1 _) _)
            (polyMul_assoc K _ v.1 _))))
        (polyEq_symm K (polyMul_assoc K u.1 _ _)))
  have h3 := polyMul_congr K hnu hnv
  have h4 : PolyEq K (polyMul K (polyMul K nu u.2) (polyMul K nv v.2))
                     (polyMul K (polyMul K nu nv) (polyMul K u.2 v.2)) :=
    polyEq_trans K (polyMul_assoc K nu u.2 _)
      (polyEq_trans K (polyMul_congr_right K nu
        (polyEq_trans K (polyEq_symm K (polyMul_assoc K u.2 nv v.2))
          (polyEq_trans K (polyMul_congr_left K (polyMul_comm K u.2 nv) v.2)
            (polyMul_assoc K nv u.2 v.2))))
        (polyEq_symm K (polyMul_assoc K nu nv _)))
  exact polyEq_trans K h1 (polyEq_trans K h2 (polyEq_trans K h3 h4))

private theorem fracDeriv_congr (K : FieldChar0) {u v : Frac K}
    (hu2 : PolyNonZero K u.2) (hv2 : PolyNonZero K v.2) (h : fracEq K u v) :
    fracEq K (fracDeriv K u) (fracDeriv K v) := by
  have hd := polyDeriv_congr K h
  have hd1 := polyEq_trans K (polyEq_symm K (polyDeriv_mul K u.1 v.2))
                (polyEq_trans K hd (polyDeriv_mul K v.1 u.2))
  -- Multiply hd1 by u.2 * v.2:
  -- u.1' * v.2^2 * u.2 + u.1 * v.2' * u.2 * v.2 = v.1' * u.2^2 * v.2 + v.1 * u.2' * u.2 * v.2
  -- Using u.1 * v.2 = v.1 * u.2:
  -- u.1 * v.2' * u.2 * v.2 = v.1 * u.2 * v.2' * u.2 = v.1 * v.2' * u.2^2
  -- v.1 * u.2' * u.2 * v.2 = u.1 * v.2 * u.2' * v.2 = u.1 * u.2' * v.2^2
  -- Rearranging gives (u.1' * u.2 - u.1 * u.2') * v.2^2 = (v.1' * v.2 - v.1 * v.2') * u.2^2.
  -- Prove directly via coefficientwise ring identity on the 4-term sum!
  have hmul_uv := polyMul_congr_left K hd1 (polyMul K u.2 v.2)
  have hL : PolyEq K (polyMul K (polyAdd K (polyMul K (polyDeriv K u.1) v.2)
                                          (polyMul K u.1 (polyDeriv K v.2)))
                                (polyMul K u.2 v.2))
                     (polyAdd K (polyMul K (polyMul K (polyDeriv K u.1) u.2) (polyMul K v.2 v.2))
                                (polyMul K (polyMul K v.1 (polyDeriv K v.2)) (polyMul K u.2 u.2))) := by
    refine polyEq_trans K (polyMul_right_distrib K _ _ _) (polyAdd_congr K ?_ ?_)
    · exact polyEq_trans K (polyMul_assoc K (polyDeriv K u.1) v.2 _)
        (polyEq_trans K (polyMul_congr_right K (polyDeriv K u.1)
          (polyEq_trans K (polyEq_symm K (polyMul_assoc K v.2 u.2 v.2))
            (polyEq_trans K (polyMul_congr_left K (polyMul_comm K v.2 u.2) v.2)
              (polyMul_assoc K u.2 v.2 v.2))))
          (polyEq_symm K (polyMul_assoc K (polyDeriv K u.1) u.2 _)))
    · have t1 : PolyEq K (polyMul K (polyMul K u.1 (polyDeriv K v.2)) (polyMul K u.2 v.2))
                         (polyMul K (polyMul K u.1 v.2) (polyMul K (polyDeriv K v.2) u.2)) :=
        polyEq_trans K (polyMul_assoc K u.1 (polyDeriv K v.2) _)
          (polyEq_trans K (polyMul_congr_right K u.1
            (polyEq_trans K (polyMul_congr_right K _ (polyMul_comm K u.2 v.2))
              (polyEq_trans K (polyEq_symm K (polyMul_assoc K _ v.2 u.2))
                (polyEq_trans K (polyMul_congr_left K (polyMul_comm K _ v.2) u.2)
                  (polyMul_assoc K v.2 _ u.2)))))
            (polyEq_symm K (polyMul_assoc K u.1 v.2 _)))
      have t2 := polyMul_congr_left K h (polyMul K (polyDeriv K v.2) u.2)
      have t3 : PolyEq K (polyMul K (polyMul K v.1 u.2) (polyMul K (polyDeriv K v.2) u.2))
                         (polyMul K (polyMul K v.1 (polyDeriv K v.2)) (polyMul K u.2 u.2)) :=
        polyEq_trans K (polyMul_assoc K v.1 u.2 _)
          (polyEq_trans K (polyMul_congr_right K v.1
            (polyEq_trans K (polyEq_symm K (polyMul_assoc K u.2 _ u.2))
              (polyEq_trans K (polyMul_congr_left K (polyMul_comm K u.2 _) u.2)
                (polyMul_assoc K _ u.2 u.2))))
            (polyEq_symm K (polyMul_assoc K v.1 _ _)))
      exact polyEq_trans K t1 (polyEq_trans K t2 t3)
  have hR : PolyEq K (polyMul K (polyAdd K (polyMul K (polyDeriv K v.1) u.2)
                                          (polyMul K v.1 (polyDeriv K u.2)))
                                (polyMul K u.2 v.2))
                     (polyAdd K (polyMul K (polyMul K (polyDeriv K v.1) v.2) (polyMul K u.2 u.2))
                                (polyMul K (polyMul K u.1 (polyDeriv K u.2)) (polyMul K v.2 v.2))) := by
    refine polyEq_trans K (polyMul_right_distrib K _ _ _) (polyAdd_congr K ?_ ?_)
    · exact polyEq_trans K (polyMul_assoc K (polyDeriv K v.1) u.2 _)
        (polyEq_trans K (polyMul_congr_right K (polyDeriv K v.1)
          (polyEq_trans K (polyMul_congr_right K u.2 (polyMul_comm K u.2 v.2))
            (polyEq_trans K (polyEq_symm K (polyMul_assoc K u.2 v.2 u.2))
              (polyEq_trans K (polyMul_congr_left K (polyMul_comm K u.2 v.2) u.2)
                (polyMul_assoc K v.2 u.2 u.2)))))
          (polyEq_symm K (polyMul_assoc K (polyDeriv K v.1) v.2 _)))
    · have t1 : PolyEq K (polyMul K (polyMul K v.1 (polyDeriv K u.2)) (polyMul K u.2 v.2))
                         (polyMul K (polyMul K v.1 u.2) (polyMul K (polyDeriv K u.2) v.2)) :=
        polyEq_trans K (polyMul_assoc K v.1 (polyDeriv K u.2) _)
          (polyEq_trans K (polyMul_congr_right K v.1
            (polyEq_trans K (polyEq_symm K (polyMul_assoc K _ u.2 v.2))
              (polyEq_trans K (polyMul_congr_left K (polyMul_comm K _ u.2) v.2)
                (polyMul_assoc K u.2 _ v.2))))
            (polyEq_symm K (polyMul_assoc K v.1 u.2 _)))
      have t2 := polyMul_congr_left K (polyEq_symm K h) (polyMul K (polyDeriv K u.2) v.2)
      have t3 : PolyEq K (polyMul K (polyMul K u.1 v.2) (polyMul K (polyDeriv K u.2) v.2))
                         (polyMul K (polyMul K u.1 (polyDeriv K u.2)) (polyMul K v.2 v.2)) :=
        polyEq_trans K (polyMul_assoc K u.1 v.2 _)
          (polyEq_trans K (polyMul_congr_right K u.1
            (polyEq_trans K (polyEq_symm K (polyMul_assoc K v.2 _ v.2))
              (polyEq_trans K (polyMul_congr_left K (polyMul_comm K v.2 _) v.2)
                (polyMul_assoc K _ v.2 v.2))))
            (polyEq_symm K (polyMul_assoc K u.1 _ _)))
      exact polyEq_trans K t1 (polyEq_trans K t2 t3)
  have hsum := polyEq_trans K (polyEq_symm K hL) (polyEq_trans K hmul_uv hR)
  have _ := hu2; have _ := hv2
  intro n
  change polyCoeff K (polyMul K (polyAdd K (polyMul K (polyDeriv K u.1) u.2)
                                           (polyNeg K (polyMul K u.1 (polyDeriv K u.2))))
                                (polyMul K v.2 v.2)) n =
         polyCoeff K (polyMul K (polyAdd K (polyMul K (polyDeriv K v.1) v.2)
                                           (polyNeg K (polyMul K v.1 (polyDeriv K v.2))))
                                (polyMul K u.2 u.2)) n
  rw [polyMul_right_distrib K _ _ _ n, polyCoeff_add, polyMul_neg_left K _ _ n, polyCoeff_neg,
      polyMul_right_distrib K _ _ _ n, polyCoeff_add, polyMul_neg_left K _ _ n, polyCoeff_neg]
  have hn := hsum n
  rw [polyCoeff_add, polyCoeff_add] at hn
  -- a + d = c + b -> a - b = c - d
  let A := polyCoeff K (polyMul K (polyMul K (polyDeriv K u.1) u.2) (polyMul K v.2 v.2)) n
  let B := polyCoeff K (polyMul K (polyMul K u.1 (polyDeriv K u.2)) (polyMul K v.2 v.2)) n
  let C := polyCoeff K (polyMul K (polyMul K (polyDeriv K v.1) v.2) (polyMul K u.2 u.2)) n
  let E := polyCoeff K (polyMul K (polyMul K v.1 (polyDeriv K v.2)) (polyMul K u.2 u.2)) n
  change K.add A E = K.add C B at hn
  change K.add A (K.neg B) = K.add C (K.neg E)
  have hR2 : K.add (K.add C B) (K.add (K.neg B) (K.neg E)) = K.add C (K.neg E) := by
    rw [K.add_assoc C B, ← K.add_assoc B (K.neg B), K.add_neg, K.zero_add]
  have hL2 : K.add (K.add A E) (K.add (K.neg B) (K.neg E)) = K.add A (K.neg B) := by
    rw [f_add_four K A E (K.neg B) (K.neg E), K.add_neg, f_add_zero]
  exact hL2.symm.trans ((congrArg (fun x => K.add x (K.add (K.neg B) (K.neg E))) hn).trans hR2)

private theorem hasDenomPow_deriv (K : FieldChar0) (D : Poly K) (hD : PolyNonZero K D)
    {u : Frac K} (hu2 : PolyNonZero K u.2) (hu : HasDenomPow K D u) :
    HasDenomPow K D (fracDeriv K u) := by
  rcases hu with ⟨k, nu, hnu⟩
  have hDk := polyPow_nonzero K hD k
  have hd := fracDeriv_congr K hu2 hDk hnu
  refine ⟨k + k, (fracDeriv K (nu, polyPow K D k)).1, ?_⟩
  have hden : PolyEq K (polyMul K (polyPow K D k) (polyPow K D k)) (polyPow K D (k + k)) :=
    polyEq_symm K (polyPow_add K D k k)
  refine fracEq_trans K (polyMul_nonzero K hDk hDk) hd ?_
  exact polyMul_congr_right K _ (polyEq_symm K hden)

private theorem hasDenomPow_sum (K : FieldChar0) (D : Poly K) (hD : PolyNonZero K D) :
    ∀ (d : Nat) (f : Fin d → Frac K),
      (∀ j, HasDenomPow K D (f j)) →
      HasDenomPow K D (fracSum K d f)
  | 0, _, _ => hasDenomPow_zero K D
  | d + 1, f, hf =>
    hasDenomPow_add K D hD (hf 0) (hasDenomPow_sum K D hD d (fun j => f j.succ) (fun j => hf j.succ))

private def finProdPoly (K : FieldChar0) : ∀ (n : Nat), (Fin n → Poly K) → Poly K
  | 0, _ => [K.one]
  | n + 1, f => polyMul K (f 0) (finProdPoly K n (fun j => f j.succ))

private theorem finProdPoly_nonzero (K : FieldChar0) :
    ∀ (n : Nat) (f : Fin n → Poly K),
      (∀ i, PolyNonZero K (f i)) → PolyNonZero K (finProdPoly K n f)
  | 0, _, _ => ⟨0, K.one_ne_zero⟩
  | n + 1, f, hf =>
    polyMul_nonzero K (hf 0) (finProdPoly_nonzero K n (fun j => f j.succ) (fun j => hf j.succ))

private theorem finProdPoly_divides (K : FieldChar0) :
    ∀ (n : Nat) (f : Fin n → Poly K) (i : Fin n),
      ∃ q : Poly K, PolyEq K (finProdPoly K n f) (polyMul K (f i) q)
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · exact ⟨finProdPoly K n (fun j => f j.succ), polyEq_refl K _⟩
    · intro j
      rcases finProdPoly_divides K n (fun k => f k.succ) j with ⟨q, hq⟩
      refine ⟨polyMul K (f 0) q, ?_⟩
      change PolyEq K (polyMul K (f 0) (finProdPoly K n (fun k => f k.succ)))
                      (polyMul K (f j.succ) (polyMul K (f 0) q))
      exact polyEq_trans K (polyMul_congr_right K (f 0) hq)
        (polyEq_trans K (polyEq_symm K (polyMul_assoc K (f 0) (f j.succ) q))
          (polyEq_trans K (polyMul_congr_left K (polyMul_comm K (f 0) (f j.succ)) q)
            (polyMul_assoc K (f j.succ) (f 0) q)))

private theorem hasDenomPow_of_divides (K : FieldChar0) (D : Poly K) (u : Frac K)
    (q : Poly K) (hdiv : PolyEq K D (polyMul K u.2 q)) :
    HasDenomPow K D u := by
  refine ⟨1, polyMul K u.1 q, ?_⟩
  change PolyEq K (polyMul K u.1 (polyMul K D [K.one])) (polyMul K (polyMul K u.1 q) u.2)
  exact polyEq_trans K (polyMul_congr_right K u.1 (polyEq_trans K (polyMul_one_right K D) hdiv))
    (polyEq_trans K (polyMul_congr_right K u.1 (polyMul_comm K u.2 q))
      (polyEq_symm K (polyMul_assoc K u.1 q u.2)))

private theorem fracSum_den_nonzero (K : FieldChar0) :
    ∀ (d : Nat) (f : Fin d → Frac K),
      (∀ j, PolyNonZero K (f j).2) → PolyNonZero K (fracSum K d f).2
  | 0, _, _ => ⟨0, K.one_ne_zero⟩
  | d + 1, f, hf =>
    polyMul_nonzero K (hf 0) (fracSum_den_nonzero K d (fun j => f j.succ) (fun j => hf j.succ))

private theorem part3a_derived_nakayama (K : FieldChar0) (M : WeylMod K) (d : Nat)
    (hfg : IsFinitelyGenerated M) (hc : HasRatFunConnection M d) :
    d = 0 ∧ ∀ v : M.Carrier, v = M.zero := by
  cases d with
  | zero =>
    refine ⟨rfl, fun v => hc.coord_inj v M.zero (fun i => Fin.elim0 i)⟩
  | succ d' =>
    exfalso
    rcases hfg with ⟨r, g, hgen⟩
    let D_gen : Poly K :=
      finProdPoly K r (fun s => finProdPoly K (d' + 1) (fun i => (hc.coord (g s) i).1.2))
    let D_conn : Poly K :=
      finProdPoly K (d' + 1) (fun i => finProdPoly K (d' + 1) (fun j => (hc.conn i j).1.2))
    let D : Poly K := polyMul K D_gen D_conn
    have hD_gen_nz : PolyNonZero K D_gen :=
      finProdPoly_nonzero K r _ (fun s => finProdPoly_nonzero K (d' + 1) _ (fun i => (hc.coord (g s) i).2))
    have hD_conn_nz : PolyNonZero K D_conn :=
      finProdPoly_nonzero K (d' + 1) _ (fun i => finProdPoly_nonzero K (d' + 1) _ (fun j => (hc.conn i j).2))
    have hD_nz : PolyNonZero K D := polyMul_nonzero K hD_gen_nz hD_conn_nz
    have hconn_den : ∀ i j, HasDenomPow K D (hc.conn i j).1 := by
      intro i j
      rcases finProdPoly_divides K (d' + 1) (fun i => finProdPoly K (d' + 1) (fun j => (hc.conn i j).1.2)) i with ⟨q1, hq1⟩
      rcases finProdPoly_divides K (d' + 1) (fun j => (hc.conn i j).1.2) j with ⟨q2, hq2⟩
      apply hasDenomPow_of_divides K D (hc.conn i j).1 (polyMul K D_gen (polyMul K q2 q1))
      have hc1 : PolyEq K D_conn (polyMul K (hc.conn i j).1.2 (polyMul K q2 q1)) :=
        polyEq_trans K hq1 (polyEq_trans K (polyMul_congr_left K hq2 q1) (polyMul_assoc K _ q2 q1))
      exact polyEq_trans K (polyMul_congr_right K D_gen hc1)
        (polyEq_trans K (polyEq_symm K (polyMul_assoc K D_gen _ _))
          (polyEq_trans K (polyMul_congr_left K (polyMul_comm K D_gen _) _)
            (polyMul_assoc K _ D_gen _)))
    have hgen_den : ∀ s i, HasDenomPow K D (hc.coord (g s) i).1 := by
      intro s i
      rcases finProdPoly_divides K r (fun s => finProdPoly K (d' + 1) (fun i => (hc.coord (g s) i).1.2)) s with ⟨q1, hq1⟩
      rcases finProdPoly_divides K (d' + 1) (fun i => (hc.coord (g s) i).1.2) i with ⟨q2, hq2⟩
      apply hasDenomPow_of_divides K D (hc.coord (g s) i).1 (polyMul K (polyMul K q2 q1) D_conn)
      have hg1 : PolyEq K D_gen (polyMul K (hc.coord (g s) i).1.2 (polyMul K q2 q1)) :=
        polyEq_trans K hq1 (polyEq_trans K (polyMul_congr_left K hq2 q1) (polyMul_assoc K _ q2 q1))
      exact polyEq_trans K (polyMul_congr_left K hg1 D_conn) (polyMul_assoc K _ _ D_conn)
    have hall : ∀ v : M.Carrier, ∀ i : Fin (d' + 1), HasDenomPow K D (hc.coord v i).1 := by
      intro v
      induction hgen v with
      | gen hs =>
        rcases hs with ⟨s, rfl⟩
        exact hgen_den s
      | zero =>
        intro i
        have h1 : PolyNonZero K (fracZero K).2 := ⟨0, K.one_ne_zero⟩
        exact hasDenomPow_congr K D h1 (hc.coord_zero i) (hasDenomPow_zero K D)
      | add _ _ ihu ihw =>
        rename_i u w _ _
        intro i
        exact hasDenomPow_congr K D (polyMul_nonzero K (hc.coord u i).2 (hc.coord w i).2)
          (hc.coord_add u w i) (hasDenomPow_add K D hD_nz (ihu i) (ihw i))
      | neg _ ihu =>
        rename_i u _
        intro i
        exact hasDenomPow_congr K D (v := fracNeg K (hc.coord u i).1) (hc.coord u i).2 (hc.coord_neg u i) (hasDenomPow_neg K D (ihu i))
      | smul a _ ihu =>
        rename_i u _
        intro i
        exact hasDenomPow_congr K D (v := fracSmul K a (hc.coord u i).1) (hc.coord u i).2 (hc.coord_smul a u i)
          (hasDenomPow_smul K D a (ihu i))
      | actX _ ihu =>
        rename_i u _
        intro i
        exact hasDenomPow_congr K D (v := fracMulX K (hc.coord u i).1) (hc.coord u i).2 (hc.coord_actX u i)
          (hasDenomPow_mulX K D (ihu i))
      | actD _ ihu =>
        rename_i u _
        intro i
        have hderiv_nz := polyMul_nonzero K (hc.coord u i).2 (hc.coord u i).2
        have hsum_nz := fracSum_den_nonzero K (d' + 1)
          (fun j => fracMul K (hc.conn i j).1 (hc.coord u j).1)
          (fun j => polyMul_nonzero K (hc.conn i j).2 (hc.coord u j).2)
        have hadd_den := hasDenomPow_add K D hD_nz
          (hasDenomPow_deriv K D hD_nz (hc.coord u i).2 (ihu i))
          (hasDenomPow_sum K D hD_nz (d' + 1) _ (fun j => hasDenomPow_mul K D (hconn_den i j) (ihu j)))
        exact hasDenomPow_congr K D (polyMul_nonzero K hderiv_nz hsum_nz) (hc.coord_actD u i) hadd_den
    rcases poly_exists_nonroot K D hD_nz with ⟨p, hp⟩
    have hxsub_nz : PolyNonZero K (polyXSub K p) := ⟨1, K.one_ne_zero⟩
    let targetPair : RatFunPair K := ⟨([K.one], polyXSub K p), hxsub_nz⟩
    rcases hc.coord_surj (fun _ => targetPair) with ⟨v0, hv0⟩
    have hden0 := hasDenomPow_congr K D (hc.coord v0 ⟨0, Nat.zero_lt_succ d'⟩).2
      (fracEq_symm K (hv0 ⟨0, Nat.zero_lt_succ d'⟩)) (hall v0 ⟨0, Nat.zero_lt_succ d'⟩)
    rcases hden0 with ⟨k, num, hnum⟩
    have hev := polyEval_congr K hnum p
    rw [polyEval_mul, polyEval_mul, polyEval_xSub, K.add_neg, f_mul_zero] at hev
    have hone : polyEval K [K.one] p = K.one := by
      change K.add K.one (K.mul p K.zero) = K.one
      rw [f_mul_zero, f_add_zero]
    rw [hone, K.one_mul] at hev
    exact polyEval_pow_ne_zero K D k p hp hev

/-! ## Section 5: Part 2 — Rational Function Weyl Module K(x) -/

private def ratPairRel (K : FieldChar0) (u v : RatFunPair K) : Prop :=
  fracEq K u.1 v.1

private def RatFunQ (K : FieldChar0) : Type := Quot (ratPairRel K)

private def ratQMk (K : FieldChar0) (p q : Poly K) (hq : PolyNonZero K q) : RatFunQ K :=
  Quot.mk (ratPairRel K) ⟨(p, q), hq⟩

private theorem ratQMk_exact (K : FieldChar0) {u v : RatFunPair K}
    (h : Quot.mk (ratPairRel K) u = Quot.mk (ratPairRel K) v) : fracEq K u.1 v.1 := by
  let P : RatFunQ K → Prop :=
    Quot.lift (fun w => fracEq K u.1 w.1) (fun w1 w2 hw =>
      propext ⟨fun h1 => fracEq_trans K w1.2 h1 hw,
               fun h2 => fracEq_trans K w2.2 h2 (fracEq_symm K hw)⟩)
  have hu : P (Quot.mk (ratPairRel K) u) := fracEq_refl K u.1
  rw [h] at hu
  exact hu

private theorem fracAdd_congr_left (K : FieldChar0) {u1 u2 : Frac K} (v : Frac K)
    (hu : fracEq K u1 u2) : fracEq K (fracAdd K u1 v) (fracAdd K u2 v) := by
  refine polyEq_trans K (polyMul_right_distrib K _ _ _)
    (polyEq_trans K (polyAdd_congr K ?_ ?_) (polyEq_symm K (polyMul_right_distrib K _ _ _)))
  · have t1 : PolyEq K (polyMul K (polyMul K u1.1 v.2) (polyMul K u2.2 v.2))
                       (polyMul K (polyMul K u1.1 u2.2) (polyMul K v.2 v.2)) :=
      polyEq_trans K (polyMul_assoc K u1.1 v.2 _)
        (polyEq_trans K (polyMul_congr_right K u1.1
          (polyEq_trans K (polyEq_symm K (polyMul_assoc K v.2 u2.2 v.2))
            (polyEq_trans K (polyMul_congr_left K (polyMul_comm K v.2 u2.2) v.2)
              (polyMul_assoc K u2.2 v.2 v.2))))
          (polyEq_symm K (polyMul_assoc K u1.1 u2.2 _)))
    have t2 := polyMul_congr_left K hu (polyMul K v.2 v.2)
    have t3 : PolyEq K (polyMul K (polyMul K u2.1 u1.2) (polyMul K v.2 v.2))
                       (polyMul K (polyMul K u2.1 v.2) (polyMul K u1.2 v.2)) :=
      polyEq_trans K (polyMul_assoc K u2.1 u1.2 _)
        (polyEq_trans K (polyMul_congr_right K u2.1
          (polyEq_trans K (polyEq_symm K (polyMul_assoc K u1.2 v.2 v.2))
            (polyEq_trans K (polyMul_congr_left K (polyMul_comm K u1.2 v.2) v.2)
              (polyMul_assoc K v.2 u1.2 v.2))))
          (polyEq_symm K (polyMul_assoc K u2.1 v.2 _)))
    exact polyEq_trans K t1 (polyEq_trans K t2 t3)
  · exact polyEq_trans K (polyMul_assoc K v.1 u1.2 _)
      (polyEq_trans K (polyMul_congr_right K v.1
        (polyEq_trans K (polyEq_symm K (polyMul_assoc K u1.2 u2.2 v.2))
          (polyEq_trans K (polyMul_congr_left K (polyMul_comm K u1.2 u2.2) v.2)
            (polyMul_assoc K u2.2 u1.2 v.2))))
        (polyEq_symm K (polyMul_assoc K v.1 u2.2 _)))

private theorem fracAdd_comm (K : FieldChar0) (u v : Frac K) :
    fracEq K (fracAdd K u v) (fracAdd K v u) :=
  polyEq_trans K (polyMul_congr K (polyAdd_comm K _ _) (polyMul_comm K v.2 u.2)) (polyEq_refl K _)

private theorem fracAdd_congr_right (K : FieldChar0) (u : Frac K) {v1 v2 : Frac K}
    (hu2 : PolyNonZero K u.2) (hv1 : PolyNonZero K v1.2) (hv2 : PolyNonZero K v2.2)
    (hv : fracEq K v1 v2) : fracEq K (fracAdd K u v1) (fracAdd K u v2) :=
  fracEq_trans K (polyMul_nonzero K hv1 hu2) (fracAdd_comm K u v1)
    (fracEq_trans K (polyMul_nonzero K hv2 hu2) (fracAdd_congr_left K u hv) (fracAdd_comm K v2 u))

private def ratQAdd (K : FieldChar0) : RatFunQ K → RatFunQ K → RatFunQ K :=
  Quot.lift
    (fun u => Quot.lift
      (fun v => ratQMk K (fracAdd K u.1 v.1).1 (fracAdd K u.1 v.1).2 (polyMul_nonzero K u.2 v.2))
      (fun v1 v2 hv => Quot.sound (fracAdd_congr_right K u.1 u.2 v1.2 v2.2 hv)))
    (fun _ _ hu => funext fun q => Quot.inductionOn q fun v =>
      Quot.sound (fracAdd_congr_left K v.1 hu))

private def ratQNeg (K : FieldChar0) : RatFunQ K → RatFunQ K :=
  Quot.lift
    (fun u => ratQMk K (polyNeg K u.1.1) u.1.2 u.2)
    (fun u1 u2 hu => Quot.sound
      (polyEq_trans K (polyMul_neg_left K u1.1.1 u2.1.2)
        (polyEq_trans K (polyNeg_congr K hu) (polyEq_symm K (polyMul_neg_left K u2.1.1 u1.1.2)))))

private def ratQSmul (K : FieldChar0) (a : K.Carrier) : RatFunQ K → RatFunQ K :=
  Quot.lift
    (fun u => ratQMk K (polyScale K a u.1.1) u.1.2 u.2)
    (fun u1 u2 hu => Quot.sound
      (polyEq_trans K (polyMul_scale_left K a u1.1.1 u2.1.2)
        (polyEq_trans K (polyScale_congr K a hu) (polyEq_symm K (polyMul_scale_left K a u2.1.1 u1.1.2)))))

private def ratQActX (K : FieldChar0) : RatFunQ K → RatFunQ K :=
  Quot.lift
    (fun u => ratQMk K (K.zero :: u.1.1) u.1.2 u.2)
    (fun u1 u2 hu => Quot.sound
      (polyEq_trans K (polyMul_cons_zero_left K u1.1.1 u2.1.2)
        (polyEq_trans K (fun n => by cases n with | zero => rfl | succ n' => exact hu n')
          (polyEq_symm K (polyMul_cons_zero_left K u2.1.1 u1.1.2)))))

private def ratQActD (K : FieldChar0) : RatFunQ K → RatFunQ K :=
  Quot.lift
    (fun u => ratQMk K (fracDeriv K u.1).1 (fracDeriv K u.1).2 (polyMul_nonzero K u.2 u.2))
    (fun u1 u2 hu => Quot.sound (fracDeriv_congr K u1.2 u2.2 hu))

private def ratFunWeylMod (K : FieldChar0) : WeylMod K where
  Carrier := RatFunQ K
  zero := ratQMk K [] [K.one] ⟨0, K.one_ne_zero⟩
  add := ratQAdd K
  neg := ratQNeg K
  smul := ratQSmul K
  add_assoc a b c := Quot.inductionOn a fun u => Quot.inductionOn b fun v =>
    Quot.inductionOn c fun w => Quot.sound <| by
      -- ((u1*v2 + v1*u2)*w2 + w1*(u2*v2)) * (u2*(v2*w2))
      -- = (u1*(v2*w2) + (v1*w2 + w1*v2)*u2) * ((u2*v2)*w2)
      have hnum : PolyEq K (polyAdd K (polyMul K (polyAdd K (polyMul K u.1.1 v.1.2) (polyMul K v.1.1 u.1.2)) w.1.2)
                                      (polyMul K w.1.1 (polyMul K u.1.2 v.1.2)))
                           (polyAdd K (polyMul K u.1.1 (polyMul K v.1.2 w.1.2))
                                      (polyMul K (polyAdd K (polyMul K v.1.1 w.1.2) (polyMul K w.1.1 v.1.2)) u.1.2)) := by
        refine polyEq_trans K (polyEq_trans K (polyAdd_congr K (polyMul_right_distrib K _ _ _) (polyEq_refl K _))
                 (polyAdd_assoc K _ _ _))
          (polyEq_trans K ?_ (polyEq_symm K (polyAdd_congr K (polyEq_refl K _) (polyMul_right_distrib K _ _ _))))
        refine polyAdd_congr K (polyMul_assoc K u.1.1 v.1.2 w.1.2) (polyAdd_congr K ?_ ?_)
        · exact polyEq_trans K (polyMul_assoc K v.1.1 u.1.2 w.1.2)
            (polyEq_trans K (polyMul_congr_right K v.1.1 (polyMul_comm K u.1.2 w.1.2))
              (polyEq_symm K (polyMul_assoc K v.1.1 w.1.2 u.1.2)))
        · exact polyEq_trans K (polyMul_congr_right K w.1.1 (polyMul_comm K u.1.2 v.1.2))
            (polyEq_symm K (polyMul_assoc K w.1.1 v.1.2 u.1.2))
      exact polyMul_congr K hnum (polyEq_symm K (polyMul_assoc K u.1.2 v.1.2 w.1.2))
  add_comm a b := Quot.inductionOn a fun u => Quot.inductionOn b fun v =>
    Quot.sound (fracAdd_comm K u.1 v.1)
  zero_add a := Quot.inductionOn a fun u => Quot.sound <| by
    have hnum : PolyEq K (polyAdd K (polyMul K [] u.1.2) (polyMul K u.1.1 [K.one])) u.1.1 :=
      polyEq_trans K (polyAdd_zero_left K _) (polyMul_one_right K u.1.1)
    exact polyMul_congr K hnum (polyEq_symm K (polyMul_one_left K u.1.2))
  add_neg a := Quot.inductionOn a fun u => Quot.sound <| by
    have hnum : PolyEq K (polyAdd K (polyMul K u.1.1 u.1.2) (polyMul K (polyNeg K u.1.1) u.1.2)) [] :=
      polyEq_trans K (polyAdd_congr K (polyEq_refl K _) (polyMul_neg_left K u.1.1 u.1.2))
        (polyAdd_neg K (polyMul K u.1.1 u.1.2))
    exact polyEq_trans K (polyMul_one_right K _) hnum
  smul_add c a b := Quot.inductionOn a fun u => Quot.inductionOn b fun v => Quot.sound <| by
    have hnum : PolyEq K (polyScale K c (polyAdd K (polyMul K u.1.1 v.1.2) (polyMul K v.1.1 u.1.2)))
                         (polyAdd K (polyMul K (polyScale K c u.1.1) v.1.2)
                                    (polyMul K (polyScale K c v.1.1) u.1.2)) := by
      intro n
      rw [polyCoeff_scale, polyCoeff_add, K.left_distrib, polyCoeff_add,
          polyMul_scale_left K c u.1.1 v.1.2 n, polyMul_scale_left K c v.1.1 u.1.2 n,
          polyCoeff_scale, polyCoeff_scale]
    exact polyMul_congr_left K hnum _
  add_smul c d a := Quot.inductionOn a fun u => Quot.sound <| by
    have hL : PolyEq K (polyMul K (polyScale K (K.add c d) u.1.1) (polyMul K u.1.2 u.1.2))
                       (polyMul K (polyAdd K (polyScale K c u.1.1) (polyScale K d u.1.1)) (polyMul K u.1.2 u.1.2)) :=
      polyMul_congr_left K (fun n => by
        rw [polyCoeff_scale, polyCoeff_add, polyCoeff_scale, polyCoeff_scale, f_right_distrib]) _
    have hR : PolyEq K (polyMul K (polyAdd K (polyMul K (polyScale K c u.1.1) u.1.2)
                                             (polyMul K (polyScale K d u.1.1) u.1.2)) u.1.2)
                       (polyMul K (polyAdd K (polyScale K c u.1.1) (polyScale K d u.1.1)) (polyMul K u.1.2 u.1.2)) :=
      polyEq_trans K (polyMul_congr_left K (polyEq_symm K (polyMul_right_distrib K _ _ u.1.2)) u.1.2)
        (polyMul_assoc K _ u.1.2 u.1.2)
    exact polyEq_trans K hL (polyEq_symm K hR)
  mul_smul c d a := Quot.inductionOn a fun u => Quot.sound <| by
    exact polyMul_congr_left K (fun n => by
      rw [polyCoeff_scale, polyCoeff_scale, polyCoeff_scale, K.mul_assoc]) u.1.2
  one_smul a := Quot.inductionOn a fun u => Quot.sound <| by
    exact polyMul_congr_left K (fun n => by rw [polyCoeff_scale, K.one_mul]) u.1.2
  actX := ratQActX K
  actX_add a b := Quot.inductionOn a fun u => Quot.inductionOn b fun v => Quot.sound <| by
    have hnum : PolyEq K (K.zero :: polyAdd K (polyMul K u.1.1 v.1.2) (polyMul K v.1.1 u.1.2))
                         (polyAdd K (polyMul K (K.zero :: u.1.1) v.1.2)
                                    (polyMul K (K.zero :: v.1.1) u.1.2)) := by
      refine polyEq_trans K (fun n => by
        cases n with
        | zero =>
          change K.zero = polyCoeff K (polyAdd K (K.zero :: polyMul K u.1.1 v.1.2) (K.zero :: polyMul K v.1.1 u.1.2)) 0
          rw [polyCoeff_add]; exact (K.zero_add K.zero).symm
        | succ n' =>
          change polyCoeff K (polyAdd K (polyMul K u.1.1 v.1.2) (polyMul K v.1.1 u.1.2)) n' =
                 polyCoeff K (polyAdd K (K.zero :: polyMul K u.1.1 v.1.2) (K.zero :: polyMul K v.1.1 u.1.2)) (n' + 1)
          rw [polyCoeff_add, polyCoeff_add]; rfl) ?_
      exact polyAdd_congr K (polyEq_symm K (polyMul_cons_zero_left K u.1.1 v.1.2))
                            (polyEq_symm K (polyMul_cons_zero_left K v.1.1 u.1.2))
    exact polyMul_congr_left K hnum _
  actX_smul c a := Quot.inductionOn a fun u => Quot.sound <| by
    exact polyMul_congr_left K (fun n => by
      cases n with
      | zero =>
        change K.zero = polyCoeff K (polyScale K c (K.zero :: u.1.1)) 0
        rw [polyCoeff_scale]; exact (f_mul_zero K c).symm
      | succ n' =>
        change polyCoeff K (polyScale K c u.1.1) n' = polyCoeff K (polyScale K c (K.zero :: u.1.1)) (n' + 1)
        rw [polyCoeff_scale, polyCoeff_scale]; rfl) u.1.2
  actD := ratQActD K
  actD_add a b := Quot.inductionOn a fun u => Quot.inductionOn b fun v => Quot.sound <| by
    -- Simplify both sides by cancelling common factor u.2 * v.2? Direct polynomial expansion:
    -- LHS num = ((u1*v2 + v1*u2)' * (u2*v2) - (u1*v2 + v1*u2) * (u2*v2)')
    --         = (u1'*u2 - u1*u2') * v2^2 + (v1'*v2 - v1*v2') * u2^2
    -- LHS den = (u2*v2)^2, RHS den = u2^2 * v2^2.
    have hden : PolyEq K (polyMul K (polyMul K u.1.2 v.1.2) (polyMul K u.1.2 v.1.2))
                         (polyMul K (polyMul K u.1.2 u.1.2) (polyMul K v.1.2 v.1.2)) :=
      polyEq_trans K (polyMul_assoc K u.1.2 v.1.2 _)
        (polyEq_trans K (polyMul_congr_right K u.1.2
          (polyEq_trans K (polyEq_symm K (polyMul_assoc K v.1.2 u.1.2 v.1.2))
            (polyEq_trans K (polyMul_congr_left K (polyMul_comm K v.1.2 u.1.2) v.1.2)
              (polyMul_assoc K u.1.2 v.1.2 v.1.2))))
          (polyEq_symm K (polyMul_assoc K u.1.2 u.1.2 _)))
    have hnum : PolyEq K (fracDeriv K (fracAdd K u.1 v.1)).1
                         (fracAdd K (fracDeriv K u.1) (fracDeriv K v.1)).1 := by
      have hd1 := polyEq_trans K (polyDeriv_add K (polyMul K u.1.1 v.1.2) (polyMul K v.1.1 u.1.2))
        (polyAdd_congr K (polyDeriv_mul K u.1.1 v.1.2) (polyDeriv_mul K v.1.1 u.1.2))
      have hd2 := polyDeriv_mul K u.1.2 v.1.2
      have hterm1 : PolyEq K (polyMul K (polyDeriv K (polyAdd K (polyMul K u.1.1 v.1.2) (polyMul K v.1.1 u.1.2)))
                                        (polyMul K u.1.2 v.1.2))
                             (polyAdd K (polyAdd K (polyMul K (polyMul K (polyDeriv K u.1.1) u.1.2) (polyMul K v.1.2 v.1.2))
                                                   (polyMul K (polyMul K u.1.1 (polyDeriv K v.1.2)) (polyMul K u.1.2 v.1.2)))
                                        (polyAdd K (polyMul K (polyMul K (polyDeriv K v.1.1) v.1.2) (polyMul K u.1.2 u.1.2))
                                                   (polyMul K (polyMul K v.1.1 (polyDeriv K u.1.2)) (polyMul K u.1.2 v.1.2)))) := by
        refine polyEq_trans K (polyMul_congr_left K hd1 _)
          (polyEq_trans K (polyMul_right_distrib K _ _ _)
            (polyAdd_congr K
              (polyEq_trans K (polyMul_right_distrib K _ _ _) (polyAdd_congr K ?_ (polyEq_refl K _)))
              (polyEq_trans K (polyMul_right_distrib K _ _ _) (polyAdd_congr K ?_ (polyEq_refl K _)))))
        · exact polyEq_trans K (polyMul_assoc K (polyDeriv K u.1.1) v.1.2 _)
            (polyEq_trans K (polyMul_congr_right K (polyDeriv K u.1.1)
              (polyEq_trans K (polyEq_symm K (polyMul_assoc K v.1.2 u.1.2 v.1.2))
                (polyEq_trans K (polyMul_congr_left K (polyMul_comm K v.1.2 u.1.2) v.1.2)
                  (polyMul_assoc K u.1.2 v.1.2 v.1.2))))
              (polyEq_symm K (polyMul_assoc K (polyDeriv K u.1.1) u.1.2 _)))
        · exact polyEq_trans K (polyMul_assoc K (polyDeriv K v.1.1) u.1.2 _)
            (polyEq_trans K (polyMul_congr_right K (polyDeriv K v.1.1)
              (polyEq_trans K (polyMul_congr_right K u.1.2 (polyMul_comm K u.1.2 v.1.2))
                (polyEq_trans K (polyEq_symm K (polyMul_assoc K u.1.2 v.1.2 u.1.2))
                  (polyEq_trans K (polyMul_congr_left K (polyMul_comm K u.1.2 v.1.2) u.1.2)
                    (polyMul_assoc K v.1.2 u.1.2 u.1.2)))))
              (polyEq_symm K (polyMul_assoc K (polyDeriv K v.1.1) v.1.2 _)))
      have hterm2 : PolyEq K (polyMul K (polyAdd K (polyMul K u.1.1 v.1.2) (polyMul K v.1.1 u.1.2))
                                        (polyDeriv K (polyMul K u.1.2 v.1.2)))
                             (polyAdd K (polyAdd K (polyMul K (polyMul K u.1.1 (polyDeriv K u.1.2)) (polyMul K v.1.2 v.1.2))
                                                   (polyMul K (polyMul K u.1.1 (polyDeriv K v.1.2)) (polyMul K u.1.2 v.1.2)))
                                        (polyAdd K (polyMul K (polyMul K v.1.1 (polyDeriv K u.1.2)) (polyMul K u.1.2 v.1.2))
                                                   (polyMul K (polyMul K v.1.1 (polyDeriv K v.1.2)) (polyMul K u.1.2 u.1.2)))) := by
        refine polyEq_trans K (polyMul_congr_right K _ hd2)
          (polyEq_trans K (polyMul_right_distrib K _ _ _)
            (polyAdd_congr K
              (polyEq_trans K (polyMul_left_distrib K _ _ _) (polyAdd_congr K ?_ ?_))
              (polyEq_trans K (polyMul_left_distrib K _ _ _) (polyAdd_congr K ?_ ?_))))
        · exact polyEq_trans K (polyMul_assoc K u.1.1 v.1.2 _)
            (polyEq_trans K (polyMul_congr_right K u.1.1
              (polyEq_trans K (polyEq_symm K (polyMul_assoc K v.1.2 _ v.1.2))
                (polyEq_trans K (polyMul_congr_left K (polyMul_comm K v.1.2 _) v.1.2)
                  (polyMul_assoc K _ v.1.2 v.1.2))))
              (polyEq_symm K (polyMul_assoc K u.1.1 _ _)))
        · exact polyEq_trans K (polyMul_assoc K u.1.1 v.1.2 _)
            (polyEq_trans K (polyMul_congr_right K u.1.1
              (polyEq_trans K (polyMul_congr_right K v.1.2 (polyMul_comm K u.1.2 _))
                (polyEq_trans K (polyEq_symm K (polyMul_assoc K v.1.2 _ u.1.2))
                  (polyEq_trans K (polyMul_congr_left K (polyMul_comm K v.1.2 _) u.1.2)
                    (polyEq_trans K (polyMul_assoc K _ v.1.2 u.1.2)
                      (polyMul_congr_right K _ (polyMul_comm K v.1.2 u.1.2)))))))
              (polyEq_symm K (polyMul_assoc K u.1.1 _ _)))
        · exact polyEq_trans K (polyMul_assoc K v.1.1 u.1.2 _)
            (polyEq_trans K (polyMul_congr_right K v.1.1
              (polyEq_trans K (polyEq_symm K (polyMul_assoc K u.1.2 _ v.1.2))
                (polyEq_trans K (polyMul_congr_left K (polyMul_comm K u.1.2 _) v.1.2)
                  (polyMul_assoc K _ u.1.2 v.1.2))))
              (polyEq_symm K (polyMul_assoc K v.1.1 _ _)))
        · exact polyEq_trans K (polyMul_assoc K v.1.1 u.1.2 _)
            (polyEq_trans K (polyMul_congr_right K v.1.1
              (polyEq_trans K (polyMul_congr_right K u.1.2 (polyMul_comm K u.1.2 _))
                (polyEq_trans K (polyEq_symm K (polyMul_assoc K u.1.2 _ u.1.2))
                  (polyEq_trans K (polyMul_congr_left K (polyMul_comm K u.1.2 _) u.1.2)
                    (polyMul_assoc K _ u.1.2 u.1.2)))))
              (polyEq_symm K (polyMul_assoc K v.1.1 _ _)))
      intro n
      change polyCoeff K (polyAdd K (polyMul K (polyDeriv K (polyAdd K (polyMul K u.1.1 v.1.2) (polyMul K v.1.1 u.1.2)))
                                               (polyMul K u.1.2 v.1.2))
                                    (polyNeg K (polyMul K (polyAdd K (polyMul K u.1.1 v.1.2) (polyMul K v.1.1 u.1.2))
                                                          (polyDeriv K (polyMul K u.1.2 v.1.2))))) n =
             polyCoeff K (polyAdd K (polyMul K (polyAdd K (polyMul K (polyDeriv K u.1.1) u.1.2)
                                                          (polyNeg K (polyMul K u.1.1 (polyDeriv K u.1.2))))
                                               (polyMul K v.1.2 v.1.2))
                                    (polyMul K (polyAdd K (polyMul K (polyDeriv K v.1.1) v.1.2)
                                                          (polyNeg K (polyMul K v.1.1 (polyDeriv K v.1.2))))
                                               (polyMul K u.1.2 u.1.2))) n
      rw [polyCoeff_add, polyCoeff_neg, hterm1 n, hterm2 n]
      repeat rw [polyCoeff_add]
      rw [polyMul_right_distrib K _ _ _ n, polyMul_right_distrib K _ _ _ n,
          polyCoeff_add, polyCoeff_add, polyMul_neg_left K _ _ n,
          polyMul_neg_left K _ _ n, polyCoeff_neg, polyCoeff_neg]
      repeat rw [f_neg_add_distrib]
      -- Cancel the two cross terms (u1*v2'*u2*v2) and (v1*u2'*u2*v2)
      let a1 := polyCoeff K (polyMul K (polyMul K (polyDeriv K u.1.1) u.1.2) (polyMul K v.1.2 v.1.2)) n
      let c1 := polyCoeff K (polyMul K (polyMul K u.1.1 (polyDeriv K v.1.2)) (polyMul K u.1.2 v.1.2)) n
      let b1 := polyCoeff K (polyMul K (polyMul K (polyDeriv K v.1.1) v.1.2) (polyMul K u.1.2 u.1.2)) n
      let c2 := polyCoeff K (polyMul K (polyMul K v.1.1 (polyDeriv K u.1.2)) (polyMul K u.1.2 v.1.2)) n
      let a2 := polyCoeff K (polyMul K (polyMul K u.1.1 (polyDeriv K u.1.2)) (polyMul K v.1.2 v.1.2)) n
      let b2 := polyCoeff K (polyMul K (polyMul K v.1.1 (polyDeriv K v.1.2)) (polyMul K u.1.2 u.1.2)) n
      change K.add (K.add (K.add a1 c1) (K.add b1 c2))
                   (K.add (K.add (K.neg a2) (K.neg c1)) (K.add (K.neg c2) (K.neg b2))) =
             K.add (K.add a1 (K.neg a2)) (K.add b1 (K.neg b2))
      rw [f_add_four, f_add_four K a1 c1 (K.neg a2) (K.neg c1), K.add_neg, f_add_zero]
      rw [f_add_four K b1 c2 (K.neg c2) (K.neg b2), K.add_comm c2 (K.neg b2),
          f_add_four K b1 (K.neg c2) (K.neg b2) c2, f_neg_add, f_add_zero]
    exact polyMul_congr K hnum (polyEq_symm K hden)
  actD_smul c a := Quot.inductionOn a fun u => Quot.sound <| by
    have hnum : PolyEq K (fracDeriv K (fracSmul K c u.1)).1 (polyScale K c (fracDeriv K u.1).1) := by
      refine polyEq_trans K (polyAdd_congr K
        (polyEq_trans K (polyMul_congr_left K (polyDeriv_scale K c u.1.1) u.1.2)
          (polyMul_scale_left K c _ u.1.2))
        (polyNeg_congr K (polyMul_scale_left K c u.1.1 (polyDeriv K u.1.2)))) ?_
      intro n
      dsimp only [fracDeriv]
      rw [polyCoeff_add, polyCoeff_scale, polyCoeff_neg, polyCoeff_scale,
          polyCoeff_scale, polyCoeff_add, polyCoeff_neg, K.left_distrib, f_mul_neg]
    exact polyMul_congr_left K hnum _
  weyl_comm a := Quot.inductionOn a fun u => Quot.sound <| by
    -- (x*u1/u2)' - x*(u1/u2)' = ((u1 + x*u1')*u2 - x*u1*u2')/u2^2 - (x*(u1'*u2 - u1*u2'))/u2^2
    -- = (u1 * u2) / u2^2 = u1 / u2.
    have hnum : PolyEq K (polyAdd K (polyMul K (fracDeriv K (fracMulX K u.1)).1 (polyMul K u.1.2 u.1.2))
                                    (polyMul K (polyNeg K (K.zero :: (fracDeriv K u.1).1)) (polyMul K u.1.2 u.1.2)))
                         (polyMul K (polyMul K u.1.1 u.1.2) (polyMul K u.1.2 u.1.2)) := by
      refine polyEq_trans K (polyEq_symm K (polyMul_right_distrib K _ _ _)) (polyMul_congr_left K ?_ _)
      have h1 : PolyEq K (polyMul K (polyDeriv K (K.zero :: u.1.1)) u.1.2)
                         (polyAdd K (polyMul K u.1.1 u.1.2) (K.zero :: polyMul K (polyDeriv K u.1.1) u.1.2)) :=
        polyEq_trans K (polyMul_congr_left K (polyDeriv_cons_zero K u.1.1) u.1.2)
          (polyEq_trans K (polyMul_right_distrib K _ _ _)
            (polyAdd_congr K (polyEq_refl K _) (polyMul_cons_zero_left K _ _)))
      have h2 : PolyEq K (polyMul K (K.zero :: u.1.1) (polyDeriv K u.1.2))
                         (K.zero :: polyMul K u.1.1 (polyDeriv K u.1.2)) :=
        polyMul_cons_zero_left K u.1.1 _
      intro n
      change polyCoeff K (polyAdd K (polyAdd K (polyMul K (polyDeriv K (K.zero :: u.1.1)) u.1.2)
                                               (polyNeg K (polyMul K (K.zero :: u.1.1) (polyDeriv K u.1.2))))
                                    (polyNeg K (K.zero :: (fracDeriv K u.1).1))) n =
             polyCoeff K (polyMul K u.1.1 u.1.2) n
      rw [polyCoeff_add, polyCoeff_add, h1 n, polyCoeff_add, polyCoeff_neg, h2 n, polyCoeff_neg]
      cases n with
      | zero =>
        change K.add (K.add (K.add (polyCoeff K (polyMul K u.1.1 u.1.2) 0) K.zero) (K.neg K.zero)) (K.neg K.zero) =
               polyCoeff K (polyMul K u.1.1 u.1.2) 0
        rw [f_add_zero, f_neg_zero, f_add_zero, f_add_zero]
      | succ n' =>
        change K.add (K.add (K.add (polyCoeff K (polyMul K u.1.1 u.1.2) (n' + 1))
                                   (polyCoeff K (polyMul K (polyDeriv K u.1.1) u.1.2) n'))
                            (K.neg (polyCoeff K (polyMul K u.1.1 (polyDeriv K u.1.2)) n')))
                     (K.neg (polyCoeff K (polyAdd K (polyMul K (polyDeriv K u.1.1) u.1.2)
                                                    (polyNeg K (polyMul K u.1.1 (polyDeriv K u.1.2)))) n')) =
               polyCoeff K (polyMul K u.1.1 u.1.2) (n' + 1)
        rw [polyCoeff_add, polyCoeff_neg, K.add_assoc (polyCoeff K (polyMul K u.1.1 u.1.2) (n' + 1)),
            K.add_assoc (polyCoeff K (polyMul K u.1.1 u.1.2) (n' + 1)), K.add_neg, f_add_zero]
    have hL := polyMul_congr_left K hnum u.1.2
    have hR : PolyEq K (polyMul K (polyMul K (polyMul K u.1.1 u.1.2) (polyMul K u.1.2 u.1.2)) u.1.2)
                       (polyMul K u.1.1 (polyMul K (polyMul K u.1.2 u.1.2) (polyMul K u.1.2 u.1.2))) :=
      polyEq_trans K (polyMul_assoc K (polyMul K u.1.1 u.1.2) _ u.1.2)
        (polyEq_trans K (polyMul_assoc K u.1.1 u.1.2 _)
          (polyMul_congr_right K u.1.1
            (polyEq_trans K (polyEq_symm K (polyMul_assoc K u.1.2 _ u.1.2))
              (polyEq_trans K (polyMul_congr_left K (polyMul_comm K u.1.2 _) u.1.2)
                (polyMul_assoc K _ u.1.2 u.1.2)))))
    exact polyEq_trans K hL hR

private theorem ratFun_actXSub_eq_mul (K : FieldChar0) (p : K.Carrier) (u : RatFunPair K) :
    actXSub (ratFunWeylMod K) p (Quot.mk (ratPairRel K) u) =
    ratQMk K (polyMul K (polyXSub K p) u.1.1) u.1.2 u.2 := by
  apply Quot.sound
  have hnum : PolyEq K (polyAdd K (polyMul K (K.zero :: u.1.1) u.1.2)
                                  (polyMul K (polyNeg K (polyScale K p u.1.1)) u.1.2))
                       (polyMul K (polyMul K (polyXSub K p) u.1.1) u.1.2) := by
    refine polyEq_trans K (polyEq_symm K (polyMul_right_distrib K _ _ u.1.2))
      (polyMul_congr_left K ?_ u.1.2)
    intro n
    change polyCoeff K (polyAdd K (K.zero :: u.1.1) (polyNeg K (polyScale K p u.1.1))) n =
           polyCoeff K (polyAdd K (polyScale K (K.neg p) u.1.1) (K.zero :: polyMul K [K.one] u.1.1)) n
    rw [polyCoeff_add, polyCoeff_neg, polyCoeff_scale, polyCoeff_add, polyCoeff_scale,
        f_neg_mul, K.add_comm]
    congr 1
    cases n with
    | zero => rfl
    | succ n' => exact (polyMul_one_left K u.1.1 n').symm
  exact polyEq_trans K (polyMul_congr_left K hnum u.1.2) (polyMul_assoc K _ u.1.2 u.1.2)

private theorem part2_ratFun_module (K : FieldChar0) :
    ∃ M : WeylMod K,
      (∃ v : M.Carrier, v ≠ M.zero) ∧
      (∀ p : K.Carrier, DerivedFiberZeroAt M p) ∧
      ¬ IsFinitelyGenerated M := by
  refine ⟨ratFunWeylMod K, ?_, ?_, ?_⟩
  · refine ⟨ratQMk K [K.one] [K.one] ⟨0, K.one_ne_zero⟩, fun h => ?_⟩
    have h0 := ratQMk_exact K h 0
    have hl : polyCoeff K (polyMul K [K.one] [K.one]) 0 = K.one := by
      rw [polyMul_one_left K [K.one] 0]; rfl
    rw [hl] at h0
    exact K.one_ne_zero h0
  · intro p
    have hxsub_nz : PolyNonZero K (polyXSub K p) := ⟨1, K.one_ne_zero⟩
    constructor
    · intro v hv
      refine Quot.inductionOn v (fun u hv => ?_) hv
      rw [ratFun_actXSub_eq_mul] at hv
      have hrel := ratQMk_exact K hv
      apply Quot.sound
      have h0 : PolyEq K (polyMul K (polyXSub K p) u.1.1) [] :=
        polyEq_trans K (polyEq_symm K (polyMul_one_right K _)) hrel
      have hu0 : PolyEq K u.1.1 [] :=
        polyMul_cancel_right K hxsub_nz
          (polyEq_trans K (polyMul_comm K u.1.1 (polyXSub K p)) h0)
      exact polyEq_trans K (polyMul_one_right K u.1.1) hu0
    · intro v
      refine Quot.inductionOn v fun u => ?_
      refine ⟨ratQMk K u.1.1 (polyMul K (polyXSub K p) u.1.2) (polyMul_nonzero K hxsub_nz u.2), ?_⟩
      change actXSub (ratFunWeylMod K) p (Quot.mk (ratPairRel K) ⟨(u.1.1, polyMul K (polyXSub K p) u.1.2), _⟩) = _
      rw [ratFun_actXSub_eq_mul]
      apply Quot.sound
      exact polyEq_trans K (polyMul_assoc K (polyXSub K p) u.1.1 u.1.2)
        (polyEq_trans K (polyMul_congr_right K (polyXSub K p) (polyMul_comm K u.1.1 u.1.2))
          (polyEq_trans K (polyEq_symm K (polyMul_assoc K (polyXSub K p) u.1.2 u.1.1))
            (polyMul_comm K _ u.1.1)))
  · intro hfg
    rcases hfg with ⟨r, g, hgen⟩
    let HasDenQ (D : Poly K) : RatFunQ K → Prop :=
      Quot.lift (fun (u : RatFunPair K) => HasDenomPow K D u.1)
        (fun (u1 u2 : RatFunPair K) (hu : ratPairRel K u1 u2) => propext
          ⟨fun h1 => hasDenomPow_congr K D u1.2 (fracEq_symm K hu) h1,
           fun h2 => hasDenomPow_congr K D u2.2 hu h2⟩)
    exact False.elim (by
      have hgen_D : ∀ (m : Nat) (f : Fin m → RatFunQ K),
          ∃ D : Poly K, PolyNonZero K D ∧ ∀ i : Fin m, HasDenQ D (f i) := by
        intro m
        induction m with
        | zero => intro _; exact ⟨[K.one], ⟨0, K.one_ne_zero⟩, fun i => Fin.elim0 i⟩
        | succ m' ih =>
          intro f
          rcases ih (fun j => f j.succ) with ⟨D1, hD1, hf1⟩
          have ⟨u0, hu0⟩ : ∃ u0 : RatFunPair K, f 0 = Quot.mk (ratPairRel K) u0 :=
            Quot.inductionOn (f 0) fun u0 => ⟨u0, rfl⟩
          refine ⟨polyMul K u0.1.2 D1, polyMul_nonzero K u0.2 hD1, fun i => ?_⟩
          refine Fin.cases ?_ ?_ i
          · rw [hu0]; exact hasDenomPow_of_divides K (polyMul K u0.1.2 D1) u0.1 D1 (polyEq_refl K _)
          · intro j
            have hj := hf1 j
            refine Quot.inductionOn (f j.succ) (fun uj hj => ?_) hj
            rcases hj with ⟨k, num, hnum⟩
            refine ⟨k, polyMul K num (polyPow K u0.1.2 k), ?_⟩
            have hpow_mul : ∀ (A B : Poly K) (t : Nat),
                PolyEq K (polyPow K (polyMul K A B) t) (polyMul K (polyPow K A t) (polyPow K B t)) := by
              intro A B t
              induction t with
              | zero => exact polyEq_symm K (polyMul_one_left K [K.one])
              | succ t' iht =>
                refine polyEq_trans K (polyMul_congr_right K (polyMul K A B) iht) ?_
                exact polyEq_trans K (polyMul_assoc K A B _)
                  (polyEq_trans K (polyMul_congr_right K A
                    (polyEq_trans K (polyEq_symm K (polyMul_assoc K B _ _))
                      (polyEq_trans K (polyMul_congr_left K (polyMul_comm K B _) _)
                        (polyMul_assoc K _ B _))))
                    (polyEq_symm K (polyMul_assoc K A _ _)))
            have h1 := polyMul_congr_right K uj.1.1 (hpow_mul u0.1.2 D1 k)
            have h2 : PolyEq K (polyMul K uj.1.1 (polyMul K (polyPow K u0.1.2 k) (polyPow K D1 k)))
                               (polyMul K (polyMul K uj.1.1 (polyPow K D1 k)) (polyPow K u0.1.2 k)) :=
              polyEq_trans K (polyMul_congr_right K uj.1.1 (polyMul_comm K _ _))
                (polyEq_symm K (polyMul_assoc K uj.1.1 _ _))
            have h3 := polyMul_congr_left K hnum (polyPow K u0.1.2 k)
            have h4 : PolyEq K (polyMul K (polyMul K num uj.1.2) (polyPow K u0.1.2 k))
                               (polyMul K (polyMul K num (polyPow K u0.1.2 k)) uj.1.2) :=
              polyEq_trans K (polyMul_assoc K num uj.1.2 _)
                (polyEq_trans K (polyMul_congr_right K num (polyMul_comm K uj.1.2 _))
                  (polyEq_symm K (polyMul_assoc K num _ uj.1.2)))
            exact polyEq_trans K h1 (polyEq_trans K h2 (polyEq_trans K h3 h4))
      rcases hgen_D r g with ⟨D, hD_nz, hgD⟩
      have hadd : ∀ u w, HasDenQ D u → HasDenQ D w → HasDenQ D ((ratFunWeylMod K).add u w) :=
        fun u => Quot.inductionOn u fun _ w => Quot.inductionOn w fun _ hu hw =>
          hasDenomPow_add K D hD_nz hu hw
      have hneg : ∀ u, HasDenQ D u → HasDenQ D ((ratFunWeylMod K).neg u) :=
        fun u => Quot.inductionOn u fun _ hu => hasDenomPow_neg K D hu
      have hsmul : ∀ a u, HasDenQ D u → HasDenQ D ((ratFunWeylMod K).smul a u) :=
        fun a u => Quot.inductionOn u fun _ hu => hasDenomPow_smul K D a hu
      have hactX : ∀ u, HasDenQ D u → HasDenQ D ((ratFunWeylMod K).actX u) :=
        fun u => Quot.inductionOn u fun _ hu => hasDenomPow_mulX K D hu
      have hactD : ∀ u, HasDenQ D u → HasDenQ D ((ratFunWeylMod K).actD u) :=
        fun u => Quot.inductionOn u fun u0 hu => hasDenomPow_deriv K D hD_nz u0.2 hu
      have hall : ∀ v : RatFunQ K, HasDenQ D v := fun v =>
        InWeylSubmod.rec (motive := fun x _ => HasDenQ D x)
          (fun {_} ⟨i, hi⟩ => hi ▸ hgD i)
          (hasDenomPow_zero K D)
          (fun {u w} _ _ => hadd u w)
          (fun {u} _ => hneg u)
          (fun a {u} _ => hsmul a u)
          (fun {u} _ => hactX u)
          (fun {u} _ => hactD u)
          (hgen v)
      rcases poly_exists_nonroot K D hD_nz with ⟨p, hp⟩
      have hxsub_nz : PolyNonZero K (polyXSub K p) := ⟨1, K.one_ne_zero⟩
      rcases hall (ratQMk K [K.one] (polyXSub K p) hxsub_nz) with ⟨k, num, hnum⟩
      have hev := polyEval_congr K hnum p
      rw [polyEval_mul, polyEval_mul, polyEval_xSub, K.add_neg, f_mul_zero] at hev
      have hone : polyEval K [K.one] p = K.one := by
        change K.add K.one (K.mul p K.zero) = K.one
        rw [f_mul_zero, f_add_zero]
      rw [hone, K.one_mul] at hev
      exact polyEval_pow_ne_zero K D k p hp hev)

/-! ## Section 6: Part 3b (Torsion Detection), Part 3c (Smooth-Point H^0), Part 4 (Graded Nakayama) -/

private theorem part3b_torsion_detect (K : FieldChar0) (M : WeylMod K)
    (ps : List K.Carrier) (v : M.Carrier) (hv : v ≠ M.zero)
    (hann : actSplitPoly M ps v = M.zero) :
    ∃ p : K.Carrier, p ∈ ps ∧ ¬ HNeg1ZeroAt M p := by
  induction ps with
  | nil => exact absurd hann hv
  | cons p qs ih =>
    change actXSub M p (actSplitPoly M qs v) = M.zero at hann
    by_cases hq : actSplitPoly M qs v = M.zero
    · rcases ih hq with ⟨q, hqmem, hqker⟩
      exact ⟨q, List.mem_cons_of_mem p hqmem, hqker⟩
    · refine ⟨p, List.mem_cons_self, fun hinj => hq (hinj _ hann)⟩

private theorem part3c_smooth_h0 (K : FieldChar0) (D : Poly K) (d : Nat) (p : K.Carrier)
    (hd : 0 < d) (hDp : polyEval K D p ≠ K.zero) :
    ∃ target : LocFreeElem K d,
      ∀ u : LocFreeElem K d, ¬ LocFreeEq K D (locFreeMulXSub K p u) target := by
  refine ⟨fun _ => ([K.one], 0), fun u heq => ?_⟩
  have h0 := heq ⟨0, hd⟩
  have hev := polyEval_congr K h0 p
  dsimp only [locFreeMulXSub] at hev
  rw [polyEval_mul, polyEval_mul, polyEval_mul, polyEval_xSub, K.add_neg, f_zero_mul, f_zero_mul] at hev
  have hone : polyEval K [K.one] p = K.one := by
    change K.add K.one (K.mul p K.zero) = K.one
    rw [f_mul_zero, f_add_zero]
  rw [hone, K.one_mul] at hev
  exact polyEval_pow_ne_zero K D (u ⟨0, hd⟩).2 p hDp hev.symm

private theorem part4_graded_nakayama (K : FieldChar0) (M : WeylMod K) (F : ExhaustiveFilt M) :
    (∀ v : M.Carrier, v = M.zero) ↔ AssocGradedZero F := by
  constructor
  · intro hzero
    refine ⟨fun v _ => hzero v, fun k v _ => ?_⟩
    rw [hzero v]
    have h0 : ∀ m : Nat, F.mem m M.zero := by
      intro m
      induction m with
      | zero => exact F.zero_mem
      | succ m' ih => exact F.mono m' M.zero ih
    exact h0 k
  · rintro ⟨h0, hstep⟩ v
    rcases F.exhaustive v with ⟨k, hk⟩
    have hdown : ∀ m : Nat, F.mem m v → v = M.zero := by
      intro m
      induction m with
      | zero => exact h0 v
      | succ m' ih => intro hm; exact ih (hstep m' v hm)
    exact hdown k hk

/-! ## Section 7: Part 5 — Non-Vacuity Witness (Constructive Field Q via Rat) -/

private def ratField : FieldChar0 where
  Carrier := Rat
  decEq := inferInstance
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  inv := (·⁻¹)
  one_ne_zero := by decide
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg := Rat.add_neg_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  mul_inv := Rat.mul_inv_cancel
  inv_zero := Rat.inv_zero
  nat_ne_zero n hn := by
    have hrec : ∀ m : Nat, Nat.rec (0 : Rat) (fun _ acc => acc + 1) m = (m : Rat) := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ih =>
        change Nat.rec (0 : Rat) (fun _ acc => acc + 1) m' + 1 = ((m' + 1 : Nat) : Rat)
        rw [ih, Rat.natCast_add]; rfl
    rw [hrec n]
    intro h0
    have hnum : ((n : Rat)).num = (0 : Rat).num := congrArg Rat.num h0
    change (n : Int) = 0 at hnum
    omega

/-! ## Section 8: Final Assembly of OMA.solution -/

theorem OMA.solution : type_of% @OMA.S_mo_324688.main := by
  refine ⟨part1_delta_module, part2_ratFun_module,
          ⟨part3a_derived_nakayama, part3b_torsion_detect, part3c_smooth_h0⟩,
          part4_graded_nakayama, ⟨ratField⟩⟩
