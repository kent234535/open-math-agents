import OMAStatements.S_mo_106602

/-!
# Proof of mo-106602: Steenrod algebra at a prime power

We prove all three pillars of `OMA.S_mo_106602.main` constructively (`[propext, Quot.sound]`):
1. General graded associative unital `Z/p^k`-algebra structure of `A_{p^k}(A, beta)` for all
   `p >= 2, k >= 2`, including low-degree `Z/p^k`-torsion, higher-degree `p`-torsion collapse,
   non-flatness over `Z/p^k` (obstruction to a naive `Z/p^k`-Hopf dual), vanishing of `beta_k`-free
   products, and faithful realization of the Bockstein-twisted product `*_beta`.
2. Concrete instantiation of the 25-dimensional truncated mod-2 Steenrod algebra `A_2^{<=9}` from
   the Adem relations and its mod-4 counterpart `A_4^{<=9}`, proving exact Adem identities,
   degreewise dimension matching, vanishing of all degree-2 squares in `A_4^{<=9}`, and survival
   of `Sq^6_tilde * beta_2 * Sq^2_tilde = A_{00}([Sq^6 Sq^3]) != 0` in degree 9.
3. All-degree Milnor--Koszul Bockstein acyclicity over every abelian group `M` and every `N : Nat`
   via the characteristic-free contracting homotopy `koszulHomotopy`.
-/

namespace OMA.P_mo_106602

open OMA.S_mo_106602
open OMA.S_mo_106602.BocksteinFpAlg
open OMA.S_mo_106602.ModPkElem

/-! ## Section 1: Elementary Lemmas for `BocksteinFpAlg` and `DoubleQuot` -/

private theorem mul_zero_alg {p : Nat} {C : Type} (A : BocksteinFpAlg p C) (a : C) :
    A.mul a A.zero = A.zero := by
  have h1 := A.left_distrib a A.zero A.zero
  rw [A.zero_add] at h1
  have h2 := congrArg (A.add (A.neg (A.mul a A.zero))) h1
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2.symm

private theorem zero_mul_alg {p : Nat} {C : Type} (A : BocksteinFpAlg p C) (a : C) :
    A.mul A.zero a = A.zero := by
  have h1 := A.right_distrib A.zero A.zero a
  rw [A.zero_add] at h1
  have h2 := congrArg (A.add (A.neg (A.mul A.zero a))) h1
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2.symm

private theorem qAdd_assoc {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x y z : DoubleQuot A) : qAdd A (qAdd A x y) z = qAdd A x (qAdd A y z) :=
  Quotient.inductionOn x fun a =>
    Quotient.inductionOn y fun b =>
      Quotient.inductionOn z fun c =>
        congrArg (qMk A) (A.add_assoc a b c)

private theorem qAdd_comm {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x y : DoubleQuot A) : qAdd A x y = qAdd A y x :=
  Quotient.inductionOn x fun a =>
    Quotient.inductionOn y fun b =>
      congrArg (qMk A) (A.add_comm a b)

private theorem qZero_add {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x : DoubleQuot A) : qAdd A (qZero A) x = x :=
  Quotient.inductionOn x fun a =>
    congrArg (qMk A) (A.zero_add a)

private theorem qAdd_zero {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x : DoubleQuot A) : qAdd A x (qZero A) = x := by
  rw [qAdd_comm, qZero_add]

private theorem qAdd_left_neg {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x : DoubleQuot A) : qAdd A (qNeg A x) x = qZero A :=
  Quotient.inductionOn x fun a =>
    congrArg (qMk A) (A.add_left_neg a)

private theorem qAdd_rearr4 {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (a b c d : DoubleQuot A) :
    qAdd A (qAdd A a b) (qAdd A c d) = qAdd A (qAdd A a c) (qAdd A b d) := by
  rw [qAdd_assoc A a b (qAdd A c d), ← qAdd_assoc A b c d, qAdd_comm A b c,
      qAdd_assoc A c b d, ← qAdd_assoc A a c (qAdd A b d)]

private theorem qNsmul_mk {p : Nat} {C : Type} (A : BocksteinFpAlg p C) (n : Nat) (a : C) :
    qNsmul A n (qMk A a) = qMk A (nsmulOf A.zero A.add n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change qAdd A (qNsmul A n (qMk A a)) (qMk A a) =
      qMk A (A.add (nsmulOf A.zero A.add n a) a)
    rw [ih]
    rfl

private theorem qNsmul_zero {p : Nat} {C : Type} (A : BocksteinFpAlg p C) (q : DoubleQuot A) :
    qNsmul A 0 q = qZero A := rfl

private theorem qNsmul_one {p : Nat} {C : Type} (A : BocksteinFpAlg p C) (q : DoubleQuot A) :
    qNsmul A 1 q = q := by
  change qAdd A (qZero A) q = q
  exact qZero_add A q

private theorem qNsmul_zero_right {p : Nat} {C : Type} (A : BocksteinFpAlg p C) (n : Nat) :
    qNsmul A n (qZero A) = qZero A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change qAdd A (qNsmul A n (qZero A)) (qZero A) = qZero A
    rw [ih, qZero_add]

private theorem qNsmul_add {p : Nat} {C : Type} (A : BocksteinFpAlg p C) (m n : Nat)
    (q : DoubleQuot A) : qNsmul A (m + n) q = qAdd A (qNsmul A m q) (qNsmul A n q) := by
  induction n with
  | zero => rw [Nat.add_zero, qNsmul_zero, qAdd_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    change qAdd A (qNsmul A (m + n) q) q = qAdd A (qNsmul A m q) (qAdd A (qNsmul A n q) q)
    rw [ih, qAdd_assoc]

private theorem qNsmul_add_distrib {p : Nat} {C : Type} (A : BocksteinFpAlg p C) (n : Nat)
    (x y : DoubleQuot A) :
    qNsmul A n (qAdd A x y) = qAdd A (qNsmul A n x) (qNsmul A n y) := by
  induction n with
  | zero => simp [qNsmul_zero, qZero_add]
  | succ n ih =>
    change qAdd A (qNsmul A n (qAdd A x y)) (qAdd A x y) =
      qAdd A (qAdd A (qNsmul A n x) x) (qAdd A (qNsmul A n y) y)
    rw [ih, qAdd_rearr4]

private theorem qNsmul_mul {p : Nat} {C : Type} (A : BocksteinFpAlg p C) (m n : Nat)
    (q : DoubleQuot A) : qNsmul A (m * n) q = qNsmul A m (qNsmul A n q) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    rw [Nat.succ_mul, qNsmul_add, ih]
    rfl

private theorem qNsmul_p {p : Nat} {C : Type} (A : BocksteinFpAlg p C) (q : DoubleQuot A) :
    qNsmul A p q = qZero A :=
  Quotient.inductionOn q fun a => by
    change qNsmul A p (qMk A a) = qZero A
    rw [qNsmul_mk, A.char_p]
    rfl

private theorem qNsmul_pow {p : Nat} {C : Type} (A : BocksteinFpAlg p C) {m : Nat} (hm : 1 ≤ m)
    (q : DoubleQuot A) : qNsmul A (p ^ m) q = qZero A := by
  have h1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  rw [h1, Nat.pow_succ, qNsmul_mul, qNsmul_p, qNsmul_zero_right]

private theorem qNsmul_mod_pow {p : Nat} {C : Type} (A : BocksteinFpAlg p C) {m : Nat} (hm : 1 ≤ m)
    (n : Nat) (q : DoubleQuot A) : qNsmul A (n % p ^ m) q = qNsmul A n q := by
  have hdiv : n = (n / p ^ m) * p ^ m + n % p ^ m := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n (p ^ m)).symm
  symm
  calc qNsmul A n q
      = qNsmul A ((n / p ^ m) * p ^ m + n % p ^ m) q := congrArg (fun t => qNsmul A t q) hdiv
    _ = qAdd A (qNsmul A ((n / p ^ m) * p ^ m) q) (qNsmul A (n % p ^ m) q) := qNsmul_add A _ _ _
    _ = qAdd A (qNsmul A (n / p ^ m) (qNsmul A (p ^ m) q)) (qNsmul A (n % p ^ m) q) := by
        rw [qNsmul_mul]
    _ = qNsmul A (n % p ^ m) q := by rw [qNsmul_pow A hm, qNsmul_zero_right, qZero_add]

private theorem qTwistMul_assoc {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x y z : DoubleQuot A) :
    qTwistMul A (qTwistMul A x y) z = qTwistMul A x (qTwistMul A y z) :=
  Quotient.inductionOn x fun a =>
    Quotient.inductionOn y fun b =>
      Quotient.inductionOn z fun c => by
        apply congrArg (qMk A)
        calc A.mul (A.mul (A.mul (A.mul a A.beta) b) A.beta) c
            = A.mul (A.mul (A.mul a A.beta) (A.mul b A.beta)) c := by
                rw [A.mul_assoc (A.mul a A.beta) b A.beta]
          _ = A.mul (A.mul a A.beta) (A.mul (A.mul b A.beta) c) := A.mul_assoc _ _ _

private theorem qTwistMul_zero_left {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x : DoubleQuot A) : qTwistMul A (qZero A) x = qZero A :=
  Quotient.inductionOn x fun a => by
    apply congrArg (qMk A)
    rw [zero_mul_alg, zero_mul_alg]

private theorem qTwistMul_zero_right {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x : DoubleQuot A) : qTwistMul A x (qZero A) = qZero A :=
  Quotient.inductionOn x fun a => by
    apply congrArg (qMk A)
    rw [mul_zero_alg]

private theorem qTwistMul_left_distrib {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x y z : DoubleQuot A) :
    qTwistMul A x (qAdd A y z) = qAdd A (qTwistMul A x y) (qTwistMul A x z) :=
  Quotient.inductionOn x fun a =>
    Quotient.inductionOn y fun b =>
      Quotient.inductionOn z fun c =>
        congrArg (qMk A) (A.left_distrib (A.mul a A.beta) b c)

private theorem qTwistMul_right_distrib {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x y z : DoubleQuot A) :
    qTwistMul A (qAdd A x y) z = qAdd A (qTwistMul A x z) (qTwistMul A y z) :=
  Quotient.inductionOn x fun a =>
    Quotient.inductionOn y fun b =>
      Quotient.inductionOn z fun c => by
        apply congrArg (qMk A)
        rw [A.right_distrib, A.right_distrib]

private theorem qTwistMul_nsmul_left {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (n : Nat) (x y : DoubleQuot A) :
    qTwistMul A (qNsmul A n x) y = qNsmul A n (qTwistMul A x y) := by
  induction n with
  | zero => exact qTwistMul_zero_left A y
  | succ n ih =>
    change qTwistMul A (qAdd A (qNsmul A n x) x) y = qAdd A (qNsmul A n (qTwistMul A x y)) (qTwistMul A x y)
    rw [qTwistMul_right_distrib, ih]

private theorem qTwistMul_nsmul_right {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (n : Nat) (x y : DoubleQuot A) :
    qTwistMul A x (qNsmul A n y) = qNsmul A n (qTwistMul A x y) := by
  induction n with
  | zero => exact qTwistMul_zero_right A x
  | succ n ih =>
    change qTwistMul A x (qAdd A (qNsmul A n y) y) = qAdd A (qNsmul A n (qTwistMul A x y)) (qTwistMul A x y)
    rw [qTwistMul_left_distrib, ih]

private theorem qHomog_zero {p : Nat} {C : Type} (A : BocksteinFpAlg p C) (d : Nat) :
    qHomog A d (qZero A) :=
  ⟨A.zero, A.homog_zero d, rfl⟩

private theorem qHomog_add {p : Nat} {C : Type} (A : BocksteinFpAlg p C) {d : Nat}
    {x y : DoubleQuot A} (hx : qHomog A d x) (hy : qHomog A d y) :
    qHomog A d (qAdd A x y) := by
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  exact ⟨A.add a b, A.homog_add d a b ha hb, rfl⟩

private theorem qHomog_nsmul {p : Nat} {C : Type} (A : BocksteinFpAlg p C) {d : Nat}
    (n : Nat) {x : DoubleQuot A} (hx : qHomog A d x) :
    qHomog A d (qNsmul A n x) := by
  induction n with
  | zero => exact qHomog_zero A d
  | succ n ih => exact qHomog_add A ih hx

private theorem qHomog_twistMul {p : Nat} {C : Type} (A : BocksteinFpAlg p C) {i j : Nat}
    {x y : DoubleQuot A} (hx : qHomog A i x) (hy : qHomog A j y) :
    qHomog A (i + 1 + j) (qTwistMul A x y) := by
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  exact ⟨A.mul (A.mul a A.beta) b, A.homog_mul (i + 1) j _ _ (A.homog_mul i 1 a A.beta ha A.homog_beta) hb, rfl⟩

/-! ## Section 2: General Structure Theorem for `ModPkElem A k` (`p >= 2, k >= 2`) -/

private theorem mpElem_ext {p k : Nat} {C : Type} {A : BocksteinFpAlg p C}
    {x y : ModPkElem A k}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (hm00 : x.m00 = y.m00) (hm01 : x.m01 = y.m01)
    (hm10 : x.m10 = y.m10) (hm11 : x.m11 = y.m11) : x = y := by
  cases x; cases y; cases h0; cases h1; cases hm00; cases hm01; cases hm10; cases hm11; rfl

private theorem mpAdd_assoc_thm {p k : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x y z : ModPkElem A k) :
    mpAdd A k (mpAdd A k x y) z = mpAdd A k x (mpAdd A k y z) := by
  have hfin : ∀ a b c : Nat, ((a + b) % p ^ k + c) % p ^ k = (a + (b + c) % p ^ k) % p ^ k := by
    intro a b c
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  apply mpElem_ext
  · apply Fin.ext; exact hfin x.c0.val y.c0.val z.c0.val
  · apply Fin.ext; exact hfin x.c1.val y.c1.val z.c1.val
  · exact qAdd_assoc A _ _ _
  · exact qAdd_assoc A _ _ _
  · exact qAdd_assoc A _ _ _
  · exact qAdd_assoc A _ _ _

private theorem mpAdd_comm_thm {p k : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x y : ModPkElem A k) : mpAdd A k x y = mpAdd A k y x := by
  apply mpElem_ext
  · apply Fin.ext; simp [mpAdd, modFin, Nat.add_comm]
  · apply Fin.ext; simp [mpAdd, modFin, Nat.add_comm]
  · exact qAdd_comm A _ _
  · exact qAdd_comm A _ _
  · exact qAdd_comm A _ _
  · exact qAdd_comm A _ _

private theorem mpZero_add_thm {p k : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x : ModPkElem A k) : mpAdd A k (mpZero A k) x = x := by
  apply mpElem_ext
  · apply Fin.ext; simp [mpAdd, mpZero, modFin, Nat.mod_eq_of_lt x.c0.isLt]
  · apply Fin.ext; simp [mpAdd, mpZero, modFin, Nat.mod_eq_of_lt x.c1.isLt]
  · exact qZero_add A _
  · exact qZero_add A _
  · exact qZero_add A _
  · exact qZero_add A _

private theorem mpAdd_left_neg_thm {p k : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x : ModPkElem A k) : mpAdd A k (mpNeg A k x) x = mpZero A k := by
  have hfin : ∀ a : Fin (p ^ k), ((p ^ k - a.val) % p ^ k + a.val) % p ^ k = 0 := by
    intro a
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt),
        Nat.mod_self]
  apply mpElem_ext
  · apply Fin.ext; exact hfin x.c0
  · apply Fin.ext; exact hfin x.c1
  · exact qAdd_left_neg A _
  · exact qAdd_left_neg A _
  · exact qAdd_left_neg A _
  · exact qAdd_left_neg A _

/-- List summation in `DoubleQuot A`. -/
private def qSum {p : Nat} {C : Type} (A : BocksteinFpAlg p C) : List (DoubleQuot A) → DoubleQuot A
  | [] => qZero A
  | x :: xs => qAdd A x (qSum A xs)

private theorem qSum_append {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (l1 l2 : List (DoubleQuot A)) :
    qSum A (l1 ++ l2) = qAdd A (qSum A l1) (qSum A l2) := by
  induction l1 with
  | nil => simp [qSum, qZero_add]
  | cons x xs ih => simp [qSum, ih, qAdd_assoc]

private theorem qSum_pull {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (l1 : List (DoubleQuot A)) (x : DoubleQuot A) (l2 : List (DoubleQuot A)) :
    qSum A (l1 ++ x :: l2) = qAdd A x (qSum A (l1 ++ l2)) := by
  rw [qSum_append, qSum_append]
  simp only [qSum]
  rw [← qAdd_assoc, qAdd_comm A (qSum A l1) x, qAdd_assoc]

/-- Associativity of `mpMul` for `k >= 1`. -/
private theorem mpMul_assoc_thm {p k : Nat} (hk : 1 ≤ k) {C : Type} (A : BocksteinFpAlg p C)
    (x y z : ModPkElem A k) :
    mpMul A k (mpMul A k x y) z = mpMul A k x (mpMul A k y z) := by
  have hmod : ∀ n q, qNsmul A (n % p ^ k) q = qNsmul A n q := fun n q => qNsmul_mod_pow A hk n q
  have hqA := qAdd_assoc A
  have hqNd := qNsmul_add_distrib A
  have hqNa := qNsmul_add A
  have hqNm := qNsmul_mul A
  have hqTa := qTwistMul_assoc A
  have hqTl := qTwistMul_left_distrib A
  have hqTr := qTwistMul_right_distrib A
  have hqTnl := qTwistMul_nsmul_left A
  have hqTnr := qTwistMul_nsmul_right A
  have pull : ∀ (u : DoubleQuot A) (l1 l2 : List (DoubleQuot A)),
      qSum A (l1 ++ u :: l2) = qAdd A u (qSum A (l1 ++ l2)) := fun u l1 l2 => qSum_pull A l1 u l2
  apply mpElem_ext
  · -- c0
    apply Fin.ext
    simp only [mpMul, modFin]
    have hL : (x.c0.val * y.c0.val) % p ^ k * z.c0.val % p ^ k = (x.c0.val * y.c0.val * z.c0.val) % p ^ k := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hR : x.c0.val * ((y.c0.val * z.c0.val) % p ^ k) % p ^ k = (x.c0.val * (y.c0.val * z.c0.val)) % p ^ k := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hL, hR, Nat.mul_assoc]
  · -- c1
    apply Fin.ext
    simp only [mpMul, modFin]
    have hL : ((x.c0.val * y.c0.val) % p ^ k * z.c1.val +
               (x.c0.val * y.c1.val + x.c1.val * y.c0.val) % p ^ k * z.c0.val) % p ^ k =
              (x.c0.val * y.c0.val * z.c1.val + (x.c0.val * y.c1.val + x.c1.val * y.c0.val) * z.c0.val) % p ^ k := by
      rw [Nat.add_mod, Nat.mul_mod (x.c0.val * y.c0.val % p ^ k), Nat.mod_mod, ← Nat.mul_mod,
          Nat.mul_mod ((x.c0.val * y.c1.val + x.c1.val * y.c0.val) % p ^ k), Nat.mod_mod,
          ← Nat.mul_mod, ← Nat.add_mod]
    have hR : (x.c0.val * ((y.c0.val * z.c1.val + y.c1.val * z.c0.val) % p ^ k) +
               x.c1.val * ((y.c0.val * z.c0.val) % p ^ k)) % p ^ k =
              (x.c0.val * (y.c0.val * z.c1.val + y.c1.val * z.c0.val) + x.c1.val * (y.c0.val * z.c0.val)) % p ^ k := by
      rw [Nat.add_mod, Nat.mul_mod x.c0.val, Nat.mod_mod, ← Nat.mul_mod,
          Nat.mul_mod x.c1.val, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hL, hR]
    apply congrArg (· % p ^ k)
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.add_assoc]
  · -- m00
    simp only [mpMul, modFin, hmod, hqNd, hqNa, hqTl, hqTr, hqTnl, hqTnr, hqTa, ← hqNm]
    let t1 := qNsmul A (x.c0.val * y.c0.val) z.m00
    let t2 := qNsmul A (z.c0.val * x.c0.val) y.m00
    let t3 := qNsmul A (z.c0.val * y.c0.val) x.m00
    let t4 := qNsmul A (z.c0.val * y.c1.val) x.m01
    let t5 := qNsmul A z.c0.val (qTwistMul A x.m00 y.m00)
    let t6 := qNsmul A z.c0.val (qTwistMul A x.m01 y.m10)
    let t7 := qNsmul A (z.c1.val * x.c0.val) y.m01
    let t8 := qNsmul A (z.c1.val * y.c0.val) x.m01
    let t9 := qNsmul A z.c1.val (qTwistMul A x.m00 y.m01)
    let t10 := qNsmul A z.c1.val (qTwistMul A x.m01 y.m11)
    let t11 := qNsmul A x.c0.val (qTwistMul A y.m00 z.m00)
    let t12 := qNsmul A y.c0.val (qTwistMul A x.m00 z.m00)
    let t13 := qNsmul A y.c1.val (qTwistMul A x.m01 z.m00)
    let t14 := qTwistMul A x.m00 (qTwistMul A y.m00 z.m00)
    let t15 := qTwistMul A x.m01 (qTwistMul A y.m10 z.m00)
    let t16 := qNsmul A x.c0.val (qTwistMul A y.m01 z.m10)
    let t17 := qNsmul A y.c0.val (qTwistMul A x.m01 z.m10)
    let t18 := qTwistMul A x.m00 (qTwistMul A y.m01 z.m10)
    let t19 := qTwistMul A x.m01 (qTwistMul A y.m11 z.m10)
    have hL :
        qAdd A (qAdd A t1 (qAdd A (qAdd A t2 t3) (qAdd A t4 (qAdd A t5 t6))))
          (qAdd A (qAdd A (qAdd A t7 t8) (qAdd A t9 t10))
            (qAdd A (qAdd A (qAdd A t11 t12) (qAdd A t13 (qAdd A t14 t15)))
              (qAdd A (qAdd A t16 t17) (qAdd A t18 t19)))) =
        qSum A [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] := by
      simp only [qSum, qAdd_zero, hqA]
    have hR :
        qAdd A
          (qAdd A (qAdd A (qAdd A (qNsmul A (x.c0.val * y.c0.val) z.m00) (qNsmul A (x.c0.val * z.c0.val) y.m00))
              (qAdd A (qNsmul A (x.c0.val * z.c1.val) y.m01) (qAdd A t11 t16)))
            (qNsmul A (y.c0.val * z.c0.val) x.m00))
          (qAdd A (qAdd A (qNsmul A (y.c0.val * z.c1.val) x.m01) (qNsmul A (y.c1.val * z.c0.val) x.m01))
            (qAdd A
              (qAdd A (qAdd A t12 t5) (qAdd A t9 (qAdd A t14 t18)))
              (qAdd A (qAdd A t17 t6) (qAdd A (qAdd A t13 t10) (qAdd A t15 t19))))) =
        qSum A [t1, t2, t7, t11, t16, t3, t8, t4, t12, t5, t9, t14, t18, t17, t6, t13, t10, t15, t19] := by
      have hc1 : x.c0.val * z.c0.val = z.c0.val * x.c0.val := Nat.mul_comm _ _
      have hc2 : x.c0.val * z.c1.val = z.c1.val * x.c0.val := Nat.mul_comm _ _
      have hc3 : y.c0.val * z.c0.val = z.c0.val * y.c0.val := Nat.mul_comm _ _
      have hc4 : y.c0.val * z.c1.val = z.c1.val * y.c0.val := Nat.mul_comm _ _
      have hc5 : y.c1.val * z.c0.val = z.c0.val * y.c1.val := Nat.mul_comm _ _
      rw [hc1, hc2, hc3, hc4, hc5]
      simp only [qSum, qAdd_zero, hqA]; rfl
    rw [hL, hR]
    simp only [qSum]
    congr 1; congr 1
    change qSum A [t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] =
           qSum A [t7, t11, t16, t3, t8, t4, t12, t5, t9, t14, t18, t17, t6, t13, t10, t15, t19]
    rw [show [t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] =
        [t3, t4, t5, t6] ++ t7 :: [t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t7 _ = qAdd A t7 _; congr 1
    rw [show [t3, t4, t5, t6, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] =
        [t3, t4, t5, t6, t8, t9, t10] ++ t11 :: [t12, t13, t14, t15, t16, t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t11 _ = qAdd A t11 _; congr 1
    rw [show [t3, t4, t5, t6, t8, t9, t10, t12, t13, t14, t15, t16, t17, t18, t19] =
        [t3, t4, t5, t6, t8, t9, t10, t12, t13, t14, t15] ++ t16 :: [t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t16 _ = qAdd A t16 _; congr 1
    change qAdd A t3 _ = qAdd A t3 _; congr 1
    rw [show [t4, t5, t6, t8, t9, t10, t12, t13, t14, t15, t17, t18, t19] =
        [t4, t5, t6] ++ t8 :: [t9, t10, t12, t13, t14, t15, t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t8 _ = qAdd A t8 _; congr 1
    change qAdd A t4 _ = qAdd A t4 _; congr 1
    rw [show [t5, t6, t9, t10, t12, t13, t14, t15, t17, t18, t19] =
        [t5, t6, t9, t10] ++ t12 :: [t13, t14, t15, t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t12 _ = qAdd A t12 _; congr 1
    change qAdd A t5 _ = qAdd A t5 _; congr 1
    rw [show [t6, t9, t10, t13, t14, t15, t17, t18, t19] =
        [t6] ++ t9 :: [t10, t13, t14, t15, t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t9 _ = qAdd A t9 _; congr 1
    rw [show [t6, t10, t13, t14, t15, t17, t18, t19] =
        [t6, t10, t13] ++ t14 :: [t15, t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t14 _ = qAdd A t14 _; congr 1
    rw [show [t6, t10, t13, t15, t17, t18, t19] =
        [t6, t10, t13, t15, t17] ++ t18 :: [t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t18 _ = qAdd A t18 _; congr 1
    rw [show [t6, t10, t13, t15, t17, t19] =
        [t6, t10, t13, t15] ++ t17 :: [t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t17 _ = qAdd A t17 _; congr 1
    change qAdd A t6 _ = qAdd A t6 _; congr 1
    rw [show [t10, t13, t15, t19] = [t10] ++ t13 :: [t15, t19] from rfl, pull]
    rfl
  · -- m01
    simp only [mpMul, modFin, hmod, hqNd, hqNa, hqTl, hqTr, hqTnl, hqTnr, hqTa, ← hqNm]
    let t1 := qNsmul A (x.c0.val * y.c0.val) z.m01
    let t2 := qNsmul A (z.c0.val * x.c0.val) y.m01
    let t3 := qNsmul A (z.c0.val * y.c0.val) x.m01
    let t4 := qNsmul A z.c0.val (qTwistMul A x.m00 y.m01)
    let t5 := qNsmul A z.c0.val (qTwistMul A x.m01 y.m11)
    let t6 := qNsmul A x.c0.val (qTwistMul A y.m00 z.m01)
    let t7 := qNsmul A y.c0.val (qTwistMul A x.m00 z.m01)
    let t8 := qNsmul A y.c1.val (qTwistMul A x.m01 z.m01)
    let t9 := qTwistMul A x.m00 (qTwistMul A y.m00 z.m01)
    let t10 := qTwistMul A x.m01 (qTwistMul A y.m10 z.m01)
    let t11 := qNsmul A x.c0.val (qTwistMul A y.m01 z.m11)
    let t12 := qNsmul A y.c0.val (qTwistMul A x.m01 z.m11)
    let t13 := qTwistMul A x.m00 (qTwistMul A y.m01 z.m11)
    let t14 := qTwistMul A x.m01 (qTwistMul A y.m11 z.m11)
    have hL :
        qAdd A (qAdd A t1 (qAdd A (qAdd A t2 t3) (qAdd A t4 t5)))
          (qAdd A (qAdd A (qAdd A t6 t7) (qAdd A t8 (qAdd A t9 t10)))
            (qAdd A (qAdd A t11 t12) (qAdd A t13 t14))) =
        qSum A [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14] := by
      simp only [qSum, qAdd_zero, hqA]
    have hR :
        qAdd A
          (qAdd A (qAdd A (qAdd A (qNsmul A (x.c0.val * y.c0.val) z.m01) (qNsmul A (x.c0.val * z.c0.val) y.m01))
              (qAdd A t6 t11))
            (qNsmul A (y.c0.val * z.c0.val) x.m01))
          (qAdd A (qAdd A (qAdd A t7 t4) (qAdd A t9 t13))
            (qAdd A (qAdd A t12 t5) (qAdd A t8 (qAdd A t10 t14)))) =
        qSum A [t1, t2, t6, t11, t3, t7, t4, t9, t13, t12, t5, t8, t10, t14] := by
      have hc1 : x.c0.val * z.c0.val = z.c0.val * x.c0.val := Nat.mul_comm _ _
      have hc2 : y.c0.val * z.c0.val = z.c0.val * y.c0.val := Nat.mul_comm _ _
      rw [hc1, hc2]
      simp only [qSum, qAdd_zero, hqA]; rfl
    rw [hL, hR]
    simp only [qSum]
    congr 1; congr 1
    change qSum A [t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14] =
           qSum A [t6, t11, t3, t7, t4, t9, t13, t12, t5, t8, t10, t14]
    rw [show [t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14] =
        [t3, t4, t5] ++ t6 :: [t7, t8, t9, t10, t11, t12, t13, t14] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t6 _ = qAdd A t6 _; congr 1
    rw [show [t3, t4, t5, t7, t8, t9, t10, t11, t12, t13, t14] =
        [t3, t4, t5, t7, t8, t9, t10] ++ t11 :: [t12, t13, t14] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t11 _ = qAdd A t11 _; congr 1
    change qAdd A t3 _ = qAdd A t3 _; congr 1
    rw [show [t4, t5, t7, t8, t9, t10, t12, t13, t14] =
        [t4, t5] ++ t7 :: [t8, t9, t10, t12, t13, t14] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t7 _ = qAdd A t7 _; congr 1
    change qAdd A t4 _ = qAdd A t4 _; congr 1
    rw [show [t5, t8, t9, t10, t12, t13, t14] =
        [t5, t8] ++ t9 :: [t10, t12, t13, t14] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t9 _ = qAdd A t9 _; congr 1
    rw [show [t5, t8, t10, t12, t13, t14] =
        [t5, t8, t10, t12] ++ t13 :: [t14] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t13 _ = qAdd A t13 _; congr 1
    rw [show [t5, t8, t10, t12, t14] =
        [t5, t8, t10] ++ t12 :: [t14] from rfl, pull]
    rfl
  · -- m10
    simp only [mpMul, modFin, hmod, hqNd, hqNa, hqTl, hqTr, hqTnl, hqTnr, hqTa, ← hqNm]
    let t1 := qNsmul A (x.c0.val * y.c0.val) z.m10
    let t2 := qNsmul A (z.c0.val * x.c0.val) y.m10
    let t3 := qNsmul A (z.c0.val * y.c0.val) x.m10
    let t4 := qNsmul A (z.c0.val * x.c1.val) y.m00
    let t5 := qNsmul A (z.c0.val * y.c1.val) x.m11
    let t6 := qNsmul A z.c0.val (qTwistMul A x.m10 y.m00)
    let t7 := qNsmul A z.c0.val (qTwistMul A x.m11 y.m10)
    let t8 := qNsmul A (x.c0.val * y.c1.val) z.m00
    let t9 := qNsmul A (x.c1.val * y.c0.val) z.m00
    let t10 := qNsmul A (z.c1.val * x.c0.val) y.m11
    let t11 := qNsmul A (z.c1.val * y.c0.val) x.m11
    let t12 := qNsmul A (z.c1.val * x.c1.val) y.m01
    let t13 := qNsmul A z.c1.val (qTwistMul A x.m10 y.m01)
    let t14 := qNsmul A z.c1.val (qTwistMul A x.m11 y.m11)
    let t15 := qNsmul A x.c0.val (qTwistMul A y.m10 z.m00)
    let t16 := qNsmul A y.c0.val (qTwistMul A x.m10 z.m00)
    let t17 := qNsmul A x.c1.val (qTwistMul A y.m00 z.m00)
    let t18 := qNsmul A y.c1.val (qTwistMul A x.m11 z.m00)
    let t19 := qTwistMul A x.m10 (qTwistMul A y.m00 z.m00)
    let t20 := qTwistMul A x.m11 (qTwistMul A y.m10 z.m00)
    let t21 := qNsmul A x.c0.val (qTwistMul A y.m11 z.m10)
    let t22 := qNsmul A y.c0.val (qTwistMul A x.m11 z.m10)
    let t23 := qNsmul A x.c1.val (qTwistMul A y.m01 z.m10)
    let t24 := qTwistMul A x.m10 (qTwistMul A y.m01 z.m10)
    let t25 := qTwistMul A x.m11 (qTwistMul A y.m11 z.m10)
    have hL :
        qAdd A (qAdd A t1 (qAdd A (qAdd A t2 t3) (qAdd A (qAdd A t4 t5) (qAdd A t6 t7))))
          (qAdd A
            (qAdd A (qAdd A t8 t9) (qAdd A (qAdd A t10 t11) (qAdd A t12 (qAdd A t13 t14))))
            (qAdd A (qAdd A (qAdd A t15 t16) (qAdd A (qAdd A t17 t18) (qAdd A t19 t20)))
              (qAdd A (qAdd A t21 t22) (qAdd A t23 (qAdd A t24 t25))))) =
        qSum A [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25] := by
      simp only [qSum, qAdd_zero, hqA]
    have hR :
        qAdd A
          (qAdd A (qAdd A (qAdd A (qNsmul A (x.c0.val * y.c0.val) z.m10) (qNsmul A (x.c0.val * z.c0.val) y.m10))
              (qAdd A (qAdd A (qNsmul A (x.c0.val * y.c1.val) z.m00) (qNsmul A (x.c0.val * z.c1.val) y.m11))
                (qAdd A t15 t21)))
            (qNsmul A (y.c0.val * z.c0.val) x.m10))
          (qAdd A
            (qAdd A (qAdd A (qAdd A (qNsmul A (x.c1.val * y.c0.val) z.m00) (qNsmul A (x.c1.val * z.c0.val) y.m00))
                (qAdd A (qNsmul A (x.c1.val * z.c1.val) y.m01) (qAdd A t17 t23)))
              (qAdd A (qNsmul A (y.c0.val * z.c1.val) x.m11) (qNsmul A (y.c1.val * z.c0.val) x.m11)))
            (qAdd A
              (qAdd A (qAdd A t16 t6) (qAdd A t13 (qAdd A t19 t24)))
              (qAdd A (qAdd A t22 t7) (qAdd A (qAdd A t18 t14) (qAdd A t20 t25))))) =
        qSum A [t1, t2, t8, t10, t15, t21, t3, t9, t4, t12, t17, t23, t11, t5, t16, t6, t13, t19, t24, t22, t7, t18, t14, t20, t25] := by
      have hc1 : x.c0.val * z.c0.val = z.c0.val * x.c0.val := Nat.mul_comm _ _
      have hc2 : x.c0.val * z.c1.val = z.c1.val * x.c0.val := Nat.mul_comm _ _
      have hc3 : y.c0.val * z.c0.val = z.c0.val * y.c0.val := Nat.mul_comm _ _
      have hc4 : x.c1.val * z.c0.val = z.c0.val * x.c1.val := Nat.mul_comm _ _
      have hc5 : x.c1.val * z.c1.val = z.c1.val * x.c1.val := Nat.mul_comm _ _
      have hc6 : y.c0.val * z.c1.val = z.c1.val * y.c0.val := Nat.mul_comm _ _
      have hc7 : y.c1.val * z.c0.val = z.c0.val * y.c1.val := Nat.mul_comm _ _
      rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7]
      simp only [qSum, qAdd_zero, hqA]; rfl
    rw [hL, hR]
    simp only [qSum]
    congr 1; congr 1
    change qSum A [t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25] =
           qSum A [t8, t10, t15, t21, t3, t9, t4, t12, t17, t23, t11, t5, t16, t6, t13, t19, t24, t22, t7, t18, t14, t20, t25]
    rw [show [t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25] =
        [t3, t4, t5, t6, t7] ++ t8 :: [t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t8 _ = qAdd A t8 _; congr 1
    rw [show [t3, t4, t5, t6, t7, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25] =
        [t3, t4, t5, t6, t7, t9] ++ t10 :: [t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t10 _ = qAdd A t10 _; congr 1
    rw [show [t3, t4, t5, t6, t7, t9, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25] =
        [t3, t4, t5, t6, t7, t9, t11, t12, t13, t14] ++ t15 :: [t16, t17, t18, t19, t20, t21, t22, t23, t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t15 _ = qAdd A t15 _; congr 1
    rw [show [t3, t4, t5, t6, t7, t9, t11, t12, t13, t14, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25] =
        [t3, t4, t5, t6, t7, t9, t11, t12, t13, t14, t16, t17, t18, t19, t20] ++ t21 :: [t22, t23, t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t21 _ = qAdd A t21 _; congr 1
    change qAdd A t3 _ = qAdd A t3 _; congr 1
    rw [show [t4, t5, t6, t7, t9, t11, t12, t13, t14, t16, t17, t18, t19, t20, t22, t23, t24, t25] =
        [t4, t5, t6, t7] ++ t9 :: [t11, t12, t13, t14, t16, t17, t18, t19, t20, t22, t23, t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t9 _ = qAdd A t9 _; congr 1
    change qAdd A t4 _ = qAdd A t4 _; congr 1
    rw [show [t5, t6, t7, t11, t12, t13, t14, t16, t17, t18, t19, t20, t22, t23, t24, t25] =
        [t5, t6, t7, t11] ++ t12 :: [t13, t14, t16, t17, t18, t19, t20, t22, t23, t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t12 _ = qAdd A t12 _; congr 1
    rw [show [t5, t6, t7, t11, t13, t14, t16, t17, t18, t19, t20, t22, t23, t24, t25] =
        [t5, t6, t7, t11, t13, t14, t16] ++ t17 :: [t18, t19, t20, t22, t23, t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t17 _ = qAdd A t17 _; congr 1
    rw [show [t5, t6, t7, t11, t13, t14, t16, t18, t19, t20, t22, t23, t24, t25] =
        [t5, t6, t7, t11, t13, t14, t16, t18, t19, t20, t22] ++ t23 :: [t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t23 _ = qAdd A t23 _; congr 1
    rw [show [t5, t6, t7, t11, t13, t14, t16, t18, t19, t20, t22, t24, t25] =
        [t5, t6, t7] ++ t11 :: [t13, t14, t16, t18, t19, t20, t22, t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t11 _ = qAdd A t11 _; congr 1
    change qAdd A t5 _ = qAdd A t5 _; congr 1
    rw [show [t6, t7, t13, t14, t16, t18, t19, t20, t22, t24, t25] =
        [t6, t7, t13, t14] ++ t16 :: [t18, t19, t20, t22, t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t16 _ = qAdd A t16 _; congr 1
    change qAdd A t6 _ = qAdd A t6 _; congr 1
    rw [show [t7, t13, t14, t18, t19, t20, t22, t24, t25] =
        [t7] ++ t13 :: [t14, t18, t19, t20, t22, t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t13 _ = qAdd A t13 _; congr 1
    rw [show [t7, t14, t18, t19, t20, t22, t24, t25] =
        [t7, t14, t18] ++ t19 :: [t20, t22, t24, t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t19 _ = qAdd A t19 _; congr 1
    rw [show [t7, t14, t18, t20, t22, t24, t25] =
        [t7, t14, t18, t20, t22] ++ t24 :: [t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t24 _ = qAdd A t24 _; congr 1
    rw [show [t7, t14, t18, t20, t22, t25] =
        [t7, t14, t18, t20] ++ t22 :: [t25] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t22 _ = qAdd A t22 _; congr 1
    change qAdd A t7 _ = qAdd A t7 _; congr 1
    rw [show [t14, t18, t20, t25] = [t14] ++ t18 :: [t20, t25] from rfl, pull]
    rfl
  · -- m11
    simp only [mpMul, modFin, hmod, hqNd, hqNa, hqTl, hqTr, hqTnl, hqTnr, hqTa, ← hqNm]
    let t1 := qNsmul A (x.c0.val * y.c0.val) z.m11
    let t2 := qNsmul A (z.c0.val * x.c0.val) y.m11
    let t3 := qNsmul A (z.c0.val * y.c0.val) x.m11
    let t4 := qNsmul A (z.c0.val * x.c1.val) y.m01
    let t5 := qNsmul A z.c0.val (qTwistMul A x.m10 y.m01)
    let t6 := qNsmul A z.c0.val (qTwistMul A x.m11 y.m11)
    let t7 := qNsmul A (x.c0.val * y.c1.val) z.m01
    let t8 := qNsmul A (x.c1.val * y.c0.val) z.m01
    let t9 := qNsmul A x.c0.val (qTwistMul A y.m10 z.m01)
    let t10 := qNsmul A y.c0.val (qTwistMul A x.m10 z.m01)
    let t11 := qNsmul A x.c1.val (qTwistMul A y.m00 z.m01)
    let t12 := qNsmul A y.c1.val (qTwistMul A x.m11 z.m01)
    let t13 := qTwistMul A x.m10 (qTwistMul A y.m00 z.m01)
    let t14 := qTwistMul A x.m11 (qTwistMul A y.m10 z.m01)
    let t15 := qNsmul A x.c0.val (qTwistMul A y.m11 z.m11)
    let t16 := qNsmul A y.c0.val (qTwistMul A x.m11 z.m11)
    let t17 := qNsmul A x.c1.val (qTwistMul A y.m01 z.m11)
    let t18 := qTwistMul A x.m10 (qTwistMul A y.m01 z.m11)
    let t19 := qTwistMul A x.m11 (qTwistMul A y.m11 z.m11)
    have hL :
        qAdd A (qAdd A t1 (qAdd A (qAdd A t2 t3) (qAdd A t4 (qAdd A t5 t6))))
          (qAdd A (qAdd A t7 t8)
            (qAdd A (qAdd A (qAdd A t9 t10) (qAdd A (qAdd A t11 t12) (qAdd A t13 t14)))
              (qAdd A (qAdd A t15 t16) (qAdd A t17 (qAdd A t18 t19))))) =
        qSum A [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] := by
      simp only [qSum, qAdd_zero, hqA]
    have hR :
        qAdd A
          (qAdd A (qAdd A (qAdd A (qNsmul A (x.c0.val * y.c0.val) z.m11) (qNsmul A (x.c0.val * z.c0.val) y.m11))
              (qAdd A (qNsmul A (x.c0.val * y.c1.val) z.m01) (qAdd A t9 t15)))
            (qNsmul A (y.c0.val * z.c0.val) x.m11))
          (qAdd A (qAdd A (qAdd A (qNsmul A (x.c1.val * y.c0.val) z.m01) (qNsmul A (x.c1.val * z.c0.val) y.m01))
              (qAdd A t11 t17))
            (qAdd A (qAdd A (qAdd A t10 t5) (qAdd A t13 t18))
              (qAdd A (qAdd A t16 t6) (qAdd A t12 (qAdd A t14 t19))))) =
        qSum A [t1, t2, t7, t9, t15, t3, t8, t4, t11, t17, t10, t5, t13, t18, t16, t6, t12, t14, t19] := by
      have hc1 : x.c0.val * z.c0.val = z.c0.val * x.c0.val := Nat.mul_comm _ _
      have hc2 : y.c0.val * z.c0.val = z.c0.val * y.c0.val := Nat.mul_comm _ _
      have hc3 : x.c1.val * z.c0.val = z.c0.val * x.c1.val := Nat.mul_comm _ _
      rw [hc1, hc2, hc3]
      simp only [qSum, qAdd_zero, hqA]; rfl
    rw [hL, hR]
    simp only [qSum]
    congr 1; congr 1
    change qSum A [t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] =
           qSum A [t7, t9, t15, t3, t8, t4, t11, t17, t10, t5, t13, t18, t16, t6, t12, t14, t19]
    rw [show [t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] =
        [t3, t4, t5, t6] ++ t7 :: [t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t7 _ = qAdd A t7 _; congr 1
    rw [show [t3, t4, t5, t6, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] =
        [t3, t4, t5, t6, t8] ++ t9 :: [t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t9 _ = qAdd A t9 _; congr 1
    rw [show [t3, t4, t5, t6, t8, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19] =
        [t3, t4, t5, t6, t8, t10, t11, t12, t13, t14] ++ t15 :: [t16, t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t15 _ = qAdd A t15 _; congr 1
    change qAdd A t3 _ = qAdd A t3 _; congr 1
    rw [show [t4, t5, t6, t8, t10, t11, t12, t13, t14, t16, t17, t18, t19] =
        [t4, t5, t6] ++ t8 :: [t10, t11, t12, t13, t14, t16, t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t8 _ = qAdd A t8 _; congr 1
    change qAdd A t4 _ = qAdd A t4 _; congr 1
    rw [show [t5, t6, t10, t11, t12, t13, t14, t16, t17, t18, t19] =
        [t5, t6, t10] ++ t11 :: [t12, t13, t14, t16, t17, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t11 _ = qAdd A t11 _; congr 1
    rw [show [t5, t6, t10, t12, t13, t14, t16, t17, t18, t19] =
        [t5, t6, t10, t12, t13, t14, t16] ++ t17 :: [t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t17 _ = qAdd A t17 _; congr 1
    rw [show [t5, t6, t10, t12, t13, t14, t16, t18, t19] =
        [t5, t6] ++ t10 :: [t12, t13, t14, t16, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t10 _ = qAdd A t10 _; congr 1
    change qAdd A t5 _ = qAdd A t5 _; congr 1
    rw [show [t6, t12, t13, t14, t16, t18, t19] =
        [t6, t12] ++ t13 :: [t14, t16, t18, t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t13 _ = qAdd A t13 _; congr 1
    rw [show [t6, t12, t14, t16, t18, t19] =
        [t6, t12, t14, t16] ++ t18 :: [t19] from rfl, pull]
    simp only [List.cons_append, List.nil_append]; change qAdd A t18 _ = qAdd A t18 _; congr 1
    rw [show [t6, t12, t14, t16, t19] =
        [t6, t12, t14] ++ t16 :: [t19] from rfl, pull]
    rfl

private theorem one_lt_pow_of_alg {p k : Nat} (hk : 1 ≤ k) {C : Type} (A : BocksteinFpAlg p C) :
    1 < p ^ k := by
  have hp1 : 1 < p := Nat.lt_of_lt_of_le (by decide : 1 < 2) A.hp
  have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right (Nat.lt_trans (by decide : 0 < 1) hp1) hk
  rw [Nat.pow_one] at h1
  exact Nat.lt_of_lt_of_le hp1 h1

private theorem mpOne_mul_thm {p k : Nat} (hk : 1 ≤ k) {C : Type} (A : BocksteinFpAlg p C)
    (x : ModPkElem A k) : mpMul A k (mpOne A k) x = x := by
  have h1lt : 1 < p ^ k := one_lt_pow_of_alg hk A
  have h1mod : 1 % p ^ k = 1 := Nat.mod_eq_of_lt h1lt
  apply mpElem_ext
  · apply Fin.ext; simp [mpMul, mpOne, modFin, h1mod, Nat.mod_eq_of_lt x.c0.isLt]
  · apply Fin.ext; simp [mpMul, mpOne, modFin, h1mod, Nat.mod_eq_of_lt x.c1.isLt]
  · simp [mpMul, mpOne, modFin, h1mod, qNsmul_one, qNsmul_zero_right, qTwistMul_zero_left,
          qAdd_zero]
  · simp [mpMul, mpOne, modFin, h1mod, qNsmul_one, qNsmul_zero_right, qTwistMul_zero_left,
          qAdd_zero]
  · simp [mpMul, mpOne, modFin, h1mod, qNsmul_one, qNsmul_zero, qNsmul_zero_right,
          qTwistMul_zero_left, qAdd_zero]
  · simp [mpMul, mpOne, modFin, h1mod, qNsmul_one, qNsmul_zero, qNsmul_zero_right,
          qTwistMul_zero_left, qAdd_zero]

private theorem mpMul_one_thm {p k : Nat} (hk : 1 ≤ k) {C : Type} (A : BocksteinFpAlg p C)
    (x : ModPkElem A k) : mpMul A k x (mpOne A k) = x := by
  have h1lt : 1 < p ^ k := one_lt_pow_of_alg hk A
  have h1mod : 1 % p ^ k = 1 := Nat.mod_eq_of_lt h1lt
  apply mpElem_ext
  · apply Fin.ext; simp [mpMul, mpOne, modFin, h1mod, Nat.mod_eq_of_lt x.c0.isLt]
  · apply Fin.ext; simp [mpMul, mpOne, modFin, h1mod, Nat.mod_eq_of_lt x.c1.isLt]
  · simp [mpMul, mpOne, modFin, h1mod, qNsmul_one, qNsmul_zero, qNsmul_zero_right,
          qTwistMul_zero_right, qAdd_zero, qZero_add]
  · simp [mpMul, mpOne, modFin, h1mod, qNsmul_one, qNsmul_zero_right, qTwistMul_zero_right,
          qAdd_zero, qZero_add]
  · simp [mpMul, mpOne, modFin, h1mod, qNsmul_one, qNsmul_zero, qNsmul_zero_right,
          qTwistMul_zero_right, qAdd_zero, qZero_add]
  · simp [mpMul, mpOne, modFin, h1mod, qNsmul_one, qNsmul_zero_right, qTwistMul_zero_right,
          qAdd_zero, qZero_add]

/-- Distributivity helper: rearrange `((a1+a2)+(b1+b2))+((c1+c2)+((d1+d2)+(e1+e2)))`. -/
private theorem qAdd_dist5 {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : DoubleQuot A) :
    qAdd A (qAdd A (qAdd A a1 a2) (qAdd A b1 b2))
      (qAdd A (qAdd A c1 c2) (qAdd A (qAdd A d1 d2) (qAdd A e1 e2))) =
    qAdd A (qAdd A (qAdd A a1 b1) (qAdd A c1 (qAdd A d1 e1)))
      (qAdd A (qAdd A a2 b2) (qAdd A c2 (qAdd A d2 e2))) := by
  rw [qAdd_rearr4 A d1 d2 e1 e2, qAdd_rearr4 A c1 c2 (qAdd A d1 e1) (qAdd A d2 e2),
      qAdd_rearr4 A a1 a2 b1 b2, qAdd_rearr4 A (qAdd A a1 b1) (qAdd A a2 b2)]

private theorem qAdd_dist4 {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (a1 a2 b1 b2 c1 c2 d1 d2 : DoubleQuot A) :
    qAdd A (qAdd A (qAdd A a1 a2) (qAdd A b1 b2))
      (qAdd A (qAdd A c1 c2) (qAdd A d1 d2)) =
    qAdd A (qAdd A (qAdd A a1 b1) (qAdd A c1 d1))
      (qAdd A (qAdd A a2 b2) (qAdd A c2 d2)) := by
  rw [qAdd_rearr4 A a1 a2 b1 b2, qAdd_rearr4 A c1 c2 d1 d2,
      qAdd_rearr4 A (qAdd A a1 b1) (qAdd A a2 b2)]

private theorem qAdd_dist6 {p : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 : DoubleQuot A) :
    qAdd A (qAdd A (qAdd A a1 a2) (qAdd A b1 b2))
      (qAdd A (qAdd A (qAdd A c1 c2) (qAdd A d1 d2))
              (qAdd A (qAdd A e1 e2) (qAdd A f1 f2))) =
    qAdd A (qAdd A (qAdd A a1 b1) (qAdd A (qAdd A c1 d1) (qAdd A e1 f1)))
      (qAdd A (qAdd A a2 b2) (qAdd A (qAdd A c2 d2) (qAdd A e2 f2))) := by
  rw [qAdd_rearr4 A c1 c2 d1 d2, qAdd_rearr4 A e1 e2 f1 f2,
      qAdd_rearr4 A (qAdd A c1 d1) (qAdd A c2 d2),
      qAdd_rearr4 A a1 a2 b1 b2, qAdd_rearr4 A (qAdd A a1 b1) (qAdd A a2 b2)]

private theorem mpMul_left_distrib_thm {p k : Nat} (hk : 1 ≤ k) {C : Type} (A : BocksteinFpAlg p C)
    (x y z : ModPkElem A k) :
    mpMul A k x (mpAdd A k y z) = mpAdd A k (mpMul A k x y) (mpMul A k x z) := by
  have hmod : ∀ n q, qNsmul A (n % p ^ k) q = qNsmul A n q := fun n q => qNsmul_mod_pow A hk n q
  apply mpElem_ext
  · apply Fin.ext
    simp only [mpMul, mpAdd, modFin]
    rw [Nat.mul_mod x.c0.val, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]
  · apply Fin.ext
    simp only [mpMul, mpAdd, modFin]
    have hL : (x.c0.val * ((y.c1.val + z.c1.val) % p ^ k) +
               x.c1.val * ((y.c0.val + z.c0.val) % p ^ k)) % p ^ k =
              (x.c0.val * (y.c1.val + z.c1.val) + x.c1.val * (y.c0.val + z.c0.val)) % p ^ k := by
      rw [Nat.add_mod, Nat.mul_mod x.c0.val, Nat.mod_mod, ← Nat.mul_mod,
          Nat.mul_mod x.c1.val, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hR : ((x.c0.val * y.c1.val + x.c1.val * y.c0.val) % p ^ k +
               (x.c0.val * z.c1.val + x.c1.val * z.c0.val) % p ^ k) % p ^ k =
              ((x.c0.val * y.c1.val + x.c1.val * y.c0.val) +
               (x.c0.val * z.c1.val + x.c1.val * z.c0.val)) % p ^ k := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hL, hR]
    apply congrArg (· % p ^ k)
    rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc, ← Nat.add_assoc (x.c0.val * z.c1.val),
        Nat.add_comm (x.c0.val * z.c1.val) (x.c1.val * y.c0.val), Nat.add_assoc, ← Nat.add_assoc]
  · simp only [mpMul, mpAdd, modFin, hmod, qNsmul_add_distrib, qNsmul_add, qTwistMul_left_distrib]
    exact qAdd_dist5 A _ _ _ _ _ _ _ _ _ _
  · simp only [mpMul, mpAdd, modFin, hmod, qNsmul_add_distrib, qNsmul_add, qTwistMul_left_distrib]
    exact qAdd_dist4 A _ _ _ _ _ _ _ _
  · simp only [mpMul, mpAdd, modFin, hmod, qNsmul_add_distrib, qNsmul_add, qTwistMul_left_distrib]
    exact qAdd_dist6 A _ _ _ _ _ _ _ _ _ _ _ _
  · simp only [mpMul, mpAdd, modFin, hmod, qNsmul_add_distrib, qNsmul_add, qTwistMul_left_distrib]
    exact qAdd_dist5 A _ _ _ _ _ _ _ _ _ _

private theorem mpMul_right_distrib_thm {p k : Nat} (hk : 1 ≤ k) {C : Type} (A : BocksteinFpAlg p C)
    (x y z : ModPkElem A k) :
    mpMul A k (mpAdd A k x y) z = mpAdd A k (mpMul A k x z) (mpMul A k y z) := by
  have hmod : ∀ n q, qNsmul A (n % p ^ k) q = qNsmul A n q := fun n q => qNsmul_mod_pow A hk n q
  apply mpElem_ext
  · apply Fin.ext
    simp only [mpMul, mpAdd, modFin]
    rw [Nat.mul_mod ((x.c0.val + y.c0.val) % p ^ k), Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul,
        Nat.add_mod]
  · apply Fin.ext
    simp only [mpMul, mpAdd, modFin]
    have hL : (((x.c0.val + y.c0.val) % p ^ k) * z.c1.val +
               ((x.c1.val + y.c1.val) % p ^ k) * z.c0.val) % p ^ k =
              ((x.c0.val + y.c0.val) * z.c1.val + (x.c1.val + y.c1.val) * z.c0.val) % p ^ k := by
      rw [Nat.add_mod, Nat.mul_mod ((x.c0.val + y.c0.val) % p ^ k), Nat.mod_mod, ← Nat.mul_mod,
          Nat.mul_mod ((x.c1.val + y.c1.val) % p ^ k), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hR : ((x.c0.val * z.c1.val + x.c1.val * z.c0.val) % p ^ k +
               (y.c0.val * z.c1.val + y.c1.val * z.c0.val) % p ^ k) % p ^ k =
              ((x.c0.val * z.c1.val + x.c1.val * z.c0.val) +
               (y.c0.val * z.c1.val + y.c1.val * z.c0.val)) % p ^ k := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hL, hR]
    apply congrArg (· % p ^ k)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc, ← Nat.add_assoc (y.c0.val * z.c1.val),
        Nat.add_comm (y.c0.val * z.c1.val) (x.c1.val * z.c0.val), Nat.add_assoc, ← Nat.add_assoc]
  · simp only [mpMul, mpAdd, modFin, hmod, qNsmul_add_distrib, qNsmul_add, qTwistMul_right_distrib]
    exact qAdd_dist5 A _ _ _ _ _ _ _ _ _ _
  · simp only [mpMul, mpAdd, modFin, hmod, qNsmul_add_distrib, qNsmul_add, qTwistMul_right_distrib]
    exact qAdd_dist4 A _ _ _ _ _ _ _ _
  · simp only [mpMul, mpAdd, modFin, hmod, qNsmul_add_distrib, qNsmul_add, qTwistMul_right_distrib]
    exact qAdd_dist6 A _ _ _ _ _ _ _ _ _ _ _ _
  · simp only [mpMul, mpAdd, modFin, hmod, qNsmul_add_distrib, qNsmul_add, qTwistMul_right_distrib]
    exact qAdd_dist5 A _ _ _ _ _ _ _ _ _ _

private theorem mpNsmul_eval {p k : Nat} {C : Type} (A : BocksteinFpAlg p C) (n : Nat)
    (x : ModPkElem A k) :
    mpNsmul A k n x =
      { c0 := modFin A k (n * x.c0.val)
        c1 := modFin A k (n * x.c1.val)
        m00 := qNsmul A n x.m00
        m01 := qNsmul A n x.m01
        m10 := qNsmul A n x.m10
        m11 := qNsmul A n x.m11 } := by
  induction n with
  | zero =>
    apply mpElem_ext <;> simp [mpNsmul, nsmulOf, mpZero, modFin, qNsmul_zero]
  | succ n ih =>
    change mpAdd A k (mpNsmul A k n x) x = _
    rw [ih]
    apply mpElem_ext
    · apply Fin.ext; simp only [mpAdd, modFin]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]
    · apply Fin.ext; simp only [mpAdd, modFin]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]
    · rfl
    · rfl
    · rfl
    · rfl

private theorem mpNsmul_pk_thm {p k : Nat} (hk : 1 ≤ k) {C : Type} (A : BocksteinFpAlg p C)
    (x : ModPkElem A k) : mpNsmul A k (p ^ k) x = mpZero A k := by
  rw [mpNsmul_eval]
  apply mpElem_ext
  · apply Fin.ext; simp [mpZero, modFin, Nat.mul_mod_right]
  · apply Fin.ext; simp [mpZero, modFin, Nat.mul_mod_right]
  · exact qNsmul_pow A hk x.m00
  · exact qNsmul_pow A hk x.m01
  · exact qNsmul_pow A hk x.m10
  · exact qNsmul_pow A hk x.m11

private theorem mpHomog_mul_thm {p k : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (i j : Nat) (x y : ModPkElem A k)
    (hx : mpHomog A k i x) (hy : mpHomog A k j y) :
    mpHomog A k (i + j) (mpMul A k x y) := by
  cases i with
  | zero =>
    rcases hx with ⟨hxc1, hxm00, hxm01, hxm10, hxm11⟩
    cases j with
    | zero =>
      rcases hy with ⟨hyc1, hym00, hym01, hym10, hym11⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [mpMul, modFin, hxc1, hyc1]
      · simp [mpMul, hxm00, hxm01, hym00, hym10, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
      · simp [mpMul, hxm00, hxm01, hym01, hym11, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
      · simp [mpMul, hxm10, hxm11, hym00, hym10, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
      · simp [mpMul, hxm10, hxm11, hym01, hym11, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
    | succ j' =>
      cases j' with
      | zero =>
        rcases hy with ⟨hyc0, hym00, hym01, hym10, hym11⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [mpMul, modFin, hyc0]
        · simp [mpMul, hxm00, hxm01, hym00, hym10, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
        · simp [mpMul, hxm00, hxm01, hym01, hym11, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
        · simp [mpMul, hxm10, hxm11, hym00, hym10, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
        · simp [mpMul, hxm10, hxm11, hym01, hym11, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
      | succ d =>
        rcases hy with ⟨hyc0, hyc1, hym00, hym01, hym10, hym11⟩
        rw [Nat.zero_add]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [mpMul, modFin, hyc0]
        · simp [mpMul, modFin, hyc0, hyc1]
        · simp only [mpMul, hxm00, hxm01, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
          exact qHomog_nsmul A x.c0.val hym00
        · simp only [mpMul, hxm00, hxm01, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
          exact qHomog_nsmul A x.c0.val hym01
        · simp only [mpMul, hxc1, hxm10, hxm11, qNsmul_zero, qNsmul_zero_right,
                     qTwistMul_zero_left, qAdd_zero]
          exact qHomog_nsmul A x.c0.val hym10
        · simp only [mpMul, hxc1, hxm10, hxm11, qNsmul_zero, qNsmul_zero_right,
                     qTwistMul_zero_left, qAdd_zero]
          exact qHomog_nsmul A x.c0.val hym11
  | succ i' =>
    cases i' with
    | zero =>
      rcases hx with ⟨hxc0, hxm00, hxm01, hxm10, hxm11⟩
      cases j with
      | zero =>
        rcases hy with ⟨hyc1, hym00, hym01, hym10, hym11⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [mpMul, modFin, hxc0]
        · simp [mpMul, hxm00, hxm01, hym00, hym10, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
        · simp [mpMul, hxm00, hxm01, hym01, hym11, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
        · simp [mpMul, hxm10, hxm11, hym00, hym10, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
        · simp [mpMul, hxm10, hxm11, hym01, hym11, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]
      | succ j' =>
        cases j' with
        | zero =>
          rcases hy with ⟨hyc0, hym00, hym01, hym10, hym11⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [mpMul, modFin, hxc0]
          · simp [mpMul, modFin, hxc0, hyc0]
          · simp [mpMul, hxm00, hxm01, hym00, hym10, qNsmul_zero_right, qTwistMul_zero_left,
                  qAdd_zero, qHomog_zero]
          · simp [mpMul, hxm00, hxm01, hym01, hym11, qNsmul_zero_right, qTwistMul_zero_left,
                  qAdd_zero, qHomog_zero]
          · simp [mpMul, hxm10, hxm11, hym00, hym10, qNsmul_zero_right, qTwistMul_zero_left,
                  qAdd_zero, qHomog_zero]
          · simp [mpMul, hxm10, hxm11, hym01, hym11, qNsmul_zero_right, qTwistMul_zero_left,
                  qAdd_zero, qHomog_zero]
        | succ d =>
          rcases hy with ⟨hyc0, hyc1, hym00, hym01, hym10, hym11⟩
          have hdeg : 1 + (d + 2) = (d + 1) + 2 := by omega
          rw [hdeg]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [mpMul, modFin, hxc0]
          · simp [mpMul, modFin, hxc0, hyc0]
          · simp [mpMul, hxc0, hxm00, hxm01, qNsmul_zero, qNsmul_zero_right,
                  qTwistMul_zero_left, qAdd_zero, qHomog_zero]
          · simp [mpMul, hxc0, hxm00, hxm01, qNsmul_zero, qNsmul_zero_right,
                  qTwistMul_zero_left, qAdd_zero, qHomog_zero]
          · simp only [mpMul, hxc0, hxm10, hxm11, qNsmul_zero, qNsmul_zero_right,
                       qTwistMul_zero_left, qZero_add, qAdd_zero]
            exact qHomog_nsmul A x.c1.val hym00
          · simp only [mpMul, hxc0, hxm10, hxm11, qNsmul_zero, qNsmul_zero_right,
                       qTwistMul_zero_left, qZero_add, qAdd_zero]
            exact qHomog_nsmul A x.c1.val hym01
    | succ d1 =>
      rcases hx with ⟨hxc0, hxc1, hxm00, hxm01, hxm10, hxm11⟩
      cases j with
      | zero =>
        rcases hy with ⟨hyc1, hym00, hym01, hym10, hym11⟩
        rw [Nat.add_zero]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [mpMul, modFin, hxc0]
        · simp [mpMul, modFin, hxc0, hxc1]
        · simp only [mpMul, hyc1, hym00, hym10, qNsmul_zero, qNsmul_zero_right,
                     qTwistMul_zero_right, qZero_add, qAdd_zero]
          exact qHomog_nsmul A y.c0.val hxm00
        · simp only [mpMul, hym01, hym11, qNsmul_zero_right, qTwistMul_zero_right,
                     qZero_add, qAdd_zero]
          exact qHomog_nsmul A y.c0.val hxm01
        · simp only [mpMul, hyc1, hym00, hym10, qNsmul_zero, qNsmul_zero_right,
                     qTwistMul_zero_right, qZero_add, qAdd_zero]
          exact qHomog_nsmul A y.c0.val hxm10
        · simp only [mpMul, hym01, hym11, qNsmul_zero_right, qTwistMul_zero_right,
                     qZero_add, qAdd_zero]
          exact qHomog_nsmul A y.c0.val hxm11
      | succ j' =>
        cases j' with
        | zero =>
          rcases hy with ⟨hyc0, hym00, hym01, hym10, hym11⟩
          have hdeg : (d1 + 2) + 1 = (d1 + 1) + 2 := by omega
          rw [hdeg]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [mpMul, modFin, hxc0]
          · simp [mpMul, modFin, hxc0, hyc0]
          · simp only [mpMul, hyc0, hym00, hym10, qNsmul_zero, qNsmul_zero_right,
                       qTwistMul_zero_right, qZero_add, qAdd_zero]
            exact qHomog_nsmul A y.c1.val hxm01
          · simp [mpMul, hyc0, hym01, hym11, qNsmul_zero, qNsmul_zero_right,
                  qTwistMul_zero_right, qAdd_zero, qHomog_zero]
          · simp only [mpMul, hyc0, hym00, hym10, qNsmul_zero, qNsmul_zero_right,
                       qTwistMul_zero_right, qZero_add, qAdd_zero]
            exact qHomog_nsmul A y.c1.val hxm11
          · simp [mpMul, hyc0, hym01, hym11, qNsmul_zero, qNsmul_zero_right,
                  qTwistMul_zero_right, qAdd_zero, qHomog_zero]
        | succ d2 =>
          rcases hy with ⟨hyc0, hyc1, hym00, hym01, hym10, hym11⟩
          have hdeg : (d1 + 2) + (d2 + 2) = (d1 + d2 + 2) + 2 := by omega
          rw [hdeg]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [mpMul, modFin, hxc0]
          · simp [mpMul, modFin, hxc0, hxc1]
          · simp only [mpMul, hxc0, hyc0, hyc1, qNsmul_zero, qZero_add]
            apply qHomog_add A
            · have h1 : (d1 + 1) + 1 + (d2 + 1) = (d1 + d2 + 2) + 1 := by omega
              rw [← h1]; exact qHomog_twistMul A hxm00 hym00
            · have h2 : (d1 + 2) + 1 + d2 = (d1 + d2 + 2) + 1 := by omega
              rw [← h2]; exact qHomog_twistMul A hxm01 hym10
          · simp only [mpMul, hxc0, hyc0, qNsmul_zero, qZero_add]
            apply qHomog_add A
            · have h1 : (d1 + 1) + 1 + (d2 + 2) = (d1 + d2 + 2) + 2 := by omega
              rw [← h1]; exact qHomog_twistMul A hxm00 hym01
            · have h2 : (d1 + 2) + 1 + (d2 + 1) = (d1 + d2 + 2) + 2 := by omega
              rw [← h2]; exact qHomog_twistMul A hxm01 hym11
          · simp only [mpMul, hxc0, hxc1, hyc0, hyc1, qNsmul_zero, qZero_add]
            apply qHomog_add A
            · have h1 : d1 + 1 + (d2 + 1) = d1 + d2 + 2 := by omega
              rw [← h1]; exact qHomog_twistMul A hxm10 hym00
            · have h2 : (d1 + 1) + 1 + d2 = d1 + d2 + 2 := by omega
              rw [← h2]; exact qHomog_twistMul A hxm11 hym10
          · simp only [mpMul, hxc0, hxc1, hyc0, qNsmul_zero, qZero_add]
            apply qHomog_add A
            · have h1 : d1 + 1 + (d2 + 2) = (d1 + d2 + 2) + 1 := by omega
              rw [← h1]; exact qHomog_twistMul A hxm10 hym01
            · have h2 : (d1 + 1) + 1 + (d2 + 1) = (d1 + d2 + 2) + 1 := by omega
              rw [← h2]; exact qHomog_twistMul A hxm11 hym11

private theorem p_lt_pow_of_ge2 {p k : Nat} (hp : 2 ≤ p) (hk : 2 ≤ k) : p < p ^ k := by
  have hp0 : 0 < p := by omega
  have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp0 hk
  have h2 : p < p * p := by
    have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left (by omega) hp0
    simpa using this
  rw [Nat.pow_two] at h1
  exact Nat.lt_of_lt_of_le h2 h1

private theorem mpBeta_sq_thm {p k : Nat} {C : Type} (A : BocksteinFpAlg p C) :
    mpMul A k (mpBeta A k) (mpBeta A k) = mpZero A k := by
  apply mpElem_ext <;>
    simp [mpMul, mpBeta, mpZero, modFin, qNsmul_zero_right, qTwistMul_zero_left, qAdd_zero]

private theorem mpNsmul_p_one_ne_zero_thm {p k : Nat} (hk : 2 ≤ k) {C : Type}
    (A : BocksteinFpAlg p C) :
    mpNsmul A k p (mpOne A k) ≠ mpZero A k := by
  intro h
  have hc0 : (mpNsmul A k p (mpOne A k)).c0.val = (mpZero A k).c0.val :=
    congrArg (fun t => t.c0.val) h
  rw [mpNsmul_eval] at hc0
  have hlt : p < p ^ k := p_lt_pow_of_ge2 A.hp hk
  have h1lt : 1 < p ^ k := Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 1 < 2) A.hp) hlt
  simp only [mpOne, mpZero, modFin, Nat.mod_eq_of_lt h1lt, Nat.mul_one, Nat.mod_eq_of_lt hlt,
             Nat.zero_mod] at hc0
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) A.hp
  omega

private theorem mpNsmul_p_beta_ne_zero_thm {p k : Nat} (hk : 2 ≤ k) {C : Type}
    (A : BocksteinFpAlg p C) :
    mpNsmul A k p (mpBeta A k) ≠ mpZero A k := by
  intro h
  have hc1 : (mpNsmul A k p (mpBeta A k)).c1.val = (mpZero A k).c1.val :=
    congrArg (fun t => t.c1.val) h
  rw [mpNsmul_eval] at hc1
  have hlt : p < p ^ k := p_lt_pow_of_ge2 A.hp hk
  have h1lt : 1 < p ^ k := Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 1 < 2) A.hp) hlt
  simp only [mpBeta, mpZero, modFin, Nat.mod_eq_of_lt h1lt, Nat.mul_one, Nat.mod_eq_of_lt hlt,
             Nat.zero_mod] at hc1
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) A.hp
  omega

private theorem mpNsmul_p_higher_thm {p k : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (x : ModPkElem A k) (h0 : x.c0.val = 0) (h1 : x.c1.val = 0) :
    mpNsmul A k p x = mpZero A k := by
  rw [mpNsmul_eval]
  apply mpElem_ext
  · apply Fin.ext; simp [mpZero, modFin, h0]
  · apply Fin.ext; simp [mpZero, modFin, h1]
  · exact qNsmul_p A x.m00
  · exact qNsmul_p A x.m01
  · exact qNsmul_p A x.m10
  · exact qNsmul_p A x.m11

private theorem mpNotFlat_thm {p k : Nat} (hk : 2 ≤ k) {C : Type} (A : BocksteinFpAlg p C)
    (hq : ∃ q : DoubleQuot A, q ≠ qZero A) :
    ∃ x : ModPkElem A k, x ≠ mpZero A k ∧ mpNsmul A k p x = mpZero A k ∧
      ∀ y : ModPkElem A k, mpNsmul A k (p ^ (k - 1)) y ≠ x := by
  rcases hq with ⟨q, hqne⟩
  refine ⟨mpA00 A k q, ?_, ?_, ?_⟩
  · intro h
    have hm : (mpA00 A k q).m01 = (mpZero A k).m01 := congrArg ModPkElem.m01 h
    exact hqne hm
  · exact mpNsmul_p_higher_thm A (mpA00 A k q) (by simp [mpA00, modFin]) (by simp [mpA00, modFin])
  · intro y hy
    have hm : (mpNsmul A k (p ^ (k - 1)) y).m01 = (mpA00 A k q).m01 :=
      congrArg ModPkElem.m01 hy
    rw [mpNsmul_eval] at hm
    have hk1 : 1 ≤ k - 1 := by omega
    rw [qNsmul_pow A hk1 y.m01] at hm
    exact hqne hm.symm

private theorem mpA00_mul_A00_thm {p k : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (a b : DoubleQuot A) :
    mpMul A k (mpA00 A k a) (mpA00 A k b) = mpZero A k := by
  apply mpElem_ext <;>
    simp [mpMul, mpA00, mpZero, modFin, qNsmul_zero, qNsmul_zero_right,
          qTwistMul_zero_left, qTwistMul_zero_right, qAdd_zero]

private theorem mpA01_mul_A10_thm {p k : Nat} {C : Type} (A : BocksteinFpAlg p C)
    (c b : DoubleQuot A) :
    mpMul A k (mpA01 A k c) (mpA10 A k b) = mpZero A k := by
  apply mpElem_ext <;>
    simp [mpMul, mpA01, mpA10, mpZero, modFin, qNsmul_zero, qNsmul_zero_right,
          qTwistMul_zero_left, qTwistMul_zero_right, qAdd_zero]

private theorem mpA00_beta_A00_thm {p k : Nat} (hk : 1 ≤ k) {C : Type} (A : BocksteinFpAlg p C)
    (a b : DoubleQuot A) :
    mpMul A k (mpMul A k (mpA00 A k a) (mpBeta A k)) (mpA00 A k b) =
      mpA00 A k (qTwistMul A a b) := by
  have h1lt : 1 < p ^ k := one_lt_pow_of_alg hk A
  have h1mod : 1 % p ^ k = 1 := Nat.mod_eq_of_lt h1lt
  have hstep : mpMul A k (mpA00 A k a) (mpBeta A k) = mpA01 A k a := by
    apply mpElem_ext <;>
      simp [mpMul, mpA00, mpA01, mpBeta, modFin, h1mod, qNsmul_zero, qNsmul_one,
            qNsmul_zero_right, qTwistMul_zero_right, qAdd_zero, qZero_add]
  rw [hstep]
  apply mpElem_ext <;>
    simp [mpMul, mpA01, mpA00, modFin, qNsmul_zero, qNsmul_zero_right,
          qTwistMul_zero_left, qTwistMul_zero_right, qAdd_zero, qZero_add]

/-! ## Section 3: Concrete Instantiation `A_2^{<=9}` and `A_4^{<=9}` -/

private theorem foldFin_id_zero {n : Nat} :
    foldFin n 0 (fun acc (_ : Fin n) => acc) = 0 := by
  unfold foldFin
  suffices ∀ (k : Nat) (hk : k ≤ n),
      foldFin.go n (fun acc (_ : Fin n) => acc) k hk 0 = 0 from this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => exact ih (Nat.le_of_succ_le hk)

private theorem foldFin_go_xor {n : Nat} (k : Nat) (hk : k ≤ n) (init : Nat)
    (f : Fin n → Nat) :
    foldFin.go n (fun acc i => acc ^^^ f i) k hk init =
      init ^^^ foldFin.go n (fun acc i => acc ^^^ f i) k hk 0 := by
  induction k generalizing init with
  | zero => simp [foldFin.go]
  | succ k ih =>
    simp only [foldFin.go]
    rw [ih (Nat.le_of_succ_le hk) (init ^^^ f ⟨k, hk⟩),
        ih (Nat.le_of_succ_le hk) (0 ^^^ f ⟨k, hk⟩), Nat.zero_xor, Nat.xor_assoc]

private theorem foldFin_xor_add {n : Nat} (f g : Fin n → Nat) :
    foldFin n 0 (fun acc i => acc ^^^ (f i ^^^ g i)) =
      (foldFin n 0 (fun acc i => acc ^^^ f i)) ^^^ (foldFin n 0 (fun acc i => acc ^^^ g i)) := by
  unfold foldFin
  suffices ∀ (k : Nat) (hk : k ≤ n),
      foldFin.go n (fun acc i => acc ^^^ (f i ^^^ g i)) k hk 0 =
        (foldFin.go n (fun acc i => acc ^^^ f i) k hk 0) ^^^
        (foldFin.go n (fun acc i => acc ^^^ g i) k hk 0) from this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => simp [foldFin.go]
  | succ k ih =>
    simp only [foldFin.go]
    rw [foldFin_go_xor k _ (0 ^^^ (f ⟨k, hk⟩ ^^^ g ⟨k, hk⟩)) (fun i => f i ^^^ g i),
        foldFin_go_xor k _ (0 ^^^ f ⟨k, hk⟩) f,
        foldFin_go_xor k _ (0 ^^^ g ⟨k, hk⟩) g,
        Nat.zero_xor, Nat.zero_xor, Nat.zero_xor, ih]
    rw [Nat.xor_assoc (f ⟨k, hk⟩), ← Nat.xor_assoc (g ⟨k, hk⟩),
        Nat.xor_comm (g ⟨k, hk⟩) (foldFin.go n (fun acc i => acc ^^^ f i) k _ 0),
        Nat.xor_assoc, ← Nat.xor_assoc]

private theorem foldFin_xor_zero {n : Nat} :
    foldFin n 0 (fun acc (_ : Fin n) => acc ^^^ 0) = 0 := by
  have hfun : (fun acc (_ : Fin n) => acc ^^^ 0) = (fun acc (_ : Fin n) => acc) := by
    funext acc _; exact Nat.xor_zero acc
  rw [hfun]
  exact foldFin_id_zero

private theorem foldFin_xor_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    foldFin n 0 (fun acc i => acc ^^^ f i) = foldFin n 0 (fun acc i => acc ^^^ g i) := by
  have hfun : f = g := funext h
  rw [hfun]

private theorem foldFin_xor_single {n : Nat} (j : Fin n) (v : Nat) :
    foldFin n 0 (fun acc i => acc ^^^ (if i == j then v else 0)) = v := by
  unfold foldFin
  suffices ∀ (k : Nat) (hk : k ≤ n),
      foldFin.go n (fun acc i => acc ^^^ (if i == j then v else 0)) k hk 0 =
        if j.val < k then v else 0 by
    rw [this n (Nat.le_refl n), if_pos j.isLt]
  intro k hk
  induction k with
  | zero => simp [foldFin.go]
  | succ k ih =>
    simp only [foldFin.go]
    rw [foldFin_go_xor k _ _ (fun i => if i == j then v else 0), Nat.zero_xor, ih]
    by_cases hkj : k = j.val
    · have heq : (⟨k, hk⟩ : Fin n) = j := Fin.ext hkj
      have hnotlt : ¬ j.val < k := by omega
      have hlt : j.val < k + 1 := by omega
      simp [heq, hnotlt, hlt]
    · have hne : (⟨k, hk⟩ : Fin n) ≠ j := fun h => hkj (congrArg Fin.val h)
      have hbeq : ((⟨k, hk⟩ : Fin n) == j) = false := beq_false_of_ne hne
      have hiff : (j.val < k + 1) ↔ (j.val < k) := by omega
      simp [hbeq, hiff]

private theorem a2Get_testBit (x : A2Elem) (i : Fin 25) :
    a2Get x i = Nat.testBit x.val i.val := by
  unfold a2Get Nat.testBit
  rw [Nat.and_comm 1, Nat.and_one_is_mod]
  have hlt : (x.val >>> i.val) % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
  cases h : (x.val >>> i.val) % 2 with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; rfl

private theorem a2Get_ofMask (m : Nat) (i : Fin 25) :
    a2Get (a2OfMask m) i = Nat.testBit m i.val := by
  rw [a2Get_testBit]
  simp only [a2OfMask, Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and]

private theorem a2Get_xor (x y : A2Elem) (i : Fin 25) :
    a2Get (a2Add x y) i = xor (a2Get x i) (a2Get y i) := by
  unfold a2Add
  rw [a2Get_ofMask, a2Get_testBit, a2Get_testBit, Nat.testBit_xor]

private theorem a2Elem_ext_bits {x y : A2Elem} (h : ∀ i : Fin 25, a2Get x i = a2Get y i) :
    x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 25
  · have := h ⟨n, hn⟩
    rw [a2Get_testBit, a2Get_testBit] at this
    exact this
  · have hge : 25 ≤ n := Nat.le_of_not_lt hn
    have hx : Nat.testBit x.val n = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    have hy : Nat.testBit y.val n = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    rw [hx, hy]

private theorem a2Get_foldFin_xor {n : Nat} (f : Fin n → Nat) (b : Fin 25) :
    Nat.testBit (foldFin n 0 (fun acc i => acc ^^^ f i)) b.val =
      foldFin n false (fun acc i => xor acc (Nat.testBit (f i) b.val)) := by
  unfold foldFin
  suffices ∀ (k : Nat) (hk : k ≤ n) (init : Nat),
      Nat.testBit (foldFin.go n (fun acc i => acc ^^^ f i) k hk init) b.val =
        foldFin.go n (fun acc i => xor acc (Nat.testBit (f i) b.val)) k hk (Nat.testBit init b.val) by
    simpa using this n (Nat.le_refl n) 0
  intro k hk init
  induction k generalizing init with
  | zero => rfl
  | succ k ih =>
    simp only [foldFin.go]
    rw [ih (Nat.le_of_succ_le hk) (init ^^^ f ⟨k, hk⟩), Nat.testBit_xor]

private theorem a2Mul_eq_double_xor (x y : A2Elem) :
    a2Mul x y = a2OfMask (foldFin 25 0 (fun acc i => acc ^^^
      foldFin 25 0 (fun acc2 j => acc2 ^^^
        (if a2Get x i && a2Get y j then a2MulBasis i j else 0)))) := by
  unfold a2Mul
  apply congrArg a2OfMask
  have hinner : ∀ (i : Fin 25) (acc : Nat),
      (if a2Get x i then
        foldFin 25 acc (fun acc2 j => if a2Get y j then acc2 ^^^ a2MulBasis i j else acc2)
       else acc) =
      acc ^^^ foldFin 25 0 (fun acc2 j => acc2 ^^^ (if a2Get x i && a2Get y j then a2MulBasis i j else 0)) := by
    intro i acc
    cases hx : a2Get x i
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      rw [foldFin_xor_zero, Nat.xor_zero]
    · simp only [↓reduceIte, Bool.true_and]
      unfold foldFin
      have hfn : (fun acc2 j => if a2Get y j = true then acc2 ^^^ a2MulBasis i j else acc2) =
                 (fun acc2 j => acc2 ^^^ (if a2Get y j = true then a2MulBasis i j else 0)) := by
        funext acc2 j; cases a2Get y j <;> simp
      rw [hfn, foldFin_go_xor]
  unfold foldFin
  have hfun : (fun acc i => if a2Get x i = true then
        foldFin.go 25 (fun acc2 j => if a2Get y j = true then acc2 ^^^ a2MulBasis i j else acc2) 25 (Nat.le_refl 25) acc
      else acc) =
      (fun acc i => acc ^^^ foldFin.go 25 (fun acc2 j => acc2 ^^^ if (a2Get x i && a2Get y j) = true then a2MulBasis i j else 0) 25 (Nat.le_refl 25) 0) := by
    funext acc i
    exact hinner i acc
  rw [hfun]

/-- Linear extension of `a2MulBasis` on raw 25-bit masks. -/
private def a2MulMask (m1 m2 : Nat) : Nat :=
  foldFin 25 0 (fun acc i => acc ^^^
    foldFin 25 0 (fun acc2 j => acc2 ^^^
      (if Nat.testBit m1 i.val && Nat.testBit m2 j.val then a2MulBasis i j else 0)))

private theorem a2MulMask_zero_left (m : Nat) : a2MulMask 0 m = 0 := by
  unfold a2MulMask
  have h0 : ∀ i : Fin 25,
      foldFin 25 0 (fun acc2 j => acc2 ^^^ if (Nat.testBit 0 i.val && Nat.testBit m j.val) = true then a2MulBasis i j else 0) = 0 := by
    intro i; simp only [Nat.zero_testBit, Bool.false_and, Bool.false_eq_true, ↓reduceIte, foldFin_xor_zero]
  rw [foldFin_xor_congr _ (fun _ => 0) h0, foldFin_xor_zero]

private theorem a2MulMask_zero_right (m : Nat) : a2MulMask m 0 = 0 := by
  unfold a2MulMask
  have h0 : ∀ i : Fin 25,
      foldFin 25 0 (fun acc2 j => acc2 ^^^ if (Nat.testBit m i.val && Nat.testBit 0 j.val) = true then a2MulBasis i j else 0) = 0 := by
    intro i; simp only [Nat.zero_testBit, Bool.and_false, Bool.false_eq_true, ↓reduceIte, foldFin_xor_zero]
  rw [foldFin_xor_congr _ (fun _ => 0) h0, foldFin_xor_zero]

private theorem a2MulMask_lt (m1 m2 : Nat) : a2MulMask m1 m2 < 2 ^ 25 := by
  have hbas : ∀ i j : Fin 25, a2MulBasis i j < 2 ^ 25 := by decide
  have hfold : ∀ (n : Nat) (f : Fin n → Nat), (∀ i, f i < 2 ^ 25) →
      foldFin n 0 (fun acc i => acc ^^^ f i) < 2 ^ 25 := by
    intro n f hf
    unfold foldFin
    suffices ∀ (k : Nat) (hk : k ≤ n) (init : Nat), init < 2 ^ 25 →
        foldFin.go n (fun acc i => acc ^^^ f i) k hk init < 2 ^ 25 from
      this n (Nat.le_refl n) 0 (by decide : 0 < 2 ^ 25)
    intro k hk init hinit
    induction k generalizing init with
    | zero => exact hinit
    | succ k ih =>
      simp only [foldFin.go]
      exact ih (Nat.le_of_succ_le hk) _ (Nat.xor_lt_two_pow hinit (hf ⟨k, hk⟩))
  apply hfold; intro i; apply hfold; intro j
  split
  · exact hbas i j
  · decide

private theorem a2Mul_eq_mask (x y : A2Elem) :
    a2Mul x y = a2OfMask (a2MulMask x.val y.val) := by
  rw [a2Mul_eq_double_xor]
  unfold a2MulMask
  apply congrArg a2OfMask
  apply foldFin_xor_congr; intro i
  apply foldFin_xor_congr; intro j
  rw [a2Get_testBit, a2Get_testBit]

private theorem a2MulMask_xor_left (m1 m2 m3 : Nat) :
    a2MulMask (m1 ^^^ m2) m3 = a2MulMask m1 m3 ^^^ a2MulMask m2 m3 := by
  unfold a2MulMask
  rw [← foldFin_xor_add]
  apply foldFin_xor_congr; intro i
  rw [← foldFin_xor_add]
  apply foldFin_xor_congr; intro j
  rw [Nat.testBit_xor]
  cases Nat.testBit m1 i.val <;> cases Nat.testBit m2 i.val <;> cases Nat.testBit m3 j.val <;> simp

private theorem a2MulMask_xor_right (m1 m2 m3 : Nat) :
    a2MulMask m1 (m2 ^^^ m3) = a2MulMask m1 m2 ^^^ a2MulMask m1 m3 := by
  unfold a2MulMask
  rw [← foldFin_xor_add]
  apply foldFin_xor_congr; intro i
  rw [← foldFin_xor_add]
  apply foldFin_xor_congr; intro j
  rw [Nat.testBit_xor]
  cases Nat.testBit m1 i.val <;> cases Nat.testBit m2 j.val <;> cases Nat.testBit m3 j.val <;> simp

private theorem a2MulMask_fold_left {n : Nat} (f : Fin n → Nat) (m : Nat) :
    a2MulMask (foldFin n 0 (fun acc i => acc ^^^ f i)) m =
      foldFin n 0 (fun acc i => acc ^^^ a2MulMask (f i) m) := by
  unfold foldFin
  suffices ∀ (k : Nat) (hk : k ≤ n),
      a2MulMask (foldFin.go n (fun acc i => acc ^^^ f i) k hk 0) m =
        foldFin.go n (fun acc i => acc ^^^ a2MulMask (f i) m) k hk 0 from
    this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => exact a2MulMask_zero_left m
  | succ k ih =>
    simp only [foldFin.go]
    rw [foldFin_go_xor k _ _ f, Nat.zero_xor, a2MulMask_xor_left, ih (Nat.le_of_succ_le hk)]
    symm
    rw [foldFin_go_xor k _ _ (fun i => a2MulMask (f i) m), Nat.zero_xor]

private theorem a2MulMask_fold_right {n : Nat} (m : Nat) (f : Fin n → Nat) :
    a2MulMask m (foldFin n 0 (fun acc i => acc ^^^ f i)) =
      foldFin n 0 (fun acc i => acc ^^^ a2MulMask m (f i)) := by
  unfold foldFin
  suffices ∀ (k : Nat) (hk : k ≤ n),
      a2MulMask m (foldFin.go n (fun acc i => acc ^^^ f i) k hk 0) =
        foldFin.go n (fun acc i => acc ^^^ a2MulMask m (f i)) k hk 0 from
    this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => exact a2MulMask_zero_right m
  | succ k ih =>
    simp only [foldFin.go]
    rw [foldFin_go_xor k _ _ f, Nat.zero_xor, a2MulMask_xor_right, ih (Nat.le_of_succ_le hk)]
    symm
    rw [foldFin_go_xor k _ _ (fun i => a2MulMask m (f i)), Nat.zero_xor]

private theorem a2MulMask_bit (i j : Fin 25) :
    a2MulMask (a2Bit i) (a2Bit j) = a2MulBasis i j := by
  unfold a2MulMask a2Bit
  have hbit : ∀ (a b : Fin 25), Nat.testBit (1 <<< a.val) b.val = (b == a) := by decide
  rw [foldFin_xor_congr _ (fun i' => if i' == i then a2MulBasis i' j else 0) (fun i' => by
    have hi := hbit i i'
    cases h : (i' == i)
    · simp only [hi, h, Bool.false_and, Bool.false_eq_true, ↓reduceIte, foldFin_xor_zero]
    · simp only [hi, h, Bool.true_and, ↓reduceIte]
      have hinner : ∀ j' : Fin 25,
          (if Nat.testBit (1 <<< j.val) j'.val = true then a2MulBasis i' j' else 0) =
          (if j' == j then a2MulBasis i' j else 0) := by
        intro j'; rw [hbit j j']; cases hj : (j' == j)
        · rfl
        · have heq : j' = j := eq_of_beq hj; subst heq; rfl
      rw [foldFin_xor_congr _ _ hinner, foldFin_xor_single])]
  have houter : ∀ i' : Fin 25,
      (if i' == i then a2MulBasis i' j else 0) = (if i' == i then a2MulBasis i j else 0) := by
    intro i'; cases hi : (i' == i)
    · rfl
    · have heq : i' = i := eq_of_beq hi; subst heq; rfl
  rw [foldFin_xor_congr _ _ houter, foldFin_xor_single]

private theorem a2Mask_decomp (m : Nat) (hm : m < 2 ^ 25) :
    m = foldFin 25 0 (fun acc i => acc ^^^ (if Nat.testBit m i.val then a2Bit i else 0)) := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 25
  · let bf : Fin 25 := ⟨b, hb⟩
    change Nat.testBit m bf.val =
      Nat.testBit (foldFin 25 0 (fun acc i => acc ^^^ (if Nat.testBit m i.val then a2Bit i else 0))) bf.val
    rw [a2Get_foldFin_xor]
    have htb_all : ∀ (a b : Fin 25), Nat.testBit (a2Bit a) b.val = (b == a) := by decide
    have hbit : ∀ (i : Fin 25),
        Nat.testBit (if Nat.testBit m i.val = true then a2Bit i else 0) bf.val =
          if i == bf then Nat.testBit m bf.val else false := by
      intro i
      by_cases heq : i = bf
      · subst heq
        cases Nat.testBit m bf.val <;> simp [htb_all]
      · have hne1 : (i == bf) = false := beq_false_of_ne heq
        have hne2 : (bf == i) = false := beq_false_of_ne (Ne.symm heq)
        cases Nat.testBit m i.val <;> simp [htb_all, hne1, hne2]
    have hgo_all : ∀ (k : Nat) (hk : k ≤ 25) (init : Bool),
        foldFin.go 25 (fun acc i => xor acc (Nat.testBit (if Nat.testBit m i.val = true then a2Bit i else 0) bf.val)) k hk init =
        xor init (foldFin.go 25 (fun acc i => xor acc (Nat.testBit (if Nat.testBit m i.val = true then a2Bit i else 0) bf.val)) k hk false) := by
      intro k
      induction k with
      | zero => intro _ init; simp [foldFin.go]
      | succ k' ih' =>
        intro hk' init
        simp only [foldFin.go]
        rw [ih' (Nat.le_of_succ_le hk') (xor init _), ih' (Nat.le_of_succ_le hk') (xor false _),
            Bool.false_xor, Bool.xor_assoc]
    have hfold_bool : ∀ (k : Nat) (hk : k ≤ 25),
        foldFin.go 25 (fun acc i => xor acc (Nat.testBit (if Nat.testBit m i.val = true then a2Bit i else 0) bf.val)) k hk false =
          if bf.val < k then Nat.testBit m bf.val else false := by
      intro k hk
      induction k with
      | zero => simp [foldFin.go]
      | succ k ih =>
        simp only [foldFin.go]
        rw [hgo_all k (Nat.le_of_succ_le hk), Bool.false_xor, ih (Nat.le_of_succ_le hk), hbit ⟨k, hk⟩]
        by_cases hkb : k = bf.val
        · have heq : (⟨k, hk⟩ : Fin 25) = bf := Fin.ext hkb
          have hnot : ¬ bf.val < k := by omega
          have hlt : bf.val < k + 1 := by omega
          simp [heq, hnot, hlt]
        · have hne : (⟨k, hk⟩ : Fin 25) ≠ bf := fun h => hkb (congrArg Fin.val h)
          have hbeq : ((⟨k, hk⟩ : Fin 25) == bf) = false := beq_false_of_ne hne
          have hiff : (bf.val < k + 1) ↔ (bf.val < k) := by omega
          simp [hbeq, hiff]
    unfold foldFin
    rw [hfold_bool 25 (Nat.le_refl 25), if_pos bf.isLt]
  · have hge : 25 ≤ b := Nat.le_of_not_lt hb
    have hL : Nat.testBit m b = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    have hlt : foldFin 25 0 (fun acc i => acc ^^^ if Nat.testBit m i.val = true then a2Bit i else 0) < 2 ^ 25 := by
      have hbitlt : ∀ i : Fin 25, a2Bit i < 2 ^ 25 := by decide
      unfold foldFin
      suffices ∀ (k : Nat) (hk : k ≤ 25) (init : Nat), init < 2 ^ 25 →
          foldFin.go 25 (fun acc i => acc ^^^ if Nat.testBit m i.val = true then a2Bit i else 0) k hk init < 2 ^ 25 from
        this 25 (Nat.le_refl 25) 0 (by decide : 0 < 2 ^ 25)
      intro k hk init hinit
      induction k generalizing init with
      | zero => exact hinit
      | succ k ih =>
        simp only [foldFin.go]
        apply ih (Nat.le_of_succ_le hk)
        apply Nat.xor_lt_two_pow hinit
        split
        · exact hbitlt ⟨k, hk⟩
        · decide
    have hR : Nat.testBit (foldFin 25 0 (fun acc i => acc ^^^ if Nat.testBit m i.val = true then a2Bit i else 0)) b = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    rw [hL, hR]

/-- Fast single-loop right multiplication of a mask by a basis element. -/
private def a2MulMaskBasisR (m : Nat) (k : Fin 25) : Nat :=
  foldFin 25 0 (fun acc i => acc ^^^ (if Nat.testBit m i.val then a2MulBasis i k else 0))

/-- Fast single-loop left multiplication of a basis element by a mask. -/
private def a2MulMaskBasisL (i : Fin 25) (m : Nat) : Nat :=
  foldFin 25 0 (fun acc j => acc ^^^ (if Nat.testBit m j.val then a2MulBasis i j else 0))

private theorem a2MulMask_eq_R (m : Nat) (k : Fin 25) :
    a2MulMask m (a2Bit k) = a2MulMaskBasisR m k := by
  unfold a2MulMask a2MulMaskBasisR a2Bit
  have hbit : ∀ (a b : Fin 25), Nat.testBit (1 <<< a.val) b.val = (b == a) := by decide
  apply foldFin_xor_congr; intro i
  cases hm : Nat.testBit m i.val
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, foldFin_xor_zero]
  · simp only [Bool.true_and, ↓reduceIte]
    have hinner : ∀ j : Fin 25,
        (if Nat.testBit (1 <<< k.val) j.val = true then a2MulBasis i j else 0) =
        (if j == k then a2MulBasis i k else 0) := by
      intro j; rw [hbit k j]; cases hj : (j == k)
      · rfl
      · have heq : j = k := eq_of_beq hj; subst heq; rfl
    rw [foldFin_xor_congr _ _ hinner, foldFin_xor_single]

private theorem a2MulMask_eq_L (i : Fin 25) (m : Nat) :
    a2MulMask (a2Bit i) m = a2MulMaskBasisL i m := by
  unfold a2MulMask a2MulMaskBasisL a2Bit
  have hbit : ∀ (a b : Fin 25), Nat.testBit (1 <<< a.val) b.val = (b == a) := by decide
  rw [foldFin_xor_congr _ (fun i' => if i' == i then
      foldFin 25 0 (fun acc2 j => acc2 ^^^ if Nat.testBit m j.val = true then a2MulBasis i j else 0)
    else 0) (fun i' => by
    rw [hbit i i']
    cases hi : (i' == i)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, foldFin_xor_zero]
    · have heq : i' = i := eq_of_beq hi; subst heq; simp only [Bool.true_and, ↓reduceIte])]
  rw [foldFin_xor_single]

private theorem a2MulBasis_deg :
    ∀ i j b : Fin 25, Nat.testBit (a2MulBasis i j) b.val = true →
      a2MonDeg b = a2MonDeg i + a2MonDeg j := by
  decide

private theorem a2MulMask_basis_assoc_le9 :
    ∀ i j k : Fin 25,
      a2MonDeg i + a2MonDeg j + a2MonDeg k ≤ 9 →
      a2MulMaskBasisR (a2MulBasis i j) k = a2MulMaskBasisL i (a2MulBasis j k) := by
  decide

private theorem a2MulMask_basis_assoc (i j k : Fin 25) :
    a2MulMask (a2MulBasis i j) (a2Bit k) = a2MulMask (a2Bit i) (a2MulBasis j k) := by
  rw [a2MulMask_eq_R, a2MulMask_eq_L]
  by_cases hdeg : a2MonDeg i + a2MonDeg j + a2MonDeg k ≤ 9
  · exact a2MulMask_basis_assoc_le9 i j k hdeg
  · have hgt : a2MonDeg i + a2MonDeg j + a2MonDeg k > 9 := Nat.gt_of_not_le hdeg
    have hL : a2MulMaskBasisR (a2MulBasis i j) k = 0 := by
      unfold a2MulMaskBasisR
      have hz : ∀ m : Fin 25, (if Nat.testBit (a2MulBasis i j) m.val = true then a2MulBasis m k else 0) = 0 := by
        intro m
        cases hm : Nat.testBit (a2MulBasis i j) m.val
        · rfl
        · simp only [↓reduceIte]
          have hdm := a2MulBasis_deg i j m hm
          unfold a2MulBasis
          have hgt2 : a2MonDeg m + a2MonDeg k > 9 := by omega
          simp [hgt2]
      rw [foldFin_xor_congr _ (fun _ => 0) hz, foldFin_xor_zero]
    have hR : a2MulMaskBasisL i (a2MulBasis j k) = 0 := by
      unfold a2MulMaskBasisL
      have hz : ∀ m : Fin 25, (if Nat.testBit (a2MulBasis j k) m.val = true then a2MulBasis i m else 0) = 0 := by
        intro m
        cases hm : Nat.testBit (a2MulBasis j k) m.val
        · rfl
        · simp only [↓reduceIte]
          have hdm := a2MulBasis_deg j k m hm
          unfold a2MulBasis
          have hgt2 : a2MonDeg i + a2MonDeg m > 9 := by omega
          simp [hgt2]
      rw [foldFin_xor_congr _ (fun _ => 0) hz, foldFin_xor_zero]
    rw [hL, hR]

private theorem a2MulMask_assoc (m1 m2 m3 : Nat) (h1 : m1 < 2 ^ 25) (h2 : m2 < 2 ^ 25) (h3 : m3 < 2 ^ 25) :
    a2MulMask (a2MulMask m1 m2) m3 = a2MulMask m1 (a2MulMask m2 m3) := by
  let d1 := a2Mask_decomp m1 h1
  let d2 := a2Mask_decomp m2 h2
  let d3 := a2Mask_decomp m3 h3
  have hL : a2MulMask (a2MulMask m1 m2) m3 =
      foldFin 25 0 (fun acc k => acc ^^^
        foldFin 25 0 (fun acc2 j => acc2 ^^^
          foldFin 25 0 (fun acc3 i => acc3 ^^^
            a2MulMask (a2MulMask (if Nat.testBit m1 i.val = true then a2Bit i else 0)
                                 (if Nat.testBit m2 j.val = true then a2Bit j else 0))
                      (if Nat.testBit m3 k.val = true then a2Bit k else 0)))) := by
    calc a2MulMask (a2MulMask m1 m2) m3
        = a2MulMask (a2MulMask (foldFin 25 0 (fun acc i => acc ^^^ if Nat.testBit m1 i.val = true then a2Bit i else 0))
                               (foldFin 25 0 (fun acc j => acc ^^^ if Nat.testBit m2 j.val = true then a2Bit j else 0)))
                    (foldFin 25 0 (fun acc k => acc ^^^ if Nat.testBit m3 k.val = true then a2Bit k else 0)) := by
            rw [← d1, ← d2, ← d3]
      _ = _ := by simp only [a2MulMask_fold_left, a2MulMask_fold_right]
  have hR : a2MulMask m1 (a2MulMask m2 m3) =
      foldFin 25 0 (fun acc k => acc ^^^
        foldFin 25 0 (fun acc2 j => acc2 ^^^
          foldFin 25 0 (fun acc3 i => acc3 ^^^
            a2MulMask (if Nat.testBit m1 i.val = true then a2Bit i else 0)
                      (a2MulMask (if Nat.testBit m2 j.val = true then a2Bit j else 0)
                                 (if Nat.testBit m3 k.val = true then a2Bit k else 0))))) := by
    calc a2MulMask m1 (a2MulMask m2 m3)
        = a2MulMask (foldFin 25 0 (fun acc i => acc ^^^ if Nat.testBit m1 i.val = true then a2Bit i else 0))
                    (a2MulMask (foldFin 25 0 (fun acc j => acc ^^^ if Nat.testBit m2 j.val = true then a2Bit j else 0))
                               (foldFin 25 0 (fun acc k => acc ^^^ if Nat.testBit m3 k.val = true then a2Bit k else 0))) := by
            rw [← d1, ← d2, ← d3]
      _ = _ := by simp only [a2MulMask_fold_left, a2MulMask_fold_right]
  rw [hL, hR]
  apply foldFin_xor_congr; intro k
  apply foldFin_xor_congr; intro j
  apply foldFin_xor_congr; intro i
  cases hi : Nat.testBit m1 i.val <;> cases hj : Nat.testBit m2 j.val <;> cases hk : Nat.testBit m3 k.val
  · simp [a2MulMask_zero_right]
  · simp [a2MulMask_zero_left, a2MulMask_zero_right]
  · simp [a2MulMask_zero_right]
  · simp [a2MulMask_zero_left]
  · simp [a2MulMask_zero_right]
  · simp [a2MulMask_zero_left, a2MulMask_zero_right]
  · simp [a2MulMask_zero_right]
  · simp only [↓reduceIte, a2MulMask_bit]
    exact a2MulMask_basis_assoc i j k

private theorem a2MulBasis_one_left : ∀ i : Fin 25, a2MulBasis ⟨0, by decide⟩ i = a2Bit i := by
  decide

private theorem a2MulBasis_one_right : ∀ i : Fin 25, a2MulBasis i ⟨0, by decide⟩ = a2Bit i := by
  decide

private theorem a2Alg_exists :
    ∃ A2 : BocksteinFpAlg 2 A2Elem,
      A2.zero = a2OfMask 0 ∧
      A2.one = a2Basis ⟨0, by decide⟩ ∧
      A2.add = a2Add ∧
      A2.mul = a2Mul ∧
      A2.homog = a2Homog ∧
      A2.beta = a2Sq1 := by
  have hadd_assoc : ∀ a b c : A2Elem, a2Add (a2Add a b) c = a2Add a (a2Add b c) := by
    intro a b c; apply a2Elem_ext_bits; intro i
    simp [a2Get_xor]
  have hadd_comm : ∀ a b : A2Elem, a2Add a b = a2Add b a := by
    intro a b; apply a2Elem_ext_bits; intro i
    simp [a2Get_xor, Bool.xor_comm]
  have hzero_add : ∀ a : A2Elem, a2Add (a2OfMask 0) a = a := by
    intro a; apply a2Elem_ext_bits; intro i
    simp [a2Get_xor, a2Get_ofMask]
  have hadd_self : ∀ a : A2Elem, a2Add a a = a2OfMask 0 := by
    intro a; apply a2Elem_ext_bits; intro i
    simp [a2Get_xor, a2Get_ofMask]
  have hchar2 : ∀ a : A2Elem, nsmulOf (a2OfMask 0) a2Add 2 a = a2OfMask 0 := by
    intro a
    change a2Add (a2Add (a2OfMask 0) a) a = a2OfMask 0
    rw [hzero_add, hadd_self]
  have hmul_assoc : ∀ a b c : A2Elem, a2Mul (a2Mul a b) c = a2Mul a (a2Mul b c) := by
    intro a b c
    rw [a2Mul_eq_mask, a2Mul_eq_mask, a2Mul_eq_mask, a2Mul_eq_mask]
    apply Fin.ext
    simp only [a2OfMask, Nat.mod_eq_of_lt (a2MulMask_lt _ _)]
    exact a2MulMask_assoc a.val b.val c.val a.isLt b.isLt c.isLt
  have hone_mul : ∀ a : A2Elem, a2Mul (a2Basis ⟨0, by decide⟩) a = a := by
    intro a
    rw [a2Mul_eq_mask]
    have h0 : (a2Basis ⟨0, by decide⟩).val = a2Bit ⟨0, by decide⟩ := rfl
    rw [h0]
    apply Fin.ext
    simp only [a2OfMask, Nat.mod_eq_of_lt (a2MulMask_lt _ _)]
    calc a2MulMask (a2Bit ⟨0, by decide⟩) a.val
        = a2MulMask (a2Bit ⟨0, by decide⟩) (foldFin 25 0 (fun acc i => acc ^^^ if Nat.testBit a.val i.val = true then a2Bit i else 0)) :=
            congrArg (a2MulMask (a2Bit ⟨0, by decide⟩)) (a2Mask_decomp a.val a.isLt)
      _ = foldFin 25 0 (fun acc i => acc ^^^ a2MulMask (a2Bit ⟨0, by decide⟩) (if Nat.testBit a.val i.val = true then a2Bit i else 0)) :=
            a2MulMask_fold_right _ _
      _ = foldFin 25 0 (fun acc i => acc ^^^ if Nat.testBit a.val i.val = true then a2Bit i else 0) := by
            apply foldFin_xor_congr; intro i
            cases Nat.testBit a.val i.val
            · simp [a2MulMask_zero_right]
            · simp only [↓reduceIte, a2MulMask_bit, a2MulBasis_one_left]
      _ = a.val := (a2Mask_decomp a.val a.isLt).symm
  have hmul_one : ∀ a : A2Elem, a2Mul a (a2Basis ⟨0, by decide⟩) = a := by
    intro a
    rw [a2Mul_eq_mask]
    have h0 : (a2Basis ⟨0, by decide⟩).val = a2Bit ⟨0, by decide⟩ := rfl
    rw [h0]
    apply Fin.ext
    simp only [a2OfMask, Nat.mod_eq_of_lt (a2MulMask_lt _ _)]
    calc a2MulMask a.val (a2Bit ⟨0, by decide⟩)
        = a2MulMask (foldFin 25 0 (fun acc i => acc ^^^ if Nat.testBit a.val i.val = true then a2Bit i else 0)) (a2Bit ⟨0, by decide⟩) :=
            congrArg (fun m => a2MulMask m (a2Bit ⟨0, by decide⟩)) (a2Mask_decomp a.val a.isLt)
      _ = foldFin 25 0 (fun acc i => acc ^^^ a2MulMask (if Nat.testBit a.val i.val = true then a2Bit i else 0) (a2Bit ⟨0, by decide⟩)) :=
            a2MulMask_fold_left _ _
      _ = foldFin 25 0 (fun acc i => acc ^^^ if Nat.testBit a.val i.val = true then a2Bit i else 0) := by
            apply foldFin_xor_congr; intro i
            cases Nat.testBit a.val i.val
            · simp [a2MulMask_zero_left]
            · simp only [↓reduceIte, a2MulMask_bit, a2MulBasis_one_right]
      _ = a.val := (a2Mask_decomp a.val a.isLt).symm
  have hldist : ∀ a b c : A2Elem, a2Mul a (a2Add b c) = a2Add (a2Mul a b) (a2Mul a c) := by
    intro a b c
    rw [a2Mul_eq_mask, a2Mul_eq_mask, a2Mul_eq_mask]
    have hbc : (a2Add b c).val = b.val ^^^ c.val :=
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow b.isLt c.isLt)
    rw [hbc, a2MulMask_xor_right]
    apply Fin.ext
    simp only [a2Add, a2OfMask, Nat.mod_eq_of_lt (a2MulMask_lt _ _)]
  have hrdist : ∀ a b c : A2Elem, a2Mul (a2Add a b) c = a2Add (a2Mul a c) (a2Mul b c) := by
    intro a b c
    rw [a2Mul_eq_mask, a2Mul_eq_mask, a2Mul_eq_mask]
    have hab : (a2Add a b).val = a.val ^^^ b.val :=
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt)
    rw [hab, a2MulMask_xor_left]
    apply Fin.ext
    simp only [a2Add, a2OfMask, Nat.mod_eq_of_lt (a2MulMask_lt _ _)]
  have hhom_zero : ∀ d, a2Homog d (a2OfMask 0) := by
    intro d i hi; rw [a2Get_ofMask] at hi; simp at hi
  have hhom_add : ∀ d a b, a2Homog d a → a2Homog d b → a2Homog d (a2Add a b) := by
    intro d a b ha hb i hi
    rw [a2Get_xor] at hi
    cases hai : a2Get a i <;> cases hbi : a2Get b i
    · simp [hai, hbi] at hi
    · exact hb i hbi
    · exact ha i hai
    · simp [hai, hbi] at hi
  have hhom_one : a2Homog 0 (a2Basis ⟨0, by decide⟩) := by
    intro i hi
    have hcheck : ∀ i : Fin 25, a2Get (a2Basis ⟨0, by decide⟩) i = true → a2MonDeg i = 0 := by decide
    exact hcheck i hi
  have hhom_beta : a2Homog 1 a2Sq1 := by
    intro i hi
    have hcheck : ∀ i : Fin 25, a2Get a2Sq1 i = true → a2MonDeg i = 1 := by decide
    exact hcheck i hi
  have hhom_mul : ∀ i j a b, a2Homog i a → a2Homog j b → a2Homog (i + j) (a2Mul a b) := by
    intro d1 d2 a b ha hb m hm
    rw [a2Mul_eq_mask, a2Get_ofMask] at hm
    unfold a2MulMask at hm
    rw [a2Get_foldFin_xor] at hm
    have hex : ∀ {n : Nat} (f : Fin n → Bool),
        foldFin n false (fun acc idx => xor acc (f idx)) = true → ∃ idx, f idx = true := by
      intro n f hf
      unfold foldFin at hf
      suffices ∀ (k : Nat) (hk : k ≤ n) (init : Bool),
          foldFin.go n (fun acc idx => xor acc (f idx)) k hk init = true →
            init = true ∨ ∃ idx : Fin n, f idx = true by
        rcases this n (Nat.le_refl n) false hf with h | h
        · cases h
        · exact h
      intro k hk init hgo
      induction k generalizing init with
      | zero => exact Or.inl hgo
      | succ k ih =>
        simp only [foldFin.go] at hgo
        rcases ih (Nat.le_of_succ_le hk) (xor init (f ⟨k, hk⟩)) hgo with h1 | h2
        · cases hi : init
          · simp [hi] at h1; exact Or.inr ⟨⟨k, hk⟩, h1⟩
          · exact Or.inl rfl
        · exact Or.inr h2
    rcases hex _ hm with ⟨i, hi⟩
    rw [a2Get_foldFin_xor] at hi
    rcases hex _ hi with ⟨j, hj⟩
    cases hai : Nat.testBit a.val i.val
    · simp [hai] at hj
    · cases hbj : Nat.testBit b.val j.val
      · simp [hai, hbj] at hj
      · simp only [hai, hbj, Bool.and_self, ↓reduceIte] at hj
        have hdi : a2MonDeg i = d1 := ha i (by rw [a2Get_testBit]; exact hai)
        have hdj : a2MonDeg j = d2 := hb j (by rw [a2Get_testBit]; exact hbj)
        rw [a2MulBasis_deg i j m hj, hdi, hdj]
  have hbeta_sq : a2Mul a2Sq1 a2Sq1 = a2OfMask 0 := by decide
  exact ⟨{
    hp := Nat.le_refl 2
    zero := a2OfMask 0
    one := a2Basis ⟨0, by decide⟩
    add := a2Add
    neg := id
    mul := a2Mul
    add_assoc := hadd_assoc
    add_comm := hadd_comm
    zero_add := hzero_add
    add_left_neg := hadd_self
    mul_assoc := hmul_assoc
    one_mul := hone_mul
    mul_one := hmul_one
    left_distrib := hldist
    right_distrib := hrdist
    char_p := hchar2
    homog := a2Homog
    homog_zero := hhom_zero
    homog_add := hhom_add
    homog_neg := fun _ _ h => h
    homog_one := hhom_one
    homog_mul := hhom_mul
    beta := a2Sq1
    homog_beta := hhom_beta
    beta_sq := hbeta_sq }, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Bit 21 (`Sq^6 Sq^3`) never appears in `Sq^1 * e_i` or `e_i * Sq^1` for any basis element `e_i`. -/
private theorem a2Bit21_sq1_vanish :
    ∀ i : Fin 25,
      Nat.testBit (a2MulBasis ⟨1, by decide⟩ i) 21 = false ∧
      Nat.testBit (a2MulBasis i ⟨1, by decide⟩) 21 = false := by
  decide

private theorem a2Get21_mul_sq1_left (x : A2Elem) :
    a2Get (a2Mul a2Sq1 x) ⟨21, by decide⟩ = false := by
  rw [a2Mul_eq_mask, a2Get_ofMask]
  have h0 : a2Sq1.val = a2Bit ⟨1, by decide⟩ := rfl
  rw [h0, a2Mask_decomp x.val x.isLt, a2MulMask_fold_right, a2Get_foldFin_xor]
  have hall : ∀ i : Fin 25,
      Nat.testBit (a2MulMask (a2Bit ⟨1, by decide⟩) (if Nat.testBit x.val i.val = true then a2Bit i else 0)) 21 = false := by
    intro i
    cases Nat.testBit x.val i.val
    · simp only [Bool.false_eq_true, ↓reduceIte, a2MulMask_zero_right, Nat.zero_testBit]
    · simp only [↓reduceIte, a2MulMask_bit]
      exact (a2Bit21_sq1_vanish i).1
  unfold foldFin
  suffices ∀ (k : Nat) (hk : k ≤ 25),
      foldFin.go 25 (fun acc i => xor acc (Nat.testBit (a2MulMask (a2Bit ⟨1, by decide⟩) (if Nat.testBit x.val i.val = true then a2Bit i else 0)) 21)) k hk false = false from
    this 25 (Nat.le_refl 25)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [foldFin.go, hall ⟨k, hk⟩, Bool.xor_false]
    exact ih _

private theorem a2Get21_mul_sq1_right (y : A2Elem) :
    a2Get (a2Mul y a2Sq1) ⟨21, by decide⟩ = false := by
  rw [a2Mul_eq_mask, a2Get_ofMask]
  have h0 : a2Sq1.val = a2Bit ⟨1, by decide⟩ := rfl
  rw [h0, a2Mask_decomp y.val y.isLt, a2MulMask_fold_left, a2Get_foldFin_xor]
  have hall : ∀ i : Fin 25,
      Nat.testBit (a2MulMask (if Nat.testBit y.val i.val = true then a2Bit i else 0) (a2Bit ⟨1, by decide⟩)) 21 = false := by
    intro i
    cases Nat.testBit y.val i.val
    · simp only [Bool.false_eq_true, ↓reduceIte, a2MulMask_zero_left, Nat.zero_testBit]
    · simp only [↓reduceIte, a2MulMask_bit]
      exact (a2Bit21_sq1_vanish i).2
  unfold foldFin
  suffices ∀ (k : Nat) (hk : k ≤ 25),
      foldFin.go 25 (fun acc i => xor acc (Nat.testBit (a2MulMask (if Nat.testBit y.val i.val = true then a2Bit i else 0) (a2Bit ⟨1, by decide⟩)) 21)) k hk false = false from
    this 25 (Nat.le_refl 25)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [foldFin.go, hall ⟨k, hk⟩, Bool.xor_false]
    exact ih _

private theorem a2Get21_nsmul_one (c : Nat) :
    a2Get (nsmulOf (a2OfMask 0) a2Add c (a2Basis ⟨0, by decide⟩)) ⟨21, by decide⟩ = false := by
  induction c with
  | zero => decide
  | succ c ih =>
    change a2Get (a2Add (nsmulOf (a2OfMask 0) a2Add c (a2Basis ⟨0, by decide⟩)) (a2Basis ⟨0, by decide⟩)) ⟨21, by decide⟩ = false
    rw [a2Get_xor, ih]
    decide

private theorem a2Basis0_other :
    ∀ i : Fin 25, i ≠ ⟨0, by decide⟩ → a2Get (a2Basis ⟨0, by decide⟩) i = false := by
  decide

private theorem a2Sq1_other :
    ∀ i : Fin 25, i ≠ ⟨1, by decide⟩ → a2Get a2Sq1 i = false := by
  decide

private theorem a2Homog_deg0_eq (a : A2Elem) (h : a2Homog 0 a) :
    a = a2OfMask 0 ∨ a = a2Basis ⟨0, by decide⟩ := by
  have hother : ∀ i : Fin 25, i ≠ ⟨0, by decide⟩ → a2MonDeg i ≠ 0 := by decide
  cases h0 : a2Get a ⟨0, by decide⟩
  · left
    apply a2Elem_ext_bits; intro i
    by_cases hi : i = ⟨0, by decide⟩
    · subst hi; rw [h0]; decide
    · cases hai : a2Get a i
      · simp [a2Get_ofMask]
      · exact absurd (h i hai) (hother i hi)
  · right
    apply a2Elem_ext_bits; intro i
    by_cases hi : i = ⟨0, by decide⟩
    · subst hi; rw [h0]; decide
    · cases hai : a2Get a i
      · rw [a2Basis0_other i hi]
      · exact absurd (h i hai) (hother i hi)

private theorem a2Homog_deg1_eq (a : A2Elem) (h : a2Homog 1 a) :
    a = a2OfMask 0 ∨ a = a2Sq1 := by
  have hother : ∀ i : Fin 25, i ≠ ⟨1, by decide⟩ → a2MonDeg i ≠ 1 := by decide
  cases h1 : a2Get a ⟨1, by decide⟩
  · left
    apply a2Elem_ext_bits; intro i
    by_cases hi : i = ⟨1, by decide⟩
    · subst hi; rw [h1]; decide
    · cases hai : a2Get a i
      · simp [a2Get_ofMask]
      · exact absurd (h i hai) (hother i hi)
  · right
    apply a2Elem_ext_bits; intro i
    by_cases hi : i = ⟨1, by decide⟩
    · subst hi; rw [h1]; decide
    · cases hai : a2Get a i
      · rw [a2Sq1_other i hi]
      · exact absurd (h i hai) (hother i hi)

/-! ## Section 4: All-Degree Milnor--Koszul Bockstein Acyclicity -/

private theorem ab_add_zero (M : AbGroupBasic) (a : M.Carrier) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

private theorem ab_add_right_neg (M : AbGroupBasic) (a : M.Carrier) : M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem ab_neg_eq (M : AbGroupBasic) {a b : M.Carrier} (h : M.add a b = M.zero) :
    a = M.neg b := by
  have h2 := congrArg (fun t => M.add t (M.neg b)) h
  rw [M.zero_add, M.add_assoc, ab_add_right_neg, ab_add_zero] at h2
  exact h2

private theorem ab_neg_zero (M : AbGroupBasic) : M.neg M.zero = M.zero := by
  symm; exact ab_neg_eq M (M.zero_add M.zero)

private theorem ab_neg_add (M : AbGroupBasic) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  symm
  apply ab_neg_eq
  rw [M.add_assoc, ← M.add_assoc (M.neg b) a b, M.add_comm (M.neg b) a,
      M.add_assoc a (M.neg b) b, M.add_left_neg, ab_add_zero, M.add_left_neg]

private theorem koszulAdd_assoc (M : AbGroupBasic) : ∀ (N : Nat) (a b c : KoszulComplex M N),
    koszulAdd M N (koszulAdd M N a b) c = koszulAdd M N a (koszulAdd M N b c)
  | 0, a, b, c => M.add_assoc a b c
  | n + 1, (f1, g1), (f2, g2), (f3, g3) =>
      Prod.ext (funext fun m => koszulAdd_assoc M n (f1 m) (f2 m) (f3 m))
               (funext fun m => koszulAdd_assoc M n (g1 m) (g2 m) (g3 m))

private theorem koszulAdd_comm (M : AbGroupBasic) : ∀ (N : Nat) (a b : KoszulComplex M N),
    koszulAdd M N a b = koszulAdd M N b a
  | 0, a, b => M.add_comm a b
  | n + 1, (f1, g1), (f2, g2) =>
      Prod.ext (funext fun m => koszulAdd_comm M n (f1 m) (f2 m))
               (funext fun m => koszulAdd_comm M n (g1 m) (g2 m))

private theorem koszulZero_add (M : AbGroupBasic) : ∀ (N : Nat) (a : KoszulComplex M N),
    koszulAdd M N (koszulZero M N) a = a
  | 0, a => M.zero_add a
  | n + 1, (f, g) =>
      Prod.ext (funext fun m => koszulZero_add M n (f m))
               (funext fun m => koszulZero_add M n (g m))

private theorem koszulAdd_zero (M : AbGroupBasic) (N : Nat) (a : KoszulComplex M N) :
    koszulAdd M N a (koszulZero M N) = a := by
  rw [koszulAdd_comm, koszulZero_add]

private theorem koszulAdd_left_neg (M : AbGroupBasic) : ∀ (N : Nat) (a : KoszulComplex M N),
    koszulAdd M N (koszulNeg M N a) a = koszulZero M N
  | 0, a => M.add_left_neg a
  | n + 1, (f, g) =>
      Prod.ext (funext fun m => koszulAdd_left_neg M n (f m))
               (funext fun m => koszulAdd_left_neg M n (g m))

private theorem koszulAdd_right_neg (M : AbGroupBasic) (N : Nat) (a : KoszulComplex M N) :
    koszulAdd M N a (koszulNeg M N a) = koszulZero M N := by
  rw [koszulAdd_comm, koszulAdd_left_neg]

private theorem koszulNeg_zero (M : AbGroupBasic) : ∀ (N : Nat),
    koszulNeg M N (koszulZero M N) = koszulZero M N
  | 0 => ab_neg_zero M
  | n + 1 =>
      Prod.ext (funext fun _ => koszulNeg_zero M n)
               (funext fun _ => koszulNeg_zero M n)

private theorem koszulDiff_zero (M : AbGroupBasic) : ∀ (N : Nat),
    koszulDiff M N (koszulZero M N) = koszulZero M N
  | 0 => rfl
  | n + 1 => by
    apply Prod.ext
    · funext m; cases m with
      | zero => exact koszulDiff_zero M n
      | succ k => simp [koszulDiff, koszulZero, koszulDiff_zero M n, koszulZero_add]
    · funext m; simp [koszulDiff, koszulZero, koszulDiff_zero M n, koszulNeg_zero]

private theorem koszulDiff_add (M : AbGroupBasic) : ∀ (N : Nat) (a b : KoszulComplex M N),
    koszulDiff M N (koszulAdd M N a b) = koszulAdd M N (koszulDiff M N a) (koszulDiff M N b)
  | 0, _, _ => (M.zero_add M.zero).symm
  | n + 1, (f1, g1), (f2, g2) => by
    apply Prod.ext
    · funext m; cases m with
      | zero => exact koszulDiff_add M n (f1 0) (f2 0)
      | succ k =>
        simp only [koszulDiff, koszulAdd, koszulDiff_add M n]
        rw [koszulAdd_assoc, ← koszulAdd_assoc (M := M) n (koszulDiff M n (f2 (k + 1))),
            koszulAdd_comm M n (koszulDiff M n (f2 (k + 1))) (g1 k),
            koszulAdd_assoc, ← koszulAdd_assoc]
    · funext m
      simp only [koszulDiff, koszulAdd, koszulDiff_add M n]
      have hneg_add : ∀ (N' : Nat) (x y : KoszulComplex M N'),
          koszulNeg M N' (koszulAdd M N' x y) = koszulAdd M N' (koszulNeg M N' x) (koszulNeg M N' y) := by
        intro N'
        induction N' with
        | zero => exact ab_neg_add M
        | succ n' ih' =>
          intro (u1, v1) (u2, v2)
          exact Prod.ext (funext fun m => ih' (u1 m) (u2 m)) (funext fun m => ih' (v1 m) (v2 m))
      exact hneg_add n _ _

private theorem koszulDiff_neg (M : AbGroupBasic) : ∀ (N : Nat) (a : KoszulComplex M N),
    koszulDiff M N (koszulNeg M N a) = koszulNeg M N (koszulDiff M N a)
  | 0, _ => (ab_neg_zero M).symm
  | n + 1, (f, g) => by
    apply Prod.ext
    · funext m; cases m with
      | zero => exact koszulDiff_neg M n (f 0)
      | succ k =>
        simp only [koszulDiff, koszulNeg, koszulDiff_neg M n]
        have hneg_add : ∀ (N' : Nat) (x y : KoszulComplex M N'),
            koszulNeg M N' (koszulAdd M N' x y) = koszulAdd M N' (koszulNeg M N' x) (koszulNeg M N' y) := by
          intro N'
          induction N' with
          | zero => exact ab_neg_add M
          | succ n' ih' =>
            intro (u1, v1) (u2, v2)
            exact Prod.ext (funext fun m => ih' (u1 m) (u2 m)) (funext fun m => ih' (v1 m) (v2 m))
        exact (hneg_add n _ _).symm
    · funext m
      simp only [koszulDiff, koszulNeg, koszulDiff_neg M n]

private theorem koszulDiff_sq (M : AbGroupBasic) : ∀ (N : Nat) (z : KoszulComplex M N),
    koszulDiff M N (koszulDiff M N z) = koszulZero M N
  | 0, _ => rfl
  | n + 1, (f, g) => by
    apply Prod.ext
    · funext m; cases m with
      | zero => exact koszulDiff_sq M n (f 0)
      | succ k =>
        simp only [koszulDiff, koszulZero]
        rw [koszulDiff_add, koszulDiff_sq M n, koszulZero_add, koszulAdd_right_neg]
    · funext m
      simp only [koszulDiff, koszulZero]
      rw [koszulDiff_neg, koszulDiff_sq M n, koszulNeg_zero, koszulNeg_zero]

private theorem koszulDiff_embed (M : AbGroupBasic) : ∀ (N : Nat) (r : M.Carrier),
    koszulDiff M N (koszulEmbed M N r) = koszulZero M N
  | 0, _ => rfl
  | n + 1, r => by
    apply Prod.ext
    · funext m; cases m with
      | zero => exact koszulDiff_embed M n r
      | succ k => simp [koszulDiff, koszulEmbed, koszulZero, koszulDiff_zero M n, koszulZero_add]
    · funext m; simp [koszulDiff, koszulEmbed, koszulZero, koszulDiff_zero M n, koszulNeg_zero]

private theorem koszulAug_embed (M : AbGroupBasic) : ∀ (N : Nat) (r : M.Carrier),
    koszulAug M N (koszulEmbed M N r) = r
  | 0, _ => rfl
  | n + 1, r => koszulAug_embed M n r

private theorem koszulAug_diff (M : AbGroupBasic) : ∀ (N : Nat) (z : KoszulComplex M N),
    koszulAug M N (koszulDiff M N z) = M.zero
  | 0, _ => rfl
  | n + 1, (f, _) => koszulAug_diff M n (f 0)

private theorem koszulHomotopy_spec (M : AbGroupBasic) : ∀ (N : Nat) (z : KoszulComplex M N),
    koszulAdd M N (koszulDiff M N (koszulHomotopy M N z)) (koszulHomotopy M N (koszulDiff M N z)) =
      koszulSub M N z (koszulEmbed M N (koszulAug M N z))
  | 0, r => by
    change M.add M.zero M.zero = M.add r (M.neg r)
    rw [M.zero_add]
    exact (ab_add_right_neg M r).symm
  | n + 1, (f, g) => by
    apply Prod.ext
    · funext m; cases m with
      | zero =>
        exact koszulHomotopy_spec M n (f 0)
      | succ k =>
        simp only [koszulDiff, koszulHomotopy, koszulAdd, koszulSub, koszulEmbed, koszulAug, koszulNeg]
        rw [koszulDiff_zero M n, koszulZero_add, koszulAdd_zero, koszulNeg_zero, koszulAdd_zero]
    · funext m
      simp only [koszulDiff, koszulHomotopy, koszulAdd, koszulSub, koszulEmbed, koszulAug, koszulNeg]
      rw [← koszulAdd_assoc, koszulAdd_left_neg, koszulZero_add, koszulNeg_zero, koszulAdd_zero]

end OMA.P_mo_106602

/-! ## Final Assembly: `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_106602.main := by
  open OMA.S_mo_106602 OMA.S_mo_106602.BocksteinFpAlg OMA.S_mo_106602.ModPkElem OMA.P_mo_106602 in
  refine ⟨?_, ?_, ?_⟩
  · -- Pillar 1: General structure of A_{p^k}(A, beta) for all p >= 2, k >= 2
    intro p k hk C A
    have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
    exact ⟨mpAdd_assoc_thm A, mpAdd_comm_thm A, mpZero_add_thm A, mpAdd_left_neg_thm A,
           mpMul_assoc_thm hk1 A, mpOne_mul_thm hk1 A, mpMul_one_thm hk1 A,
           mpMul_left_distrib_thm hk1 A, mpMul_right_distrib_thm hk1 A,
           mpNsmul_pk_thm hk1 A, mpHomog_mul_thm A,
           mpBeta_sq_thm A, mpNsmul_p_one_ne_zero_thm hk A, mpNsmul_p_beta_ne_zero_thm hk A,
           mpNsmul_p_higher_thm A, mpNotFlat_thm hk A,
           mpA00_mul_A00_thm A, mpA01_mul_A10_thm A, mpA00_beta_A00_thm hk1 A⟩
  · -- Pillar 2: Concrete instantiation A_2^{<=9} and A_4^{<=9}
    rcases a2Alg_exists with ⟨A2, h0, h1, hadd, hmul, hhom, hbeta⟩
    refine ⟨A2, h0, h1, hadd, hmul, hhom, hbeta, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
    · intro d hd2 hd9
      have hcases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro x hx
      rcases hx with ⟨hxc0, hxc1, hm00, hm01, hm10, hm11⟩
      have hq1_zero : ∀ q : DoubleQuot A2, qHomog A2 1 q → q = qZero A2 := by
        intro q ⟨a, ha, hqa⟩
        rw [hhom] at ha
        rcases a2Homog_deg1_eq a ha with rfl | rfl
        · rw [← hqa, ← h0]; rfl
        · rw [← hqa]
          apply Quotient.sound
          refine ⟨0, A2.one, A2.zero, ?_⟩
          have hsub0 : A2.sub a2Sq1 A2.zero = a2Sq1 := by
            unfold BocksteinFpAlg.sub
            have hneg0 : A2.neg A2.zero = A2.zero := by
              have h2 := A2.add_left_neg A2.zero
              rw [A2.add_comm, A2.zero_add] at h2; exact h2
            rw [hneg0, A2.add_comm, A2.zero_add]
          rw [hsub0, nsmulOf, A2.zero_add, A2.mul_one, hbeta, zero_mul_alg, A2.add_comm _ A2.zero,
              A2.zero_add]
      have hq0_zero : ∀ q : DoubleQuot A2, qHomog A2 0 q → q = qZero A2 := by
        intro q ⟨a, ha, hqa⟩
        rw [hhom] at ha
        rcases a2Homog_deg0_eq a ha with rfl | rfl
        · rw [← hqa, ← h0]; rfl
        · rw [← hqa]
          apply Quotient.sound
          refine ⟨1, A2.zero, A2.zero, ?_⟩
          have hsub0 : A2.sub (a2Basis ⟨0, by decide⟩) A2.zero = A2.one := by
            unfold BocksteinFpAlg.sub
            have hneg0 : A2.neg A2.zero = A2.zero := by
              have h2 := A2.add_left_neg A2.zero
              rw [A2.add_comm, A2.zero_add] at h2; exact h2
            rw [hneg0, A2.add_comm, A2.zero_add, h1]
          rw [hsub0, nsmulOf, nsmulOf, A2.zero_add, mul_zero_alg, zero_mul_alg, A2.zero_add,
              A2.add_comm _ A2.zero, A2.zero_add]
      have hx_eq : x = mpA00 A2 2 x.m01 := by
        apply mpElem_ext
        · apply Fin.ext; simpa [mpA00, modFin] using hxc0
        · apply Fin.ext; simpa [mpA00, modFin] using hxc1
        · exact hq1_zero x.m00 hm00
        · rfl
        · exact hq0_zero x.m10 hm10
        · exact hq1_zero x.m11 hm11
      rw [hx_eq]
      exact mpA00_mul_A00_thm A2 x.m01 x.m01
    · rw [mpA00_beta_A00_thm (by decide : 1 ≤ 2) A2]
      intro h
      have hm : qTwistMul A2 (qMk A2 a2Sq6) (qMk A2 a2Sq2) = qZero A2 :=
        congrArg ModPkElem.m01 h
      have hrel : DoubleRel A2 (A2.mul (A2.mul a2Sq6 A2.beta) a2Sq2) A2.zero :=
        Quotient.exact hm
      rcases hrel with ⟨c, x, y, hxy⟩
      have hsub0 : A2.sub (A2.mul (A2.mul a2Sq6 A2.beta) a2Sq2) A2.zero = a2Sq6Sq3 := by
        unfold BocksteinFpAlg.sub
        have hneg0 : A2.neg A2.zero = A2.zero := by
          have h2 := A2.add_left_neg A2.zero
          rw [A2.add_comm, A2.zero_add] at h2; exact h2
        rw [hneg0, A2.add_comm, A2.zero_add, hmul, hbeta]
        decide
      rw [hsub0, h0, h1, hadd, hmul, hbeta] at hxy
      have hbit21 := congrArg (fun t => a2Get t ⟨21, by decide⟩) hxy
      rw [a2Get_xor, a2Get_xor, a2Get21_nsmul_one, a2Get21_mul_sq1_left,
          a2Get21_mul_sq1_right] at hbit21
      have htrue : a2Get a2Sq6Sq3 ⟨21, by decide⟩ = true := by decide
      rw [htrue] at hbit21
      cases hbit21
  · -- Pillar 3: All-degree Milnor--Koszul Bockstein acyclicity
    intro M N
    exact ⟨koszulDiff_sq M N, koszulDiff_embed M N, koszulAug_embed M N,
           koszulAug_diff M N, koszulHomotopy_spec M N⟩
