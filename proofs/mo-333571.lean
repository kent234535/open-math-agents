import OMAStatements.S_mo_333571

namespace OMA.P_mo_333571

open OMA.S_mo_333571

/-!
First-principles proof of MathOverflow 333571:
1. Finite-sum exponential group law for locally nilpotent operators.
2. Leibniz rule & adjoint exponential formula `exp(tx) ∘ y = exp(t ad x)(y) ∘ exp(tx)`.
3. Kac's Weyl reflection `r = exp(f) exp(-e) exp(f)` on any integrable `sl₂`-triple.
4. Kac-Moody Weyl-group intertwining and `(1) ↔ (2)` on all real roots.
5. Concrete untwisted affine `sl₂` loop representation `V = (ℤ → ℚ × ℚ)`.
-/

/-! ### Part 0: Basic `QVec`, `Rat`, `fact`, `binom`, and `sumFin` helpers -/

private lemma rat_one_ne_zero : (1 : Rat) ≠ 0 := by
  intro h; have := congrArg Rat.num h; cases this

private lemma rat_two_ne_zero : (2 : Rat) ≠ 0 := by
  intro h; have := congrArg Rat.num h; cases this

private lemma rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  rw [← Rat.one_mul (1 : Rat)⁻¹, Rat.mul_inv_cancel 1 rat_one_ne_zero]

private lemma rat_two_eq : (2 : Rat) = 1 + 1 := by
  change ((1 + 1 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
  exact Rat.natCast_add 1 1

private lemma rat_natCast_one : ((1 : Nat) : Rat) = 1 := rfl

private lemma rat_inv_two_mul_neg_two : (2 : Rat)⁻¹ * (-2 : Rat) = -1 := by
  rw [Rat.mul_neg, Rat.mul_comm, Rat.mul_inv_cancel 2 rat_two_ne_zero]

private lemma qvec_add_zero (V : QVec) (a : V.Carrier) : V.add a V.zero = a := by
  rw [V.add_comm, V.zero_add]

private lemma qvec_add_right_neg (V : QVec) (a : V.Carrier) : V.add a (V.neg a) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private lemma qvec_neg_zero (V : QVec) : V.neg V.zero = V.zero := by
  have h := V.add_left_neg V.zero
  rw [qvec_add_zero] at h
  exact h

private lemma qvec_neg_neg (V : QVec) (a : V.Carrier) : V.neg (V.neg a) = a := by
  calc V.neg (V.neg a)
      = V.add V.zero (V.neg (V.neg a)) := (V.zero_add _).symm
    _ = V.add (V.add a (V.neg a)) (V.neg (V.neg a)) := by rw [qvec_add_right_neg]
    _ = V.add a (V.add (V.neg a) (V.neg (V.neg a))) := V.add_assoc _ _ _
    _ = V.add a V.zero := by rw [qvec_add_right_neg]
    _ = a := qvec_add_zero V a

private lemma qvec_neg_one_smul (V : QVec) (a : V.Carrier) : V.smul (-1) a = V.neg a := by
  have h1 : V.add (V.smul (-1) a) a = V.zero := by
    calc V.add (V.smul (-1) a) a
        = V.add (V.smul (-1) a) (V.smul 1 a) := by rw [V.one_smul]
      _ = V.smul ((-1 : Rat) + 1) a := (V.add_smul (-1) 1 a).symm
      _ = V.smul 0 a := by rw [Rat.neg_add_cancel]
      _ = V.zero := V.zero_smul a
  calc V.smul (-1) a
      = V.add (V.smul (-1) a) V.zero := (qvec_add_zero V _).symm
    _ = V.add (V.smul (-1) a) (V.add a (V.neg a)) := by rw [qvec_add_right_neg]
    _ = V.add (V.add (V.smul (-1) a) a) (V.neg a) := (V.add_assoc _ _ _).symm
    _ = V.add V.zero (V.neg a) := by rw [h1]
    _ = V.neg a := V.zero_add _

private lemma qvec_neg_smul (V : QVec) (r : Rat) (a : V.Carrier) :
    V.smul (-r) a = V.neg (V.smul r a) := by
  have h : -r = (-1) * r := by
    rw [Rat.neg_mul, Rat.one_mul]
  rw [h, V.mul_smul, qvec_neg_one_smul]

private lemma qvec_smul_neg (V : QVec) (r : Rat) (a : V.Carrier) :
    V.smul r (V.neg a) = V.neg (V.smul r a) := by
  rw [← qvec_neg_one_smul, ← V.mul_smul, Rat.mul_comm r (-1), V.mul_smul, qvec_neg_one_smul]

private lemma qvec_neg_add (V : QVec) (a b : V.Carrier) :
    V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := by
  rw [← qvec_neg_one_smul, V.smul_add, qvec_neg_one_smul, qvec_neg_one_smul]

private lemma linEnd_map_neg {V : QVec} (L : LinEnd V) (a : V.Carrier) :
    L.fn (V.neg a) = V.neg (L.fn a) := by
  rw [← qvec_neg_one_smul, L.map_smul, qvec_neg_one_smul]

private lemma linEnd_ext {V : QVec} {A B : LinEnd V} (h : ∀ v, A.fn v = B.fn v) : A = B := by
  cases A; cases B
  congr
  exact funext h

private lemma iterEnd_zero_vec {V : QVec} (x : LinEnd V) : ∀ n, iterEnd x n V.zero = V.zero
  | 0 => rfl
  | n + 1 => by simp only [iterEnd, iterEnd_zero_vec x n, x.map_zero]

private lemma iterEnd_add_vec {V : QVec} (x : LinEnd V) :
    ∀ n a b, iterEnd x n (V.add a b) = V.add (iterEnd x n a) (iterEnd x n b)
  | 0, _, _ => rfl
  | n + 1, a, b => by simp only [iterEnd, iterEnd_add_vec x n a b, x.map_add]

private lemma iterEnd_smul_vec {V : QVec} (x : LinEnd V) :
    ∀ n r a, iterEnd x n (V.smul r a) = V.smul r (iterEnd x n a)
  | 0, _, _ => rfl
  | n + 1, r, a => by simp only [iterEnd, iterEnd_smul_vec x n r a, x.map_smul]

private lemma iterEnd_add_idx {V : QVec} (x : LinEnd V) :
    ∀ m n v, iterEnd x (m + n) v = iterEnd x m (iterEnd x n v)
  | 0, n, v => by simp [iterEnd]
  | m + 1, n, v => by
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h]
    simp only [iterEnd]
    rw [iterEnd_add_idx x m n v]

private lemma iterEnd_eq_zero_of_le {V : QVec} (x : LinEnd V) {m n : Nat} {v : V.Carrier}
    (hmn : m ≤ n) (hm : iterEnd x m v = V.zero) : iterEnd x n v = V.zero := by
  have hk : n = (n - m) + m := by omega
  rw [hk, iterEnd_add_idx, hm, iterEnd_zero_vec]

private lemma fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private lemma fact_rat_ne_zero (n : Nat) : (fact n : Rat) ≠ 0 := by
  intro heq
  have hnum : ((fact n : Nat) : Int) = 0 := congrArg Rat.num heq
  have h0 : fact n = 0 := Int.ofNat.inj hnum
  have hpos := fact_pos n
  omega

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private lemma binom_self : ∀ n, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ a b, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a ih =>
        intro b hb
        cases b with
        | zero => omega
        | succ b =>
          simp only [binom]
          rw [ih b (by omega), ih (b + 1) (by omega)]
    simp only [binom, binom_self n, hgt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]

private lemma binom_fact_mul : ∀ n k, k ≤ n → binom n k * (fact k * fact (n - k)) = fact n
  | 0, 0, _ => rfl
  | 0, k + 1, h => by omega
  | n + 1, 0, _ => by simp [binom, fact]
  | n + 1, k + 1, h => by
    simp only [binom, Nat.add_mul]
    have h1 : binom n k * (fact (k + 1) * fact (n + 1 - (k + 1))) = (k + 1) * fact n := by
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub]
      simp only [fact]
      have hassoc : binom n k * ((k + 1) * fact k * fact (n - k)) =
          (k + 1) * (binom n k * (fact k * fact (n - k))) := by
        rw [Nat.mul_assoc (k + 1), Nat.mul_left_comm (binom n k) (k + 1)]
      rw [hassoc, binom_fact_mul n k (by omega)]
    have h2 : binom n (k + 1) * (fact (k + 1) * fact (n + 1 - (k + 1))) = (n - k) * fact n := by
      if hlt : k + 1 ≤ n then
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, hsub2]
        change binom n (k + 1) * (fact (k + 1) * ((n - (k + 1) + 1) * fact (n - (k + 1)))) = _
        have hassoc : binom n (k + 1) * (fact (k + 1) * ((n - (k + 1) + 1) * fact (n - (k + 1)))) =
            (n - (k + 1) + 1) * (binom n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
          rw [Nat.mul_left_comm (fact (k + 1)) (n - (k + 1) + 1),
            Nat.mul_left_comm (binom n (k + 1)) (n - (k + 1) + 1)]
        rw [hassoc, binom_fact_mul n (k + 1) hlt]
      else
        have heq : k = n := by omega
        subst heq
        have hgt : ∀ a b, a < b → binom a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
          | succ a ih =>
            intro b hb
            cases b with
            | zero => omega
            | succ b =>
              simp only [binom]
              rw [ih b (by omega), ih (b + 1) (by omega)]
        rw [hgt k (k + 1) (Nat.lt_succ_self k), Nat.zero_mul, Nat.sub_self, Nat.zero_mul]
    rw [h1, h2, ← Nat.add_mul]
    have hsum : k + 1 + (n - k) = n + 1 := by omega
    rw [hsum]
    rfl

private lemma binom_invFact {n k : Nat} (h : k ≤ n) :
    (binom n k : Rat) * (fact n : Rat)⁻¹ = (fact k : Rat)⁻¹ * (fact (n - k) : Rat)⁻¹ := by
  have hm := binom_fact_mul n k h
  have hcast : (binom n k : Rat) * ((fact k : Rat) * (fact (n - k) : Rat)) = (fact n : Rat) := by
    have := congrArg (fun m : Nat => (m : Rat)) hm
    simpa [Rat.natCast_mul] using this
  have hfn : (fact n : Rat) ≠ 0 := fact_rat_ne_zero n
  have hfk : (fact k : Rat) ≠ 0 := fact_rat_ne_zero k
  have hfnk : (fact (n - k) : Rat) ≠ 0 := fact_rat_ne_zero (n - k)
  calc (binom n k : Rat) * (fact n : Rat)⁻¹
      = (binom n k : Rat) * ((fact k : Rat) * (fact (n - k) : Rat)) *
          ((fact k : Rat)⁻¹ * (fact (n - k) : Rat)⁻¹) * (fact n : Rat)⁻¹ := by
        have hpair : ((fact k : Rat) * (fact (n - k) : Rat)) * ((fact k : Rat)⁻¹ * (fact (n - k) : Rat)⁻¹) = 1 := by
          rw [Rat.mul_assoc (fact k : Rat), ← Rat.mul_assoc (fact (n - k) : Rat),
            Rat.mul_comm (fact (n - k) : Rat) (fact k : Rat)⁻¹,
            ← Rat.mul_assoc (fact k : Rat), ← Rat.mul_assoc (fact k : Rat) (fact k : Rat)⁻¹,
            Rat.mul_inv_cancel _ hfk, Rat.one_mul, Rat.mul_inv_cancel _ hfnk]
        rw [Rat.mul_assoc (binom n k : Rat), hpair, Rat.mul_one]
    _ = (fact n : Rat) * ((fact k : Rat)⁻¹ * (fact (n - k) : Rat)⁻¹) * (fact n : Rat)⁻¹ := by
        rw [hcast]
    _ = (fact n : Rat) * (fact n : Rat)⁻¹ * ((fact k : Rat)⁻¹ * (fact (n - k) : Rat)⁻¹) := by
        rw [Rat.mul_assoc, Rat.mul_comm ((fact k : Rat)⁻¹ * (fact (n - k) : Rat)⁻¹), ← Rat.mul_assoc]
    _ = (fact k : Rat)⁻¹ * (fact (n - k) : Rat)⁻¹ := by
        rw [Rat.mul_inv_cancel _ hfn, Rat.one_mul]

private lemma ratPow_add (t : Rat) : ∀ a b, ratPow t (a + b) = ratPow t a * ratPow t b
  | 0, b => by simp [ratPow]
  | a + 1, b => by
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    simp only [ratPow, ratPow_add t a b, Rat.mul_assoc]

/-- Finite sum `∑_{j=0}^{n-1} f j` in a `ℚ`-vector space. -/
private def sumFin (V : QVec) : Nat → (Nat → V.Carrier) → V.Carrier
  | 0, _ => V.zero
  | n + 1, f => V.add (sumFin V n f) (f n)

private lemma sumFin_congr (V : QVec) {n : Nat} {f g : Nat → V.Carrier}
    (h : ∀ j, j < n → f j = g j) : sumFin V n f = sumFin V n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

private lemma sumFin_eq_zero (V : QVec) {n : Nat} {f : Nat → V.Carrier}
    (h : ∀ j, j < n → f j = V.zero) : sumFin V n f = V.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n),
      V.zero_add]

private lemma sumFin_add (V : QVec) (n : Nat) (f g : Nat → V.Carrier) :
    sumFin V n (fun j => V.add (f j) (g j)) = V.add (sumFin V n f) (sumFin V n g) := by
  induction n with
  | zero => exact (V.zero_add V.zero).symm
  | succ n ih =>
    simp only [sumFin, ih, V.add_assoc]
    congr 1
    rw [← V.add_assoc (sumFin V n g), V.add_comm (sumFin V n g), V.add_assoc]

private lemma sumFin_smul (V : QVec) (n : Nat) (c : Rat) (f : Nat → V.Carrier) :
    V.smul c (sumFin V n f) = sumFin V n (fun j => V.smul c (f j)) := by
  induction n with
  | zero => exact V.smul_zero c
  | succ n ih => simp only [sumFin, V.smul_add, ih]

private lemma sumFin_map {V : QVec} (L : LinEnd V) (n : Nat) (f : Nat → V.Carrier) :
    L.fn (sumFin V n f) = sumFin V n (fun j => L.fn (f j)) := by
  induction n with
  | zero => exact L.map_zero
  | succ n ih => simp only [sumFin, L.map_add, ih]

private lemma sumFin_swap (V : QVec) (m n : Nat) (F : Nat → Nat → V.Carrier) :
    sumFin V m (fun i => sumFin V n (fun j => F i j)) =
      sumFin V n (fun j => sumFin V m (fun i => F i j)) := by
  induction m with
  | zero => exact (sumFin_eq_zero V (fun _ _ => rfl)).symm
  | succ m ih =>
    simp only [sumFin, ih]
    exact (sumFin_add V n _ _).symm

private lemma sumFin_trunc_of_zero (V : QVec) {m n : Nat} {f : Nat → V.Carrier}
    (hmn : m ≤ n) (hz : ∀ j, m ≤ j → j < n → f j = V.zero) :
    sumFin V n f = sumFin V m f := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ n ih =>
    if heq : m = n + 1 then
      subst heq; rfl
    else
      simp only [sumFin]
      rw [hz n (by omega) (Nat.lt_succ_self n), qvec_add_zero]
      exact ih (by omega) (fun j h1 h2 => hz j h1 (Nat.lt_succ_of_lt h2))

private lemma sumFin_shift (V : QVec) (n : Nat) (f : Nat → V.Carrier) :
    sumFin V (n + 1) f = V.add (f 0) (sumFin V n (fun j => f (j + 1))) := by
  induction n with
  | zero => simp [sumFin, V.zero_add, qvec_add_zero]
  | succ n ih =>
    change V.add (sumFin V (n + 1) f) (f (n + 1)) = V.add (f 0) (V.add (sumFin V n (fun j => f (j + 1))) (f (n + 1)))
    rw [ih, V.add_assoc]

/-- Cauchy-product reindexing when `F i j = 0` for `i + j ≥ N`. -/
private lemma sumFin_cauchy (V : QVec) (N : Nat) :
    ∀ (F : Nat → Nat → V.Carrier), (∀ i j, N ≤ i + j → F i j = V.zero) →
    sumFin V N (fun i => sumFin V N (fun j => F i j)) =
      sumFin V N (fun k => sumFin V (k + 1) (fun j => F j (k - j))) := by
  induction N with
  | zero => intro _ _; rfl
  | succ N ih =>
    intro F hvan
    have hvan' : ∀ i j, N ≤ i + j → F (i + 1) j = V.zero := fun i j hij => hvan (i + 1) j (by omega)
    have hsplit_lhs :
        sumFin V (N + 1) (fun i => sumFin V (N + 1) (fun j => F i j)) =
          V.add (sumFin V (N + 1) (fun j => F 0 j))
            (sumFin V N (fun i => sumFin V N (fun j => F (i + 1) j))) := by
      rw [sumFin_shift]
      congr 1
      apply sumFin_congr
      intro i hi
      exact sumFin_trunc_of_zero V (Nat.le_succ N) (fun j hj _ => hvan (i + 1) j (by omega))
    have hsplit_rhs :
        sumFin V (N + 1) (fun k => sumFin V (k + 1) (fun j => F j (k - j))) =
          V.add (sumFin V (N + 1) (fun k => F 0 k))
            (sumFin V N (fun k => sumFin V (k + 1) (fun j => F (j + 1) (k - j)))) := by
      have hterm : ∀ k, sumFin V (k + 1) (fun j => F j (k - j)) =
          V.add (F 0 k) (sumFin V k (fun j => F (j + 1) (k - (j + 1)))) := fun k => by
        rw [sumFin_shift]; simp
      have h1 : sumFin V (N + 1) (fun k => sumFin V (k + 1) (fun j => F j (k - j))) =
          sumFin V (N + 1) (fun k => V.add (F 0 k) (sumFin V k (fun j => F (j + 1) (k - (j + 1))))) :=
        sumFin_congr V (fun k _ => hterm k)
      rw [h1, sumFin_add]
      congr 1
      rw [sumFin_shift]
      change V.add V.zero (sumFin V N (fun k => sumFin V (k + 1) (fun j => F (j + 1) (k + 1 - (j + 1))))) = _
      rw [V.zero_add]
      apply sumFin_congr
      intro k _
      apply sumFin_congr
      intro j _
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub]
    rw [hsplit_lhs, hsplit_rhs, ih (fun i j => F (i + 1) j) hvan']

/-- Scalar finite sum in `ℚ`. -/
private def sumRat : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumRat n f + f n

private lemma sumFin_smul_const (V : QVec) (n : Nat) (c : Nat → Rat) (v : V.Carrier) :
    sumFin V n (fun j => V.smul (c j) v) = V.smul (sumRat n c) v := by
  induction n with
  | zero => exact (V.zero_smul v).symm
  | succ n ih => simp only [sumFin, sumRat, ih, V.add_smul]

private lemma sumRat_congr {n : Nat} {f g : Nat → Rat} (h : ∀ j, j < n → f j = g j) :
    sumRat n f = sumRat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRat]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

private lemma sumRat_add (n : Nat) (f g : Nat → Rat) :
    sumRat n (fun j => f j + g j) = sumRat n f + sumRat n g := by
  induction n with
  | zero => simp [sumRat]
  | succ n ih =>
    simp only [sumRat, ih, Rat.add_assoc]
    congr 1
    rw [← Rat.add_assoc (sumRat n g), Rat.add_comm (sumRat n g), Rat.add_assoc]

private lemma sumRat_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    c * sumRat n f = sumRat n (fun j => c * f j) := by
  induction n with
  | zero => simp [sumRat]
  | succ n ih => simp only [sumRat, Rat.mul_add, ih]

private lemma sumRat_shift (n : Nat) (f : Nat → Rat) :
    sumRat (n + 1) f = f 0 + sumRat n (fun j => f (j + 1)) := by
  induction n with
  | zero => simp [sumRat]
  | succ n ih =>
    change sumRat (n + 1) f + f (n + 1) = f 0 + (sumRat n (fun j => f (j + 1)) + f (n + 1))
    rw [ih, Rat.add_assoc]

private lemma rat_binom_exp (s t : Rat) :
    ∀ k : Nat, sumRat (k + 1) (fun j => ratPow s j * (fact j : Rat)⁻¹ *
      (ratPow t (k - j) * (fact (k - j) : Rat)⁻¹)) = ratPow (s + t) k * (fact k : Rat)⁻¹ := by
  intro k
  have hterm : ∀ n, sumRat (n + 1) (fun j => ratPow s j * (fact j : Rat)⁻¹ *
      (ratPow t (n - j) * (fact (n - j) : Rat)⁻¹)) =
      (sumRat (n + 1) (fun j => (binom n j : Rat) * ratPow s j * ratPow t (n - j))) *
        (fact n : Rat)⁻¹ := by
    intro n
    rw [Rat.mul_comm _ (fact n : Rat)⁻¹, sumRat_mul_left]
    apply sumRat_congr
    intro j hj
    have hle : j ≤ n := by omega
    have hbi := binom_invFact hle
    calc ratPow s j * (fact j : Rat)⁻¹ * (ratPow t (n - j) * (fact (n - j) : Rat)⁻¹)
        = (ratPow s j * ratPow t (n - j)) * ((fact j : Rat)⁻¹ * (fact (n - j) : Rat)⁻¹) := by
          rw [Rat.mul_assoc (ratPow s j), ← Rat.mul_assoc (fact j : Rat)⁻¹,
            Rat.mul_comm (fact j : Rat)⁻¹ (ratPow t (n - j)),
            Rat.mul_assoc (ratPow t (n - j)), ← Rat.mul_assoc (ratPow s j)]
      _ = (fact j : Rat)⁻¹ * (fact (n - j) : Rat)⁻¹ * (ratPow s j * ratPow t (n - j)) :=
          Rat.mul_comm _ _
      _ = (binom n j : Rat) * (fact n : Rat)⁻¹ * (ratPow s j * ratPow t (n - j)) := by rw [hbi]
      _ = (fact n : Rat)⁻¹ * ((binom n j : Rat) * ratPow s j * ratPow t (n - j)) := by
          rw [Rat.mul_comm (binom n j : Rat) (fact n : Rat)⁻¹, Rat.mul_assoc,
            ← Rat.mul_assoc (binom n j : Rat)]
  rw [hterm k]
  congr 1
  induction k with
  | zero => simp [sumRat, binom, ratPow]
  | succ k ih =>
    have hsplit : sumRat (k + 2) (fun j => (binom (k + 1) j : Rat) * ratPow s j * ratPow t (k + 1 - j)) =
        s * sumRat (k + 1) (fun j => (binom k j : Rat) * ratPow s j * ratPow t (k - j)) +
        t * sumRat (k + 1) (fun j => (binom k j : Rat) * ratPow s j * ratPow t (k - j)) := by
      rw [sumRat_mul_left, sumRat_mul_left]
      have h1 : sumRat (k + 2) (fun j => (binom (k + 1) j : Rat) * ratPow s j * ratPow t (k + 1 - j)) =
          ratPow t (k + 1) +
          sumRat (k + 1) (fun j => ((binom k j : Rat) + (binom k (j + 1) : Rat)) *
            ratPow s (j + 1) * ratPow t (k - j)) := by
        rw [sumRat_shift]
        simp only [binom, rat_natCast_one, ratPow, Rat.one_mul, Nat.sub_zero]
        congr 1
        apply sumRat_congr
        intro j _
        have hsub : k + 1 - (j + 1) = k - j := by omega
        rw [hsub, Rat.natCast_add]
      rw [h1]
      have h2 : sumRat (k + 1) (fun j => ((binom k j : Rat) + (binom k (j + 1) : Rat)) *
            ratPow s (j + 1) * ratPow t (k - j)) =
          sumRat (k + 1) (fun j => s * ((binom k j : Rat) * ratPow s j * ratPow t (k - j))) +
          sumRat (k + 1) (fun j => (binom k (j + 1) : Rat) * ratPow s (j + 1) * ratPow t (k - j)) := by
        rw [← sumRat_add]
        apply sumRat_congr
        intro j _
        simp only [ratPow, Rat.add_mul]
        congr 1
        rw [← Rat.mul_assoc (binom k j : Rat) s, Rat.mul_comm (binom k j : Rat) s,
          Rat.mul_assoc s (binom k j : Rat), Rat.mul_assoc s]
      rw [h2]
      have h3 : ratPow t (k + 1) +
          sumRat (k + 1) (fun j => (binom k (j + 1) : Rat) * ratPow s (j + 1) * ratPow t (k - j)) =
          sumRat (k + 1) (fun j => t * ((binom k j : Rat) * ratPow s j * ratPow t (k - j))) := by
        have hlast : (binom k (k + 1) : Rat) * ratPow s (k + 1) * ratPow t (k - k) = 0 := by
          have hgt : ∀ a b, a < b → binom a b = 0 := by
            intro a
            induction a with
            | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
            | succ a iha =>
              intro b hb
              cases b with
              | zero => omega
              | succ b => simp only [binom]; rw [iha b (by omega), iha (b + 1) (by omega)]
          rw [hgt k (k + 1) (Nat.lt_succ_self k)]
          simp
        change ratPow t (k + 1) + (sumRat k (fun j => (binom k (j + 1) : Rat) * ratPow s (j + 1) * ratPow t (k - j)) +
            (binom k (k + 1) : Rat) * ratPow s (k + 1) * ratPow t (k - k)) = _
        rw [hlast, Rat.add_zero, sumRat_shift]
        simp only [binom, rat_natCast_one, ratPow, Rat.one_mul, Nat.sub_zero]
        congr 1
        apply sumRat_congr
        intro j hj
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        rw [hsub]
        simp only [ratPow]
        rw [Rat.mul_comm t ((binom k (j + 1) : Rat) * (s * ratPow s j) * ratPow t (k - (j + 1))),
          Rat.mul_assoc ((binom k (j + 1) : Rat) * (s * ratPow s j)),
          Rat.mul_comm (ratPow t (k - (j + 1))) t]
      rw [← Rat.add_assoc, Rat.add_comm (ratPow t (k + 1)), Rat.add_assoc, h3]
    rw [hsplit, ih, ← Rat.add_mul]
    rfl

/-! ### Part 1: Exponential One-Parameter Group Law -/

private lemma truncExp_eq_sumFin {V : QVec} (x : LinEnd V) (t : Rat) (n : Nat) (v : V.Carrier) :
    truncExp x t n v = sumFin V n (fun j => V.smul (ratPow t j * (fact j : Rat)⁻¹) (iterEnd x j v)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [truncExp, sumFin, ih]

private lemma truncExp_eq_of_le {V : QVec} (x : LinEnd V) (t : Rat) {m n : Nat} {v : V.Carrier}
    (hmn : m ≤ n) (hm : iterEnd x m v = V.zero) :
    truncExp x t n v = truncExp x t m v := by
  rw [truncExp_eq_sumFin, truncExp_eq_sumFin]
  apply sumFin_trunc_of_zero V hmn
  intro j hmj _
  rw [iterEnd_eq_zero_of_le x hmj hm, V.smul_zero]

private lemma isExp_unique {V : QVec} {x : LinEnd V} {t : Rat} {v w₁ w₂ : V.Carrier}
    (h₁ : IsExp x t v w₁) (h₂ : IsExp x t v w₂) : w₁ = w₂ := by
  obtain ⟨n₁, hn₁, rfl⟩ := h₁
  obtain ⟨n₂, hn₂, rfl⟩ := h₂
  if hle : n₁ ≤ n₂ then
    exact (truncExp_eq_of_le x t hle hn₁).symm
  else
    exact truncExp_eq_of_le x t (by omega) hn₂

private lemma isExp_exists {V : QVec} {x : LinEnd V} (hx : IsLocNilp x) (t : Rat) (v : V.Carrier) :
    ∃ w, IsExp x t v w := by
  obtain ⟨n, hn⟩ := hx v
  exact ⟨truncExp x t n v, n, hn, rfl⟩

private lemma isExp_zero_time {V : QVec} {x : LinEnd V} (hx : IsLocNilp x) (v : V.Carrier) :
    IsExp x 0 v v := by
  obtain ⟨n, hn⟩ := hx v
  refine ⟨n + 1, iterEnd_eq_zero_of_le x (Nat.le_succ n) hn, ?_⟩
  rw [truncExp_eq_sumFin, sumFin_shift]
  have hrest : sumFin V n (fun j => V.smul (ratPow 0 (j + 1) * (fact (j + 1) : Rat)⁻¹) (iterEnd x (j + 1) v)) =
      V.zero := by
    apply sumFin_eq_zero
    intro j _
    simp only [ratPow, Rat.zero_mul, V.zero_smul]
  rw [hrest, qvec_add_zero]
  change v = V.smul (1 * (1 : Rat)⁻¹) v
  rw [rat_inv_one, Rat.mul_one, V.one_smul]

private lemma isExp_zero_vec {V : QVec} (x : LinEnd V) (t : Rat) :
    IsExp x t V.zero V.zero :=
  ⟨0, rfl, rfl⟩

private lemma isExp_add_time {V : QVec} {x : LinEnd V} {s t : Rat} {v w u : V.Carrier}
    (h1 : IsExp x t v w) (h2 : IsExp x s w u) : IsExp x (s + t) v u := by
  obtain ⟨n, hn, rfl⟩ := h1
  have hwn : iterEnd x n (truncExp x t n v) = V.zero := by
    rw [truncExp_eq_sumFin]
    have hmap : ∀ k f, iterEnd x n (sumFin V k f) = sumFin V k (fun j => iterEnd x n (f j)) := by
      intro k f
      induction k with
      | zero => exact iterEnd_zero_vec x n
      | succ k ihk => simp only [sumFin, iterEnd_add_vec, ihk]
    rw [hmap]
    apply sumFin_eq_zero
    intro j _
    rw [iterEnd_smul_vec, ← iterEnd_add_idx, Nat.add_comm n j, iterEnd_add_idx, hn,
      iterEnd_zero_vec, V.smul_zero]
  have hu : u = truncExp x s n (truncExp x t n v) :=
    isExp_unique h2 ⟨n, hwn, rfl⟩
  refine ⟨n, hn, ?_⟩
  rw [hu, truncExp_eq_sumFin, truncExp_eq_sumFin, truncExp_eq_sumFin]
  have hstep1 : sumFin V n (fun i => V.smul (ratPow s i * (fact i : Rat)⁻¹)
      (iterEnd x i (sumFin V n (fun j => V.smul (ratPow t j * (fact j : Rat)⁻¹) (iterEnd x j v))))) =
      sumFin V n (fun i => sumFin V n (fun j =>
        V.smul (ratPow s i * (fact i : Rat)⁻¹ * (ratPow t j * (fact j : Rat)⁻¹)) (iterEnd x (i + j) v))) := by
    apply sumFin_congr
    intro i _
    have hmap : ∀ k f, iterEnd x i (sumFin V k f) = sumFin V k (fun j => iterEnd x i (f j)) := by
      intro k f
      induction k with
      | zero => exact iterEnd_zero_vec x i
      | succ k ihk => simp only [sumFin, iterEnd_add_vec, ihk]
    rw [hmap, sumFin_smul]
    apply sumFin_congr
    intro j _
    rw [iterEnd_smul_vec, ← V.mul_smul, ← iterEnd_add_idx]
  rw [hstep1]
  have hvan : ∀ i j, n ≤ i + j →
      V.smul (ratPow s i * (fact i : Rat)⁻¹ * (ratPow t j * (fact j : Rat)⁻¹)) (iterEnd x (i + j) v) =
      V.zero := by
    intro i j hij
    rw [iterEnd_eq_zero_of_le x hij hn, V.smul_zero]
  rw [sumFin_cauchy V n _ hvan]
  apply sumFin_congr
  intro k _
  have hre : sumFin V (k + 1) (fun j =>
      V.smul (ratPow s j * (fact j : Rat)⁻¹ * (ratPow t (k - j) * (fact (k - j) : Rat)⁻¹))
        (iterEnd x (j + (k - j)) v)) =
      sumFin V (k + 1) (fun j =>
        V.smul (ratPow s j * (fact j : Rat)⁻¹ * (ratPow t (k - j) * (fact (k - j) : Rat)⁻¹))
          (iterEnd x k v)) := by
    apply sumFin_congr
    intro j hj
    have hjk : j + (k - j) = k := by omega
    rw [hjk]
  rw [hre, sumFin_smul_const, rat_binom_exp s t k]

private lemma isExp_symm {V : QVec} {x : LinEnd V} (hx : IsLocNilp x) {t : Rat} {v w : V.Carrier}
    (h : IsExp x t v w) : IsExp x (-t) w v := by
  obtain ⟨u, hu⟩ := isExp_exists hx (-t) w
  have hsum : IsExp x (-t + t) v u := isExp_add_time h hu
  have h0 : -t + t = 0 := Rat.neg_add_cancel t
  rw [h0] at hsum
  have huv : u = v := isExp_unique hsum (isExp_zero_time hx v)
  rw [← huv]
  exact hu

/-! ### Part 2: Leibniz Rule & Adjoint Exponential Formula -/

private def iterComm {V : QVec} (x y : LinEnd V) : Nat → LinEnd V
  | 0 => y
  | k + 1 => commEnd x (iterComm x y k)

private lemma x_apply_comm {V : QVec} (x A : LinEnd V) (v : V.Carrier) :
    x.fn (A.fn v) = V.add ((commEnd x A).fn v) (A.fn (x.fn v)) := by
  change x.fn (A.fn v) = V.add (V.add (x.fn (A.fn v)) (V.neg (A.fn (x.fn v)))) (A.fn (x.fn v))
  rw [V.add_assoc, V.add_left_neg, qvec_add_zero]

private lemma iterComm_zero {V : QVec} (x y : LinEnd V) {m n : Nat}
    (hmn : m ≤ n) (hm : ∀ v, (iterComm x y m).fn v = V.zero) :
    ∀ v, (iterComm x y n).fn v = V.zero := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact hm
  | succ n ih =>
    if heq : m = n + 1 then
      subst heq; exact hm
    else
      intro v
      have hn := ih (by omega)
      change V.add (x.fn ((iterComm x y n).fn v)) (V.neg ((iterComm x y n).fn (x.fn v))) = V.zero
      rw [hn v, hn (x.fn v), x.map_zero, qvec_neg_zero, V.zero_add]

/-- Finite Leibniz rule: `x^k(y(v)) = ∑_{j=0}^k C(k, j) (ad_x^j y)(x^{k-j}(v))`. -/
private lemma leibniz_iterEnd {V : QVec} (x y : LinEnd V) (v : V.Carrier) :
    ∀ k : Nat, iterEnd x k (y.fn v) =
      sumFin V (k + 1) (fun j => V.smul (binom k j : Rat) ((iterComm x y j).fn (iterEnd x (k - j) v)))
  | 0 => by simp [iterEnd, sumFin, binom, iterComm, V.zero_add, V.one_smul]
  | k + 1 => by
    simp only [iterEnd]
    rw [leibniz_iterEnd x y v k, sumFin_map x]
    have hsplit : sumFin V (k + 1) (fun j => x.fn (V.smul (binom k j : Rat)
          ((iterComm x y j).fn (iterEnd x (k - j) v)))) =
        V.add
          (sumFin V (k + 1) (fun j => V.smul (binom k j : Rat)
            ((iterComm x y (j + 1)).fn (iterEnd x (k - j) v))))
          (sumFin V (k + 1) (fun j => V.smul (binom k j : Rat)
            ((iterComm x y j).fn (iterEnd x (k - j + 1) v)))) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro j _
      rw [x.map_smul, x_apply_comm x (iterComm x y j), V.smul_add]
      rfl
    rw [hsplit]
    have hrhs : sumFin V (k + 2) (fun j => V.smul (binom (k + 1) j : Rat)
          ((iterComm x y j).fn (iterEnd x (k + 1 - j) v))) =
        V.add
          (sumFin V (k + 1) (fun j => V.smul (binom k j : Rat)
            ((iterComm x y (j + 1)).fn (iterEnd x (k - j) v))))
          (sumFin V (k + 1) (fun j => V.smul (binom k j : Rat)
            ((iterComm x y j).fn (iterEnd x (k - j + 1) v)))) := by
      rw [sumFin_shift]
      simp only [binom, rat_natCast_one, Nat.sub_zero, V.one_smul]
      have hmid : sumFin V (k + 1) (fun j => V.smul ((binom k j + binom k (j + 1) : Nat) : Rat)
            ((iterComm x y (j + 1)).fn (iterEnd x (k + 1 - (j + 1)) v))) =
          V.add
            (sumFin V (k + 1) (fun j => V.smul (binom k j : Rat)
              ((iterComm x y (j + 1)).fn (iterEnd x (k - j) v))))
            (sumFin V (k + 1) (fun j => V.smul (binom k (j + 1) : Rat)
              ((iterComm x y (j + 1)).fn (iterEnd x (k - j) v)))) := by
        rw [← sumFin_add]
        apply sumFin_congr
        intro j _
        have hsub : k + 1 - (j + 1) = k - j := by omega
        rw [hsub, Rat.natCast_add, V.add_smul]
      rw [hmid]
      have hlast : V.smul (binom k (k + 1) : Rat)
          ((iterComm x y (k + 1)).fn (iterEnd x (k - k) v)) = V.zero := by
        have hgt : ∀ a b, a < b → binom a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
          | succ a iha =>
            intro b hb
            cases b with
            | zero => omega
            | succ b => simp only [binom]; rw [iha b (by omega), iha (b + 1) (by omega)]
        rw [hgt k (k + 1) (Nat.lt_succ_self k)]
        exact V.zero_smul _
      have hshift2 : sumFin V (k + 1) (fun j => V.smul (binom k j : Rat)
            ((iterComm x y j).fn (iterEnd x (k - j + 1) v))) =
          V.add ((iterComm x y 0).fn (iterEnd x (k + 1) v))
            (sumFin V (k + 1) (fun j => V.smul (binom k (j + 1) : Rat)
              ((iterComm x y (j + 1)).fn (iterEnd x (k - j) v)))) := by
        rw [sumFin_shift]
        simp only [binom, rat_natCast_one, Nat.sub_zero, V.one_smul]
        congr 1
        change sumFin V k (fun j => V.smul (binom k (j + 1) : Rat) ((iterComm x y (j + 1)).fn (iterEnd x (k - (j + 1) + 1) v))) =
          V.add (sumFin V k (fun j => V.smul (binom k (j + 1) : Rat) ((iterComm x y (j + 1)).fn (iterEnd x (k - j) v))))
            (V.smul (binom k (k + 1) : Rat) ((iterComm x y (k + 1)).fn (iterEnd x (k - k) v)))
        rw [hlast, qvec_add_zero]
        apply sumFin_congr
        intro j hj
        have hsub : k - (j + 1) + 1 = k - j := by omega
        rw [hsub]
      rw [hshift2, ← V.add_assoc, V.add_comm ((iterComm x y 0).fn (iterEnd x (k + 1) v)), V.add_assoc]
    exact hrhs.symm

/-- Truncated adjoint exponential `∑_{j=0}^{m-1} (t^j / j!) (ad_x^j y)(w)`. -/
private def truncAdExp {V : QVec} (x y : LinEnd V) (t : Rat) (m : Nat) (w : V.Carrier) : V.Carrier :=
  sumFin V m (fun j => V.smul (ratPow t j * (fact j : Rat)⁻¹) ((iterComm x y j).fn w))

/-- Adjoint exponential formula: `exp(tx)(y(v)) = exp(t ad_x)(y)(exp(tx)(v))`. -/
private lemma isExp_adj {V : QVec} (x y : LinEnd V) (t : Rat) {m : Nat}
    (hm : ∀ u, (iterComm x y m).fn u = V.zero) {v w : V.Carrier}
    (hvw : IsExp x t v w) :
    IsExp x t (y.fn v) (truncAdExp x y t m w) := by
  obtain ⟨n, hn, rfl⟩ := hvw
  let N := n + m
  have hN : iterEnd x N (y.fn v) = V.zero := by
    rw [leibniz_iterEnd x y v N]
    apply sumFin_eq_zero
    intro j _
    if hjm : m ≤ j then
      rw [iterComm_zero x y hjm hm, V.smul_zero]
    else
      have hnj : n ≤ N - j := by omega
      rw [iterEnd_eq_zero_of_le x hnj hn, (iterComm x y j).map_zero, V.smul_zero]
  refine ⟨N, hN, ?_⟩
  rw [truncExp_eq_sumFin]
  have hstep1 : sumFin V N (fun k => V.smul (ratPow t k * (fact k : Rat)⁻¹) (iterEnd x k (y.fn v))) =
      sumFin V N (fun k => sumFin V (k + 1) (fun j =>
        V.smul (ratPow t j * (fact j : Rat)⁻¹ * (ratPow t (k - j) * (fact (k - j) : Rat)⁻¹))
          ((iterComm x y j).fn (iterEnd x (k - j) v)))) := by
    apply sumFin_congr
    intro k _
    rw [leibniz_iterEnd x y v k, sumFin_smul]
    apply sumFin_congr
    intro j hj
    have hjk : j ≤ k := by omega
    rw [← V.mul_smul]
    congr 1
    have hpow : ratPow t k = ratPow t j * ratPow t (k - j) := by
      have hk : k = j + (k - j) := by omega
      conv_lhs => rw [hk]
      exact ratPow_add t j (k - j)
    have hbi := binom_invFact hjk
    calc ratPow t k * (fact k : Rat)⁻¹ * (binom k j : Rat)
        = ratPow t k * ((binom k j : Rat) * (fact k : Rat)⁻¹) := by
          rw [Rat.mul_assoc, Rat.mul_comm (fact k : Rat)⁻¹ (binom k j : Rat)]
      _ = (ratPow t j * ratPow t (k - j)) * ((fact j : Rat)⁻¹ * (fact (k - j) : Rat)⁻¹) := by
          rw [hpow, hbi]
      _ = ratPow t j * (fact j : Rat)⁻¹ * (ratPow t (k - j) * (fact (k - j) : Rat)⁻¹) := by
          rw [Rat.mul_assoc (ratPow t j), ← Rat.mul_assoc (ratPow t (k - j)),
            Rat.mul_comm (ratPow t (k - j)) (fact j : Rat)⁻¹,
            Rat.mul_assoc (fact j : Rat)⁻¹, ← Rat.mul_assoc (ratPow t j)]
  have hvan : ∀ i j, N ≤ i + j →
      V.smul (ratPow t i * (fact i : Rat)⁻¹ * (ratPow t j * (fact j : Rat)⁻¹))
        ((iterComm x y i).fn (iterEnd x j v)) = V.zero := by
    intro i j hij
    if him : m ≤ i then
      rw [iterComm_zero x y him hm, V.smul_zero]
    else
      have hnj : n ≤ j := by omega
      rw [iterEnd_eq_zero_of_le x hnj hn, (iterComm x y i).map_zero, V.smul_zero]
  rw [← sumFin_cauchy V N _ hvan] at hstep1
  rw [truncExp_eq_sumFin, hstep1]
  unfold truncAdExp
  symm
  rw [sumFin_trunc_of_zero V (m := m) (n := N) (by omega)]
  · apply sumFin_congr
    intro j _
    rw [← truncExp_eq_sumFin, ← truncExp_eq_of_le x t (m := n) (n := N) (by omega) hn,
      truncExp_eq_sumFin, sumFin_map (iterComm x y j), sumFin_smul]
    apply sumFin_congr
    intro r _
    rw [(iterComm x y j).map_smul, ← V.mul_smul]
  · intro j hjm _
    apply sumFin_eq_zero
    intro r _
    rw [iterComm_zero x y hjm hm, V.smul_zero]

/-! ### Part 3: Kac's Weyl Reflection on an `sl₂`-Triple -/

private lemma sl2_comm_fe {V : QVec} {e f h : LinEnd V} (hsl : IsSl2Triple e f h) (v : V.Carrier) :
    (commEnd f e).fn v = (negEnd h).fn v := by
  have hef := hsl.2.2 v
  change V.add (f.fn (e.fn v)) (V.neg (e.fn (f.fn v))) = V.neg (h.fn v)
  rw [← hef]
  change V.add (f.fn (e.fn v)) (V.neg (e.fn (f.fn v))) =
    V.neg (V.add (e.fn (f.fn v)) (V.neg (f.fn (e.fn v))))
  rw [qvec_neg_add, qvec_neg_neg, V.add_comm]

private lemma sl2_comm_eh {V : QVec} {e f h : LinEnd V} (hsl : IsSl2Triple e f h) (v : V.Carrier) :
    (commEnd e h).fn v = (smulEnd (-2) e).fn v := by
  have hhe : (commEnd h e).fn v = V.smul 2 (e.fn v) := hsl.1 v
  change V.add (e.fn (h.fn v)) (V.neg (h.fn (e.fn v))) = V.smul (-2) (e.fn v)
  rw [qvec_neg_smul, ← hhe]
  change V.add (e.fn (h.fn v)) (V.neg (h.fn (e.fn v))) =
    V.neg (V.add (h.fn (e.fn v)) (V.neg (e.fn (h.fn v))))
  rw [qvec_neg_add, qvec_neg_neg, V.add_comm]

private lemma sl2_comm_fh {V : QVec} {e f h : LinEnd V} (hsl : IsSl2Triple e f h) (v : V.Carrier) :
    (commEnd f h).fn v = (smulEnd 2 f).fn v := by
  have hhf : (commEnd h f).fn v = V.smul (-2) (f.fn v) := hsl.2.1 v
  change V.add (f.fn (h.fn v)) (V.neg (h.fn (f.fn v))) = V.smul 2 (f.fn v)
  have hneg : V.neg (V.smul (-2) (f.fn v)) = V.smul 2 (f.fn v) := by
    rw [qvec_neg_smul, qvec_neg_neg]
  rw [← hneg, ← hhf]
  change V.add (f.fn (h.fn v)) (V.neg (h.fn (f.fn v))) =
    V.neg (V.add (h.fn (f.fn v)) (V.neg (f.fn (h.fn v))))
  rw [qvec_neg_add, qvec_neg_neg, V.add_comm]

private lemma commEnd_self {V : QVec} (x : LinEnd V) (v : V.Carrier) :
    (commEnd x x).fn v = V.zero :=
  qvec_add_right_neg V (x.fn (x.fn v))

private lemma commEnd_neg_right {V : QVec} (x A : LinEnd V) (v : V.Carrier) :
    (commEnd x (negEnd A)).fn v = V.neg ((commEnd x A).fn v) := by
  change V.add (x.fn (V.neg (A.fn v))) (V.neg (V.neg (A.fn (x.fn v)))) =
    V.neg (V.add (x.fn (A.fn v)) (V.neg (A.fn (x.fn v))))
  rw [linEnd_map_neg, qvec_neg_add]

private lemma commEnd_smul_right {V : QVec} (x A : LinEnd V) (c : Rat) (v : V.Carrier) :
    (commEnd x (smulEnd c A)).fn v = V.smul c ((commEnd x A).fn v) := by
  change V.add (x.fn (V.smul c (A.fn v))) (V.neg (V.smul c (A.fn (x.fn v)))) =
    V.smul c (V.add (x.fn (A.fn v)) (V.neg (A.fn (x.fn v))))
  rw [x.map_smul, V.smul_add, qvec_smul_neg]

private lemma commEnd_congr_right {V : QVec} (x : LinEnd V) {A B : LinEnd V}
    (h : ∀ v, A.fn v = B.fn v) (v : V.Carrier) :
    (commEnd x A).fn v = (commEnd x B).fn v := by
  change V.add (x.fn (A.fn v)) (V.neg (A.fn (x.fn v))) =
    V.add (x.fn (B.fn v)) (V.neg (B.fn (x.fn v)))
  rw [h v, h (x.fn v)]

private lemma isExp_add_vec {V : QVec} {x : LinEnd V} {t : Rat} {v₁ w₁ v₂ w₂ : V.Carrier}
    (h1 : IsExp x t v₁ w₁) (h2 : IsExp x t v₂ w₂) :
    IsExp x t (V.add v₁ v₂) (V.add w₁ w₂) := by
  obtain ⟨n₁, hn₁, rfl⟩ := h1
  obtain ⟨n₂, hn₂, rfl⟩ := h2
  let N := n₁ + n₂
  have h1N : iterEnd x N v₁ = V.zero := iterEnd_eq_zero_of_le x (Nat.le_add_right n₁ n₂) hn₁
  have h2N : iterEnd x N v₂ = V.zero := iterEnd_eq_zero_of_le x (Nat.le_add_left n₂ n₁) hn₂
  refine ⟨N, by rw [iterEnd_add_vec, h1N, h2N, V.zero_add], ?_⟩
  rw [← truncExp_eq_of_le x t (Nat.le_add_right n₁ n₂) hn₁,
    ← truncExp_eq_of_le x t (Nat.le_add_left n₂ n₁) hn₂,
    truncExp_eq_sumFin, truncExp_eq_sumFin, truncExp_eq_sumFin, ← sumFin_add]
  apply sumFin_congr
  intro j _
  rw [iterEnd_add_vec, V.smul_add]

private lemma isExp_smul_vec {V : QVec} {x : LinEnd V} {t c : Rat} {v w : V.Carrier}
    (h : IsExp x t v w) : IsExp x t (V.smul c v) (V.smul c w) := by
  obtain ⟨n, hn, rfl⟩ := h
  refine ⟨n, by rw [iterEnd_smul_vec, hn, V.smul_zero], ?_⟩
  rw [truncExp_eq_sumFin, truncExp_eq_sumFin, sumFin_smul]
  apply sumFin_congr
  intro j _
  rw [iterEnd_smul_vec, ← V.mul_smul, Rat.mul_comm c, V.mul_smul]

private lemma isExp_neg_vec {V : QVec} {x : LinEnd V} {t : Rat} {v w : V.Carrier}
    (h : IsExp x t v w) : IsExp x t (V.neg v) (V.neg w) := by
  rw [← qvec_neg_one_smul, ← qvec_neg_one_smul]
  exact isExp_smul_vec h

private lemma weyl_sl2_action {V : QVec} (e f h : LinEnd V)
    (hsl : IsSl2Triple e f h) (he : IsLocNilp e) (hf : IsLocNilp f) :
    (∀ v, ∃ w, IsWeyl e f v w) ∧
    (∀ v w, IsWeyl e f v w →
      IsWeyl e f (e.fn v) ((negEnd f).fn w) ∧
      IsWeyl e f (f.fn v) ((negEnd e).fn w) ∧
      IsWeyl e f (h.fn v) ((negEnd h).fn w)) := by
  have htot : ∀ v, ∃ w, IsWeyl e f v w := by
    intro v
    obtain ⟨v₁, hv₁⟩ := isExp_exists hf 1 v
    obtain ⟨v₂, hv₂⟩ := isExp_exists he (-1) v₁
    obtain ⟨w, hw⟩ := isExp_exists hf 1 v₂
    exact ⟨w, v₁, v₂, hv₁, hv₂, hw⟩
  -- Adjoint actions of f (t = 1) on e, h, f
  have hfe1 : ∀ u, (iterComm f e 1).fn u = (negEnd h).fn u := sl2_comm_fe hsl
  have hfe2 : ∀ u, (iterComm f e 2).fn u = (smulEnd (-2) f).fn u := fun u => by
    change (commEnd f (iterComm f e 1)).fn u = V.smul (-2) (f.fn u)
    rw [commEnd_congr_right f hfe1 u, commEnd_neg_right, sl2_comm_fh hsl u]
    change V.neg (V.smul 2 (f.fn u)) = V.smul (-2) (f.fn u)
    exact (qvec_neg_smul V 2 (f.fn u)).symm
  have hfe3 : ∀ u, (iterComm f e 3).fn u = V.zero := fun u => by
    change (commEnd f (iterComm f e 2)).fn u = V.zero
    rw [commEnd_congr_right f hfe2 u, commEnd_smul_right, commEnd_self, V.smul_zero]
  have hfh1 : ∀ u, (iterComm f h 1).fn u = (smulEnd 2 f).fn u := sl2_comm_fh hsl
  have hfh2 : ∀ u, (iterComm f h 2).fn u = V.zero := fun u => by
    change (commEnd f (iterComm f h 1)).fn u = V.zero
    rw [commEnd_congr_right f hfh1 u, commEnd_smul_right, commEnd_self, V.smul_zero]
  have hff1 : ∀ u, (iterComm f f 1).fn u = V.zero := commEnd_self f
  -- Adjoint actions of e (t = -1) on e, h, f
  have hee1 : ∀ u, (iterComm e e 1).fn u = V.zero := commEnd_self e
  have heh1 : ∀ u, (iterComm e h 1).fn u = (smulEnd (-2) e).fn u := sl2_comm_eh hsl
  have heh2 : ∀ u, (iterComm e h 2).fn u = V.zero := fun u => by
    change (commEnd e (iterComm e h 1)).fn u = V.zero
    rw [commEnd_congr_right e heh1 u, commEnd_smul_right, commEnd_self, V.smul_zero]
  have hef1 : ∀ u, (iterComm e f 1).fn u = h.fn u := hsl.2.2
  have hef2 : ∀ u, (iterComm e f 2).fn u = (smulEnd (-2) e).fn u := fun u => by
    change (commEnd e (iterComm e f 1)).fn u = (smulEnd (-2) e).fn u
    rw [commEnd_congr_right e hef1 u, sl2_comm_eh hsl u]
  have hef3 : ∀ u, (iterComm e f 3).fn u = V.zero := fun u => by
    change (commEnd e (iterComm e f 2)).fn u = V.zero
    rw [commEnd_congr_right e hef2 u, commEnd_smul_right, commEnd_self, V.smul_zero]
  -- Explicit formulas for truncAdExp
  have exp_f_e : ∀ u v', IsExp f 1 u v' → IsExp f 1 (e.fn u) (V.add (V.add (e.fn v') (V.neg (h.fn v'))) (V.neg (f.fn v'))) := by
    intro u v' huv
    have h0 := isExp_adj f e 1 hfe3 huv
    have heq : truncAdExp f e 1 3 v' = V.add (V.add (e.fn v') (V.neg (h.fn v'))) (V.neg (f.fn v')) := by
      simp only [truncAdExp, sumFin, V.zero_add]
      rw [hfe1 v', hfe2 v']
      change V.add (V.add (V.smul (1 * (1 : Rat)⁻¹) (e.fn v'))
        (V.smul ((1 * 1) * ((1 * 1 : Nat) : Rat)⁻¹) (V.neg (h.fn v'))))
        (V.smul ((1 * (1 * 1)) * ((2 * (1 * 1) : Nat) : Rat)⁻¹) (V.smul (-2) (f.fn v'))) = _
      have c0 : (1 : Rat) * (1 : Rat)⁻¹ = 1 := by rw [rat_inv_one, Rat.mul_one]
      have c1 : (1 * 1 : Rat) * ((1 * 1 : Nat) : Rat)⁻¹ = 1 := by rw [Rat.mul_one, Nat.mul_one, rat_natCast_one, rat_inv_one, Rat.mul_one]
      have c2 : (1 * (1 * 1) : Rat) * ((2 * (1 * 1) : Nat) : Rat)⁻¹ * (-2 : Rat) = -1 := by rw [Rat.mul_one, Rat.mul_one, Rat.one_mul]; exact rat_inv_two_mul_neg_two
      rw [c0, c1, V.one_smul, V.one_smul, ← V.mul_smul, c2, qvec_neg_one_smul]
    rw [heq] at h0; exact h0
  have exp_f_h : ∀ u v', IsExp f 1 u v' → IsExp f 1 (h.fn u) (V.add (h.fn v') (V.smul 2 (f.fn v'))) := by
    intro u v' huv
    have h0 := isExp_adj f h 1 hfh2 huv
    have heq : truncAdExp f h 1 2 v' = V.add (h.fn v') (V.smul 2 (f.fn v')) := by
      simp only [truncAdExp, sumFin, V.zero_add]
      rw [hfh1 v']
      change V.add (V.smul (1 * (1 : Rat)⁻¹) (h.fn v'))
        (V.smul ((1 * 1) * ((1 * 1 : Nat) : Rat)⁻¹) (V.smul 2 (f.fn v'))) = _
      have c0 : (1 : Rat) * (1 : Rat)⁻¹ = 1 := by rw [rat_inv_one, Rat.mul_one]
      have c1 : (1 * 1 : Rat) * ((1 * 1 : Nat) : Rat)⁻¹ = 1 := by rw [Rat.mul_one, Nat.mul_one, rat_natCast_one, rat_inv_one, Rat.mul_one]
      rw [c0, c1, V.one_smul, V.one_smul]
    rw [heq] at h0; exact h0
  have exp_f_f : ∀ u v', IsExp f 1 u v' → IsExp f 1 (f.fn u) (f.fn v') := by
    intro u v' huv
    have h0 := isExp_adj f f 1 hff1 huv
    have heq : truncAdExp f f 1 1 v' = f.fn v' := by
      simp only [truncAdExp, sumFin, V.zero_add]
      change V.smul (1 * (1 : Rat)⁻¹) (f.fn v') = f.fn v'
      have c0 : (1 : Rat) * (1 : Rat)⁻¹ = 1 := by rw [rat_inv_one, Rat.mul_one]
      rw [c0, V.one_smul]
    rw [heq] at h0; exact h0
  have exp_e_e : ∀ u v', IsExp e (-1) u v' → IsExp e (-1) (e.fn u) (e.fn v') := by
    intro u v' huv
    have h0 := isExp_adj e e (-1) hee1 huv
    have heq : truncAdExp e e (-1) 1 v' = e.fn v' := by
      simp only [truncAdExp, sumFin, V.zero_add]
      change V.smul (1 * (1 : Rat)⁻¹) (e.fn v') = e.fn v'
      have c0 : (1 : Rat) * (1 : Rat)⁻¹ = 1 := by rw [rat_inv_one, Rat.mul_one]
      rw [c0, V.one_smul]
    rw [heq] at h0; exact h0
  have exp_e_h : ∀ u v', IsExp e (-1) u v' → IsExp e (-1) (h.fn u) (V.add (h.fn v') (V.smul 2 (e.fn v'))) := by
    intro u v' huv
    have h0 := isExp_adj e h (-1) heh2 huv
    have heq : truncAdExp e h (-1) 2 v' = V.add (h.fn v') (V.smul 2 (e.fn v')) := by
      simp only [truncAdExp, sumFin, V.zero_add]
      rw [heh1 v']
      change V.add (V.smul (1 * (1 : Rat)⁻¹) (h.fn v'))
        (V.smul (((-1) * 1) * ((1 * 1 : Nat) : Rat)⁻¹) (V.smul (-2) (e.fn v'))) = _
      have c0 : (1 : Rat) * (1 : Rat)⁻¹ = 1 := by rw [rat_inv_one, Rat.mul_one]
      have c1 : ((-1) * 1 : Rat) * ((1 * 1 : Nat) : Rat)⁻¹ * (-2 : Rat) = 2 := by rw [Rat.mul_one, Nat.mul_one, rat_natCast_one, rat_inv_one, Rat.mul_one, Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
      rw [c0, V.one_smul, ← V.mul_smul, c1]
    rw [heq] at h0; exact h0
  have exp_e_f : ∀ u v', IsExp e (-1) u v' → IsExp e (-1) (f.fn u) (V.add (V.add (f.fn v') (V.neg (h.fn v'))) (V.neg (e.fn v'))) := by
    intro u v' huv
    have h0 := isExp_adj e f (-1) hef3 huv
    have heq : truncAdExp e f (-1) 3 v' = V.add (V.add (f.fn v') (V.neg (h.fn v'))) (V.neg (e.fn v')) := by
      simp only [truncAdExp, sumFin, V.zero_add]
      rw [hef1 v', hef2 v']
      change V.add (V.add (V.smul (1 * (1 : Rat)⁻¹) (f.fn v'))
        (V.smul (((-1) * 1) * ((1 * 1 : Nat) : Rat)⁻¹) (h.fn v')))
        (V.smul (((-1) * ((-1) * 1)) * ((2 * (1 * 1) : Nat) : Rat)⁻¹) (V.smul (-2) (e.fn v'))) = _
      have c0 : (1 : Rat) * (1 : Rat)⁻¹ = 1 := by rw [rat_inv_one, Rat.mul_one]
      have c1 : ((-1) * 1 : Rat) * ((1 * 1 : Nat) : Rat)⁻¹ = -1 := by rw [Rat.mul_one, Nat.mul_one, rat_natCast_one, rat_inv_one, Rat.mul_one]
      have c2 : ((-1) * ((-1) * 1) : Rat) * ((2 * (1 * 1) : Nat) : Rat)⁻¹ * (-2 : Rat) = -1 := by rw [Rat.mul_one, Rat.neg_mul, Rat.one_mul, Rat.neg_neg, Rat.one_mul]; exact rat_inv_two_mul_neg_two
      rw [c0, c1, V.one_smul, qvec_neg_one_smul, ← V.mul_smul, c2, qvec_neg_one_smul]
    rw [heq] at h0; exact h0
  -- Helper identity in any QVec: (a - (b + 2a)) - (c - b - a) = -c
  have halg1 : ∀ a b c : V.Carrier,
      V.add (V.add a (V.neg (V.add b (V.smul 2 a))))
        (V.neg (V.add (V.add c (V.neg b)) (V.neg a))) = V.neg c := by
    intro a b c
    have h2a : V.smul 2 a = V.add a a := by
      have : (2 : Rat) = 1 + 1 := rat_two_eq
      rw [this, V.add_smul, V.one_smul]
    rw [h2a, qvec_neg_add, qvec_neg_add, qvec_neg_add, qvec_neg_add, qvec_neg_neg, qvec_neg_neg]
    -- Goal: ((a + (-b + (-a + -a))) + ((-c + b) + a)) = -c
    have hcancel_a : V.add a (V.add (V.neg b) (V.add (V.neg a) (V.neg a))) =
        V.add (V.neg b) (V.neg a) := by
      rw [V.add_comm a, V.add_assoc (V.neg b), V.add_assoc (V.neg a), V.add_left_neg, qvec_add_zero]
    rw [hcancel_a]
    -- Goal: ((-b + -a) + ((-c + b) + a)) = -c
    rw [V.add_assoc (V.neg b), ← V.add_assoc (V.neg a), V.add_comm (V.neg a),
      V.add_assoc (V.add (V.neg c) b), V.add_left_neg, qvec_add_zero,
      V.add_comm (V.neg c) b, ← V.add_assoc (V.neg b), V.add_left_neg, V.zero_add]
  have halg2 : ∀ a b c : V.Carrier,
      V.add (V.add b (V.smul 2 a)) (V.smul 2 (V.add (V.add c (V.neg b)) (V.neg a))) =
        V.add (V.smul 2 c) (V.neg b) := by
    intro a b c
    have h2 : ∀ u : V.Carrier, V.smul 2 u = V.add u u := fun u => by
      have : (2 : Rat) = 1 + 1 := rat_two_eq
      rw [this, V.add_smul, V.one_smul]
    rw [V.smul_add, V.smul_add, qvec_smul_neg, qvec_smul_neg]
    -- ((b + 2a) + ((2c + -2b) + -2a)) = 2c + -b
    rw [V.add_assoc b, V.add_comm (V.smul 2 a), V.add_assoc (V.add (V.smul 2 c) (V.neg (V.smul 2 b))),
      V.add_left_neg, qvec_add_zero]
    -- b + (2c + -2b) = 2c + -b
    rw [h2 b, qvec_neg_add, V.add_comm b, V.add_assoc (V.smul 2 c), V.add_assoc (V.neg b),
      V.add_left_neg, qvec_add_zero]
  have halg3 : ∀ b c : V.Carrier,
      V.add (V.smul 2 c) (V.neg (V.add b (V.smul 2 c))) = V.neg b := by
    intro b c
    rw [qvec_neg_add, V.add_comm (V.neg b), ← V.add_assoc, qvec_add_right_neg, V.zero_add]
  refine ⟨htot, ?_⟩
  intro v w ⟨v₁, v₂, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · -- r e r⁻¹ = -f
    have s1 := exp_f_e v v₁ h1
    have s2 := isExp_add_vec (isExp_add_vec (exp_e_e v₁ v₂ h2) (isExp_neg_vec (exp_e_h v₁ v₂ h2)))
      (isExp_neg_vec (exp_e_f v₁ v₂ h2))
    rw [halg1 (e.fn v₂) (h.fn v₂) (f.fn v₂)] at s2
    have s3 := isExp_neg_vec (exp_f_f v₂ w h3)
    exact ⟨_, _, s1, s2, s3⟩
  · -- r f r⁻¹ = -e
    have s1 := exp_f_f v v₁ h1
    have s2 := exp_e_f v₁ v₂ h2
    have s3 := isExp_add_vec (isExp_add_vec (exp_f_f v₂ w h3) (isExp_neg_vec (exp_f_h v₂ w h3)))
      (isExp_neg_vec (exp_f_e v₂ w h3))
    rw [halg1 (f.fn w) (h.fn w) (e.fn w)] at s3
    exact ⟨_, _, s1, s2, s3⟩
  · -- r h r⁻¹ = -h
    have s1 := exp_f_h v v₁ h1
    have s2 := isExp_add_vec (exp_e_h v₁ v₂ h2) (isExp_smul_vec (c := 2) (exp_e_f v₁ v₂ h2))
    rw [halg2 (e.fn v₂) (h.fn v₂) (f.fn v₂)] at s2
    have s3 := isExp_add_vec (isExp_smul_vec (c := 2) (exp_f_f v₂ w h3))
      (isExp_neg_vec (exp_f_h v₂ w h3))
    rw [halg3 (h.fn w) (f.fn w)] at s3
    exact ⟨_, _, s1, s2, s3⟩

/-! ### Part 4: Kac-Moody Intertwining & Equivalence `(1) ↔ (2)` on All Real Roots -/

private lemma rep_iterComm {g : QLieAlg} {V : QVec} (ρ : QLieRep g V)
    (x y : g.vec.Carrier) :
    ∀ j v, (ρ.act (iterEnd (adEnd g x) j y)).fn v = (iterComm (ρ.act x) (ρ.act y) j).fn v
  | 0, _ => rfl
  | j + 1, v => by
    simp only [iterEnd, iterComm]
    change (ρ.act (g.br x (iterEnd (adEnd g x) j y))).fn v =
      (commEnd (ρ.act x) (iterComm (ρ.act x) (ρ.act y) j)).fn v
    rw [ρ.map_br]
    exact commEnd_congr_right (ρ.act x) (rep_iterComm ρ x y j) v

private lemma rep_truncExp_ad {g : QLieAlg} {V : QVec} (ρ : QLieRep g V)
    (x y : g.vec.Carrier) (t : Rat) :
    ∀ m w, (ρ.act (truncExp (adEnd g x) t m y)).fn w = truncAdExp (ρ.act x) (ρ.act y) t m w
  | 0, w => ρ.map_zero w
  | m + 1, w => by
    simp only [truncExp, truncAdExp, sumFin]
    rw [ρ.map_add]
    change V.add ((ρ.act (truncExp (adEnd g x) t m y)).fn w)
      ((ρ.act (g.vec.smul (ratPow t m * (fact m : Rat)⁻¹) (iterEnd (adEnd g x) m y))).fn w) = _
    rw [ρ.map_smul]
    change V.add ((ρ.act (truncExp (adEnd g x) t m y)).fn w)
      (V.smul (ratPow t m * (fact m : Rat)⁻¹) ((ρ.act (iterEnd (adEnd g x) m y)).fn w)) = _
    rw [rep_truncExp_ad ρ x y t m w, rep_iterComm ρ x y m w]
    rfl

private lemma rep_intertwine_exp {g : QLieAlg} {V : QVec} (ρ : QLieRep g V)
    (x y z : g.vec.Carrier) (t : Rat)
    (hxyz : IsExp (adEnd g x) t y z) {v w : V.Carrier}
    (hvw : IsExp (ρ.act x) t v w) :
    IsExp (ρ.act x) t ((ρ.act y).fn v) ((ρ.act z).fn w) := by
  obtain ⟨m, hm, rfl⟩ := hxyz
  have hm' : ∀ u, (iterComm (ρ.act x) (ρ.act y) m).fn u = V.zero := fun u => by
    rw [← rep_iterComm ρ x y m u, hm, ρ.map_zero]
  have hadj := isExp_adj (ρ.act x) (ρ.act y) t hm' hvw
  rw [rep_truncExp_ad ρ x y t m w]
  exact hadj

private lemma rep_intertwine_weyl {g : QLieAlg} {V : QVec} (ρ : QLieRep g V)
    (e f y z : g.vec.Carrier)
    (hyz : IsWeyl (adEnd g e) (adEnd g f) y z) {v w : V.Carrier}
    (hvw : IsWeyl (ρ.act e) (ρ.act f) v w) :
    IsWeyl (ρ.act e) (ρ.act f) ((ρ.act y).fn v) ((ρ.act z).fn w) := by
  obtain ⟨y₁, y₂, hy1, hy2, hy3⟩ := hyz
  obtain ⟨v₁, v₂, hv1, hv2, hv3⟩ := hvw
  exact ⟨(ρ.act y₁).fn v₁, (ρ.act y₂).fn v₂,
    rep_intertwine_exp ρ f y y₁ 1 hy1 hv1,
    rep_intertwine_exp ρ e y₁ y₂ (-1) hy2 hv2,
    rep_intertwine_exp ρ f y₂ z 1 hy3 hv3⟩

private lemma isWeyl_unique {V : QVec} {e f : LinEnd V} {v w₁ w₂ : V.Carrier}
    (h1 : IsWeyl e f v w₁) (h2 : IsWeyl e f v w₂) : w₁ = w₂ := by
  obtain ⟨a₁, a₂, ha1, ha2, ha3⟩ := h1
  obtain ⟨b₁, b₂, hb1, hb2, hb3⟩ := h2
  have h1eq : a₁ = b₁ := isExp_unique ha1 hb1
  subst h1eq
  have h2eq : a₂ = b₂ := isExp_unique ha2 hb2
  subst h2eq
  exact isExp_unique ha3 hb3

private lemma isWeyl_zero {V : QVec} (e f : LinEnd V) : IsWeyl e f V.zero V.zero :=
  ⟨V.zero, V.zero, isExp_zero_vec f 1, isExp_zero_vec e (-1), isExp_zero_vec f 1⟩

private lemma isWeyl_surj {V : QVec} {e f : LinEnd V} (he : IsLocNilp e) (hf : IsLocNilp f)
    (w : V.Carrier) : ∃ v, IsWeyl e f v w := by
  obtain ⟨v₂, hv₂⟩ := isExp_exists hf (-1) w
  obtain ⟨v₁, hv₁⟩ := isExp_exists he 1 v₂
  obtain ⟨v, hv⟩ := isExp_exists hf (-1) v₁
  have h1 : IsExp f 1 v v₁ := by
    have := isExp_symm hf hv
    have hneg : -(-1 : Rat) = 1 := Rat.neg_neg 1
    rw [hneg] at this; exact this
  have h2 : IsExp e (-1) v₁ v₂ := isExp_symm he hv₁
  have h3 : IsExp f 1 v₂ w := by
    have := isExp_symm hf hv₂
    have hneg : -(-1 : Rat) = 1 := Rat.neg_neg 1
    rw [hneg] at this; exact this
  exact ⟨v, v₁, v₂, h1, h2, h3⟩

private lemma rep_locNilp_of_weyl {g : QLieAlg} {V : QVec} (ρ : QLieRep g V)
    (e f y z : g.vec.Carrier)
    (he : IsLocNilp (ρ.act e)) (hf : IsLocNilp (ρ.act f))
    (hyz : IsWeyl (adEnd g e) (adEnd g f) y z)
    (hy : IsLocNilp (ρ.act y)) : IsLocNilp (ρ.act z) := by
  intro w
  obtain ⟨v, hvw⟩ := isWeyl_surj he hf w
  obtain ⟨n, hn⟩ := hy v
  have hiter : ∀ k, IsWeyl (ρ.act e) (ρ.act f) (iterEnd (ρ.act y) k v) (iterEnd (ρ.act z) k w) := by
    intro k
    induction k with
    | zero => exact hvw
    | succ k ihk =>
      simp only [iterEnd]
      exact rep_intertwine_weyl ρ e f y z hyz ihk
  have hn_weyl := hiter n
  rw [hn] at hn_weyl
  exact ⟨n, isWeyl_unique hn_weyl (isWeyl_zero (ρ.act e) (ρ.act f))⟩

private theorem kac_moody_def1_iff_def2 (K : KacMoodyData) (V : QVec) (ρ : QLieRep K.g V) :
    (∀ i : K.I, IsLocNilp (ρ.act (K.e i)) ∧ IsLocNilp (ρ.act (K.f i))) ↔
    (∀ (w : List K.I) (j : K.I) (x y : K.g.vec.Carrier),
      IsWeylWordAct K w (K.e j) x → IsWeylWordAct K w (K.f j) y →
      IsLocNilp (ρ.act x) ∧ IsLocNilp (ρ.act y)) := by
  constructor
  · intro h1 w
    have hprop : ∀ (w : List K.I) (a b : K.g.vec.Carrier),
        IsWeylWordAct K w a b → IsLocNilp (ρ.act a) → IsLocNilp (ρ.act b) := by
      intro w
      induction w with
      | nil => intro a b hab ha; subst hab; exact ha
      | cons i w ih =>
        intro a b ⟨mid, hmid, hstep⟩ ha
        have hmid_nilp := ih a mid hmid ha
        exact rep_locNilp_of_weyl ρ (K.e i) (K.f i) mid b (h1 i).1 (h1 i).2 hstep hmid_nilp
    intro j x y hx hy
    exact ⟨hprop w (K.e j) x hx (h1 j).1, hprop w (K.f j) y hy (h1 j).2⟩
  · intro h2 i
    exact h2 [] i (K.e i) (K.f i) rfl rfl

/-! ### Part 5: Concrete Untwisted Affine `sl₂` Loop Representation `V = (ℤ → ℚ × ℚ)` -/

private def loopVec : QVec where
  Carrier := Int → Rat × Rat
  zero := fun _ => (0, 0)
  add := fun u v k => ((u k).1 + (v k).1, (u k).2 + (v k).2)
  neg := fun u k => (-(u k).1, -(u k).2)
  smul := fun c u k => (c * (u k).1, c * (u k).2)
  add_assoc := fun _ _ _ => funext fun _ => Prod.ext (Rat.add_assoc _ _ _) (Rat.add_assoc _ _ _)
  zero_add := fun _ => funext fun _ => Prod.ext (Rat.zero_add _) (Rat.zero_add _)
  add_comm := fun _ _ => funext fun _ => Prod.ext (Rat.add_comm _ _) (Rat.add_comm _ _)
  add_left_neg := fun _ => funext fun _ => Prod.ext (Rat.neg_add_cancel _) (Rat.neg_add_cancel _)
  smul_zero := fun r => funext fun _ => Prod.ext (Rat.mul_zero r) (Rat.mul_zero r)
  zero_smul := fun _ => funext fun _ => Prod.ext (Rat.zero_mul _) (Rat.zero_mul _)
  one_smul := fun _ => funext fun _ => Prod.ext (Rat.one_mul _) (Rat.one_mul _)
  smul_add := fun _ _ _ => funext fun _ => Prod.ext (Rat.mul_add _ _ _) (Rat.mul_add _ _ _)
  add_smul := fun _ _ _ => funext fun _ => Prod.ext (Rat.add_mul _ _ _) (Rat.add_mul _ _ _)
  mul_smul := fun _ _ _ => funext fun _ => Prod.ext (Rat.mul_assoc _ _ _) (Rat.mul_assoc _ _ _)

private def opE1 : LinEnd loopVec where
  fn := fun v k => ((v k).2, 0)
  map_zero := rfl
  map_add := fun _ _ => funext fun _ => Prod.ext rfl (Rat.add_zero 0).symm
  map_smul := fun r _ => funext fun _ => Prod.ext rfl (Rat.mul_zero r).symm

private def opF1 : LinEnd loopVec where
  fn := fun v k => (0, (v k).1)
  map_zero := rfl
  map_add := fun _ _ => funext fun _ => Prod.ext (Rat.add_zero 0).symm rfl
  map_smul := fun r _ => funext fun _ => Prod.ext (Rat.mul_zero r).symm rfl

private def opH1 : LinEnd loopVec where
  fn := fun v k => ((v k).1, -(v k).2)
  map_zero := funext fun _ => Prod.ext rfl Rat.neg_zero
  map_add := fun _ _ => funext fun _ => Prod.ext rfl Rat.neg_add
  map_smul := fun r a => funext fun k => Prod.ext rfl (Rat.mul_neg r (a k).2).symm

private def opT : LinEnd loopVec where
  fn := fun v k => v (k - 1)
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def opE0 : LinEnd loopVec where
  fn := fun v k => (0, (v (k - 1)).1)
  map_zero := rfl
  map_add := fun _ _ => funext fun _ => Prod.ext (Rat.add_zero 0).symm rfl
  map_smul := fun r _ => funext fun _ => Prod.ext (Rat.mul_zero r).symm rfl

private def opF0 : LinEnd loopVec where
  fn := fun v k => ((v (k + 1)).2, 0)
  map_zero := rfl
  map_add := fun _ _ => funext fun _ => Prod.ext rfl (Rat.add_zero 0).symm
  map_smul := fun r _ => funext fun _ => Prod.ext rfl (Rat.mul_zero r).symm

private def opH0 : LinEnd loopVec where
  fn := fun v k => (-(v k).1, (v k).2)
  map_zero := funext fun _ => Prod.ext Rat.neg_zero rfl
  map_add := fun _ _ => funext fun _ => Prod.ext Rat.neg_add rfl
  map_smul := fun r a => funext fun k => Prod.ext (Rat.mul_neg r (a k).1).symm rfl

private def opEReal (n : Int) : LinEnd loopVec where
  fn := fun v k => ((v (k - n)).2, 0)
  map_zero := rfl
  map_add := fun _ _ => funext fun _ => Prod.ext rfl (Rat.add_zero 0).symm
  map_smul := fun r _ => funext fun _ => Prod.ext rfl (Rat.mul_zero r).symm

private lemma rat_add_self (a : Rat) : a + a = 2 * a := by
  have h2 : (2 : Rat) = 1 + 1 := rat_two_eq
  rw [h2, Rat.add_mul, Rat.one_mul]

private lemma rat_neg_add_neg (a : Rat) : -a + -a = (-2) * a := by
  rw [← Rat.neg_add, rat_add_self, Rat.neg_mul]

private theorem affine_sl2_loop_witness :
    ∃ (V : QVec) (e₀ f₀ h₀ e₁ f₁ h₁ T : LinEnd V) (eReal : Int → LinEnd V),
      IsSl2Triple e₀ f₀ h₀ ∧ IsSl2Triple e₁ f₁ h₁ ∧
      (∀ v, (commEnd h₁ e₀).fn v = (smulEnd (-2) e₀).fn v) ∧
      (∀ v, (commEnd h₀ e₁).fn v = (smulEnd (-2) e₁).fn v) ∧
      (∀ v, (commEnd e₁ f₀).fn v = V.zero) ∧
      (∀ v, (commEnd e₀ f₁).fn v = V.zero) ∧
      (∀ v, e₀.fn v = (compEnd T f₁).fn v) ∧
      (∀ v, (compEnd T f₀).fn v = e₁.fn v) ∧
      (∀ v, (commEnd T e₁).fn v = V.zero) ∧
      (∀ v, (eReal 0).fn v = e₁.fn v) ∧
      (∀ n v, (eReal (n + 1)).fn v = (compEnd T (eReal n)).fn v) ∧
      IsLocNilp e₀ ∧ IsLocNilp f₀ ∧ IsLocNilp e₁ ∧ IsLocNilp f₁ ∧
      ¬IsLocNilp h₀ ∧ ¬IsLocNilp h₁ ∧
      (∀ n : Int, IsLocNilp (eReal n) ∧ ∃ v, (eReal n).fn v ≠ V.zero) ∧
      (∃ v : V.Carrier, v ≠ V.zero ∧ ∀ n : Nat, iterEnd T n v ≠ V.zero) := by
  refine ⟨loopVec, opE0, opF0, opH0, opE1, opF1, opH1, opT, opEReal,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsSl2Triple opE0 opF0 opH0
    refine ⟨fun v => funext fun k => Prod.ext ?_ ?_,
            fun v => funext fun k => Prod.ext ?_ ?_,
            fun v => funext fun k => Prod.ext ?_ ?_⟩
    · change -(0 : Rat) + -(0 : Rat) = 2 * 0; rw [Rat.neg_zero, Rat.zero_add, Rat.mul_zero]
    · change (v (k - 1)).1 + -(-(v (k - 1)).1) = 2 * (v (k - 1)).1
      rw [Rat.neg_neg, rat_add_self]
    · change -((v (k + 1)).2) + -(v (k + 1)).2 = (-2) * (v (k + 1)).2
      exact rat_neg_add_neg _
    · change (0 : Rat) + -(0 : Rat) = (-2) * 0; rw [Rat.neg_zero, Rat.zero_add, Rat.mul_zero]
    · change 0 + -(v (k + 1 - 1)).1 = -(v k).1
      have hk : k + 1 - 1 = k := by omega
      rw [hk, Rat.zero_add]
    · change (v (k - 1 + 1)).2 + -0 = (v k).2
      have hk : k - 1 + 1 = k := by omega
      rw [hk]; simp
  · -- IsSl2Triple opE1 opF1 opH1
    refine ⟨fun v => funext fun k => Prod.ext ?_ ?_,
            fun v => funext fun k => Prod.ext ?_ ?_,
            fun v => funext fun k => Prod.ext ?_ ?_⟩
    · change (v k).2 + -(-(v k).2) = 2 * (v k).2
      rw [Rat.neg_neg, rat_add_self]
    · change -(0 : Rat) + -(0 : Rat) = 2 * 0; rw [Rat.neg_zero, Rat.zero_add, Rat.mul_zero]
    · change (0 : Rat) + -(0 : Rat) = (-2) * 0; rw [Rat.neg_zero, Rat.zero_add, Rat.mul_zero]
    · change -(v k).1 + -(v k).1 = (-2) * (v k).1
      exact rat_neg_add_neg _
    · change (v k).1 + -0 = (v k).1; simp
    · change 0 + -(v k).2 = -(v k).2; rw [Rat.zero_add]
  · -- [h1, e0] = -2 e0
    intro v; funext k; apply Prod.ext
    · change (0 : Rat) + -(0 : Rat) = (-2) * 0; rw [Rat.neg_zero, Rat.zero_add, Rat.mul_zero]
    · change -(v (k - 1)).1 + -(v (k - 1)).1 = (-2) * (v (k - 1)).1
      exact rat_neg_add_neg _
  · -- [h0, e1] = -2 e1
    intro v; funext k; apply Prod.ext
    · change -(v k).2 + -(v k).2 = (-2) * (v k).2
      exact rat_neg_add_neg _
    · change (0 : Rat) + -(0 : Rat) = (-2) * 0; rw [Rat.neg_zero, Rat.zero_add, Rat.mul_zero]
  · -- [e1, f0] = 0
    intro v; funext k; apply Prod.ext <;> (change (0 : Rat) + -(0 : Rat) = 0; rw [Rat.neg_zero, Rat.zero_add])
  · -- [e0, f1] = 0
    intro v; funext k; apply Prod.ext <;> (change (0 : Rat) + -(0 : Rat) = 0; rw [Rat.neg_zero, Rat.zero_add])
  · -- e0 = T ∘ f1
    intro _; rfl
  · -- T ∘ f0 = e1
    intro v; funext k
    change ((v (k - 1 + 1)).2, 0) = ((v k).2, 0)
    have hk : k - 1 + 1 = k := by omega
    rw [hk]
  · -- [T, e1] = 0
    intro v; funext k; apply Prod.ext
    · change (v (k - 1)).2 + -(v (k - 1)).2 = 0; exact Rat.add_neg_cancel _
    · change (0 : Rat) + -(0 : Rat) = 0; rw [Rat.neg_zero, Rat.zero_add]
  · -- eReal 0 = e1
    intro v; funext k
    change ((v (k - 0)).2, 0) = ((v k).2, 0)
    have hk : k - 0 = k := by omega
    rw [hk]
  · -- eReal (n + 1) = T ∘ eReal n
    intro n v; funext k
    change ((v (k - (n + 1))).2, 0) = ((v (k - 1 - n)).2, 0)
    have hk : k - (n + 1) = k - 1 - n := by omega
    rw [hk]
  · -- IsLocNilp opE0
    intro v; exact ⟨2, rfl⟩
  · -- IsLocNilp opF0
    intro v; exact ⟨2, rfl⟩
  · -- IsLocNilp opE1
    intro v; exact ⟨2, rfl⟩
  · -- IsLocNilp opF1
    intro v; exact ⟨2, rfl⟩
  · -- ¬IsLocNilp opH0
    intro hnilp
    let v0 : loopVec.Carrier := fun k => if k = 0 then (0, 1) else (0, 0)
    obtain ⟨n, hn⟩ := hnilp v0
    have hfix : ∀ m, iterEnd opH0 m v0 0 = (0, 1) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        change (-(iterEnd opH0 m v0 0).1, (iterEnd opH0 m v0 0).2) = (0, 1)
        rw [ihm]; exact Prod.ext Rat.neg_zero rfl
    have h1 := hfix n
    rw [hn] at h1
    have h01 : (0 : Rat) = 1 := congrArg Prod.snd h1
    exact rat_one_ne_zero h01.symm
  · -- ¬IsLocNilp opH1
    intro hnilp
    let v0 : loopVec.Carrier := fun k => if k = 0 then (1, 0) else (0, 0)
    obtain ⟨n, hn⟩ := hnilp v0
    have hfix : ∀ m, iterEnd opH1 m v0 0 = (1, 0) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        change ((iterEnd opH1 m v0 0).1, -(iterEnd opH1 m v0 0).2) = (1, 0)
        rw [ihm]; exact Prod.ext rfl Rat.neg_zero
    have h1 := hfix n
    rw [hn] at h1
    have h01 : (0 : Rat) = 1 := congrArg Prod.fst h1
    exact rat_one_ne_zero h01.symm
  · -- ∀ n, IsLocNilp (opEReal n) ∧ ∃ v, (opEReal n).fn v ≠ 0
    intro n
    refine ⟨fun _ => ⟨2, rfl⟩, ?_⟩
    let v0 : loopVec.Carrier := fun k => if k = 0 then (0, 1) else (0, 0)
    refine ⟨v0, fun heq => ?_⟩
    have hval := congrFun heq n
    change ((v0 (n - n)).2, 0) = (0, 0) at hval
    have hnn : n - n = 0 := by omega
    rw [hnn] at hval
    have h10 : (1 : Rat) = 0 := congrArg Prod.fst hval
    exact rat_one_ne_zero h10
  · -- ∃ v ≠ 0, ∀ n, T^n v ≠ 0
    let v0 : loopVec.Carrier := fun k => if k = 0 then (1, 0) else (0, 0)
    refine ⟨v0, fun heq => ?_, fun n heq => ?_⟩
    · have h0 := congrFun heq 0
      have h10 : (1 : Rat) = 0 := congrArg Prod.fst h0
      exact rat_one_ne_zero h10
    · have hshift : ∀ m (k : Int), iterEnd opT m v0 k = v0 (k - (m : Int)) := by
        intro m
        induction m with
        | zero => intro k; simp [iterEnd]
        | succ m ihm =>
          intro k
          change iterEnd opT m v0 (k - 1) = v0 (k - ((m + 1 : Nat) : Int))
          rw [ihm (k - 1)]
          have hk : k - 1 - (m : Int) = k - ((m + 1 : Nat) : Int) := by omega
          rw [hk]
      have hval := congrFun heq (n : Int)
      rw [hshift n (n : Int)] at hval
      have hnn : (n : Int) - (n : Int) = 0 := by omega
      rw [hnn] at hval
      have h10 : (1 : Rat) = 0 := congrArg Prod.fst hval
      exact rat_one_ne_zero h10

end OMA.P_mo_333571

theorem OMA.solution : type_of% @OMA.S_mo_333571.main := by
  refine ⟨fun _ _ hx =>
      ⟨OMA.P_mo_333571.isExp_exists hx,
       fun _ _ _ _ h1 h2 => OMA.P_mo_333571.isExp_unique h1 h2,
       OMA.P_mo_333571.isExp_zero_time hx,
       fun _ _ _ _ _ h1 h2 => OMA.P_mo_333571.isExp_add_time h1 h2⟩,
    fun _ e f h hsl he hf => OMA.P_mo_333571.weyl_sl2_action e f h hsl he hf,
    OMA.P_mo_333571.kac_moody_def1_iff_def2,
    OMA.P_mo_333571.affine_sl2_loop_witness⟩
