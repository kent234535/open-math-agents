import OMAStatements.S_mo_449132

namespace OMA.P_mo_449132

open OMA.S_mo_449132

/-! ### Section 1: `Rat`, `ratZPow`, and `Cochar` Helpers -/

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_sub_eq_zero_iff (a b : Rat) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a - b + b = 0 + b := congrArg (· + b) h
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h1
    exact h1
  · intro h
    rw [h, Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (a⁻¹ * ·) h
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1
  exact hb h1

private theorem rat_inv_ne_zero {a : Rat} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have h1 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a ha
  rw [h, Rat.mul_zero] at h1
  exact absurd h1 (by decide)

private theorem rat_mul_inv_cancel_right (a : Rat) {b : Rat} (hb : b ≠ 0) :
    a * b * b⁻¹ = a := by
  rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]

private theorem rat_inv_mul_cancel_right (a : Rat) {b : Rat} (hb : b ≠ 0) :
    a * b⁻¹ * b = a := by
  rw [Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

private theorem rat_mul_right_cancel {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) :
    a = b := by
  have h1 : a * c * c⁻¹ = b * c * c⁻¹ := congrArg (· * c⁻¹) h
  rw [rat_mul_inv_cancel_right a hc, rat_mul_inv_cancel_right b hc] at h1
  exact h1

private theorem rat_inv_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := rat_mul_ne_zero ha hb
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    calc (a * b) * (a⁻¹ * b⁻¹)
        = (a * a⁻¹) * (b * b⁻¹) := by
          rw [Rat.mul_assoc, ← Rat.mul_assoc b a⁻¹, Rat.mul_comm b a⁻¹,
            Rat.mul_assoc a⁻¹ b, ← Rat.mul_assoc]
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel a ha, Rat.mul_inv_cancel b hb]
      _ = 1 := Rat.one_mul 1
  have h2 : (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹)) = (a * b)⁻¹ * 1 :=
    congrArg ((a * b)⁻¹ * ·) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (a * b) hab, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm

private theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) (by decide)
  rw [Rat.one_mul] at h
  exact h

private theorem ratNPow_ne_zero {a : Rat} (ha : a ≠ 0) : ∀ n : Nat, ratNPow a n ≠ 0
  | 0 => by show (1 : Rat) ≠ 0; decide
  | n + 1 => rat_mul_ne_zero ha (ratNPow_ne_zero ha n)

private theorem ratNPow_add (a : Rat) : ∀ m n : Nat,
    ratNPow a (m + n) = ratNPow a m * ratNPow a n
  | 0, n => by simp only [Nat.zero_add, ratNPow, Rat.one_mul]
  | m + 1, n => by rw [Nat.succ_add, ratNPow, ratNPow, ratNPow_add a m n, Rat.mul_assoc]

private theorem ratZPow_zero (a : Rat) : ratZPow a 0 = 1 := rfl

private theorem ratZPow_one (a : Rat) : ratZPow a 1 = a := by
  show ratNPow a 1 = a
  simp only [ratNPow, Rat.mul_one]

private theorem ratZPow_ofNat (a : Rat) (n : Nat) : ratZPow a (Int.ofNat n) = ratNPow a n := rfl

private theorem ratZPow_neg_ofNat (a : Rat) : ∀ n : Nat,
    ratZPow a (-(Int.ofNat n)) = (ratNPow a n)⁻¹
  | 0 => by
    change ratZPow a 0 = (1 : Rat)⁻¹
    rw [rat_inv_one]; rfl
  | n + 1 => by
    have hneg : -(Int.ofNat (n + 1)) = Int.negSucc n := rfl
    rw [hneg]; rfl

private theorem ratZPow_neg {a : Rat} (ha : a ≠ 0) : ∀ n : Int,
    ratZPow a (-n) = (ratZPow a n)⁻¹
  | Int.ofNat n => ratZPow_neg_ofNat a n
  | Int.negSucc n => by
    have hneg : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
    rw [hneg, ratZPow_ofNat]
    change ratNPow a (n + 1) = ((ratNPow a (n + 1))⁻¹)⁻¹
    have hne := ratNPow_ne_zero ha (n + 1)
    have h1 : (ratNPow a (n + 1))⁻¹ * ratNPow a (n + 1) = 1 := Rat.inv_mul_cancel _ hne
    have h2 : ((ratNPow a (n + 1))⁻¹)⁻¹ * ((ratNPow a (n + 1))⁻¹ * ratNPow a (n + 1)) =
        ((ratNPow a (n + 1))⁻¹)⁻¹ * 1 := congrArg (((ratNPow a (n + 1))⁻¹)⁻¹ * ·) h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_inv_ne_zero hne), Rat.one_mul, Rat.mul_one] at h2
    exact h2

private theorem ratZPow_neg_one {a : Rat} (ha : a ≠ 0) : ratZPow a (-1) = a⁻¹ := by
  rw [ratZPow_neg ha 1, ratZPow_one]

private theorem ratZPow_two (a : Rat) : ratZPow a 2 = a * a := by
  change a * (a * 1) = a * a
  rw [Rat.mul_one]

private theorem ratZPow_sub_nat {a : Rat} (ha : a ≠ 0) (m n : Nat) :
    ratZPow a (Int.ofNat m - Int.ofNat n) = ratNPow a m * (ratNPow a n)⁻¹ := by
  by_cases h : n ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : Int.ofNat (n + k) - Int.ofNat n = Int.ofNat k := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hsub, ratZPow_ofNat, ratNPow_add, Rat.mul_comm (ratNPow a n),
      rat_mul_inv_cancel_right (ratNPow a k) (ratNPow_ne_zero ha n)]
  · have hlt : m < n := Nat.lt_of_not_ge h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have hsub : Int.ofNat m - Int.ofNat n = Int.negSucc k := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
    rw [hsub]
    change (ratNPow a (k + 1))⁻¹ = ratNPow a m * (ratNPow a n)⁻¹
    have hne_n : ratNPow a n ≠ 0 := ratNPow_ne_zero ha n
    have hne_k : ratNPow a (k + 1) ≠ 0 := ratNPow_ne_zero ha (k + 1)
    apply rat_mul_right_cancel hne_n
    rw [rat_inv_mul_cancel_right _ hne_n]
    have hn : n = (k + 1) + m := by omega
    rw [hn, ratNPow_add a (k + 1) m, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hne_k, Rat.one_mul]

private theorem ratZPow_add {a : Rat} (ha : a ≠ 0) (m n : Int) :
    ratZPow a (m + n) = ratZPow a m * ratZPow a n := by
  cases m with
  | ofNat p =>
    cases n with
    | ofNat q =>
      have h : Int.ofNat p + Int.ofNat q = Int.ofNat (p + q) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h, ratZPow_ofNat, ratZPow_ofNat, ratZPow_ofNat, ratNPow_add]
    | negSucc q =>
      have h : Int.ofNat p + Int.negSucc q = Int.ofNat p - Int.ofNat (q + 1) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, ratZPow_sub_nat ha p (q + 1)]; rfl
  | negSucc p =>
    cases n with
    | ofNat q =>
      have h : Int.negSucc p + Int.ofNat q = Int.ofNat q - Int.ofNat (p + 1) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, ratZPow_sub_nat ha q (p + 1), Rat.mul_comm]; rfl
    | negSucc q =>
      have h : Int.negSucc p + Int.negSucc q = Int.negSucc (p + q + 1) := by
        simp only [Int.negSucc_eq]; omega
      rw [h]
      change (ratNPow a (p + q + 1 + 1))⁻¹ = (ratNPow a (p + 1))⁻¹ * (ratNPow a (q + 1))⁻¹
      have hlen : p + q + 1 + 1 = (p + 1) + (q + 1) := by omega
      rw [hlen, ratNPow_add, rat_inv_mul (ratNPow_ne_zero ha (p + 1)) (ratNPow_ne_zero ha (q + 1))]

private theorem cAdd_comm {r : Nat} (x y : Cochar r) : cAdd x y = cAdd y x := by
  funext i; simp only [cAdd]; omega

private theorem cAdd_neg_left {r : Nat} (x : Cochar r) : cAdd (cNeg x) x = cZero r := by
  funext i; simp only [cAdd, cNeg, cZero]; omega

private theorem cAdd_neg_right {r : Nat} (x : Cochar r) : cAdd x (cNeg x) = cZero r := by
  funext i; simp only [cAdd, cNeg, cZero]; omega

private theorem cPair_smul {r : Nat} (k : Int) (y x : Cochar r) :
    cPair (cSmul k y) x = k * cPair y x := by
  unfold cPair cSmul
  have hgen : ∀ (l : List (Fin r)) (acc : Int),
      l.foldl (fun a i => a + (k * y i) * x i) (k * acc) =
      k * l.foldl (fun a i => a + y i * x i) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons i is ih =>
      intro acc
      simp only [List.foldl_cons]
      have ha : k * acc + (k * y i) * x i = k * (acc + y i * x i) := by
        rw [Int.mul_assoc k (y i) (x i), ← Int.mul_add]
      rw [ha, ih]
  simpa only [Int.mul_zero] using hgen (List.finRange r) 0

/-! ### Section 2: General `ReductiveQGAlg` Algebra & Hopf Theorems (Parts 1 & 2) -/

private theorem qg_add_zero {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (x : A) : Q.add x Q.zero = x := by
  rw [Q.add_comm, Q.zero_add]

private theorem qg_mul_zero {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (x : A) : Q.mul x Q.zero = Q.zero := by
  have h1 : Q.add (Q.mul x Q.zero) (Q.mul x Q.zero) = Q.mul x Q.zero := by
    rw [← Q.left_distrib, Q.zero_add]
  calc Q.mul x Q.zero
      = Q.add (Q.mul x Q.zero) Q.zero := (qg_add_zero Q _).symm
    _ = Q.add (Q.mul x Q.zero) (Q.add (Q.mul x Q.zero) (Q.neg (Q.mul x Q.zero))) := by
        rw [Q.add_neg]
    _ = Q.add (Q.add (Q.mul x Q.zero) (Q.mul x Q.zero)) (Q.neg (Q.mul x Q.zero)) :=
        (Q.add_assoc _ _ _).symm
    _ = Q.add (Q.mul x Q.zero) (Q.neg (Q.mul x Q.zero)) := by rw [h1]
    _ = Q.zero := Q.add_neg _

private theorem qg_zero_mul {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (x : A) : Q.mul Q.zero x = Q.zero := by
  have h1 : Q.add (Q.mul Q.zero x) (Q.mul Q.zero x) = Q.mul Q.zero x := by
    rw [← Q.right_distrib, Q.zero_add]
  calc Q.mul Q.zero x
      = Q.add (Q.mul Q.zero x) Q.zero := (qg_add_zero Q _).symm
    _ = Q.add (Q.mul Q.zero x) (Q.add (Q.mul Q.zero x) (Q.neg (Q.mul Q.zero x))) := by
        rw [Q.add_neg]
    _ = Q.add (Q.add (Q.mul Q.zero x) (Q.mul Q.zero x)) (Q.neg (Q.mul Q.zero x)) :=
        (Q.add_assoc _ _ _).symm
    _ = Q.add (Q.mul Q.zero x) (Q.neg (Q.mul Q.zero x)) := by rw [h1]
    _ = Q.zero := Q.add_neg _

private theorem qg_mul_neg {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (x y : A) : Q.mul x (Q.neg y) = Q.neg (Q.mul x y) := by
  have h1 : Q.add (Q.mul x y) (Q.mul x (Q.neg y)) = Q.zero := by
    rw [← Q.left_distrib, Q.add_neg, qg_mul_zero]
  calc Q.mul x (Q.neg y)
      = Q.add Q.zero (Q.mul x (Q.neg y)) := (Q.zero_add _).symm
    _ = Q.add (Q.add (Q.neg (Q.mul x y)) (Q.mul x y)) (Q.mul x (Q.neg y)) := by
        rw [Q.add_comm (Q.neg (Q.mul x y)), Q.add_neg]
    _ = Q.add (Q.neg (Q.mul x y)) (Q.add (Q.mul x y) (Q.mul x (Q.neg y))) := Q.add_assoc _ _ _
    _ = Q.add (Q.neg (Q.mul x y)) Q.zero := by rw [h1]
    _ = Q.neg (Q.mul x y) := qg_add_zero Q _

private theorem qg_neg_mul {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (x y : A) : Q.mul (Q.neg x) y = Q.neg (Q.mul x y) := by
  have h1 : Q.add (Q.mul x y) (Q.mul (Q.neg x) y) = Q.zero := by
    rw [← Q.right_distrib, Q.add_neg, qg_zero_mul]
  calc Q.mul (Q.neg x) y
      = Q.add Q.zero (Q.mul (Q.neg x) y) := (Q.zero_add _).symm
    _ = Q.add (Q.add (Q.neg (Q.mul x y)) (Q.mul x y)) (Q.mul (Q.neg x) y) := by
        rw [Q.add_comm (Q.neg (Q.mul x y)), Q.add_neg]
    _ = Q.add (Q.neg (Q.mul x y)) (Q.add (Q.mul x y) (Q.mul (Q.neg x) y)) := Q.add_assoc _ _ _
    _ = Q.add (Q.neg (Q.mul x y)) Q.zero := by rw [h1]
    _ = Q.neg (Q.mul x y) := qg_add_zero Q _

private theorem qg_smul_zero_scalar {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (x : A) : Q.smul 0 x = Q.zero := by
  have h2 : Q.add (Q.smul 0 x) (Q.smul 0 x) = Q.smul 0 x := by
    rw [← Q.add_smul, Rat.add_zero]
  calc Q.smul 0 x
      = Q.add (Q.smul 0 x) Q.zero := (qg_add_zero Q _).symm
    _ = Q.add (Q.smul 0 x) (Q.add (Q.smul 0 x) (Q.neg (Q.smul 0 x))) := by rw [Q.add_neg]
    _ = Q.add (Q.add (Q.smul 0 x) (Q.smul 0 x)) (Q.neg (Q.smul 0 x)) := (Q.add_assoc _ _ _).symm
    _ = Q.add (Q.smul 0 x) (Q.neg (Q.smul 0 x)) := by rw [h2]
    _ = Q.zero := Q.add_neg _

private theorem qg_neg_smul {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (c : Rat) (x : A) :
    Q.smul (-c) x = Q.neg (Q.smul c x) := by
  have h1 : Q.add (Q.smul c x) (Q.smul (-c) x) = Q.zero := by
    rw [← Q.add_smul, Rat.add_neg_cancel, qg_smul_zero_scalar]
  calc Q.smul (-c) x
      = Q.add Q.zero (Q.smul (-c) x) := (Q.zero_add _).symm
    _ = Q.add (Q.add (Q.neg (Q.smul c x)) (Q.smul c x)) (Q.smul (-c) x) := by
        rw [Q.add_comm (Q.neg (Q.smul c x)), Q.add_neg]
    _ = Q.add (Q.neg (Q.smul c x)) (Q.add (Q.smul c x) (Q.smul (-c) x)) := Q.add_assoc _ _ _
    _ = Q.add (Q.neg (Q.smul c x)) Q.zero := by rw [h1]
    _ = Q.neg (Q.smul c x) := qg_add_zero Q _

private theorem qg_smul_neg {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (c : Rat) (x : A) :
    Q.smul c (Q.neg x) = Q.neg (Q.smul c x) := by
  have h1 : Q.add (Q.smul c x) (Q.smul c (Q.neg x)) = Q.zero := by
    rw [← Q.smul_add, Q.add_neg, Q.smul_zero]
  calc Q.smul c (Q.neg x)
      = Q.add Q.zero (Q.smul c (Q.neg x)) := (Q.zero_add _).symm
    _ = Q.add (Q.add (Q.neg (Q.smul c x)) (Q.smul c x)) (Q.smul c (Q.neg x)) := by
        rw [Q.add_comm (Q.neg (Q.smul c x)), Q.add_neg]
    _ = Q.add (Q.neg (Q.smul c x)) (Q.add (Q.smul c x) (Q.smul c (Q.neg x))) := Q.add_assoc _ _ _
    _ = Q.add (Q.neg (Q.smul c x)) Q.zero := by rw [h1]
    _ = Q.neg (Q.smul c x) := qg_add_zero Q _

private theorem qg_K_neg_mul {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (mu : Cochar r) :
    Q.mul (Q.K (cNeg mu)) (Q.K mu) = Q.one := by
  rw [Q.K_add, cAdd_neg_left, Q.K_zero]

private theorem qg_K_mul_neg {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (mu : Cochar r) :
    Q.mul (Q.K mu) (Q.K (cNeg mu)) = Q.one := by
  rw [Q.K_add, cAdd_neg_right, Q.K_zero]

private theorem qg_K_mul_E {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (mu : Cochar r) (j : Fin n) :
    Q.mul (Q.K mu) (Q.E j) =
      Q.smul (ratZPow v (cPair mu (D.simpleRoot j))) (Q.mul (Q.E j) (Q.K mu)) := by
  have h := congrArg (fun z => Q.mul z (Q.K mu)) (Q.K_E_conj mu j)
  rw [Q.mul_assoc (Q.mul (Q.K mu) (Q.E j)), qg_K_neg_mul, Q.mul_one, Q.smul_mul_left] at h
  exact h

private theorem qg_K_mul_F {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (mu : Cochar r) (j : Fin n) :
    Q.mul (Q.K mu) (Q.F j) =
      Q.smul (ratZPow v (-(cPair mu (D.simpleRoot j)))) (Q.mul (Q.F j) (Q.K mu)) := by
  have h := congrArg (fun z => Q.mul z (Q.K mu)) (Q.K_F_conj mu j)
  rw [Q.mul_assoc (Q.mul (Q.K mu) (Q.F j)), qg_K_neg_mul, Q.mul_one, Q.smul_mul_left] at h
  exact h

private theorem qg_E_mul_K {r n : Nat} {D : RootDatum r n} {v : Rat} {A : Type}
    (Q : ReductiveQGAlg D v A) (mu : Cochar r) (j : Fin n) :
    Q.mul (Q.E j) (Q.K (cNeg mu)) =
      Q.smul (ratZPow v (cPair mu (D.simpleRoot j))) (Q.mul (Q.K (cNeg mu)) (Q.E j)) := by
  have h := congrArg (fun z => Q.mul (Q.K (cNeg mu)) z) (Q.K_E_conj mu j)
  rw [← Q.mul_assoc (Q.K (cNeg mu)) (Q.mul (Q.K mu) (Q.E j)),
    ← Q.mul_assoc (Q.K (cNeg mu)) (Q.K mu) (Q.E j),
    qg_K_neg_mul, Q.one_mul, Q.smul_mul_right] at h
  exact h

theorem part1_main (r n : Nat) (D : RootDatum r n) (v : Rat) (A : Type)
    (Q : ReductiveQGAlg D v A) (_ : v ≠ 0) :
    (∀ mu, IsCentralCochar D mu → CommutesWithAllGens Q (Q.K mu)) ∧
    (∀ i j,
      Q.mul (Q.mul (Q.K (ssCoroot D i)) (Q.E j)) (Q.K (cNeg (ssCoroot D i))) =
        Q.smul (ratZPow v (D.d i * cartanEntry D i j)) (Q.E j) ∧
      Q.mul (Q.mul (Q.K (ssCoroot D i)) (Q.F j)) (Q.K (cNeg (ssCoroot D i))) =
        Q.smul (ratZPow v (-(D.d i * cartanEntry D i j))) (Q.F j)) := by
  constructor
  · intro mu hmu
    refine ⟨?_, ?_, ?_⟩
    · intro nu
      rw [Q.K_add, Q.K_add, cAdd_comm]
    · intro j
      rw [qg_K_mul_E, hmu j, ratZPow_zero, Q.one_smul]
    · intro j
      rw [qg_K_mul_F, hmu j, Int.neg_zero, ratZPow_zero, Q.one_smul]
  · intro i j
    have hp : cPair (ssCoroot D i) (D.simpleRoot j) = D.d i * cartanEntry D i j :=
      cPair_smul (D.d i) (D.simpleCoroot i) (D.simpleRoot j)
    constructor
    · rw [Q.K_E_conj, hp]
    · rw [Q.K_F_conj, hp]

theorem part2_main (r n : Nat) (D : RootDatum r n) (v : Rat) (A : Type)
    (Q : ReductiveQGAlg D v A) (hv : v ≠ 0) :
    (∀ mu,
      Q.mul (Q.K (cNeg mu)) (Q.K mu) = Q.one ∧
      Q.mul (Q.K mu) (Q.K (cNeg mu)) = Q.one) ∧
    (∀ i,
      Q.add (Q.mul (Q.neg (Q.mul (Q.K (cNeg (ssCoroot D i))) (Q.E i))) Q.one)
        (Q.mul (Q.K (cNeg (ssCoroot D i))) (Q.E i)) = Q.zero ∧
      Q.add (Q.mul (Q.F i) (Q.K (ssCoroot D i)))
        (Q.mul Q.one (Q.neg (Q.mul (Q.F i) (Q.K (ssCoroot D i))))) = Q.zero) ∧
    (∀ i j,
      Q.mul (Q.K (ssCoroot D i)) (Q.F j) =
        Q.smul (ratZPow v (-(D.d i * cartanEntry D i j)))
          (Q.mul (Q.F j) (Q.K (ssCoroot D i))) ∧
      Q.mul (Q.E i) (Q.K (cNeg (ssCoroot D j))) =
        Q.smul (ratZPow v (D.d j * cartanEntry D j i))
          (Q.mul (Q.K (cNeg (ssCoroot D j))) (Q.E i)) ∧
      ratZPow v (-(D.d i * cartanEntry D i j)) *
        ratZPow v (D.d j * cartanEntry D j i) = 1) := by
  refine ⟨fun mu => ⟨qg_K_neg_mul Q mu, qg_K_mul_neg Q mu⟩, ?_, ?_⟩
  · intro i
    constructor
    · rw [Q.mul_one, Q.add_comm, Q.add_neg]
    · rw [Q.one_mul, Q.add_neg]
  · intro i j
    have hpi : cPair (ssCoroot D i) (D.simpleRoot j) = D.d i * cartanEntry D i j :=
      cPair_smul (D.d i) (D.simpleCoroot i) (D.simpleRoot j)
    have hpj : cPair (ssCoroot D j) (D.simpleRoot i) = D.d j * cartanEntry D j i :=
      cPair_smul (D.d j) (D.simpleCoroot j) (D.simpleRoot i)
    refine ⟨?_, ?_, ?_⟩
    · rw [qg_K_mul_F, hpi]
    · rw [qg_E_mul_K, hpj]
    · unfold cartanEntry
      rw [← ratZPow_add hv, D.symm i j, Int.add_left_neg, ratZPow_zero]

/-! ### Section 3: Concrete `U_v(GL_2)` Root Datum, Casimir Centrality, and `Mat 2` Model (Part 3) -/

private theorem cPair_vec2 (y0 y1 x0 x1 : Int) :
    cPair (vec2 y0 y1) (vec2 x0 x1) = y0 * x0 + y1 * x1 := by
  unfold cPair
  change 0 + y0 * x0 + y1 * x1 = y0 * x0 + y1 * x1
  omega

private def gl2Datum : RootDatum 2 1 where
  simpleCoroot := fun _ => vec2 1 (-1)
  simpleRoot := fun _ => vec2 1 (-1)
  d := fun _ => 1
  d_pos := fun _ => by omega
  cartan_diag := fun _ => by rw [cPair_vec2]; omega
  cartan_off_nonpos := fun i j hij => by
    exfalso; apply hij; ext; omega
  symm := fun i j => by
    have hi : i = ⟨0, by omega⟩ := by ext; omega
    have hj : j = ⟨0, by omega⟩ := by ext; omega
    subst hi hj; rfl

private theorem gl2_central_det : IsCentralCochar gl2Datum (vec2 1 1) := by
  intro i
  change cPair (vec2 1 1) (vec2 1 (-1)) = 0
  rw [cPair_vec2]; omega

private theorem gl2_casimir_central {v : Rat} {A : Type} (Q : ReductiveQGAlg gl2Datum v A)
    (hv : v ≠ 0) (hv2 : v * v ≠ 1) :
    CommutesWithAllGens Q (gl2Casimir Q) := by
  have hdv : v - v⁻¹ ≠ 0 := by
    intro h
    have h1 : (v - v⁻¹) * v = 0 * v := congrArg (· * v) h
    rw [rat_sub_mul, Rat.zero_mul, Rat.inv_mul_cancel v hv, rat_sub_eq_zero_iff] at h1
    exact hv2 h1
  let d2 : Rat := (v - v⁻¹) * (v - v⁻¹)
  let i0 : Fin 1 := ⟨0, by omega⟩
  let a0 : Cochar 2 := ssCoroot gl2Datum i0
  have ha0_pair : cPair a0 (gl2Datum.simpleRoot i0) = 2 := by
    change cPair (cSmul 1 (vec2 1 (-1))) (vec2 1 (-1)) = 2
    rw [cPair_smul, cPair_vec2]; omega
  have hKE : Q.mul (Q.K a0) (Q.E i0) = Q.smul (v * v) (Q.mul (Q.E i0) (Q.K a0)) := by
    rw [qg_K_mul_E, ha0_pair, ratZPow_two]
  have hKF : Q.mul (Q.K a0) (Q.F i0) = Q.smul (v⁻¹ * v⁻¹) (Q.mul (Q.F i0) (Q.K a0)) := by
    rw [qg_K_mul_F, ha0_pair, show (-2 : Int) = (-1) + (-1) by omega,
      ratZPow_add hv, ratZPow_neg_one hv]
  have hKinE : Q.mul (Q.K (cNeg a0)) (Q.E i0) =
      Q.smul (v⁻¹ * v⁻¹) (Q.mul (Q.E i0) (Q.K (cNeg a0))) := by
    have h1 := congrArg (fun z => Q.mul (Q.K (cNeg a0)) (Q.mul z (Q.K (cNeg a0)))) hKE
    rw [← Q.mul_assoc (Q.K (cNeg a0)) (Q.mul (Q.K a0) (Q.E i0)),
      ← Q.mul_assoc (Q.K (cNeg a0)) (Q.K a0) (Q.E i0), qg_K_neg_mul, Q.one_mul,
      Q.smul_mul_left, Q.smul_mul_right, Q.mul_assoc (Q.E i0) (Q.K a0),
      qg_K_mul_neg, Q.mul_one] at h1
    have h2 := congrArg (Q.smul (v⁻¹ * v⁻¹)) h1
    rw [Q.smul_smul,
      show (v⁻¹ * v⁻¹) * (v * v) = 1 by
        rw [Rat.mul_assoc v⁻¹ v⁻¹, ← Rat.mul_assoc v⁻¹ v v, Rat.inv_mul_cancel v hv,
          Rat.one_mul, Rat.inv_mul_cancel v hv],
      Q.one_smul] at h2
    exact h2.symm
  have hKinF : Q.mul (Q.K (cNeg a0)) (Q.F i0) =
      Q.smul (v * v) (Q.mul (Q.F i0) (Q.K (cNeg a0))) := by
    have h1 := congrArg (fun z => Q.mul (Q.K (cNeg a0)) (Q.mul z (Q.K (cNeg a0)))) hKF
    rw [← Q.mul_assoc (Q.K (cNeg a0)) (Q.mul (Q.K a0) (Q.F i0)),
      ← Q.mul_assoc (Q.K (cNeg a0)) (Q.K a0) (Q.F i0), qg_K_neg_mul, Q.one_mul,
      Q.smul_mul_left, Q.smul_mul_right, Q.mul_assoc (Q.F i0) (Q.K a0),
      qg_K_mul_neg, Q.mul_one] at h1
    have h2 := congrArg (Q.smul (v * v)) h1
    rw [Q.smul_smul,
      show (v * v) * (v⁻¹ * v⁻¹) = 1 by
        rw [Rat.mul_assoc v v, ← Rat.mul_assoc v v⁻¹ v⁻¹, Rat.mul_inv_cancel v hv,
          Rat.one_mul, Rat.mul_inv_cancel v hv],
      Q.one_smul] at h2
    exact h2.symm
  have hEF : Q.add (Q.mul (Q.E i0) (Q.F i0)) (Q.neg (Q.mul (Q.F i0) (Q.E i0))) =
      Q.smul ((v - v⁻¹)⁻¹) (Q.add (Q.K a0) (Q.neg (Q.K (cNeg a0)))) := by
    have h := Q.E_F_comm i0 i0
    simp only [↓reduceIte] at h
    change Q.add (Q.mul (Q.E i0) (Q.F i0)) (Q.neg (Q.mul (Q.F i0) (Q.E i0))) =
      Q.smul ((ratZPow v 1 - ratZPow v (-1))⁻¹) (Q.add (Q.K a0) (Q.neg (Q.K (cNeg a0)))) at h
    rw [ratZPow_one, ratZPow_neg_one hv] at h
    exact h
  have hFE_eq : Q.mul (Q.E i0) (Q.F i0) =
      Q.add (Q.mul (Q.F i0) (Q.E i0))
        (Q.smul ((v - v⁻¹)⁻¹) (Q.add (Q.K a0) (Q.neg (Q.K (cNeg a0))))) := by
    have h1 := congrArg (fun z => Q.add z (Q.mul (Q.F i0) (Q.E i0))) hEF
    rw [Q.add_assoc, Q.add_comm (Q.neg _), Q.add_neg, qg_add_zero, Q.add_comm] at h1
    exact h1
  have hd_eq : (v - v⁻¹)⁻¹ = d2⁻¹ * (v - v⁻¹) := by
    show (v - v⁻¹)⁻¹ = ((v - v⁻¹) * (v - v⁻¹))⁻¹ * (v - v⁻¹)
    rw [rat_inv_mul hdv hdv, Rat.mul_assoc, Rat.inv_mul_cancel _ hdv, Rat.mul_one]
  -- Commutator with `K mu`:
  have hCommK : ∀ mu : Cochar 2,
      Q.mul (gl2Casimir Q) (Q.K mu) = Q.mul (Q.K mu) (gl2Casimir Q) := by
    intro mu
    have hmuK_a0 : Q.mul (Q.K mu) (Q.K a0) = Q.mul (Q.K a0) (Q.K mu) := by
      rw [Q.K_add, Q.K_add, cAdd_comm]
    have hmuK_na0 : Q.mul (Q.K mu) (Q.K (cNeg a0)) = Q.mul (Q.K (cNeg a0)) (Q.K mu) := by
      rw [Q.K_add, Q.K_add, cAdd_comm]
    have hmu_FE : Q.mul (Q.K mu) (Q.mul (Q.F i0) (Q.E i0)) =
        Q.mul (Q.mul (Q.F i0) (Q.E i0)) (Q.K mu) := by
      let p := cPair mu (gl2Datum.simpleRoot i0)
      calc Q.mul (Q.K mu) (Q.mul (Q.F i0) (Q.E i0))
          = Q.mul (Q.mul (Q.K mu) (Q.F i0)) (Q.E i0) := (Q.mul_assoc _ _ _).symm
        _ = Q.mul (Q.smul (ratZPow v (-p)) (Q.mul (Q.F i0) (Q.K mu))) (Q.E i0) := by
            rw [qg_K_mul_F]
        _ = Q.smul (ratZPow v (-p)) (Q.mul (Q.F i0) (Q.mul (Q.K mu) (Q.E i0))) := by
            rw [Q.smul_mul_left, Q.mul_assoc]
        _ = Q.smul (ratZPow v (-p))
              (Q.mul (Q.F i0) (Q.smul (ratZPow v p) (Q.mul (Q.E i0) (Q.K mu)))) := by
            rw [qg_K_mul_E]
        _ = Q.smul (ratZPow v (-p) * ratZPow v p) (Q.mul (Q.mul (Q.F i0) (Q.E i0)) (Q.K mu)) := by
            rw [Q.smul_mul_right, Q.smul_smul, Q.mul_assoc]
        _ = Q.mul (Q.mul (Q.F i0) (Q.E i0)) (Q.K mu) := by
            rw [← ratZPow_add hv, Int.add_left_neg, ratZPow_zero, Q.one_smul]
    unfold gl2Casimir
    change Q.mul (Q.add (Q.mul (Q.F i0) (Q.E i0))
        (Q.smul d2⁻¹ (Q.add (Q.smul v (Q.K a0)) (Q.smul v⁻¹ (Q.K (cNeg a0)))))) (Q.K mu) =
      Q.mul (Q.K mu) (Q.add (Q.mul (Q.F i0) (Q.E i0))
        (Q.smul d2⁻¹ (Q.add (Q.smul v (Q.K a0)) (Q.smul v⁻¹ (Q.K (cNeg a0))))))
    rw [Q.right_distrib, Q.left_distrib, ← hmu_FE]
    congr 1
    rw [Q.smul_mul_left, Q.smul_mul_right, Q.right_distrib, Q.left_distrib,
      Q.smul_mul_left, Q.smul_mul_left, Q.smul_mul_right, Q.smul_mul_right,
      hmuK_a0, hmuK_na0]
  -- Commutator with `E_0`:
  have hCommE : Q.mul (gl2Casimir Q) (Q.E i0) = Q.mul (Q.E i0) (gl2Casimir Q) := by
    unfold gl2Casimir
    change Q.mul (Q.add (Q.mul (Q.F i0) (Q.E i0))
        (Q.smul d2⁻¹ (Q.add (Q.smul v (Q.K a0)) (Q.smul v⁻¹ (Q.K (cNeg a0)))))) (Q.E i0) =
      Q.mul (Q.E i0) (Q.add (Q.mul (Q.F i0) (Q.E i0))
        (Q.smul d2⁻¹ (Q.add (Q.smul v (Q.K a0)) (Q.smul v⁻¹ (Q.K (cNeg a0))))))
    rw [Q.right_distrib, Q.left_distrib, Q.mul_assoc (Q.F i0) (Q.E i0) (Q.E i0),
      ← Q.mul_assoc (Q.E i0) (Q.F i0) (Q.E i0), hFE_eq, Q.right_distrib,
      Q.mul_assoc (Q.F i0) (Q.E i0) (Q.E i0), Q.add_assoc]
    congr 1
    -- LHS: d2⁻¹ • (v•K + v⁻¹•K⁻¹) * E
    -- RHS: ((v - v⁻¹)⁻¹ • (K - K⁻¹)) * E + E * (d2⁻¹ • (v•K + v⁻¹•K⁻¹))
    rw [Q.smul_mul_left, Q.right_distrib, Q.smul_mul_left, Q.smul_mul_left,
      hKE, hKinE, Q.smul_smul, Q.smul_smul]
    rw [Q.smul_mul_left, Q.right_distrib, qg_neg_mul, hKE, hKinE]
    rw [Q.smul_mul_right, Q.left_distrib, Q.smul_mul_right, Q.smul_mul_right]
    rw [hd_eq, ← Q.smul_smul d2⁻¹ (v - v⁻¹), Q.smul_add (v - v⁻¹),
      qg_smul_neg, Q.smul_smul, Q.smul_smul, ← Q.smul_add d2⁻¹]
    congr 1
    let EK := Q.mul (Q.E i0) (Q.K a0)
    let EKi := Q.mul (Q.E i0) (Q.K (cNeg a0))
    have hc1 : (v - v⁻¹) * (v * v) + v = v * (v * v) := by
      rw [rat_sub_mul, ← Rat.mul_assoc v⁻¹ v v, Rat.inv_mul_cancel v hv, Rat.one_mul,
        Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    have hc2 : -((v - v⁻¹) * (v⁻¹ * v⁻¹)) + v⁻¹ = v⁻¹ * (v⁻¹ * v⁻¹) := by
      rw [rat_sub_mul, ← Rat.mul_assoc v v⁻¹ v⁻¹, Rat.mul_inv_cancel v hv, Rat.one_mul,
        Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        Rat.add_assoc (-v⁻¹) (v⁻¹ * (v⁻¹ * v⁻¹)) v⁻¹,
        Rat.add_comm (v⁻¹ * (v⁻¹ * v⁻¹)) v⁻¹, ← Rat.add_assoc (-v⁻¹) v⁻¹ _,
        Rat.neg_add_cancel, Rat.zero_add]
    calc Q.add (Q.smul (v * (v * v)) EK) (Q.smul (v⁻¹ * (v⁻¹ * v⁻¹)) EKi)
        = Q.add (Q.smul ((v - v⁻¹) * (v * v) + v) EK)
            (Q.smul (-((v - v⁻¹) * (v⁻¹ * v⁻¹)) + v⁻¹) EKi) := by rw [hc1, hc2]
      _ = Q.add (Q.add (Q.smul ((v - v⁻¹) * (v * v)) EK) (Q.smul v EK))
            (Q.add (Q.smul (-((v - v⁻¹) * (v⁻¹ * v⁻¹))) EKi) (Q.smul v⁻¹ EKi)) := by
          rw [Q.add_smul, Q.add_smul]
      _ = Q.add (Q.add (Q.smul ((v - v⁻¹) * (v * v)) EK)
              (Q.neg (Q.smul ((v - v⁻¹) * (v⁻¹ * v⁻¹)) EKi)))
            (Q.add (Q.smul v EK) (Q.smul v⁻¹ EKi)) := by
          rw [qg_neg_smul,
            Q.add_assoc (Q.smul ((v - v⁻¹) * (v * v)) EK) (Q.smul v EK),
            ← Q.add_assoc (Q.smul v EK) (Q.neg _),
            Q.add_comm (Q.smul v EK) (Q.neg _),
            Q.add_assoc (Q.neg _) (Q.smul v EK),
            ← Q.add_assoc (Q.smul ((v - v⁻¹) * (v * v)) EK)]
  -- Commutator with `F_0`:
  have hCommF : Q.mul (gl2Casimir Q) (Q.F i0) = Q.mul (Q.F i0) (gl2Casimir Q) := by
    unfold gl2Casimir
    change Q.mul (Q.add (Q.mul (Q.F i0) (Q.E i0))
        (Q.smul d2⁻¹ (Q.add (Q.smul v (Q.K a0)) (Q.smul v⁻¹ (Q.K (cNeg a0)))))) (Q.F i0) =
      Q.mul (Q.F i0) (Q.add (Q.mul (Q.F i0) (Q.E i0))
        (Q.smul d2⁻¹ (Q.add (Q.smul v (Q.K a0)) (Q.smul v⁻¹ (Q.K (cNeg a0))))))
    rw [Q.right_distrib, Q.left_distrib, Q.mul_assoc (Q.F i0) (Q.E i0) (Q.F i0), hFE_eq,
      Q.left_distrib, ← Q.mul_assoc (Q.F i0) (Q.F i0) (Q.E i0), Q.add_assoc]
    congr 1
    rw [Q.smul_mul_right, Q.left_distrib, qg_mul_neg]
    rw [Q.smul_mul_left, Q.right_distrib, Q.smul_mul_left, Q.smul_mul_left,
      hKF, hKinF, Q.smul_smul, Q.smul_smul]
    rw [Q.smul_mul_right d2⁻¹ (Q.F i0), Q.left_distrib, Q.smul_mul_right, Q.smul_mul_right]
    rw [hd_eq, ← Q.smul_smul d2⁻¹ (v - v⁻¹), Q.smul_add (v - v⁻¹), qg_smul_neg,
      ← Q.smul_add d2⁻¹]
    congr 1
    let FK := Q.mul (Q.F i0) (Q.K a0)
    let FKi := Q.mul (Q.F i0) (Q.K (cNeg a0))
    have hc1 : (v - v⁻¹) + v * (v⁻¹ * v⁻¹) = v := by
      rw [← Rat.mul_assoc v v⁻¹ v⁻¹, Rat.mul_inv_cancel v hv, Rat.one_mul,
        Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    have hc2 : -(v - v⁻¹) + v⁻¹ * (v * v) = v⁻¹ := by
      rw [← Rat.mul_assoc v⁻¹ v v, Rat.inv_mul_cancel v hv, Rat.one_mul,
        Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        Rat.add_assoc (-v) v⁻¹ v, Rat.add_comm v⁻¹ v, ← Rat.add_assoc (-v) v v⁻¹,
        Rat.neg_add_cancel, Rat.zero_add]
    calc Q.add (Q.add (Q.smul (v - v⁻¹) FK) (Q.neg (Q.smul (v - v⁻¹) FKi)))
            (Q.add (Q.smul (v * (v⁻¹ * v⁻¹)) FK) (Q.smul (v⁻¹ * (v * v)) FKi))
        = Q.add (Q.add (Q.smul (v - v⁻¹) FK) (Q.smul (v * (v⁻¹ * v⁻¹)) FK))
            (Q.add (Q.smul (-(v - v⁻¹)) FKi) (Q.smul (v⁻¹ * (v * v)) FKi)) := by
          rw [← qg_neg_smul,
            Q.add_assoc (Q.smul (v - v⁻¹) FK) (Q.smul (-(v - v⁻¹)) FKi),
            ← Q.add_assoc (Q.smul (-(v - v⁻¹)) FKi) (Q.smul (v * (v⁻¹ * v⁻¹)) FK),
            Q.add_comm (Q.smul (-(v - v⁻¹)) FKi) (Q.smul (v * (v⁻¹ * v⁻¹)) FK),
            Q.add_assoc (Q.smul (v * (v⁻¹ * v⁻¹)) FK) (Q.smul (-(v - v⁻¹)) FKi),
            ← Q.add_assoc (Q.smul (v - v⁻¹) FK)]
      _ = Q.add (Q.smul ((v - v⁻¹) + v * (v⁻¹ * v⁻¹)) FK)
            (Q.smul (-(v - v⁻¹) + v⁻¹ * (v * v)) FKi) := by
          rw [← Q.add_smul, ← Q.add_smul]
      _ = Q.add (Q.smul v FK) (Q.smul v⁻¹ FKi) := by rw [hc1, hc2]
  exact ⟨hCommK, fun i => by
    have hi : i = i0 := by ext; omega
    rw [hi]; exact hCommE,
    fun i => by
    have hi : i = i0 := by ext; omega
    rw [hi]; exact hCommF⟩

/-! ### Section 4: Matrix Algebra `Mat m` and Concrete `U_v(GL_2)` & `U_v(GL_3)` Models (Parts 3 & 4) -/

private def matZero (m : Nat) : Mat m := fun _ _ => 0

private def matOne (m : Nat) : Mat m := fun i j => if i = j then 1 else 0

private def matAdd {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j + B i j

private def matNeg {m : Nat} (A : Mat m) : Mat m := fun i j => -(A i j)

private def matSmul {m : Nat} (c : Rat) (A : Mat m) : Mat m := fun i j => c * A i j

private theorem matMul2_eq (A B : Mat 2) (i j : Fin 2) :
    matMul A B i j = A i ⟨0, by omega⟩ * B ⟨0, by omega⟩ j + A i ⟨1, by omega⟩ * B ⟨1, by omega⟩ j := by
  unfold matMul
  change 0 + A i ⟨0, by omega⟩ * B ⟨0, by omega⟩ j + A i ⟨1, by omega⟩ * B ⟨1, by omega⟩ j = _
  rw [Rat.zero_add]

private theorem matMul3_eq (A B : Mat 3) (i j : Fin 3) :
    matMul A B i j =
      A i ⟨0, by omega⟩ * B ⟨0, by omega⟩ j +
      A i ⟨1, by omega⟩ * B ⟨1, by omega⟩ j +
      A i ⟨2, by omega⟩ * B ⟨2, by omega⟩ j := by
  unfold matMul
  change 0 + A i ⟨0, by omega⟩ * B ⟨0, by omega⟩ j +
      A i ⟨1, by omega⟩ * B ⟨1, by omega⟩ j +
      A i ⟨2, by omega⟩ * B ⟨2, by omega⟩ j = _
  rw [Rat.zero_add]

private theorem rat_add4_interleave (a b c d : Rat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc a b (c + d), ← Rat.add_assoc b c d, Rat.add_comm b c,
    Rat.add_assoc c b d, ← Rat.add_assoc a c (b + d)]

private theorem mat2_assoc (A B C : Mat 2) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul2_eq, Rat.add_mul, Rat.mul_add, Rat.mul_assoc]
  exact rat_add4_interleave _ _ _ _

private theorem mat2_one_mul (A : Mat 2) : matMul (matOne 2) A = A := by
  funext i j
  rcases i with ⟨idx, hidx⟩
  match idx, hidx with
  | 0, _ =>
    rw [matMul2_eq]
    have h0 : matOne 2 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := rfl
    have h1 : matOne 2 ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := rfl
    rw [h0, h1, Rat.one_mul, Rat.zero_mul, Rat.add_zero]
  | 1, _ =>
    rw [matMul2_eq]
    have h0 : matOne 2 ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := rfl
    have h1 : matOne 2 ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := rfl
    rw [h0, h1, Rat.zero_mul, Rat.one_mul, Rat.zero_add]

private theorem mat2_mul_one (A : Mat 2) : matMul A (matOne 2) = A := by
  funext i j
  rcases j with ⟨idx, hidx⟩
  match idx, hidx with
  | 0, _ =>
    rw [matMul2_eq]
    have h0 : matOne 2 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := rfl
    have h1 : matOne 2 ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := rfl
    rw [h0, h1, Rat.mul_one, Rat.mul_zero, Rat.add_zero]
  | 1, _ =>
    rw [matMul2_eq]
    have h0 : matOne 2 ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := rfl
    have h1 : matOne 2 ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := rfl
    rw [h0, h1, Rat.mul_zero, Rat.mul_one, Rat.zero_add]

private theorem mat2_left_distrib (A B C : Mat 2) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul2_eq, matAdd, Rat.mul_add]
  exact rat_add4_interleave _ _ _ _

private theorem mat2_right_distrib (A B C : Mat 2) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul2_eq, matAdd, Rat.add_mul]
  exact rat_add4_interleave _ _ _ _

private def mat2Diag (d0 d1 : Rat) : Mat 2 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => d0
  | 1, 1 => d1
  | _, _ => 0

private def mat2E : Mat 2 := fun i j =>
  match i.1, j.1 with
  | 0, 1 => 1
  | _, _ => 0

private def mat2F : Mat 2 := fun i j =>
  match i.1, j.1 with
  | 1, 0 => 1
  | _, _ => 0

private def gl2MatModel (v : Rat) (hv : v ≠ 0) (hv2 : v * v ≠ 1) :
    ReductiveQGAlg gl2Datum v (Mat 2) where
  zero := matZero 2
  one := matOne 2
  add := matAdd
  neg := matNeg
  mul := matMul
  smul := matSmul
  add_assoc := fun x y z => by funext i j; simp only [matAdd, Rat.add_assoc]
  add_comm := fun x y => by funext i j; simp only [matAdd, Rat.add_comm]
  zero_add := fun x => by funext i j; simp only [matAdd, matZero, Rat.zero_add]
  add_neg := fun x => by funext i j; simp only [matAdd, matNeg, matZero, Rat.add_neg_cancel]
  mul_assoc := mat2_assoc
  one_mul := mat2_one_mul
  mul_one := mat2_mul_one
  left_distrib := mat2_left_distrib
  right_distrib := mat2_right_distrib
  smul_zero := fun c => by funext i j; simp only [matSmul, matZero, Rat.mul_zero]
  smul_add := fun c x y => by funext i j; simp only [matSmul, matAdd, Rat.mul_add]
  smul_mul_left := fun c x y => by
    funext i j; simp only [matSmul, matMul2_eq, Rat.mul_add, Rat.mul_assoc]
  smul_mul_right := fun c x y => by
    funext i j
    simp only [matSmul, matMul2_eq, Rat.mul_add]
    congr 1
    · rw [← Rat.mul_assoc, Rat.mul_comm (x i ⟨0, by omega⟩) c, Rat.mul_assoc]
    · rw [← Rat.mul_assoc, Rat.mul_comm (x i ⟨1, by omega⟩) c, Rat.mul_assoc]
  smul_smul := fun c1 c2 x => by funext i j; simp only [matSmul, Rat.mul_assoc]
  add_smul := fun c1 c2 x => by funext i j; simp only [matSmul, matAdd, Rat.add_mul]
  one_smul := fun x => by funext i j; simp only [matSmul, Rat.one_mul]
  K := fun mu => mat2Diag (ratZPow v (mu ⟨0, by omega⟩)) (ratZPow v (mu ⟨1, by omega⟩))
  E := fun _ => mat2E
  F := fun _ => mat2F
  K_zero := by
    funext i j
    rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ => show ratZPow v 0 = (1 : Rat); exact ratZPow_zero v
    | 0, _, 1, _ => rfl
    | 1, _, 0, _ => rfl
    | 1, _, 1, _ => show ratZPow v 0 = (1 : Rat); exact ratZPow_zero v
  K_add := fun mu nu => by
    funext i j
    rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ =>
      rw [matMul2_eq]; simp only [mat2Diag, cAdd, Rat.mul_zero, Rat.add_zero, ratZPow_add hv]
    | 0, _, 1, _ =>
      rw [matMul2_eq]; simp only [mat2Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 1, _, 0, _ =>
      rw [matMul2_eq]; simp only [mat2Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 1, _, 1, _ =>
      rw [matMul2_eq]; simp only [mat2Diag, cAdd, Rat.zero_mul, Rat.zero_add, ratZPow_add hv]
  K_E_conj := fun mu j => by
    funext r0 c0
    rcases r0 with ⟨ii, hii⟩; rcases c0 with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ | 1, _, 0, _ | 1, _, 1, _ =>
      simp only [matMul2_eq, mat2Diag, mat2E, matSmul, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 0, _, 1, _ =>
      simp only [matMul2_eq, mat2Diag, mat2E, matSmul, cNeg, Rat.mul_zero,
        Rat.add_zero, Rat.zero_add, Rat.mul_one]
      have hp : cPair mu (gl2Datum.simpleRoot j) = mu ⟨0, by omega⟩ + (-mu ⟨1, by omega⟩) := by
        change cPair mu (vec2 1 (-1)) = _
        unfold cPair; change 0 + mu ⟨0, by omega⟩ * 1 + mu ⟨1, by omega⟩ * (-1) = _
        omega
      rw [hp, ratZPow_add hv]
  K_F_conj := fun mu j => by
    funext r0 c0
    rcases r0 with ⟨ii, hii⟩; rcases c0 with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ | 0, _, 1, _ | 1, _, 1, _ =>
      simp only [matMul2_eq, mat2Diag, mat2F, matSmul, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 1, _, 0, _ =>
      simp only [matMul2_eq, mat2Diag, mat2F, matSmul, cNeg, Rat.mul_zero,
        Rat.add_zero, Rat.zero_add, Rat.mul_one]
      have hp : -(cPair mu (gl2Datum.simpleRoot j)) = mu ⟨1, by omega⟩ + (-mu ⟨0, by omega⟩) := by
        change -(cPair mu (vec2 1 (-1))) = _
        unfold cPair; change -(0 + mu ⟨0, by omega⟩ * 1 + mu ⟨1, by omega⟩ * (-1)) = _
        omega
      rw [hp, ratZPow_add hv]
  E_F_comm := fun i j => by
    have hi : i = ⟨0, by omega⟩ := by ext; omega
    have hj : j = ⟨0, by omega⟩ := by ext; omega
    subst hi hj
    simp only [↓reduceIte]
    have hdv : v - v⁻¹ ≠ 0 := by
      intro h
      have h1 : (v - v⁻¹) * v = 0 * v := congrArg (· * v) h
      rw [rat_sub_mul, Rat.zero_mul, Rat.inv_mul_cancel v hv, rat_sub_eq_zero_iff] at h1
      exact hv2 h1
    funext r0 c0
    rw [matAdd, matMul2_eq, matNeg, matMul2_eq, matSmul, matAdd, matNeg]
    rcases r0 with ⟨ii, hii⟩; rcases c0 with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ =>
      simp only [mat2E, mat2F, mat2Diag, ssCoroot, gl2Datum, cSmul, cNeg, vec2,
        Rat.mul_zero, Rat.add_zero, Rat.zero_add, Rat.mul_one,
        Rat.neg_zero, Int.mul_one]
      change 1 = (ratZPow v 1 - ratZPow v (-1))⁻¹ * (ratZPow v 1 + -ratZPow v (-1))
      rw [ratZPow_one, ratZPow_neg_one hv, ← Rat.sub_eq_add_neg, Rat.inv_mul_cancel _ hdv]
    | 0, _, 1, _ =>
      simp only [mat2E, mat2F, mat2Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.neg_zero]
    | 1, _, 0, _ =>
      simp only [mat2E, mat2F, mat2Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.neg_zero]
    | 1, _, 1, _ =>
      simp only [mat2E, mat2F, mat2Diag, ssCoroot, gl2Datum, cSmul, cNeg, vec2,
        Rat.mul_zero, Rat.add_zero, Rat.zero_add, Rat.mul_one,
        Int.mul_neg, Int.mul_one]
      change -1 = (ratZPow v 1 - ratZPow v (-1))⁻¹ * (ratZPow v (-1) + -ratZPow v 1)
      rw [ratZPow_one, ratZPow_neg_one hv,
        show v⁻¹ + -v = -(v - v⁻¹) by rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm],
        Rat.mul_neg, Rat.inv_mul_cancel _ hdv]

theorem part3_gl2 :
    ∃ D2 : RootDatum 2 1,
      D2.simpleCoroot ⟨0, by omega⟩ = vec2 1 (-1) ∧
      D2.simpleRoot ⟨0, by omega⟩ = vec2 1 (-1) ∧
      D2.d ⟨0, by omega⟩ = 1 ∧
      IsCentralCochar D2 (vec2 1 1) ∧
      (∀ (v : Rat) (A : Type) (Q : ReductiveQGAlg D2 v A),
        v ≠ 0 → v * v ≠ 1 → CommutesWithAllGens Q (gl2Casimir Q)) ∧
      ∀ v : Rat, v ≠ 0 → v * v ≠ 1 →
        ∃ Q2 : ReductiveQGAlg D2 v (Mat 2),
          Q2.mul = matMul ∧
          (∀ mu, Q2.K mu ⟨0, by omega⟩ ⟨0, by omega⟩ = ratZPow v (mu ⟨0, by omega⟩)) ∧
          (∀ mu, Q2.K mu ⟨1, by omega⟩ ⟨1, by omega⟩ = ratZPow v (mu ⟨1, by omega⟩)) ∧
          Q2.K (vec2 1 1) ⟨0, by omega⟩ ⟨0, by omega⟩ = v ∧
          Q2.K (vec2 1 1) ⟨1, by omega⟩ ⟨1, by omega⟩ = v ∧
          Q2.K (vec2 1 0) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠
            Q2.K (vec2 1 0) ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  refine ⟨gl2Datum, rfl, rfl, rfl, gl2_central_det, ?_, ?_⟩
  · intro v A Q hv hv2
    exact gl2_casimir_central Q hv hv2
  · intro v hv hv2
    refine ⟨gl2MatModel v hv hv2, rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · show ratZPow v 1 = v; exact ratZPow_one v
    · show ratZPow v 1 = v; exact ratZPow_one v
    · show ratZPow v 1 ≠ ratZPow v 0
      rw [ratZPow_one, ratZPow_zero]
      intro h; rw [h] at hv2; exact hv2 (Rat.one_mul 1)

/-! ### Section 5: Concrete `U_v(GL_3)` Root Datum and `Mat 3` Model (Part 4) -/

private theorem cPair_vec3 (y0 y1 y2 x0 x1 x2 : Int) :
    cPair (vec3 y0 y1 y2) (vec3 x0 x1 x2) = y0 * x0 + y1 * x1 + y2 * x2 := by
  unfold cPair
  change 0 + y0 * x0 + y1 * x1 + y2 * x2 = y0 * x0 + y1 * x1 + y2 * x2
  omega

private def gl3Datum : RootDatum 3 2 where
  simpleCoroot := fun i => match i.1 with | 0 => vec3 1 (-1) 0 | _ => vec3 0 1 (-1)
  simpleRoot := fun i => match i.1 with | 0 => vec3 1 (-1) 0 | _ => vec3 0 1 (-1)
  d := fun _ => 1
  d_pos := fun _ => by omega
  cartan_diag := fun i => by
    rcases i with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => change cPair (vec3 1 (-1) 0) (vec3 1 (-1) 0) = 2; rw [cPair_vec3]; omega
    | 1, _ => change cPair (vec3 0 1 (-1)) (vec3 0 1 (-1)) = 2; rw [cPair_vec3]; omega
  cartan_off_nonpos := fun i j hij => by
    rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ => exact absurd rfl hij
    | 0, _, 1, _ => change cPair (vec3 1 (-1) 0) (vec3 0 1 (-1)) ≤ 0; rw [cPair_vec3]; omega
    | 1, _, 0, _ => change cPair (vec3 0 1 (-1)) (vec3 1 (-1) 0) ≤ 0; rw [cPair_vec3]; omega
    | 1, _, 1, _ => exact absurd rfl hij
  symm := fun i j => by
    rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ =>
      change 1 * cPair (vec3 1 (-1) 0) (vec3 0 1 (-1)) =
        1 * cPair (vec3 0 1 (-1)) (vec3 1 (-1) 0)
      rw [cPair_vec3, cPair_vec3]; omega
    | 1, _, 0, _ =>
      change 1 * cPair (vec3 0 1 (-1)) (vec3 1 (-1) 0) =
        1 * cPair (vec3 1 (-1) 0) (vec3 0 1 (-1))
      rw [cPair_vec3, cPair_vec3]; omega
    | 1, _, 1, _ => rfl

private theorem gl3_central_det : IsCentralCochar gl3Datum (vec3 1 1 1) := by
  intro i
  rcases i with ⟨idx, hidx⟩
  match idx, hidx with
  | 0, _ => change cPair (vec3 1 1 1) (vec3 1 (-1) 0) = 0; rw [cPair_vec3]; omega
  | 1, _ => change cPair (vec3 1 1 1) (vec3 0 1 (-1)) = 0; rw [cPair_vec3]; omega

private theorem rat_add9_assoc (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Rat) :
    ((a1 + a2 + a3) + (b1 + b2 + b3) + (c1 + c2 + c3)) =
      ((a1 + b1 + c1) + (a2 + b2 + c2) + (a3 + b3 + c3)) := by
  have h1 : (a1 + a2 + a3) + (b1 + b2 + b3) = (a1 + b1) + (a2 + b2) + (a3 + b3) := by
    rw [Rat.add_assoc (a1 + a2) a3 (b1 + b2 + b3),
      ← Rat.add_assoc a3 (b1 + b2) b3,
      Rat.add_comm a3 (b1 + b2),
      Rat.add_assoc (b1 + b2) a3 b3,
      ← Rat.add_assoc (a1 + a2) (b1 + b2) (a3 + b3)]
    congr 1
    rw [Rat.add_assoc a1 a2 (b1 + b2), ← Rat.add_assoc a2 b1 b2,
      Rat.add_comm a2 b1, Rat.add_assoc b1 a2 b2, ← Rat.add_assoc a1 b1 (a2 + b2)]
  rw [h1]
  have h2 : ((a1 + b1) + (a2 + b2) + (a3 + b3)) + (c1 + c2 + c3) =
      ((a1 + b1 + c1) + (a2 + b2 + c2) + (a3 + b3 + c3)) := by
    rw [Rat.add_assoc ((a1 + b1) + (a2 + b2)) (a3 + b3) (c1 + c2 + c3),
      ← Rat.add_assoc (a3 + b3) (c1 + c2) c3,
      Rat.add_comm (a3 + b3) (c1 + c2),
      Rat.add_assoc (c1 + c2) (a3 + b3) c3,
      ← Rat.add_assoc ((a1 + b1) + (a2 + b2)) (c1 + c2) (a3 + b3 + c3)]
    congr 1
    rw [Rat.add_assoc (a1 + b1) (a2 + b2) (c1 + c2),
      ← Rat.add_assoc (a2 + b2) c1 c2, Rat.add_comm (a2 + b2) c1,
      Rat.add_assoc c1 (a2 + b2) c2, ← Rat.add_assoc (a1 + b1) c1 (a2 + b2 + c2)]
  exact h2

private theorem mat3_assoc (A B C : Mat 3) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul3_eq, Rat.add_mul, Rat.mul_add, Rat.mul_assoc]
  exact rat_add9_assoc _ _ _ _ _ _ _ _ _

private theorem mat3_one_mul (A : Mat 3) : matMul (matOne 3) A = A := by
  funext i j
  rcases i with ⟨idx, hidx⟩
  match idx, hidx with
  | 0, _ =>
    rw [matMul3_eq]
    have h0 : matOne 3 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := rfl
    have h1 : matOne 3 ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := rfl
    have h2 : matOne 3 ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := rfl
    rw [h0, h1, h2, Rat.one_mul, Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.add_zero]
  | 1, _ =>
    rw [matMul3_eq]
    have h0 : matOne 3 ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := rfl
    have h1 : matOne 3 ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := rfl
    have h2 : matOne 3 ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 := rfl
    rw [h0, h1, h2, Rat.zero_mul, Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero]
  | 2, _ =>
    rw [matMul3_eq]
    have h0 : matOne 3 ⟨2, by omega⟩ ⟨0, by omega⟩ = 0 := rfl
    have h1 : matOne 3 ⟨2, by omega⟩ ⟨1, by omega⟩ = 0 := rfl
    have h2 : matOne 3 ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := rfl
    rw [h0, h1, h2, Rat.zero_mul, Rat.zero_mul, Rat.one_mul, Rat.zero_add, Rat.zero_add]

private theorem mat3_mul_one (A : Mat 3) : matMul A (matOne 3) = A := by
  funext i j
  rcases j with ⟨idx, hidx⟩
  match idx, hidx with
  | 0, _ =>
    rw [matMul3_eq]
    have h0 : matOne 3 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := rfl
    have h1 : matOne 3 ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := rfl
    have h2 : matOne 3 ⟨2, by omega⟩ ⟨0, by omega⟩ = 0 := rfl
    rw [h0, h1, h2, Rat.mul_one, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero]
  | 1, _ =>
    rw [matMul3_eq]
    have h0 : matOne 3 ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := rfl
    have h1 : matOne 3 ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := rfl
    have h2 : matOne 3 ⟨2, by omega⟩ ⟨1, by omega⟩ = 0 := rfl
    rw [h0, h1, h2, Rat.mul_zero, Rat.mul_one, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
  | 2, _ =>
    rw [matMul3_eq]
    have h0 : matOne 3 ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := rfl
    have h1 : matOne 3 ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 := rfl
    have h2 : matOne 3 ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 := rfl
    rw [h0, h1, h2, Rat.mul_zero, Rat.mul_zero, Rat.mul_one, Rat.zero_add, Rat.zero_add]

private theorem rat_add6_interleave (a1 b1 a2 b2 a3 b3 : Rat) :
    (a1 + b1) + (a2 + b2) + (a3 + b3) = (a1 + a2 + a3) + (b1 + b2 + b3) := by
  calc (a1 + b1) + (a2 + b2) + (a3 + b3)
      = (a1 + a2 + (b1 + b2)) + (a3 + b3) := by
        congr 1
        rw [Rat.add_assoc a1 b1 (a2 + b2), ← Rat.add_assoc b1 a2 b2,
          Rat.add_comm b1 a2, Rat.add_assoc a2 b1 b2, ← Rat.add_assoc a1 a2 (b1 + b2)]
    _ = (a1 + a2 + a3) + (b1 + b2 + b3) := by
        rw [Rat.add_assoc (a1 + a2) (b1 + b2) (a3 + b3),
          ← Rat.add_assoc (b1 + b2) a3 b3,
          Rat.add_comm (b1 + b2) a3,
          Rat.add_assoc a3 (b1 + b2) b3,
          ← Rat.add_assoc (a1 + a2) a3 (b1 + b2 + b3)]

private theorem mat3_left_distrib (A B C : Mat 3) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul3_eq, matAdd, Rat.mul_add]
  exact rat_add6_interleave _ _ _ _ _ _

private theorem mat3_right_distrib (A B C : Mat 3) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul3_eq, matAdd, Rat.add_mul]
  exact rat_add6_interleave _ _ _ _ _ _

private def mat3Diag (d0 d1 d2 : Rat) : Mat 3 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => d0
  | 1, 1 => d1
  | 2, 2 => d2
  | _, _ => 0

private def mat3E0 : Mat 3 := fun i j =>
  match i.1, j.1 with | 0, 1 => 1 | _, _ => 0

private def mat3E1 : Mat 3 := fun i j =>
  match i.1, j.1 with | 1, 2 => 1 | _, _ => 0

private def mat3F0 : Mat 3 := fun i j =>
  match i.1, j.1 with | 1, 0 => 1 | _, _ => 0

private def mat3F1 : Mat 3 := fun i j =>
  match i.1, j.1 with | 2, 1 => 1 | _, _ => 0

private def gl3MatModel (v : Rat) (hv : v ≠ 0) (hv2 : v * v ≠ 1) :
    ReductiveQGAlg gl3Datum v (Mat 3) where
  zero := matZero 3
  one := matOne 3
  add := matAdd
  neg := matNeg
  mul := matMul
  smul := matSmul
  add_assoc := fun x y z => by funext i j; simp only [matAdd, Rat.add_assoc]
  add_comm := fun x y => by funext i j; simp only [matAdd, Rat.add_comm]
  zero_add := fun x => by funext i j; simp only [matAdd, matZero, Rat.zero_add]
  add_neg := fun x => by funext i j; simp only [matAdd, matNeg, matZero, Rat.add_neg_cancel]
  mul_assoc := mat3_assoc
  one_mul := mat3_one_mul
  mul_one := mat3_mul_one
  left_distrib := mat3_left_distrib
  right_distrib := mat3_right_distrib
  smul_zero := fun c => by funext i j; simp only [matSmul, matZero, Rat.mul_zero]
  smul_add := fun c x y => by funext i j; simp only [matSmul, matAdd, Rat.mul_add]
  smul_mul_left := fun c x y => by
    funext i j; simp only [matSmul, matMul3_eq, Rat.mul_add, Rat.mul_assoc]
  smul_mul_right := fun c x y => by
    funext i j
    simp only [matSmul, matMul3_eq, Rat.mul_add]
    congr 1
    · congr 1 <;> rw [Rat.mul_comm c, ← Rat.mul_assoc, Rat.mul_comm _ c]
    · rw [Rat.mul_comm c, ← Rat.mul_assoc, Rat.mul_comm _ c]
  smul_smul := fun c1 c2 x => by funext i j; simp only [matSmul, Rat.mul_assoc]
  add_smul := fun c1 c2 x => by funext i j; simp only [matSmul, matAdd, Rat.add_mul]
  one_smul := fun x => by funext i j; simp only [matSmul, Rat.one_mul]
  K := fun mu =>
    mat3Diag (ratZPow v (mu ⟨0, by omega⟩)) (ratZPow v (mu ⟨1, by omega⟩))
      (ratZPow v (mu ⟨2, by omega⟩))
  E := fun i => match i.1 with | 0 => mat3E0 | _ => mat3E1
  F := fun i => match i.1 with | 0 => mat3F0 | _ => mat3F1
  K_zero := by
    funext i j
    rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ =>
      show ratZPow v 0 = (1 : Rat); exact ratZPow_zero v
    | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ => rfl
  K_add := fun mu nu => by
    funext i j
    rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ =>
      rw [matMul3_eq]; simp only [mat3Diag, cAdd, Rat.mul_zero, Rat.add_zero, ratZPow_add hv]
    | 0, _, 1, _ =>
      rw [matMul3_eq]; simp only [mat3Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 0, _, 2, _ =>
      rw [matMul3_eq]; simp only [mat3Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 1, _, 0, _ =>
      rw [matMul3_eq]; simp only [mat3Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 1, _, 1, _ =>
      rw [matMul3_eq]
      simp only [mat3Diag, cAdd, Rat.mul_zero, Rat.zero_add, Rat.add_zero, ratZPow_add hv]
    | 1, _, 2, _ =>
      rw [matMul3_eq]; simp only [mat3Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 2, _, 0, _ =>
      rw [matMul3_eq]; simp only [mat3Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 2, _, 1, _ =>
      rw [matMul3_eq]; simp only [mat3Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 2, _, 2, _ =>
      rw [matMul3_eq]; simp only [mat3Diag, cAdd, Rat.zero_mul, Rat.zero_add, ratZPow_add hv]
  K_E_conj := fun mu j => by
    rcases j with ⟨jj, hjj⟩
    match jj, hjj with
    | 0, _ =>
      funext r0 c0
      rcases r0 with ⟨r0i, hr0⟩; rcases c0 with ⟨c0i, hc0⟩
      match r0i, hr0, c0i, hc0 with
      | 0, _, 1, _ =>
        simp only [matMul3_eq, mat3Diag, mat3E0, matSmul, cNeg, Rat.mul_zero,
          Rat.add_zero, Rat.zero_add, Rat.mul_one]
        have hp : cPair mu (gl3Datum.simpleRoot ⟨0, by omega⟩) =
            mu ⟨0, by omega⟩ + (-mu ⟨1, by omega⟩) := by
          change cPair mu (vec3 1 (-1) 0) = _
          unfold cPair
          change 0 + mu ⟨0, by omega⟩ * 1 + mu ⟨1, by omega⟩ * (-1) + mu ⟨2, by omega⟩ * 0 = _
          omega
        rw [hp, ratZPow_add hv]
      | 0, _, 0, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
        simp only [matMul3_eq, mat3Diag, mat3E0, matSmul, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 1, _ =>
      funext r0 c0
      rcases r0 with ⟨r0i, hr0⟩; rcases c0 with ⟨c0i, hc0⟩
      match r0i, hr0, c0i, hc0 with
      | 1, _, 2, _ =>
        simp only [matMul3_eq, mat3Diag, mat3E1, matSmul, cNeg, Rat.mul_zero,
          Rat.add_zero, Rat.zero_add, Rat.mul_one]
        have hp : cPair mu (gl3Datum.simpleRoot ⟨1, by omega⟩) =
            mu ⟨1, by omega⟩ + (-mu ⟨2, by omega⟩) := by
          change cPair mu (vec3 0 1 (-1)) = _
          unfold cPair
          change 0 + mu ⟨0, by omega⟩ * 0 + mu ⟨1, by omega⟩ * 1 + mu ⟨2, by omega⟩ * (-1) = _
          omega
        rw [hp, ratZPow_add hv]
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
        simp only [matMul3_eq, mat3Diag, mat3E1, matSmul, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
  K_F_conj := fun mu j => by
    rcases j with ⟨jj, hjj⟩
    match jj, hjj with
    | 0, _ =>
      funext r0 c0
      rcases r0 with ⟨r0i, hr0⟩; rcases c0 with ⟨c0i, hc0⟩
      match r0i, hr0, c0i, hc0 with
      | 1, _, 0, _ =>
        simp only [matMul3_eq, mat3Diag, mat3F0, matSmul, cNeg, Rat.mul_zero,
          Rat.add_zero, Rat.zero_add, Rat.mul_one]
        have hp : -(cPair mu (gl3Datum.simpleRoot ⟨0, by omega⟩)) =
            mu ⟨1, by omega⟩ + (-mu ⟨0, by omega⟩) := by
          change -(cPair mu (vec3 1 (-1) 0)) = _
          unfold cPair
          change -(0 + mu ⟨0, by omega⟩ * 1 + mu ⟨1, by omega⟩ * (-1) + mu ⟨2, by omega⟩ * 0) = _
          omega
        rw [hp, ratZPow_add hv]
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 1, _ | 1, _, 2, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
        simp only [matMul3_eq, mat3Diag, mat3F0, matSmul, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    | 1, _ =>
      funext r0 c0
      rcases r0 with ⟨r0i, hr0⟩; rcases c0 with ⟨c0i, hc0⟩
      match r0i, hr0, c0i, hc0 with
      | 2, _, 1, _ =>
        simp only [matMul3_eq, mat3Diag, mat3F1, matSmul, cNeg, Rat.mul_zero,
          Rat.add_zero, Rat.zero_add, Rat.mul_one]
        have hp : -(cPair mu (gl3Datum.simpleRoot ⟨1, by omega⟩)) =
            mu ⟨2, by omega⟩ + (-mu ⟨1, by omega⟩) := by
          change -(cPair mu (vec3 0 1 (-1))) = _
          unfold cPair
          change -(0 + mu ⟨0, by omega⟩ * 0 + mu ⟨1, by omega⟩ * 1 + mu ⟨2, by omega⟩ * (-1)) = _
          omega
        rw [hp, ratZPow_add hv]
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
      | 2, _, 0, _ | 2, _, 2, _ =>
        simp only [matMul3_eq, mat3Diag, mat3F1, matSmul, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
  E_F_comm := fun i j => by
    have hdv : v - v⁻¹ ≠ 0 := by
      intro h
      have h1 : (v - v⁻¹) * v = 0 * v := congrArg (· * v) h
      rw [rat_sub_mul, Rat.zero_mul, Rat.inv_mul_cancel v hv, rat_sub_eq_zero_iff] at h1
      exact hv2 h1
    rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ =>
      simp only [↓reduceIte]
      funext r0 c0
      rw [matAdd, matMul3_eq, matNeg, matMul3_eq, matSmul, matAdd, matNeg]
      rcases r0 with ⟨r0i, hr0⟩; rcases c0 with ⟨c0i, hc0⟩
      match r0i, hr0, c0i, hc0 with
      | 0, _, 0, _ =>
        simp only [mat3E0, mat3F0, mat3Diag, ssCoroot, gl3Datum, cSmul, cNeg, vec3,
          Rat.mul_zero, Rat.mul_one, Rat.zero_add, Rat.add_zero, Rat.neg_zero, Int.mul_one]
        change 1 = (ratZPow v 1 - ratZPow v (-1))⁻¹ * (ratZPow v 1 + -ratZPow v (-1))
        rw [ratZPow_one, ratZPow_neg_one hv, ← Rat.sub_eq_add_neg, Rat.inv_mul_cancel _ hdv]
      | 1, _, 1, _ =>
        simp only [mat3E0, mat3F0, mat3Diag, ssCoroot, gl3Datum, cSmul, cNeg, vec3,
          Rat.mul_zero, Rat.mul_one, Rat.zero_add, Rat.add_zero, Int.mul_one, Int.mul_neg]
        change -1 = (ratZPow v 1 - ratZPow v (-1))⁻¹ * (ratZPow v (-1) + -ratZPow v 1)
        rw [ratZPow_one, ratZPow_neg_one hv,
          show v⁻¹ + -v = -(v - v⁻¹) by rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm],
          Rat.mul_neg, Rat.inv_mul_cancel _ hdv]
      | 2, _, 2, _ =>
        simp only [mat3E0, mat3F0, mat3Diag, ssCoroot, gl3Datum, cSmul, cNeg, vec3,
          Rat.mul_zero, Rat.add_zero, Rat.neg_zero, Int.mul_zero, Int.neg_zero, ratZPow_zero, Rat.add_neg_cancel, Rat.mul_zero]
      | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ =>
        simp only [mat3E0, mat3F0, mat3Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.neg_zero]
    | 1, _, 1, _ =>
      simp only [↓reduceIte]
      funext r0 c0
      rw [matAdd, matMul3_eq, matNeg, matMul3_eq, matSmul, matAdd, matNeg]
      rcases r0 with ⟨r0i, hr0⟩; rcases c0 with ⟨c0i, hc0⟩
      match r0i, hr0, c0i, hc0 with
      | 0, _, 0, _ =>
        simp only [mat3E1, mat3F1, mat3Diag, ssCoroot, gl3Datum, cSmul, cNeg, vec3,
          Rat.mul_zero, Rat.add_zero, Rat.neg_zero, Int.mul_zero, Int.neg_zero, ratZPow_zero, Rat.add_neg_cancel, Rat.mul_zero]
      | 1, _, 1, _ =>
        simp only [mat3E1, mat3F1, mat3Diag, ssCoroot, gl3Datum, cSmul, cNeg, vec3,
          Rat.mul_zero, Rat.mul_one, Rat.zero_add, Rat.add_zero, Rat.neg_zero, Int.mul_one]
        change 1 = (ratZPow v 1 - ratZPow v (-1))⁻¹ * (ratZPow v 1 + -ratZPow v (-1))
        rw [ratZPow_one, ratZPow_neg_one hv, ← Rat.sub_eq_add_neg, Rat.inv_mul_cancel _ hdv]
      | 2, _, 2, _ =>
        simp only [mat3E1, mat3F1, mat3Diag, ssCoroot, gl3Datum, cSmul, cNeg, vec3,
          Rat.mul_zero, Rat.mul_one, Rat.zero_add, Rat.add_zero, Int.mul_one, Int.mul_neg]
        change -1 = (ratZPow v 1 - ratZPow v (-1))⁻¹ * (ratZPow v (-1) + -ratZPow v 1)
        rw [ratZPow_one, ratZPow_neg_one hv,
          show v⁻¹ + -v = -(v - v⁻¹) by rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm],
          Rat.mul_neg, Rat.inv_mul_cancel _ hdv]
      | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ =>
        simp only [mat3E1, mat3F1, mat3Diag, Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.neg_zero]
    | 0, _, 1, _ =>
      have hne : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      simp only [hne, ↓reduceIte]
      funext r0 c0
      rw [matAdd, matMul3_eq, matNeg, matMul3_eq]
      rcases r0 with ⟨r0i, hr0⟩; rcases c0 with ⟨c0i, hc0⟩
      match r0i, hr0, c0i, hc0 with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
        simp only [mat3E0, mat3F1, matZero, Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.neg_zero]
    | 1, _, 0, _ =>
      have hne : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      simp only [hne, ↓reduceIte]
      funext r0 c0
      rw [matAdd, matMul3_eq, matNeg, matMul3_eq]
      rcases r0 with ⟨r0i, hr0⟩; rcases c0 with ⟨c0i, hc0⟩
      match r0i, hr0, c0i, hc0 with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
        simp only [mat3E1, mat3F0, matZero, Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.neg_zero]

private theorem mat3_serre_zero {r n : Nat} {D : RootDatum r n} {v : Rat}
    (Q : ReductiveQGAlg D v (Mat 3))
    (hadd : Q.add = matAdd) (hneg : Q.neg = matNeg) (hmul : Q.mul = matMul)
    (hsmul : Q.smul = matSmul) (hzero : Q.zero = matZero 3)
    {X Y : Mat 3} (hXX : matMul X X = matZero 3) (hXYX : matMul (matMul X Y) X = matZero 3) :
    qSerreExpr Q X Y = Q.zero := by
  unfold qSerreExpr
  rw [hadd, hneg, hmul, hsmul, hzero, hXX, hXYX]
  funext r0 c0
  simp only [matAdd, matNeg, matSmul, matMul3_eq, matZero,
    Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.neg_zero]

theorem part4_gl3 :
    ∃ D3 : RootDatum 3 2,
      D3.simpleCoroot ⟨0, by omega⟩ = vec3 1 (-1) 0 ∧
      D3.simpleCoroot ⟨1, by omega⟩ = vec3 0 1 (-1) ∧
      D3.d ⟨0, by omega⟩ = 1 ∧
      D3.d ⟨1, by omega⟩ = 1 ∧
      IsCentralCochar D3 (vec3 1 1 1) ∧
      ∀ v : Rat, v ≠ 0 → v * v ≠ 1 →
        ∃ Q3 : ReductiveQGAlg D3 v (Mat 3),
          Q3.mul = matMul ∧
          Q3.K (vec3 1 1 1) ⟨0, by omega⟩ ⟨0, by omega⟩ = v ∧
          Q3.K (vec3 1 1 1) ⟨1, by omega⟩ ⟨1, by omega⟩ = v ∧
          Q3.K (vec3 1 1 1) ⟨2, by omega⟩ ⟨2, by omega⟩ = v ∧
          qSerreExpr Q3 (Q3.E ⟨0, by omega⟩) (Q3.E ⟨1, by omega⟩) = Q3.zero ∧
          qSerreExpr Q3 (Q3.E ⟨1, by omega⟩) (Q3.E ⟨0, by omega⟩) = Q3.zero ∧
          qSerreExpr Q3 (Q3.F ⟨0, by omega⟩) (Q3.F ⟨1, by omega⟩) = Q3.zero ∧
          qSerreExpr Q3 (Q3.F ⟨1, by omega⟩) (Q3.F ⟨0, by omega⟩) = Q3.zero := by
  refine ⟨gl3Datum, rfl, rfl, rfl, rfl, gl3_central_det, ?_⟩
  intro v hv hv2
  let Q3 := gl3MatModel v hv hv2
  have hE00 : matMul mat3E0 mat3E0 = matZero 3 := by
    funext i j; rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      simp only [matMul3_eq, mat3E0, matZero, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
  have hE11 : matMul mat3E1 mat3E1 = matZero 3 := by
    funext i j; rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      simp only [matMul3_eq, mat3E1, matZero, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
  have hF00 : matMul mat3F0 mat3F0 = matZero 3 := by
    funext i j; rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      simp only [matMul3_eq, mat3F0, matZero, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
  have hF11 : matMul mat3F1 mat3F1 = matZero 3 := by
    funext i j; rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      simp only [matMul3_eq, mat3F1, matZero, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
  have hE010 : matMul (matMul mat3E0 mat3E1) mat3E0 = matZero 3 := by
    funext i j; rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      simp only [matMul3_eq, mat3E0, mat3E1, matZero, Rat.mul_zero,
        Rat.add_zero, Rat.mul_one]
  have hE101 : matMul (matMul mat3E1 mat3E0) mat3E1 = matZero 3 := by
    funext i j; rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      simp only [matMul3_eq, mat3E0, mat3E1, matZero, Rat.mul_zero,
        Rat.add_zero, Rat.mul_one]
  have hF010 : matMul (matMul mat3F0 mat3F1) mat3F0 = matZero 3 := by
    funext i j; rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      simp only [matMul3_eq, mat3F0, mat3F1, matZero, Rat.mul_zero,
        Rat.add_zero, Rat.mul_one]
  have hF101 : matMul (matMul mat3F1 mat3F0) mat3F1 = matZero 3 := by
    funext i j; rcases i with ⟨ii, hii⟩; rcases j with ⟨jj, hjj⟩
    match ii, hii, jj, hjj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
      simp only [matMul3_eq, mat3F0, mat3F1, matZero, Rat.mul_zero,
        Rat.add_zero, Rat.mul_one]
  refine ⟨Q3, rfl, ratZPow_one v, ratZPow_one v, ratZPow_one v, ?_, ?_, ?_, ?_⟩
  · exact mat3_serre_zero Q3 rfl rfl rfl rfl rfl hE00 hE010
  · exact mat3_serre_zero Q3 rfl rfl rfl rfl rfl hE11 hE101
  · exact mat3_serre_zero Q3 rfl rfl rfl rfl rfl hF00 hF010
  · exact mat3_serre_zero Q3 rfl rfl rfl rfl rfl hF11 hF101

end OMA.P_mo_449132

theorem OMA.solution : type_of% @OMA.S_mo_449132.main :=
  ⟨OMA.P_mo_449132.part1_main,
   OMA.P_mo_449132.part2_main,
   OMA.P_mo_449132.part3_gl2,
   OMA.P_mo_449132.part4_gl3⟩
