import OMAStatements.S_mo_288502

open OMA.S_mo_288502

/-!
# Proof of `mo-288502` (*Is this an $E_\infty$-algebra?*)

All helper definitions and lemmas are `private`; the sole public theorem is
`OMA.solution : type_of% @OMA.S_mo_288502.main`.
-/

-- ============================================================================
-- Section 1: Ring, Sign, Module, and Reindexing Helpers
-- ============================================================================

private theorem R_add_neg_cancel (R : CommRingData) (a : R.Carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add_cancel]

private theorem R_add_left_cancel (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h1
  exact h1

private theorem R_neg_unique (R : CommRingData) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply R_add_left_cancel R (a := a)
  rw [h, R_add_neg_cancel]

private theorem R_neg_zero (R : CommRingData) : R.neg R.zero = R.zero :=
  (R_neg_unique R (R.add_zero R.zero)).symm

private theorem R_neg_neg (R : CommRingData) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (R_neg_unique R (R.neg_add_cancel a)).symm

private theorem R_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply R_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.add_zero, R.add_zero]

private theorem R_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, R_mul_zero]

private theorem R_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R_neg_unique R
  rw [← R.left_distrib, R_add_neg_cancel, R_mul_zero]

private theorem R_neg_mul (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, R_mul_neg, R.mul_comm]

private theorem R_right_distrib (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem signPow_zero (R : CommRingData) : signPow R 0 = R.one := rfl

private theorem signPow_mod (R : CommRingData) {a b : Nat} (h : a % 2 = b % 2) :
    signPow R a = signPow R b := by
  simp only [signPow, h]

private theorem signPow_add (R : CommRingData) (a b : Nat) :
    signPow R (a + b) = R.mul (signPow R a) (signPow R b) := by
  simp only [signPow]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hab : (a + b) % 2 = 0 := by omega
    simp only [ha, hb, hab, ↓reduceIte, R.one_mul]
  · have hab : (a + b) % 2 = 1 := by omega
    simp only [ha, hb, hab, Nat.one_ne_zero, ↓reduceIte, R.one_mul]
  · have hab : (a + b) % 2 = 1 := by omega
    simp only [ha, hb, hab, Nat.one_ne_zero, ↓reduceIte, R.mul_one]
  · have hab : (a + b) % 2 = 0 := by omega
    simp only [ha, hb, hab, Nat.one_ne_zero, ↓reduceIte]
    rw [R_mul_neg, R_neg_mul, R.one_mul, R_neg_neg]

private theorem signPow_mul_self (R : CommRingData) (a : Nat) :
    R.mul (signPow R a) (signPow R a) = R.one := by
  rw [← signPow_add]
  have h : (a + a) % 2 = 0 := by omega
  simp only [signPow, h, ↓reduceIte]

-- Accessors and basic algebraic lemmas for IsDgTCA
private theorem A_add_assoc {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a b c : A.Carrier n k) :
    A.add (A.add a b) c = A.add a (A.add b c) := hA.1 n k hn a b c

private theorem A_zero_add {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a : A.Carrier n k) :
    A.add (A.zero n k) a = a := hA.2.1 n k hn a

private theorem A_add_zero {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a : A.Carrier n k) :
    A.add a (A.zero n k) = a := hA.2.2.1 n k hn a

private theorem A_add_comm {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a b : A.Carrier n k) :
    A.add a b = A.add b a := hA.2.2.2.1 n k hn a b

private theorem A_neg_add_cancel {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a : A.Carrier n k) :
    A.add (A.neg a) a = A.zero n k := hA.2.2.2.2.1 n k hn a

private theorem A_smul_add {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (r : R.Carrier) (a b : A.Carrier n k) :
    A.smul r (A.add a b) = A.add (A.smul r a) (A.smul r b) := hA.2.2.2.2.2.1 n k hn r a b

private theorem A_add_smul {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (r s : R.Carrier) (a : A.Carrier n k) :
    A.smul (R.add r s) a = A.add (A.smul r a) (A.smul s a) := hA.2.2.2.2.2.2.1 n k hn r s a

private theorem A_smul_assoc {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (r s : R.Carrier) (a : A.Carrier n k) :
    A.smul (R.mul r s) a = A.smul r (A.smul s a) := hA.2.2.2.2.2.2.2.1 n k hn r s a

private theorem A_one_smul {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a : A.Carrier n k) :
    A.smul R.one a = a := hA.2.2.2.2.2.2.2.2.1 n k hn a

private theorem A_d_add {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a b : A.Carrier n (k + 1)) :
    A.d (A.add a b) = A.add (A.d a) (A.d b) := hA.2.2.2.2.2.2.2.2.2.1 n k hn a b

private theorem A_d_smul {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (r : R.Carrier) (a : A.Carrier n (k + 1)) :
    A.d (A.smul r a) = A.smul r (A.d a) := hA.2.2.2.2.2.2.2.2.2.2.1 n k hn r a


private theorem A_act_id {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a : A.Carrier n k) :
    A.act (permId n) a = a := hA.2.2.2.2.2.2.2.2.2.2.2.2.1 n k hn a

private theorem A_act_comp {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (σ τ : Perm n) (a : A.Carrier n k) :
    A.act (permComp σ τ) a = A.act σ (A.act τ a) := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n k hn σ τ a

private theorem A_act_add {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (σ : Perm n) (a b : A.Carrier n k) :
    A.act σ (A.add a b) = A.add (A.act σ a) (A.act σ b) := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n k hn σ a b

private theorem A_act_smul {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (σ : Perm n) (r : R.Carrier) (a : A.Carrier n k) :
    A.act σ (A.smul r a) = A.smul r (A.act σ a) := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n k hn σ r a

private theorem A_d_act {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (σ : Perm n) (a : A.Carrier n (k + 1)) :
    A.d (A.act σ a) = A.act σ (A.d a) := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n k hn σ a

private theorem A_mul_add_left {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (a1 a2 : A.Carrier m p) (b : A.Carrier n q) :
    A.mul (A.add a1 a2) b = A.add (A.mul a1 b) (A.mul a2 b) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n p q hm hn a1 a2 b

private theorem A_mul_smul_left {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (r : R.Carrier) (a : A.Carrier m p) (b : A.Carrier n q) :
    A.mul (A.smul r a) b = A.smul r (A.mul a b) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n p q hm hn r a b

private theorem A_mul_add_right {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : A.Carrier m p) (b1 b2 : A.Carrier n q) :
    A.mul a (A.add b1 b2) = A.add (A.mul a b1) (A.mul a b2) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n p q hm hn a b1 b2


private theorem A_mul_d_zero_succ {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : A.Carrier m 0) (b : A.Carrier n (q + 1)) :
    A.d (reidx rfl (Nat.zero_add (q + 1)) (A.mul a b)) =
      reidx rfl (Nat.zero_add q) (A.mul a (A.d b)) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n q hm hn a b

private theorem A_mul_d_succ_zero {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : A.Carrier m (p + 1)) (b : A.Carrier n 0) :
    A.d (reidx rfl (Nat.add_zero (p + 1)) (A.mul a b)) = A.mul (A.d a) b :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n p hm hn a b

private theorem A_mul_d_succ_succ {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : A.Carrier m (p + 1)) (b : A.Carrier n (q + 1)) :
    A.d (reidx rfl (by omega : (p + 1) + (q + 1) = ((p + 1) + q) + 1) (A.mul a b)) =
      A.add (reidx rfl (by omega : p + (q + 1) = (p + 1) + q) (A.mul (A.d a) b))
            (A.smul (signPow R (p + 1)) (A.mul a (A.d b))) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n p q hm hn a b

private theorem A_mul_act {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (σ : Perm m) (τ : Perm n)
    (a : A.Carrier m p) (b : A.Carrier n q) :
    A.mul (A.act σ a) (A.act τ b) = A.act (permSum σ τ) (A.mul a b) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n p q hm hn σ τ a b

private theorem A_mul_assoc {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n l p q r : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (hl : 1 ≤ l)
    (a : A.Carrier m p) (b : A.Carrier n q) (c : A.Carrier l r) :
    reidx (Nat.add_assoc m n l) (Nat.add_assoc p q r) (A.mul (A.mul a b) c) =
      A.mul a (A.mul b c) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n l p q r hm hn hl a b c

private theorem A_mul_comm {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : A.Carrier m p) (b : A.Carrier n q) :
    reidx (Nat.add_comm n m) (Nat.add_comm q p) (A.mul b a) =
      A.smul (signPow R (p * q)) (A.act (boxPerm m n) (A.mul a b)) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m n p q hm hn a b

-- Derived module laws in A
private theorem A_add_neg_cancel {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a : A.Carrier n k) :
    A.add a (A.neg a) = A.zero n k := by
  rw [A_add_comm hA hn, A_neg_add_cancel hA hn]

private theorem A_add_left_cancel {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) {a b c : A.Carrier n k}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A_add_assoc hA hn, ← A_add_assoc hA hn, A_neg_add_cancel hA hn,
      A_zero_add hA hn, A_zero_add hA hn] at h1
  exact h1

private theorem A_neg_unique {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) {a b : A.Carrier n k}
    (h : A.add a b = A.zero n k) : b = A.neg a := by
  apply A_add_left_cancel hA hn (a := a)
  rw [h, A_add_neg_cancel hA hn]

private theorem A_neg_zero {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) : A.neg (A.zero n k) = A.zero n k :=
  (A_neg_unique hA hn (A_add_zero hA hn (A.zero n k))).symm

private theorem A_neg_neg {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a : A.Carrier n k) : A.neg (A.neg a) = a :=
  (A_neg_unique hA hn (A_neg_add_cancel hA hn a)).symm

private theorem A_neg_add {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a b : A.Carrier n k) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply A_neg_unique hA hn
  calc A.add (A.add a b) (A.add (A.neg a) (A.neg b))
      = A.add a (A.add (A.add b (A.neg b)) (A.neg a)) := by
          rw [A_add_assoc hA hn, A_add_assoc hA hn]; congr 1
          rw [A_add_comm hA hn (A.neg a) (A.neg b), ← A_add_assoc hA hn]
    _ = A.add a (A.neg a) := by rw [A_add_neg_cancel hA hn, A_zero_add hA hn]
    _ = A.zero n k := A_add_neg_cancel hA hn a

private theorem A_sub_eq_zero {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) {a b : A.Carrier n k}
    (h : A.add a (A.neg b) = A.zero n k) : a = b := by
  have h1 := congrArg (fun x => A.add x b) h
  rw [A_add_assoc hA hn, A_neg_add_cancel hA hn, A_add_zero hA hn, A_zero_add hA hn] at h1
  exact h1

private theorem A_zero_smul {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a : A.Carrier n k) :
    A.smul R.zero a = A.zero n k := by
  apply A_add_left_cancel hA hn (a := A.smul R.zero a)
  rw [← A_add_smul hA hn, R.add_zero, A_add_zero hA hn]

private theorem A_smul_zero {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (r : R.Carrier) :
    A.smul r (A.zero n k) = A.zero n k := by
  apply A_add_left_cancel hA hn (a := A.smul r (A.zero n k))
  rw [← A_smul_add hA hn, A_add_zero hA hn, A_add_zero hA hn]

private theorem A_smul_neg {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (r : R.Carrier) (a : A.Carrier n k) :
    A.smul r (A.neg a) = A.neg (A.smul r a) := by
  apply A_neg_unique hA hn
  rw [← A_smul_add hA hn, A_add_neg_cancel hA hn, A_smul_zero hA hn]

private theorem A_d_zero {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) : A.d (A.zero n (k + 1)) = A.zero n k := by
  apply A_add_left_cancel hA hn (a := A.d (A.zero n (k + 1)))
  rw [← A_d_add hA hn, A_add_zero hA hn, A_add_zero hA hn]

private theorem A_d_neg {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (a : A.Carrier n (k + 1)) :
    A.d (A.neg a) = A.neg (A.d a) := by
  apply A_neg_unique hA hn
  rw [← A_d_add hA hn, A_add_neg_cancel hA hn, A_d_zero hA hn]

private theorem A_act_zero {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (σ : Perm n) : A.act σ (A.zero n k) = A.zero n k := by
  apply A_add_left_cancel hA hn (a := A.act σ (A.zero n k))
  rw [← A_act_add hA hn, A_add_zero hA hn, A_add_zero hA hn]

private theorem A_act_neg {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (σ : Perm n) (a : A.Carrier n k) :
    A.act σ (A.neg a) = A.neg (A.act σ a) := by
  apply A_neg_unique hA hn
  rw [← A_act_add hA hn, A_add_neg_cancel hA hn, A_act_zero hA hn]

private theorem A_mul_zero_left {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (b : A.Carrier n q) :
    A.mul (A.zero m p) b = A.zero (m + n) (p + q) := by
  apply A_add_left_cancel hA (by omega : 1 ≤ m + n) (a := A.mul (A.zero m p) b)
  rw [← A_mul_add_left hA hm hn, A_add_zero hA hm, A_add_zero hA (by omega)]

private theorem A_mul_zero_right {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : A.Carrier m p) :
    A.mul a (A.zero n q) = A.zero (m + n) (p + q) := by
  apply A_add_left_cancel hA (by omega : 1 ≤ m + n) (a := A.mul a (A.zero n q))
  rw [← A_mul_add_right hA hm hn, A_add_zero hA hn, A_add_zero hA (by omega)]

private theorem A_mul_neg_left {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : A.Carrier m p) (b : A.Carrier n q) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  apply A_neg_unique hA (by omega : 1 ≤ m + n)
  rw [← A_mul_add_left hA hm hn, A_add_neg_cancel hA hm, A_mul_zero_left hA hm hn]

private theorem A_mul_neg_right {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (a : A.Carrier m p) (b : A.Carrier n q) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  apply A_neg_unique hA (by omega : 1 ≤ m + n)
  rw [← A_mul_add_right hA hm hn, A_add_neg_cancel hA hn, A_mul_zero_right hA hm hn]

-- Reindexing naturality
private theorem reidx_rfl {R : CommRingData} {A : DgTCAData R} {n k : Nat} (x : A.Carrier n k) :
    reidx rfl rfl x = x := rfl

private theorem reidx_trans {R : CommRingData} {A : DgTCAData R}
    {n1 n2 n3 k1 k2 k3 : Nat} (hn1 : n1 = n2) (hn2 : n2 = n3)
    (hk1 : k1 = k2) (hk2 : k2 = k3) (x : A.Carrier n1 k1) :
    reidx hn2 hk2 (reidx hn1 hk1 x) = reidx (hn1.trans hn2) (hk1.trans hk2) x := by
  subst hn1; subst hn2; subst hk1; subst hk2; rfl

private theorem reidx_zero {R : CommRingData} {A : DgTCAData R}
    {n1 n2 k1 k2 : Nat} (hn : n1 = n2) (hk : k1 = k2) :
    reidx (A := A) hn hk (A.zero n1 k1) = A.zero n2 k2 := by
  subst hn; subst hk; rfl

private theorem reidx_add {R : CommRingData} {A : DgTCAData R}
    {n1 n2 k1 k2 : Nat} (hn : n1 = n2) (hk : k1 = k2) (x y : A.Carrier n1 k1) :
    reidx hn hk (A.add x y) = A.add (reidx hn hk x) (reidx hn hk y) := by
  subst hn; subst hk; rfl


private theorem reidx_smul {R : CommRingData} {A : DgTCAData R}
    {n1 n2 k1 k2 : Nat} (hn : n1 = n2) (hk : k1 = k2) (r : R.Carrier) (x : A.Carrier n1 k1) :
    reidx hn hk (A.smul r x) = A.smul r (reidx hn hk x) := by
  subst hn; subst hk; rfl

private theorem reidx_d {R : CommRingData} {A : DgTCAData R}
    {n1 n2 k1 k2 : Nat} (hn : n1 = n2) (hk : k1 = k2) (x : A.Carrier n1 (k1 + 1)) :
    A.d (reidx hn (congrArg Nat.succ hk) x) = reidx hn hk (A.d x) := by
  subst hn; subst hk; rfl


private theorem reidx_mul_left {R : CommRingData} {A : DgTCAData R}
    {m1 m2 n p1 p2 q : Nat} (hm : m1 = m2) (hp : p1 = p2)
    (a : A.Carrier m1 p1) (b : A.Carrier n q) :
    A.mul (reidx hm hp a) b = reidx (congrArg (· + n) hm) (congrArg (· + q) hp) (A.mul a b) := by
  subst hm; subst hp; rfl

private theorem reidx_mul_right {R : CommRingData} {A : DgTCAData R}
    {m n1 n2 p q1 q2 : Nat} (hn : n1 = n2) (hq : q1 = q2)
    (a : A.Carrier m p) (b : A.Carrier n1 q1) :
    A.mul a (reidx hn hq b) = reidx (congrArg (m + ·) hn) (congrArg (p + ·) hq) (A.mul a b) := by
  subst hn; subst hq; rfl

private theorem reidx_isCycle {R : CommRingData} {A : DgTCAData R}
    {n1 n2 k1 k2 : Nat} (hn : n1 = n2) (hk : k1 = k2) {x : A.Carrier n1 k1}
    (hx : IsCycle A x) : IsCycle A (reidx hn hk x) := by
  subst hn; subst hk; exact hx


private theorem reidx_isHomologous {R : CommRingData} {A : DgTCAData R}
    {n1 n2 k1 k2 : Nat} (hn : n1 = n2) (hk : k1 = k2) {x y : A.Carrier n1 k1}
    (h : IsHomologous A x y) : IsHomologous A (reidx hn hk x) (reidx hn hk y) := by
  subst hn; subst hk; exact h

-- ============================================================================
-- Section 2: Symmetric Group S_n and Generation by Adjacent Transpositions
-- ============================================================================

private def reidxPerm {m n : Nat} (h : m = n) (σ : Perm m) : Perm n :=
  h ▸ σ

private theorem reidx_act_perm {R : CommRingData} {A : DgTCAData R} {n1 n2 k1 k2 : Nat}
    (hn : n1 = n2) (hk : k1 = k2) (σ : Perm n1) (x : A.Carrier n1 k1) :
    reidx hn hk (A.act σ x) = A.act (reidxPerm hn σ) (reidx hn hk x) := by
  subst hn; subst hk; rfl

private theorem perm_ext {n : Nat} {σ τ : Perm n} (h : ∀ i, σ.toFun i = τ.toFun i) : σ = τ := by
  cases σ with | mk f fi hl hr =>
  cases τ with | mk g gi gl gr =>
  have hfg : f = g := funext h
  subst hfg
  have hinv : fi = gi := funext (fun i => by
    have h1 := congrArg fi (gr i)
    rw [hl] at h1
    exact h1.symm)
  subst hinv
  rfl

private def permInv {n : Nat} (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv


private theorem permComp_inv_right {n : Nat} (σ : Perm n) :
    permComp σ (permInv σ) = permId n :=
  perm_ext (fun i => σ.right_inv i)

private def adjSwap (n : Nat) (i : Nat) (hi : i + 1 < n) : Perm n where
  toFun := fun x =>
    if x.1 = i then ⟨i + 1, hi⟩
    else if x.1 = i + 1 then ⟨i, by omega⟩
    else x
  invFun := fun x =>
    if x.1 = i then ⟨i + 1, hi⟩
    else if x.1 = i + 1 then ⟨i, by omega⟩
    else x
  left_inv := fun x => by
    by_cases h1 : x.1 = i
    · simp only [h1, ↓reduceIte]
      have hne : i + 1 ≠ i := by omega
      simp only [hne, ↓reduceIte]
      exact Fin.ext h1.symm
    · by_cases h2 : x.1 = i + 1
      · have hne : i + 1 ≠ i := by omega
        simp only [h2, hne, ↓reduceIte]
        exact Fin.ext h2.symm
      · simp only [h1, h2, ↓reduceIte]
  right_inv := fun x => by
    by_cases h1 : x.1 = i
    · simp only [h1, ↓reduceIte]
      have hne : i + 1 ≠ i := by omega
      simp only [hne, ↓reduceIte]
      exact Fin.ext h1.symm
    · by_cases h2 : x.1 = i + 1
      · have hne : i + 1 ≠ i := by omega
        simp only [h2, hne, ↓reduceIte]
        exact Fin.ext h2.symm
      · simp only [h1, h2, ↓reduceIte]


private theorem permSum_adjSwap_left {m n : Nat} (i : Nat) (hi : i + 1 < m) :
    permSum (adjSwap m i hi) (permId n) = adjSwap (m + n) i (by omega) := by
  apply perm_ext; intro x
  dsimp [permSum, adjSwap, permId]
  by_cases hlt : x.1 < m
  · simp only [hlt, ↓reduceDIte]
    by_cases h1 : x.1 = i
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : x.1 = i + 1
      · have hne : i + 1 ≠ i := by omega
        simp only [h2, hne, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
  · simp only [hlt, ↓reduceDIte]
    have h1 : x.1 ≠ i := by omega
    have h2 : x.1 ≠ i + 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    apply Fin.ext; dsimp only; omega

private theorem permSum_id_box11 (m : Nat) :
    permSum (permId m) (boxPerm 1 1) = adjSwap (m + 2) m (by omega) := by
  apply perm_ext; intro x
  dsimp [permSum, boxPerm, permId, adjSwap]
  by_cases hlt : x.1 < m
  · simp only [hlt, ↓reduceDIte]
    have h1 : x.1 ≠ m := by omega
    have h2 : x.1 ≠ m + 1 := by omega
    simp only [h1, h2, ↓reduceIte]
  · simp only [hlt, ↓reduceDIte]
    by_cases h0 : x.1 - m < 1
    · simp only [h0, ↓reduceDIte]
      have h1 : x.1 = m := by omega
      simp only [h1, ↓reduceIte]
      apply Fin.ext; dsimp only; omega
    · simp only [h0, ↓reduceDIte]
      have hne : m + 1 ≠ m := by omega
      have h2 : x.1 = m + 1 := by omega
      simp only [h2, hne, ↓reduceIte]
      apply Fin.ext; dsimp only; omega

private theorem permSum_box11_id (n : Nat) :
    permSum (boxPerm 1 1) (permId n) = adjSwap (2 + n) 0 (by omega) := by
  apply perm_ext; intro x
  dsimp [permSum, boxPerm, permId, adjSwap]
  by_cases hlt : x.1 < 2
  · simp only [hlt, ↓reduceDIte]
    by_cases h0 : x.1 < 1
    · simp only [h0, ↓reduceDIte]
      have h1 : x.1 = 0 := by omega
      simp only [h1, ↓reduceIte]
    · simp only [h0, ↓reduceDIte]
      have hne : (1 : Nat) ≠ 0 := by omega
      have h2 : x.1 = 1 := by omega
      simp only [h2, hne, ↓reduceIte]
  · simp only [hlt, ↓reduceDIte]
    have h1 : x.1 ≠ 0 := by omega
    have h2 : x.1 ≠ 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    apply Fin.ext; dsimp only; omega

/-- Helper: move index `j < n + 1` up to `n` using a product of adjacent swaps. -/
private theorem exists_move_to_last (n : Nat) (P : Perm (n + 1) → Prop)
    (hid : P (permId (n + 1)))
    (hcomp : ∀ σ τ, P σ → P τ → P (permComp σ τ))
    (hswap : ∀ i (hi : i + 1 < n + 1), P (adjSwap (n + 1) i hi)) :
    ∀ (d : Nat) (j : Fin (n + 1)), n - j.1 = d →
      ∃ ρ : Perm (n + 1), P ρ ∧ P (permInv ρ) ∧ ρ.toFun j = Fin.last n := by
  intro d
  induction d with
  | zero =>
      intro j hj
      refine ⟨permId (n + 1), hid, hid, ?_⟩
      apply Fin.ext; dsimp [permId, Fin.last]; omega
  | succ d ih =>
      intro j hj
      have hlt : j.1 + 1 < n + 1 := by omega
      let s := adjSwap (n + 1) j.1 hlt
      let j' : Fin (n + 1) := ⟨j.1 + 1, hlt⟩
      rcases ih j' (by dsimp [j']; omega) with ⟨ρ, hρ, hρi, hρlast⟩
      refine ⟨permComp ρ s, hcomp ρ s hρ (hswap j.1 hlt), ?_, ?_⟩
      · have hinv : permInv (permComp ρ s) = permComp s (permInv ρ) := by
          apply perm_ext; intro x
          dsimp [permInv, permComp, s, adjSwap]
        rw [hinv]
        exact hcomp s (permInv ρ) (hswap j.1 hlt) hρi
      · dsimp [permComp]
        have hsj : s.toFun j = j' := by
          dsimp [s, adjSwap, j']; simp only [↓reduceIte]
        rw [hsj, hρlast]

/-- Every permutation in $S_n$ lies in the subgroup generated by adjacent transpositions. -/
private theorem perm_ind_adjSwap :
    ∀ (n : Nat) (P : Perm n → Prop),
      P (permId n) →
      (∀ σ τ, P σ → P τ → P (permComp σ τ)) →
      (∀ i (hi : i + 1 < n), P (adjSwap n i hi)) →
      ∀ σ : Perm n, P σ := by
  intro n
  induction n with
  | zero =>
      intro P hid _ _ σ
      have heq : σ = permId 0 := perm_ext (fun i => Fin.elim0 i)
      rw [heq]; exact hid
  | succ n ih =>
      intro P hid hcomp hswap σ
      let j := σ.toFun (Fin.last n)
      rcases exists_move_to_last n P hid hcomp hswap (n - j.1) j rfl with ⟨ρ, _, hρi, hρlast⟩
      let τ : Perm (n + 1) := permComp ρ σ
      have hτlast : τ.toFun (Fin.last n) = Fin.last n := by
        dsimp [τ, permComp, j]; exact hρlast
      have hτinvlast : τ.invFun (Fin.last n) = Fin.last n := by
        have h1 := congrArg τ.invFun hτlast
        rw [τ.left_inv] at h1
        exact h1.symm
      -- Restrict τ to Fin n
      let τ0 : Perm n :=
        { toFun := fun i =>
            ⟨(τ.toFun i.castSucc).1, by
              have hne : τ.toFun i.castSucc ≠ Fin.last n := by
                intro heq
                have h2 := congrArg τ.invFun heq
                rw [τ.left_inv, hτinvlast] at h2
                have hval := congrArg Fin.val h2
                dsimp [Fin.castSucc, Fin.last] at hval
                omega
              have hlt := (τ.toFun i.castSucc).2
              have hv : (τ.toFun i.castSucc).1 ≠ n := fun hv => hne (Fin.ext hv)
              omega⟩
          invFun := fun i =>
            ⟨(τ.invFun i.castSucc).1, by
              have hne : τ.invFun i.castSucc ≠ Fin.last n := by
                intro heq
                have h2 := congrArg τ.toFun heq
                rw [τ.right_inv, hτlast] at h2
                have hval := congrArg Fin.val h2
                dsimp [Fin.castSucc, Fin.last] at hval
                omega
              have hlt := (τ.invFun i.castSucc).2
              have hv : (τ.invFun i.castSucc).1 ≠ n := fun hv => hne (Fin.ext hv)
              omega⟩
          left_inv := fun i => by
            apply Fin.ext; dsimp only
            have heq : (⟨(τ.toFun i.castSucc).1, _⟩ : Fin (n + 1)) = τ.toFun i.castSucc :=
              Fin.ext rfl
            change (τ.invFun (⟨(τ.toFun i.castSucc).1, _⟩ : Fin (n + 1))).1 = i.1
            rw [heq, τ.left_inv]; rfl
          right_inv := fun i => by
            apply Fin.ext; dsimp only
            have heq : (⟨(τ.invFun i.castSucc).1, _⟩ : Fin (n + 1)) = τ.invFun i.castSucc :=
              Fin.ext rfl
            change (τ.toFun (⟨(τ.invFun i.castSucc).1, _⟩ : Fin (n + 1))).1 = i.1
            rw [heq, τ.right_inv]; rfl }
      have hτ_eq : τ = permSum τ0 (permId 1) := by
        apply perm_ext; intro x
        dsimp [permSum, permId]
        by_cases hlt : x.1 < n
        · simp only [hlt, ↓reduceDIte]
          apply Fin.ext; dsimp [τ0, Fin.castSucc]
        · simp only [hlt, ↓reduceDIte]
          apply Fin.ext; dsimp only
          have hx : x = Fin.last n := Fin.ext (by dsimp [Fin.last]; omega)
          rw [hx, hτlast]; dsimp [Fin.last]; omega
      -- Lift P to Perm n via permSum _ (permId 1)
      have hPτ0 : P (permSum τ0 (permId 1)) := by
        apply ih (fun π => P (permSum π (permId 1)))
        · have hid1 : permSum (permId n) (permId 1) = permId (n + 1) := by
            apply perm_ext; intro x
            dsimp [permSum, permId]
            by_cases hlt : x.1 < n
            · simp only [hlt, ↓reduceDIte]
            · simp only [hlt, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
          rw [hid1]; exact hid
        · intro π1 π2 h1 h2
          have hcm : permSum (permComp π1 π2) (permId 1) =
                     permComp (permSum π1 (permId 1)) (permSum π2 (permId 1)) := by
            apply perm_ext; intro x
            dsimp [permSum, permComp, permId]
            by_cases hlt : x.1 < n
            · simp only [hlt, ↓reduceDIte]
              have hlt2 : (π2.toFun ⟨x.1, hlt⟩).1 < n := (π2.toFun ⟨x.1, hlt⟩).2
              simp only [hlt2, ↓reduceDIte]
            · simp only [hlt, ↓reduceDIte]
              have hlt2 : ¬ (n + (x.1 - n) < n) := by omega
              simp only [hlt2, ↓reduceDIte]
              apply Fin.ext; dsimp only; omega
          rw [hcm]; exact hcomp _ _ h1 h2
        · intro i hi
          rw [permSum_adjSwap_left i hi]
          exact hswap i (by omega)
      have hPτ : P τ := by rw [hτ_eq]; exact hPτ0
      have hσ_eq : σ = permComp (permInv ρ) τ := by
        apply perm_ext; intro x
        dsimp [τ, permComp, permInv]
        rw [ρ.left_inv]
      rw [hσ_eq]
      exact hcomp (permInv ρ) τ hρi hPτ

-- ============================================================================
-- Section 3: Key Algebraic Identities for `iterRMap` and `adjSwap`
-- ============================================================================

/-- Product of `n + 1` copies of `A.unit` in `A(n + 1)_0`. -/
private def unitPow {R : CommRingData} (A : DgTCAData R) :
    ∀ (n : Nat), A.Carrier (n + 1) 0
  | 0 => A.unit
  | n + 1 => A.mul (unitPow A n) A.unit

private theorem iterRMap_eq_mul_unitPow {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    (n k : Nat) (a : A.Carrier 1 k) :
    reidx (by omega : (n + 1) + 1 = 1 + (n + 1)) rfl (iterRMap A (n + 1) k a) =
      A.mul a (unitPow A n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change reidx (by omega : (n + 1 + 1) + 1 = 1 + (n + 1 + 1)) rfl
          (A.mul (iterRMap A (n + 1) k a) A.unit) = A.mul a (A.mul (unitPow A n) A.unit)
      have h1 : A.mul (iterRMap A (n + 1) k a) A.unit =
                reidx (by omega : 1 + (n + 1) + 1 = (n + 1 + 1) + 1) rfl
                  (A.mul (reidx (by omega : (n + 1) + 1 = 1 + (n + 1)) rfl (iterRMap A (n + 1) k a)) A.unit) := by
        rw [reidx_mul_left, reidx_trans]
        rfl
      rw [h1, ih, reidx_trans]
      exact A_mul_assoc hA (by omega) (by omega) (by omega) a (unitPow A n) A.unit

/-- `boxPerm 1 1` fixes `A.mul A.unit A.unit`. -/
private theorem box11_fixes_unit_mul_unit {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A) :
    A.act (boxPerm 1 1) (A.mul A.unit A.unit) = A.mul A.unit A.unit := by
  have hc := A_mul_comm hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) A.unit A.unit
  rw [reidx_rfl, signPow_zero, A_one_smul hA (by omega)] at hc
  exact hc.symm

/-- `adjSwap (m + 2) m _` fixes `rMap (m + 1) k (rMap m k x)`. -/
private theorem adjSwap_fixes_rMap2 {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m k : Nat} (hm : 1 ≤ m) (x : A.Carrier m k) :
    A.act (adjSwap (m + 2) m (by omega)) (rMap A (m + 1) k (rMap A m k x)) =
      rMap A (m + 1) k (rMap A m k x) := by
  dsimp [rMap]
  have hassoc := A_mul_assoc hA hm (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) x A.unit A.unit
  rw [reidx_rfl] at hassoc
  rw [hassoc, ← permSum_id_box11 m, ← A_mul_act hA hm (by omega : 1 ≤ 2),
      A_act_id hA hm, box11_fixes_unit_mul_unit hA]

/-- `adjSwap (n + 1) i _` with `1 ≤ i` and `i + 1 < n + 1` fixes `iterRMap A n k a`. -/
private theorem adjSwap_ge1_fixes_iterRMap {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    (n k : Nat) (a : A.Carrier 1 k) (i : Nat) (hi1 : 1 ≤ i) (hi2 : i + 1 < n + 1) :
    A.act (adjSwap (n + 1) i hi2) (iterRMap A n k a) = iterRMap A n k a := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases htop : i + 1 = n + 1
      · have hi_eq : i = n := by omega
        subst hi_eq
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨m, rfl⟩
        exact adjSwap_fixes_rMap2 hA (by omega : 1 ≤ m + 1) (iterRMap A m k a)
      · have hi2' : i + 1 < n + 1 := by omega
        dsimp [iterRMap, rMap]
        rw [← permSum_adjSwap_left (m := n + 1) (n := 1) i hi2',
            ← A_mul_act hA (by omega : 1 ≤ n + 1) (by omega : 1 ≤ 1),
            ih hi2', A_act_id hA (by omega : 1 ≤ 1)]

/-- `adjSwap (n + 1) 0 _` fixes `A.act (boxPerm 1 n) (reidx ... (iterRMap A n k a))` for `n ≥ 2`. -/
private theorem adjSwap_0_fixes_box_iterRMap {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    (m k : Nat) (a : A.Carrier 1 k) :
    A.act (adjSwap (1 + (m + 2)) 0 (by omega))
      (A.act (boxPerm 1 (m + 2))
        (reidx (by omega : (m + 2) + 1 = 1 + (m + 2)) rfl (iterRMap A (m + 2) k a))) =
    A.act (boxPerm 1 (m + 2))
      (reidx (by omega : (m + 2) + 1 = 1 + (m + 2)) rfl (iterRMap A (m + 2) k a)) := by
  rw [iterRMap_eq_mul_unitPow hA (m + 1) k a]
  have hc := A_mul_comm hA (by omega : 1 ≤ 1) (by omega : 1 ≤ m + 2) a (unitPow A (m + 1))
  have hmul0 : k * 0 = 0 := Nat.mul_zero k
  rw [hmul0, signPow_zero, A_one_smul hA (by omega : 1 ≤ 1 + (m + 2))] at hc
  have hcomm_eq :
      A.act (boxPerm 1 (m + 2)) (A.mul a (unitPow A (m + 1))) =
      reidx (Nat.add_comm (m + 2) 1) (Nat.add_comm 0 k) (A.mul (unitPow A (m + 1)) a) := hc.symm
  -- Rewrite unitPow (m + 1) as (unit * unit) * ... so adjSwap 0 hits (unit * unit)
  have hup : ∀ t : Nat,
      A.act (adjSwap (t + 2) 0 (by omega)) (unitPow A (t + 1)) = unitPow A (t + 1) := by
    intro t
    induction t with
    | zero =>
        have hbox : adjSwap 2 0 (by omega) = boxPerm 1 1 := by
          have h := permSum_box11_id 0
          have h0 : permSum (boxPerm 1 1) (permId 0) = boxPerm 1 1 := by
            apply perm_ext; intro x
            dsimp [permSum, permId]
            have hlt : x.1 < 2 := x.2
            simp only [hlt, ↓reduceDIte]
          rw [h0] at h; exact h.symm
        rw [hbox]; exact box11_fixes_unit_mul_unit hA
    | succ t iht =>
        change A.act (adjSwap ((t + 2) + 1) 0 (by omega)) (A.mul (unitPow A (t + 1)) A.unit) =
               A.mul (unitPow A (t + 1)) A.unit
        rw [← permSum_adjSwap_left (m := t + 2) (n := 1) 0 (by omega),
            ← A_mul_act hA (by omega : 1 ≤ t + 2) (by omega : 1 ≤ 1), iht, A_act_id hA (by omega : 1 ≤ 1)]
  have hact_reidx :
      A.act (adjSwap (1 + (m + 2)) 0 (by omega))
        (reidx (Nat.add_comm (m + 2) 1) (Nat.add_comm 0 k) (A.mul (unitPow A (m + 1)) a)) =
      reidx (Nat.add_comm (m + 2) 1) (Nat.add_comm 0 k)
        (A.act (adjSwap ((m + 2) + 1) 0 (by omega)) (A.mul (unitPow A (m + 1)) a)) := by
    have hperm : ∀ (n1 n2 k1 k2 : Nat) (hn : n1 = n2) (hk : k1 = k2)
        (h1 : 0 + 1 < n1) (h2 : 0 + 1 < n2) (z : A.Carrier n1 k1),
        A.act (adjSwap n2 0 h2) (reidx hn hk z) =
        reidx hn hk (A.act (adjSwap n1 0 h1) z) := by
      intro n1 n2 k1 k2 hn hk h1 h2 z
      subst hn; subst hk; rfl
    exact hperm ((m + 2) + 1) (1 + (m + 2)) (0 + k) (k + 0) (Nat.add_comm (m + 2) 1) (Nat.add_comm 0 k)
      (by omega) (by omega) (A.mul (unitPow A (m + 1)) a)
  rw [hcomm_eq, hact_reidx]
  congr 1
  rw [← permSum_adjSwap_left (m := m + 2) (n := 1) 0 (by omega),
      ← A_mul_act hA (by omega : 1 ≤ m + 2) (by omega : 1 ≤ 1),
      hup m, A_act_id hA (by omega : 1 ≤ 1)]

-- ============================================================================
-- Section 4: Part (1) — Trivial hTCA from Commutative R-Algebra
-- ============================================================================

private theorem trivHTCA_isStrong_and_isHTCA (R : CommRingData) (C : CommAlgOps R)
    (hC : IsCommAlg C) :
    IsHTCA (trivHTCA R C) ∧ IsStrongHTCA (trivHTCA R C) (fun _ _ x => x) := by
  have hDg : IsDgTCA (trivHTCA R C) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k _ a b c; cases k with | zero => exact hC.1 a b c | succ _ => rfl
    · intro n k _ a; cases k with | zero => exact hC.2.1 a | succ _ => rfl
    · intro n k _ a; cases k with | zero => exact hC.2.2.1 a | succ _ => rfl
    · intro n k _ a b; cases k with | zero => exact hC.2.2.2.1 a b | succ _ => rfl
    · intro n k _ a; cases k with | zero => exact hC.2.2.2.2.1 a | succ _ => rfl
    · intro n k _ r a b; cases k with | zero => exact hC.2.2.2.2.2.1 r a b | succ _ => rfl
    · intro n k _ r s a; cases k with | zero => exact hC.2.2.2.2.2.2.1 r s a | succ _ => rfl
    · intro n k _ r s a; cases k with | zero => exact hC.2.2.2.2.2.2.2.1 r s a | succ _ => rfl
    · intro n k _ a; cases k with | zero => exact hC.2.2.2.2.2.2.2.2.1 a | succ _ => rfl
    · intro n k _ a b; cases k with | zero => exact (hC.2.1 C.zero).symm | succ _ => rfl
    · intro n k _ r a
      cases k with
      | zero =>
          dsimp [trivHTCA]
          have h1 : C.add (C.smul r C.zero) (C.smul r C.zero) = C.add (C.smul r C.zero) C.zero := by
            rw [← hC.2.2.2.2.2.1, hC.2.2.1, hC.2.2.1]
          have h2 := congrArg (C.add (C.neg (C.smul r C.zero))) h1
          rw [← hC.1, ← hC.1, hC.2.2.2.2.1, hC.2.1, hC.2.1] at h2
          exact h2.symm
      | succ _ => rfl
    · intro n k _ a; cases k with | zero => rfl | succ _ => rfl
    · intro n k _ a; rfl
    · intro n k _ σ τ a; rfl
    · intro n k _ σ a b; rfl
    · intro n k _ σ r a; rfl
    · intro n k _ σ a; rfl
    · intro m n p q _ _ a1 a2 b
      cases p with
      | zero =>
          cases q with
          | zero =>
              change C.mul (C.add a1 a2) b = C.add (C.mul a1 b) (C.mul a2 b)
              rw [hC.2.2.2.2.2.2.2.2.2.2.2.2.1 (C.add a1 a2) b, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b a1 a2,
                  hC.2.2.2.2.2.2.2.2.2.2.2.2.1 b a1, hC.2.2.2.2.2.2.2.2.2.2.2.2.1 b a2]
          | succ _ => rfl
      | succ _ => cases q <;> rfl
    · intro m n p q _ _ r a b
      cases p with
      | zero =>
          cases q with
          | zero => exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r a b
          | succ _ => rfl
      | succ _ => cases q <;> rfl
    · intro m n p q _ _ a b1 b2
      cases p with
      | zero =>
          cases q with
          | zero => exact hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b1 b2
          | succ _ => rfl
      | succ _ => cases q <;> rfl
    · intro m n p q _ _ r a b
      cases p with
      | zero =>
          cases q with
          | zero =>
              dsimp [trivHTCA]
              rw [hC.2.2.2.2.2.2.2.2.2.2.2.2.1 a (C.smul r b),
                  hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r b a,
                  hC.2.2.2.2.2.2.2.2.2.2.2.2.1 b a]
          | succ _ => rfl
      | succ _ => cases q <;> rfl
    · intro m n q _ _ a b
      cases q with
      | zero =>
          change C.zero = C.mul a C.zero
          have h1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.add (C.mul a C.zero) C.zero := by
            rw [← hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a C.zero C.zero, hC.2.2.1 C.zero, hC.2.2.1 (C.mul a C.zero)]
          have h2 := congrArg (C.add (C.neg (C.mul a C.zero))) h1
          rw [← hC.1, ← hC.1, hC.2.2.2.2.1, hC.2.1, hC.2.1] at h2
          exact h2.symm
      | succ _ => rfl
    · intro m n p _ _ a b
      cases p with
      | zero =>
          change C.zero = C.mul C.zero b
          rw [hC.2.2.2.2.2.2.2.2.2.2.2.2.1 C.zero b]
          have h1 : C.add (C.mul b C.zero) (C.mul b C.zero) = C.add (C.mul b C.zero) C.zero := by
            rw [← hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b C.zero C.zero, hC.2.2.1 C.zero, hC.2.2.1 (C.mul b C.zero)]
          have h2 := congrArg (C.add (C.neg (C.mul b C.zero))) h1
          rw [← hC.1, ← hC.1, hC.2.2.2.2.1, hC.2.1, hC.2.1] at h2
          exact h2.symm
      | succ _ => rfl
    · intro m n p q _ _ a b; cases q <;> rfl
    · intro m n p q _ _ σ τ a b; rfl
    · intro m n l p q r _ _ _ a b c
      cases p with
      | zero =>
          cases q with
          | zero =>
              cases r with
              | zero =>
                  have hre : ∀ (n1 n2 : Nat) (hn : n1 = n2) (x : (trivHTCA R C).Carrier n1 0),
                      reidx hn rfl x = x := by intro n1 n2 hn x; subst hn; rfl
                  exact (hre (m + n + l) (m + (n + l)) (Nat.add_assoc m n l) _).trans
                    (hC.2.2.2.2.2.2.2.2.2.1 a b c)
              | succ _ => rfl
          | succ _ => cases r <;> rfl
      | succ _ => cases q <;> cases r <;> rfl
    · intro m n p q _ _ a b
      cases p with
      | zero =>
          cases q with
          | zero =>
              have hre : ∀ (n1 n2 : Nat) (hn : n1 = n2) (x : (trivHTCA R C).Carrier n1 0),
                  reidx hn rfl x = x := by intro n1 n2 hn x; subst hn; rfl
              refine (hre (n + m) (m + n) (Nat.add_comm n m) _).trans ?_
              change C.mul b a = C.smul (signPow R (0 * 0)) (C.mul a b)
              rw [signPow_zero, hC.2.2.2.2.2.2.2.2.1]
              exact hC.2.2.2.2.2.2.2.2.2.2.2.2.1 b a
          | succ _ => rfl
      | succ _ => cases q <;> rfl
  have hrMap_id : ∀ n k (x : (trivHTCA R C).Carrier n k), rMap (trivHTCA R C) n k x = x := by
    intro n k x
    cases k with
    | zero => exact hC.2.2.2.2.2.2.2.2.2.2.2.1 x
    | succ _ => rfl
  constructor
  · refine ⟨hDg, fun n _ k => ⟨?_, ?_⟩⟩
    · intro x _ hbd
      rw [hrMap_id] at hbd
      exact hbd
    · intro y _
      have hy' : IsCycle (trivHTCA R C) (n := n) (k := k) y := by
        cases k with
        | zero => trivial
        | succ k' => cases k' <;> rfl
      refine ⟨y, hy', ⟨(trivHTCA R C).zero (n + 1) (k + 1), ?_⟩⟩
      cases k with
      | zero =>
          change C.zero = C.add (C.mul y C.one) (C.neg y)
          rw [hC.2.2.2.2.2.2.2.2.2.2.2.1 y, hC.2.2.2.1 y (C.neg y), hC.2.2.2.2.1 y]
      | succ _ => rfl
  · refine ⟨hDg, fun n _ => ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · intro k a b; rfl
    · intro k r a; rfl
    · intro k a; rfl
    · refine ⟨fun k _ => (trivHTCA R C).zero n (k + 1), ?_, ?_, ?_, ?_⟩
      · intro k a b; cases k <;> rfl
      · intro k r a; cases k <;> rfl
      · intro x
        change C.add (C.mul x C.one) (C.neg x) = C.zero
        rw [hC.2.2.2.2.2.2.2.2.2.2.2.1 x, hC.2.2.2.1 x (C.neg x), hC.2.2.2.2.1 x]
      · intro k x; rfl
    · refine ⟨fun k _ => (trivHTCA R C).zero (n + 1) (k + 1), ?_, ?_, ?_, ?_⟩
      · intro k a b; cases k <;> rfl
      · intro k r a; cases k <;> rfl
      · intro x
        change C.add (C.mul x C.one) (C.neg x) = C.zero
        rw [hC.2.2.2.2.2.2.2.2.2.2.2.1 x, hC.2.2.2.1 x (C.neg x), hC.2.2.2.2.1 x]
      · intro k x; rfl

-- ============================================================================
-- Section 5: Part (2) — Dan Petersen's Vanishing-Differential Rigidity Claim
-- ============================================================================

private theorem vanishing_diff_rigidity {R : CommRingData} (A : DgTCAData R)
    (hHTCA : IsHTCA A)
    (hd0 : ∀ n k, 1 ≤ n → ∀ x : A.Carrier n (k + 1), A.d x = A.zero n k) :
    (∀ n k, 1 ≤ n → ∀ (σ : Perm n) (a : A.Carrier n k), A.act σ a = a) ∧
    ∃ (mul1 : A.Carrier 1 0 → A.Carrier 1 0 → A.Carrier 1 0),
      (∀ a b, rMap A 1 0 (mul1 a b) = A.mul a b) ∧
      IsCommAlg ⟨A.Carrier 1 0, A.zero 1 0, A.unit, A.add, A.neg, A.smul, mul1⟩ ∧
      (∀ n, IsBijective (iterRMap A n 0)) ∧
      (∀ m n (a b : A.Carrier 1 0),
        reidx (by omega : m + 1 + (n + 1) = (m + n + 1) + 1) rfl
          (A.mul (iterRMap A m 0 a) (iterRMap A n 0 b)) =
          iterRMap A (m + n + 1) 0 (mul1 a b)) := by
  have hA : IsDgTCA A := hHTCA.1
  -- When d = 0, every element is a cycle, and IsBoundary x ↔ x = zero
  have hcyc : ∀ {n k : Nat}, 1 ≤ n → ∀ (x : A.Carrier n k), IsCycle A x := by
    intro n k hn x
    cases k with
    | zero => trivial
    | succ j => exact hd0 n j hn x
  have hbd_zero : ∀ {n k : Nat}, 1 ≤ n → ∀ {x : A.Carrier n k}, IsBoundary A x → x = A.zero n k := by
    intro n k hn x ⟨y, hy⟩
    rw [← hy, hd0 n k hn y]
  -- Every rMap A n k is bijective
  have hrBij : ∀ n k, 1 ≤ n → IsBijective (rMap A n k) := by
    intro n k hn
    constructor
    · intro x y hxy
      have hdiff : rMap A n k (A.add x (A.neg y)) = A.zero (n + 1) k := by
        dsimp [rMap]
        rw [A_mul_add_left hA hn (by omega), A_mul_neg_left hA hn (by omega)]
        change A.add (rMap A n k x) (A.neg (rMap A n k y)) = A.zero (n + 1) k
        rw [hxy, A_add_neg_cancel hA (by omega)]
      have hbd : IsBoundary A (rMap A n k (A.add x (A.neg y))) :=
        ⟨A.zero (n + 1) (k + 1), by rw [hd0 (n + 1) k (by omega), hdiff]⟩
      have hbd0 := (hHTCA.2 n hn k).1 (A.add x (A.neg y)) (hcyc hn _) hbd
      exact A_sub_eq_zero hA hn (hbd_zero hn hbd0)
    · intro y
      rcases (hHTCA.2 n hn k).2 y (hcyc (by omega) y) with ⟨x, _, hhom⟩
      exact ⟨x, A_sub_eq_zero hA (by omega) (hbd_zero (by omega) hhom)⟩
  -- Iterated rMap is bijective for all n, k
  have hiterBij : ∀ n k, IsBijective (iterRMap A n k) := by
    intro n k
    induction n with
    | zero => exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
    | succ n ih =>
        constructor
        · intro x y hxy
          exact ih.1 _ _ ((hrBij (n + 1) k (by omega)).1 _ _ hxy)
        · intro y
          rcases (hrBij (n + 1) k (by omega)).2 y with ⟨z, hz⟩
          rcases ih.2 z with ⟨x, hx⟩
          exact ⟨x, by dsimp [iterRMap]; rw [hx, hz]⟩
  -- S_n acts strictly trivially on A(n)_k for all n >= 1
  have htriv : ∀ n k, 1 ≤ n → ∀ (σ : Perm n) (a : A.Carrier n k), A.act σ a = a := by
    intro n k hn
    -- First handle n >= 3
    have hge3 : ∀ m (σ : Perm (m + 3)) (a : A.Carrier (m + 3) k), A.act σ a = a := by
      intro m σ
      apply perm_ind_adjSwap (m + 3) (fun π => ∀ a : A.Carrier (m + 3) k, A.act π a = a)
      · intro a; exact A_act_id hA (by omega) a
      · intro π1 π2 h1 h2 a; rw [A_act_comp hA (by omega), h2, h1]
      · intro i hi a
        by_cases hi0 : i = 0
        · subst hi0
          have hre_a : a = reidx (by omega : 1 + (m + 2) = m + 3) rfl
              (reidx (by omega : m + 3 = 1 + (m + 2)) rfl a) := by rw [reidx_trans, reidx_rfl]
          let a0 := reidx (by omega : m + 3 = 1 + (m + 2)) rfl a
          let a' := A.act (permInv (boxPerm 1 (m + 2))) a0
          let a'' := reidx (by omega : 1 + (m + 2) = (m + 2) + 1) rfl a'
          rcases (hiterBij (m + 2) k).2 a'' with ⟨x, hx⟩
          have ha0_eq :
              a0 = A.act (boxPerm 1 (m + 2))
                    (reidx (by omega : (m + 2) + 1 = 1 + (m + 2)) rfl (iterRMap A (m + 2) k x)) := by
            rw [hx]
            dsimp [a'']
            rw [reidx_trans, reidx_rfl]
            dsimp [a']
            rw [← A_act_comp hA (by omega), permComp_inv_right, A_act_id hA (by omega)]
          have hfix := adjSwap_0_fixes_box_iterRMap hA m k x
          rw [← ha0_eq] at hfix
          have hswap_eq : adjSwap (m + 3) 0 hi =
              reidxPerm (by omega : 1 + (m + 2) = m + 3) (adjSwap (1 + (m + 2)) 0 (by omega)) := by
            have hgen : ∀ (n1 n2 : Nat) (hn : n1 = n2) (h1 : 0 + 1 < n1) (h2 : 0 + 1 < n2),
                adjSwap n2 0 h2 = reidxPerm hn (adjSwap n1 0 h1) := by
              intro n1 n2 hn h1 h2; subst hn; rfl
            exact hgen (1 + (m + 2)) (m + 3) (by omega) (by omega) hi
          rw [hre_a, hswap_eq, ← reidx_act_perm, hfix]
        · rcases (hiterBij (m + 2) k).2 a with ⟨x, hx⟩
          rw [← hx]
          exact adjSwap_ge1_fixes_iterRMap hA (m + 2) k x i (by omega) hi
    -- Now case split on n = 1, 2, or >= 3
    match n with
    | 0 => omega
    | 1 =>
        intro σ a
        have heq : σ = permId 1 := perm_ext (fun i => by apply Fin.ext; omega)
        rw [heq]; exact A_act_id hA (by omega) a
    | 2 =>
        intro σ a
        apply (hrBij 2 k (by omega)).1
        dsimp [rMap]
        have h1 : A.mul (A.act σ a) A.unit = A.act (permSum σ (permId 1)) (A.mul a A.unit) := by
          have h := A_mul_act hA (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) σ (permId 1) a A.unit
          rw [A_act_id hA (by omega)] at h
          exact h
        rw [h1]
        exact hge3 0 (permSum (m := 2) (n := 1) σ (permId 1)) (A.mul a A.unit)
    | m + 3 => exact hge3 m
  -- Construct mul1 via Classical.choose from bijectivity of rMap A 1 0
  let mul1 : A.Carrier 1 0 → A.Carrier 1 0 → A.Carrier 1 0 :=
    fun a b => Classical.choose ((hrBij 1 0 (by omega)).2 (A.mul a b))
  have hmul1_spec : ∀ a b, rMap A 1 0 (mul1 a b) = A.mul a b :=
    fun a b => Classical.choose_spec ((hrBij 1 0 (by omega)).2 (A.mul a b))
  have hmul1_inj : ∀ x y, rMap A 1 0 x = rMap A 1 0 y → x = y := (hrBij 1 0 (by omega)).1
  have hcomm1 : ∀ a b, mul1 a b = mul1 b a := by
    intro a b
    apply hmul1_inj
    rw [hmul1_spec, hmul1_spec]
    have hc := A_mul_comm hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) a b
    rw [reidx_rfl, signPow_zero, A_one_smul hA (by omega), htriv 2 0 (by omega)] at hc
    exact hc.symm
  have hmul_one : ∀ a, mul1 a A.unit = a := by
    intro a
    apply hmul1_inj
    rw [hmul1_spec]; rfl
  have hone_mul : ∀ a, mul1 A.unit a = a := by
    intro a; rw [hcomm1, hmul_one]
  have hassoc1 : ∀ a b c, mul1 (mul1 a b) c = mul1 a (mul1 b c) := by
    intro a b c
    apply (hrBij 1 0 (by omega)).1
    apply (hrBij 2 0 (by omega)).1
    -- Both sides equal A.mul (A.mul a b) c = A.mul a (A.mul b c) in A(3)_0!
    have hL : rMap A 2 0 (rMap A 1 0 (mul1 (mul1 a b) c)) = A.mul (A.mul a b) c := by
      rw [hmul1_spec]
      dsimp [rMap]
      -- A.mul (A.mul (mul1 a b) c) unit = A.mul (mul1 a b) (A.mul c unit)
      -- Wait: swap c and unit in the second factor using trivial S_2-action!
      have h1 := A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (mul1 a b) c A.unit
      rw [reidx_rfl] at h1
      have hcu : A.mul c A.unit = A.mul A.unit c := by
        have hc := A_mul_comm hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) c A.unit
        rw [reidx_rfl, signPow_zero, A_one_smul hA (by omega), htriv 2 0 (by omega)] at hc
        exact hc.symm
      rw [h1, hcu, ← A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1),
          reidx_rfl]
      change A.mul (rMap A 1 0 (mul1 a b)) c = A.mul (A.mul a b) c
      rw [hmul1_spec]
    have hR : rMap A 2 0 (rMap A 1 0 (mul1 a (mul1 b c))) = A.mul a (A.mul b c) := by
      rw [hmul1_spec]
      dsimp [rMap]
      have h1 := A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) a (mul1 b c) A.unit
      rw [reidx_rfl] at h1
      rw [h1]
      change A.mul a (rMap A 1 0 (mul1 b c)) = A.mul a (A.mul b c)
      rw [hmul1_spec]
    rw [hL, hR]
    have ha := A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) a b c
    rw [reidx_rfl] at ha
    exact ha
  have hdistrib : ∀ a b c, mul1 a (A.add b c) = A.add (mul1 a b) (mul1 a c) := by
    intro a b c
    apply hmul1_inj
    rw [hmul1_spec]
    change A.mul a (A.add b c) = A.mul (A.add (mul1 a b) (mul1 a c)) A.unit
    rw [A_mul_add_left hA (by omega) (by omega)]
    change A.mul a (A.add b c) = A.add (rMap A 1 0 (mul1 a b)) (rMap A 1 0 (mul1 a c))
    rw [hmul1_spec, hmul1_spec, A_mul_add_right hA (by omega) (by omega)]
  have hsmul_mul : ∀ r a b, mul1 (A.smul r a) b = A.smul r (mul1 a b) := by
    intro r a b
    apply hmul1_inj
    rw [hmul1_spec]
    change A.mul (A.smul r a) b = A.mul (A.smul r (mul1 a b)) A.unit
    rw [A_mul_smul_left hA (by omega) (by omega), A_mul_smul_left hA (by omega) (by omega)]
    exact congrArg (A.smul r) (hmul1_spec a b).symm
  -- Intertwining property: A.mul (iterRMap m a) (iterRMap n b) = iterRMap (m + n + 1) (mul1 a b)
  have hinter : ∀ m n (a b : A.Carrier 1 0),
      reidx (by omega : m + 1 + (n + 1) = (m + n + 1) + 1) rfl
        (A.mul (iterRMap A m 0 a) (iterRMap A n 0 b)) =
        iterRMap A (m + n + 1) 0 (mul1 a b) := by
    intro m n
    induction n with
    | zero =>
        intro a b
        induction m with
        | zero =>
            rw [reidx_rfl]
            exact (hmul1_spec a b).symm
        | succ m ihm =>
            dsimp [iterRMap, rMap]
            -- A.mul (A.mul (iterRMap m a) unit) b = A.mul (iterRMap m a) (A.mul unit b) = A.mul (iterRMap m a) (A.mul b unit) = A.mul (A.mul (iterRMap m a) b) unit
            have h1 := A_mul_assoc hA (by omega : 1 ≤ m + 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (iterRMap A m 0 a) A.unit b
            have hub : A.mul A.unit b = A.mul b A.unit := by
              have hc := A_mul_comm hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) A.unit b
              rw [reidx_rfl, signPow_zero, A_one_smul hA (by omega), htriv 2 0 (by omega)] at hc
              exact hc.symm
            have h2 := A_mul_assoc hA (by omega : 1 ≤ m + 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (iterRMap A m 0 a) b A.unit
            have h3 : reidx (by omega : m + 1 + 1 + 1 = (m + 0 + 1) + 1 + 1) rfl
                        (A.mul (A.mul (iterRMap A m 0 a) A.unit) b) =
                      A.mul (reidx (by omega : m + 1 + 1 = (m + 0 + 1) + 1) rfl
                              (A.mul (iterRMap A m 0 a) b)) A.unit := by
              rw [reidx_rfl] at h1 h2
              rw [h1, hub, ← h2]
              rw [reidx_mul_left]
            dsimp only [iterRMap] at ihm
            rw [h3, ihm]; rfl
    | succ n ihn =>
        intro a b
        dsimp [iterRMap, rMap]
        have h1 := A_mul_assoc hA (by omega : 1 ≤ m + 1) (by omega : 1 ≤ n + 1) (by omega : 1 ≤ 1)
          (iterRMap A m 0 a) (iterRMap A n 0 b) A.unit
        have h2 : reidx (by omega : m + 1 + (n + 1 + 1) = (m + (n + 1) + 1) + 1) rfl
                    (A.mul (iterRMap A m 0 a) (A.mul (iterRMap A n 0 b) A.unit)) =
                  A.mul (reidx (by omega : m + 1 + (n + 1) = (m + n + 1) + 1) rfl
                          (A.mul (iterRMap A m 0 a) (iterRMap A n 0 b))) A.unit := by
          rw [← h1, reidx_trans, reidx_mul_left]
        rw [h2, ihn a b]; rfl
  refine ⟨htriv, mul1, hmul1_spec, ?_, fun n => hiterBij n 0, hinter⟩
  exact ⟨A_add_assoc hA (by omega), A_zero_add hA (by omega), A_add_zero hA (by omega),
         A_add_comm hA (by omega), A_neg_add_cancel hA (by omega),
         A_smul_add hA (by omega), A_add_smul hA (by omega), A_smul_assoc hA (by omega),
         A_one_smul hA (by omega), hassoc1, hone_mul, hmul_one, hcomm1, hdistrib, hsmul_mul⟩

-- ============================================================================
-- Section 6: Part (3) — Homological S_n-Triviality and Strict Graded-Commutativity
-- ============================================================================

private theorem isHomologous_refl {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (x : A.Carrier n k) : IsHomologous A x x :=
  ⟨A.zero n (k + 1), by rw [A_d_zero hA hn, A_add_neg_cancel hA hn]⟩

private theorem isHomologous_symm {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) {x y : A.Carrier n k}
    (h : IsHomologous A x y) : IsHomologous A y x := by
  rcases h with ⟨z, hz⟩
  refine ⟨A.neg z, ?_⟩
  rw [A_d_neg hA hn, hz, A_neg_add hA hn, A_neg_neg hA hn, A_add_comm hA hn]

private theorem isHomologous_trans {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) {x y z : A.Carrier n k}
    (h1 : IsHomologous A x y) (h2 : IsHomologous A y z) : IsHomologous A x z := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  refine ⟨A.add u v, ?_⟩
  rw [A_d_add hA hn, hu, hv]
  calc A.add (A.add x (A.neg y)) (A.add y (A.neg z))
      = A.add x (A.add (A.add (A.neg y) y) (A.neg z)) := by
          rw [A_add_assoc hA hn, ← A_add_assoc hA hn (A.neg y) y (A.neg z)]
    _ = A.add x (A.neg z) := by rw [A_neg_add_cancel hA hn, A_zero_add hA hn]

private theorem isHomologous_smul {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (r : R.Carrier) {x y : A.Carrier n k}
    (h : IsHomologous A x y) : IsHomologous A (A.smul r x) (A.smul r y) := by
  rcases h with ⟨z, hz⟩
  refine ⟨A.smul r z, ?_⟩
  rw [A_d_smul hA hn, hz, A_smul_add hA hn, A_smul_neg hA hn]

private theorem isHomologous_act {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (σ : Perm n) {x y : A.Carrier n k}
    (h : IsHomologous A x y) : IsHomologous A (A.act σ x) (A.act σ y) := by
  rcases h with ⟨z, hz⟩
  refine ⟨A.act σ z, ?_⟩
  rw [A_d_act hA hn, hz, A_act_add hA hn, A_act_neg hA hn]

private theorem isCycle_add {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) {x y : A.Carrier n k}
    (hx : IsCycle A x) (hy : IsCycle A y) : IsCycle A (A.add x y) := by
  cases k with
  | zero => trivial
  | succ j => dsimp [IsCycle] at hx hy ⊢; rw [A_d_add hA hn, hx, hy, A_add_zero hA hn]

private theorem isCycle_neg {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) {x : A.Carrier n k}
    (hx : IsCycle A x) : IsCycle A (A.neg x) := by
  cases k with
  | zero => trivial
  | succ j => dsimp [IsCycle] at hx ⊢; rw [A_d_neg hA hn, hx, A_neg_zero hA hn]

private theorem isCycle_smul {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (r : R.Carrier) {x : A.Carrier n k}
    (hx : IsCycle A x) : IsCycle A (A.smul r x) := by
  cases k with
  | zero => trivial
  | succ j => dsimp [IsCycle] at hx ⊢; rw [A_d_smul hA hn, hx, A_smul_zero hA hn]

private theorem isCycle_act {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n k : Nat} (hn : 1 ≤ n) (σ : Perm n) {x : A.Carrier n k}
    (hx : IsCycle A x) : IsCycle A (A.act σ x) := by
  cases k with
  | zero => trivial
  | succ j => dsimp [IsCycle] at hx ⊢; rw [A_d_act hA hn, hx, A_act_zero hA hn]

private theorem isCycle_mul {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) {a : A.Carrier m p} {b : A.Carrier n q}
    (ha : IsCycle A a) (hb : IsCycle A b) : IsCycle A (A.mul a b) := by
  cases p with
  | zero =>
      cases q with
      | zero => trivial
      | succ q =>
          have h1 := A_mul_d_zero_succ hA hm hn a b
          dsimp [IsCycle] at hb
          rw [hb, A_mul_zero_right hA hm hn, reidx_zero] at h1
          have h2 : A.d (k := 0 + q) (A.mul (p := 0) (q := q + 1) a b) = A.zero (m + n) (0 + q) := by
            have h3 := congrArg (reidx rfl (Nat.zero_add q).symm) h1
            rw [reidx_zero] at h3
            rw [← h3, ← reidx_d rfl (Nat.zero_add q).symm]
            congr 1
            rw [reidx_trans, reidx_rfl]
          exact h2
  | succ p =>
      cases q with
      | zero =>
          have h1 := A_mul_d_succ_zero hA hm hn a b
          dsimp [IsCycle] at ha
          rw [ha, A_mul_zero_left hA hm hn] at h1
          exact h1
      | succ q =>
          have h1 := A_mul_d_succ_succ hA hm hn a b
          dsimp [IsCycle] at ha hb
          rw [ha, hb, A_mul_zero_left hA hm hn, A_mul_zero_right hA hm hn,
              reidx_zero, A_smul_zero hA (by omega), A_add_zero hA (by omega)] at h1
          exact h1

private theorem isBoundary_mul_left {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) {a : A.Carrier m p} {b : A.Carrier n q}
    (ha : IsBoundary A a) (hb : IsCycle A b) : IsBoundary A (A.mul a b) := by
  rcases ha with ⟨u, hu⟩
  cases q with
  | zero =>
      refine ⟨A.mul (p := p + 1) (q := 0) u b, ?_⟩
      have h1 := A_mul_d_succ_zero hA hm hn u b
      rw [reidx_rfl, hu] at h1
      exact h1
  | succ q =>
      refine ⟨reidx rfl (by omega : (p + 1) + (q + 1) = (p + (q + 1)) + 1) (A.mul (p := p + 1) (q := q + 1) u b), ?_⟩
      have h1 := A_mul_d_succ_succ hA hm hn u b
      dsimp [IsCycle] at hb
      rw [hu, hb, A_mul_zero_right hA hm hn, A_smul_zero hA (by omega),
          A_add_zero hA (by omega)] at h1
      have h2 := congrArg (reidx rfl (by omega : (p + 1) + q = p + (q + 1))) h1
      rw [reidx_trans, reidx_rfl, ← reidx_d rfl (by omega : (p + 1) + q = p + (q + 1))] at h2
      exact h2

private theorem isBoundary_mul_right {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) {a : A.Carrier m p} {b : A.Carrier n q}
    (ha : IsCycle A a) (hb : IsBoundary A b) : IsBoundary A (A.mul a b) := by
  rcases hb with ⟨v, hv⟩
  cases p with
  | zero =>
      refine ⟨A.mul (p := 0) (q := q + 1) a v, ?_⟩
      have h1 := A_mul_d_zero_succ hA hm hn a v
      rw [hv] at h1
      have h2 := congrArg (reidx rfl (Nat.zero_add q).symm) h1
      rw [reidx_trans, reidx_rfl] at h2
      rw [← h2, ← reidx_d rfl (Nat.zero_add q).symm]
      congr 1
      rw [reidx_trans, reidx_rfl]
  | succ p =>
      refine ⟨A.smul (signPow R (p + 1)) (A.mul (p := p + 1) (q := q + 1) a v), ?_⟩
      rw [A_d_smul hA (by omega)]
      have h1 := A_mul_d_succ_succ hA hm hn a v
      dsimp [IsCycle] at ha
      rw [reidx_rfl, ha, hv, A_mul_zero_left hA hm hn, reidx_zero, A_zero_add hA (by omega)] at h1
      rw [h1, ← A_smul_assoc hA (by omega), signPow_mul_self, A_one_smul hA (by omega)]

private theorem isHomologous_mul_left {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) {a1 a2 : A.Carrier m p} {b : A.Carrier n q}
    (h : IsHomologous A a1 a2) (hb : IsCycle A b) :
    IsHomologous A (A.mul a1 b) (A.mul a2 b) := by
  have heq : A.add (A.mul a1 b) (A.neg (A.mul a2 b)) = A.mul (A.add a1 (A.neg a2)) b := by
    rw [A_mul_add_left hA hm hn, A_mul_neg_left hA hm hn]
  rw [IsHomologous, heq]
  exact isBoundary_mul_left hA hm hn h hb

private theorem isHomologous_mul_right {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {m n p q : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) {a : A.Carrier m p} {b1 b2 : A.Carrier n q}
    (ha : IsCycle A a) (h : IsHomologous A b1 b2) :
    IsHomologous A (A.mul a b1) (A.mul a b2) := by
  have heq : A.add (A.mul a b1) (A.neg (A.mul a b2)) = A.mul a (A.add b1 (A.neg b2)) := by
    rw [A_mul_add_right hA hm hn, A_mul_neg_right hA hm hn]
  rw [IsHomologous, heq]
  exact isBoundary_mul_right hA hm hn ha h

private theorem rMap_isHomologous_cancel {R : CommRingData} {A : DgTCAData R} (hHTCA : IsHTCA A)
    {n k : Nat} (hn : 1 ≤ n) {x y : A.Carrier n k}
    (hx : IsCycle A x) (hy : IsCycle A y)
    (h : IsHomologous A (rMap A n k x) (rMap A n k y)) : IsHomologous A x y := by
  have hA := hHTCA.1
  apply (hHTCA.2 n hn k).1 (A.add x (A.neg y)) (isCycle_add hA hn hx (isCycle_neg hA hn hy))
  dsimp [rMap]
  rw [A_mul_add_left hA hn (by omega), A_mul_neg_left hA hn (by omega)]
  exact h

private theorem iterRMap_surj_hom {R : CommRingData} {A : DgTCAData R} (hHTCA : IsHTCA A)
    (n k : Nat) (y : A.Carrier (n + 1) k) (hy : IsCycle A y) :
    ∃ x : A.Carrier 1 k, IsCycle A x ∧ IsHomologous A (iterRMap A n k x) y := by
  have hA := hHTCA.1
  induction n with
  | zero => exact ⟨y, hy, isHomologous_refl hA (by omega) y⟩
  | succ n ih =>
      rcases (hHTCA.2 (n + 1) (by omega) k).2 y hy with ⟨z, hz, hzy⟩
      rcases ih z hz with ⟨x, hx, hxz⟩
      refine ⟨x, hx, isHomologous_trans hA (by omega) ?_ hzy⟩
      exact isHomologous_mul_left hA (by omega) (by omega) hxz trivial

private theorem homological_strict_graded_comm {R : CommRingData} (A : DgTCAData R)
    (hHTCA : IsHTCA A) :
    (∀ n k, 1 ≤ n → ∀ (σ : Perm n) (z : A.Carrier n k),
      IsCycle A z → IsHomologous A (A.act σ z) z) ∧
    (∀ p q (a : A.Carrier 1 p) (b : A.Carrier 1 q),
      IsCycle A a → IsCycle A b →
      ∃ ab : A.Carrier 1 (p + q),
        IsCycle A ab ∧ IsHomologous A (rMap A 1 (p + q) ab) (A.mul a b)) ∧
    (∀ p (a : A.Carrier 1 p),
      IsCycle A a →
      IsHomologous A (reidx rfl (Nat.zero_add p) (A.mul A.unit a)) (rMap A 1 p a)) ∧
    (∀ p q (a : A.Carrier 1 p) (b : A.Carrier 1 q)
      (ab : A.Carrier 1 (p + q)) (ba : A.Carrier 1 (q + p)),
      IsCycle A a → IsCycle A b → IsCycle A ab → IsCycle A ba →
      IsHomologous A (rMap A 1 (p + q) ab) (A.mul a b) →
      IsHomologous A (rMap A 1 (q + p) ba) (A.mul b a) →
      IsHomologous A (reidx rfl (Nat.add_comm q p) ba) (A.smul (signPow R (p * q)) ab)) ∧
    (∀ p q r (a : A.Carrier 1 p) (b : A.Carrier 1 q) (c : A.Carrier 1 r)
      (ab : A.Carrier 1 (p + q)) (bc : A.Carrier 1 (q + r))
      (ab_c : A.Carrier 1 ((p + q) + r)) (a_bc : A.Carrier 1 (p + (q + r))),
      IsCycle A a → IsCycle A b → IsCycle A c →
      IsCycle A ab → IsCycle A bc → IsCycle A ab_c → IsCycle A a_bc →
      IsHomologous A (rMap A 1 (p + q) ab) (A.mul a b) →
      IsHomologous A (rMap A 1 (q + r) bc) (A.mul b c) →
      IsHomologous A (rMap A 1 ((p + q) + r) ab_c) (A.mul ab c) →
      IsHomologous A (rMap A 1 (p + (q + r)) a_bc) (A.mul a bc) →
      IsHomologous A (reidx rfl (Nat.add_assoc p q r) ab_c) a_bc) := by
  have hA := hHTCA.1
  -- (3a) S_n acts trivially on H_*(A(n))
  have hhom_triv : ∀ n k, 1 ≤ n → ∀ (σ : Perm n) (z : A.Carrier n k),
      IsCycle A z → IsHomologous A (A.act σ z) z := by
    intro n k hn
    have hge3 : ∀ m (σ : Perm (m + 3)) (z : A.Carrier (m + 3) k),
        IsCycle A z → IsHomologous A (A.act σ z) z := by
      intro m σ
      apply perm_ind_adjSwap (m + 3)
        (fun π => ∀ z : A.Carrier (m + 3) k, IsCycle A z → IsHomologous A (A.act π z) z)
      · intro z _; rw [A_act_id hA (by omega)]; exact isHomologous_refl hA (by omega) z
      · intro π1 π2 h1 h2 z hz
        rw [A_act_comp hA (by omega)]
        exact isHomologous_trans hA (by omega)
          (isHomologous_act hA (by omega) π1 (h2 z hz)) (h1 z hz)
      · intro i hi z hz
        by_cases hi0 : i = 0
        · subst hi0
          let z0 := reidx (by omega : m + 3 = 1 + (m + 2)) rfl z
          have hz0 : IsCycle A z0 := reidx_isCycle _ _ hz
          let z' := A.act (permInv (boxPerm 1 (m + 2))) z0
          have hz' : IsCycle A z' := isCycle_act hA (by omega) _ hz0
          let z'' := reidx (by omega : 1 + (m + 2) = (m + 2) + 1) rfl z'
          have hz'' : IsCycle A z'' := reidx_isCycle _ _ hz'
          rcases iterRMap_surj_hom hHTCA (m + 2) k z'' hz'' with ⟨x, _, hxz⟩
          have hbox_hom :
              IsHomologous A
                (A.act (boxPerm 1 (m + 2))
                  (reidx (by omega : (m + 2) + 1 = 1 + (m + 2)) rfl (iterRMap A (m + 2) k x))) z0 := by
            have h1 := isHomologous_act hA (by omega) (boxPerm 1 (m + 2))
              (reidx_isHomologous (by omega : (m + 2) + 1 = 1 + (m + 2)) rfl hxz)
            dsimp [z''] at h1
            rw [reidx_trans, reidx_rfl] at h1
            dsimp [z'] at h1
            rw [← A_act_comp hA (by omega), permComp_inv_right, A_act_id hA (by omega)] at h1
            exact h1
          have hfix := adjSwap_0_fixes_box_iterRMap hA m k x
          have hstep1 := isHomologous_act hA (by omega) (adjSwap (1 + (m + 2)) 0 (by omega))
            (isHomologous_symm hA (by omega) hbox_hom)
          rw [hfix] at hstep1
          have hhom0 := isHomologous_trans hA (by omega) hstep1 hbox_hom
          have hhom1 := reidx_isHomologous (by omega : 1 + (m + 2) = m + 3) rfl hhom0
          have hswap_eq : adjSwap (m + 3) 0 hi =
              reidxPerm (by omega : 1 + (m + 2) = m + 3) (adjSwap (1 + (m + 2)) 0 (by omega)) := by
            have hgen : ∀ (n1 n2 : Nat) (hn : n1 = n2) (h1 : 0 + 1 < n1) (h2 : 0 + 1 < n2),
                adjSwap n2 0 h2 = reidxPerm hn (adjSwap n1 0 h1) := by
              intro n1 n2 hn h1 h2; subst hn; rfl
            exact hgen (1 + (m + 2)) (m + 3) (by omega) (by omega) hi
          rw [reidx_act_perm, ← hswap_eq] at hhom1
          dsimp [z0] at hhom1
          rw [reidx_trans, reidx_rfl] at hhom1
          exact hhom1
        · rcases iterRMap_surj_hom hHTCA (m + 2) k z hz with ⟨x, _, hxz⟩
          have hstep1 := isHomologous_act hA (by omega) (adjSwap (m + 3) i hi)
            (isHomologous_symm hA (by omega) hxz)
          rw [adjSwap_ge1_fixes_iterRMap hA (m + 2) k x i (by omega) hi] at hstep1
          exact isHomologous_trans hA (by omega) hstep1 hxz
    match n with
    | 0 => omega
    | 1 =>
        intro σ z _
        have heq : σ = permId 1 := perm_ext (fun i => by apply Fin.ext; omega)
        rw [heq, A_act_id hA (by omega)]
        exact isHomologous_refl hA (by omega) z
    | 2 =>
        intro σ z hz
        apply rMap_isHomologous_cancel hHTCA (by omega : 1 ≤ 2) (isCycle_act hA (by omega) σ hz) hz
        dsimp [rMap]
        have h1 : A.mul (A.act σ z) A.unit = A.act (permSum σ (permId 1)) (A.mul z A.unit) := by
          have h := A_mul_act hA (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) σ (permId 1) z A.unit
          rw [A_act_id hA (by omega)] at h
          exact h
        rw [h1]
        exact hge3 0 (permSum (m := 2) (n := 1) σ (permId 1)) (A.mul z A.unit) (isCycle_mul hA (by omega) (by omega) hz trivial)
    | m + 3 => exact hge3 m
  refine ⟨hhom_triv, ?_, ?_, ?_, ?_⟩
  -- (3b) Existence of product cycle
  · intro p q a b ha hb
    exact (hHTCA.2 1 (by omega) (p + q)).2 (A.mul a b) (isCycle_mul hA (by omega) (by omega) ha hb)
  -- (3c) Homological left unitality
  · intro p a ha
    have hc := A_mul_comm hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) a A.unit
    have hp0 : p * 0 = 0 := Nat.mul_zero p
    rw [hp0, signPow_zero, A_one_smul hA (by omega)] at hc
    have hre : reidx rfl (Nat.zero_add p) (A.mul A.unit a) = A.act (boxPerm 1 1) (rMap A 1 p a) := hc
    rw [hre]
    exact hhom_triv 2 p (by omega) (boxPerm 1 1) (rMap A 1 p a)
      (isCycle_mul hA (by omega) (by omega) ha trivial)
  -- (3d) Homological graded-commutativity
  · intro p q a b ab ba ha hb hab hba h1 h2
    apply rMap_isHomologous_cancel hHTCA (by omega : 1 ≤ 1)
      (reidx_isCycle rfl (Nat.add_comm q p) hba) (isCycle_smul hA (by omega) _ hab)
    have hL : rMap A 1 (p + q) (reidx rfl (Nat.add_comm q p) ba) =
              reidx rfl (Nat.add_comm q p) (rMap A 1 (q + p) ba) := by
      dsimp [rMap]; rw [reidx_mul_left]
    have hR : rMap A 1 (p + q) (A.smul (signPow R (p * q)) ab) =
              A.smul (signPow R (p * q)) (rMap A 1 (p + q) ab) :=
      A_mul_smul_left hA (by omega) (by omega) _ ab A.unit
    rw [hL, hR]
    have hstep1 := reidx_isHomologous rfl (Nat.add_comm q p) h2
    have hcomm := A_mul_comm hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) a b
    have hstep2 : IsHomologous A (A.smul (signPow R (p * q)) (A.act (boxPerm 1 1) (A.mul a b)))
                                 (A.smul (signPow R (p * q)) (A.mul a b)) :=
      isHomologous_smul hA (by omega) _
        (hhom_triv 2 (p + q) (by omega) (boxPerm 1 1) (A.mul a b)
          (isCycle_mul hA (by omega) (by omega) ha hb))
    have hstep3 := isHomologous_smul hA (by omega) (signPow R (p * q))
      (isHomologous_symm hA (by omega) h1)
    rw [hcomm] at hstep1
    exact isHomologous_trans hA (by omega) hstep1 (isHomologous_trans hA (by omega) hstep2 hstep3)
  -- (3e) Homological associativity
  · intro p q r a b c ab bc ab_c a_bc ha hb hc hab hbc hab_c ha_bc h1 h2 h3 h4
    apply rMap_isHomologous_cancel hHTCA (by omega : 1 ≤ 1)
      (reidx_isCycle rfl (Nat.add_assoc p q r) hab_c) ha_bc
    apply rMap_isHomologous_cancel hHTCA (by omega : 1 ≤ 2)
      (isCycle_mul hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (reidx_isCycle rfl (Nat.add_assoc p q r) hab_c) (b := A.unit) trivial)
      (isCycle_mul hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) ha_bc (b := A.unit) trivial)
    -- Left side: rMap 2 (rMap 1 (reidx ab_c)) ~ reidx (A.mul (A.mul a b) c)
    have hL1 : rMap A 2 (p + (q + r)) (rMap A 1 (p + (q + r)) (reidx rfl (Nat.add_assoc p q r) ab_c)) =
               reidx rfl (Nat.add_assoc p q r) (rMap A 2 ((p + q) + r) (rMap A 1 ((p + q) + r) ab_c)) := by
      dsimp [rMap]; rw [reidx_mul_left, reidx_mul_left]
    have hL2 : IsHomologous A (rMap A 2 ((p + q) + r) (rMap A 1 ((p + q) + r) ab_c))
                              (A.mul (A.mul a b) c) := by
      have s1 := isHomologous_mul_left hA (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) h3 (b := A.unit) trivial
      have ha1 := A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) ab c A.unit
      rw [reidx_rfl] at ha1
      -- A.mul c unit ~ reidx (A.mul unit c)
      have hcu_comm := A_mul_comm hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) c A.unit
      have hr0 : r * 0 = 0 := Nat.mul_zero r
      rw [hr0, signPow_zero, A_one_smul hA (by omega)] at hcu_comm
      have hcu : IsHomologous A (A.mul c A.unit) (reidx rfl (Nat.zero_add r) (A.mul A.unit c)) := by
        rw [hcu_comm]
        exact isHomologous_symm hA (by omega)
          (hhom_triv 2 r (by omega) (boxPerm 1 1) (A.mul c A.unit)
            (isCycle_mul hA (by omega) (by omega) hc trivial))
      have s2 := isHomologous_mul_right hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) hab hcu
      have ha2 : A.mul ab (reidx rfl (Nat.zero_add r) (A.mul A.unit c)) = A.mul (rMap A 1 (p + q) ab) c := by
        rw [reidx_mul_right, ← A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)]
        rw [reidx_trans, reidx_rfl]; rfl
      rw [ha2] at s2
      have s3 := isHomologous_mul_left hA (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) h1 hc
      dsimp [rMap] at s1
      rw [ha1] at s1
      exact isHomologous_trans hA (by omega) s1 (isHomologous_trans hA (by omega) s2 s3)
    -- Right side: rMap 2 (rMap 1 a_bc) ~ A.mul a (A.mul b c)
    have hR2 : IsHomologous A (rMap A 2 (p + (q + r)) (rMap A 1 (p + (q + r)) a_bc))
                              (A.mul (m := 1) (n := 2) a (A.mul b c)) := by
      have s1 := isHomologous_mul_left hA (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) h4 (b := A.unit) trivial
      have ha1 := A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) a bc A.unit
      rw [reidx_rfl] at ha1
      dsimp [rMap] at s1
      rw [ha1] at s1
      have s2 := isHomologous_mul_right hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) ha h2
      exact isHomologous_trans hA (by omega) s1 s2
    change IsHomologous A
      (rMap A 2 (p + (q + r)) (rMap A 1 (p + (q + r)) (reidx rfl (Nat.add_assoc p q r) ab_c)))
      (rMap A 2 (p + (q + r)) (rMap A 1 (p + (q + r)) a_bc))
    rw [hL1]
    have hL2' := reidx_isHomologous rfl (Nat.add_assoc p q r) hL2
    rw [A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) a b c] at hL2'
    exact isHomologous_trans hA (by omega) hL2' (isHomologous_symm hA (by omega) hR2)

-- ============================================================================
-- Section 7: Part (4) — Chain-Level S_n-Homotopy Triviality & Homotopy Algebra
-- ============================================================================

private theorem chainHomotopy_refl {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n1 n2 : Nat} (hn2 : 1 ≤ n2) (f : ∀ k, A.Carrier n1 k → A.Carrier n2 k) :
    ChainHomotopy A n1 n2 f f := by
  refine ⟨fun k _ => A.zero n2 (k + 1), ?_, ?_, ?_, ?_⟩
  · intro k _ _; exact (A_add_zero hA hn2 _).symm
  · intro k r _; exact (A_smul_zero hA hn2 r).symm
  · intro x; rw [A_d_zero hA hn2, A_add_neg_cancel hA hn2]
  · intro k x; rw [A_d_zero hA hn2, A_add_zero hA hn2, A_add_neg_cancel hA hn2]

private theorem chainHomotopy_symm {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n1 n2 : Nat} (hn2 : 1 ≤ n2) {f g : ∀ k, A.Carrier n1 k → A.Carrier n2 k}
    (H : ChainHomotopy A n1 n2 f g) : ChainHomotopy A n1 n2 g f := by
  rcases H with ⟨h, hadd, hsmul, h0, hs⟩
  refine ⟨fun k x => A.neg (h k x), ?_, ?_, ?_, ?_⟩
  · intro k a b; dsimp only; rw [hadd, A_neg_add hA hn2]
  · intro k r a; dsimp only; rw [hsmul, A_smul_neg hA hn2]
  · intro x; dsimp only; rw [A_d_neg hA hn2, ← h0, A_neg_add hA hn2, A_neg_neg hA hn2, A_add_comm hA hn2]
  · intro k x; dsimp only
    rw [A_d_neg hA hn2, ← A_neg_add hA hn2, ← hs, A_neg_add hA hn2, A_neg_neg hA hn2, A_add_comm hA hn2]

private theorem chainHomotopy_trans {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n1 n2 : Nat} (hn2 : 1 ≤ n2) {f g u : ∀ k, A.Carrier n1 k → A.Carrier n2 k}
    (H1 : ChainHomotopy A n1 n2 f g) (H2 : ChainHomotopy A n1 n2 g u) :
    ChainHomotopy A n1 n2 f u := by
  rcases H1 with ⟨h1, h1a, h1s, h10, h1k⟩
  rcases H2 with ⟨h2, h2a, h2s, h20, h2k⟩
  have htel : ∀ k (x y z : A.Carrier n2 k),
      A.add (A.add x (A.neg y)) (A.add y (A.neg z)) = A.add x (A.neg z) := by
    intro k x y z
    rw [A_add_assoc hA hn2, ← A_add_assoc hA hn2 (A.neg y) y (A.neg z),
        A_neg_add_cancel hA hn2, A_zero_add hA hn2]
  refine ⟨fun k x => A.add (h1 k x) (h2 k x), ?_, ?_, ?_, ?_⟩
  · intro k a b; dsimp only
    rw [h1a, h2a, A_add_assoc hA hn2, A_add_assoc hA hn2]; congr 1
    rw [← A_add_assoc hA hn2 (h1 k b), A_add_comm hA hn2 (h1 k b) (h2 k a), A_add_assoc hA hn2]
  · intro k r a; dsimp only; rw [h1s, h2s, A_smul_add hA hn2]
  · intro x; dsimp only; rw [A_d_add hA hn2, ← h10, ← h20, htel]
  · intro k x; dsimp only
    rw [A_d_add hA hn2, A_add_assoc hA hn2,
        ← A_add_assoc hA hn2 (A.d (h2 (k + 1) x)),
        A_add_comm hA hn2 (A.d (h2 (k + 1) x)) (h1 k (A.d x)),
        A_add_assoc hA hn2, ← A_add_assoc hA hn2 (A.d (h1 (k + 1) x)),
        ← h1k, ← h2k, htel]

private theorem chainHomotopy_comp_left {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n1 n2 n3 : Nat} (hn2 : 1 ≤ n2) (hn3 : 1 ≤ n3)
    (u : ∀ k, A.Carrier n2 k → A.Carrier n3 k) (hu : IsChainMap A n2 n3 u)
    {f g : ∀ k, A.Carrier n1 k → A.Carrier n2 k}
    (H : ChainHomotopy A n1 n2 f g) :
    ChainHomotopy A n1 n3 (fun k x => u k (f k x)) (fun k x => u k (g k x)) := by
  have huneg : ∀ k x, u k (A.neg x) = A.neg (u k x) := by
    intro k x
    apply A_neg_unique hA hn3
    rw [← hu.1, A_add_neg_cancel hA hn2]
    have h0 : u k (A.zero n2 k) = A.zero n3 k := by
      apply A_add_left_cancel hA hn3 (a := u k (A.zero n2 k))
      rw [← hu.1, A_add_zero hA hn2, A_add_zero hA hn3]
    exact h0
  rcases H with ⟨h, ha, hs, h0, hk⟩
  refine ⟨fun k x => u (k + 1) (h k x), ?_, ?_, ?_, ?_⟩
  · intro k a b; dsimp only; rw [ha, hu.1]
  · intro k r a; dsimp only; rw [hs, hu.2.1]
  · intro x; dsimp only; rw [← hu.2.2, ← h0, hu.1, huneg]
  · intro k x; dsimp only; rw [← hu.2.2, ← hu.1, ← hk, hu.1, huneg]

private theorem chainHomotopy_comp_right {R : CommRingData} {A : DgTCAData R}
    {n1 n2 n3 : Nat}
    {f g : ∀ k, A.Carrier n2 k → A.Carrier n3 k}
    (H : ChainHomotopy A n2 n3 f g)
    (v : ∀ k, A.Carrier n1 k → A.Carrier n2 k) (hv : IsChainMap A n1 n2 v) :
    ChainHomotopy A n1 n3 (fun k x => f k (v k x)) (fun k x => g k (v k x)) := by
  rcases H with ⟨h, ha, hs, h0, hk⟩
  refine ⟨fun k x => h k (v k x), ?_, ?_, ?_, ?_⟩
  · intro k a b; dsimp only; rw [hv.1, ha]
  · intro k r a; dsimp only; rw [hv.2.1, hs]
  · intro x; exact h0 (v 0 x)
  · intro k x; dsimp only; rw [hv.2.2]; exact hk k (v (k + 1) x)

private theorem isChainMap_rMap {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n : Nat} (hn : 1 ≤ n) : IsChainMap A n (n + 1) (rMap A n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k a b; exact A_mul_add_left hA hn (by omega) a b A.unit
  · intro k r a; exact A_mul_smul_left hA hn (by omega) r a A.unit
  · intro k a
    dsimp [rMap]
    have h := A_mul_d_succ_zero hA hn (by omega) a A.unit
    rw [reidx_rfl] at h
    exact h.symm

private theorem isChainMap_act {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n : Nat} (hn : 1 ≤ n) (σ : Perm n) : IsChainMap A n n (fun _ x => A.act σ x) :=
  ⟨fun _ a b => A_act_add hA hn σ a b,
   fun _ r a => A_act_smul hA hn σ r a,
   fun _ a => (A_d_act hA hn σ a).symm⟩

private theorem isChainMap_comp {R : CommRingData} {A : DgTCAData R}
    {n1 n2 n3 : Nat} {f : ∀ k, A.Carrier n2 k → A.Carrier n3 k}
    {g : ∀ k, A.Carrier n1 k → A.Carrier n2 k}
    (hf : IsChainMap A n2 n3 f) (hg : IsChainMap A n1 n2 g) :
    IsChainMap A n1 n3 (fun k x => f k (g k x)) :=
  ⟨fun k a b => by dsimp only; rw [hg.1, hf.1],
   fun k r a => by dsimp only; rw [hg.2.1, hf.2.1],
   fun k a => by dsimp only; rw [hg.2.2, hf.2.2]⟩


private theorem iterRMap_chainHomotopyEquiv {R : CommRingData} {A : DgTCAData R}
    {s : ∀ n k, A.Carrier (n + 1) k → A.Carrier n k} (hS : IsStrongHTCA A s) (n : Nat) :
    ∃ t : ∀ k, A.Carrier (n + 1) k → A.Carrier 1 k,
      IsChainMap A (n + 1) 1 t ∧
      ChainHomotopy A (n + 1) (n + 1) (fun k y => iterRMap A n k (t k y)) (fun _ y => y) := by
  have hA := hS.1
  induction n with
  | zero =>
      exact ⟨fun _ x => x, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩,
             chainHomotopy_refl hA (by omega) _⟩
  | succ n ih =>
      rcases ih with ⟨t, ht, hHt⟩
      rcases hS.2 (n + 1) (by omega) with ⟨hs, _, hHr⟩
      refine ⟨fun k y => t k (s (n + 1) k y), isChainMap_comp ht hs, ?_⟩
      have h1 := chainHomotopy_comp_left hA (by omega : 1 ≤ n + 1) (by omega : 1 ≤ n + 2)
        (rMap A (n + 1)) (isChainMap_rMap hA (by omega))
        (chainHomotopy_comp_right hHt (s (n + 1)) hs)
      exact chainHomotopy_trans hA (by omega) h1 hHr

/-- Key trick: if a chain map `u : A(n) → A(n)` fixes every element of `im(f)` and `f ∘ t ≃ id`,
    then `u ≃ id`! -/
private theorem chainHomotopy_id_of_fixes_image {R : CommRingData} {A : DgTCAData R} (hA : IsDgTCA A)
    {n m : Nat} (hn : 1 ≤ n)
    (u : ∀ k, A.Carrier n k → A.Carrier n k) (hu : IsChainMap A n n u)
    (f : ∀ k, A.Carrier m k → A.Carrier n k)
    (t : ∀ k, A.Carrier n k → A.Carrier m k)
    (hfix : ∀ k (x : A.Carrier m k), u k (f k x) = f k x)
    (Hft : ChainHomotopy A n n (fun k y => f k (t k y)) (fun _ y => y)) :
    ChainHomotopy A n n u (fun _ y => y) := by
  have h1 := chainHomotopy_comp_left hA hn hn u hu (chainHomotopy_symm hA hn Hft)
  -- h1 : u ≃ u ∘ f ∘ t
  have heq : (fun k y => u k (f k (t k y))) = (fun k y => f k (t k y)) :=
    funext (fun k => funext (fun y => hfix k (t k y)))
  rw [heq] at h1
  exact chainHomotopy_trans hA hn h1 Hft

private theorem strong_hTCA_theorems {R : CommRingData} (A : DgTCAData R)
    (s : ∀ n k, A.Carrier (n + 1) k → A.Carrier n k) (hS : IsStrongHTCA A s) :
    (∀ n, 1 ≤ n → ∀ (σ : Perm n),
      ChainHomotopy A n n (fun _ x => A.act σ x) (fun _ x => x)) ∧
    ChainHomotopy A 1 1 (fun p a => s 1 p (A.mul a A.unit)) (fun _ a => a) ∧
    ChainHomotopy A 1 1
      (fun p a => reidx rfl (Nat.zero_add p) (s 1 (0 + p) (A.mul A.unit a)))
      (fun _ a => a) ∧
    (∀ (b : A.Carrier 1 0),
      ChainHomotopy A 1 1
        (fun p a => reidx rfl (Nat.zero_add p) (s 1 (0 + p) (A.mul b a)))
        (fun p a => s 1 p (A.mul a b))) ∧
    (∀ (b c : A.Carrier 1 0),
      ChainHomotopy A 1 1
        (fun p a => s 1 p (A.mul (s 1 p (A.mul a b)) c))
        (fun p a => s 1 p (A.mul a (s 1 0 (A.mul b c))))) := by
  have hA := hS.1
  -- (4a) Chain-level S_n-homotopy triviality
  have hact_htpy : ∀ n, 1 ≤ n → ∀ (σ : Perm n),
      ChainHomotopy A n n (fun _ x => A.act σ x) (fun _ x => x) := by
    intro n hn
    have hge3 : ∀ m (σ : Perm (m + 3)),
        ChainHomotopy A (m + 3) (m + 3) (fun _ x => A.act σ x) (fun _ x => x) := by
      intro m σ
      rcases iterRMap_chainHomotopyEquiv hS (m + 2) with ⟨t, ht, hHt⟩
      apply perm_ind_adjSwap (m + 3)
        (fun π => ChainHomotopy A (m + 3) (m + 3) (fun _ x => A.act π x) (fun _ x => x))
      · have heq : (fun k (x : A.Carrier (m + 3) k) => A.act (permId (m + 3)) x) = (fun _ x => x) :=
          funext (fun _ => funext (fun x => A_act_id hA (by omega) x))
        rw [heq]; exact chainHomotopy_refl hA (by omega) _
      · intro π1 π2 h1 h2
        have heq : (fun k (x : A.Carrier (m + 3) k) => A.act (permComp π1 π2) x) =
                   (fun k (x : A.Carrier (m + 3) k) => A.act π1 (A.act π2 x)) :=
          funext (fun _ => funext (fun x => A_act_comp hA (by omega) π1 π2 x))
        rw [heq]
        exact chainHomotopy_trans hA (by omega)
          (chainHomotopy_comp_left hA (by omega) (by omega) (fun _ x => A.act π1 x) (isChainMap_act hA (by omega) π1) h2)
          h1
      · intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          let re1 : ∀ k, A.Carrier (m + 3) k → A.Carrier (1 + (m + 2)) k :=
            fun _ z => reidx (by omega : m + 3 = 1 + (m + 2)) rfl z
          let re2 : ∀ k, A.Carrier (1 + (m + 2)) k → A.Carrier (m + 3) k :=
            fun _ z => reidx (by omega : 1 + (m + 2) = m + 3) rfl z
          have hre1_cm : IsChainMap A (m + 3) (1 + (m + 2)) re1 :=
            ⟨fun _ a b => reidx_add _ _ a b, fun _ r a => reidx_smul _ _ r a, fun _ a => (reidx_d _ _ a).symm⟩
          have hre2_cm : IsChainMap A (1 + (m + 2)) (m + 3) re2 :=
            ⟨fun _ a b => reidx_add _ _ a b, fun _ r a => reidx_smul _ _ r a, fun _ a => (reidx_d _ _ a).symm⟩
          let f0 : ∀ k, A.Carrier 1 k → A.Carrier (m + 3) k :=
            fun k x => re2 k (A.act (boxPerm 1 (m + 2)) (re1 k (iterRMap A (m + 2) k x)))
          let t0 : ∀ k, A.Carrier (m + 3) k → A.Carrier 1 k :=
            fun k y => t k (re2 k (A.act (permInv (boxPerm 1 (m + 2))) (re1 k y)))
          have hH0 : ChainHomotopy A (m + 3) (m + 3) (fun k y => f0 k (t0 k y)) (fun _ y => y) := by
            let uL : ∀ k, A.Carrier (m + 3) k → A.Carrier (m + 3) k :=
              fun k z => re2 k (A.act (boxPerm 1 (m + 2)) (re1 k z))
            let uR : ∀ k, A.Carrier (m + 3) k → A.Carrier (m + 3) k :=
              fun k y => re2 k (A.act (permInv (boxPerm 1 (m + 2))) (re1 k y))
            have huL : IsChainMap A (m + 3) (m + 3) uL :=
              isChainMap_comp hre2_cm (isChainMap_comp (isChainMap_act hA (by omega) (boxPerm 1 (m + 2))) hre1_cm)
            have huR : IsChainMap A (m + 3) (m + 3) uR :=
              isChainMap_comp hre2_cm (isChainMap_comp (isChainMap_act hA (by omega) (permInv (boxPerm 1 (m + 2)))) hre1_cm)
            have h1 := chainHomotopy_comp_left hA (by omega : 1 ≤ m + 3) (by omega : 1 ≤ m + 3) uL huL
              (chainHomotopy_comp_right hHt uR huR)
            have hR : (fun k y => uL k (uR k y)) = (fun _ y => y) :=
              funext (fun _ => funext (fun y => by
                dsimp [uL, uR, re1, re2]
                rw [reidx_trans, reidx_rfl, ← A_act_comp hA (by omega), permComp_inv_right,
                    A_act_id hA (by omega), reidx_trans, reidx_rfl]))
            rw [hR] at h1
            exact h1
          have hfix0 : ∀ k x, A.act (adjSwap (m + 3) 0 hi) (f0 k x) = f0 k x := by
            intro k x
            dsimp [f0, re1, re2]
            have hswap_eq : adjSwap (m + 3) 0 hi =
                reidxPerm (by omega : 1 + (m + 2) = m + 3) (adjSwap (1 + (m + 2)) 0 (by omega)) := by
              have hgen : ∀ (n1 n2 : Nat) (hn : n1 = n2) (h1 : 0 + 1 < n1) (h2 : 0 + 1 < n2),
                  adjSwap n2 0 h2 = reidxPerm hn (adjSwap n1 0 h1) := by
                intro n1 n2 hn h1 h2; subst hn; rfl
              exact hgen (1 + (m + 2)) (m + 3) (by omega) (by omega) hi
            rw [hswap_eq, ← reidx_act_perm, adjSwap_0_fixes_box_iterRMap hA m k x]
          exact chainHomotopy_id_of_fixes_image hA (by omega)
            (fun _ x => A.act (adjSwap (m + 3) 0 hi) x) (isChainMap_act hA (by omega) _)
            f0 t0 hfix0 hH0
        · exact chainHomotopy_id_of_fixes_image hA (by omega)
            (fun _ x => A.act (adjSwap (m + 3) i hi) x) (isChainMap_act hA (by omega) _)
            (iterRMap A (m + 2)) t
            (fun k x => adjSwap_ge1_fixes_iterRMap hA (m + 2) k x i (by omega) hi) hHt
    match n with
    | 0 => omega
    | 1 =>
        intro σ
        have heq : σ = permId 1 := perm_ext (fun i => by apply Fin.ext; omega)
        rw [heq]
        have hf : (fun k (x : A.Carrier 1 k) => A.act (permId 1) x) = (fun _ x => x) :=
          funext (fun _ => funext (fun x => A_act_id hA (by omega) x))
        rw [hf]; exact chainHomotopy_refl hA (by omega) _
    | 2 =>
        intro σ
        rcases hS.2 2 (by omega) with ⟨hs2, hsr2, _⟩
        have h3 := hge3 0 (permSum (m := 2) (n := 1) σ (permId 1))
        have hstep1 := chainHomotopy_comp_right h3 (rMap A 2) (isChainMap_rMap hA (by omega))
        have heq : (fun k x => A.act (permSum σ (permId 1)) (rMap A 2 k x)) =
                   (fun k x => rMap A 2 k (A.act σ x)) :=
          funext (fun k => funext (fun x => by
            dsimp [rMap]
            have h := A_mul_act hA (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) σ (permId 1) x A.unit
            rw [A_act_id hA (by omega)] at h
            exact h.symm))
        rw [heq] at hstep1
        have hstep2 := chainHomotopy_comp_left hA (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) (s 2) hs2 hstep1
        have hleft := chainHomotopy_comp_right (chainHomotopy_symm hA (by omega) hsr2)
          (fun _ x => A.act σ x) (isChainMap_act hA (by omega) σ)
        exact chainHomotopy_trans hA (by omega) hleft
          (chainHomotopy_trans hA (by omega) hstep2 hsr2)
    | m + 3 => exact hge3 m
  rcases hS.2 1 (by omega) with ⟨hs1, hsr1, hrs1⟩
  rcases hS.2 2 (by omega) with ⟨hs2, hsr2, _⟩
  -- Helper: right and left multiplication by a 0-cycle b : A(1)_0 are chain maps
  have hmulR_cm : ∀ (m : Nat), 1 ≤ m → ∀ (b : A.Carrier 1 0),
      IsChainMap A m (m + 1) (fun p a => A.mul a b) := by
    intro m hm b
    refine ⟨fun _ a1 a2 => A_mul_add_left hA hm (by omega) a1 a2 b,
            fun _ r a => A_mul_smul_left hA hm (by omega) r a b,
            fun k a => ?_⟩
    have h := A_mul_d_succ_zero hA hm (by omega) a b
    rw [reidx_rfl] at h
    exact h.symm
  -- (4d) Homotopy commutativity for any b : A(1)_0
  have hcomm_htpy : ∀ (b : A.Carrier 1 0),
      ChainHomotopy A 1 1
        (fun p a => reidx rfl (Nat.zero_add p) (s 1 (0 + p) (A.mul b a)))
        (fun p a => s 1 p (A.mul a b)) := by
    intro b
    have hbox := hact_htpy 2 (by omega) (boxPerm 1 1)
    have h1 := chainHomotopy_comp_left hA (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) (s 1) hs1
      (chainHomotopy_comp_right hbox (fun p a => A.mul a b) (hmulR_cm 1 (by omega) b))
    have hL : (fun p a => s 1 p (A.act (boxPerm 1 1) (A.mul a b))) =
              (fun p a => reidx rfl (Nat.zero_add p) (s 1 (0 + p) (A.mul b a))) := by
      funext p a
      have hc := A_mul_comm hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) a b
      have hp0 : p * 0 = 0 := Nat.mul_zero p
      rw [hp0, signPow_zero, A_one_smul hA (by omega)] at hc
      rw [← hc]
      have hre : ∀ (k1 k2 : Nat) (hk : k1 = k2) (x : A.Carrier 2 k1),
          s 1 k2 (reidx rfl hk x) = reidx rfl hk (s 1 k1 x) := by
        intro k1 k2 hk x; subst hk; rfl
      exact hre (0 + p) p (Nat.zero_add p) (A.mul b a)
    rw [hL] at h1
    exact h1
  refine ⟨hact_htpy, hsr1, ?_, hcomm_htpy, ?_⟩
  -- (4c) Homotopy left unitality
  · exact chainHomotopy_trans hA (by omega) (hcomm_htpy A.unit) hsr1
  -- (4e) Homotopy associativity for any b, c : A(1)_0
  · intro b c
    -- Show rMap 2 ∘ rMap 1 ∘ LHS ≃ rMap 2 ∘ rMap 1 ∘ RHS in A(3), then cancel via s 1 ∘ s 2!
    let fL : ∀ p, A.Carrier 1 p → A.Carrier 1 p := fun p a => s 1 p (A.mul (s 1 p (A.mul a b)) c)
    let fR : ∀ p, A.Carrier 1 p → A.Carrier 1 p := fun p a => s 1 p (A.mul a (s 1 0 (A.mul b c)))
    have hfL_cm : IsChainMap A 1 1 fL :=
      isChainMap_comp hs1 (isChainMap_comp (hmulR_cm 1 (by omega) c)
        (isChainMap_comp hs1 (hmulR_cm 1 (by omega) b)))
    have hfR_cm : IsChainMap A 1 1 fR :=
      isChainMap_comp hs1 (hmulR_cm 1 (by omega) (s 1 0 (A.mul b c)))
    -- Step 1: rMap 2 (rMap 1 (fL a)) ≃ A.mul (A.mul a b) c
    have hL_to_3 : ChainHomotopy A 1 3
        (fun p a => rMap A 2 p (rMap A 1 p (fL p a)))
        (fun p a => A.mul (A.mul a b) c) := by
      -- rMap 2 (rMap 1 (s 1 (A.mul (s 1 (a*b)) c))) ≃ rMap 2 (A.mul (s 1 (a*b)) c)
      have s1 := chainHomotopy_comp_left hA (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) (rMap A 2) (isChainMap_rMap hA (by omega))
        (chainHomotopy_comp_right hrs1 (fun p a => A.mul (s 1 p (A.mul a b)) c)
          (isChainMap_comp (hmulR_cm 1 (by omega) c) (isChainMap_comp hs1 (hmulR_cm 1 (by omega) b))))
      -- rMap 2 (A.mul u c) = A.mul u (A.mul c unit) = A.act (permSum id box11) (A.mul u (A.mul unit c))
      --                    = A.act (adjSwap 3 1 _) (A.mul (rMap 1 u) c)
      have heq_swap : (fun p a => rMap A 2 p (A.mul (s 1 p (A.mul a b)) c)) =
                      (fun p a => A.act (adjSwap 3 1 (by omega))
                        (A.mul (rMap A 1 p (s 1 p (A.mul a b))) c)) := by
        funext p a
        dsimp [rMap]
        have ha1 := A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)
          (s 1 p (A.mul a b)) c A.unit
        rw [reidx_rfl] at ha1
        have ha2 := A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)
          (s 1 p (A.mul a b)) A.unit c
        rw [reidx_rfl] at ha2
        rw [ha1, ha2, ← permSum_id_box11 1, ← A_mul_act hA (by omega) (by omega), A_act_id hA (by omega)]
        congr 1
        have hc := A_mul_comm hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) A.unit c
        rw [reidx_rfl, signPow_zero, A_one_smul hA (by omega)] at hc
        exact hc
      rw [heq_swap] at s1
      have s2 := chainHomotopy_comp_right (hact_htpy 3 (by omega) (adjSwap 3 1 (by omega)))
        (fun p a => A.mul (rMap A 1 p (s 1 p (A.mul a b))) c)
        (isChainMap_comp (hmulR_cm 2 (by omega) c)
          (isChainMap_comp (isChainMap_rMap hA (by omega)) (isChainMap_comp hs1 (hmulR_cm 1 (by omega) b))))
      have s3 := chainHomotopy_comp_left hA (by omega : 1 ≤ 2) (by omega : 1 ≤ 3)
        (fun p z => A.mul z c) (hmulR_cm 2 (by omega) c)
        (chainHomotopy_comp_right hrs1 (fun p a => A.mul a b) (hmulR_cm 1 (by omega) b))
      exact chainHomotopy_trans hA (by omega) s1 (chainHomotopy_trans hA (by omega) s2 s3)
    -- Step 2: rMap 2 (rMap 1 (fR a)) ≃ A.mul (A.mul a b) c
    have hR_to_3 : ChainHomotopy A 1 3
        (fun p a => rMap A 2 p (rMap A 1 p (fR p a)))
        (fun p a => A.mul (A.mul a b) c) := by
      have s1 := chainHomotopy_comp_left hA (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) (rMap A 2) (isChainMap_rMap hA (by omega))
        (chainHomotopy_comp_right hrs1 (fun p a => A.mul a (s 1 0 (A.mul b c)))
          (hmulR_cm 1 (by omega) (s 1 0 (A.mul b c))))
      have heq_assoc : (fun p a => rMap A 2 p (A.mul a (s 1 0 (A.mul b c)))) =
                       (fun p a => A.mul a (rMap A 1 0 (s 1 0 (A.mul b c)))) := by
        funext p a
        dsimp [rMap]
        have ha := A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)
          a (s 1 0 (A.mul b c)) A.unit
        rw [reidx_rfl] at ha
        exact ha
      rw [heq_assoc] at s1
      -- Build chain homotopy A.mul a (rMap 1 (s 1 (b*c))) ≃ A.mul a (b*c) using hrs1 at degree 0!
      rcases hrs1 with ⟨h, _, _, h0, _⟩
      have hdiff := h0 (A.mul b c)
      -- hdiff : A.add (rMap 1 0 (s 1 0 (b*c))) (A.neg (b*c)) = A.d (h 0 (b*c))
      have s2 : ChainHomotopy A 1 3
          (fun p a => A.mul a (rMap A 1 0 (s 1 0 (A.mul b c))))
          (fun p a => A.mul a (A.mul b c)) := by
        refine ⟨fun p a => A.smul (signPow R p) (A.mul a (h 0 (A.mul b c))), ?_, ?_, ?_, ?_⟩
        · intro p a1 a2; dsimp only
          rw [A_mul_add_left hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 2), A_smul_add hA (by omega)]
        · intro p r a; dsimp only
          rw [A_mul_smul_left hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 2), ← A_smul_assoc hA (by omega),
              R.mul_comm, A_smul_assoc hA (by omega)]
        · intro a; dsimp only
          rw [signPow_zero, A_one_smul hA (by omega)]
          have hd := A_mul_d_zero_succ hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) a (h 0 (A.mul b c))
          rw [reidx_rfl, reidx_rfl] at hd
          rw [hd, ← hdiff, A_mul_add_right hA (by omega) (by omega),
              A_mul_neg_right hA (by omega) (by omega)]
        · intro p a; dsimp only
          rw [A_d_smul hA (by omega)]
          have hd := A_mul_d_succ_succ hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) a (h 0 (A.mul b c))
          rw [reidx_rfl] at hd
          rw [hd, A_smul_add hA (by omega), ← A_smul_assoc hA (by omega),
              signPow_mul_self, A_one_smul hA (by omega), ← hdiff,
              A_mul_add_right hA (by omega) (by omega), A_mul_neg_right hA (by omega) (by omega)]
          -- Now cancel the A.mul (A.d a) (h 0 (b*c)) terms: signPow (p+1) + signPow p = 0!
          have hsign_cancel :
              A.add (A.smul (signPow R (p + 1)) (A.mul (A.d a) (h 0 (A.mul b c))))
                    (A.smul (signPow R p) (A.mul (A.d a) (h 0 (A.mul b c)))) = A.zero 3 (p + 1) := by
            rw [← A_add_smul hA (by omega)]
            have hz : R.add (signPow R (p + 1)) (signPow R p) = R.zero := by
              simp only [signPow]
              have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
              rcases hp with hp | hp
              · have hp1 : (p + 1) % 2 = 1 := by omega
                simp only [hp, hp1, ↓reduceIte]; exact R.neg_add_cancel R.one
              · have hp1 : (p + 1) % 2 = 0 := by omega
                simp only [hp, hp1, ↓reduceIte]; exact R_add_neg_cancel R R.one
            rw [hz, A_zero_smul hA (by omega)]
          have hre : reidx rfl (by omega : p + 1 = (p + 1) + 0) (A.mul (A.d a) (h 0 (A.mul b c))) =
                     A.mul (A.d a) (h 0 (A.mul b c)) := rfl
          rw [hre, A_add_comm hA (by omega)
                (A.smul (signPow R (p + 1)) (A.mul (A.d a) (h 0 (A.mul b c)))),
              A_add_assoc hA (by omega), hsign_cancel, A_add_zero hA (by omega)]
      have heq_a : (fun (p : Nat) (a : A.Carrier 1 p) => A.mul (m := 1) (n := 2) a (A.mul b c)) =
                   (fun (p : Nat) (a : A.Carrier 1 p) => A.mul (m := 2) (n := 1) (A.mul a b) c) :=
        funext (fun p => funext (fun a => by
          have ha := A_mul_assoc hA (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) a b c
          rw [reidx_rfl] at ha
          exact ha.symm))
      rw [heq_a] at s2
      exact chainHomotopy_trans hA (by omega) s1 s2
    -- Combine: rMap 2 (rMap 1 (fL a)) ≃ rMap 2 (rMap 1 (fR a)), then compose on left with s 1 ∘ s 2
    have h3 : ChainHomotopy A 1 3
        (fun p a => rMap A 2 p (rMap A 1 p (fL p a)))
        (fun p a => rMap A 2 p (rMap A 1 p (fR p a))) :=
      chainHomotopy_trans hA (by omega) hL_to_3 (chainHomotopy_symm hA (by omega) hR_to_3)
    have h12 : ChainHomotopy A 1 1
        (fun p a => s 1 p (s 2 p (rMap A 2 p (rMap A 1 p (fL p a)))))
        (fun p a => s 1 p (s 2 p (rMap A 2 p (rMap A 1 p (fR p a))))) :=
      chainHomotopy_comp_left hA (by omega : 1 ≤ 3) (by omega : 1 ≤ 1) (fun k x => s 1 k (s 2 k x))
        (isChainMap_comp hs1 hs2) h3
    have hcancel : ∀ (f : ∀ p, A.Carrier 1 p → A.Carrier 1 p), IsChainMap A 1 1 f →
        ChainHomotopy A 1 1
          (fun p a => s 1 p (s 2 p (rMap A 2 p (rMap A 1 p (f p a))))) f := by
      intro f hf
      have c1 := chainHomotopy_comp_left hA (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) (s 1) hs1
        (chainHomotopy_comp_right hsr2 (fun p a => rMap A 1 p (f p a))
          (isChainMap_comp (isChainMap_rMap hA (by omega)) hf))
      have c2 := chainHomotopy_comp_right hsr1 f hf
      exact chainHomotopy_trans hA (by omega) c1 c2
    exact chainHomotopy_trans hA (by omega)
      (chainHomotopy_symm hA (by omega) (hcancel fL hfL_cm))
      (chainHomotopy_trans hA (by omega) h12 (hcancel fR hfR_cm))

-- ============================================================================
-- Section 8: Part (5) — Explicit Non-Trivial Strong dg hTCA B^{\otimes n}
-- ============================================================================

private theorem isHTCA_of_isStrongHTCA {R : CommRingData} {A : DgTCAData R}
    {s : ∀ n k, A.Carrier (n + 1) k → A.Carrier n k} (hS : IsStrongHTCA A s) :
    IsHTCA A := by
  have hA := hS.1
  refine ⟨hA, fun n hn k => ⟨?_, ?_⟩⟩
  · intro x hx ⟨u, hu⟩
    rcases hS.2 n hn with ⟨hs, ⟨h, ha, _, h0, hk⟩, _⟩
    cases k with
    | zero =>
        have hdiff := h0 x; dsimp only at hdiff
        have hsu : s n 0 (rMap A n 0 x) = A.d (s n 1 u) := by rw [← hu, hs.2.2]
        rw [hsu] at hdiff
        refine ⟨A.add (s n 1 u) (A.neg (h 0 x)), ?_⟩
        rw [A_d_add hA hn, A_d_neg hA hn, ← hdiff, A_neg_add hA hn, A_neg_neg hA hn,
            A_add_comm hA hn (A.neg (A.d (s n 1 u))), ← A_add_assoc hA hn,
            A_add_comm hA hn (A.d (s n 1 u)) x, A_add_assoc hA hn,
            A_add_neg_cancel hA hn, A_add_zero hA hn]
    | succ k =>
        have hdiff := hk k x
        dsimp [IsCycle] at hx
        have h0h : h k (A.zero n k) = A.zero n (k + 1) := by
          apply A_add_left_cancel hA hn (a := h k (A.zero n k))
          rw [← ha, A_add_zero hA hn, A_add_zero hA hn]
        have hsu : s n (k + 1) (rMap A n (k + 1) x) = A.d (s n (k + 2) u) := by rw [← hu, hs.2.2]
        dsimp only at hdiff
        rw [hx, h0h, A_add_zero hA hn, hsu] at hdiff
        refine ⟨A.add (s n (k + 2) u) (A.neg (h (k + 1) x)), ?_⟩
        rw [A_d_add hA hn, A_d_neg hA hn, ← hdiff, A_neg_add hA hn, A_neg_neg hA hn,
            A_add_comm hA hn (A.neg (A.d (s n (k + 2) u))), ← A_add_assoc hA hn,
            A_add_comm hA hn (A.d (s n (k + 2) u)) x, A_add_assoc hA hn,
            A_add_neg_cancel hA hn, A_add_zero hA hn]
  · intro y hy
    rcases hS.2 n hn with ⟨hs, _, ⟨h, ha, _, h0, hk⟩⟩
    have hsy_cyc : IsCycle A (s n k y) := by
      cases k with
      | zero => trivial
      | succ k =>
          dsimp [IsCycle] at hy ⊢
          rw [← hs.2.2, hy]
          apply A_add_left_cancel hA hn (a := s n k (A.zero (n + 1) k))
          rw [← hs.1, A_add_zero hA (by omega), A_add_zero hA hn]
    refine ⟨s n k y, hsy_cyc, ?_⟩
    cases k with
    | zero => exact ⟨h 0 y, (h0 y).symm⟩
    | succ k =>
        dsimp [IsCycle] at hy
        have hzero : h k (A.zero (n + 1) k) = A.zero (n + 1) (k + 1) := by
          apply A_add_left_cancel hA (by omega : 1 ≤ n + 1) (a := h k (A.zero (n + 1) k))
          rw [← ha, A_add_zero hA (by omega), A_add_zero hA (by omega)]
        refine ⟨h (k + 1) y, ?_⟩
        have hdiff := hk k y
        rw [hy, hzero, A_add_zero hA (by omega)] at hdiff
        exact hdiff.symm

-- Finite sum and count helpers over Fin n
private theorem finSum_congr (R : CommRingData) {n : Nat} {f g : Fin n → R.Carrier}
    (h : ∀ i, f i = g i) : finSum R f = finSum R g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp [finSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum_zero (R : CommRingData) {n : Nat} {f : Fin n → R.Carrier}
    (h : ∀ i, f i = R.zero) : finSum R f = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp [finSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last n), R.add_zero]

private theorem finSum_add (R : CommRingData) {n : Nat} (f g : Fin n → R.Carrier) :
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  induction n with
  | zero => exact (R.add_zero R.zero).symm
  | succ n ih =>
      dsimp [finSum]
      rw [ih]
      rw [R.add_assoc, R.add_assoc]; congr 1
      rw [← R.add_assoc (finSum R (fun i : Fin n => g i.castSucc)),
          R.add_comm (finSum R (fun i : Fin n => g i.castSucc)) (f (Fin.last n)),
          R.add_assoc]

private theorem finSum_smul (R : CommRingData) {n : Nat} (c : R.Carrier) (f : Fin n → R.Carrier) :
    finSum R (fun i => R.mul c (f i)) = R.mul c (finSum R f) := by
  induction n with
  | zero => exact (R_mul_zero R c).symm
  | succ n ih =>
      dsimp [finSum]
      rw [ih, R.left_distrib]

private theorem finSum_swap_sum (R : CommRingData) {m n : Nat} (F : Fin m → Fin n → R.Carrier) :
    finSum R (fun i => finSum R (fun j => F i j)) =
    finSum R (fun j => finSum R (fun i => F i j)) := by
  induction m with
  | zero =>
      dsimp [finSum]
      exact (finSum_zero R (fun _ => rfl)).symm
  | succ m ih =>
      dsimp [finSum]
      rw [ih, ← finSum_add]

private theorem finSum_split (R : CommRingData) {m n : Nat} (f : Fin (m + n) → R.Carrier) :
    finSum R f = R.add (finSum R (fun i : Fin m => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩))
                       (finSum R (fun j : Fin n => f ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩)) := by
  induction n with
  | zero =>
      dsimp [finSum]
      rw [R.add_zero]
  | succ n ih =>
      dsimp [finSum]
      rw [ih (fun x : Fin (m + n) => f x.castSucc), R.add_assoc]
      congr 1

private theorem finSum_adjSwap (R : CommRingData) {n : Nat} (i : Nat) (hi : i + 1 < n)
    (f : Fin n → R.Carrier) :
    finSum R (fun x => f ((adjSwap n i hi).toFun x)) = finSum R f := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases htop : i + 1 = n
      · subst htop
        dsimp [finSum]
        rw [R.add_assoc, R.add_assoc]
        have hleft :
            finSum R (fun x : Fin i => f ((adjSwap (i + 2) i hi).toFun x.castSucc.castSucc)) =
            finSum R (fun x : Fin i => f x.castSucc.castSucc) := by
          apply finSum_congr; intro x
          congr 1; dsimp [adjSwap, Fin.castSucc]
          have h1 : x.1 ≠ i := by omega
          have h2 : x.1 ≠ i + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
        rw [hleft]
        congr 1
        have ha : (adjSwap (i + 2) i hi).toFun (Fin.last i).castSucc = Fin.last (i + 1) := by
          dsimp [adjSwap, Fin.last, Fin.castSucc]
          simp only [↓reduceIte]
        have hb : (adjSwap (i + 2) i hi).toFun (Fin.last (i + 1)) = (Fin.last i).castSucc := by
          dsimp [adjSwap, Fin.last, Fin.castSucc]
          have hne : i + 1 ≠ i := by omega
          simp only [hne, ↓reduceIte]
        rw [ha, hb, R.add_comm]
      · have hi' : i + 1 < n := by omega
        dsimp [finSum]
        have hlast : (adjSwap (n + 1) i hi).toFun (Fin.last n) = Fin.last n := by
          dsimp [adjSwap, Fin.last]
          have h1 : n ≠ i := by omega
          have h2 : n ≠ i + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
        simp only [hlast]
        congr 1
        have hcast : ∀ x : Fin n,
            (adjSwap (n + 1) i hi).toFun x.castSucc = ((adjSwap n i hi').toFun x).castSucc := by
          intro x; dsimp [adjSwap, Fin.castSucc]
          by_cases h1 : x.1 = i
          · simp only [h1, ↓reduceIte]; rfl
          · by_cases h2 : x.1 = i + 1
            · have hne : i + 1 ≠ i := by omega
              simp only [h2, hne, ↓reduceIte]; rfl
            · simp only [h1, h2, ↓reduceIte]
        calc finSum R (fun x : Fin n => f ((adjSwap (n + 1) i hi).toFun x.castSucc))
            = finSum R (fun x : Fin n => f (((adjSwap n i hi').toFun x).castSucc)) :=
                finSum_congr R (fun x => by rw [hcast])
          _ = finSum R (fun x : Fin n => f x.castSucc) := ih hi' (fun x => f x.castSucc)


private theorem finCount_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    finCount p = finCount q := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp [finCount]
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finCount_zero {n : Nat} {p : Fin n → Bool} (h : ∀ i, p i = false) :
    finCount p = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp [finCount]
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]; rfl

private theorem finCount_split {m n : Nat} (p : Fin (m + n) → Bool) :
    finCount p =
      finCount (fun i : Fin m => p ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩) +
      finCount (fun j : Fin n => p ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp [finCount]
      rw [ih (fun x : Fin (m + n) => p x.castSucc), Nat.add_assoc]
      congr 1

private theorem finCount_adjSwap {n : Nat} (i : Nat) (hi : i + 1 < n) (p : Fin n → Bool) :
    finCount (fun x => p ((adjSwap n i hi).toFun x)) = finCount p := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases htop : i + 1 = n
      · subst htop
        dsimp [finCount]
        have hleft :
            finCount (fun x : Fin i => p ((adjSwap (i + 2) i hi).toFun x.castSucc.castSucc)) =
            finCount (fun x : Fin i => p x.castSucc.castSucc) := by
          apply finCount_congr; intro x
          congr 1; dsimp [adjSwap, Fin.castSucc]
          have h1 : x.1 ≠ i := by omega
          have h2 : x.1 ≠ i + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
        have ha : (adjSwap (i + 2) i hi).toFun (Fin.last i).castSucc = Fin.last (i + 1) := by
          dsimp [adjSwap, Fin.last, Fin.castSucc]; simp only [↓reduceIte]
        have hb : (adjSwap (i + 2) i hi).toFun (Fin.last (i + 1)) = (Fin.last i).castSucc := by
          dsimp [adjSwap, Fin.last, Fin.castSucc]
          have hne : i + 1 ≠ i := by omega
          simp only [hne, ↓reduceIte]
        simp only [hleft, ha, hb]; omega
      · have hi' : i + 1 < n := by omega
        dsimp [finCount]
        have hlast : (adjSwap (n + 1) i hi).toFun (Fin.last n) = Fin.last n := by
          dsimp [adjSwap, Fin.last]
          have h1 : n ≠ i := by omega
          have h2 : n ≠ i + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
        simp only [hlast]
        congr 1
        have hcast : ∀ x : Fin n,
            (adjSwap (n + 1) i hi).toFun x.castSucc = ((adjSwap n i hi').toFun x).castSucc := by
          intro x; dsimp [adjSwap, Fin.castSucc]
          by_cases h1 : x.1 = i
          · simp only [h1, ↓reduceIte]; rfl
          · by_cases h2 : x.1 = i + 1
            · have hne : i + 1 ≠ i := by omega
              simp only [h2, hne, ↓reduceIte]; rfl
            · simp only [h1, h2, ↓reduceIte]
        calc finCount (fun x : Fin n => p ((adjSwap (n + 1) i hi).toFun x.castSucc))
            = finCount (fun x : Fin n => p (((adjSwap n i hi').toFun x).castSucc)) :=
                finCount_congr (fun x => by rw [hcast])
          _ = finCount (fun x : Fin n => p x.castSucc) := ih hi' (fun x => p x.castSucc)

private theorem finCount_perm {n : Nat} (σ : Perm n) (p : Fin n → Bool) :
    finCount (fun x => p (σ.toFun x)) = finCount p := by
  revert p
  apply perm_ind_adjSwap n (fun π => ∀ p : Fin n → Bool, finCount (fun x => p (π.toFun x)) = finCount p)
  · intro p; rfl
  · intro π1 π2 h1 h2 p
    calc finCount (fun x => p ((permComp π1 π2).toFun x))
        = finCount (fun x => p (π1.toFun (π2.toFun x))) := rfl
      _ = finCount (fun x => p (π1.toFun x)) := h2 (fun y => p (π1.toFun y))
      _ = finCount p := h1 p
  · intro i hi p; exact finCount_adjSwap i hi p

private theorem finCount_single {n : Nat} (j : Fin n) (p : Fin n → Bool)
    (hother : ∀ i : Fin n, i ≠ j → p i = false) :
    finCount p = if p j then 1 else 0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      dsimp [finCount]
      by_cases hj : j = Fin.last n
      · subst hj
        rw [finCount_zero (fun i => hother i.castSucc (fun heq => by
              have hv := congrArg Fin.val heq
              dsimp [Fin.castSucc, Fin.last] at hv; omega)),
            Nat.zero_add]
      · have hjlt : j.1 < n := by
          have hv : j.1 ≠ n := fun hv => hj (Fin.ext hv)
          omega
        have hlast : p (Fin.last n) = false := hother (Fin.last n) (fun h => hj h.symm)
        rw [hlast]
        have hsub := ih ⟨j.1, hjlt⟩ (fun i => p i.castSucc) (fun i hi =>
          hother i.castSucc (fun heq => hi (by have hv := congrArg Fin.val heq; exact Fin.ext hv)))
        have hjeq : (⟨j.1, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
        rw [hjeq] at hsub
        rw [hsub]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem finCount_diff_one {n : Nat} (j : Fin n) (p q : Fin n → Bool)
    (hother : ∀ i : Fin n, i ≠ j → p i = q i) (hdiff : p j = !(q j)) :
    (finCount p) % 2 = (finCount q + 1) % 2 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      dsimp [finCount]
      by_cases hj : j = Fin.last n
      · subst hj
        rw [finCount_congr (fun i => hother i.castSucc (fun heq => by
              have hv := congrArg Fin.val heq
              dsimp [Fin.castSucc, Fin.last] at hv; omega)),
            hdiff]
        cases q (Fin.last n) <;> simp <;> omega
      · have hjlt : j.1 < n := by
          have hv : j.1 ≠ n := fun hv => hj (Fin.ext hv)
          omega
        have hlast : p (Fin.last n) = q (Fin.last n) := hother (Fin.last n) (fun h => hj h.symm)
        rw [hlast]
        have hjeq : (⟨j.1, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
        have hsub := ih ⟨j.1, hjlt⟩ (fun i => p i.castSucc) (fun i => q i.castSucc)
          (fun i hi => hother i.castSucc (fun heq => hi (by have hv := congrArg Fin.val heq; exact Fin.ext hv)))
          (by rw [hjeq]; exact hdiff)
        omega

private theorem wordDeg_perm {n : Nat} (σ : Perm n) (w : Fin n → Fin 3) :
    wordDeg (fun i => w (σ.toFun i)) = wordDeg w :=
  finCount_perm σ (fun i => decide (w i = (2 : Fin 3)))

private theorem wordDeg_split {m n : Nat} (w : Fin (m + n) → Fin 3) :
    wordDeg w = wordDeg (wordLeft w) + wordDeg (wordRight w) :=
  finCount_split (fun i => decide (w i = (2 : Fin 3)))

private theorem wordDeg_set_1_to_2 {n : Nat} (w : Fin n → Fin 3) (j : Fin n)
    (hj : w j = (1 : Fin 3)) :
    wordDeg (wordSet w j (2 : Fin 3)) = wordDeg w + 1 := by
  dsimp [wordDeg]
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      dsimp [finCount]
      by_cases hlast : j = Fin.last n
      · subst hlast
        have hleft :
            finCount (fun i : Fin n => decide (wordSet w (Fin.last n) (2 : Fin 3) i.castSucc = (2 : Fin 3))) =
            finCount (fun i : Fin n => decide (w i.castSucc = (2 : Fin 3))) := by
          apply finCount_congr; intro i
          dsimp [wordSet]
          have hne : i.castSucc ≠ Fin.last n := fun heq => by
            have hv := congrArg Fin.val heq; dsimp [Fin.castSucc, Fin.last] at hv; omega
          simp only [hne, ↓reduceIte]
        rw [hleft]
        dsimp [wordSet]
        simp only [↓reduceIte, decide_true, hj]
        have h12 : (1 : Fin 3) ≠ (2 : Fin 3) := by decide
        simp only [h12, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · have hjlt : j.1 < n := by
          have hv : j.1 ≠ n := fun hv => hlast (Fin.ext hv)
          omega
        have hlast_ne : Fin.last n ≠ j := fun h => hlast h.symm
        have hlast_eq : wordSet w j (2 : Fin 3) (Fin.last n) = w (Fin.last n) := by
          dsimp [wordSet]; simp only [hlast_ne, ↓reduceIte]
        simp only [hlast_eq]
        have hsub := ih (fun i : Fin n => w i.castSucc) ⟨j.1, hjlt⟩
          (by have hjeq : (⟨j.1, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl; rw [hjeq]; exact hj)
        have hset_eq : (fun i : Fin n => decide (wordSet w j (2 : Fin 3) i.castSucc = (2 : Fin 3))) =
                       (fun i : Fin n => decide (wordSet (fun x : Fin n => w x.castSucc) ⟨j.1, hjlt⟩ (2 : Fin 3) i = (2 : Fin 3))) := by
          funext i; dsimp [wordSet]
          have hiff : (i.castSucc = j) ↔ (i = ⟨j.1, hjlt⟩) := by
            constructor
            · intro h; have hv := congrArg Fin.val h; exact Fin.ext hv
            · intro h; have hv := congrArg Fin.val h; exact Fin.ext hv
          by_cases h : i = ⟨j.1, hjlt⟩
          · have h' : i.castSucc = j := hiff.mpr h
            simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]
          · have h' : i.castSucc ≠ j := fun hc => h (hiff.mp hc)
            simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]
        rw [hset_eq, hsub]; omega

private theorem wordDegBefore_set_1_to_2 {n : Nat} (w : Fin n → Fin 3) (i j : Fin n)
    (hj : w j = (1 : Fin 3)) (hne : i ≠ j) :
    wordDegBefore (wordSet w j (2 : Fin 3)) i =
      if j.1 < i.1 then wordDegBefore w i + 1 else wordDegBefore w i := by
  dsimp [wordDegBefore]
  by_cases hlt : j.1 < i.1
  · simp only [hlt, ↓reduceIte]
    induction n with
    | zero => exact Fin.elim0 j
    | succ n ih =>
        dsimp [finCount]
        by_cases hjl : j = Fin.last n
        · subst hjl; dsimp [Fin.last] at hlt; omega
        · have hjlt : j.1 < n := by
            have hv : j.1 ≠ n := fun hv => hjl (Fin.ext hv)
            omega
          have hlast_ne : Fin.last n ≠ j := fun h => hjl h.symm
          have hlast_eq : wordSet w j (2 : Fin 3) (Fin.last n) = w (Fin.last n) := by
            dsimp [wordSet]; simp only [hlast_ne, ↓reduceIte]
          simp only [hlast_eq]
          -- Note Fin.last n has val n, which is not < i.1
          have hlast_not_lt : ¬ (n < i.1) := by omega
          simp only [hlast_not_lt, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          -- Induction on prefixes using general Fin n
          have hstep : ∀ (m : Nat) (u : Fin m → Fin 3) (a : Nat) (k : Fin m),
              u k = (1 : Fin 3) → k.1 < a →
              finCount (fun x : Fin m => decide (x.1 < a ∧ wordSet u k (2 : Fin 3) x = (2 : Fin 3))) =
              finCount (fun x : Fin m => decide (x.1 < a ∧ u x = (2 : Fin 3))) + 1 := by
            intro m
            induction m with
            | zero => intro _ _ k; exact Fin.elim0 k
            | succ m ihm =>
                intro u a k hk hka
                dsimp [finCount]
                by_cases hkl : k = Fin.last m
                · subst hkl
                  have hleft :
                      finCount (fun x : Fin m => decide (x.1 < a ∧ wordSet u (Fin.last m) (2 : Fin 3) x.castSucc = (2 : Fin 3))) =
                      finCount (fun x : Fin m => decide (x.1 < a ∧ u x.castSucc = (2 : Fin 3))) := by
                    apply finCount_congr; intro x
                    dsimp [wordSet]
                    have hxne : x.castSucc ≠ Fin.last m := fun heq => by
                      have hv := congrArg Fin.val heq; dsimp [Fin.castSucc, Fin.last] at hv; omega
                    simp only [hxne, ↓reduceIte]
                  rw [hleft]
                  dsimp [wordSet]
                  have h12 : (1 : Fin 3) ≠ (2 : Fin 3) := by decide
                  have hka' : m < a := hka
                  simp only [hka', true_and, ↓reduceIte, decide_true, hk, h12, decide_false,
                             Bool.false_eq_true, Nat.add_zero]
                · have hklt : k.1 < m := by
                    have hv : k.1 ≠ m := fun hv => hkl (Fin.ext hv)
                    omega
                  have hne_l : Fin.last m ≠ k := fun h => hkl h.symm
                  have hl_eq : wordSet u k (2 : Fin 3) (Fin.last m) = u (Fin.last m) := by
                    dsimp [wordSet]; simp only [hne_l, ↓reduceIte]
                  simp only [hl_eq]
                  have hsub := ihm (fun x : Fin m => u x.castSucc) a ⟨k.1, hklt⟩
                    (by have hkeq : (⟨k.1, hklt⟩ : Fin m).castSucc = k := Fin.ext rfl; rw [hkeq]; exact hk) hka
                  have hfeq :
                      (fun x : Fin m => decide (x.1 < a ∧ wordSet u k (2 : Fin 3) x.castSucc = (2 : Fin 3))) =
                      (fun x : Fin m => decide (x.1 < a ∧ wordSet (fun y : Fin m => u y.castSucc) ⟨k.1, hklt⟩ (2 : Fin 3) x = (2 : Fin 3))) := by
                    funext x; dsimp [wordSet]
                    have hiff : (x.castSucc = k) ↔ (x = ⟨k.1, hklt⟩) :=
                      ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; exact hv),
                       fun h => Fin.ext (by subst h; rfl)⟩
                    by_cases h : x = ⟨k.1, hklt⟩
                    · have h' := hiff.mpr h; simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]
                    · have h' : x.castSucc ≠ k := fun hc => h (hiff.mp hc)
                      simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]
                  rw [hfeq, hsub]; omega
          have hfeq2 :
              (fun x : Fin n => decide (x.1 < i.1 ∧ wordSet w j (2 : Fin 3) x.castSucc = (2 : Fin 3))) =
              (fun x : Fin n => decide (x.1 < i.1 ∧ wordSet (fun y : Fin n => w y.castSucc) ⟨j.1, hjlt⟩ (2 : Fin 3) x = (2 : Fin 3))) := by
            funext x; dsimp [wordSet]
            have hiff : (x.castSucc = j) ↔ (x = ⟨j.1, hjlt⟩) :=
              ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; exact hv),
               fun h => Fin.ext (by subst h; rfl)⟩
            by_cases h : x = ⟨j.1, hjlt⟩
            · have h' := hiff.mpr h; simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]
            · have h' : x.castSucc ≠ j := fun hc => h (hiff.mp hc)
              simp only [h', ↓reduceIte]; simp only [h, ↓reduceIte]
          rw [hfeq2]
          exact hstep n (fun y : Fin n => w y.castSucc) i.1 ⟨j.1, hjlt⟩
            (by have hjeq : (⟨j.1, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl; rw [hjeq]; exact hj) hlt
  · simp only [hlt, ↓reduceIte]
    apply finCount_congr; intro x
    by_cases hxj : x = j
    · subst hxj; simp only [hlt, false_and, decide_false]
    · dsimp [wordSet]; simp only [hxj, ↓reduceIte]

-- Koszul parity properties
private theorem koszulParity_id {n : Nat} (w : Fin n → Fin 3) :
    koszulParity (permId n) w = 0 := by
  apply finCount_zero; intro i
  have h0 : finCount (fun j : Fin n =>
      decide (i.1 < j.1 ∧ w i = (2 : Fin 3) ∧ w j = (2 : Fin 3) ∧
              ((permId n).toFun j).1 < ((permId n).toFun i).1)) = 0 := by
    apply finCount_zero; intro j
    dsimp [permId]
    have hfalse : ¬ (i.1 < j.1 ∧ w i = (2 : Fin 3) ∧ w j = (2 : Fin 3) ∧ j.1 < i.1) := by omega
    simp only [hfalse, decide_false]
  show decide (finCount (fun j : Fin n =>
      decide (i.1 < j.1 ∧ w i = (2 : Fin 3) ∧ w j = (2 : Fin 3) ∧
              ((permId n).toFun j).1 < ((permId n).toFun i).1)) % 2 = 1) = false
  rw [h0]; rfl

private theorem koszulParity_adjSwap {n : Nat} (i : Nat) (hi : i + 1 < n) (w : Fin n → Fin 3) :
    koszulParity (adjSwap n i hi) w % 2 =
      if w ⟨i, by omega⟩ = (2 : Fin 3) ∧ w ⟨i + 1, hi⟩ = (2 : Fin 3) then 1 else 0 := by
  dsimp [koszulParity]
  let fi : Fin n := ⟨i, by omega⟩
  let fi1 : Fin n := ⟨i + 1, hi⟩
  have houter := finCount_single fi
    (fun a : Fin n => decide (finCount (fun b : Fin n =>
      decide (a.1 < b.1 ∧ w a = (2 : Fin 3) ∧ w b = (2 : Fin 3) ∧
              ((adjSwap n i hi).toFun b).1 < ((adjSwap n i hi).toFun a).1)) % 2 = 1))
    (fun a ha => by
      have h0 : finCount (fun b : Fin n =>
          decide (a.1 < b.1 ∧ w a = (2 : Fin 3) ∧ w b = (2 : Fin 3) ∧
                  ((adjSwap n i hi).toFun b).1 < ((adjSwap n i hi).toFun a).1)) = 0 := by
        apply finCount_zero; intro b
        have hnot : ¬ (a.1 < b.1 ∧ ((adjSwap n i hi).toFun b).1 < ((adjSwap n i hi).toFun a).1) := by
          dsimp [adjSwap]
          have hne : a.1 ≠ i := fun hv => ha (Fin.ext hv)
          simp only [hne, ↓reduceIte]
          by_cases ha1 : a.1 = i + 1
          · simp only [ha1, ↓reduceIte]
            by_cases hb0 : b.1 = i
            · simp only [hb0, ↓reduceIte]; omega
            · by_cases hb1 : b.1 = i + 1
              · have hne' : i + 1 ≠ i := by omega
                simp only [hb1, hne', ↓reduceIte]; omega
              · simp only [hb0, hb1, ↓reduceIte]; omega
          · simp only [ha1, ↓reduceIte]
            by_cases hb0 : b.1 = i
            · simp only [hb0, ↓reduceIte]; omega
            · by_cases hb1 : b.1 = i + 1
              · have hne' : i + 1 ≠ i := by omega
                simp only [hb1, hne', ↓reduceIte]; omega
              · simp only [hb0, hb1, ↓reduceIte]; omega
        have hfalse : ¬ (a.1 < b.1 ∧ w a = (2 : Fin 3) ∧ w b = (2 : Fin 3) ∧
                         ((adjSwap n i hi).toFun b).1 < ((adjSwap n i hi).toFun a).1) :=
          fun hc => hnot ⟨hc.1, hc.2.2.2⟩
        simp only [hfalse, decide_false]
      rw [h0]; rfl)
  rw [houter]
  have hinner := finCount_single fi1
    (fun b : Fin n => decide (fi.1 < b.1 ∧ w fi = (2 : Fin 3) ∧ w b = (2 : Fin 3) ∧
      ((adjSwap n i hi).toFun b).1 < ((adjSwap n i hi).toFun fi).1))
    (fun b hb => by
      have hnot : ¬ (fi.1 < b.1 ∧ ((adjSwap n i hi).toFun b).1 < ((adjSwap n i hi).toFun fi).1) := by
        dsimp [adjSwap, fi]
        simp only [↓reduceIte]
        have hbne : b.1 ≠ i + 1 := fun hv => hb (Fin.ext hv)
        by_cases hb0 : b.1 = i
        · simp only [hb0, ↓reduceIte]; omega
        · simp only [hb0, hbne, ↓reduceIte]; omega
      have hfalse : ¬ (fi.1 < b.1 ∧ w fi = (2 : Fin 3) ∧ w b = (2 : Fin 3) ∧
                       ((adjSwap n i hi).toFun b).1 < ((adjSwap n i hi).toFun fi).1) :=
        fun hc => hnot ⟨hc.1, hc.2.2.2⟩
      simp only [hfalse, decide_false])
  rw [hinner]
  have hlt1 : fi.1 < fi1.1 := by dsimp [fi, fi1]; omega
  have hlt2 : ((adjSwap n i hi).toFun fi1).1 < ((adjSwap n i hi).toFun fi).1 := by
    dsimp [adjSwap, fi, fi1]
    have hne : i + 1 ≠ i := by omega
    simp only [hne, ↓reduceIte]; omega
  by_cases h22 : w fi = (2 : Fin 3) ∧ w fi1 = (2 : Fin 3)
  · have h22' : w ⟨i, by omega⟩ = (2 : Fin 3) ∧ w ⟨i + 1, hi⟩ = (2 : Fin 3) := h22
    simp only [h22.1, h22.2, hlt1, hlt2, and_self, decide_true, ↓reduceIte]
    simp only [h22'.1, h22'.2, and_self, ↓reduceIte]
  · have h22' : ¬ (w ⟨i, by omega⟩ = (2 : Fin 3) ∧ w ⟨i + 1, hi⟩ = (2 : Fin 3)) := h22
    have hfalse : ¬ (fi.1 < fi1.1 ∧ w fi = (2 : Fin 3) ∧ w fi1 = (2 : Fin 3) ∧
                     ((adjSwap n i hi).toFun fi1).1 < ((adjSwap n i hi).toFun fi).1) :=
      fun hc => h22 ⟨hc.2.1, hc.2.2.1⟩
    simp only [h22', hfalse, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem koszulParity_comp_adjSwap {n : Nat} (i : Nat) (hi : i + 1 < n)
    (τ : Perm n) (w : Fin n → Fin 3) :
    koszulParity (permComp (adjSwap n i hi) τ) w % 2 =
      (koszulParity (adjSwap n i hi) (fun x => w (τ.invFun x)) + koszulParity τ w) % 2 := by
  rw [Nat.add_mod, koszulParity_adjSwap]
  let fi : Fin n := ⟨i, by omega⟩
  let fi1 : Fin n := ⟨i + 1, hi⟩
  let a : Fin n := τ.invFun fi
  let b : Fin n := τ.invFun fi1
  have hab_ne : a ≠ b := by
    intro heq
    have h1 := congrArg τ.toFun heq
    rw [τ.right_inv, τ.right_inv] at h1
    have hv := congrArg Fin.val h1
    dsimp [fi, fi1] at hv; omega
  have hτa : τ.toFun a = fi := τ.right_inv fi
  have hτb : τ.toFun b = fi1 := τ.right_inv fi1
  -- For any pair (x, y) with x.1 < y.1, adjSwap i flips relative order of (τ x, τ y) iff {x, y} = {a, b}
  have hpair : ∀ x y : Fin n, x.1 < y.1 →
      ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      (((adjSwap n i hi).toFun (τ.toFun y)).1 < ((adjSwap n i hi).toFun (τ.toFun x)).1 ↔
       (τ.toFun y).1 < (τ.toFun x).1) := by
    intro x y hxy hne
    have hτxy : τ.toFun x ≠ τ.toFun y := fun heq => by
      have h1 := congrArg τ.invFun heq; rw [τ.left_inv, τ.left_inv] at h1
      have hv := congrArg Fin.val h1; omega
    have hnotab : ¬ ((τ.toFun x = fi ∧ τ.toFun y = fi1) ∨ (τ.toFun x = fi1 ∧ τ.toFun y = fi)) := by
      intro h
      apply hne
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by rw [← τ.left_inv x, h1], by rw [← τ.left_inv y, h2]⟩
      · right; exact ⟨by rw [← τ.left_inv x, h1], by rw [← τ.left_inv y, h2]⟩
    dsimp [adjSwap]
    by_cases hx0 : (τ.toFun x).1 = i
    · have hxfi : τ.toFun x = fi := Fin.ext hx0
      have hy1 : (τ.toFun y).1 ≠ i + 1 := fun hy => hnotab (Or.inl ⟨hxfi, Fin.ext hy⟩)
      have hy0 : (τ.toFun y).1 ≠ i := fun hy => hτxy (Fin.ext (hx0.trans hy.symm))
      simp only [hx0, hy0, hy1, ↓reduceIte]; constructor <;> intro h <;> omega
    · by_cases hx1 : (τ.toFun x).1 = i + 1
      · have hxfi1 : τ.toFun x = fi1 := Fin.ext hx1
        have hy0 : (τ.toFun y).1 ≠ i := fun hy => hnotab (Or.inr ⟨hxfi1, Fin.ext hy⟩)
        have hy1 : (τ.toFun y).1 ≠ i + 1 := fun hy => hτxy (Fin.ext (hx1.trans hy.symm))
        have hne : i + 1 ≠ i := by omega
        simp only [hx1, hne, hy0, hy1, ↓reduceIte]; constructor <;> intro h <;> omega
      · by_cases hy0 : (τ.toFun y).1 = i
        · simp only [hx0, hx1, hy0, ↓reduceIte]; constructor <;> intro h <;> omega
        · by_cases hy1 : (τ.toFun y).1 = i + 1
          · have hne : i + 1 ≠ i := by omega
            simp only [hx0, hx1, hy1, hne, ↓reduceIte]; constructor <;> intro h <;> omega
          · simp only [hx0, hx1, hy0, hy1, ↓reduceIte]
  by_cases h22 : w a = (2 : Fin 3) ∧ w b = (2 : Fin 3)
  · -- Exactly one ordered pair (min(a,b), max(a,b)) flips!
    have h22' : w (τ.invFun ⟨i, by omega⟩) = (2 : Fin 3) ∧ w (τ.invFun ⟨i + 1, hi⟩) = (2 : Fin 3) := h22
    simp only [h22'.1, h22'.2, and_self, ↓reduceIte]
    rw [Nat.add_comm 1, show (koszulParity τ w % 2 + 1) % 2 = (koszulParity τ w + 1) % 2 by omega]
    -- Split into a.1 < b.1 vs b.1 < a.1
    have hord : a.1 < b.1 ∨ b.1 < a.1 := by
      have hv : a.1 ≠ b.1 := fun hv => hab_ne (Fin.ext hv)
      omega
    rcases hord with hlt | hlt
    · -- Only x = a changes inner parity (at y = b)
      dsimp [koszulParity]
      apply finCount_diff_one a
      · intro x hxa
        congr 1; congr 1; congr 1
        apply finCount_congr; intro y
        by_cases hxy : x.1 < y.1
        · have hne : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
            intro h; rcases h with ⟨h1, _⟩ | ⟨rfl, rfl⟩
            · exact hxa h1
            · omega
          have hp := hpair x y hxy hne
          dsimp [permComp]
          by_cases hc : (τ.toFun y).1 < (τ.toFun x).1
          · have hc' := hp.mpr hc; simp only [hc, hc']
          · have hc' : ¬ (((adjSwap n i hi).toFun (τ.toFun y)).1 < ((adjSwap n i hi).toFun (τ.toFun x)).1) :=
              fun h => hc (hp.mp h)
            simp only [hc, hc']
        · simp only [hxy, false_and, decide_false]
      · -- At x = a, inner count differs by 1 mod 2 (at y = b)
        have hinner := finCount_diff_one b
          (fun y : Fin n => decide (a.1 < y.1 ∧ w a = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
            ((permComp (adjSwap n i hi) τ).toFun y).1 < ((permComp (adjSwap n i hi) τ).toFun a).1))
          (fun y : Fin n => decide (a.1 < y.1 ∧ w a = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
            (τ.toFun y).1 < (τ.toFun a).1))
          (fun y hyb => by
            by_cases hay : a.1 < y.1
            · have hne : ¬ ((a = a ∧ y = b) ∨ (a = b ∧ y = a)) := by
                intro h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact hyb h2
                · exact hab_ne h1
              have hp := hpair a y hay hne
              dsimp [permComp]
              by_cases hc : (τ.toFun y).1 < (τ.toFun a).1
              · have hc' := hp.mpr hc; simp only [hc, hc']
              · have hc' : ¬ (((adjSwap n i hi).toFun (τ.toFun y)).1 < ((adjSwap n i hi).toFun (τ.toFun a)).1) :=
                  fun h => hc (hp.mp h)
                simp only [hc, hc']
            · simp only [hay, false_and, decide_false])
          (by
            dsimp [permComp]
            simp only [hτa, hτb]
            have h1 : ¬ (fi1.1 < fi.1) := by dsimp [fi, fi1]; omega
            have h2 : ((adjSwap n i hi).toFun fi1).1 < ((adjSwap n i hi).toFun fi).1 := by
              dsimp [adjSwap, fi, fi1]
              have hne : i + 1 ≠ i := by omega
              simp only [hne, ↓reduceIte]; omega
            simp only [hlt, h22.1, h22.2, h1, h2, and_self, and_false, decide_true, decide_false,
                       Bool.not_false])
        have hmod :
            (finCount (fun y : Fin n => decide (a.1 < y.1 ∧ w a = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
              ((permComp (adjSwap n i hi) τ).toFun y).1 < ((permComp (adjSwap n i hi) τ).toFun a).1)) % 2 = 1) ↔
            ¬ (finCount (fun y : Fin n => decide (a.1 < y.1 ∧ w a = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
              (τ.toFun y).1 < (τ.toFun a).1)) % 2 = 1) := by omega
        by_cases hc : finCount (fun y : Fin n => decide (a.1 < y.1 ∧ w a = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
            (τ.toFun y).1 < (τ.toFun a).1)) % 2 = 1
        · have hc' : ¬ (finCount (fun y : Fin n => decide (a.1 < y.1 ∧ w a = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
            ((permComp (adjSwap n i hi) τ).toFun y).1 < ((permComp (adjSwap n i hi) τ).toFun a).1)) % 2 = 1) := by
            omega
          simp only [hc, hc', decide_true, decide_false, Bool.not_true]
        · have hc' : finCount (fun y : Fin n => decide (a.1 < y.1 ∧ w a = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
            ((permComp (adjSwap n i hi) τ).toFun y).1 < ((permComp (adjSwap n i hi) τ).toFun a).1)) % 2 = 1 := by
            omega
          simp only [hc, hc', decide_true, decide_false, Bool.not_false]
    · -- Symmetric case: b.1 < a.1, only x = b changes inner parity (at y = a)
      dsimp [koszulParity]
      apply finCount_diff_one b
      · intro x hxb
        congr 1; congr 1; congr 1
        apply finCount_congr; intro y
        by_cases hxy : x.1 < y.1
        · have hne : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
            intro h; rcases h with ⟨rfl, rfl⟩ | ⟨h1, _⟩
            · omega
            · exact hxb h1
          have hp := hpair x y hxy hne
          dsimp [permComp]
          by_cases hc : (τ.toFun y).1 < (τ.toFun x).1
          · have hc' := hp.mpr hc; simp only [hc, hc']
          · have hc' : ¬ (((adjSwap n i hi).toFun (τ.toFun y)).1 < ((adjSwap n i hi).toFun (τ.toFun x)).1) :=
              fun h => hc (hp.mp h)
            simp only [hc, hc']
        · simp only [hxy, false_and, decide_false]
      · have hinner := finCount_diff_one a
          (fun y : Fin n => decide (b.1 < y.1 ∧ w b = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
            ((permComp (adjSwap n i hi) τ).toFun y).1 < ((permComp (adjSwap n i hi) τ).toFun b).1))
          (fun y : Fin n => decide (b.1 < y.1 ∧ w b = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
            (τ.toFun y).1 < (τ.toFun b).1))
          (fun y hya => by
            by_cases hby : b.1 < y.1
            · have hne : ¬ ((b = a ∧ y = b) ∨ (b = b ∧ y = a)) := by
                intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hab_ne h1.symm
                · exact hya h2
              have hp := hpair b y hby hne
              dsimp [permComp]
              by_cases hc : (τ.toFun y).1 < (τ.toFun b).1
              · have hc' := hp.mpr hc; simp only [hc, hc']
              · have hc' : ¬ (((adjSwap n i hi).toFun (τ.toFun y)).1 < ((adjSwap n i hi).toFun (τ.toFun b)).1) :=
                  fun h => hc (hp.mp h)
                simp only [hc, hc']
            · simp only [hby, false_and, decide_false])
          (by
            dsimp [permComp]
            simp only [hτa, hτb]
            have h1 : fi.1 < fi1.1 := by dsimp [fi, fi1]; omega
            have h2 : ¬ (((adjSwap n i hi).toFun fi).1 < ((adjSwap n i hi).toFun fi1).1) := by
              dsimp [adjSwap, fi, fi1]
              have hne : i + 1 ≠ i := by omega
              simp only [hne, ↓reduceIte]; omega
            simp only [hlt, h22.1, h22.2, h1, h2, and_self, and_false, decide_true, decide_false,
                       Bool.not_true])
        by_cases hc : finCount (fun y : Fin n => decide (b.1 < y.1 ∧ w b = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
            (τ.toFun y).1 < (τ.toFun b).1)) % 2 = 1
        · have hc' : ¬ (finCount (fun y : Fin n => decide (b.1 < y.1 ∧ w b = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
            ((permComp (adjSwap n i hi) τ).toFun y).1 < ((permComp (adjSwap n i hi) τ).toFun b).1)) % 2 = 1) := by
            omega
          simp only [hc, hc', decide_true, decide_false, Bool.not_true]
        · have hc' : finCount (fun y : Fin n => decide (b.1 < y.1 ∧ w b = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
            ((permComp (adjSwap n i hi) τ).toFun y).1 < ((permComp (adjSwap n i hi) τ).toFun b).1)) % 2 = 1 := by
            omega
          simp only [hc, hc', decide_true, decide_false, Bool.not_false]
  · -- Not both w a = 2 and w b = 2: every term in koszulParity is literally equal!
    have h22' : ¬ (w (τ.invFun ⟨i, by omega⟩) = (2 : Fin 3) ∧ w (τ.invFun ⟨i + 1, hi⟩) = (2 : Fin 3)) := h22
    simp only [h22', ↓reduceIte, Nat.zero_add, Nat.mod_mod]
    congr 1
    apply finCount_congr; intro x
    congr 1; congr 1; congr 1
    apply finCount_congr; intro y
    by_cases hxy : x.1 < y.1
    · by_cases hxy2 : w x = (2 : Fin 3) ∧ w y = (2 : Fin 3)
      · have hne : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
          intro h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h22 hxy2
          · exact h22 ⟨hxy2.2, hxy2.1⟩
        have hp := hpair x y hxy hne
        dsimp [permComp]
        by_cases hc : (τ.toFun y).1 < (τ.toFun x).1
        · have hc' := hp.mpr hc; simp only [hc, hc']
        · have hc' : ¬ (((adjSwap n i hi).toFun (τ.toFun y)).1 < ((adjSwap n i hi).toFun (τ.toFun x)).1) :=
            fun h => hc (hp.mp h)
          simp only [hc, hc']
      · have hf1 : ¬ (x.1 < y.1 ∧ w x = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
                      ((permComp (adjSwap n i hi) τ).toFun y).1 < ((permComp (adjSwap n i hi) τ).toFun x).1) :=
          fun hc => hxy2 ⟨hc.2.1, hc.2.2.1⟩
        have hf2 : ¬ (x.1 < y.1 ∧ w x = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
                      (τ.toFun y).1 < (τ.toFun x).1) :=
          fun hc => hxy2 ⟨hc.2.1, hc.2.2.1⟩
        show decide (x.1 < y.1 ∧ w x = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧
            ((permComp (adjSwap n i hi) τ).toFun y).1 < ((permComp (adjSwap n i hi) τ).toFun x).1) =
          decide (x.1 < y.1 ∧ w x = (2 : Fin 3) ∧ w y = (2 : Fin 3) ∧ (τ.toFun y).1 < (τ.toFun x).1)
        simp only [hf1, hf2, decide_false]
    · simp only [hxy, false_and, decide_false]

private theorem koszulParity_comp {n : Nat} (σ τ : Perm n) (w : Fin n → Fin 3) :
    koszulParity (permComp σ τ) w % 2 =
      (koszulParity σ (fun x => w (τ.invFun x)) + koszulParity τ w) % 2 := by
  revert τ w
  apply perm_ind_adjSwap n
    (fun π => ∀ (τ : Perm n) (w : Fin n → Fin 3),
      koszulParity (permComp π τ) w % 2 =
        (koszulParity π (fun x => w (τ.invFun x)) + koszulParity τ w) % 2)
  · intro τ w
    have h1 : permComp (permId n) τ = τ := perm_ext (fun _ => rfl)
    rw [h1, koszulParity_id, Nat.zero_add]
  · intro π1 π2 h1 h2 τ w
    have hassoc : permComp (permComp π1 π2) τ = permComp π1 (permComp π2 τ) :=
      perm_ext (fun _ => rfl)
    rw [hassoc, h1 (permComp π2 τ) w]
    have hu : (fun x => w ((permComp π2 τ).invFun x)) =
              (fun x => (fun y => w (τ.invFun y)) (π2.invFun x)) := rfl
    have hstep1 := h1 π2 (fun y => w (τ.invFun y))
    have hstep2 := h2 τ w
    rw [hu, Nat.add_mod, hstep2, ← Nat.add_mod, ← Nat.add_assoc,
        Nat.add_mod (koszulParity π1 _ + koszulParity π2 _), ← hstep1, ← Nat.add_mod]
  · intro i hi τ w; exact koszulParity_comp_adjSwap i hi τ w

private theorem koszulParity_permSum {m n : Nat} (σ : Perm m) (τ : Perm n)
    (w : Fin (m + n) → Fin 3) :
    koszulParity (permSum σ τ) w % 2 =
      (koszulParity σ (wordLeft w) + koszulParity τ (wordRight w)) % 2 := by
  dsimp [koszulParity]
  rw [finCount_split]
  congr 1; congr 1
  · apply finCount_congr; intro i
    congr 1; congr 1; congr 1
    rw [finCount_split]
    have hright0 : finCount (fun j : Fin n =>
        decide (i.1 < m + j.1 ∧ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3) ∧
                w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ = (2 : Fin 3) ∧
                ((permSum σ τ).toFun ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩).1 <
                ((permSum σ τ).toFun ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩).1)) = 0 := by
      apply finCount_zero; intro j
      have hnot : ¬ (((permSum σ τ).toFun ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩).1 <
                     ((permSum σ τ).toFun ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩).1) := by
        dsimp [permSum]
        have hi : i.1 < m := i.2
        have hj : ¬ (m + j.1 < m) := by omega
        simp only [hi, hj, ↓reduceDIte]
        have hσ := (σ.toFun ⟨i.1, hi⟩).2; omega
      have hf : ¬ (i.1 < m + j.1 ∧ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3) ∧
                   w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ = (2 : Fin 3) ∧
                   ((permSum σ τ).toFun ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩).1 <
                   ((permSum σ τ).toFun ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩).1) :=
        fun hc => hnot hc.2.2.2
      simp only [hf, decide_false]
    rw [hright0, Nat.add_zero]
    apply finCount_congr; intro j
    dsimp [permSum, wordLeft]
    simp only [i.2, j.2, ↓reduceDIte]; rfl
  · apply finCount_congr; intro i
    congr 1; congr 1; congr 1
    rw [finCount_split]
    have hleft0 : finCount (fun j : Fin m =>
        decide (m + i.1 < j.1 ∧ w ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩ = (2 : Fin 3) ∧
                w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3) ∧
                ((permSum σ τ).toFun ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right m n)⟩).1 <
                ((permSum σ τ).toFun ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩).1)) = 0 := by
      apply finCount_zero; intro j
      have hnot : ¬ (m + i.1 < j.1) := by omega
      simp only [hnot, false_and, decide_false]
    rw [hleft0, Nat.zero_add]
    apply finCount_congr; intro j
    dsimp [permSum, wordRight]
    have hi : ¬ (m + i.1 < m) := by omega
    have hj : ¬ (m + j.1 < m) := by omega
    simp only [hi, hj, ↓reduceDIte]
    have hsubi : (⟨m + i.1 - m, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
    have hsubj : (⟨m + j.1 - m, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
    rw [hsubi, hsubj]
    have hiff1 : (m + i.1 < m + j.1) ↔ (i.1 < j.1) := by omega
    have hiff2 : (m + (τ.toFun j).1 < m + (τ.toFun i).1) ↔ ((τ.toFun j).1 < (τ.toFun i).1) := by omega
    simp only [hiff1, hiff2]; rfl

private theorem koszulParity_boxPerm {m n : Nat} (w : Fin (m + n) → Fin 3) :
    koszulParity (boxPerm m n) w % 2 = (wordDeg (wordLeft w) * wordDeg (wordRight w)) % 2 := by
  dsimp [koszulParity]
  rw [finCount_split]
  -- Right block (i >= m): no inversions within right block
  have hright0 : finCount (fun i : Fin n =>
      decide (finCount (fun j : Fin (m + n) =>
        decide (m + i.1 < j.1 ∧ w ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩ = (2 : Fin 3) ∧
                w j = (2 : Fin 3) ∧
                ((boxPerm m n).toFun j).1 <
                ((boxPerm m n).toFun ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩).1)) % 2 = 1)) = 0 := by
    apply finCount_zero; intro i
    have h0 : finCount (fun j : Fin (m + n) =>
        decide (m + i.1 < j.1 ∧ w ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩ = (2 : Fin 3) ∧
                w j = (2 : Fin 3) ∧
                ((boxPerm m n).toFun j).1 <
                ((boxPerm m n).toFun ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩).1)) = 0 := by
      apply finCount_zero; intro j
      have hnot : ¬ (m + i.1 < j.1 ∧
                     ((boxPerm m n).toFun j).1 <
                     ((boxPerm m n).toFun ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩).1) := by
        dsimp [boxPerm]
        have hi : ¬ (m + i.1 < m) := by omega
        simp only [hi, ↓reduceDIte]
        by_cases hj : j.1 < m
        · simp only [hj, ↓reduceDIte]; omega
        · simp only [hj, ↓reduceDIte]; omega
      have hf : ¬ (m + i.1 < j.1 ∧ w ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩ = (2 : Fin 3) ∧
                   w j = (2 : Fin 3) ∧
                   ((boxPerm m n).toFun j).1 <
                   ((boxPerm m n).toFun ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩).1) :=
        fun hc => hnot ⟨hc.1, hc.2.2.2⟩
      simp only [hf, decide_false]
    rw [h0]; rfl
  rw [hright0, Nat.add_zero]
  -- Left block: for each i < m, inner count is (if wordLeft w i = 2 then wordDeg (wordRight w) else 0)
  have hinner : ∀ i : Fin m,
      finCount (fun j : Fin (m + n) =>
        decide (i.1 < j.1 ∧ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3) ∧
                w j = (2 : Fin 3) ∧
                ((boxPerm m n).toFun j).1 <
                ((boxPerm m n).toFun ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩).1)) =
      if wordLeft w i = (2 : Fin 3) then wordDeg (wordRight w) else 0 := by
    intro i
    rw [finCount_split]
    have hl0 : finCount (fun j : Fin m =>
        decide (i.1 < j.1 ∧ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3) ∧
                w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3) ∧
                ((boxPerm m n).toFun ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right m n)⟩).1 <
                ((boxPerm m n).toFun ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩).1)) = 0 := by
      apply finCount_zero; intro j
      have hnot : ¬ (i.1 < j.1 ∧
                     ((boxPerm m n).toFun ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right m n)⟩).1 <
                     ((boxPerm m n).toFun ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩).1) := by
        dsimp [boxPerm]; simp only [i.2, j.2, ↓reduceDIte]; omega
      have hf : ¬ (i.1 < j.1 ∧ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3) ∧
                   w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3) ∧
                   ((boxPerm m n).toFun ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right m n)⟩).1 <
                   ((boxPerm m n).toFun ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩).1) :=
        fun hc => hnot ⟨hc.1, hc.2.2.2⟩
      simp only [hf, decide_false]
    rw [hl0, Nat.zero_add]
    by_cases hw : wordLeft w i = (2 : Fin 3)
    · simp only [hw, ↓reduceIte]
      apply finCount_congr; intro j
      dsimp [boxPerm, wordLeft, wordRight] at hw ⊢
      have hi : i.1 < m := i.2
      have hj : ¬ (m + j.1 < m) := by omega
      simp only [hi, hj, ↓reduceDIte, hw]
      have h1 : i.1 < m + j.1 := by omega
      have h2 : m + j.1 - m < n + i.1 := by omega
      simp only [h1, h2, true_and, and_true]; rfl
    · simp only [hw, ↓reduceIte]
      apply finCount_zero; intro j
      dsimp [wordLeft] at hw
      have hf : ¬ (i.1 < m + j.1 ∧ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3) ∧
                   w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ = (2 : Fin 3) ∧
                   ((boxPerm m n).toFun ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩).1 <
                   ((boxPerm m n).toFun ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩).1) :=
        fun hc => hw hc.2.1
      simp only [hf, decide_false]
  have hcongr : finCount (fun i : Fin m =>
      decide (finCount (fun j : Fin (m + n) =>
        decide (i.1 < j.1 ∧ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3) ∧
                w j = (2 : Fin 3) ∧
                ((boxPerm m n).toFun j).1 <
                ((boxPerm m n).toFun ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩).1)) % 2 = 1)) =
      if wordDeg (wordRight w) % 2 = 1 then wordDeg (wordLeft w) else 0 := by
    by_cases hr : wordDeg (wordRight w) % 2 = 1
    · simp only [hr, ↓reduceIte]
      apply finCount_congr; intro i
      rw [hinner i]
      by_cases hw : wordLeft w i = (2 : Fin 3)
      · simp only [hw, ↓reduceIte, hr, decide_true]; rfl
      · simp only [hw, ↓reduceIte]
        have hw' : wordLeft w i ≠ (2 : Fin 3) := hw
        exact (decide_eq_false hw').symm
    · simp only [hr, ↓reduceIte]
      apply finCount_zero; intro i
      rw [hinner i]
      by_cases hw : wordLeft w i = (2 : Fin 3)
      · simp only [hw, ↓reduceIte, hr, decide_false]
      · simp only [hw, ↓reduceIte]; rfl
  rw [hcongr]
  have hr : wordDeg (wordRight w) % 2 = 0 ∨ wordDeg (wordRight w) % 2 = 1 := by omega
  rcases hr with hr | hr
  · have hne : wordDeg (wordRight w) % 2 ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    rw [Nat.mul_mod, hr]; simp
  · simp only [hr, ↓reduceIte]
    rw [Nat.mul_mod, hr, Nat.mul_one, Nat.mod_mod]

private theorem tensorBHTCA_isStrong_and_nontriv (R : CommRingData) :
    IsStrongHTCA (tensorBHTCA R) (tensorBInv R) ∧
    IsHTCA (tensorBHTCA R) ∧
    (R.one ≠ R.zero →
      ∃ x : (tensorBHTCA R).Carrier 2 0,
        (tensorBHTCA R).act (boxPerm 1 1) x ≠ x) := by
  -- Prove IsDgTCA (tensorBHTCA R)
  have hDg : IsDgTCA (tensorBHTCA R) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k _ a b c; apply Subtype.ext; funext w; exact R.add_assoc _ _ _
    · intro n k _ a; apply Subtype.ext; funext w; exact R.zero_add _
    · intro n k _ a; apply Subtype.ext; funext w; exact R.add_zero _
    · intro n k _ a b; apply Subtype.ext; funext w; exact R.add_comm _ _
    · intro n k _ a; apply Subtype.ext; funext w; exact R.neg_add_cancel _
    · intro n k _ r a b; apply Subtype.ext; funext w; exact R.left_distrib _ _ _
    · intro n k _ r s a; apply Subtype.ext; funext w; exact R_right_distrib R _ _ _
    · intro n k _ r s a; apply Subtype.ext; funext w; exact R.mul_assoc _ _ _
    · intro n k _ a; apply Subtype.ext; funext w; exact R.one_mul _
    -- d_add
    · intro n k _ a b; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = k
      · simp only [hw, ↓reduceIte, ← finSum_add]
        apply finSum_congr; intro i
        by_cases hi : w i = (1 : Fin 3)
        · simp only [hi, ↓reduceIte, R.left_distrib]
        · simp only [hi, ↓reduceIte, R.add_zero]
      · simp only [hw, ↓reduceIte, R.add_zero]
    -- d_smul
    · intro n k _ r a; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = k
      · simp only [hw, ↓reduceIte]
        rw [← finSum_smul]
        apply finSum_congr; intro i
        by_cases hi : w i = (1 : Fin 3)
        · simp only [hi, ↓reduceIte]
          rw [← R.mul_assoc, R.mul_comm (signPow R _) r, R.mul_assoc]
        · simp only [hi, ↓reduceIte, R_mul_zero]
      · simp only [hw, ↓reduceIte, R_mul_zero]
    -- d^2 = 0
    · intro n k _ a; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = k
      · simp only [hw, ↓reduceIte]
        -- Expand each term with w i = 1: wordDeg (wordSet w i 2) = k + 1
        let F : Fin n → Fin n → R.Carrier := fun i j =>
          if h1 : w i = (1 : Fin 3) ∧ w j = (1 : Fin 3) ∧ i ≠ j then
            R.mul (signPow R (wordDegBefore w i))
              (R.mul (signPow R (wordDegBefore (wordSet w i (2 : Fin 3)) j))
                (a.1 (wordSet (wordSet w i (2 : Fin 3)) j (2 : Fin 3))))
          else R.zero
        have hLHS :
            finSum R (fun i : Fin n =>
              if w i = (1 : Fin 3) then
                R.mul (signPow R (wordDegBefore w i))
                  (if wordDeg (wordSet w i (2 : Fin 3)) = k + 1 then
                    finSum R (fun j : Fin n =>
                      if wordSet w i (2 : Fin 3) j = (1 : Fin 3) then
                        R.mul (signPow R (wordDegBefore (wordSet w i (2 : Fin 3)) j))
                          (a.1 (wordSet (wordSet w i (2 : Fin 3)) j (2 : Fin 3)))
                      else R.zero)
                   else R.zero)
              else R.zero) =
            finSum R (fun i : Fin n => finSum R (fun j : Fin n => F i j)) := by
          apply finSum_congr; intro i
          by_cases hi : w i = (1 : Fin 3)
          · have hdeg : wordDeg (wordSet w i (2 : Fin 3)) = k + 1 := by
              rw [wordDeg_set_1_to_2 w i hi, hw]
            simp only [hi, hdeg, ↓reduceIte, ← finSum_smul]
            apply finSum_congr; intro j
            by_cases hij : i = j
            · subst hij
              dsimp [F, wordSet]
              have h21 : (2 : Fin 3) ≠ (1 : Fin 3) := by decide
              simp only [↓reduceIte, h21, R_mul_zero, not_true_eq_false, and_false]
            · have hji : j ≠ i := fun h => hij h.symm
              dsimp [F, wordSet]
              simp only [hji, ↓reduceIte]
              by_cases hj : w j = (1 : Fin 3)
              · simp only [hi, hj, hij, not_false_eq_true, and_self, ↓reduceIte]
              · simp only [hj, false_and, and_false, ↓reduceIte, R_mul_zero]
          · simp only [hi, ↓reduceIte]
            exact (finSum_zero R (fun j => by dsimp [F]; simp only [hi, false_and, ↓reduceIte])).symm
        rw [hLHS]
        -- F i j + F j i = 0 for all i, j!
        have hanti : ∀ i j : Fin n, R.add (F i j) (F j i) = R.zero := by
          intro i j
          by_cases hc : w i = (1 : Fin 3) ∧ w j = (1 : Fin 3) ∧ i ≠ j
          · rcases hc with ⟨hi, hj, hne⟩
            have hne' : j ≠ i := fun h => hne h.symm
            dsimp [F]
            simp only [hi, hj, hne, hne', not_false_eq_true, and_self, ↓reduceIte]
            have hcomm_set : wordSet (wordSet w i (2 : Fin 3)) j (2 : Fin 3) =
                             wordSet (wordSet w j (2 : Fin 3)) i (2 : Fin 3) := by
              funext x; dsimp [wordSet]
              by_cases hxj : x = j
              · subst hxj; simp only [hne', ↓reduceIte]
              · by_cases hxi : x = i
                · subst hxi; simp only [hxj, ↓reduceIte]
                · simp only [hxj, hxi, ↓reduceIte]
            rw [hcomm_set, ← R.mul_assoc, ← R.mul_assoc, ← R_right_distrib,
                ← signPow_add, ← signPow_add,
                wordDegBefore_set_1_to_2 w j i hi hne',
                wordDegBefore_set_1_to_2 w i j hj hne]
            have hord : i.1 < j.1 ∨ j.1 < i.1 := by
              have hv : i.1 ≠ j.1 := fun hv => hne (Fin.ext hv)
              omega
            have hsum0 : ∀ a b : Nat, R.add (signPow R (a + (b + 1))) (signPow R (b + a)) = R.zero := by
              intro a b
              simp only [signPow]
              have h1 : (a + b) % 2 = 0 ∨ (a + b) % 2 = 1 := by omega
              rcases h1 with h1 | h1
              · have ha : (a + (b + 1)) % 2 = 1 := by omega
                have hb : (b + a) % 2 = 0 := by omega
                simp only [ha, hb, ↓reduceIte]; exact R.neg_add_cancel R.one
              · have ha : (a + (b + 1)) % 2 = 0 := by omega
                have hb : (b + a) % 2 = 1 := by omega
                simp only [ha, hb, ↓reduceIte]; exact R_add_neg_cancel R R.one
            rcases hord with hlt | hlt
            · have hnot : ¬ (j.1 < i.1) := by omega
              simp only [hlt, hnot, ↓reduceIte]
              rw [hsum0, R_zero_mul]
            · have hnot : ¬ (i.1 < j.1) := by omega
              simp only [hlt, hnot, ↓reduceIte]
              rw [R.add_comm (signPow R _), hsum0, R_zero_mul]
          · have hc' : ¬ (w j = (1 : Fin 3) ∧ w i = (1 : Fin 3) ∧ j ≠ i) :=
              fun ⟨hj, hi, hne⟩ => hc ⟨hi, hj, fun h => hne h.symm⟩
            dsimp [F]; simp only [hc, hc', ↓reduceIte, R.add_zero]
        -- Since F i j + F j i = 0, sum_{i,j} F i j = sum_{i,j} (if i < j then F i j + F j i else 0) = 0!
        have hsplit_zero : ∀ (G : Fin n → Fin n → R.Carrier),
            (∀ i j, R.add (G i j) (G j i) = R.zero) → (∀ i, G i i = R.zero) →
            finSum R (fun i => finSum R (fun j => G i j)) = R.zero := by
          intro G hG hdiag
          -- Split G i j = (if i < j then G i j else 0) + (if j < i then G i j else 0)
          have hdecomp : ∀ i j : Fin n,
              G i j = R.add (if i.1 < j.1 then G i j else R.zero)
                            (if j.1 < i.1 then G i j else R.zero) := by
            intro i j
            by_cases h1 : i.1 < j.1
            · have h2 : ¬ (j.1 < i.1) := by omega
              simp only [h1, h2, ↓reduceIte, R.add_zero]
            · by_cases h2 : j.1 < i.1
              · simp only [h1, h2, ↓reduceIte, R.zero_add]
              · have heq : i = j := Fin.ext (by omega)
                subst heq
                simp only [h1, ↓reduceIte, R.add_zero, hdiag]
          have h1 : finSum R (fun i => finSum R (fun j => G i j)) =
                    R.add (finSum R (fun i => finSum R (fun j => if i.1 < j.1 then G i j else R.zero)))
                          (finSum R (fun i => finSum R (fun j => if j.1 < i.1 then G i j else R.zero))) := by
            rw [← finSum_add]
            apply finSum_congr; intro i
            rw [← finSum_add]
            apply finSum_congr; intro j
            exact hdecomp i j
          rw [h1, finSum_swap_sum R (fun i j => if j.1 < i.1 then G i j else R.zero), ← finSum_add]
          apply finSum_zero R; intro i
          rw [← finSum_add]
          apply finSum_zero R; intro j
          by_cases hlt : i.1 < j.1
          · simp only [hlt, ↓reduceIte, hG i j]
          · simp only [hlt, ↓reduceIte, R.add_zero]
        exact hsplit_zero F hanti (fun i => by dsimp [F]; simp only [not_true_eq_false, and_false, ↓reduceIte])
      · simp only [hw, ↓reduceIte]
    -- act id
    · intro n k _ a; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = k
      · simp only [hw, ↓reduceIte, koszulParity_id, signPow_zero, R.one_mul]; rfl
      · simp only [hw, ↓reduceIte]; exact (a.2 w hw).symm
    -- act comp
    · intro n k _ σ τ a; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = k
      · have hw' : wordDeg (fun i => w (σ.toFun i)) = k := by rw [wordDeg_perm, hw]
        simp only [hw, hw', ↓reduceIte]
        rw [← R.mul_assoc, ← signPow_add]
        have hpar := koszulParity_comp σ τ (fun i => w ((permComp σ τ).toFun i))
        have hinv_eq : (fun x => w ((permComp σ τ).toFun (τ.invFun x))) = (fun x => w (σ.toFun x)) :=
          funext (fun x => by dsimp [permComp]; rw [τ.right_inv])
        rw [hinv_eq] at hpar
        rw [signPow_mod R hpar]; rfl
      · simp only [hw, ↓reduceIte]
    -- act add
    · intro n k _ σ a b; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = k
      · simp only [hw, ↓reduceIte, R.left_distrib]
      · simp only [hw, ↓reduceIte, R.add_zero]
    -- act smul
    · intro n k _ σ r a; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = k
      · simp only [hw, ↓reduceIte]
        rw [← R.mul_assoc, R.mul_comm (signPow R _) r, R.mul_assoc]
      · simp only [hw, ↓reduceIte, R_mul_zero]
    -- d_act
    · intro n k _ σ a
      revert a
      apply perm_ind_adjSwap n (fun π => ∀ a : TensorBCarrier R n (k + 1),
          (tensorBHTCA R).d ((tensorBHTCA R).act π a) = (tensorBHTCA R).act π ((tensorBHTCA R).d a))
      · intro a
        have hid : ∀ m (x : TensorBCarrier R n m), (tensorBHTCA R).act (permId n) x = x := by
          intro m x; apply Subtype.ext; funext w
          dsimp [tensorBHTCA]
          by_cases hw : wordDeg w = m
          · simp only [hw, ↓reduceIte, koszulParity_id, signPow_zero, R.one_mul]; rfl
          · simp only [hw, ↓reduceIte]; exact (x.2 w hw).symm
        rw [hid (k + 1) a, hid k ((tensorBHTCA R).d a)]
      · intro π1 π2 h1 h2 a
        have hcomp : ∀ m (x : TensorBCarrier R n m),
            (tensorBHTCA R).act (permComp π1 π2) x = (tensorBHTCA R).act π1 ((tensorBHTCA R).act π2 x) := by
          intro m x; apply Subtype.ext; funext w
          dsimp [tensorBHTCA]
          by_cases hw : wordDeg w = m
          · have hw' : wordDeg (fun i => w (π1.toFun i)) = m := by rw [wordDeg_perm, hw]
            simp only [hw, hw', ↓reduceIte, ← R.mul_assoc, ← signPow_add]
            have hpar := koszulParity_comp π1 π2 (fun i => w ((permComp π1 π2).toFun i))
            have hinv_eq : (fun x => w ((permComp π1 π2).toFun (π2.invFun x))) = (fun x => w (π1.toFun x)) :=
              funext (fun x => by dsimp [permComp]; rw [π2.right_inv])
            rw [hinv_eq] at hpar
            rw [signPow_mod R hpar]; rfl
          · simp only [hw, ↓reduceIte]
        rw [hcomp (k + 1) a, h1 ((tensorBHTCA R).act π2 a), h2 a, ← hcomp k ((tensorBHTCA R).d a)]
      · intro i hi a
        apply Subtype.ext; funext w
        dsimp [tensorBHTCA]
        by_cases hw : wordDeg w = k
        · let s := adjSwap n i hi
          have hw' : wordDeg (fun x => w ((adjSwap n i hi).toFun x)) = k := by rw [wordDeg_perm, hw]
          simp only [hw, hw', ↓reduceIte]
          rw [← finSum_smul]
          -- Reindex RHS sum by s = adjSwap n i hi
          rw [← finSum_adjSwap R i hi (fun j : Fin n =>
            R.mul (signPow R (koszulParity s (fun x => w (s.toFun x))))
              (if w (s.toFun j) = (1 : Fin 3) then
                R.mul (signPow R (wordDegBefore (fun x => w (s.toFun x)) j))
                  (a.1 (wordSet (fun x => w (s.toFun x)) j (2 : Fin 3)))
               else R.zero))]
          apply finSum_congr; intro j
          have hsj : s.toFun (s.toFun j) = j := s.left_inv j
          rw [hsj]
          by_cases hj : w j = (1 : Fin 3)
          · have hdeg : wordDeg (wordSet w j (2 : Fin 3)) = k + 1 := by
              rw [wordDeg_set_1_to_2 w j hj, hw]
            simp only [hj, hdeg, ↓reduceIte]
            have hword_eq :
                (fun x => wordSet w j (2 : Fin 3) (s.toFun x)) =
                wordSet (fun x => w (s.toFun x)) (s.toFun j) (2 : Fin 3) := by
              funext x; dsimp [wordSet]
              have hs2 : ∀ z, s.toFun (s.toFun z) = z := s.left_inv
              have hiff : (s.toFun x = j) ↔ (x = s.toFun j) := by
                constructor
                · intro h; rw [← h, hs2]
                · intro h; rw [h, hs2]
              by_cases hx : x = s.toFun j
              · have hx' := hiff.mpr hx; simp only [hx', ↓reduceIte]; simp only [hx, ↓reduceIte]
              · have hx' : s.toFun x ≠ j := fun h => hx (hiff.mp h)
                simp only [hx', ↓reduceIte]; simp only [hx, ↓reduceIte]
            rw [hword_eq, ← R.mul_assoc, ← R.mul_assoc, ← signPow_add, ← signPow_add]
            -- Compare parities mod 2!
            congr 1
            apply signPow_mod R
            rw [Nat.add_mod, koszulParity_adjSwap i hi,
                Nat.add_mod (koszulParity s _), koszulParity_adjSwap i hi]
            let fi : Fin n := ⟨i, by omega⟩
            let fi1 : Fin n := ⟨i + 1, hi⟩
            have hsi : s.toFun fi = fi1 := by dsimp [s, adjSwap, fi, fi1]; simp only [↓reduceIte]
            have hsi1 : s.toFun fi1 = fi := by
              dsimp [s, adjSwap, fi, fi1]
              have hne : i + 1 ≠ i := by omega
              simp only [hne, ↓reduceIte]
            have hws_i : w (s.toFun fi) = w fi1 := by rw [hsi]
            have hws_i1 : w (s.toFun fi1) = w fi := by rw [hsi1]
            -- Case split on j = fi, j = fi1, or j ∉ {fi, fi1}
            by_cases hji : j = fi
            · rw [hji] at hj ⊢
              have h12 : (1 : Fin 3) ≠ (2 : Fin 3) := by decide
              have hwf : w fi ≠ (2 : Fin 3) := by rw [hj]; exact h12
              have hset_i : wordSet (fun x => w (s.toFun x)) (s.toFun fi) (2 : Fin 3) fi = w fi1 := by
                dsimp [wordSet]; rw [hsi]
                have hne : fi ≠ fi1 := fun h => by have hv := congrArg Fin.val h; dsimp [fi, fi1] at hv; omega
                simp only [hne, ↓reduceIte]
              have hset_i1 : wordSet (fun x => w (s.toFun x)) (s.toFun fi) (2 : Fin 3) fi1 = (2 : Fin 3) := by
                dsimp [wordSet]; rw [hsi]; simp only [↓reduceIte]
              -- Compare wordDegBefore w fi vs wordDegBefore (w ∘ s) fi1
              have hdb : wordDegBefore (fun x => w (s.toFun x)) fi1 =
                         wordDegBefore w fi + if w fi1 = (2 : Fin 3) then 1 else 0 := by
                dsimp [wordDegBefore]
                -- Terms x < fi1 split into x < fi (where s x = x) and x = fi (where s fi = fi1)
                have hdiff : ∀ x : Fin n, x ≠ fi →
                    decide (x.1 < fi1.1 ∧ w (s.toFun x) = (2 : Fin 3)) =
                    decide (x.1 < fi.1 ∧ w x = (2 : Fin 3)) := by
                  intro x hx
                  have hne0 : x.1 ≠ i := fun hv => hx (Fin.ext hv)
                  by_cases hxlt : x.1 < i
                  · have hx1 : x.1 ≠ i + 1 := by omega
                    have hsx : s.toFun x = x := by dsimp [s, adjSwap]; simp only [hne0, hx1, ↓reduceIte]
                    have hxlt1 : x.1 < i + 1 := by omega
                    simp only [fi, fi1, hxlt, hxlt1, hsx]
                  · have hnot0 : ¬ (x.1 < i) := hxlt
                    have hnot1 : ¬ (x.1 < i + 1) := by omega
                    simp only [fi, fi1, hnot0, hnot1, false_and, decide_false]
                by_cases hw2 : w fi1 = (2 : Fin 3)
                · simp only [hw2, ↓reduceIte]
                  -- Differ only at x = fi: LHS is true, RHS is false
                  have hstep : ∀ (m : Nat) (p q : Fin m → Bool) (k : Fin m),
                      (∀ x, x ≠ k → p x = q x) → p k = true → q k = false →
                      finCount p = finCount q + 1 := by
                    intro m; induction m with
                    | zero => intro _ _ k; exact Fin.elim0 k
                    | succ m ihm =>
                        intro p q k hoth hpk hqk
                        dsimp [finCount]
                        by_cases hkl : k = Fin.last m
                        · subst hkl
                          rw [finCount_congr (fun x => hoth x.castSucc (fun h => by
                                have hv := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at hv; omega)),
                              hpk, hqk]; simp
                        · have hklt : k.1 < m := by have hv : k.1 ≠ m := fun hv => hkl (Fin.ext hv); omega
                          rw [hoth (Fin.last m) (fun h => hkl h.symm)]
                          have hkeq : (⟨k.1, hklt⟩ : Fin m).castSucc = k := Fin.ext rfl
                          have hsub := ihm (fun x => p x.castSucc) (fun x => q x.castSucc) ⟨k.1, hklt⟩
                            (fun x hx => hoth x.castSucc (fun h => hx (Fin.ext (by have hv := congrArg Fin.val h; exact hv))))
                            (by rw [hkeq]; exact hpk) (by rw [hkeq]; exact hqk)
                          omega
                  exact hstep n _ _ fi hdiff
                    (by dsimp [fi, fi1] at hsi hw2 ⊢; simp only [hsi]; have hlt : i < i + 1 := Nat.lt_succ_self i; simp only [hlt, hw2, and_self, decide_true])
                    (by dsimp [fi]; simp only [Nat.lt_irrefl, false_and, decide_false])
                · simp only [hw2, ↓reduceIte, Nat.add_zero]
                  apply finCount_congr; intro x
                  by_cases hx : x = fi
                  · subst hx; dsimp [fi, fi1] at hsi hw2 ⊢
                    simp only [hsi, hw2, and_false, Nat.lt_irrefl, false_and, decide_false]
                  · exact hdiff x hx
              rw [hset_i, hset_i1, hws_i, hws_i1, hsi, hdb]
              by_cases hw2 : w fi1 = (2 : Fin 3)
              · simp only [hw2, hwf, and_false, and_self, ↓reduceIte]; omega
              · simp only [hw2, hwf, and_false, false_and, ↓reduceIte]; omega
            · by_cases hji1 : j = fi1
              · rw [hji1] at hj ⊢
                have h12 : (1 : Fin 3) ≠ (2 : Fin 3) := by decide
                have hwf1 : w fi1 ≠ (2 : Fin 3) := by rw [hj]; exact h12
                have hset_i : wordSet (fun x => w (s.toFun x)) (s.toFun fi1) (2 : Fin 3) fi = (2 : Fin 3) := by
                  dsimp [wordSet]; rw [hsi1]; simp only [↓reduceIte]
                have hset_i1 : wordSet (fun x => w (s.toFun x)) (s.toFun fi1) (2 : Fin 3) fi1 = w fi := by
                  dsimp [wordSet]; rw [hsi1]
                  have hne : fi1 ≠ fi := fun h => by have hv := congrArg Fin.val h; dsimp [fi, fi1] at hv; omega
                  simp only [hne, ↓reduceIte]
                have hdb : wordDegBefore w fi1 =
                           wordDegBefore (fun x => w (s.toFun x)) fi + if w fi = (2 : Fin 3) then 1 else 0 := by
                  dsimp [wordDegBefore]
                  have hdiff : ∀ x : Fin n, x ≠ fi →
                      decide (x.1 < fi1.1 ∧ w x = (2 : Fin 3)) =
                      decide (x.1 < fi.1 ∧ w (s.toFun x) = (2 : Fin 3)) := by
                    intro x hx
                    have hne0 : x.1 ≠ i := fun hv => hx (Fin.ext hv)
                    by_cases hxlt : x.1 < i
                    · have hx1 : x.1 ≠ i + 1 := by omega
                      have hsx : s.toFun x = x := by dsimp [s, adjSwap]; simp only [hne0, hx1, ↓reduceIte]
                      have hxlt1 : x.1 < i + 1 := by omega
                      simp only [fi, fi1, hxlt, hxlt1, hsx]
                    · have hnot0 : ¬ (x.1 < i) := hxlt
                      have hnot1 : ¬ (x.1 < i + 1) := by omega
                      simp only [fi, fi1, hnot0, hnot1, false_and, decide_false]
                  by_cases hw2 : w fi = (2 : Fin 3)
                  · simp only [hw2, ↓reduceIte]
                    have hstep : ∀ (m : Nat) (p q : Fin m → Bool) (k : Fin m),
                        (∀ x, x ≠ k → p x = q x) → p k = true → q k = false →
                        finCount p = finCount q + 1 := by
                      intro m; induction m with
                      | zero => intro _ _ k; exact Fin.elim0 k
                      | succ m ihm =>
                          intro p q k hoth hpk hqk
                          dsimp [finCount]
                          by_cases hkl : k = Fin.last m
                          · subst hkl
                            rw [finCount_congr (fun x => hoth x.castSucc (fun h => by
                                  have hv := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at hv; omega)),
                                hpk, hqk]; simp
                          · have hklt : k.1 < m := by have hv : k.1 ≠ m := fun hv => hkl (Fin.ext hv); omega
                            rw [hoth (Fin.last m) (fun h => hkl h.symm)]
                            have hkeq : (⟨k.1, hklt⟩ : Fin m).castSucc = k := Fin.ext rfl
                            have hsub := ihm (fun x => p x.castSucc) (fun x => q x.castSucc) ⟨k.1, hklt⟩
                              (fun x hx => hoth x.castSucc (fun h => hx (Fin.ext (by have hv := congrArg Fin.val h; exact hv))))
                              (by rw [hkeq]; exact hpk) (by rw [hkeq]; exact hqk)
                            omega
                    exact hstep n _ _ fi hdiff
                      (by dsimp [fi, fi1] at hw2 ⊢; have hlt : i < i + 1 := Nat.lt_succ_self i; simp only [hlt, hw2, and_self, decide_true])
                      (by dsimp [fi]; simp only [Nat.lt_irrefl, false_and, decide_false])
                  · simp only [hw2, ↓reduceIte, Nat.add_zero]
                    apply finCount_congr; intro x
                    by_cases hx : x = fi
                    · subst hx; dsimp [fi, fi1] at hw2 ⊢
                      simp only [hw2, and_false, Nat.lt_irrefl, false_and, decide_false]
                    · exact hdiff x hx
                rw [hset_i, hset_i1, hws_i, hws_i1, hsi1, hdb]
                by_cases hw2 : w fi = (2 : Fin 3)
                · simp only [hw2, hwf1, false_and, and_self, ↓reduceIte]; omega
                · simp only [hw2, hwf1, and_false, ↓reduceIte]; omega
              · -- j ∉ {fi, fi1}: both koszulParity and wordDegBefore are unchanged!
                have hjne0 : j.1 ≠ i := fun hv => hji (Fin.ext hv)
                have hjne1 : j.1 ≠ i + 1 := fun hv => hji1 (Fin.ext hv)
                have hsj_fix : s.toFun j = j := by dsimp [s, adjSwap]; simp only [hjne0, hjne1, ↓reduceIte]
                have hset_i : wordSet (fun x => w (s.toFun x)) (s.toFun j) (2 : Fin 3) fi = w fi1 := by
                  dsimp [wordSet]; rw [hsj_fix]
                  have hne : fi ≠ j := fun h => hji h.symm
                  simp only [hne, ↓reduceIte, hsi]
                have hset_i1 : wordSet (fun x => w (s.toFun x)) (s.toFun j) (2 : Fin 3) fi1 = w fi := by
                  dsimp [wordSet]; rw [hsj_fix]
                  have hne : fi1 ≠ j := fun h => hji1 h.symm
                  simp only [hne, ↓reduceIte, hsi1]
                have hdb : wordDegBefore (fun x => w (s.toFun x)) j = wordDegBefore w j := by
                  dsimp [wordDegBefore]
                  calc finCount (fun x : Fin n => decide (x.1 < j.1 ∧ w (s.toFun x) = (2 : Fin 3)))
                      = finCount (fun x : Fin n => decide ((s.toFun x).1 < j.1 ∧ w (s.toFun x) = (2 : Fin 3))) := by
                          apply finCount_congr; intro x
                          have hiff : (x.1 < j.1) ↔ ((s.toFun x).1 < j.1) := by
                            dsimp [s, adjSwap]
                            by_cases hx0 : x.1 = i
                            · simp only [hx0, ↓reduceIte]; omega
                            · by_cases hx1 : x.1 = i + 1
                              · have hne : i + 1 ≠ i := by omega
                                simp only [hx1, hne, ↓reduceIte]; omega
                              · simp only [hx0, hx1, ↓reduceIte]
                          simp only [hiff]
                    _ = finCount (fun x : Fin n => decide (x.1 < j.1 ∧ w x = (2 : Fin 3))) :=
                          finCount_adjSwap i hi (fun x => decide (x.1 < j.1 ∧ w x = (2 : Fin 3)))
                rw [hset_i, hset_i1, hws_i, hws_i1, hsj_fix, hdb]
                by_cases h22 : w fi1 = (2 : Fin 3) ∧ w fi = (2 : Fin 3)
                · simp only [h22.1, h22.2, and_self, ↓reduceIte]; omega
                · simp only [h22, ↓reduceIte]; omega
          · simp only [hj, ↓reduceIte, R_mul_zero]
        · simp only [hw, ↓reduceIte]
    -- Bilinearity of mul
    · intro m n p q _ _ a1 a2 b; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = p + q
      · simp only [hw, ↓reduceIte, R_right_distrib]
      · simp only [hw, ↓reduceIte, R.add_zero]
    · intro m n p q _ _ r a b; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = p + q
      · simp only [hw, ↓reduceIte, R.mul_assoc]
      · simp only [hw, ↓reduceIte, R_mul_zero]
    · intro m n p q _ _ a b1 b2; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = p + q
      · simp only [hw, ↓reduceIte, R.left_distrib]
      · simp only [hw, ↓reduceIte, R.add_zero]
    · intro m n p q _ _ r a b; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = p + q
      · simp only [hw, ↓reduceIte]
        rw [← R.mul_assoc, R.mul_comm _ r, R.mul_assoc]
      · simp only [hw, ↓reduceIte, R_mul_zero]
    -- Graded Leibniz rule (3 cases)
    · -- p = 0, q + 1
      intro m n q _ _ a b; apply Subtype.ext; funext w
      have hre : ∀ {k1 k2 : Nat} (hn : m + n = m + n) (hk : k1 = k2)
          (x : (tensorBHTCA R).Carrier (m + n) k1) (u : Fin (m + n) → Fin 3),
          (reidx (A := tensorBHTCA R) hn hk x).1 u = x.1 u := by
        intro _ _ _ hk _ _; subst hk; rfl
      dsimp [tensorBHTCA] at hre ⊢
      simp only [hre]
      by_cases hw : wordDeg w = q
      · simp only [hw, ↓reduceIte]
        have hq0 : 0 + q = q := Nat.zero_add q
        rw [finSum_split]
        -- Left sum (i < m): wordDeg (wordLeft (wordSet w i 2)) = wordDeg (wordLeft w) + 1 ≠ 0, so a.1 = 0!
        have hl0 : finSum R (fun i : Fin m =>
            if w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (1 : Fin 3) then
              R.mul (signPow R (wordDegBefore w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩))
                (if wordDeg (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) = 0 + (q + 1) then
                  R.mul (a.1 (wordLeft (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3))))
                    (b.1 (wordRight (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3))))
                 else R.zero)
            else R.zero) = R.zero := by
          apply finSum_zero R; intro i
          by_cases hi : w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (1 : Fin 3)
          · simp only [hi, ↓reduceIte]
            by_cases hdeg : wordDeg (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) = 0 + (q + 1)
            · simp only [hdeg, ↓reduceIte]
              have hwl : wordLeft (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) =
                         wordSet (wordLeft w) i (2 : Fin 3) := by
                funext x; dsimp [wordLeft, wordSet]
                have hiff : ((⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ : Fin (m + n)) =
                             ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩) ↔ (x = i) :=
                  ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; exact hv),
                   fun h => Fin.ext (by subst h; rfl)⟩
                by_cases h : x = i
                · have h' := hiff.mpr h; rw [if_pos h', if_pos h]
                · have h' : (⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ : Fin (m + n)) ≠
                            ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ := fun hc => h (hiff.mp hc)
                  rw [if_neg h', if_neg h]
              have ha0 : a.1 (wordLeft (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3))) = R.zero := by
                apply a.2
                rw [hwl, wordDeg_set_1_to_2 (wordLeft w) i hi]
                omega
              rw [ha0, R_zero_mul, R_mul_zero]
            · simp only [hdeg, ↓reduceIte, R_mul_zero]
          · simp only [hi, ↓reduceIte]
        rw [hl0, R.zero_add]
        -- Right sum (j < n): matches a.1 (wordLeft w) * (d b).1 (wordRight w)
        by_cases hwl0 : wordDeg (wordLeft w) = 0
        · have hwrq : wordDeg (wordRight w) = q := by have := wordDeg_split w; omega
          simp only [hq0, hwrq, ↓reduceIte]
          rw [← finSum_smul]
          apply finSum_congr; intro j
          by_cases hj : wordRight w j = (1 : Fin 3)
          · have hj' : w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ = (1 : Fin 3) := hj
            simp only [hj, hj', ↓reduceIte]
            have hdeg : wordDeg (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) = 0 + (q + 1) := by
              rw [wordDeg_set_1_to_2 w _ hj', hw]; omega
            simp only [hdeg, ↓reduceIte]
            have hwl_eq : wordLeft (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) = wordLeft w := by
              funext x; dsimp [wordLeft, wordSet]
              have hne : (⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ : Fin (m + n)) ≠
                         ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ := fun h => by
                have hv := congrArg Fin.val h; dsimp only at hv; omega
              simp only [hne, ↓reduceIte]
            have hwr_eq : wordRight (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) =
                          wordSet (wordRight w) j (2 : Fin 3) := by
              funext x; dsimp [wordRight, wordSet]
              have hiff : ((⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ : Fin (m + n)) =
                           ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩) ↔ (x = j) :=
                ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega),
                 fun h => Fin.ext (by subst h; rfl)⟩
              by_cases h : x = j
              · have h' := hiff.mpr h; rw [if_pos h', if_pos h]
              · have h' : (⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ : Fin (m + n)) ≠
                          ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ := fun hc => h (hiff.mp hc)
                rw [if_neg h', if_neg h]
            have hdb : wordDegBefore w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ =
                       wordDegBefore (wordRight w) j := by
              dsimp [wordDegBefore]
              rw [finCount_split]
              have hl_eq : finCount (fun x : Fin m => decide (x.1 < m + j.1 ∧ w ⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3))) =
                           wordDeg (wordLeft w) := by
                apply finCount_congr; intro x
                have hlt : x.1 < m + j.1 := by omega
                simp only [hlt, true_and]; rfl
              rw [hl_eq, hwl0, Nat.zero_add]
              apply finCount_congr; intro x
              have hiff : (m + x.1 < m + j.1) ↔ (x.1 < j.1) := by omega
              simp only [hiff]; rfl
            rw [hwl_eq, hwr_eq, hdb, ← R.mul_assoc, R.mul_comm (signPow R _), R.mul_assoc]
          · have hj' : w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ ≠ (1 : Fin 3) := hj
            simp only [hj, hj', ↓reduceIte, R_mul_zero]
        · have ha0 : a.1 (wordLeft w) = R.zero := a.2 (wordLeft w) hwl0
          simp only [hq0, ↓reduceIte, ha0, R_zero_mul]
          apply finSum_zero R; intro j
          by_cases hj : w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ = (1 : Fin 3)
          · simp only [hj, ↓reduceIte]
            by_cases hdeg : wordDeg (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) = 0 + (q + 1)
            · simp only [hdeg, ↓reduceIte]
              have hwl_eq : wordLeft (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) = wordLeft w := by
                funext x; dsimp [wordLeft, wordSet]
                have hne : (⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ : Fin (m + n)) ≠
                           ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ := fun h => by
                  have hv := congrArg Fin.val h; dsimp only at hv; omega
                simp only [hne, ↓reduceIte]
              rw [hwl_eq, ha0, R_zero_mul, R_mul_zero]
            · simp only [hdeg, ↓reduceIte, R_mul_zero]
          · simp only [hj, ↓reduceIte]
      · have h0q : wordDeg w ≠ 0 + q := by omega
        simp only [hw, h0q, ↓reduceIte]
    · -- p + 1, q = 0
      intro m n p _ _ a b; apply Subtype.ext; funext w
      have hre : ∀ {k1 k2 : Nat} (hn : m + n = m + n) (hk : k1 = k2)
          (x : (tensorBHTCA R).Carrier (m + n) k1) (u : Fin (m + n) → Fin 3),
          (reidx (A := tensorBHTCA R) hn hk x).1 u = x.1 u := by
        intro _ _ _ hk _ _; subst hk; rfl
      dsimp [tensorBHTCA] at hre ⊢
      simp only [hre]
      by_cases hw : wordDeg w = p
      · simp only [hw, ↓reduceIte]
        rw [finSum_split]
        -- Right sum (j < n) vanishes because wordDeg (wordRight (wordSet w (m+j) 2)) ≠ 0 so b.1 = 0
        have hr0 : finSum R (fun j : Fin n =>
            if w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ = (1 : Fin 3) then
              R.mul (signPow R (wordDegBefore w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩))
                (if wordDeg (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) = p + 1 + 0 then
                  R.mul (a.1 (wordLeft (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3))))
                    (b.1 (wordRight (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3))))
                 else R.zero)
            else R.zero) = R.zero := by
          apply finSum_zero R; intro j
          by_cases hj : w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ = (1 : Fin 3)
          · simp only [hj, ↓reduceIte]
            by_cases hdeg : wordDeg (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) = p + 1 + 0
            · simp only [hdeg, ↓reduceIte]
              have hwr : wordRight (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) =
                         wordSet (wordRight w) j (2 : Fin 3) := by
                funext x; dsimp [wordRight, wordSet]
                have hiff : ((⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ : Fin (m + n)) =
                             ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩) ↔ (x = j) :=
                  ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega),
                   fun h => Fin.ext (by subst h; rfl)⟩
                by_cases h : x = j
                · have h' := hiff.mpr h; rw [if_pos h', if_pos h]
                · have h' : (⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ : Fin (m + n)) ≠
                            ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ := fun hc => h (hiff.mp hc)
                  rw [if_neg h', if_neg h]
              have hb0 : b.1 (wordRight (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3))) = R.zero := by
                apply b.2
                rw [hwr, wordDeg_set_1_to_2 (wordRight w) j hj]
                omega
              rw [hb0, R_mul_zero, R_mul_zero]
            · simp only [hdeg, ↓reduceIte, R_mul_zero]
          · simp only [hj, ↓reduceIte]
        rw [hr0, R.add_zero]
        by_cases hwr0 : wordDeg (wordRight w) = 0
        · have hwlp : wordDeg (wordLeft w) = p := by have := wordDeg_split w; omega
          simp only [hwlp, ↓reduceIte]
          rw [R.mul_comm _ (b.1 (wordRight w)), ← finSum_smul]
          apply finSum_congr; intro i
          by_cases hi : wordLeft w i = (1 : Fin 3)
          · have hi' : w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (1 : Fin 3) := hi
            simp only [hi, hi', ↓reduceIte]
            -- reidx already simplified by hre
            have hdeg : wordDeg (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) = p + 1 + 0 := by
              rw [wordDeg_set_1_to_2 w _ hi', hw]
            simp only [hdeg, ↓reduceIte]
            have hwl_eq : wordLeft (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) =
                          wordSet (wordLeft w) i (2 : Fin 3) := by
              funext x; dsimp [wordLeft, wordSet]
              have hiff : ((⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ : Fin (m + n)) =
                           ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩) ↔ (x = i) :=
                ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; exact hv),
                 fun h => Fin.ext (by subst h; rfl)⟩
              by_cases h : x = i
              · have h' := hiff.mpr h; rw [if_pos h', if_pos h]
              · have h' : (⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ : Fin (m + n)) ≠
                          ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ := fun hc => h (hiff.mp hc)
                rw [if_neg h', if_neg h]
            have hwr_eq : wordRight (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) = wordRight w := by
              funext x; dsimp [wordRight, wordSet]
              have hne : (⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ : Fin (m + n)) ≠
                         ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ := fun h => by
                have hv := congrArg Fin.val h; dsimp only at hv; omega
              simp only [hne, ↓reduceIte]
            have hdb : wordDegBefore w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ =
                       wordDegBefore (wordLeft w) i := by
              dsimp [wordDegBefore]
              rw [finCount_split]
              have hr_zero : finCount (fun x : Fin n => decide (m + x.1 < i.1 ∧ w ⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ = (2 : Fin 3))) = 0 := by
                apply finCount_zero; intro x
                have hnot : ¬ (m + x.1 < i.1) := by omega
                simp only [hnot, false_and, decide_false]
              rw [hr_zero, Nat.add_zero]; rfl
            rw [hwl_eq, hwr_eq, hdb, R.mul_comm (b.1 (wordRight w)), R.mul_assoc]
          · have hi' : w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ ≠ (1 : Fin 3) := hi
            simp only [hi, hi', ↓reduceIte, R_mul_zero]
        · have hb0 : b.1 (wordRight w) = R.zero := b.2 (wordRight w) hwr0
          simp only [hb0, R_mul_zero]
          apply finSum_zero R; intro i
          by_cases hi : w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (1 : Fin 3)
          · simp only [hi, ↓reduceIte]
            -- reidx already simplified by hre
            by_cases hdeg : wordDeg (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) = p + 1 + 0
            · simp only [hdeg, ↓reduceIte]
              have hwr_eq : wordRight (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) = wordRight w := by
                funext x; dsimp [wordRight, wordSet]
                have hne : (⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ : Fin (m + n)) ≠
                           ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ := fun h => by
                  have hv := congrArg Fin.val h; dsimp only at hv; omega
                simp only [hne, ↓reduceIte]
              rw [hwr_eq, hb0, R_mul_zero, R_mul_zero]
            · simp only [hdeg, ↓reduceIte, R_mul_zero]
          · simp only [hi, ↓reduceIte]
      · simp only [hw, ↓reduceIte]
    · -- p + 1, q + 1
      intro m n p q _ _ a b; apply Subtype.ext; funext w
      have hre : ∀ {k1 k2 : Nat} (hn : m + n = m + n) (hk : k1 = k2)
          (x : (tensorBHTCA R).Carrier (m + n) k1) (u : Fin (m + n) → Fin 3),
          (reidx (A := tensorBHTCA R) hn hk x).1 u = x.1 u := by
        intro _ _ _ hk _ _; subst hk; rfl
      dsimp [tensorBHTCA] at hre ⊢
      simp only [hre]
      by_cases hw : wordDeg w = (p + 1) + q
      · have hwpq : (p + 1) + q = p + (q + 1) := by omega
        simp only [hw, hwpq, ↓reduceIte]
        rw [finSum_split]
        congr 1
        · -- Left sum (i < m) = (d a).1 (wordLeft w) * b.1 (wordRight w)
          by_cases hwr : wordDeg (wordRight w) = q + 1
          · have hwl : wordDeg (wordLeft w) = p := by have := wordDeg_split w; omega
            simp only [hwl, ↓reduceIte]
            rw [R.mul_comm _ (b.1 (wordRight w)), ← finSum_smul]
            apply finSum_congr; intro i
            by_cases hi : wordLeft w i = (1 : Fin 3)
            · have hi' : w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (1 : Fin 3) := hi
              simp only [hi, hi', ↓reduceIte]
              have hdeg : wordDeg (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) = (p + 1) + (q + 1) := by
                rw [wordDeg_set_1_to_2 w _ hi', hw]; omega
              simp only [hdeg, ↓reduceIte]
              have hwl_eq : wordLeft (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) =
                            wordSet (wordLeft w) i (2 : Fin 3) := by
                funext x; dsimp [wordLeft, wordSet]
                have hiff : ((⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ : Fin (m + n)) =
                             ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩) ↔ (x = i) :=
                  ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; exact hv),
                   fun h => Fin.ext (by subst h; rfl)⟩
                by_cases h : x = i
                · have h' := hiff.mpr h; rw [if_pos h', if_pos h]
                · have h' : (⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ : Fin (m + n)) ≠
                            ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ := fun hc => h (hiff.mp hc)
                  rw [if_neg h', if_neg h]
              have hwr_eq : wordRight (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) = wordRight w := by
                funext x; dsimp [wordRight, wordSet]
                have hne : (⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ : Fin (m + n)) ≠
                           ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ := fun h => by
                  have hv := congrArg Fin.val h; dsimp only at hv; omega
                simp only [hne, ↓reduceIte]
              have hdb : wordDegBefore w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ =
                         wordDegBefore (wordLeft w) i := by
                dsimp [wordDegBefore]; rw [finCount_split]
                have hr_zero : finCount (fun x : Fin n => decide (m + x.1 < i.1 ∧ w ⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ = (2 : Fin 3))) = 0 := by
                  apply finCount_zero; intro x; have hnot : ¬ (m + x.1 < i.1) := by omega
                  simp only [hnot, false_and, decide_false]
                rw [hr_zero, Nat.add_zero]; rfl
              rw [hwl_eq, hwr_eq, hdb, R.mul_comm (b.1 (wordRight w)), R.mul_assoc]
            · have hi' : w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ ≠ (1 : Fin 3) := hi
              simp only [hi, hi', ↓reduceIte, R_mul_zero]
          · have hb0 : b.1 (wordRight w) = R.zero := b.2 (wordRight w) hwr
            rw [hb0, R_mul_zero]
            apply finSum_zero R; intro i
            by_cases hi : w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ = (1 : Fin 3)
            · simp only [hi, ↓reduceIte]
              by_cases hdeg : wordDeg (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) = (p + 1) + (q + 1)
              · simp only [hdeg, ↓reduceIte]
                have hwr_eq : wordRight (wordSet w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ (2 : Fin 3)) = wordRight w := by
                  funext x; dsimp [wordRight, wordSet]
                  have hne : (⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ : Fin (m + n)) ≠
                             ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩ := fun h => by
                    have hv := congrArg Fin.val h; dsimp only at hv; omega
                  simp only [hne, ↓reduceIte]
                rw [hwr_eq, hb0, R_mul_zero, R_mul_zero]
              · simp only [hdeg, ↓reduceIte, R_mul_zero]
            · simp only [hi, ↓reduceIte]
        · -- Right sum (j < n) = signPow (p + 1) * (a.1 (wordLeft w) * (d b).1 (wordRight w))
          by_cases hwl : wordDeg (wordLeft w) = p + 1
          · have hwr : wordDeg (wordRight w) = q := by have := wordDeg_split w; omega
            simp only [hwr, ↓reduceIte]
            rw [← R.mul_assoc, ← finSum_smul]
            apply finSum_congr; intro j
            by_cases hj : wordRight w j = (1 : Fin 3)
            · have hj' : w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ = (1 : Fin 3) := hj
              simp only [hj, hj', ↓reduceIte]
              have hdeg : wordDeg (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) = (p + 1) + (q + 1) := by
                rw [wordDeg_set_1_to_2 w _ hj', hw]; omega
              simp only [hdeg, ↓reduceIte]
              have hwl_eq : wordLeft (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) = wordLeft w := by
                funext x; dsimp [wordLeft, wordSet]
                have hne : (⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ : Fin (m + n)) ≠
                           ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ := fun h => by
                  have hv := congrArg Fin.val h; dsimp only at hv; omega
                simp only [hne, ↓reduceIte]
              have hwr_eq : wordRight (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) =
                            wordSet (wordRight w) j (2 : Fin 3) := by
                funext x; dsimp [wordRight, wordSet]
                have hiff : ((⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ : Fin (m + n)) =
                             ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩) ↔ (x = j) :=
                  ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega),
                   fun h => Fin.ext (by subst h; rfl)⟩
                by_cases h : x = j
                · have h' := hiff.mpr h; rw [if_pos h', if_pos h]
                · have h' : (⟨m + x.1, Nat.add_lt_add_left x.2 m⟩ : Fin (m + n)) ≠
                            ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ := fun hc => h (hiff.mp hc)
                  rw [if_neg h', if_neg h]
              have hdb : wordDegBefore w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ =
                         (p + 1) + wordDegBefore (wordRight w) j := by
                dsimp [wordDegBefore]; rw [finCount_split]
                have hl_eq : finCount (fun x : Fin m => decide (x.1 < m + j.1 ∧ w ⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ = (2 : Fin 3))) =
                             wordDeg (wordLeft w) := by
                  apply finCount_congr; intro x
                  have hlt : x.1 < m + j.1 := by omega
                  simp only [hlt, true_and]; rfl
                rw [hl_eq, hwl]
                congr 1
                apply finCount_congr; intro x
                have hiff : (m + x.1 < m + j.1) ↔ (x.1 < j.1) := by omega
                simp only [hiff]; rfl
              rw [hwl_eq, hwr_eq, hdb, signPow_add]
              calc R.mul (R.mul (signPow R (p + 1)) (signPow R (wordDegBefore (wordRight w) j)))
                         (R.mul (a.1 (wordLeft w)) (b.1 (wordSet (wordRight w) j (2 : Fin 3))))
                  = R.mul (signPow R (p + 1))
                      (R.mul (signPow R (wordDegBefore (wordRight w) j))
                        (R.mul (a.1 (wordLeft w)) (b.1 (wordSet (wordRight w) j (2 : Fin 3))))) := R.mul_assoc _ _ _
                _ = R.mul (signPow R (p + 1))
                      (R.mul (a.1 (wordLeft w))
                        (R.mul (signPow R (wordDegBefore (wordRight w) j)) (b.1 (wordSet (wordRight w) j (2 : Fin 3))))) := by
                      congr 1; rw [← R.mul_assoc, R.mul_comm (signPow R _), R.mul_assoc]
                _ = R.mul (R.mul (signPow R (p + 1)) (a.1 (wordLeft w)))
                      (R.mul (signPow R (wordDegBefore (wordRight w) j)) (b.1 (wordSet (wordRight w) j (2 : Fin 3)))) :=
                      (R.mul_assoc _ _ _).symm
            · have hj' : w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ ≠ (1 : Fin 3) := hj
              simp only [hj, hj', ↓reduceIte, R_mul_zero]
          · have ha0 : a.1 (wordLeft w) = R.zero := a.2 (wordLeft w) hwl
            rw [ha0, R_zero_mul, R_mul_zero]
            apply finSum_zero R; intro j
            by_cases hj : w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ = (1 : Fin 3)
            · simp only [hj, ↓reduceIte]
              by_cases hdeg : wordDeg (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) = (p + 1) + (q + 1)
              · simp only [hdeg, ↓reduceIte]
                have hwl_eq : wordLeft (wordSet w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ (2 : Fin 3)) = wordLeft w := by
                  funext x; dsimp [wordLeft, wordSet]
                  have hne : (⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right m n)⟩ : Fin (m + n)) ≠
                             ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩ := fun h => by
                    have hv := congrArg Fin.val h; dsimp only at hv; omega
                  simp only [hne, ↓reduceIte]
                rw [hwl_eq, ha0, R_zero_mul, R_mul_zero]
              · simp only [hdeg, ↓reduceIte, R_mul_zero]
            · simp only [hj, ↓reduceIte]
      · have hwpq : wordDeg w ≠ p + (q + 1) := by omega
        simp only [hw, hwpq, ↓reduceIte, R_mul_zero, R.add_zero]
    -- S_m x S_n equivariance
    · intro m n p q _ _ σ τ a b; apply Subtype.ext; funext w
      dsimp [tensorBHTCA]
      by_cases hw : wordDeg w = p + q
      · have hw' : wordDeg (fun i => w ((permSum σ τ).toFun i)) = p + q := by rw [wordDeg_perm, hw]
        simp only [hw, hw', ↓reduceIte]
        have hwl_eq : wordLeft (fun i => w ((permSum σ τ).toFun i)) =
                      fun i => wordLeft w (σ.toFun i) := by
          funext i; dsimp [wordLeft, permSum]; simp only [i.2, ↓reduceDIte]
        have hwr_eq : wordRight (fun i => w ((permSum σ τ).toFun i)) =
                      fun j => wordRight w (τ.toFun j) := by
          funext j; dsimp [wordRight, permSum]
          have hnot : ¬ (m + j.1 < m) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only
          have hsub : (⟨m + j.1 - m, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          rw [hsub]
        by_cases hwl : wordDeg (wordLeft w) = p
        · have hwr : wordDeg (wordRight w) = q := by have := wordDeg_split w; omega
          simp only [hwl, hwr, ↓reduceIte]
          rw [hwl_eq, hwr_eq, signPow_mod R (koszulParity_permSum σ τ _), signPow_add,
              hwl_eq, hwr_eq]
          calc R.mul (R.mul (signPow R (koszulParity σ (fun i => wordLeft w (σ.toFun i)))) (a.1 (fun i => wordLeft w (σ.toFun i))))
                     (R.mul (signPow R (koszulParity τ (fun j => wordRight w (τ.toFun j)))) (b.1 (fun j => wordRight w (τ.toFun j))))
              = R.mul (signPow R (koszulParity σ (fun i => wordLeft w (σ.toFun i))))
                  (R.mul (a.1 (fun i => wordLeft w (σ.toFun i)))
                    (R.mul (signPow R (koszulParity τ (fun j => wordRight w (τ.toFun j)))) (b.1 (fun j => wordRight w (τ.toFun j))))) :=
                  R.mul_assoc _ _ _
            _ = R.mul (signPow R (koszulParity σ (fun i => wordLeft w (σ.toFun i))))
                  (R.mul (signPow R (koszulParity τ (fun j => wordRight w (τ.toFun j))))
                    (R.mul (a.1 (fun i => wordLeft w (σ.toFun i))) (b.1 (fun j => wordRight w (τ.toFun j))))) := by
                  congr 1; rw [← R.mul_assoc, R.mul_comm (a.1 _), R.mul_assoc]
            _ = R.mul (R.mul (signPow R (koszulParity σ (fun i => wordLeft w (σ.toFun i))))
                             (signPow R (koszulParity τ (fun j => wordRight w (τ.toFun j)))))
                  (R.mul (a.1 (fun i => wordLeft w (σ.toFun i))) (b.1 (fun j => wordRight w (τ.toFun j)))) :=
                  (R.mul_assoc _ _ _).symm
        · have hwl' : wordDeg (wordLeft (fun i => w ((permSum σ τ).toFun i))) ≠ p := by
            rw [hwl_eq, wordDeg_perm]; exact hwl
          simp only [hwl, ↓reduceIte, R_zero_mul]
          rw [a.2 _ hwl', R_zero_mul, R_mul_zero]
      · simp only [hw, ↓reduceIte]
    -- Strict associativity
    · intro m n l p q r _ _ _ a b c; apply Subtype.ext; funext w
      have hre : ∀ (n1 n2 k1 k2 : Nat) (hn : n1 = n2) (hk : k1 = k2)
          (x : (tensorBHTCA R).Carrier n1 k1) (u : Fin n2 → Fin 3),
          (reidx (A := tensorBHTCA R) hn hk x).1 u =
            x.1 (fun i => u ⟨i.1, by omega⟩) := by
        intro n1 n2 k1 k2 hn hk x u; subst hn; subst hk; rfl
      rw [hre]
      dsimp [tensorBHTCA]
      have hdeg_eq : wordDeg (fun i : Fin ((m + n) + l) => w ⟨i.1, by omega⟩) = wordDeg w := by
        have h : ∀ (a b : Nat) (hab : a = b) (u : Fin b → Fin 3),
            wordDeg (fun i : Fin a => u ⟨i.1, by omega⟩) = wordDeg u := by
          intro a b hab u; subst hab; rfl
        exact h ((m + n) + l) (m + (n + l)) (Nat.add_assoc m n l) w
      by_cases hw : wordDeg w = p + (q + r)
      · have hw' : wordDeg (fun i : Fin ((m + n) + l) => w ⟨i.1, by omega⟩) = (p + q) + r := by
          rw [hdeg_eq, hw]; omega
        simp only [hw, hw', ↓reduceIte]
        have h1 : wordLeft (wordLeft (fun i : Fin ((m + n) + l) => w ⟨i.1, by omega⟩)) = wordLeft w := rfl
        have h2 : wordRight (wordLeft (fun i : Fin ((m + n) + l) => w ⟨i.1, by omega⟩)) = wordLeft (wordRight w) := rfl
        have h3 : wordRight (fun i : Fin ((m + n) + l) => w ⟨i.1, by omega⟩) = wordRight (wordRight w) := by
          funext i; dsimp [wordRight]; congr 1; apply Fin.ext; dsimp only; omega
        rw [h1, h2, h3]
        by_cases hp : wordDeg (wordLeft w) = p
        · by_cases hq : wordDeg (wordLeft (wordRight w)) = q
          · have hpq : wordDeg (wordLeft (fun i : Fin ((m + n) + l) => w ⟨i.1, by omega⟩)) = p + q := by
              rw [wordDeg_split, h1, h2, hp, hq]
            have hqr : wordDeg (wordRight w) = q + r := by have := wordDeg_split w; omega
            simp only [hpq, hqr, ↓reduceIte, R.mul_assoc]
          · have hqr : wordDeg (wordRight w) = q + r := by have := wordDeg_split w; omega
            have hb0 : b.1 (wordLeft (wordRight w)) = R.zero := b.2 _ hq
            simp only [hqr, ↓reduceIte, hb0, R_zero_mul, R_mul_zero]
            by_cases hpq : wordDeg (wordLeft (fun i : Fin ((m + n) + l) => w ⟨i.1, by omega⟩)) = p + q
            · simp only [hpq, ↓reduceIte, R_zero_mul]
            · simp only [hpq, ↓reduceIte, R_zero_mul]
        · have ha0 : a.1 (wordLeft w) = R.zero := a.2 _ hp
          rw [ha0, R_zero_mul]
          by_cases hpq : wordDeg (wordLeft (fun i : Fin ((m + n) + l) => w ⟨i.1, by omega⟩)) = p + q
          · simp only [hpq, ↓reduceIte, R_zero_mul]
          · simp only [hpq, ↓reduceIte, R_zero_mul]
      · have hw' : wordDeg (fun i : Fin ((m + n) + l) => w ⟨i.1, by omega⟩) ≠ (p + q) + r := by
          rw [hdeg_eq]; omega
        simp only [hw, hw', ↓reduceIte]
    -- Twisted graded-commutativity
    · intro m n p q _ _ a b; apply Subtype.ext; funext w
      have hre : ∀ (n1 n2 k1 k2 : Nat) (hn : n1 = n2) (hk : k1 = k2)
          (x : (tensorBHTCA R).Carrier n1 k1) (u : Fin n2 → Fin 3),
          (reidx (A := tensorBHTCA R) hn hk x).1 u =
            x.1 (fun i => u ⟨i.1, by omega⟩) := by
        intro n1 n2 k1 k2 hn hk x u; subst hn; subst hk; rfl
      rw [hre]
      dsimp [tensorBHTCA]
      have hdeg_eq : wordDeg (fun i : Fin (n + m) => w ⟨i.1, by omega⟩) = wordDeg w := by
        have h : ∀ (a b : Nat) (hab : a = b) (u : Fin b → Fin 3),
            wordDeg (fun i : Fin a => u ⟨i.1, by omega⟩) = wordDeg u := by
          intro a b hab u; subst hab; rfl
        exact h (n + m) (m + n) (Nat.add_comm n m) w
      by_cases hw : wordDeg w = p + q
      · have hw' : wordDeg (fun i : Fin (n + m) => w ⟨i.1, by omega⟩) = q + p := by
          rw [hdeg_eq, hw]; omega
        have hwbox : wordDeg (fun i => w ((boxPerm m n).toFun i)) = p + q := by
          rw [wordDeg_perm, hw]
        simp only [hw, hw', hwbox, ↓reduceIte]
        have hwl_box : wordLeft (fun i => w ((boxPerm m n).toFun i)) =
                       wordRight (fun i : Fin (n + m) => w ⟨i.1, by omega⟩) := by
          funext i; dsimp [wordLeft, wordRight, boxPerm]; simp only [i.2, ↓reduceDIte]
        have hwr_box : wordRight (fun i => w ((boxPerm m n).toFun i)) =
                       wordLeft (fun i : Fin (n + m) => w ⟨i.1, by omega⟩) := by
          funext j; dsimp [wordLeft, wordRight, boxPerm]
          have hnot : ¬ (m + j.1 < m) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        rw [hwl_box, hwr_box]
        by_cases ha : wordDeg (wordRight (fun i : Fin (n + m) => w ⟨i.1, by omega⟩)) = p
        · have hb : wordDeg (wordLeft (fun i : Fin (n + m) => w ⟨i.1, by omega⟩)) = q := by
            have := wordDeg_split (fun i : Fin (n + m) => w ⟨i.1, by omega⟩); omega
          rw [← R.mul_assoc, signPow_mod R (koszulParity_boxPerm (fun i => w ((boxPerm m n).toFun i))),
              hwl_box, hwr_box, ha, hb, signPow_mul_self, R.one_mul, R.mul_comm]
        · rw [a.2 _ ha, R_mul_zero, R_zero_mul, R_mul_zero, R_mul_zero]
      · have hw' : wordDeg (fun i : Fin (n + m) => w ⟨i.1, by omega⟩) ≠ q + p := by
          rw [hdeg_eq]; omega
        simp only [hw, hw', ↓reduceIte, R_mul_zero]
  -- Prove IsStrongHTCA (tensorBHTCA R) (tensorBInv R)
  have hStrong : IsStrongHTCA (tensorBHTCA R) (tensorBInv R) := by
    refine ⟨hDg, fun n hn => ⟨?_, ?_, ?_⟩⟩
    -- tensorBInv is a chain map
    · refine ⟨?_, ?_, ?_⟩
      · intro k a b; apply Subtype.ext; funext v; rfl
      · intro k r a; apply Subtype.ext; funext v; rfl
      · intro k a; apply Subtype.ext; funext v
        dsimp [tensorBInv, tensorBHTCA]
        have hdeg : wordDeg (wordSnoc v (0 : Fin 3)) = wordDeg v := by
          dsimp [wordDeg, finCount, wordSnoc, Fin.last]
          have hlt : ¬ (n < n) := Nat.lt_irrefl n
          simp only [hlt, ↓reduceDIte]
          have h02 : (0 : Fin 3) ≠ (2 : Fin 3) := by decide
          simp only [h02, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          apply finCount_congr; intro i
          simp only [i.2, ↓reduceIte]
        rw [hdeg]
        by_cases hv : wordDeg v = k
        · simp only [hv, ↓reduceIte]
          dsimp [finSum]
          have hlast : ¬ (wordSnoc v (0 : Fin 3) (Fin.last n) = (1 : Fin 3)) := by
            dsimp [wordSnoc, Fin.last]
            have hlt : ¬ (n < n) := Nat.lt_irrefl n
            simp only [hlt, ↓reduceDIte]; decide
          simp only [hlast, ↓reduceIte, R.add_zero]
          apply finSum_congr; intro i
          have hi : (Fin.castSucc i).1 < n := i.2
          have hsnoc_i : wordSnoc v (0 : Fin 3) i.castSucc = v i := by
            dsimp [wordSnoc, Fin.castSucc]; simp only [i.2, ↓reduceIte]
          rw [hsnoc_i]
          by_cases hvi : v i = (1 : Fin 3)
          · simp only [hvi, ↓reduceIte]
            have hdb : wordDegBefore (wordSnoc v (0 : Fin 3)) i.castSucc = wordDegBefore v i := by
              dsimp [wordDegBefore, finCount]
              have hnot : ¬ (n < i.1) := by omega
              simp only [hnot, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              apply finCount_congr; intro x
              have hx : (Fin.castSucc x).1 < n := x.2
              have hsn : wordSnoc v (0 : Fin 3) x.castSucc = v x := by
                dsimp [wordSnoc, Fin.castSucc]; simp only [x.2, ↓reduceIte]
              rw [hsn]
            have hset : wordSet (wordSnoc v (0 : Fin 3)) i.castSucc (2 : Fin 3) =
                        wordSnoc (wordSet v i (2 : Fin 3)) (0 : Fin 3) := by
              funext x; dsimp [wordSet, wordSnoc]
              by_cases hx : x.1 < n
              · simp only [hx, ↓reduceDIte]
                have hiff : (x = i.castSucc) ↔ (⟨x.1, hx⟩ = i) :=
                  ⟨fun h => by have hv := congrArg Fin.val h; exact Fin.ext hv,
                   fun h => by have hv := congrArg Fin.val h; exact Fin.ext hv⟩
                by_cases h : x = i.castSucc
                · have h' : (⟨x.1, hx⟩ : Fin n) = i := hiff.mp h
                  rw [if_pos h, if_pos h']
                · have h' : (⟨x.1, hx⟩ : Fin n) ≠ i := fun hc => h (hiff.mpr hc)
                  rw [if_neg h, if_neg h']
              · have hne : x ≠ i.castSucc := fun h => by
                  have hv := congrArg Fin.val h; dsimp [Fin.castSucc] at hv; omega
                simp only [hx, hne, ↓reduceDIte, ↓reduceIte]
            rw [hdb, hset]
          · simp only [hvi, ↓reduceIte]
        · simp only [hv, ↓reduceIte]
    -- s ∘ r = id (literally equal!)
    · have hsr_eq : (fun k x => tensorBInv R n k (rMap (tensorBHTCA R) n k x)) = (fun _ x => x) := by
        funext k x; apply Subtype.ext; funext v
        dsimp [tensorBInv, rMap, tensorBHTCA]
        have hdeg : wordDeg (wordSnoc v (0 : Fin 3)) = wordDeg v := by
          dsimp [wordDeg, finCount, wordSnoc, Fin.last]
          have hlt : ¬ (n < n) := Nat.lt_irrefl n
          simp only [hlt, ↓reduceDIte]
          have h02 : (0 : Fin 3) ≠ (2 : Fin 3) := by decide
          simp only [h02, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          apply finCount_congr; intro i
          simp only [i.2, ↓reduceIte]
        rw [hdeg]
        by_cases hv : wordDeg v = k
        · have hwl : wordLeft (wordSnoc v (0 : Fin 3)) = v := by
            funext i; dsimp [wordLeft, wordSnoc]; simp only [i.2, ↓reduceIte]
          have hwr0 : wordRight (wordSnoc v (0 : Fin 3)) (0 : Fin 1) = (0 : Fin 3) := by
            dsimp [wordRight, wordSnoc]
            have hnot : ¬ (n < n) := Nat.lt_irrefl n
            simp only [hnot, ↓reduceDIte]
          simp only [hv, hwl, hwr0, ↓reduceIte, R.mul_one]
        · simp only [hv, ↓reduceIte]; exact (x.2 v hv).symm
      rw [hsr_eq]
      exact chainHomotopy_refl hDg hn _
    -- r ∘ s ≃ id via explicit contracting homotopy h_n on last factor!
    · -- Define h_n k g w = if wordDeg w = k + 1 ∧ w (Fin.last n) = 2 then (-1)^{wordDeg (wordLeft w)} * g (wordSet w (Fin.last n) 1) else 0
      let h : ∀ k, TensorBCarrier R (n + 1) k → TensorBCarrier R (n + 1) (k + 1) :=
        fun k g =>
          ⟨fun w =>
            if wordDeg w = k + 1 ∧ w (Fin.last n) = (2 : Fin 3) then
              R.mul (signPow R (wordDeg (wordLeft (n := 1) w)))
                (R.neg (g.1 (wordSet w (Fin.last n) (1 : Fin 3))))
            else R.zero,
           fun w hw => by
             dsimp only
             have hf : ¬ (wordDeg w = k + 1 ∧ w (Fin.last n) = (2 : Fin 3)) := fun hc => hw hc.1
             simp only [hf, ↓reduceIte]⟩
      refine ⟨h, ?_, ?_, ?_, ?_⟩
      · intro k a b; apply Subtype.ext; funext w
        dsimp [h, tensorBHTCA]
        by_cases hc : wordDeg w = k + 1 ∧ w (Fin.last n) = (2 : Fin 3)
        · simp only [hc.1, hc.2, and_self, ↓reduceIte]
          have hneg_add : ∀ x y : R.Carrier, R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
            intro x y; symm; apply R_neg_unique R
            calc R.add (R.add x y) (R.add (R.neg x) (R.neg y))
                = R.add x (R.add (R.add y (R.neg y)) (R.neg x)) := by
                    rw [R.add_assoc, R.add_assoc]; congr 1
                    rw [R.add_comm (R.neg x) (R.neg y), ← R.add_assoc]
              _ = R.add x (R.neg x) := by rw [R_add_neg_cancel, R.zero_add]
              _ = R.zero := R_add_neg_cancel R x
          rw [hneg_add, R.left_distrib]
        · simp only [hc, ↓reduceIte, R.add_zero]
      · intro k r a; apply Subtype.ext; funext w
        dsimp [h, tensorBHTCA]
        by_cases hc : wordDeg w = k + 1 ∧ w (Fin.last n) = (2 : Fin 3)
        · simp only [hc.1, hc.2, and_self, ↓reduceIte]
          rw [R_mul_neg, R_mul_neg, R_mul_neg, ← R.mul_assoc, R.mul_comm (signPow R _) r, R.mul_assoc]
        · simp only [hc, ↓reduceIte, R_mul_zero]
      -- Homotopy identity at degree 0
      · intro x; apply Subtype.ext; funext w
        dsimp [h, rMap, tensorBInv, tensorBHTCA]
        by_cases hw : wordDeg w = 0
        · simp only [hw, ↓reduceIte]
          -- Since wordDeg w = 0, w i ≠ 2 for all i, so w (Fin.last n) ∈ {0, 1}!
          have hlast_ne2 : w (Fin.last n) ≠ (2 : Fin 3) := by
            intro h2
            have hpos : 1 ≤ wordDeg w := by
              dsimp [wordDeg, finCount]; simp only [h2, decide_true, ↓reduceIte]; omega
            omega
          have hlast01 : w (Fin.last n) = (0 : Fin 3) ∨ w (Fin.last n) = (1 : Fin 3) := by
            have hlt := (w (Fin.last n)).2
            have hne : (w (Fin.last n)).1 ≠ 2 := fun hv => hlast_ne2 (Fin.ext hv)
            have hcases : (w (Fin.last n)).1 = 0 ∨ (w (Fin.last n)).1 = 1 := by omega
            rcases hcases with h0 | h1
            · left; exact Fin.ext h0
            · right; exact Fin.ext h1
          have hwr0 : wordRight (m := n) (n := 1) w (0 : Fin 1) = w (Fin.last n) := rfl
          simp only [hwr0]
          dsimp [finSum]
          -- Prefix sum (i < n): for every i < n, wordSet w i.castSucc 2 still has last entry w (Fin.last n) ≠ 2, so h = 0!
          have hpref0 : finSum R (fun i : Fin n =>
              if w i.castSucc = (1 : Fin 3) then
                R.mul (signPow R (wordDegBefore w i.castSucc))
                  (if wordDeg (wordSet w i.castSucc (2 : Fin 3)) = 1 ∧
                      wordSet w i.castSucc (2 : Fin 3) (Fin.last n) = (2 : Fin 3) then
                    R.mul (signPow R (wordDeg (wordLeft (n := 1) (wordSet w i.castSucc (2 : Fin 3)))))
                      (R.neg (x.1 (wordSet (wordSet w i.castSucc (2 : Fin 3)) (Fin.last n) (1 : Fin 3))))
                   else R.zero)
              else R.zero) = R.zero := by
            apply finSum_zero R; intro i
            by_cases hi : w i.castSucc = (1 : Fin 3)
            · simp only [hi, ↓reduceIte]
              have hne : Fin.last n ≠ i.castSucc := fun heq => by
                have hv := congrArg Fin.val heq; dsimp [Fin.last, Fin.castSucc] at hv; omega
              have hlast_eq : wordSet w i.castSucc (2 : Fin 3) (Fin.last n) = w (Fin.last n) := by
                dsimp [wordSet]; simp only [hne, ↓reduceIte]
              rw [hlast_eq]
              have hf : ¬ (wordDeg (wordSet w i.castSucc (2 : Fin 3)) = 1 ∧ w (Fin.last n) = (2 : Fin 3)) :=
                fun hc => hlast_ne2 hc.2
              simp only [hf, ↓reduceIte, R_mul_zero]
            · simp only [hi, ↓reduceIte]
          rw [hpref0, R.zero_add]
          rcases hlast01 with hl0 | hl1
          · have hsnoc : wordSnoc (wordLeft (n := 1) w) (0 : Fin 3) = w := by
              funext i; dsimp [wordSnoc, wordLeft]
              by_cases hi : i.1 < n
              · simp only [hi, ↓reduceIte]
              · have heq : i = Fin.last n := Fin.ext (by dsimp [Fin.last]; omega)
                subst heq; simp only [hi, ↓reduceIte, hl0]
            have h01 : (0 : Fin 3) ≠ (1 : Fin 3) := by decide
            simp only [hl0, hsnoc, h01, ↓reduceIte, R.mul_one, R_add_neg_cancel]
          · have h10 : (1 : Fin 3) ≠ (0 : Fin 3) := by decide
            have hdeg1 : wordDeg (wordSet w (Fin.last n) (2 : Fin 3)) = 1 := by
              rw [wordDeg_set_1_to_2 w (Fin.last n) hl1, hw]
            have hset_last : wordSet w (Fin.last n) (2 : Fin 3) (Fin.last n) = (2 : Fin 3) := by
              dsimp [wordSet]; simp only [↓reduceIte]
            have hset_back : wordSet (wordSet w (Fin.last n) (2 : Fin 3)) (Fin.last n) (1 : Fin 3) = w := by
              funext i; dsimp [wordSet]
              by_cases hi : i = Fin.last n
              · subst hi; simp only [↓reduceIte, hl1]
              · simp only [hi, ↓reduceIte]
            have hdb_eq : wordDegBefore w (Fin.last n) =
                          wordDeg (wordLeft (n := 1) (wordSet w (Fin.last n) (2 : Fin 3))) := by
              dsimp [wordDegBefore, wordDeg, finCount]
              have hnot : ¬ (n < n) := Nat.lt_irrefl n
              simp only [hnot, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              apply finCount_congr; intro i
              have hlt : i.1 < n := i.2
              have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n 1)⟩ : Fin (n + 1)) ≠ Fin.last n := fun h => by
                have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; omega
              dsimp [wordLeft, wordSet]
              simp only [hlt, true_and, hne, ↓reduceIte]; rfl
            simp only [hl1, h10, hdeg1, hset_last, hset_back, and_self, ↓reduceIte,
                       R_mul_zero, R.zero_add, ← R.mul_assoc, hdb_eq, signPow_mul_self, R.one_mul]
        · simp only [hw, ↓reduceIte, x.2 w hw, R_neg_zero, R.add_zero]
      -- Homotopy identity at degree k + 1
      · intro k x; apply Subtype.ext; funext w
        dsimp [h, rMap, tensorBInv, tensorBHTCA]
        by_cases hw : wordDeg w = k + 1
        · simp only [hw, ↓reduceIte]
          have hwr0 : wordRight (m := n) (n := 1) w (0 : Fin 1) = w (Fin.last n) := rfl
          simp only [hwr0]
          have hlast_cases : w (Fin.last n) = (0 : Fin 3) ∨
                             w (Fin.last n) = (1 : Fin 3) ∨
                             w (Fin.last n) = (2 : Fin 3) := by
            have hlt := (w (Fin.last n)).2
            have hc : (w (Fin.last n)).1 = 0 ∨ (w (Fin.last n)).1 = 1 ∨ (w (Fin.last n)).1 = 2 := by omega
            rcases hc with h0 | h1 | h2
            · left; exact Fin.ext h0
            · right; left; exact Fin.ext h1
            · right; right; exact Fin.ext h2
          rcases hlast_cases with hl0 | hl1 | hl2
          · -- w (Fin.last n) = 0: both LHS and RHS are 0!
            have hsnoc : wordSnoc (wordLeft (n := 1) w) (0 : Fin 3) = w := by
              funext i; dsimp [wordSnoc, wordLeft]
              by_cases hi : i.1 < n
              · simp only [hi, ↓reduceIte]
              · have heq : i = Fin.last n := Fin.ext (by dsimp [Fin.last]; omega)
                subst heq; simp only [hi, ↓reduceIte, hl0]
            have h02 : (0 : Fin 3) ≠ (2 : Fin 3) := by decide
            simp only [hl0, hsnoc, h02, and_false, ↓reduceIte, R.mul_one, R_add_neg_cancel, R.add_zero]
            symm
            apply finSum_zero R; intro i
            by_cases hi : w i = (1 : Fin 3)
            · simp only [hi, ↓reduceIte]
              have hne : Fin.last n ≠ i := fun heq => by subst heq; rw [hl0] at hi; exact (by decide : (0 : Fin 3) ≠ (1 : Fin 3)) hi
              have hlast_eq : wordSet w i (2 : Fin 3) (Fin.last n) = (0 : Fin 3) := by
                dsimp [wordSet]; simp only [hne, ↓reduceIte, hl0]
              rw [hlast_eq]
              simp only [h02, and_false, ↓reduceIte, R_mul_zero]
            · simp only [hi, ↓reduceIte]
          · -- w (Fin.last n) = 1: LHS = -x w, RHS = -x w (from i = Fin.last n term; i < n terms vanish since last = 1 ≠ 2)
            have h10 : (1 : Fin 3) ≠ (0 : Fin 3) := by decide
            have h12 : (1 : Fin 3) ≠ (2 : Fin 3) := by decide
            simp only [hl1, h10, h12, and_false, ↓reduceIte, R_mul_zero, R.zero_add, R.add_zero]
            dsimp [finSum]
            have hpref0 : finSum R (fun i : Fin n =>
                if w i.castSucc = (1 : Fin 3) then
                  R.mul (signPow R (wordDegBefore w i.castSucc))
                    (if wordDeg (wordSet w i.castSucc (2 : Fin 3)) = k + 2 ∧
                        wordSet w i.castSucc (2 : Fin 3) (Fin.last n) = (2 : Fin 3) then
                      R.mul (signPow R (wordDeg (wordLeft (n := 1) (wordSet w i.castSucc (2 : Fin 3)))))
                        (R.neg (x.1 (wordSet (wordSet w i.castSucc (2 : Fin 3)) (Fin.last n) (1 : Fin 3))))
                     else R.zero)
                else R.zero) = R.zero := by
              apply finSum_zero R; intro i
              by_cases hi : w i.castSucc = (1 : Fin 3)
              · simp only [hi, ↓reduceIte]
                have hne : Fin.last n ≠ i.castSucc := fun heq => by
                  have hv := congrArg Fin.val heq; dsimp [Fin.last, Fin.castSucc] at hv; omega
                have hlast_eq : wordSet w i.castSucc (2 : Fin 3) (Fin.last n) = (1 : Fin 3) := by
                  dsimp [wordSet]; simp only [hne, ↓reduceIte, hl1]
                rw [hlast_eq]; simp only [h12, and_false, ↓reduceIte, R_mul_zero]
              · simp only [hi, ↓reduceIte]
            rw [hpref0, R.zero_add]
            have hdeg2 : wordDeg (wordSet w (Fin.last n) (2 : Fin 3)) = k + 2 := by
              rw [wordDeg_set_1_to_2 w (Fin.last n) hl1, hw]
            have hset_last : wordSet w (Fin.last n) (2 : Fin 3) (Fin.last n) = (2 : Fin 3) := by
              dsimp [wordSet]; simp only [↓reduceIte]
            have hset_back : wordSet (wordSet w (Fin.last n) (2 : Fin 3)) (Fin.last n) (1 : Fin 3) = w := by
              funext i; dsimp [wordSet]
              by_cases hi : i = Fin.last n
              · subst hi; simp only [↓reduceIte, hl1]
              · simp only [hi, ↓reduceIte]
            have hdb_eq : wordDegBefore w (Fin.last n) =
                          wordDeg (wordLeft (n := 1) (wordSet w (Fin.last n) (2 : Fin 3))) := by
              dsimp [wordDegBefore, wordDeg, finCount]
              have hnot : ¬ (n < n) := Nat.lt_irrefl n
              simp only [hnot, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              apply finCount_congr; intro i
              have hlt : i.1 < n := i.2
              have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n 1)⟩ : Fin (n + 1)) ≠ Fin.last n := fun h => by
                have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; omega
              dsimp [wordLeft, wordSet]; simp only [hlt, true_and, hne, ↓reduceIte]; rfl
            simp only [hl1, hdeg2, hset_last, hset_back, and_self, ↓reduceIte,
                       ← R.mul_assoc, hdb_eq, signPow_mul_self, R.one_mul]
          · -- w (Fin.last n) = 2: LHS = -x w; RHS = d(h x) w + h(d x) w
            -- The prefix terms (i < n) in d(h x) and h(d x) have OPPOSITE signs and cancel!
            -- The i = Fin.last n term in h(d x) gives -x w!
            have h20 : (2 : Fin 3) ≠ (0 : Fin 3) := by decide
            have h21 : (2 : Fin 3) ≠ (1 : Fin 3) := by decide
            simp only [hl2, h20, and_self, ↓reduceIte, R_mul_zero, R.zero_add]
            have hdeg_set : wordDeg (wordSet w (Fin.last n) (1 : Fin 3)) = k := by
              have h1 := wordDeg_set_1_to_2 (wordSet w (Fin.last n) (1 : Fin 3)) (Fin.last n)
                (by dsimp [wordSet]; simp only [↓reduceIte])
              have hback : wordSet (wordSet w (Fin.last n) (1 : Fin 3)) (Fin.last n) (2 : Fin 3) = w := by
                funext i; dsimp [wordSet]
                by_cases hi : i = Fin.last n
                · subst hi; simp only [↓reduceIte, hl2]
                · simp only [hi, ↓reduceIte]
              rw [hback, hw] at h1; omega
            simp only [hdeg_set, ↓reduceIte]
            -- Split both sums at Fin.last n
            dsimp [finSum]
            simp only [hl2, h21, ↓reduceIte, R.add_zero]
            have hset_last1 : wordSet w (Fin.last n) (1 : Fin 3) (Fin.last n) = (1 : Fin 3) := by
              dsimp [wordSet]; simp only [↓reduceIte]
            have hset_back2 : wordSet (wordSet w (Fin.last n) (1 : Fin 3)) (Fin.last n) (2 : Fin 3) = w := by
              funext i; dsimp [wordSet]
              by_cases hi : i = Fin.last n
              · subst hi; simp only [↓reduceIte, hl2]
              · simp only [hi, ↓reduceIte]
            have hdb_last : wordDegBefore (wordSet w (Fin.last n) (1 : Fin 3)) (Fin.last n) =
                            wordDeg (wordLeft (n := 1) w) := by
              dsimp [wordDegBefore, wordDeg, finCount]
              have hnot : ¬ (n < n) := Nat.lt_irrefl n
              simp only [hnot, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              apply finCount_congr; intro i
              have hlt : i.1 < n := i.2
              have hne : i.castSucc ≠ Fin.last n := fun h => by
                have hv := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at hv; omega
              dsimp [wordLeft, wordSet]; simp only [hlt, true_and, hne, ↓reduceIte]; rfl
            simp only [hset_last1, hset_back2, hdb_last, ↓reduceIte]
            -- Expand R.neg (a + b) = R.neg a + R.neg b and R.left_distrib
            have hneg_add : ∀ a b : R.Carrier, R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
              intro a b; symm; apply R_neg_unique R
              calc R.add (R.add a b) (R.add (R.neg a) (R.neg b))
                  = R.add a (R.add (R.add b (R.neg b)) (R.neg a)) := by
                      rw [R.add_assoc, R.add_assoc]; congr 1
                      rw [R.add_comm (R.neg a) (R.neg b), ← R.add_assoc]
                _ = R.add a (R.neg a) := by rw [R_add_neg_cancel, R.zero_add]
                _ = R.zero := R_add_neg_cancel R a
            rw [hneg_add, R.left_distrib, ← R.add_assoc]
            -- Second piece is R.mul (signPow p) (R.neg (R.mul (signPow p) (x w))) = R.neg (x w)
            have hsecond :
                R.mul (signPow R (wordDeg (wordLeft (n := 1) w)))
                  (R.neg (R.mul (signPow R (wordDeg (wordLeft (n := 1) w))) (x.1 w))) =
                R.neg (x.1 w) := by
              rw [R_mul_neg, ← R.mul_assoc, signPow_mul_self, R.one_mul]
            rw [hsecond]
            -- First piece (sum over i < n of d(h x) + h(d x)) is ZERO!
            have hcancel :
                R.add (finSum R (fun i : Fin n =>
                    if w i.castSucc = (1 : Fin 3) then
                      R.mul (signPow R (wordDegBefore w i.castSucc))
                        (if wordDeg (wordSet w i.castSucc (2 : Fin 3)) = k + 2 ∧
                            wordSet w i.castSucc (2 : Fin 3) (Fin.last n) = (2 : Fin 3) then
                          R.mul (signPow R (wordDeg (wordLeft (n := 1) (wordSet w i.castSucc (2 : Fin 3)))))
                            (R.neg (x.1 (wordSet (wordSet w i.castSucc (2 : Fin 3)) (Fin.last n) (1 : Fin 3))))
                         else R.zero)
                    else R.zero))
                  (R.mul (signPow R (wordDeg (wordLeft (n := 1) w)))
                    (R.neg (finSum R (fun i : Fin n =>
                      if wordSet w (Fin.last n) (1 : Fin 3) i.castSucc = (1 : Fin 3) then
                        R.mul (signPow R (wordDegBefore (wordSet w (Fin.last n) (1 : Fin 3)) i.castSucc))
                          (x.1 (wordSet (wordSet w (Fin.last n) (1 : Fin 3)) i.castSucc (2 : Fin 3)))
                      else R.zero)))) = R.zero := by
              rw [R_mul_neg, ← finSum_smul]
              -- Move neg inside finSum
              have hneg_sum : ∀ {m : Nat} (f : Fin m → R.Carrier),
                  R.neg (finSum R f) = finSum R (fun i => R.neg (f i)) := by
                intro m; induction m with
                | zero => intro _; exact R_neg_zero R
                | succ m ihm => intro f; dsimp [finSum]; rw [hneg_add, ihm]
              rw [hneg_sum, ← finSum_add]
              apply finSum_zero R; intro i
              have hne : i.castSucc ≠ Fin.last n := fun h => by
                have hv := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at hv; omega
              have hne' : Fin.last n ≠ i.castSucc := fun h => hne h.symm
              have hws_i : wordSet w (Fin.last n) (1 : Fin 3) i.castSucc = w i.castSucc := by
                dsimp [wordSet]; simp only [hne, ↓reduceIte]
              rw [hws_i]
              by_cases hi : w i.castSucc = (1 : Fin 3)
              · have hdeg2 : wordDeg (wordSet w i.castSucc (2 : Fin 3)) = k + 2 := by
                  rw [wordDeg_set_1_to_2 w i.castSucc hi, hw]
                have hlast2 : wordSet w i.castSucc (2 : Fin 3) (Fin.last n) = (2 : Fin 3) := by
                  dsimp [wordSet]; simp only [hne', ↓reduceIte, hl2]
                have hwl_deg : wordDeg (wordLeft (n := 1) (wordSet w i.castSucc (2 : Fin 3))) =
                               wordDeg (wordLeft (n := 1) w) + 1 := by
                  have hwl_eq : wordLeft (n := 1) (wordSet w i.castSucc (2 : Fin 3)) =
                                wordSet (wordLeft (n := 1) w) i (2 : Fin 3) := by
                    funext y; dsimp [wordLeft, wordSet]
                    have hiff : ((⟨y.1, Nat.lt_of_lt_of_le y.2 (Nat.le_add_right n 1)⟩ : Fin (n + 1)) = i.castSucc) ↔ (y = i) :=
                      ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; exact hv),
                       fun h => Fin.ext (by subst h; rfl)⟩
                    by_cases h : y = i
                    · have h' := hiff.mpr h; rw [if_pos h', if_pos h]
                    · have h' : (⟨y.1, Nat.lt_of_lt_of_le y.2 (Nat.le_add_right n 1)⟩ : Fin (n + 1)) ≠ i.castSucc := fun hc => h (hiff.mp hc)
                      rw [if_neg h', if_neg h]
                  rw [hwl_eq, wordDeg_set_1_to_2 (wordLeft (n := 1) w) i hi]
                have hdb_eq : wordDegBefore (wordSet w (Fin.last n) (1 : Fin 3)) i.castSucc =
                              wordDegBefore w i.castSucc := by
                  dsimp [wordDegBefore]; apply finCount_congr; intro y
                  by_cases hylt : y.1 < i.1
                  · have hyn : y ≠ Fin.last n := fun h => by
                      have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; omega
                    dsimp [wordSet]; simp only [hyn, ↓reduceIte]
                  · simp only [hylt, false_and, decide_false]
                have hcomm_set :
                    wordSet (wordSet w i.castSucc (2 : Fin 3)) (Fin.last n) (1 : Fin 3) =
                    wordSet (wordSet w (Fin.last n) (1 : Fin 3)) i.castSucc (2 : Fin 3) := by
                  funext y; dsimp [wordSet]
                  by_cases hyl : y = Fin.last n
                  · subst hyl; simp only [hne', ↓reduceIte]
                  · by_cases hyi : y = i.castSucc
                    · subst hyi; simp only [hyl, ↓reduceIte]
                    · simp only [hyl, hyi, ↓reduceIte]
                simp only [hi, hdeg2, hlast2, hwl_deg, hdb_eq, hcomm_set, and_self, ↓reduceIte]
                rw [R_mul_neg, R_mul_neg, ← R.mul_assoc, ← R.mul_assoc,
                    ← hneg_add, ← R_right_distrib,
                    ← signPow_add, R.mul_comm (signPow R (wordDeg (wordLeft (n := 1) w))), ← signPow_add]
                have hz : ∀ a b : Nat,
                    R.add (signPow R (a + (b + 1))) (signPow R (a + b)) = R.zero := by
                  intro a b
                  simp only [signPow]
                  have h1 : (a + b) % 2 = 0 ∨ (a + b) % 2 = 1 := by omega
                  rcases h1 with h1 | h1
                  · have ha : (a + (b + 1)) % 2 = 1 := by omega
                    simp only [h1, ha, Nat.one_ne_zero, ↓reduceIte]; exact R.neg_add_cancel R.one
                  · have ha : (a + (b + 1)) % 2 = 0 := by omega
                    simp only [h1, ha, Nat.one_ne_zero, ↓reduceIte]; exact R_add_neg_cancel R R.one
                rw [hz, R_zero_mul, R_neg_zero]
              · simp only [hi, ↓reduceIte, R_mul_zero, R_neg_zero, R.add_zero]
            rw [hcancel, R.zero_add]
        · simp only [hw, false_and, ↓reduceIte, x.2 w hw, R_neg_zero, R.add_zero]
  refine ⟨hStrong, isHTCA_of_isStrongHTCA hStrong, ?_⟩
  -- Non-trivial S_2-action on (tensorBHTCA R).Carrier 2 0 when R.one ≠ R.zero
  intro h10
  let w01 : Fin 2 → Fin 3 := fun i => if i.1 = 0 then (0 : Fin 3) else (1 : Fin 3)
  let x : TensorBCarrier R 2 0 :=
    ⟨fun w => if w (0 : Fin 2) = (0 : Fin 3) ∧ w (1 : Fin 2) = (1 : Fin 3) then R.one else R.zero,
     fun w hw => by
       dsimp only
       have hf : ¬ (w (0 : Fin 2) = (0 : Fin 3) ∧ w (1 : Fin 2) = (1 : Fin 3)) := by
         intro ⟨h0, h1⟩
         apply hw
         change 0 + (if decide (w (0 : Fin 2) = (2 : Fin 3)) then 1 else 0) +
                (if decide (w (1 : Fin 2) = (2 : Fin 3)) then 1 else 0) = 0
         rw [h0, h1]; decide
       simp only [hf, ↓reduceIte]⟩
  refine ⟨x, ?_⟩
  intro heq
  have hval := congrArg (fun (y : TensorBCarrier R 2 0) => y.1 w01) heq
  dsimp [tensorBHTCA, x] at hval
  have hdeg : wordDeg w01 = 0 := by
    change 0 + (if decide (w01 (0 : Fin 2) = (2 : Fin 3)) then 1 else 0) +
           (if decide (w01 (1 : Fin 2) = (2 : Fin 3)) then 1 else 0) = 0
    dsimp [w01]
  simp only [hdeg, ↓reduceIte] at hval
  have h00 : w01 (0 : Fin 2) = (0 : Fin 3) := rfl
  have h01 : w01 (1 : Fin 2) = (1 : Fin 3) := rfl
  have hbox0 : w01 ((boxPerm 1 1).toFun (0 : Fin 2)) = (1 : Fin 3) := rfl
  have h10' : (1 : Fin 3) ≠ (0 : Fin 3) := by decide
  simp only [h00, h01, hbox0, h10', false_and, and_self, ↓reduceIte, R_mul_zero] at hval
  exact h10 hval.symm

-- ============================================================================
-- Section 9: Main Theorem Assembly
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_288502.main := by
  intro R
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C hC; exact trivHTCA_isStrong_and_isHTCA R C hC
  · intro A hHTCA hd0; exact vanishing_diff_rigidity A hHTCA hd0
  · intro A hHTCA; exact homological_strict_graded_comm A hHTCA
  · intro A s hS; exact strong_hTCA_theorems A s hS
  · exact tensorBHTCA_isStrong_and_nontriv R
