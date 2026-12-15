import OMAStatements.S_mo_65742

namespace OMA.P_mo_65742

open OMA.S_mo_65742

/-! ## Section 1: Basic rational arithmetic, factorials, binomials, sums, and products -/

private theorem natCast_zero_q : ((0 : Nat) : ℚ) = 0 := rfl

private theorem natCast_one_q : ((1 : Nat) : ℚ) = 1 := rfl

private theorem q_inv_one : (1 : ℚ)⁻¹ = 1 := by
  exact (Rat.one_mul 1⁻¹).symm.trans (Rat.mul_inv_cancel 1 (by decide))

private theorem qSum_succ (m : Nat) (f : Nat → ℚ) :
    qSum (m + 1) f = qSum m f + f m := rfl

private theorem qProd_succ (m : Nat) (f : Nat → ℚ) :
    qProd (m + 1) f = qProd m f * f m := rfl

private theorem natCast_ne_zero {k : Nat} (hk : k ≠ 0) : ((k : Nat) : ℚ) ≠ 0 := by
  intro h
  have hnum : ((k : Nat) : ℚ).num = (0 : ℚ).num := congrArg Rat.num h
  change (k : Int) = 0 at hnum
  omega

private theorem natFact_pos : ∀ k : Nat, 0 < natFact k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (natFact_pos k)

private theorem natFact_ne_zero (k : Nat) : ((natFact k : Nat) : ℚ) ≠ 0 :=
  natCast_ne_zero (Nat.ne_of_gt (natFact_pos k))

private theorem q_sub_self (a : ℚ) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem q_add_sub_cancel (a b : ℚ) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

private theorem q_sub_add_cancel (a b : ℚ) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem q_zero_sub (a : ℚ) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

private theorem q_eq_of_sub_eq_zero {a b : ℚ} (h : a - b = 0) : a = b := by
  calc a = a - b + b := (q_sub_add_cancel a b).symm
    _ = 0 + b := by rw [h]
    _ = b := Rat.zero_add b

private theorem q_mul_sub (a b c : ℚ) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem q_sub_mul (a b c : ℚ) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem q_add_add_add_comm (a b c d : ℚ) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d) = a + (b + (c + d)) := Rat.add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [Rat.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [Rat.add_comm b c]
    _ = a + (c + (b + d)) := by rw [Rat.add_assoc c b d]
    _ = (a + c) + (b + d) := (Rat.add_assoc a c (b + d)).symm

private theorem q_mul_mul_mul_comm (a b c d : ℚ) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d) = a * (b * (c * d)) := Rat.mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [Rat.mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [Rat.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [Rat.mul_assoc c b d]
    _ = (a * c) * (b * d) := (Rat.mul_assoc a c (b * d)).symm

private theorem q_mul_left_cancel {a b c : ℚ} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  calc b = 1 * b := (Rat.one_mul b).symm
    _ = a⁻¹ * a * b := by rw [Rat.inv_mul_cancel a ha]
    _ = a⁻¹ * (a * b) := Rat.mul_assoc _ _ _
    _ = a⁻¹ * (a * c) := by rw [h]
    _ = a⁻¹ * a * c := (Rat.mul_assoc _ _ _).symm
    _ = 1 * c := by rw [Rat.inv_mul_cancel a ha]
    _ = c := Rat.one_mul c

private theorem q_eq_zero_of_mul_eq_zero_left {a b : ℚ} (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  q_mul_left_cancel ha (by rw [h, Rat.mul_zero])

private theorem q_div_mul_cancel (a : ℚ) {b : ℚ} (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

private theorem q_mul_div_assoc (a b c : ℚ) : a * (b / c) = a * b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem q_div_mul_eq (a b c : ℚ) : a / b * c = a * c / b := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹ c, ← Rat.mul_assoc]

private theorem q_div_sub_div_same (a b c : ℚ) : a / c - b / c = (a - b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, ← q_sub_mul]

private theorem q_mul_inv_rev {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := by
    intro h
    exact hb (q_eq_zero_of_mul_eq_zero_left ha h)
  apply q_mul_left_cancel hab
  rw [Rat.mul_inv_cancel (a * b) hab]
  symm
  calc a * b * (b⁻¹ * a⁻¹) = a * (b * b⁻¹) * a⁻¹ := by
        rw [Rat.mul_assoc, ← Rat.mul_assoc b b⁻¹ a⁻¹, ← Rat.mul_assoc]
    _ = a * 1 * a⁻¹ := by rw [Rat.mul_inv_cancel b hb]
    _ = a * a⁻¹ := by rw [Rat.mul_one]
    _ = 1 := Rat.mul_inv_cancel a ha

private theorem q_div_mul_div {a b c d : ℚ} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, q_mul_inv_rev hb hd,
      q_mul_mul_mul_comm, Rat.mul_comm b⁻¹ d⁻¹]

private theorem q_sign_eq (k : Nat) :
    (if k % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) = qPow (-1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qPow, ← ih]
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 2 = 0 := by omega
      simp only [h, h1, ite_true, ite_false]
      rw [Rat.mul_neg, Rat.mul_one, Rat.neg_neg]

private theorem qPow_zero_succ (k : Nat) : qPow 0 (k + 1) = 0 := by
  rw [qPow, Rat.mul_zero]

private theorem qSum_congr {m : Nat} {f g : Nat → ℚ}
    (h : ∀ i, i < m → f i = g i) : qSum m f = qSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [qSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem qSum_zero (m : Nat) : qSum m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [qSum, ih]

private theorem qSum_add (m : Nat) (f g : Nat → ℚ) :
    qSum m (fun i => f i + g i) = qSum m f + qSum m g := by
  induction m with
  | zero => simp [qSum]
  | succ m ih =>
    simp only [qSum, ih]
    exact q_add_add_add_comm _ _ _ _

private theorem qSum_sub (m : Nat) (f g : Nat → ℚ) :
    qSum m (fun i => f i - g i) = qSum m f - qSum m g := by
  induction m with
  | zero => simp [qSum]
  | succ m ih =>
    rw [qSum, qSum, qSum, ih, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.sub_eq_add_neg, Rat.neg_add]
    exact q_add_add_add_comm _ _ _ _

private theorem qSum_mul_left (c : ℚ) (m : Nat) (f : Nat → ℚ) :
    qSum m (fun i => c * f i) = c * qSum m f := by
  induction m with
  | zero => simp [qSum, Rat.mul_zero]
  | succ m ih => simp [qSum, ih, Rat.mul_add]

private theorem qSum_mul_right (c : ℚ) (m : Nat) (f : Nat → ℚ) :
    qSum m (fun i => f i * c) = qSum m f * c := by
  induction m with
  | zero => simp [qSum, Rat.zero_mul]
  | succ m ih => simp [qSum, ih, Rat.add_mul]

private theorem qSum_succ_shift (m : Nat) (f : Nat → ℚ) :
    qSum (m + 1) f = f 0 + qSum m (fun i => f (i + 1)) := by
  induction m with
  | zero => simp [qSum]
  | succ m ih =>
    rw [qSum_succ (m + 1) f, ih, qSum_succ m (fun i => f (i + 1)), Rat.add_assoc]

private theorem qSum_rev (m : Nat) (f : Nat → ℚ) :
    qSum (m + 1) f = qSum (m + 1) (fun i => f (m - i)) := by
  induction m generalizing f with
  | zero => simp [qSum]
  | succ m ih =>
    rw [qSum_succ_shift (m + 1) f, qSum_succ (m + 1) (fun i => f (m + 1 - i))]
    have h1 : qSum (m + 1) (fun i => f (i + 1)) =
        qSum (m + 1) (fun i => f (m - i + 1)) := ih (fun i => f (i + 1))
    have h2 : qSum (m + 1) (fun i => f (m - i + 1)) =
        qSum (m + 1) (fun i => f (m + 1 - i)) := by
      apply qSum_congr
      intro i hi
      have : m - i + 1 = m + 1 - i := by omega
      rw [this]
    rw [h1, h2, Nat.sub_self, Rat.add_comm]

private theorem qSum_swap (m n : Nat) (f : Nat → Nat → ℚ) :
    qSum m (fun i => qSum n (fun j => f i j)) =
      qSum n (fun j => qSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [qSum]
    exact (qSum_zero n).symm
  | succ m ih =>
    simp only [qSum]
    rw [ih, ← qSum_add]

private theorem qSum_single (m k : Nat) (f : Nat → ℚ) (hk : k < m)
    (hzero : ∀ i, i < m → i ≠ k → f i = 0) :
    qSum m f = f k := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [qSum]
    by_cases hkm : k = m
    · subst hkm
      have hz : qSum k f = 0 := by
        calc qSum k f = qSum k (fun _ => 0) :=
              qSum_congr (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
          _ = 0 := qSum_zero k
      rw [hz, Rat.zero_add]
    · have hlt : k < m := by omega
      have hfm : f m = 0 := hzero m (Nat.lt_succ_self m) (Ne.symm hkm)
      rw [hfm, Rat.add_zero]
      exact ih hlt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne)

private theorem qProd_congr {m : Nat} {f g : Nat → ℚ}
    (h : ∀ i, i < m → f i = g i) : qProd m f = qProd m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [qProd]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem qProd_succ_shift (m : Nat) (f : Nat → ℚ) :
    qProd (m + 1) f = f 0 * qProd m (fun i => f (i + 1)) := by
  induction m with
  | zero => simp [qProd]
  | succ m ih =>
    rw [qProd_succ (m + 1) f, ih, qProd_succ m (fun i => f (i + 1)), Rat.mul_assoc]

private theorem natChoose_gt {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [natChoose]
      rw [ih (by omega), ih (by omega)]

private theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natChoose, ih, natChoose_gt (Nat.lt_succ_self n)]

private theorem natChoose_fact (n k : Nat) (hk : k ≤ n) :
    natChoose n k * natFact k * natFact (n - k) = natFact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp [natChoose, natFact]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have hkn' : k = n := by omega
        subst hkn'
        rw [natChoose_self, Nat.sub_self]
        simp [natFact]
      · have h1 : k ≤ n := by omega
        have h2 : k + 1 ≤ n := by omega
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have ih1 := ih k h1
        have ih2 := ih (k + 1) h2
        simp only [natChoose, Nat.succ_sub_succ_eq_sub]
        have lhs_split :
            (natChoose n k + natChoose n (k + 1)) * natFact (k + 1) * natFact (n - k) =
            natChoose n k * natFact (k + 1) * natFact (n - k) +
            natChoose n (k + 1) * natFact (k + 1) * natFact (n - k) := by
          rw [Nat.add_mul, Nat.add_mul]
        rw [lhs_split]
        have t1 : natChoose n k * natFact (k + 1) * natFact (n - k) =
            (k + 1) * natFact n := by
          calc natChoose n k * natFact (k + 1) * natFact (n - k)
              = natChoose n k * ((k + 1) * natFact k) * natFact (n - k) := rfl
            _ = (k + 1) * (natChoose n k * natFact k * natFact (n - k)) := by
                rw [Nat.mul_left_comm (natChoose n k) (k + 1) (natFact k),
                    Nat.mul_assoc (k + 1)]
            _ = (k + 1) * natFact n := by rw [ih1]
        have t2 : natChoose n (k + 1) * natFact (k + 1) * natFact (n - k) =
            (n - k) * natFact n := by
          calc natChoose n (k + 1) * natFact (k + 1) * natFact (n - k)
              = natChoose n (k + 1) * natFact (k + 1) *
                  ((n - k) * natFact (n - (k + 1))) := by
                conv_lhs => rw [hsub]
                simp [natFact, ← hsub]
            _ = (n - k) * (natChoose n (k + 1) * natFact (k + 1) * natFact (n - (k + 1))) := by
                rw [Nat.mul_left_comm (natChoose n (k + 1) * natFact (k + 1)) (n - k)]
            _ = (n - k) * natFact n := by rw [ih2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]
        rfl

private theorem qPow_add_binom (a b : ℚ) (n : Nat) :
    qPow (a + b) n =
      qSum (n + 1) (fun i =>
        ((natChoose n i : Nat) : ℚ) * qPow a i * qPow b (n - i)) := by
  induction n with
  | zero =>
    simp [qPow, qSum, natChoose]
  | succ n ih =>
    rw [qPow, ih, Rat.mul_add, ← qSum_mul_right a, ← qSum_mul_right b]
    have hA :
        qSum (n + 1) (fun i => ((natChoose n i : Nat) : ℚ) * qPow a i * qPow b (n - i) * a) =
        qSum (n + 2) (fun j =>
          if j = 0 then 0
          else ((natChoose n (j - 1) : Nat) : ℚ) * qPow a j * qPow b (n + 1 - j)) := by
      rw [qSum_succ_shift (n + 1)]
      simp only [ite_true, Rat.zero_add]
      apply qSum_congr
      intro i _
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_succ_eq_sub, qPow]
      calc ((natChoose n i : Nat) : ℚ) * qPow a i * qPow b (n - i) * a
          = ((natChoose n i : Nat) : ℚ) * qPow a i * (qPow b (n - i) * a) := Rat.mul_assoc _ _ _
        _ = ((natChoose n i : Nat) : ℚ) * qPow a i * (a * qPow b (n - i)) := by
            rw [Rat.mul_comm (qPow b (n - i)) a]
        _ = ((natChoose n i : Nat) : ℚ) * (qPow a i * a) * qPow b (n - i) := by
            rw [← Rat.mul_assoc, Rat.mul_assoc ((natChoose n i : Nat) : ℚ)]
    have hB :
        qSum (n + 1) (fun i => ((natChoose n i : Nat) : ℚ) * qPow a i * qPow b (n - i) * b) =
        qSum (n + 2) (fun j =>
          ((natChoose n j : Nat) : ℚ) * qPow a j * qPow b (n + 1 - j)) := by
      rw [qSum_succ (n + 1)]
      have hlast : ((natChoose n (n + 1) : Nat) : ℚ) * qPow a (n + 1) * qPow b (n + 1 - (n + 1)) = 0 := by
        rw [natChoose_gt (Nat.lt_succ_self n), natCast_zero_q, Rat.zero_mul, Rat.zero_mul]
      rw [hlast, Rat.add_zero]
      apply qSum_congr
      intro i hi
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub, qPow, Rat.mul_assoc]
    rw [hA, hB, ← qSum_add]
    apply qSum_congr
    intro j _
    cases j with
    | zero =>
      simp [natChoose]
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, natChoose,
        Rat.natCast_add, Rat.add_mul]

/-! ## Section 2: Commutative ring structure on `TPoly n` -/

private theorem tpolyAdd_assoc {n : Nat} (f g h : TPoly n) :
    tpolyAdd (tpolyAdd f g) h = tpolyAdd f (tpolyAdd g h) := by
  funext k; exact Rat.add_assoc _ _ _

private theorem tpolyAdd_zero {n : Nat} (f : TPoly n) :
    tpolyAdd f (tpolyZero n) = f := by
  funext k; exact Rat.add_zero _

private theorem tpolyZero_add {n : Nat} (f : TPoly n) :
    tpolyAdd (tpolyZero n) f = f := by
  funext k; exact Rat.zero_add _

private theorem tpolySmul_smul {n : Nat} (a b : ℚ) (f : TPoly n) :
    tpolySmul a (tpolySmul b f) = tpolySmul (a * b) f := by
  funext k; exact (Rat.mul_assoc a b (f k)).symm

private theorem tpolySmul_mul_left {n : Nat} (c : ℚ) (f g : TPoly n) :
    tpolyMul (tpolySmul c f) g = tpolySmul c (tpolyMul f g) := by
  funext k
  simp only [tpolyMul, tpolySmul]
  rw [← qSum_mul_left]
  apply qSum_congr
  intro i hi
  have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
  simp only [hle, dite_true, Rat.mul_assoc]

private theorem tpolyMul_comm {n : Nat} (f g : TPoly n) :
    tpolyMul f g = tpolyMul g f := by
  funext k
  simp only [tpolyMul]
  rw [qSum_rev]
  apply qSum_congr
  intro i hi
  have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
  have hle2 : k.val - i ≤ k.val := Nat.sub_le _ _
  simp only [hle, hle2, dite_true]
  have hsub : k.val - (k.val - i) = i := Nat.sub_sub_self hle
  rw [Rat.mul_comm]
  congr 2
  exact Fin.ext hsub

private theorem tpolySmul_mul_right {n : Nat} (c : ℚ) (f g : TPoly n) :
    tpolyMul f (tpolySmul c g) = tpolySmul c (tpolyMul f g) := by
  rw [tpolyMul_comm, tpolySmul_mul_left, tpolyMul_comm]

private theorem tpolyMul_zero {n : Nat} (f : TPoly n) :
    tpolyMul f (tpolyZero n) = tpolyZero n := by
  funext k
  simp only [tpolyMul, tpolyZero]
  calc qSum (k.val + 1) _ = qSum (k.val + 1) (fun _ => 0) := by
        apply qSum_congr
        intro i hi
        have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
        simp [hle]
    _ = 0 := qSum_zero _

private theorem tpolyZero_mul {n : Nat} (f : TPoly n) :
    tpolyMul (tpolyZero n) f = tpolyZero n := by
  rw [tpolyMul_comm, tpolyMul_zero]

private theorem tpolyMul_one {n : Nat} (f : TPoly n) :
    tpolyMul f (tpolyOne n) = f := by
  funext k
  simp only [tpolyMul, tpolyOne]
  rw [qSum_single (k.val + 1) k.val _ (Nat.lt_succ_self k.val)]
  · simp [Nat.sub_self]
  · intro i hi hne
    have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
    have hsub : k.val - i ≠ 0 := by omega
    simp [hle, hsub]

private theorem tpolyOne_mul {n : Nat} (f : TPoly n) :
    tpolyMul (tpolyOne n) f = f := by
  rw [tpolyMul_comm, tpolyMul_one]

private theorem tpolyMul_add {n : Nat} (f g h : TPoly n) :
    tpolyMul f (tpolyAdd g h) = tpolyAdd (tpolyMul f g) (tpolyMul f h) := by
  funext k
  simp only [tpolyMul, tpolyAdd, ← qSum_add]
  apply qSum_congr
  intro i hi
  have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
  simp only [hle, dite_true, Rat.mul_add]

private theorem tpolyAdd_mul {n : Nat} (f g h : TPoly n) :
    tpolyMul (tpolyAdd f g) h = tpolyAdd (tpolyMul f h) (tpolyMul g h) := by
  rw [tpolyMul_comm, tpolyMul_add, tpolyMul_comm h f, tpolyMul_comm h g]

private theorem tpolyMul_assoc {n : Nat} (f g h : TPoly n) :
    tpolyMul (tpolyMul f g) h = tpolyMul f (tpolyMul g h) := by
  funext k
  simp only [tpolyMul]
  have hL :
      qSum (k.val + 1) (fun s =>
        if hs : s ≤ k.val then
          qSum (s + 1) (fun i =>
            if hi : i ≤ s then
              f ⟨i, Nat.lt_of_le_of_lt hi (Nat.lt_of_le_of_lt hs k.isLt)⟩ *
              g ⟨s - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hs k.isLt)⟩
            else 0) *
          h ⟨k.val - s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
        else 0) =
      qSum (k.val + 1) (fun i =>
        qSum (k.val + 1) (fun s =>
          if hsi : i ≤ s ∧ s ≤ k.val then
            f ⟨i, Nat.lt_of_le_of_lt (Nat.le_trans hsi.1 hsi.2) k.isLt⟩ *
            g ⟨s - i, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hsi.2) k.isLt⟩ *
            h ⟨k.val - s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
          else 0)) := by
    rw [qSum_swap]
    apply qSum_congr
    intro s hs
    have hsl : s ≤ k.val := Nat.lt_succ_iff.mp hs
    simp only [hsl, dite_true, ← qSum_mul_right]
    have ext : ∀ m, s ≤ m →
        qSum (s + 1) (fun i =>
          (if hi : i ≤ s then
            f ⟨i, Nat.lt_of_le_of_lt hi (Nat.lt_of_le_of_lt hsl k.isLt)⟩ *
            g ⟨s - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hsl k.isLt)⟩
          else 0) * h ⟨k.val - s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) =
        qSum (m + 1) (fun i =>
          if hsi : i ≤ s ∧ s ≤ k.val then
            f ⟨i, Nat.lt_of_le_of_lt (Nat.le_trans hsi.1 hsi.2) k.isLt⟩ *
            g ⟨s - i, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hsi.2) k.isLt⟩ *
            h ⟨k.val - s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
          else 0) := by
      intro m hm
      induction m with
      | zero =>
        have hs0 : s = 0 := by omega
        subst hs0
        apply qSum_congr
        intro i hi
        have hi0 : i ≤ 0 := by omega
        simp [hi0, hsl]
      | succ m ihm =>
        by_cases hsm : s = m + 1
        · subst hsm
          apply qSum_congr
          intro i hi
          have his : i ≤ m + 1 := Nat.lt_succ_iff.mp hi
          simp [his, hsl]
        · have hle : s ≤ m := by omega
          rw [qSum_succ (m + 1), ihm hle]
          have hgt : ¬ (m + 1 ≤ s ∧ s ≤ k.val) := by omega
          simp [hgt]
    have hex := ext k.val hsl
    simpa [hsl] using hex
  rw [hL]
  apply qSum_congr
  intro i hi
  have hil : i ≤ k.val := Nat.lt_succ_iff.mp hi
  simp only [hil, dite_true, ← qSum_mul_left]
  have hshift : ∀ d (hd : i + d ≤ k.val),
      qSum (i + d + 1) (fun s =>
        if hsi : i ≤ s ∧ s ≤ k.val then
          f ⟨i, Nat.lt_of_le_of_lt (Nat.le_trans hsi.1 hsi.2) k.isLt⟩ *
          g ⟨s - i, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hsi.2) k.isLt⟩ *
          h ⟨k.val - s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
        else 0) =
      qSum (d + 1) (fun j =>
        f ⟨i, Nat.lt_of_le_of_lt hil k.isLt⟩ *
        (if hj : j ≤ k.val - i then
          g ⟨j, Nat.lt_of_le_of_lt hj (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩ *
          h ⟨k.val - i - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩
        else 0)) := by
    intro d hd
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      rw [qSum_single (i + 1) i _ (Nat.lt_succ_self i)]
      · simp only [qSum, Rat.zero_add, Nat.le_refl, hil, and_self, dite_true,
          Nat.zero_le, Nat.sub_self, Nat.sub_zero, Rat.mul_assoc]
      · intro s hs hne
        have : ¬ (i ≤ s ∧ s ≤ k.val) := by omega
        simp [this]
    | succ d ihd =>
      rw [show i + (d + 1) + 1 = (i + d + 1) + 1 from by omega, qSum_succ (i + d + 1), qSum_succ (d + 1), ihd (by omega)]
      have h1 : i ≤ i + d + 1 ∧ i + d + 1 ≤ k.val := by omega
      have h2 : d + 1 ≤ k.val - i := by omega
      simp only [h1, h2, and_self, dite_true, Rat.mul_assoc]
      have ha : (⟨i + d + 1 - i, Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) h1.2) k.isLt⟩ : Fin (n + 1)) =
          ⟨d + 1, Nat.lt_of_le_of_lt h2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩ :=
        Fin.ext (show i + d + 1 - i = d + 1 by omega)
      have hb : (⟨k.val - (i + d + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin (n + 1)) =
          ⟨k.val - i - (d + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩ :=
        Fin.ext (show k.val - (i + d + 1) = k.val - i - (d + 1) by omega)
      rw [ha, hb]
  have hkd : i + (k.val - i) = k.val := Nat.add_sub_of_le hil
  have hres := hshift (k.val - i) (by omega)
  rw [hkd] at hres
  exact hres

private theorem tpolyPow_mul_comm {n : Nat} (f g : TPoly n) (k : Nat) :
    tpolyPow (tpolyMul f g) k = tpolyMul (tpolyPow f k) (tpolyPow g k) := by
  induction k with
  | zero => simp [tpolyPow, tpolyOne_mul]
  | succ k ih =>
    rw [tpolyPow, tpolyPow, tpolyPow, ih]
    calc tpolyMul (tpolyMul (tpolyPow f k) (tpolyPow g k)) (tpolyMul f g)
        = tpolyMul (tpolyPow f k) (tpolyMul (tpolyPow g k) (tpolyMul f g)) :=
          tpolyMul_assoc _ _ _
      _ = tpolyMul (tpolyPow f k) (tpolyMul (tpolyMul (tpolyPow g k) f) g) := by
          rw [← tpolyMul_assoc (tpolyPow g k) f g]
      _ = tpolyMul (tpolyPow f k) (tpolyMul (tpolyMul f (tpolyPow g k)) g) := by
          rw [tpolyMul_comm (tpolyPow g k) f]
      _ = tpolyMul (tpolyPow f k) (tpolyMul f (tpolyMul (tpolyPow g k) g)) := by
          rw [tpolyMul_assoc f (tpolyPow g k) g]
      _ = tpolyMul (tpolyMul (tpolyPow f k) f) (tpolyMul (tpolyPow g k) g) :=
          (tpolyMul_assoc _ _ _).symm

private theorem tpolyPow_one {n : Nat} (k : Nat) :
    tpolyPow (tpolyOne n) k = tpolyOne n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tpolyPow, ih, tpolyOne_mul]

private theorem tpolyExp_add (n : Nat) (a b : ℚ) :
    tpolyMul (tpolyExp n a) (tpolyExp n b) = tpolyExp n (a + b) := by
  funext k
  simp only [tpolyMul, tpolyExp]
  rw [qPow_add_binom, Rat.div_def, ← qSum_mul_right]
  apply qSum_congr
  intro i hi
  have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
  simp only [hle, dite_true]
  have hcf : ((natChoose k.val i : Nat) : ℚ) * ((natFact i : Nat) : ℚ) *
      ((natFact (k.val - i) : Nat) : ℚ) = ((natFact k.val : Nat) : ℚ) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul, natChoose_fact k.val i hle]
  have hfi := natFact_ne_zero i
  have hfj := natFact_ne_zero (k.val - i)
  have hfk := natFact_ne_zero k.val
  have hprod_ne : ((natFact i : Nat) : ℚ) * ((natFact (k.val - i) : Nat) : ℚ) ≠ 0 := by
    intro hz
    exact hfj (q_eq_zero_of_mul_eq_zero_left hfi hz)
  have hdiv : ((natChoose k.val i : Nat) : ℚ) / ((natFact k.val : Nat) : ℚ) =
      1 / (((natFact i : Nat) : ℚ) * ((natFact (k.val - i) : Nat) : ℚ)) := by
    apply q_mul_left_cancel hfk
    rw [Rat.mul_comm, q_div_mul_cancel _ hfk]
    apply q_mul_left_cancel hprod_ne
    calc ((natFact i : Nat) : ℚ) * ((natFact (k.val - i) : Nat) : ℚ) *
            ((natChoose k.val i : Nat) : ℚ)
        = ((natChoose k.val i : Nat) : ℚ) * ((natFact i : Nat) : ℚ) *
            ((natFact (k.val - i) : Nat) : ℚ) := by
          rw [Rat.mul_comm, Rat.mul_assoc]
      _ = ((natFact k.val : Nat) : ℚ) := hcf
      _ = ((natFact k.val : Nat) : ℚ) * 1 := (Rat.mul_one _).symm
      _ = ((natFact k.val : Nat) : ℚ) *
            (((natFact i : Nat) : ℚ) * ((natFact (k.val - i) : Nat) : ℚ) *
              (1 / (((natFact i : Nat) : ℚ) * ((natFact (k.val - i) : Nat) : ℚ)))) := by
          rw [Rat.mul_comm (((natFact i : Nat) : ℚ) * ((natFact (k.val - i) : Nat) : ℚ)),
              q_div_mul_cancel _ hprod_ne]
      _ = ((natFact i : Nat) : ℚ) * ((natFact (k.val - i) : Nat) : ℚ) *
            (((natFact k.val : Nat) : ℚ) *
              (1 / (((natFact i : Nat) : ℚ) * ((natFact (k.val - i) : Nat) : ℚ)))) := by
          rw [← Rat.mul_assoc, Rat.mul_comm ((natFact k.val : Nat) : ℚ), Rat.mul_assoc]
  rw [q_div_mul_div hfi hfj]
  calc qPow a i * qPow b (k.val - i) / (((natFact i : Nat) : ℚ) * ((natFact (k.val - i) : Nat) : ℚ))
      = (qPow a i * qPow b (k.val - i)) *
          (1 / (((natFact i : Nat) : ℚ) * ((natFact (k.val - i) : Nat) : ℚ))) := by
        rw [q_mul_div_assoc, Rat.mul_one]
    _ = (qPow a i * qPow b (k.val - i)) *
          (((natChoose k.val i : Nat) : ℚ) / ((natFact k.val : Nat) : ℚ)) := by rw [hdiv]
    _ = ((natChoose k.val i : Nat) : ℚ) * qPow a i * qPow b (k.val - i) *
          ((natFact k.val : Nat) : ℚ)⁻¹ := by
        rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm (qPow a i * qPow b (k.val - i)),
            ← Rat.mul_assoc ((natChoose k.val i : Nat) : ℚ)]

private theorem tpolyExp_zero (n : Nat) : tpolyExp n 0 = tpolyOne n := by
  funext ⟨kv, hk⟩
  simp only [tpolyExp, tpolyOne]
  cases kv with
  | zero =>
    simp [qPow, natFact, Rat.div_def, q_inv_one]
  | succ j =>
    simp [qPow_zero_succ, Rat.div_def]

/-! ## Section 3: Truncation, shift-by-h, derivative, and formal inverse -/

private theorem tpolyTrunc_mul {n : Nat} (f g : TPoly (n + 1)) :
    tpolyTrunc (tpolyMul f g) = tpolyMul (tpolyTrunc f) (tpolyTrunc g) := by
  funext k
  simp only [tpolyTrunc, tpolyMul]

private theorem tpolyTrunc_one (n : Nat) :
    tpolyTrunc (tpolyOne (n + 1)) = tpolyOne n := rfl

private theorem tpolyTrunc_pow {n : Nat} (f : TPoly (n + 1)) (m : Nat) :
    tpolyTrunc (tpolyPow f m) = tpolyPow (tpolyTrunc f) m := by
  induction m with
  | zero => exact tpolyTrunc_one n
  | succ m ih => rw [tpolyPow, tpolyPow, tpolyTrunc_mul, ih]

private theorem tpolyTrunc_tpolyExp (n : Nat) (m : ℚ) :
    tpolyTrunc (tpolyExp (n + 1) m) = tpolyExp n m := rfl

private theorem tpolyTrunc_toddLine (n : Nat) :
    tpolyTrunc (toddLine (n + 1)) = toddLine n := rfl

private theorem tpolyTrunc_tpolyLinear (n : Nat) (a : ℚ) :
    tpolyTrunc (tpolyLinear (n + 1) a) = tpolyLinear n a := rfl

private def tpolySub {n : Nat} (f g : TPoly n) : TPoly n := fun k => f k - g k

private theorem tpolyMul_sub {n : Nat} (f g h : TPoly n) :
    tpolyMul f (tpolySub g h) = tpolySub (tpolyMul f g) (tpolyMul f h) := by
  funext k
  simp only [tpolyMul, tpolySub, ← qSum_sub]
  apply qSum_congr
  intro i hi
  have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
  simp only [hle, dite_true, q_mul_sub]

private theorem tpolySub_mul {n : Nat} (f g h : TPoly n) :
    tpolyMul (tpolySub f g) h = tpolySub (tpolyMul f h) (tpolyMul g h) := by
  rw [tpolyMul_comm, tpolyMul_sub, tpolyMul_comm h f, tpolyMul_comm h g]

private theorem tpolySmul_sub {n : Nat} (c : ℚ) (f g : TPoly n) :
    tpolySmul c (tpolySub f g) = tpolySub (tpolySmul c f) (tpolySmul c g) := by
  funext k; exact q_mul_sub _ _ _

/-- Multiplication by `h`: embeds `TPoly n` into `TPoly (n + 1)` shifted up by degree 1. -/
private def tpolyShiftH {n : Nat} (f : TPoly n) : TPoly (n + 1) :=
  fun k =>
    match hk : k.val with
    | 0 => 0
    | j + 1 => f ⟨j, Nat.lt_of_succ_lt_succ (hk ▸ k.isLt)⟩

private theorem tpolyShiftH_add {n : Nat} (f g : TPoly n) :
    tpolyShiftH (tpolyAdd f g) = tpolyAdd (tpolyShiftH f) (tpolyShiftH g) := by
  funext ⟨kv, hk⟩
  cases kv with
  | zero => simp [tpolyShiftH, tpolyAdd]
  | succ j => simp [tpolyShiftH, tpolyAdd]

private theorem tpolyShiftH_zero (n : Nat) :
    tpolyShiftH (tpolyZero n) = tpolyZero (n + 1) := by
  funext ⟨kv, hk⟩
  cases kv with
  | zero => simp [tpolyShiftH, tpolyZero]
  | succ j => simp [tpolyShiftH, tpolyZero]

private theorem tpolyMul_shiftH_left {n : Nat} (f : TPoly n) (g : TPoly (n + 1)) :
    tpolyMul (tpolyShiftH f) g = tpolyShiftH (tpolyMul f (tpolyTrunc g)) := by
  funext ⟨kv, hk⟩
  cases kv with
  | zero =>
    simp [tpolyMul, tpolyShiftH, qSum]
  | succ j =>
    simp only [tpolyMul, tpolyShiftH, tpolyTrunc]
    rw [qSum_succ_shift (j + 1)]
    simp only [Nat.zero_le, dite_true, Rat.zero_mul, Rat.zero_add]
    apply qSum_congr
    intro i hi
    have h1 : i + 1 ≤ j + 1 := by omega
    have h2 : i ≤ j := by omega
    simp only [h1, h2, dite_true, Nat.succ_sub_succ_eq_sub]

private theorem tpolyMul_shiftH_right {n : Nat} (f : TPoly (n + 1)) (g : TPoly n) :
    tpolyMul f (tpolyShiftH g) = tpolyShiftH (tpolyMul (tpolyTrunc f) g) := by
  rw [tpolyMul_comm, tpolyMul_shiftH_left, tpolyMul_comm]

private theorem tpolyDeriv_sub {n : Nat} (f g : TPoly (n + 1)) :
    tpolyDeriv (tpolySub f g) = tpolySub (tpolyDeriv f) (tpolyDeriv g) := by
  funext k
  simp [tpolyDeriv, tpolySub, q_mul_sub]

private theorem tpolyDeriv_one (n : Nat) :
    tpolyDeriv (tpolyOne (n + 1)) = tpolyZero n := by
  funext k
  simp [tpolyDeriv, tpolyOne, tpolyZero]

private theorem tpolyDeriv_mul {n : Nat} (f g : TPoly (n + 1)) :
    tpolyDeriv (tpolyMul f g) =
      tpolyAdd (tpolyMul (tpolyDeriv f) (tpolyTrunc g))
               (tpolyMul (tpolyTrunc f) (tpolyDeriv g)) := by
  funext k
  simp only [tpolyDeriv, tpolyMul, tpolyAdd, tpolyTrunc]
  rw [← qSum_mul_left]
  have hsplit :
      qSum (k.val + 1 + 1) (fun i =>
        ((k.val + 1 : Nat) : ℚ) *
          (if hi : i ≤ k.val + 1 then
            f ⟨i, Nat.lt_of_le_of_lt hi (Nat.add_lt_add_right k.isLt 1)⟩ *
            g ⟨k.val + 1 - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.add_lt_add_right k.isLt 1)⟩
          else 0)) =
      qSum (k.val + 1 + 1) (fun i =>
        (if hi : i ≤ k.val + 1 then
          ((i : Nat) : ℚ) * f ⟨i, Nat.lt_of_le_of_lt hi (Nat.add_lt_add_right k.isLt 1)⟩ *
          g ⟨k.val + 1 - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.add_lt_add_right k.isLt 1)⟩
        else 0) +
        (if hi : i ≤ k.val + 1 then
          f ⟨i, Nat.lt_of_le_of_lt hi (Nat.add_lt_add_right k.isLt 1)⟩ *
          (((k.val + 1 - i : Nat) : ℚ) *
            g ⟨k.val + 1 - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.add_lt_add_right k.isLt 1)⟩)
        else 0)) := by
    apply qSum_congr
    intro i hi
    have hle : i ≤ k.val + 1 := Nat.lt_succ_iff.mp hi
    simp only [hle, dite_true]
    have hadd : ((k.val + 1 : Nat) : ℚ) = ((i : Nat) : ℚ) + ((k.val + 1 - i : Nat) : ℚ) := by
      rw [← Rat.natCast_add]
      congr 1; omega
    rw [hadd, Rat.add_mul, Rat.mul_assoc]
    congr 1
    rw [← Rat.mul_assoc, Rat.mul_comm ((k.val + 1 - i : Nat) : ℚ), Rat.mul_assoc]
  rw [hsplit, qSum_add]
  congr 1
  · rw [qSum_succ_shift (k.val + 1)]
    simp only [Nat.zero_le, dite_true, natCast_zero_q, Rat.zero_mul, Rat.zero_add]
    apply qSum_congr
    intro i hi
    have h1 : i + 1 ≤ k.val + 1 := by omega
    have h2 : i ≤ k.val := by omega
    simp only [h1, h2, dite_true, Nat.succ_sub_succ_eq_sub]
  · rw [qSum_succ (k.val + 1)]
    simp only [Nat.le_refl, dite_true, Nat.sub_self, natCast_zero_q, Rat.zero_mul,
      Rat.mul_zero, Rat.add_zero]
    apply qSum_congr
    intro i hi
    have h1 : i ≤ k.val + 1 := by omega
    have h2 : i ≤ k.val := by omega
    simp only [h1, h2, dite_true]
    have hsub : k.val + 1 - i = (k.val - i) + 1 := by omega
    congr 1
    congr 1
    · rw [hsub]
    · exact congrArg g (Fin.ext hsub)

private theorem tpolyDeriv_pow {n : Nat} (f : TPoly (n + 1)) (m : Nat) :
    tpolyDeriv (tpolyPow f (m + 1)) =
      tpolySmul ((m + 1 : Nat) : ℚ)
        (tpolyMul (tpolyPow (tpolyTrunc f) m) (tpolyDeriv f)) := by
  induction m with
  | zero =>
    rw [tpolyPow, tpolyPow, tpolyPow, tpolyOne_mul, tpolyOne_mul]
    funext k
    simp [tpolySmul]
  | succ m ih =>
    rw [tpolyPow, tpolyDeriv_mul, ih, tpolyTrunc_pow]
    have hmul :
        tpolyMul (tpolySmul ((m + 1 : Nat) : ℚ)
          (tpolyMul (tpolyPow (tpolyTrunc f) m) (tpolyDeriv f))) (tpolyTrunc f) =
        tpolySmul ((m + 1 : Nat) : ℚ)
          (tpolyMul (tpolyPow (tpolyTrunc f) (m + 1)) (tpolyDeriv f)) := by
      rw [tpolySmul_mul_left, tpolyMul_assoc, tpolyMul_comm (tpolyDeriv f) (tpolyTrunc f),
          ← tpolyMul_assoc, ← tpolyPow]
    rw [hmul]
    funext k
    simp only [tpolyAdd, tpolySmul]
    have hcast : ((m + 2 : Nat) : ℚ) = ((m + 1 : Nat) : ℚ) + 1 := by
      change (((m + 1) + 1 : Nat) : ℚ) = ((m + 1 : Nat) : ℚ) + 1
      rw [Rat.natCast_add, natCast_one_q]
    rw [hcast, Rat.add_mul, Rat.one_mul]

private theorem tpolyDeriv_shiftH {n : Nat} (f : TPoly (n + 1)) :
    tpolyDeriv (tpolyShiftH f) = tpolyAdd f (tpolyShiftH (tpolyDeriv f)) := by
  funext ⟨kv, hk⟩
  cases kv with
  | zero =>
    simp [tpolyDeriv, tpolyShiftH, tpolyAdd]
  | succ j =>
    simp only [tpolyDeriv, tpolyShiftH, tpolyAdd]
    have hcast : ((j + 2 : Nat) : ℚ) = 1 + ((j + 1 : Nat) : ℚ) := by
      rw [Rat.add_comm, ← natCast_one_q, ← Rat.natCast_add]
    rw [hcast, Rat.add_mul, Rat.one_mul]

private theorem tpolyDeriv_exp (n : Nat) (a : ℚ) :
    tpolyDeriv (tpolyExp (n + 1) a) = tpolySmul a (tpolyExp n a) := by
  funext k
  simp only [tpolyDeriv, tpolyExp, tpolySmul]
  have hfk := natFact_ne_zero k.val
  have hk1 : ((k.val + 1 : Nat) : ℚ) ≠ 0 := natCast_ne_zero (Nat.succ_ne_zero k.val)
  rw [qPow, natFact, Rat.natCast_mul, q_mul_div_assoc, Rat.div_def, q_mul_inv_rev hk1 hfk]
  calc ((k.val + 1 : Nat) : ℚ) * (qPow a k.val * a) *
        (((natFact k.val : Nat) : ℚ)⁻¹ * ((k.val + 1 : Nat) : ℚ)⁻¹)
      = ((k.val + 1 : Nat) : ℚ) * ((k.val + 1 : Nat) : ℚ)⁻¹ *
        ((qPow a k.val * a) * ((natFact k.val : Nat) : ℚ)⁻¹) := by
        rw [Rat.mul_comm (((natFact k.val : Nat) : ℚ)⁻¹) (((k.val + 1 : Nat) : ℚ)⁻¹)]
        exact q_mul_mul_mul_comm _ _ _ _
    _ = 1 * ((a * qPow a k.val) * ((natFact k.val : Nat) : ℚ)⁻¹) := by
        rw [Rat.mul_inv_cancel _ hk1, Rat.mul_comm (qPow a k.val) a]
    _ = a * (qPow a k.val / ((natFact k.val : Nat) : ℚ)) := by
        rw [Rat.one_mul, Rat.mul_assoc, ← Rat.div_def]

private theorem seriesInv_mul_eq_one (f : Nat → ℚ) (hf0 : f 0 = 1) (n : Nat) :
    tpolyMul (fun k : Fin (n + 1) => seriesInvCoeff f k.val)
             (fun k : Fin (n + 1) => f k.val) = tpolyOne n := by
  funext ⟨kv, hk⟩
  simp only [tpolyMul, tpolyOne]
  cases kv with
  | zero =>
    simp [qSum, seriesInvCoeff, hf0]
  | succ j =>
    rw [qSum_succ (j + 1)]
    simp only [Nat.le_refl, dite_true, Nat.sub_self, hf0, Rat.mul_one]
    have hrest :
        qSum (j + 1) (fun i =>
          if hi : i ≤ j + 1 then seriesInvCoeff f i * f (j + 1 - i) else 0) =
        qSum (j + 1) (fun i =>
          if _ : i < j + 1 then seriesInvCoeff f i * f (j + 1 - i) else 0) := by
      apply qSum_congr
      intro i hi
      have hle : i ≤ j + 1 := Nat.le_of_lt hi
      simp [hi, hle]
    rw [hrest]
    simp only [seriesInvCoeff, Rat.add_neg_cancel, Nat.succ_ne_zero, ite_false]

private theorem toddLine_mul_toddDenom (n : Nat) :
    tpolyMul (toddLine n) (toddDenom n) = tpolyOne n := by
  apply seriesInv_mul_eq_one toddDenomCoeff
  simp [toddDenomCoeff, natFact, Rat.div_def, q_inv_one]

private theorem toddProj_mul_toddProjInv (n : Nat) :
    tpolyMul (toddProj n) (toddProjInv n) = tpolyOne n := by
  rw [toddProj, toddProjInv, ← tpolyPow_mul_comm, toddLine_mul_toddDenom, tpolyPow_one]

private theorem toddDenom_shiftH (n : Nat) :
    tpolyShiftH (toddDenom n) = tpolySub (tpolyOne (n + 1)) (tpolyExp (n + 1) (-1)) := by
  funext ⟨kv, hk⟩
  cases kv with
  | zero =>
    simp [tpolyShiftH, tpolySub, tpolyOne, tpolyExp, qPow, natFact, Rat.div_def, q_inv_one]
  | succ j =>
    simp only [tpolyShiftH, tpolySub, tpolyOne, tpolyExp, toddDenom, toddDenomCoeff,
      Nat.succ_ne_zero, ite_false, q_zero_sub]
    rw [q_sign_eq j, qPow, Rat.mul_neg, Rat.mul_one, Rat.div_def, Rat.div_def,
        Rat.neg_mul, Rat.neg_neg]

/-! ## Section 4: Polynomial uniqueness via finite differences -/

private theorem tpolyEval_sub {n : Nat} (p q : TPoly n) (t : ℚ) :
    tpolyEval (tpolySub p q) t = tpolyEval p t - tpolyEval q t := by
  simp only [tpolyEval, tpolySub, ← qSum_sub]
  apply qSum_congr
  intro k hk
  simp only [hk, dite_true, q_sub_mul]

private theorem tpolyEval_diff {n : Nat} (p : TPoly (n + 1)) (t : ℚ) :
    tpolyEval p (t + 1) - tpolyEval p t =
      tpolyEval
        (fun j : Fin (n + 1) =>
          qSum (n + 2) (fun k =>
            if hk : j.val < k ∧ k < n + 2 then
              ((natChoose k j.val : Nat) : ℚ) * p ⟨k, hk.2⟩
            else 0))
        t := by
  simp only [tpolyEval]
  rw [← qSum_sub]
  have hterm :
      qSum (n + 2) (fun k =>
        (if hk : k < n + 2 then p ⟨k, hk⟩ * qPow (t + 1) k else 0) -
        (if hk : k < n + 2 then p ⟨k, hk⟩ * qPow t k else 0)) =
      qSum (n + 2) (fun k =>
        qSum (n + 1) (fun j =>
          if hkj : j < k ∧ k < n + 2 then
            ((natChoose k j : Nat) : ℚ) * p ⟨k, hkj.2⟩ * qPow t j
          else 0)) := by
    apply qSum_congr
    intro k hk
    simp only [hk, dite_true, ← q_mul_sub]
    rw [qPow_add_binom t 1 k]
    have hpow1 : ∀ m, qPow 1 m = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [qPow, ih, Rat.mul_one]
    rw [qSum_succ k]
    rw [natChoose_self, natCast_one_q, Rat.one_mul, Nat.sub_self, qPow, Rat.mul_one,
        q_add_sub_cancel, ← qSum_mul_left]
    have hext : ∀ m, k ≤ m →
        qSum k (fun j => p ⟨k, hk⟩ * (((natChoose k j : Nat) : ℚ) * qPow t j * qPow 1 (k - j))) =
        qSum m (fun j =>
          if hkj : j < k ∧ k < n + 2 then
            ((natChoose k j : Nat) : ℚ) * p ⟨k, hkj.2⟩ * qPow t j
          else 0) := by
      intro m hm
      induction m with
      | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; rfl
      | succ m ihm =>
        by_cases hkm : k = m + 1
        · subst hkm
          apply qSum_congr
          intro j hj
          simp only [hj, hk, and_self, dite_true, hpow1, Rat.mul_one]
          rw [← Rat.mul_assoc, Rat.mul_comm (p ⟨m + 1, hk⟩)]
        · rw [qSum_succ m, ihm (by omega)]
          have hnot : ¬ (m < k ∧ k < n + 2) := by omega
          simp [hnot]
    simpa [hk] using hext (n + 1) (by omega)
  rw [hterm, qSum_swap]
  apply qSum_congr
  intro j hj
  simp only [hj, dite_true, ← qSum_mul_right]
  apply qSum_congr
  intro k hk
  by_cases hjk : j < k
  · simp [hjk, hk]
  · simp [hjk]

private theorem tpolyEval_eq_zero_imp :
    ∀ (n : Nat) (p : TPoly n), (∀ t : ℚ, tpolyEval p t = 0) → p = tpolyZero n
  | 0, p, h => by
    funext ⟨kv, hk⟩
    have hkv : kv = 0 := by omega
    subst hkv
    have h0 := h 0
    simp only [tpolyEval, qSum, qPow] at h0
    simpa [tpolyZero] using h0
  | n + 1, p, h => by
    let q : TPoly n := fun j =>
      qSum (n + 2) (fun k =>
        if hk : j.val < k ∧ k < n + 2 then
          ((natChoose k j.val : Nat) : ℚ) * p ⟨k, hk.2⟩
        else 0)
    have hq0 : ∀ t : ℚ, tpolyEval q t = 0 := by
      intro t
      have hd := tpolyEval_diff p t
      rw [h (t + 1), h t, q_sub_self] at hd
      exact hd.symm
    have hqz : q = tpolyZero n := tpolyEval_eq_zero_imp n q hq0
    have htop : p ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = 0 := by
      have hqn := congrFun hqz ⟨n, Nat.lt_succ_self n⟩
      simp only [q, tpolyZero] at hqn
      rw [qSum_single (n + 2) (n + 1) _ (Nat.lt_succ_self (n + 1))] at hqn
      · simp only [Nat.lt_succ_self, and_self, dite_true] at hqn
        have hch : natChoose (n + 1) n = n + 1 := by
          have hcf := natChoose_fact (n + 1) n (Nat.le_succ n)
          have hsub : n + 1 - n = 1 := by omega
          rw [hsub] at hcf
          simp only [natFact, Nat.mul_one, Nat.zero_add] at hcf
          exact Nat.eq_of_mul_eq_mul_right (natFact_pos n) hcf
        rw [hch] at hqn
        exact q_eq_zero_of_mul_eq_zero_left (natCast_ne_zero (Nat.succ_ne_zero n)) hqn
      · intro k hk hne
        have hnot : ¬ (n < k ∧ k < n + 2) := by omega
        simp [hnot]
    have htrunc : tpolyTrunc p = tpolyZero n := by
      apply tpolyEval_eq_zero_imp n (tpolyTrunc p)
      intro t
      have ht := h t
      simp only [tpolyEval] at ht ⊢
      rw [qSum_succ (n + 1)] at ht
      simp only [Nat.lt_succ_self, dite_true, htop, Rat.zero_mul, Rat.add_zero] at ht
      have hcongr :
          qSum (n + 1) (fun k => if hk : k < n + 1 then tpolyTrunc p ⟨k, hk⟩ * qPow t k else 0) =
          qSum (n + 1) (fun k => if hk : k < n + 2 then p ⟨k, hk⟩ * qPow t k else 0) := by
        apply qSum_congr
        intro k hk
        have hk2 : k < n + 2 := Nat.lt_trans hk (Nat.lt_succ_self (n + 1))
        simp [hk, hk2, tpolyTrunc]
      rw [hcongr]
      exact ht
    funext ⟨kv, hk⟩
    by_cases hkn : kv = n + 1
    · subst hkn; exact htop
    · have hlt : kv < n + 1 := by omega
      exact congrFun htrunc ⟨kv, hlt⟩

private theorem tpolyEval_injective {n : Nat} {p₁ p₂ : TPoly n}
    (h : ∀ t : ℚ, tpolyEval p₁ t = tpolyEval p₂ t) : p₁ = p₂ := by
  have hsub : tpolySub p₁ p₂ = tpolyZero n := by
    apply tpolyEval_eq_zero_imp
    intro t
    rw [tpolyEval_sub, h t, q_sub_self]
  funext k
  exact q_eq_of_sub_eq_zero (congrFun hsub k)

private theorem tpolyEval_const_of_periodic {n : Nat} (p : TPoly n)
    (hper : ∀ t : ℚ, tpolyEval p (t + 1) = tpolyEval p t)
    (hneg1 : tpolyEval p (-1) = 0) :
    ∀ t : ℚ, tpolyEval p t = 0 := by
  cases n with
  | zero =>
    intro t
    have h0 : ∀ x : ℚ, tpolyEval p x = p ⟨0, Nat.zero_lt_one⟩ := by
      intro x
      simp [tpolyEval, qSum, qPow]
    rw [h0 t, ← h0 (-1), hneg1]
  | succ n =>
    let q : TPoly n := fun j =>
      qSum (n + 2) (fun k =>
        if hk : j.val < k ∧ k < n + 2 then
          ((natChoose k j.val : Nat) : ℚ) * p ⟨k, hk.2⟩
        else 0)
    have hqz : q = tpolyZero n := by
      apply tpolyEval_eq_zero_imp
      intro t
      rw [← tpolyEval_diff p t, hper t, q_sub_self]
    have hp_zero : ∀ d, ∀ k (hk : k < n + 2), k ≥ n + 2 - d → k ≥ 1 → p ⟨k, hk⟩ = 0 := by
      intro d
      induction d with
      | zero => intro k hk hge _; omega
      | succ d ihd =>
        intro k hk hge hk1
        by_cases hgt : k ≥ n + 2 - d
        · exact ihd k hk hgt hk1
        · have hjlt : k - 1 < n + 1 := by omega
          have hqj := congrFun hqz ⟨k - 1, hjlt⟩
          simp only [q, tpolyZero] at hqj
          rw [qSum_single (n + 2) k _ hk] at hqj
          · have hlt : k - 1 < k := by omega
            simp only [hlt, hk, and_self, dite_true] at hqj
            have hch : natChoose k (k - 1) = k := by
              have hcf := natChoose_fact k (k - 1) (Nat.sub_le k 1)
              have hsub : k - (k - 1) = 1 := by omega
              rw [hsub] at hcf
              simp only [natFact, Nat.mul_one, Nat.zero_add] at hcf
              have hfk : natFact k = k * natFact (k - 1) := by
                cases k with
                | zero => omega
                | succ m => rfl
              rw [hfk] at hcf
              exact Nat.eq_of_mul_eq_mul_right (natFact_pos (k - 1)) hcf
            rw [hch] at hqj
            exact q_eq_zero_of_mul_eq_zero_left (natCast_ne_zero (by omega)) hqj
          · intro m hm hne
            by_cases hlt : k - 1 < m
            · have hmge : m ≥ n + 2 - d := by omega
              have hpm := ihd m hm hmge (by omega)
              simp [hlt, hm, hpm]
            · simp [hlt]
    have hconst : ∀ x : ℚ, tpolyEval p x = p ⟨0, Nat.zero_lt_succ _⟩ := by
      intro x
      simp only [tpolyEval]
      rw [qSum_single (n + 2) 0 _ (Nat.zero_lt_succ _)]
      · simp [qPow]
      · intro k hk hne
        have hpk := hp_zero (n + 2) k hk (by omega) (by omega)
        simp [hk, hpk]
    intro t
    rw [hconst t, ← hconst (-1), hneg1]

/-! ## Section 5: Hirzebruch-Riemann-Roch theorem on P^n (Part 1) -/

private theorem qBinomShift_zero (x : ℚ) : qBinomShift x 0 = 1 := by
  simp [qBinomShift, qProd, natFact, Rat.div_def, q_inv_one]

private theorem qBinomShift_neg_one (n : Nat) : qBinomShift (-1) (n + 1) = 0 := by
  simp only [qBinomShift]
  rw [qProd_succ_shift]
  have h0 : (-1 : ℚ) + ((0 + 1 : Nat) : ℚ) = 0 := by
    rw [Nat.zero_add, natCast_one_q, Rat.neg_add_cancel]
  rw [h0, Rat.zero_mul, Rat.div_def, Rat.zero_mul]

private theorem qBinomShift_diff (x : ℚ) (n : Nat) :
    qBinomShift x (n + 1) - qBinomShift (x - 1) (n + 1) = qBinomShift x n := by
  simp only [qBinomShift]
  rw [q_div_sub_div_same]
  have h1 : qProd (n + 1) (fun j => x + ((j + 1 : Nat) : ℚ)) =
      qProd n (fun j => x + ((j + 1 : Nat) : ℚ)) * (x + ((n + 1 : Nat) : ℚ)) := rfl
  have h2 : qProd (n + 1) (fun j => x - 1 + ((j + 1 : Nat) : ℚ)) =
      x * qProd n (fun j => x + ((j + 1 : Nat) : ℚ)) := by
    rw [qProd_succ_shift]
    have h0 : x - 1 + ((0 + 1 : Nat) : ℚ) = x := by
      rw [Nat.zero_add, natCast_one_q, q_sub_add_cancel]
    rw [h0]
    congr 1
    apply qProd_congr
    intro j _
    rw [Rat.natCast_add, natCast_one_q, Rat.add_comm ((j + 1 : Nat) : ℚ) 1, ← Rat.add_assoc, q_sub_add_cancel]
  rw [h1, h2, Rat.mul_comm x (qProd n _), ← q_mul_sub]
  have hsub : x + ((n + 1 : Nat) : ℚ) - x = ((n + 1 : Nat) : ℚ) := by
    rw [Rat.add_comm, q_add_sub_cancel]
  rw [hsub, natFact, Rat.natCast_mul]
  have hn1 : ((n + 1 : Nat) : ℚ) ≠ 0 := natCast_ne_zero (Nat.succ_ne_zero n)
  have hfn : ((natFact n : Nat) : ℚ) ≠ 0 := natFact_ne_zero n
  rw [Rat.div_def, q_mul_inv_rev hn1 hfn, Rat.div_def]
  calc qProd n (fun j => x + ((j + 1 : Nat) : ℚ)) * ((n + 1 : Nat) : ℚ) *
        (((natFact n : Nat) : ℚ)⁻¹ * ((n + 1 : Nat) : ℚ)⁻¹)
      = qProd n (fun j => x + ((j + 1 : Nat) : ℚ)) *
        (((n + 1 : Nat) : ℚ) * ((n + 1 : Nat) : ℚ)⁻¹) *
        ((natFact n : Nat) : ℚ)⁻¹ := by
        rw [Rat.mul_comm (((natFact n : Nat) : ℚ)⁻¹), Rat.mul_assoc,
            ← Rat.mul_assoc ((n + 1 : Nat) : ℚ), ← Rat.mul_assoc]
    _ = qProd n (fun j => x + ((j + 1 : Nat) : ℚ)) * ((natFact n : Nat) : ℚ)⁻¹ := by
        rw [Rat.mul_inv_cancel _ hn1, Rat.mul_one]

/-- Polynomial representation of `qBinomShift x n` as a `TPoly n`. -/
private def binomShiftPoly : (n : Nat) → TPoly n
  | 0 => tpolyOne 0
  | n + 1 =>
    fun k =>
      ((if hk : k.val < n + 1 then
          ((n + 1 : Nat) : ℚ) * binomShiftPoly n ⟨k.val, hk⟩
        else 0) +
       (match hk : k.val with
        | 0 => 0
        | j + 1 => binomShiftPoly n ⟨j, Nat.lt_of_succ_lt_succ (hk ▸ k.isLt)⟩)) /
      ((n + 1 : Nat) : ℚ)

private theorem tpolyEval_binomShiftPoly (n : Nat) (x : ℚ) :
    tpolyEval (binomShiftPoly n) x = qBinomShift x n := by
  induction n with
  | zero =>
    simp [binomShiftPoly, tpolyEval, qSum, tpolyOne, qPow, qBinomShift_zero]
  | succ n ih =>
    have hrec : qBinomShift x (n + 1) =
        (x + ((n + 1 : Nat) : ℚ)) * qBinomShift x n / ((n + 1 : Nat) : ℚ) := by
      simp only [qBinomShift, qProd, natFact, Rat.natCast_mul]
      have hn1 := natCast_ne_zero (Nat.succ_ne_zero n)
      have hfn := natFact_ne_zero n
      rw [Rat.div_def, Rat.div_def, Rat.div_def, q_mul_inv_rev hn1 hfn]
      rw [Rat.mul_comm (qProd n (fun j => x + ((j + 1 : Nat) : ℚ))) (x + ((n + 1 : Nat) : ℚ)),
          q_mul_mul_mul_comm]
      rw [Rat.mul_comm (x + ((n + 1 : Nat) : ℚ)) ((natFact n : Nat) : ℚ)⁻¹]
      rw [Rat.mul_comm ((natFact n : Nat) : ℚ)⁻¹ (x + ((n + 1 : Nat) : ℚ))]
      rw [← Rat.mul_assoc, Rat.mul_assoc (x + ((n + 1 : Nat) : ℚ)),
          Rat.mul_comm ((natFact n : Nat) : ℚ)⁻¹ (qProd n (fun j => x + ((j + 1 : Nat) : ℚ))),
          ← Rat.mul_assoc]
    rw [hrec, ← ih]
    simp only [tpolyEval, binomShiftPoly]
    rw [Rat.div_def]
    have hsplit :
        qSum (n + 2) (fun k =>
          if hk : k < n + 2 then
            ((if hk1 : k < n + 1 then ((n + 1 : Nat) : ℚ) * binomShiftPoly n ⟨k, hk1⟩ else 0) +
             (match hk2 : (⟨k, hk⟩ : Fin (n + 2)).val with
              | 0 => 0
              | j + 1 => binomShiftPoly n ⟨j, Nat.lt_of_succ_lt_succ (hk2 ▸ hk)⟩)) /
            ((n + 1 : Nat) : ℚ) * qPow x k
          else 0) =
        qSum (n + 2) (fun k =>
          (if hk1 : k < n + 1 then
            ((n + 1 : Nat) : ℚ) * binomShiftPoly n ⟨k, hk1⟩ * qPow x k
          else 0) +
          (match k with
           | 0 => 0
           | j + 1 =>
             if hj : j < n + 1 then binomShiftPoly n ⟨j, hj⟩ * qPow x (j + 1) else 0)) *
        ((n + 1 : Nat) : ℚ)⁻¹ := by
      rw [← qSum_mul_right]
      apply qSum_congr
      intro k hk
      simp only [hk, dite_true, Rat.div_def]
      cases k with
      | zero =>
        simp only [Nat.zero_lt_succ, dite_true, Rat.add_zero]
        rw [Rat.mul_assoc, Rat.mul_comm (((n + 1 : Nat) : ℚ)⁻¹), ← Rat.mul_assoc]
      | succ j =>
        have hj : j < n + 1 := Nat.lt_of_succ_lt_succ hk
        simp only [hj, dite_true]
        rw [Rat.mul_assoc, Rat.mul_comm (((n + 1 : Nat) : ℚ)⁻¹), ← Rat.mul_assoc, Rat.add_mul]
        by_cases h1 : j + 1 < n + 1 <;> simp [h1]
    rw [hsplit, qSum_add]
    congr 1
    have hA :
        qSum (n + 2) (fun k =>
          if hk1 : k < n + 1 then
            ((n + 1 : Nat) : ℚ) * binomShiftPoly n ⟨k, hk1⟩ * qPow x k
          else 0) =
        ((n + 1 : Nat) : ℚ) *
        qSum (n + 1) (fun k => if hk1 : k < n + 1 then binomShiftPoly n ⟨k, hk1⟩ * qPow x k else 0) := by
      rw [qSum_succ (n + 1)]
      simp only [Nat.lt_irrefl, dite_false, Rat.add_zero, ← qSum_mul_left]
      apply qSum_congr
      intro k hk
      simp [hk, Rat.mul_assoc]
    have hB :
        qSum (n + 2) (fun k =>
          match k with
          | 0 => 0
          | j + 1 =>
            if hj : j < n + 1 then binomShiftPoly n ⟨j, hj⟩ * qPow x (j + 1) else 0) =
        x * qSum (n + 1) (fun k => if hk1 : k < n + 1 then binomShiftPoly n ⟨k, hk1⟩ * qPow x k else 0) := by
      rw [qSum_succ_shift (n + 1), Rat.zero_add, ← qSum_mul_left]
      apply qSum_congr
      intro j hj
      simp only [hj, dite_true, qPow]
      rw [Rat.mul_comm x, Rat.mul_assoc]
    rw [hA, hB, Rat.add_comm, ← Rat.add_mul]

/-- The HRR top-degree coefficient `[h^n](exp(m * h) * td(T_{P^n}))`. -/
private def hrrCoeff (n : Nat) (m : ℚ) : ℚ :=
  tpolyMul (tpolyExp n m) (toddProj n) ⟨n, Nat.lt_succ_self n⟩

/-- Polynomial representation of `hrrCoeff n m` in `m`. -/
private def hrrPoly (n : Nat) (Q : TPoly n) : TPoly n :=
  fun k => Q ⟨n - k.val, Nat.lt_succ_of_le (Nat.sub_le n k.val)⟩ / ((natFact k.val : Nat) : ℚ)

private theorem tpolyMul_exp_top_eq_eval (n : Nat) (Q : TPoly n) (t : ℚ) :
    tpolyMul (tpolyExp n t) Q ⟨n, Nat.lt_succ_self n⟩ = tpolyEval (hrrPoly n Q) t := by
  simp only [tpolyMul, tpolyExp, tpolyEval, hrrPoly]
  apply qSum_congr
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp hk
  simp only [hle, hk, dite_true]
  rw [q_div_mul_eq, Rat.mul_comm (qPow t k), ← q_div_mul_eq]

private theorem hrrCoeff_zero (m : ℚ) : hrrCoeff 0 m = 1 := by
  simp [hrrCoeff, tpolyMul, tpolyExp, toddProj, tpolyPow, toddLine, seriesInvCoeff,
    tpolyOne, qSum, qPow, natFact, Rat.div_def, q_inv_one]

private theorem hrrCoeff_diff (n : Nat) (m : ℚ) :
    hrrCoeff (n + 1) m - hrrCoeff (n + 1) (m - 1) = hrrCoeff n m := by
  simp only [hrrCoeff]
  have hexp : tpolySub (tpolyExp (n + 1) m) (tpolyExp (n + 1) (m - 1)) =
      tpolyMul (tpolyExp (n + 1) m) (tpolyShiftH (toddDenom n)) := by
    rw [toddDenom_shiftH, tpolyMul_sub, tpolyMul_one, tpolyExp_add]
    congr 2
    exact Rat.sub_eq_add_neg m 1
  have hmul :
      tpolySub (tpolyMul (tpolyExp (n + 1) m) (toddProj (n + 1)))
               (tpolyMul (tpolyExp (n + 1) (m - 1)) (toddProj (n + 1))) =
      tpolyShiftH (tpolyMul (tpolyExp n m) (toddProj n)) := by
    rw [← tpolySub_mul, hexp, toddProj, tpolyPow]
    calc tpolyMul (tpolyMul (tpolyExp (n + 1) m) (tpolyShiftH (toddDenom n)))
                  (tpolyMul (tpolyPow (toddLine (n + 1)) (n + 1)) (toddLine (n + 1)))
        = tpolyMul (tpolyMul (tpolyExp (n + 1) m) (tpolyPow (toddLine (n + 1)) (n + 1)))
                   (tpolyMul (tpolyShiftH (toddDenom n)) (toddLine (n + 1))) := by
          rw [tpolyMul_assoc, ← tpolyMul_assoc (tpolyShiftH (toddDenom n)),
              tpolyMul_comm (tpolyShiftH (toddDenom n)) (tpolyPow (toddLine (n + 1)) (n + 1)),
              tpolyMul_assoc (tpolyPow (toddLine (n + 1)) (n + 1)),
              ← tpolyMul_assoc]
      _ = tpolyMul (tpolyMul (tpolyExp (n + 1) m) (tpolyPow (toddLine (n + 1)) (n + 1)))
                   (tpolyShiftH (tpolyOne n)) := by
          rw [tpolyMul_shiftH_left, tpolyTrunc_toddLine, tpolyMul_comm (toddDenom n) (toddLine n), toddLine_mul_toddDenom]
      _ = tpolyShiftH (tpolyMul (tpolyTrunc (tpolyMul (tpolyExp (n + 1) m)
            (tpolyPow (toddLine (n + 1)) (n + 1)))) (tpolyOne n)) :=
          tpolyMul_shiftH_right _ _
      _ = tpolyShiftH (tpolyMul (tpolyExp n m) (toddProj n)) := by
          rw [tpolyMul_one, tpolyTrunc_mul, tpolyTrunc_tpolyExp, tpolyTrunc_pow,
              tpolyTrunc_toddLine, toddProj]
  have hev := congrFun hmul ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
  simpa [tpolySub, tpolyShiftH] using hev

/-- Key ODE for the Todd series `T(h) = h / (1 - exp(-h))`:
    `T(h) - h * T'(h) = T(h)^2 * exp(-h)` in `Q[h] / (h^(n+2))`. -/
private theorem toddLine_ode (n : Nat) :
    tpolySub (toddLine (n + 1)) (tpolyShiftH (tpolyDeriv (toddLine (n + 1)))) =
      tpolyMul (tpolyMul (toddLine (n + 1)) (toddLine (n + 1))) (tpolyExp (n + 1) (-1)) := by
  have hd_eq :
      tpolyAdd (toddDenom (n + 1)) (tpolyShiftH (tpolyDeriv (toddDenom (n + 1)))) =
        tpolyExp (n + 1) (-1) := by
    have h1 := congrArg tpolyDeriv (toddDenom_shiftH (n + 1))
    rw [tpolyDeriv_shiftH, tpolyDeriv_sub, tpolyDeriv_one, tpolyDeriv_exp] at h1
    funext k
    have hk := congrFun h1 k
    simp only [tpolySub, tpolyZero, tpolySmul, q_zero_sub, Rat.neg_mul, Rat.one_mul,
      Rat.neg_neg] at hk
    exact hk
  have htd_deriv :
      tpolyAdd (tpolyMul (tpolyDeriv (toddLine (n + 1))) (toddDenom n))
               (tpolyMul (toddLine n) (tpolyDeriv (toddDenom (n + 1)))) =
        tpolyZero n := by
    have h2 := congrArg tpolyDeriv (toddLine_mul_toddDenom (n + 1))
    rw [tpolyDeriv_mul, tpolyDeriv_one, tpolyTrunc_toddLine] at h2
    exact h2
  have htd_shift :
      tpolyAdd (tpolyMul (tpolyShiftH (tpolyDeriv (toddLine (n + 1)))) (toddDenom (n + 1)))
               (tpolyMul (toddLine (n + 1)) (tpolyShiftH (tpolyDeriv (toddDenom (n + 1))))) =
        tpolyZero (n + 1) := by
    have h3 := congrArg tpolyShiftH htd_deriv
    rw [tpolyShiftH_add, tpolyShiftH_zero] at h3
    rw [tpolyMul_shiftH_left, tpolyMul_shiftH_right, tpolyTrunc_toddLine]
    exact h3
  have hstep1 :
      tpolyAdd (tpolyOne (n + 1))
               (tpolyMul (toddLine (n + 1)) (tpolyShiftH (tpolyDeriv (toddDenom (n + 1))))) =
        tpolyMul (toddLine (n + 1)) (tpolyExp (n + 1) (-1)) := by
    have h4 := congrArg (tpolyMul (toddLine (n + 1))) hd_eq
    rw [tpolyMul_add, toddLine_mul_toddDenom] at h4
    exact h4
  have hstep2 :
      tpolySub (tpolyOne (n + 1))
               (tpolyMul (tpolyShiftH (tpolyDeriv (toddLine (n + 1)))) (toddDenom (n + 1))) =
        tpolyMul (toddLine (n + 1)) (tpolyExp (n + 1) (-1)) := by
    funext k
    have ha := congrFun hstep1 k
    have hb := congrFun htd_shift k
    simp only [tpolyAdd, tpolyZero, tpolySub] at ha hb ⊢
    have hneg : tpolyMul (toddLine (n + 1)) (tpolyShiftH (tpolyDeriv (toddDenom (n + 1)))) k =
        - tpolyMul (tpolyShiftH (tpolyDeriv (toddLine (n + 1)))) (toddDenom (n + 1)) k := by
      have hc := congrArg (fun z => z - tpolyMul (tpolyShiftH (tpolyDeriv (toddLine (n + 1)))) (toddDenom (n + 1)) k) hb
      rw [Rat.add_comm, q_add_sub_cancel, q_zero_sub] at hc
      exact hc
    rw [← ha, hneg, Rat.sub_eq_add_neg]
  have hstep3 := congrArg (tpolyMul (toddLine (n + 1))) hstep2
  rw [tpolyMul_sub, tpolyMul_one] at hstep3
  have hcancel :
      tpolyMul (toddLine (n + 1))
        (tpolyMul (tpolyShiftH (tpolyDeriv (toddLine (n + 1)))) (toddDenom (n + 1))) =
      tpolyShiftH (tpolyDeriv (toddLine (n + 1))) := by
    rw [tpolyMul_comm (tpolyShiftH (tpolyDeriv (toddLine (n + 1)))),
        ← tpolyMul_assoc, toddLine_mul_toddDenom, tpolyOne_mul]
  rw [hcancel, ← tpolyMul_assoc] at hstep3
  exact hstep3

private theorem hrrCoeff_neg_one (n : Nat) : hrrCoeff (n + 1) (-1) = 0 := by
  have hode := toddLine_ode n
  have hmul := congrArg
    (fun z => tpolySmul ((n + 1 : Nat) : ℚ) (tpolyMul (tpolyPow (toddLine (n + 1)) n) z))
    hode
  rw [tpolyMul_sub, tpolySmul_sub] at hmul
  have hA : tpolyMul (tpolyPow (toddLine (n + 1)) n) (toddLine (n + 1)) =
      tpolyPow (toddLine (n + 1)) (n + 1) := rfl
  have hB :
      tpolySmul ((n + 1 : Nat) : ℚ)
        (tpolyMul (tpolyPow (toddLine (n + 1)) n)
                  (tpolyShiftH (tpolyDeriv (toddLine (n + 1))))) =
      tpolyShiftH (tpolyDeriv (tpolyPow (toddLine (n + 1)) (n + 1))) := by
    rw [tpolyMul_shiftH_right, tpolyTrunc_pow, tpolyTrunc_toddLine, tpolyDeriv_pow]
    funext ⟨kv, hk⟩
    cases kv with
    | zero => simp [tpolySmul, tpolyShiftH]
    | succ j => simp [tpolySmul, tpolyShiftH]; rfl
  have hC :
      tpolyMul (tpolyPow (toddLine (n + 1)) n)
        (tpolyMul (tpolyMul (toddLine (n + 1)) (toddLine (n + 1))) (tpolyExp (n + 1) (-1))) =
      tpolyMul (tpolyExp (n + 1) (-1)) (toddProj (n + 1)) := by
    rw [toddProj, tpolyPow, tpolyPow, tpolyMul_comm (tpolyExp (n + 1) (-1)),
        ← tpolyMul_assoc, ← tpolyMul_assoc]
  rw [hA, hB, hC] at hmul
  have hev := congrFun hmul ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
  simp only [tpolySub, tpolySmul, tpolyShiftH, tpolyDeriv] at hev
  rw [q_sub_self] at hev
  exact q_eq_zero_of_mul_eq_zero_left (natCast_ne_zero (Nat.succ_ne_zero n)) hev.symm

private theorem hrrCoeff_eq_qBinomShift (n : Nat) :
    ∀ m : ℚ, hrrCoeff n m = qBinomShift m n := by
  induction n with
  | zero =>
    intro m
    rw [hrrCoeff_zero, qBinomShift_zero]
  | succ n ih =>
    let D : TPoly (n + 1) := tpolySub (hrrPoly (n + 1) (toddProj (n + 1))) (binomShiftPoly (n + 1))
    have hD_eval : ∀ x : ℚ, tpolyEval D x = hrrCoeff (n + 1) x - qBinomShift x (n + 1) := by
      intro x
      rw [tpolyEval_sub, ← tpolyMul_exp_top_eq_eval, tpolyEval_binomShiftPoly]
      rfl
    have hper : ∀ x : ℚ, tpolyEval D (x + 1) = tpolyEval D x := by
      intro x
      rw [hD_eval (x + 1), hD_eval x]
      have h1 := hrrCoeff_diff n (x + 1)
      have h2 := qBinomShift_diff (x + 1) n
      rw [q_add_sub_cancel] at h1 h2
      rw [ih (x + 1)] at h1
      have hsub : hrrCoeff (n + 1) (x + 1) - hrrCoeff (n + 1) x =
          qBinomShift (x + 1) (n + 1) - qBinomShift x (n + 1) := by
        rw [h1, h2]
      calc hrrCoeff (n + 1) (x + 1) - qBinomShift (x + 1) (n + 1)
          = (hrrCoeff (n + 1) (x + 1) - hrrCoeff (n + 1) x) + hrrCoeff (n + 1) x -
              qBinomShift (x + 1) (n + 1) := by rw [q_sub_add_cancel]
        _ = (qBinomShift (x + 1) (n + 1) - qBinomShift x (n + 1)) + hrrCoeff (n + 1) x -
              qBinomShift (x + 1) (n + 1) := by rw [hsub]
        _ = hrrCoeff (n + 1) x - qBinomShift x (n + 1) := by
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
            calc (qBinomShift (x + 1) (n + 1) + -qBinomShift x (n + 1)) +
                   hrrCoeff (n + 1) x + -qBinomShift (x + 1) (n + 1)
                = (qBinomShift (x + 1) (n + 1) + -qBinomShift x (n + 1)) +
                   (hrrCoeff (n + 1) x + -qBinomShift (x + 1) (n + 1)) := Rat.add_assoc _ _ _
              _ = (qBinomShift (x + 1) (n + 1) + -qBinomShift (x + 1) (n + 1)) +
                   (-qBinomShift x (n + 1) + hrrCoeff (n + 1) x) := by
                  rw [Rat.add_comm (hrrCoeff (n + 1) x), q_add_add_add_comm]
              _ = hrrCoeff (n + 1) x + -qBinomShift x (n + 1) := by
                  rw [Rat.add_neg_cancel, Rat.zero_add, Rat.add_comm]
    have hneg1 : tpolyEval D (-1) = 0 := by
      rw [hD_eval (-1), hrrCoeff_neg_one, qBinomShift_neg_one, q_sub_self]
    intro m
    have h0 := tpolyEval_const_of_periodic D hper hneg1 m
    rw [hD_eval m] at h0
    exact q_eq_of_sub_eq_zero h0

private theorem part1_hrr (n : Nat) (E : VirtualBundle) (t : ℚ) :
    hilbertPoly n E t =
      tpolyMul (tpolyMul (chernChar n E) (tpolyExp n t)) (toddProj n)
        ⟨n, Nat.lt_succ_self n⟩ := by
  induction E with
  | nil =>
    simp [hilbertPoly, chernChar, tpolyZero_mul, tpolyZero]
  | cons p rest ih =>
    rcases p with ⟨a, m⟩
    simp only [hilbertPoly, chernChar]
    rw [tpolyAdd_mul, tpolyAdd_mul, ih]
    simp only [tpolyAdd]
    congr 1
    rw [tpolySmul_mul_left, tpolySmul_mul_left]
    simp only [tpolySmul]
    congr 1
    rw [tpolyExp_add, Rat.add_comm (m : ℚ) t]
    exact (hrrCoeff_eq_qBinomShift n (t + (m : ℚ))).symm

/-! ## Section 6: Koszul relation and functoriality (Part 2) -/

private theorem tpolyPow_zero_const {n : Nat} (f : TPoly n) (hf0 : f ⟨0, Nat.zero_lt_succ n⟩ = 0) :
    ∀ m (k : Fin (n + 1)), k.val < m → tpolyPow f m k = 0 := by
  intro m
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    rw [tpolyPow]
    simp only [tpolyMul]
    calc qSum (k.val + 1) _ = qSum (k.val + 1) (fun _ => 0) := by
          apply qSum_congr
          intro i hi
          have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
          simp only [hle, dite_true]
          by_cases him : i < m
          · rw [ih ⟨i, Nat.lt_of_le_of_lt hle k.isLt⟩ him, Rat.zero_mul]
          · have hsub : k.val - i = 0 := by omega
            have hfin : (⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin (n + 1)) =
                ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hsub
            rw [hfin, hf0, Rat.mul_zero]
      _ = 0 := qSum_zero _

private theorem tpolyPow_binom {n : Nat} (a b : TPoly n) (m : Nat) :
    tpolyPow (tpolyAdd a b) m =
      fun k =>
        qSum (m + 1) (fun j =>
          ((natChoose m j : Nat) : ℚ) *
          tpolyMul (tpolyPow a (m - j)) (tpolyPow b j) k) := by
  induction m with
  | zero =>
    funext k
    simp [tpolyPow, qSum, natChoose, tpolyOne_mul]
  | succ m ih =>
    rw [tpolyPow, ih, tpolyMul_add]
    have hA :
        tpolyMul
          (fun k => qSum (m + 1) (fun j =>
            ((natChoose m j : Nat) : ℚ) * tpolyMul (tpolyPow a (m - j)) (tpolyPow b j) k)) a =
        fun k => qSum (m + 1) (fun j =>
          ((natChoose m j : Nat) : ℚ) * tpolyMul (tpolyPow a (m + 1 - j)) (tpolyPow b j) k) := by
      funext k
      have h1 :
          qSum (k.val + 1) (fun i =>
            if hi : i ≤ k.val then
              qSum (m + 1) (fun j =>
                ((natChoose m j : Nat) : ℚ) *
                tpolyMul (tpolyPow a (m - j)) (tpolyPow b j) ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩) *
              a ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
            else 0) =
          qSum (k.val + 1) (fun i =>
            qSum (m + 1) (fun j =>
              if hi : i ≤ k.val then
                ((natChoose m j : Nat) : ℚ) *
                (tpolyMul (tpolyPow a (m - j)) (tpolyPow b j) ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ *
                 a ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
              else 0)) := by
        apply qSum_congr
        intro i hi
        have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
        simp only [hle, dite_true, ← qSum_mul_right]
        apply qSum_congr
        intro j _
        rw [Rat.mul_assoc]
      trans qSum (k.val + 1) (fun i =>
            if hi : i ≤ k.val then
              qSum (m + 1) (fun j =>
                ((natChoose m j : Nat) : ℚ) *
                tpolyMul (tpolyPow a (m - j)) (tpolyPow b j) ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩) *
              a ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
            else 0)
      · rfl
      rw [h1, qSum_swap]
      apply qSum_congr
      intro j hj
      have hmul_out :
          qSum (k.val + 1) (fun i =>
            if hi : i ≤ k.val then
              ((natChoose m j : Nat) : ℚ) *
              (tpolyMul (tpolyPow a (m - j)) (tpolyPow b j) ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ *
               a ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
            else 0) =
          ((natChoose m j : Nat) : ℚ) *
          tpolyMul (tpolyMul (tpolyPow a (m - j)) (tpolyPow b j)) a k := by
        simp only [tpolyMul, ← qSum_mul_left]
        apply qSum_congr
        intro i hi
        have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
        simp [hle]
      rw [hmul_out]
      congr 1
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      have hre :
          tpolyMul (tpolyMul (tpolyPow a (m - j)) (tpolyPow b j)) a =
          tpolyMul (tpolyPow a (m + 1 - j)) (tpolyPow b j) := by
        rw [hsub, tpolyPow, tpolyMul_assoc, tpolyMul_comm (tpolyPow b j) a, ← tpolyMul_assoc]
      exact congrFun hre k
    have hB :
        tpolyMul
          (fun k => qSum (m + 1) (fun j =>
            ((natChoose m j : Nat) : ℚ) * tpolyMul (tpolyPow a (m - j)) (tpolyPow b j) k)) b =
        fun k => qSum (m + 1) (fun j =>
          ((natChoose m j : Nat) : ℚ) * tpolyMul (tpolyPow a (m - j)) (tpolyPow b (j + 1)) k) := by
      funext k
      have h1 :
          qSum (k.val + 1) (fun i =>
            if hi : i ≤ k.val then
              qSum (m + 1) (fun j =>
                ((natChoose m j : Nat) : ℚ) *
                tpolyMul (tpolyPow a (m - j)) (tpolyPow b j) ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩) *
              b ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
            else 0) =
          qSum (k.val + 1) (fun i =>
            qSum (m + 1) (fun j =>
              if hi : i ≤ k.val then
                ((natChoose m j : Nat) : ℚ) *
                (tpolyMul (tpolyPow a (m - j)) (tpolyPow b j) ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ *
                 b ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
              else 0)) := by
        apply qSum_congr
        intro i hi
        have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
        simp only [hle, dite_true, ← qSum_mul_right]
        apply qSum_congr
        intro j _
        rw [Rat.mul_assoc]
      trans qSum (k.val + 1) (fun i =>
            if hi : i ≤ k.val then
              qSum (m + 1) (fun j =>
                ((natChoose m j : Nat) : ℚ) *
                tpolyMul (tpolyPow a (m - j)) (tpolyPow b j) ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩) *
              b ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
            else 0)
      · rfl
      rw [h1, qSum_swap]
      apply qSum_congr
      intro j _
      have hmul_out :
          qSum (k.val + 1) (fun i =>
            if hi : i ≤ k.val then
              ((natChoose m j : Nat) : ℚ) *
              (tpolyMul (tpolyPow a (m - j)) (tpolyPow b j) ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ *
               b ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
            else 0) =
          ((natChoose m j : Nat) : ℚ) *
          tpolyMul (tpolyMul (tpolyPow a (m - j)) (tpolyPow b j)) b k := by
        simp only [tpolyMul, ← qSum_mul_left]
        apply qSum_congr
        intro i hi
        have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
        simp [hle]
      rw [hmul_out]
      congr 1
      have hre :
          tpolyMul (tpolyMul (tpolyPow a (m - j)) (tpolyPow b j)) b =
          tpolyMul (tpolyPow a (m - j)) (tpolyPow b (j + 1)) := by
        rw [tpolyPow, tpolyMul_assoc]
      exact congrFun hre k
    rw [hA, hB]
    funext k
    simp only [tpolyAdd]
    have hA' :
        qSum (m + 1) (fun j =>
          ((natChoose m j : Nat) : ℚ) * tpolyMul (tpolyPow a (m + 1 - j)) (tpolyPow b j) k) =
        qSum (m + 2) (fun j =>
          ((natChoose m j : Nat) : ℚ) * tpolyMul (tpolyPow a (m + 1 - j)) (tpolyPow b j) k) := by
      rw [qSum_succ (m + 1), natChoose_gt (Nat.lt_succ_self m), natCast_zero_q, Rat.zero_mul,
          Rat.add_zero]
    have hB' :
        qSum (m + 1) (fun j =>
          ((natChoose m j : Nat) : ℚ) * tpolyMul (tpolyPow a (m - j)) (tpolyPow b (j + 1)) k) =
        qSum (m + 2) (fun j =>
          if j = 0 then 0
          else ((natChoose m (j - 1) : Nat) : ℚ) *
               tpolyMul (tpolyPow a (m + 1 - j)) (tpolyPow b j) k) := by
      rw [qSum_succ_shift (m + 1)]
      simp only [ite_true, Rat.zero_add]
      apply qSum_congr
      intro j _
      simp [Nat.succ_sub_succ_eq_sub]
    rw [hA', hB', ← qSum_add]
    apply qSum_congr
    intro j _
    cases j with
    | zero => simp [natChoose]
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, natChoose, Rat.natCast_add, Rat.add_mul]
      exact Rat.add_comm _ _

private theorem chernChar_append (n : Nat) (E₁ E₂ : VirtualBundle) :
    chernChar n (E₁ ++ E₂) = tpolyAdd (chernChar n E₁) (chernChar n E₂) := by
  induction E₁ with
  | nil => exact (tpolyZero_add _).symm
  | cons p rest ih =>
    rcases p with ⟨a, m⟩
    simp only [List.cons_append, chernChar, ih, tpolyAdd_assoc]

private theorem chernChar_map_range (n : Nat) (f : Nat → ℚ × Int) (M : Nat) :
    chernChar n ((List.range M).map f) =
      fun k => qSum M (fun j => (f j).1 * tpolyExp n ((f j).2 : ℚ) k) := by
  induction M with
  | zero =>
    funext k
    simp [chernChar, tpolyZero, qSum]
  | succ M ih =>
    rw [List.range_succ, List.map_append, chernChar_append, ih]
    funext k
    simp only [List.map_cons, List.map_nil, qSum, tpolyAdd]
    congr 1
    rcases f M with ⟨a, m⟩
    simp [chernChar, tpolyAdd_zero, tpolySmul]

private theorem chernChar_koszul (n : Nat) (m : Int) :
    chernChar n (koszulRelation n m) = tpolyZero n := by
  simp only [koszulRelation]
  rw [chernChar_map_range]
  have hfactor :
      (fun k : Fin (n + 1) =>
        qSum (n + 2) (fun j =>
          ((if j % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * ((natChoose (n + 1) j : Nat) : ℚ)) *
          tpolyExp n ((m - (j : Int) : Int) : ℚ) k)) =
      tpolyMul (tpolyExp n (m : ℚ))
        (tpolyPow (tpolyAdd (tpolyOne n) (tpolySmul (-1) (tpolyExp n (-1)))) (n + 1)) := by
    rw [tpolyPow_binom]
    funext k
    have hpow_neg : ∀ j : Nat,
        tpolyPow (tpolySmul (-1) (tpolyExp n (-1))) j =
        tpolySmul (qPow (-1) j) (tpolyExp n (-(j : ℚ))) := by
      intro j
      induction j with
      | zero =>
        simp only [tpolyPow, qPow, natCast_zero_q]
        rw [show (-(0 : ℚ)) = 0 from rfl, tpolyExp_zero]
        funext r; simp [tpolySmul]
      | succ j ihj =>
        rw [tpolyPow, ihj, tpolySmul_mul_left, tpolySmul_mul_right, tpolySmul_smul,
            tpolyExp_add, qPow]
        congr 1
        congr 1
        rw [Rat.natCast_add, natCast_one_q, Rat.neg_add]
    have hsum_eq :
        (fun r : Fin (n + 1) =>
          qSum (n + 2) (fun j =>
            ((natChoose (n + 1) j : Nat) : ℚ) *
            tpolyMul (tpolyPow (tpolyOne n) (n + 1 - j))
                     (tpolyPow (tpolySmul (-1) (tpolyExp n (-1))) j) r)) =
        fun r : Fin (n + 1) =>
          qSum (n + 2) (fun j =>
            ((if j % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * ((natChoose (n + 1) j : Nat) : ℚ)) *
            tpolyExp n (-(j : ℚ)) r) := by
      funext r
      apply qSum_congr
      intro j _
      rw [tpolyPow_one, tpolyOne_mul, hpow_neg, q_sign_eq]
      simp only [tpolySmul]
      rw [← Rat.mul_assoc, Rat.mul_comm ((natChoose (n + 1) j : Nat) : ℚ)]
    rw [hsum_eq]
    simp only [tpolyMul]
    have hswap :
        qSum (k.val + 1) (fun i =>
          if hi : i ≤ k.val then
            tpolyExp n (m : ℚ) ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ *
            qSum (n + 2) (fun j =>
              ((if j % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * ((natChoose (n + 1) j : Nat) : ℚ)) *
              tpolyExp n (-(j : ℚ)) ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
          else 0) =
        qSum (k.val + 1) (fun i =>
          qSum (n + 2) (fun j =>
            if hi : i ≤ k.val then
              ((if j % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * ((natChoose (n + 1) j : Nat) : ℚ)) *
              (tpolyExp n (m : ℚ) ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ *
               tpolyExp n (-(j : ℚ)) ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
            else 0)) := by
      apply qSum_congr
      intro i hi
      have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
      simp only [hle, dite_true, ← qSum_mul_left]
      apply qSum_congr
      intro j _
      rw [← Rat.mul_assoc, Rat.mul_comm (tpolyExp n (m : ℚ) _), Rat.mul_assoc]
    rw [hswap, qSum_swap]
    apply qSum_congr
    intro j _
    have hmul_out :
        qSum (k.val + 1) (fun i =>
          if hi : i ≤ k.val then
            ((if j % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * ((natChoose (n + 1) j : Nat) : ℚ)) *
            (tpolyExp n (m : ℚ) ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ *
             tpolyExp n (-(j : ℚ)) ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
          else 0) =
        ((if j % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * ((natChoose (n + 1) j : Nat) : ℚ)) *
        tpolyMul (tpolyExp n (m : ℚ)) (tpolyExp n (-(j : ℚ))) k := by
      simp only [tpolyMul, ← qSum_mul_left]
      apply qSum_congr
      intro i hi
      have hle : i ≤ k.val := Nat.lt_succ_iff.mp hi
      simp [hle]
    rw [hmul_out]
    congr 1
    have hmul_exp := congrFun (tpolyExp_add n (m : ℚ) (-(j : ℚ))) k
    rw [← Rat.sub_eq_add_neg, ← Rat.intCast_natCast j, ← Rat.intCast_sub] at hmul_exp
    exact hmul_exp.symm
  rw [hfactor]
  have hconst0 : tpolyAdd (tpolyOne n) (tpolySmul (-1) (tpolyExp n (-1))) ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
    simp [tpolyAdd, tpolyOne, tpolySmul, tpolyExp, qPow, natFact, Rat.div_def, q_inv_one]
  have hpow0 : tpolyPow (tpolyAdd (tpolyOne n) (tpolySmul (-1) (tpolyExp n (-1)))) (n + 1) = tpolyZero n := by
    funext k
    exact tpolyPow_zero_const _ hconst0 (n + 1) k k.isLt
  rw [hpow0, tpolyMul_zero]

private theorem part2_koszul (n : Nat) (m : Int) (t : ℚ) :
    hilbertPoly n (koszulRelation n m) t = 0 ∧
    chernChar n (koszulRelation n m) = tpolyZero n := by
  have hch := chernChar_koszul n m
  refine ⟨?_, hch⟩
  rw [part1_hrr, hch, tpolyZero_mul, tpolyZero_mul]
  rfl

private theorem chernChar_vbTensor (n : Nat) (E₁ E₂ : VirtualBundle) :
    chernChar n (vbTensor E₁ E₂) = tpolyMul (chernChar n E₁) (chernChar n E₂) := by
  induction E₁ with
  | nil =>
    simp [vbTensor, chernChar, tpolyZero_mul]
  | cons p rest ih =>
    rcases p with ⟨a, m⟩
    change chernChar n ((E₂.map (fun q => (a * q.1, m + q.2))) ++ vbTensor rest E₂) =
      tpolyMul (tpolyAdd (tpolySmul a (tpolyExp n (m : ℚ))) (chernChar n rest)) (chernChar n E₂)
    rw [chernChar_append, tpolyAdd_mul, ih]
    congr 1
    clear ih rest
    induction E₂ with
    | nil =>
      simp [chernChar, tpolyMul_zero]
    | cons q rest2 ih2 =>
      rcases q with ⟨b, l⟩
      simp only [List.map_cons, chernChar, tpolyMul_add, ih2]
      congr 1
      rw [tpolySmul_mul_left, tpolySmul_mul_right, tpolySmul_smul, tpolyExp_add, Rat.intCast_add]

private theorem totalChern_append (n : Nat) (r₁ r₂ : List ℚ) :
    totalChern n (r₁ ++ r₂) = tpolyMul (totalChern n r₁) (totalChern n r₂) := by
  induction r₁ with
  | nil => exact (tpolyOne_mul _).symm
  | cons α rest ih =>
    simp only [List.cons_append, totalChern, ih, tpolyMul_assoc]

private theorem chernCharOfRoots_append (n : Nat) (r₁ r₂ : List ℚ) :
    chernCharOfRoots n (r₁ ++ r₂) =
      tpolyAdd (chernCharOfRoots n r₁) (chernCharOfRoots n r₂) := by
  induction r₁ with
  | nil => exact (tpolyZero_add _).symm
  | cons α rest ih =>
    simp only [List.cons_append, chernCharOfRoots, ih, tpolyAdd_assoc]

/-! ## Section 7: Newton's identity and Chern class <-> Chern character (Part 3) -/

private theorem newtonLogDeriv_zero (n : Nat) :
    newtonLogDeriv (tpolyZero (n + 1)) = tpolyZero n := by
  funext k
  simp [newtonLogDeriv, tpolyZero]

private theorem newtonLogDeriv_add {n : Nat} (f g : TPoly (n + 1)) :
    newtonLogDeriv (tpolyAdd f g) = tpolyAdd (newtonLogDeriv f) (newtonLogDeriv g) := by
  funext k
  simp only [newtonLogDeriv, tpolyAdd]
  exact Rat.mul_add _ _ _

private theorem newton_single (n : Nat) (α : ℚ) :
    tpolyDeriv (tpolyLinear (n + 1) α) =
      tpolyMul (tpolyLinear n α) (newtonLogDeriv (tpolyExp (n + 1) α)) := by
  have hlog : ∀ k : Fin (n + 1),
      newtonLogDeriv (tpolyExp (n + 1) α) k = qPow (-1) k.val * qPow α (k.val + 1) := by
    intro k
    simp only [newtonLogDeriv, tpolyExp]
    rw [q_sign_eq, Rat.mul_assoc, Rat.mul_comm ((natFact (k.val + 1) : Nat) : ℚ),
        q_div_mul_cancel _ (natFact_ne_zero (k.val + 1))]
  funext ⟨kv, hk⟩
  simp only [tpolyDeriv, tpolyLinear, tpolyMul]
  cases kv with
  | zero =>
    simp only [qSum, Nat.zero_le, dite_true, Nat.sub_self, Rat.zero_add,
      ite_true, Rat.one_mul, hlog]
    simp [qPow]
  | succ j =>
    have hne1 : j + 1 + 1 ≠ 1 := by omega
    have hne0' : j + 1 + 1 ≠ 0 := by omega
    simp only [hne0', hne1, ite_false, Rat.mul_zero]
    rw [qSum_succ_shift (j + 1), qSum_succ_shift j]
    simp only [Nat.zero_le, Nat.succ_le_succ_iff, dite_true, ite_true, Nat.sub_zero,
      Nat.succ_ne_zero, ite_false, Rat.one_mul]
    have hrest :
        qSum j (fun i =>
          if hi : i + 1 ≤ j then
            (if i + 1 + 1 = 1 then α else 0) *
            newtonLogDeriv (tpolyExp (n + 1) α)
              ⟨j + 1 - (i + 1 + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩
          else 0) = 0 := by
      calc qSum j _ = qSum j (fun _ => 0) := by
            apply qSum_congr
            intro i hi
            have hle : i + 1 ≤ j := by omega
            simp [hle]
        _ = 0 := qSum_zero j
    rw [hrest, Rat.add_zero, hlog, hlog]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    change (0 : ℚ) = (qPow (-1) j * (-1)) * (qPow α (j + 1) * α) + α * (qPow (-1) j * qPow α (j + 1))
    symm
    rw [Rat.mul_neg, Rat.mul_one, Rat.neg_mul,
        Rat.mul_comm (qPow α (j + 1)) α, ← Rat.mul_assoc,
        Rat.mul_comm (qPow (-1) j) α, Rat.mul_assoc, Rat.neg_add_cancel]

private theorem part3_newton (n : Nat) (roots : List ℚ) :
    tpolyDeriv (totalChern (n + 1) roots) =
      tpolyMul (tpolyTrunc (totalChern (n + 1) roots))
        (newtonLogDeriv (chernCharOfRoots (n + 1) roots)) := by
  induction roots with
  | nil =>
    simp [totalChern, chernCharOfRoots, tpolyDeriv_one, newtonLogDeriv_zero, tpolyMul_zero]
  | cons α rest ih =>
    simp only [totalChern, chernCharOfRoots]
    rw [tpolyDeriv_mul, ih, newton_single, newtonLogDeriv_add, tpolyTrunc_mul,
        tpolyTrunc_tpolyLinear, tpolyMul_add]
    congr 1
    · rw [tpolyMul_assoc, tpolyMul_comm (newtonLogDeriv (tpolyExp (n + 1) α)),
          ← tpolyMul_assoc]
    · rw [← tpolyMul_assoc]

private theorem totalChern_const_one (n : Nat) (roots : List ℚ) :
    totalChern n roots ⟨0, Nat.zero_lt_succ n⟩ = 1 := by
  induction roots with
  | nil => rfl
  | cons α rest ih =>
    simp only [totalChern, tpolyMul, qSum, Nat.le_refl, dite_true, Nat.sub_self,
      Rat.zero_add, tpolyLinear, ite_true, Rat.one_mul, ih]

private theorem chernCharOfRoots_const_len (n : Nat) (roots : List ℚ) :
    chernCharOfRoots n roots ⟨0, Nat.zero_lt_succ n⟩ = (roots.length : ℚ) := by
  induction roots with
  | nil => rfl
  | cons α rest ih =>
    simp only [chernCharOfRoots, tpolyAdd, tpolyExp, qPow, natFact, natCast_one_q,
      Rat.div_def, q_inv_one, Rat.mul_one, ih, List.length_cons, Rat.natCast_add, Rat.add_comm]

private theorem part3_unique (n : Nat) (r₁ r₂ : List ℚ) :
    (chernCharOfRoots n r₁ = chernCharOfRoots n r₂ →
      totalChern n r₁ = totalChern n r₂) ∧
    (r₁.length = r₂.length →
      totalChern n r₁ = totalChern n r₂ →
      chernCharOfRoots n r₁ = chernCharOfRoots n r₂) := by
  cases n with
  | zero =>
    constructor
    · intro _
      funext ⟨kv, hk⟩
      have hkv : kv = 0 := by omega
      subst hkv
      rw [totalChern_const_one, totalChern_const_one]
    · intro hlen _
      funext ⟨kv, hk⟩
      have hkv : kv = 0 := by omega
      subst hkv
      rw [chernCharOfRoots_const_len, chernCharOfRoots_const_len, hlen]
  | succ m =>
    constructor
    · intro hch
      have hstep : ∀ bound, ∀ k (hk : k < m + 2), k ≤ bound →
          totalChern (m + 1) r₁ ⟨k, hk⟩ = totalChern (m + 1) r₂ ⟨k, hk⟩ := by
        intro bound
        induction bound with
        | zero =>
          intro k hk hle
          have hk0 : k = 0 := by omega
          subst hk0
          rw [totalChern_const_one, totalChern_const_one]
        | succ b ih =>
          intro k hk hle
          cases k with
          | zero => rw [totalChern_const_one, totalChern_const_one]
          | succ k =>
            have hlt : k < m + 1 := Nat.lt_of_succ_lt_succ hk
            have hkb : k ≤ b := Nat.le_of_succ_le_succ hle
            have h1 := congrFun (part3_newton m r₁) ⟨k, hlt⟩
            have h2 := congrFun (part3_newton m r₂) ⟨k, hlt⟩
            simp only [tpolyDeriv, tpolyMul, tpolyTrunc] at h1 h2
            rw [hch] at h1
            have hsum :
                qSum (k + 1) (fun i =>
                  if hi : i ≤ k then
                    totalChern (m + 1) r₁ ⟨i, Nat.lt_trans (Nat.lt_of_le_of_lt hi hlt) (Nat.lt_succ_self (m + 1))⟩ *
                    newtonLogDeriv (chernCharOfRoots (m + 1) r₂) ⟨k - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩
                  else 0) =
                qSum (k + 1) (fun i =>
                  if hi : i ≤ k then
                    totalChern (m + 1) r₂ ⟨i, Nat.lt_trans (Nat.lt_of_le_of_lt hi hlt) (Nat.lt_succ_self (m + 1))⟩ *
                    newtonLogDeriv (chernCharOfRoots (m + 1) r₂) ⟨k - i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩
                  else 0) := by
              apply qSum_congr
              intro i hi
              have hil : i ≤ k := Nat.lt_succ_iff.mp hi
              simp only [hil, dite_true]
              rw [ih i (Nat.lt_trans (Nat.lt_of_le_of_lt hil hlt) (Nat.lt_succ_self (m + 1))) (Nat.le_trans hil hkb)]
            exact q_mul_left_cancel (natCast_ne_zero (Nat.succ_ne_zero k)) (h1.trans (hsum.trans h2.symm))
      funext k
      exact hstep (m + 1) k.val k.isLt (Nat.lt_succ_iff.mp k.isLt)
    · intro hlen hc
      let f : Nat → ℚ := fun i =>
        if hi : i < m + 2 then totalChern (m + 1) r₁ ⟨i, hi⟩ else 0
      have hf0 : f 0 = 1 := by
        change (if hi : 0 < m + 2 then totalChern (m + 1) r₁ ⟨0, hi⟩ else 0) = 1
        simp only [Nat.zero_lt_succ, dite_true]
        exact totalChern_const_one (m + 1) r₁
      let cInv : TPoly m := fun k => seriesInvCoeff f k.val
      have hcInv : tpolyMul cInv (tpolyTrunc (totalChern (m + 1) r₁)) = tpolyOne m := by
        have h := seriesInv_mul_eq_one f hf0 m
        have hfeq : (fun k : Fin (m + 1) => f k.val) = tpolyTrunc (totalChern (m + 1) r₁) := by
          funext k
          have hk : k.val < m + 2 := Nat.lt_trans k.isLt (Nat.lt_succ_self (m + 1))
          simp [f, hk, tpolyTrunc]
        rw [hfeq] at h
        exact h
      have hL :
          newtonLogDeriv (chernCharOfRoots (m + 1) r₁) =
          newtonLogDeriv (chernCharOfRoots (m + 1) r₂) := by
        have h1 := congrArg (tpolyMul cInv) (part3_newton m r₁)
        have h2 := congrArg (tpolyMul cInv) (part3_newton m r₂)
        rw [← tpolyMul_assoc, hcInv, tpolyOne_mul] at h1
        rw [← hc, ← tpolyMul_assoc, hcInv, tpolyOne_mul] at h2
        rw [← h1, h2]
      funext ⟨kv, hk⟩
      cases kv with
      | zero =>
        rw [chernCharOfRoots_const_len, chernCharOfRoots_const_len, hlen]
      | succ j =>
        have hj : j < m + 1 := Nat.lt_of_succ_lt_succ hk
        have hLj := congrFun hL ⟨j, hj⟩
        simp only [newtonLogDeriv] at hLj
        have hsign_ne : (if j % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) ≠ 0 := by
          by_cases h : j % 2 = 0
          · simp [h]
          · simp only [h, ite_false]; decide
        have hcoeff_ne :
            (if j % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) * ((natFact (j + 1) : Nat) : ℚ) ≠ 0 := by
          intro hz
          exact natFact_ne_zero (j + 1) (q_eq_zero_of_mul_eq_zero_left hsign_ne hz)
        exact q_mul_left_cancel hcoeff_ne hLj

/-! ## Section 8: Hilbert polynomial <-> Chern character equivalence (Part 4) -/

private theorem part4_equiv (n : Nat) (E₁ E₂ : VirtualBundle) :
    (∀ t : ℚ, hilbertPoly n E₁ t = hilbertPoly n E₂ t) ↔
      chernChar n E₁ = chernChar n E₂ := by
  constructor
  · intro h
    have hQ : tpolyMul (chernChar n E₁) (toddProj n) = tpolyMul (chernChar n E₂) (toddProj n) := by
      have hp : hrrPoly n (tpolyMul (chernChar n E₁) (toddProj n)) =
                hrrPoly n (tpolyMul (chernChar n E₂) (toddProj n)) := by
        apply tpolyEval_injective
        intro t
        rw [← tpolyMul_exp_top_eq_eval, ← tpolyMul_exp_top_eq_eval]
        have h1 := part1_hrr n E₁ t
        have h2 := part1_hrr n E₂ t
        rw [tpolyMul_comm (chernChar n E₁) (tpolyExp n t), tpolyMul_assoc] at h1
        rw [tpolyMul_comm (chernChar n E₂) (tpolyExp n t), tpolyMul_assoc] at h2
        rw [← h1, ← h2, h t]
      funext k
      have hk' := congrFun hp ⟨n - k.val, Nat.lt_succ_of_le (Nat.sub_le n k.val)⟩
      simp only [hrrPoly] at hk'
      have hsub : n - (n - k.val) = k.val := Nat.sub_sub_self (Nat.lt_succ_iff.mp k.isLt)
      have hfin : (⟨n - (n - k.val), Nat.lt_succ_of_le (Nat.sub_le n (n - k.val))⟩ : Fin (n + 1)) = k :=
        Fin.ext hsub
      rw [hfin] at hk'
      have hmul := congrArg (fun z => z * ((natFact (n - k.val) : Nat) : ℚ)) hk'
      rw [q_div_mul_cancel _ (natFact_ne_zero _), q_div_mul_cancel _ (natFact_ne_zero _)] at hmul
      exact hmul
    have hinv := congrArg (fun z => tpolyMul z (toddProjInv n)) hQ
    rw [tpolyMul_assoc, tpolyMul_assoc, toddProj_mul_toddProjInv,
        tpolyMul_one, tpolyMul_one] at hinv
    exact hinv
  · intro hch t
    rw [part1_hrr, part1_hrr, hch]

private theorem part4_inversion (n : Nat) (E : VirtualBundle) (p : TPoly n)
    (hp : ∀ t : ℚ, hilbertPoly n E t = tpolyEval p t) :
    chernChar n E = chernCharFromHilbert p := by
  have hpeq : hrrPoly n (tpolyMul (chernChar n E) (toddProj n)) = p := by
    apply tpolyEval_injective
    intro t
    rw [← tpolyMul_exp_top_eq_eval]
    have h1 := part1_hrr n E t
    rw [tpolyMul_comm (chernChar n E) (tpolyExp n t), tpolyMul_assoc] at h1
    rw [← h1, hp t]
  have hQ : tpolyMul (chernChar n E) (toddProj n) =
      fun k => ((natFact (n - k.val) : Nat) : ℚ) *
               p ⟨n - k.val, Nat.lt_succ_of_le (Nat.sub_le n k.val)⟩ := by
    funext k
    have hk' := congrFun hpeq ⟨n - k.val, Nat.lt_succ_of_le (Nat.sub_le n k.val)⟩
    simp only [hrrPoly] at hk'
    have hsub : n - (n - k.val) = k.val := Nat.sub_sub_self (Nat.lt_succ_iff.mp k.isLt)
    have hfin : (⟨n - (n - k.val), Nat.lt_succ_of_le (Nat.sub_le n (n - k.val))⟩ : Fin (n + 1)) = k :=
      Fin.ext hsub
    rw [hfin] at hk'
    have hmul := congrArg (fun z => ((natFact (n - k.val) : Nat) : ℚ) * z) hk'
    rw [Rat.mul_comm ((natFact (n - k.val) : Nat) : ℚ),
        q_div_mul_cancel _ (natFact_ne_zero _)] at hmul
    exact hmul
  have hinv := congrArg (fun z => tpolyMul z (toddProjInv n)) hQ
  rw [tpolyMul_assoc, toddProj_mul_toddProjInv, tpolyMul_one] at hinv
  exact hinv

/-! ## Section 9: Hilbert-Poincare rational function identity (Part 5) -/

private theorem hilbertSeries_eq (n D : Nat) (d : Fin (D + 1)) :
    hilbertSeries n D d = qBinomShift (d.val : ℚ) n := by
  simp [hilbertSeries, hilbertPoly]

private theorem mul_one_sub_z {D : Nat} (f : TPoly D) (d : Fin (D + 1)) :
    tpolyMul (tpolyLinear D (-1)) f d =
      match hd : d.val with
      | 0 => f ⟨0, Nat.zero_lt_succ D⟩
      | j + 1 => f d - f ⟨j, Nat.lt_of_succ_lt (hd ▸ d.isLt)⟩ := by
  rcases d with ⟨dv, hdlt⟩
  simp only [tpolyMul, tpolyLinear]
  cases dv with
  | zero =>
    simp [qSum]
  | succ j =>
    rw [qSum_succ_shift (j + 1), qSum_succ_shift j]
    simp only [Nat.zero_le, Nat.succ_le_succ_iff, dite_true, ite_true, Nat.sub_zero,
      Nat.succ_ne_zero, ite_false, Rat.one_mul, Rat.neg_mul]
    have hrest :
        qSum j (fun i =>
          if hi : i + 1 ≤ j then
            (if i + 1 + 1 = 1 then (-1 : ℚ) else 0) *
            f ⟨j + 1 - (i + 1 + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) hdlt⟩
          else 0) = 0 := by
      calc qSum j _ = qSum j (fun _ => 0) := by
            apply qSum_congr
            intro i hi
            have hle : i + 1 ≤ j := by omega
            simp [hle]
        _ = 0 := qSum_zero j
    rw [hrest, Rat.add_zero, ← Rat.sub_eq_add_neg]
    rfl

private theorem qBinomShift_at_zero (n : Nat) : qBinomShift 0 n = 1 := by
  simp only [qBinomShift]
  have hp : qProd n (fun j => (0 : ℚ) + ((j + 1 : Nat) : ℚ)) = ((natFact n : Nat) : ℚ) := by
    induction n with
    | zero => simp [qProd, natFact]
    | succ k ihk =>
      rw [qProd, ihk, Rat.zero_add, natFact, Rat.natCast_mul, Rat.mul_comm]
  rw [hp, Rat.div_def, Rat.mul_inv_cancel _ (natFact_ne_zero n)]

private theorem part5_hilbert_series (n D : Nat) :
    tpolyMul (tpolyPow (tpolyLinear D (-1)) (n + 1)) (hilbertSeries n D) = tpolyOne D := by
  induction n with
  | zero =>
    rw [tpolyPow, tpolyPow, tpolyOne_mul]
    funext ⟨dv, hdlt⟩
    rw [mul_one_sub_z]
    cases dv with
    | zero =>
      simp [tpolyOne, hilbertSeries_eq, qBinomShift_zero]
    | succ j =>
      simp [tpolyOne, hilbertSeries_eq, qBinomShift_zero]
  | succ n ih =>
    rw [tpolyPow, tpolyMul_assoc]
    have hstep : tpolyMul (tpolyLinear D (-1)) (hilbertSeries (n + 1) D) = hilbertSeries n D := by
      funext ⟨dv, hdlt⟩
      rw [mul_one_sub_z]
      cases dv with
      | zero =>
        simp only [hilbertSeries_eq, natCast_zero_q, qBinomShift_at_zero]
      | succ j =>
        dsimp only
        rw [hilbertSeries_eq, hilbertSeries_eq, hilbertSeries_eq]
        have hj : ((j : Nat) : ℚ) = ((j + 1 : Nat) : ℚ) - 1 := by
          rw [Rat.natCast_add, natCast_one_q, q_add_sub_cancel]
        rw [hj, qBinomShift_diff]
    rw [hstep]
    exact ih

end OMA.P_mo_65742

theorem OMA.solution : type_of% @OMA.S_mo_65742.main :=
  ⟨OMA.P_mo_65742.part1_hrr,
   OMA.P_mo_65742.part2_koszul,
   fun n E₁ E₂ => ⟨OMA.P_mo_65742.chernChar_append n E₁ E₂,
                   OMA.P_mo_65742.chernChar_vbTensor n E₁ E₂⟩,
   fun n r₁ r₂ => ⟨OMA.P_mo_65742.totalChern_append n r₁ r₂,
                   OMA.P_mo_65742.chernCharOfRoots_append n r₁ r₂⟩,
   OMA.P_mo_65742.part3_newton,
   OMA.P_mo_65742.part3_unique,
   OMA.P_mo_65742.part4_equiv,
   OMA.P_mo_65742.part4_inversion,
   OMA.P_mo_65742.part5_hilbert_series⟩
