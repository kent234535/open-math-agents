import OMAStatements.S_mo_49051

/-!
# Proof of Quantum Dimensions via the Quantum Weyl Dimension Formula (mo-49051)

Single-import, zero-warning proof of all four parts of `OMA.S_mo_49051.main`:
1. Universal quantum integer identities (telescoping, classical limit, bar symmetry,
   and the `sl_2` quantum Clebsch-Gordan dimension formula for all `n <= m`).
2. General Type `A_2` (`sl_3`) quantum Weyl dimension formula for all `(a, b) : Nat x Nat`.
3. Type `B_2` (Kuperberg's `B_2` spider) spinor, vector, and adjoint quantum dimensions.
4. Type `G_2` (Kuperberg's `G_2` spider & mo-49051) fundamental and adjoint quantum dimensions.
-/

namespace OMA.S_mo_49051

/-! ## Section 1: Finite Sums and Integer Powers of a Unit -/

private lemma finSum_congr {R : Type} [CommRing R] {n : Nat} {f g : Nat → R}
    (h : ∀ j, j < n → f j = g j) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

private lemma finSum_add {R : Type} [CommRing R] (a b : Nat) (f : Nat → R) :
    finSum (a + b) f = finSum a f + finSum b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [finSum]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h]
    simp only [finSum, ih]
    ring

private lemma finSum_mul_left {R : Type} [CommRing R] (c : R) (n : Nat) (f : Nat → R) :
    c * finSum n f = finSum n (fun j => c * f j) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, mul_add, ih]

private lemma finSum_const {R : Type} [CommRing R] (n : Nat) (c : R) :
    finSum n (fun _ => c) = (n : R) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.cast_succ]
    ring

private lemma finSum_telescope {R : Type} [CommRing R] (n : Nat) (F : Nat → R) :
    finSum n (fun j => F j - F (j + 1)) = F 0 - F n := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    ring

private lemma finSum_rev {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    finSum n (fun j => f (n - 1 - j)) = finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsplit : finSum (n + 1) (fun j => f (n - j)) =
        f n + finSum n (fun j => f (n - 1 - j)) := by
      have hr : finSum (n + 1) (fun j => f (n - j)) =
          finSum (1 + n) (fun j => f (n - j)) := by
        congr 1; omega
      rw [hr, finSum_add 1 n]
      simp only [finSum, zero_add, Nat.sub_zero]
      congr 1
      apply finSum_congr
      intro j _
      congr 1
      omega
    have hL : finSum (n + 1) (fun j => f (n + 1 - 1 - j)) =
        finSum (n + 1) (fun j => f (n - j)) := rfl
    rw [hL, hsplit, ih]
    simp only [finSum]
    ring

private lemma finSum_two_mul {R : Type} [CommRing R] (m : Nat) (f : Nat → R) :
    finSum (2 * m) f = finSum m (fun j => f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h]
    simp only [finSum, ih]
    ring

private lemma zpow_ofNat {R : Type} [CommRing R] (v v_inv : R) (n : Nat) :
    zpow v v_inv (n : Int) = v ^ n := rfl

private lemma zpow_one_one {R : Type} [CommRing R] (k : Int) :
    zpow (1 : R) 1 k = 1 := by
  cases k with
  | ofNat n => simp [zpow]
  | negSucc n => simp [zpow]

private lemma zpow_swap {R : Type} [CommRing R] (v v_inv : R) (k : Int) :
    zpow v_inv v k = zpow v v_inv (-k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp [zpow]
    | succ n => rfl
  | negSucc n => rfl

private lemma zpow_succ {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1) (k : Int) :
    zpow v v_inv (k + 1) = zpow v v_inv k * v := by
  cases k with
  | ofNat n =>
    have h : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
    rw [h]
    simp only [zpow, pow_succ]
  | negSucc n =>
    cases n with
    | zero =>
      have h : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
      rw [h]
      simp only [zpow, pow_zero, Nat.zero_add, pow_one]
      rw [mul_comm, hv]
    | succ n =>
      have h : Int.negSucc (n + 1) + 1 = Int.negSucc n := rfl
      rw [h]
      simp only [zpow]
      rw [pow_succ v_inv (n + 1), mul_assoc, mul_comm v_inv v, hv, mul_one]

private lemma zpow_pred {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1) (k : Int) :
    zpow v v_inv (k - 1) = zpow v v_inv k * v_inv := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      have h : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
      rw [h]
      simp [zpow]
    | succ n =>
      have h : Int.ofNat (n + 1) - 1 = Int.ofNat n := by change ((n + 1 : Nat) : Int) - 1 = (n : Int); omega
      rw [h]
      simp only [zpow]
      rw [pow_succ, mul_assoc, hv, mul_one]
  | negSucc n =>
    have h : Int.negSucc n - 1 = Int.negSucc (n + 1) := rfl
    rw [h]
    simp only [zpow, pow_succ]

private lemma zpow_add {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1) (a b : Int) :
    zpow v v_inv (a + b) = zpow v v_inv a * zpow v v_inv b := by
  induction b using Int.induction_on with
  | zero =>
    simp [zpow]
  | succ b ih =>
    have h1 : a + (↑b + 1) = (a + ↑b) + 1 := by omega
    rw [h1, zpow_succ hv, ih, zpow_succ hv, mul_assoc]
  | pred b ih =>
    have h1 : a + (-↑b - 1) = (a + -↑b) - 1 := by omega
    rw [h1, zpow_pred hv, ih, zpow_pred hv, mul_assoc]

private lemma mul_pow_cancel {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1)
    (k : Nat) {x y : R} (h : v ^ k * x = v ^ k * y) : x = y := by
  have hinv : v_inv ^ k * v ^ k = 1 := by
    rw [← mul_pow, mul_comm, hv, one_pow]
  calc
    x = 1 * x := (one_mul x).symm
    _ = (v_inv ^ k * v ^ k) * x := by rw [hinv]
    _ = v_inv ^ k * (v ^ k * x) := mul_assoc _ _ _
    _ = v_inv ^ k * (v ^ k * y) := by rw [h]
    _ = (v_inv ^ k * v ^ k) * y := (mul_assoc _ _ _).symm
    _ = 1 * y := by rw [hinv]
    _ = y := one_mul y

private lemma pow_mul_zpow_eq {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1)
    (N m : Nat) (k : Int) (h : (N : Int) + k = (m : Int)) :
    v ^ N * zpow v v_inv k = v ^ m := by
  rw [← zpow_ofNat v v_inv N, ← zpow_add hv, h, zpow_ofNat]

private lemma pow_mul_zpow {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1)
    (N : Nat) (k : Int) (h : 0 ≤ (N : Int) + k) :
    v ^ N * zpow v v_inv k = v ^ ((N : Int) + k).toNat :=
  pow_mul_zpow_eq hv N ((N : Int) + k).toNat k (by omega)

private lemma pow_mul_qInt {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1)
    (n : Nat) (hn : 1 ≤ n) :
    v ^ (n - 1) * qInt v v_inv n = finSum n (fun j => v ^ (2 * (n - 1 - j))) := by
  unfold qInt
  rw [finSum_mul_left]
  apply finSum_congr
  intro j hj
  have hnn : 0 ≤ ((n - 1 : Nat) : Int) + ((n : Int) - 1 - 2 * (j : Int)) := by omega
  rw [pow_mul_zpow hv (n - 1) _ hnn]
  congr 1
  omega

/-! ## Section 2: Part 1 — Quantum Integer Identities & `sl_2` Clebsch-Gordan -/

private lemma qInt_telescope {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1) (n : Nat) :
    (v - v_inv) * qInt v v_inv n = zpow v v_inv (n : Int) - zpow v v_inv (-(n : Int)) := by
  unfold qInt
  rw [finSum_mul_left]
  have hterm : finSum n (fun j => (v - v_inv) * zpow v v_inv ((n : Int) - 1 - 2 * (j : Int))) =
      finSum n (fun j => zpow v v_inv ((n : Int) - 2 * (j : Int)) -
        zpow v v_inv ((n : Int) - 2 * ((j + 1 : Nat) : Int))) := by
    apply finSum_congr
    intro j _
    rw [sub_mul, mul_comm v, mul_comm v_inv, ← zpow_succ hv, ← zpow_pred hv]
    have h1 : (n : Int) - 1 - 2 * (j : Int) + 1 = (n : Int) - 2 * (j : Int) := by omega
    have h2 : (n : Int) - 1 - 2 * (j : Int) - 1 = (n : Int) - 2 * ((j + 1 : Nat) : Int) := by omega
    rw [h1, h2]
  rw [hterm, finSum_telescope n (fun j => zpow v v_inv ((n : Int) - 2 * (j : Int)))]
  have h0 : (n : Int) - 2 * ((0 : Nat) : Int) = (n : Int) := by omega
  have hn : (n : Int) - 2 * (n : Int) = -(n : Int) := by omega
  rw [h0, hn]

private lemma qInt_one_one {R : Type} [CommRing R] (n : Nat) :
    qInt (1 : R) 1 n = (n : R) := by
  unfold qInt
  have h : finSum n (fun j => zpow (1 : R) 1 ((n : Int) - 1 - 2 * (j : Int))) =
      finSum n (fun _ => (1 : R)) := by
    apply finSum_congr
    intro j _
    exact zpow_one_one _
  rw [h, finSum_const, mul_one]

private lemma qInt_swap {R : Type} [CommRing R] (v v_inv : R) (n : Nat) :
    qInt v_inv v n = qInt v v_inv n := by
  unfold qInt
  have h : finSum n (fun j => zpow v_inv v ((n : Int) - 1 - 2 * (j : Int))) =
      finSum n (fun j => zpow v v_inv ((n : Int) - 1 - 2 * ((n - 1 - j : Nat) : Int))) := by
    apply finSum_congr
    intro j hj
    rw [zpow_swap]
    congr 1
    omega
  rw [h]
  exact finSum_rev n (fun j => zpow v v_inv ((n : Int) - 1 - 2 * (j : Int)))

private lemma qInt_add_two {R : Type} [CommRing R] (v v_inv : R) (n : Nat) :
    qInt v v_inv (n + 2) =
      qInt v v_inv n + zpow v v_inv ((n + 1 : Nat) : Int) + zpow v v_inv (-((n + 1 : Nat) : Int)) := by
  unfold qInt
  have hsplit : finSum (n + 2) (fun j => zpow v v_inv (((n + 2 : Nat) : Int) - 1 - 2 * (j : Int))) =
      finSum (1 + (n + 1)) (fun j => zpow v v_inv (((n + 2 : Nat) : Int) - 1 - 2 * (j : Int))) := by
    congr 1; omega
  rw [hsplit, finSum_add 1 (n + 1)]
  simp only [finSum, zero_add]
  have h0 : ((n + 2 : Nat) : Int) - 1 - 2 * ((0 : Nat) : Int) = ((n + 1 : Nat) : Int) := by omega
  have hlast : ((n + 2 : Nat) : Int) - 1 - 2 * ((1 + n : Nat) : Int) = -((n + 1 : Nat) : Int) := by omega
  have hmid : finSum n (fun j => zpow v v_inv (((n + 2 : Nat) : Int) - 1 - 2 * ((1 + j : Nat) : Int))) =
      finSum n (fun j => zpow v v_inv ((n : Int) - 1 - 2 * (j : Int))) := by
    apply finSum_congr
    intro j _
    congr 1
    omega
  rw [h0, hlast, hmid]
  ring

private lemma qInt_shift_add {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1)
    (m k : Nat) (hk : k ≤ m) :
    (zpow v v_inv (k : Int) + zpow v v_inv (-(k : Int))) * qInt v v_inv m =
      qInt v v_inv (m + k) + qInt v v_inv (m - k) := by
  rw [add_mul]
  unfold qInt
  rw [finSum_add m k, finSum_mul_left, finSum_mul_left]
  have hA : finSum m (fun j => zpow v v_inv (k : Int) * zpow v v_inv ((m : Int) - 1 - 2 * (j : Int))) =
      finSum m (fun j => zpow v v_inv (((m + k : Nat) : Int) - 1 - 2 * (j : Int))) := by
    apply finSum_congr
    intro j _
    rw [← zpow_add hv]
    congr 1
    omega
  have hB : finSum m (fun j => zpow v v_inv (-(k : Int)) * zpow v v_inv ((m : Int) - 1 - 2 * (j : Int))) =
      finSum (m - k) (fun j => zpow v v_inv (((m - k : Nat) : Int) - 1 - 2 * (j : Int))) +
      finSum k (fun j => zpow v v_inv (((m + k : Nat) : Int) - 1 - 2 * ((m + j : Nat) : Int))) := by
    have hm : m = (m - k) + k := by omega
    have hsplit : finSum m (fun j => zpow v v_inv (-(k : Int)) * zpow v v_inv ((m : Int) - 1 - 2 * (j : Int))) =
        finSum ((m - k) + k) (fun j => zpow v v_inv (-(k : Int)) * zpow v v_inv ((m : Int) - 1 - 2 * (j : Int))) := by
      congr 1
    rw [hsplit, finSum_add (m - k) k]
    congr 1
    · apply finSum_congr
      intro j _
      rw [← zpow_add hv]
      congr 1
      omega
    · apply finSum_congr
      intro j _
      rw [← zpow_add hv]
      congr 1
      omega
  rw [hA, hB]
  ring

private lemma qInt_clebsch_gordan {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1) :
    ∀ n m : Nat, n ≤ m →
      qInt v v_inv m * qInt v v_inv n =
        finSum n (fun j => qInt v v_inv (m + n - 1 - 2 * j)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hnm
    rcases n with _ | _ | n
    · simp [qInt, finSum]
    · simp [qInt, finSum, zpow]
    · rw [qInt_add_two]
      have h1 : qInt v v_inv m * (qInt v v_inv n + zpow v v_inv ((n + 1 : Nat) : Int) +
          zpow v v_inv (-((n + 1 : Nat) : Int))) =
          qInt v v_inv m * qInt v v_inv n +
          (zpow v v_inv ((n + 1 : Nat) : Int) + zpow v v_inv (-((n + 1 : Nat) : Int))) *
            qInt v v_inv m := by ring
      rw [h1, ih n (by omega) m (by omega), qInt_shift_add hv m (n + 1) (by omega)]
      have hsplit : finSum (n + 2) (fun j => qInt v v_inv (m + (n + 2) - 1 - 2 * j)) =
          finSum (1 + (n + 1)) (fun j => qInt v v_inv (m + (n + 2) - 1 - 2 * j)) := by
        congr 1; omega
      rw [hsplit, finSum_add 1 (n + 1)]
      simp only [finSum, zero_add]
      have hfirst : m + (n + 2) - 1 - 2 * 0 = m + (n + 1) := by omega
      have hlast : m + (n + 2) - 1 - 2 * (1 + n) = m - (n + 1) := by omega
      have hmid : finSum n (fun j => qInt v v_inv (m + (n + 2) - 1 - 2 * (1 + j))) =
          finSum n (fun j => qInt v v_inv (m + n - 1 - 2 * j)) := by
        apply finSum_congr
        intro j _
        congr 1
        omega
      rw [hfirst, hlast, hmid]
      ring

/-! ## Section 3: Part 2 — General Type `A_2` (`sl_3`) Quantum Weyl Dimension Formula -/

private lemma qInt_two_mul {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1) (m : Nat) :
    qInt v v_inv 2 * qHalf v v_inv m = qInt v v_inv (2 * m) := by
  have h2 : qInt v v_inv 2 = v + v_inv := by
    unfold qInt
    simp only [finSum, zero_add]
    change zpow v v_inv (Int.ofNat 1) + zpow v v_inv (Int.negSucc 0) = v + v_inv
    simp [zpow]
  rw [h2]
  unfold qHalf qInt
  rw [finSum_mul_left, finSum_two_mul]
  apply finSum_congr
  intro j _
  rw [add_mul, mul_comm v, mul_comm v_inv, ← zpow_succ hv, ← zpow_pred hv]
  have e1 : 2 * (m : Int) - 2 - 4 * (j : Int) + 1 = ((2 * m : Nat) : Int) - 1 - 2 * ((2 * j : Nat) : Int) := by
    omega
  have e2 : 2 * (m : Int) - 2 - 4 * (j : Int) - 1 = ((2 * m : Nat) : Int) - 1 - 2 * ((2 * j + 1 : Nat) : Int) := by
    omega
  rw [e1, e2]

private lemma qHalf_one_one {R : Type} [CommRing R] (m : Nat) :
    qHalf (1 : R) 1 m = (m : R) := by
  unfold qHalf
  have h : finSum m (fun j => zpow (1 : R) 1 (2 * (m : Int) - 2 - 4 * (j : Int))) =
      finSum m (fun _ => (1 : R)) := by
    apply finSum_congr
    intro j _
    exact zpow_one_one _
  rw [h, finSum_const, mul_one]

private lemma weylDen_A2 {R : Type} [CommRing R] (v v_inv : R) :
    weylDen rootA2 v v_inv = qInt v v_inv 2 := by
  have h1 : qInt v v_inv 1 = 1 := by simp [qInt, finSum, zpow]
  change qInt v v_inv 1 * (qInt v v_inv 1 * (qInt v v_inv 2 * 1)) = qInt v v_inv 2
  rw [h1]
  ring

private lemma weylNum_A2 {R : Type} [CommRing R] (v v_inv : R) (a b : Nat) :
    weylNum rootA2 v v_inv a b =
      qInt v v_inv (a + 1) * qInt v v_inv (b + 1) * qInt v v_inv (a + b + 2) := by
  unfold weylNum listProd
  change qInt v v_inv (domPair rootA2 a b (1, 0)) *
      (qInt v v_inv (domPair rootA2 a b (0, 1)) *
        (qInt v v_inv (domPair rootA2 a b (1, 1)) * 1)) =
    qInt v v_inv (a + 1) * qInt v v_inv (b + 1) * qInt v v_inv (a + b + 2)
  have h1 : domPair rootA2 a b (1, 0) = a + 1 := by
    unfold domPair rootPair twoRho rootA2; simp only [List.foldl]; omega
  have h2 : domPair rootA2 a b (0, 1) = b + 1 := by
    unfold domPair rootPair twoRho rootA2; simp only [List.foldl]; omega
  have h3 : domPair rootA2 a b (1, 1) = a + b + 2 := by
    unfold domPair rootPair twoRho rootA2; simp only [List.foldl]; omega
  rw [h1, h2, h3]
  ring

private lemma a2_quantum_weyl {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1)
    (a b : Nat) :
    weylDen rootA2 v v_inv * qDimA2 v v_inv a b = weylNum rootA2 v v_inv a b := by
  rw [weylDen_A2, weylNum_A2]
  unfold qDimA2
  split_ifs with ha hb
  · have ha2 : 2 * ((a + 1) / 2) = a + 1 := by omega
    calc
      qInt v v_inv 2 * (qHalf v v_inv ((a + 1) / 2) * qInt v v_inv (b + 1) * qInt v v_inv (a + b + 2))
          = (qInt v v_inv 2 * qHalf v v_inv ((a + 1) / 2)) * qInt v v_inv (b + 1) * qInt v v_inv (a + b + 2) := by
            ring
      _ = qInt v v_inv (2 * ((a + 1) / 2)) * qInt v v_inv (b + 1) * qInt v v_inv (a + b + 2) := by
            rw [qInt_two_mul hv]
      _ = qInt v v_inv (a + 1) * qInt v v_inv (b + 1) * qInt v v_inv (a + b + 2) := by
            rw [ha2]
  · have hb2 : 2 * ((b + 1) / 2) = b + 1 := by omega
    calc
      qInt v v_inv 2 * (qInt v v_inv (a + 1) * qHalf v v_inv ((b + 1) / 2) * qInt v v_inv (a + b + 2))
          = qInt v v_inv (a + 1) * (qInt v v_inv 2 * qHalf v v_inv ((b + 1) / 2)) * qInt v v_inv (a + b + 2) := by
            ring
      _ = qInt v v_inv (a + 1) * qInt v v_inv (2 * ((b + 1) / 2)) * qInt v v_inv (a + b + 2) := by
            rw [qInt_two_mul hv]
      _ = qInt v v_inv (a + 1) * qInt v v_inv (b + 1) * qInt v v_inv (a + b + 2) := by
            rw [hb2]
  · have hab2 : 2 * ((a + b + 2) / 2) = a + b + 2 := by omega
    calc
      qInt v v_inv 2 * (qInt v v_inv (a + 1) * qInt v v_inv (b + 1) * qHalf v v_inv ((a + b + 2) / 2))
          = qInt v v_inv (a + 1) * qInt v v_inv (b + 1) * (qInt v v_inv 2 * qHalf v v_inv ((a + b + 2) / 2)) := by
            ring
      _ = qInt v v_inv (a + 1) * qInt v v_inv (b + 1) * qInt v v_inv (2 * ((a + b + 2) / 2)) := by
            rw [qInt_two_mul hv]
      _ = qInt v v_inv (a + 1) * qInt v v_inv (b + 1) * qInt v v_inv (a + b + 2) := by
            rw [hab2]

private lemma a2_classical_dim {R : Type} [CommRing R] (a b : Nat) :
    2 * qDimA2 (1 : R) 1 a b = (((a + 1) * (b + 1) * (a + b + 2) : Nat) : R) := by
  unfold qDimA2
  split_ifs with ha hb
  · rw [qHalf_one_one, qInt_one_one, qInt_one_one]
    have hnat : 2 * ((a + 1) / 2) = a + 1 := by omega
    have hcast : (2 : R) * (((a + 1) / 2 : Nat) : R) = ((a + 1 : Nat) : R) := by
      have h2 := congrArg (Nat.cast : Nat → R) hnat; simpa using h2
    push_cast
    calc
      (2 : R) * ((((a + 1) / 2 : Nat) : R) * ((b : R) + 1) * ((a : R) + (b : R) + 2))
          = ((2 : R) * (((a + 1) / 2 : Nat) : R)) * ((b : R) + 1) * ((a : R) + (b : R) + 2) := by ring
      _ = ((a + 1 : Nat) : R) * ((b : R) + 1) * ((a : R) + (b : R) + 2) := by rw [hcast]
      _ = ((a : R) + 1) * ((b : R) + 1) * ((a : R) + (b : R) + 2) := by push_cast; ring
  · rw [qInt_one_one, qHalf_one_one, qInt_one_one]
    have hnat : 2 * ((b + 1) / 2) = b + 1 := by omega
    have hcast : (2 : R) * (((b + 1) / 2 : Nat) : R) = ((b + 1 : Nat) : R) := by
      have h2 := congrArg (Nat.cast : Nat → R) hnat; simpa using h2
    push_cast
    calc
      (2 : R) * (((a : R) + 1) * (((b + 1) / 2 : Nat) : R) * ((a : R) + (b : R) + 2))
          = ((a : R) + 1) * ((2 : R) * (((b + 1) / 2 : Nat) : R)) * ((a : R) + (b : R) + 2) := by ring
      _ = ((a : R) + 1) * ((b + 1 : Nat) : R) * ((a : R) + (b : R) + 2) := by rw [hcast]
      _ = ((a : R) + 1) * ((b : R) + 1) * ((a : R) + (b : R) + 2) := by push_cast; ring
  · rw [qInt_one_one, qInt_one_one, qHalf_one_one]
    have hnat : 2 * ((a + b + 2) / 2) = a + b + 2 := by omega
    have hcast : (2 : R) * (((a + b + 2) / 2 : Nat) : R) = ((a + b + 2 : Nat) : R) := by
      have h2 := congrArg (Nat.cast : Nat → R) hnat; simpa using h2
    push_cast
    calc
      (2 : R) * (((a : R) + 1) * ((b : R) + 1) * (((a + b + 2) / 2 : Nat) : R))
          = ((a : R) + 1) * ((b : R) + 1) * ((2 : R) * (((a + b + 2) / 2 : Nat) : R)) := by ring
      _ = ((a : R) + 1) * ((b : R) + 1) * ((a + b + 2 : Nat) : R) := by rw [hcast]
      _ = ((a : R) + 1) * ((b : R) + 1) * ((a : R) + (b : R) + 2) := by push_cast; ring

/-! ## Section 4: Part 3 — Type `B_2` (Kuperberg's `B_2` Spider) -/

private lemma b2_spinor_weyl {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1) :
    weylDen rootB2 v v_inv * qDimB2Spinor v v_inv = weylNum rootB2 v v_inv 1 0 := by
  change (qInt v v_inv 1 * (qInt v v_inv 2 * (qInt v v_inv 3 * (qInt v v_inv 4 * 1)))) *
      qDimB2Spinor v v_inv =
    qInt v v_inv 2 * (qInt v v_inv 2 * (qInt v v_inv 4 * (qInt v v_inv 6 * 1)))
  have hcore : qInt v v_inv 3 * qDimB2Spinor v v_inv = qInt v v_inv 2 * qInt v v_inv 6 := by
    apply mul_pow_cancel hv 6
    have hL : v ^ 6 * (qInt v v_inv 3 * qDimB2Spinor v v_inv) =
        (v ^ 2 * qInt v v_inv 3) * (v ^ 4 * qDimB2Spinor v v_inv) := by ring
    have hR : v ^ 6 * (qInt v v_inv 2 * qInt v v_inv 6) =
        (v ^ 1 * qInt v v_inv 2) * (v ^ 5 * qInt v v_inv 6) := by ring
    have hQ : v ^ 4 * qDimB2Spinor v v_inv = v ^ 8 + v ^ 6 + v ^ 2 + 1 := by
      unfold qDimB2Spinor
      simp only [mul_add]
      rw [pow_mul_zpow_eq hv 4 8 4 (by decide), pow_mul_zpow_eq hv 4 6 2 (by decide),
        pow_mul_zpow_eq hv 4 2 (-2) (by decide), pow_mul_zpow_eq hv 4 0 (-4) (by decide)]
      ring
    rw [hL, hR, hQ, pow_mul_qInt hv 2 (by decide), pow_mul_qInt hv 3 (by decide),
      pow_mul_qInt hv 6 (by decide)]
    simp only [finSum]
    ring
  have h1 : qInt v v_inv 1 = 1 := by simp [qInt, finSum, zpow]
  rw [h1]
  calc
    1 * (qInt v v_inv 2 * (qInt v v_inv 3 * (qInt v v_inv 4 * 1))) * qDimB2Spinor v v_inv
        = qInt v v_inv 2 * qInt v v_inv 4 * (qInt v v_inv 3 * qDimB2Spinor v v_inv) := by ring
    _ = qInt v v_inv 2 * qInt v v_inv 4 * (qInt v v_inv 2 * qInt v v_inv 6) := by rw [hcore]
    _ = qInt v v_inv 2 * (qInt v v_inv 2 * (qInt v v_inv 4 * (qInt v v_inv 6 * 1))) := by ring

private lemma b2_vector_weyl {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1) :
    weylDen rootB2 v v_inv * qDimB2Vector v v_inv = weylNum rootB2 v v_inv 0 1 := by
  change (qInt v v_inv 1 * (qInt v v_inv 2 * (qInt v v_inv 3 * (qInt v v_inv 4 * 1)))) *
      qDimB2Vector v v_inv =
    qInt v v_inv 1 * (qInt v v_inv 4 * (qInt v v_inv 5 * (qInt v v_inv 6 * 1)))
  have hcore : qInt v v_inv 2 * qInt v v_inv 3 * qDimB2Vector v v_inv =
      qInt v v_inv 5 * qInt v v_inv 6 := by
    apply mul_pow_cancel hv 9
    have hL : v ^ 9 * (qInt v v_inv 2 * qInt v v_inv 3 * qDimB2Vector v v_inv) =
        (v ^ 1 * qInt v v_inv 2) * (v ^ 2 * qInt v v_inv 3) * (v ^ 6 * qDimB2Vector v v_inv) := by ring
    have hR : v ^ 9 * (qInt v v_inv 5 * qInt v v_inv 6) =
        (v ^ 4 * qInt v v_inv 5) * (v ^ 5 * qInt v v_inv 6) := by ring
    have hQ : v ^ 6 * qDimB2Vector v v_inv = v ^ 12 + v ^ 8 + v ^ 6 + v ^ 4 + 1 := by
      unfold qDimB2Vector
      simp only [mul_add, mul_one]
      rw [pow_mul_zpow_eq hv 6 12 6 (by decide), pow_mul_zpow_eq hv 6 8 2 (by decide),
        pow_mul_zpow_eq hv 6 4 (-2) (by decide), pow_mul_zpow_eq hv 6 0 (-6) (by decide)]
      ring
    rw [hL, hR, hQ, pow_mul_qInt hv 2 (by decide), pow_mul_qInt hv 3 (by decide),
      pow_mul_qInt hv 5 (by decide), pow_mul_qInt hv 6 (by decide)]
    simp only [finSum]
    ring
  calc
    qInt v v_inv 1 * (qInt v v_inv 2 * (qInt v v_inv 3 * (qInt v v_inv 4 * 1))) * qDimB2Vector v v_inv
        = qInt v v_inv 1 * qInt v v_inv 4 * (qInt v v_inv 2 * qInt v v_inv 3 * qDimB2Vector v v_inv) := by ring
    _ = qInt v v_inv 1 * qInt v v_inv 4 * (qInt v v_inv 5 * qInt v v_inv 6) := by rw [hcore]
    _ = qInt v v_inv 1 * (qInt v v_inv 4 * (qInt v v_inv 5 * (qInt v v_inv 6 * 1))) := by ring

private lemma b2_adjoint_weyl {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1) :
    weylDen rootB2 v v_inv * qDimB2Adjoint v v_inv = weylNum rootB2 v v_inv 2 0 := by
  change (qInt v v_inv 1 * (qInt v v_inv 2 * (qInt v v_inv 3 * (qInt v v_inv 4 * 1)))) *
      qDimB2Adjoint v v_inv =
    qInt v v_inv 3 * (qInt v v_inv 2 * (qInt v v_inv 5 * (qInt v v_inv 8 * 1)))
  have hcore : qInt v v_inv 4 * qDimB2Adjoint v v_inv = qInt v v_inv 5 * qInt v v_inv 8 := by
    apply mul_pow_cancel hv 11
    have hL : v ^ 11 * (qInt v v_inv 4 * qDimB2Adjoint v v_inv) =
        (v ^ 3 * qInt v v_inv 4) * (v ^ 8 * qDimB2Adjoint v v_inv) := by ring
    have hR : v ^ 11 * (qInt v v_inv 5 * qInt v v_inv 8) =
        (v ^ 4 * qInt v v_inv 5) * (v ^ 7 * qInt v v_inv 8) := by ring
    have hQ : v ^ 8 * qDimB2Adjoint v v_inv =
        v ^ 16 + v ^ 14 + v ^ 12 + v ^ 10 + 2 * v ^ 8 + v ^ 6 + v ^ 4 + v ^ 2 + 1 := by
      unfold qDimB2Adjoint
      simp only [mul_add]
      rw [pow_mul_zpow_eq hv 8 16 8 (by decide), pow_mul_zpow_eq hv 8 14 6 (by decide),
        pow_mul_zpow_eq hv 8 12 4 (by decide), pow_mul_zpow_eq hv 8 10 2 (by decide),
        pow_mul_zpow_eq hv 8 6 (-2) (by decide), pow_mul_zpow_eq hv 8 4 (-4) (by decide),
        pow_mul_zpow_eq hv 8 2 (-6) (by decide), pow_mul_zpow_eq hv 8 0 (-8) (by decide)]
      ring
    rw [hL, hR, hQ, pow_mul_qInt hv 4 (by decide), pow_mul_qInt hv 5 (by decide),
      pow_mul_qInt hv 8 (by decide)]
    simp only [finSum]
    ring
  have h1 : qInt v v_inv 1 = 1 := by simp [qInt, finSum, zpow]
  rw [h1]
  calc
    1 * (qInt v v_inv 2 * (qInt v v_inv 3 * (qInt v v_inv 4 * 1))) * qDimB2Adjoint v v_inv
        = qInt v v_inv 3 * qInt v v_inv 2 * (qInt v v_inv 4 * qDimB2Adjoint v v_inv) := by ring
    _ = qInt v v_inv 3 * qInt v v_inv 2 * (qInt v v_inv 5 * qInt v v_inv 8) := by rw [hcore]
    _ = qInt v v_inv 3 * (qInt v v_inv 2 * (qInt v v_inv 5 * (qInt v v_inv 8 * 1))) := by ring

/-! ## Section 5: Part 4 — Type `G_2` (Kuperberg's `G_2` Spider & mo-49051) -/

private lemma g2_fund_weyl {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1) :
    weylDen rootG2 v v_inv * qDimG2Fund v v_inv = weylNum rootG2 v v_inv 1 0 := by
  change (qInt v v_inv 1 * (qInt v v_inv 3 * (qInt v v_inv 4 *
      (qInt v v_inv 5 * (qInt v v_inv 6 * (qInt v v_inv 9 * 1)))))) * qDimG2Fund v v_inv =
    qInt v v_inv 2 * (qInt v v_inv 3 * (qInt v v_inv 5 *
      (qInt v v_inv 7 * (qInt v v_inv 9 * (qInt v v_inv 12 * 1)))))
  have hcore : qInt v v_inv 4 * qInt v v_inv 6 * qDimG2Fund v v_inv =
      qInt v v_inv 2 * qInt v v_inv 7 * qInt v v_inv 12 := by
    apply mul_pow_cancel hv 18
    have hL : v ^ 18 * (qInt v v_inv 4 * qInt v v_inv 6 * qDimG2Fund v v_inv) =
        (v ^ 3 * qInt v v_inv 4) * (v ^ 5 * qInt v v_inv 6) * (v ^ 10 * qDimG2Fund v v_inv) := by ring
    have hR : v ^ 18 * (qInt v v_inv 2 * qInt v v_inv 7 * qInt v v_inv 12) =
        (v ^ 1 * qInt v v_inv 2) * (v ^ 6 * qInt v v_inv 7) * (v ^ 11 * qInt v v_inv 12) := by ring
    have hQ : v ^ 10 * qDimG2Fund v v_inv =
        v ^ 20 + v ^ 18 + v ^ 12 + v ^ 10 + v ^ 8 + v ^ 2 + 1 := by
      unfold qDimG2Fund
      simp only [mul_add, mul_one]
      rw [pow_mul_zpow_eq hv 10 20 10 (by decide), pow_mul_zpow_eq hv 10 18 8 (by decide),
        pow_mul_zpow_eq hv 10 12 2 (by decide), pow_mul_zpow_eq hv 10 8 (-2) (by decide),
        pow_mul_zpow_eq hv 10 2 (-8) (by decide), pow_mul_zpow_eq hv 10 0 (-10) (by decide)]
      ring
    rw [hL, hR, hQ, pow_mul_qInt hv 2 (by decide), pow_mul_qInt hv 4 (by decide),
      pow_mul_qInt hv 6 (by decide), pow_mul_qInt hv 7 (by decide),
      pow_mul_qInt hv 12 (by decide)]
    simp only [finSum]
    ring
  have h1 : qInt v v_inv 1 = 1 := by simp [qInt, finSum, zpow]
  rw [h1]
  calc
    1 * (qInt v v_inv 3 * (qInt v v_inv 4 * (qInt v v_inv 5 * (qInt v v_inv 6 * (qInt v v_inv 9 * 1))))) *
        qDimG2Fund v v_inv
        = qInt v v_inv 3 * qInt v v_inv 5 * qInt v v_inv 9 *
            (qInt v v_inv 4 * qInt v v_inv 6 * qDimG2Fund v v_inv) := by ring
    _ = qInt v v_inv 3 * qInt v v_inv 5 * qInt v v_inv 9 *
            (qInt v v_inv 2 * qInt v v_inv 7 * qInt v v_inv 12) := by rw [hcore]
    _ = qInt v v_inv 2 * (qInt v v_inv 3 * (qInt v v_inv 5 *
            (qInt v v_inv 7 * (qInt v v_inv 9 * (qInt v v_inv 12 * 1))))) := by ring

private lemma g2_adjoint_weyl {R : Type} [CommRing R] {v v_inv : R} (hv : v * v_inv = 1) :
    weylDen rootG2 v v_inv * qDimG2Adjoint v v_inv = weylNum rootG2 v v_inv 0 1 := by
  change (qInt v v_inv 1 * (qInt v v_inv 3 * (qInt v v_inv 4 *
      (qInt v v_inv 5 * (qInt v v_inv 6 * (qInt v v_inv 9 * 1)))))) * qDimG2Adjoint v v_inv =
    qInt v v_inv 1 * (qInt v v_inv 6 * (qInt v v_inv 7 *
      (qInt v v_inv 8 * (qInt v v_inv 9 * (qInt v v_inv 15 * 1)))))
  have hcore : qInt v v_inv 3 * qInt v v_inv 4 * qInt v v_inv 5 * qDimG2Adjoint v v_inv =
      qInt v v_inv 7 * qInt v v_inv 8 * qInt v v_inv 15 := by
    apply mul_pow_cancel hv 27
    have hL : v ^ 27 * (qInt v v_inv 3 * qInt v v_inv 4 * qInt v v_inv 5 * qDimG2Adjoint v v_inv) =
        (v ^ 2 * qInt v v_inv 3) * (v ^ 3 * qInt v v_inv 4) * (v ^ 4 * qInt v v_inv 5) *
          (v ^ 18 * qDimG2Adjoint v v_inv) := by ring
    have hR : v ^ 27 * (qInt v v_inv 7 * qInt v v_inv 8 * qInt v v_inv 15) =
        (v ^ 6 * qInt v v_inv 7) * (v ^ 7 * qInt v v_inv 8) * (v ^ 14 * qInt v v_inv 15) := by ring
    have hQ : v ^ 18 * qDimG2Adjoint v v_inv =
        v ^ 36 + v ^ 30 + v ^ 28 + v ^ 26 + v ^ 24 + v ^ 20 + 2 * v ^ 18 + v ^ 16 +
          v ^ 12 + v ^ 10 + v ^ 8 + v ^ 6 + 1 := by
      unfold qDimG2Adjoint
      simp only [mul_add]
      rw [pow_mul_zpow_eq hv 18 36 18 (by decide), pow_mul_zpow_eq hv 18 30 12 (by decide),
        pow_mul_zpow_eq hv 18 28 10 (by decide), pow_mul_zpow_eq hv 18 26 8 (by decide),
        pow_mul_zpow_eq hv 18 24 6 (by decide), pow_mul_zpow_eq hv 18 20 2 (by decide),
        pow_mul_zpow_eq hv 18 16 (-2) (by decide), pow_mul_zpow_eq hv 18 12 (-6) (by decide),
        pow_mul_zpow_eq hv 18 10 (-8) (by decide), pow_mul_zpow_eq hv 18 8 (-10) (by decide),
        pow_mul_zpow_eq hv 18 6 (-12) (by decide), pow_mul_zpow_eq hv 18 0 (-18) (by decide)]
      ring
    rw [hL, hR, hQ, pow_mul_qInt hv 3 (by decide), pow_mul_qInt hv 4 (by decide),
      pow_mul_qInt hv 5 (by decide), pow_mul_qInt hv 7 (by decide),
      pow_mul_qInt hv 8 (by decide), pow_mul_qInt hv 15 (by decide)]
    simp only [finSum]
    ring
  calc
    qInt v v_inv 1 * (qInt v v_inv 3 * (qInt v v_inv 4 * (qInt v v_inv 5 * (qInt v v_inv 6 * (qInt v v_inv 9 * 1))))) *
        qDimG2Adjoint v v_inv
        = qInt v v_inv 1 * qInt v v_inv 6 * qInt v v_inv 9 *
            (qInt v v_inv 3 * qInt v v_inv 4 * qInt v v_inv 5 * qDimG2Adjoint v v_inv) := by ring
    _ = qInt v v_inv 1 * qInt v v_inv 6 * qInt v v_inv 9 *
            (qInt v v_inv 7 * qInt v v_inv 8 * qInt v v_inv 15) := by rw [hcore]
    _ = qInt v v_inv 1 * (qInt v v_inv 6 * (qInt v v_inv 7 *
            (qInt v v_inv 8 * (qInt v v_inv 9 * (qInt v v_inv 15 * 1))))) := by ring

end OMA.S_mo_49051

theorem OMA.solution : type_of% @OMA.S_mo_49051.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ v v_inv hv
    exact ⟨OMA.S_mo_49051.qInt_telescope hv,
      OMA.S_mo_49051.qInt_one_one,
      OMA.S_mo_49051.qInt_swap v v_inv,
      fun m n hnm => OMA.S_mo_49051.qInt_clebsch_gordan hv n m hnm⟩
  · intro R _ v v_inv hv a b
    exact ⟨OMA.S_mo_49051.a2_quantum_weyl hv a b, OMA.S_mo_49051.a2_classical_dim a b⟩
  · intro R _ v v_inv hv
    refine ⟨OMA.S_mo_49051.b2_spinor_weyl hv, ?_, OMA.S_mo_49051.b2_vector_weyl hv, ?_,
      OMA.S_mo_49051.b2_adjoint_weyl hv, ?_⟩
    · simp only [OMA.S_mo_49051.qDimB2Spinor, OMA.S_mo_49051.zpow_one_one]; ring
    · simp only [OMA.S_mo_49051.qDimB2Vector, OMA.S_mo_49051.zpow_one_one]; ring
    · simp only [OMA.S_mo_49051.qDimB2Adjoint, OMA.S_mo_49051.zpow_one_one]; ring
  · intro R _ v v_inv hv
    refine ⟨OMA.S_mo_49051.g2_fund_weyl hv, ?_, OMA.S_mo_49051.g2_adjoint_weyl hv, ?_⟩
    · simp only [OMA.S_mo_49051.qDimG2Fund, OMA.S_mo_49051.zpow_one_one]; ring
    · simp only [OMA.S_mo_49051.qDimG2Adjoint, OMA.S_mo_49051.zpow_one_one]; ring
