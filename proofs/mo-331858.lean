import OMAStatements.S_mo_331858

/-!
# Proof of MathOverflow 331858: Metric Structures Making Cohomology a Lie Algebra Module

First-principles proof of `OMA.S_mo_331858.main`:
1. **Part 1 (Kaehler `sl_2` on `Lambda*(R^2)`)**: Direct verification of the `sl_2`
   commutation relations and coordinate faithfulness over any `CommRing R`.
2. **Part 2 (Verbitsky Hyperkaehler `so(4,1)` on `Lambda*(H)`)**: Verification of the
   exterior algebra anticommutation relations, Lorentzian `so(4,1)` invariance, the
   exact 10-dimensional Lie algebra isomorphism via a shared bilinear structure-constant
   lemma, and coordinate faithfulness at 10 isolated matrix entries.
3. **Part 3 (Kunneth Tensor-Product Lifting & General `so(m+1,1)` LLV Family)**:
   Fubini-based commutation of `kronLeft`/`kronRight` and diagonal `kronSum` lifting,
   plus general `m`-form LLV commutation relations via elementary matrix-unit lemmas.
-/

namespace OMA.S_mo_331858

/-! ### Common Finite-Index Helpers -/

private lemma fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ x : Fin 4, P x :=
  fun ⟨n, hn⟩ => match n, hn with
    | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3

private lemma fin10_all {P : Fin 10 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) :
    ∀ x : Fin 10, P x :=
  fun ⟨n, hn⟩ => match n, hn with
    | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4
    | 5, _ => h5 | 6, _ => h6 | 7, _ => h7 | 8, _ => h8 | 9, _ => h9

private lemma fin16_all {P : Fin 16 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) :
    ∀ x : Fin 16, P x :=
  fun ⟨n, hn⟩ => match n, hn with
    | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3
    | 4, _ => h4 | 5, _ => h5 | 6, _ => h6 | 7, _ => h7
    | 8, _ => h8 | 9, _ => h9 | 10, _ => h10 | 11, _ => h11
    | 12, _ => h12 | 13, _ => h13 | 14, _ => h14 | 15, _ => h15
    | n + 16, hn => False.elim (Nat.not_lt.mpr (Nat.le_add_left 16 n) hn)

private lemma sum_fin10 {R : Type*} [AddCommMonoid R] (f : Fin 10 → R) :
    ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one]
  simp only [add_assoc]
  rfl

/-! ### Part 1: Kaehler `sl_2` on `Lambda*(R^2)` -/

private lemma kahler_sl2_H_L {R : Type*} [CommRing R] :
    opComm (kahlerH (R := R)) kahlerL = (fun x s => 2 * kahlerL x s) := by
  funext x
  refine funext (fin4_all ?_ ?_ ?_ ?_) <;> simp [opComm, kahlerH, kahlerL, two_mul]

private lemma kahler_sl2_H_Lam {R : Type*} [CommRing R] :
    opComm (kahlerH (R := R)) kahlerLam = (fun x s => -(2 * kahlerLam x s)) := by
  funext x
  refine funext (fin4_all ?_ ?_ ?_ ?_) <;>
    simp [opComm, kahlerH, kahlerLam, two_mul, sub_eq_add_neg]

private lemma kahler_sl2_L_Lam {R : Type*} [CommRing R] :
    opComm (kahlerL (R := R)) kahlerLam = kahlerH := by
  funext x
  refine funext (fin4_all ?_ ?_ ?_ ?_) <;> simp [opComm, kahlerH, kahlerL, kahlerLam]

private lemma kahler_faithful {R : Type*} [CommRing R] (c0 c1 c2 : R)
    (h : ∀ x : Fin 4 → R, ∀ s : Fin 4,
      c0 * kahlerL x s + c1 * kahlerLam x s + c2 * kahlerH x s = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have h0 := h (fun s => if s = 0 then 1 else 0) 3
  have h1 := h (fun s => if s = 3 then 1 else 0) 0
  have h2 := h (fun s => if s = 0 then 1 else 0) 0
  simp [kahlerL, kahlerLam, kahlerH] at h0 h1 h2
  exact ⟨h0, h1, neg_eq_zero.mp (by simpa using h2)⟩

/-! ### Part 3a: Kunneth Tensor-Product Lifting -/

private lemma kronLeft_add {R : Type*} [CommRing R] {p q : ℕ}
    (A : Fin p → Fin p → R) (f g : Fin p × Fin q → R) :
    kronLeft A (fun x => f x + g x) = fun x => kronLeft A f x + kronLeft A g x := by
  funext ⟨i, j⟩
  simp only [kronLeft, mul_add, Finset.sum_add_distrib]

private lemma kronRight_add {R : Type*} [CommRing R] {p q : ℕ}
    (B : Fin q → Fin q → R) (f g : Fin p × Fin q → R) :
    kronRight B (fun x => f x + g x) = fun x => kronRight B f x + kronRight B g x := by
  funext ⟨i, j⟩
  simp only [kronRight, mul_add, Finset.sum_add_distrib]

private lemma kronLeft_kronRight_comm {R : Type*} [CommRing R] {p q : ℕ}
    (A : Fin p → Fin p → R) (B : Fin q → Fin q → R) :
    opComm (kronLeft A) (kronRight B) = 0 := by
  funext f ⟨i, j⟩
  simp only [opComm, Pi.sub_apply, Pi.zero_apply, kronLeft, kronRight, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∑ x : Fin q, ∑ x_1 : Fin p, A i x_1 * (B j x * f (x_1, x)) =
      ∑ x : Fin q, ∑ x_1 : Fin p, B j x * (A i x_1 * f (x_1, x)) := by
    refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [mul_left_comm]
  rw [h, sub_self]

private lemma kronLeft_mul {R : Type*} [CommRing R] {p q : ℕ}
    (A1 A2 : Fin p → Fin p → R) (f : Fin p × Fin q → R) :
    kronLeft A1 (kronLeft A2 f) = kronLeft (matMul A1 A2) f := by
  funext ⟨i, j⟩
  simp only [kronLeft, matMul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i'' _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [mul_assoc]

private lemma kronRight_mul {R : Type*} [CommRing R] {p q : ℕ}
    (B1 B2 : Fin q → Fin q → R) (f : Fin p × Fin q → R) :
    kronRight B1 (kronRight B2 f) = kronRight (matMul B1 B2) f := by
  funext ⟨i, j⟩
  simp only [kronRight, matMul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j'' _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [mul_assoc]

private lemma kronSum_comm {R : Type*} [CommRing R] {p q : ℕ}
    (A1 A2 : Fin p → Fin p → R) (B1 B2 : Fin q → Fin q → R) :
    opComm (kronSum A1 B1) (kronSum A2 B2) =
      kronSum (matComm A1 A2) (matComm B1 B2) := by
  have hLR12 := congrFun (kronLeft_kronRight_comm A1 B2)
  have hLR21 := congrFun (kronLeft_kronRight_comm A2 B1)
  funext f x
  have hc12 : kronLeft A1 (kronRight B2 f) x = kronRight B2 (kronLeft A1 f) x :=
    sub_eq_zero.mp (congrFun (hLR12 f) x)
  have hc21 : kronLeft A2 (kronRight B1 f) x = kronRight B1 (kronLeft A2 f) x :=
    sub_eq_zero.mp (congrFun (hLR21 f) x)
  change (kronLeft A1 (fun y => kronLeft A2 f y + kronRight B2 f y) x +
      kronRight B1 (fun y => kronLeft A2 f y + kronRight B2 f y) x) -
    (kronLeft A2 (fun y => kronLeft A1 f y + kronRight B1 f y) x +
      kronRight B2 (fun y => kronLeft A1 f y + kronRight B1 f y) x) = _
  rw [kronLeft_add, kronRight_add, kronLeft_add, kronRight_add]
  rw [kronLeft_mul, kronRight_mul, kronLeft_mul, kronRight_mul]
  dsimp only
  rw [hc12, hc21]
  have hL : kronLeft (matComm A1 A2) f x =
      kronLeft (matMul A1 A2) f x - kronLeft (matMul A2 A1) f x := by
    cases x with
    | mk i j =>
      simp only [kronLeft, matComm, sub_mul, Finset.sum_sub_distrib]
  have hR : kronRight (matComm B1 B2) f x =
      kronRight (matMul B1 B2) f x - kronRight (matMul B2 B1) f x := by
    cases x with
    | mk i j =>
      simp only [kronRight, matComm, sub_mul, Finset.sum_sub_distrib]
  simp only [kronSum]
  rw [hL, hR]
  generalize kronLeft (matMul A1 A2) f x = L12
  generalize kronLeft (matMul A2 A1) f x = L21
  generalize kronRight (matMul B1 B2) f x = R12
  generalize kronRight (matMul B2 B1) f x = R21
  generalize kronRight B2 (kronLeft A1 f) x = C1
  generalize kronRight B1 (kronLeft A2 f) x = C2
  simp only [sub_eq_add_neg, neg_add, add_assoc]
  rw [add_left_comm C1 C2, add_left_comm C1 R12, add_left_comm C1 (-L21),
    add_left_comm C1 (-C2), ← add_assoc C1 (-C1), add_neg_cancel, zero_add]
  rw [add_left_comm C2 R12, add_left_comm C2 (-L21), ← add_assoc C2 (-C2),
    add_neg_cancel, zero_add]
  rw [add_left_comm R12 (-L21)]

/-! ### Part 3b: General `so(m+1, 1)` LLV Algebra -/

private lemma sum_delta_left {R : Type*} [CommRing R] {n : ℕ} (q : Fin n) (f : Fin n → R) :
    ∑ k : Fin n, (if k = q then (1 : R) else 0) * f k = f q := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_delta_right {R : Type*} [CommRing R] {n : ℕ} (q : Fin n) (f : Fin n → R) :
    ∑ k : Fin n, f k * (if k = q then (1 : R) else 0) = f q := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma matMul_add_left {R : Type*} [CommRing R] {n : ℕ}
    (A B C : Fin n → Fin n → R) :
    matMul (fun i j => A i j + B i j) C = fun i j => matMul A C i j + matMul B C i j := by
  funext i j
  simp only [matMul, add_mul, Finset.sum_add_distrib]

private lemma matMul_sub_left {R : Type*} [CommRing R] {n : ℕ}
    (A B C : Fin n → Fin n → R) :
    matMul (fun i j => A i j - B i j) C = fun i j => matMul A C i j - matMul B C i j := by
  funext i j
  simp only [matMul, sub_mul, Finset.sum_sub_distrib]

private lemma matMul_smul_left {R : Type*} [CommRing R] {n : ℕ}
    (c : R) (A B : Fin n → Fin n → R) :
    matMul (fun i j => c * A i j) B = fun i j => c * matMul A B i j := by
  funext i j
  simp only [matMul, mul_assoc, Finset.mul_sum]

private lemma matMul_smul_right {R : Type*} [CommRing R] {n : ℕ}
    (c : R) (A B : Fin n → Fin n → R) :
    matMul A (fun i j => c * B i j) = fun i j => c * matMul A B i j := by
  funext i j
  simp only [matMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [mul_left_comm]

private lemma matMul_lorentzEta_right {R : Type*} [CommRing R] (m : ℕ)
    (A : Fin (m + 2) → Fin (m + 2) → R) (i j : Fin (m + 2)) :
    matMul A (lorentzEta m) i j = A i j * (if j.val = m + 1 then -1 else 1) := by
  simp only [matMul, lorentzEta]
  have h : ∑ k : Fin (m + 2), A i k * (if k = j then (if k.val = m + 1 then (-1 : R) else 1) else 0) =
      ∑ k : Fin (m + 2), (A i k * (if k.val = m + 1 then (-1 : R) else 1)) *
        (if k = j then (1 : R) else 0) := by
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [h, sum_delta_right]

private lemma matMul_lorentzEta_left {R : Type*} [CommRing R] (m : ℕ)
    (A : Fin (m + 2) → Fin (m + 2) → R) (i j : Fin (m + 2)) :
    matMul (lorentzEta m) A i j = (if i.val = m + 1 then -1 else 1) * A i j := by
  simp only [matMul, lorentzEta]
  have h : ∑ k : Fin (m + 2), (if i = k then (if i.val = m + 1 then (-1 : R) else 1) else 0) * A k j =
      ∑ k : Fin (m + 2), (if k = i then (1 : R) else 0) *
        ((if i.val = m + 1 then (-1 : R) else 1) * A k j) := by
    refine Finset.sum_congr rfl fun k _ => by
      by_cases hk : k = i
      · subst hk; simp
      · have hk' : i ≠ k := fun h => hk h.symm
        simp [hk, hk']
  rw [h, sum_delta_left]

private lemma is_so_add {R : Type*} [CommRing R] {m : ℕ}
    {A B : Fin (m + 2) → Fin (m + 2) → R}
    (hA : matMul (matTranspose A) (lorentzEta m) + matMul (lorentzEta m) A = 0)
    (hB : matMul (matTranspose B) (lorentzEta m) + matMul (lorentzEta m) B = 0) :
    matMul (matTranspose (fun i j => A i j + B i j)) (lorentzEta m) +
      matMul (lorentzEta m) (fun i j => A i j + B i j) = 0 := by
  funext i j
  have hAi := congrFun (congrFun hA i) j
  have hBi := congrFun (congrFun hB i) j
  simp only [Pi.add_apply, Pi.zero_apply, matMul_lorentzEta_right,
    matMul_lorentzEta_left, matTranspose] at hAi hBi ⊢
  rw [add_mul, mul_add, add_add_add_comm, hAi, hBi, add_zero]

private lemma is_so_sub {R : Type*} [CommRing R] {m : ℕ}
    {A B : Fin (m + 2) → Fin (m + 2) → R}
    (hA : matMul (matTranspose A) (lorentzEta m) + matMul (lorentzEta m) A = 0)
    (hB : matMul (matTranspose B) (lorentzEta m) + matMul (lorentzEta m) B = 0) :
    matMul (matTranspose (fun i j => A i j - B i j)) (lorentzEta m) +
      matMul (lorentzEta m) (fun i j => A i j - B i j) = 0 := by
  funext i j
  have hAi := congrFun (congrFun hA i) j
  have hBi := congrFun (congrFun hB i) j
  simp only [Pi.add_apply, Pi.zero_apply, matMul_lorentzEta_right,
    matMul_lorentzEta_left, matTranspose] at hAi hBi ⊢
  rw [sub_mul, mul_sub, ← add_sub_add_comm, hAi, hBi, sub_self]

private lemma is_so_smul {R : Type*} [CommRing R] {m : ℕ}
    (c : R) {A : Fin (m + 2) → Fin (m + 2) → R}
    (hA : matMul (matTranspose A) (lorentzEta m) + matMul (lorentzEta m) A = 0) :
    matMul (matTranspose (fun i j => c * A i j)) (lorentzEta m) +
      matMul (lorentzEta m) (fun i j => c * A i j) = 0 := by
  funext i j
  have hAi := congrFun (congrFun hA i) j
  simp only [Pi.add_apply, Pi.zero_apply, matMul_lorentzEta_right,
    matMul_lorentzEta_left, matTranspose] at hAi ⊢
  rw [mul_assoc, mul_left_comm _ c, ← mul_add, hAi, mul_zero]

private lemma rotMat_is_so {R : Type*} [CommRing R] (m : ℕ)
    (a b : Fin (m + 2)) (ha : a.val ≠ m + 1) (hb : b.val ≠ m + 1) :
    matMul (matTranspose (rotMat (R := R) (m + 2) a b)) (lorentzEta m) +
      matMul (lorentzEta m) (rotMat (m + 2) a b) = 0 := by
  funext i j
  simp only [Pi.add_apply, Pi.zero_apply, matMul_lorentzEta_right,
    matMul_lorentzEta_left, matTranspose, rotMat]
  by_cases hi : i = a <;> by_cases hj : j = b <;> by_cases hi' : i = b <;> by_cases hj' : j = a <;>
    simp_all

private lemma boostMat_is_so {R : Type*} [CommRing R] (m : ℕ) (a : Fin (m + 1)) :
    matMul (matTranspose (boostMat (R := R) m a)) (lorentzEta m) +
      matMul (lorentzEta m) (boostMat m a) = 0 := by
  funext i j
  have ha : a.val ≠ m + 1 := Nat.ne_of_lt a.isLt
  simp only [Pi.add_apply, Pi.zero_apply, matMul_lorentzEta_right,
    matMul_lorentzEta_left, matTranspose, boostMat, Fin.ext_iff]
  by_cases hi1 : i.val = a.val <;> by_cases hi2 : i.val = m + 1 <;>
    by_cases hj1 : j.val = a.val <;> by_cases hj2 : j.val = m + 1 <;> simp_all

private lemma matMul_rotMat_left {R : Type*} [CommRing R] {n : ℕ}
    (a b : Fin n) (B : Fin n → Fin n → R) (i j : Fin n) :
    matMul (rotMat n a b) B i j =
      (if i = a then B b j else 0) - (if i = b then B a j else 0) := by
  simp only [matMul, rotMat, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin n, (if i = a ∧ k = b then (1 : R) else 0) * B k j =
      if i = a then B b j else 0 := by
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]
  have h2 : ∑ k : Fin n, (if i = b ∧ k = a then (1 : R) else 0) * B k j =
      if i = b then B a j else 0 := by
    by_cases hi : i = b
    · subst hi; simp
    · simp [hi]
  rw [h1, h2]

private lemma matMul_rotMat_right {R : Type*} [CommRing R] {n : ℕ}
    (A : Fin n → Fin n → R) (a b : Fin n) (i j : Fin n) :
    matMul A (rotMat n a b) i j =
      (if j = b then A i a else 0) - (if j = a then A i b else 0) := by
  simp only [matMul, rotMat, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin n, A i k * (if k = a ∧ j = b then (1 : R) else 0) =
      if j = b then A i a else 0 := by
    by_cases hj : j = b
    · subst hj; simp
    · simp [hj]
  have h2 : ∑ k : Fin n, A i k * (if k = b ∧ j = a then (1 : R) else 0) =
      if j = a then A i b else 0 := by
    by_cases hj : j = a
    · subst hj; simp
    · simp [hj]
  rw [h1, h2]

private lemma matMul_boostMat_left {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin (m + 1)) (B : Fin (m + 2) → Fin (m + 2) → R) (i j : Fin (m + 2)) :
    matMul (boostMat m a) B i j =
      (if i = ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ then B ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ j else 0) +
      (if i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ then B ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ j else 0) := by
  let a' : Fin (m + 2) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
  let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
  simp only [matMul, boostMat, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin (m + 2), (if i = a' ∧ k = last then (1 : R) else 0) * B k j =
      if i = a' then B last j else 0 := by
    by_cases hi : i = a'
    · subst hi; simp
    · simp [hi]
  have h2 : ∑ k : Fin (m + 2), (if i = last ∧ k = a' then (1 : R) else 0) * B k j =
      if i = last then B a' j else 0 := by
    by_cases hi : i = last
    · subst hi; simp
    · simp [hi]
  rw [h1, h2]

private lemma matMul_boostMat_right {R : Type*} [CommRing R] {m : ℕ}
    (A : Fin (m + 2) → Fin (m + 2) → R) (a : Fin (m + 1)) (i j : Fin (m + 2)) :
    matMul A (boostMat m a) i j =
      (if j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ then A i ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ else 0) +
      (if j = ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ then A i ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ else 0) := by
  let a' : Fin (m + 2) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
  let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
  simp only [matMul, boostMat, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin (m + 2), A i k * (if k = a' ∧ j = last then (1 : R) else 0) =
      if j = last then A i a' else 0 := by
    by_cases hj : j = last
    · subst hj; simp
    · simp [hj]
  have h2 : ∑ k : Fin (m + 2), A i k * (if k = last ∧ j = a' then (1 : R) else 0) =
      if j = a' then A i last else 0 := by
    by_cases hj : j = a'
    · subst hj; simp
    · simp [hj]
  rw [h1, h2]

private lemma llv_H_L {R : Type*} [CommRing R] (m : ℕ) (a : Fin m) :
    matComm (llvH (R := R) m) (llvL m a) = fun i j => 2 * llvL m a i j := by
  funext i j
  have ham : a.val ≠ m := Nat.ne_of_lt a.isLt
  have hal : a.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)
  have hml : m ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_self m)
  have hma : m ≠ a.val := ham.symm
  have hla : m + 1 ≠ a.val := hal.symm
  have hlm : m + 1 ≠ m := hml.symm
  simp only [matComm, llvH, llvL]
  rw [matMul_smul_left, matMul_smul_right]
  dsimp only
  rw [matMul_boostMat_left, matMul_boostMat_right]
  simp only [boostMat, rotMat, Fin.ext_iff]
  rw [← mul_sub]; congr 1
  by_cases hi1 : i.val = a.val
  · simp only [hi1, ham, hal, hml, hlm, false_and, true_and, ite_true, ite_false,
      add_zero, sub_zero, zero_sub]
    by_cases hj1 : j.val = m <;> by_cases hj2 : j.val = m + 1 <;> simp_all
  · by_cases hi2 : i.val = m
    · simp_all
    · by_cases hi3 : i.val = m + 1
      · simp_all
      · simp_all

private lemma llv_H_Lam {R : Type*} [CommRing R] (m : ℕ) (a : Fin m) :
    matComm (llvH (R := R) m) (llvLam m a) = fun i j => -(2 * llvLam m a i j) := by
  funext i j
  have ham : a.val ≠ m := Nat.ne_of_lt a.isLt
  have hal : a.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)
  have hml : m ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_self m)
  have hma : m ≠ a.val := ham.symm
  have hla : m + 1 ≠ a.val := hal.symm
  have hlm : m + 1 ≠ m := hml.symm
  simp only [matComm, llvH, llvLam]
  rw [matMul_smul_left, matMul_smul_right]
  dsimp only
  rw [matMul_boostMat_left, matMul_boostMat_right]
  simp only [boostMat, rotMat, Fin.ext_iff]
  rw [← mul_sub, ← mul_neg]; congr 1
  by_cases hi1 : i.val = a.val
  · simp_all
  · by_cases hi2 : i.val = m
    · simp_all
    · by_cases hi3 : i.val = m + 1
      · simp_all
      · simp_all

private lemma llv_L_Lam_diag {R : Type*} [CommRing R] (m : ℕ) (a : Fin m) :
    matComm (llvL (R := R) m a) (llvLam m a) = llvH m := by
  funext i j
  have ham : a.val ≠ m := Nat.ne_of_lt a.isLt
  have hal : a.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)
  have hml : m ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_self m)
  have hma : m ≠ a.val := ham.symm
  have hla : m + 1 ≠ a.val := hal.symm
  have hlm : m + 1 ≠ m := hml.symm
  simp only [matComm, llvL, llvLam, llvH]
  rw [matMul_sub_left, matMul_add_left]
  dsimp only
  rw [matMul_boostMat_left, matMul_rotMat_left, matMul_boostMat_left, matMul_rotMat_left]
  simp only [boostMat, rotMat, Fin.ext_iff]
  by_cases hi1 : i.val = a.val
  · simp_all
  · by_cases hi2 : i.val = m
    · by_cases hj : j.val = m + 1 <;> simp_all [one_add_one_eq_two]
    · by_cases hi3 : i.val = m + 1
      · by_cases hj : j.val = m <;> simp_all [one_add_one_eq_two]
      · simp_all

private lemma llv_L_L {R : Type*} [CommRing R] (m : ℕ) (a b : Fin m) :
    matComm (llvL (R := R) m a) (llvL m b) = 0 := by
  funext i j
  have ham : a.val ≠ m := Nat.ne_of_lt a.isLt
  have hal : a.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)
  have hbm : b.val ≠ m := Nat.ne_of_lt b.isLt
  have hbl : b.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt b.isLt)
  have hml : m ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_self m)
  have hma : m ≠ a.val := ham.symm
  have hla : m + 1 ≠ a.val := hal.symm
  have hmb : m ≠ b.val := hbm.symm
  have hlb : m + 1 ≠ b.val := hbl.symm
  have hlm : m + 1 ≠ m := hml.symm
  simp only [matComm, Pi.zero_apply, llvL]
  rw [matMul_sub_left, matMul_sub_left]
  dsimp only
  rw [matMul_boostMat_left, matMul_rotMat_left, matMul_boostMat_left, matMul_rotMat_left]
  simp only [boostMat, rotMat, Fin.ext_iff]
  by_cases hab : a = b
  · subst hab; simp_all
  · have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hbav : b.val ≠ a.val := habv.symm
    by_cases hi1 : i.val = a.val
    · simp_all
    · by_cases hi2 : i.val = b.val
      · simp_all
      · simp_all

private lemma llv_Lam_Lam {R : Type*} [CommRing R] (m : ℕ) (a b : Fin m) :
    matComm (llvLam (R := R) m a) (llvLam m b) = 0 := by
  funext i j
  have ham : a.val ≠ m := Nat.ne_of_lt a.isLt
  have hal : a.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)
  have hbm : b.val ≠ m := Nat.ne_of_lt b.isLt
  have hbl : b.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt b.isLt)
  have hml : m ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_self m)
  have hma : m ≠ a.val := ham.symm
  have hla : m + 1 ≠ a.val := hal.symm
  have hmb : m ≠ b.val := hbm.symm
  have hlb : m + 1 ≠ b.val := hbl.symm
  have hlm : m + 1 ≠ m := hml.symm
  simp only [matComm, Pi.zero_apply, llvLam]
  rw [matMul_add_left, matMul_add_left]
  dsimp only
  rw [matMul_boostMat_left, matMul_rotMat_left, matMul_boostMat_left, matMul_rotMat_left]
  simp only [boostMat, rotMat, Fin.ext_iff]
  by_cases hab : a = b
  · subst hab; simp_all
  · have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hbav : b.val ≠ a.val := habv.symm
    by_cases hi1 : i.val = a.val
    · simp_all
    · by_cases hi2 : i.val = b.val
      · simp_all
      · simp_all

private lemma llv_H_K {R : Type*} [CommRing R] (m : ℕ) (a b : Fin m) :
    matComm (llvH (R := R) m) (llvK m a b) = 0 := by
  funext i j
  have ham : a.val ≠ m := Nat.ne_of_lt a.isLt
  have hal : a.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)
  have hbm : b.val ≠ m := Nat.ne_of_lt b.isLt
  have hbl : b.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt b.isLt)
  have hma : m ≠ a.val := ham.symm
  have hla : m + 1 ≠ a.val := hal.symm
  have hmb : m ≠ b.val := hbm.symm
  have hlb : m + 1 ≠ b.val := hbl.symm
  simp only [matComm, Pi.zero_apply, llvH, llvK]
  rw [matMul_smul_left, matMul_smul_right, matMul_smul_left, matMul_smul_right]
  dsimp only
  rw [matMul_boostMat_left, matMul_boostMat_right]
  simp only [rotMat, Fin.ext_iff]
  simp_all

private lemma llv_L_Lam_off {R : Type*} [CommRing R] (m : ℕ) (a b : Fin m) (hab : a ≠ b) :
    matComm (llvL (R := R) m a) (llvLam m b) = llvK m a b := by
  funext i j
  have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hbav : b.val ≠ a.val := habv.symm
  have ham : a.val ≠ m := Nat.ne_of_lt a.isLt
  have hal : a.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)
  have hbm : b.val ≠ m := Nat.ne_of_lt b.isLt
  have hbl : b.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt b.isLt)
  have hml : m ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_self m)
  have hma : m ≠ a.val := ham.symm
  have hla : m + 1 ≠ a.val := hal.symm
  have hmb : m ≠ b.val := hbm.symm
  have hlb : m + 1 ≠ b.val := hbl.symm
  have hlm : m + 1 ≠ m := hml.symm
  simp only [matComm, llvL, llvLam, llvK]
  rw [matMul_sub_left, matMul_add_left]
  dsimp only
  rw [matMul_boostMat_left, matMul_rotMat_left, matMul_boostMat_left, matMul_rotMat_left]
  simp only [boostMat, rotMat, Fin.ext_iff]
  by_cases hi1 : i.val = a.val
  · by_cases hj : j.val = b.val <;> simp_all [one_add_one_eq_two]
  · by_cases hi2 : i.val = b.val
    · by_cases hj : j.val = a.val <;> simp_all [one_add_one_eq_two, sub_eq_add_neg]
    · simp_all

private lemma llv_K_L {R : Type*} [CommRing R] (m : ℕ) (a b c : Fin m) :
    matComm (llvK (R := R) m a b) (llvL m c) =
      fun i j => (if b = c then 2 * llvL m a i j else 0) -
        (if a = c then 2 * llvL m b i j else 0) := by
  funext i j
  have ham : a.val ≠ m := Nat.ne_of_lt a.isLt
  have hal : a.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)
  have hbm : b.val ≠ m := Nat.ne_of_lt b.isLt
  have hbl : b.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt b.isLt)
  have hcm : c.val ≠ m := Nat.ne_of_lt c.isLt
  have hcl : c.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt c.isLt)
  have hma : m ≠ a.val := ham.symm
  have hla : m + 1 ≠ a.val := hal.symm
  have hmb : m ≠ b.val := hbm.symm
  have hlb : m + 1 ≠ b.val := hbl.symm
  have hmc : m ≠ c.val := hcm.symm
  have hlc : m + 1 ≠ c.val := hcl.symm
  simp only [matComm, llvK, llvL]
  rw [matMul_smul_left, matMul_smul_right]
  dsimp only
  rw [matMul_rotMat_left, matMul_rotMat_right]
  simp only [boostMat, rotMat, Fin.ext_iff]
  by_cases hbc : b = c
  · subst hbc
    by_cases hab : a = b
    · subst hab; simp_all
    · have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hbav : b.val ≠ a.val := habv.symm
      by_cases hi1 : i.val = a.val
      · simp_all
      · by_cases hi2 : i.val = m
        · simp_all
        · by_cases hi3 : i.val = m + 1
          · simp_all
          · simp_all
  · by_cases hac : a = c
    · subst hac
      have hbav : b.val ≠ a.val := fun h => hbc (Fin.ext h)
      have habv : a.val ≠ b.val := hbav.symm
      by_cases hi1 : i.val = b.val
      · simp_all [mul_sub]
      · by_cases hi2 : i.val = m
        · simp_all
        · by_cases hi3 : i.val = m + 1
          · simp_all
          · simp_all
    · have hbcv : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      have hcbv : c.val ≠ b.val := hbcv.symm
      have hacv : a.val ≠ c.val := fun h => hac (Fin.ext h)
      have hcav : c.val ≠ a.val := hacv.symm
      simp_all

private lemma llv_K_Lam {R : Type*} [CommRing R] (m : ℕ) (a b c : Fin m) :
    matComm (llvK (R := R) m a b) (llvLam m c) =
      fun i j => (if b = c then 2 * llvLam m a i j else 0) -
        (if a = c then 2 * llvLam m b i j else 0) := by
  funext i j
  have ham : a.val ≠ m := Nat.ne_of_lt a.isLt
  have hal : a.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)
  have hbm : b.val ≠ m := Nat.ne_of_lt b.isLt
  have hbl : b.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt b.isLt)
  have hcm : c.val ≠ m := Nat.ne_of_lt c.isLt
  have hcl : c.val ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt c.isLt)
  have hma : m ≠ a.val := ham.symm
  have hla : m + 1 ≠ a.val := hal.symm
  have hmb : m ≠ b.val := hbm.symm
  have hlb : m + 1 ≠ b.val := hbl.symm
  have hmc : m ≠ c.val := hcm.symm
  have hlc : m + 1 ≠ c.val := hcl.symm
  simp only [matComm, llvK, llvLam]
  rw [matMul_smul_left, matMul_smul_right]
  dsimp only
  rw [matMul_rotMat_left, matMul_rotMat_right]
  simp only [boostMat, rotMat, Fin.ext_iff]
  by_cases hbc : b = c
  · subst hbc
    by_cases hab : a = b
    · subst hab; simp_all
    · have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hbav : b.val ≠ a.val := habv.symm
      by_cases hi1 : i.val = a.val
      · simp_all
      · by_cases hi2 : i.val = m
        · by_cases hj : j.val = a.val <;> simp_all
        · by_cases hi3 : i.val = m + 1
          · simp_all
          · simp_all
  · by_cases hac : a = c
    · subst hac
      have hbav : b.val ≠ a.val := fun h => hbc (Fin.ext h)
      have habv : a.val ≠ b.val := hbav.symm
      by_cases hi1 : i.val = b.val
      · simp_all [mul_add]
      · by_cases hi2 : i.val = m
        · by_cases hj : j.val = b.val <;> simp_all
        · by_cases hi3 : i.val = m + 1
          · simp_all
          · simp_all
    · have hbcv : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      have hcbv : c.val ≠ b.val := hbcv.symm
      have hacv : a.val ≠ c.val := fun h => hac (Fin.ext h)
      have hcav : c.val ≠ a.val := hacv.symm
      simp_all

private lemma llv_K_K_cyclic {R : Type*} [CommRing R] (m : ℕ) (a b c : Fin m)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    matComm (llvK (R := R) m a b) (llvK m b c) = fun i j => -(2 * llvK m c a i j) := by
  funext i j
  let a2 : Fin (m + 2) := ⟨a.val, Nat.lt_trans a.isLt (Nat.lt_add_of_pos_right (by decide))⟩
  let b2 : Fin (m + 2) := ⟨b.val, Nat.lt_trans b.isLt (Nat.lt_add_of_pos_right (by decide))⟩
  let c2 : Fin (m + 2) := ⟨c.val, Nat.lt_trans c.isLt (Nat.lt_add_of_pos_right (by decide))⟩
  have hab2 : a2 ≠ b2 := fun h => hab (Fin.ext (congrArg (Fin.val (n := m + 2)) h))
  have hbc2 : b2 ≠ c2 := fun h => hbc (Fin.ext (congrArg (Fin.val (n := m + 2)) h))
  have hca2 : c2 ≠ a2 := fun h => hca (Fin.ext (congrArg (Fin.val (n := m + 2)) h))
  simp only [matComm, llvK]
  rw [matMul_smul_left 2 (rotMat (m + 2) a2 b2), matMul_smul_right 2 (rotMat (m + 2) a2 b2),
    matMul_smul_left 2 (rotMat (m + 2) b2 c2), matMul_smul_right 2 (rotMat (m + 2) b2 c2)]
  dsimp only
  rw [matMul_rotMat_left a2 b2, matMul_rotMat_left b2 c2]
  simp only [rotMat]
  rw [← mul_assoc, ← mul_assoc, ← mul_sub, ← mul_assoc, ← mul_neg]
  congr 1
  change ((if i = a2 then (if b2 = b2 ∧ j = c2 then (1 : R) else 0) - (if b2 = c2 ∧ j = b2 then 1 else 0) else 0) -
    (if i = b2 then (if a2 = b2 ∧ j = c2 then 1 else 0) - (if a2 = c2 ∧ j = b2 then 1 else 0) else 0)) -
    ((if i = b2 then (if c2 = a2 ∧ j = b2 then 1 else 0) - (if c2 = b2 ∧ j = a2 then 1 else 0) else 0) -
    (if i = c2 then (if b2 = a2 ∧ j = b2 then 1 else 0) - (if b2 = b2 ∧ j = a2 then 1 else 0) else 0)) =
    -((if i = c2 ∧ j = a2 then 1 else 0) - (if i = a2 ∧ j = c2 then 1 else 0))
  simp only [hab2, hbc2, hca2, Ne.symm hab2, Ne.symm hbc2, Ne.symm hca2,
    true_and, false_and, ite_false, sub_zero, zero_sub, ite_self, neg_sub]
  by_cases hi1 : i = a2
  · subst hi1; simp [Ne.symm hca2]
  · by_cases hi2 : i = c2
    · subst hi2; simp [hca2]
    · simp [hi1, hi2]

private lemma llvK_skew {R : Type*} [CommRing R] (m : ℕ) (a b : Fin m) :
    llvK (R := R) m b a = fun i j => -llvK m a b i j := by
  funext i j
  simp only [llvK, rotMat, neg_sub, mul_sub]

private lemma matComm_skew {R : Type*} [CommRing R] {n : ℕ} (A B : Fin n → Fin n → R) :
    matComm B A = fun i j => -matComm A B i j := by
  funext i j
  simp only [matComm, neg_sub]

/-! ### Part 2: Verbitsky Hyperkaehler `so(4, 1)` on `Lambda*(H)` -/

private lemma hkWedge_anticomm {R : Type*} [CommRing R] (a b : Fin 4) (x : Fin 16 → R) :
    hkWedge a (hkWedge b x) + hkWedge b (hkWedge a x) = 0 := by
  revert a b
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;>
    (refine funext (fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp [hkWedge])

private lemma hkWedge_add {R : Type*} [CommRing R] (a : Fin 4) (x y : Fin 16 → R) :
    hkWedge a (x + y) = hkWedge a x + hkWedge a y := by
  funext s
  simp only [hkWedge, Pi.add_apply]
  by_cases h1 : (s.val / (2 ^ a.val)) % 2 = 1
  · simp only [h1, ite_true]
    by_cases h2 : s.val - 2 ^ a.val < 16
    · simp only [h2, dite_true]
      by_cases h3 : ((if 0 < a.val ∧ (s.val - 2 ^ a.val) % 2 = 1 then 1 else 0) +
          (if 1 < a.val ∧ ((s.val - 2 ^ a.val) / 2) % 2 = 1 then 1 else 0) +
          (if 2 < a.val ∧ ((s.val - 2 ^ a.val) / 4) % 2 = 1 then 1 else 0)) % 2 = 1
      · simp only [h3, ite_true, neg_add]
      · simp only [h3, ite_false]
    · simp only [h2, dite_false, add_zero]
  · simp only [h1, ite_false, add_zero]

private lemma hkWedge_smul {R : Type*} [CommRing R] (a : Fin 4) (c : R) (x : Fin 16 → R) :
    hkWedge a (fun s => c * x s) = fun s => c * hkWedge a x s := by
  funext s
  simp only [hkWedge]
  by_cases h1 : (s.val / (2 ^ a.val)) % 2 = 1
  · simp only [h1, ite_true]
    by_cases h2 : s.val - 2 ^ a.val < 16
    · simp only [h2, dite_true]
      by_cases h3 : ((if 0 < a.val ∧ (s.val - 2 ^ a.val) % 2 = 1 then 1 else 0) +
          (if 1 < a.val ∧ ((s.val - 2 ^ a.val) / 2) % 2 = 1 then 1 else 0) +
          (if 2 < a.val ∧ ((s.val - 2 ^ a.val) / 4) % 2 = 1 then 1 else 0)) % 2 = 1
      · simp only [h3, ite_true, mul_neg]
      · simp only [h3, ite_false]
    · simp only [h2, dite_false, mul_zero]
  · simp only [h1, ite_false, mul_zero]

private lemma hkContract_add {R : Type*} [CommRing R] (a : Fin 4) (x y : Fin 16 → R) :
    hkContract a (x + y) = hkContract a x + hkContract a y := by
  funext s
  simp only [hkContract, Pi.add_apply]
  by_cases h1 : (s.val / (2 ^ a.val)) % 2 = 0
  · simp only [h1, ite_true]
    by_cases h2 : s.val + 2 ^ a.val < 16
    · simp only [h2, dite_true]
      by_cases h3 : ((if 0 < a.val ∧ s.val % 2 = 1 then 1 else 0) +
          (if 1 < a.val ∧ (s.val / 2) % 2 = 1 then 1 else 0) +
          (if 2 < a.val ∧ (s.val / 4) % 2 = 1 then 1 else 0)) % 2 = 1
      · simp only [h3, ite_true, neg_add]
      · simp only [h3, ite_false]
    · simp only [h2, dite_false, add_zero]
  · simp only [h1, ite_false, add_zero]

private lemma hkContract_smul {R : Type*} [CommRing R] (a : Fin 4) (c : R) (x : Fin 16 → R) :
    hkContract a (fun s => c * x s) = fun s => c * hkContract a x s := by
  funext s
  simp only [hkContract]
  by_cases h1 : (s.val / (2 ^ a.val)) % 2 = 0
  · simp only [h1, ite_true]
    by_cases h2 : s.val + 2 ^ a.val < 16
    · simp only [h2, dite_true]
      by_cases h3 : ((if 0 < a.val ∧ s.val % 2 = 1 then 1 else 0) +
          (if 1 < a.val ∧ (s.val / 2) % 2 = 1 then 1 else 0) +
          (if 2 < a.val ∧ (s.val / 4) % 2 = 1 then 1 else 0)) % 2 = 1
      · simp only [h3, ite_true, mul_neg]
      · simp only [h3, ite_false]
    · simp only [h2, dite_false, mul_zero]
  · simp only [h1, ite_false, mul_zero]

private lemma hkH_add {R : Type*} [CommRing R] (x y : Fin 16 → R) :
    hkH (x + y) = hkH x + hkH y := by
  funext s
  simp only [hkH, Pi.add_apply, mul_add]

private lemma hkH_smul {R : Type*} [CommRing R] (c : R) (x : Fin 16 → R) :
    hkH (fun s => c * x s) = fun s => c * hkH x s := by
  funext s
  simp only [hkH, mul_left_comm]

private lemma opComm_add {R : Type*} [CommRing R] {A B : (Fin 16 → R) → (Fin 16 → R)}
    (hA : ∀ x y, A (x + y) = A x + A y) (hB : ∀ x y, B (x + y) = B x + B y)
    (x y : Fin 16 → R) :
    opComm A B (x + y) = opComm A B x + opComm A B y := by
  funext s
  simp only [opComm, hA, hB, Pi.add_apply, Pi.sub_apply]
  rw [add_sub_add_comm]

private lemma opComm_smul {R : Type*} [CommRing R] {A B : (Fin 16 → R) → (Fin 16 → R)}
    (hA : ∀ c x, A (fun s => c * x s) = fun s => c * A x s)
    (hB : ∀ c x, B (fun s => c * x s) = fun s => c * B x s)
    (c : R) (x : Fin 16 → R) :
    opComm A B (fun s => c * x s) = fun s => c * opComm A B x s := by
  funext s
  simp only [opComm, hA, hB, Pi.sub_apply, mul_sub]

private lemma verbitskyGen_add {R : Type*} [CommRing R] (k : Fin 10) (x y : Fin 16 → R) :
    verbitskyGen k (x + y) = verbitskyGen k x + verbitskyGen k y := by
  have hLI : ∀ u v : Fin 16 → R, hkLI (u + v) = hkLI u + hkLI v := fun u v => by
    funext s; simp only [hkLI, hkWedge_add, Pi.add_apply]; rw [add_add_add_comm]
  have hLJ : ∀ u v : Fin 16 → R, hkLJ (u + v) = hkLJ u + hkLJ v := fun u v => by
    funext s; simp only [hkLJ, hkWedge_add, Pi.add_apply, Pi.sub_apply]; rw [add_sub_add_comm]
  have hLK : ∀ u v : Fin 16 → R, hkLK (u + v) = hkLK u + hkLK v := fun u v => by
    funext s; simp only [hkLK, hkWedge_add, Pi.add_apply]; rw [add_add_add_comm]
  have hLamI : ∀ u v : Fin 16 → R, hkLamI (u + v) = hkLamI u + hkLamI v := fun u v => by
    funext s; simp only [hkLamI, hkContract_add, Pi.add_apply]; rw [add_add_add_comm]
  have hLamJ : ∀ u v : Fin 16 → R, hkLamJ (u + v) = hkLamJ u + hkLamJ v := fun u v => by
    funext s; simp only [hkLamJ, hkContract_add, Pi.add_apply, Pi.sub_apply]; rw [add_sub_add_comm]
  have hLamK : ∀ u v : Fin 16 → R, hkLamK (u + v) = hkLamK u + hkLamK v := fun u v => by
    funext s; simp only [hkLamK, hkContract_add, Pi.add_apply]; rw [add_add_add_comm]
  revert k
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hLI x y
  · exact hLJ x y
  · exact hLK x y
  · exact hLamI x y
  · exact hLamJ x y
  · exact hLamK x y
  · exact hkH_add x y
  · exact opComm_add hLI hLamJ x y
  · exact opComm_add hLJ hLamK x y
  · exact opComm_add hLK hLamI x y

private lemma verbitskyGen_smul {R : Type*} [CommRing R] (k : Fin 10) (c : R) (x : Fin 16 → R) :
    verbitskyGen k (fun s => c * x s) = fun s => c * verbitskyGen k x s := by
  have hLI : ∀ c (u : Fin 16 → R), hkLI (fun s => c * u s) = fun s => c * hkLI u s := fun c u => by
    funext s; simp only [hkLI, hkWedge_smul, Pi.add_apply, mul_add]
  have hLJ : ∀ c (u : Fin 16 → R), hkLJ (fun s => c * u s) = fun s => c * hkLJ u s := fun c u => by
    funext s; simp only [hkLJ, hkWedge_smul, Pi.sub_apply, mul_sub]
  have hLK : ∀ c (u : Fin 16 → R), hkLK (fun s => c * u s) = fun s => c * hkLK u s := fun c u => by
    funext s; simp only [hkLK, hkWedge_smul, Pi.add_apply, mul_add]
  have hLamI : ∀ c (u : Fin 16 → R), hkLamI (fun s => c * u s) = fun s => c * hkLamI u s := fun c u => by
    funext s; simp only [hkLamI, hkContract_smul, Pi.add_apply, mul_add]
  have hLamJ : ∀ c (u : Fin 16 → R), hkLamJ (fun s => c * u s) = fun s => c * hkLamJ u s := fun c u => by
    funext s; simp only [hkLamJ, hkContract_smul, Pi.sub_apply, mul_sub]
  have hLamK : ∀ c (u : Fin 16 → R), hkLamK (fun s => c * u s) = fun s => c * hkLamK u s := fun c u => by
    funext s; simp only [hkLamK, hkContract_smul, Pi.add_apply, mul_add]
  revert k
  refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hLI c x
  · exact hLJ c x
  · exact hLK c x
  · exact hLamI c x
  · exact hLamJ c x
  · exact hLamK c x
  · exact hkH_smul c x
  · exact opComm_smul hLI hLamJ c x
  · exact opComm_smul hLJ hLamK c x
  · exact opComm_smul hLK hLamI c x

private lemma verbitskyGen_sum {R : Type*} [CommRing R] (k : Fin 10)
    (f : Fin 10 → Fin 16 → R) (s : Fin 16) :
    verbitskyGen k (fun t => ∑ j : Fin 10, f j t) s = ∑ j : Fin 10, verbitskyGen k (f j) s := by
  have hf : (fun t => ∑ j : Fin 10, f j t) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    funext t; exact sum_fin10 (fun j => f j t)
  rw [hf, sum_fin10]
  simp only [verbitskyGen_add, Pi.add_apply]

private lemma so41_bilinear_eq {R : Type*} [CommRing R]
    (G : Fin 10 → R) (B : Fin 10 → Fin 10 → R)
    (hskew : ∀ i j, B j i = -B i j) (hdiag : ∀ i, B i i = 0)
    (h01 : B 0 1 = 0) (h02 : B 0 2 = 0) (h03 : B 0 3 = G 6) (h04 : B 0 4 = G 7)
    (h05 : B 0 5 = -G 9) (h06 : B 0 6 = -(2 * G 0)) (h07 : B 0 7 = 2 * G 1)
    (h08 : B 0 8 = 0) (h09 : B 0 9 = -(2 * G 2))
    (h12 : B 1 2 = 0) (h13 : B 1 3 = -G 7) (h14 : B 1 4 = G 6) (h15 : B 1 5 = G 8)
    (h16 : B 1 6 = -(2 * G 1)) (h17 : B 1 7 = -(2 * G 0)) (h18 : B 1 8 = 2 * G 2)
    (h19 : B 1 9 = 0)
    (h23 : B 2 3 = G 9) (h24 : B 2 4 = -G 8) (h25 : B 2 5 = G 6)
    (h26 : B 2 6 = -(2 * G 2)) (h27 : B 2 7 = 0) (h28 : B 2 8 = -(2 * G 1))
    (h29 : B 2 9 = 2 * G 0)
    (h34 : B 3 4 = 0) (h35 : B 3 5 = 0) (h36 : B 3 6 = 2 * G 3) (h37 : B 3 7 = 2 * G 4)
    (h38 : B 3 8 = 0) (h39 : B 3 9 = -(2 * G 5))
    (h45 : B 4 5 = 0) (h46 : B 4 6 = 2 * G 4) (h47 : B 4 7 = -(2 * G 3))
    (h48 : B 4 8 = 2 * G 5) (h49 : B 4 9 = 0)
    (h56 : B 5 6 = 2 * G 5) (h57 : B 5 7 = 0) (h58 : B 5 8 = -(2 * G 4))
    (h59 : B 5 9 = 2 * G 3)
    (h67 : B 6 7 = 0) (h68 : B 6 8 = 0) (h69 : B 6 9 = 0)
    (h78 : B 7 8 = -(2 * G 9)) (h79 : B 7 9 = 2 * G 8) (h89 : B 8 9 = -(2 * G 7))
    (u v : Fin 10 → R) :
    ∑ k : Fin 10, so41Bracket u v k * G k =
      ∑ i : Fin 10, ∑ j : Fin 10, u i * v j * B i j := by
  rw [sum_fin10]
  simp only [sum_fin10, so41Bracket]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3, hdiag 4, hdiag 5, hdiag 6, hdiag 7, hdiag 8, hdiag 9]
  rw [hskew 0 1, hskew 0 2, hskew 0 3, hskew 0 4, hskew 0 5, hskew 0 6, hskew 0 7, hskew 0 8, hskew 0 9,
    hskew 1 2, hskew 1 3, hskew 1 4, hskew 1 5, hskew 1 6, hskew 1 7, hskew 1 8, hskew 1 9,
    hskew 2 3, hskew 2 4, hskew 2 5, hskew 2 6, hskew 2 7, hskew 2 8, hskew 2 9,
    hskew 3 4, hskew 3 5, hskew 3 6, hskew 3 7, hskew 3 8, hskew 3 9,
    hskew 4 5, hskew 4 6, hskew 4 7, hskew 4 8, hskew 4 9,
    hskew 5 6, hskew 5 7, hskew 5 8, hskew 5 9,
    hskew 6 7, hskew 6 8, hskew 6 9,
    hskew 7 8, hskew 7 9, hskew 8 9]
  rw [h01, h02, h03, h04, h05, h06, h07, h08, h09,
    h12, h13, h14, h15, h16, h17, h18, h19,
    h23, h24, h25, h26, h27, h28, h29,
    h34, h35, h36, h37, h38, h39,
    h45, h46, h47, h48, h49,
    h56, h57, h58, h59,
    h67, h68, h69,
    h78, h79, h89]
  simp only [mul_zero, zero_add, add_zero, neg_zero, neg_neg, mul_neg, neg_mul,
    add_mul, mul_add, sub_eq_add_neg, neg_add, mul_assoc]
  have hLHS :
      (-(2 * (u 0 * (v 6 * G 0))) + 2 * (u 6 * (v 0 * G 0)) +
          (-(2 * (u 1 * (v 7 * G 0))) + 2 * (u 7 * (v 1 * G 0))) +
          (2 * (u 2 * (v 9 * G 0)) + -(2 * (u 9 * (v 2 * G 0))))) +
        (2 * (u 0 * (v 7 * G 1)) + -(2 * (u 7 * (v 0 * G 1))) +
          (-(2 * (u 1 * (v 6 * G 1))) + 2 * (u 6 * (v 1 * G 1))) +
          (-(2 * (u 2 * (v 8 * G 1))) + 2 * (u 8 * (v 2 * G 1)))) +
        (-(2 * (u 0 * (v 9 * G 2))) + 2 * (u 9 * (v 0 * G 2)) +
          (2 * (u 1 * (v 8 * G 2)) + -(2 * (u 8 * (v 1 * G 2)))) +
          (-(2 * (u 2 * (v 6 * G 2))) + 2 * (u 6 * (v 2 * G 2)))) +
        (2 * (u 3 * (v 6 * G 3)) + -(2 * (u 6 * (v 3 * G 3))) +
          (-(2 * (u 4 * (v 7 * G 3))) + 2 * (u 7 * (v 4 * G 3))) +
          (2 * (u 5 * (v 9 * G 3)) + -(2 * (u 9 * (v 5 * G 3))))) +
        (2 * (u 3 * (v 7 * G 4)) + -(2 * (u 7 * (v 3 * G 4))) +
          (2 * (u 4 * (v 6 * G 4)) + -(2 * (u 6 * (v 4 * G 4)))) +
          (-(2 * (u 5 * (v 8 * G 4))) + 2 * (u 8 * (v 5 * G 4)))) +
        (-(2 * (u 3 * (v 9 * G 5))) + 2 * (u 9 * (v 3 * G 5)) +
          (2 * (u 4 * (v 8 * G 5)) + -(2 * (u 8 * (v 4 * G 5)))) +
          (2 * (u 5 * (v 6 * G 5)) + -(2 * (u 6 * (v 5 * G 5))))) +
        (u 0 * (v 3 * G 6) + -(u 3 * (v 0 * G 6)) + (u 1 * (v 4 * G 6) + -(u 4 * (v 1 * G 6))) +
          (u 2 * (v 5 * G 6) + -(u 5 * (v 2 * G 6)))) +
        (u 0 * (v 4 * G 7) + -(u 4 * (v 0 * G 7)) + (-(u 1 * (v 3 * G 7)) + u 3 * (v 1 * G 7)) +
          (-(2 * (u 8 * (v 9 * G 7))) + 2 * (u 9 * (v 8 * G 7)))) +
        (u 1 * (v 5 * G 8) + -(u 5 * (v 1 * G 8)) + (-(u 2 * (v 4 * G 8)) + u 4 * (v 2 * G 8)) +
          (2 * (u 7 * (v 9 * G 8)) + -(2 * (u 9 * (v 7 * G 8))))) +
        (-(u 0 * (v 5 * G 9)) + u 5 * (v 0 * G 9) + (u 2 * (v 3 * G 9) + -(u 3 * (v 2 * G 9))) +
          (-(2 * (u 7 * (v 8 * G 9))) + 2 * (u 8 * (v 7 * G 9)))) =
      (u 0 * (v 3 * G 6) + u 0 * (v 4 * G 7) + -(u 0 * (v 5 * G 9)) +
          -(u 0 * (v 6 * (2 * G 0))) + u 0 * (v 7 * (2 * G 1)) + -(u 0 * (v 9 * (2 * G 2)))) +
        (-(u 1 * (v 3 * G 7)) + u 1 * (v 4 * G 6) + u 1 * (v 5 * G 8) +
          -(u 1 * (v 6 * (2 * G 1))) + -(u 1 * (v 7 * (2 * G 0))) + u 1 * (v 8 * (2 * G 2))) +
        (u 2 * (v 3 * G 9) + -(u 2 * (v 4 * G 8)) + u 2 * (v 5 * G 6) +
          -(u 2 * (v 6 * (2 * G 2))) + -(u 2 * (v 8 * (2 * G 1))) + u 2 * (v 9 * (2 * G 0))) +
        (-(u 3 * (v 0 * G 6)) + u 3 * (v 1 * G 7) + -(u 3 * (v 2 * G 9)) +
          u 3 * (v 6 * (2 * G 3)) + u 3 * (v 7 * (2 * G 4)) + -(u 3 * (v 9 * (2 * G 5)))) +
        (-(u 4 * (v 0 * G 7)) + -(u 4 * (v 1 * G 6)) + u 4 * (v 2 * G 8) +
          u 4 * (v 6 * (2 * G 4)) + -(u 4 * (v 7 * (2 * G 3))) + u 4 * (v 8 * (2 * G 5))) +
        (u 5 * (v 0 * G 9) + -(u 5 * (v 1 * G 8)) + -(u 5 * (v 2 * G 6)) +
          u 5 * (v 6 * (2 * G 5)) + -(u 5 * (v 8 * (2 * G 4))) + u 5 * (v 9 * (2 * G 3))) +
        (u 6 * (v 0 * (2 * G 0)) + u 6 * (v 1 * (2 * G 1)) + u 6 * (v 2 * (2 * G 2)) +
          -(u 6 * (v 3 * (2 * G 3))) + -(u 6 * (v 4 * (2 * G 4))) + -(u 6 * (v 5 * (2 * G 5)))) +
        (-(u 7 * (v 0 * (2 * G 1))) + u 7 * (v 1 * (2 * G 0)) + -(u 7 * (v 3 * (2 * G 4))) +
          u 7 * (v 4 * (2 * G 3)) + -(u 7 * (v 8 * (2 * G 9))) + u 7 * (v 9 * (2 * G 8))) +
        (-(u 8 * (v 1 * (2 * G 2))) + u 8 * (v 2 * (2 * G 1)) + -(u 8 * (v 4 * (2 * G 5))) +
          u 8 * (v 5 * (2 * G 4)) + u 8 * (v 7 * (2 * G 9)) + -(u 8 * (v 9 * (2 * G 7)))) +
        (u 9 * (v 0 * (2 * G 2)) + -(u 9 * (v 2 * (2 * G 0))) + u 9 * (v 3 * (2 * G 5)) +
          -(u 9 * (v 5 * (2 * G 3))) + -(u 9 * (v 7 * (2 * G 8))) + u 9 * (v 8 * (2 * G 7))) := by
    have hmul2 : ∀ (x y z : R), x * (y * (2 * z)) = 2 * (x * (y * z)) := fun x y z => by
      rw [mul_left_comm y 2, mul_left_comm x 2]
    simp only [hmul2]
    ac_rfl
  exact hLHS

private lemma so41Lin_is_so {R : Type*} [CommRing R] (v : Fin 10 → R) :
    matMul (matTranspose (so41Lin v)) (lorentzEta 3) +
      matMul (lorentzEta 3) (so41Lin v) = 0 := by
  have hgen : ∀ k : Fin 10,
      matMul (matTranspose (so41Gen (R := R) k)) (lorentzEta 3) +
        matMul (lorentzEta 3) (so41Gen k) = 0 := by
    refine fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact is_so_sub (boostMat_is_so 3 0) (rotMat_is_so 3 0 3 (by decide) (by decide))
    · exact is_so_sub (boostMat_is_so 3 1) (rotMat_is_so 3 1 3 (by decide) (by decide))
    · exact is_so_sub (boostMat_is_so 3 2) (rotMat_is_so 3 2 3 (by decide) (by decide))
    · exact is_so_add (boostMat_is_so 3 0) (rotMat_is_so 3 0 3 (by decide) (by decide))
    · exact is_so_add (boostMat_is_so 3 1) (rotMat_is_so 3 1 3 (by decide) (by decide))
    · exact is_so_add (boostMat_is_so 3 2) (rotMat_is_so 3 2 3 (by decide) (by decide))
    · exact is_so_smul 2 (boostMat_is_so 3 3)
    · exact is_so_smul 2 (rotMat_is_so 3 0 1 (by decide) (by decide))
    · exact is_so_smul 2 (rotMat_is_so 3 1 2 (by decide) (by decide))
    · exact is_so_smul 2 (rotMat_is_so 3 2 0 (by decide) (by decide))
  funext i j
  simp only [Pi.add_apply, Pi.zero_apply, matMul_lorentzEta_right,
    matMul_lorentzEta_left, matTranspose, so41Lin, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk := congrFun (congrFun (hgen k) i) j
  simp only [Pi.add_apply, Pi.zero_apply, matMul_lorentzEta_right,
    matMul_lorentzEta_left, matTranspose] at hk
  rw [mul_assoc, mul_left_comm _ (v k), ← mul_add, hk, mul_zero]

private lemma so41Lin_bracket {R : Type*} [CommRing R] (u v : Fin 10 → R) :
    so41Lin (so41Bracket u v) = matComm (so41Lin u) (so41Lin v) := by
  funext p q
  have hbilin : matComm (so41Lin u) (so41Lin v) p q =
      ∑ i : Fin 10, ∑ j : Fin 10, u i * v j * matComm (so41Gen i) (so41Gen j) p q := by
    simp only [matComm, matMul, so41Lin, Finset.sum_mul, Finset.mul_sum]
    have h1 : ∑ x : Fin 5, ∑ j : Fin 10, ∑ i : Fin 10, u i * so41Gen i p x * (v j * so41Gen j x q) =
        ∑ i : Fin 10, ∑ j : Fin 10, ∑ x : Fin 5, u i * v j * (so41Gen i p x * so41Gen j x q) := by
      have h1a : ∑ x : Fin 5, ∑ j : Fin 10, ∑ i : Fin 10, u i * so41Gen i p x * (v j * so41Gen j x q) =
          ∑ j : Fin 10, ∑ i : Fin 10, ∑ x : Fin 5, u i * v j * (so41Gen i p x * so41Gen j x q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
        rw [mul_assoc, mul_left_comm (so41Gen i p x) (v j), ← mul_assoc (u i)]
      rw [h1a, Finset.sum_comm]
    have h2 : ∑ x : Fin 5, ∑ i : Fin 10, ∑ j : Fin 10, v j * so41Gen j p x * (u i * so41Gen i x q) =
        ∑ i : Fin 10, ∑ j : Fin 10, ∑ x : Fin 5, u i * v j * (so41Gen j p x * so41Gen i x q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
      rw [mul_assoc, mul_left_comm (so41Gen j p x) (u i), mul_left_comm (v j) (u i), ← mul_assoc (u i)]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hbilin]
  refine so41_bilinear_eq (fun k => so41Gen k p q) (fun i j => matComm (so41Gen i) (so41Gen j) p q)
    (fun i j => congrFun (congrFun (matComm_skew (so41Gen i) (so41Gen j)) p) q)
    (fun i => sub_self _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ u v <;> dsimp only [so41Gen]
  · exact congrFun (congrFun (llv_L_L 3 0 1) p) q
  · exact congrFun (congrFun (llv_L_L 3 0 2) p) q
  · exact congrFun (congrFun (llv_L_Lam_diag 3 0) p) q
  · exact congrFun (congrFun (llv_L_Lam_off 3 0 1 (by decide)) p) q
  · rw [llv_L_Lam_off 3 0 2 (by decide), llvK_skew 3 2 0]
  · rw [matComm_skew, llv_H_L 3 0]
  · rw [matComm_skew, llv_K_L 3 0 1 0]; simp
  · rw [matComm_skew, llv_K_L 3 1 2 0]; simp
  · rw [matComm_skew, llv_K_L 3 2 0 0]; simp
  · exact congrFun (congrFun (llv_L_L 3 1 2) p) q
  · rw [llv_L_Lam_off 3 1 0 (by decide), llvK_skew 3 0 1]
  · exact congrFun (congrFun (llv_L_Lam_diag 3 1) p) q
  · exact congrFun (congrFun (llv_L_Lam_off 3 1 2 (by decide)) p) q
  · rw [matComm_skew, llv_H_L 3 1]
  · rw [matComm_skew, llv_K_L 3 0 1 1]; simp
  · rw [matComm_skew, llv_K_L 3 1 2 1]; simp
  · rw [matComm_skew, llv_K_L 3 2 0 1]; simp
  · exact congrFun (congrFun (llv_L_Lam_off 3 2 0 (by decide)) p) q
  · rw [llv_L_Lam_off 3 2 1 (by decide), llvK_skew 3 1 2]
  · exact congrFun (congrFun (llv_L_Lam_diag 3 2) p) q
  · rw [matComm_skew, llv_H_L 3 2]
  · rw [matComm_skew, llv_K_L 3 0 1 2]; simp
  · rw [matComm_skew, llv_K_L 3 1 2 2]; simp
  · rw [matComm_skew, llv_K_L 3 2 0 2]; simp
  · exact congrFun (congrFun (llv_Lam_Lam 3 0 1) p) q
  · exact congrFun (congrFun (llv_Lam_Lam 3 0 2) p) q
  · rw [matComm_skew, llv_H_Lam 3 0]; simp
  · rw [matComm_skew, llv_K_Lam 3 0 1 0]; simp
  · rw [matComm_skew, llv_K_Lam 3 1 2 0]; simp
  · rw [matComm_skew, llv_K_Lam 3 2 0 0]; simp
  · exact congrFun (congrFun (llv_Lam_Lam 3 1 2) p) q
  · rw [matComm_skew, llv_H_Lam 3 1]; simp
  · rw [matComm_skew, llv_K_Lam 3 0 1 1]; simp
  · rw [matComm_skew, llv_K_Lam 3 1 2 1]; simp
  · rw [matComm_skew, llv_K_Lam 3 2 0 1]; simp
  · rw [matComm_skew, llv_H_Lam 3 2]; simp
  · rw [matComm_skew, llv_K_Lam 3 0 1 2]; simp
  · rw [matComm_skew, llv_K_Lam 3 1 2 2]; simp
  · rw [matComm_skew, llv_K_Lam 3 2 0 2]; simp
  · exact congrFun (congrFun (llv_H_K 3 0 1) p) q
  · exact congrFun (congrFun (llv_H_K 3 1 2) p) q
  · exact congrFun (congrFun (llv_H_K 3 2 0) p) q
  · exact congrFun (congrFun (llv_K_K_cyclic 3 0 1 2 (by decide) (by decide) (by decide)) p) q
  · rw [matComm_skew, llv_K_K_cyclic 3 2 0 1 (by decide) (by decide) (by decide)]; simp
  · exact congrFun (congrFun (llv_K_K_cyclic 3 1 2 0 (by decide) (by decide) (by decide)) p) q

private lemma opComm_skew {V : Type*} [AddCommGroup V] (A B : V → V) :
    opComm B A = fun x => -opComm A B x := by
  funext x
  simp only [opComm, neg_sub]

private def hkLI_eval {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) : R :=
  match s.val with
  | 3 => x 0
  | 7 => x 4
  | 11 => x 8
  | 12 => x 0
  | 13 => x 1
  | 14 => x 2
  | 15 => x 3 + x 12
  | _ => 0

private def hkLJ_eval {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) : R :=
  match s.val with
  | 5 => x 0
  | 7 => -x 2
  | 10 => -x 0
  | 11 => -x 1
  | 13 => x 8
  | 14 => x 4
  | 15 => x 5 - x 10
  | _ => 0

private def hkLK_eval {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) : R :=
  match s.val with
  | 6 => x 0
  | 7 => x 1
  | 9 => x 0
  | 11 => -x 2
  | 13 => -x 4
  | 14 => x 8
  | 15 => x 6 + x 9
  | _ => 0

private def hkLamI_eval {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) : R :=
  match s.val with
  | 0 => x 3 + x 12
  | 1 => x 13
  | 2 => x 14
  | 3 => x 15
  | 4 => x 7
  | 8 => x 11
  | 12 => x 15
  | _ => 0

private def hkLamJ_eval {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) : R :=
  match s.val with
  | 0 => x 5 - x 10
  | 1 => -x 11
  | 2 => -x 7
  | 4 => x 14
  | 5 => x 15
  | 8 => x 13
  | 10 => -x 15
  | _ => 0

private def hkLamK_eval {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) : R :=
  match s.val with
  | 0 => x 6 + x 9
  | 1 => x 7
  | 2 => -x 11
  | 4 => -x 13
  | 6 => x 15
  | 8 => x 14
  | 9 => x 15
  | _ => 0

private def hkH_eval {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) : R :=
  match s.val with
  | 0 => -(2 * x 0)
  | 1 => -x 1
  | 2 => -x 2
  | 4 => -x 4
  | 7 => x 7
  | 8 => -x 8
  | 11 => x 11
  | 13 => x 13
  | 14 => x 14
  | 15 => 2 * x 15
  | _ => 0

private lemma hkLI_eq {R : Type*} [CommRing R] : hkLI (R := R) = hkLI_eval := by
  funext x
  refine funext (fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [hkLI, hkWedge, hkLI_eval, add_comm]

private lemma hkLJ_eq {R : Type*} [CommRing R] : hkLJ (R := R) = hkLJ_eval := by
  funext x
  refine funext (fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [hkLJ, hkWedge, hkLJ_eval, sub_eq_add_neg, add_comm]

private lemma hkLK_eq {R : Type*} [CommRing R] : hkLK (R := R) = hkLK_eval := by
  funext x
  refine funext (fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [hkLK, hkWedge, hkLK_eval]

private lemma hkLamI_eq {R : Type*} [CommRing R] : hkLamI (R := R) = hkLamI_eval := by
  funext x
  refine funext (fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [hkLamI, hkContract, hkLamI_eval]

private lemma hkLamJ_eq {R : Type*} [CommRing R] : hkLamJ (R := R) = hkLamJ_eval := by
  funext x
  refine funext (fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [hkLamJ, hkContract, hkLamJ_eval]

private lemma hkLamK_eq {R : Type*} [CommRing R] : hkLamK (R := R) = hkLamK_eval := by
  funext x
  refine funext (fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [hkLamK, hkContract, hkLamK_eval, add_comm]

private lemma hkH_eq {R : Type*} [CommRing R] : hkH (R := R) = hkH_eval := by
  funext x
  refine funext (fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [hkH, hkH_eval]

private def hkKIJ_eval {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) : R :=
  match s.val with
  | 1 => x 8
  | 2 => x 4
  | 3 => x 5 - x 10
  | 4 => -x 2
  | 5 => -x 3 - x 12
  | 7 => x 14
  | 8 => -x 1
  | 10 => x 3 + x 12
  | 11 => x 13
  | 12 => x 5 - x 10
  | 13 => -x 11
  | 14 => -x 7
  | _ => 0

private def hkKJK_eval {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) : R :=
  match s.val with
  | 1 => x 2
  | 2 => -x 1
  | 4 => x 8
  | 5 => x 6 + x 9
  | 6 => -x 5 + x 10
  | 7 => x 11
  | 8 => -x 4
  | 9 => -x 5 + x 10
  | 10 => -x 6 - x 9
  | 11 => -x 7
  | 13 => x 14
  | 14 => -x 13
  | _ => 0

private def hkKKI_eval {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) : R :=
  match s.val with
  | 1 => x 4
  | 2 => -x 8
  | 3 => -x 6 - x 9
  | 4 => -x 1
  | 6 => x 3 + x 12
  | 7 => x 13
  | 8 => x 2
  | 9 => x 3 + x 12
  | 11 => -x 14
  | 12 => -x 6 - x 9
  | 13 => -x 7
  | 14 => x 11
  | _ => 0

private lemma hkKIJ_eq {R : Type*} [CommRing R] : hkKIJ (R := R) = hkKIJ_eval := by
  funext x
  rw [hkKIJ, hkLI_eq, hkLamJ_eq]
  refine funext (fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [opComm, hkLI_eval, hkLamJ_eval, hkKIJ_eval, sub_eq_add_neg, add_comm]

private lemma hkKJK_eq {R : Type*} [CommRing R] : hkKJK (R := R) = hkKJK_eval := by
  funext x
  rw [hkKJK, hkLJ_eq, hkLamK_eq]
  refine funext (fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [opComm, hkLJ_eval, hkLamK_eval, hkKJK_eval, sub_eq_add_neg, add_comm]

private lemma hkKKI_eq {R : Type*} [CommRing R] : hkKKI (R := R) = hkKKI_eval := by
  funext x
  rw [hkKKI, hkLK_eq, hkLamI_eq]
  refine funext (fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [opComm, hkLK_eval, hkLamI_eval, hkKKI_eval, sub_eq_add_neg, add_comm]

private lemma verbitsky_row0 {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) :
    opComm (verbitskyGen 0) (verbitskyGen 1) x s = 0 ∧
    opComm (verbitskyGen 0) (verbitskyGen 2) x s = 0 ∧
    opComm (verbitskyGen 0) (verbitskyGen 3) x s = verbitskyGen 6 x s ∧
    opComm (verbitskyGen 0) (verbitskyGen 4) x s = verbitskyGen 7 x s ∧
    opComm (verbitskyGen 0) (verbitskyGen 5) x s = -verbitskyGen 9 x s ∧
    opComm (verbitskyGen 0) (verbitskyGen 6) x s = -(2 * verbitskyGen 0 x s) ∧
    opComm (verbitskyGen 0) (verbitskyGen 7) x s = 2 * verbitskyGen 1 x s ∧
    opComm (verbitskyGen 0) (verbitskyGen 8) x s = 0 ∧
    opComm (verbitskyGen 0) (verbitskyGen 9) x s = -(2 * verbitskyGen 2 x s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [verbitskyGen, opComm]
    simp only [hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq, hkLamJ_eq, hkLamK_eq, hkH_eq,
      hkKIJ_eq, hkKJK_eq, hkKKI_eq]
    revert s
    refine fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
        hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval];
       try simp [two_mul, sub_eq_add_neg, add_left_comm, add_comm])

private lemma verbitsky_row1 {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) :
    opComm (verbitskyGen 1) (verbitskyGen 2) x s = 0 ∧
    opComm (verbitskyGen 1) (verbitskyGen 3) x s = -verbitskyGen 7 x s ∧
    opComm (verbitskyGen 1) (verbitskyGen 4) x s = verbitskyGen 6 x s ∧
    opComm (verbitskyGen 1) (verbitskyGen 5) x s = verbitskyGen 8 x s ∧
    opComm (verbitskyGen 1) (verbitskyGen 6) x s = -(2 * verbitskyGen 1 x s) ∧
    opComm (verbitskyGen 1) (verbitskyGen 7) x s = -(2 * verbitskyGen 0 x s) ∧
    opComm (verbitskyGen 1) (verbitskyGen 8) x s = 2 * verbitskyGen 2 x s ∧
    opComm (verbitskyGen 1) (verbitskyGen 9) x s = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [verbitskyGen, opComm]
    simp only [hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq, hkLamJ_eq, hkLamK_eq, hkH_eq,
      hkKIJ_eq, hkKJK_eq, hkKKI_eq]
    revert s
    refine fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
        hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval];
       try simp [two_mul, sub_eq_add_neg, add_left_comm, add_comm])

private lemma verbitsky_row2 {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) :
    opComm (verbitskyGen 2) (verbitskyGen 3) x s = verbitskyGen 9 x s ∧
    opComm (verbitskyGen 2) (verbitskyGen 4) x s = -verbitskyGen 8 x s ∧
    opComm (verbitskyGen 2) (verbitskyGen 5) x s = verbitskyGen 6 x s ∧
    opComm (verbitskyGen 2) (verbitskyGen 6) x s = -(2 * verbitskyGen 2 x s) ∧
    opComm (verbitskyGen 2) (verbitskyGen 7) x s = 0 ∧
    opComm (verbitskyGen 2) (verbitskyGen 8) x s = -(2 * verbitskyGen 1 x s) ∧
    opComm (verbitskyGen 2) (verbitskyGen 9) x s = 2 * verbitskyGen 0 x s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [verbitskyGen, opComm]
    simp only [hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq, hkLamJ_eq, hkLamK_eq, hkH_eq,
      hkKIJ_eq, hkKJK_eq, hkKKI_eq]
    revert s
    refine fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
        hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval];
       try simp [two_mul, sub_eq_add_neg, add_left_comm, add_comm])

private lemma verbitsky_row34 {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) :
    opComm (verbitskyGen 3) (verbitskyGen 4) x s = 0 ∧
    opComm (verbitskyGen 3) (verbitskyGen 5) x s = 0 ∧
    opComm (verbitskyGen 3) (verbitskyGen 6) x s = 2 * verbitskyGen 3 x s ∧
    opComm (verbitskyGen 3) (verbitskyGen 7) x s = 2 * verbitskyGen 4 x s ∧
    opComm (verbitskyGen 3) (verbitskyGen 8) x s = 0 ∧
    opComm (verbitskyGen 3) (verbitskyGen 9) x s = -(2 * verbitskyGen 5 x s) ∧
    opComm (verbitskyGen 4) (verbitskyGen 5) x s = 0 ∧
    opComm (verbitskyGen 4) (verbitskyGen 6) x s = 2 * verbitskyGen 4 x s ∧
    opComm (verbitskyGen 4) (verbitskyGen 7) x s = -(2 * verbitskyGen 3 x s) ∧
    opComm (verbitskyGen 4) (verbitskyGen 8) x s = 2 * verbitskyGen 5 x s ∧
    opComm (verbitskyGen 4) (verbitskyGen 9) x s = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [verbitskyGen, opComm]
    simp only [hkLamI_eq, hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq]
    revert s
    refine fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp [hkLamI_eval, hkLamJ_eval, hkLamK_eval, hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval];
       try simp [two_mul, sub_eq_add_neg, add_left_comm, add_comm])

private lemma verbitsky_row5678 {R : Type*} [CommRing R] (x : Fin 16 → R) (s : Fin 16) :
    opComm (verbitskyGen 5) (verbitskyGen 6) x s = 2 * verbitskyGen 5 x s ∧
    opComm (verbitskyGen 5) (verbitskyGen 7) x s = 0 ∧
    opComm (verbitskyGen 5) (verbitskyGen 8) x s = -(2 * verbitskyGen 4 x s) ∧
    opComm (verbitskyGen 5) (verbitskyGen 9) x s = 2 * verbitskyGen 3 x s ∧
    opComm (verbitskyGen 6) (verbitskyGen 7) x s = 0 ∧
    opComm (verbitskyGen 6) (verbitskyGen 8) x s = 0 ∧
    opComm (verbitskyGen 6) (verbitskyGen 9) x s = 0 ∧
    opComm (verbitskyGen 7) (verbitskyGen 8) x s = -(2 * verbitskyGen 9 x s) ∧
    opComm (verbitskyGen 7) (verbitskyGen 9) x s = 2 * verbitskyGen 8 x s ∧
    opComm (verbitskyGen 8) (verbitskyGen 9) x s = -(2 * verbitskyGen 7 x s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [verbitskyGen, opComm]
    simp only [hkLamI_eq, hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq]
    revert s
    refine fin16_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp [hkLamI_eval, hkLamJ_eval, hkLamK_eval, hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval];
       try simp [two_mul, sub_eq_add_neg, add_left_comm, add_comm])

private lemma verbitskyLin_bracket {R : Type*} [CommRing R] (u v : Fin 10 → R) :
    verbitskyLin (so41Bracket u v) = opComm (verbitskyLin u) (verbitskyLin v) := by
  funext x s
  have hbilin : opComm (verbitskyLin u) (verbitskyLin v) x s =
      ∑ i : Fin 10, ∑ j : Fin 10, u i * v j * opComm (verbitskyGen i) (verbitskyGen j) x s := by
    change ∑ i : Fin 10, u i * verbitskyGen i (fun t => ∑ j : Fin 10, v j * verbitskyGen j x t) s -
      ∑ j : Fin 10, v j * verbitskyGen j (fun t => ∑ i : Fin 10, u i * verbitskyGen i x t) s = _
    have h1 : ∑ i : Fin 10, u i * verbitskyGen i (fun t => ∑ j : Fin 10, v j * verbitskyGen j x t) s =
        ∑ i : Fin 10, ∑ j : Fin 10, u i * v j * verbitskyGen i (verbitskyGen j x) s := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [verbitskyGen_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [verbitskyGen_smul, mul_assoc]
    have h2 : ∑ j : Fin 10, v j * verbitskyGen j (fun t => ∑ i : Fin 10, u i * verbitskyGen i x t) s =
        ∑ i : Fin 10, ∑ j : Fin 10, u i * v j * verbitskyGen j (verbitskyGen i x) s := by
      have h2' : ∑ j : Fin 10, v j * verbitskyGen j (fun t => ∑ i : Fin 10, u i * verbitskyGen i x t) s =
          ∑ j : Fin 10, ∑ i : Fin 10, u i * v j * verbitskyGen j (verbitskyGen i x) s := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [verbitskyGen_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [verbitskyGen_smul, mul_left_comm (v j) (u i), mul_assoc]
      rw [h2', Finset.sum_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [← mul_sub]; rfl
  rw [hbilin]
  obtain ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09⟩ := verbitsky_row0 x s
  obtain ⟨h12, h13, h14, h15, h16, h17, h18, h19⟩ := verbitsky_row1 x s
  obtain ⟨h23, h24, h25, h26, h27, h28, h29⟩ := verbitsky_row2 x s
  obtain ⟨h34, h35, h36, h37, h38, h39, h45, h46, h47, h48, h49⟩ := verbitsky_row34 x s
  obtain ⟨h56, h57, h58, h59, h67, h68, h69, h78, h79, h89⟩ := verbitsky_row5678 x s
  exact so41_bilinear_eq (fun k => verbitskyGen k x s)
    (fun i j => opComm (verbitskyGen i) (verbitskyGen j) x s)
    (fun i j => congrFun (congrFun (opComm_skew (verbitskyGen i) (verbitskyGen j)) x) s)
    (fun i => sub_self _)
    h01 h02 h03 h04 h05 h06 h07 h08 h09
    h12 h13 h14 h15 h16 h17 h18 h19
    h23 h24 h25 h26 h27 h28 h29
    h34 h35 h36 h37 h38 h39
    h45 h46 h47 h48 h49
    h56 h57 h58 h59
    h67 h68 h69
    h78 h79 h89 u v

private lemma verbitsky_faithful {R : Type*} [CommRing R] (v : Fin 10 → R)
    (h : verbitskyLin v = 0) : v = 0 := by
  have hev : ∀ (r c : Fin 16), verbitskyLin v (fun s => if s = c then 1 else 0) r = 0 :=
    fun r c => congrFun (congrFun h (fun s => if s = c then 1 else 0)) r
  refine funext (fin10_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · have := hev 3 0
    simp only [verbitskyLin, sum_fin10, verbitskyGen, hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq,
      hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq] at this
    simpa [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
      hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval] using this
  · have := hev 5 0
    simp only [verbitskyLin, sum_fin10, verbitskyGen, hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq,
      hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq] at this
    simpa [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
      hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval] using this
  · have := hev 6 0
    simp only [verbitskyLin, sum_fin10, verbitskyGen, hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq,
      hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq] at this
    simpa [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
      hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval] using this
  · have := hev 0 3
    simp only [verbitskyLin, sum_fin10, verbitskyGen, hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq,
      hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq] at this
    simpa [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
      hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval] using this
  · have := hev 0 5
    simp only [verbitskyLin, sum_fin10, verbitskyGen, hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq,
      hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq] at this
    simpa [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
      hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval] using this
  · have := hev 0 6
    simp only [verbitskyLin, sum_fin10, verbitskyGen, hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq,
      hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq] at this
    simpa [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
      hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval] using this
  · have := hev 1 1
    simp only [verbitskyLin, sum_fin10, verbitskyGen, hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq,
      hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq] at this
    simpa [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
      hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval] using this
  · have := hev 1 8
    simp only [verbitskyLin, sum_fin10, verbitskyGen, hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq,
      hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq] at this
    simpa [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
      hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval] using this
  · have := hev 1 2
    simp only [verbitskyLin, sum_fin10, verbitskyGen, hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq,
      hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq] at this
    simpa [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
      hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval] using this
  · have := hev 1 4
    simp only [verbitskyLin, sum_fin10, verbitskyGen, hkLI_eq, hkLJ_eq, hkLK_eq, hkLamI_eq,
      hkLamJ_eq, hkLamK_eq, hkH_eq, hkKIJ_eq, hkKJK_eq, hkKKI_eq] at this
    simpa [hkLI_eval, hkLJ_eval, hkLK_eval, hkLamI_eval, hkLamJ_eval, hkLamK_eval,
      hkH_eval, hkKIJ_eval, hkKJK_eval, hkKKI_eval] using this

end OMA.S_mo_331858

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_331858.main := by
  open OMA.S_mo_331858 in
  refine ⟨?_, ?_, ?_⟩
  · intro R _
    exact ⟨kahler_sl2_H_L, kahler_sl2_H_Lam, kahler_sl2_L_Lam, kahler_faithful⟩
  · intro R _
    exact ⟨hkWedge_anticomm, so41Lin_is_so,
      fun u v => ⟨so41Lin_bracket u v, verbitskyLin_bracket u v⟩, verbitsky_faithful⟩
  · intro R _
    refine ⟨fun p q A1 A2 B1 B2 => ⟨kronLeft_kronRight_comm A1 B1, kronSum_comm A1 A2 B1 B2⟩, ?_⟩
    intro m
    refine ⟨fun a => ⟨?_, ?_, llv_H_L m a, llv_H_Lam m a, llv_L_Lam_diag m a⟩, ?_,
      fun a b => ⟨?_, llv_L_L m a b, llv_Lam_Lam m a b, llv_H_K m a b,
        llv_L_Lam_off m a b, fun c => ⟨llv_K_L m a b c, llv_K_Lam m a b c⟩⟩⟩
    · exact is_so_sub (boostMat_is_so m ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
        (rotMat_is_so m ⟨a.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt a.isLt)⟩
          ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
          (Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)) (Nat.ne_of_lt (Nat.lt_succ_self m)))
    · exact is_so_add (boostMat_is_so m ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
        (rotMat_is_so m ⟨a.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt a.isLt)⟩
          ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
          (Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)) (Nat.ne_of_lt (Nat.lt_succ_self m)))
    · exact is_so_smul 2 (boostMat_is_so m ⟨m, Nat.lt_succ_self m⟩)
    · exact is_so_smul 2 (rotMat_is_so m
        ⟨a.val, Nat.lt_trans a.isLt (Nat.lt_add_of_pos_right (by decide))⟩
        ⟨b.val, Nat.lt_trans b.isLt (Nat.lt_add_of_pos_right (by decide))⟩
        (Nat.ne_of_lt (Nat.lt_succ_of_lt a.isLt)) (Nat.ne_of_lt (Nat.lt_succ_of_lt b.isLt)))
