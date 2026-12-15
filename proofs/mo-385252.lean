import OMAStatements.S_mo_385252

/-!
# Complete First-Principles Proof of MathOverflow 385252
(Irreducible Representations of `U(n)` as Subgroups of `U(d)`)

Single-leaf import (`OMAStatements.S_mo_385252`, which imports only `Mathlib.Data.Complex.Basic`).
-/

namespace OMA.P_mo_385252

open OMA.S_mo_385252

/-! ### Section 1: Complex Finite Sums, Matrix Algebra & Concrete Unitary Matrices -/

private theorem csum_congr {n : Nat} {f g : Fin n → ℂ} (h : ∀ i : Fin n, f i = g i) :
    csum n f = csum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [csum]
    rw [ih (fun i => h _), h]

private theorem csum_zero {n : Nat} (f : Fin n → ℂ) (hf : ∀ i : Fin n, f i = 0) :
    csum n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [csum]
    rw [ih _ (fun i => hf _), hf, add_zero]

private theorem csum_add {n : Nat} (f g : Fin n → ℂ) :
    csum n (fun i => f i + g i) = csum n f + csum n g := by
  induction n with
  | zero => simp [csum]
  | succ m ih =>
    dsimp [csum]
    rw [ih]
    exact add_add_add_comm _ _ _ _

private theorem csum_sub {n : Nat} (f g : Fin n → ℂ) :
    csum n (fun i => f i - g i) = csum n f - csum n g := by
  induction n with
  | zero => simp [csum]
  | succ m ih =>
    dsimp [csum]
    rw [ih]
    simp only [sub_eq_add_neg, neg_add]
    exact add_add_add_comm _ _ _ _

private theorem csum_mul_left {n : Nat} (c : ℂ) (f : Fin n → ℂ) :
    csum n (fun i => c * f i) = c * csum n f := by
  induction n with
  | zero => simp [csum]
  | succ m ih =>
    dsimp [csum]
    rw [ih, mul_add]

private theorem csum_mul_right {n : Nat} (f : Fin n → ℂ) (c : ℂ) :
    csum n (fun i => f i * c) = csum n f * c := by
  induction n with
  | zero => simp [csum]
  | succ m ih =>
    dsimp [csum]
    rw [ih, add_mul]

private theorem csum_swap {m n : Nat} (f : Fin m → Fin n → ℂ) :
    csum m (fun i => csum n (fun j => f i j)) = csum n (fun j => csum m (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp [csum]
    exact (csum_zero _ (fun _ => rfl)).symm
  | succ m' ih =>
    dsimp [csum]
    rw [ih, ← csum_add]

private theorem csum_single : ∀ {n : Nat} (a : Fin n) (c : ℂ),
    csum n (fun i => if i = a then c else 0) = c := by
  intro n
  induction n with
  | zero => intro a _; exact Fin.elim0 a
  | succ m ih =>
    intro a c
    dsimp [csum]
    by_cases ham : a.val = m
    · have haeq : a = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext ham
      have h0 : csum m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a then c else 0) = 0 := by
        apply csum_zero; intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ a :=
          fun h => Nat.ne_of_lt i.isLt ((congrArg (Fin.val (n := m + 1)) h).trans ham)
        simp [hne]
      rw [h0, zero_add, haeq]; simp
    · have halt : a.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) ham
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ a :=
        fun h => ham (congrArg (Fin.val (n := m + 1)) h).symm
      have hsub : csum m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a then c else 0) =
                  csum m (fun i => if i = ⟨a.val, halt⟩ then c else 0) := by
        apply csum_congr; intro i
        by_cases hia : i = ⟨a.val, halt⟩
        · subst hia; simp
        · have hne' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ a :=
            fun h => hia (Fin.ext (congrArg (Fin.val (n := m + 1)) h))
          simp [hia, hne']
      rw [hsub, ih ⟨a.val, halt⟩ c]; simp [hne]

private theorem csum_single_symm {n : Nat} (a : Fin n) (c : ℂ) :
    csum n (fun i => if a = i then c else 0) = c := by
  have h : csum n (fun i => if a = i then c else 0) =
           csum n (fun i => if i = a then c else 0) :=
    csum_congr (fun i => by
      by_cases h : i = a
      · subst h; simp
      · simp [h, Ne.symm h])
  rw [h, csum_single]

private theorem csum_ite_eq {n : Nat} (a : Fin n) (f : Fin n → ℂ) :
    csum n (fun k => if k = a then f k else 0) = f a := by
  have h : csum n (fun k => if k = a then f k else 0) =
           csum n (fun k => if k = a then f a else 0) :=
    csum_congr (fun k => by by_cases hk : k = a <;> simp [hk])
  rw [h, csum_single]

private theorem csum_ite_eq' {n : Nat} (a : Fin n) (f : Fin n → ℂ) :
    csum n (fun k => if a = k then f k else 0) = f a := by
  have h : csum n (fun k => if a = k then f k else 0) =
           csum n (fun k => if k = a then f a else 0) :=
    csum_congr (fun k => by
      by_cases hk : k = a
      · subst hk; simp
      · simp [hk, Ne.symm hk])
  rw [h, csum_single]

private theorem csum_star {n : Nat} (f : Fin n → ℂ) :
    starRingEnd ℂ (csum n f) = csum n (fun i => starRingEnd ℂ (f i)) := by
  induction n with
  | zero => exact map_zero (starRingEnd ℂ)
  | succ m ih =>
    dsimp [csum]
    rw [map_add, ih]

private theorem cmatMul_assoc {n : Nat} (A B C : CMat n) :
    cmatMul (cmatMul A B) C = cmatMul A (cmatMul B C) := by
  funext i j
  dsimp [cmatMul]
  calc
    csum n (fun k => csum n (fun l => A i l * B l k) * C k j)
      = csum n (fun k => csum n (fun l => A i l * B l k * C k j)) :=
        csum_congr (fun k => (csum_mul_right _ _).symm)
    _ = csum n (fun l => csum n (fun k => A i l * B l k * C k j)) := csum_swap _
    _ = csum n (fun l => csum n (fun k => A i l * (B l k * C k j))) :=
        csum_congr (fun l => csum_congr (fun k => mul_assoc _ _ _))
    _ = csum n (fun l => A i l * csum n (fun k => B l k * C k j)) :=
        csum_congr (fun l => csum_mul_left _ _)

private theorem cmatOne_mul {n : Nat} (A : CMat n) : cmatMul (cmatOne n) A = A := by
  funext i j
  dsimp [cmatMul, cmatOne]
  trans (csum n (fun k => if i = k then A k j else 0))
  · exact csum_congr (fun k => by by_cases h : i = k <;> simp [h])
  · exact csum_ite_eq' i (fun k => A k j)

private theorem cmatMul_one {n : Nat} (A : CMat n) : cmatMul A (cmatOne n) = A := by
  funext i j
  dsimp [cmatMul, cmatOne]
  trans (csum n (fun k => if k = j then A i k else 0))
  · exact csum_congr (fun k => by by_cases h : k = j <;> simp [h])
  · exact csum_ite_eq j (fun k => A i k)

private theorem cmatScalar_mul {n : Nat} (z : ℂ) (A : CMat n) :
    cmatMul (cmatScalar n z) A = fun i j => z * A i j := by
  funext i j
  dsimp [cmatMul, cmatScalar]
  trans (csum n (fun k => if i = k then z * A k j else 0))
  · exact csum_congr (fun k => by by_cases h : i = k <;> simp [h])
  · exact csum_ite_eq' i (fun k => z * A k j)

private theorem cmatMul_scalar {n : Nat} (A : CMat n) (z : ℂ) :
    cmatMul A (cmatScalar n z) = fun i j => A i j * z := by
  funext i j
  dsimp [cmatMul, cmatScalar]
  trans (csum n (fun k => if k = j then A i k * z else 0))
  · exact csum_congr (fun k => by by_cases h : k = j <;> simp [h])
  · exact csum_ite_eq j (fun k => A i k * z)

private theorem cmatAdjoint_one (n : Nat) : cmatAdjoint (cmatOne n) = cmatOne n := by
  funext i j
  dsimp [cmatAdjoint, cmatOne]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h; simp [h, h']

private theorem cmatAdjoint_adjoint {n : Nat} (A : CMat n) :
    cmatAdjoint (cmatAdjoint A) = A := by
  funext i j
  dsimp [cmatAdjoint]
  exact star_star (A i j)

private theorem cmatAdjoint_mul {n : Nat} (A B : CMat n) :
    cmatAdjoint (cmatMul A B) = cmatMul (cmatAdjoint B) (cmatAdjoint A) := by
  funext i j
  dsimp [cmatAdjoint, cmatMul]
  rw [csum_star]
  apply csum_congr; intro k
  rw [map_mul, mul_comm]

private theorem cmatTranspose_mul {n : Nat} (A B : CMat n) :
    cmatTranspose (cmatMul A B) = cmatMul (cmatTranspose B) (cmatTranspose A) := by
  funext i j
  dsimp [cmatTranspose, cmatMul]
  apply csum_congr; intro k
  exact mul_comm _ _

private theorem cmatTranspose_one (n : Nat) : cmatTranspose (cmatOne n) = cmatOne n := by
  funext i j
  dsimp [cmatTranspose, cmatOne]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h; simp [h, h']

private theorem cmatAdjoint_transpose {n : Nat} (A : CMat n) :
    cmatAdjoint (cmatTranspose A) = cmatTranspose (cmatAdjoint A) := rfl

private theorem cmatMul_smul_left {n : Nat} (z : ℂ) (A B : CMat n) :
    cmatMul (fun i j => z * A i j) B = fun i j => z * cmatMul A B i j := by
  funext i j
  dsimp [cmatMul]
  rw [← csum_mul_left]
  exact csum_congr (fun k => mul_assoc _ _ _)

private theorem cmatMul_smul_right {n : Nat} (z : ℂ) (A B : CMat n) :
    cmatMul A (fun i j => z * B i j) = fun i j => z * cmatMul A B i j := by
  funext i j
  dsimp [cmatMul]
  rw [← csum_mul_left]
  exact csum_congr (fun k => by rw [mul_left_comm])

private theorem normSq_eq_one_iff (z : ℂ) :
    starRingEnd ℂ z * z = 1 ↔ Complex.normSq z = 1 := by
  have hcm : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
    apply Complex.ext
    · simp [Complex.normSq]
    · simp; ring
  rw [hcm]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simpa using hre
  · intro h
    rw [h]; simp

private def uGrpOne (n : Nat) : UnitaryGrp n where
  mat := cmatOne n
  adj_mul := by rw [cmatAdjoint_one, cmatOne_mul]
  mul_adj := by rw [cmatAdjoint_one, cmatOne_mul]

private def uGrpMul {n : Nat} (A B : UnitaryGrp n) : UnitaryGrp n where
  mat := cmatMul A.mat B.mat
  adj_mul := by
    rw [cmatAdjoint_mul, cmatMul_assoc, ← cmatMul_assoc (cmatAdjoint A.mat),
        A.adj_mul, cmatOne_mul, B.adj_mul]
  mul_adj := by
    rw [cmatAdjoint_mul, cmatMul_assoc, ← cmatMul_assoc B.mat,
        B.mul_adj, cmatOne_mul, A.mul_adj]

private def uGrpInv {n : Nat} (A : UnitaryGrp n) : UnitaryGrp n where
  mat := cmatAdjoint A.mat
  adj_mul := by rw [cmatAdjoint_adjoint, A.mul_adj]
  mul_adj := by rw [cmatAdjoint_adjoint, A.adj_mul]

private def uGrpTranspose {n : Nat} (A : UnitaryGrp n) : UnitaryGrp n where
  mat := cmatTranspose A.mat
  adj_mul := by
    rw [cmatAdjoint_transpose, ← cmatTranspose_mul, A.mul_adj, cmatTranspose_one]
  mul_adj := by
    rw [cmatAdjoint_transpose, ← cmatTranspose_mul, A.adj_mul, cmatTranspose_one]

/-- Diagonal unitary matrix with `-1` in slot `k` and `+1` elsewhere. -/
private def uDiagSign (n : Nat) (k : Fin n) : UnitaryGrp n where
  mat i j := if i = j then (if i = k then -1 else 1) else 0
  adj_mul := by
    funext i j
    dsimp [cmatMul, cmatAdjoint, cmatOne]
    trans (csum n (fun l => if l = i then (if i = j then (1 : ℂ) else 0) else 0))
    · apply csum_congr; intro l
      by_cases hli : l = i
      · subst hli
        by_cases hij : l = j
        · subst hij; by_cases hlk : l = k <;> simp [hlk]
        · simp [hij]
      · simp [hli]
    · exact csum_single i _
  mul_adj := by
    funext i j
    dsimp [cmatMul, cmatAdjoint, cmatOne]
    trans (csum n (fun l => if i = l then (if i = j then (1 : ℂ) else 0) else 0))
    · apply csum_congr; intro l
      by_cases hil : i = l
      · subst hil
        by_cases hij : i = j
        · subst hij; by_cases hik : i = k <;> simp [hik]
        · simp [hij, Ne.symm hij]
      · simp [hil]
    · exact csum_single_symm i _

/-- Permutation unitary matrix swapping indices `a` and `b`. -/
private def swapIdx {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem swapIdx_invol {n : Nat} (a b x : Fin n) : swapIdx a b (swapIdx a b x) = x := by
  dsimp [swapIdx]
  by_cases h1 : x = a
  · subst h1; by_cases h2 : b = x <;> simp [h2]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem swapIdx_eq_iff {n : Nat} (a b x y : Fin n) :
    swapIdx a b x = y ↔ x = swapIdx a b y := by
  constructor
  · intro h; rw [← h, swapIdx_invol]
  · intro h; rw [h, swapIdx_invol]

private theorem swapIdx_left {n : Nat} (a b : Fin n) : swapIdx a b a = b := by
  dsimp only [swapIdx]; rw [if_pos rfl]

private theorem swapIdx_ne {n : Nat} {a b x : Fin n} (h1 : x ≠ a) (h2 : x ≠ b) :
    swapIdx a b x = x := by
  dsimp only [swapIdx]; rw [if_neg h1, if_neg h2]

private def uSwap (n : Nat) (a b : Fin n) : UnitaryGrp n where
  mat i j := if i = swapIdx a b j then 1 else 0
  adj_mul := by
    funext i j
    dsimp [cmatMul, cmatAdjoint, cmatOne]
    trans (csum n (fun l => if l = swapIdx a b i then (if i = j then (1 : ℂ) else 0) else 0))
    · apply csum_congr; intro l
      by_cases h : l = swapIdx a b i
      · subst h
        have heq : (swapIdx a b i = swapIdx a b j) ↔ (i = j) := by
          rw [swapIdx_eq_iff, swapIdx_invol]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : swapIdx a b i ≠ swapIdx a b j := fun hc => hij (heq.1 hc)
          simp [hij, hne]
      · simp [h]
    · exact csum_single (swapIdx a b i) _
  mul_adj := by
    funext i j
    dsimp [cmatMul, cmatAdjoint, cmatOne]
    trans (csum n (fun l => if l = swapIdx a b i then (if i = j then (1 : ℂ) else 0) else 0))
    · apply csum_congr; intro l
      by_cases h : l = swapIdx a b i
      · subst h
        have h1 : i = swapIdx a b (swapIdx a b i) := (swapIdx_invol a b i).symm
        have heq : (j = swapIdx a b (swapIdx a b i)) ↔ (i = j) := by
          rw [swapIdx_invol, eq_comm]
        by_cases hij : i = j
        · subst hij; rw [if_pos h1, if_pos rfl]; simp
        · have hne : j ≠ swapIdx a b (swapIdx a b i) := fun hc => hij (heq.1 hc)
          rw [if_pos h1, if_neg hne, if_neg hij]; simp
      · have h' : i ≠ swapIdx a b l := fun hc => h ((swapIdx_eq_iff a b l i).1 hc.symm)
        simp [h, h']
    · exact csum_single (swapIdx a b i) _

/-- Diagonal unitary matrix with `Complex.I` in slot `k` and `+1` elsewhere. -/
private def uDiagI (n : Nat) (k : Fin n) : UnitaryGrp n where
  mat i j := if i = j then (if i = k then Complex.I else 1) else 0
  adj_mul := by
    funext i j
    dsimp [cmatMul, cmatAdjoint, cmatOne]
    trans (csum n (fun l => if l = i then (if i = j then (1 : ℂ) else 0) else 0))
    · apply csum_congr; intro l
      by_cases hli : l = i
      · subst hli
        by_cases hij : l = j
        · subst hij; by_cases hlk : l = k <;> simp [hlk]
        · simp [hij]
      · simp [hli]
    · exact csum_single i _
  mul_adj := by
    funext i j
    dsimp [cmatMul, cmatAdjoint, cmatOne]
    trans (csum n (fun l => if i = l then (if i = j then (1 : ℂ) else 0) else 0))
    · apply csum_congr; intro l
      by_cases hil : i = l
      · subst hil
        by_cases hij : i = j
        · subst hij; by_cases hik : i = k <;> simp [hik]
        · simp [hij, Ne.symm hij]
      · simp [hil]
    · exact csum_single_symm i _

/-! ### Section 2: Part 1 — Center of `U(d)`, Schur Centralizer & Coset Space `U(d)/R_{n,d}` -/

private theorem part1a_center_unitary :
    ∀ (d : Nat), 1 ≤ d → ∀ A : UnitaryGrp d, InCenter A ↔ IsScalarUnitary A := by
  intro d hd A
  constructor
  · intro hcent
    -- Step 1: A.mat is diagonal (commuting with uDiagSign d i)
    have hdiag : ∀ i j : Fin d, i ≠ j → A.mat i j = 0 := by
      intro i j hij
      have hcomm := congrFun (congrFun (hcent (uDiagSign d i)) i) j
      dsimp [cmatMul, uDiagSign] at hcomm
      have hL : csum d (fun k => A.mat i k * (if k = j then (if k = i then (-1 : ℂ) else 1) else 0)) =
                A.mat i j := by
        trans (csum d (fun k => if k = j then A.mat i j else 0))
        · exact csum_congr (fun k => by by_cases h : k = j <;> simp [h, hij.symm])
        · exact csum_single j (A.mat i j)
      have hR : csum d (fun k => (if i = k then (if i = i then (-1 : ℂ) else 1) else 0) * A.mat k j) =
                -A.mat i j := by
        trans (csum d (fun k => if i = k then -A.mat i j else 0))
        · exact csum_congr (fun k => by by_cases h : i = k <;> simp [h])
        · exact csum_single_symm i (-A.mat i j)
      rw [hL, hR] at hcomm
      have h2 : A.mat i j + A.mat i j = 0 := by
        calc A.mat i j + A.mat i j = A.mat i j + (-A.mat i j) := by rw [← hcomm]
          _ = 0 := add_neg_cancel _
      have h2' : (2 : ℂ) * A.mat i j = 0 := by rw [two_mul]; exact h2
      rcases mul_eq_zero.1 h2' with h20 | h0
      · exact False.elim ((by norm_num : (2 : ℂ) ≠ 0) h20)
      · exact h0
    -- Step 2: All diagonal entries of A.mat are equal (commuting with uSwap d i j)
    have hconst : ∀ i j : Fin d, A.mat i i = A.mat j j := by
      intro i j
      have hcomm := congrFun (congrFun (hcent (uSwap d i j)) i) j
      dsimp [cmatMul, uSwap] at hcomm
      have hL : csum d (fun k => A.mat i k * (if k = swapIdx i j j then (1 : ℂ) else 0)) =
                A.mat i i := by
        have hsw : swapIdx i j j = i := by dsimp [swapIdx]; by_cases h : j = i <;> simp [h]
        trans (csum d (fun k => if k = i then A.mat i i else 0))
        · exact csum_congr (fun k => by rw [hsw]; by_cases h : k = i <;> simp [h])
        · exact csum_single i (A.mat i i)
      have hR : csum d (fun k => (if i = swapIdx i j k then (1 : ℂ) else 0) * A.mat k j) =
                A.mat j j := by
        have hsw : swapIdx i j i = j := by dsimp [swapIdx]; simp
        trans (csum d (fun k => if k = j then A.mat j j else 0))
        · apply csum_congr; intro k
          have hiff : i = swapIdx i j k ↔ k = j := by
            rw [eq_comm, swapIdx_eq_iff, hsw]
          by_cases h : k = j
          · subst h
            have h1 : i = swapIdx i k k := hiff.2 rfl
            rw [if_pos h1, if_pos rfl, one_mul]
          · have h1 : i ≠ swapIdx i j k := fun hc => h (hiff.1 hc)
            rw [if_neg h1, if_neg h, zero_mul]
        · exact csum_single j (A.mat j j)
      rw [hL, hR] at hcomm
      exact hcomm
    let z0 : Fin d := ⟨0, hd⟩
    refine ⟨A.mat z0 z0, ?_, ?_⟩
    · have hunit := congrFun (congrFun A.adj_mul z0) z0
      dsimp [cmatMul, cmatAdjoint, cmatOne] at hunit
      have hsum : csum d (fun k => starRingEnd ℂ (A.mat k z0) * A.mat k z0) =
                  csum d (fun k => if k = z0 then starRingEnd ℂ (A.mat z0 z0) * A.mat z0 z0 else 0) :=
        csum_congr (fun k => by
          by_cases h : k = z0
          · subst h; simp
          · simp [h, hdiag k z0 h])
      rw [hsum, csum_single z0] at hunit
      exact (normSq_eq_one_iff _).1 hunit
    · funext i j
      dsimp [cmatScalar]
      by_cases hij : i = j
      · subst hij; simp [hconst i z0]
      · simp [hij, hdiag i j hij]
  · rintro ⟨z, _, hz⟩ B
    rw [hz, cmatScalar_mul, cmatMul_scalar]
    funext i j; exact mul_comm _ _

private theorem rep_map_one {n d : Nat} (ρ : UnitaryRep n d) :
    (ρ.toFun (uGrpOne n)).mat = cmatOne d := by
  have hmul : cmatMul (ρ.toFun (uGrpOne n)).mat (ρ.toFun (uGrpOne n)).mat =
              (ρ.toFun (uGrpOne n)).mat :=
    ρ.map_mul (uGrpOne n) (uGrpOne n) (uGrpOne n) (cmatOne_mul (cmatOne n))
  have h1 := congrArg (cmatMul (cmatAdjoint (ρ.toFun (uGrpOne n)).mat)) hmul
  rw [← cmatMul_assoc, (ρ.toFun (uGrpOne n)).adj_mul, cmatOne_mul] at h1
  exact h1

private theorem rep_map_inv {n d : Nat} (ρ : UnitaryRep n d) (U : UnitaryGrp n) :
    (ρ.toFun (uGrpInv U)).mat = cmatAdjoint (ρ.toFun U).mat := by
  have hmul : cmatMul (ρ.toFun (uGrpInv U)).mat (ρ.toFun U).mat = cmatOne d := by
    have h := ρ.map_mul (uGrpInv U) U (uGrpOne n) U.adj_mul
    rw [rep_map_one] at h; exact h
  have h1 := congrArg (fun M => cmatMul M (cmatAdjoint (ρ.toFun U).mat)) hmul
  rw [cmatMul_assoc, (ρ.toFun U).mul_adj, cmatMul_one, cmatOne_mul] at h1
  exact h1

private theorem part1b_schur_centralizer_and_coset :
    ∀ (n d : Nat) (ρ : UnitaryRep n d), 1 ≤ d → HasScalarCommutant ρ →
      (∀ g : UnitaryGrp d, InCentralizer ρ g ↔ IsScalarUnitary g) ∧
      (∀ A : UnitaryGrp n, InCenter A → IsScalarUnitary (ρ.toFun A)) ∧
      (∀ g : UnitaryGrp d, SameCoset ρ g g) ∧
      (∀ g₁ g₂ : UnitaryGrp d, SameCoset ρ g₁ g₂ → SameCoset ρ g₂ g₁) ∧
      (∀ g₁ g₂ g₃ : UnitaryGrp d, SameCoset ρ g₁ g₂ → SameCoset ρ g₂ g₃ → SameCoset ρ g₁ g₃) ∧
      (∀ g : UnitaryGrp d,
        (∃ I : UnitaryGrp d, I.mat = cmatOne d ∧ SameCoset ρ I g) ↔ InImage ρ g) := by
  intro n d ρ hd hschur
  have hcent_iff : ∀ g : UnitaryGrp d, InCentralizer ρ g ↔ IsScalarUnitary g := by
    intro g
    constructor
    · intro hcent
      rcases hschur g.mat hcent with ⟨z, hz⟩
      refine ⟨z, ?_, hz⟩
      have hunit := congrFun (congrFun g.adj_mul ⟨0, hd⟩) ⟨0, hd⟩
      rw [hz] at hunit
      dsimp [cmatMul, cmatAdjoint, cmatScalar, cmatOne] at hunit
      have hsum : csum d (fun k => starRingEnd ℂ (if k = ⟨0, hd⟩ then z else 0) * (if k = ⟨0, hd⟩ then z else 0)) =
                  csum d (fun k => if k = ⟨0, hd⟩ then starRingEnd ℂ z * z else 0) :=
        csum_congr (fun k => by
          by_cases h : k = ⟨0, hd⟩
          · subst h; simp
          · simp [h])
      rw [hsum, csum_single ⟨0, hd⟩] at hunit
      exact (normSq_eq_one_iff z).1 hunit
    · rintro ⟨z, _, hz⟩ U
      rw [hz, cmatScalar_mul, cmatMul_scalar]
      funext i j; exact mul_comm _ _
  refine ⟨hcent_iff, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    apply (hcent_iff (ρ.toFun A)).1
    intro B
    have h1 := ρ.map_mul A B (uGrpMul A B) rfl
    have h2 := ρ.map_mul B A (uGrpMul A B) (hA B).symm
    exact h1.trans h2.symm
  · intro g
    exact ⟨uGrpOne n, by rw [g.adj_mul, rep_map_one]⟩
  · intro g₁ g₂ ⟨U, hU⟩
    refine ⟨uGrpInv U, ?_⟩
    rw [rep_map_inv, ← hU, cmatAdjoint_mul, cmatAdjoint_adjoint]
  · intro g₁ g₂ g₃ ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩
    refine ⟨uGrpMul U₁ U₂, ?_⟩
    rw [← ρ.map_mul U₁ U₂ (uGrpMul U₁ U₂) rfl, ← hU₁, ← hU₂,
        cmatMul_assoc, ← cmatMul_assoc g₂.mat, g₂.mul_adj, cmatOne_mul]
  · intro g
    constructor
    · rintro ⟨I, hI, U, hU⟩
      refine ⟨U, ?_⟩
      rw [← hU, hI, cmatAdjoint_one, cmatOne_mul]
    · rintro ⟨U, hU⟩
      refine ⟨uGrpOne d, rfl, U, ?_⟩
      dsimp [uGrpOne]
      rw [cmatAdjoint_one, cmatOne_mul, hU]

/-! ### Section 3: Ordered Pair Bijection & Exterior Square `Λ²(ℂⁿ) ⊂ U(C(n,2))` -/

private theorem choose2_succ (n : Nat) : choose2 (n + 1) = choose2 n + n := by
  dsimp [choose2]
  have h1 : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  rw [h1, Nat.add_mul_div_left _ _ (by decide)]

private theorem choose2_mono {a b : Nat} (h : a ≤ b) : choose2 a ≤ choose2 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [choose2_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem lt_choose2_of_ge4 {n : Nat} (hn : 4 ≤ n) : n < choose2 n := by
  dsimp [choose2]
  have h1 : 2 * n + 2 ≤ n * (n - 1) := by
    have ha : 3 ≤ n - 1 := by omega
    have hb : 3 * n ≤ n * (n - 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left n ha
    omega
  omega

/-- Bijection from ordered pairs `(i, j)` (`i < j < n`) to `Fin (choose2 n)`. -/
private def pairToFin (n : Nat) (i j : Fin n) (hij : i.val < j.val) : Fin (choose2 n) :=
  ⟨choose2 j.val + i.val, by
    have h1 : choose2 j.val + i.val < choose2 (j.val + 1) := by
      rw [choose2_succ]; exact Nat.add_lt_add_left hij _
    exact Nat.lt_of_lt_of_le h1 (choose2_mono j.isLt)⟩

/-- Inverse bijection from `Fin (choose2 n)` to ordered pairs in `Fin n × Fin n`. -/
private def finToPair : (n : Nat) → Fin (choose2 n) → Fin n × Fin n
  | 0, p => Fin.elim0 p
  | n + 1, p =>
    if h : p.val < choose2 n then
      let q := finToPair n ⟨p.val, h⟩
      (⟨q.1.val, Nat.lt_succ_of_lt q.1.isLt⟩, ⟨q.2.val, Nat.lt_succ_of_lt q.2.isLt⟩)
    else
      (⟨p.val - choose2 n, by
        have hc := choose2_succ n; have hp := p.isLt; omega⟩,
       ⟨n, Nat.lt_succ_self n⟩)

private theorem finToPair_lt : ∀ (n : Nat) (p : Fin (choose2 n)),
    (finToPair n p).1.val < (finToPair n p).2.val := by
  intro n
  induction n with
  | zero => intro p; exact Fin.elim0 p
  | succ m ih =>
    intro p
    dsimp [finToPair]
    split
    · rename_i h
      exact ih ⟨p.val, h⟩
    · rename_i h
      dsimp only
      have hc := choose2_succ m; have hp := p.isLt; omega

private theorem pairToFin_finToPair : ∀ (n : Nat) (p : Fin (choose2 n)),
    pairToFin n (finToPair n p).1 (finToPair n p).2 (finToPair_lt n p) = p := by
  intro n
  induction n with
  | zero => intro p; exact Fin.elim0 p
  | succ m ih =>
    intro p
    apply Fin.ext
    dsimp [pairToFin, finToPair]
    split
    · rename_i h
      exact congrArg (Fin.val (n := choose2 m)) (ih ⟨p.val, h⟩)
    · rename_i h
      dsimp; omega

private theorem finToPair_pairToFin : ∀ (n : Nat) (i j : Fin n) (hij : i.val < j.val),
    finToPair n (pairToFin n i j hij) = (i, j) := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    intro i j hij
    dsimp [finToPair, pairToFin]
    by_cases hjm : j.val < m
    · have hlt : choose2 j.val + i.val < choose2 m := by
        have h1 : choose2 j.val + i.val < choose2 (j.val + 1) := by
          rw [choose2_succ]; exact Nat.add_lt_add_left hij _
        exact Nat.lt_of_lt_of_le h1 (choose2_mono hjm)
      simp only [hlt, ↓reduceDIte]
      have hrec := ih ⟨i.val, Nat.lt_trans hij hjm⟩ ⟨j.val, hjm⟩ hij
      dsimp [pairToFin] at hrec
      have hfst : (finToPair m ⟨choose2 j.val + i.val, hlt⟩).1.val = i.val :=
        congrArg (fun x => x.1.val) hrec
      have hsnd : (finToPair m ⟨choose2 j.val + i.val, hlt⟩).2.val = j.val :=
        congrArg (fun x => x.2.val) hrec
      apply Prod.ext <;> apply Fin.ext
      · exact hfst
      · exact hsnd
    · have hjeq : j.val = m := by have := j.isLt; omega
      have hge : ¬ choose2 j.val + i.val < choose2 m := by rw [hjeq]; omega
      simp only [hge, ↓reduceDIte]
      apply Prod.ext
      · apply Fin.ext; dsimp; rw [hjeq]; omega
      · apply Fin.ext; exact hjeq.symm

private theorem finToPair_inj {n : Nat} {p q : Fin (choose2 n)}
    (h : finToPair n p = finToPair n q) : p = q := by
  apply Fin.ext
  have hp := congrArg Fin.val (pairToFin_finToPair n p)
  have hq := congrArg Fin.val (pairToFin_finToPair n q)
  dsimp [pairToFin] at hp hq
  rw [← hp, ← hq, h]

/-- Splitting `csum (choose2 n)` into the iterated triangular sum `∑_{j < n} ∑_{i < j}`. -/
private theorem csum_choose2_double : ∀ (n : Nat) (F : Fin n → Fin n → ℂ),
    (∀ i j : Fin n, F i j = F j i) →
    (∀ i : Fin n, F i i = 0) →
    (2 : ℂ) * csum (choose2 n) (fun p => F (finToPair n p).1 (finToPair n p).2) =
      csum n (fun i => csum n (fun j => F i j)) := by
  intro n
  induction n with
  | zero =>
    intro F _ _
    simp [choose2, csum]
  | succ m ih =>
    intro F hsymm hdiag
    -- Split csum (choose2 m + m) into first choose2 m terms + last m terms
    have hsplit : ∀ (a b : Nat) (g : Fin (a + b) → ℂ),
        csum (a + b) g =
          csum a (fun x => g ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩) +
          csum b (fun y => g ⟨a + y.val, Nat.add_lt_add_left y.isLt a⟩) := by
      intro a b
      induction b with
      | zero => intro g; simp [csum]
      | succ b' ihb =>
        intro g
        dsimp [csum]
        rw [ihb (fun x => g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩), add_assoc]
    have hL : csum (choose2 (m + 1)) (fun p => F (finToPair (m + 1) p).1 (finToPair (m + 1) p).2) =
        csum (choose2 m) (fun p =>
          F ⟨(finToPair m p).1.val, Nat.lt_succ_of_lt (finToPair m p).1.isLt⟩
            ⟨(finToPair m p).2.val, Nat.lt_succ_of_lt (finToPair m p).2.isLt⟩) +
        csum m (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩) := by
      have hcast : ∀ (k : Nat) (hk : k = choose2 m + m) (g : Fin k → ℂ),
          csum k g = csum (choose2 m + m) (fun x => g ⟨x.val, hk.symm ▸ x.isLt⟩) := by
        intro k hk g; subst hk; rfl
      rw [hcast (choose2 (m + 1)) (choose2_succ m), hsplit]
      congr 1
      · apply csum_congr; intro p
        dsimp [finToPair]
        simp only [p.isLt, ↓reduceDIte]
      · apply csum_congr; intro i
        dsimp [finToPair]
        have hnot : ¬ choose2 m + i.val < choose2 m := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : choose2 m + i.val - choose2 m = i.val := by omega
        simp [hsub]
    rw [hL, mul_add]
    have hih := ih (fun i j => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (fun i j => hsymm _ _) (fun i => hdiag _)
    rw [hih]
    -- Expand RHS csum (m+1) (csum (m+1))
    dsimp [csum]
    rw [csum_add, hdiag ⟨m, Nat.lt_succ_self m⟩, add_zero]
    have hrow : csum m (fun j => F ⟨m, Nat.lt_succ_self m⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                csum m (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩) :=
      csum_congr (fun i => hsymm _ _)
    rw [hrow, two_mul, add_assoc]

/-- Exterior-square `2 × 2` minor matrix `Λ²(A)` on `Fin (choose2 n)`. -/
private def wedge2Mat {n : Nat} (A : CMat n) : CMat (choose2 n) :=
  fun p q =>
    let a := (finToPair n p).1; let b := (finToPair n p).2
    let c := (finToPair n q).1; let d := (finToPair n q).2
    A a c * A b d - A a d * A b c

/-- Universal Cauchy-Binet multiplicativity `Λ²(A · B) = Λ²(A) · Λ²(B)` for all `n`. -/
private theorem wedge2Mat_mul {n : Nat} (A B : CMat n) :
    cmatMul (wedge2Mat A) (wedge2Mat B) = wedge2Mat (cmatMul A B) := by
  funext p q
  dsimp [cmatMul, wedge2Mat]
  let a := (finToPair n p).1; let b := (finToPair n p).2
  let c := (finToPair n q).1; let d := (finToPair n q).2
  let F : Fin n → Fin n → ℂ := fun x y =>
    (A a x * A b y - A a y * A b x) * (B x c * B y d - B x d * B y c)
  have hsymm : ∀ x y : Fin n, F x y = F y x := by
    intro x y; dsimp [F]
    have h1 : A a y * A b x - A a x * A b y = -(A a x * A b y - A a y * A b x) := by
      rw [neg_sub]
    have h2 : B y c * B x d - B y d * B x c = -(B x c * B y d - B x d * B y c) := by
      rw [mul_comm (B y c) (B x d), mul_comm (B y d) (B x c), neg_sub]
    rw [h1, h2, neg_mul_neg]
  have hdiag : ∀ x : Fin n, F x x = 0 := by
    intro x; dsimp [F]; simp
  have h2 := csum_choose2_double n F hsymm hdiag
  -- Evaluate the double sum of F
  have hdouble : csum n (fun x => csum n (fun y => F x y)) =
      (2 : ℂ) * (csum n (fun k => A a k * B k c) * csum n (fun k => A b k * B k d) -
                 csum n (fun k => A a k * B k d) * csum n (fun k => A b k * B k c)) := by
    have hexp : ∀ x y : Fin n, F x y =
        (A a x * B x c) * (A b y * B y d) - (A a x * B x d) * (A b y * B y c) -
        ((A b x * B x c) * (A a y * B y d) - (A b x * B x d) * (A a y * B y c)) := by
      intro x y; dsimp [F]
      rw [sub_mul, mul_sub, mul_sub]
      congr 1 <;> congr 1 <;>
        simp [mul_assoc, mul_left_comm, mul_comm]
    rw [csum_congr (fun x => csum_congr (fun y => hexp x y))]
    have hprod : ∀ (u v : Fin n → ℂ),
        csum n (fun x => csum n (fun y => u x * v y)) = csum n u * csum n v := by
      intro u v
      rw [csum_congr (fun x => csum_mul_left (u x) v), csum_mul_right]
    simp only [csum_sub, hprod]
    rw [two_mul]
    have hcomm1 : csum n (fun x => A b x * B x c) * csum n (fun y => A a y * B y d) =
                  csum n (fun x => A a x * B x d) * csum n (fun y => A b y * B y c) :=
      mul_comm _ _
    have hcomm2 : csum n (fun x => A b x * B x d) * csum n (fun y => A a y * B y c) =
                  csum n (fun x => A a x * B x c) * csum n (fun y => A b y * B y d) :=
      mul_comm _ _
    rw [hcomm1, hcomm2]
    ring
  have h2eq : (2 : ℂ) * csum (choose2 n) (fun r => F (finToPair n r).1 (finToPair n r).2) =
      (2 : ℂ) * (csum n (fun k => A a k * B k c) * csum n (fun k => A b k * B k d) -
                 csum n (fun k => A a k * B k d) * csum n (fun k => A b k * B k c)) :=
    h2.trans hdouble
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq

private theorem wedge2Mat_one (n : Nat) : wedge2Mat (cmatOne n) = cmatOne (choose2 n) := by
  funext p q
  dsimp [wedge2Mat, cmatOne]
  have hp := finToPair_lt n p
  have hq := finToPair_lt n q
  by_cases hpq : p = q
  · subst hpq
    have hne : (finToPair n p).1 ≠ (finToPair n p).2 := fun h => Nat.ne_of_lt hp (congrArg Fin.val h)
    simp [hne]
  · simp only [hpq, ↓reduceIte]
    by_cases h1 : (finToPair n p).1 = (finToPair n q).1
    · by_cases h2 : (finToPair n p).2 = (finToPair n q).2
      · have hpair : finToPair n p = finToPair n q := Prod.ext h1 h2
        have heq : p = q := finToPair_inj hpair
        exact False.elim (hpq heq)
      · have h3 : (finToPair n p).1 ≠ (finToPair n q).2 := by
          rw [h1]; exact fun h => Nat.ne_of_lt hq (congrArg Fin.val h)
        rw [if_pos h1, if_neg h2, if_neg h3]; simp
    · by_cases h3 : (finToPair n p).1 = (finToPair n q).2
      · have h4 : (finToPair n p).2 ≠ (finToPair n q).1 := fun h => by
          have : (finToPair n p).2.val < (finToPair n p).1.val := by rw [h, h3]; exact hq
          exact Nat.lt_asymm hp this
        rw [if_neg h1, if_pos h3, if_neg h4]; simp
      · rw [if_neg h1, if_neg h3]; simp

private theorem wedge2Mat_adjoint {n : Nat} (A : CMat n) :
    wedge2Mat (cmatAdjoint A) = cmatAdjoint (wedge2Mat A) := by
  funext p q
  dsimp [wedge2Mat, cmatAdjoint]
  rw [map_sub, map_mul, map_mul, mul_comm (starRingEnd ℂ (A (finToPair n q).2 (finToPair n p).1))]

private theorem wedge2Mat_transpose {n : Nat} (A : CMat n) :
    wedge2Mat (cmatTranspose A) = cmatTranspose (wedge2Mat A) := by
  funext p q
  dsimp [wedge2Mat, cmatTranspose]
  rw [mul_comm (A (finToPair n q).2 (finToPair n p).1)]

private def rhoWedge2 (n : Nat) : UnitaryRep n (choose2 n) where
  toFun U :=
    { mat := wedge2Mat U.mat
      adj_mul := by rw [← wedge2Mat_adjoint, wedge2Mat_mul, U.adj_mul, wedge2Mat_one]
      mul_adj := by rw [← wedge2Mat_adjoint, wedge2Mat_mul, U.mul_adj, wedge2Mat_one] }
  map_mul A B C hAB := by
    dsimp; rw [wedge2Mat_mul, hAB]

/-! ### Section 4: Part 2 — Kernel, Irreducibility, Schur Commutant, Properness & Non-Normality -/

/-- Exact kernel `ker(Λ²) = {±I_n}` for all `n ≥ 4`. -/
private theorem rhoWedge2_kernel {n : Nat} (hn : 4 ≤ n) (U : UnitaryGrp n) :
    ((rhoWedge2 n).toFun U).mat = cmatOne (choose2 n) ↔
      U.mat = cmatOne n ∨ U.mat = cmatScalar n (-1) := by
  constructor
  · intro hker
    have hminor : ∀ (a b c d : Fin n), a ≠ b → c ≠ d →
        (a ≠ c ∧ a ≠ d ∨ b ≠ c ∧ b ≠ d) →
        U.mat a c * U.mat b d - U.mat a d * U.mat b c = 0 := by
      intro a b c d hab hcd hdisj
      -- Order (a, b) and (c, d) to match pairToFin
      have hord : ∀ (r s x y : Fin n) (hrs : r.val < s.val) (hxy : x.val < y.val),
          (r ≠ x ∨ s ≠ y) → U.mat r x * U.mat s y - U.mat r y * U.mat s x = 0 := by
        intro r s x y hrs hxy hne
        have hpne : pairToFin n r s hrs ≠ pairToFin n x y hxy := by
          intro h
          have hp := congrArg (finToPair n) h
          rw [finToPair_pairToFin, finToPair_pairToFin] at hp
          rcases hne with h1 | h2
          · exact h1 (congrArg Prod.fst hp)
          · exact h2 (congrArg Prod.snd hp)
        have hent := congrFun (congrFun hker (pairToFin n r s hrs)) (pairToFin n x y hxy)
        dsimp [rhoWedge2, wedge2Mat, cmatOne] at hent
        rw [finToPair_pairToFin, finToPair_pairToFin] at hent
        simp [hpne] at hent
        exact hent
      have hne_pair : ∀ (r s x y : Fin n), (r = a ∧ s = b ∨ r = b ∧ s = a) →
          (x = c ∧ y = d ∨ x = d ∧ y = c) → (r ≠ x ∨ s ≠ y) := by
        intro r s x y hrs hxy
        rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exact Or.inl h2
        · exact Or.inr h1
        · exact Or.inr h2
        · exact Or.inl h1
        · exact Or.inr h1
        · exact Or.inl h2
      cases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with
      | inl hab_lt =>
        cases Nat.lt_or_gt_of_ne (fun h => hcd (Fin.ext h)) with
        | inl hcd_lt =>
          exact hord a b c d hab_lt hcd_lt (hne_pair a b c d (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
        | inr hdc_lt =>
          have h := hord a b d c hab_lt hdc_lt (hne_pair a b d c (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
          rw [← neg_eq_zero, neg_sub]; exact h
      | inr hba_lt =>
        cases Nat.lt_or_gt_of_ne (fun h => hcd (Fin.ext h)) with
        | inl hcd_lt =>
          have h := hord b a c d hba_lt hcd_lt (hne_pair b a c d (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
          rw [← neg_eq_zero, neg_sub, mul_comm (U.mat a d), mul_comm (U.mat a c)]; exact h
        | inr hdc_lt =>
          have h := hord b a d c hba_lt hdc_lt (hne_pair b a d c (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
          rw [mul_comm (U.mat a c), mul_comm (U.mat a d)]; exact h
    -- Step 1: Prove U.mat is diagonal
    have hdiag : ∀ a b : Fin n, a ≠ b → U.mat a b = 0 := by
      intro a b hab
      by_cases h0 : U.mat a b = 0
      · exact h0
      · -- Pick c distinct from a and b
        have hex_c : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
          let f0 : Fin n := ⟨0, by omega⟩
          let f1 : Fin n := ⟨1, by omega⟩
          let f2 : Fin n := ⟨2, by omega⟩
          by_cases h0a : f0 ≠ a ∧ f0 ≠ b
          · exact ⟨f0, h0a⟩
          · by_cases h1a : f1 ≠ a ∧ f1 ≠ b
            · exact ⟨f1, h1a⟩
            · have hf0 : f0 = a ∨ f0 = b := by
                by_cases h : f0 = a
                · exact Or.inl h
                · right; by_contra hb; exact h0a ⟨h, hb⟩
              have hf1 : f1 = a ∨ f1 = b := by
                by_cases h : f1 = a
                · exact Or.inl h
                · right; by_contra hb; exact h1a ⟨h, hb⟩
              refine ⟨f2, ?_, ?_⟩
              · intro hc
                rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1
                · have := congrArg Fin.val (h0.trans hc.symm); dsimp [f0, f2] at this; omega
                · have := congrArg Fin.val (h0.trans hc.symm); dsimp [f0, f2] at this; omega
                · have := congrArg Fin.val (h1.trans hc.symm); dsimp [f1, f2] at this; omega
                · have := congrArg Fin.val (h0.trans h1.symm); dsimp [f0, f1] at this; omega
              · intro hc
                rcases hf0 with h0 | h0 <;> rcases hf1 with h1 | h1
                · have := congrArg Fin.val (h0.trans h1.symm); dsimp [f0, f1] at this; omega
                · have := congrArg Fin.val (h1.trans hc.symm); dsimp [f1, f2] at this; omega
                · have := congrArg Fin.val (h0.trans hc.symm); dsimp [f0, f2] at this; omega
                · have := congrArg Fin.val (h0.trans hc.symm); dsimp [f0, f2] at this; omega
        rcases hex_c with ⟨c, hca, hcb⟩
        -- Row c is proportional to row a: U a b * U c d = U c b * U a d for all d
        have hprop : ∀ d : Fin n, U.mat a b * U.mat c d = U.mat c b * U.mat a d := by
          intro d
          by_cases hdb : d = b
          · subst hdb; exact mul_comm _ _
          · have hmin : U.mat a b * U.mat c d - U.mat a d * U.mat c b = 0 := by
              apply hminor a c b d hca.symm (Ne.symm hdb)
              by_cases hda : d = a
              · subst hda; exact Or.inr ⟨hcb, hca⟩
              · exact Or.inl ⟨hab, fun h => hda h.symm⟩
            rw [sub_eq_zero] at hmin
            rw [hmin, mul_comm]
        -- Inner product of row c with row a is 0, while row a has norm 1
        have hca_ip : csum n (fun d => U.mat c d * starRingEnd ℂ (U.mat a d)) = 0 := by
          have h := congrFun (congrFun U.mul_adj c) a
          dsimp [cmatMul, cmatAdjoint, cmatOne] at h
          simp [hca] at h; exact h
        have haa_ip : csum n (fun d => U.mat a d * starRingEnd ℂ (U.mat a d)) = 1 := by
          have h := congrFun (congrFun U.mul_adj a) a
          dsimp [cmatMul, cmatAdjoint, cmatOne] at h
          simp at h; exact h
        have hcb0 : U.mat c b = 0 := by
          have h1 : U.mat a b * csum n (fun d => U.mat c d * starRingEnd ℂ (U.mat a d)) =
                    U.mat c b * csum n (fun d => U.mat a d * starRingEnd ℂ (U.mat a d)) := by
            rw [← csum_mul_left, ← csum_mul_left]
            apply csum_congr; intro d
            rw [← mul_assoc, hprop d, mul_assoc]
          rw [hca_ip, haa_ip, mul_zero, mul_one] at h1
          exact h1.symm
        have hcrow0 : ∀ d : Fin n, U.mat c d = 0 := by
          intro d
          have h1 := hprop d
          rw [hcb0, zero_mul] at h1
          exact (mul_eq_zero.1 h1).resolve_left h0
        have hcc_ip : csum n (fun d => U.mat c d * starRingEnd ℂ (U.mat c d)) = 1 := by
          have h := congrFun (congrFun U.mul_adj c) c
          dsimp [cmatMul, cmatAdjoint, cmatOne] at h
          simp at h; exact h
        rw [csum_zero _ (fun d => by rw [hcrow0 d, zero_mul])] at hcc_ip
        exact False.elim (zero_ne_one hcc_ip)
    -- Step 2: All products U i i * U j j = 1 for i < j
    have hprod1 : ∀ (i j : Fin n), i.val < j.val → U.mat i i * U.mat j j = 1 := by
      intro i j hij
      have hent := congrFun (congrFun hker (pairToFin n i j hij)) (pairToFin n i j hij)
      dsimp [rhoWedge2, wedge2Mat, cmatOne] at hent
      rw [finToPair_pairToFin] at hent
      have hne : i ≠ j := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
      simp [hdiag i j hne] at hent
      exact hent
    let f0 : Fin n := ⟨0, by omega⟩
    let f1 : Fin n := ⟨1, by omega⟩
    let f2 : Fin n := ⟨2, by omega⟩
    have h01 : U.mat f0 f0 * U.mat f1 f1 = 1 := hprod1 f0 f1 (by dsimp [f0, f1]; omega)
    have h02 : U.mat f0 f0 * U.mat f2 f2 = 1 := hprod1 f0 f2 (by dsimp [f0, f2]; omega)
    have h12 : U.mat f1 f1 * U.mat f2 f2 = 1 := hprod1 f1 f2 (by dsimp [f1, f2]; omega)
    have hf0_ne : U.mat f0 f0 ≠ 0 := fun h => by rw [h, zero_mul] at h01; exact zero_ne_one h01
    have h1eq2 : U.mat f1 f1 = U.mat f2 f2 := mul_left_cancel₀ hf0_ne (h01.trans h02.symm)
    have h1sq : U.mat f1 f1 * U.mat f1 f1 = 1 := by rw [← h1eq2] at h12; exact h12
    have h1pm : U.mat f1 f1 = 1 ∨ U.mat f1 f1 = -1 := by
      have hfac : (U.mat f1 f1 - 1) * (U.mat f1 f1 + 1) = 0 := by
        calc (U.mat f1 f1 - 1) * (U.mat f1 f1 + 1) = U.mat f1 f1 * U.mat f1 f1 - 1 := by ring
          _ = 1 - 1 := by rw [h1sq]
          _ = 0 := sub_self 1
      rcases mul_eq_zero.1 hfac with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hall : ∀ k : Fin n, U.mat k k = U.mat f1 f1 := by
      intro k
      by_cases hk0 : k = f0
      · subst hk0
        rcases h1pm with h1 | h1
        · rw [h1, mul_one] at h01; exact h01.trans h1.symm
        · rw [h1, mul_neg_one] at h01
          have : U.mat f0 f0 = -1 := by rw [← neg_neg (U.mat f0 f0), h01]
          exact this.trans h1.symm
      · have h0k : U.mat f0 f0 * U.mat k k = 1 :=
          hprod1 f0 k (Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h)))
        exact mul_left_cancel₀ hf0_ne (h0k.trans h01.symm)
    rcases h1pm with h1 | h1
    · left; funext i j; dsimp [cmatOne]
      by_cases hij : i = j
      · subst hij; simp [hall i, h1]
      · simp [hij, hdiag i j hij]
    · right; funext i j; dsimp [cmatScalar]
      by_cases hij : i = j
      · subst hij; simp [hall i, h1]
      · simp [hij, hdiag i j hij]
  · rintro (h | h)
    · dsimp [rhoWedge2]; rw [h, wedge2Mat_one]
    · dsimp [rhoWedge2]; rw [h]
      funext p q; dsimp [wedge2Mat, cmatScalar, cmatOne]
      have hp := finToPair_lt n p; have hq := finToPair_lt n q
      by_cases hpq : p = q
      · subst hpq
        have hne : (finToPair n p).1 ≠ (finToPair n p).2 := fun h => Nat.ne_of_lt hp (congrArg Fin.val h)
        simp [hne]
      · simp only [hpq, ↓reduceIte]
        by_cases h1 : (finToPair n p).1 = (finToPair n q).1
        · by_cases h2 : (finToPair n p).2 = (finToPair n q).2
          · have hpair : finToPair n p = finToPair n q := Prod.ext h1 h2
            exact False.elim (hpq (finToPair_inj hpair))
          · have h3 : (finToPair n p).1 ≠ (finToPair n q).2 := by
              rw [h1]; exact fun h => Nat.ne_of_lt hq (congrArg Fin.val h)
            rw [if_pos h1, if_neg h2, if_neg h3]; simp
        · by_cases h3 : (finToPair n p).1 = (finToPair n q).2
          · have h4 : (finToPair n p).2 ≠ (finToPair n q).1 := fun h => by
              have : (finToPair n p).2.val < (finToPair n p).1.val := by rw [h, h3]; exact hq
              exact Nat.lt_asymm hp this
            rw [if_neg h1, if_pos h3, if_neg h4]; simp
          · rw [if_neg h1, if_neg h3]; simp

/-- Action of `Λ²(uDiagSign n k)` is diagonal with `-1` iff `k` belongs to the pair `p`. -/
private theorem wedge2_uDiagSign {n : Nat} (k : Fin n) (p q : Fin (choose2 n)) :
    ((rhoWedge2 n).toFun (uDiagSign n k)).mat p q =
      if p = q then (if (finToPair n p).1 = k ∨ (finToPair n p).2 = k then -1 else 1) else 0 := by
  dsimp [rhoWedge2, wedge2Mat, uDiagSign]
  have hp := finToPair_lt n p; have hq := finToPair_lt n q
  by_cases hpq : p = q
  · subst hpq
    have hne : (finToPair n p).1 ≠ (finToPair n p).2 := fun h => Nat.ne_of_lt hp (congrArg Fin.val h)
    simp [hne]
    by_cases h1 : (finToPair n p).1 = k
    · have h2 : (finToPair n p).2 ≠ k := by rw [← h1]; exact hne.symm
      simp [h1, h2]
    · by_cases h2 : (finToPair n p).2 = k
      · simp [h1, h2]
      · simp [h1, h2]
  · simp only [hpq, ↓reduceIte]
    by_cases h1 : (finToPair n p).1 = (finToPair n q).1
    · by_cases h2 : (finToPair n p).2 = (finToPair n q).2
      · have hpair : finToPair n p = finToPair n q := Prod.ext h1 h2
        exact False.elim (hpq (finToPair_inj hpair))
      · have h3 : (finToPair n p).1 ≠ (finToPair n q).2 := by
          rw [h1]; exact fun h => Nat.ne_of_lt hq (congrArg Fin.val h)
        rw [if_pos h1, if_neg h2, if_neg h3]; simp
    · by_cases h3 : (finToPair n p).1 = (finToPair n q).2
      · have h4 : (finToPair n p).2 ≠ (finToPair n q).1 := fun h => by
          have : (finToPair n p).2.val < (finToPair n p).1.val := by rw [h, h3]; exact hq
          exact Nat.lt_asymm hp this
        rw [if_neg h1, if_pos h3, if_neg h4]; simp
      · rw [if_neg h1, if_neg h3]; simp

/-- Action of `Λ²(uSwap n r s)` on a standard basis vector `e_q` yields `± e_{q'}`. -/
private def swapPair {n : Nat} (r s : Fin n) (q : Fin (choose2 n)) : Fin (choose2 n) :=
  let a := swapIdx r s (finToPair n q).1
  let b := swapIdx r s (finToPair n q).2
  have hne : a ≠ b := fun h => by
    have h1 := congrArg (swapIdx r s) h
    rw [swapIdx_invol, swapIdx_invol] at h1
    exact Nat.ne_of_lt (finToPair_lt n q) (congrArg Fin.val h1)
  if h : a.val < b.val then pairToFin n a b h
  else pairToFin n b a (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun hv => hne (Fin.ext hv).symm))

private def swapPairSign {n : Nat} (r s : Fin n) (q : Fin (choose2 n)) : ℂ :=
  if (swapIdx r s (finToPair n q).1).val < (swapIdx r s (finToPair n q).2).val then 1 else -1

private theorem wedge2_uSwap {n : Nat} (r s : Fin n) (p q : Fin (choose2 n)) :
    ((rhoWedge2 n).toFun (uSwap n r s)).mat p q =
      if p = swapPair r s q then swapPairSign r s q else 0 := by
  set a := swapIdx r s (finToPair n q).1
  set b := swapIdx r s (finToPair n q).2
  have hab : a ≠ b := fun h => by
    have h1 := congrArg (swapIdx r s) h
    rw [swapIdx_invol, swapIdx_invol] at h1
    exact Nat.ne_of_lt (finToPair_lt n q) (congrArg Fin.val h1)
  have hp := finToPair_lt n p
  by_cases hlt : a.val < b.val
  · have hsw : swapPair r s q = pairToFin n a b hlt := by
      dsimp only [swapPair]; exact dif_pos hlt
    have hsgn : swapPairSign r s q = 1 := by
      dsimp only [swapPairSign]; exact if_pos hlt
    rw [hsw, hsgn]
    dsimp only [rhoWedge2, wedge2Mat, uSwap]
    by_cases hpq : p = pairToFin n a b hlt
    · subst hpq
      rw [if_pos rfl, finToPair_pairToFin]
      dsimp only
      have ha : a = swapIdx r s (finToPair n q).1 := rfl
      have hb : b = swapIdx r s (finToPair n q).2 := rfl
      rw [← ha, ← hb, if_pos rfl, if_pos rfl, if_neg hab, if_neg hab.symm]
      ring
    · rw [if_neg hpq]
      by_cases h1 : (finToPair n p).1 = a
      · by_cases h2 : (finToPair n p).2 = b
        · have hpair : finToPair n p = finToPair n (pairToFin n a b hlt) := by
            rw [finToPair_pairToFin]; exact Prod.ext h1 h2
          exact False.elim (hpq (finToPair_inj hpair))
        · have h3 : (finToPair n p).1 ≠ b := by rw [h1]; exact hab
          rw [if_pos h1, if_neg h2, if_neg h3]; simp
      · by_cases h3 : (finToPair n p).1 = b
        · have h4 : (finToPair n p).2 ≠ a := fun h => by
            have : (finToPair n p).2.val < (finToPair n p).1.val := by rw [h, h3]; exact hlt
            exact Nat.lt_asymm hp this
          rw [if_neg h1, if_pos h3, if_neg h4]; simp
        · rw [if_neg h1, if_neg h3]; simp
  · have hgt : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun hv => hab (Fin.ext hv).symm)
    have hsw : swapPair r s q = pairToFin n b a hgt := by
      dsimp only [swapPair]; exact dif_neg hlt
    have hsgn : swapPairSign r s q = -1 := by
      dsimp only [swapPairSign]; exact if_neg hlt
    rw [hsw, hsgn]
    dsimp only [rhoWedge2, wedge2Mat, uSwap]
    by_cases hpq : p = pairToFin n b a hgt
    · subst hpq
      rw [if_pos rfl, finToPair_pairToFin]
      dsimp only
      have ha : a = swapIdx r s (finToPair n q).1 := rfl
      have hb : b = swapIdx r s (finToPair n q).2 := rfl
      rw [← ha, ← hb, if_neg hab.symm, if_neg hab, if_pos rfl, if_pos rfl]
      ring
    · rw [if_neg hpq]
      by_cases h1 : (finToPair n p).1 = b
      · by_cases h2 : (finToPair n p).2 = a
        · have hpair : finToPair n p = finToPair n (pairToFin n b a hgt) := by
            rw [finToPair_pairToFin]; exact Prod.ext h1 h2
          exact False.elim (hpq (finToPair_inj hpair))
        · have h3 : (finToPair n p).1 ≠ a := by rw [h1]; exact hab.symm
          rw [if_neg h3, if_pos h1, if_neg h2]; simp
      · by_cases h3 : (finToPair n p).1 = a
        · have h4 : (finToPair n p).2 ≠ b := fun h => by
            have : (finToPair n p).2.val < (finToPair n p).1.val := by rw [h, h3]; exact hgt
            exact Nat.lt_asymm hp this
          rw [if_pos h3, if_neg h4, if_neg h1]; simp
        · rw [if_neg h3, if_neg h1]; simp

private theorem finToPair_swapPair_cases {n : Nat} (r s : Fin n) (q : Fin (choose2 n)) :
    finToPair n (swapPair r s q) =
      (swapIdx r s (finToPair n q).1, swapIdx r s (finToPair n q).2) ∨
    finToPair n (swapPair r s q) =
      (swapIdx r s (finToPair n q).2, swapIdx r s (finToPair n q).1) := by
  dsimp only [swapPair]
  split
  · left; exact finToPair_pairToFin _ _ _ _
  · right; exact finToPair_pairToFin _ _ _ _

private theorem swapPair_invol {n : Nat} (r s : Fin n) (q : Fin (choose2 n)) :
    swapPair r s (swapPair r s q) = q := by
  apply finToPair_inj
  have h1 := finToPair_swapPair_cases r s q
  have h2 := finToPair_swapPair_cases r s (swapPair r s q)
  have hlt_lhs := finToPair_lt n (swapPair r s (swapPair r s q))
  have hlt_q := finToPair_lt n q
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> dsimp only at h2 <;>
    rw [swapIdx_invol, swapIdx_invol] at h2
  · exact h2
  · rw [h2] at hlt_lhs; exact False.elim (Nat.lt_asymm hlt_q hlt_lhs)
  · rw [h2] at hlt_lhs; exact False.elim (Nat.lt_asymm hlt_q hlt_lhs)
  · exact h2

/-- Any two pairs in `Fin (choose2 n)` are connected by at most two swaps. -/
private theorem swapPair_transitive {n : Nat} (P : Fin (choose2 n) → Prop)
    (hstep : ∀ r s q, P q → P (swapPair r s q))
    {p q : Fin (choose2 n)} (hp : P p) : P q := by
  let a := (finToPair n p).1; let b := (finToPair n p).2
  let c := (finToPair n q).1; let d := (finToPair n q).2
  have h1 : P (swapPair a c p) := hstep a c p hp
  have h2 : P (swapPair (swapIdx a c b) d (swapPair a c p)) := hstep _ d _ h1
  have heq : swapPair (swapIdx a c b) d (swapPair a c p) = q := by
    apply finToPair_inj
    have hmid := finToPair_swapPair_cases a c p
    have hfin := finToPair_swapPair_cases (swapIdx a c b) d (swapPair a c p)
    have hne_c : swapIdx a c b ≠ c := by
      intro hc
      have h1' := congrArg (swapIdx a c) hc
      rw [swapIdx_invol] at h1'
      have hac : swapIdx a c c = a := by dsimp [swapIdx]; by_cases h : c = a <;> simp [h]
      rw [hac] at h1'
      exact Nat.ne_of_lt (finToPair_lt n p) (congrArg Fin.val h1').symm
    have hcd : c.val < d.val := finToPair_lt n q
    have hcd_ne : c ≠ d := fun h => Nat.ne_of_lt hcd (congrArg Fin.val h)
    have hfix_c : swapIdx (swapIdx a c b) d c = c := swapIdx_ne hne_c.symm hcd_ne
    have hmov_b : swapIdx (swapIdx a c b) d (swapIdx a c b) = d := swapIdx_left (swapIdx a c b) d
    have hac_l : swapIdx a c a = c := swapIdx_left a c
    have hlt_lhs := finToPair_lt n (swapPair (swapIdx a c b) d (swapPair a c p))
    rcases hmid with hm | hm <;> rcases hfin with hf | hf <;> rw [hm] at hf <;> dsimp only at hf
    · change finToPair n _ = (swapIdx (swapIdx a c b) d (swapIdx a c a), swapIdx (swapIdx a c b) d (swapIdx a c b)) at hf
      rw [hac_l, hfix_c, hmov_b] at hf; exact hf
    · change finToPair n _ = (swapIdx (swapIdx a c b) d (swapIdx a c b), swapIdx (swapIdx a c b) d (swapIdx a c a)) at hf
      rw [hac_l, hfix_c, hmov_b] at hf; rw [hf] at hlt_lhs; exact False.elim (Nat.lt_asymm hcd hlt_lhs)
    · change finToPair n _ = (swapIdx (swapIdx a c b) d (swapIdx a c b), swapIdx (swapIdx a c b) d (swapIdx a c a)) at hf
      rw [hac_l, hfix_c, hmov_b] at hf; rw [hf] at hlt_lhs; exact False.elim (Nat.lt_asymm hcd hlt_lhs)
    · change finToPair n _ = (swapIdx (swapIdx a c b) d (swapIdx a c a), swapIdx (swapIdx a c b) d (swapIdx a c b)) at hf
      rw [hac_l, hfix_c, hmov_b] at hf; exact hf
  rw [heq] at h2; exact h2

/-- Genuine irreducibility of `Λ²(ℂⁿ)` for all `n ≥ 4`. -/
private theorem rhoWedge2_isIrrep {n : Nat} (hn : 4 ≤ n) : IsIrrep (rhoWedge2 n) := by
  refine ⟨by have := lt_choose2_of_ge4 hn; omega, fun W ⟨hW0, hWadd, hWsmul, hWact⟩ => ?_⟩
  by_cases hall0 : ∀ v : Fin (choose2 n) → ℂ, W v → v = fun _ => 0
  · exact Or.inl hall0
  · right
    have hex : ∃ v : Fin (choose2 n) → ℂ, W v ∧ ∃ p₀ : Fin (choose2 n), v p₀ ≠ 0 := by
      by_contra hno
      apply hall0; intro v hv
      funext p
      by_contra hvp
      exact hno ⟨v, hv, p, hvp⟩
    rcases hex with ⟨v, hvW, p₀, hvp₀⟩
    -- Projection operator P_k(w) = (1/2) * (w - ρ(D_k) w) keeps only pairs containing k
    have hproj : ∀ (k : Fin n) (w : Fin (choose2 n) → ℂ), W w →
        W (fun p => if (finToPair n p).1 = k ∨ (finToPair n p).2 = k then w p else 0) := by
      intro k w hw
      have hact := hWact (uDiagSign n k) w hw
      have hneg := hWsmul (-1) _ hact
      have hdiff := hWadd w _ hw hneg
      have hhalf := hWsmul ((2 : ℂ)⁻¹) _ hdiff
      have heq : (fun p => (2 : ℂ)⁻¹ * (w p + -1 * cmatVec ((rhoWedge2 n).toFun (uDiagSign n k)).mat w p)) =
          (fun p => if (finToPair n p).1 = k ∨ (finToPair n p).2 = k then w p else 0) := by
        funext p
        dsimp [cmatVec]
        have hsum : csum (choose2 n) (fun q => ((rhoWedge2 n).toFun (uDiagSign n k)).mat p q * w q) =
            csum (choose2 n) (fun q => if p = q then (if (finToPair n p).1 = k ∨ (finToPair n p).2 = k then -1 else 1) * w p else 0) :=
          csum_congr (fun q => by
            rw [wedge2_uDiagSign k p q]
            by_cases h : p = q
            · subst h; simp
            · simp [h])
        rw [hsum, csum_single_symm p]
        by_cases hmem : (finToPair n p).1 = k ∨ (finToPair n p).2 = k
        · simp only [hmem, ↓reduceIte]
          have h2 : w p + -1 * (-1 * w p) = (2 : ℂ) * w p := by ring
          rw [h2, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
        · simp only [hmem, ↓reduceIte]; ring
      rw [← heq]; exact hhalf
    -- Project onto a = p₀.1, then onto b = p₀.2 to isolate e_{p₀}
    let a := (finToPair n p₀).1
    let b := (finToPair n p₀).2
    have hWa := hproj a v hvW
    have hWab := hproj b _ hWa
    let stdBasis : Fin (choose2 n) → (Fin (choose2 n) → ℂ) := fun q p => if p = q then 1 else 0
    have he_p0 : W (stdBasis p₀) := by
      have hsc := hWsmul ((v p₀)⁻¹) _ hWab
      have heq : (fun p => (v p₀)⁻¹ *
          (if (finToPair n p).1 = b ∨ (finToPair n p).2 = b then
            if (finToPair n p).1 = a ∨ (finToPair n p).2 = a then v p else 0 else 0)) =
          stdBasis p₀ := by
        funext p
        dsimp [stdBasis]
        by_cases hp : p = p₀
        · subst hp
          have ha : (finToPair n p).1 = a := rfl
          have hb : (finToPair n p).2 = b := rfl
          simp [ha, hb, inv_mul_cancel₀ hvp₀]
        · simp only [hp, ↓reduceIte]
          by_cases hmb : (finToPair n p).1 = b ∨ (finToPair n p).2 = b
          · by_cases hma : (finToPair n p).1 = a ∨ (finToPair n p).2 = a
            · -- Both a and b belong to pair p, and a < b, so p = p₀, contradiction!
              have hab_lt : a.val < b.val := finToPair_lt n p₀
              have hp_lt : (finToPair n p).1.val < (finToPair n p).2.val := finToPair_lt n p
              have hpair : finToPair n p = (a, b) := by
                rcases hma with h1 | h1 <;> rcases hmb with h2 | h2
                · exact False.elim (Nat.ne_of_lt hab_lt (congrArg Fin.val (h1.symm.trans h2)))
                · exact Prod.ext h1 h2
                · exact False.elim (Nat.lt_asymm hab_lt (by rw [← h1, ← h2]; exact hp_lt))
                · exact False.elim (Nat.ne_of_lt hab_lt (congrArg Fin.val (h1.symm.trans h2)))
              exact False.elim (hp (finToPair_inj hpair))
            · simp [hmb, hma]
          · simp [hmb]
      rw [← heq]; exact hsc
    -- Every standard basis vector e_q is in W via swaps
    have he_all : ∀ q : Fin (choose2 n), W (stdBasis q) := by
      intro q
      refine swapPair_transitive (fun x => W (stdBasis x)) ?_ he_p0
      intro r s x hx
      have hact := hWact (uSwap n r s) (stdBasis x) hx
      have hsign_sq : swapPairSign r s x * swapPairSign r s x = 1 := by
        dsimp [swapPairSign]; split <;> simp
      have hsc := hWsmul (swapPairSign r s x) _ hact
      have heq : (fun p => swapPairSign r s x *
          cmatVec ((rhoWedge2 n).toFun (uSwap n r s)).mat (stdBasis x) p) =
          stdBasis (swapPair r s x) := by
        funext p
        dsimp [cmatVec, stdBasis]
        have hsum : csum (choose2 n) (fun y => ((rhoWedge2 n).toFun (uSwap n r s)).mat p y * (if y = x then 1 else 0)) =
            csum (choose2 n) (fun y => if y = x then (if p = swapPair r s x then swapPairSign r s x else 0) else 0) :=
          csum_congr (fun y => by
            rw [wedge2_uSwap r s p y]
            by_cases h : y = x
            · subst h; simp
            · simp [h])
        rw [hsum, csum_single x]
        by_cases hp : p = swapPair r s x
        · simp [hp, hsign_sq]
        · simp [hp]
      rw [← heq]; exact hsc
    -- Every vector u is a linear combination of stdBasis q
    intro u
    have hspan : ∀ (k : Nat), k ≤ choose2 n →
        W (fun p => if p.val < k then u p else 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        have : (fun p : Fin (choose2 n) => if p.val < 0 then u p else 0) = fun _ => 0 := by
          funext p; simp
        rw [this]; exact hW0
      | succ m ih =>
        intro hm
        have hprev := ih (Nat.le_of_lt hm)
        let q : Fin (choose2 n) := ⟨m, hm⟩
        have hterm := hWsmul (u q) (stdBasis q) (he_all q)
        have hsum := hWadd _ _ hprev hterm
        have heq : (fun p : Fin (choose2 n) =>
            (if p.val < m then u p else 0) + u q * stdBasis q p) =
            (fun p => if p.val < m + 1 then u p else 0) := by
          funext p
          dsimp [stdBasis]
          by_cases hpq : p = q
          · subst hpq; simp [q]
          · have hne : p.val ≠ m := fun h => hpq (Fin.ext h)
            by_cases hlt : p.val < m
            · have hlt1 : p.val < m + 1 := Nat.lt_succ_of_lt hlt
              simp [hpq, hlt, hlt1]
            · have hnot1 : ¬ p.val < m + 1 := by omega
              simp [hpq, hlt, hnot1]
        rw [← heq]; exact hsum
    have hfull := hspan (choose2 n) (Nat.le_refl _)
    have heq : (fun p : Fin (choose2 n) => if p.val < choose2 n then u p else 0) = u := by
      funext p; simp [p.isLt]
    rw [heq] at hfull; exact hfull

/-- Scalar commutant (`HasScalarCommutant`) of `Λ²(ℂⁿ)` for all `n ≥ 4`. -/
private theorem rhoWedge2_scalarCommutant {n : Nat} (hn : 4 ≤ n) :
    HasScalarCommutant (rhoWedge2 n) := by
  intro M hcomm
  -- Step 1: M is diagonal
  have hdiag : ∀ p q : Fin (choose2 n), p ≠ q → M p q = 0 := by
    intro p q hpq
    -- Find k in one pair but not the other
    have hex_k : ∃ k : Fin n,
        (((finToPair n p).1 = k ∨ (finToPair n p).2 = k) ∧
         ¬ ((finToPair n q).1 = k ∨ (finToPair n q).2 = k)) ∨
        (¬ ((finToPair n p).1 = k ∨ (finToPair n p).2 = k) ∧
         ((finToPair n q).1 = k ∨ (finToPair n q).2 = k)) := by
      by_cases h1 : (finToPair n q).1 = (finToPair n p).1 ∨ (finToPair n q).2 = (finToPair n p).1
      · by_cases h2 : (finToPair n q).1 = (finToPair n p).2 ∨ (finToPair n q).2 = (finToPair n p).2
        · -- Both elements of p are in q, so p = q
          have hp_lt := finToPair_lt n p; have hq_lt := finToPair_lt n q
          have hpair : finToPair n p = finToPair n q := by
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact False.elim (Nat.ne_of_lt hp_lt (congrArg Fin.val (h1.symm.trans h2)))
            · exact Prod.ext h1.symm h2.symm
            · exact False.elim (Nat.lt_asymm hp_lt (by rw [← h1, ← h2]; exact hq_lt))
            · exact False.elim (Nat.ne_of_lt hp_lt (congrArg Fin.val (h1.symm.trans h2)))
          exact False.elim (hpq (finToPair_inj hpair))
        · exact ⟨(finToPair n p).2, Or.inl ⟨Or.inr rfl, h2⟩⟩
      · exact ⟨(finToPair n p).1, Or.inl ⟨Or.inl rfl, h1⟩⟩
    rcases hex_k with ⟨k, hk⟩
    have hc := congrFun (congrFun (hcomm (uDiagSign n k)) p) q
    dsimp [cmatMul] at hc
    have hL : csum (choose2 n) (fun l => M p l * ((rhoWedge2 n).toFun (uDiagSign n k)).mat l q) =
        M p q * (if (finToPair n q).1 = k ∨ (finToPair n q).2 = k then -1 else 1) := by
      trans (csum (choose2 n) (fun l => if l = q then M p q * (if (finToPair n q).1 = k ∨ (finToPair n q).2 = k then -1 else 1) else 0))
      · exact csum_congr (fun l => by rw [wedge2_uDiagSign k l q]; by_cases h : l = q <;> simp [h])
      · exact csum_single q _
    have hR : csum (choose2 n) (fun l => ((rhoWedge2 n).toFun (uDiagSign n k)).mat p l * M l q) =
        (if (finToPair n p).1 = k ∨ (finToPair n p).2 = k then -1 else 1) * M p q := by
      trans (csum (choose2 n) (fun l => if p = l then (if (finToPair n p).1 = k ∨ (finToPair n p).2 = k then -1 else 1) * M p q else 0))
      · exact csum_congr (fun l => by rw [wedge2_uDiagSign k p l]; by_cases h : p = l <;> simp [h])
      · exact csum_single_symm p _
    rw [hL, hR] at hc
    have hneg : M p q = -M p q := by
      rcases hk with ⟨hp_in, hq_out⟩ | ⟨hp_out, hq_in⟩
      · simp [hp_in, hq_out] at hc; exact hc
      · simp [hp_out, hq_in] at hc; exact neg_eq_iff_eq_neg.1 hc
    have h2 : (2 : ℂ) * M p q = 0 := by
      rw [two_mul]
      calc M p q + M p q = M p q + (-M p q) := by rw [← hneg]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
  -- Step 2: All diagonal entries of M are equal
  have hswap_eq : ∀ (r s : Fin n) (q : Fin (choose2 n)), M (swapPair r s q) (swapPair r s q) = M q q := by
    intro r s q
    let p := swapPair r s q
    have hc := congrFun (congrFun (hcomm (uSwap n r s)) p) q
    dsimp [cmatMul] at hc
    have hL : csum (choose2 n) (fun l => M p l * ((rhoWedge2 n).toFun (uSwap n r s)).mat l q) =
        M p p * swapPairSign r s q := by
      trans (csum (choose2 n) (fun l => if l = p then M p p * swapPairSign r s q else 0))
      · exact csum_congr (fun l => by rw [wedge2_uSwap r s l q]; by_cases h : l = p <;> simp [h, p])
      · exact csum_single p _
    have hR : csum (choose2 n) (fun l => ((rhoWedge2 n).toFun (uSwap n r s)).mat p l * M l q) =
        swapPairSign r s q * M q q := by
      have hiff : ∀ l, p = swapPair r s l ↔ l = q := fun l => by
        constructor
        · intro h; have h1 := congrArg (swapPair r s) h
          rw [swapPair_invol, swapPair_invol] at h1; exact h1.symm
        · intro h; rw [h]
      trans (csum (choose2 n) (fun l => if l = q then swapPairSign r s q * M q q else 0))
      · apply csum_congr; intro l
        rw [wedge2_uSwap r s p l]
        by_cases h : l = q
        · subst h; simp [p]
        · have h' : p ≠ swapPair r s l := fun hc' => h ((hiff l).1 hc')
          simp [h, h']
      · exact csum_single q _
    rw [hL, hR] at hc
    have hsgn_ne : swapPairSign r s q ≠ 0 := by
      dsimp [swapPairSign]; split <;> norm_num
    rw [mul_comm (swapPairSign r s q) (M q q)] at hc
    exact mul_right_cancel₀ hsgn_ne hc
  let z0 : Fin (choose2 n) := ⟨0, by have := lt_choose2_of_ge4 hn; omega⟩
  refine ⟨M z0 z0, ?_⟩
  funext p q
  dsimp [cmatScalar]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    exact (swapPair_transitive (fun x => M x x = M z0 z0) (fun r s x hx => (hswap_eq r s x).trans hx) rfl)
  · simp [hpq, hdiag p q hpq]

/-- Trace of a complex matrix. -/
private def cmatTrace {n : Nat} (A : CMat n) : ℂ :=
  csum n (fun i => A i i)

private theorem cmatTrace_mul_comm {n : Nat} (A B : CMat n) :
    cmatTrace (cmatMul A B) = cmatTrace (cmatMul B A) := by
  dsimp [cmatTrace, cmatMul]
  rw [csum_swap]
  exact csum_congr (fun i => csum_congr (fun j => mul_comm _ _))

/-- Strict properness & non-normality of `Λ²(ℂⁿ) ⊂ U(C(n,2))` for all `n ≥ 4`. -/
private theorem rhoWedge2_not_normal {n : Nat} (hn : 4 ≤ n) :
    ∃ (g : UnitaryGrp (choose2 n)) (U : UnitaryGrp n),
      ¬ ∃ V : UnitaryGrp n,
        cmatMul (cmatMul g.mat ((rhoWedge2 n).toFun U).mat) (cmatAdjoint g.mat) =
          ((rhoWedge2 n).toFun V).mat := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  let f3 : Fin n := ⟨3, by omega⟩
  let p01 := pairToFin n f0 f1 (by dsimp [f0, f1]; omega)
  let p02 := pairToFin n f0 f2 (by dsimp [f0, f2]; omega)
  let p12 := pairToFin n f1 f2 (by dsimp [f1, f2]; omega)
  let p13 := pairToFin n f1 f3 (by dsimp [f1, f3]; omega)
  let p23 := pairToFin n f2 f3 (by dsimp [f2, f3]; omega)
  let g := uSwap (choose2 n) p01 p12
  let U := uDiagSign n f0
  refine ⟨g, U, ?_⟩
  rintro ⟨V, hV⟩
  -- Compute diagonal entries of M := g * ρ(U) * g†
  have hM_diag : ∀ p q : Fin (choose2 n),
      cmatMul (cmatMul g.mat ((rhoWedge2 n).toFun U).mat) (cmatAdjoint g.mat) p q =
        if p = q then
          (if (finToPair n (swapIdx p01 p12 p)).1 = f0 ∨
              (finToPair n (swapIdx p01 p12 p)).2 = f0 then -1 else 1)
        else 0 := by
    intro p q
    dsimp [cmatMul, g, uSwap, cmatAdjoint]
    trans (csum (choose2 n) (fun l =>
      if l = swapIdx p01 p12 p then
        (if p = q then
          (if (finToPair n (swapIdx p01 p12 p)).1 = f0 ∨
              (finToPair n (swapIdx p01 p12 p)).2 = f0 then -1 else 1)
        else 0)
      else 0))
    · apply csum_congr; intro l
      have hinner : csum (choose2 n) (fun r => (if p = swapIdx p01 p12 r then (1 : ℂ) else 0) *
            ((rhoWedge2 n).toFun U).mat r l) =
          (if p = swapIdx p01 p12 l then (1 : ℂ) else 0) *
            (if (finToPair n l).1 = f0 ∨ (finToPair n l).2 = f0 then -1 else 1) := by
        trans (csum (choose2 n) (fun r => if r = l then
            (if p = swapIdx p01 p12 l then (1 : ℂ) else 0) *
            (if (finToPair n l).1 = f0 ∨ (finToPair n l).2 = f0 then -1 else 1) else 0))
        · exact csum_congr (fun r => by rw [wedge2_uDiagSign f0 r l]; by_cases hrl : r = l <;> simp [hrl])
        · exact csum_single l _
      rw [hinner]
      by_cases h1 : l = swapIdx p01 p12 p
      · subst h1
        have h2 : p = swapIdx p01 p12 (swapIdx p01 p12 p) := (swapIdx_invol p01 p12 p).symm
        have h3 : q = swapIdx p01 p12 (swapIdx p01 p12 p) ↔ p = q := by rw [swapIdx_invol, eq_comm]
        by_cases hpq : p = q
        · subst hpq; rw [if_pos h2, if_pos rfl, if_pos rfl]; simp
        · have hq' : q ≠ swapIdx p01 p12 (swapIdx p01 p12 p) := fun hc => hpq (h3.1 hc)
          rw [if_pos h2, if_neg hq', if_neg hpq, if_pos rfl]; simp
      · have h2 : p ≠ swapIdx p01 p12 l := fun hc => h1 ((swapIdx_eq_iff p01 p12 l p).1 hc.symm)
        simp [h1, h2]
    · exact csum_single (swapIdx p01 p12 p) _
  -- Since ρ(V) is diagonal, ρ(V) commutes with ρ(uDiagSign n k) for all k
  have hV_diag : ∀ a b : Fin n, a ≠ b → V.mat a b = 0 := by
    have hV_comm_D : ∀ k : Fin n,
        cmatMul V.mat (uDiagSign n k).mat = cmatMul (uDiagSign n k).mat V.mat := by
      intro k
      let D := uDiagSign n k
      let C := uGrpMul (uGrpMul (uGrpMul V D) (uGrpInv V)) (uGrpInv D)
      have hρC : ((rhoWedge2 n).toFun C).mat = cmatOne (choose2 n) := by
        have hcomm_ρ : cmatMul ((rhoWedge2 n).toFun V).mat ((rhoWedge2 n).toFun D).mat =
                       cmatMul ((rhoWedge2 n).toFun D).mat ((rhoWedge2 n).toFun V).mat := by
          funext p q
          dsimp [cmatMul]
          have hL : csum (choose2 n) (fun l => ((rhoWedge2 n).toFun V).mat p l * ((rhoWedge2 n).toFun D).mat l q) =
              if p = q then
                (if (finToPair n (swapIdx p01 p12 p)).1 = f0 ∨ (finToPair n (swapIdx p01 p12 p)).2 = f0 then -1 else 1) *
                (if (finToPair n q).1 = k ∨ (finToPair n q).2 = k then -1 else 1)
              else 0 := by
            trans (csum (choose2 n) (fun l => if l = q then
                (if p = q then
                  (if (finToPair n (swapIdx p01 p12 p)).1 = f0 ∨ (finToPair n (swapIdx p01 p12 p)).2 = f0 then -1 else 1) *
                  (if (finToPair n q).1 = k ∨ (finToPair n q).2 = k then -1 else 1)
                else 0) else 0))
            · apply csum_congr; intro l
              rw [← hV, hM_diag p l, wedge2_uDiagSign k l q]
              by_cases h : l = q
              · subst h; by_cases hpq : p = l <;> simp [hpq]
              · simp [h]
            · exact csum_single q _
          have hR : csum (choose2 n) (fun l => ((rhoWedge2 n).toFun D).mat p l * ((rhoWedge2 n).toFun V).mat l q) =
              if p = q then
                (if (finToPair n p).1 = k ∨ (finToPair n p).2 = k then -1 else 1) *
                (if (finToPair n (swapIdx p01 p12 q)).1 = f0 ∨ (finToPair n (swapIdx p01 p12 q)).2 = f0 then -1 else 1)
              else 0 := by
            trans (csum (choose2 n) (fun l => if p = l then
                (if p = q then
                  (if (finToPair n p).1 = k ∨ (finToPair n p).2 = k then -1 else 1) *
                  (if (finToPair n (swapIdx p01 p12 q)).1 = f0 ∨ (finToPair n (swapIdx p01 p12 q)).2 = f0 then -1 else 1)
                else 0) else 0))
            · apply csum_congr; intro l
              rw [← hV, hM_diag l q, wedge2_uDiagSign k p l]
              by_cases h : p = l
              · subst h; by_cases hpq : p = q <;> simp [hpq]
              · simp [h]
            · exact csum_single_symm p _
          rw [hL, hR]
          by_cases hpq : p = q
          · subst hpq; simp [mul_comm]
          · simp [hpq]
        have h1 := (rhoWedge2 n).map_mul (uGrpMul (uGrpMul V D) (uGrpInv V)) (uGrpInv D) C rfl
        have h2 := (rhoWedge2 n).map_mul (uGrpMul V D) (uGrpInv V) (uGrpMul (uGrpMul V D) (uGrpInv V)) rfl
        have h3 := (rhoWedge2 n).map_mul V D (uGrpMul V D) rfl
        rw [← h1, ← h2, ← h3, hcomm_ρ, rep_map_inv, rep_map_inv,
            cmatMul_assoc ((rhoWedge2 n).toFun D).mat,
            ((rhoWedge2 n).toFun V).mul_adj, cmatMul_one,
            ((rhoWedge2 n).toFun D).mul_adj]
      rcases (rhoWedge2_kernel hn C).1 hρC with hpos | hneg
      · -- V D V† D† = I => V D = D V
        have h1 : cmatMul (cmatMul (cmatMul V.mat D.mat) (cmatAdjoint V.mat)) (cmatAdjoint D.mat) =
                  cmatOne n := hpos
        have h2 := congrArg (fun X => cmatMul (cmatMul X D.mat) V.mat) h1
        rw [cmatOne_mul, cmatMul_assoc (cmatMul (cmatMul V.mat D.mat) (cmatAdjoint V.mat)),
            D.adj_mul, cmatMul_one, cmatMul_assoc, V.adj_mul, cmatMul_one] at h2
        exact h2
      · -- V D V† D† = -I => V D V† = -D, impossible by trace (n - 2 ≠ -(n - 2) for n ≥ 4)
        have h1 : cmatMul (cmatMul (cmatMul V.mat D.mat) (cmatAdjoint V.mat)) (cmatAdjoint D.mat) =
                  cmatScalar n (-1) := hneg
        have h2 := congrArg (fun X => cmatMul X D.mat) h1
        rw [cmatMul_assoc (cmatMul (cmatMul V.mat D.mat) (cmatAdjoint V.mat)),
            D.adj_mul, cmatMul_one, cmatScalar_mul] at h2
        have htr := congrArg cmatTrace h2
        rw [cmatTrace_mul_comm, ← cmatMul_assoc, V.adj_mul, cmatOne_mul] at htr
        have htrD : cmatTrace D.mat = (n : ℂ) - 2 := by
          dsimp [cmatTrace, D, uDiagSign]
          have h1' : csum n (fun i => (if i = k then (-1 : ℂ) else 1)) =
                     csum n (fun _ => (1 : ℂ)) - csum n (fun i => if i = k then (2 : ℂ) else 0) := by
            rw [← csum_sub]
            apply csum_congr; intro i; by_cases h : i = k <;> simp [h]; norm_num
          have hones : ∀ m : Nat, csum m (fun _ => (1 : ℂ)) = (m : ℂ) := by
            intro m; induction m with
            | zero => simp [csum]
            | succ r ihr => dsimp [csum]; rw [ihr]; push_cast; rfl
          have h0 : csum n (fun i => if i = i then (if i = k then (-1 : ℂ) else 1) else 0) =
                    csum n (fun i => if i = k then (-1 : ℂ) else 1) :=
            csum_congr (fun i => by simp)
          rw [h0, h1', hones n, csum_single k (2 : ℂ)]
        have htrNeg : cmatTrace (fun i j => (-1 : ℂ) * D.mat i j) = -cmatTrace D.mat := by
          dsimp [cmatTrace]; rw [csum_mul_left, neg_one_mul]
        rw [htrNeg, htrD] at htr
        have h2n : (2 : ℂ) * ((n : ℂ) - 2) = 0 := by
          rw [two_mul]
          calc ((n : ℂ) - 2) + ((n : ℂ) - 2) = ((n : ℂ) - 2) + -((n : ℂ) - 2) := by rw [← htr]
            _ = 0 := add_neg_cancel _
        have hn2 : (n : ℂ) - 2 = 0 := (mul_eq_zero.1 h2n).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
        have hre := congrArg Complex.re hn2
        simp at hre
        have hne : (n : ℝ) ≠ 2 := by
          intro h
          have : n = 2 := by exact_mod_cast h
          omega
        exact False.elim (hne (sub_eq_zero.1 hre))
    intro a b hab
    have hc := congrFun (congrFun (hV_comm_D a) a) b
    dsimp [cmatMul, uDiagSign] at hc
    have hL : csum n (fun l => V.mat a l * (if l = b then (if l = a then (-1 : ℂ) else 1) else 0)) = V.mat a b := by
      trans (csum n (fun l => if l = b then V.mat a b else 0))
      · exact csum_congr (fun l => by by_cases h : l = b <;> simp [h, hab.symm])
      · exact csum_single b _
    have hR : csum n (fun l => (if a = l then (if a = a then (-1 : ℂ) else 1) else 0) * V.mat l b) = -V.mat a b := by
      trans (csum n (fun l => if a = l then -V.mat a b else 0))
      · exact csum_congr (fun l => by by_cases h : a = l <;> simp [h])
      · exact csum_single_symm a _
    rw [hL, hR] at hc
    have h2 : (2 : ℂ) * V.mat a b = 0 := by
      rw [two_mul]
      calc V.mat a b + V.mat a b = V.mat a b + (-V.mat a b) := by rw [← hc]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
  -- Plucker relation for diagonal V: ρ(V)_{01,01} * ρ(V)_{23,23} = ρ(V)_{02,02} * ρ(V)_{13,13}
  have hdiag_val : ∀ (a b : Fin n) (hab : a.val < b.val),
      ((rhoWedge2 n).toFun V).mat (pairToFin n a b hab) (pairToFin n a b hab) = V.mat a a * V.mat b b := by
    intro a b hab
    dsimp [rhoWedge2, wedge2Mat]
    rw [finToPair_pairToFin]
    have hne : a ≠ b := fun h => Nat.ne_of_lt hab (congrArg Fin.val h)
    simp [hV_diag a b hne]
  have hplucker : ((rhoWedge2 n).toFun V).mat p01 p01 * ((rhoWedge2 n).toFun V).mat p23 p23 =
                  ((rhoWedge2 n).toFun V).mat p02 p02 * ((rhoWedge2 n).toFun V).mat p13 p13 := by
    rw [hdiag_val f0 f1 _, hdiag_val f2 f3 _, hdiag_val f0 f2 _, hdiag_val f1 f3 _]
    ring
  -- Evaluate the same 4 diagonal entries of M = g * ρ(U) * g†
  have hp01_ne_p12 : p01 ≠ p12 := fun h => by
    have := congrArg (finToPair n) h; rw [finToPair_pairToFin, finToPair_pairToFin] at this
    have := congrArg (fun x => x.1.val) this; dsimp [f0, f1] at this; omega
  have hp02_ne_p01 : p02 ≠ p01 := fun h => by
    have := congrArg (finToPair n) h; rw [finToPair_pairToFin, finToPair_pairToFin] at this
    have := congrArg (fun x => x.2.val) this; dsimp [f1, f2] at this; omega
  have hp02_ne_p12 : p02 ≠ p12 := fun h => by
    have := congrArg (finToPair n) h; rw [finToPair_pairToFin, finToPair_pairToFin] at this
    have := congrArg (fun x => x.1.val) this; dsimp [f0, f1] at this; omega
  have hp13_ne_p01 : p13 ≠ p01 := fun h => by
    have := congrArg (finToPair n) h; rw [finToPair_pairToFin, finToPair_pairToFin] at this
    have := congrArg (fun x => x.1.val) this; dsimp [f0, f1] at this; omega
  have hp13_ne_p12 : p13 ≠ p12 := fun h => by
    have := congrArg (finToPair n) h; rw [finToPair_pairToFin, finToPair_pairToFin] at this
    have := congrArg (fun x => x.2.val) this; dsimp [f2, f3] at this; omega
  have hp23_ne_p01 : p23 ≠ p01 := fun h => by
    have := congrArg (finToPair n) h; rw [finToPair_pairToFin, finToPair_pairToFin] at this
    have := congrArg (fun x => x.1.val) this; dsimp [f0, f2] at this; omega
  have hp23_ne_p12 : p23 ≠ p12 := fun h => by
    have := congrArg (finToPair n) h; rw [finToPair_pairToFin, finToPair_pairToFin] at this
    have := congrArg (fun x => x.1.val) this; dsimp [f1, f2] at this; omega
  have hf10 : f1 ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0, f1] at this; omega
  have hf20 : f2 ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0, f2] at this; omega
  have hf30 : f3 ≠ f0 := fun h => by have := congrArg Fin.val h; dsimp [f0, f3] at this; omega
  have hM01 : ((rhoWedge2 n).toFun V).mat p01 p01 = 1 := by
    rw [← hV, hM_diag p01 p01, if_pos rfl, swapIdx_left p01 p12, finToPair_pairToFin]
    simp [hf10, hf20]
  have hM23 : ((rhoWedge2 n).toFun V).mat p23 p23 = 1 := by
    rw [← hV, hM_diag p23 p23, if_pos rfl, swapIdx_ne hp23_ne_p01 hp23_ne_p12, finToPair_pairToFin]
    simp [hf20, hf30]
  have hM02 : ((rhoWedge2 n).toFun V).mat p02 p02 = -1 := by
    rw [← hV, hM_diag p02 p02, if_pos rfl, swapIdx_ne hp02_ne_p01 hp02_ne_p12, finToPair_pairToFin]
    simp
  have hM13 : ((rhoWedge2 n).toFun V).mat p13 p13 = 1 := by
    rw [← hV, hM_diag p13 p13, if_pos rfl, swapIdx_ne hp13_ne_p01 hp13_ne_p12, finToPair_pairToFin]
    simp [hf10, hf30]
  rw [hM01, hM23, hM02, hM13, mul_one, mul_one] at hplucker
  have h2 : (2 : ℂ) = 0 := by
    calc (2 : ℂ) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by rw [← hplucker]
      _ = 0 := add_neg_cancel 1
  exact (by norm_num : (2 : ℂ) ≠ 0) h2

private theorem part2_universal_wedge2 :
    ∀ n : Nat, 4 ≤ n →
      n < choose2 n ∧
      ∃ ρ : UnitaryRep n (choose2 n),
        IsIrrep ρ ∧
        HasScalarCommutant ρ ∧
        (∀ U : UnitaryGrp n,
          (ρ.toFun U).mat = cmatOne (choose2 n) ↔
            U.mat = cmatOne n ∨ U.mat = cmatScalar n (-1)) ∧
        (∃ g : UnitaryGrp (choose2 n), ¬ InImage ρ g) ∧
        (∃ (g : UnitaryGrp (choose2 n)) (U : UnitaryGrp n),
          ¬ ∃ V : UnitaryGrp n,
            cmatMul (cmatMul g.mat (ρ.toFun U).mat) (cmatAdjoint g.mat) = (ρ.toFun V).mat) := by
  intro n hn
  have hnn := rhoWedge2_not_normal hn
  refine ⟨lt_choose2_of_ge4 hn, rhoWedge2 n, rhoWedge2_isIrrep hn, rhoWedge2_scalarCommutant hn,
    rhoWedge2_kernel hn, ?_, hnn⟩
  rcases hnn with ⟨g, U, hnot⟩
  refine ⟨uGrpMul (uGrpMul g ((rhoWedge2 n).toFun U)) (uGrpInv g), ?_⟩
  rintro ⟨V, hV⟩
  exact hnot ⟨V, hV.symm⟩

/-! ### Section 5: Part 3 — Pfaffian Form `J₆` & Cartan Symmetric-Space Map for `R_{4,6} ⊂ U(6)` -/

/-- Exact 4×4 Laplace-expansion pairing of 4 column vectors `(v0, v1, v2, v3)`. -/
private def laplace4 (v0 v1 v2 v3 : Fin 4 → ℂ) : ℂ :=
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  let m := fun (u w : Fin 4 → ℂ) (r s : Fin 4) => u r * w s - w r * u s
  m v0 v1 f0 f1 * m v2 v3 f2 f3 -
  m v0 v1 f0 f2 * m v2 v3 f1 f3 +
  m v0 v1 f1 f2 * m v2 v3 f0 f3 +
  m v0 v1 f0 f3 * m v2 v3 f1 f2 -
  m v0 v1 f1 f3 * m v2 v3 f0 f2 +
  m v0 v1 f2 f3 * m v2 v3 f0 f1

private theorem laplace4_eq_det4 (A : CMat 4) :
    laplace4 (fun r => A r ⟨0, by decide⟩) (fun r => A r ⟨1, by decide⟩)
             (fun r => A r ⟨2, by decide⟩) (fun r => A r ⟨3, by decide⟩) = det4 A := by
  dsimp [laplace4, det4, det3]
  ring

private theorem laplace4_swap_01 (v0 v1 v2 v3 : Fin 4 → ℂ) :
    laplace4 v1 v0 v2 v3 = -laplace4 v0 v1 v2 v3 := by
  dsimp [laplace4]; ring

private theorem laplace4_swap_12 (v0 v1 v2 v3 : Fin 4 → ℂ) :
    laplace4 v0 v2 v1 v3 = -laplace4 v0 v1 v2 v3 := by
  dsimp [laplace4]; ring

private theorem laplace4_swap_23 (v0 v1 v2 v3 : Fin 4 → ℂ) :
    laplace4 v0 v1 v3 v2 = -laplace4 v0 v1 v2 v3 := by
  dsimp [laplace4]; ring

private theorem laplace4_eq_zero_of_02 {v0 v1 v2 v3 : Fin 4 → ℂ} (h : v0 = v2) :
    laplace4 v0 v1 v2 v3 = 0 := by
  subst h; dsimp [laplace4]; ring

private theorem laplace4_eq_zero_of_03 {v0 v1 v2 v3 : Fin 4 → ℂ} (h : v0 = v3) :
    laplace4 v0 v1 v2 v3 = 0 := by
  subst h; dsimp [laplace4]; ring

private theorem laplace4_eq_zero_of_12 {v0 v1 v2 v3 : Fin 4 → ℂ} (h : v1 = v2) :
    laplace4 v0 v1 v2 v3 = 0 := by
  subst h; dsimp [laplace4]; ring

private theorem laplace4_eq_zero_of_13 {v0 v1 v2 v3 : Fin 4 → ℂ} (h : v1 = v3) :
    laplace4 v0 v1 v2 v3 = 0 := by
  subst h; dsimp [laplace4]; ring

private theorem csum_6 (f : Fin 6 → ℂ) :
    csum 6 f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
               f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ := by
  dsimp [csum]
  rw [zero_add]
  rfl

private theorem cmatMul_pfaffianJ6 (W : CMat 6) (p q : Fin 6) :
    cmatMul (cmatMul (cmatTranspose W) pfaffianJ6) W p q =
      W ⟨0, by decide⟩ p * W ⟨5, by decide⟩ q -
      W ⟨1, by decide⟩ p * W ⟨4, by decide⟩ q +
      W ⟨2, by decide⟩ p * W ⟨3, by decide⟩ q +
      W ⟨3, by decide⟩ p * W ⟨2, by decide⟩ q -
      W ⟨4, by decide⟩ p * W ⟨1, by decide⟩ q +
      W ⟨5, by decide⟩ p * W ⟨0, by decide⟩ q := by
  dsimp only [cmatMul, cmatTranspose]
  rw [csum_6]
  simp only [csum_6, pfaffianJ6]
  ring

private theorem pfaffian_entry_eq_laplace4 (A : CMat 4) (p q : Fin 6) :
    cmatMul (cmatMul (cmatTranspose (fun i j => wedge2Mat A i j : CMat 6)) pfaffianJ6)
            (fun i j => wedge2Mat A i j : CMat 6) p q =
      laplace4 (fun r => A r (finToPair 4 p).1) (fun r => A r (finToPair 4 p).2)
               (fun r => A r (finToPair 4 q).1) (fun r => A r (finToPair 4 q).2) := by
  let W : CMat 6 := fun i j => wedge2Mat A i j
  rw [cmatMul_pfaffianJ6 W p q]
  have hw0 : ∀ r : Fin 6, W ⟨0, by decide⟩ r =
      A ⟨0, by decide⟩ (finToPair 4 r).1 * A ⟨1, by decide⟩ (finToPair 4 r).2 -
      A ⟨0, by decide⟩ (finToPair 4 r).2 * A ⟨1, by decide⟩ (finToPair 4 r).1 := fun _ => rfl
  have hw1 : ∀ r : Fin 6, W ⟨1, by decide⟩ r =
      A ⟨0, by decide⟩ (finToPair 4 r).1 * A ⟨2, by decide⟩ (finToPair 4 r).2 -
      A ⟨0, by decide⟩ (finToPair 4 r).2 * A ⟨2, by decide⟩ (finToPair 4 r).1 := fun _ => rfl
  have hw2 : ∀ r : Fin 6, W ⟨2, by decide⟩ r =
      A ⟨1, by decide⟩ (finToPair 4 r).1 * A ⟨2, by decide⟩ (finToPair 4 r).2 -
      A ⟨1, by decide⟩ (finToPair 4 r).2 * A ⟨2, by decide⟩ (finToPair 4 r).1 := fun _ => rfl
  have hw3 : ∀ r : Fin 6, W ⟨3, by decide⟩ r =
      A ⟨0, by decide⟩ (finToPair 4 r).1 * A ⟨3, by decide⟩ (finToPair 4 r).2 -
      A ⟨0, by decide⟩ (finToPair 4 r).2 * A ⟨3, by decide⟩ (finToPair 4 r).1 := fun _ => rfl
  have hw4 : ∀ r : Fin 6, W ⟨4, by decide⟩ r =
      A ⟨1, by decide⟩ (finToPair 4 r).1 * A ⟨3, by decide⟩ (finToPair 4 r).2 -
      A ⟨1, by decide⟩ (finToPair 4 r).2 * A ⟨3, by decide⟩ (finToPair 4 r).1 := fun _ => rfl
  have hw5 : ∀ r : Fin 6, W ⟨5, by decide⟩ r =
      A ⟨2, by decide⟩ (finToPair 4 r).1 * A ⟨3, by decide⟩ (finToPair 4 r).2 -
      A ⟨2, by decide⟩ (finToPair 4 r).2 * A ⟨3, by decide⟩ (finToPair 4 r).1 := fun _ => rfl
  rw [hw0 p, hw5 q, hw1 p, hw4 q, hw2 p, hw3 q, hw3 p, hw2 q, hw4 p, hw1 q, hw5 p, hw0 q]
  rfl

private theorem laplace4_pair_eq_pfaffian (A : CMat 4) (p q : Fin 6) :
    laplace4 (fun r => A r (finToPair 4 p).1) (fun r => A r (finToPair 4 p).2)
             (fun r => A r (finToPair 4 q).1) (fun r => A r (finToPair 4 q).2) =
      det4 A * pfaffianJ6 p q := by
  have hcheck : ∀ (a b c d : Fin 4),
      (a = c ∨ a = d ∨ b = c ∨ b = d) →
      laplace4 (fun r => A r a) (fun r => A r b) (fun r => A r c) (fun r => A r d) = 0 := by
    rintro a b c d (rfl | rfl | rfl | rfl)
    · exact laplace4_eq_zero_of_02 rfl
    · exact laplace4_eq_zero_of_03 rfl
    · exact laplace4_eq_zero_of_12 rfl
    · exact laplace4_eq_zero_of_13 rfl
  rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
  match pv, qv with
  | 0, 5 => exact (laplace4_eq_det4 A).trans (mul_one (det4 A)).symm
  | 5, 0 =>
    change laplace4 (fun r => A r ⟨2, by decide⟩) (fun r => A r ⟨3, by decide⟩)
                    (fun r => A r ⟨0, by decide⟩) (fun r => A r ⟨1, by decide⟩) = det4 A * 1
    rw [laplace4_swap_12, laplace4_swap_01, laplace4_swap_23, laplace4_swap_12,
        neg_neg, neg_neg, laplace4_eq_det4 A, mul_one]
  | 1, 4 =>
    change laplace4 (fun r => A r ⟨0, by decide⟩) (fun r => A r ⟨2, by decide⟩)
                    (fun r => A r ⟨1, by decide⟩) (fun r => A r ⟨3, by decide⟩) = det4 A * (-1)
    rw [laplace4_swap_12, laplace4_eq_det4 A, mul_neg_one]
  | 4, 1 =>
    change laplace4 (fun r => A r ⟨1, by decide⟩) (fun r => A r ⟨3, by decide⟩)
                    (fun r => A r ⟨0, by decide⟩) (fun r => A r ⟨2, by decide⟩) = det4 A * (-1)
    rw [laplace4_swap_12, laplace4_swap_01, laplace4_swap_23,
        neg_neg, laplace4_eq_det4 A, mul_neg_one]
  | 2, 3 =>
    change laplace4 (fun r => A r ⟨1, by decide⟩) (fun r => A r ⟨2, by decide⟩)
                    (fun r => A r ⟨0, by decide⟩) (fun r => A r ⟨3, by decide⟩) = det4 A * 1
    rw [laplace4_swap_12, laplace4_swap_01, neg_neg, laplace4_eq_det4 A, mul_one]
  | 3, 2 =>
    change laplace4 (fun r => A r ⟨0, by decide⟩) (fun r => A r ⟨3, by decide⟩)
                    (fun r => A r ⟨1, by decide⟩) (fun r => A r ⟨2, by decide⟩) = det4 A * 1
    rw [laplace4_swap_12, laplace4_swap_23, neg_neg, laplace4_eq_det4 A, mul_one]
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 3 | 3, 4 | 3, 5
  | 4, 0 | 4, 2 | 4, 3 | 4, 4 | 4, 5
  | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
    rw [hcheck _ _ _ _ (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))]; exact (mul_zero (det4 A)).symm
  | _ + 6, _ => omega
  | _, _ + 6 => omega

private theorem pfaffian_invariance (A : CMat 4) :
    cmatMul (cmatMul (cmatTranspose (wedge2Mat A : CMat 6)) pfaffianJ6) (wedge2Mat A : CMat 6) =
      fun p q => det4 A * pfaffianJ6 p q := by
  funext p q
  exact (pfaffian_entry_eq_laplace4 A p q).trans (laplace4_pair_eq_pfaffian A p q)

private theorem pfaffianJ6_adj : cmatAdjoint pfaffianJ6 = pfaffianJ6 := by
  funext i j
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  dsimp [cmatAdjoint, pfaffianJ6]
  match iv, jv with
  | 0, 5 | 5, 0 | 1, 4 | 4, 1 | 2, 3 | 3, 2 => simp
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 3 | 3, 4 | 3, 5
  | 4, 0 | 4, 2 | 4, 3 | 4, 4 | 4, 5
  | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => simp
  | _ + 6, _ => omega
  | _, _ + 6 => omega

private theorem pfaffianJ6_mul_self : cmatMul pfaffianJ6 pfaffianJ6 = cmatOne 6 := by
  funext i j
  dsimp only [cmatMul]
  rw [csum_6]
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 =>
    simp [pfaffianJ6, cmatOne]
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
    simp [pfaffianJ6, cmatOne]
  | _ + 6, _ => omega
  | _, _ + 6 => omega

private theorem normSq_det4_unitary (U : UnitaryGrp 4) : Complex.normSq (det4 U.mat) = 1 := by
  let M : CMat 6 := ((rhoWedge2 4).toFun U).mat
  have hP : cmatMul (cmatMul (cmatTranspose M) pfaffianJ6) M = fun i j => det4 U.mat * pfaffianJ6 i j :=
    pfaffian_invariance U.mat
  have hM_adj : cmatMul (cmatAdjoint M) M = cmatOne 6 := ((rhoWedge2 4).toFun U).adj_mul
  have hM_mul : cmatMul M (cmatAdjoint M) = cmatOne 6 := ((rhoWedge2 4).toFun U).mul_adj
  have hMt_adj : cmatMul (cmatAdjoint (cmatTranspose M)) (cmatTranspose M) = cmatOne 6 := by
    rw [cmatAdjoint_transpose, ← cmatTranspose_mul, hM_mul, cmatTranspose_one]
  have hP_unit : cmatMul (cmatAdjoint (cmatMul (cmatMul (cmatTranspose M) pfaffianJ6) M))
                         (cmatMul (cmatMul (cmatTranspose M) pfaffianJ6) M) = cmatOne 6 := by
    calc cmatMul (cmatAdjoint (cmatMul (cmatMul (cmatTranspose M) pfaffianJ6) M))
                 (cmatMul (cmatMul (cmatTranspose M) pfaffianJ6) M)
        = cmatMul (cmatMul (cmatAdjoint M) (cmatMul pfaffianJ6 (cmatAdjoint (cmatTranspose M))))
                  (cmatMul (cmatMul (cmatTranspose M) pfaffianJ6) M) := by
          rw [cmatAdjoint_mul, cmatAdjoint_mul, pfaffianJ6_adj]
      _ = cmatMul (cmatAdjoint M)
            (cmatMul pfaffianJ6
              (cmatMul (cmatMul (cmatAdjoint (cmatTranspose M)) (cmatTranspose M))
                       (cmatMul pfaffianJ6 M))) := by
          simp only [cmatMul_assoc]
      _ = cmatMul (cmatAdjoint M) (cmatMul (cmatMul pfaffianJ6 pfaffianJ6) M) := by
          rw [hMt_adj, cmatOne_mul, ← cmatMul_assoc pfaffianJ6]
      _ = cmatOne 6 := by
          rw [pfaffianJ6_mul_self, cmatOne_mul, hM_adj]
  rw [hP] at hP_unit
  have hRHS : cmatMul (cmatAdjoint (fun i j => det4 U.mat * pfaffianJ6 i j))
                      (fun i j => det4 U.mat * pfaffianJ6 i j) =
              fun i j => (starRingEnd ℂ (det4 U.mat) * det4 U.mat) * cmatOne 6 i j := by
    have hadj : cmatAdjoint (fun i j => det4 U.mat * pfaffianJ6 i j) =
                fun i j => starRingEnd ℂ (det4 U.mat) * pfaffianJ6 i j := by
      funext i j; dsimp [cmatAdjoint]; rw [map_mul]
      have := congrFun (congrFun pfaffianJ6_adj i) j
      dsimp [cmatAdjoint] at this; rw [this]
    rw [hadj, cmatMul_smul_left, cmatMul_smul_right, pfaffianJ6_mul_self]
    funext i j; ring
  rw [hRHS] at hP_unit
  have h00 := congrFun (congrFun hP_unit ⟨0, by decide⟩) ⟨0, by decide⟩
  dsimp [cmatOne] at h00
  simp at h00
  exact (normSq_eq_one_iff _).1 h00

private theorem part3_exceptional_sym_space :
    ∃ ρ : UnitaryRep 4 6,
      IsIrrep ρ ∧
      HasScalarCommutant ρ ∧
      (∀ U : UnitaryGrp 4,
        (ρ.toFun U).mat = cmatOne 6 ↔ U.mat = cmatOne 4 ∨ U.mat = cmatScalar 4 (-1)) ∧
      (∀ U : UnitaryGrp 4,
        cmatMul (cmatMul (cmatTranspose (ρ.toFun U).mat) pfaffianJ6) (ρ.toFun U).mat =
          fun i j => det4 U.mat * pfaffianJ6 i j) ∧
      (∀ g₁ g₂ : UnitaryGrp 6, SameCoset ρ g₁ g₂ →
        ∃ z : ℂ, Complex.normSq z = 1 ∧
          cartanMap6 g₂ = fun i j => z * cartanMap6 g₁ i j) ∧
      (∃ g₁ g₂ : UnitaryGrp 6,
        ∀ z : ℂ, cartanMap6 g₂ ≠ fun i j => z * cartanMap6 g₁ i j) := by
  refine ⟨rhoWedge2 4, rhoWedge2_isIrrep (by decide), rhoWedge2_scalarCommutant (by decide),
    rhoWedge2_kernel (by decide), fun U => pfaffian_invariance U.mat, ?_, ?_⟩
  · intro g₁ g₂ ⟨U, hU⟩
    let M : CMat 6 := ((rhoWedge2 4).toFun U).mat
    have hU' : cmatMul (cmatAdjoint g₁.mat) g₂.mat = M := hU
    have hg2 : g₂.mat = cmatMul g₁.mat M := by
      rw [← hU', ← cmatMul_assoc, g₁.mul_adj, cmatOne_mul]
    let Ut := uGrpTranspose U
    refine ⟨det4 Ut.mat, normSq_det4_unitary Ut, ?_⟩
    have hpf : cmatMul (cmatMul M pfaffianJ6) (cmatTranspose M) =
               fun i j => det4 Ut.mat * pfaffianJ6 i j := by
      have h := pfaffian_invariance Ut.mat
      dsimp [Ut, uGrpTranspose] at h
      rw [wedge2Mat_transpose] at h
      exact h
    dsimp [cartanMap6]
    rw [hg2, cmatTranspose_mul,
        cmatMul_assoc g₁.mat M pfaffianJ6,
        cmatMul_assoc g₁.mat (cmatMul M pfaffianJ6),
        ← cmatMul_assoc (cmatMul M pfaffianJ6) (cmatTranspose M),
        hpf, cmatMul_smul_left, cmatMul_smul_right, cmatMul_assoc]
  · refine ⟨uGrpOne 6, uDiagI 6 ⟨0, by decide⟩, fun z hz => ?_⟩
    have hcart1 : cartanMap6 (uGrpOne 6) = pfaffianJ6 := by
      dsimp only [cartanMap6, uGrpOne]
      rw [cmatOne_mul, cmatTranspose_one, cmatMul_one]
    have hcartI : ∀ i j : Fin 6, cartanMap6 (uDiagI 6 ⟨0, by decide⟩) i j =
        (if i = ⟨0, by decide⟩ then Complex.I else 1) * pfaffianJ6 i j *
        (if j = ⟨0, by decide⟩ then Complex.I else 1) := by
      intro i j
      dsimp only [cartanMap6, uDiagI, cmatMul, cmatTranspose]
      have hinner : ∀ k : Fin 6,
          csum 6 (fun l => (if i = l then (if i = ⟨0, by decide⟩ then Complex.I else 1) else 0) * pfaffianJ6 l k) =
            (if i = ⟨0, by decide⟩ then Complex.I else 1) * pfaffianJ6 i k := by
        intro k
        trans (csum 6 (fun l => if i = l then (if i = ⟨0, by decide⟩ then Complex.I else 1) * pfaffianJ6 l k else 0))
        · exact csum_congr (fun l => by by_cases h : i = l <;> simp [h])
        · exact csum_ite_eq' i (fun l => (if i = ⟨0, by decide⟩ then Complex.I else 1) * pfaffianJ6 l k)
      trans (csum 6 (fun k => if j = k then
          (if i = ⟨0, by decide⟩ then Complex.I else 1) * pfaffianJ6 i k *
          (if j = ⟨0, by decide⟩ then Complex.I else 1) else 0))
      · apply csum_congr; intro k
        rw [hinner k]
        by_cases h : j = k
        · subst h; simp
        · simp [h]
      · exact csum_ite_eq' j (fun k =>
          (if i = ⟨0, by decide⟩ then Complex.I else 1) * pfaffianJ6 i k *
          (if j = ⟨0, by decide⟩ then Complex.I else 1))
    have h05 := congrFun (congrFun hz ⟨0, by decide⟩) ⟨5, by decide⟩
    have h14 := congrFun (congrFun hz ⟨1, by decide⟩) ⟨4, by decide⟩
    rw [hcartI, hcart1] at h05 h14
    have hp05 : pfaffianJ6 ⟨0, by decide⟩ ⟨5, by decide⟩ = 1 := rfl
    have hp14 : pfaffianJ6 ⟨1, by decide⟩ ⟨4, by decide⟩ = -1 := rfl
    rw [hp05] at h05
    rw [hp14] at h14
    simp at h05 h14
    have hz1 : z = 1 := h14.symm
    rw [hz1] at h05
    have hre := congrArg Complex.re h05
    simp at hre

end OMA.P_mo_385252

theorem OMA.solution : type_of% @OMA.S_mo_385252.main :=
  ⟨OMA.P_mo_385252.part1a_center_unitary,
   OMA.P_mo_385252.part1b_schur_centralizer_and_coset,
   OMA.P_mo_385252.part2_universal_wedge2,
   OMA.P_mo_385252.part3_exceptional_sym_space⟩
