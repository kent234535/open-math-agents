import OMAStatements.S_mo_207100

/-!
# Proof of `mo-207100`: Subfactor Spin Models and Statistical-Mechanics Spin Models

First-principles, zero-`Classical.choice` proof of `OMA.S_mo_207100.main` over `Mathlib.Init`:
1. Exact commutative ring algebra on Gaussian integers `CInt = ℤ[i]` and finite sums `sumCInt`.
2. Part 1 (`Part1CommutingSquare`): exact trace cyclicity `tr(H* A H) = (n · c) · tr(A)` and the
   subfactor commuting square identity `E_Δ(H · E_Δ(H* A H) · H*) = (n · c²) · tr(A) · I_n`.
3. Part 2 (`Part2StatMechBridge`): exact transfer-matrix identities for open chains (`chainPartFn`)
   and periodic cycles (`cyclePartFn`) via `List.finRange` summation and matrix associativity.
4. Part 3 (`Part3TypeIIAndConcreteModels`): equivalence of Jones Type II spin-model axioms with the
   complex Hadamard condition, explicit verification of `hadamard2` and `fourier4`, and exact
   2-cycle / 3-cycle Ising partition functions `2(x² + y²)` and `2(x³ + 3xy²)`.
5. Part 4 (`Part4JonesProjection`): exact idempotency, trace, and basic-construction conditional
   expectation identity for the rank-1 Jones projection `jonesProj n`.
-/

open OMA.S_mo_207100


/-! ### 1. Exact Ring Algebra on `CInt = ℤ[i]` -/

private theorem cint_ext {z w : CInt} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z
  cases w
  cases hre
  cases him
  rfl

private theorem cint_ofInt_inj {a b : Int} (h : CInt.ofInt a = CInt.ofInt b) : a = b := by
  exact congrArg CInt.re h

private theorem cint_add_zero (z : CInt) : CInt.add z CInt.zero = z := by
  cases z
  exact cint_ext (Int.add_zero _) (Int.add_zero _)

private theorem cint_zero_add (z : CInt) : CInt.add CInt.zero z = z := by
  cases z
  exact cint_ext (Int.zero_add _) (Int.zero_add _)

private theorem cint_add_comm (z w : CInt) : CInt.add z w = CInt.add w z := by
  cases z
  cases w
  exact cint_ext (Int.add_comm _ _) (Int.add_comm _ _)

private theorem cint_add_assoc (a b c : CInt) :
    CInt.add (CInt.add a b) c = CInt.add a (CInt.add b c) := by
  cases a
  cases b
  cases c
  exact cint_ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)

private theorem cint_mul_zero (z : CInt) : CInt.mul z CInt.zero = CInt.zero := by
  cases z with
  | mk r i =>
    apply cint_ext
    · change r * 0 - i * 0 = 0
      rw [Int.mul_zero, Int.mul_zero, Int.sub_self]
    · change r * 0 + i * 0 = 0
      rw [Int.mul_zero, Int.mul_zero, Int.add_zero]

private theorem cint_zero_mul (z : CInt) : CInt.mul CInt.zero z = CInt.zero := by
  cases z with
  | mk r i =>
    apply cint_ext
    · change 0 * r - 0 * i = 0
      rw [Int.zero_mul, Int.zero_mul, Int.sub_self]
    · change 0 * i + 0 * r = 0
      rw [Int.zero_mul, Int.zero_mul, Int.add_zero]

private theorem cint_mul_one (z : CInt) : CInt.mul z CInt.one = z := by
  cases z with
  | mk r i =>
    apply cint_ext
    · change r * 1 - i * 0 = r
      rw [Int.mul_one, Int.mul_zero, Int.sub_zero]
    · change r * 0 + i * 1 = i
      rw [Int.mul_zero, Int.mul_one, Int.zero_add]

private theorem cint_one_mul (z : CInt) : CInt.mul CInt.one z = z := by
  cases z with
  | mk r i =>
    apply cint_ext
    · change 1 * r - 0 * i = r
      rw [Int.one_mul, Int.zero_mul, Int.sub_zero]
    · change 1 * i + 0 * r = i
      rw [Int.one_mul, Int.zero_mul, Int.add_zero]

private theorem cint_mul_comm (z w : CInt) : CInt.mul z w = CInt.mul w z := by
  cases z with
  | mk a b =>
    cases w with
    | mk c d =>
      apply cint_ext
      · change a * c - b * d = c * a - d * b
        rw [Int.mul_comm a c, Int.mul_comm b d]
      · change a * d + b * c = c * b + d * a
        rw [Int.mul_comm a d, Int.mul_comm b c, Int.add_comm]

private theorem cint_mul_add (a b c : CInt) :
    CInt.mul a (CInt.add b c) = CInt.add (CInt.mul a b) (CInt.mul a c) := by
  cases a with
  | mk a1 a2 =>
    cases b with
    | mk b1 b2 =>
      cases c with
      | mk c1 c2 =>
        apply cint_ext
        · change a1 * (b1 + c1) - a2 * (b2 + c2) = (a1 * b1 - a2 * b2) + (a1 * c1 - a2 * c2)
          rw [Int.mul_add, Int.mul_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
              Int.neg_add]
          rw [Int.add_assoc, Int.add_left_comm (a1 * c1) (-(a2 * b2)) (-(a2 * c2)),
              ← Int.add_assoc]
        · change a1 * (b2 + c2) + a2 * (b1 + c1) = (a1 * b2 + a2 * b1) + (a1 * c2 + a2 * c1)
          rw [Int.mul_add, Int.mul_add]
          rw [Int.add_assoc, Int.add_left_comm (a1 * c2) (a2 * b1) (a2 * c1), ← Int.add_assoc]

private theorem cint_add_mul (a b c : CInt) :
    CInt.mul (CInt.add a b) c = CInt.add (CInt.mul a c) (CInt.mul b c) := by
  rw [cint_mul_comm, cint_mul_add, cint_mul_comm c a, cint_mul_comm c b]

private theorem cint_mul_assoc (a b c : CInt) :
    CInt.mul (CInt.mul a b) c = CInt.mul a (CInt.mul b c) := by
  cases a with
  | mk a1 a2 =>
    cases b with
    | mk b1 b2 =>
      cases c with
      | mk c1 c2 =>
        apply cint_ext
        · change (a1 * b1 - a2 * b2) * c1 - (a1 * b2 + a2 * b1) * c2 =
                 a1 * (b1 * c1 - b2 * c2) - a2 * (b1 * c2 + b2 * c1)
          rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add,
              Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
              Int.neg_add, Int.neg_add]
          rw [Int.add_assoc, Int.add_assoc,
              Int.add_left_comm (-(a2 * (b2 * c1))) (-(a1 * (b2 * c2))) (-(a2 * (b1 * c2))),
              Int.add_comm (-(a2 * (b2 * c1))) (-(a2 * (b1 * c2)))]
        · change (a1 * b1 - a2 * b2) * c2 + (a1 * b2 + a2 * b1) * c1 =
                 a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1 - b2 * c2)
          rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub,
              Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
          rw [Int.add_assoc, Int.add_assoc,
              Int.add_left_comm (-(a2 * (b2 * c2))) (a1 * (b2 * c1)) (a2 * (b1 * c1)),
              Int.add_comm (-(a2 * (b2 * c2))) (a2 * (b1 * c1))]

private theorem cint_mul_conj (z : CInt) :
    CInt.mul z (CInt.conj z) = CInt.ofInt z.normSq := by
  cases z with
  | mk r i =>
    apply cint_ext
    · change r * r - i * (-i) = r * r + i * i
      rw [Int.mul_neg, Int.sub_neg]
    · change r * (-i) + i * r = 0
      rw [Int.mul_neg, Int.mul_comm i r, Int.add_left_neg]

private theorem cint_ofInt_mul (a b : Int) :
    CInt.mul (CInt.ofInt a) (CInt.ofInt b) = CInt.ofInt (a * b) := by
  apply cint_ext
  · change a * b - 0 * 0 = a * b
    rw [Int.mul_zero, Int.sub_zero]
  · change a * 0 + 0 * b = 0
    rw [Int.mul_zero, Int.zero_mul, Int.add_zero]

/-! ### 2. Finite Sum (`sumCInt`) & List Sum (`listSumCInt`) Lemmas -/

private theorem sumCInt_congr {n : Nat} {f g : Fin n → CInt} (h : ∀ i, f i = g i) :
    sumCInt n f = sumCInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumCInt]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem sumCInt_zero (n : Nat) :
    sumCInt n (fun _ => CInt.zero) = CInt.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumCInt]
    rw [ih, cint_add_zero]

private theorem sumCInt_add (n : Nat) (f g : Fin n → CInt) :
    sumCInt n (fun i => CInt.add (f i) (g i)) = CInt.add (sumCInt n f) (sumCInt n g) := by
  induction n with
  | zero =>
    simp only [sumCInt]
    exact (cint_add_zero CInt.zero).symm
  | succ k ih =>
    simp only [sumCInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [cint_add_assoc, ← cint_add_assoc (sumCInt k (fun i => g i.castSucc)),
        cint_add_comm (sumCInt k (fun i => g i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩),
        cint_add_assoc (f ⟨k, Nat.lt_succ_self k⟩), ← cint_add_assoc]

private theorem sumCInt_mul_left (n : Nat) (c : CInt) (f : Fin n → CInt) :
    sumCInt n (fun i => CInt.mul c (f i)) = CInt.mul c (sumCInt n f) := by
  induction n with
  | zero =>
    simp only [sumCInt]
    exact (cint_mul_zero c).symm
  | succ k ih =>
    simp only [sumCInt]
    rw [ih (fun i => f i.castSucc), ← cint_mul_add]

private theorem sumCInt_mul_right (n : Nat) (f : Fin n → CInt) (c : CInt) :
    sumCInt n (fun i => CInt.mul (f i) c) = CInt.mul (sumCInt n f) c := by
  induction n with
  | zero =>
    simp only [sumCInt]
    exact (cint_zero_mul c).symm
  | succ k ih =>
    simp only [sumCInt]
    rw [ih (fun i => f i.castSucc), ← cint_add_mul]

private theorem sumCInt_swap (m n : Nat) (f : Fin m → Fin n → CInt) :
    sumCInt m (fun i => sumCInt n (fun j => f i j)) =
      sumCInt n (fun j => sumCInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumCInt]
    exact (sumCInt_zero n).symm
  | succ k ih =>
    simp only [sumCInt]
    rw [ih (fun i j => f i.castSucc j), ← sumCInt_add]

private theorem fin_castSucc_ne_last (k : Nat) (i : Fin k) :
    i.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
  intro h
  have hv : i.val = k := congrArg Fin.val h
  exact Nat.ne_of_lt i.isLt hv

private theorem sumCInt_ite_eq_left (n : Nat) (k : Fin n) (f : Fin n → CInt) :
    sumCInt n (fun i => if i = k then f i else CInt.zero) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumCInt]
    by_cases hk : k.val < m
    · let k' : Fin m := ⟨k.val, hk⟩
      have hkeq : k = k'.castSucc := by
        cases k
        rfl
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := by
        intro h
        have hv : m = k.val := congrArg Fin.val h
        exact Nat.ne_of_lt hk hv.symm
      rw [if_neg hne, cint_add_zero]
      have hcongr :
          sumCInt m (fun i => if i.castSucc = k then f i.castSucc else CInt.zero) =
            sumCInt m (fun i => if i = k' then f i.castSucc else CInt.zero) := by
        apply sumCInt_congr
        intro i
        by_cases hi : i = k'
        · subst hi
          rw [if_pos hkeq.symm, if_pos rfl]
        · have hi2 : i.castSucc ≠ k := by
            intro hc
            apply hi
            cases i
            cases k
            have hv := congrArg Fin.val hc
            simp only [Fin.castSucc, Fin.castAdd, Fin.castLE] at hv
            simp only [k']
            cases hv
            rfl
          rw [if_neg hi2, if_neg hi]
      rw [hcongr, ih k' (fun i => f i.castSucc), ← hkeq]
    · have hk_eq : k = ⟨m, Nat.lt_succ_self m⟩ := by
        cases k with
        | mk kv hlt =>
          have hge : m ≤ kv := Nat.le_of_not_lt hk
          have hle : kv ≤ m := Nat.le_of_lt_succ hlt
          have hv : kv = m := Nat.le_antisymm hle hge
          cases hv
          rfl
      rw [if_pos hk_eq.symm]
      have hzero :
          sumCInt m (fun i => if i.castSucc = k then f i.castSucc else CInt.zero) =
            sumCInt m (fun _ => CInt.zero) := by
        apply sumCInt_congr
        intro i
        rw [hk_eq, if_neg (fin_castSucc_ne_last m i)]
      rw [hzero, sumCInt_zero, cint_zero_add, ← hk_eq]

private theorem sumCInt_ite_eq_right (n : Nat) (k : Fin n) (f : Fin n → CInt) :
    sumCInt n (fun i => if k = i then f i else CInt.zero) = f k := by
  have hcongr :
      sumCInt n (fun i => if k = i then f i else CInt.zero) =
        sumCInt n (fun i => if i = k then f i else CInt.zero) := by
    apply sumCInt_congr
    intro i
    by_cases h : i = k
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun hc => h hc.symm), if_neg h]
  rw [hcongr, sumCInt_ite_eq_left]

private theorem sumCInt_const_one (n : Nat) :
    sumCInt n (fun _ => CInt.one) = CInt.ofInt n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumCInt]
    rw [ih]
    apply cint_ext
    · change (k : Int) + 1 = ((k + 1 : Nat) : Int)
      omega
    · change (0 : Int) + 0 = 0
      rfl

private theorem sumCInt_succ_left (n : Nat) (f : Fin (n + 1) → CInt) :
    sumCInt (n + 1) f = CInt.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumCInt n (fun i => f i.succ)) := by
  induction n with
  | zero =>
    simp only [sumCInt]
    rw [cint_zero_add, cint_add_zero]
  | succ k ih =>
    change CInt.add (sumCInt (k + 1) (fun i => f i.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
      CInt.add (f ⟨0, Nat.zero_lt_succ (k + 1)⟩)
        (CInt.add (sumCInt k (fun i => f i.castSucc.succ)) (f (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ))
    rw [ih (fun i => f i.castSucc), cint_add_assoc]
    rfl

private theorem listSumCInt_append (xs ys : List CInt) :
    listSumCInt (xs ++ ys) = CInt.add (listSumCInt xs) (listSumCInt ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, listSumCInt]
    exact (cint_zero_add _).symm
  | cons x xs ih =>
    simp only [List.cons_append, listSumCInt]
    rw [ih, cint_add_assoc]

private theorem listSumCInt_map_mul_left (c : CInt) (xs : List CInt) :
    listSumCInt (xs.map (CInt.mul c)) = CInt.mul c (listSumCInt xs) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, listSumCInt]
    exact (cint_mul_zero c).symm
  | cons x xs ih =>
    simp only [List.map_cons, listSumCInt]
    rw [ih, ← cint_mul_add]

private theorem listSumCInt_flatMap {α : Type} (xs : List α) (f : α → List CInt) :
    listSumCInt (xs.flatMap f) = listSumCInt (xs.map (fun x => listSumCInt (f x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, listSumCInt]
    rw [listSumCInt_append, ih]

private theorem listSumCInt_finRange (n : Nat) (f : Fin n → CInt) :
    listSumCInt ((List.finRange n).map f) = sumCInt n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, listSumCInt, sumCInt_succ_left]
    have hcomp : f ∘ Fin.succ = fun i => f i.succ := rfl
    rw [hcomp, ih (fun i => f i.succ)]
    rfl

/-! ### 3. Matrix Algebra Helpers -/

private theorem matMul_assoc {n : Nat} (A B C : Mat n) (j k : Fin n) :
    matMul (matMul A B) C j k = matMul A (matMul B C) j k := by
  simp only [matMul]
  have h1 :
      sumCInt n (fun r => CInt.mul (sumCInt n (fun s => CInt.mul (A j s) (B s r))) (C r k)) =
        sumCInt n (fun r => sumCInt n (fun s => CInt.mul (CInt.mul (A j s) (B s r)) (C r k))) := by
    apply sumCInt_congr
    intro r
    exact (sumCInt_mul_right n (fun s => CInt.mul (A j s) (B s r)) (C r k)).symm
  rw [h1, sumCInt_swap]
  apply sumCInt_congr
  intro s
  rw [← sumCInt_mul_left]
  apply sumCInt_congr
  intro r
  exact cint_mul_assoc (A j s) (B s r) (C r k)

private theorem matMul_one_left {n : Nat} (A : Mat n) (j k : Fin n) :
    matMul (matOne n) A j k = A j k := by
  simp only [matMul, matOne]
  have hcongr :
      sumCInt n (fun r => CInt.mul (if j = r then CInt.one else CInt.zero) (A r k)) =
        sumCInt n (fun r => if j = r then A r k else CInt.zero) := by
    apply sumCInt_congr
    intro r
    by_cases h : j = r
    · rw [if_pos h, if_pos h, cint_one_mul]
    · rw [if_neg h, if_neg h, cint_zero_mul]
  rw [hcongr, sumCInt_ite_eq_right]

private theorem matMul_one_right {n : Nat} (A : Mat n) (j k : Fin n) :
    matMul A (matOne n) j k = A j k := by
  simp only [matMul, matOne]
  have hcongr :
      sumCInt n (fun r => CInt.mul (A j r) (if r = k then CInt.one else CInt.zero)) =
        sumCInt n (fun r => if r = k then A j r else CInt.zero) := by
    apply sumCInt_congr
    intro r
    by_cases h : r = k
    · rw [if_pos h, if_pos h, cint_mul_one]
    · rw [if_neg h, if_neg h, cint_mul_zero]
  rw [hcongr, sumCInt_ite_eq_left]

private theorem matPow_comm {n : Nat} (W : Mat n) (L : Nat) (a b : Fin n) :
    matMul (matPow W L) W a b = matMul W (matPow W L) a b := by
  induction L generalizing a b with
  | zero =>
    simp only [matPow]
    rw [matMul_one_left, matMul_one_right]
  | succ k ih =>
    simp only [matPow]
    rw [matMul_assoc]
    have hmul :
        matMul (matPow W k) (matMul W W) a b = matMul (matMul (matPow W k) W) W a b :=
      (matMul_assoc (matPow W k) W W a b).symm
    rw [hmul]
    have hleft :
        matMul (matMul (matPow W k) W) W a b = matMul (matMul W (matPow W k)) W a b := by
      change sumCInt n (fun r => CInt.mul (matMul (matPow W k) W a r) (W r b)) =
        sumCInt n (fun r => CInt.mul (matMul W (matPow W k) a r) (W r b))
      apply sumCInt_congr
      intro r
      rw [ih a r]
    rw [hleft, matMul_assoc]

/-! ### 4. Part 1: Exact Complex Hadamard Commuting Square -/

private theorem part1_trace_cyclicity
    (n : Nat) (c : Int) (H A : Mat n) (hH : IsComplexHadamard n c H) :
    matTrace (matMul (matAdj H) (matMul A H)) =
      CInt.mul (CInt.ofInt ((n : Int) * c)) (matTrace A) := by
  simp only [matTrace, matMul]
  have h1 :
      sumCInt n (fun r =>
          sumCInt n (fun s =>
            CInt.mul (matAdj H r s) (sumCInt n (fun t => CInt.mul (A s t) (H t r))))) =
        sumCInt n (fun r =>
          sumCInt n (fun s =>
            sumCInt n (fun t => CInt.mul (matAdj H r s) (CInt.mul (A s t) (H t r))))) := by
    apply sumCInt_congr
    intro r
    apply sumCInt_congr
    intro s
    exact (sumCInt_mul_left n (matAdj H r s) (fun t => CInt.mul (A s t) (H t r))).symm
  rw [h1, sumCInt_swap]
  have h2 :
      sumCInt n (fun s =>
          sumCInt n (fun r =>
            sumCInt n (fun t => CInt.mul (matAdj H r s) (CInt.mul (A s t) (H t r))))) =
        sumCInt n (fun s =>
          sumCInt n (fun t =>
            CInt.mul (A s t) (matMul H (matAdj H) t s))) := by
    apply sumCInt_congr
    intro s
    rw [sumCInt_swap]
    apply sumCInt_congr
    intro t
    simp only [matMul]
    rw [← sumCInt_mul_left]
    apply sumCInt_congr
    intro r
    rw [cint_mul_comm (matAdj H r s), cint_mul_assoc]
  rw [h2]
  have h3 :
      sumCInt n (fun s => sumCInt n (fun t => CInt.mul (A s t) (matMul H (matAdj H) t s))) =
        sumCInt n (fun s => CInt.mul (CInt.ofInt ((n : Int) * c)) (A s s)) := by
    apply sumCInt_congr
    intro s
    have hinner :
        sumCInt n (fun t => CInt.mul (A s t) (matMul H (matAdj H) t s)) =
          sumCInt n (fun t =>
            if t = s then CInt.mul (CInt.ofInt ((n : Int) * c)) (A s t) else CInt.zero) := by
      apply sumCInt_congr
      intro t
      rw [hH.2 t s]
      simp only [matSmul, matOne]
      by_cases hts : t = s
      · rw [if_pos hts, if_pos hts, cint_mul_one, cint_mul_comm]
      · rw [if_neg hts, if_neg hts, cint_mul_zero, cint_mul_zero]
    rw [hinner, sumCInt_ite_eq_left]
  rw [h3, sumCInt_mul_left]

private theorem prove_part1 : Part1CommutingSquare := by
  intro n c H A hH
  have htr := part1_trace_cyclicity n c H A hH
  refine ⟨htr, ?_⟩
  intro j k
  by_cases hjk : j = k
  · subst hjk
    simp only [expDiag, matSmul, matOne, if_true, cint_mul_one]
    change sumCInt n (fun r =>
        CInt.mul (H j r)
          (sumCInt n (fun s =>
            CInt.mul (if r = s then matMul (matAdj H) (matMul A H) r r else CInt.zero)
              (matAdj H s j)))) =
      CInt.mul (CInt.ofInt ((n : Int) * c * c)) (matTrace A)
    have h1 :
        sumCInt n (fun r =>
            CInt.mul (H j r)
              (sumCInt n (fun s =>
                CInt.mul (if r = s then matMul (matAdj H) (matMul A H) r r else CInt.zero)
                  (matAdj H s j)))) =
          sumCInt n (fun r =>
            CInt.mul (CInt.ofInt c) (matMul (matAdj H) (matMul A H) r r)) := by
      apply sumCInt_congr
      intro r
      have hinner :
          sumCInt n (fun s =>
              CInt.mul (if r = s then matMul (matAdj H) (matMul A H) r r else CInt.zero)
                (matAdj H s j)) =
            CInt.mul (matMul (matAdj H) (matMul A H) r r) (matAdj H r j) := by
        have hcongr :
            sumCInt n (fun s =>
                CInt.mul (if r = s then matMul (matAdj H) (matMul A H) r r else CInt.zero)
                  (matAdj H s j)) =
              sumCInt n (fun s =>
                if r = s then CInt.mul (matMul (matAdj H) (matMul A H) r r) (matAdj H s j)
                else CInt.zero) := by
          apply sumCInt_congr
          intro s
          by_cases hrs : r = s
          · rw [if_pos hrs, if_pos hrs]
          · rw [if_neg hrs, if_neg hrs, cint_zero_mul]
        rw [hcongr, sumCInt_ite_eq_right]
      rw [hinner]
      rw [cint_mul_comm (matMul (matAdj H) (matMul A H) r r) (matAdj H r j),
          ← cint_mul_assoc]
      have hnorm : CInt.mul (H j r) (matAdj H r j) = CInt.ofInt c := by
        simp only [matAdj]
        rw [cint_mul_conj, hH.1 j r]
      rw [hnorm]
    rw [h1, sumCInt_mul_left]
    change CInt.mul (CInt.ofInt c) (matTrace (matMul (matAdj H) (matMul A H))) =
      CInt.mul (CInt.ofInt ((n : Int) * c * c)) (matTrace A)
    rw [htr, ← cint_mul_assoc, cint_ofInt_mul, Int.mul_comm c ((n : Int) * c)]
  · simp only [expDiag, matSmul, matOne, if_neg hjk, cint_mul_zero]

/-! ### 5. Part 2: Statistical-Mechanics Partition Functions & Transfer Matrix Bridge -/

private theorem prove_chainPartFn (n L : Nat) (W : Mat n) (a b : Fin n) :
    chainPartFn W L a b = matPow W (L + 1) a b := by
  induction L generalizing a with
  | zero =>
    simp only [chainPartFn, allSpins, List.map_cons, List.map_nil, chainWeight, listSumCInt,
               cint_add_zero, matPow]
    exact (matMul_one_left W a b).symm
  | succ k ih =>
    simp only [chainPartFn, allSpins]
    rw [List.map_flatMap, listSumCInt_flatMap]
    have hmap :
        (List.finRange n).map (fun s =>
            listSumCInt (((allSpins n k).map (fun rest => s :: rest)).map (chainWeight W a b))) =
          (List.finRange n).map (fun s => CInt.mul (W a s) (matPow W (k + 1) s b)) := by
      rw [List.map_inj_left]
      intro s _
      rw [List.map_map]
      have hcomp :
          (chainWeight W a b ∘ fun rest => s :: rest) =
            (CInt.mul (W a s) ∘ chainWeight W s b) := by
        funext rest
        rfl
      rw [hcomp, ← List.map_map, listSumCInt_map_mul_left]
      exact congrArg (CInt.mul (W a s)) (ih s)
    rw [hmap, listSumCInt_finRange]
    change matMul W (matPow W (k + 1)) a b = matMul (matPow W (k + 1)) W a b
    exact (matPow_comm W (k + 1) a b).symm

private theorem prove_part2 : Part2StatMechBridge := by
  refine ⟨prove_chainPartFn, ?_⟩
  intro n L W
  simp only [cyclePartFn, matTrace]
  apply sumCInt_congr
  intro a
  exact prove_chainPartFn n L W a a

/-! ### 6. Part 3: Type II Spin-Model Axioms & Concrete Ising / Fourier–Hadamard Models -/

private theorem fin2_forall (P : Fin 2 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) : ∀ x : Fin 2, P x := by
  intro x
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right hv))

private theorem fin4_forall (P : Fin 4 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) : ∀ x : Fin 4, P x := by
  intro x
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right hv))

private theorem hadamard2_is_complex_hadamard : IsComplexHadamard 2 1 hadamard2 := by
  constructor
  · exact fin2_forall _ (fin2_forall _ rfl rfl) (fin2_forall _ rfl rfl)
  · exact fin2_forall _ (fin2_forall _ rfl rfl) (fin2_forall _ rfl rfl)

private theorem fourier4_is_complex_hadamard : IsComplexHadamard 4 1 fourier4 := by
  constructor
  · exact fin4_forall _
      (fin4_forall _ rfl rfl rfl rfl)
      (fin4_forall _ rfl rfl rfl rfl)
      (fin4_forall _ rfl rfl rfl rfl)
      (fin4_forall _ rfl rfl rfl rfl)
  · exact fin4_forall _
      (fin4_forall _ rfl rfl rfl rfl)
      (fin4_forall _ rfl rfl rfl rfl)
      (fin4_forall _ rfl rfl rfl rfl)
      (fin4_forall _ rfl rfl rfl rfl)

private theorem cint_two_mul (z : CInt) :
    CInt.mul (CInt.ofInt 2) z = CInt.add z z := by
  have h2 : CInt.ofInt 2 = CInt.add CInt.one CInt.one := rfl
  rw [h2, cint_add_mul, cint_one_mul]

private theorem cint_three_mul (z : CInt) :
    CInt.mul (CInt.ofInt 3) z = CInt.add (CInt.add z z) z := by
  have h3 : CInt.ofInt 3 = CInt.add (CInt.add CInt.one CInt.one) CInt.one := rfl
  rw [h3, cint_add_mul, cint_add_mul, cint_one_mul]

private theorem sumCInt_2 (f : Fin 2 → CInt) :
    sumCInt 2 f = CInt.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) := by
  simp only [sumCInt, cint_zero_add]
  rfl

private theorem matPow_two_2 (W : Mat 2) (a b : Fin 2) :
    matPow W 2 a b =
      CInt.add (CInt.mul (W a ⟨0, by decide⟩) (W ⟨0, by decide⟩ b))
               (CInt.mul (W a ⟨1, by decide⟩) (W ⟨1, by decide⟩ b)) := by
  change sumCInt 2 (fun r => CInt.mul (matMul (matOne 2) W a r) (W r b)) = _
  rw [sumCInt_2, matMul_one_left, matMul_one_left]

private theorem ising_cycle_2 (x y : CInt) :
    cyclePartFn (isingMat x y) 1 =
      CInt.mul (CInt.ofInt 2) (CInt.add (CInt.mul x x) (CInt.mul y y)) := by
  rw [prove_part2.2 2 1 (isingMat x y)]
  change matTrace (matPow (isingMat x y) 2) = _
  simp only [matTrace, sumCInt_2, matPow_two_2, isingMat]
  rw [cint_add_comm (CInt.mul y y) (CInt.mul x x), cint_two_mul]

private theorem ising_cycle_3 (x y : CInt) :
    cyclePartFn (isingMat x y) 2 =
      CInt.mul (CInt.ofInt 2)
        (CInt.add (CInt.mul (CInt.mul x x) x)
          (CInt.mul (CInt.ofInt 3) (CInt.mul x (CInt.mul y y)))) := by
  rw [prove_part2.2 2 2 (isingMat x y)]
  change sumCInt 2 (fun a => matMul (matPow (isingMat x y) 2) (isingMat x y) a a) = _
  simp only [sumCInt_2, matMul, matPow_two_2, isingMat]
  rw [cint_add_mul, cint_add_mul, cint_add_mul, cint_add_mul]
  have hyxy : CInt.mul (CInt.mul y x) y = CInt.mul x (CInt.mul y y) := by
    rw [cint_mul_comm y x, cint_mul_assoc]
  have hxyy : CInt.mul (CInt.mul x y) y = CInt.mul x (CInt.mul y y) :=
    cint_mul_assoc x y y
  have hyyx : CInt.mul (CInt.mul y y) x = CInt.mul x (CInt.mul y y) :=
    cint_mul_comm (CInt.mul y y) x
  rw [hyxy, hxyy, hyyx]
  rw [cint_two_mul, cint_three_mul]
  have hdiag :
      CInt.add (CInt.add (CInt.mul (CInt.mul x x) x) (CInt.mul x (CInt.mul y y)))
        (CInt.add (CInt.mul x (CInt.mul y y)) (CInt.mul x (CInt.mul y y))) =
      CInt.add (CInt.mul (CInt.mul x x) x)
        (CInt.add (CInt.add (CInt.mul x (CInt.mul y y)) (CInt.mul x (CInt.mul y y)))
          (CInt.mul x (CInt.mul y y))) := by
    rw [cint_add_assoc, cint_add_assoc]
  have hdiag2 :
      CInt.add (CInt.add (CInt.mul x (CInt.mul y y)) (CInt.mul x (CInt.mul y y)))
        (CInt.add (CInt.mul x (CInt.mul y y)) (CInt.mul (CInt.mul x x) x)) =
      CInt.add (CInt.mul (CInt.mul x x) x)
        (CInt.add (CInt.add (CInt.mul x (CInt.mul y y)) (CInt.mul x (CInt.mul y y)))
          (CInt.mul x (CInt.mul y y))) := by
    rw [cint_add_comm (CInt.mul x (CInt.mul y y)) (CInt.mul (CInt.mul x x) x),
        ← cint_add_assoc,
        cint_add_comm (CInt.add (CInt.mul x (CInt.mul y y)) (CInt.mul x (CInt.mul y y)))
          (CInt.mul (CInt.mul x x) x),
        cint_add_assoc,
        cint_add_assoc]
  rw [hdiag, hdiag2]

private theorem prove_part3 : Part3TypeIIAndConcreteModels := by
  refine ⟨?_, hadamard2_is_complex_hadamard, fourier4_is_complex_hadamard, ?_⟩
  · intro n c H
    constructor
    · intro hH
      refine ⟨?_, hH.2⟩
      intro j k
      simp only [matAdj]
      rw [cint_mul_conj, hH.1 j k]
    · intro hT
      refine ⟨?_, hT.2⟩
      intro j k
      have h := hT.1 j k
      simp only [matAdj] at h
      rw [cint_mul_conj] at h
      exact cint_ofInt_inj h
  · intro x y
    exact ⟨ising_cycle_2 x y, ising_cycle_3 x y⟩

/-! ### 7. Part 4: Jones Basic Construction Projection & Index `[M : N] = n` -/

private theorem prove_part4 : Part4JonesProjection := by
  refine ⟨?_, ?_, ?_⟩
  · intro n j k
    simp only [matMul, matSmul, jonesProj]
    have h1 :
        sumCInt n (fun _ => CInt.mul CInt.one CInt.one) = sumCInt n (fun _ => CInt.one) := by
      apply sumCInt_congr
      intro _
      exact cint_mul_one CInt.one
    rw [h1, sumCInt_const_one, cint_mul_one]
  · intro n
    simp only [matTrace, jonesProj]
    exact sumCInt_const_one n
  · intro n A j k
    simp only [matMul, matSmul, jonesProj, expDiag, matTrace]
    rw [cint_mul_one]
    apply sumCInt_congr
    intro r
    rw [cint_one_mul]
    have hcongr :
        sumCInt n (fun s => CInt.mul (if r = s then A r r else CInt.zero) CInt.one) =
          sumCInt n (fun s => if r = s then A r r else CInt.zero) := by
      apply sumCInt_congr
      intro s
      by_cases hrs : r = s
      · rw [if_pos hrs, cint_mul_one]
      · rw [if_neg hrs, cint_zero_mul]
    rw [hcongr, sumCInt_ite_eq_right]

/-! ### 8. Main Theorem (`mo-207100`) -/

theorem OMA.solution : type_of% @OMA.S_mo_207100.main :=
  ⟨prove_part1, prove_part2, prove_part3, prove_part4⟩
