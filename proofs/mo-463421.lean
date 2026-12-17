import OMAStatements.S_mo_463421

namespace OMA

open OMA.S_mo_463421

/-!
# Proof of `mo-463421`

Complete first-principles proof of:
1. Fomin–Zelevinsky quiver mutation calculus (skew-symmetry preservation, involutivity,
   non-adjacent commutativity, and `μ_1(A_3) = Q_Δ`).
2. DWZ cyclic derivative calculus (cyclic invariance, linearity, and exact 3-cycle
   Jacobian relation extraction).
3. Canonical cluster-tilted Jacobian algebra `A_Δ = K Q_Δ / ⟨ba, cb, ac⟩` over any
   commutative ring `K` (associativity, unit, relations, Frobenius/Nakayama duality,
   and Cartan determinant jump `2` vs. `1`).
-/

/-! ## Part 1: Fomin–Zelevinsky Quiver Mutation Calculus -/

section FZMutation

private theorem fzDelta_neg_neg (a b : Int) : fzDelta (-a) (-b) = - fzDelta a b := by
  unfold fzDelta
  by_cases h1 : 0 < a ∧ 0 < b
  · have hn1 : ¬ (0 < -a ∧ 0 < -b) := by omega
    have hn2 : -a < 0 ∧ -b < 0 := by omega
    rw [if_pos h1, if_neg hn1, if_pos hn2, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · by_cases h2 : a < 0 ∧ b < 0
    · have hp1 : 0 < -a ∧ 0 < -b := by omega
      rw [if_neg h1, if_pos h2, if_pos hp1, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    · have hn1 : ¬ (0 < -a ∧ 0 < -b) := by omega
      have hn2 : ¬ (-a < 0 ∧ -b < 0) := by omega
      rw [if_neg h1, if_neg h2, if_neg hn1, if_neg hn2]
      rfl

private theorem fzDelta_symm (a b : Int) : fzDelta (-b) (-a) = - fzDelta a b := by
  rw [fzDelta_neg_neg]
  unfold fzDelta
  by_cases h1 : 0 < b ∧ 0 < a
  · have h1' : 0 < a ∧ 0 < b := ⟨h1.2, h1.1⟩
    rw [if_pos h1, if_pos h1', Int.mul_comm]
  · have h1' : ¬ (0 < a ∧ 0 < b) := fun h => h1 ⟨h.2, h.1⟩
    by_cases h2 : b < 0 ∧ a < 0
    · have h2' : a < 0 ∧ b < 0 := ⟨h2.2, h2.1⟩
      rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2', Int.mul_comm]
    · have h2' : ¬ (a < 0 ∧ b < 0) := fun h => h2 ⟨h.2, h.1⟩
      rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']

private theorem fzDelta_self_neg (a : Int) : fzDelta a (-a) = 0 := by
  unfold fzDelta
  have h1 : ¬ (0 < a ∧ 0 < -a) := by omega
  have h2 : ¬ (a < 0 ∧ -a < 0) := by omega
  rw [if_neg h1, if_neg h2]

private theorem fzDelta_zero_left (b : Int) : fzDelta 0 b = 0 := by
  unfold fzDelta
  have h1 : ¬ (0 < (0 : Int) ∧ 0 < b) := by omega
  have h2 : ¬ ((0 : Int) < 0 ∧ b < 0) := by omega
  rw [if_neg h1, if_neg h2]

private theorem fzDelta_zero_right (a : Int) : fzDelta a 0 = 0 := by
  unfold fzDelta
  have h1 : ¬ (0 < a ∧ 0 < (0 : Int)) := by omega
  have h2 : ¬ (a < 0 ∧ (0 : Int) < 0) := by omega
  rw [if_neg h1, if_neg h2]

private theorem mutate_skew {n : Nat} (k : Fin n) (B : ExchangeMatrix n)
    (hB : IsSkewSymm B) : IsSkewSymm (mutate k B) := by
  constructor
  · intro i
    unfold mutate
    by_cases h : i = k ∨ i = k
    · rw [if_pos h, hB.1 i]; rfl
    · rw [if_neg h, hB.1 i, hB.2 i k, fzDelta_self_neg]; rfl
  · intro i j
    unfold mutate
    by_cases h : j = k ∨ i = k
    · have h' : i = k ∨ j = k := Or.symm h
      rw [if_pos h, if_pos h', hB.2 i j]
    · have h' : ¬ (i = k ∨ j = k) := fun hx => h (Or.symm hx)
      rw [if_neg h, if_neg h', hB.2 i j, hB.2 k j, hB.2 i k, fzDelta_symm]
      omega

private theorem mutate_involutive {n : Nat} (k : Fin n) (B : ExchangeMatrix n)
    (_hB : IsSkewSymm B) : mutate k (mutate k B) = B := by
  funext i j
  unfold mutate
  by_cases h : i = k ∨ j = k
  · rw [if_pos h, if_pos h, Int.neg_neg]
  · have hik : i = k ∨ k = k := Or.inr rfl
    have hkj : k = k ∨ j = k := Or.inl rfl
    rw [if_neg h, if_neg h, if_pos hik, if_pos hkj, fzDelta_neg_neg]
    omega

private theorem mutate_comm {n : Nat} (k l : Fin n) (B : ExchangeMatrix n)
    (hB : IsSkewSymm B) (hkl : B k l = 0) :
    mutate k (mutate l B) = mutate l (mutate k B) := by
  have hlk : B l k = 0 := by rw [hB.2 k l, hkl]; rfl
  funext i j
  by_cases heq : k = l
  · subst heq; rfl
  · unfold mutate
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        simp
      · by_cases hjk : j = i
        · subst hjk
          simp [heq, hkl, fzDelta_zero_left]
        · simp [hjl, heq, hkl, fzDelta_zero_left]
    · by_cases hjk : j = k
      · subst hjk
        by_cases hil : i = l
        · subst hil
          simp
        · simp [hil, heq, hlk, fzDelta_zero_right]
      · by_cases hil : i = l
        · subst hil
          simp [hik, hjk, heq, hkl, hlk, fzDelta_zero_left]
        · by_cases hjl : j = l
          · subst hjl
            simp [hik, hjk, hil, heq, hkl, hlk, fzDelta_zero_right]
          · have h1 : ¬ (i = k ∨ j = k) := fun h => h.elim hik hjk
            have h2 : ¬ (i = l ∨ j = l) := fun h => h.elim hil hjl
            have h3 : ¬ (i = l ∨ k = l) := fun h => h.elim hil heq
            have h4 : ¬ (k = l ∨ j = l) := fun h => h.elim heq hjl
            have h5 : ¬ (i = k ∨ l = k) := fun h => h.elim hik (Ne.symm heq)
            have h6 : ¬ (l = k ∨ j = k) := fun h => h.elim (Ne.symm heq) hjk
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h2, if_neg h1,
                if_neg h5, if_neg h6, hlk, hkl,
                fzDelta_zero_right, fzDelta_zero_left,
                fzDelta_zero_right, fzDelta_zero_left]
            simp only [Int.add_zero]
            omega

private theorem matA3_skew : IsSkewSymm matA3 := by
  constructor
  · intro ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega
  · intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
    | _ + 3, _ | _, _ + 3 => omega

private theorem matCycle3_skew : IsSkewSymm matCycle3 := by
  constructor
  · intro ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega
  · intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
    | _ + 3, _ | _, _ + 3 => omega

private theorem mutate_matA3_eq_matCycle3 :
    mutate ⟨1, by decide⟩ matA3 = matCycle3 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  | _ + 3, _ | _, _ + 3 => omega

end FZMutation

/-! ## Part 2: DWZ Cyclic Derivative & 3-Cycle Jacobian Relations -/

section CyclicDerivative

private theorem rotate1_length {α : Type} (c : List α) : (rotate1 c).length = c.length := by
  cases c with
  | nil => rfl
  | cons a rest => simp [rotate1]

private theorem rotateN_append {α : Type} (l₁ l₂ : List α) :
    rotateN l₁.length (l₁ ++ l₂) = l₂ ++ l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp [rotateN]
  | cons a rest ih =>
    simp only [List.length_cons, List.cons_append, rotateN, rotate1]
    rw [List.append_assoc, ih (l₂ ++ [a]), List.append_assoc]
    rfl

private theorem rotateN_self {α : Type} (c : List α) : rotateN c.length c = c := by
  have h := rotateN_append c []
  simp at h
  exact h

private theorem filter_length_rotate1 {α : Type} (p : α → Bool) (l : List α) :
    ((rotate1 l).filter p).length = (l.filter p).length := by
  cases l with
  | nil => rfl
  | cons a rest =>
    simp only [rotate1, List.filter_append, List.length_append, List.filter_cons]
    cases p a <;> simp

private theorem filter_map_length {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    ((l.map f).filter p).length = (l.filter (fun x => p (f x))).length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

private theorem range_succ_eq_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    conv => lhs; rw [List.range_succ, ih]
    conv => rhs; rw [List.range_succ, List.map_append]
    rfl

private theorem map_rotateN_rotate1 {α : Type} (a : α) (rest : List α) :
    (List.range (a :: rest).length).map (fun i => rotateN i (rotate1 (a :: rest))) =
    rotate1 ((List.range (a :: rest).length).map (fun i => rotateN i (a :: rest))) := by
  have hlen : (a :: rest).length = rest.length + 1 := rfl
  rw [hlen]
  conv => lhs; rw [List.range_succ, List.map_append]
  conv => rhs; rw [range_succ_eq_cons, List.map_cons, List.map_map, rotate1]
  simp only [List.map_cons, List.map_nil, rotateN]
  have hlast : rotateN rest.length (rotate1 (a :: rest)) = a :: rest :=
    rotateN_self (a :: rest)
  rw [hlast]
  rfl

private theorem cycleDeriv_rotate1 (Q : Quiver) (e : Q.E) (c p : List Q.E) :
    cycleDeriv Q e (rotate1 c) p = cycleDeriv Q e c p := by
  cases c with
  | nil => rfl
  | cons a rest =>
    unfold cycleDeriv
    let _ : DecidableEq Q.E := Q.decE
    let pred : List Q.E → Bool := fun l =>
      match l with
      | x :: xs => decide (x = e ∧ xs = p)
      | [] => false
    change ((List.range (rotate1 (a :: rest)).length).filter
        (fun i => pred (rotateN i (rotate1 (a :: rest))))).length =
      (((List.range (a :: rest).length).filter
        (fun i => pred (rotateN i (a :: rest)))).length : Int)
    rw [rotate1_length]
    rw [← filter_map_length (fun i => rotateN i (rotate1 (a :: rest))) pred]
    rw [← filter_map_length (fun i => rotateN i (a :: rest)) pred]
    rw [map_rotateN_rotate1 a rest, filter_length_rotate1]

private theorem foldl_add_shift {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

private theorem cyclicDeriv_append (Q : Quiver) (e : Q.E) (W₁ W₂ : Potential Q) (p : List Q.E) :
    cyclicDeriv Q e (W₁ ++ W₂) p = cyclicDeriv Q e W₁ p + cyclicDeriv Q e W₂ p := by
  unfold cyclicDeriv
  rw [List.foldl_append, foldl_add_shift]

private theorem cyclicDeriv_scale (Q : Quiver) (e : Q.E) (k : Int) (W : Potential Q) (p : List Q.E) :
    cyclicDeriv Q e (W.map (fun t => (k * t.1, t.2))) p = k * cyclicDeriv Q e W p := by
  unfold cyclicDeriv
  induction W with
  | nil => simp
  | cons t rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    conv => lhs; rw [foldl_add_shift (fun term : Int × List Q.E => term.1 * cycleDeriv Q e term.2 p)]
    conv => rhs; rw [foldl_add_shift (fun term : Int × List Q.E => term.1 * cycleDeriv Q e term.2 p)]
    rw [ih]
    simp only [Int.zero_add]
    rw [Int.mul_add, Int.mul_assoc]

private theorem cycleDeriv_tri (Q : Quiver) (e1 e2 e3 : Q.E)
    (h12 : e1 ≠ e2) (h23 : e2 ≠ e3) (h13 : e1 ≠ e3) :
    (cycleDeriv Q e1 [e1, e2, e3] [e2, e3] = 1 ∧
      ∀ p, p ≠ [e2, e3] → cycleDeriv Q e1 [e1, e2, e3] p = 0) ∧
    (cycleDeriv Q e2 [e1, e2, e3] [e3, e1] = 1 ∧
      ∀ p, p ≠ [e3, e1] → cycleDeriv Q e2 [e1, e2, e3] p = 0) ∧
    (cycleDeriv Q e3 [e1, e2, e3] [e1, e2] = 1 ∧
      ∀ p, p ≠ [e1, e2] → cycleDeriv Q e3 [e1, e2, e3] p = 0) ∧
    (∀ a p, a ≠ e1 → a ≠ e2 → a ≠ e3 → cycleDeriv Q a [e1, e2, e3] p = 0) := by
  let _ : DecidableEq Q.E := Q.decE
  have h21 : e2 ≠ e1 := Ne.symm h12
  have h32 : e3 ≠ e2 := Ne.symm h23
  have h31 : e3 ≠ e1 := Ne.symm h13
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold cycleDeriv; simp [List.range, List.range.loop, rotateN, rotate1, h21, h31]
  · intro p hp
    unfold cycleDeriv; simp [List.range, List.range.loop, rotateN, rotate1, h21, h31, Ne.symm hp]
  · unfold cycleDeriv; simp [List.range, List.range.loop, rotateN, rotate1, h12, h32]
  · intro p hp
    unfold cycleDeriv; simp [List.range, List.range.loop, rotateN, rotate1, h12, h32, Ne.symm hp]
  · unfold cycleDeriv; simp [List.range, List.range.loop, rotateN, rotate1, h13, h23]
  · intro p hp
    unfold cycleDeriv; simp [List.range, List.range.loop, rotateN, rotate1, h13, h23, Ne.symm hp]
  · intro a p ha1 ha2 ha3
    unfold cycleDeriv
    simp [List.range, List.range.loop, rotateN, rotate1, Ne.symm ha1, Ne.symm ha2, Ne.symm ha3]

end CyclicDerivative

/-! ## Part 3: Canonical Cluster-Tilted Jacobian Algebra `A_Δ` -/

section Cycle3Algebra

private theorem cr_add_zero (K : CommRing1) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem cr_mul_one (K : CommRing1) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem cr_right_distrib (K : CommRing1) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem cr_add_left_cancel (K : CommRing1) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (fun x => K.add (K.neg a) x) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg a) a, K.add_neg,
      K.zero_add, K.zero_add] at h1
  exact h1

private theorem cr_mul_zero (K : CommRing1) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  apply cr_add_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, cr_add_zero]

private theorem cr_zero_mul (K : CommRing1) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, cr_mul_zero]

private theorem algMul_assoc (K : CommRing1) (x y z : Cycle3Alg K) :
    algMul (algMul x y) z = algMul x (algMul y z) := by
  cases x; cases y; cases z
  unfold algMul
  congr 1
  · exact K.mul_assoc _ _ _
  · exact K.mul_assoc _ _ _
  · exact K.mul_assoc _ _ _
  · rw [K.left_distrib, cr_right_distrib, K.mul_assoc, K.mul_assoc, K.mul_assoc, K.add_assoc]
  · rw [K.left_distrib, cr_right_distrib, K.mul_assoc, K.mul_assoc, K.mul_assoc, K.add_assoc]
  · rw [K.left_distrib, cr_right_distrib, K.mul_assoc, K.mul_assoc, K.mul_assoc, K.add_assoc]

private theorem algMul_one_both (K : CommRing1) (x : Cycle3Alg K) :
    algMul (algOne K) x = x ∧ algMul x (algOne K) = x := by
  cases x
  constructor
  · unfold algMul algOne
    simp only [K.one_mul, cr_zero_mul, cr_add_zero]
  · unfold algMul algOne
    simp only [cr_mul_one, cr_mul_zero, K.zero_add]

private theorem algE_sum (K : CommRing1) :
    algAdd (algAdd (algE0 K) (algE1 K)) (algE2 K) = algOne K := by
  unfold algAdd algE0 algE1 algE2 algOne
  simp only [K.zero_add, cr_add_zero]

private theorem alg_jacobian_rels (K : CommRing1) :
    algMul (algB K) (algA K) = algZero K ∧
    algMul (algC K) (algB K) = algZero K ∧
    algMul (algA K) (algC K) = algZero K := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [algMul, algA, algB, algC, algZero, cr_mul_zero, cr_zero_mul, K.zero_add]

private theorem frobForm_nakayama (K : CommRing1) (x y : Cycle3Alg K) :
    frobForm (algMul x y) = frobForm (algMul (nakayama y) x) := by
  cases x with | mk xe0 xe1 xe2 xa xb xc =>
  cases y with | mk ye0 ye1 ye2 ya yb yc =>
  unfold frobForm algMul nakayama
  simp only
  rw [K.mul_comm ye0 xa, K.mul_comm yc xe0, K.mul_comm ye1 xb,
      K.mul_comm ya xe1, K.mul_comm ye2 xc, K.mul_comm yb xe2]
  -- Both sides are sums of the same 6 terms:
  -- LHS = ((xe1*ya + xa*ye0) + (xe2*yb + xb*ye1)) + (xe0*yc + xc*ye2)
  -- RHS = ((xa*ye0 + xe0*yc) + (xb*ye1 + xe1*ya)) + (xc*ye2 + xe2*yb)
  let t1 := K.mul xe1 ya
  let t2 := K.mul xa ye0
  let t3 := K.mul xe2 yb
  let t4 := K.mul xb ye1
  let t5 := K.mul xe0 yc
  let t6 := K.mul xc ye2
  change K.add (K.add (K.add t1 t2) (K.add t3 t4)) (K.add t5 t6) =
         K.add (K.add (K.add t2 t5) (K.add t4 t1)) (K.add t6 t3)
  calc K.add (K.add (K.add t1 t2) (K.add t3 t4)) (K.add t5 t6)
      = K.add (K.add t1 t2) (K.add (K.add t3 t4) (K.add t5 t6)) := K.add_assoc _ _ _
    _ = K.add (K.add t2 t1) (K.add (K.add t4 t3) (K.add t5 t6)) := by
          rw [K.add_comm t1 t2, K.add_comm t3 t4]
    _ = K.add t2 (K.add t1 (K.add t4 (K.add t3 (K.add t5 t6)))) := by
          rw [K.add_assoc, K.add_assoc]
    _ = K.add t2 (K.add t1 (K.add t4 (K.add (K.add t5 t6) t3))) := by
          rw [K.add_comm t3 (K.add t5 t6)]
    _ = K.add t2 (K.add t1 (K.add t4 (K.add t5 (K.add t6 t3)))) := by
          rw [K.add_assoc]
    _ = K.add t2 (K.add (K.add t1 t4) (K.add t5 (K.add t6 t3))) := by
          rw [← K.add_assoc t1 t4]
    _ = K.add t2 (K.add (K.add t4 t1) (K.add t5 (K.add t6 t3))) := by
          rw [K.add_comm t1 t4]
    _ = K.add t2 (K.add (K.add t5 (K.add t4 t1)) (K.add t6 t3)) := by
          rw [← K.add_assoc (K.add t4 t1) t5, K.add_comm (K.add t4 t1) t5]
    _ = K.add (K.add t2 (K.add t5 (K.add t4 t1))) (K.add t6 t3) :=
          (K.add_assoc _ _ _).symm
    _ = K.add (K.add (K.add t2 t5) (K.add t4 t1)) (K.add t6 t3) := by
          rw [← K.add_assoc t2 t5]

private theorem nakayama_mul (K : CommRing1) (x y : Cycle3Alg K) :
    nakayama (algMul x y) = algMul (nakayama x) (nakayama y) := by
  cases x; cases y; rfl

private theorem nakayama_cube (K : CommRing1) (x : Cycle3Alg K) :
    nakayama (nakayama (nakayama x)) = x := by
  cases x; rfl

private theorem frobForm_nondeg_right (K : CommRing1) (x : Cycle3Alg K)
    (h : ∀ y : Cycle3Alg K, frobForm (algMul x y) = K.zero) :
    x = algZero K := by
  cases x with | mk xe0 xe1 xe2 xa xb xc =>
  have ha : xa = K.zero := by
    have h0 := h (algE0 K)
    unfold frobForm algMul algE0 at h0
    simp only [cr_mul_zero, cr_mul_one, K.zero_add, cr_add_zero] at h0
    exact h0
  have hb : xb = K.zero := by
    have h0 := h (algE1 K)
    unfold frobForm algMul algE1 at h0
    simp only [cr_mul_zero, cr_mul_one, K.zero_add, cr_add_zero] at h0
    exact h0
  have hc : xc = K.zero := by
    have h0 := h (algE2 K)
    unfold frobForm algMul algE2 at h0
    simp only [cr_mul_zero, cr_mul_one, K.zero_add] at h0
    exact h0
  have he1 : xe1 = K.zero := by
    have h0 := h (algA K)
    unfold frobForm algMul algA at h0
    simp only [cr_mul_zero, cr_mul_one, K.zero_add, cr_add_zero] at h0
    exact h0
  have he2 : xe2 = K.zero := by
    have h0 := h (algB K)
    unfold frobForm algMul algB at h0
    simp only [cr_mul_zero, cr_mul_one, K.zero_add, cr_add_zero] at h0
    exact h0
  have he0 : xe0 = K.zero := by
    have h0 := h (algC K)
    unfold frobForm algMul algC at h0
    simp only [cr_mul_zero, cr_mul_one, K.zero_add, cr_add_zero] at h0
    exact h0
  subst ha hb hc he0 he1 he2
  rfl

private theorem frobForm_nondeg_left (K : CommRing1) (x : Cycle3Alg K)
    (h : ∀ y : Cycle3Alg K, frobForm (algMul y x) = K.zero) :
    x = algZero K := by
  cases x with | mk xe0 xe1 xe2 xa xb xc =>
  have ha : xa = K.zero := by
    have h0 := h (algE1 K)
    unfold frobForm algMul algE1 at h0
    simp only [cr_zero_mul, K.one_mul, K.zero_add, cr_add_zero] at h0
    exact h0
  have hb : xb = K.zero := by
    have h0 := h (algE2 K)
    unfold frobForm algMul algE2 at h0
    simp only [cr_zero_mul, K.one_mul, K.zero_add, cr_add_zero] at h0
    exact h0
  have hc : xc = K.zero := by
    have h0 := h (algE0 K)
    unfold frobForm algMul algE0 at h0
    simp only [cr_zero_mul, K.one_mul, K.zero_add, cr_add_zero] at h0
    exact h0
  have he0 : xe0 = K.zero := by
    have h0 := h (algA K)
    unfold frobForm algMul algA at h0
    simp only [cr_zero_mul, K.one_mul, K.zero_add, cr_add_zero] at h0
    exact h0
  have he1 : xe1 = K.zero := by
    have h0 := h (algB K)
    unfold frobForm algMul algB at h0
    simp only [cr_zero_mul, K.one_mul, K.zero_add, cr_add_zero] at h0
    exact h0
  have he2 : xe2 = K.zero := by
    have h0 := h (algC K)
    unfold frobForm algMul algC at h0
    simp only [cr_zero_mul, K.one_mul, K.zero_add] at h0
    exact h0
  subst ha hb hc he0 he1 he2
  rfl

end Cycle3Algebra

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_463421.main :=
  ⟨⟨fun k B hB => OMA.mutate_skew k B hB,
    fun k B hB => OMA.mutate_involutive k B hB,
    fun k l B hB hkl => OMA.mutate_comm k l B hB hkl,
    ⟨OMA.matA3_skew, OMA.matCycle3_skew, OMA.mutate_matA3_eq_matCycle3⟩⟩,
   ⟨OMA.cycleDeriv_rotate1,
    OMA.cyclicDeriv_append,
    OMA.cyclicDeriv_scale,
    OMA.cycleDeriv_tri⟩,
   ⟨fun K =>
      ⟨OMA.algMul_assoc K,
       OMA.algMul_one_both K,
       OMA.algE_sum K,
       OMA.alg_jacobian_rels K,
       OMA.frobForm_nakayama K,
       OMA.nakayama_mul K,
       OMA.nakayama_cube K,
       OMA.frobForm_nondeg_right K,
       OMA.frobForm_nondeg_left K⟩,
    ⟨rfl, rfl⟩⟩⟩
