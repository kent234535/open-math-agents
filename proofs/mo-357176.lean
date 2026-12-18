import OMAStatements.S_mo_357176

open OMA.S_mo_357176

/-!
# Proof of `mo-357176`: Refutation of Mandell's Theorem for `Y = K(A₅, 1)`

Sections:
1. Alternating group `A₅`: closure, order 60, conjugacy classes, and perfectness.
2. Simplicial sets `K(A₅, 1) = BA₅`, `S¹ = Δ¹ / ∂Δ¹`, and `[S¹, K(A₅, 1)] ≅ Conj(A₅)`.
3. Normalized cochain dg-algebra `N*(X; ℤ)`, cohomology `H⁰ ≅ ℤ`, `H¹ = H² = 0` on `BA₅`,
   and `Nⁿ(S¹; ℤ) = 0` for `n ≥ 2`.
4. Sub-dg-algebra `S ↪ N*(BA₅; ℤ)` via `ℤ`-module splitting and quasi-isomorphism collapse.
5. General `E_∞`-operadic collapse on cellular replacements generated in degrees `0` and `≥ 2`.
-/

-- ============================================================================
-- Section 1: Alternating group A₅ (closure, order 60, conjugacy, perfectness)
-- ============================================================================

private theorem fin5_cases {P : Fin 5 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) (h4 : P ⟨4, by omega⟩) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

private theorem permSign5_swap (u : Fin 5 → Fin 5) (a b : Fin 5) (hab : a ≠ b) :
    permSign5 (fun i => u (if i = a then b else if i = b then a else i)) = -permSign5 u := by
  have hflip : ∀ x y : Int, x - y = -(y - x) := fun x y => by omega
  have hadj01 : ∀ v : Fin 5 → Fin 5,
      permSign5 (fun i => v (if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else if i = ⟨1, by omega⟩ then ⟨0, by omega⟩ else i)) =
      -permSign5 v := by
    intro v
    let s (i : Fin 5) : Fin 5 := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else if i = ⟨1, by omega⟩ then ⟨0, by omega⟩ else i
    change permSign5 (fun i => v (s i)) = -permSign5 v
    dsimp only [permSign5]
    have s0 : s ⟨0, by omega⟩ = ⟨1, by omega⟩ := rfl
    have s1 : s ⟨1, by omega⟩ = ⟨0, by omega⟩ := rfl
    have s2 : s ⟨2, by omega⟩ = ⟨2, by omega⟩ := rfl
    have s3 : s ⟨3, by omega⟩ = ⟨3, by omega⟩ := rfl
    have s4 : s ⟨4, by omega⟩ = ⟨4, by omega⟩ := rfl
    rw [s0, s1, s2, s3, s4]
    rw [hflip (Int.ofNat (v ⟨0, by omega⟩).val) (Int.ofNat (v ⟨1, by omega⟩).val)]
    simp only [Int.neg_mul]
    congr 1
    have h4 : ∀ (a b c d e f g h i j : Int),
        a * c * b * e * d * f * h * g * i * j = a * b * c * d * e * f * g * h * i * j := by
      intro a b c d e f g h i j
      have s1 : a * c * b = a * b * c := by rw [Int.mul_assoc, Int.mul_comm c b, ← Int.mul_assoc]
      have s2 : a * b * c * e * d = a * b * c * d * e := by rw [Int.mul_assoc _ e d, Int.mul_comm e d, ← Int.mul_assoc]
      have s3 : a * b * c * d * e * f * h * g = a * b * c * d * e * f * g * h := by
        rw [Int.mul_assoc _ h g, Int.mul_comm h g, ← Int.mul_assoc]
      rw [s1, s2, s3]
    exact h4 _ _ _ _ _ _ _ _ _ _
  have hadj12 : ∀ v : Fin 5 → Fin 5,
      permSign5 (fun i => v (if i = ⟨1, by omega⟩ then ⟨2, by omega⟩ else if i = ⟨2, by omega⟩ then ⟨1, by omega⟩ else i)) =
      -permSign5 v := by
    intro v
    let s (i : Fin 5) : Fin 5 := if i = ⟨1, by omega⟩ then ⟨2, by omega⟩ else if i = ⟨2, by omega⟩ then ⟨1, by omega⟩ else i
    change permSign5 (fun i => v (s i)) = -permSign5 v
    dsimp only [permSign5]
    have s0 : s ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
    have s1 : s ⟨1, by omega⟩ = ⟨2, by omega⟩ := rfl
    have s2 : s ⟨2, by omega⟩ = ⟨1, by omega⟩ := rfl
    have s3 : s ⟨3, by omega⟩ = ⟨3, by omega⟩ := rfl
    have s4 : s ⟨4, by omega⟩ = ⟨4, by omega⟩ := rfl
    rw [s0, s1, s2, s3, s4]
    rw [hflip (Int.ofNat (v ⟨1, by omega⟩).val) (Int.ofNat (v ⟨2, by omega⟩).val)]
    simp only [Int.mul_neg, Int.neg_mul]
    congr 1
    have h4 : ∀ (a b c d e f g h i j : Int),
        b * a * c * d * f * e * g * i * h * j = a * b * c * d * e * f * g * h * i * j := by
      intro a b c d e f g h i j
      rw [Int.mul_comm b a]
      have s1 : a * b * c * d * f * e = a * b * c * d * e * f := by rw [Int.mul_assoc _ f e, Int.mul_comm f e, ← Int.mul_assoc]
      have s2 : a * b * c * d * e * f * g * i * h = a * b * c * d * e * f * g * h * i := by
        rw [Int.mul_assoc _ i h, Int.mul_comm i h, ← Int.mul_assoc]
      rw [s1, s2]
    exact h4 _ _ _ _ _ _ _ _ _ _
  have hadj23 : ∀ v : Fin 5 → Fin 5,
      permSign5 (fun i => v (if i = ⟨2, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨2, by omega⟩ else i)) =
      -permSign5 v := by
    intro v
    let s (i : Fin 5) : Fin 5 := if i = ⟨2, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨2, by omega⟩ else i
    change permSign5 (fun i => v (s i)) = -permSign5 v
    dsimp only [permSign5]
    have s0 : s ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
    have s1 : s ⟨1, by omega⟩ = ⟨1, by omega⟩ := rfl
    have s2 : s ⟨2, by omega⟩ = ⟨3, by omega⟩ := rfl
    have s3 : s ⟨3, by omega⟩ = ⟨2, by omega⟩ := rfl
    have s4 : s ⟨4, by omega⟩ = ⟨4, by omega⟩ := rfl
    rw [s0, s1, s2, s3, s4]
    rw [hflip (Int.ofNat (v ⟨2, by omega⟩).val) (Int.ofNat (v ⟨3, by omega⟩).val)]
    simp only [Int.mul_neg, Int.neg_mul]
    congr 1
    have h4 : ∀ (a b c d e f g h i j : Int),
        a * d * e * b * c * f * g * h * j * i = a * b * c * d * e * f * g * h * i * j := by
      intro a b c d e f g h i j
      have s1 : a * d * e * b * c = a * b * c * d * e := by
        calc a * d * e * b * c = a * ((d * e) * (b * c)) := by simp only [Int.mul_assoc]
          _ = a * ((b * c) * (d * e)) := by rw [Int.mul_comm (d * e)]
          _ = a * b * c * d * e := by simp only [Int.mul_assoc]
      rw [s1, Int.mul_assoc _ j i, Int.mul_comm j i, ← Int.mul_assoc]
    exact h4 _ _ _ _ _ _ _ _ _ _
  have hadj34 : ∀ v : Fin 5 → Fin 5,
      permSign5 (fun i => v (if i = ⟨3, by omega⟩ then ⟨4, by omega⟩ else if i = ⟨4, by omega⟩ then ⟨3, by omega⟩ else i)) =
      -permSign5 v := by
    intro v
    let s (i : Fin 5) : Fin 5 := if i = ⟨3, by omega⟩ then ⟨4, by omega⟩ else if i = ⟨4, by omega⟩ then ⟨3, by omega⟩ else i
    change permSign5 (fun i => v (s i)) = -permSign5 v
    dsimp only [permSign5]
    have s0 : s ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
    have s1 : s ⟨1, by omega⟩ = ⟨1, by omega⟩ := rfl
    have s2 : s ⟨2, by omega⟩ = ⟨2, by omega⟩ := rfl
    have s3 : s ⟨3, by omega⟩ = ⟨4, by omega⟩ := rfl
    have s4 : s ⟨4, by omega⟩ = ⟨3, by omega⟩ := rfl
    rw [s0, s1, s2, s3, s4]
    rw [hflip (Int.ofNat (v ⟨3, by omega⟩).val) (Int.ofNat (v ⟨4, by omega⟩).val)]
    simp only [Int.mul_neg]
    congr 1
    have h4 : ∀ (a b c d e f g h i j : Int),
        a * b * c * g * h * i * d * e * f * j = a * b * c * d * e * f * g * h * i * j := by
      intro a b c d e f g h i j
      calc a * b * c * g * h * i * d * e * f * j
          = (a * b * c) * ((g * h * i) * (d * e * f)) * j := by simp only [Int.mul_assoc]
        _ = (a * b * c) * ((d * e * f) * (g * h * i)) * j := by rw [Int.mul_comm (g * h * i)]
        _ = a * b * c * d * e * f * g * h * i * j := by simp only [Int.mul_assoc]
    exact h4 _ _ _ _ _ _ _ _ _ _
  have hsym : ∀ (x y : Fin 5),
      (fun i => u (if i = x then y else if i = y then x else i)) =
      (fun i => u (if i = y then x else if i = x then y else i)) := by
    intro x y; funext i
    by_cases h1 : i = x
    · subst h1; by_cases h2 : i = y <;> simp [h2]
    · by_cases h2 : i = y
      · subst h2; simp [h1]
      · simp [h1, h2]
  have h02 : ∀ v : Fin 5 → Fin 5,
      permSign5 (fun i => v (if i = ⟨0, by omega⟩ then ⟨2, by omega⟩ else if i = ⟨2, by omega⟩ then ⟨0, by omega⟩ else i)) =
      -permSign5 v := by
    intro v
    let w2 (k : Fin 5) := v (if k = ⟨0, by omega⟩ then ⟨1, by omega⟩ else if k = ⟨1, by omega⟩ then ⟨0, by omega⟩ else k)
    let w1 (j : Fin 5) := w2 (if j = ⟨1, by omega⟩ then ⟨2, by omega⟩ else if j = ⟨2, by omega⟩ then ⟨1, by omega⟩ else j)
    have heq : (fun i => v (if i = ⟨0, by omega⟩ then ⟨2, by omega⟩ else if i = ⟨2, by omega⟩ then ⟨0, by omega⟩ else i)) =
        (fun i => w1 (if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else if i = ⟨1, by omega⟩ then ⟨0, by omega⟩ else i)) :=
      funext (fin5_cases rfl rfl rfl rfl rfl)
    calc permSign5 _ = permSign5 (fun i => w1 (if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else if i = ⟨1, by omega⟩ then ⟨0, by omega⟩ else i)) := congrArg permSign5 heq
      _ = -permSign5 w1 := hadj01 w1
      _ = -(-permSign5 w2) := congrArg Neg.neg (hadj12 w2)
      _ = -(-(-permSign5 v)) := congrArg (fun x => - -x) (hadj01 v)
      _ = -permSign5 v := by omega
  have h13 : ∀ v : Fin 5 → Fin 5,
      permSign5 (fun i => v (if i = ⟨1, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨1, by omega⟩ else i)) =
      -permSign5 v := by
    intro v
    let w2 (k : Fin 5) := v (if k = ⟨1, by omega⟩ then ⟨2, by omega⟩ else if k = ⟨2, by omega⟩ then ⟨1, by omega⟩ else k)
    let w1 (j : Fin 5) := w2 (if j = ⟨2, by omega⟩ then ⟨3, by omega⟩ else if j = ⟨3, by omega⟩ then ⟨2, by omega⟩ else j)
    have heq : (fun i => v (if i = ⟨1, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨1, by omega⟩ else i)) =
        (fun i => w1 (if i = ⟨1, by omega⟩ then ⟨2, by omega⟩ else if i = ⟨2, by omega⟩ then ⟨1, by omega⟩ else i)) :=
      funext (fin5_cases rfl rfl rfl rfl rfl)
    calc permSign5 _ = permSign5 (fun i => w1 (if i = ⟨1, by omega⟩ then ⟨2, by omega⟩ else if i = ⟨2, by omega⟩ then ⟨1, by omega⟩ else i)) := congrArg permSign5 heq
      _ = -permSign5 w1 := hadj12 w1
      _ = -(-permSign5 w2) := congrArg Neg.neg (hadj23 w2)
      _ = -(-(-permSign5 v)) := congrArg (fun x => - -x) (hadj12 v)
      _ = -permSign5 v := by omega
  have h24 : ∀ v : Fin 5 → Fin 5,
      permSign5 (fun i => v (if i = ⟨2, by omega⟩ then ⟨4, by omega⟩ else if i = ⟨4, by omega⟩ then ⟨2, by omega⟩ else i)) =
      -permSign5 v := by
    intro v
    let w2 (k : Fin 5) := v (if k = ⟨2, by omega⟩ then ⟨3, by omega⟩ else if k = ⟨3, by omega⟩ then ⟨2, by omega⟩ else k)
    let w1 (j : Fin 5) := w2 (if j = ⟨3, by omega⟩ then ⟨4, by omega⟩ else if j = ⟨4, by omega⟩ then ⟨3, by omega⟩ else j)
    have heq : (fun i => v (if i = ⟨2, by omega⟩ then ⟨4, by omega⟩ else if i = ⟨4, by omega⟩ then ⟨2, by omega⟩ else i)) =
        (fun i => w1 (if i = ⟨2, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨2, by omega⟩ else i)) :=
      funext (fin5_cases rfl rfl rfl rfl rfl)
    calc permSign5 _ = permSign5 (fun i => w1 (if i = ⟨2, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨2, by omega⟩ else i)) := congrArg permSign5 heq
      _ = -permSign5 w1 := hadj23 w1
      _ = -(-permSign5 w2) := congrArg Neg.neg (hadj34 w2)
      _ = -(-(-permSign5 v)) := congrArg (fun x => - -x) (hadj23 v)
      _ = -permSign5 v := by omega
  have h03 : ∀ v : Fin 5 → Fin 5,
      permSign5 (fun i => v (if i = ⟨0, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨0, by omega⟩ else i)) =
      -permSign5 v := by
    intro v
    let w2 (k : Fin 5) := v (if k = ⟨0, by omega⟩ then ⟨2, by omega⟩ else if k = ⟨2, by omega⟩ then ⟨0, by omega⟩ else k)
    let w1 (j : Fin 5) := w2 (if j = ⟨2, by omega⟩ then ⟨3, by omega⟩ else if j = ⟨3, by omega⟩ then ⟨2, by omega⟩ else j)
    have heq : (fun i => v (if i = ⟨0, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨0, by omega⟩ else i)) =
        (fun i => w1 (if i = ⟨0, by omega⟩ then ⟨2, by omega⟩ else if i = ⟨2, by omega⟩ then ⟨0, by omega⟩ else i)) :=
      funext (fin5_cases rfl rfl rfl rfl rfl)
    calc permSign5 _ = permSign5 (fun i => w1 (if i = ⟨0, by omega⟩ then ⟨2, by omega⟩ else if i = ⟨2, by omega⟩ then ⟨0, by omega⟩ else i)) := congrArg permSign5 heq
      _ = -permSign5 w1 := h02 w1
      _ = -(-permSign5 w2) := congrArg Neg.neg (hadj23 w2)
      _ = -(-(-permSign5 v)) := congrArg (fun x => - -x) (h02 v)
      _ = -permSign5 v := by omega
  have h14 : ∀ v : Fin 5 → Fin 5,
      permSign5 (fun i => v (if i = ⟨1, by omega⟩ then ⟨4, by omega⟩ else if i = ⟨4, by omega⟩ then ⟨1, by omega⟩ else i)) =
      -permSign5 v := by
    intro v
    let w2 (k : Fin 5) := v (if k = ⟨1, by omega⟩ then ⟨3, by omega⟩ else if k = ⟨3, by omega⟩ then ⟨1, by omega⟩ else k)
    let w1 (j : Fin 5) := w2 (if j = ⟨3, by omega⟩ then ⟨4, by omega⟩ else if j = ⟨4, by omega⟩ then ⟨3, by omega⟩ else j)
    have heq : (fun i => v (if i = ⟨1, by omega⟩ then ⟨4, by omega⟩ else if i = ⟨4, by omega⟩ then ⟨1, by omega⟩ else i)) =
        (fun i => w1 (if i = ⟨1, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨1, by omega⟩ else i)) :=
      funext (fin5_cases rfl rfl rfl rfl rfl)
    calc permSign5 _ = permSign5 (fun i => w1 (if i = ⟨1, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨1, by omega⟩ else i)) := congrArg permSign5 heq
      _ = -permSign5 w1 := h13 w1
      _ = -(-permSign5 w2) := congrArg Neg.neg (hadj34 w2)
      _ = -(-(-permSign5 v)) := congrArg (fun x => - -x) (h13 v)
      _ = -permSign5 v := by omega
  have h04 : ∀ v : Fin 5 → Fin 5,
      permSign5 (fun i => v (if i = ⟨0, by omega⟩ then ⟨4, by omega⟩ else if i = ⟨4, by omega⟩ then ⟨0, by omega⟩ else i)) =
      -permSign5 v := by
    intro v
    let w2 (k : Fin 5) := v (if k = ⟨0, by omega⟩ then ⟨3, by omega⟩ else if k = ⟨3, by omega⟩ then ⟨0, by omega⟩ else k)
    let w1 (j : Fin 5) := w2 (if j = ⟨3, by omega⟩ then ⟨4, by omega⟩ else if j = ⟨4, by omega⟩ then ⟨3, by omega⟩ else j)
    have heq : (fun i => v (if i = ⟨0, by omega⟩ then ⟨4, by omega⟩ else if i = ⟨4, by omega⟩ then ⟨0, by omega⟩ else i)) =
        (fun i => w1 (if i = ⟨0, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨0, by omega⟩ else i)) :=
      funext (fin5_cases rfl rfl rfl rfl rfl)
    calc permSign5 _ = permSign5 (fun i => w1 (if i = ⟨0, by omega⟩ then ⟨3, by omega⟩ else if i = ⟨3, by omega⟩ then ⟨0, by omega⟩ else i)) := congrArg permSign5 heq
      _ = -permSign5 w1 := h03 w1
      _ = -(-permSign5 w2) := congrArg Neg.neg (hadj34 w2)
      _ = -(-(-permSign5 v)) := congrArg (fun x => - -x) (h03 v)
      _ = -permSign5 v := by omega
  revert a b hab
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hab
  · exact absurd rfl hab
  · exact hadj01 u
  · exact h02 u
  · exact h03 u
  · exact h04 u
  · rw [hsym]; exact hadj01 u
  · exact absurd rfl hab
  · exact hadj12 u
  · exact h13 u
  · exact h14 u
  · rw [hsym]; exact h02 u
  · rw [hsym]; exact hadj12 u
  · exact absurd rfl hab
  · exact hadj23 u
  · exact h24 u
  · rw [hsym]; exact h03 u
  · rw [hsym]; exact h13 u
  · rw [hsym]; exact hadj23 u
  · exact absurd rfl hab
  · exact hadj34 u
  · rw [hsym]; exact h04 u
  · rw [hsym]; exact h14 u
  · rw [hsym]; exact h24 u
  · rw [hsym]; exact hadj34 u
  · exact absurd rfl hab

private theorem permSign5_mul_eq (h k : Fin 5 → Fin 5)
    (hkinj : ∀ i j, k i = k j → i = j) :
    permSign5 (permComp h k) * 288 = permSign5 h * permSign5 k := by
  let s0 := k ⟨0, by omega⟩
  let sw0 (i : Fin 5) : Fin 5 :=
    if i = ⟨0, by omega⟩ then s0 else if i = s0 then ⟨0, by omega⟩ else i
  let k1 (i : Fin 5) : Fin 5 := sw0 (k i)
  let s1 := k1 ⟨1, by omega⟩
  let sw1 (i : Fin 5) : Fin 5 :=
    if i = ⟨1, by omega⟩ then s1 else if i = s1 then ⟨1, by omega⟩ else i
  let k2 (i : Fin 5) : Fin 5 := sw1 (k1 i)
  let s2 := k2 ⟨2, by omega⟩
  let sw2 (i : Fin 5) : Fin 5 :=
    if i = ⟨2, by omega⟩ then s2 else if i = s2 then ⟨2, by omega⟩ else i
  let k3 (i : Fin 5) : Fin 5 := sw2 (k2 i)
  let s3 := k3 ⟨3, by omega⟩
  let sw3 (i : Fin 5) : Fin 5 :=
    if i = ⟨3, by omega⟩ then s3 else if i = s3 then ⟨3, by omega⟩ else i
  let k4 (i : Fin 5) : Fin 5 := sw3 (k3 i)
  have hsw_inv : ∀ (a b i : Fin 5),
      (let sw := fun x => if x = a then b else if x = b then a else x; sw (sw i) = i) := by
    intro a b i; dsimp only
    by_cases h1 : i = a
    · subst h1; by_cases h2 : b = i <;> simp [h2]
    · by_cases h2 : i = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hsw_inj : ∀ (a b i j : Fin 5),
      (if i = a then b else if i = b then a else i) =
      (if j = a then b else if j = b then a else j) → i = j := by
    intro a b i j hij
    have h1 := hsw_inv a b i
    have h2 := hsw_inv a b j
    dsimp only at h1 h2
    rw [← h1, hij, h2]
  have hk1_inj : ∀ i j, k1 i = k1 j → i = j := fun i j hij => hkinj i j (hsw_inj _ _ _ _ hij)
  have hk2_inj : ∀ i j, k2 i = k2 j → i = j := fun i j hij => hk1_inj i j (hsw_inj _ _ _ _ hij)
  have hk3_inj : ∀ i j, k3 i = k3 j → i = j := fun i j hij => hk2_inj i j (hsw_inj _ _ _ _ hij)
  have hk4_inj : ∀ i j, k4 i = k4 j → i = j := fun i j hij => hk3_inj i j (hsw_inj _ _ _ _ hij)
  have hk1_0 : k1 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    show sw0 s0 = ⟨0, by omega⟩; dsimp only [sw0]
    by_cases h0 : s0 = ⟨0, by omega⟩ <;> simp [h0]
  have hs1_ne0 : s1 ≠ ⟨0, by omega⟩ := fun hs => by
    have := hk1_inj ⟨1, by omega⟩ ⟨0, by omega⟩ (hs.trans hk1_0.symm); simp at this
  have hk2_0 : k2 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    show sw1 (k1 ⟨0, by omega⟩) = ⟨0, by omega⟩; rw [hk1_0]; dsimp only [sw1]
    rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), if_neg hs1_ne0.symm]
  have hk2_1 : k2 ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    show sw1 s1 = ⟨1, by omega⟩; dsimp only [sw1]
    by_cases h1 : s1 = ⟨1, by omega⟩ <;> simp [h1]
  have hs2_ne0 : s2 ≠ ⟨0, by omega⟩ := fun hs => by
    have := hk2_inj ⟨2, by omega⟩ ⟨0, by omega⟩ (hs.trans hk2_0.symm); simp at this
  have hs2_ne1 : s2 ≠ ⟨1, by omega⟩ := fun hs => by
    have := hk2_inj ⟨2, by omega⟩ ⟨1, by omega⟩ (hs.trans hk2_1.symm); simp at this
  have hk3_0 : k3 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    show sw2 (k2 ⟨0, by omega⟩) = ⟨0, by omega⟩; rw [hk2_0]; dsimp only [sw2]
    rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), if_neg hs2_ne0.symm]
  have hk3_1 : k3 ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    show sw2 (k2 ⟨1, by omega⟩) = ⟨1, by omega⟩; rw [hk2_1]; dsimp only [sw2]
    rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), if_neg hs2_ne1.symm]
  have hk3_2 : k3 ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
    show sw2 s2 = ⟨2, by omega⟩; dsimp only [sw2]
    by_cases h2 : s2 = ⟨2, by omega⟩ <;> simp [h2]
  have hs3_ne0 : s3 ≠ ⟨0, by omega⟩ := fun hs => by
    have := hk3_inj ⟨3, by omega⟩ ⟨0, by omega⟩ (hs.trans hk3_0.symm); simp at this
  have hs3_ne1 : s3 ≠ ⟨1, by omega⟩ := fun hs => by
    have := hk3_inj ⟨3, by omega⟩ ⟨1, by omega⟩ (hs.trans hk3_1.symm); simp at this
  have hs3_ne2 : s3 ≠ ⟨2, by omega⟩ := fun hs => by
    have := hk3_inj ⟨3, by omega⟩ ⟨2, by omega⟩ (hs.trans hk3_2.symm); simp at this
  have hk4_0 : k4 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    show sw3 (k3 ⟨0, by omega⟩) = ⟨0, by omega⟩; rw [hk3_0]; dsimp only [sw3]
    rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), if_neg hs3_ne0.symm]
  have hk4_1 : k4 ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
    show sw3 (k3 ⟨1, by omega⟩) = ⟨1, by omega⟩; rw [hk3_1]; dsimp only [sw3]
    rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), if_neg hs3_ne1.symm]
  have hk4_2 : k4 ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
    show sw3 (k3 ⟨2, by omega⟩) = ⟨2, by omega⟩; rw [hk3_2]; dsimp only [sw3]
    rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega), if_neg hs3_ne2.symm]
  have hk4_3 : k4 ⟨3, by omega⟩ = ⟨3, by omega⟩ := by
    show sw3 s3 = ⟨3, by omega⟩; dsimp only [sw3]
    by_cases h3 : s3 = ⟨3, by omega⟩ <;> simp [h3]
  have hk4_id : ∀ i, k4 i = i := by
    refine fin5_cases hk4_0 hk4_1 hk4_2 hk4_3 ?_
    have hne0 : k4 ⟨4, by omega⟩ ≠ ⟨0, by omega⟩ := fun hs => by
      have := hk4_inj ⟨4, by omega⟩ ⟨0, by omega⟩ (hs.trans hk4_0.symm); simp at this
    have hne1 : k4 ⟨4, by omega⟩ ≠ ⟨1, by omega⟩ := fun hs => by
      have := hk4_inj ⟨4, by omega⟩ ⟨1, by omega⟩ (hs.trans hk4_1.symm); simp at this
    have hne2 : k4 ⟨4, by omega⟩ ≠ ⟨2, by omega⟩ := fun hs => by
      have := hk4_inj ⟨4, by omega⟩ ⟨2, by omega⟩ (hs.trans hk4_2.symm); simp at this
    have hne3 : k4 ⟨4, by omega⟩ ≠ ⟨3, by omega⟩ := fun hs => by
      have := hk4_inj ⟨4, by omega⟩ ⟨3, by omega⟩ (hs.trans hk4_3.symm); simp at this
    match h4 : k4 ⟨4, by omega⟩ with
    | ⟨0, _⟩ => exact absurd h4 hne0
    | ⟨1, _⟩ => exact absurd h4 hne1
    | ⟨2, _⟩ => exact absurd h4 hne2
    | ⟨3, _⟩ => exact absurd h4 hne3
    | ⟨4, _⟩ => rfl
  have hk_eq : ∀ i, k i = sw0 (sw1 (sw2 (sw3 i))) := by
    intro i
    have e3 : k3 i = sw3 i := (hsw_inv ⟨3, by omega⟩ s3 (k3 i)).symm.trans (congrArg sw3 (hk4_id i))
    have e2 : k2 i = sw2 (sw3 i) := (hsw_inv ⟨2, by omega⟩ s2 (k2 i)).symm.trans (congrArg sw2 e3)
    have e1 : k1 i = sw1 (sw2 (sw3 i)) := (hsw_inv ⟨1, by omega⟩ s1 (k1 i)).symm.trans (congrArg sw1 e2)
    exact (hsw_inv ⟨0, by omega⟩ s0 (k i)).symm.trans (congrArg sw0 e1)
  have hcomp_eq : permComp h k = (fun i => h (sw0 (sw1 (sw2 (sw3 i))))) :=
    funext fun i => congrArg h (hk_eq i)
  have hk_eq' : k = (fun i => sw0 (sw1 (sw2 (sw3 i)))) := funext hk_eq
  have step : ∀ (u : Fin 5 → Fin 5) (a b : Fin 5),
      permSign5 (fun i => u (if i = a then b else if i = b then a else i)) =
      (if a = b then 1 else -1) * permSign5 u := by
    intro u a b
    by_cases hab : a = b
    · subst hab
      have heq : (fun i => u (if i = a then a else if i = a then a else i)) = u :=
        funext fun i => by by_cases hi : i = a <;> simp [hi]
      rw [heq]; simp
    · simp [hab, permSign5_swap u a b hab]
  rw [hcomp_eq, hk_eq']
  have r1 := step (fun i => h (sw0 (sw1 (sw2 i)))) ⟨3, by omega⟩ s3
  have r2 := step (fun i => h (sw0 (sw1 i))) ⟨2, by omega⟩ s2
  have r3 := step (fun i => h (sw0 i)) ⟨1, by omega⟩ s1
  have r4 := step h ⟨0, by omega⟩ s0
  have q1 := step (fun i => sw0 (sw1 (sw2 i))) ⟨3, by omega⟩ s3
  have q2 := step (fun i => sw0 (sw1 i)) ⟨2, by omega⟩ s2
  have q3 := step (fun i => sw0 i) ⟨1, by omega⟩ s1
  have q4 := step (fun i => i) ⟨0, by omega⟩ s0
  have hid : permSign5 (fun i : Fin 5 => i) = 288 := by decide
  change permSign5 (fun i => h (sw0 (sw1 (sw2 (sw3 i))))) * 288 =
    permSign5 h * permSign5 (fun i => sw0 (sw1 (sw2 (sw3 i))))
  rw [r1, r2, r3, r4, q1, q2, q3, q4, hid]
  grind

private theorem isA5_id : IsA5 permId :=
  ⟨by decide, permId, fun _ => rfl, fun _ => rfl⟩

private theorem isA5_comp {f g : Fin 5 → Fin 5} (hf : IsA5 f) (hg : IsA5 g) :
    IsA5 (permComp f g) := by
  obtain ⟨hfs, finv, hfl, hfr⟩ := hf
  obtain ⟨hgs, ginv, hgl, hgr⟩ := hg
  have hginj : ∀ i j, g i = g j → i = j := fun i j hij => by
    have := congrArg ginv hij; rwa [hgl, hgl] at this
  have hm := permSign5_mul_eq f g hginj
  rw [hfs, hgs] at hm
  refine ⟨by omega, permComp ginv finv, ?_, ?_⟩
  · intro i; simp [permComp, hfl, hgl]
  · intro i; simp [permComp, hfr, hgr]

private theorem isA5_inv {f : Fin 5 → Fin 5} (hf : IsA5 f) :
    ∃ g, IsA5 g ∧ (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i) := by
  obtain ⟨hfs, finv, hfl, hfr⟩ := hf
  have hinv_inj : ∀ i j, finv i = finv j → i = j := fun i j hij => by
    have := congrArg f hij; rwa [hfr, hfr] at this
  have hm := permSign5_mul_eq f finv hinv_inj
  have hid : permComp f finv = permId := funext hfr
  have h288 : permSign5 permId = 288 := by decide
  rw [hid, h288, hfs] at hm
  exact ⟨finv, ⟨by omega, f, hfr, hfl⟩, hfl, hfr⟩

/-- Encode a 5-tuple of `Fin 5` as a function `Fin 5 → Fin 5`. -/
private def tupleToFn5 (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2.1
  | ⟨4, _⟩ => t.2.2.2.2

/-- Decode a function `Fin 5 → Fin 5` to a 5-tuple. -/
private def fn5ToTuple (f : Fin 5 → Fin 5) : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  (f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩, f ⟨4, by omega⟩)

private theorem tupleToFn5_fn5ToTuple (f : Fin 5 → Fin 5) :
    tupleToFn5 (fn5ToTuple f) = f := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

private def a5ConjTriples : List ((Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) × Fin 5 × (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)) := [
  ((⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩), ⟨0, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)),
  ((⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩), ⟨1, by omega⟩, (⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)),
  ((⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩), ⟨1, by omega⟩, (⟨4, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)),
  ((⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩), ⟨2, by omega⟩, (⟨4, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)),
  ((⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩), ⟨1, by omega⟩, (⟨4, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)),
  ((⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩), ⟨1, by omega⟩, (⟨3, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩)),
  ((⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩), ⟨1, by omega⟩, (⟨3, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩)),
  ((⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩), ⟨1, by omega⟩, (⟨4, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)),
  ((⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ⟨2, by omega⟩, (⟨4, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)),
  ((⟨0, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩), ⟨1, by omega⟩, (⟨4, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩)),
  ((⟨0, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩), ⟨1, by omega⟩, (⟨3, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)),
  ((⟨0, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩), ⟨2, by omega⟩, (⟨4, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩)),
  ((⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)),
  ((⟨1, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)),
  ((⟨1, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩)),
  ((⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)),
  ((⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)),
  ((⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩)),
  ((⟨1, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)),
  ((⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)),
  ((⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩)),
  ((⟨1, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩)),
  ((⟨1, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩)),
  ((⟨1, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩)),
  ((⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩)),
  ((⟨2, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)),
  ((⟨2, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩)),
  ((⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩)),
  ((⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩)),
  ((⟨2, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩)),
  ((⟨2, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩)),
  ((⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)),
  ((⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩)),
  ((⟨2, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩)),
  ((⟨2, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩)),
  ((⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩)),
  ((⟨3, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)),
  ((⟨3, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩)),
  ((⟨3, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)),
  ((⟨3, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)),
  ((⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)),
  ((⟨3, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)),
  ((⟨3, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)),
  ((⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩)),
  ((⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩)),
  ((⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)),
  ((⟨3, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩)),
  ((⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)),
  ((⟨4, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)),
  ((⟨4, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩)),
  ((⟨4, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩)),
  ((⟨4, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩)),
  ((⟨4, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩), ⟨1, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)),
  ((⟨4, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩)),
  ((⟨4, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)),
  ((⟨4, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩)),
  ((⟨4, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩), ⟨4, by omega⟩, (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩)),
  ((⟨4, by omega⟩, ⟨3, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩)),
  ((⟨4, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩), ⟨3, by omega⟩, (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩)),
  ((⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩), ⟨2, by omega⟩, (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩))
]

private def a5Tuples : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  a5ConjTriples.map (fun x => x.1)

private def a5List : List (Fin 5 → Fin 5) := a5Tuples.map tupleToFn5

private theorem a5Tuples_length : a5Tuples.length = 60 := rfl

private theorem a5Tuples_nodup : a5Tuples.Nodup := by decide

private theorem a5Tuples_sign : ∀ t ∈ a5Tuples, permSign5 (tupleToFn5 t) = 288 := by decide

private theorem permSign5_288_inj (f : Fin 5 → Fin 5) (hf : permSign5 f = 288) :
    ∀ i j : Fin 5, f i = f j → i = j := by
  intro i j hij
  exact Classical.byContradiction fun hne => by
    have hzero : permSign5 f = 0 := by
      revert i j hij hne
      refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
        (refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hij hne <;>
          first | exact absurd rfl hne | (dsimp only [permSign5]; rw [hij]; simp only [Int.sub_self, Int.zero_mul, Int.mul_zero]))
    omega

private def isEvenTuple5 (t : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) : Bool :=
  let (a, b, c, d, e) := t
  let inv :=
    (if b.val < a.val then 1 else 0) +
    (if c.val < a.val then 1 else 0) +
    (if d.val < a.val then 1 else 0) +
    (if e.val < a.val then 1 else 0) +
    (if c.val < b.val then 1 else 0) +
    (if d.val < b.val then 1 else 0) +
    (if e.val < b.val then 1 else 0) +
    (if d.val < c.val then 1 else 0) +
    (if e.val < c.val then 1 else 0) +
    (if e.val < d.val then 1 else 0)
  inv % 2 == 0

private def allEvenTuples5 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap fun a =>
  ((List.finRange 5).filter (· != a)).flatMap fun b =>
  ((List.finRange 5).filter fun x => x != a && x != b).flatMap fun c =>
  ((List.finRange 5).filter fun x => x != a && x != b && x != c).flatMap fun d =>
  ((List.finRange 5).filter fun x => x != a && x != b && x != c && x != d).filterMap fun e =>
  if isEvenTuple5 (a, b, c, d, e) then some (a, b, c, d, e) else none

private theorem allEvenTuples5_eq_a5Tuples : allEvenTuples5 = a5Tuples := rfl

private theorem permSign5_288_isEvenTuple5 (f : Fin 5 → Fin 5) (hf : permSign5 f = 288) :
    isEvenTuple5 (fn5ToTuple f) = true := by
  have hmul : ∀ (p q : Int) (bp bq : Bool),
      (if bp = true then p < 0 else p > 0) →
      (if bq = true then q < 0 else q > 0) →
      (if (bp != bq) = true then p * q < 0 else p * q > 0) := by
    intro p q bp bq hp hq
    cases bp <;> cases bq
    · exact Int.mul_pos hp hq
    · exact Int.mul_neg_of_pos_of_neg hp hq
    · exact Int.mul_neg_of_neg_of_pos hp hq
    · exact Int.mul_pos_of_neg_of_neg hp hq
  have hinj := permSign5_288_inj f hf
  have hne_fin : ∀ (a b : Fin 5), a.val ≠ b.val → a ≠ b := fun _ _ h heq => h (congrArg Fin.val heq)
  have hdiff : ∀ (i j : Fin 5), i ≠ j →
      if decide ((f j).val < (f i).val) = true then
        (Int.ofNat (f j).val - Int.ofNat (f i).val) < 0
      else
        (Int.ofNat (f j).val - Int.ofNat (f i).val) > 0 := by
    intro i j hij
    have hne : (f i).val ≠ (f j).val := fun h => hij (hinj i j (Fin.ext h))
    by_cases hlt : (f j).val < (f i).val
    · rw [if_pos (decide_eq_true hlt)]; change ((f j).val : Int) - ((f i).val : Int) < 0; omega
    · rw [if_neg (by simp [hlt])]; change ((f j).val : Int) - ((f i).val : Int) > 0; omega
  have d01 := hdiff ⟨0, by omega⟩ ⟨1, by omega⟩ (hne_fin _ _ (by dsimp; omega))
  have d02 := hdiff ⟨0, by omega⟩ ⟨2, by omega⟩ (hne_fin _ _ (by dsimp; omega))
  have d03 := hdiff ⟨0, by omega⟩ ⟨3, by omega⟩ (hne_fin _ _ (by dsimp; omega))
  have d04 := hdiff ⟨0, by omega⟩ ⟨4, by omega⟩ (hne_fin _ _ (by dsimp; omega))
  have d12 := hdiff ⟨1, by omega⟩ ⟨2, by omega⟩ (hne_fin _ _ (by dsimp; omega))
  have d13 := hdiff ⟨1, by omega⟩ ⟨3, by omega⟩ (hne_fin _ _ (by dsimp; omega))
  have d14 := hdiff ⟨1, by omega⟩ ⟨4, by omega⟩ (hne_fin _ _ (by dsimp; omega))
  have d23 := hdiff ⟨2, by omega⟩ ⟨3, by omega⟩ (hne_fin _ _ (by dsimp; omega))
  have d24 := hdiff ⟨2, by omega⟩ ⟨4, by omega⟩ (hne_fin _ _ (by dsimp; omega))
  have d34 := hdiff ⟨3, by omega⟩ ⟨4, by omega⟩ (hne_fin _ _ (by dsimp; omega))
  have p1 := hmul _ _ _ _ d01 d02
  have p2 := hmul _ _ _ _ p1 d12
  have p3 := hmul _ _ _ _ p2 d03
  have p4 := hmul _ _ _ _ p3 d13
  have p5 := hmul _ _ _ _ p4 d23
  have p6 := hmul _ _ _ _ p5 d04
  have p7 := hmul _ _ _ _ p6 d14
  have p8 := hmul _ _ _ _ p7 d24
  have p9 := hmul _ _ _ _ p8 d34
  have hpos : permSign5 f > 0 := by omega
  dsimp only [permSign5] at hpos
  have hbf : (((((((((decide ((f ⟨1, by omega⟩).val < (f ⟨0, by omega⟩).val) !=
      decide ((f ⟨2, by omega⟩).val < (f ⟨0, by omega⟩).val)) !=
      decide ((f ⟨2, by omega⟩).val < (f ⟨1, by omega⟩).val)) !=
      decide ((f ⟨3, by omega⟩).val < (f ⟨0, by omega⟩).val)) !=
      decide ((f ⟨3, by omega⟩).val < (f ⟨1, by omega⟩).val)) !=
      decide ((f ⟨3, by omega⟩).val < (f ⟨2, by omega⟩).val)) !=
      decide ((f ⟨4, by omega⟩).val < (f ⟨0, by omega⟩).val)) !=
      decide ((f ⟨4, by omega⟩).val < (f ⟨1, by omega⟩).val)) !=
      decide ((f ⟨4, by omega⟩).val < (f ⟨2, by omega⟩).val)) !=
      decide ((f ⟨4, by omega⟩).val < (f ⟨3, by omega⟩).val)) = false := by
    cases h : (((((((((decide ((f ⟨1, by omega⟩).val < (f ⟨0, by omega⟩).val) !=
      decide ((f ⟨2, by omega⟩).val < (f ⟨0, by omega⟩).val)) !=
      decide ((f ⟨2, by omega⟩).val < (f ⟨1, by omega⟩).val)) !=
      decide ((f ⟨3, by omega⟩).val < (f ⟨0, by omega⟩).val)) !=
      decide ((f ⟨3, by omega⟩).val < (f ⟨1, by omega⟩).val)) !=
      decide ((f ⟨3, by omega⟩).val < (f ⟨2, by omega⟩).val)) !=
      decide ((f ⟨4, by omega⟩).val < (f ⟨0, by omega⟩).val)) !=
      decide ((f ⟨4, by omega⟩).val < (f ⟨1, by omega⟩).val)) !=
      decide ((f ⟨4, by omega⟩).val < (f ⟨2, by omega⟩).val)) !=
      decide ((f ⟨4, by omega⟩).val < (f ⟨3, by omega⟩).val))
    · rfl
    · rw [h] at p9; simp only [↓reduceIte] at p9; exact False.elim (Int.lt_asymm hpos p9)
  have hstep : ∀ (n : Nat) (a : Bool) (P : Prop) [Decidable P],
      (n % 2 == 1) = a → ((n + if P then 1 else 0) % 2 == 1) = (a != decide P) := by
    intro n a P _ ha
    by_cases hP : P
    · rw [if_pos hP, decide_eq_true hP]; cases a <;> simp at ha ⊢ <;> omega
    · rw [if_neg hP, decide_eq_false hP]; cases a <;> simp at ha ⊢ <;> omega
  have s0 : ((if (f ⟨1, by omega⟩).val < (f ⟨0, by omega⟩).val then 1 else 0) % 2 == 1) =
      decide ((f ⟨1, by omega⟩).val < (f ⟨0, by omega⟩).val) := by
    by_cases hP : (f ⟨1, by omega⟩).val < (f ⟨0, by omega⟩).val
    · rw [if_pos hP, decide_eq_true hP]; rfl
    · rw [if_neg hP, decide_eq_false hP]; rfl
  have s1 := hstep _ _ ((f ⟨2, by omega⟩).val < (f ⟨0, by omega⟩).val) s0
  have s2 := hstep _ _ ((f ⟨2, by omega⟩).val < (f ⟨1, by omega⟩).val) s1
  have s3 := hstep _ _ ((f ⟨3, by omega⟩).val < (f ⟨0, by omega⟩).val) s2
  have s4 := hstep _ _ ((f ⟨3, by omega⟩).val < (f ⟨1, by omega⟩).val) s3
  have s5 := hstep _ _ ((f ⟨3, by omega⟩).val < (f ⟨2, by omega⟩).val) s4
  have s6 := hstep _ _ ((f ⟨4, by omega⟩).val < (f ⟨0, by omega⟩).val) s5
  have s7 := hstep _ _ ((f ⟨4, by omega⟩).val < (f ⟨1, by omega⟩).val) s6
  have s8 := hstep _ _ ((f ⟨4, by omega⟩).val < (f ⟨2, by omega⟩).val) s7
  have s9 := hstep _ _ ((f ⟨4, by omega⟩).val < (f ⟨3, by omega⟩).val) s8
  rw [hbf] at s9
  dsimp only [isEvenTuple5, fn5ToTuple]
  simp at s9 ⊢; omega

private theorem permSign5_288_mem_a5Tuples (f : Fin 5 → Fin 5) (hf : permSign5 f = 288) :
    fn5ToTuple f ∈ a5Tuples := by
  rw [← allEvenTuples5_eq_a5Tuples]
  have hinj := permSign5_288_inj f hf
  have heven := permSign5_288_isEvenTuple5 f hf
  have hne : ∀ (i j : Fin 5), i.val ≠ j.val → (f j != f i) = true := fun i j hij => by
    have : f j ≠ f i := fun h => hij (congrArg Fin.val (hinj j i h)).symm
    simp [this]
  dsimp only [allEvenTuples5, fn5ToTuple]
  rw [List.mem_flatMap]; refine ⟨f ⟨0, by omega⟩, List.mem_finRange _, ?_⟩
  rw [List.mem_flatMap]; refine ⟨f ⟨1, by omega⟩, List.mem_filter.mpr ⟨List.mem_finRange _, hne ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)⟩, ?_⟩
  rw [List.mem_flatMap]; refine ⟨f ⟨2, by omega⟩, List.mem_filter.mpr ⟨List.mem_finRange _, by rw [Bool.and_eq_true]; exact ⟨hne ⟨0, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega), hne ⟨1, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega)⟩⟩, ?_⟩
  rw [List.mem_flatMap]; refine ⟨f ⟨3, by omega⟩, List.mem_filter.mpr ⟨List.mem_finRange _, by rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨hne ⟨0, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega), hne ⟨1, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega)⟩, hne ⟨2, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega)⟩⟩, ?_⟩
  rw [List.mem_filterMap]; refine ⟨f ⟨4, by omega⟩, List.mem_filter.mpr ⟨List.mem_finRange _, by rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨⟨hne ⟨0, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega), hne ⟨1, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega)⟩, hne ⟨2, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega)⟩, hne ⟨3, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega)⟩⟩, ?_⟩
  dsimp only [fn5ToTuple] at heven
  rw [if_pos heven]

private theorem permSign5_288_isA5 (f : Fin 5 → Fin 5) (hf : permSign5 f = 288) : IsA5 f := by
  have hinj := permSign5_288_inj f hf
  have hmem := permSign5_288_mem_a5Tuples f hf
  have hsurj_all : ∀ t ∈ a5Tuples, ∀ y : Fin 5, ∃ x : Fin 5, tupleToFn5 t x = y := by decide
  let inv (y : Fin 5) : Fin 5 :=
    if f ⟨0, by omega⟩ = y then ⟨0, by omega⟩
    else if f ⟨1, by omega⟩ = y then ⟨1, by omega⟩
    else if f ⟨2, by omega⟩ = y then ⟨2, by omega⟩
    else if f ⟨3, by omega⟩ = y then ⟨3, by omega⟩
    else ⟨4, by omega⟩
  have hfr : ∀ y, f (inv y) = y := by
    intro y
    obtain ⟨x, hx⟩ := hsurj_all (fn5ToTuple f) hmem y
    rw [tupleToFn5_fn5ToTuple] at hx
    dsimp only [inv]
    by_cases h0 : f ⟨0, by omega⟩ = y
    · rw [if_pos h0]; exact h0
    · rw [if_neg h0]
      by_cases h1 : f ⟨1, by omega⟩ = y
      · rw [if_pos h1]; exact h1
      · rw [if_neg h1]
        by_cases h2 : f ⟨2, by omega⟩ = y
        · rw [if_pos h2]; exact h2
        · rw [if_neg h2]
          by_cases h3 : f ⟨3, by omega⟩ = y
          · rw [if_pos h3]; exact h3
          · rw [if_neg h3]
            match hx_eq : x with
            | ⟨0, _⟩ => rw [hx_eq] at hx; exact absurd hx h0
            | ⟨1, _⟩ => rw [hx_eq] at hx; exact absurd hx h1
            | ⟨2, _⟩ => rw [hx_eq] at hx; exact absurd hx h2
            | ⟨3, _⟩ => rw [hx_eq] at hx; exact absurd hx h3
            | ⟨4, _⟩ => rw [hx_eq] at hx; exact hx
  have hfl : ∀ x, inv (f x) = x := fun x => hinj _ _ (hfr (f x))
  exact ⟨hf, inv, hfl, hfr⟩

private theorem mem_a5List_iff (g : Fin 5 → Fin 5) : g ∈ a5List ↔ IsA5 g := by
  constructor
  · intro hg
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    exact permSign5_288_isA5 (tupleToFn5 t) (a5Tuples_sign t ht)
  · intro hg
    exact List.mem_map.mpr ⟨fn5ToTuple g, permSign5_288_mem_a5Tuples g hg.1, tupleToFn5_fn5ToTuple g⟩

private theorem a5List_length : a5List.length = 60 := by
  simp [a5List, a5Tuples_length]

private theorem list_nodup_map {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hl.2⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact hl.1 (hf b a hfb ▸ hb)

private theorem a5List_nodup : a5List.Nodup :=
  list_nodup_map (f := tupleToFn5) (fun _ _ h => congrArg fn5ToTuple h) a5Tuples_nodup

private def tupleComp (t₁ t₂ : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :
    Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  fn5ToTuple (permComp (tupleToFn5 t₁) (tupleToFn5 t₂))

/-- 5 conjugacy class representatives of `A₅`:
    `1`, `(0 1 2)`, `(0 1)(2 3)`, `(0 1 2 3 4)`, `(0 2 1 3 4)`. -/
private def a5RepTuples : Fin 5 → (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)
  | ⟨0, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)
  | ⟨1, _⟩ => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)
  | ⟨2, _⟩ => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩)
  | ⟨3, _⟩ => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩)
  | ⟨4, _⟩ => (⟨2, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩)

private def a5Reps (i : Fin 5) : Fin 5 → Fin 5 := tupleToFn5 (a5RepTuples i)

private def a5RepsInvTuples : Fin 5 → (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5)
  | ⟨0, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)
  | ⟨1, _⟩ => (⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)
  | ⟨2, _⟩ => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩)
  | ⟨3, _⟩ => (⟨4, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)
  | ⟨4, _⟩ => (⟨4, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)

private def a5RepsInv (i : Fin 5) : Fin 5 → Fin 5 := tupleToFn5 (a5RepsInvTuples i)

private theorem a5Reps_isA5 (i : Fin 5) : IsA5 (a5Reps i) := by
  revert i; refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> (apply permSign5_288_isA5; decide)

private theorem a5RepsInv_isA5 (i : Fin 5) : IsA5 (a5RepsInv i) := by
  revert i; refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> (apply permSign5_288_isA5; decide)

private theorem a5Reps_left_inv (i : Fin 5) (x : Fin 5) : a5RepsInv i (a5Reps i x) = x := by
  revert i x; refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> (refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> decide)

private theorem a5Reps_right_inv (i : Fin 5) (x : Fin 5) : a5Reps i (a5RepsInv i x) = x := by
  revert i x; refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> (refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> decide)

private theorem a5Reps_not_conj (i j : Fin 5) (hij : i ≠ j) :
    ¬ ∃ h, IsA5 h ∧ permComp h (a5Reps j) = permComp (a5Reps i) h := by
  intro ⟨h, hh, heq⟩
  have hconj_pow : ∀ k : Nat, ∀ x : Fin 5,
      h (Nat.repeat (a5Reps j) k x) = Nat.repeat (a5Reps i) k (h x) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ r ih =>
      intro x
      change h (a5Reps j (Nat.repeat (a5Reps j) r x)) = a5Reps i (Nat.repeat (a5Reps i) r (h x))
      have e := congrFun heq (Nat.repeat (a5Reps j) r x)
      dsimp only [permComp] at e
      rw [e, ih x]
  have horder : ∀ (k : Nat), (∀ x, Nat.repeat (a5Reps i) k x = x) →
      (∀ x, Nat.repeat (a5Reps j) k x = x) := by
    intro k hk x
    have h1 := hconj_pow k x
    rw [hk (h x)] at h1
    exact permSign5_288_inj h hh.1 _ _ h1
  have horder_sym : ∀ (k : Nat), (∀ x, Nat.repeat (a5Reps j) k x = x) →
      (∀ x, Nat.repeat (a5Reps i) k x = x) := by
    intro k hk x
    obtain ⟨_, hinv, _, hhr⟩ := hh
    have h1 := hconj_pow k (hinv x)
    rw [hk (hinv x), hhr x] at h1
    exact h1.symm
  have hrep34 : ∀ (a b : Fin 5),
      (a = ⟨3, by omega⟩ ∧ b = ⟨4, by omega⟩) ∨ (a = ⟨4, by omega⟩ ∧ b = ⟨3, by omega⟩) →
      ∀ f, IsA5 f → permComp f (a5Reps b) = permComp (a5Reps a) f → False := by
    intro a b hab f hf hfeq
    have hfp : ∀ k x, f (Nat.repeat (a5Reps b) k x) = Nat.repeat (a5Reps a) k (f x) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ r ih =>
        intro x
        change f (a5Reps b (Nat.repeat (a5Reps b) r x)) = a5Reps a (Nat.repeat (a5Reps a) r (f x))
        have e := congrFun hfeq (Nat.repeat (a5Reps b) r x)
        dsimp only [permComp] at e; rw [e, ih x]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- f ∘ rep4 = rep3 ∘ f; rep4 orbit of 0 is 0 -> 2 -> 1 -> 3 -> 4
      have f2 : f ⟨2, by omega⟩ = a5Reps ⟨3, by omega⟩ (f ⟨0, by omega⟩) := hfp 1 ⟨0, by omega⟩
      have f1 : f ⟨1, by omega⟩ = a5Reps ⟨3, by omega⟩ (a5Reps ⟨3, by omega⟩ (f ⟨0, by omega⟩)) := hfp 2 ⟨0, by omega⟩
      have f3 : f ⟨3, by omega⟩ = a5Reps ⟨3, by omega⟩ (a5Reps ⟨3, by omega⟩ (a5Reps ⟨3, by omega⟩ (f ⟨0, by omega⟩))) := hfp 3 ⟨0, by omega⟩
      have f4 : f ⟨4, by omega⟩ = a5Reps ⟨3, by omega⟩ (a5Reps ⟨3, by omega⟩ (a5Reps ⟨3, by omega⟩ (a5Reps ⟨3, by omega⟩ (f ⟨0, by omega⟩)))) := hfp 4 ⟨0, by omega⟩
      have hs := hf.1
      dsimp only [permSign5] at hs
      rw [f1, f2, f3, f4] at hs
      have hlt := (f ⟨0, by omega⟩).isLt
      match h0 : (f ⟨0, by omega⟩).val with
      | 0 => have e : f ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext h0; rw [e] at hs; simp [a5Reps, a5RepTuples, tupleToFn5] at hs; omega
      | 1 => have e : f ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext h0; rw [e] at hs; simp [a5Reps, a5RepTuples, tupleToFn5] at hs; omega
      | 2 => have e : f ⟨0, by omega⟩ = ⟨2, by omega⟩ := Fin.ext h0; rw [e] at hs; simp [a5Reps, a5RepTuples, tupleToFn5] at hs; omega
      | 3 => have e : f ⟨0, by omega⟩ = ⟨3, by omega⟩ := Fin.ext h0; rw [e] at hs; simp [a5Reps, a5RepTuples, tupleToFn5] at hs; omega
      | 4 => have e : f ⟨0, by omega⟩ = ⟨4, by omega⟩ := Fin.ext h0; rw [e] at hs; simp [a5Reps, a5RepTuples, tupleToFn5] at hs; omega
      | _ + 5 => omega
    · -- f ∘ rep3 = rep4 ∘ f; rep3 orbit of 0 is 0 -> 1 -> 2 -> 3 -> 4
      have f1 : f ⟨1, by omega⟩ = a5Reps ⟨4, by omega⟩ (f ⟨0, by omega⟩) := hfp 1 ⟨0, by omega⟩
      have f2 : f ⟨2, by omega⟩ = a5Reps ⟨4, by omega⟩ (a5Reps ⟨4, by omega⟩ (f ⟨0, by omega⟩)) := hfp 2 ⟨0, by omega⟩
      have f3 : f ⟨3, by omega⟩ = a5Reps ⟨4, by omega⟩ (a5Reps ⟨4, by omega⟩ (a5Reps ⟨4, by omega⟩ (f ⟨0, by omega⟩))) := hfp 3 ⟨0, by omega⟩
      have f4 : f ⟨4, by omega⟩ = a5Reps ⟨4, by omega⟩ (a5Reps ⟨4, by omega⟩ (a5Reps ⟨4, by omega⟩ (a5Reps ⟨4, by omega⟩ (f ⟨0, by omega⟩)))) := hfp 4 ⟨0, by omega⟩
      have hs := hf.1
      dsimp only [permSign5] at hs
      rw [f1, f2, f3, f4] at hs
      have hlt := (f ⟨0, by omega⟩).isLt
      match h0 : (f ⟨0, by omega⟩).val with
      | 0 => have e : f ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext h0; rw [e] at hs; simp [a5Reps, a5RepTuples, tupleToFn5] at hs; omega
      | 1 => have e : f ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext h0; rw [e] at hs; simp [a5Reps, a5RepTuples, tupleToFn5] at hs; omega
      | 2 => have e : f ⟨0, by omega⟩ = ⟨2, by omega⟩ := Fin.ext h0; rw [e] at hs; simp [a5Reps, a5RepTuples, tupleToFn5] at hs; omega
      | 3 => have e : f ⟨0, by omega⟩ = ⟨3, by omega⟩ := Fin.ext h0; rw [e] at hs; simp [a5Reps, a5RepTuples, tupleToFn5] at hs; omega
      | 4 => have e : f ⟨0, by omega⟩ = ⟨4, by omega⟩ := Fin.ext h0; rw [e] at hs; simp [a5Reps, a5RepTuples, tupleToFn5] at hs; omega
      | _ + 5 => omega
  revert i j hij heq hconj_pow horder horder_sym
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    (refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hij heq hconj_pow horder horder_sym)
  · exact absurd rfl hij
  · have := horder 1 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder 1 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder 1 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder 1 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder_sym 1 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · exact absurd rfl hij
  · have := horder_sym 2 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder 3 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder 3 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder_sym 1 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder 2 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · exact absurd rfl hij
  · have := horder 2 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder 2 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder_sym 1 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder_sym 3 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder_sym 2 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · exact absurd rfl hij
  · exact hrep34 ⟨3, by omega⟩ ⟨4, by omega⟩ (Or.inl ⟨rfl, rfl⟩) h hh heq
  · have := horder_sym 1 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder_sym 3 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · have := horder_sym 2 (by decide) ⟨0, by omega⟩; exact absurd this (by decide)
  · exact hrep34 ⟨4, by omega⟩ ⟨3, by omega⟩ (Or.inr ⟨rfl, rfl⟩) h hh heq
  · exact absurd rfl hij

private theorem a5_every_conj_rep :
    ∀ t ∈ a5Tuples, ∃ i : Fin 5, ∃ h ∈ a5Tuples,
      tupleComp h t = tupleComp (a5RepTuples i) h := by
  have htriples : ∀ tr ∈ a5ConjTriples,
      tr.2.2 ∈ a5Tuples ∧ tupleComp tr.2.2 tr.1 = tupleComp (a5RepTuples tr.2.1) tr.2.2 := by decide
  intro t ht
  obtain ⟨tr, htr, rfl⟩ := List.mem_map.mp ht
  have hc := htriples tr htr
  exact ⟨tr.2.1, tr.2.2, hc.1, hc.2⟩

private theorem a5_perfect (M : Type) (z : M) (addM : M → M → M)
    (hassoc : ∀ a b c, addM (addM a b) c = addM a (addM b c))
    (hcomm : ∀ a b, addM a b = addM b a)
    (hz : ∀ a, addM z a = a)
    (hinv : ∀ a, ∃ b, addM a b = z)
    (φ : (Fin 5 → Fin 5) → M)
    (hhom : ∀ x y, IsA5 x → IsA5 y → φ (permComp x y) = addM (φ x) (φ y)) :
    ∀ g, IsA5 g → φ g = z := by
  have hz_right : ∀ a, addM a z = a := fun a => (hcomm a z).trans (hz a)
  have hcancel : ∀ a b c, addM a b = addM a c → b = c := by
    intro a b c habc
    obtain ⟨ainv, hainv⟩ := hinv a
    have h1 : addM ainv (addM a b) = addM ainv (addM a c) := congrArg (addM ainv) habc
    rw [← hassoc, ← hassoc, hcomm ainv a, hainv, hz, hz] at h1
    exact h1
  have hφ_id : φ permId = z := by
    have h1 : φ (permComp permId permId) = addM (φ permId) (φ permId) :=
      hhom permId permId isA5_id isA5_id
    have h2 : addM (φ permId) z = addM (φ permId) (φ permId) := by
      rw [hz_right]; exact h1
    exact (hcancel _ _ _ h2).symm
  have hφ_conj : ∀ h x y, IsA5 h → IsA5 x → IsA5 y →
      permComp h x = permComp y h → φ x = φ y := by
    intro h x y hh hx hy heq
    have h1 := congrArg φ heq
    rw [hhom h x hh hx, hhom y h hy hh, hcomm (φ y) (φ h)] at h1
    exact hcancel _ _ _ h1
  have hφ_comm : ∀ u v uinv vinv, IsA5 u → IsA5 v → IsA5 uinv → IsA5 vinv →
      permComp u uinv = permId → permComp v vinv = permId →
      φ (permComp u (permComp v (permComp uinv vinv))) = z := by
    intro u v uinv vinv hu hv hui hvi huu hvv
    rw [hhom u _ hu (isA5_comp hv (isA5_comp hui hvi)),
        hhom v _ hv (isA5_comp hui hvi),
        hhom uinv vinv hui hvi]
    have h1 : addM (φ u) (φ uinv) = z := by
      rw [← hhom u uinv hu hui, huu, hφ_id]
    have h2 : addM (φ v) (φ vinv) = z := by
      rw [← hhom v vinv hv hvi, hvv, hφ_id]
    calc addM (φ u) (addM (φ v) (addM (φ uinv) (φ vinv)))
        = addM (φ u) (addM (φ uinv) (addM (φ v) (φ vinv))) := by
          rw [← hassoc (φ v) (φ uinv), hcomm (φ v) (φ uinv), hassoc]
      _ = addM (addM (φ u) (φ uinv)) (addM (φ v) (φ vinv)) := by rw [← hassoc]
      _ = addM z z := by rw [h1, h2]
      _ = z := hz z
  -- rep1 = (0 1 2) = [u1, v1] where u1 = (0 1)(3 4), v1 = (0 2)(3 4)
  let u1 := tupleToFn5 (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩)
  let v1 := tupleToFn5 (⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩)
  have hu1 : IsA5 u1 := permSign5_288_isA5 u1 (by decide)
  have hv1 : IsA5 v1 := permSign5_288_isA5 v1 (by decide)
  have hu1_sq : permComp u1 u1 = permId := funext (fin5_cases rfl rfl rfl rfl rfl)
  have hv1_sq : permComp v1 v1 = permId := funext (fin5_cases rfl rfl rfl rfl rfl)
  have hrep1_eq : a5Reps ⟨1, by omega⟩ = permComp u1 (permComp v1 (permComp u1 v1)) :=
    funext (fin5_cases rfl rfl rfl rfl rfl)
  have hφ_rep1 : φ (a5Reps ⟨1, by omega⟩) = z := by
    rw [hrep1_eq]; exact hφ_comm u1 v1 u1 v1 hu1 hv1 hu1 hv1 hu1_sq hv1_sq
  -- rep2 = (0 1)(2 3) = [u2, v2] where u2 = (0 1 2), v2 = (0 1 3)
  let u2 := tupleToFn5 (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)
  let u2i := tupleToFn5 (⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)
  let v2 := tupleToFn5 (⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩)
  let v2i := tupleToFn5 (⟨3, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩)
  have hu2 : IsA5 u2 := permSign5_288_isA5 u2 (by decide)
  have hu2i : IsA5 u2i := permSign5_288_isA5 u2i (by decide)
  have hv2 : IsA5 v2 := permSign5_288_isA5 v2 (by decide)
  have hv2i : IsA5 v2i := permSign5_288_isA5 v2i (by decide)
  have hu2_inv : permComp u2 u2i = permId := funext (fin5_cases rfl rfl rfl rfl rfl)
  have hv2_inv : permComp v2 v2i = permId := funext (fin5_cases rfl rfl rfl rfl rfl)
  have hrep2_eq : a5Reps ⟨2, by omega⟩ = permComp u2 (permComp v2 (permComp u2i v2i)) :=
    funext (fin5_cases rfl rfl rfl rfl rfl)
  have hφ_rep2 : φ (a5Reps ⟨2, by omega⟩) = z := by
    rw [hrep2_eq]; exact hφ_comm u2 v2 u2i v2i hu2 hv2 hu2i hv2i hu2_inv hv2_inv
  -- rep3 = (0 1 2 3 4) = (0 1 2) ∘ (2 3 4), and (2 3 4) is conjugate to rep1
  let c234 := tupleToFn5 (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩)
  let conj234 := tupleToFn5 (⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
  have hc234 : IsA5 c234 := permSign5_288_isA5 c234 (by decide)
  have hconj234 : IsA5 conj234 := permSign5_288_isA5 conj234 (by decide)
  have h234_conj : permComp conj234 (a5Reps ⟨1, by omega⟩) = permComp c234 conj234 :=
    funext (fin5_cases rfl rfl rfl rfl rfl)
  have hφ_c234 : φ c234 = z :=
    (hφ_conj conj234 (a5Reps ⟨1, by omega⟩) c234 hconj234 (a5Reps_isA5 ⟨1, by omega⟩) hc234 h234_conj).symm.trans hφ_rep1
  have hrep3_eq : a5Reps ⟨3, by omega⟩ = permComp (a5Reps ⟨1, by omega⟩) c234 :=
    funext (fin5_cases rfl rfl rfl rfl rfl)
  have hφ_rep3 : φ (a5Reps ⟨3, by omega⟩) = z := by
    rw [hrep3_eq, hhom _ _ (a5Reps_isA5 ⟨1, by omega⟩) hc234, hφ_rep1, hφ_c234, hz]
  -- rep4 = (0 2 1 3 4) = (0 2 1) ∘ (1 3 4)
  let c021 := a5RepsInv ⟨1, by omega⟩
  let c134 := tupleToFn5 (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨1, by omega⟩)
  let conj021 := tupleToFn5 (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩)
  let conj134 := tupleToFn5 (⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
  have hc021 : IsA5 c021 := a5RepsInv_isA5 ⟨1, by omega⟩
  have hc134 : IsA5 c134 := permSign5_288_isA5 c134 (by decide)
  have hconj021 : IsA5 conj021 := permSign5_288_isA5 conj021 (by decide)
  have hconj134 : IsA5 conj134 := permSign5_288_isA5 conj134 (by decide)
  have h021_conj : permComp conj021 (a5Reps ⟨1, by omega⟩) = permComp c021 conj021 :=
    funext (fin5_cases rfl rfl rfl rfl rfl)
  have h134_conj : permComp conj134 (a5Reps ⟨1, by omega⟩) = permComp c134 conj134 :=
    funext (fin5_cases rfl rfl rfl rfl rfl)
  have hφ_c021 : φ c021 = z :=
    (hφ_conj conj021 (a5Reps ⟨1, by omega⟩) c021 hconj021 (a5Reps_isA5 ⟨1, by omega⟩) hc021 h021_conj).symm.trans hφ_rep1
  have hφ_c134 : φ c134 = z :=
    (hφ_conj conj134 (a5Reps ⟨1, by omega⟩) c134 hconj134 (a5Reps_isA5 ⟨1, by omega⟩) hc134 h134_conj).symm.trans hφ_rep1
  have hrep4_eq : a5Reps ⟨4, by omega⟩ = permComp c021 c134 :=
    funext (fin5_cases rfl rfl rfl rfl rfl)
  have hφ_rep4 : φ (a5Reps ⟨4, by omega⟩) = z := by
    rw [hrep4_eq, hhom _ _ hc021 hc134, hφ_c021, hφ_c134, hz]
  -- Every g ∈ A₅ is conjugate to one of the 5 representatives
  intro g hg
  have hmem := (mem_a5List_iff g).mpr hg
  obtain ⟨t, ht, htf⟩ := List.mem_map.mp hmem
  obtain ⟨i, ht_h, hh_mem, hconj_t⟩ := a5_every_conj_rep t ht
  have hh_a5 : IsA5 (tupleToFn5 ht_h) := permSign5_288_isA5 _ (a5Tuples_sign ht_h hh_mem)
  have hconj_fn : permComp (tupleToFn5 ht_h) g = permComp (a5Reps i) (tupleToFn5 ht_h) := by
    rw [← htf]
    have h1 := congrArg tupleToFn5 hconj_t
    dsimp only [tupleComp] at h1
    rw [tupleToFn5_fn5ToTuple, tupleToFn5_fn5ToTuple] at h1
    exact h1
  rw [hφ_conj (tupleToFn5 ht_h) g (a5Reps i) hh_a5 hg (a5Reps_isA5 i) hconj_fn]
  have hφ_rep0 : φ (a5Reps ⟨0, by omega⟩) = z := by
    rw [show a5Reps ⟨0, by omega⟩ = permId from funext fun x => match x with
      | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl]
    exact hφ_id
  exact fin5_cases (P := fun idx => φ (a5Reps idx) = z) hφ_rep0 hφ_rep1 hφ_rep2 hφ_rep3 hφ_rep4 i

-- ============================================================================
-- Section 2: Simplicial sets K(A₅, 1), S¹, and [S¹, K(A₅, 1)] ≅ Conj(A₅)
-- ============================================================================

private theorem isSSet_classifyingA5 : IsSSet classifyingA5 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem findFirstGe_lt {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) (k j : Nat) :
    findFirstGe f k j < m + 1 := by
  unfold findFirstGe
  by_cases h1 : j ≤ m
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : k ≤ (f ⟨j, by omega⟩).val
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]; exact findFirstGe_lt f k (j + 1)
  · simp only [h1, ↓reduceDIte]; omega
termination_by m + 1 - j

private theorem findFirstGe_spec {m n : Nat} (f : Fin (m + 1) → Fin (n + 1))
    (k j : Nat) (hj : ∀ t : Fin (m + 1), t.val < j → (f t).val < k) :
    (findFirstGe f k j = 0 → (k ≤ (f ⟨0, by omega⟩).val ∨ (f ⟨m, by omega⟩).val < k)) ∧
    (0 < findFirstGe f k j →
      k ≤ (f ⟨findFirstGe f k j, findFirstGe_lt f k j⟩).val ∧
      ∀ t : Fin (m + 1), t.val < findFirstGe f k j → (f t).val < k) := by
  by_cases h1 : j ≤ m
  · by_cases h2 : k ≤ (f ⟨j, by omega⟩).val
    · have hval : findFirstGe f k j = j := by unfold findFirstGe; rw [dif_pos h1, if_pos h2]
      constructor
      · intro h0; left; have hj0 : j = 0 := hval.symm.trans h0; subst hj0; exact h2
      · intro _
        refine ⟨?_, fun t ht => hj t (hval ▸ ht)⟩
        have hfin : (⟨findFirstGe f k j, findFirstGe_lt f k j⟩ : Fin (m + 1)) = ⟨j, by omega⟩ := Fin.ext hval
        rw [hfin]; exact h2
    · have hval : findFirstGe f k j = findFirstGe f k (j + 1) := by conv => lhs; unfold findFirstGe; rw [dif_pos h1, if_neg h2]
      have hj' : ∀ t : Fin (m + 1), t.val < j + 1 → (f t).val < k := by
        intro t ht
        by_cases htj : t.val < j
        · exact hj t htj
        · have heq : t = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact Nat.lt_of_not_le h2
      have ih := findFirstGe_spec f k (j + 1) hj'
      constructor
      · intro h0; exact ih.1 (hval.symm.trans h0)
      · intro hpos
        obtain ⟨ha, hb⟩ := ih.2 (hval ▸ hpos)
        refine ⟨?_, fun t ht => hb t (hval ▸ ht)⟩
        have hfin : (⟨findFirstGe f k j, findFirstGe_lt f k j⟩ : Fin (m + 1)) =
            ⟨findFirstGe f k (j + 1), findFirstGe_lt f k (j + 1)⟩ := Fin.ext hval
        rw [hfin]; exact ha
  · have hval : findFirstGe f k j = 0 := by unfold findFirstGe; rw [dif_neg h1]
    constructor
    · intro _; right; exact hj ⟨m, by omega⟩ (by omega)
    · intro h0; omega
termination_by m + 1 - j

private theorem circleMap_val {m n : Nat} (α : SimplexHom m n) (k : Fin (n + 1)) (hk : k.val ≠ 0) :
    (circleMap α k).val = findFirstGe α.toFun k.val 0 := by
  unfold circleMap
  simp only [hk, ↓reduceIte, findFirstGe_lt α.toFun k.val 0, ↓reduceDIte]

private theorem circleMap_char {m n : Nat} (α : SimplexHom m n) (k : Fin (n + 1)) (hk : 0 < k.val) :
    ((circleMap α k).val = 0 ↔
      k.val ≤ (α.toFun ⟨0, by omega⟩).val ∨ (α.toFun ⟨m, by omega⟩).val < k.val) ∧
    (0 < (circleMap α k).val → ∀ i : Fin (m + 1),
      (circleMap α k).val ≤ i.val ↔ k.val ≤ (α.toFun i).val) := by
  have hne : k.val ≠ 0 := by omega
  have hsp := findFirstGe_spec α.toFun k.val 0 (fun t ht => by omega)
  rw [circleMap_val α k hne]
  constructor
  · constructor
    · exact hsp.1
    · intro hor
      exact Classical.byContradiction fun hpos => by
        have hgt : 0 < findFirstGe α.toFun k.val 0 := by omega
        obtain ⟨hge, hlt⟩ := hsp.2 hgt
        rcases hor with h0 | hm
        · have := hlt ⟨0, by omega⟩ hgt; omega
        · have hle := α.mono ⟨findFirstGe α.toFun k.val 0, findFirstGe_lt α.toFun k.val 0⟩
            ⟨m, by omega⟩ (by have := findFirstGe_lt α.toFun k.val 0; dsimp only; omega)
          exact absurd (Nat.le_trans hge hle) (Nat.not_le_of_gt hm)
  · intro hpos i
    obtain ⟨hge, hlt⟩ := hsp.2 hpos
    constructor
    · intro hi
      have hle := α.mono ⟨findFirstGe α.toFun k.val 0, findFirstGe_lt α.toFun k.val 0⟩ i hi
      omega
    · intro hk'
      exact Classical.byContradiction fun hlti => by
        have := hlt i (by omega)
        omega

private theorem isSSet_circleSSet : IsSSet circleSSet := by
  constructor
  · intro n k
    apply Fin.ext
    by_cases hk : k.val = 0
    · simp [circleSSet, circleMap, hk]
    · have hkpos : 0 < k.val := by omega
      obtain ⟨h0, hiff⟩ := circleMap_char (idSimplexHom n) k hkpos
      have hne0 : (circleMap (idSimplexHom n) k).val ≠ 0 := by
        intro hz
        have := h0.mp hz
        dsimp only [idSimplexHom] at this
        have := k.isLt; omega
      have hpos : 0 < (circleMap (idSimplexHom n) k).val := by omega
      have h1 := (hiff hpos k).mpr (Nat.le_refl k.val)
      have h2 := (hiff hpos (circleMap (idSimplexHom n) k)).mp (Nat.le_refl _)
      exact Nat.le_antisymm h1 h2
  · intro l m n g f k
    apply Fin.ext
    change (circleMap (compSimplexHom g f) k).val = (circleMap f (circleMap g k)).val
    by_cases hk : k.val = 0
    · simp [circleMap, hk]
    · have hkpos : 0 < k.val := by omega
      obtain ⟨h0gf, hiffgf⟩ := circleMap_char (compSimplexHom g f) k hkpos
      obtain ⟨h0g, hiffg⟩ := circleMap_char g k hkpos
      by_cases hgk0 : (circleMap g k).val = 0
      · have hrhs : (circleMap f (circleMap g k)).val = 0 := by
          have aux : ∀ a : Fin (m + 1), a.val = 0 → (circleMap f a).val = 0 := fun a ha => by
            unfold circleMap; rw [if_pos ha]
          exact aux _ hgk0
        rw [hrhs]
        apply h0gf.mpr
        rcases h0g.mp hgk0 with hg0 | hgm
        · left
          have hle := g.mono ⟨0, by omega⟩ (f.toFun ⟨0, by omega⟩) (Nat.zero_le _)
          dsimp only [compSimplexHom]; omega
        · right
          have hle := g.mono (f.toFun ⟨l, by omega⟩) ⟨m, by omega⟩
            (Nat.le_of_lt_succ (f.toFun ⟨l, by omega⟩).isLt)
          dsimp only [compSimplexHom]; omega
      · have hgkpos : 0 < (circleMap g k).val := by omega
        obtain ⟨h0f, hifff⟩ := circleMap_char f (circleMap g k) hgkpos
        by_cases hfgk0 : (circleMap f (circleMap g k)).val = 0
        · rw [hfgk0]
          apply h0gf.mpr
          rcases h0f.mp hfgk0 with hf0 | hfm
          · left; exact (hiffg hgkpos (f.toFun ⟨0, by omega⟩)).mp hf0
          · right
            have hnot : ¬ (circleMap g k).val ≤ (f.toFun ⟨l, by omega⟩).val := by omega
            have := mt (hiffg hgkpos (f.toFun ⟨l, by omega⟩)).mpr hnot
            dsimp only [compSimplexHom]; omega
        · have hfgkpos : 0 < (circleMap f (circleMap g k)).val := by omega
          have hgfne0 : (circleMap (compSimplexHom g f) k).val ≠ 0 := by
            intro hz
            apply hfgk0
            apply h0f.mpr
            rcases h0gf.mp hz with h0 | hm
            · left; exact (hiffg hgkpos (f.toFun ⟨0, by omega⟩)).mpr h0
            · right
              dsimp only [compSimplexHom] at hm
              have hnot : ¬ k.val ≤ (g.toFun (f.toFun ⟨l, by omega⟩)).val := by omega
              have := mt (hiffg hgkpos (f.toFun ⟨l, by omega⟩)).mp hnot
              omega
          have hgfpos : 0 < (circleMap (compSimplexHom g f) k).val := by omega
          have heq : ∀ i : Fin (l + 1),
              (circleMap (compSimplexHom g f) k).val ≤ i.val ↔
              (circleMap f (circleMap g k)).val ≤ i.val := fun i => by
            rw [hiffgf hgfpos i, hifff hfgkpos i]
            exact (hiffg hgkpos (f.toFun i)).symm
          have h1 := (heq (circleMap f (circleMap g k))).mpr (Nat.le_refl _)
          have h2 := (heq (circleMap (compSimplexHom g f) k)).mp (Nat.le_refl _)
          omega

private theorem isSSetMap_loopMap (g ginv : Fin 5 → Fin 5) (hg : IsA5 g) (hginv : IsA5 ginv)
    (hl : ∀ i, ginv (g i) = i) (hr : ∀ i, g (ginv i) = i) :
    IsSSetMap (loopMap g ginv hg hginv hl hr) := by
  intro m n α k
  change ({ cocycle := _, mem := _, diag := _, comp := _ } : BA5Simplex m) =
    { cocycle := _, mem := _, diag := _, comp := _ }
  congr 1
  funext i j
  dsimp only [loopMap, classifyingA5, circleSSet]
  by_cases hk : k.val = 0
  · have hck : (circleMap α k).val = 0 := by unfold circleMap; rw [if_pos hk]
    simp only [hck, hk, ↓reduceIte]
  · have hkpos : 0 < k.val := by omega
    obtain ⟨h0, hiff⟩ := circleMap_char α k hkpos
    by_cases hck : (circleMap α k).val = 0
    · simp only [hck, hk, ↓reduceIte]
      rcases h0.mp hck with ha0 | ham
      · have hi : k.val ≤ (α.toFun i).val :=
          Nat.le_trans ha0 (α.mono ⟨0, by omega⟩ i (Nat.zero_le _))
        have hj : k.val ≤ (α.toFun j).val :=
          Nat.le_trans ha0 (α.mono ⟨0, by omega⟩ j (Nat.zero_le _))
        have h1 : ¬((α.toFun i).val < k.val ∧ k.val ≤ (α.toFun j).val) := by omega
        have h2 : ¬((α.toFun j).val < k.val ∧ k.val ≤ (α.toFun i).val) := by omega
        simp only [h1, h2, ↓reduceIte]
      · have hi : (α.toFun i).val < k.val :=
          Nat.lt_of_le_of_lt (α.mono i ⟨m, by omega⟩ (Nat.le_of_lt_succ i.isLt)) ham
        have hj : (α.toFun j).val < k.val :=
          Nat.lt_of_le_of_lt (α.mono j ⟨m, by omega⟩ (Nat.le_of_lt_succ j.isLt)) ham
        have h1 : ¬((α.toFun i).val < k.val ∧ k.val ≤ (α.toFun j).val) := by omega
        have h2 : ¬((α.toFun j).val < k.val ∧ k.val ≤ (α.toFun i).val) := by omega
        simp only [h1, h2, ↓reduceIte]
    · have hckpos : 0 < (circleMap α k).val := by omega
      have hi := hiff hckpos i
      have hj := hiff hckpos j
      simp only [hck, hk, ↓reduceIte]
      by_cases h1 : (circleMap α k).val ≤ i.val <;>
      by_cases h2 : (circleMap α k).val ≤ j.val
      · have ha : k.val ≤ (α.toFun i).val := hi.mp h1
        have hb : k.val ≤ (α.toFun j).val := hj.mp h2
        have c1 : ¬(i.val < (circleMap α k).val ∧ (circleMap α k).val ≤ j.val) := by omega
        have c2 : ¬(j.val < (circleMap α k).val ∧ (circleMap α k).val ≤ i.val) := by omega
        have c3 : ¬((α.toFun i).val < k.val ∧ k.val ≤ (α.toFun j).val) := by omega
        have c4 : ¬((α.toFun j).val < k.val ∧ k.val ≤ (α.toFun i).val) := by omega
        simp only [c1, c2, c3, c4, ↓reduceIte]
      · have ha : k.val ≤ (α.toFun i).val := hi.mp h1
        have hb : (α.toFun j).val < k.val := Nat.lt_of_not_le (mt hj.mpr h2)
        have c1 : ¬(i.val < (circleMap α k).val ∧ (circleMap α k).val ≤ j.val) := by omega
        have c2 : j.val < (circleMap α k).val ∧ (circleMap α k).val ≤ i.val := ⟨by omega, h1⟩
        have c3 : ¬((α.toFun i).val < k.val ∧ k.val ≤ (α.toFun j).val) := by omega
        have c4 : (α.toFun j).val < k.val ∧ k.val ≤ (α.toFun i).val := ⟨hb, ha⟩
        simp only [c1, c2, c3, c4, ↓reduceIte]
      · have ha : (α.toFun i).val < k.val := Nat.lt_of_not_le (mt hi.mpr h1)
        have hb : k.val ≤ (α.toFun j).val := hj.mp h2
        have c1 : i.val < (circleMap α k).val ∧ (circleMap α k).val ≤ j.val := ⟨by omega, h2⟩
        have c3 : (α.toFun i).val < k.val ∧ k.val ≤ (α.toFun j).val := ⟨ha, hb⟩
        simp [c1, c3]
      · have ha : (α.toFun i).val < k.val := Nat.lt_of_not_le (mt hi.mpr h1)
        have hb : (α.toFun j).val < k.val := Nat.lt_of_not_le (mt hj.mpr h2)
        have c1 : ¬(i.val < (circleMap α k).val ∧ (circleMap α k).val ≤ j.val) := by omega
        have c2 : ¬(j.val < (circleMap α k).val ∧ (circleMap α k).val ≤ i.val) := by omega
        have c3 : ¬((α.toFun i).val < k.val ∧ k.val ≤ (α.toFun j).val) := by omega
        have c4 : ¬((α.toFun j).val < k.val ∧ k.val ≤ (α.toFun i).val) := by omega
        simp only [c1, c2, c3, c4, ↓reduceIte]

private theorem loopMap_homotopic_iff
    (g₁ g₁inv : Fin 5 → Fin 5) (hg₁ : IsA5 g₁) (hg₁inv : IsA5 g₁inv)
    (hl₁ : ∀ i, g₁inv (g₁ i) = i) (hr₁ : ∀ i, g₁ (g₁inv i) = i)
    (g₂ g₂inv : Fin 5 → Fin 5) (hg₂ : IsA5 g₂) (hg₂inv : IsA5 g₂inv)
    (hl₂ : ∀ i, g₂inv (g₂ i) = i) (hr₂ : ∀ i, g₂ (g₂inv i) = i) :
    SSetHomotopyRel (loopMap g₁ g₁inv hg₁ hg₁inv hl₁ hr₁)
      (loopMap g₂ g₂inv hg₂ hg₂inv hl₂ hr₂) ↔
    ∃ h, IsA5 h ∧ permComp h g₂ = permComp g₁ h := by
  constructor
  · intro hrel
    have hstep : ∀ (f₁ f₂ : SSetMapData circleSSet classifyingA5),
        SSetHomotopyRel f₁ f₂ →
        ∃ h, IsA5 h ∧
          permComp h ((f₂ 1 ⟨1, by omega⟩).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) =
          permComp ((f₁ 1 ⟨1, by omega⟩).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) h := by
      intro f₁ f₂ hr
      induction hr with
      | refl f => exact ⟨permId, isA5_id, rfl⟩
      | symm _ ih =>
        obtain ⟨h, hh, heq⟩ := ih
        obtain ⟨hinv, hhinv, hhl, hhr⟩ := isA5_inv hh
        refine ⟨hinv, hhinv, ?_⟩
        funext x
        have h1 := congrArg hinv (congrFun heq (hinv x))
        simp only [permComp, hhl, hhr] at h1
        exact h1.symm
      | trans _ _ ih₁ ih₂ =>
        obtain ⟨h₁, hh₁, heq₁⟩ := ih₁
        obtain ⟨h₂, hh₂, heq₂⟩ := ih₂
        refine ⟨permComp h₁ h₂, isA5_comp hh₁ hh₂, ?_⟩
        funext x
        change h₁ (h₂ _) = _
        have e2 := congrFun heq₂ x
        simp only [permComp] at e2
        rw [e2]
        exact congrFun heq₁ (h₂ x)
      | @step fa fb hhtp =>
        obtain ⟨H, hHnat, hH0, hH1⟩ := hhtp
        let σA : delta1.obj 2 :=
          { toFun := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
            mono := fun a b hab => by by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp [ha, hb] <;> omega }
        let σB : delta1.obj 2 :=
          { toFun := fun i => if i.val ≤ 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
            mono := fun a b hab => by by_cases ha : a.val ≤ 1 <;> by_cases hb : b.val ≤ 1 <;> simp [ha, hb] <;> omega }
        let σ01 : delta1.obj 1 :=
          { toFun := fun i => ⟨i.val, i.isLt⟩
            mono := fun _ _ h => h }
        have hcm1 : ∀ (α : SimplexHom 1 2) (k : Fin 3), 0 < k.val →
            k.val > (α.toFun ⟨0, by omega⟩).val → k.val ≤ (α.toFun ⟨1, by omega⟩).val →
            circleMap α k = ⟨1, by omega⟩ := by
          intro α k hk ha hb
          apply Fin.ext
          have ⟨h0, hiff⟩ := circleMap_char α k hk
          have hne0 : (circleMap α k).val ≠ 0 := fun hz => by
            rcases h0.mp hz with h1 | h2 <;> omega
          have hpos : 0 < (circleMap α k).val := by omega
          have h1 : (circleMap α k).val ≤ 1 := (hiff hpos ⟨1, by omega⟩).mpr hb
          have h2 : ¬((circleMap α k).val ≤ 0) := mt (hiff hpos ⟨0, by omega⟩).mp (by omega)
          change (circleMap α k).val = 1; omega
        have hA2 : (prodSSet circleSSet delta1).map (faceHom 1 ⟨2, by omega⟩) (⟨2, by omega⟩, σA) =
            (⟨0, by omega⟩, σ01) := by
          apply Prod.ext
          · apply Fin.ext
            change (circleMap (faceHom 1 ⟨2, by omega⟩) ⟨2, by omega⟩).val = 0
            exact (circleMap_char (faceHom 1 ⟨2, by omega⟩) ⟨2, by omega⟩ (by decide)).1.mpr (Or.inr (by decide))
          · change SimplexHom.mk _ _ = SimplexHom.mk _ _
            congr 1; funext x; apply Fin.ext
            dsimp only [compSimplexHom, faceHom, σA, σ01]
            match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        have hA0 : (prodSSet circleSSet delta1).map (faceHom 1 ⟨0, by omega⟩) (⟨2, by omega⟩, σA) =
            (⟨1, by omega⟩, delta1Const ⟨1, by omega⟩ 1) := by
          apply Prod.ext
          · exact hcm1 (faceHom 1 ⟨0, by omega⟩) ⟨2, by omega⟩ (by decide) (by decide) (by decide)
          · change SimplexHom.mk _ _ = SimplexHom.mk _ _
            congr 1
        have hA1 : (prodSSet circleSSet delta1).map (faceHom 1 ⟨1, by omega⟩) (⟨2, by omega⟩, σA) =
            (⟨1, by omega⟩, σ01) := by
          apply Prod.ext
          · exact hcm1 (faceHom 1 ⟨1, by omega⟩) ⟨2, by omega⟩ (by decide) (by decide) (by decide)
          · change SimplexHom.mk _ _ = SimplexHom.mk _ _
            congr 1; funext x; apply Fin.ext
            dsimp only [compSimplexHom, faceHom, σA, σ01]
            match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        have hB2 : (prodSSet circleSSet delta1).map (faceHom 1 ⟨2, by omega⟩) (⟨1, by omega⟩, σB) =
            (⟨1, by omega⟩, delta1Const ⟨0, by omega⟩ 1) := by
          apply Prod.ext
          · exact hcm1 (faceHom 1 ⟨2, by omega⟩) ⟨1, by omega⟩ (by decide) (by decide) (by decide)
          · change SimplexHom.mk _ _ = SimplexHom.mk _ _
            congr 1; funext x; apply Fin.ext
            dsimp only [compSimplexHom, faceHom, σB, delta1Const]
            match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        have hB0 : (prodSSet circleSSet delta1).map (faceHom 1 ⟨0, by omega⟩) (⟨1, by omega⟩, σB) =
            (⟨0, by omega⟩, σ01) := by
          apply Prod.ext
          · apply Fin.ext
            change (circleMap (faceHom 1 ⟨0, by omega⟩) ⟨1, by omega⟩).val = 0
            exact (circleMap_char (faceHom 1 ⟨0, by omega⟩) ⟨1, by omega⟩ (by decide)).1.mpr (Or.inl (by decide))
          · change SimplexHom.mk _ _ = SimplexHom.mk _ _
            congr 1; funext x; apply Fin.ext
            dsimp only [compSimplexHom, faceHom, σB, σ01]
            match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        have hB1 : (prodSSet circleSSet delta1).map (faceHom 1 ⟨1, by omega⟩) (⟨1, by omega⟩, σB) =
            (⟨1, by omega⟩, σ01) := by
          apply Prod.ext
          · exact hcm1 (faceHom 1 ⟨1, by omega⟩) ⟨1, by omega⟩ (by decide) (by decide) (by decide)
          · change SimplexHom.mk _ _ = SimplexHom.mk _ _
            congr 1; funext x; apply Fin.ext
            dsimp only [compSimplexHom, faceHom, σB, σ01]
            match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        let h := (H 1 (⟨0, by omega⟩, σ01)).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩
        have hh : IsA5 h := (H 1 (⟨0, by omega⟩, σ01)).mem ⟨0, by omega⟩ ⟨1, by omega⟩
        have eA01 : (H 2 (⟨2, by omega⟩, σA)).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ = h := by
          have := hHnat (faceHom 1 ⟨2, by omega⟩) (⟨2, by omega⟩, σA)
          rw [hA2] at this
          have := congrArg (fun s => s.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) this
          exact this.symm
        have eA12 : (H 2 (⟨2, by omega⟩, σA)).cocycle ⟨1, by omega⟩ ⟨2, by omega⟩ =
            (fb 1 ⟨1, by omega⟩).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          have := hHnat (faceHom 1 ⟨0, by omega⟩) (⟨2, by omega⟩, σA)
          rw [hA0, hH1 1 ⟨1, by omega⟩] at this
          have := congrArg (fun s => s.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) this
          exact this.symm
        have eA02 : (H 2 (⟨2, by omega⟩, σA)).cocycle ⟨0, by omega⟩ ⟨2, by omega⟩ =
            (H 1 (⟨1, by omega⟩, σ01)).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          have := hHnat (faceHom 1 ⟨1, by omega⟩) (⟨2, by omega⟩, σA)
          rw [hA1] at this
          have := congrArg (fun s => s.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) this
          exact this.symm
        have eB01 : (H 2 (⟨1, by omega⟩, σB)).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ =
            (fa 1 ⟨1, by omega⟩).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          have := hHnat (faceHom 1 ⟨2, by omega⟩) (⟨1, by omega⟩, σB)
          rw [hB2, hH0 1 ⟨1, by omega⟩] at this
          have := congrArg (fun s => s.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) this
          exact this.symm
        have eB12 : (H 2 (⟨1, by omega⟩, σB)).cocycle ⟨1, by omega⟩ ⟨2, by omega⟩ = h := by
          have := hHnat (faceHom 1 ⟨0, by omega⟩) (⟨1, by omega⟩, σB)
          rw [hB0] at this
          have := congrArg (fun s => s.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) this
          exact this.symm
        have eB02 : (H 2 (⟨1, by omega⟩, σB)).cocycle ⟨0, by omega⟩ ⟨2, by omega⟩ =
            (H 1 (⟨1, by omega⟩, σ01)).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          have := hHnat (faceHom 1 ⟨1, by omega⟩) (⟨1, by omega⟩, σB)
          rw [hB1] at this
          have := congrArg (fun s => s.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) this
          exact this.symm
        have cA := (H 2 (⟨2, by omega⟩, σA)).comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        have cB := (H 2 (⟨1, by omega⟩, σB)).comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        rw [eA01, eA12, eA02] at cA
        rw [eB01, eB12, eB02] at cB
        exact ⟨h, hh, cA.trans cB.symm⟩
    obtain ⟨h, hh, heq⟩ := hstep _ _ hrel
    exact ⟨h, hh, heq⟩
  · intro ⟨h, hh, heq⟩
    apply SSetHomotopyRel.step
    obtain ⟨hinv, hhinv, hhl, hhr⟩ := isA5_inv hh
    -- Vertex potential u(k, σ)(i) and inverse uInv(k, σ)(i):
    --   k = 0:         σ i = 0 ↦ 1,     σ i = 1 ↦ h
    --   k > 0, i < k:  σ i = 0 ↦ 1,     σ i = 1 ↦ h
    --   k > 0, i ≥ k:  σ i = 0 ↦ g₁,    σ i = 1 ↦ g₁ ∘ h (= h ∘ g₂)
    let u {n : Nat} (k : Fin (n + 1)) (σ : delta1.obj n) (i : Fin (n + 1)) : Fin 5 → Fin 5 :=
      if k.val > 0 ∧ k.val ≤ i.val then
        if (σ.toFun i).val = 0 then g₁ else permComp g₁ h
      else
        if (σ.toFun i).val = 0 then permId else h
    let uInv {n : Nat} (k : Fin (n + 1)) (σ : delta1.obj n) (i : Fin (n + 1)) : Fin 5 → Fin 5 :=
      if k.val > 0 ∧ k.val ≤ i.val then
        if (σ.toFun i).val = 0 then g₁inv else permComp hinv g₁inv
      else
        if (σ.toFun i).val = 0 then permId else hinv
    have hu_a5 : ∀ {n} (k : Fin (n + 1)) (σ : delta1.obj n) (i : Fin (n + 1)), IsA5 (u k σ i) := by
      intro n k σ i; dsimp only [u]
      split <;> split
      · exact hg₁
      · exact isA5_comp hg₁ hh
      · exact isA5_id
      · exact hh
    have huInv_a5 : ∀ {n} (k : Fin (n + 1)) (σ : delta1.obj n) (i : Fin (n + 1)), IsA5 (uInv k σ i) := by
      intro n k σ i; dsimp only [uInv]
      split <;> split
      · exact hg₁inv
      · exact isA5_comp hhinv hg₁inv
      · exact isA5_id
      · exact hhinv
    have hu_lr : ∀ {n} (k : Fin (n + 1)) (σ : delta1.obj n) (i : Fin (n + 1)),
        permComp (uInv k σ i) (u k σ i) = permId := by
      intro n k σ i; dsimp only [u, uInv]
      split <;> split <;> (funext x; simp [permComp, permId, hl₁, hhl])
    have hu_rl : ∀ {n} (k : Fin (n + 1)) (σ : delta1.obj n) (i : Fin (n + 1)),
        permComp (u k σ i) (uInv k σ i) = permId := by
      intro n k σ i; dsimp only [u, uInv]
      split <;> split <;> (funext x; simp [permComp, permId, hr₁, hhr])
    let H : SSetMapData (prodSSet circleSSet delta1) classifyingA5 := fun n p =>
      { cocycle := fun i j => permComp (uInv p.1 p.2 i) (u p.1 p.2 j)
        mem := fun i j => isA5_comp (huInv_a5 p.1 p.2 i) (hu_a5 p.1 p.2 j)
        diag := fun i => hu_lr p.1 p.2 i
        comp := fun i j l => by
          funext x
          change uInv p.1 p.2 i (u p.1 p.2 j (uInv p.1 p.2 j (u p.1 p.2 l x))) =
            uInv p.1 p.2 i (u p.1 p.2 l x)
          have := congrFun (hu_rl p.1 p.2 j) (u p.1 p.2 l x)
          dsimp only [permComp, permId] at this
          rw [this] }
    refine ⟨H, ?_, ?_, ?_⟩
    · intro m n α ⟨k, σ⟩
      change ({ cocycle := _, mem := _, diag := _, comp := _ } : BA5Simplex m) =
        { cocycle := _, mem := _, diag := _, comp := _ }
      congr 1; funext i j
      dsimp only [H, classifyingA5, prodSSet, circleSSet, delta1, u, uInv, compSimplexHom]
      by_cases hk : k.val = 0
      · have hck : (circleMap α k).val = 0 := by unfold circleMap; rw [if_pos hk]
        simp only [hk, hck, Nat.lt_irrefl, false_and, ↓reduceIte]
      · have hkpos : 0 < k.val := by omega
        obtain ⟨h0, hiff⟩ := circleMap_char α k hkpos
        by_cases hck : (circleMap α k).val = 0
        · rcases h0.mp hck with ha0 | ham
          · have hi : k.val ≤ (α.toFun i).val :=
              Nat.le_trans ha0 (α.mono ⟨0, by omega⟩ i (Nat.zero_le _))
            have hj : k.val ≤ (α.toFun j).val :=
              Nat.le_trans ha0 (α.mono ⟨0, by omega⟩ j (Nat.zero_le _))
            simp only [hck, hkpos, hi, hj, Nat.lt_irrefl, false_and, and_self, ↓reduceIte]
            by_cases b1 : (σ.toFun (α.toFun i)).val = 0 <;>
            by_cases b2 : (σ.toFun (α.toFun j)).val = 0 <;>
              (simp only [b1, b2, ↓reduceIte]; funext x; simp [permComp, permId, hl₁, hhl])
          · have hi : (α.toFun i).val < k.val :=
              Nat.lt_of_le_of_lt (α.mono i ⟨m, by omega⟩ (Nat.le_of_lt_succ i.isLt)) ham
            have hj : (α.toFun j).val < k.val :=
              Nat.lt_of_le_of_lt (α.mono j ⟨m, by omega⟩ (Nat.le_of_lt_succ j.isLt)) ham
            have nhi : ¬(k.val ≤ (α.toFun i).val) := by omega
            have nhj : ¬(k.val ≤ (α.toFun j).val) := by omega
            simp only [hck, nhi, nhj, Nat.lt_irrefl, false_and, and_false, ↓reduceIte]
        · have hckpos : 0 < (circleMap α k).val := by omega
          have hi := hiff hckpos i
          have hj := hiff hckpos j
          simp only [hckpos, hkpos, true_and, hi, hj]
    · intro n k
      change ({ cocycle := _, mem := _, diag := _, comp := _ } : BA5Simplex n) =
        { cocycle := _, mem := _, diag := _, comp := _ }
      congr 1; funext i j
      dsimp only [H, loopMap, u, uInv, delta1Const]
      by_cases hk : k.val = 0
      · simp only [hk, Nat.lt_irrefl, false_and, ↓reduceIte]
        funext x; rfl
      · have hkpos : 0 < k.val := by omega
        simp only [hk, ↓reduceIte]
        by_cases hi : k.val ≤ i.val <;> by_cases hj : k.val ≤ j.val
        · have c1 : ¬(i.val < k.val ∧ k.val ≤ j.val) := by omega
          have c2 : ¬(j.val < k.val ∧ k.val ≤ i.val) := by omega
          rw [if_pos ⟨hkpos, hi⟩, if_pos ⟨hkpos, hj⟩, if_neg c1, if_neg c2]
          funext x; simp [permComp, permId, hl₁]
        · have c1 : ¬(i.val < k.val ∧ k.val ≤ j.val) := by omega
          have c2 : j.val < k.val ∧ k.val ≤ i.val := ⟨by omega, hi⟩
          rw [if_pos ⟨hkpos, hi⟩, if_neg (fun h => hj h.2), if_neg c1, if_pos c2]
          funext x; rfl
        · have c1 : i.val < k.val ∧ k.val ≤ j.val := ⟨by omega, hj⟩
          rw [if_neg (fun h => hi h.2), if_pos ⟨hkpos, hj⟩, if_pos c1]
          funext x; rfl
        · have c1 : ¬(i.val < k.val ∧ k.val ≤ j.val) := by omega
          have c2 : ¬(j.val < k.val ∧ k.val ≤ i.val) := by omega
          rw [if_neg (fun h => hi h.2), if_neg (fun h => hj h.2), if_neg c1, if_neg c2]
          funext x; rfl
    · intro n k
      change ({ cocycle := _, mem := _, diag := _, comp := _ } : BA5Simplex n) =
        { cocycle := _, mem := _, diag := _, comp := _ }
      congr 1; funext i j
      dsimp only [H, loopMap, u, uInv, delta1Const]
      have hg2_eq : permComp hinv (permComp g₁ h) = g₂ := by
        funext x; change hinv (g₁ (h x)) = g₂ x
        have := congrFun heq x; dsimp only [permComp] at this
        rw [← this, hhl]
      have hg2inv_eq : permComp (permComp hinv g₁inv) h = g₂inv := by
        funext x; change hinv (g₁inv (h x)) = g₂inv x
        have h1 := congrFun heq (g₂inv x); dsimp only [permComp] at h1
        rw [hr₂] at h1
        have h2 := congrArg (fun y => hinv (g₁inv y)) h1
        simp only [hl₁, hhl] at h2
        exact h2
      by_cases hk : k.val = 0
      · simp only [hk, Nat.lt_irrefl, false_and, ↓reduceIte]
        funext x; simp [permComp, permId, hhl]
      · have hkpos : 0 < k.val := by omega
        simp only [hk, Nat.one_ne_zero, ↓reduceIte]
        by_cases hi : k.val ≤ i.val <;> by_cases hj : k.val ≤ j.val
        · have c1 : ¬(i.val < k.val ∧ k.val ≤ j.val) := by omega
          have c2 : ¬(j.val < k.val ∧ k.val ≤ i.val) := by omega
          rw [if_pos ⟨hkpos, hi⟩, if_pos ⟨hkpos, hj⟩, if_neg c1, if_neg c2]
          funext x; simp [permComp, permId, hl₁, hhl]
        · have c1 : ¬(i.val < k.val ∧ k.val ≤ j.val) := by omega
          have c2 : j.val < k.val ∧ k.val ≤ i.val := ⟨by omega, hi⟩
          rw [if_pos ⟨hkpos, hi⟩, if_neg (fun h => hj h.2), if_neg c1, if_pos c2]
          exact hg2inv_eq
        · have c1 : i.val < k.val ∧ k.val ≤ j.val := ⟨by omega, hj⟩
          rw [if_neg (fun h => hi h.2), if_pos ⟨hkpos, hj⟩, if_pos c1]
          exact hg2_eq
        · have c1 : ¬(i.val < k.val ∧ k.val ≤ j.val) := by omega
          have c2 : ¬(j.val < k.val ∧ k.val ≤ i.val) := by omega
          rw [if_neg (fun h => hi h.2), if_neg (fun h => hj h.2), if_neg c1, if_neg c2]
          funext x; simp [permComp, permId, hhl]

-- ============================================================================
-- Section 3: Normalized cochain dg-algebra, H⁰/H¹/H²(BA₅), and Nⁿ(S¹) = 0
-- ============================================================================

private theorem finSum_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    finSum k f = finSum k g := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, by omega⟩), h ⟨r, by omega⟩]

private theorem finSum_zero (k : Nat) : finSum k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ r ih => simp [finSum, ih]

private theorem finSum_add (k : Nat) (f g : Fin k → Int) :
    finSum k (fun i => f i + g i) = finSum k f + finSum k g := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)]
    omega

private theorem finSum_mul_left (k : Nat) (c : Int) (f : Fin k → Int) :
    finSum k (fun i => c * f i) = c * finSum k f := by
  induction k with
  | zero => simp [finSum]
  | succ r ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, by omega⟩), Int.mul_add]

private theorem finSum_mul_right (k : Nat) (f : Fin k → Int) (c : Int) :
    finSum k (fun i => f i * c) = finSum k f * c := by
  induction k with
  | zero => simp [finSum]
  | succ r ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, by omega⟩), Int.add_mul]

private theorem finSum_split (p q : Nat) (f : Fin (p + q) → Int) :
    finSum (p + q) f =
      finSum p (fun i => f ⟨i.val, by omega⟩) +
      finSum q (fun j => f ⟨p + j.val, by omega⟩) := by
  induction q with
  | zero => simp [finSum]
  | succ r ih =>
    have h1 : finSum (p + r + 1) f =
        finSum (p + r) (fun i => f ⟨i.val, by omega⟩) + f ⟨p + r, by omega⟩ := rfl
    change finSum (p + r + 1) f =
      finSum p (fun i => f ⟨i.val, by omega⟩) +
      (finSum r (fun j => f ⟨p + j.val, by omega⟩) + f ⟨p + r, by omega⟩)
    rw [h1, ih (fun i => f ⟨i.val, by omega⟩)]
    exact Int.add_assoc _ _ _

private theorem finSum_zero_except_pair (k : Nat) (j : Nat) (hj : j + 1 < k) (f : Fin k → Int)
    (hother : ∀ i : Fin k, i.val ≠ j → i.val ≠ j + 1 → f i = 0)
    (hpair : f ⟨j, by omega⟩ + f ⟨j + 1, by omega⟩ = 0) :
    finSum k f = 0 := by
  have aux : ∀ (m : Nat) (hm : m ≤ k),
      finSum m (fun i => f ⟨i.val, by omega⟩) =
        (if j < m then f ⟨j, by omega⟩ else 0) +
        (if j + 1 < m then f ⟨j + 1, by omega⟩ else 0) := by
    intro m hm
    induction m with
    | zero => simp [finSum]
    | succ r ih =>
      simp only [finSum]
      rw [ih (by omega)]
      by_cases h1 : r = j
      · subst h1
        have a1 : ¬(r < r) := by omega
        have a2 : ¬(r + 1 < r) := by omega
        have a3 : r < r + 1 := by omega
        have a4 : ¬(r + 1 < r + 1) := by omega
        simp [a1, a2, a3, a4]
      · by_cases h2 : r = j + 1
        · subst h2
          have a1 : j < j + 1 := by omega
          have a2 : ¬(j + 1 < j + 1) := by omega
          have a3 : j < j + 1 + 1 := by omega
          have a4 : j + 1 < j + 1 + 1 := by omega
          simp [a1, a2, a3, a4]
        · have hz := hother ⟨r, by omega⟩ h1 h2
          rw [hz]
          by_cases c1 : j < r <;> by_cases c2 : j + 1 < r
          · have d1 : j < r + 1 := by omega
            have d2 : j + 1 < r + 1 := by omega
            simp [c1, c2, d1, d2]
          · have : False := by omega
            exact this.elim
          · have : False := by omega
            exact this.elim
          · have d1 : ¬(j < r + 1) := by omega
            have d2 : ¬(j + 1 < r + 1) := by omega
            simp [c1, c2, d1, d2]
  have h := aux k (Nat.le_refl k)
  have hlt1 : j < k := by omega
  simp only [hlt1, hj, ↓reduceIte] at h
  have hf : (fun i : Fin k => f ⟨i.val, i.isLt⟩) = f := funext fun _ => rfl
  rw [hf] at h
  rw [h, hpair]

private theorem altSign_succ (n : Nat) : altSign (n + 1) = -altSign n := by
  dsimp only [altSign]; by_cases h : n % 2 = 0 <;> (have : (n + 1) % 2 = 0 ↔ ¬(n % 2 = 0) := by omega) <;> simp [h, this]

private theorem altSign_add (a b : Nat) : altSign (a + b) = altSign a * altSign b := by
  dsimp only [altSign]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;>
    (have : (a + b) % 2 = 0 ↔ (a % 2 = 0 ↔ b % 2 = 0) := by omega) <;> simp [ha, hb, this]

private theorem faceHom_comp (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val) :
    compSimplexHom (faceHom (n + 1) j) (faceHom n i) =
    compSimplexHom (faceHom (n + 1) ⟨i.val, by omega⟩) (faceHom n ⟨j.val - 1, by omega⟩) := by
  change SimplexHom.mk _ _ = SimplexHom.mk _ _
  congr 1; funext x; apply Fin.ext
  dsimp only [compSimplexHom, faceHom]
  by_cases h1 : x.val < i.val
  · have h2 : x.val < j.val - 1 := by omega
    have h3 : x.val < j.val := by omega
    simp only [h1, h2, h3, ↓reduceDIte]
  · by_cases h2 : x.val < j.val - 1
    · have h3 : x.val + 1 < j.val := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · have h3 : ¬(x.val + 1 < j.val) := by omega
      have h4 : ¬(x.val + 1 < i.val) := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]

private theorem finSum_double_skew (m : Nat) (F : Fin m → Fin m → Int)
    (hskew : ∀ i j : Fin m, F i j + F j i = 0) :
    finSum m (fun i => finSum m (fun j => F i j)) = 0 := by
  have hswap : ∀ (a b : Nat) (G : Fin a → Fin b → Int),
      finSum a (fun i => finSum b (fun j => G i j)) =
      finSum b (fun j => finSum a (fun i => G i j)) := by
    intro a b G
    induction a with
    | zero => simp [finSum, finSum_zero]
    | succ r ih =>
      simp only [finSum]
      rw [ih (fun i j => G ⟨i.val, by omega⟩ j), ← finSum_add]
  have h2 : finSum m (fun i => finSum m (fun j => F i j)) +
      finSum m (fun i => finSum m (fun j => F i j)) = 0 := by
    calc finSum m (fun i => finSum m (fun j => F i j)) +
          finSum m (fun i => finSum m (fun j => F i j))
        = finSum m (fun i => finSum m (fun j => F i j)) +
          finSum m (fun i => finSum m (fun j => F j i)) := by rw [hswap m m F]
      _ = finSum m (fun i => finSum m (fun j => F i j) + finSum m (fun j => F j i)) := by
          rw [← finSum_add]
      _ = finSum m (fun i => finSum m (fun j => F i j + F j i)) := by
          apply finSum_congr; intro i; rw [← finSum_add]
      _ = finSum m (fun _ => 0) := by
          apply finSum_congr; intro i
          rw [finSum_congr (fun j => hskew i j), finSum_zero]
      _ = 0 := finSum_zero m
  omega

private theorem coboundary_norm {X : SSetData} (hX : IsSSet X) (n : Nat) (c : X.obj n → Int)
    (hc : IsNormCochain X n c) : IsNormCochain X (n + 1) (coboundary X n c) := by
  intro σ hdeg
  obtain ⟨j, τ, hσ⟩ := hdeg
  subst hσ
  dsimp only [coboundary]
  apply finSum_zero_except_pair (n + 2) j.val (by omega)
  · intro i hij1 hij2
    have hzero : c (X.map (faceHom n i) (X.map (degenHom n j) τ)) = 0 := by
      rw [← hX.2]
      cases n with
      | zero => omega
      | succ k =>
        apply hc
        by_cases hlt : i.val < j.val
        · refine ⟨⟨j.val - 1, by omega⟩, X.map (faceHom k ⟨i.val, by omega⟩) τ, ?_⟩
          rw [← hX.2]
          congr 1
          change SimplexHom.mk _ _ = SimplexHom.mk _ _
          congr 1; funext x; apply Fin.ext
          dsimp only [compSimplexHom, degenHom, faceHom]
          by_cases hx1 : x.val < i.val
          · have hx2 : x.val ≤ j.val - 1 := by omega
            have hx3 : x.val ≤ j.val := by omega
            simp only [hx1, hx2, hx3, ↓reduceDIte]
          · by_cases hx2 : x.val ≤ j.val - 1
            · have hx3 : x.val + 1 ≤ j.val := by omega
              simp only [hx1, hx2, hx3, ↓reduceDIte]
            · have hx3 : ¬(x.val + 1 ≤ j.val) := by omega
              have hx4 : ¬(x.val - 1 < i.val) := by omega
              simp only [hx1, hx2, hx3, hx4, ↓reduceDIte]; omega
        · refine ⟨⟨j.val, by omega⟩, X.map (faceHom k ⟨i.val - 1, by omega⟩) τ, ?_⟩
          rw [← hX.2]
          congr 1
          change SimplexHom.mk _ _ = SimplexHom.mk _ _
          congr 1; funext x; apply Fin.ext
          dsimp only [compSimplexHom, degenHom, faceHom]
          by_cases hx1 : x.val ≤ j.val
          · have hx2 : x.val < i.val := by omega
            have hx3 : x.val < i.val - 1 := by omega
            simp only [hx1, hx2, hx3, ↓reduceDIte]
          · by_cases hx2 : x.val < i.val
            · have hx3 : x.val - 1 < i.val - 1 := by omega
              simp only [hx1, hx2, hx3, ↓reduceDIte]
            · have hx3 : ¬(x.val - 1 < i.val - 1) := by omega
              have hx4 : ¬(x.val + 1 ≤ j.val) := by omega
              simp only [hx1, hx2, hx3, hx4, ↓reduceDIte]; omega
    rw [hzero]; simp
  · have hid1 : compSimplexHom (degenHom n j) (faceHom n ⟨j.val, by omega⟩) = idSimplexHom n := by
      change SimplexHom.mk _ _ = SimplexHom.mk _ _
      congr 1; funext x; apply Fin.ext
      dsimp only [compSimplexHom, degenHom, faceHom, idSimplexHom]
      by_cases h1 : x.val < j.val <;> simp [h1] <;> split <;> dsimp only <;> omega
    have hid2 : compSimplexHom (degenHom n j) (faceHom n ⟨j.val + 1, by omega⟩) = idSimplexHom n := by
      change SimplexHom.mk _ _ = SimplexHom.mk _ _
      congr 1; funext x; apply Fin.ext
      dsimp only [compSimplexHom, degenHom, faceHom, idSimplexHom]
      by_cases h1 : x.val < j.val + 1 <;> simp [h1] <;> split <;> dsimp only <;> omega
    rw [← hX.2, hid1, hX.1, ← hX.2, hid2, hX.1]
    dsimp only [altSign]
    by_cases hp : j.val % 2 = 0 <;>
      (have : (j.val + 1) % 2 = 0 ↔ ¬(j.val % 2 = 0) := by omega) <;>
      simp [hp, this] <;> omega

private theorem cup_norm {X : SSetData} (hX : IsSSet X) (p q : Nat)
    (a : X.obj p → Int) (b : X.obj q → Int)
    (ha : IsNormCochain X p a) (hb : IsNormCochain X q b) :
    IsNormCochain X (p + q) (cup X a b) := by
  intro σ hdeg
  dsimp only [cup]
  cases q with
  | zero =>
    cases p with
    | zero => exact False.elim hdeg
    | succ p' =>
      obtain ⟨j, τ, hσ⟩ := hdeg
      have hzero : a (X.map (frontHom (p' + 1) 0) σ) = 0 := by
        apply ha
        rw [← hσ, ← hX.2]
        refine ⟨j, X.map (frontHom p' 0) τ, ?_⟩
        rw [← hX.2]; congr 1
      rw [hzero]; simp
  | succ q' =>
    obtain ⟨j, τ, hσ⟩ := hdeg
    by_cases hjp : j.val < p
    · cases p with
      | zero => omega
      | succ p' =>
        have hzero : a (X.map (frontHom (p' + 1) (q' + 1)) σ) = 0 := by
          apply ha
          rw [← hσ, ← hX.2]
          have hcast : ∀ (m : Nat) (hm : p' + 1 + q' = m) (τ' : X.obj (p' + 1 + q'))
              (α : SimplexHom (p' + 1) (p' + 1 + q')) (β : SimplexHom p' m),
              (∀ x : Fin (p' + 2), (α.toFun x).val =
                (β.toFun (if hx : x.val ≤ j.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by omega⟩)).val) →
              X.map (degenHom p' ⟨j.val, by omega⟩) (X.map β (cast (by rw [hm]) τ')) = X.map α τ' := by
            intro m hm; subst hm; intro τ' α β hval
            rw [← hX.2]; congr 1
            cases α; cases β; dsimp only [compSimplexHom]; congr 1; funext x; apply Fin.ext
            exact (hval x).symm
          have hsum_eq : (p' + 1).add q' = p' + (q' + 1) := by simp only [Nat.add_eq]; omega
          refine ⟨⟨j.val, by omega⟩, X.map (frontHom p' (q' + 1)) (cast (by rw [hsum_eq]) τ), ?_⟩
          exact hcast (p' + (q' + 1)) hsum_eq τ
            (compSimplexHom (degenHom (p' + 1 + q') j) (frontHom (p' + 1) (q' + 1)))
            (frontHom p' (q' + 1))
            (fun x => by dsimp only [compSimplexHom, degenHom, frontHom]; by_cases hx : x.val ≤ j.val <;> simp [hx])
        rw [hzero]; simp
    · have hjlt : j.val < p + q' + 1 := by have := j.isLt; simp only [Nat.add_eq] at this; omega
      have hzero : b (X.map (backHom p (q' + 1)) σ) = 0 := by
        apply hb
        rw [← hσ, ← hX.2]
        refine ⟨⟨j.val - p, by omega⟩, X.map (backHom p q') τ, ?_⟩
        rw [← hX.2]; congr 1
        change SimplexHom.mk _ _ = SimplexHom.mk _ _
        congr 1; funext x; apply Fin.ext
        dsimp only [compSimplexHom, degenHom, backHom]
        by_cases hx : x.val ≤ j.val - p
        · have hx2 : p + x.val ≤ j.val := by omega
          simp only [hx, hx2, ↓reduceDIte]
        · have hx2 : ¬(p + x.val ≤ j.val) := by omega
          simp only [hx, hx2, ↓reduceDIte]; omega
      rw [hzero]; simp

private theorem coboundary_comp_coboundary {X : SSetData} (hX : IsSSet X) (n : Nat)
    (c : X.obj n → Int) : coboundary X (n + 1) (coboundary X n c) = fun _ => 0 := by
  funext σ
  dsimp only [coboundary]
  let F (j : Fin (n + 3)) (i : Fin (n + 3)) : Int :=
    if h : i.val < j.val then
      altSign j.val * altSign i.val * c (X.map (compSimplexHom (faceHom (n + 1) j) (faceHom n ⟨i.val, by omega⟩)) σ)
    else if h2 : j.val < i.val then
      altSign j.val * altSign (i.val - 1) * c (X.map (compSimplexHom (faceHom (n + 1) j) (faceHom n ⟨i.val - 1, by omega⟩)) σ)
    else 0
  have hrow : ∀ j : Fin (n + 3),
      altSign j.val * finSum (n + 2) (fun i => altSign i.val * c (X.map (faceHom n i) (X.map (faceHom (n + 1) j) σ))) =
      finSum (n + 3) (fun i => F j i) := by
    intro j
    rw [← finSum_mul_left]
    -- Split finSum (n+2) at j.val and finSum (n+3) at j.val + 1
    have hsplit : ∀ (a b k : Nat) (hab : a + b = k) (g : Fin k → Int),
        finSum k g =
          finSum a (fun i => g ⟨i.val, by omega⟩) +
          finSum b (fun i => g ⟨a + i.val, by omega⟩) := by
      intro a b k hab; subst hab; exact finSum_split a b
    rw [hsplit j.val (n + 2 - j.val) (n + 2) (by omega),
        hsplit (j.val + 1) (n + 2 - j.val) (n + 3) (by omega)]
    have hfirst : finSum (j.val + 1) (fun i => F j ⟨i.val, by omega⟩) =
        finSum j.val (fun i => altSign j.val * (altSign i.val * c (X.map (faceHom n ⟨i.val, by omega⟩) (X.map (faceHom (n + 1) j) σ)))) := by
      simp only [finSum]
      have hdiag : F j ⟨j.val, j.isLt⟩ = 0 := by simp [F]
      rw [hdiag, Int.add_zero]
      apply finSum_congr; intro i
      have hlt : i.val < j.val := i.isLt
      simp only [F, hlt, ↓reduceDIte, ← hX.2, Int.mul_assoc]
    have hsecond : finSum (n + 2 - j.val) (fun i => F j ⟨j.val + 1 + i.val, by omega⟩) =
        finSum (n + 2 - j.val) (fun i => altSign j.val * (altSign (j.val + i.val) *
          c (X.map (faceHom n ⟨j.val + i.val, by omega⟩) (X.map (faceHom (n + 1) j) σ)))) := by
      apply finSum_congr; intro i
      have h1 : ¬(j.val + 1 + i.val < j.val) := by omega
      have h2 : j.val < j.val + 1 + i.val := by omega
      have hsub : j.val + 1 + i.val - 1 = j.val + i.val := by omega
      simp only [F, h1, h2, ↓reduceDIte, ← hX.2, hsub, Int.mul_assoc]
    rw [hfirst, hsecond]
  rw [finSum_congr hrow]
  apply finSum_double_skew (n + 3) F
  intro i j
  by_cases h1 : i.val < j.val
  · have h2 : ¬(j.val < i.val) := by omega
    simp only [F, h1, h2, ↓reduceDIte]
    have hfc := faceHom_comp n ⟨i.val, by omega⟩ j h1
    rw [hfc]
    have hsig : altSign i.val * altSign (j.val - 1) + altSign j.val * altSign i.val = 0 := by
      have hj : altSign j.val = -altSign (j.val - 1) := by
        conv => lhs; rw [show j.val = (j.val - 1) + 1 by omega]
        exact altSign_succ _
      rw [hj]; grind
    have hsimp : compSimplexHom (faceHom (n + 1) ⟨i.val, by omega⟩) (faceHom n ⟨j.val - 1, by omega⟩) =
        compSimplexHom (faceHom (n + 1) i) (faceHom n ⟨j.val - 1, by omega⟩) := rfl
    rw [hsimp, ← Int.add_mul, hsig, Int.zero_mul]
  · by_cases h2 : j.val < i.val
    · simp only [F, h1, h2, ↓reduceDIte]
      have hfc := faceHom_comp n ⟨j.val, by omega⟩ i h2
      rw [hfc]
      have hsig : altSign i.val * altSign j.val + altSign j.val * altSign (i.val - 1) = 0 := by
        have hi : altSign i.val = -altSign (i.val - 1) := by
          conv => lhs; rw [show i.val = (i.val - 1) + 1 by omega]
          exact altSign_succ _
        rw [hi]; grind
      have hsimp : compSimplexHom (faceHom (n + 1) ⟨j.val, by omega⟩) (faceHom n ⟨i.val - 1, by omega⟩) =
          compSimplexHom (faceHom (n + 1) j) (faceHom n ⟨i.val - 1, by omega⟩) := rfl
      rw [hsimp, ← Int.add_mul, hsig, Int.zero_mul]
    · simp [F, h1, h2]

private theorem isDGAlg_cochain {X : SSetData} (hX : IsSSet X) :
    IsDGAlg (cochainDGAlgData X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n σ _; rfl
  · intro σ h; exact False.elim h
  · intro n x y hx hy σ h; dsimp [cochainDGAlgData]; rw [hx σ h, hy σ h]; rfl
  · intro n x hx σ h; dsimp [cochainDGAlgData]; rw [hx σ h]; rfl
  · intro n c x hx σ h; dsimp [cochainDGAlgData]; rw [hx σ h]; simp
  · intro n x hx; exact coboundary_norm hX n x hx
  · intro p q x y hx hy; exact cup_norm hX p q x y hx hy
  · intro n x y z _ _ _; funext σ; dsimp [cochainDGAlgData]; omega
  · intro n x y _ _; funext σ; dsimp [cochainDGAlgData]; omega
  · intro n x _; funext σ; dsimp [cochainDGAlgData]; omega
  · intro n x _; funext σ; dsimp [cochainDGAlgData]; omega
  · intro n x _; funext σ; dsimp [cochainDGAlgData]; exact Int.one_mul (x σ)
  · intro n a b x _; funext σ; dsimp [cochainDGAlgData]; exact Int.add_mul a b (x σ)
  · intro n a x y _ _; funext σ; dsimp [cochainDGAlgData]; exact Int.mul_add a (x σ) (y σ)
  · intro n a b x _; funext σ; dsimp [cochainDGAlgData]; exact Int.mul_assoc a b (x σ)
  · intro n x y _ _; funext σ; dsimp [cochainDGAlgData, coboundary]
    rw [← finSum_add]; apply finSum_congr; intro i; exact Int.mul_add _ _ _
  · intro n c x _; funext σ; dsimp [cochainDGAlgData, coboundary]
    rw [← finSum_mul_left]; apply finSum_congr; intro i; grind
  · intro n x _; exact coboundary_comp_coboundary hX n x
  · funext σ; rfl
  · intro p q x y z _ _ _; funext σ; dsimp [cochainDGAlgData, cup]; exact Int.add_mul _ _ _
  · intro p q x y z _ _ _; funext σ; dsimp [cochainDGAlgData, cup]; exact Int.mul_add _ _ _
  · intro p x _
    have hcast : ∀ {a b : Nat} (h : a = b) (f : X.obj a → Int) (σ : X.obj b),
        (cast (by rw [h]) f : X.obj b → Int) σ = f (cast (by rw [h.symm]) σ) := by
      intro a b h; subst h; intro f σ; rfl
    funext σ
    dsimp only [cochainDGAlgData]
    rw [hcast (Nat.zero_add p).symm x σ]
    dsimp only [cup]
    rw [Int.one_mul]
    have hback : X.map (backHom 0 p) σ = cast (by congr 1; omega) σ := by
      have aux : ∀ (k : Nat) (hk : k = p) (τ : X.obj k) (α : SimplexHom p k),
          (∀ i, (α.toFun i).val = i.val) → X.map α τ = cast (congrArg X.obj hk) τ := by
        intro k hk; subst hk; intro τ α hval
        have : α = idSimplexHom k := by
          cases α; change SimplexHom.mk _ _ = SimplexHom.mk _ _
          congr 1; funext i; exact Fin.ext (hval i)
        rw [this, hX.1]; rfl
      exact aux (0 + p) (Nat.zero_add p) σ (backHom 0 p) (fun i => Nat.zero_add i.val)
    rw [hback]
  · intro p x _; funext σ; dsimp only [cochainDGAlgData, cup]
    rw [Int.mul_one]
    have hfront : frontHom p 0 = idSimplexHom p := rfl
    rw [hfront, hX.1]
  · intro p q r x y z _ _ _
    funext σ
    dsimp only [cochainDGAlgData]
    have hcast_eq : (cast (by rw [Nat.add_assoc]) (cup X x (cup X y z)) : X.obj (p + q + r) → Int) σ =
        cup X x (cup X y z) (cast (by rw [Nat.add_assoc]) σ) := by
      have aux : ∀ (m : Nat) (hm : p + (q + r) = m) (f : X.obj (p + (q + r)) → Int) (τ : X.obj m),
          (cast (by rw [hm]) f : X.obj m → Int) τ = f (cast (by rw [hm.symm]) τ) := by
        intro m hm; subst hm; intro f τ; rfl
      exact aux (p + q + r) (Nat.add_assoc p q r).symm (cup X x (cup X y z)) σ
    rw [hcast_eq]
    dsimp only [cochainDGAlgData, cup]
    rw [← hX.2, ← hX.2, Int.mul_assoc]
    have h1 : X.map (compSimplexHom (frontHom (p + q) r) (frontHom p q)) σ =
        X.map (frontHom p (q + r)) (cast (by congr 1; omega) σ) := by
      have heq : p + q + r = p + (q + r) := Nat.add_assoc p q r
      have aux : ∀ (n : Nat) (hn : p + q + r = n) (τ : X.obj (p + q + r))
          (α : SimplexHom p (p + q + r)) (β : SimplexHom p n),
          (∀ i, (α.toFun i).val = (β.toFun i).val) →
          X.map α τ = X.map β (cast (by rw [hn]) τ) := by
        intro n hn; subst hn; intro τ α β hval
        congr 1; cases α; cases β; congr 1; funext i; exact Fin.ext (hval i)
      exact aux (p + (q + r)) heq σ _ _ (fun i => rfl)
    have h2 : X.map (compSimplexHom (frontHom (p + q) r) (backHom p q)) σ =
        X.map (compSimplexHom (backHom p (q + r)) (frontHom q r)) (cast (by congr 1; omega) σ) := by
      have heq : p + q + r = p + (q + r) := Nat.add_assoc p q r
      have aux : ∀ (n : Nat) (hn : p + q + r = n) (τ : X.obj (p + q + r))
          (α : SimplexHom q (p + q + r)) (β : SimplexHom q n),
          (∀ i, (α.toFun i).val = (β.toFun i).val) →
          X.map α τ = X.map β (cast (by rw [hn]) τ) := by
        intro n hn; subst hn; intro τ α β hval
        congr 1; cases α; cases β; congr 1; funext i; exact Fin.ext (hval i)
      exact aux (p + (q + r)) heq σ _ _ (fun i => rfl)
    have h3 : X.map (backHom (p + q) r) σ =
        X.map (compSimplexHom (backHom p (q + r)) (backHom q r)) (cast (by congr 1; omega) σ) := by
      have heq : p + q + r = p + (q + r) := Nat.add_assoc p q r
      have aux : ∀ (n : Nat) (hn : p + q + r = n) (τ : X.obj (p + q + r))
          (α : SimplexHom r (p + q + r)) (β : SimplexHom r n),
          (∀ i, (α.toFun i).val = (β.toFun i).val) →
          X.map α τ = X.map β (cast (by rw [hn]) τ) := by
        intro n hn; subst hn; intro τ α β hval
        congr 1; cases α; cases β; congr 1; funext i; exact Fin.ext (hval i)
      exact aux (p + (q + r)) heq σ _ _ (fun i => by simp [backHom, compSimplexHom]; omega)
    rw [h1, h2, h3, hX.2, hX.2]
  · -- Graded Leibniz rule for Alexander–Whitney cup product
    intro p q x y _ _
    have hcast : ∀ {a b : Nat} (h : a = b) (f : X.obj a → Int) (σ : X.obj b),
        (cast (by rw [h]) f : X.obj b → Int) σ = f (cast (by rw [h.symm]) σ) := by
      intro a b h; subst h; intro f σ; rfl
    funext σ
    dsimp only [cochainDGAlgData]
    rw [hcast (by omega)]
    dsimp only [coboundary, cup]
    rw [← finSum_mul_right, ← finSum_mul_left, ← finSum_mul_left]
    -- Split LHS finSum (p + q + 2) into first (p + 1) terms and last (q + 1) terms
    have hsplit : finSum (p + q + 2)
        (fun i => altSign i.val * (x (X.map (frontHom p q) (X.map (faceHom (p + q) i) σ)) *
          y (X.map (backHom p q) (X.map (faceHom (p + q) i) σ)))) =
        finSum (p + 1)
          (fun i => altSign i.val * (x (X.map (frontHom p q) (X.map (faceHom (p + q) ⟨i.val, by omega⟩) σ)) *
            y (X.map (backHom p q) (X.map (faceHom (p + q) ⟨i.val, by omega⟩) σ)))) +
        finSum (q + 1)
          (fun j => altSign (p + 1 + j.val) * (x (X.map (frontHom p q) (X.map (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) σ)) *
            y (X.map (backHom p q) (X.map (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) σ)))) := by
      have heq : (p + 1) + (q + 1) = p + q + 2 := by omega
      have aux : ∀ (m : Nat) (hm : (p + 1) + (q + 1) = m) (g : Fin m → Int),
          finSum m g = finSum (p + 1) (fun i => g ⟨i.val, by omega⟩) +
            finSum (q + 1) (fun j => g ⟨p + 1 + j.val, by omega⟩) := by
        intro m hm; subst hm; intro g; exact finSum_split (p + 1) (q + 1) g
      exact aux (p + q + 2) heq _
    rw [hsplit]
    -- Pull off the last term (i = p + 1) of dx ∪ y and the first term (j = 0) of (-1)^p (x ∪ dy)
    have hdx_last : finSum (p + 2)
        (fun i => altSign i.val * x (X.map (faceHom p i) (X.map (frontHom (p + 1) q) (cast (by congr 1; omega) σ))) *
          y (X.map (backHom (p + 1) q) (cast (by congr 1; omega) σ))) =
        finSum (p + 1)
          (fun i => altSign i.val * (x (X.map (frontHom p q) (X.map (faceHom (p + q) ⟨i.val, by omega⟩) σ)) *
            y (X.map (backHom p q) (X.map (faceHom (p + q) ⟨i.val, by omega⟩) σ)))) +
        altSign (p + 1) * x (X.map (frontHom p (q + 1)) σ) *
          y (X.map (compSimplexHom (backHom p (q + 1)) (faceHom q ⟨0, by omega⟩)) σ) := by
      change finSum (p + 1) (fun i => altSign i.val * x (X.map (faceHom p ⟨i.val, by omega⟩) (X.map (frontHom (p + 1) q) (cast (by congr 1; omega) σ))) *
            y (X.map (backHom (p + 1) q) (cast (by congr 1; omega) σ))) +
          altSign (p + 1) * x (X.map (faceHom p ⟨p + 1, by omega⟩) (X.map (frontHom (p + 1) q) (cast (by congr 1; omega) σ))) *
            y (X.map (backHom (p + 1) q) (cast (by congr 1; omega) σ)) = _
      have hcast_map : ∀ {r : Nat} (α : SimplexHom r (p + q + 1)) (β : SimplexHom r (p + 1 + q)),
          (∀ i, (α.toFun i).val = (β.toFun i).val) →
          X.map β (cast (by congr 1; omega) σ) = X.map α σ := by
        intro r α β hv
        have heq : p + 1 + q = p + q + 1 := by omega
        have aux : ∀ (n : Nat) (hn : n = p + q + 1) (β' : SimplexHom r n),
            (∀ i, (α.toFun i).val = (β'.toFun i).val) →
            X.map β' (cast (by rw [hn]) σ) = X.map α σ := by
          intro n hn; subst hn; intro β' hv'
          congr 1; cases α; cases β'; congr 1; funext i; exact Fin.ext (hv' i).symm
        exact aux (p + 1 + q) heq β hv
      have hcongr : ∀ {a b c d : Int}, a = b → c = d → a + c = b + d := fun h1 h2 => by rw [h1, h2]
      apply hcongr
      · apply finSum_congr; intro i
        rw [← hX.2, ← hX.2, ← hX.2]
        have hf : X.map (compSimplexHom (frontHom (p + 1) q) (faceHom p ⟨i.val, by omega⟩))
            (cast (by congr 1; omega) σ) =
            X.map (compSimplexHom (faceHom (p + q) ⟨i.val, by omega⟩) (frontHom p q)) σ := by
          apply hcast_map; intro t
          dsimp only [compSimplexHom, frontHom, faceHom]
          by_cases h : t.val < i.val <;> simp [h]
        have hb : X.map (backHom (p + 1) q) (cast (by congr 1; omega) σ) =
            X.map (compSimplexHom (faceHom (p + q) ⟨i.val, by omega⟩) (backHom p q)) σ := by
          apply hcast_map; intro t
          dsimp only [compSimplexHom, backHom, faceHom]
          have hnot : ¬(p + t.val < i.val) := by omega
          simp [hnot]; omega
        rw [hf, hb, Int.mul_assoc]
      · rw [← hX.2]
        have hf : X.map (compSimplexHom (frontHom (p + 1) q) (faceHom p ⟨p + 1, by omega⟩))
            (cast (by congr 1; omega) σ) = X.map (frontHom p (q + 1)) σ := by
          apply hcast_map; intro t
          dsimp only [compSimplexHom, frontHom, faceHom]
          have hlt : t.val < p + 1 := t.isLt
          simp [hlt]
        have hb : X.map (backHom (p + 1) q) (cast (by congr 1; omega) σ) =
            X.map (compSimplexHom (backHom p (q + 1)) (faceHom q ⟨0, by omega⟩)) σ := by
          apply hcast_map; intro t
          dsimp only [compSimplexHom, backHom, faceHom]
          have hnot : ¬(t.val < 0) := by omega
          simp [hnot]; omega
        rw [hf, hb]
    have hdy_first : finSum (q + 2)
        (fun j => altSign p * (x (X.map (frontHom p (q + 1)) σ) *
          (altSign j.val * y (X.map (faceHom q j) (X.map (backHom p (q + 1)) σ))))) =
        altSign p * (x (X.map (frontHom p (q + 1)) σ) *
          y (X.map (compSimplexHom (backHom p (q + 1)) (faceHom q ⟨0, by omega⟩)) σ)) +
        finSum (q + 1)
          (fun j => altSign (p + 1 + j.val) * (x (X.map (frontHom p q) (X.map (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) σ)) *
            y (X.map (backHom p q) (X.map (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) σ)))) := by
      have hsp : finSum (q + 2)
          (fun j => altSign p * (x (X.map (frontHom p (q + 1)) σ) *
            (altSign j.val * y (X.map (faceHom q j) (X.map (backHom p (q + 1)) σ))))) =
          finSum 1 (fun j => altSign p * (x (X.map (frontHom p (q + 1)) σ) *
            (altSign j.val * y (X.map (faceHom q ⟨j.val, by omega⟩) (X.map (backHom p (q + 1)) σ))))) +
          finSum (q + 1) (fun j => altSign p * (x (X.map (frontHom p (q + 1)) σ) *
            (altSign (1 + j.val) * y (X.map (faceHom q ⟨1 + j.val, by omega⟩) (X.map (backHom p (q + 1)) σ))))) := by
        have aux : ∀ (m : Nat) (hm : 1 + (q + 1) = m) (g : Fin m → Int),
            finSum m g = finSum 1 (fun i => g ⟨i.val, by omega⟩) +
              finSum (q + 1) (fun j => g ⟨1 + j.val, by omega⟩) := by
          intro m hm; subst hm; intro g; exact finSum_split 1 (q + 1) g
        exact aux (q + 2) (by omega) _
      rw [hsp]
      congr 1
      · simp only [finSum, altSign, Nat.zero_mod, ↓reduceIte, Int.one_mul, Int.zero_add, ← hX.2]
      · apply finSum_congr; intro j
        rw [← hX.2, ← hX.2, ← hX.2]
        have hf : compSimplexHom (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) (frontHom p q) =
            frontHom p (q + 1) := by
          change SimplexHom.mk _ _ = SimplexHom.mk _ _
          congr 1; funext t; apply Fin.ext
          dsimp only [compSimplexHom, faceHom, frontHom]
          have hlt : t.val < p + 1 + j.val := by omega
          simp [hlt]
        have hb : compSimplexHom (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) (backHom p q) =
            compSimplexHom (backHom p (q + 1)) (faceHom q ⟨1 + j.val, by omega⟩) := by
          change SimplexHom.mk _ _ = SimplexHom.mk _ _
          congr 1; funext t; apply Fin.ext
          dsimp only [compSimplexHom, faceHom, backHom]
          by_cases h : t.val < 1 + j.val
          · have h' : p + t.val < p + 1 + j.val := by omega
            simp [h, h']
          · have h' : ¬(p + t.val < p + 1 + j.val) := by omega
            simp [h, h']; omega
        rw [hf, hb]
        have hsig : altSign (p + 1 + j.val) = altSign p * altSign (1 + j.val) := by
          rw [Nat.add_assoc, altSign_add]
        rw [hsig]; grind
    rw [hdx_last, hdy_first, altSign_succ p]
    grind

private theorem isDGAlgHom_cochainMap {X Y : SSetData} {f : SSetMapData X Y} (hf : IsSSetMap f) :
    IsDGAlgHom (cochainDGAlgData Y) (cochainDGAlgData X) (cochainDGAlgMap f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n c hc σ hdeg
    cases n with
    | zero => exact False.elim hdeg
    | succ k =>
      obtain ⟨i, τ, rfl⟩ := hdeg
      dsimp only [cochainDGAlgMap, cochainMap]
      rw [hf]
      exact hc _ ⟨i, f k τ, rfl⟩
  · intro n x y _ _; rfl
  · intro n c x _; rfl
  · intro n x _; funext σ
    dsimp only [cochainDGAlgMap, cochainMap, cochainDGAlgData, coboundary]
    apply finSum_congr; intro i; rw [hf]
  · rfl
  · intro p q x y _ _; funext σ
    dsimp only [cochainDGAlgMap, cochainMap, cochainDGAlgData, cup]
    rw [hf, hf]

private theorem ba5_H0 (c : classifyingA5.obj 0 → Int)
    (_hc : IsNormCochain classifyingA5 0 c)
    (_hd : coboundary classifyingA5 0 c = fun _ => 0) :
    ∃ k : Int, c = fun _ => k := by
  let σ0 : BA5Simplex 0 :=
    { cocycle := fun _ _ => permId
      mem := fun _ _ => isA5_id
      diag := fun _ => rfl
      comp := fun _ _ _ => rfl }
  refine ⟨c σ0, funext fun σ => ?_⟩
  have heq : σ = σ0 := by
    cases σ with
    | mk cc mem diag comp =>
      congr 1; funext i j
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi; subst hj; exact diag ⟨0, by omega⟩
  rw [heq]

/-- Construct a 1-simplex of `BA₅` from `g ∈ A₅`. -/
private def mkBA5_1 (g ginv : Fin 5 → Fin 5) (hg : IsA5 g) (hginv : IsA5 ginv)
    (hl : ∀ i, ginv (g i) = i) (hr : ∀ i, g (ginv i) = i) : BA5Simplex 1 where
  cocycle i j :=
    if i.val = 0 ∧ j.val = 1 then g
    else if i.val = 1 ∧ j.val = 0 then ginv
    else permId
  mem i j := by
    split
    · exact hg
    · split
      · exact hginv
      · exact isA5_id
  diag i := by
    have h1 : ¬(i.val = 0 ∧ i.val = 1) := by omega
    have h2 : ¬(i.val = 1 ∧ i.val = 0) := by omega
    show (if i.val = 0 ∧ i.val = 1 then g else if i.val = 1 ∧ i.val = 0 then ginv else permId) = permId
    rw [if_neg h1, if_neg h2]
  comp i j l := by
    have hlr : permComp ginv g = permId := funext hl
    have hrl : permComp g ginv = permId := funext hr
    match i, j, l with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact hrl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact hlr
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl

/-- Construct an `n`-simplex of `BA₅` from a vertex-potential `u : Fin (n+1) → A₅`. -/
private def mkBA5FromPot {n : Nat} (u uinv : Fin (n + 1) → (Fin 5 → Fin 5))
    (hu : ∀ i, IsA5 (u i)) (huinv : ∀ i, IsA5 (uinv i))
    (hl : ∀ i x, uinv i (u i x) = x) (hr : ∀ i x, u i (uinv i x) = x) : BA5Simplex n where
  cocycle i j := permComp (uinv i) (u j)
  mem i j := isA5_comp (huinv i) (hu j)
  diag i := funext (hl i)
  comp i j l := by
    funext x
    change uinv i (u j (uinv j (u l x))) = uinv i (u l x)
    rw [hr j (u l x)]

private theorem ba5_simplex_ext {n : Nat} (σ τ : BA5Simplex n)
    (h : ∀ i : Fin n, σ.cocycle ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ =
      τ.cocycle ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) : σ = τ := by
  have h0 : ∀ (k : Nat) (hk : k < n + 1),
      σ.cocycle ⟨0, by omega⟩ ⟨k, hk⟩ = τ.cocycle ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k hk
    induction k with
    | zero => rw [σ.diag, τ.diag]
    | succ r ih =>
      rw [← σ.comp ⟨0, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, hk⟩,
          ← τ.comp ⟨0, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, hk⟩,
          ih (by omega), h ⟨r, by omega⟩]
  cases σ with
  | mk c1 m1 d1 p1 =>
    cases τ with
    | mk c2 m2 d2 p2 =>
      congr 1; funext i j
      have hi : c1 ⟨0, by omega⟩ i = c2 ⟨0, by omega⟩ i := h0 i.val i.isLt
      have hj : c1 ⟨0, by omega⟩ j = c2 ⟨0, by omega⟩ j := h0 j.val j.isLt
      have e1 : permComp (c1 ⟨0, by omega⟩ i) (c1 i j) = c1 ⟨0, by omega⟩ j := p1 _ _ _
      have e2 : permComp (c2 ⟨0, by omega⟩ i) (c2 i j) = c2 ⟨0, by omega⟩ j := p2 _ _ _
      obtain ⟨_, inv, hli, _⟩ := m1 ⟨0, by omega⟩ i
      funext x
      have he2x : c2 ⟨0, by omega⟩ i (c2 i j x) = c1 ⟨0, by omega⟩ j x := by
        rw [hj]; exact congrFun e2 x
      have := congrArg inv ((congrFun e1 x).trans he2x.symm)
      dsimp only [permComp] at this
      rw [← hi] at this
      rwa [hli, hli] at this

private theorem ba5_H1 (c : classifyingA5.obj 1 → Int)
    (_hc : IsNormCochain classifyingA5 1 c)
    (hd : coboundary classifyingA5 1 c = fun _ => 0) :
    ∃ b : classifyingA5.obj 0 → Int, IsNormCochain classifyingA5 0 b ∧
      coboundary classifyingA5 0 b = c := by
  -- Define φ : (Fin 5 → Fin 5) → Int by φ(g) = c(simplex1 g) if IsA5 g else 0
  let φ (g : Fin 5 → Fin 5) : Int :=
    haveI : Decidable (IsA5 g) := Classical.propDecidable _
    if hg : IsA5 g then
      c (mkBA5_1 g (Classical.choose (isA5_inv hg)) hg
        (Classical.choose_spec (isA5_inv hg)).1
        (Classical.choose_spec (isA5_inv hg)).2.1
        (Classical.choose_spec (isA5_inv hg)).2.2)
    else 0
  have hφ_eval : ∀ σ : classifyingA5.obj 1, φ (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) = c σ := by
    intro σ
    have hg := σ.mem ⟨0, by omega⟩ ⟨1, by omega⟩
    dsimp only [φ]
    rw [dif_pos hg]
    congr 1
    apply ba5_simplex_ext
    intro i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst hi; rfl
  have hφ_hom : ∀ x y, IsA5 x → IsA5 y → φ (permComp x y) = φ x + φ y := by
    intro x y hx hy
    obtain ⟨xinv, hxinv, hxl, hxr⟩ := isA5_inv hx
    obtain ⟨yinv, hyinv, hyl, hyr⟩ := isA5_inv hy
    let u : Fin 3 → (Fin 5 → Fin 5)
      | ⟨0, _⟩ => permId
      | ⟨1, _⟩ => x
      | ⟨2, _⟩ => permComp x y
    let uinv : Fin 3 → (Fin 5 → Fin 5)
      | ⟨0, _⟩ => permId
      | ⟨1, _⟩ => xinv
      | ⟨2, _⟩ => permComp yinv xinv
    have hu : ∀ i, IsA5 (u i)
      | ⟨0, _⟩ => isA5_id
      | ⟨1, _⟩ => hx
      | ⟨2, _⟩ => isA5_comp hx hy
    have huinv : ∀ i, IsA5 (uinv i)
      | ⟨0, _⟩ => isA5_id
      | ⟨1, _⟩ => hxinv
      | ⟨2, _⟩ => isA5_comp hyinv hxinv
    have hul : ∀ i t, uinv i (u i t) = t
      | ⟨0, _⟩, _ => rfl
      | ⟨1, _⟩, t => hxl t
      | ⟨2, _⟩, t => by simp [u, uinv, permComp, hxl, hyl]
    have hur : ∀ i t, u i (uinv i t) = t
      | ⟨0, _⟩, _ => rfl
      | ⟨1, _⟩, t => hxr t
      | ⟨2, _⟩, t => by simp [u, uinv, permComp, hxr, hyr]
    let τ : classifyingA5.obj 2 := mkBA5FromPot u uinv hu huinv hul hur
    have h0 := congrFun hd τ
    dsimp only [coboundary, finSum, altSign] at h0
    have e0 : c (classifyingA5.map (faceHom 1 ⟨0, by omega⟩) τ) = φ y := by
      rw [← hφ_eval (classifyingA5.map (faceHom 1 ⟨0, by omega⟩) τ)]; congr 1
      change permComp xinv (permComp x y) = y
      funext t; simp [permComp, hxl]
    have e1 : c (classifyingA5.map (faceHom 1 ⟨1, by omega⟩) τ) = φ (permComp x y) := by
      rw [← hφ_eval (classifyingA5.map (faceHom 1 ⟨1, by omega⟩) τ)]; rfl
    have e2 : c (classifyingA5.map (faceHom 1 ⟨2, by omega⟩) τ) = φ x := by
      rw [← hφ_eval (classifyingA5.map (faceHom 1 ⟨2, by omega⟩) τ)]; rfl
    change 0 + 1 * c (classifyingA5.map (faceHom 1 ⟨0, by omega⟩) τ) +
      -1 * c (classifyingA5.map (faceHom 1 ⟨1, by omega⟩) τ) +
      1 * c (classifyingA5.map (faceHom 1 ⟨2, by omega⟩) τ) = 0 at h0
    rw [e0, e1, e2] at h0
    omega
  have hφ_zero := a5_perfect Int 0 (· + ·) Int.add_assoc Int.add_comm Int.zero_add
    (fun a => ⟨-a, Int.add_right_neg a⟩) φ hφ_hom
  refine ⟨fun _ => 0, fun _ h => False.elim h, ?_⟩
  funext σ
  have h1 := hφ_zero (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) (σ.mem _ _)
  rw [hφ_eval] at h1
  rw [h1]; rfl

private def listSum (L : List (Fin 5 → Fin 5)) (f : (Fin 5 → Fin 5) → Int) : Int :=
  L.foldr (fun x acc => f x + acc) 0

private theorem listSum_add (L : List (Fin 5 → Fin 5)) (f g : (Fin 5 → Fin 5) → Int) :
    listSum L (fun x => f x + g x) = listSum L f + listSum L g := by
  induction L with
  | nil => rfl
  | cons a tl ih => dsimp only [listSum, List.foldr] at *; omega

private theorem listSum_sub (L : List (Fin 5 → Fin 5)) (f g : (Fin 5 → Fin 5) → Int) :
    listSum L (fun x => f x - g x) = listSum L f - listSum L g := by
  induction L with
  | nil => rfl
  | cons a tl ih => dsimp only [listSum, List.foldr] at *; omega

private theorem listSum_const (L : List (Fin 5 → Fin 5)) (k : Int) :
    listSum L (fun _ => k) = Int.ofNat L.length * k := by
  induction L with
  | nil => simp [listSum]
  | cons a tl ih =>
    dsimp only [listSum, List.foldr, List.length] at *
    rw [ih]; grind

private theorem listSum_perm_a5 (y : Fin 5 → Fin 5) (hy : IsA5 y)
    (f : (Fin 5 → Fin 5) → Int) :
    listSum a5List (fun z => f (permComp y z)) = listSum a5List f := by
  obtain ⟨yinv, hyinv, hyl, hyr⟩ := isA5_inv hy
  -- Both lists have length 60, are Nodup, and contain the exact same elements (IsA5)
  have hperm : ∀ (L₁ L₂ : List (Fin 5 → Fin 5)),
      L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) →
      listSum L₁ f = listSum L₂ f := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ _ _ hiff
      cases L₂ with
      | nil => rfl
      | cons b _ => exact nomatch ((hiff b).mpr (List.mem_cons_self ..))
    | cons a tl ih =>
      intro L₂ hnd1 hnd2 hiff
      have ha2 : a ∈ L₂ := (hiff a).mp (List.mem_cons_self ..)
      -- Split L₂ around a
      have hsplit : ∀ (M : List (Fin 5 → Fin 5)), a ∈ M → M.Nodup →
          ∃ M', M'.Nodup ∧ listSum M f = f a + listSum M' f ∧
            ∀ x, x ∈ M' ↔ x ∈ M ∧ x ≠ a := by
        intro M
        induction M with
        | nil => intro h; exact nomatch h
        | cons b bs ihm =>
          intro hm hndm
          rw [List.nodup_cons] at hndm
          by_cases hba : b = a
          · subst hba
            refine ⟨bs, hndm.2, rfl, fun x => ?_⟩
            constructor
            · intro hx; exact ⟨List.mem_cons_of_mem _ hx, fun hxa => hndm.1 (hxa ▸ hx)⟩
            · intro ⟨hx, hxa⟩
              cases List.mem_cons.mp hx with
              | inl heq => exact absurd heq hxa
              | inr hxs => exact hxs
          · have habs : a ∈ bs := by
              cases List.mem_cons.mp hm with
              | inl heq => exact absurd heq.symm hba
              | inr hxs => exact hxs
            obtain ⟨M', hnd', hsum', hmem'⟩ := ihm habs hndm.2
            refine ⟨b :: M', ?_, ?_, ?_⟩
            · rw [List.nodup_cons]
              exact ⟨fun hb => hndm.1 ((hmem' b).mp hb).1, hnd'⟩
            · dsimp only [listSum, List.foldr] at *
              rw [hsum']; omega
            · intro x; rw [List.mem_cons, hmem', List.mem_cons]
              constructor
              · rintro (rfl | ⟨h1, h2⟩)
                · exact ⟨Or.inl rfl, hba⟩
                · exact ⟨Or.inr h1, h2⟩
              · rintro ⟨rfl | h1, h2⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨h1, h2⟩
      obtain ⟨M', hnd', hsum', hmem'⟩ := hsplit L₂ ha2 hnd2
      rw [List.nodup_cons] at hnd1
      dsimp only [listSum, List.foldr] at *
      rw [hsum']
      congr 1
      apply ih M' hnd1.2 hnd'
      intro x; rw [hmem', ← hiff x, List.mem_cons]
      constructor
      · intro hx; exact ⟨Or.inr hx, fun hxa => hnd1.1 (hxa ▸ hx)⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd rfl hne
        · exact hx
  have hmap_sum : listSum a5List (fun z => f (permComp y z)) =
      listSum (a5List.map (permComp y)) f := by
    induction a5List with
    | nil => rfl
    | cons a tl ih => dsimp only [listSum, List.map, List.foldr] at *; rw [ih]
  rw [hmap_sum]
  apply hperm (a5List.map (permComp y)) a5List
  · refine list_nodup_map ?_ a5List_nodup
    intro z₁ z₂ hz
    funext t
    have := congrArg yinv (congrFun hz t)
    dsimp only [permComp] at this
    rwa [hyl, hyl] at this
  · exact a5List_nodup
  · intro x
    rw [List.mem_map, mem_a5List_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact isA5_comp hy ((mem_a5List_iff z).mp hz)
    · intro hx
      refine ⟨permComp yinv x, (mem_a5List_iff _).mpr (isA5_comp hyinv hx), ?_⟩
      funext t; simp [permComp, hyr]

private theorem ba5_H2 (c : classifyingA5.obj 2 → Int)
    (hc : IsNormCochain classifyingA5 2 c)
    (hd : coboundary classifyingA5 2 c = fun _ => 0) :
    ∃ b : classifyingA5.obj 1 → Int, IsNormCochain classifyingA5 1 b ∧
      coboundary classifyingA5 1 b = c := by
  -- Extract α(x, y) = c(simplex2 x y) on A₅ × A₅
  let mk2 (x y : Fin 5 → Fin 5) (hx : IsA5 x) (hy : IsA5 y) : BA5Simplex 2 :=
    let xinv := Classical.choose (isA5_inv hx)
    let hxspec := Classical.choose_spec (isA5_inv hx)
    let yinv := Classical.choose (isA5_inv hy)
    let hyspec := Classical.choose_spec (isA5_inv hy)
    mkBA5FromPot
      (fun i => match i with | ⟨0, _⟩ => permId | ⟨1, _⟩ => x | ⟨2, _⟩ => permComp x y)
      (fun i => match i with | ⟨0, _⟩ => permId | ⟨1, _⟩ => xinv | ⟨2, _⟩ => permComp yinv xinv)
      (fun i => match i with | ⟨0, _⟩ => isA5_id | ⟨1, _⟩ => hx | ⟨2, _⟩ => isA5_comp hx hy)
      (fun i => match i with | ⟨0, _⟩ => isA5_id | ⟨1, _⟩ => hxspec.1 | ⟨2, _⟩ => isA5_comp hyspec.1 hxspec.1)
      (fun i t => match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => hxspec.2.1 t
        | ⟨2, _⟩ => by dsimp only [permComp, xinv, yinv]; rw [hxspec.2.1, hyspec.2.1])
      (fun i t => match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => hxspec.2.2 t
        | ⟨2, _⟩ => by dsimp only [permComp, xinv, yinv]; rw [hyspec.2.2, hxspec.2.2])
  let α (x y : Fin 5 → Fin 5) : Int :=
    haveI : Decidable (IsA5 x) := Classical.propDecidable _
    haveI : Decidable (IsA5 y) := Classical.propDecidable _
    if hx : IsA5 x then if hy : IsA5 y then c (mk2 x y hx hy) else 0 else 0
  have hα_eval : ∀ σ : classifyingA5.obj 2,
      α (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) (σ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩) = c σ := by
    intro σ
    have hx := σ.mem ⟨0, by omega⟩ ⟨1, by omega⟩
    have hy := σ.mem ⟨1, by omega⟩ ⟨2, by omega⟩
    dsimp only [α]; rw [dif_pos hx, dif_pos hy]
    congr 1
    apply ba5_simplex_ext
    intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      dsimp only [mk2, mkBA5FromPot, permComp]
      funext t; exact (Classical.choose_spec (isA5_inv hx)).2.1 _
  have hα_id_left : ∀ y, IsA5 y → α permId y = 0 := by
    intro y hy
    dsimp only [α]; rw [dif_pos isA5_id, dif_pos hy]
    apply hc
    obtain ⟨yinv, hyinv, hyl, hyr⟩ := isA5_inv hy
    refine ⟨⟨0, by omega⟩, mkBA5_1 y yinv hy hyinv hyl hyr, ?_⟩
    apply ba5_simplex_ext
    intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      dsimp only [mk2, mkBA5FromPot, classifyingA5, degenHom, mkBA5_1]
      funext t; simp [permComp, (Classical.choose_spec (isA5_inv isA5_id)).2.1]
  have hα_cocycle : ∀ x y z, IsA5 x → IsA5 y → IsA5 z →
      α y z - α (permComp x y) z + α x (permComp y z) - α x y = 0 := by
    intro x y z hx hy hz
    obtain ⟨xinv, hxinv, hxl, hxr⟩ := isA5_inv hx
    obtain ⟨yinv, hyinv, hyl, hyr⟩ := isA5_inv hy
    obtain ⟨zinv, hzinv, hzl, hzr⟩ := isA5_inv hz
    let u : Fin 4 → (Fin 5 → Fin 5)
      | ⟨0, _⟩ => permId
      | ⟨1, _⟩ => x
      | ⟨2, _⟩ => permComp x y
      | ⟨3, _⟩ => permComp x (permComp y z)
    let uinv : Fin 4 → (Fin 5 → Fin 5)
      | ⟨0, _⟩ => permId
      | ⟨1, _⟩ => xinv
      | ⟨2, _⟩ => permComp yinv xinv
      | ⟨3, _⟩ => permComp zinv (permComp yinv xinv)
    have hu : ∀ i, IsA5 (u i)
      | ⟨0, _⟩ => isA5_id
      | ⟨1, _⟩ => hx
      | ⟨2, _⟩ => isA5_comp hx hy
      | ⟨3, _⟩ => isA5_comp hx (isA5_comp hy hz)
    have huinv : ∀ i, IsA5 (uinv i)
      | ⟨0, _⟩ => isA5_id
      | ⟨1, _⟩ => hxinv
      | ⟨2, _⟩ => isA5_comp hyinv hxinv
      | ⟨3, _⟩ => isA5_comp hzinv (isA5_comp hyinv hxinv)
    have hul : ∀ i t, uinv i (u i t) = t
      | ⟨0, _⟩, _ => rfl
      | ⟨1, _⟩, t => hxl t
      | ⟨2, _⟩, t => by simp [u, uinv, permComp, hxl, hyl]
      | ⟨3, _⟩, t => by simp [u, uinv, permComp, hxl, hyl, hzl]
    have hur : ∀ i t, u i (uinv i t) = t
      | ⟨0, _⟩, _ => rfl
      | ⟨1, _⟩, t => hxr t
      | ⟨2, _⟩, t => by simp [u, uinv, permComp, hxr, hyr]
      | ⟨3, _⟩, t => by simp [u, uinv, permComp, hxr, hyr, hzr]
    let τ : classifyingA5.obj 3 := mkBA5FromPot u uinv hu huinv hul hur
    have h0 := congrFun hd τ
    change 0 + 1 * c (classifyingA5.map (faceHom 2 ⟨0, by omega⟩) τ) +
      -1 * c (classifyingA5.map (faceHom 2 ⟨1, by omega⟩) τ) +
      1 * c (classifyingA5.map (faceHom 2 ⟨2, by omega⟩) τ) +
      -1 * c (classifyingA5.map (faceHom 2 ⟨3, by omega⟩) τ) = 0 at h0
    have e0 : c (classifyingA5.map (faceHom 2 ⟨0, by omega⟩) τ) = α y z := by
      rw [← hα_eval (classifyingA5.map (faceHom 2 ⟨0, by omega⟩) τ)]; congr 1
      · funext t; simp [classifyingA5, faceHom, τ, mkBA5FromPot, u, uinv, permComp, hxl]
      · funext t; simp [classifyingA5, faceHom, τ, mkBA5FromPot, u, uinv, permComp, hxl, hyl]
    have e1 : c (classifyingA5.map (faceHom 2 ⟨1, by omega⟩) τ) = α (permComp x y) z := by
      rw [← hα_eval (classifyingA5.map (faceHom 2 ⟨1, by omega⟩) τ)]; congr 1
      funext t; simp [classifyingA5, faceHom, τ, mkBA5FromPot, u, uinv, permComp, hxl, hyl]
    have e2 : c (classifyingA5.map (faceHom 2 ⟨2, by omega⟩) τ) = α x (permComp y z) := by
      rw [← hα_eval (classifyingA5.map (faceHom 2 ⟨2, by omega⟩) τ)]; congr 1
      funext t; simp [classifyingA5, faceHom, τ, mkBA5FromPot, u, uinv, permComp, hxl]
    have e3 : c (classifyingA5.map (faceHom 2 ⟨3, by omega⟩) τ) = α x y := by
      rw [← hα_eval (classifyingA5.map (faceHom 2 ⟨3, by omega⟩) τ)]; congr 1
      funext t; simp [classifyingA5, faceHom, τ, mkBA5FromPot, u, uinv, permComp, hxl]
    rw [e0, e1, e2, e3] at h0
    omega
  -- Average over A₅: s(x) = ∑_{z ∈ A₅} α(x, z)
  let s (x : Fin 5 → Fin 5) : Int := listSum a5List (fun z => α x z)
  have hs_eq : ∀ x y, IsA5 x → IsA5 y → 60 * α x y = s x + s y - s (permComp x y) := by
    intro x y hx hy
    have hsum0 : listSum a5List (fun z => α y z - α (permComp x y) z + α x (permComp y z) - α x y) = 0 := by
      have hzero : ∀ L : List (Fin 5 → Fin 5), (∀ z ∈ L, IsA5 z) →
          listSum L (fun z => α y z - α (permComp x y) z + α x (permComp y z) - α x y) = 0 := by
        intro L hL
        induction L with
        | nil => rfl
        | cons a tl ih =>
          dsimp only [listSum, List.foldr] at *
          rw [hα_cocycle x y a hx hy (hL a (List.mem_cons_self ..)),
              ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))]
          rfl
      exact hzero a5List (fun z hz => (mem_a5List_iff z).mp hz)
    rw [listSum_sub, listSum_add, listSum_sub, listSum_const, a5List_length,
        listSum_perm_a5 y hy (fun w => α x w)] at hsum0
    change s y - s (permComp x y) + s x - 60 * α x y = 0 at hsum0
    omega
  -- Reduce s modulo 60 to get a homomorphism A₅ → ℤ/60ℤ, hence s(x) ≡ 0 (mod 60)
  let mod60 (k : Int) : Fin 60 := ⟨(k % 60).toNat, by omega⟩
  let add60 (a b : Fin 60) : Fin 60 := ⟨(a.val + b.val) % 60, Nat.mod_lt _ (by omega)⟩
  have hmod_hom : ∀ x y, IsA5 x → IsA5 y → mod60 (s (permComp x y)) = add60 (mod60 (s x)) (mod60 (s y)) := by
    intro x y hx hy
    have heq := hs_eq x y hx hy
    apply Fin.ext
    dsimp only [mod60, add60]
    omega
  have hmod_zero := a5_perfect (Fin 60) ⟨0, by omega⟩ add60
    (fun a b c => Fin.ext (by dsimp [add60]; omega))
    (fun a b => Fin.ext (by dsimp [add60]; omega))
    (fun a => Fin.ext (by dsimp [add60]; omega))
    (fun a => ⟨⟨(60 - a.val) % 60, Nat.mod_lt _ (by omega)⟩, Fin.ext (by dsimp [add60]; omega)⟩)
    (fun x => mod60 (s x)) hmod_hom
  have hs_div : ∀ x, IsA5 x → s x % 60 = 0 := by
    intro x hx
    have h := congrArg Fin.val (hmod_zero x hx)
    dsimp only [mod60] at h
    omega
  have hs_id : s permId = 0 := by
    have hzero : ∀ L : List (Fin 5 → Fin 5), (∀ z ∈ L, IsA5 z) →
        listSum L (fun z => α permId z) = 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons a tl ih =>
        dsimp only [listSum, List.foldr] at *
        rw [hα_id_left a (hL a (List.mem_cons_self ..)),
            ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))]
        rfl
    exact hzero a5List (fun z hz => (mem_a5List_iff z).mp hz)
  let b (σ : BA5Simplex 1) : Int := s (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) / 60
  refine ⟨b, ?_, ?_⟩
  · intro σ hdeg; obtain ⟨i, τ, hσ⟩ := hdeg; subst hσ
    dsimp only [b, classifyingA5, degenHom]
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    subst hi
    have hdiag : τ.cocycle ⟨0, by omega⟩ ⟨0, by omega⟩ = permId := τ.diag ⟨0, by omega⟩
    change s (τ.cocycle ⟨0, by omega⟩ ⟨0, by omega⟩) / 60 = 0
    rw [hdiag, hs_id]; rfl
  · funext σ
    rw [← hα_eval σ]
    let x := σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩
    let y := σ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩
    have hx := σ.mem ⟨0, by omega⟩ ⟨1, by omega⟩
    have hy := σ.mem ⟨1, by omega⟩ ⟨2, by omega⟩
    have hxy := σ.comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    have h60 := hs_eq x y hx hy
    have dx := hs_div x hx
    have dy := hs_div y hy
    have dxy := hs_div (permComp x y) (isA5_comp hx hy)
    dsimp only [coboundary, finSum, altSign, b, classifyingA5, faceHom]
    change 0 + 1 * (s y / 60) + -1 * (s (σ.cocycle ⟨0, by omega⟩ ⟨2, by omega⟩) / 60) +
      1 * (s x / 60) = α x y
    rw [← hxy]
    change 0 + 1 * (s y / 60) + -1 * (s (permComp x y) / 60) + 1 * (s x / 60) = α x y
    have qx : s x = 60 * (s x / 60) := by omega
    have qy : s y = 60 * (s y / 60) := by omega
    have qxy : s (permComp x y) = 60 * (s (permComp x y) / 60) := by omega
    omega

private theorem circle_norm_zero_ge2 (n : Nat) (hn : n ≥ 2)
    (c : circleSSet.obj n → Int) (hc : IsNormCochain circleSSet n c) :
    c = fun _ => 0 := by
  funext k
  apply hc k
  cases n with
  | zero => omega
  | succ m =>
    have hm : m ≥ 1 := by omega
    by_cases hk0 : k.val = 0
    · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
      apply Fin.ext
      change (circleMap (degenHom m ⟨0, by omega⟩) ⟨0, by omega⟩).val = k.val
      simp [circleMap, hk0]
    · by_cases hk1 : k.val = 1
      · refine ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ?_⟩
        apply Fin.ext
        have hne : (1 : Nat) ≠ 0 := by omega
        change (circleMap (degenHom m ⟨1, by omega⟩) ⟨1, by omega⟩).val = k.val
        rw [circleMap_val _ _ hne, hk1]
        unfold findFirstGe
        have h0 : 0 ≤ m + 1 := by omega
        have h1 : 1 ≤ m + 1 := by omega
        have f0 : ¬(1 ≤ ((degenHom m ⟨1, by omega⟩).toFun ⟨0, by omega⟩).val) := by
          simp [degenHom]
        have f1 : 1 ≤ ((degenHom m ⟨1, by omega⟩).toFun ⟨1, by omega⟩).val := by
          simp [degenHom]
        simp only [h0, ↓reduceDIte, f0, ↓reduceIte]
        unfold findFirstGe
        simp only [h1, ↓reduceDIte, f1, ↓reduceIte]
      · refine ⟨⟨0, by omega⟩, ⟨k.val - 1, by omega⟩, ?_⟩
        apply Fin.ext
        have hkpos : 0 < k.val - 1 := by omega
        obtain ⟨h0, hiff⟩ := circleMap_char (degenHom m ⟨0, by omega⟩) ⟨k.val - 1, by omega⟩ hkpos
        have hne0 : (circleMap (degenHom m ⟨0, by omega⟩) ⟨k.val - 1, by omega⟩).val ≠ 0 := by
          intro hz
          rcases h0.mp hz with ha | hb
          · simp [degenHom] at ha; omega
          · simp [degenHom] at hb; have := k.isLt; omega
        have hpos : 0 < (circleMap (degenHom m ⟨0, by omega⟩) ⟨k.val - 1, by omega⟩).val := by omega
        have hle1 : (circleMap (degenHom m ⟨0, by omega⟩) ⟨k.val - 1, by omega⟩).val ≤ k.val := by
          apply (hiff hpos k).mpr
          have hnot : ¬(k.val ≤ 0) := by omega
          dsimp only [degenHom]; rw [dif_neg hnot]; exact Nat.le_refl _
        have hle2 : k.val ≤ (circleMap (degenHom m ⟨0, by omega⟩) ⟨k.val - 1, by omega⟩).val := by
          let r := circleMap (degenHom m ⟨0, by omega⟩) ⟨k.val - 1, by omega⟩
          have hge := (hiff hpos r).mp (Nat.le_refl _)
          have hnot : ¬(r.val ≤ 0) := by omega
          change k.val - 1 ≤ (if h : r.val ≤ 0 then (⟨r.val, by omega⟩ : Fin (m + 1)) else ⟨r.val - 1, by omega⟩).val at hge
          rw [dif_neg hnot] at hge
          dsimp only at hge
          omega
        change (circleMap (degenHom m ⟨0, by omega⟩) ⟨k.val - 1, by omega⟩).val = k.val
        omega

-- ============================================================================
-- Section 4: Linear splitting in ℤ^m and quasi-isomorphism collapse in Ho(dgAlg_ℤ)
-- ============================================================================

private theorem nat_least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  have aux : ∀ n, (∃ k ≤ n, P k) → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
    intro n
    induction n with
    | zero =>
      rintro ⟨k, hk, hpk⟩
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨0, hpk, fun _ _ => Nat.zero_le _⟩
    | succ r ih =>
      intro hex
      by_cases hprev : ∃ k ≤ r, P k
      · exact ih hprev
      · obtain ⟨k, hkr, hpk⟩ := hex
        have hkeq : k = r + 1 := by
          exact Classical.byContradiction fun hne => hprev ⟨k, by omega, hpk⟩
        subst hkeq
        refine ⟨r + 1, hpk, fun j hpj => ?_⟩
        exact Classical.byContradiction fun hlt => hprev ⟨j, by omega, hpj⟩
  obtain ⟨n, hn⟩ := h
  exact aux n ⟨n, Nat.le_refl n, hn⟩

private theorem free_fin_split (m : Nat) (M : Type) (zM : M)
    (addM : M → M → M) (negM : M → M) (smulM : Int → M → M)
    (hadd_assoc : ∀ a b c, addM (addM a b) c = addM a (addM b c))
    (hadd_comm : ∀ a b, addM a b = addM b a)
    (hadd_zero : ∀ a, addM zM a = a)
    (hadd_neg : ∀ a, addM (negM a) a = zM)
    (hsmul_zero : ∀ a, smulM 0 a = zM)
    (hsmul_add : ∀ c d a, smulM (c + d) a = addM (smulM c a) (smulM d a))
    (hsmul_add_r : ∀ c a b, smulM c (addM a b) = addM (smulM c a) (smulM c b))
    (hsmul_neg : ∀ c a, smulM (-c) a = negM (smulM c a))
    (hsmul_mul : ∀ c d a, smulM (c * d) a = smulM c (smulM d a))
    (f : M → (Fin m → Int))
    (hf_zero : f zM = fun _ => 0)
    (hf_add : ∀ a b, f (addM a b) = fun i => f a i + f b i)
    (hf_neg : ∀ a, f (negM a) = fun i => -f a i)
    (hf_smul : ∀ c a, f (smulM c a) = fun i => c * f a i) :
    ∃ sec : (Fin m → Int) → M,
      sec (fun _ => 0) = zM ∧
      (∀ y₁ y₂, (∃ x₁, f x₁ = y₁) → (∃ x₂, f x₂ = y₂) →
        sec (fun i => y₁ i + y₂ i) = addM (sec y₁) (sec y₂)) ∧
      (∀ y, (∃ x, f x = y) → sec (fun i => -y i) = negM (sec y)) ∧
      (∀ c y, (∃ x, f x = y) → sec (fun i => c * y i) = smulM c (sec y)) ∧
      (∀ y, (∃ x, f x = y) → f (sec y) = y) := by
  induction m generalizing M with
  | zero =>
    refine ⟨fun _ => zM, rfl, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _; exact (hadd_zero zM).symm
    · intro _ _
      have h1 : addM (negM zM) zM = zM := hadd_neg zM
      rw [hadd_comm, hadd_zero] at h1; exact h1.symm
    · intro c _ _
      have h1 : smulM c zM = addM (smulM c zM) (smulM c zM) := by
        rw [← hsmul_add_r, hadd_zero]
      have h2 := congrArg (addM (negM (smulM c zM))) h1
      rw [← hadd_assoc, hadd_neg, hadd_zero] at h2
      exact h2
    · intro y _; funext i; exact Fin.elim0 i
  | succ r ih =>
    -- Subgroup K = { x : M // f x r = 0 }
    let K := { x : M // f x ⟨r, by omega⟩ = 0 }
    let zK : K := ⟨zM, by rw [hf_zero]⟩
    let addK (a b : K) : K := ⟨addM a.val b.val, by rw [hf_add]; dsimp; rw [a.2, b.2]; rfl⟩
    let negK (a : K) : K := ⟨negM a.val, by rw [hf_neg]; dsimp; rw [a.2]; rfl⟩
    let smulK (c : Int) (a : K) : K := ⟨smulM c a.val, by rw [hf_smul]; dsimp; rw [a.2]; simp⟩
    let fK (a : K) : Fin r → Int := fun i => f a.val ⟨i.val, by omega⟩
    obtain ⟨secK, hsecK0, hsecKadd, hsecKneg, hsecKsmul, hsecKf⟩ :=
      ih K zK addK negK smulK
        (fun a b c => Subtype.ext (hadd_assoc a.val b.val c.val))
        (fun a b => Subtype.ext (hadd_comm a.val b.val))
        (fun a => Subtype.ext (hadd_zero a.val))
        (fun a => Subtype.ext (hadd_neg a.val))
        (fun a => Subtype.ext (hsmul_zero a.val))
        (fun c d a => Subtype.ext (hsmul_add c d a.val))
        (fun c a b => Subtype.ext (hsmul_add_r c a.val b.val))
        (fun c a => Subtype.ext (hsmul_neg c a.val))
        (fun c d a => Subtype.ext (hsmul_mul c d a.val))
        fK
        (by funext i; exact congrFun hf_zero ⟨i.val, by omega⟩)
        (fun a b => by funext i; exact congrFun (hf_add a.val b.val) ⟨i.val, by omega⟩)
        (fun a => by funext i; exact congrFun (hf_neg a.val) ⟨i.val, by omega⟩)
        (fun c a => by funext i; exact congrFun (hf_smul c a.val) ⟨i.val, by omega⟩)
    by_cases hpos : ∃ n : Nat, n > 0 ∧ ∃ x : M, f x ⟨r, by omega⟩ = (n : Int)
    · -- Least positive value c₀ in the last coordinate of im(f)
      obtain ⟨c₀, hc₀_spec, hc₀_min⟩ := nat_least hpos
      have hc₀_pos : c₀ > 0 := hc₀_spec.1
      have hc₀_int_pos : (0 : Int) < (c₀ : Int) := by omega
      have hc₀_int_ne : (c₀ : Int) ≠ 0 := by omega
      let m₀ : M := Classical.choose hc₀_spec.2
      have hm₀ : f m₀ ⟨r, by omega⟩ = (c₀ : Int) := Classical.choose_spec hc₀_spec.2
      have hdiv : ∀ x : M, f x ⟨r, by omega⟩ % (c₀ : Int) = 0 := by
        intro x
        let q := f x ⟨r, by omega⟩ / (c₀ : Int)
        let rem := f x ⟨r, by omega⟩ % (c₀ : Int)
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ hc₀_int_ne
        have hrem_lt : rem < (c₀ : Int) := Int.emod_lt_of_pos _ hc₀_int_pos
        exact Classical.byContradiction fun hne => by
          have hrem_pos : rem.toNat > 0 := by omega
          have hrem_eq : (rem.toNat : Int) = rem := by omega
          let x' := addM x (negM (smulM q m₀))
          have hx' : f x' ⟨r, by omega⟩ = (rem.toNat : Int) := by
            dsimp only [x']; rw [hf_add, hf_neg, hf_smul]
            dsimp only; rw [hm₀, hrem_eq]
            have := Int.ediv_mul_add_emod (f x ⟨r, by omega⟩) (c₀ : Int)
            dsimp only [q, rem] at *; omega
          have hle := hc₀_min rem.toNat ⟨hrem_pos, x', hx'⟩
          omega
      let sec (y : Fin (r + 1) → Int) : M :=
        let q := y ⟨r, by omega⟩ / (c₀ : Int)
        let y' : Fin r → Int := fun i => y ⟨i.val, by omega⟩ - q * f m₀ ⟨i.val, by omega⟩
        addM (secK y').val (smulM q m₀)
      have hy'_mem : ∀ y, (∃ x, f x = y) →
          ∃ k : K, fK k = fun i => y ⟨i.val, by omega⟩ - (y ⟨r, by omega⟩ / (c₀ : Int)) * f m₀ ⟨i.val, by omega⟩ := by
        intro y ⟨x, hx⟩
        let q := y ⟨r, by omega⟩ / (c₀ : Int)
        have hd := hdiv x; rw [hx] at hd
        have hmul_q : (c₀ : Int) * q = y ⟨r, by omega⟩ := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)
        refine ⟨⟨addM x (negM (smulM q m₀)), ?_⟩, ?_⟩
        · rw [hf_add, hf_neg, hf_smul]; dsimp only; rw [hx, hm₀, Int.mul_comm q, hmul_q]; omega
        · funext i; dsimp only [fK]
          have h1 := congrFun (hf_add x (negM (smulM q m₀))) ⟨i.val, by omega⟩
          have h2 := congrFun (hf_neg (smulM q m₀)) ⟨i.val, by omega⟩
          have h3 := congrFun (hf_smul q m₀) ⟨i.val, by omega⟩
          have h4 := congrFun hx ⟨i.val, by omega⟩
          rw [h1, h2, h3, h4]; dsimp only [q]; omega
      have hq_add : ∀ y₁ y₂, (∃ x₁, f x₁ = y₁) → (∃ x₂, f x₂ = y₂) →
          (y₁ ⟨r, by omega⟩ + y₂ ⟨r, by omega⟩) / (c₀ : Int) =
          y₁ ⟨r, by omega⟩ / (c₀ : Int) + y₂ ⟨r, by omega⟩ / (c₀ : Int) := by
        intro y₁ y₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
        have d1 := hdiv x₁; rw [hx₁] at d1
        have d2 := hdiv x₂; rw [hx₂] at d2
        have h1 : y₁ ⟨r, by omega⟩ = (c₀ : Int) * (y₁ ⟨r, by omega⟩ / (c₀ : Int)) :=
          (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero d1)).symm
        have h2 : y₂ ⟨r, by omega⟩ = (c₀ : Int) * (y₂ ⟨r, by omega⟩ / (c₀ : Int)) :=
          (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero d2)).symm
        conv => lhs; rw [h1, h2, ← Int.mul_add]
        exact Int.mul_ediv_cancel_left _ hc₀_int_ne
      have hq_neg : ∀ y, (∃ x, f x = y) →
          (-y ⟨r, by omega⟩) / (c₀ : Int) = -(y ⟨r, by omega⟩ / (c₀ : Int)) := by
        intro y ⟨x, hx⟩
        have d1 := hdiv x; rw [hx] at d1
        have h1 : y ⟨r, by omega⟩ = (c₀ : Int) * (y ⟨r, by omega⟩ / (c₀ : Int)) :=
          (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero d1)).symm
        conv => lhs; rw [h1, ← Int.mul_neg]
        exact Int.mul_ediv_cancel_left _ hc₀_int_ne
      have hq_smul : ∀ c y, (∃ x, f x = y) →
          (c * y ⟨r, by omega⟩) / (c₀ : Int) = c * (y ⟨r, by omega⟩ / (c₀ : Int)) := by
        intro c y ⟨x, hx⟩
        have d1 := hdiv x; rw [hx] at d1
        have h1 : y ⟨r, by omega⟩ = (c₀ : Int) * (y ⟨r, by omega⟩ / (c₀ : Int)) :=
          (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero d1)).symm
        have h2 : c * y ⟨r, by omega⟩ = (c₀ : Int) * (c * (y ⟨r, by omega⟩ / (c₀ : Int))) := by
          rw [h1]; grind
        rw [h2, Int.mul_ediv_cancel_left _ hc₀_int_ne]
      refine ⟨sec, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [sec]
        have h0 : (0 : Int) / (c₀ : Int) = 0 := Int.zero_ediv _
        rw [h0]
        have hz' : (fun i : Fin r => (0 : Int) - 0 * f m₀ ⟨i.val, by omega⟩) = fun _ => 0 := by
          funext _; simp
        rw [hz', hsecK0]; dsimp only [zK]; rw [hsmul_zero, hadd_zero]
      · intro y₁ y₂ h1 h2
        dsimp only [sec]
        rw [hq_add y₁ y₂ h1 h2, hsmul_add]
        have hsub : (fun i : Fin r =>
            y₁ ⟨i.val, by omega⟩ + y₂ ⟨i.val, by omega⟩ -
            (y₁ ⟨r, by omega⟩ / (c₀ : Int) + y₂ ⟨r, by omega⟩ / (c₀ : Int)) * f m₀ ⟨i.val, by omega⟩) =
          (fun i : Fin r =>
            (y₁ ⟨i.val, by omega⟩ - y₁ ⟨r, by omega⟩ / (c₀ : Int) * f m₀ ⟨i.val, by omega⟩) +
            (y₂ ⟨i.val, by omega⟩ - y₂ ⟨r, by omega⟩ / (c₀ : Int) * f m₀ ⟨i.val, by omega⟩)) := by
          funext i; grind
        rw [hsub, hsecKadd _ _ (hy'_mem y₁ h1) (hy'_mem y₂ h2)]
        dsimp only [addK]
        have hswap4 : ∀ a b c d : M, addM (addM a b) (addM c d) = addM (addM a c) (addM b d) := by
          intro a b c d
          rw [hadd_assoc, ← hadd_assoc b c d, hadd_comm b c, hadd_assoc c b d, ← hadd_assoc]
        exact hswap4 _ _ _ _
      · intro y hy
        dsimp only [sec]
        rw [hq_neg y hy, hsmul_neg]
        have hsub : (fun i : Fin r =>
            -y ⟨i.val, by omega⟩ - -(y ⟨r, by omega⟩ / (c₀ : Int)) * f m₀ ⟨i.val, by omega⟩) =
          (fun i : Fin r => -(y ⟨i.val, by omega⟩ - y ⟨r, by omega⟩ / (c₀ : Int) * f m₀ ⟨i.val, by omega⟩)) := by
          funext i; grind
        rw [hsub, hsecKneg _ (hy'_mem y hy)]
        dsimp only [negK]
        have hneg_add : ∀ a b : M, negM (addM a b) = addM (negM a) (negM b) := by
          intro a b
          have h1 : addM (negM (addM a b)) (addM a b) = zM := hadd_neg _
          have h2 : addM (addM (negM a) (negM b)) (addM a b) = zM := by
            rw [hadd_assoc, ← hadd_assoc (negM b) a b, hadd_comm (negM b) a,
                hadd_assoc, hadd_neg, hadd_comm a zM, hadd_zero, hadd_neg]
          have h3 := congrArg (fun t => addM t (negM (addM a b))) h2
          rw [hadd_zero, hadd_assoc, hadd_comm (addM a b), h1, hadd_comm _ zM, hadd_zero] at h3
          exact h3.symm
        rw [hneg_add]
      · intro c y hy
        dsimp only [sec]
        rw [hq_smul c y hy, hsmul_mul]
        have hsub : (fun i : Fin r =>
            c * y ⟨i.val, by omega⟩ - c * (y ⟨r, by omega⟩ / (c₀ : Int)) * f m₀ ⟨i.val, by omega⟩) =
          (fun i : Fin r => c * (y ⟨i.val, by omega⟩ - y ⟨r, by omega⟩ / (c₀ : Int) * f m₀ ⟨i.val, by omega⟩)) := by
          funext i; grind
        rw [hsub, hsecKsmul c _ (hy'_mem y hy)]
        dsimp only [smulK]
        rw [hsmul_add_r]
      · intro y hy
        dsimp only [sec]
        rw [hf_add, hf_smul]
        have hk := hsecKf (fun i => y ⟨i.val, by omega⟩ - (y ⟨r, by omega⟩ / (c₀ : Int)) * f m₀ ⟨i.val, by omega⟩) (hy'_mem y hy)
        obtain ⟨x, hx⟩ := hy
        have hd := hdiv x; rw [hx] at hd
        have hmul_q : (c₀ : Int) * (y ⟨r, by omega⟩ / (c₀ : Int)) = y ⟨r, by omega⟩ :=
          Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)
        funext i
        by_cases hir : i.val < r
        · have hi := congrFun hk ⟨i.val, hir⟩
          dsimp only [fK] at hi
          have heq : (⟨i.val, by omega⟩ : Fin (r + 1)) = i := Fin.ext rfl
          rw [heq] at hi
          dsimp only; rw [hi]; omega
        · have heq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; omega)
          subst heq
          dsimp only
          rw [(secK _).2, hm₀, Int.mul_comm _ (c₀ : Int), hmul_q]
          omega
    · -- Last coordinate of im(f) is identically 0
      have hlast0 : ∀ x : M, f x ⟨r, by omega⟩ = 0 := by
        intro x
        exact Classical.byContradiction fun hne => by
          by_cases hgt : f x ⟨r, by omega⟩ > 0
          · exact hpos ⟨(f x ⟨r, by omega⟩).toNat, by omega, x, by omega⟩
          · refine hpos ⟨(-f x ⟨r, by omega⟩).toNat, by omega, negM x, ?_⟩
            rw [hf_neg]; dsimp only; omega
      let sec (y : Fin (r + 1) → Int) : M := (secK (fun i => y ⟨i.val, by omega⟩)).val
      have hy_mem : ∀ y, (∃ x, f x = y) → ∃ k : K, fK k = fun i => y ⟨i.val, by omega⟩ := by
        intro y ⟨x, hx⟩
        exact ⟨⟨x, hlast0 x⟩, funext fun i => by dsimp [fK]; rw [hx]⟩
      refine ⟨sec, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [sec]; rw [hsecK0]
      · intro y₁ y₂ h1 h2; dsimp only [sec]
        rw [hsecKadd _ _ (hy_mem y₁ h1) (hy_mem y₂ h2)]
      · intro y hy; dsimp only [sec]
        rw [hsecKneg _ (hy_mem y hy)]
      · intro c y hy; dsimp only [sec]
        rw [hsecKsmul c _ (hy_mem y hy)]
      · intro y hy
        have hk := hsecKf (fun i => y ⟨i.val, by omega⟩) (hy_mem y hy)
        obtain ⟨x, hx⟩ := hy
        funext i
        by_cases hir : i.val < r
        · have hi := congrFun hk ⟨i.val, hir⟩
          dsimp only [fK] at hi
          have heq : (⟨i.val, by omega⟩ : Fin (r + 1)) = i := Fin.ext rfl
          rw [heq] at hi; exact hi
        · have heq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; omega)
          subst heq
          rw [hlast0, ← hx, hlast0]

private theorem dgAlg_collapse :
    ∃ (S : DGAlgData) (ι : DGAlgMap S (cochainDGAlgData classifyingA5)),
      IsDGAlg S ∧
      IsDGAlgHom S (cochainDGAlgData classifyingA5) ι ∧
      IsQuasiIso S (cochainDGAlgData classifyingA5) ι ∧
      ∀ g₁ g₁inv hg₁ hg₁inv hl₁ hr₁ g₂ g₂inv hg₂ hg₂inv hl₂ hr₂ (n : Nat) (x : S.carrier n),
        S.valid n x →
        compDGAlgMap (cochainDGAlgMap (loopMap g₁ g₁inv hg₁ hg₁inv hl₁ hr₁)) ι n x =
        compDGAlgMap (cochainDGAlgMap (loopMap g₂ g₂inv hg₂ hg₂inv hl₂ hr₂)) ι n x := by
  -- Encode BA5Simplex 3 into Fin (60 * 60 * 60) via the 3 adjacent edge labels in a5List
  let idxOf (g : Fin 5 → Fin 5) : Fin 60 :=
    ⟨(a5List.findIdx (fun x => decide (fn5ToTuple x = fn5ToTuple g))) % 60, Nat.mod_lt _ (by omega)⟩
  have hidx_inj : ∀ g₁ g₂, IsA5 g₁ → IsA5 g₂ → idxOf g₁ = idxOf g₂ → g₁ = g₂ := by
    intro g₁ g₂ hg₁ hg₂ heq
    have hfind : ∀ (L : List (Fin 5 → Fin 5)) (g : Fin 5 → Fin 5) (hg : g ∈ L),
        L.findIdx (fun x => decide (fn5ToTuple x = fn5ToTuple g)) < L.length ∧
        L[L.findIdx (fun x => decide (fn5ToTuple x = fn5ToTuple g))]'(by
          have : L.findIdx (fun x => decide (fn5ToTuple x = fn5ToTuple g)) < L.length := by
            apply List.findIdx_lt_length_of_exists
            exact ⟨g, hg, by simp⟩
          exact this) = g := by
      intro L g hg
      have hlt : L.findIdx (fun x => decide (fn5ToTuple x = fn5ToTuple g)) < L.length :=
        List.findIdx_lt_length_of_exists ⟨g, hg, by simp⟩
      refine ⟨hlt, ?_⟩
      have hsat := List.findIdx_getElem (w := hlt)
      have ht := of_decide_eq_true hsat
      calc L[L.findIdx (fun x => decide (fn5ToTuple x = fn5ToTuple g))]'hlt
          = tupleToFn5 (fn5ToTuple (L[L.findIdx (fun x => decide (fn5ToTuple x = fn5ToTuple g))]'hlt)) :=
              (tupleToFn5_fn5ToTuple _).symm
        _ = tupleToFn5 (fn5ToTuple g) := congrArg tupleToFn5 ht
        _ = g := tupleToFn5_fn5ToTuple g
    have h1 := hfind a5List g₁ ((mem_a5List_iff g₁).mpr hg₁)
    have h2 := hfind a5List g₂ ((mem_a5List_iff g₂).mpr hg₂)
    have hlen := a5List_length
    have hv := congrArg Fin.val heq
    dsimp only [idxOf] at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    have hget : a5List[a5List.findIdx (fun x => decide (fn5ToTuple x = fn5ToTuple g₁))]'(h1.1) =
        a5List[a5List.findIdx (fun x => decide (fn5ToTuple x = fn5ToTuple g₂))]'(h2.1) := by
      simp [hv]
    rw [h1.2, h2.2] at hget
    exact hget
  let encode3 (σ : BA5Simplex 3) : Fin (60 * 60 * 60) :=
    let a := (idxOf (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩)).val
    let b := (idxOf (σ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩)).val
    let c := (idxOf (σ.cocycle ⟨2, by omega⟩ ⟨3, by omega⟩)).val
    ⟨a * 3600 + b * 60 + c, by
      have ha := (idxOf (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩)).isLt
      have hb := (idxOf (σ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩)).isLt
      have hc := (idxOf (σ.cocycle ⟨2, by omega⟩ ⟨3, by omega⟩)).isLt
      omega⟩
  have henc3_inj : ∀ σ τ : BA5Simplex 3, encode3 σ = encode3 τ → σ = τ := by
    intro σ τ h
    have hv := congrArg Fin.val h
    dsimp only [encode3] at hv
    have hbase60 : ∀ a1 b1 c1 a2 b2 c2 : Nat,
        a1 < 60 → b1 < 60 → c1 < 60 → a2 < 60 → b2 < 60 → c2 < 60 →
        a1 * 3600 + b1 * 60 + c1 = a2 * 3600 + b2 * 60 + c2 →
        a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by omega
    obtain ⟨r0, r1, r2⟩ := hbase60 _ _ _ _ _ _
      (idxOf (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩)).isLt
      (idxOf (σ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩)).isLt
      (idxOf (σ.cocycle ⟨2, by omega⟩ ⟨3, by omega⟩)).isLt
      (idxOf (τ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩)).isLt
      (idxOf (τ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩)).isLt
      (idxOf (τ.cocycle ⟨2, by omega⟩ ⟨3, by omega⟩)).isLt hv
    have e0 := hidx_inj _ _ (σ.mem _ _) (τ.mem _ _) (Fin.ext r0)
    have e1 := hidx_inj _ _ (σ.mem _ _) (τ.mem _ _) (Fin.ext r1)
    have e2 := hidx_inj _ _ (σ.mem _ _) (τ.mem _ _) (Fin.ext r2)
    apply ba5_simplex_ext
    intro i
    match i with
    | ⟨0, _⟩ => exact e0
    | ⟨1, _⟩ => exact e1
    | ⟨2, _⟩ => exact e2
  -- Map N²(BA₅) → (Fin (60*60*60) → Int) via coboundary 2 composed with encode3⁻¹
  let M2 := { c : classifyingA5.obj 2 → Int // IsNormCochain classifyingA5 2 c }
  let zM2 : M2 := ⟨fun _ => 0, fun _ _ => rfl⟩
  let addM2 (a b : M2) : M2 := ⟨fun σ => a.1 σ + b.1 σ, fun σ h => by dsimp only; rw [a.2 σ h, b.2 σ h]; rfl⟩
  let negM2 (a : M2) : M2 := ⟨fun σ => -a.1 σ, fun σ h => by dsimp only; rw [a.2 σ h]; rfl⟩
  let smulM2 (k : Int) (a : M2) : M2 := ⟨fun σ => k * a.1 σ, fun σ h => by dsimp only; rw [a.2 σ h]; simp⟩
  let fM2 (a : M2) : Fin (60 * 60 * 60) → Int := fun idx =>
    haveI : Decidable (∃ σ : BA5Simplex 3, encode3 σ = idx) := Classical.propDecidable _
    if h : ∃ σ : BA5Simplex 3, encode3 σ = idx then
      coboundary classifyingA5 2 a.1 (Classical.choose h)
    else 0
  have hfM2_eval : ∀ (a : M2) (σ : BA5Simplex 3),
      fM2 a (encode3 σ) = coboundary classifyingA5 2 a.1 σ := by
    intro a σ
    dsimp only [fM2]
    have hex : ∃ τ : BA5Simplex 3, encode3 τ = encode3 σ := ⟨σ, rfl⟩
    rw [dif_pos hex]
    congr 1; exact henc3_inj _ σ (Classical.choose_spec hex)
  have hfM2_eq_iff : ∀ a b : M2, fM2 a = fM2 b ↔ coboundary classifyingA5 2 a.1 = coboundary classifyingA5 2 b.1 := by
    intro a b
    constructor
    · intro h; funext (σ : BA5Simplex 3); have := congrFun h (encode3 σ); rw [hfM2_eval a σ, hfM2_eval b σ] at this; exact this
    · intro h; funext idx; dsimp only [fM2]
      by_cases hex : ∃ σ : BA5Simplex 3, encode3 σ = idx
      · rw [dif_pos hex, dif_pos hex, h]
      · rw [dif_neg hex, dif_neg hex]
  have hDGA := isDGAlg_cochain isSSet_classifyingA5
  obtain ⟨sec, hsec0, hsec_add, hsec_neg, hsec_smul, hsec_f⟩ :=
    free_fin_split (60 * 60 * 60) M2 zM2 addM2 negM2 smulM2
      (fun a b c => Subtype.ext (funext fun σ => Int.add_assoc _ _ _))
      (fun a b => Subtype.ext (funext fun σ => Int.add_comm _ _))
      (fun a => Subtype.ext (funext fun σ => Int.zero_add _))
      (fun a => Subtype.ext (funext fun σ => Int.add_left_neg _))
      (fun a => Subtype.ext (funext fun σ => Int.zero_mul _))
      (fun c d a => Subtype.ext (funext fun σ => Int.add_mul _ _ _))
      (fun c a b => Subtype.ext (funext fun σ => Int.mul_add _ _ _))
      (fun c a => Subtype.ext (funext fun σ => Int.neg_mul _ _))
      (fun c d a => Subtype.ext (funext fun σ => Int.mul_assoc _ _ _))
      fM2
      (by funext idx; dsimp only [fM2]; split
          · dsimp only [zM2, coboundary]; rw [← finSum_zero 4]; apply finSum_congr; intro _; exact Int.mul_zero _
          · rfl)
      (fun a b => by
        funext idx; dsimp only [fM2]; split
        · dsimp only [addM2, coboundary]; rw [← finSum_add]; apply finSum_congr; intro _; exact Int.mul_add _ _ _
        · rfl)
      (fun a => by
        funext idx; dsimp only [fM2]; split
        · dsimp only [negM2, coboundary]
          have : ∀ k (g : Fin k → Int), finSum k (fun i => -g i) = -finSum k g := by
            intro k g; induction k with
            | zero => rfl
            | succ r ih => simp only [finSum]; rw [ih]; omega
          rw [← this]; apply finSum_congr; intro _; grind
        · rfl)
      (fun c a => by
        funext idx; dsimp only [fM2]; split
        · dsimp only [smulM2, coboundary]; rw [← finSum_mul_left]; apply finSum_congr; intro _; grind
        · simp)
  -- Sub-dg-algebra S ⊂ cochainDGAlgData classifyingA5
  let Svalid : (n : Nat) → (classifyingA5.obj n → Int) → Prop
    | 0, x => ∃ k : Int, x = fun _ => k
    | 1, x => x = fun _ => 0
    | 2, x => ∃ y, (∃ a : M2, fM2 a = y) ∧ (sec y).1 = x
    | n + 3, x => IsNormCochain classifyingA5 (n + 3) x
  have hS_sub : ∀ n x, Svalid n x → IsNormCochain classifyingA5 n x := by
    intro n x hx
    match n with
    | 0 => intro _ h; exact False.elim h
    | 1 => rw [hx]; intro _ _; rfl
    | 2 => obtain ⟨y, _, rfl⟩ := hx; exact (sec y).2
    | n + 3 => exact hx
  let A := cochainDGAlgData classifyingA5
  let S : DGAlgData :=
    { carrier := A.carrier
      valid := Svalid
      zero := A.zero
      add := A.add
      neg := A.neg
      smul := A.smul
      d := A.d
      one := A.one
      mul := A.mul }
  let ι : DGAlgMap S A := fun _ x => x
  have hS_zero : ∀ n, S.valid n (S.zero n) := by
    intro n
    match n with
    | 0 => exact ⟨0, rfl⟩
    | 1 => rfl
    | 2 =>
      refine ⟨fun _ => 0, ⟨zM2, ?_⟩, by rw [hsec0]; rfl⟩
      funext idx; dsimp only [fM2]; split
      · dsimp only [zM2, coboundary]; rw [← finSum_zero 4]; apply finSum_congr; intro _; exact Int.mul_zero _
      · rfl
    | n + 3 => intro _ _; rfl
  have hS_one : S.valid 0 S.one := ⟨1, rfl⟩
  have hS_add : ∀ n x y, S.valid n x → S.valid n y → S.valid n (S.add n x y) := by
    intro n x y hx hy
    rcases n with _ | _ | _ | n
    · obtain ⟨k1, rfl⟩ := hx; obtain ⟨k2, rfl⟩ := hy; exact ⟨k1 + k2, rfl⟩
    · rw [hx, hy]; funext _; rfl
    ·
      obtain ⟨y1, hy1, rfl⟩ := hx
      obtain ⟨y2, hy2, rfl⟩ := hy
      obtain ⟨a1, ha1⟩ := hy1
      obtain ⟨a2, ha2⟩ := hy2
      refine ⟨fun i => y1 i + y2 i, ⟨addM2 a1 a2, ?_⟩, ?_⟩
      · funext idx; dsimp only [fM2]; split
        · rw [← ha1, ← ha2]
          dsimp only [fM2, addM2, coboundary]
          split
          · rw [← finSum_add]; apply finSum_congr; intro _; exact Int.mul_add _ _ _
          · contradiction
        · rw [← ha1, ← ha2]; dsimp only [fM2]; split
          · contradiction
          · rfl
      · have := hsec_add y1 y2 ⟨a1, ha1⟩ ⟨a2, ha2⟩
        rw [this]; rfl
    · exact hDGA.2.2.1 (n + 3) x y hx hy
  have hS_neg : ∀ n x, S.valid n x → S.valid n (S.neg n x) := by
    intro n x hx
    rcases n with _ | _ | _ | n
    · obtain ⟨k, rfl⟩ := hx; exact ⟨-k, rfl⟩
    · rw [hx]; funext _; rfl
    ·
      obtain ⟨y1, ⟨a1, ha1⟩, rfl⟩ := hx
      refine ⟨fun i => -y1 i, ⟨negM2 a1, ?_⟩, ?_⟩
      · funext idx; dsimp only [fM2]; split
        · rw [← ha1]; dsimp only [fM2, negM2, coboundary]; split
          · have : ∀ k (g : Fin k → Int), finSum k (fun i => -g i) = -finSum k g := by
              intro k g; induction k with
              | zero => rfl
              | succ r ih => simp only [finSum]; rw [ih]; omega
            rw [← this]; apply finSum_congr; intro _; grind
          · contradiction
        · rw [← ha1]; dsimp only [fM2]; split
          · contradiction
          · rfl
      · rw [hsec_neg y1 ⟨a1, ha1⟩]; rfl
    · exact hDGA.2.2.2.1 (n + 3) x hx
  have hS_smul : ∀ n c x, S.valid n x → S.valid n (S.smul n c x) := by
    intro n c x hx
    rcases n with _ | _ | _ | n
    · obtain ⟨k, rfl⟩ := hx; exact ⟨c * k, rfl⟩
    · rw [hx]; funext _; simp [S, A, cochainDGAlgData]
    ·
      obtain ⟨y1, ⟨a1, ha1⟩, rfl⟩ := hx
      refine ⟨fun i => c * y1 i, ⟨smulM2 c a1, ?_⟩, ?_⟩
      · funext idx; dsimp only [fM2]; split
        · rw [← ha1]; dsimp only [fM2, smulM2, coboundary]; split
          · rw [← finSum_mul_left]; apply finSum_congr; intro _; grind
          · contradiction
        · rw [← ha1]; dsimp only [fM2]; split
          · contradiction
          · simp
      · rw [hsec_smul c y1 ⟨a1, ha1⟩]; rfl
    · exact hDGA.2.2.2.2.1 (n + 3) c x hx
  have hS_d : ∀ n x, S.valid n x → S.valid (n + 1) (S.d n x) := by
    intro n x hx
    rcases n with _ | _ | _ | n
    · obtain ⟨k, rfl⟩ := hx
      funext σ; change 0 + 1 * k + -1 * k = 0; omega
    · rw [hx]
      have h0 : S.d 1 (fun _ => 0) = S.zero 2 := by
        funext σ; dsimp only [S, A, cochainDGAlgData, coboundary, finSum, altSign]; decide
      rw [h0]; exact hS_zero 2
    · exact hDGA.2.2.2.2.2.1 2 x (hS_sub 2 x hx)
    · exact hDGA.2.2.2.2.2.1 (n + 3) x hx
  have hS_mul : ∀ p q x y, S.valid p x → S.valid q y → S.valid (p + q) (S.mul p q x y) := by
    intro p q x y hx hy
    rcases p with _ | _ | p
    · obtain ⟨k, rfl⟩ := hx
      have heq : S.mul 0 q (fun _ => k) y = S.smul (0 + q) k (cast (by congr 1; omega) y) := by
        have h1 := hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q y (hS_sub q y hy)
        funext σ
        have h1' := congrFun h1 σ
        dsimp only [A, cochainDGAlgData, cup] at h1'
        rw [Int.one_mul] at h1'
        dsimp only [S, A, cochainDGAlgData, cup]
        rw [h1']
      rw [heq]
      have hvalid_cast : S.valid (0 + q) (cast (by congr 1; omega) y) := by
        have aux : ∀ (q' : Nat) (hq : q' = q) (z : S.carrier q), S.valid q z →
            S.valid q' (cast (congrArg S.carrier hq.symm) z) := by
          intro q' hq; subst hq; intro z hz; exact hz
        exact aux (0 + q) (Nat.zero_add q) y hy
      exact hS_smul (0 + q) k _ hvalid_cast
    · rw [hx]
      have h0 : S.mul 1 q (fun _ => 0) y = S.zero (1 + q) := by
        funext σ; dsimp only [S, A, cochainDGAlgData, cup]; simp
      rw [h0]; exact hS_zero (1 + q)
    · rcases q with _ | _ | q
      · obtain ⟨k, rfl⟩ := hy
        have heq : S.mul (p + 2) 0 x (fun _ => k) = S.smul (p + 2) k x := by
          have h1 := hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (p + 2) x (hS_sub (p + 2) x hx)
          funext σ
          have h1' := congrFun h1 σ
          dsimp only [A, cochainDGAlgData, cup] at h1'
          rw [Int.mul_one] at h1'
          dsimp only [S, A, cochainDGAlgData, cup]
          rw [h1', Int.mul_comm]
        rw [heq]; exact hS_smul (p + 2) k x hx
      · rw [hy]
        have h0 : S.mul (p + 2) 1 x (fun _ => 0) = S.zero (p + 2 + 1) := by
          funext σ; dsimp only [S, A, cochainDGAlgData, cup]; simp
        rw [h0]; exact hS_zero (p + 2 + 1)
      · have hnorm := hDGA.2.2.2.2.2.2.1 (p + 2) (q + 2) x y (hS_sub _ x hx) (hS_sub _ y hy)
        have hvalid_ge3 : ∀ (m : Nat), m ≥ 3 → ∀ z, IsNormCochain classifyingA5 m z → S.valid m z := by
          intro m hm z hz
          rcases m with _ | _ | _ | r
          · omega
          · omega
          · omega
          · exact hz
        exact hvalid_ge3 (p + 2 + (q + 2)) (by omega) _ hnorm
  have hS_dga : IsDGAlg S := by
    refine ⟨hS_zero, hS_one, hS_add, hS_neg, hS_smul, hS_d, hS_mul,
      fun n x y z hx hy hz => hDGA.2.2.2.2.2.2.2.1 n x y z (hS_sub _ _ hx) (hS_sub _ _ hy) (hS_sub _ _ hz),
      fun n x y hx hy => hDGA.2.2.2.2.2.2.2.2.1 n x y (hS_sub _ _ hx) (hS_sub _ _ hy),
      fun n x hx => hDGA.2.2.2.2.2.2.2.2.2.1 n x (hS_sub _ _ hx),
      fun n x hx => hDGA.2.2.2.2.2.2.2.2.2.2.1 n x (hS_sub _ _ hx),
      fun n x hx => hDGA.2.2.2.2.2.2.2.2.2.2.2.1 n x (hS_sub _ _ hx),
      fun n a b x hx => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.1 n a b x (hS_sub _ _ hx),
      fun n a x y hx hy => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n a x y (hS_sub _ _ hx) (hS_sub _ _ hy),
      fun n a b x hx => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n a b x (hS_sub _ _ hx),
      fun n x y hx hy => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n x y (hS_sub _ _ hx) (hS_sub _ _ hy),
      fun n c x hx => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n c x (hS_sub _ _ hx),
      fun n x hx => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n x (hS_sub _ _ hx),
      hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun p q x y z hx hy hz => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p q x y z (hS_sub _ _ hx) (hS_sub _ _ hy) (hS_sub _ _ hz),
      fun p q x y z hx hy hz => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p q x y z (hS_sub _ _ hx) (hS_sub _ _ hy) (hS_sub _ _ hz),
      fun p x hx => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p x (hS_sub _ _ hx),
      fun p x hx => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p x (hS_sub _ _ hx),
      fun p q r x y z hx hy hz => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p q r x y z (hS_sub _ _ hx) (hS_sub _ _ hy) (hS_sub _ _ hz),
      fun p q x y hx hy => hDGA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p q x y (hS_sub _ _ hx) (hS_sub _ _ hy)⟩
  have hS_hom : IsDGAlgHom S A ι :=
    ⟨hS_sub, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
  have hS_qiso : IsQuasiIso S A ι := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x _ _ hfx; exact hfx
    · intro y hy hdy
      obtain ⟨k, rfl⟩ := ba5_H0 y hy hdy
      exact ⟨fun _ => k, ⟨k, rfl⟩, hdy, rfl⟩
    · intro n x hx hdx ⟨y, hy, hdy⟩
      rcases n with _ | _ | _ | n
      · rw [hx]
        exact ⟨S.zero 0, hS_zero 0, by funext σ; dsimp [S, A, cochainDGAlgData, coboundary, finSum, altSign]⟩
      · obtain ⟨y₀, hy₀, rfl⟩ := hx
        have hf0 : fM2 (sec y₀) = fun _ => 0 := by
          funext idx; dsimp only [fM2]; split
          · exact congrFun hdx _
          · rfl
        have hy₀_eq : y₀ = fun _ => 0 := (hsec_f y₀ hy₀).symm.trans hf0
        rw [hy₀_eq, hsec0]
        exact ⟨S.zero 1, hS_zero 1, by funext σ; dsimp [S, A, cochainDGAlgData, coboundary, finSum, altSign]⟩
      · let yM : M2 := ⟨y, hy⟩
        refine ⟨(sec (fM2 yM)).1, ⟨fM2 yM, ⟨yM, rfl⟩, rfl⟩, ?_⟩
        have hfeq : fM2 (sec (fM2 yM)) = fM2 yM := hsec_f (fM2 yM) ⟨yM, rfl⟩
        have hdeq := (hfM2_eq_iff (sec (fM2 yM)) yM).mp hfeq
        exact hdeq.trans hdy
      · exact ⟨y, hy, hdy⟩
    · intro n y hy hdy
      match n with
      | 0 =>
        obtain ⟨b, hb, hdb⟩ := ba5_H1 y hy hdy
        refine ⟨S.zero 1, b, hS_zero 1, hb, ?_, ?_⟩
        · funext σ; dsimp [S, A, cochainDGAlgData, coboundary, finSum, altSign]
        · funext σ; dsimp only [ι, S, A, cochainDGAlgData]; rw [hdb]; omega
      | 1 =>
        obtain ⟨b, hb, hdb⟩ := ba5_H2 y hy hdy
        refine ⟨S.zero 2, b, hS_zero 2, hb, ?_, ?_⟩
        · funext σ; dsimp [S, A, cochainDGAlgData, coboundary, finSum, altSign]; decide
        · funext σ; dsimp only [ι, S, A, cochainDGAlgData]; rw [hdb]; omega
      | n + 2 =>
        refine ⟨y, A.zero (n + 2), hy, hDGA.1 (n + 2), hdy, ?_⟩
        have h0 : A.d (n + 2) (A.zero (n + 2)) = A.zero (n + 3) := by
          funext σ; dsimp only [A, cochainDGAlgData, coboundary]
          calc finSum (n + 4) (fun i => altSign i.val * (0 : Int))
              = finSum (n + 4) (fun _ => 0) := finSum_congr (fun _ => Int.mul_zero _)
            _ = 0 := finSum_zero (n + 4)
        rw [h0]; funext σ; dsimp [ι, A, cochainDGAlgData]; omega
  refine ⟨S, ι, hS_dga, hS_hom, hS_qiso, ?_⟩
  intro g₁ g₁inv hg₁ hg₁inv hl₁ hr₁ g₂ g₂inv hg₂ hg₂inv hl₂ hr₂ n x hx
  rcases n with _ | _ | n
  · obtain ⟨k, rfl⟩ := hx
    rfl
  · rw [hx]; rfl
  · have hnorm := hS_sub (n + 1 + 1) x hx
    have h1 := (isDGAlgHom_cochainMap (isSSetMap_loopMap g₁ g₁inv hg₁ hg₁inv hl₁ hr₁)).1 (n + 1 + 1) x hnorm
    have h2 := (isDGAlgHom_cochainMap (isSSetMap_loopMap g₂ g₂inv hg₂ hg₂inv hl₂ hr₂)).1 (n + 1 + 1) x hnorm
    change cochainDGAlgMap (loopMap g₁ g₁inv hg₁ hg₁inv hl₁ hr₁) (n + 1 + 1) x =
      cochainDGAlgMap (loopMap g₂ g₂inv hg₂ hg₂inv hl₂ hr₂) (n + 1 + 1) x
    rw [circle_norm_zero_ge2 (n + 1 + 1) (by omega) _ h1,
        circle_norm_zero_ge2 (n + 1 + 1) (by omega) _ h2]

-- ============================================================================
-- Section 5: General E_∞-operadic collapse on cellular replacements
-- ============================================================================

private theorem evalCellular_valid {O : OperadSig} {Gen : (n : Nat) → n ≥ 2 → Type}
    (A : OperadAlg O) (hA : IsDGAlg A.base)
    (valGen : ∀ n (hn : n ≥ 2), Gen n hn → A.base.carrier n)
    (hgen : ∀ n hn g, A.base.valid n (valGen n hn g)) :
    ∀ {n : Nat} (e : CellularExpr O Gen n), A.base.valid n (evalCellular A valGen e)
  | _, .zero n => hA.1 n
  | _, .one => hA.2.1
  | _, .gen n hn g => hgen n hn g
  | _, .add n e₁ e₂ =>
    hA.2.2.1 n _ _ (evalCellular_valid A hA valGen hgen e₁) (evalCellular_valid A hA valGen hgen e₂)
  | _, .neg n e =>
    hA.2.2.2.1 n _ (evalCellular_valid A hA valGen hgen e)
  | _, .smul n c e =>
    hA.2.2.2.2.1 n c _ (evalCellular_valid A hA valGen hgen e)
  | _, .diff n e =>
    hA.2.2.2.2.2.1 n _ (evalCellular_valid A hA valGen hgen e)
  | _, .applyOp _ _ op degs args =>
    A.act_valid op degs _ (fun i => evalCellular_valid A hA valGen hgen (args i))

private theorem operad_cellular_collapse (O : OperadSig) (B : OperadAlg O)
    (hB : B.base = cochainDGAlgData circleSSet)
    (Gen : (n : Nat) → n ≥ 2 → Type) (A : OperadAlg O)
    (valGen : ∀ n (hn : n ≥ 2), Gen n hn → A.base.carrier n)
    (hA : IsDGAlg A.base)
    (hgen : ∀ n hn g, A.base.valid n (valGen n hn g))
    (hcell : ∀ n (x : A.base.carrier n), A.base.valid n x →
      ∃ e : CellularExpr O Gen n, evalCellular A valGen e = x)
    (φ ψ : OperadHom O A B) (n : Nat) (x : A.base.carrier n) (hx : A.base.valid n x) :
    φ.toFun n x = ψ.toFun n x := by
  have hBzero : ∀ m (hm : m ≥ 2) (y : B.base.carrier m), B.base.valid m y → y = B.base.zero m := by
    intro m hm y hy
    cases B with
    | mk base act av az =>
      dsimp only at hB hy ⊢
      subst hB
      exact circle_norm_zero_ge2 m hm y hy
  have aux : ∀ {m : Nat} (e : CellularExpr O Gen m),
      φ.toFun m (evalCellular A valGen e) = ψ.toFun m (evalCellular A valGen e) := by
    intro m e
    induction e with
    | zero k =>
      dsimp only [evalCellular]
      rw [φ.map_zero, ψ.map_zero]
    | one =>
      dsimp only [evalCellular]
      rw [φ.map_one, ψ.map_one]
    | gen k hk g =>
      dsimp only [evalCellular]
      have hv := hgen k hk g
      rw [hBzero k hk _ (φ.map_valid k _ hv), hBzero k hk _ (ψ.map_valid k _ hv)]
    | add k e₁ e₂ ih₁ ih₂ =>
      dsimp only [evalCellular]
      have v1 := evalCellular_valid A hA valGen hgen e₁
      have v2 := evalCellular_valid A hA valGen hgen e₂
      rw [φ.map_add k _ _ v1 v2, ψ.map_add k _ _ v1 v2, ih₁, ih₂]
    | neg k e ih =>
      dsimp only [evalCellular]
      have v := evalCellular_valid A hA valGen hgen e
      rw [φ.map_neg k _ v, ψ.map_neg k _ v, ih]
    | smul k c e ih =>
      dsimp only [evalCellular]
      have v := evalCellular_valid A hA valGen hgen e
      rw [φ.map_smul k c _ v, ψ.map_smul k c _ v, ih]
    | diff k e ih =>
      dsimp only [evalCellular]
      have v := evalCellular_valid A hA valGen hgen e
      rw [φ.map_d k _ v, ψ.map_d k _ v, ih]
    | applyOp k r op degs args ih =>
      dsimp only [evalCellular]
      have hv : ∀ i, A.base.valid (degs i) (evalCellular A valGen (args i)) :=
        fun i => evalCellular_valid A hA valGen hgen (args i)
      rw [φ.map_act op degs _ hv, ψ.map_act op degs _ hv]
      congr 1; funext i; exact ih i
  obtain ⟨e, rfl⟩ := hcell n x hx
  exact aux e

-- ============================================================================
-- Main Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_357176.main := by
  refine ⟨⟨isA5_id, fun _ _ => isA5_comp, fun _ => isA5_inv,
      ⟨a5List, a5List_length, a5List_nodup, mem_a5List_iff⟩⟩,
    a5_perfect,
    isSSet_classifyingA5,
    isSSet_circleSSet,
    isSSetMap_loopMap,
    loopMap_homotopic_iff,
    ⟨a5Reps, a5RepsInv, a5Reps_isA5, a5RepsInv_isA5, a5Reps_left_inv, a5Reps_right_inv,
      fun i j hij hrel =>
        a5Reps_not_conj i j hij ((loopMap_homotopic_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hrel)⟩,
    isDGAlg_cochain isSSet_classifyingA5,
    isDGAlg_cochain isSSet_circleSSet,
    fun g ginv hg hginv hl hr =>
      isDGAlgHom_cochainMap (isSSetMap_loopMap g ginv hg hginv hl hr),
    ba5_H0,
    ba5_H1,
    ba5_H2,
    circle_norm_zero_ge2,
    dgAlg_collapse,
    operad_cellular_collapse⟩
