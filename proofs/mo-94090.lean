import OMAStatements.S_mo_94090

namespace OMA.S_mo_94090

private theorem trigonal_general (g : ℕ) (hg : 2 ≤ g) (P : TrigonalProfile g) :
    branchCount P = 2 * g + 4 - P.t ∧
    hurwitzDim P = 2 * g + 1 - P.t ∧
    P.t ≤ g + 2 := by
  have hrh := P.riemann_hurwitz
  unfold hurwitzDim branchCount
  omega

private theorem genus4_codim :
    moduliDim 4 = 9 ∧
    (∀ t : ℕ, t ≤ 6 →
      ∃ P : TrigonalProfile 4, P.t = t ∧ hurwitzDim P = 9 - t) ∧
    (∀ P : TrigonalProfile 4, 1 ≤ P.t →
      hurwitzDim P ≤ 8 ∧
      (hurwitzDim P = 8 ↔ P.s = 10 ∧ P.t = 1) ∧
      (P.s = 10 ∧ P.t = 1 → moduliDim 4 - hurwitzDim P = 1)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    refine ⟨{ s := 12 - 2 * t, t := t, riemann_hurwitz := by omega }, rfl, ?_⟩
    change (12 - 2 * t) + t - 3 = 9 - t
    omega
  · intro P ht
    have hrh := P.riemann_hurwitz
    unfold hurwitzDim branchCount moduliDim
    refine ⟨by omega, ⟨fun h => by omega, fun ⟨hs, ht1⟩ => by omega⟩, fun ⟨hs, ht1⟩ => by omega⟩

private theorem gapCount8_expand (S : NumSemigroup8) :
    gapCount8 S =
      (if !S.mem 1 then 1 else 0) +
      (if !S.mem 2 then 1 else 0) +
      (if !S.mem 3 then 1 else 0) +
      (if !S.mem 4 then 1 else 0) +
      (if !S.mem 5 then 1 else 0) +
      (if !S.mem 6 then 1 else 0) +
      (if !S.mem 7 then 1 else 0) := by
  have h0 : S.mem 0 = true := S.zero_mem
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  unfold gapCount8
  rw [hr]
  simp only [List.countP_cons, List.countP_nil, h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem h0ThreeP_expand (S : NumSemigroup8) :
    h0ThreeP S =
      1 + (if S.mem 1 then 1 else 0) + (if S.mem 2 then 1 else 0) + (if S.mem 3 then 1 else 0) := by
  have h0 : S.mem 0 = true := S.zero_mem
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  unfold h0ThreeP
  rw [hr]
  simp only [List.countP_cons, List.countP_nil, h0, ↓reduceIte]
  omega

private theorem semigroup_mem_eq_of_lt8 (S T : NumSemigroup8)
    (h1 : S.mem 1 = T.mem 1) (h2 : S.mem 2 = T.mem 2) (h3 : S.mem 3 = T.mem 3)
    (h4 : S.mem 4 = T.mem 4) (h5 : S.mem 5 = T.mem 5) (h6 : S.mem 6 = T.mem 6)
    (h7 : S.mem 7 = T.mem 7) : ∀ n, S.mem n = T.mem n := by
  intro n
  match n with
  | 0 => rw [S.zero_mem, T.zero_mem]
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | n + 8 => rw [S.conductor (n + 8) (by omega), T.conductor (n + 8) (by omega)]

private theorem weierstrass_classification :
    (∀ S : NumSemigroup8, gapCount8 S = 4 →
      (h0ThreeP S = 2 ↔
        (∀ n, S.mem n = semigroup378.mem n) ∨
        (∀ n, S.mem n = semigroup35.mem n) ∨
        (∀ n, S.mem n = semigroup29.mem n))) ∧
    weierstrassWeight4 semigroup378 = 2 ∧
    weierstrassWeight4 semigroup35 = 4 ∧
    weierstrassWeight4 semigroup29 = 6 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro S hgap
  constructor
  · intro hh0
    have hgapE := gapCount8_expand S
    have hh0E := h0ThreeP_expand S
    rw [hgap] at hgapE
    rw [hh0] at hh0E
    have hm1 : S.mem 1 = false := by
      cases h1 : S.mem 1
      · rfl
      · have h2 : S.mem 2 = true := S.add_mem 1 1 h1 h1
        have h3 : S.mem 3 = true := S.add_mem 2 1 h2 h1
        have h4 : S.mem 4 = true := S.add_mem 3 1 h3 h1
        have h5 : S.mem 5 = true := S.add_mem 4 1 h4 h1
        have h6 : S.mem 6 = true := S.add_mem 5 1 h5 h1
        have h7 : S.mem 7 = true := S.add_mem 6 1 h6 h1
        simp only [h1, h2, h3, h4, h5, h6, h7, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgapE
        omega
    rw [hm1] at hh0E hgapE
    cases h2 : S.mem 2 <;> cases h3 : S.mem 3
    · simp only [h2, h3, Bool.false_eq_true, ↓reduceIte] at hh0E
      omega
    · have h6 : S.mem 6 = true := S.add_mem 3 3 h3 h3
      have h4 : S.mem 4 = false := by
        cases h4' : S.mem 4
        · rfl
        · have h7 : S.mem 7 = true := S.add_mem 3 4 h3 h4'
          cases h5' : S.mem 5 <;>
            simp only [h2, h3, h4', h5', h6, h7, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte] at hgapE <;> omega
      cases h5 : S.mem 5
      · have h7 : S.mem 7 = true := by
          cases h7' : S.mem 7
          · simp only [h2, h3, h4, h5, h6, h7', Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte] at hgapE
            omega
          · rfl
        left
        exact semigroup_mem_eq_of_lt8 S semigroup378 hm1 h2 h3 h4 h5 h6 h7
      · have h7 : S.mem 7 = false := by
          cases h7' : S.mem 7
          · rfl
          · simp only [h2, h3, h4, h5, h6, h7', Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte] at hgapE
            omega
        right; left
        exact semigroup_mem_eq_of_lt8 S semigroup35 hm1 h2 h3 h4 h5 h6 h7
    · have h4 : S.mem 4 = true := S.add_mem 2 2 h2 h2
      have h6 : S.mem 6 = true := S.add_mem 4 2 h4 h2
      have h5 : S.mem 5 = false := by
        cases h5' : S.mem 5
        · rfl
        · cases h7' : S.mem 7 <;>
            simp only [h2, h3, h4, h5', h6, h7', Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte] at hgapE <;> omega
      have h7 : S.mem 7 = false := by
        cases h7' : S.mem 7
        · rfl
        · simp only [h2, h3, h4, h5, h6, h7', Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte] at hgapE
          omega
      right; right
      exact semigroup_mem_eq_of_lt8 S semigroup29 hm1 h2 h3 h4 h5 h6 h7
    · simp only [h2, h3, Bool.false_eq_true, ↓reduceIte] at hh0E
      omega
  · rintro (h | h | h) <;>
    · rw [h0ThreeP_expand, h 1, h 2, h 3]
      rfl

private theorem comm_mul_left_comm {R : Type} [CommRing R] (a b c : R) :
    a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

private theorem natCast_add_ring {R : Type} [CommRing R] (m n : ℕ) :
    ((m + n : ℕ) : R) = (m : R) + (n : R) := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.cast_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, Nat.cast_succ, Nat.cast_succ, ih, add_assoc]

private theorem natCast_mul_ring {R : Type} [CommRing R] (m n : ℕ) :
    ((m * n : ℕ) : R) = (m : R) * (n : R) := by
  induction n with
  | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero]
  | succ n ih => rw [Nat.mul_succ, natCast_add_ring, Nat.cast_succ, mul_add, mul_one, ih]

private theorem comm_neg_add {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  rw [add_neg_cancel]
  symm
  calc (a + b) + (-a + -b)
      = (a + (b + -a)) + -b := by rw [← add_assoc (a + b), add_assoc a b (-a)]
    _ = (a + (-a + b)) + -b := by rw [add_comm b (-a)]
    _ = (a + -a) + (b + -b) := by rw [← add_assoc a (-a) b, add_assoc (a + -a) b (-b)]
    _ = 0 := by rw [add_neg_cancel, add_neg_cancel, add_zero]

private theorem cube_expand {R : Type} [CommRing R] (x r : R) :
    (x - r) * (x - r) * (x - r) =
    x * x * x + (-(3 : R) * r) * (x * x) + ((3 : R) * (r * r)) * x + (-(r * r * r)) := by
  have h2 : (2 : R) = 1 + 1 := one_add_one_eq_two.symm
  have h3 : (3 : R) = (2 : R) + 1 := by
    rw [← Nat.cast_ofNat (n := 3), ← Nat.cast_ofNat (n := 2)]
    exact Nat.cast_succ 2
  have hsq : (x - r) * (x - r) = x * x + (-(2 : R) * r) * x + r * r := by
    rw [sub_eq_add_neg, mul_add, add_mul, add_mul, mul_neg, neg_mul, neg_mul_neg]
    calc x * x + -(r * x) + (-(x * r) + r * r)
        = x * x + (-(r * x) + -(r * x)) + r * r := by
          rw [mul_comm x r, ← add_assoc (x * x + -(r * x)), add_assoc (x * x)]
      _ = x * x + (-(2 : R) * r) * x + r * r := by
          rw [h2, comm_neg_add, add_mul, add_mul, neg_mul, one_mul, neg_mul]
  rw [hsq, sub_eq_add_neg, mul_add, add_mul, add_mul, mul_neg, add_mul, add_mul, comm_neg_add, comm_neg_add]
  have t1 : (-(2 : R) * r) * x * x = (-(2 : R) * r) * (x * x) := by rw [mul_assoc]
  have t2 : -(x * x * r) = (-r) * (x * x) := by rw [mul_comm (x * x) r, neg_mul]
  have t3 : -((-(2 : R) * r) * x * r) = ((2 : R) * (r * r)) * x := by
    rw [neg_mul, neg_mul, neg_mul, neg_neg, mul_assoc (2 : R) r x, mul_assoc (2 : R) (r * x) r,
      mul_comm (r * x) r, ← mul_assoc r r x, ← mul_assoc (2 : R) (r * r) x]
  have t4 : r * r * x = (1 * (r * r)) * x := by rw [one_mul]
  rw [t1, t2, t3, t4]
  have c2 : (-(2 : R) * r) * (x * x) + (-r) * (x * x) = (-(3 : R) * r) * (x * x) := by
    rw [← add_mul, h3, comm_neg_add, add_mul (-(2 : R)) (-(1 : R)) r, neg_mul (1 : R) r, one_mul]
  have c1 : (1 * (r * r)) * x + ((2 : R) * (r * r)) * x = ((3 : R) * (r * r)) * x := by
    rw [← add_mul, ← add_mul, add_comm (1 : R) (2 : R), ← h3]
  calc x * x * x + (-(2 : R) * r) * (x * x) + 1 * (r * r) * x +
        (-r * (x * x) + (2 : R) * (r * r) * x + -(r * r * r))
      = x * x * x + ((-(2 : R) * r) * (x * x) + -r * (x * x)) +
          (1 * (r * r) * x + (2 : R) * (r * r) * x) + -(r * r * r) := by
        rw [← add_assoc (x * x * x + (-(2 : R) * r) * (x * x) + 1 * (r * r) * x),
          ← add_assoc (x * x * x + (-(2 : R) * r) * (x * x) + 1 * (r * r) * x),
          add_assoc (x * x * x + (-(2 : R) * r) * (x * x)) (1 * (r * r) * x) (-r * (x * x)),
          add_comm (1 * (r * r) * x) (-r * (x * x)),
          ← add_assoc (x * x * x + (-(2 : R) * r) * (x * x)) (-r * (x * x)) (1 * (r * r) * x),
          add_assoc (x * x * x) ((-(2 : R) * r) * (x * x)) (-r * (x * x)),
          add_assoc (x * x * x + ((-(2 : R) * r) * (x * x) + -r * (x * x)))
            (1 * (r * r) * x) ((2 : R) * (r * r) * x)]
    _ = x * x * x + (-(3 : R) * r) * (x * x) + ((3 : R) * (r * r)) * x + -(r * r * r) := by
        rw [c2, c1]

private theorem flex_criterion (R : Type) [CommRing R]
    (h2 : ∃ inv2 : R, (2 : R) * inv2 = 1)
    (h3 : ∃ inv3 : R, (3 : R) * inv3 = 1)
    (c₂ c₁ c₀ : R) :
    (∃ r : R, ∀ x : R,
      x * x * x + c₂ * (x * x) + c₁ * x + c₀ = (x - r) * (x - r) * (x - r)) ↔
    (c₂ * c₂ = (3 : R) * c₁ ∧ c₂ * c₂ * c₂ = (27 : R) * c₀) := by
  rcases h2 with ⟨inv2, hinv2⟩
  rcases h3 with ⟨inv3, hinv3⟩
  have h27 : (27 : R) = (3 : R) * (3 : R) * (3 : R) := by
    rw [← Nat.cast_ofNat (n := 27), ← Nat.cast_ofNat (n := 3),
      ← natCast_mul_ring, ← natCast_mul_ring]
  constructor
  · rintro ⟨r, hr⟩
    have h0 : c₀ = -(r * r * r) := by
      have h := hr 0
      rw [cube_expand] at h
      simp only [mul_zero, add_zero, zero_add] at h
      exact h
    have hp : 1 + c₂ + c₁ + c₀ = 1 + -(3 : R) * r + (3 : R) * (r * r) + -(r * r * r) := by
      have h := hr 1
      rw [cube_expand] at h
      simp only [mul_one] at h
      exact h
    have hm : (-1 : R) + c₂ + -c₁ + c₀ =
        (-1 : R) + -(3 : R) * r + -((3 : R) * (r * r)) + -(r * r * r) := by
      have h := hr (-1)
      rw [cube_expand] at h
      simp only [mul_neg, neg_mul, mul_one, neg_neg] at h
      rw [← neg_mul (3 : R) r] at h
      exact h
    have hp' : c₂ + c₁ = -(3 : R) * r + (3 : R) * (r * r) := by
      rw [h0] at hp
      have h' := add_right_cancel hp
      rw [add_assoc (1 : R) c₂ c₁, add_assoc (1 : R) (-(3 : R) * r) ((3 : R) * (r * r))] at h'
      exact add_left_cancel h'
    have hm' : c₂ + -c₁ = -(3 : R) * r + -((3 : R) * (r * r)) := by
      rw [h0] at hm
      have h' := add_right_cancel hm
      rw [add_assoc (-1 : R) c₂ (-c₁),
        add_assoc (-1 : R) (-(3 : R) * r) (-((3 : R) * (r * r)))] at h'
      exact add_left_cancel h'
    have htwo : ∀ a : R, a + a = (2 : R) * a := by
      intro a
      rw [← one_add_one_eq_two, add_mul, one_mul]
    have hc2_2 : (2 : R) * c₂ = (2 : R) * (-(3 : R) * r) := by
      have hsum := congrArg₂ (· + ·) hp' hm'
      have hl : (c₂ + c₁) + (c₂ + -c₁) = c₂ + c₂ := by
        calc (c₂ + c₁) + (c₂ + -c₁)
            = c₂ + (c₁ + c₂) + -c₁ := by rw [← add_assoc (c₂ + c₁), add_assoc c₂ c₁ c₂]
          _ = c₂ + (c₂ + c₁) + -c₁ := by rw [add_comm c₁ c₂]
          _ = (c₂ + c₂) + (c₁ + -c₁) := by rw [← add_assoc c₂ c₂ c₁, add_assoc (c₂ + c₂) c₁ (-c₁)]
          _ = c₂ + c₂ := by rw [add_neg_cancel, add_zero]
      have hr' : (-(3 : R) * r + (3 : R) * (r * r)) + (-(3 : R) * r + -((3 : R) * (r * r))) =
          -(3 : R) * r + -(3 : R) * r := by
        calc (-(3 : R) * r + (3 : R) * (r * r)) + (-(3 : R) * r + -((3 : R) * (r * r)))
            = -(3 : R) * r + ((3 : R) * (r * r) + -(3 : R) * r) + -((3 : R) * (r * r)) := by
              rw [← add_assoc, add_assoc (-(3 : R) * r)]
          _ = -(3 : R) * r + (-(3 : R) * r + (3 : R) * (r * r)) + -((3 : R) * (r * r)) := by
              rw [add_comm ((3 : R) * (r * r)) (-(3 : R) * r)]
          _ = (-(3 : R) * r + -(3 : R) * r) + ((3 : R) * (r * r) + -((3 : R) * (r * r))) := by
              rw [← add_assoc (-(3 : R) * r), add_assoc (-(3 : R) * r + -(3 : R) * r)]
          _ = -(3 : R) * r + -(3 : R) * r := by rw [add_neg_cancel, add_zero]
      rw [hl, hr', htwo, htwo] at hsum
      exact hsum
    have hc2 : c₂ = -(3 : R) * r := by
      have h : inv2 * ((2 : R) * c₂) = inv2 * ((2 : R) * (-(3 : R) * r)) :=
        congrArg (fun z => inv2 * z) hc2_2
      rw [← mul_assoc, ← mul_assoc, mul_comm inv2 (2 : R), hinv2, one_mul, one_mul] at h
      exact h
    have hc1 : c₁ = (3 : R) * (r * r) := by
      rw [hc2] at hp'
      exact add_left_cancel hp'
    refine ⟨?_, ?_⟩
    · rw [hc2, hc1, neg_mul (3 : R) r, neg_mul_neg]
      calc (3 : R) * r * ((3 : R) * r)
          = (3 : R) * (r * ((3 : R) * r)) := mul_assoc (3 : R) r ((3 : R) * r)
        _ = (3 : R) * ((3 : R) * (r * r)) := by rw [comm_mul_left_comm r (3 : R) r]
    · rw [hc2, h0, h27, neg_mul (3 : R) r, neg_mul_neg, mul_neg, mul_neg]
      congr 1
      calc (3 : R) * r * ((3 : R) * r) * ((3 : R) * r)
          = ((3 : R) * (3 : R) * (r * r)) * ((3 : R) * r) := by
            rw [mul_assoc (3 : R) r ((3 : R) * r), comm_mul_left_comm r (3 : R) r,
              ← mul_assoc (3 : R)]
        _ = (3 : R) * (3 : R) * (3 : R) * (r * r * r) := by
            rw [mul_assoc ((3 : R) * (3 : R)) (r * r) ((3 : R) * r),
              comm_mul_left_comm (r * r) (3 : R) r, ← mul_assoc ((3 : R) * (3 : R))]
  · rintro ⟨hc1, hc0⟩
    refine ⟨-(c₂ * inv3), ?_⟩
    intro x
    rw [cube_expand]
    have h3r : -(3 : R) * -(c₂ * inv3) = c₂ := by
      rw [neg_mul_neg, comm_mul_left_comm (3 : R) c₂ inv3, hinv3, mul_one]
    have h3r2 : (3 : R) * (-(c₂ * inv3) * -(c₂ * inv3)) = c₁ := by
      rw [neg_mul_neg]
      calc (3 : R) * (c₂ * inv3 * (c₂ * inv3))
          = ((3 : R) * inv3) * (c₂ * c₂ * inv3) := by
            rw [← mul_assoc (3 : R) (c₂ * inv3) (c₂ * inv3),
              comm_mul_left_comm (3 : R) c₂ inv3,
              mul_comm c₂ ((3 : R) * inv3),
              mul_assoc ((3 : R) * inv3) c₂ (c₂ * inv3),
              ← mul_assoc c₂ c₂ inv3]
        _ = c₂ * c₂ * inv3 := by rw [hinv3, one_mul]
        _ = (3 : R) * c₁ * inv3 := by rw [hc1]
        _ = c₁ * ((3 : R) * inv3) := by rw [mul_comm (3 : R) c₁, mul_assoc]
        _ = c₁ := by rw [hinv3, mul_one]
    have hr3 : -(-(c₂ * inv3) * -(c₂ * inv3) * -(c₂ * inv3)) = c₀ := by
      rw [neg_mul_neg, mul_neg, neg_neg]
      have hinv27 : (27 : R) * (inv3 * inv3 * inv3) = 1 := by
        rw [h27]
        calc (3 : R) * (3 : R) * (3 : R) * (inv3 * inv3 * inv3)
            = ((3 : R) * inv3) * ((3 : R) * inv3) * ((3 : R) * inv3) := by
              rw [mul_assoc ((3 : R) * (3 : R)) (3 : R) (inv3 * inv3 * inv3),
                comm_mul_left_comm (3 : R) (inv3 * inv3) inv3,
                ← mul_assoc ((3 : R) * (3 : R)) (inv3 * inv3) ((3 : R) * inv3),
                mul_assoc (3 : R) (3 : R) (inv3 * inv3),
                comm_mul_left_comm (3 : R) inv3 inv3,
                ← mul_assoc (3 : R) inv3 ((3 : R) * inv3)]
          _ = 1 := by rw [hinv3, one_mul, one_mul]
      calc c₂ * inv3 * (c₂ * inv3) * (c₂ * inv3)
          = (c₂ * c₂ * c₂) * (inv3 * inv3 * inv3) := by
            rw [mul_assoc c₂ inv3 (c₂ * inv3), comm_mul_left_comm inv3 c₂ inv3,
              ← mul_assoc c₂ c₂ (inv3 * inv3),
              mul_assoc (c₂ * c₂) (inv3 * inv3) (c₂ * inv3),
              comm_mul_left_comm (inv3 * inv3) c₂ inv3,
              ← mul_assoc (c₂ * c₂) c₂ (inv3 * inv3 * inv3)]
        _ = ((27 : R) * c₀) * (inv3 * inv3 * inv3) := by rw [hc0]
        _ = c₀ * ((27 : R) * (inv3 * inv3 * inv3)) := by rw [mul_comm (27 : R) c₀, mul_assoc]
        _ = c₀ := by rw [hinv27, mul_one]
    rw [h3r, h3r2, hr3]

end OMA.S_mo_94090

theorem OMA.solution : type_of% @OMA.S_mo_94090.main := by
  exact ⟨OMA.S_mo_94090.trigonal_general,
    OMA.S_mo_94090.genus4_codim,
    OMA.S_mo_94090.weierstrass_classification,
    OMA.S_mo_94090.flex_criterion⟩
