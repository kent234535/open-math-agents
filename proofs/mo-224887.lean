import OMAStatements.S_mo_224887

open OMA.S_mo_224887

namespace Mo224887Proof

/-! ### Part 0: Self-contained CommRing and Field helpers -/

private theorem two_eq {R : Type} [CommRing R] : (2 : R) = 1 + 1 := by
  have h0 : ((0 : Nat) : R) = 0 := AddMonoidWithOne.natCast_zero
  have h1 : ((1 : Nat) : R) = 1 := by
    calc
      ((1 : Nat) : R) = ((0 : Nat) : R) + 1 := AddMonoidWithOne.natCast_succ 0
      _ = 1 := by rw [h0, zero_add]
  calc
    (2 : R) = ((1 : Nat) : R) + 1 := AddMonoidWithOne.natCast_succ 1
    _ = 1 + 1 := by rw [h1]

private theorem three_eq {R : Type} [CommRing R] : (3 : R) = 2 + 1 := by
  have h2 : ((2 : Nat) : R) = 2 := rfl
  calc
    (3 : R) = ((2 : Nat) : R) + 1 := AddMonoidWithOne.natCast_succ 2
    _ = 2 + 1 := by rw [h2]

private theorem six_eq {R : Type} [CommRing R] : (6 : R) = 2 * 3 := by
  have h2 : (2 : R) = 1 + 1 := two_eq
  have h3 : (3 : R) = 2 + 1 := three_eq
  have h4 : ((4 : Nat) : R) = 3 + 1 := AddMonoidWithOne.natCast_succ 3
  have h5 : ((5 : Nat) : R) = ((4 : Nat) : R) + 1 := AddMonoidWithOne.natCast_succ 4
  have h6 : (6 : R) = ((5 : Nat) : R) + 1 := AddMonoidWithOne.natCast_succ 5
  calc
    (6 : R) = ((4 : Nat) : R) + 1 + 1 := by rw [h6, h5]
    _ = (3 + 1) + 1 + 1 := by rw [h4]
    _ = 3 + ((1 + 1) + 1) := by rw [add_assoc 3 1 1, add_assoc 3 (1 + 1) 1]
    _ = 3 + 3 := by rw [← h2, ← h3]
    _ = (1 + 1) * 3 := by rw [right_distrib, one_mul]
    _ = 2 * 3 := by rw [← h2]

private theorem add_neg_cancel_r {R : Type} [CommRing R] (a : R) : a + -a = 0 := by
  rw [add_comm, neg_add_cancel]

private theorem add_right_cancel_r {R : Type} [CommRing R] {a b c : R} (h : a + c = b + c) :
    a = b := by
  have h1 : (a + c) + -c = (b + c) + -c := congrArg (· + -c) h
  rw [add_assoc, add_assoc, add_neg_cancel_r, add_zero, add_zero] at h1
  exact h1

private theorem eq_neg_of_add_eq_zero_r {R : Type} [CommRing R] {a b : R} (h : a + b = 0) :
    a = -b := by
  apply add_right_cancel_r (c := b)
  rw [h, neg_add_cancel]

private theorem neg_neg_r {R : Type} [CommRing R] (a : R) : -(-a) = a := by
  symm
  exact eq_neg_of_add_eq_zero_r (add_neg_cancel_r a)

private theorem neg_zero_r {R : Type} [CommRing R] : -(0 : R) = 0 := by
  symm
  exact eq_neg_of_add_eq_zero_r (add_zero 0)

private theorem neg_add_r {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  symm
  apply eq_neg_of_add_eq_zero_r
  calc
    (-a + -b) + (a + b) = (-a + a) + (-b + b) := by
      rw [add_assoc, ← add_assoc (-b) a b, add_comm (-b) a, add_assoc a (-b) b, ← add_assoc]
    _ = 0 + 0 := by rw [neg_add_cancel, neg_add_cancel]
    _ = 0 := add_zero 0

private theorem neg_mul_r {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero_r
  rw [← right_distrib, neg_add_cancel, zero_mul]

private theorem mul_neg_r {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul_r, mul_comm]

private theorem neg_mul_neg_r {R : Type} [CommRing R] (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul_r, mul_neg_r, neg_neg_r]

private theorem sub_self_r {R : Type} [CommRing R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel_r]

private theorem sub_zero_r {R : Type} [CommRing R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero_r, add_zero]

private theorem sub_add_cancel_r {R : Type} [CommRing R] (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

private theorem eq_of_sub_eq_zero_r {R : Type} [CommRing R] {a b : R} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [sub_add_cancel_r, zero_add] at h1
  exact h1

private theorem mul_sub_r {R : Type} [CommRing R] (a b c : R) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg_r, ← sub_eq_add_neg]

private theorem sub_mul_r {R : Type} [CommRing R] (a b c : R) :
    (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul_r, ← sub_eq_add_neg]

private theorem two_mul_r {R : Type} [CommRing R] (a : R) : (2 : R) * a = a + a := by
  rw [two_eq, right_distrib, one_mul]

private theorem add_four_reassoc {R : Type} [CommRing R] (a b c d : R) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

private theorem mul_four_reassoc {R : Type} [CommRing R] (a b c d : R) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_assoc, ← mul_assoc b c d, mul_comm b c, mul_assoc c b d, ← mul_assoc]

private theorem one_ne_zero_f {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h10
  obtain ⟨a, b, hab⟩ := exists_pair_ne k
  apply hab
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * 0 := by rw [h10]
    _ = 0 := mul_zero a
    _ = b * 0 := (mul_zero b).symm
    _ = b * 1 := by rw [h10]
    _ = b := mul_one b

private theorem mul_ne_zero_f {k : Type} [Field k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  intro hab
  apply hb
  calc
    b = 1 * b := (one_mul b).symm
    _ = (a⁻¹ * a) * b := by rw [mul_comm a⁻¹ a, GroupWithZero.mul_inv_cancel a ha]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ * 0 := by rw [hab]
    _ = 0 := mul_zero _

private theorem eq_zero_or_eq_zero_of_mul_eq_zero_f {k : Type} [Field k] {a b : k}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc
      b = 1 * b := (one_mul b).symm
      _ = (a⁻¹ * a) * b := by rw [mul_comm a⁻¹ a, GroupWithZero.mul_inv_cancel a ha]
      _ = a⁻¹ * (a * b) := mul_assoc _ _ _
      _ = a⁻¹ * 0 := by rw [h]
      _ = 0 := mul_zero _

/-! ### Part 1: Projective involutions and elliptic/hyperbolic criterion -/

private theorem invAct_invol {k : Type} [CommRing k] (a b c : k) (p : k × k) :
    invAct a b c (invAct a b c p) = ((a * a + b * c) * p.1, (a * a + b * c) * p.2) := by
  rcases p with ⟨x, y⟩
  dsimp [invAct]
  apply Prod.ext
  · rw [left_distrib, mul_sub_r, ← mul_assoc a a x, ← mul_assoc a b y,
        ← mul_assoc b c x, ← mul_assoc b a y, mul_comm b a]
    rw [sub_eq_add_neg, add_assoc (a * a * x), ← add_assoc (a * b * y) (b * c * x),
        add_comm (a * b * y) (b * c * x), add_assoc (b * c * x), add_neg_cancel_r,
        add_zero, ← right_distrib]
  · dsimp
    rw [left_distrib, mul_sub_r, ← mul_assoc c a x, ← mul_assoc c b y,
        ← mul_assoc a c x, ← mul_assoc a a y, mul_comm c a, mul_comm c b]
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_r, neg_neg_r,
        add_comm (a * c * x) (b * c * y), add_assoc (b * c * y) (a * c * x),
        ← add_assoc (a * c * x) (-(a * c * x)), add_neg_cancel_r, zero_add,
        add_comm (b * c * y) (a * a * y), ← right_distrib]

private theorem fixed_iff_sq {k : Type} [Field k] (a b c : k) :
    (∃ p : k × k, (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ projEq1 (invAct a b c p) p) ↔
      ∃ s : k, s * s = a * a + b * c := by
  constructor
  · rintro ⟨⟨x, y⟩, hne, hfix⟩
    dsimp [projEq1, invAct] at hfix
    by_cases hc : c = 0
    · refine ⟨a, ?_⟩
      rw [hc, mul_zero, add_zero]
    · have hquad : c * (x * x) - 2 * (a * (x * y)) = b * (y * y) := by
        have h1 : a * (x * y) + b * (y * y) = c * (x * x) - a * (x * y) := by
          calc
            a * (x * y) + b * (y * y) = (a * x + b * y) * y := by
              rw [right_distrib, mul_assoc, mul_assoc]
            _ = x * (c * x - a * y) := hfix
            _ = c * (x * x) - a * (x * y) := by
              rw [mul_sub_r, ← mul_assoc x c x, mul_comm x c, mul_assoc c x x,
                  ← mul_assoc x a y, mul_comm x a, mul_assoc a x y]
        apply eq_of_sub_eq_zero_r
        rw [sub_eq_add_neg, sub_eq_add_neg, two_mul_r, neg_add_r]
        have h2 : c * (x * x) - a * (x * y) - (a * (x * y) + b * (y * y)) = 0 := by
          rw [← h1, sub_self_r]
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_r] at h2
        rw [← add_assoc, add_assoc (c * (x * x) + -(a * (x * y))) (-(a * (x * y))) (-(b * (y * y)))]
        exact h2
      have hsq : (c * x - a * y) * (c * x - a * y) = (a * a + b * c) * (y * y) := by
        calc
          (c * x - a * y) * (c * x - a * y)
              = (c * x) * (c * x) - 2 * ((c * x) * (a * y)) + (a * y) * (a * y) := by
                rw [sub_mul_r, mul_sub_r, mul_sub_r, mul_comm (a * y) (c * x), two_mul_r]
                rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
                    neg_add_r, neg_neg_r, add_assoc ((c * x) * (c * x)),
                    ← add_assoc (-((c * x) * (a * y))) (-((c * x) * (a * y))),
                    ← neg_add_r, ← add_assoc ((c * x) * (c * x))]
          _ = c * (c * (x * x) - 2 * (a * (x * y))) + (a * a) * (y * y) := by
                rw [mul_sub_r, mul_four_reassoc c x c x, mul_four_reassoc a y a y, mul_assoc c c]
                have hm : 2 * ((c * x) * (a * y)) = c * (2 * (a * (x * y))) := by
                  rw [mul_four_reassoc c x a y, mul_comm c a, mul_assoc a c (x * y),
                      ← mul_assoc 2 a, ← mul_assoc (2 * a) c (x * y),
                      mul_comm (2 * a) c, mul_assoc c (2 * a) (x * y), mul_assoc 2 a (x * y)]
                rw [hm]
          _ = c * (b * (y * y)) + (a * a) * (y * y) := by rw [hquad]
          _ = (a * a + b * c) * (y * y) := by
                rw [← mul_assoc c b (y * y), mul_comm c b, add_comm, ← right_distrib]
      by_cases hy : y = 0
      · exfalso
        simp only [hy, mul_zero, sub_zero_r] at hquad
        have hx0 : x = 0 := by
          rcases eq_zero_or_eq_zero_of_mul_eq_zero_f hquad with hc0 | hxx
          · exact absurd hc0 hc
          · rcases eq_zero_or_eq_zero_of_mul_eq_zero_f hxx with h | h <;> exact h
        exact hne.elim (fun hx => hx hx0) (fun hy' => hy' hy)
      · refine ⟨(c * x - a * y) * y⁻¹, ?_⟩
        calc
          ((c * x - a * y) * y⁻¹) * ((c * x - a * y) * y⁻¹)
              = ((c * x - a * y) * (c * x - a * y)) * (y⁻¹ * y⁻¹) := mul_four_reassoc _ _ _ _
          _ = ((a * a + b * c) * (y * y)) * (y⁻¹ * y⁻¹) := by rw [hsq]
          _ = (a * a + b * c) * ((y * y⁻¹) * (y * y⁻¹)) := by
                rw [mul_assoc, mul_four_reassoc y y y⁻¹ y⁻¹]
          _ = a * a + b * c := by
                rw [GroupWithZero.mul_inv_cancel y hy, mul_one, mul_one]
  · rintro ⟨s, hs⟩
    by_cases hc : c = 0
    · refine ⟨(1, 0), Or.inl one_ne_zero_f, ?_⟩
      dsimp [projEq1, invAct]
      rw [hc, mul_zero, zero_mul, mul_zero, sub_self_r, mul_zero]
    · refine ⟨(a + s, c), Or.inr hc, ?_⟩
      dsimp [projEq1, invAct]
      calc
        (a * (a + s) + b * c) * c
            = ((a * a + b * c) + a * s) * c := by
              rw [left_distrib, add_assoc (a * a), add_comm (a * s) (b * c), ← add_assoc]
        _ = (s * s + a * s) * c := by rw [hs]
        _ = (a + s) * (c * (a + s) - a * c) := by
              rw [add_comm (s * s) (a * s), ← right_distrib, mul_assoc (a + s) s c, mul_comm s c]
              congr 1
              rw [left_distrib, mul_comm c a, add_comm (a * c), sub_eq_add_neg, add_assoc,
                  add_neg_cancel_r, add_zero]

/-! ### Part 2: Quadratic field extension K = k(√Δ) and von Staudt double points -/

private theorem quadMul_assoc {k : Type} [CommRing k] (Δ : k) (x y z : k × k) :
    quadMul Δ (quadMul Δ x y) z = quadMul Δ x (quadMul Δ y z) := by
  rcases x with ⟨a1, b1⟩
  rcases y with ⟨a2, b2⟩
  rcases z with ⟨a3, b3⟩
  dsimp [quadMul]
  apply Prod.ext
  · simp only [left_distrib, right_distrib]
    have t1 : a1 * a2 * a3 = a1 * (a2 * a3) := mul_assoc a1 a2 a3
    have t2 : Δ * (b1 * b2) * a3 = Δ * (b1 * (b2 * a3)) := by
      rw [mul_assoc Δ (b1 * b2) a3, mul_assoc b1 b2 a3]
    have t3 : Δ * (a1 * b2 * b3) = a1 * (Δ * (b2 * b3)) := by
      rw [← mul_assoc Δ (a1 * b2), ← mul_assoc Δ a1 b2, mul_comm Δ a1,
          mul_assoc a1 Δ b2, mul_assoc a1 (Δ * b2) b3, mul_assoc Δ b2 b3]
    have t4 : Δ * (b1 * a2 * b3) = Δ * (b1 * (a2 * b3)) := by rw [mul_assoc b1 a2 b3]
    rw [t1, t2, t3, t4, add_assoc (a1 * (a2 * a3)),
        add_comm (Δ * (b1 * (b2 * a3))) (a1 * (Δ * (b2 * b3)) + Δ * (b1 * (a2 * b3))),
        add_assoc (a1 * (Δ * (b2 * b3))), add_comm (Δ * (b1 * (a2 * b3))) (Δ * (b1 * (b2 * a3))),
        ← add_assoc (a1 * (a2 * a3))]
  · simp only [left_distrib, right_distrib]
    have t1 : a1 * a2 * b3 = a1 * (a2 * b3) := mul_assoc a1 a2 b3
    have t2 : Δ * (b1 * b2) * b3 = b1 * (Δ * (b2 * b3)) := by
      rw [mul_assoc Δ (b1 * b2) b3, mul_assoc b1 b2 b3,
          ← mul_assoc Δ b1 (b2 * b3), mul_comm Δ b1, mul_assoc b1 Δ (b2 * b3)]
    have t3 : a1 * b2 * a3 = a1 * (b2 * a3) := mul_assoc a1 b2 a3
    have t4 : b1 * a2 * a3 = b1 * (a2 * a3) := mul_assoc b1 a2 a3
    rw [t1, t2, t3, t4]
    rw [add_four_reassoc (a1 * (a2 * b3)) (b1 * (Δ * (b2 * b3)))
        (a1 * (b2 * a3)) (b1 * (a2 * a3)),
        add_comm (b1 * (Δ * (b2 * b3))) (b1 * (a2 * a3))]

private theorem quadMul_comm {k : Type} [CommRing k] (Δ : k) (x y : k × k) :
    quadMul Δ x y = quadMul Δ y x := by
  rcases x with ⟨a1, b1⟩
  rcases y with ⟨a2, b2⟩
  dsimp [quadMul]
  apply Prod.ext
  · rw [mul_comm a1 a2, mul_comm b1 b2]
  · dsimp
    rw [mul_comm a1 b2, mul_comm b1 a2, add_comm]

private theorem quadMul_one_left {k : Type} [CommRing k] (Δ : k) (x : k × k) :
    quadMul Δ (1, 0) x = x := by
  rcases x with ⟨a1, b1⟩
  dsimp [quadMul]
  apply Prod.ext
  · dsimp; rw [one_mul, zero_mul, mul_zero, add_zero]
  · dsimp; rw [one_mul, zero_mul, add_zero]

private theorem quadMul_distrib {k : Type} [CommRing k] (Δ : k) (x y z : k × k) :
    quadMul Δ x (quadAdd y z) = quadAdd (quadMul Δ x y) (quadMul Δ x z) := by
  rcases x with ⟨a1, b1⟩
  rcases y with ⟨a2, b2⟩
  rcases z with ⟨a3, b3⟩
  dsimp [quadMul, quadAdd]
  apply Prod.ext
  · rw [left_distrib a1 a2 a3, left_distrib b1 b2 b3, left_distrib Δ]
    exact add_four_reassoc (a1 * a2) (a1 * a3) (Δ * (b1 * b2)) (Δ * (b1 * b3))
  · rw [left_distrib a1 b2 b3, left_distrib b1 a2 a3]
    exact add_four_reassoc (a1 * b2) (a1 * b3) (b1 * a2) (b1 * a3)

private theorem quadMul_inv_exists {k : Type} [Field k] {Δ : k}
    (hns : ∀ s : k, s * s ≠ Δ) (z : k × k) (hz : z.1 ≠ 0 ∨ z.2 ≠ 0) :
    ∃ w : k × k, quadMul Δ z w = (1, 0) := by
  rcases z with ⟨u, v⟩
  dsimp at hz
  let N : k := u * u - Δ * (v * v)
  have hN : N ≠ 0 := by
    intro hN0
    have huu : u * u = Δ * (v * v) := eq_of_sub_eq_zero_r hN0
    by_cases hv : v = 0
    · rw [hv, mul_zero, mul_zero] at huu
      have hu : u = 0 := by
        rcases eq_zero_or_eq_zero_of_mul_eq_zero_f huu with h | h <;> exact h
      exact hz.elim (fun h => h hu) (fun h => h hv)
    · apply hns (u * v⁻¹)
      calc
        (u * v⁻¹) * (u * v⁻¹) = (u * u) * (v⁻¹ * v⁻¹) := mul_four_reassoc _ _ _ _
        _ = (Δ * (v * v)) * (v⁻¹ * v⁻¹) := by rw [huu]
        _ = Δ * ((v * v⁻¹) * (v * v⁻¹)) := by rw [mul_assoc, mul_four_reassoc v v v⁻¹ v⁻¹]
        _ = Δ := by rw [GroupWithZero.mul_inv_cancel v hv, mul_one, mul_one]
  refine ⟨(u * N⁻¹, (-v) * N⁻¹), ?_⟩
  dsimp [quadMul]
  apply Prod.ext
  · dsimp
    calc
      u * (u * N⁻¹) + Δ * (v * (-v * N⁻¹))
          = (u * u) * N⁻¹ + -(Δ * (v * v) * N⁻¹) := by
            rw [← mul_assoc u u N⁻¹, ← mul_assoc v (-v) N⁻¹,
                mul_neg_r v v, neg_mul_r (v * v) N⁻¹, mul_neg_r Δ, ← mul_assoc Δ (v * v) N⁻¹]
      _ = (u * u - Δ * (v * v)) * N⁻¹ := by rw [← sub_eq_add_neg, ← sub_mul_r]
      _ = 1 := GroupWithZero.mul_inv_cancel N hN
  · dsimp
    rw [← mul_assoc u (-v) N⁻¹, mul_neg_r u v, neg_mul_r (u * v) N⁻¹,
        ← mul_assoc v u N⁻¹, mul_comm v u, neg_add_cancel]

private theorem quadMul_eq_zero {k : Type} [Field k] {Δ : k}
    (hns : ∀ s : k, s * s ≠ Δ) {x y : k × k} (h : quadMul Δ x y = (0, 0)) :
    x = (0, 0) ∨ y = (0, 0) := by
  by_cases hx : x.1 ≠ 0 ∨ x.2 ≠ 0
  · right
    obtain ⟨w, hw⟩ := quadMul_inv_exists hns x hx
    calc
      y = quadMul Δ (1, 0) y := (quadMul_one_left Δ y).symm
      _ = quadMul Δ (quadMul Δ w x) y := by rw [quadMul_comm Δ w x, hw]
      _ = quadMul Δ w (quadMul Δ x y) := quadMul_assoc Δ w x y
      _ = quadMul Δ w (0, 0) := by rw [h]
      _ = (0, 0) := by
            rcases w with ⟨a, b⟩
            dsimp [quadMul]
            apply Prod.ext <;> dsimp <;> simp
  · left
    rcases x with ⟨u, v⟩
    dsimp at hx
    have hu : u = 0 := by
      by_cases h0 : u = 0
      · exact h0
      · exact absurd (Or.inl h0) hx
    have hv : v = 0 := by
      by_cases h0 : v = 0
      · exact h0
      · exact absurd (Or.inr h0) hx
    rw [hu, hv]

private theorem quad_double_points {k : Type} [Field k] (a b c : k) (h2 : (2 : k) ≠ 0)
    (hns : ∀ s : k, s * s ≠ a * a + b * c) :
    let Δ : k := a * a + b * c
    let P₁ : (k × k) × (k × k) := ((a, 1), (c, 0))
    let P₂ : (k × k) × (k × k) := ((a, -1), (c, 0))
    quadProjEq Δ (quadInvAct Δ a b c P₁) P₁ ∧
    quadProjEq Δ (quadInvAct Δ a b c P₂) P₂ ∧
    (¬ quadProjEq Δ P₁ P₂) ∧
    (∀ P : (k × k) × (k × k),
      ((P.1.1 ≠ 0 ∨ P.1.2 ≠ 0) ∨ (P.2.1 ≠ 0 ∨ P.2.2 ≠ 0)) →
      quadProjEq Δ (quadInvAct Δ a b c P) P →
      quadProjEq Δ P P₁ ∨ quadProjEq Δ P P₂) := by
  dsimp only
  have hc : c ≠ 0 := by
    intro hc0
    apply hns a
    rw [hc0, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [quadProjEq, quadInvAct, quadMul, quadAdd]
    apply Prod.ext <;> dsimp
    · simp only [mul_zero, zero_mul, add_zero, mul_one, one_mul, neg_mul_r]
      rw [mul_comm c a, add_neg_cancel_r, mul_zero, zero_add]
    · simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul_r]
      rw [mul_comm c a, add_neg_cancel_r, add_zero]
  · dsimp [quadProjEq, quadInvAct, quadMul, quadAdd]
    apply Prod.ext <;> dsimp
    · simp only [mul_zero, zero_mul, add_zero, mul_one, one_mul,
                 mul_neg_r, neg_mul_r, neg_zero_r, neg_neg_r]
      rw [mul_comm c a, add_neg_cancel_r, mul_zero, zero_add]
    · simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
                 mul_neg_r, neg_mul_r, neg_zero_r]
      rw [mul_comm c a, add_neg_cancel_r, neg_zero_r, add_zero]
  · intro hproj
    dsimp [quadProjEq, quadMul] at hproj
    have hsnd := congrArg Prod.snd hproj
    dsimp at hsnd
    simp only [mul_zero, zero_add, one_mul, neg_mul_r] at hsnd
    have h2c : (2 : k) * c = 0 := by
      rw [two_mul_r]
      have h1 : c + c = c + (-c) := congrArg (c + ·) hsnd
      rw [h1, add_neg_cancel_r]
    exact mul_ne_zero_f h2 hc h2c
  · intro P _ hfix
    rcases P with ⟨X, Y⟩
    -- Define subtraction on K = k × k
    let qSub : k × k → k × k → k × k := fun p q => (p.1 - q.1, p.2 - q.2)
    have hqSub_zero : ∀ p q : k × k, qSub p q = (0, 0) → p = q := by
      intro ⟨p1, p2⟩ ⟨q1, q2⟩ h
      dsimp [qSub] at h
      apply Prod.ext
      · exact eq_of_sub_eq_zero_r (congrArg Prod.fst h)
      · exact eq_of_sub_eq_zero_r (congrArg Prod.snd h)
    -- Factor: (X * (c, 0) - (a, 1) * Y) * (X * (c, 0) - (a, -1) * Y) = (0, 0)
    let F₁ := qSub (quadMul (a * a + b * c) X (c, 0)) (quadMul (a * a + b * c) (a, 1) Y)
    let F₂ := qSub (quadMul (a * a + b * c) X (c, 0)) (quadMul (a * a + b * c) (a, -1) Y)
    have hF : quadMul (a * a + b * c) F₁ F₂ = (0, 0) := by
      -- Express directly via quadAdd/quadMul algebra using the fixed point equation hfix
      -- Note: F₁ + F₂ and F₁ * F₂:
      -- Better: prove quadMul Δ (qSub u v) (qSub u w) = ... directly in K!
      -- Wait: let's expand in terms of K-ring operations!
      have qNeg_mul : ∀ p q : k × k,
          quadMul (a * a + b * c) (-p.1, -p.2) q =
            (-(quadMul (a * a + b * c) p q).1, -(quadMul (a * a + b * c) p q).2) := by
        intro ⟨p1, p2⟩ ⟨q1, q2⟩
        dsimp [quadMul]
        apply Prod.ext <;> dsimp
        · rw [neg_mul_r, neg_mul_r, mul_neg_r, neg_add_r]
        · rw [neg_mul_r, neg_mul_r, neg_add_r]
      have qAdd_neg : ∀ p : k × k, quadAdd p (-p.1, -p.2) = (0, 0) := by
        intro ⟨p1, p2⟩; dsimp [quadAdd]; apply Prod.ext <;> dsimp <;> exact add_neg_cancel_r _
      have qSub_eq : ∀ p q : k × k, qSub p q = quadAdd p (-q.1, -q.2) := by
        intro ⟨p1, p2⟩ ⟨q1, q2⟩; dsimp [qSub, quadAdd]; apply Prod.ext <;> dsimp <;> exact sub_eq_add_neg _ _
      have qAdd_assoc : ∀ p q r : k × k, quadAdd (quadAdd p q) r = quadAdd p (quadAdd q r) := by
        intro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨r1, r2⟩; dsimp [quadAdd]; apply Prod.ext <;> dsimp <;> exact add_assoc _ _ _
      have qAdd_comm : ∀ p q : k × k, quadAdd p q = quadAdd q p := by
        intro ⟨p1, p2⟩ ⟨q1, q2⟩; dsimp [quadAdd]; apply Prod.ext <;> dsimp <;> exact add_comm _ _
      have qAdd_zero : ∀ p : k × k, quadAdd p (0, 0) = p := by
        intro ⟨p1, p2⟩; dsimp [quadAdd]; apply Prod.ext <;> dsimp <;> exact add_zero _
      have qMul_distrib_r : ∀ p q r : k × k,
          quadMul (a * a + b * c) (quadAdd p q) r =
            quadAdd (quadMul (a * a + b * c) p r) (quadMul (a * a + b * c) q r) := by
        intro p q r
        rw [quadMul_comm, quadMul_distrib, quadMul_comm (a * a + b * c) r p,
            quadMul_comm (a * a + b * c) r q]
      -- From hfix: (A*X + B*Y)*Y = X*(C*X + (-A)*Y)
      -- Multiply both sides by C = (c, 0):
      have hfixC : quadMul (a * a + b * c) (quadMul (a * a + b * c) (c, 0)
            (quadAdd (quadMul (a * a + b * c) (a, 0) X) (quadMul (a * a + b * c) (b, 0) Y))) Y =
          quadMul (a * a + b * c) (quadMul (a * a + b * c) (c, 0) X)
            (quadAdd (quadMul (a * a + b * c) (c, 0) X) (quadMul (a * a + b * c) (-a, 0) Y)) := by
        dsimp [quadProjEq, quadInvAct] at hfix
        have h1 := congrArg (quadMul (a * a + b * c) (c, 0)) hfix
        rw [← quadMul_assoc, ← quadMul_assoc] at h1
        exact h1
      -- Check algebraic identities for (a, 1) and (a, -1) in K:
      let Δ : k := a * a + b * c
      have hprod : quadMul Δ (a, 1) (a, -1) = (-(b * c), 0) := by
        dsimp [quadMul, Δ]
        apply Prod.ext <;> dsimp
        · rw [mul_neg_r, mul_one, mul_neg_r, mul_one, neg_add_r, ← add_assoc, add_neg_cancel_r, zero_add]
        · rw [mul_neg_r, mul_one, one_mul, add_comm, add_neg_cancel_r]
      have hneg_bc : quadMul Δ (-(b * c), 0) Y =
          (-(quadMul Δ (quadMul Δ (c, 0) (b, 0)) Y).1,
           -(quadMul Δ (quadMul Δ (c, 0) (b, 0)) Y).2) := by
        have hcb : quadMul Δ (c, 0) (b, 0) = (b * c, 0) := by
          dsimp [quadMul]; apply Prod.ext <;> dsimp
          · rw [mul_zero, mul_zero, add_zero, mul_comm]
          · rw [mul_zero, zero_mul, add_zero]
        rw [hcb, ← qNeg_mul (b * c, 0) Y]
        have hnz : (-(0 : k)) = 0 := neg_zero_r
        rw [hnz]
      -- Expand F₁ * F₂:
      let CX := quadMul Δ X (c, 0)
      let P1Y := quadMul Δ (a, 1) Y
      let P2Y := quadMul Δ (a, -1) Y
      have hCX : CX = quadMul Δ (c, 0) X := quadMul_comm Δ X (c, 0)
      have hFexp : quadMul Δ F₁ F₂ =
          quadAdd
            (quadAdd (quadMul Δ CX CX)
              (quadMul Δ CX (quadAdd (-P1Y.1, -P1Y.2) (-P2Y.1, -P2Y.2))))
            (quadMul Δ P1Y P2Y) := by
        dsimp [F₁, F₂]
        rw [qSub_eq CX P1Y, qSub_eq CX P2Y, qMul_distrib_r, quadMul_distrib, quadMul_distrib]
        have hnn : quadMul Δ (-P1Y.1, -P1Y.2) (-P2Y.1, -P2Y.2) = quadMul Δ P1Y P2Y := by
          rw [qNeg_mul, quadMul_comm Δ P1Y (-P2Y.1, -P2Y.2), qNeg_mul,
              quadMul_comm Δ P2Y P1Y]
          apply Prod.ext <;> dsimp <;> exact neg_neg_r _
        rw [hnn, qAdd_assoc (quadMul Δ CX CX),
            ← qAdd_assoc (quadMul Δ CX (-P2Y.1, -P2Y.2)) (quadMul Δ (-P1Y.1, -P1Y.2) CX),
            quadMul_comm Δ (-P1Y.1, -P1Y.2) CX,
            qAdd_comm (quadMul Δ CX (-P2Y.1, -P2Y.2)) (quadMul Δ CX (-P1Y.1, -P1Y.2)),
            ← quadMul_distrib, ← qAdd_assoc]
      have hP12 : quadAdd (-P1Y.1, -P1Y.2) (-P2Y.1, -P2Y.2) =
          quadAdd (quadMul Δ (-a, 0) Y) (quadMul Δ (-a, 0) Y) := by
        have h1 : (-P1Y.1, -P1Y.2) = quadMul Δ (-a, -1) Y := by
          dsimp [P1Y]; rw [← qNeg_mul]
        have h2 : (-P2Y.1, -P2Y.2) = quadMul Δ (-a, 1) Y := by
          dsimp [P2Y]; rw [← qNeg_mul, neg_neg_r]
        rw [h1, h2, ← qMul_distrib_r, ← qMul_distrib_r]
        congr 1
        dsimp [quadAdd]; apply Prod.ext
        · rfl
        · rw [neg_add_cancel, add_zero]
      have hPprod : quadMul Δ P1Y P2Y =
          (-(quadMul Δ (quadMul Δ (c, 0) (quadMul Δ (b, 0) Y)) Y).1,
           -(quadMul Δ (quadMul Δ (c, 0) (quadMul Δ (b, 0) Y)) Y).2) := by
        dsimp [P1Y, P2Y]
        have h1 : quadMul Δ (quadMul Δ (a, 1) Y) (quadMul Δ (a, -1) Y) =
            quadMul Δ (quadMul Δ (quadMul Δ (a, 1) (a, -1)) Y) Y := by
          rw [quadMul_assoc (a * a + b * c) (a, 1) Y,
              ← quadMul_assoc (a * a + b * c) Y (a, -1) Y,
              quadMul_comm (a * a + b * c) Y (a, -1),
              quadMul_assoc (a * a + b * c) (a, -1) Y Y,
              ← quadMul_assoc (a * a + b * c) (a, 1) (a, -1),
              ← quadMul_assoc (a * a + b * c) (quadMul Δ (a, 1) (a, -1)) Y Y]
        rw [h1, hprod, hneg_bc, qNeg_mul, ← quadMul_assoc (a * a + b * c) (c, 0) (b, 0) Y]
      -- Now rewrite hfixC to match hFexp!
      have hfixC2 : quadAdd
            (quadMul Δ (quadMul Δ CX (a, 0)) Y)
            (quadMul Δ (quadMul Δ (c, 0) (quadMul Δ (b, 0) Y)) Y) =
          quadAdd
            (quadMul Δ CX CX)
            (quadMul Δ CX (quadMul Δ (-a, 0) Y)) := by
        rw [quadMul_distrib, qMul_distrib_r, quadMul_distrib] at hfixC
        rw [hCX]
        have hCA : quadMul Δ (c, 0) (quadMul Δ (a, 0) X) = quadMul Δ (quadMul Δ (c, 0) X) (a, 0) := by
          rw [quadMul_comm Δ (a, 0) X, ← quadMul_assoc]
        rw [hCA] at hfixC
        exact hfixC
      have hneg_CXAY : quadMul Δ CX (quadMul Δ (-a, 0) Y) =
          (-(quadMul Δ (quadMul Δ CX (a, 0)) Y).1,
           -(quadMul Δ (quadMul Δ CX (a, 0)) Y).2) := by
        rw [← quadMul_assoc, quadMul_comm Δ CX (-a, 0),
            show (-a, (0 : k)) = (-a, -(0 : k)) from by rw [neg_zero_r],
            qNeg_mul (a, 0) CX, quadMul_comm Δ (a, 0) CX, qNeg_mul]
      rw [hFexp, hP12, quadMul_distrib, ← qAdd_assoc, ← hfixC2, hPprod]
      rw [qAdd_assoc (quadMul Δ (quadMul Δ CX (a, 0)) Y),
          qAdd_comm (quadMul Δ (quadMul Δ (c, 0) (quadMul Δ (b, 0) Y)) Y)
            (quadMul Δ CX (quadMul Δ (-a, 0) Y)),
          ← qAdd_assoc (quadMul Δ (quadMul Δ CX (a, 0)) Y),
          hneg_CXAY, qAdd_neg,
          qAdd_comm (0, 0), qAdd_zero, qAdd_neg]
    rcases quadMul_eq_zero hns hF with h1 | h2'
    · left
      exact hqSub_zero _ _ h1
    · right
      exact hqSub_zero _ _ h2'

/-! ### Part 3: Unordered finite field 𝔽₃ witness -/

private inductive F3
  | z0 | z1 | z2
  deriving DecidableEq

private def F3.add : F3 → F3 → F3
  | .z0, x => x
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

private def F3.neg : F3 → F3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

private def F3.mul : F3 → F3 → F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, x => x
  | x, .z1 => x
  | .z2, .z2 => .z1

private def F3.inv : F3 → F3
  | .z0 => .z0
  | .z1 => .z1
  | .z2 => .z2

private def F3.fromNat (n : Nat) : F3 :=
  match n % 3 with
  | 0 => .z0
  | 1 => .z1
  | _ => .z2

private def F3.fromInt : Int → F3
  | Int.ofNat n => F3.fromNat n
  | Int.negSucc n => F3.neg (F3.fromNat (n + 1))

private def F3.nsmul : Nat → F3 → F3
  | 0, _ => .z0
  | n + 1, x => F3.add (F3.nsmul n x) x

private def F3.zsmul : Int → F3 → F3
  | Int.ofNat n, x => F3.nsmul n x
  | Int.negSucc n, x => F3.neg (F3.nsmul (n + 1) x)

private theorem F3.fromNat_succ (n : Nat) :
    F3.fromNat (n + 1) = F3.add (F3.fromNat n) .z1 := by
  dsimp [F3.fromNat]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · have h' : (n + 1) % 3 = 1 := by omega
    rw [h0, h']; rfl
  · have h' : (n + 1) % 3 = 2 := by omega
    rw [h1, h']; rfl
  · have h' : (n + 1) % 3 = 0 := by omega
    rw [h2, h']; rfl



private instance : Field F3 where
  add := F3.add
  zero := .z0
  neg := F3.neg
  sub x y := F3.add x (F3.neg y)
  mul := F3.mul
  one := .z1
  inv := F3.inv
  div x y := F3.mul x (F3.inv y)
  nsmul := F3.nsmul
  zsmul := F3.zsmul
  natCast := F3.fromNat
  intCast := F3.fromInt
  qsmul q x := F3.mul (F3.mul (F3.fromInt q.num) (F3.inv (F3.fromNat q.den))) x
  nnqsmul q x := F3.mul (F3.mul (F3.fromNat q.num) (F3.inv (F3.fromNat q.den))) x
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg _ _ := rfl
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  natCast_zero := rfl
  natCast_succ := F3.fromNat_succ
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl
  exists_pair_ne := ⟨.z0, .z1, by decide⟩
  mul_inv_cancel a ha := by cases a <;> first | exact absurd rfl ha | rfl
  inv_zero := rfl
  div_eq_mul_inv _ _ := rfl
  nnratCast_def q := by
    change F3.mul (F3.fromNat q.num) (F3.inv (F3.fromNat q.den)) =
      F3.mul (F3.fromNat q.num) (F3.inv (F3.fromNat q.den))
    rfl
  ratCast_def q := by
    change F3.mul (F3.fromInt q.num) (F3.inv (F3.fromNat q.den)) =
      F3.mul (F3.fromInt q.num) (F3.inv (F3.fromNat q.den))
    rfl
  nnqsmul_def _ _ := rfl
  qsmul_def _ _ := rfl

private theorem f3_properties {k : Type} [Field k]
    (h3 : (1 : k) + 1 + 1 = 0) (helem : ∀ x : k, x = 0 ∨ x = 1 ∨ x = -1) :
    (2 : k) ≠ 0 ∧ (∀ s : k, s * s ≠ -1) ∧
    ¬ ∃ lt : k → k → Prop,
      (∀ x, ¬ lt x x) ∧
      (∀ x y z, lt x y → lt y z → lt x z) ∧
      (∀ x y z, lt x y → lt (x + z) (y + z)) ∧
      (lt 0 1 ∨ lt 1 0) := by
  have h10 : (1 : k) ≠ 0 := one_ne_zero_f
  have h2neg1 : (2 : k) = -1 := by
    rw [two_eq]
    exact eq_neg_of_add_eq_zero_r h3
  have hneg1_ne0 : (-1 : k) ≠ 0 := by
    intro h0
    apply h10
    calc
      (1 : k) = -(-1) := (neg_neg_r 1).symm
      _ = -0 := by rw [h0]
      _ = 0 := neg_zero_r
  have h1_ne_neg1 : (1 : k) ≠ -1 := by
    intro h1n
    apply h10
    have h20 : (1 : k) + 1 = 0 := by
      have h := congrArg ((1 : k) + ·) h1n
      rw [add_neg_cancel_r] at h
      exact h
    rw [h20, zero_add] at h3
    exact h3
  refine ⟨?_, ?_, ?_⟩
  · rw [h2neg1]; exact hneg1_ne0
  · intro s
    rcases helem s with rfl | rfl | rfl
    · rw [zero_mul]; exact hneg1_ne0.symm
    · rw [mul_one]; exact h1_ne_neg1
    · rw [neg_mul_neg_r, mul_one]; exact h1_ne_neg1
  · rintro ⟨lt, hirr, htrans, hadd, h01 | h10'⟩
    · have h12 : lt (1 : k) (1 + 1) := by
        have h := hadd 0 1 1 h01
        rw [zero_add] at h
        exact h
      have h20 : lt ((1 : k) + 1) 0 := by
        have h := hadd 1 (1 + 1) 1 h12
        rw [h3] at h
        exact h
      exact hirr 0 (htrans 0 1 0 h01 (htrans 1 (1 + 1) 0 h12 h20))
    · have h21 : lt ((1 : k) + 1) 1 := by
        have h := hadd 1 0 1 h10'
        rw [zero_add] at h
        exact h
      have h02 : lt (0 : k) (1 + 1) := by
        have h := hadd (1 + 1) 1 1 h21
        rw [h3] at h
        exact h
      exact hirr 0 (htrans 0 (1 + 1) 0 h02 (htrans (1 + 1) 1 0 h21 h10'))

/-! ### Part 4: Multi-involution obstruction and irrationality of √2, √3, √6 -/

private theorem two_div_of_sq {p q : Int} (h : p * p = 2 * q) : p % 2 = 0 := by
  have hm : (p * p) % 2 = 0 := by rw [h]; omega
  rw [Int.mul_emod] at hm
  have h0 : p % 2 = 0 ∨ p % 2 = 1 := by omega
  rcases h0 with h0 | h1
  · exact h0
  · rw [h1] at hm; omega

private theorem three_div_of_sq {p q : Int} (h : p * p = 3 * q) : p % 3 = 0 := by
  have hm : (p * p) % 3 = 0 := by rw [h]; omega
  rw [Int.mul_emod] at hm
  have h0 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h0 with h0 | h1 | h2
  · exact h0
  · rw [h1] at hm; omega
  · rw [h2] at hm; omega

private theorem int_sq_ne_two_three_six_aux :
    ∀ (n : Nat) (p q : Int), q.natAbs = n → q ≠ 0 →
      p * p ≠ 2 * (q * q) ∧ p * p ≠ 3 * (q * q) ∧ p * p ≠ 6 * (q * q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p q hqn hq0
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hp2 : p % 2 = 0 := two_div_of_sq h
      let p' := p / 2
      have hp : p = 2 * p' := by omega
      have h1 : q * q = 2 * (p' * p') := by
        rw [hp] at h
        have h4 : (2 * p') * (2 * p') = 4 * (p' * p') := by
          rw [Int.mul_assoc, ← Int.mul_assoc p' 2 p', Int.mul_comm p' 2,
              Int.mul_assoc 2 p' p', ← Int.mul_assoc]; rfl
        rw [h4] at h; omega
      have hq2 : q % 2 = 0 := two_div_of_sq h1
      let q' := q / 2
      have hq : q = 2 * q' := by omega
      have h2 : p' * p' = 2 * (q' * q') := by
        rw [hq] at h1
        have h4 : (2 * q') * (2 * q') = 4 * (q' * q') := by
          rw [Int.mul_assoc, ← Int.mul_assoc q' 2 q', Int.mul_comm q' 2,
              Int.mul_assoc 2 q' q', ← Int.mul_assoc]; rfl
        rw [h4] at h1; omega
      have hlt : q'.natAbs < n := by omega
      have hq'0 : q' ≠ 0 := by omega
      exact (ih q'.natAbs hlt p' q' rfl hq'0).1 h2
    · intro h
      have hp3 : p % 3 = 0 := three_div_of_sq h
      let p' := p / 3
      have hp : p = 3 * p' := by omega
      have h1 : q * q = 3 * (p' * p') := by
        rw [hp] at h
        have h9 : (3 * p') * (3 * p') = 9 * (p' * p') := by
          rw [Int.mul_assoc, ← Int.mul_assoc p' 3 p', Int.mul_comm p' 3,
              Int.mul_assoc 3 p' p', ← Int.mul_assoc]; rfl
        rw [h9] at h; omega
      have hq3 : q % 3 = 0 := three_div_of_sq h1
      let q' := q / 3
      have hq : q = 3 * q' := by omega
      have h2 : p' * p' = 3 * (q' * q') := by
        rw [hq] at h1
        have h9 : (3 * q') * (3 * q') = 9 * (q' * q') := by
          rw [Int.mul_assoc, ← Int.mul_assoc q' 3 q', Int.mul_comm q' 3,
              Int.mul_assoc 3 q' q', ← Int.mul_assoc]; rfl
        rw [h9] at h1; omega
      have hlt : q'.natAbs < n := by omega
      have hq'0 : q' ≠ 0 := by omega
      exact (ih q'.natAbs hlt p' q' rfl hq'0).2.1 h2
    · intro h
      have hp2 : p % 2 = 0 := two_div_of_sq (q := 3 * (q * q)) (by omega)
      let p' := p / 2
      have hp : p = 2 * p' := by omega
      have h1 : 3 * (q * q) = 2 * (p' * p') := by
        rw [hp] at h
        have h4 : (2 * p') * (2 * p') = 4 * (p' * p') := by
          rw [Int.mul_assoc, ← Int.mul_assoc p' 2 p', Int.mul_comm p' 2,
              Int.mul_assoc 2 p' p', ← Int.mul_assoc]; rfl
        rw [h4] at h; omega
      have hq2 : q % 2 = 0 := two_div_of_sq (q := p' * p' - q * q) (by omega)
      let q' := q / 2
      have hq : q = 2 * q' := by omega
      have h2 : p' * p' = 6 * (q' * q') := by
        rw [hq] at h1
        have h4 : (2 * q') * (2 * q') = 4 * (q' * q') := by
          rw [Int.mul_assoc, ← Int.mul_assoc q' 2 q', Int.mul_comm q' 2,
              Int.mul_assoc 2 q' q', ← Int.mul_assoc]; rfl
        rw [h4] at h1; omega
      have hlt : q'.natAbs < n := by omega
      have hq'0 : q' ≠ 0 := by omega
      exact (ih q'.natAbs hlt p' q' rfl hq'0).2.2 h2

/-! ### Main theorem assembly -/

private theorem proof_main : type_of% @OMA.S_mo_224887.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- Part 1: Involution law and elliptic/hyperbolic criterion
    intro k _ a b c _ _
    refine ⟨?_, fixed_iff_sq a b c⟩
    intro p
    have hi := invAct_invol a b c p
    refine ⟨hi, ?_⟩
    rw [hi]
    dsimp [projEq1]
    rw [mul_comm (a * a + b * c) p.1, mul_assoc]
  · -- Part 2: Generalized von Staudt quadratic extension K = k(√Δ) and Galois symmetry
    intro k _ a b c h2 hns
    have hb : b ≠ 0 := by
      intro hb0; apply hns a; rw [hb0, zero_mul, add_zero]
    have hc : c ≠ 0 := by
      intro hc0; apply hns a; rw [hc0, mul_zero, add_zero]
    have hΔ : a * a + b * c ≠ 0 := by
      intro h0; apply hns 0; rw [h0, zero_mul]
    obtain ⟨hfix1, hfix2, hne12, hcomp⟩ := quad_double_points a b c h2 hns
    refine ⟨⟨hb, hc, hΔ⟩, quadMul_assoc _, quadMul_comm _, quadMul_one_left _,
            quadMul_distrib _, quadMul_inv_exists hns,
            hfix1, hfix2, hne12, hcomp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [quadConj]; rw [neg_zero_r]
    · intro ⟨x1, x2⟩ ⟨y1, y2⟩
      dsimp [quadConj, quadAdd]
      apply Prod.ext
      · rfl
      · exact neg_add_r x2 y2
    · intro ⟨x1, x2⟩ ⟨y1, y2⟩
      dsimp [quadConj, quadMul]
      apply Prod.ext <;> dsimp
      · rw [neg_mul_neg_r]
      · rw [mul_neg_r, neg_mul_r, neg_add_r]
    · intro x
      dsimp [quadConj]; rw [neg_zero_r]
    · intro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
      dsimp [quadConj, quadInvAct, quadAdd, quadMul]
      apply Prod.ext <;> apply Prod.ext <;> dsimp
      · rw [zero_mul, zero_mul, zero_mul, zero_mul]
      · rw [neg_add_r, zero_mul, add_zero, zero_mul, add_zero, mul_neg_r, mul_neg_r, add_zero, add_zero]
      · rw [zero_mul, zero_mul, zero_mul, zero_mul]
      · rw [neg_add_r, zero_mul, add_zero, zero_mul, add_zero, mul_neg_r, mul_neg_r, add_zero, add_zero]
    · dsimp [quadConj]; rw [neg_zero_r]
    · dsimp [quadConj]; rw [neg_neg_r, neg_zero_r]
  · -- Part 3a: Existence of F3
    refine ⟨F3, inferInstance, by decide, ?_⟩
    intro x
    cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · -- Part 3b: Properties of any char-3 3-element field
    intro k _ h3 helem
    exact f3_properties h3 helem
  · -- Part 4a: k(√2) still does not split (0, 3, 1)
    intro k _ h2 hns u v hmul
    dsimp [quadMul] at hmul
    have hfst := congrArg Prod.fst hmul
    have hsnd := congrArg Prod.snd hmul
    dsimp at hfst hsnd
    rw [mul_comm v u, ← two_mul_r] at hsnd
    rcases eq_zero_or_eq_zero_of_mul_eq_zero_f hsnd with h20 | huv
    · exact h2 h20
    · rcases eq_zero_or_eq_zero_of_mul_eq_zero_f huv with hu0 | hv0
      · rw [hu0, zero_mul, zero_add] at hfst
        apply (hns (2 * v)).2.2
        calc
          (2 * v) * (2 * v) = 2 * (2 * (v * v)) := by
            rw [mul_four_reassoc 2 v 2 v, mul_assoc 2 2]
          _ = 2 * 3 := by rw [hfst]
          _ = 6 := six_eq.symm
      · rw [hv0, zero_mul, mul_zero, add_zero] at hfst
        exact (hns u).2.1 hfst
  · -- Part 4b: Concrete irrationality of √2, √3, √6 over ℤ/ℚ
    intro p q hq0
    exact int_sq_ne_two_three_six_aux q.natAbs p q rfl hq0

end Mo224887Proof

theorem OMA.solution : type_of% @OMA.S_mo_224887.main :=
  Mo224887Proof.proof_main
