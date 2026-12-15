import OMAStatements.S_mo_486709

namespace OMA.P_mo_486709

open scoped BigOperators
open OMA.S_mo_486709

section Helpers

private lemma fin3_ext {K : Type*} {u v : Fin 3 → K}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext r
  match r with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

private lemma fin4_ext {K : Type*} {u v : Fin 4 → K}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  funext r
  match r with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private lemma dot_fin3 {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dot, Fin.sum_univ_three]

private lemma dot_comm3 {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    dot u v = dot v u := by
  rw [dot_fin3, dot_fin3, mul_comm (u 0), mul_comm (u 1), mul_comm (u 2)]

private lemma two_ne_zero_ord {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (2 : K) ≠ 0 := by
  have h : (0 : K) < 1 + 1 := add_pos zero_lt_one zero_lt_one
  rw [one_add_one_eq_two] at h
  exact ne_of_gt h

private lemma half_mul_two {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a : K) :
    (1 / 2 : K) * (a + a) = a := by
  rw [← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero_ord, one_mul]

private lemma lagrange3_eq {K : Type*} [CommRing K] (X Y : Fin 3 → K) :
    dot X X * dot Y Y - dot X Y * dot X Y =
      (X 0 * Y 1 - X 1 * Y 0) * (X 0 * Y 1 - X 1 * Y 0) +
      (X 0 * Y 2 - X 2 * Y 0) * (X 0 * Y 2 - X 2 * Y 0) +
      (X 1 * Y 2 - X 2 * Y 1) * (X 1 * Y 2 - X 2 * Y 1) := by
  rw [dot_fin3, dot_fin3, dot_fin3]
  have h1 : ∀ a b c d : K, (a * d - b * c) * (a * d - b * c) =
      a * a * (d * d) + b * b * (c * c) - (a * c * (b * d) + b * d * (a * c)) := by
    intro a b c d
    rw [sub_mul, mul_sub, mul_sub]
    have t1 : a * d * (a * d) = a * a * (d * d) := by ac_rfl
    have t2 : b * c * (b * c) = b * b * (c * c) := by ac_rfl
    have t3 : a * d * (b * c) = a * c * (b * d) := by ac_rfl
    have t4 : b * c * (a * d) = b * d * (a * c) := by ac_rfl
    rw [t1, t2, t3, t4]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  rw [h1 (X 0) (X 1) (Y 0) (Y 1), h1 (X 0) (X 2) (Y 0) (Y 2), h1 (X 1) (X 2) (Y 1) (Y 2)]
  -- Expand LHS cleanly
  have hL : (X 0 * X 0 + X 1 * X 1 + X 2 * X 2) * (Y 0 * Y 0 + Y 1 * Y 1 + Y 2 * Y 2) =
      (X 0 * X 0 * (Y 0 * Y 0) + X 1 * X 1 * (Y 1 * Y 1) + X 2 * X 2 * (Y 2 * Y 2)) +
      ((X 0 * X 0 * (Y 1 * Y 1) + X 1 * X 1 * (Y 0 * Y 0)) +
       (X 0 * X 0 * (Y 2 * Y 2) + X 2 * X 2 * (Y 0 * Y 0)) +
       (X 1 * X 1 * (Y 2 * Y 2) + X 2 * X 2 * (Y 1 * Y 1))) := by
    simp only [add_mul, mul_add]
    ac_rfl
  have hR : (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2) * (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2) =
      (X 0 * X 0 * (Y 0 * Y 0) + X 1 * X 1 * (Y 1 * Y 1) + X 2 * X 2 * (Y 2 * Y 2)) +
      ((X 0 * Y 0 * (X 1 * Y 1) + X 1 * Y 1 * (X 0 * Y 0)) +
       (X 0 * Y 0 * (X 2 * Y 2) + X 2 * Y 2 * (X 0 * Y 0)) +
       (X 1 * Y 1 * (X 2 * Y 2) + X 2 * Y 2 * (X 1 * Y 1))) := by
    have sq : ∀ a b : K, a * b * (a * b) = a * a * (b * b) := by
      intro a b; rw [mul_assoc, mul_left_comm b a b, ← mul_assoc]
    simp only [add_mul, mul_add, sq]
    ac_rfl
  rw [hL, hR, add_sub_add_left_eq_sub]
  simp only [sub_eq_add_neg, neg_add]
  ac_rfl

private lemma lagrange3_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (X Y : Fin 3 → K) :
    0 ≤ dot X X * dot Y Y - dot X Y * dot X Y := by
  rw [lagrange3_eq]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

end Helpers

section Part1SO3

private lemma cross3_eval0 {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [cross3]

private lemma cross3_eval1 {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [cross3]

private lemma cross3_eval2 {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [cross3]

private lemma cross3_triple {K : Type*} [CommRing K] (u v w : Fin 3 → K) :
    cross3 (cross3 u v) w = dot u w • v - dot v w • u := by
  apply fin3_ext
  · simp only [cross3_eval0, cross3_eval1, cross3_eval2, dot_fin3, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    simp only [sub_eq_add_neg, add_mul, neg_mul, neg_add, neg_neg]
    have c1 : u 2 * v 0 * w 2 = u 2 * w 2 * v 0 := by ac_rfl
    have c2 : u 0 * v 2 * w 2 = v 2 * w 2 * u 0 := by ac_rfl
    have c3 : u 0 * v 1 * w 1 = v 1 * w 1 * u 0 := by ac_rfl
    have c4 : u 1 * v 0 * w 1 = u 1 * w 1 * v 0 := by ac_rfl
    have c5 : u 0 * w 0 * v 0 + -(v 0 * w 0 * u 0) = 0 := by
      have : v 0 * w 0 * u 0 = u 0 * w 0 * v 0 := by ac_rfl
      rw [this, add_neg_cancel]
    rw [c1, c2, c3, c4]
    calc u 2 * w 2 * v 0 + -(v 2 * w 2 * u 0) + (-(v 1 * w 1 * u 0) + u 1 * w 1 * v 0)
        = (u 0 * w 0 * v 0 + -(v 0 * w 0 * u 0)) +
          (u 2 * w 2 * v 0 + -(v 2 * w 2 * u 0) + (-(v 1 * w 1 * u 0) + u 1 * w 1 * v 0)) := by
            rw [c5, zero_add]
      _ = u 0 * w 0 * v 0 + u 1 * w 1 * v 0 + u 2 * w 2 * v 0 +
          (-(v 0 * w 0 * u 0) + -(v 1 * w 1 * u 0) + -(v 2 * w 2 * u 0)) := by ac_rfl
  · simp only [cross3_eval0, cross3_eval1, cross3_eval2, dot_fin3, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    simp only [sub_eq_add_neg, add_mul, neg_mul, neg_add, neg_neg]
    have c1 : u 0 * v 1 * w 0 = u 0 * w 0 * v 1 := by ac_rfl
    have c2 : u 1 * v 0 * w 0 = v 0 * w 0 * u 1 := by ac_rfl
    have c3 : u 1 * v 2 * w 2 = v 2 * w 2 * u 1 := by ac_rfl
    have c4 : u 2 * v 1 * w 2 = u 2 * w 2 * v 1 := by ac_rfl
    have c5 : u 1 * w 1 * v 1 + -(v 1 * w 1 * u 1) = 0 := by
      have : v 1 * w 1 * u 1 = u 1 * w 1 * v 1 := by ac_rfl
      rw [this, add_neg_cancel]
    rw [c1, c2, c3, c4]
    calc u 0 * w 0 * v 1 + -(v 0 * w 0 * u 1) + (-(v 2 * w 2 * u 1) + u 2 * w 2 * v 1)
        = (u 1 * w 1 * v 1 + -(v 1 * w 1 * u 1)) +
          (u 0 * w 0 * v 1 + -(v 0 * w 0 * u 1) + (-(v 2 * w 2 * u 1) + u 2 * w 2 * v 1)) := by
            rw [c5, zero_add]
      _ = u 0 * w 0 * v 1 + u 1 * w 1 * v 1 + u 2 * w 2 * v 1 +
          (-(v 0 * w 0 * u 1) + -(v 1 * w 1 * u 1) + -(v 2 * w 2 * u 1)) := by ac_rfl
  · simp only [cross3_eval0, cross3_eval1, cross3_eval2, dot_fin3, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    simp only [sub_eq_add_neg, add_mul, neg_mul, neg_add, neg_neg]
    have c1 : u 1 * v 2 * w 1 = u 1 * w 1 * v 2 := by ac_rfl
    have c2 : u 2 * v 1 * w 1 = v 1 * w 1 * u 2 := by ac_rfl
    have c3 : u 2 * v 0 * w 0 = v 0 * w 0 * u 2 := by ac_rfl
    have c4 : u 0 * v 2 * w 0 = u 0 * w 0 * v 2 := by ac_rfl
    have c5 : u 2 * w 2 * v 2 + -(v 2 * w 2 * u 2) = 0 := by
      have : v 2 * w 2 * u 2 = u 2 * w 2 * v 2 := by ac_rfl
      rw [this, add_neg_cancel]
    rw [c1, c2, c3, c4]
    calc u 1 * w 1 * v 2 + -(v 1 * w 1 * u 2) + (-(v 0 * w 0 * u 2) + u 0 * w 0 * v 2)
        = (u 2 * w 2 * v 2 + -(v 2 * w 2 * u 2)) +
          (u 1 * w 1 * v 2 + -(v 1 * w 1 * u 2) + (-(v 0 * w 0 * u 2) + u 0 * w 0 * v 2)) := by
            rw [c5, zero_add]
      _ = u 0 * w 0 * v 2 + u 1 * w 1 * v 2 + u 2 * w 2 * v 2 +
          (-(v 0 * w 0 * u 2) + -(v 1 * w 1 * u 2) + -(v 2 * w 2 * u 2)) := by ac_rfl

private lemma cross3_isLieAlgebra {K : Type*} [CommRing K] :
    isLieAlgebra (cross3 (K := K)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro u
    refine ⟨?_, ?_⟩
    · intro v1 v2
      apply fin3_ext
      · simp only [cross3_eval0, Pi.add_apply, mul_add, sub_eq_add_neg, neg_add]; ac_rfl
      · simp only [cross3_eval1, Pi.add_apply, mul_add, sub_eq_add_neg, neg_add]; ac_rfl
      · simp only [cross3_eval2, Pi.add_apply, mul_add, sub_eq_add_neg, neg_add]; ac_rfl
    · intro c v
      apply fin3_ext
      · simp only [cross3_eval0, Pi.smul_apply, smul_eq_mul, mul_sub]; rw [mul_left_comm c, mul_left_comm c]
      · simp only [cross3_eval1, Pi.smul_apply, smul_eq_mul, mul_sub]; rw [mul_left_comm c, mul_left_comm c]
      · simp only [cross3_eval2, Pi.smul_apply, smul_eq_mul, mul_sub]; rw [mul_left_comm c, mul_left_comm c]
  · intro v
    refine ⟨?_, ?_⟩
    · intro u1 u2
      apply fin3_ext
      · simp only [cross3_eval0, Pi.add_apply, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
      · simp only [cross3_eval1, Pi.add_apply, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
      · simp only [cross3_eval2, Pi.add_apply, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
    · intro c u
      apply fin3_ext
      · simp only [cross3_eval0, Pi.smul_apply, smul_eq_mul, mul_sub, mul_assoc]
      · simp only [cross3_eval1, Pi.smul_apply, smul_eq_mul, mul_sub, mul_assoc]
      · simp only [cross3_eval2, Pi.smul_apply, smul_eq_mul, mul_sub, mul_assoc]
  · intro u
    apply fin3_ext
    · simp [cross3_eval0, mul_comm]
    · simp [cross3_eval1, mul_comm]
    · simp [cross3_eval2, mul_comm]
  · intro u v w
    rw [cross3_triple, cross3_triple, cross3_triple]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      dot_comm3 v u, dot_comm3 w u, dot_comm3 w v]
    simp only [sub_eq_add_neg]
    calc dot u w * v i + -(dot v w * u i) + (dot u v * w i + -(dot u w * v i)) +
          (dot v w * u i + -(dot u v * w i))
        = (dot u w * v i + -(dot u w * v i)) + (dot v w * u i + -(dot v w * u i)) +
          (dot u v * w i + -(dot u v * w i)) := by ac_rfl
      _ = 0 := by simp

private lemma dot_cross3_left {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    dot (cross3 u v) u = 0 := by
  rw [dot_fin3, cross3_eval0, cross3_eval1, cross3_eval2]
  simp only [sub_eq_add_neg, add_mul, neg_mul]
  have c1 : u 2 * v 0 * u 1 = u 1 * v 0 * u 2 := by ac_rfl
  have c2 : u 0 * v 2 * u 1 = u 1 * v 2 * u 0 := by ac_rfl
  have c3 : u 0 * v 1 * u 2 = u 2 * v 1 * u 0 := by ac_rfl
  rw [c1, c2, c3]
  calc u 1 * v 2 * u 0 + -(u 2 * v 1 * u 0) + (u 1 * v 0 * u 2 + -(u 1 * v 2 * u 0)) +
        (u 2 * v 1 * u 0 + -(u 1 * v 0 * u 2))
      = (u 1 * v 2 * u 0 + -(u 1 * v 2 * u 0)) + (u 2 * v 1 * u 0 + -(u 2 * v 1 * u 0)) +
        (u 1 * v 0 * u 2 + -(u 1 * v 0 * u 2)) := by ac_rfl
    _ = 0 := by simp

private lemma dot_cross3_right {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    dot (cross3 u v) v = 0 := by
  rw [dot_fin3, cross3_eval0, cross3_eval1, cross3_eval2]
  simp only [sub_eq_add_neg, add_mul, neg_mul]
  have c1 : u 1 * v 2 * v 0 = u 1 * v 0 * v 2 := by ac_rfl
  have c2 : u 2 * v 1 * v 0 = u 2 * v 0 * v 1 := by ac_rfl
  have c3 : u 0 * v 2 * v 1 = u 0 * v 1 * v 2 := by ac_rfl
  rw [c1, c2, c3]
  calc u 1 * v 0 * v 2 + -(u 2 * v 0 * v 1) + (u 2 * v 0 * v 1 + -(u 0 * v 1 * v 2)) +
        (u 0 * v 1 * v 2 + -(u 1 * v 0 * v 2))
      = (u 1 * v 0 * v 2 + -(u 1 * v 0 * v 2)) + (u 2 * v 0 * v 1 + -(u 2 * v 0 * v 1)) +
        (u 0 * v 1 * v 2 + -(u 0 * v 1 * v 2)) := by ac_rfl
    _ = 0 := by simp

private lemma cross3_ne_zero_of_linIndep {K : Type*} [Field K]
    (u v : Fin 3 → K)
    (hind : ∀ c1 c2 : K, c1 • u + c2 • v = 0 → c1 = 0 ∧ c2 = 0) :
    cross3 u v ≠ 0 := by
  intro hcr
  have h0 : u 1 * v 2 = u 2 * v 1 := sub_eq_zero.mp (by have := congrFun hcr 0; simpa [cross3_eval0] using this)
  have h1 : u 2 * v 0 = u 0 * v 2 := sub_eq_zero.mp (by have := congrFun hcr 1; simpa [cross3_eval1] using this)
  have h2 : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp (by have := congrFun hcr 2; simpa [cross3_eval2] using this)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hcomb : (1 : K) • u + (0 : K) • v = 0 := by rw [hu0]; funext i; simp
    exact one_ne_zero (hind 1 0 hcomb).1
  by_cases hu0 : u 0 ≠ 0
  · have hcomb : (-v 0) • u + (u 0) • v = 0 := by
      apply fin3_ext
      · simp [mul_comm, neg_add_cancel]
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul]
        rw [mul_comm (v 0) (u 1), ← h2, neg_add_cancel]
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul]
        rw [mul_comm (v 0) (u 2), h1, neg_add_cancel]
    exact hu0 (hind (-v 0) (u 0) hcomb).2
  · by_cases hu1 : u 1 ≠ 0
    · have hcomb : (-v 1) • u + (u 1) • v = 0 := by
        apply fin3_ext
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul]
          rw [mul_comm (v 1) (u 0), h2, neg_add_cancel]
        · simp [mul_comm, neg_add_cancel]
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul]
          rw [mul_comm (v 1) (u 2), ← h0, neg_add_cancel]
      exact hu1 (hind (-v 1) (u 1) hcomb).2
    · have hu2 : u 2 ≠ 0 := by
        intro hu2
        apply hu_ne
        apply fin3_ext
        · exact not_not.mp hu0
        · exact not_not.mp hu1
        · exact hu2
      have hcomb : (-v 2) • u + (u 2) • v = 0 := by
        apply fin3_ext
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul]
          rw [mul_comm (v 2) (u 0), ← h1, neg_add_cancel]
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul]
          rw [mul_comm (v 2) (u 1), h0, neg_add_cancel]
        · simp [mul_comm, neg_add_cancel]
      exact hu2 (hind (-v 2) (u 2) hcomb).2

private lemma so3_no_2d_subalgebra {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u v : Fin 3 → K)
    (hind : ∀ c1 c2 : K, c1 • u + c2 • v = 0 → c1 = 0 ∧ c2 = 0) :
    cross3 u v ≠ 0 ∧
    ∀ c1 c2 c3 : K, c1 • u + c2 • v + c3 • cross3 u v = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have hcr : cross3 u v ≠ 0 := cross3_ne_zero_of_linIndep u v hind
  refine ⟨hcr, ?_⟩
  intro c1 c2 c3 hcomb
  have hdot : dot (c1 • u + c2 • v + c3 • cross3 u v) (cross3 u v) = 0 := by
    rw [hcomb]; simp [dot]
  have hexp : dot (c1 • u + c2 • v + c3 • cross3 u v) (cross3 u v) =
      c1 * dot u (cross3 u v) + c2 * dot v (cross3 u v) + c3 * dot (cross3 u v) (cross3 u v) := by
    simp only [dot_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add, mul_assoc]
    ac_rfl
  rw [hexp, dot_comm3 u, dot_comm3 v, dot_cross3_left, dot_cross3_right,
      mul_zero, mul_zero, zero_add, zero_add] at hdot
  have hpos : 0 < dot (cross3 u v) (cross3 u v) := by
    rw [dot_fin3]
    by_cases h0 : cross3 u v 0 ≠ 0
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)) (mul_self_nonneg _)
    · by_cases h1 : cross3 u v 1 ≠ 0
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)) (mul_self_nonneg _)
      · have h2 : cross3 u v 2 ≠ 0 := by
          intro h2
          apply hcr
          exact fin3_ext (not_not.mp h0) (not_not.mp h1) h2
        exact add_pos_of_nonneg_of_pos
          (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_pos.mpr h2)
  have hc3 : c3 = 0 := by
    rcases mul_eq_zero.mp hdot with hc3 | h0
    · exact hc3
    · exact False.elim (ne_of_gt hpos h0)
  rw [hc3] at hcomb
  have hcomb2 : c1 • u + c2 • v = 0 := by
    funext i
    have := congrFun hcomb i
    simpa using this
  have ⟨hc1, hc2⟩ := hind c1 c2 hcomb2
  exact ⟨hc1, hc2, hc3⟩

end Part1SO3

section Part2Iso4

private lemma iso4_eval0 {K : Type*} [CommRing K] (a b c tau : K) (X Y : Fin 4 → K) :
    iso4Bracket a b c tau X Y 0 = c * (X 1 * Y 2 - Y 1 * X 2) := by
  simp [iso4Bracket]

private lemma iso4_eval1 {K : Type*} [CommRing K] (a b c tau : K) (X Y : Fin 4 → K) :
    iso4Bracket a b c tau X Y 1 =
      -(X 0 * Y 2 - Y 0 * X 2) + a * (X 3 * Y 1 - Y 3 * X 1) - b * (X 3 * Y 2 - Y 3 * X 2) := by
  simp [iso4Bracket]

private lemma iso4_eval2 {K : Type*} [CommRing K] (a b c tau : K) (X Y : Fin 4 → K) :
    iso4Bracket a b c tau X Y 2 =
      (X 0 * Y 1 - Y 0 * X 1) + b * (X 3 * Y 1 - Y 3 * X 1) + a * (X 3 * Y 2 - Y 3 * X 2) := by
  simp [iso4Bracket]

private lemma iso4_eval3 {K : Type*} [CommRing K] (a b c tau : K) (X Y : Fin 4 → K) :
    iso4Bracket a b c tau X Y 3 = tau * (X 1 * Y 2 - Y 1 * X 2) := by
  simp [iso4Bracket]

private lemma iso4_adJ {K : Type*} [CommRing K] (a b c tau : K) :
    iso4Bracket a b c tau (stdBasis 0) (stdBasis 1) = stdBasis 2 ∧
    iso4Bracket a b c tau (stdBasis 0) (stdBasis 2) = -stdBasis 1 ∧
    iso4Bracket a b c tau (stdBasis 0) (stdBasis 3) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply fin4_ext <;> simp [iso4_eval0, iso4_eval1, iso4_eval2, iso4_eval3, stdBasis]
  · apply fin4_ext <;> simp [iso4_eval0, iso4_eval1, iso4_eval2, iso4_eval3, stdBasis]
  · apply fin4_ext <;> simp [iso4_eval0, iso4_eval1, iso4_eval2, iso4_eval3, stdBasis]

private lemma iso4_bilinear {K : Type*} [CommRing K] (a b c tau : K) :
    isBilinearOp (iso4Bracket a b c tau) := by
  refine ⟨?_, ?_⟩
  · intro X
    refine ⟨?_, ?_⟩
    · intro Y1 Y2
      apply fin4_ext
      · simp only [iso4_eval0, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
      · simp only [iso4_eval1, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      · simp only [iso4_eval2, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
      · simp only [iso4_eval3, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
    · intro s Y
      apply fin4_ext
      · simp only [iso4_eval0, Pi.smul_apply, smul_eq_mul, mul_sub]
        have h1 : c * (X 1 * (s * Y 2)) = s * (c * (X 1 * Y 2)) := by ac_rfl
        have h2 : c * (s * Y 1 * X 2) = s * (c * (Y 1 * X 2)) := by ac_rfl
        rw [h1, h2]
      · simp only [iso4_eval1, Pi.smul_apply, smul_eq_mul, mul_sub, mul_add, mul_neg]
        have h1 : X 0 * (s * Y 2) = s * (X 0 * Y 2) := by ac_rfl
        have h2 : s * Y 0 * X 2 = s * (Y 0 * X 2) := by ac_rfl
        have h3 : a * (X 3 * (s * Y 1)) = s * (a * (X 3 * Y 1)) := by ac_rfl
        have h4 : a * (s * Y 3 * X 1) = s * (a * (Y 3 * X 1)) := by ac_rfl
        have h5 : b * (X 3 * (s * Y 2)) = s * (b * (X 3 * Y 2)) := by ac_rfl
        have h6 : b * (s * Y 3 * X 2) = s * (b * (Y 3 * X 2)) := by ac_rfl
        rw [h1, h2, h3, h4, h5, h6]
      · simp only [iso4_eval2, Pi.smul_apply, smul_eq_mul, mul_sub, mul_add]
        have h1 : X 0 * (s * Y 1) = s * (X 0 * Y 1) := by ac_rfl
        have h2 : s * Y 0 * X 1 = s * (Y 0 * X 1) := by ac_rfl
        have h3 : b * (X 3 * (s * Y 1)) = s * (b * (X 3 * Y 1)) := by ac_rfl
        have h4 : b * (s * Y 3 * X 1) = s * (b * (Y 3 * X 1)) := by ac_rfl
        have h5 : a * (X 3 * (s * Y 2)) = s * (a * (X 3 * Y 2)) := by ac_rfl
        have h6 : a * (s * Y 3 * X 2) = s * (a * (Y 3 * X 2)) := by ac_rfl
        rw [h1, h2, h3, h4, h5, h6]
      · simp only [iso4_eval3, Pi.smul_apply, smul_eq_mul, mul_sub]
        have h1 : tau * (X 1 * (s * Y 2)) = s * (tau * (X 1 * Y 2)) := by ac_rfl
        have h2 : tau * (s * Y 1 * X 2) = s * (tau * (Y 1 * X 2)) := by ac_rfl
        rw [h1, h2]
  · intro Y
    refine ⟨?_, ?_⟩
    · intro X1 X2
      apply fin4_ext
      · simp only [iso4_eval0, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
      · simp only [iso4_eval1, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      · simp only [iso4_eval2, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
      · simp only [iso4_eval3, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
    · intro s X
      apply fin4_ext
      · simp only [iso4_eval0, Pi.smul_apply, smul_eq_mul, mul_sub]
        have h1 : c * (s * X 1 * Y 2) = s * (c * (X 1 * Y 2)) := by ac_rfl
        have h2 : c * (Y 1 * (s * X 2)) = s * (c * (Y 1 * X 2)) := by ac_rfl
        rw [h1, h2]
      · simp only [iso4_eval1, Pi.smul_apply, smul_eq_mul, mul_sub, mul_add, mul_neg]
        have h1 : s * X 0 * Y 2 = s * (X 0 * Y 2) := by ac_rfl
        have h2 : Y 0 * (s * X 2) = s * (Y 0 * X 2) := by ac_rfl
        have h3 : a * (s * X 3 * Y 1) = s * (a * (X 3 * Y 1)) := by ac_rfl
        have h4 : a * (Y 3 * (s * X 1)) = s * (a * (Y 3 * X 1)) := by ac_rfl
        have h5 : b * (s * X 3 * Y 2) = s * (b * (X 3 * Y 2)) := by ac_rfl
        have h6 : b * (Y 3 * (s * X 2)) = s * (b * (Y 3 * X 2)) := by ac_rfl
        rw [h1, h2, h3, h4, h5, h6]
      · simp only [iso4_eval2, Pi.smul_apply, smul_eq_mul, mul_sub, mul_add]
        have h1 : s * X 0 * Y 1 = s * (X 0 * Y 1) := by ac_rfl
        have h2 : Y 0 * (s * X 1) = s * (Y 0 * X 1) := by ac_rfl
        have h3 : b * (s * X 3 * Y 1) = s * (b * (X 3 * Y 1)) := by ac_rfl
        have h4 : b * (Y 3 * (s * X 1)) = s * (b * (Y 3 * X 1)) := by ac_rfl
        have h5 : a * (s * X 3 * Y 2) = s * (a * (X 3 * Y 2)) := by ac_rfl
        have h6 : a * (Y 3 * (s * X 2)) = s * (a * (Y 3 * X 2)) := by ac_rfl
        rw [h1, h2, h3, h4, h5, h6]
      · simp only [iso4_eval3, Pi.smul_apply, smul_eq_mul, mul_sub]
        have h1 : tau * (s * X 1 * Y 2) = s * (tau * (X 1 * Y 2)) := by ac_rfl
        have h2 : tau * (Y 1 * (s * X 2)) = s * (tau * (Y 1 * X 2)) := by ac_rfl
        rw [h1, h2]

private lemma iso4_alt {K : Type*} [CommRing K] (a b c tau : K) (X : Fin 4 → K) :
    iso4Bracket a b c tau X X = 0 := by
  apply fin4_ext
  · simp [iso4_eval0]
  · simp [iso4_eval1]
  · simp [iso4_eval2]
  · simp [iso4_eval3]

private lemma iso4_antisymm {K : Type*} [CommRing K] (a b c tau : K) (X Y : Fin 4 → K) :
    iso4Bracket a b c tau Y X = -iso4Bracket a b c tau X Y := by
  apply fin4_ext
  · simp only [iso4_eval0, Pi.neg_apply, ← mul_neg, neg_sub]
  · simp only [iso4_eval1, Pi.neg_apply]
    rw [← neg_sub (X 0 * Y 2), ← neg_sub (X 3 * Y 1), ← neg_sub (X 3 * Y 2), mul_neg, mul_neg]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
  · simp only [iso4_eval2, Pi.neg_apply]
    rw [← neg_sub (X 0 * Y 1), ← neg_sub (X 3 * Y 1), ← neg_sub (X 3 * Y 2), mul_neg, mul_neg]
    simp only [neg_add]
  · simp only [iso4_eval3, Pi.neg_apply, ← mul_neg, neg_sub]

private lemma iso4_jacobi_e123 {K : Type*} [CommRing K] (a b c tau : K) :
    let br := iso4Bracket a b c tau
    br (br (stdBasis 1) (stdBasis 2)) (stdBasis 3) +
    br (br (stdBasis 2) (stdBasis 3)) (stdBasis 1) +
    br (br (stdBasis 3) (stdBasis 1)) (stdBasis 2) =
      fun r => if r.val = 0 then a * c + a * c
               else if r.val = 3 then a * tau + a * tau
               else 0 := by
  apply fin4_ext
  · simp [iso4_eval0, iso4_eval1, iso4_eval2, stdBasis, mul_comm]
  · simp [iso4_eval0, iso4_eval1, iso4_eval2, iso4_eval3, stdBasis]
  · simp [iso4_eval0, iso4_eval1, iso4_eval2, iso4_eval3, stdBasis]
  · simp [iso4_eval1, iso4_eval2, iso4_eval3, stdBasis, mul_comm]

private lemma iso4_jacobi_basis {K : Type*} [CommRing K] (a b c tau : K)
    (hac : a * c = 0) (hatau : a * tau = 0) (i j k : Fin 4) :
    let br := iso4Bracket a b c tau
    br (br (stdBasis i) (stdBasis j)) (stdBasis k) +
    br (br (stdBasis j) (stdBasis k)) (stdBasis i) +
    br (br (stdBasis k) (stdBasis i)) (stdBasis j) = 0 := by
  intro br
  have hanti : ∀ u v, br v u = -br u v := iso4_antisymm a b c tau
  have halt : ∀ u, br u u = 0 := iso4_alt a b c tau
  have hcyc : ∀ u v w : Fin 4 → K,
      br (br u v) w + br (br v w) u + br (br w u) v =
      br (br v w) u + br (br w u) v + br (br u v) w := by
    intro u v w; funext r; simp only [Pi.add_apply]; ac_rfl
  have hswap : ∀ u v w : Fin 4 → K,
      br (br v u) w + br (br u w) v + br (br w v) u =
      -(br (br u v) w + br (br v w) u + br (br w u) v) := by
    intro u v w
    have h1 : br (br v u) w = -br (br u v) w := by
      rw [hanti u v]
      have := (iso4_bilinear a b c tau).2 w
      have hn : (-1 : K) • br u v = -br u v := by funext r; simp
      have hn2 : (-1 : K) • br (br u v) w = -br (br u v) w := by funext r; simp
      have h := this.2 (-1) (br u v)
      rwa [hn, hn2] at h
    have h2 : br (br u w) v = -br (br w u) v := by
      rw [hanti w u]
      have := (iso4_bilinear a b c tau).2 v
      have hn : (-1 : K) • br w u = -br w u := by funext r; simp
      have hn2 : (-1 : K) • br (br w u) v = -br (br w u) v := by funext r; simp
      have h := this.2 (-1) (br w u)
      rwa [hn, hn2] at h
    have h3 : br (br w v) u = -br (br v w) u := by
      rw [hanti v w]
      have := (iso4_bilinear a b c tau).2 u
      have hn : (-1 : K) • br v w = -br v w := by funext r; simp
      have hn2 : (-1 : K) • br (br v w) u = -br (br v w) u := by funext r; simp
      have h := this.2 (-1) (br v w)
      rwa [hn, hn2] at h
    rw [h1, h2, h3]
    funext r
    simp only [Pi.add_apply, Pi.neg_apply, neg_add]; ac_rfl
  have heq12 : ∀ u w : Fin 4 → K,
      br (br u u) w + br (br u w) u + br (br w u) u = 0 := by
    intro u w
    rw [halt u]
    have hz : br 0 w = 0 := by
      apply fin4_ext
      · simp [br, iso4_eval0]
      · simp [br, iso4_eval1]
      · simp [br, iso4_eval2]
      · simp [br, iso4_eval3]
    rw [hz, zero_add, hanti u w]
    have h : br (-br u w) u = -br (br u w) u := by
      have := (iso4_bilinear a b c tau).2 u
      have hn : (-1 : K) • br u w = -br u w := by funext r; simp
      have hn2 : (-1 : K) • br (br u w) u = -br (br u w) u := by funext r; simp
      have h0 := this.2 (-1) (br u w)
      rwa [hn, hn2] at h0
    rw [h, add_neg_cancel]
  have h012 : br (br (stdBasis 0) (stdBasis 1)) (stdBasis 2) +
              br (br (stdBasis 1) (stdBasis 2)) (stdBasis 0) +
              br (br (stdBasis 2) (stdBasis 0)) (stdBasis 1) = 0 := by
    apply fin4_ext <;> simp [br, iso4_eval0, iso4_eval1, iso4_eval2, iso4_eval3, stdBasis]
  have h013 : br (br (stdBasis 0) (stdBasis 1)) (stdBasis 3) +
              br (br (stdBasis 1) (stdBasis 3)) (stdBasis 0) +
              br (br (stdBasis 3) (stdBasis 0)) (stdBasis 1) = 0 := by
    apply fin4_ext <;> simp [br, iso4_eval0, iso4_eval1, iso4_eval2, iso4_eval3, stdBasis]
  have h023 : br (br (stdBasis 0) (stdBasis 2)) (stdBasis 3) +
              br (br (stdBasis 2) (stdBasis 3)) (stdBasis 0) +
              br (br (stdBasis 3) (stdBasis 0)) (stdBasis 2) = 0 := by
    apply fin4_ext <;> simp [br, iso4_eval0, iso4_eval1, iso4_eval2, iso4_eval3, stdBasis]
  have h123 : br (br (stdBasis 1) (stdBasis 2)) (stdBasis 3) +
              br (br (stdBasis 2) (stdBasis 3)) (stdBasis 1) +
              br (br (stdBasis 3) (stdBasis 1)) (stdBasis 2) = 0 := by
    rw [iso4_jacobi_e123 a b c tau, hac, hatau]
    apply fin4_ext <;> simp
  match i, j, k with
  | ⟨0, _⟩, ⟨0, _⟩, _ => exact heq12 _ _
  | ⟨1, _⟩, ⟨1, _⟩, _ => exact heq12 _ _
  | ⟨2, _⟩, ⟨2, _⟩, _ => exact heq12 _ _
  | ⟨3, _⟩, ⟨3, _⟩, _ => exact heq12 _ _
  | _, ⟨0, _⟩, ⟨0, _⟩ => rw [hcyc]; exact heq12 _ _
  | _, ⟨1, _⟩, ⟨1, _⟩ => rw [hcyc]; exact heq12 _ _
  | _, ⟨2, _⟩, ⟨2, _⟩ => rw [hcyc]; exact heq12 _ _
  | _, ⟨3, _⟩, ⟨3, _⟩ => rw [hcyc]; exact heq12 _ _
  | ⟨0, _⟩, _, ⟨0, _⟩ => rw [hcyc, hcyc]; exact heq12 _ _
  | ⟨1, _⟩, _, ⟨1, _⟩ => rw [hcyc, hcyc]; exact heq12 _ _
  | ⟨2, _⟩, _, ⟨2, _⟩ => rw [hcyc, hcyc]; exact heq12 _ _
  | ⟨3, _⟩, _, ⟨3, _⟩ => rw [hcyc, hcyc]; exact heq12 _ _
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => exact h012
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => rw [← hcyc]; exact h012
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rw [hcyc]; exact h012
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => rw [hswap]; exact neg_eq_zero.mpr h012
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => rw [hswap, hcyc]; exact neg_eq_zero.mpr h012
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rw [hswap, ← hcyc]; exact neg_eq_zero.mpr h012
  | ⟨0, _⟩, ⟨1, _⟩, ⟨3, _⟩ => exact h013
  | ⟨1, _⟩, ⟨3, _⟩, ⟨0, _⟩ => rw [← hcyc]; exact h013
  | ⟨3, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rw [hcyc]; exact h013
  | ⟨1, _⟩, ⟨0, _⟩, ⟨3, _⟩ => rw [hswap]; exact neg_eq_zero.mpr h013
  | ⟨0, _⟩, ⟨3, _⟩, ⟨1, _⟩ => rw [hswap, hcyc]; exact neg_eq_zero.mpr h013
  | ⟨3, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rw [hswap, ← hcyc]; exact neg_eq_zero.mpr h013
  | ⟨0, _⟩, ⟨2, _⟩, ⟨3, _⟩ => exact h023
  | ⟨2, _⟩, ⟨3, _⟩, ⟨0, _⟩ => rw [← hcyc]; exact h023
  | ⟨3, _⟩, ⟨0, _⟩, ⟨2, _⟩ => rw [hcyc]; exact h023
  | ⟨2, _⟩, ⟨0, _⟩, ⟨3, _⟩ => rw [hswap]; exact neg_eq_zero.mpr h023
  | ⟨0, _⟩, ⟨3, _⟩, ⟨2, _⟩ => rw [hswap, hcyc]; exact neg_eq_zero.mpr h023
  | ⟨3, _⟩, ⟨2, _⟩, ⟨0, _⟩ => rw [hswap, ← hcyc]; exact neg_eq_zero.mpr h023
  | ⟨1, _⟩, ⟨2, _⟩, ⟨3, _⟩ => exact h123
  | ⟨2, _⟩, ⟨3, _⟩, ⟨1, _⟩ => rw [← hcyc]; exact h123
  | ⟨3, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rw [hcyc]; exact h123
  | ⟨2, _⟩, ⟨1, _⟩, ⟨3, _⟩ => rw [hswap]; exact neg_eq_zero.mpr h123
  | ⟨1, _⟩, ⟨3, _⟩, ⟨2, _⟩ => rw [hswap, hcyc]; exact neg_eq_zero.mpr h123
  | ⟨3, _⟩, ⟨2, _⟩, ⟨1, _⟩ => rw [hswap, ← hcyc]; exact neg_eq_zero.mpr h123
  | ⟨n + 4, h⟩, _, _ => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 n))
  | _, ⟨n + 4, h⟩, _ => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 n))
  | _, _, ⟨n + 4, h⟩ => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 n))

private lemma fin4_expand {K : Type*} [CommRing K] (X : Fin 4 → K) :
    X = X 0 • stdBasis 0 + X 1 • stdBasis 1 + X 2 • stdBasis 2 + X 3 • stdBasis 3 := by
  apply fin4_ext <;> simp [stdBasis]

private lemma iso4_isLieAlgebra_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c tau : K) :
    isLieAlgebra (iso4Bracket a b c tau) ↔ a * c = 0 ∧ a * tau = 0 := by
  constructor
  · intro hlie
    have hj := hlie.2.2 (stdBasis 1) (stdBasis 2) (stdBasis 3)
    rw [iso4_jacobi_e123 a b c tau] at hj
    have h0 : a * c + a * c = 0 := by
      have := congrFun hj 0
      simpa using this
    have h3 : a * tau + a * tau = 0 := by
      have := congrFun hj 3
      simpa using this
    rw [← two_mul] at h0 h3
    exact ⟨(mul_eq_zero.mp h0).resolve_left two_ne_zero_ord,
           (mul_eq_zero.mp h3).resolve_left two_ne_zero_ord⟩
  · rintro ⟨hac, hatau⟩
    refine ⟨iso4_bilinear a b c tau, iso4_alt a b c tau, ?_⟩
    let br := iso4Bracket a b c tau
    let J : (Fin 4 → K) → (Fin 4 → K) → (Fin 4 → K) → (Fin 4 → K) :=
      fun X Y Z => br (br X Y) Z + br (br Y Z) X + br (br Z X) Y
    have hbil := iso4_bilinear a b c tau
    have hJadd1 : ∀ X1 X2 Y Z, J (X1 + X2) Y Z = J X1 Y Z + J X2 Y Z := by
      intro X1 X2 Y Z
      have b1 : br (X1 + X2) Y = br X1 Y + br X2 Y := (hbil.2 Y).1 X1 X2
      have b2 : br (br X1 Y + br X2 Y) Z = br (br X1 Y) Z + br (br X2 Y) Z := (hbil.2 Z).1 _ _
      have b3 : br (br Y Z) (X1 + X2) = br (br Y Z) X1 + br (br Y Z) X2 := (hbil.1 (br Y Z)).1 X1 X2
      have b4 : br Z (X1 + X2) = br Z X1 + br Z X2 := (hbil.1 Z).1 X1 X2
      have b5 : br (br Z X1 + br Z X2) Y = br (br Z X1) Y + br (br Z X2) Y := (hbil.2 Y).1 _ _
      simp only [J, b1, b2, b3, b4, b5]
      funext r; simp only [Pi.add_apply]; ac_rfl
    have hJsmul1 : ∀ (s : K) X Y Z, J (s • X) Y Z = s • J X Y Z := by
      intro s X Y Z
      have b1 : br (s • X) Y = s • br X Y := (hbil.2 Y).2 s X
      have b2 : br (s • br X Y) Z = s • br (br X Y) Z := (hbil.2 Z).2 s _
      have b3 : br (br Y Z) (s • X) = s • br (br Y Z) X := (hbil.1 (br Y Z)).2 s X
      have b4 : br Z (s • X) = s • br Z X := (hbil.1 Z).2 s X
      have b5 : br (s • br Z X) Y = s • br (br Z X) Y := (hbil.2 Y).2 s _
      simp only [J, b1, b2, b3, b4, b5]
      funext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    have hJcyc : ∀ X Y Z, J X Y Z = J Y Z X := by
      intro X Y Z; funext r; simp only [J, Pi.add_apply]; ac_rfl
    have hJbasis1 : ∀ (X : Fin 4 → K) (j k : Fin 4), J X (stdBasis j) (stdBasis k) = 0 := by
      intro X j k
      rw [fin4_expand X, hJadd1, hJadd1, hJadd1, hJsmul1, hJsmul1, hJsmul1, hJsmul1]
      have hb0 : J (stdBasis 0) (stdBasis j) (stdBasis k) = 0 :=
        iso4_jacobi_basis a b c tau hac hatau 0 j k
      have hb1 : J (stdBasis 1) (stdBasis j) (stdBasis k) = 0 :=
        iso4_jacobi_basis a b c tau hac hatau 1 j k
      have hb2 : J (stdBasis 2) (stdBasis j) (stdBasis k) = 0 :=
        iso4_jacobi_basis a b c tau hac hatau 2 j k
      have hb3 : J (stdBasis 3) (stdBasis j) (stdBasis k) = 0 :=
        iso4_jacobi_basis a b c tau hac hatau 3 j k
      change X 0 • J (stdBasis 0) (stdBasis j) (stdBasis k) +
             X 1 • J (stdBasis 1) (stdBasis j) (stdBasis k) +
             X 2 • J (stdBasis 2) (stdBasis j) (stdBasis k) +
             X 3 • J (stdBasis 3) (stdBasis j) (stdBasis k) = 0
      rw [hb0, hb1, hb2, hb3]
      funext r; simp
    have hJbasis2 : ∀ (X Y : Fin 4 → K) (k : Fin 4), J X Y (stdBasis k) = 0 := by
      intro X Y k
      rw [hJcyc X Y (stdBasis k), fin4_expand Y, hJadd1, hJadd1, hJadd1,
          hJsmul1, hJsmul1, hJsmul1, hJsmul1]
      have h0 : J (stdBasis 0) (stdBasis k) X = 0 := by rw [hJcyc, hJcyc]; exact hJbasis1 X 0 k
      have h1 : J (stdBasis 1) (stdBasis k) X = 0 := by rw [hJcyc, hJcyc]; exact hJbasis1 X 1 k
      have h2 : J (stdBasis 2) (stdBasis k) X = 0 := by rw [hJcyc, hJcyc]; exact hJbasis1 X 2 k
      have h3 : J (stdBasis 3) (stdBasis k) X = 0 := by rw [hJcyc, hJcyc]; exact hJbasis1 X 3 k
      rw [h0, h1, h2, h3]
      funext r; simp
    intro X Y Z
    change J X Y Z = 0
    rw [hJcyc, hJcyc, fin4_expand Z, hJadd1, hJadd1, hJadd1, hJsmul1, hJsmul1, hJsmul1, hJsmul1]
    have h0 : J (stdBasis 0) X Y = 0 := by rw [hJcyc]; exact hJbasis2 X Y 0
    have h1 : J (stdBasis 1) X Y = 0 := by rw [hJcyc]; exact hJbasis2 X Y 1
    have h2 : J (stdBasis 2) X Y = 0 := by rw [hJcyc]; exact hJbasis2 X Y 2
    have h3 : J (stdBasis 3) X Y = 0 := by rw [hJcyc]; exact hJbasis2 X Y 3
    rw [h0, h1, h2, h3]
    funext r; simp

end Part2Iso4

section Part3BianchiDichotomy

private lemma iso4_obstruction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (hc : 0 < c) (lam : Fin 3 → K) :
    ¬ isComplementarySubalgebra (iso4Bracket a b c 0) lam := by
  intro hsub
  let u1 : Fin 4 → K := fun i => if i.val = 0 then lam 0 else if i.val = 1 then 1 else 0
  let u2 : Fin 4 → K := fun i => if i.val = 0 then lam 1 else if i.val = 2 then 1 else 0
  have hu1 : inGraphSubspace lam u1 := by simp [inGraphSubspace, u1]
  have hu2 : inGraphSubspace lam u2 := by simp [inGraphSubspace, u2]
  have hbr := hsub u1 u2 hu1 hu2
  simp [inGraphSubspace, iso4_eval0, iso4_eval1, iso4_eval2, iso4_eval3, u1, u2] at hbr
  have hsimp : c = -(lam 0 * lam 0 + lam 1 * lam 1) := by
    rw [hbr, neg_add]
  have hle : c ≤ 0 := by
    rw [hsimp]
    exact neg_nonpos.mpr (add_nonneg (mul_self_nonneg (lam 0)) (mul_self_nonneg (lam 1)))
  exact not_lt.mpr hle hc

private lemma iso4_iso_so3_add {K : Type*} [Field K]
    (a b c tau r : K) (hac : a * c = 0) (hr : r ≠ 0) (hc : c = r * r) (htau : tau = 0) :
    (∀ X, so3AddToIso4 r b (iso4ToSO3Add r b X) = X) ∧
    (∀ p, iso4ToSO3Add r b (so3AddToIso4 r b p) = p) ∧
    (∀ X Y, iso4ToSO3Add r b (iso4Bracket a b c tau X Y) =
      (cross3 (iso4ToSO3Add r b X).1 (iso4ToSO3Add r b Y).1, 0)) := by
  have hcne : c ≠ 0 := by rw [hc]; exact mul_ne_zero hr hr
  have ha0 : a = 0 := (mul_eq_zero.mp hac).resolve_right hcne
  refine ⟨?_, ?_, ?_⟩
  · intro X
    apply fin4_ext
    · simp [so3AddToIso4, iso4ToSO3Add]
    · simp [so3AddToIso4, iso4ToSO3Add, inv_mul_cancel_left₀ hr]
    · simp [so3AddToIso4, iso4ToSO3Add, inv_mul_cancel_left₀ hr]
    · simp [so3AddToIso4, iso4ToSO3Add]
  · intro p
    rcases p with ⟨u, z⟩
    apply Prod.ext
    · apply fin3_ext
      · simp [iso4ToSO3Add, so3AddToIso4]
      · simp [iso4ToSO3Add, so3AddToIso4, mul_inv_cancel_left₀ hr]
      · simp [iso4ToSO3Add, so3AddToIso4, mul_inv_cancel_left₀ hr]
    · simp [iso4ToSO3Add, so3AddToIso4]
  · intro X Y
    have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    apply Prod.ext
    · apply fin3_ext
      · simp only [iso4ToSO3Add, cross3_eval0, iso4_eval0, iso4_eval3, hc, htau,
          Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero, h20, h21, ↓reduceIte,
          zero_mul, mul_zero, add_zero]
        have h1 : r * X 1 * (r * Y 2) = r * r * (X 1 * Y 2) := by ac_rfl
        have h2 : r * X 2 * (r * Y 1) = r * r * (Y 1 * X 2) := by ac_rfl
        rw [mul_sub, h1, h2]
      · simp only [iso4ToSO3Add, cross3_eval1, iso4_eval1, ha0,
          Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero, h20, h21, ↓reduceIte,
          zero_mul, neg_zero, add_zero, mul_add, add_mul, mul_neg, sub_eq_add_neg,
          neg_add, neg_neg]
        have h1 : r * (X 0 * Y 2) = r * Y 2 * X 0 := by ac_rfl
        have h2 : r * (Y 0 * X 2) = r * X 2 * Y 0 := by ac_rfl
        have h3 : r * (b * (X 3 * Y 2)) = r * Y 2 * (b * X 3) := by ac_rfl
        have h4 : r * (b * (Y 3 * X 2)) = r * X 2 * (b * Y 3) := by ac_rfl
        rw [h1, h2, h3, h4]
        ac_rfl
      · simp only [iso4ToSO3Add, cross3_eval2, iso4_eval2, ha0,
          Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero, h20, h21, ↓reduceIte,
          zero_mul, neg_zero, add_zero, mul_add, add_mul, mul_neg, sub_eq_add_neg,
          neg_add]
        have h1 : r * (X 0 * Y 1) = X 0 * (r * Y 1) := by ac_rfl
        have h2 : r * (Y 0 * X 1) = Y 0 * (r * X 1) := by ac_rfl
        have h3 : r * (b * (X 3 * Y 1)) = b * X 3 * (r * Y 1) := by ac_rfl
        have h4 : r * (b * (Y 3 * X 1)) = b * Y 3 * (r * X 1) := by ac_rfl
        rw [h1, h2, h3, h4]
        ac_rfl
    · simp [iso4ToSO3Add, iso4_eval3, htau]

private lemma iso4_subalg_c_zero {K : Type*} [CommRing K] (a b tau : K) :
    isComplementarySubalgebra (iso4Bracket a b 0 tau) (fun _ => 0) := by
  intro X Y _ _
  simp [inGraphSubspace, iso4_eval0]

private lemma iso4_subalg_tau_ne_zero {K : Type*} [Field K] (a b c tau : K) (htau : tau ≠ 0) :
    isComplementarySubalgebra (iso4Bracket a b c tau)
      (fun i => if i.val = 2 then c / tau else 0) := by
  intro X Y _ _
  simp only [inGraphSubspace, iso4_eval0, iso4_eval3]
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h2.symm, h21.symm, ↓reduceIte,
    zero_mul, zero_add]
  rw [← mul_assoc, div_mul_cancel₀ c htau]

private lemma iso4_subalg_c_neg {K : Type*} [CommRing K] [IsDomain K]
    (a b c r : K) (hac : a * c = 0) (hc : c = -(r * r)) :
    ∃ lam, isComplementarySubalgebra (iso4Bracket a b c 0) lam := by
  by_cases hr : r = 0
  · refine ⟨fun _ => 0, ?_⟩
    have hc0 : c = 0 := by rw [hc, hr]; simp
    rw [hc0]
    exact iso4_subalg_c_zero a b 0
  · have hcne : c ≠ 0 := by
      rw [hc]
      exact neg_ne_zero.mpr (mul_ne_zero hr hr)
    have ha0 : a = 0 := (mul_eq_zero.mp hac).resolve_right hcne
    refine ⟨fun i => if i.val = 1 then r else if i.val = 2 then -b else 0, ?_⟩
    intro X Y hX hY
    have h01 : (0 : ℕ) ≠ 1 := by decide
    have h02 : (0 : ℕ) ≠ 2 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [inGraphSubspace, Fin.val_zero, Fin.val_one, Fin.val_two,
      h01, h02, h21, ↓reduceIte, zero_mul, zero_add] at hX hY ⊢
    rw [iso4_eval0, iso4_eval2, iso4_eval3, hX, hY, ha0, hc]
    simp only [zero_mul, mul_zero, neg_zero, add_zero, neg_mul, add_mul, mul_add, mul_neg,
      sub_eq_add_neg, neg_add, neg_neg]
    have t1 : r * (r * X 2 * Y 1) = r * r * (Y 1 * X 2) := by ac_rfl
    have t2 : r * (r * Y 2 * X 1) = r * r * (X 1 * Y 2) := by ac_rfl
    have t3 : r * (b * X 3 * Y 1) = r * (b * (X 3 * Y 1)) := by ac_rfl
    have t4 : r * (b * Y 3 * X 1) = r * (b * (Y 3 * X 1)) := by ac_rfl
    rw [t1, t2, t3, t4]
    symm
    calc r * r * (Y 1 * X 2) + -(r * (b * (X 3 * Y 1))) +
          (-(r * r * (X 1 * Y 2)) + r * (b * (Y 3 * X 1))) +
          (r * (b * (X 3 * Y 1)) + -(r * (b * (Y 3 * X 1))))
        = (-(r * r * (X 1 * Y 2)) + r * r * (Y 1 * X 2)) +
          (r * (b * (X 3 * Y 1)) + -(r * (b * (X 3 * Y 1)))) +
          (r * (b * (Y 3 * X 1)) + -(r * (b * (Y 3 * X 1)))) := by ac_rfl
      _ = -(r * r * (X 1 * Y 2)) + r * r * (Y 1 * X 2) := by
            rw [add_neg_cancel, add_neg_cancel, add_zero, add_zero]

end Part3BianchiDichotomy

section Part4BianchiV

private lemma bianchiV_eval0 {K : Type*} [CommRing K] (α : K) (X Y : Fin 3 → K) :
    bianchiVBracket α X Y 0 = 0 := by
  simp [bianchiVBracket]

private lemma bianchiV_eval1 {K : Type*} [CommRing K] (α : K) (X Y : Fin 3 → K) :
    bianchiVBracket α X Y 1 = α * (X 0 * Y 1 - Y 0 * X 1) := by
  simp [bianchiVBracket]

private lemma bianchiV_eval2 {K : Type*} [CommRing K] (α : K) (X Y : Fin 3 → K) :
    bianchiVBracket α X Y 2 = α * (X 0 * Y 2 - Y 0 * X 2) := by
  simp [bianchiVBracket]

private lemma bianchiV_isLieAlgebra {K : Type*} [CommRing K] (α : K) :
    isLieAlgebra (bianchiVBracket α) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro X
    refine ⟨?_, ?_⟩
    · intro Y1 Y2
      apply fin3_ext
      · simp [bianchiV_eval0]
      · simp only [bianchiV_eval1, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
      · simp only [bianchiV_eval2, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
    · intro c Y
      apply fin3_ext
      · simp [bianchiV_eval0]
      · simp only [bianchiV_eval1, Pi.smul_apply, smul_eq_mul, mul_sub]
        have h1 : α * (X 0 * (c * Y 1)) = c * (α * (X 0 * Y 1)) := by ac_rfl
        have h2 : α * (c * Y 0 * X 1) = c * (α * (Y 0 * X 1)) := by ac_rfl
        rw [h1, h2]
      · simp only [bianchiV_eval2, Pi.smul_apply, smul_eq_mul, mul_sub]
        have h1 : α * (X 0 * (c * Y 2)) = c * (α * (X 0 * Y 2)) := by ac_rfl
        have h2 : α * (c * Y 0 * X 2) = c * (α * (Y 0 * X 2)) := by ac_rfl
        rw [h1, h2]
  · intro Y
    refine ⟨?_, ?_⟩
    · intro X1 X2
      apply fin3_ext
      · simp [bianchiV_eval0]
      · simp only [bianchiV_eval1, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
      · simp only [bianchiV_eval2, Pi.add_apply, mul_add, add_mul, sub_eq_add_neg, neg_add]; ac_rfl
    · intro c X
      apply fin3_ext
      · simp [bianchiV_eval0]
      · simp only [bianchiV_eval1, Pi.smul_apply, smul_eq_mul, mul_sub]
        have h1 : α * (c * X 0 * Y 1) = c * (α * (X 0 * Y 1)) := by ac_rfl
        have h2 : α * (Y 0 * (c * X 1)) = c * (α * (Y 0 * X 1)) := by ac_rfl
        rw [h1, h2]
      · simp only [bianchiV_eval2, Pi.smul_apply, smul_eq_mul, mul_sub]
        have h1 : α * (c * X 0 * Y 2) = c * (α * (X 0 * Y 2)) := by ac_rfl
        have h2 : α * (Y 0 * (c * X 2)) = c * (α * (Y 0 * X 2)) := by ac_rfl
        rw [h1, h2]
  · intro X
    apply fin3_ext
    · simp [bianchiV_eval0]
    · simp [bianchiV_eval1]
    · simp [bianchiV_eval2]
  · intro X Y Z
    apply fin3_ext
    · simp [bianchiV_eval0]
    · simp only [Pi.add_apply, Pi.zero_apply, bianchiV_eval0, bianchiV_eval1, zero_mul,
        sub_eq_add_neg, zero_add, mul_add, mul_neg, neg_add, neg_neg]
      have c1 : α * (Z 0 * (α * (X 0 * Y 1))) = α * (X 0 * (α * (Z 0 * Y 1))) := by ac_rfl
      have c2 : α * (Z 0 * (α * (Y 0 * X 1))) = α * (Y 0 * (α * (Z 0 * X 1))) := by ac_rfl
      have c3 : α * (X 0 * (α * (Y 0 * Z 1))) = α * (Y 0 * (α * (X 0 * Z 1))) := by ac_rfl
      rw [c1, c2, c3]
      calc -(α * (X 0 * (α * (Z 0 * Y 1)))) + α * (Y 0 * (α * (Z 0 * X 1))) +
            (-(α * (Y 0 * (α * (X 0 * Z 1)))) + α * (X 0 * (α * (Z 0 * Y 1)))) +
            (-(α * (Y 0 * (α * (Z 0 * X 1)))) + α * (Y 0 * (α * (X 0 * Z 1))))
          = (α * (X 0 * (α * (Z 0 * Y 1))) + -(α * (X 0 * (α * (Z 0 * Y 1))))) +
            (α * (Y 0 * (α * (Z 0 * X 1))) + -(α * (Y 0 * (α * (Z 0 * X 1))))) +
            (α * (Y 0 * (α * (X 0 * Z 1))) + -(α * (Y 0 * (α * (X 0 * Z 1))))) := by ac_rfl
        _ = 0 := by simp
    · simp only [Pi.add_apply, Pi.zero_apply, bianchiV_eval0, bianchiV_eval2, zero_mul,
        sub_eq_add_neg, zero_add, mul_add, mul_neg, neg_add, neg_neg]
      have c1 : α * (Z 0 * (α * (X 0 * Y 2))) = α * (X 0 * (α * (Z 0 * Y 2))) := by ac_rfl
      have c2 : α * (Z 0 * (α * (Y 0 * X 2))) = α * (Y 0 * (α * (Z 0 * X 2))) := by ac_rfl
      have c3 : α * (X 0 * (α * (Y 0 * Z 2))) = α * (Y 0 * (α * (X 0 * Z 2))) := by ac_rfl
      rw [c1, c2, c3]
      calc -(α * (X 0 * (α * (Z 0 * Y 2)))) + α * (Y 0 * (α * (Z 0 * X 2))) +
            (-(α * (Y 0 * (α * (X 0 * Z 2)))) + α * (X 0 * (α * (Z 0 * Y 2)))) +
            (-(α * (Y 0 * (α * (Z 0 * X 2)))) + α * (Y 0 * (α * (X 0 * Z 2))))
          = (α * (X 0 * (α * (Z 0 * Y 2))) + -(α * (X 0 * (α * (Z 0 * Y 2))))) +
            (α * (Y 0 * (α * (Z 0 * X 2))) + -(α * (Y 0 * (α * (Z 0 * X 2))))) +
            (α * (Y 0 * (α * (X 0 * Z 2))) + -(α * (Y 0 * (α * (X 0 * Z 2))))) := by ac_rfl
        _ = 0 := by simp

private lemma leviCivita3_bianchiV {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : K) (X Y : Fin 3 → K) :
    leviCivita3 (bianchiVBracket α) X Y =
      fun r =>
        if r.val = 0 then α * (X 1 * Y 1 + X 2 * Y 2)
        else if r.val = 1 then -(α * X 1 * Y 0)
        else -(α * X 2 * Y 0) := by
  apply fin3_ext
  · have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [leviCivita3, dot_fin3, stdBasis, bianchiV_eval0, bianchiV_eval1, bianchiV_eval2,
      Fin.val_zero, h10, h20, ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one,
      zero_add, add_zero, zero_sub, sub_zero, mul_neg, neg_mul, neg_add, neg_neg]
    have hinner :
        α * Y 1 * X 1 + α * Y 2 * X 2 + (α * X 1 * Y 1 + α * X 2 * Y 2) =
        α * (X 1 * Y 1 + X 2 * Y 2) + α * (X 1 * Y 1 + X 2 * Y 2) := by
      simp only [mul_add]
      have t1 : α * Y 1 * X 1 = α * (X 1 * Y 1) := by ac_rfl
      have t2 : α * Y 2 * X 2 = α * (X 2 * Y 2) := by ac_rfl
      have t3 : α * X 1 * Y 1 = α * (X 1 * Y 1) := by ac_rfl
      have t4 : α * X 2 * Y 2 = α * (X 2 * Y 2) := by ac_rfl
      rw [t1, t2, t3, t4]
    rw [hinner, half_mul_two]
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [leviCivita3, dot_fin3, stdBasis, bianchiV_eval0, bianchiV_eval1, bianchiV_eval2,
      Fin.val_one, h01, h21, one_ne_zero, ↓reduceIte, mul_zero, zero_mul, mul_one,
      zero_add, add_zero, zero_sub, sub_zero, mul_neg, neg_mul]
    have hinner :
        α * (X 0 * Y 1 - Y 0 * X 1) - α * Y 0 * X 1 + -(α * X 0 * Y 1) =
        -(α * X 1 * Y 0) + -(α * X 1 * Y 0) := by
      rw [mul_sub]
      have t1 : α * (X 0 * Y 1) = α * X 0 * Y 1 := by ac_rfl
      have t2 : α * (Y 0 * X 1) = α * X 1 * Y 0 := by ac_rfl
      have t3 : α * Y 0 * X 1 = α * X 1 * Y 0 := by ac_rfl
      rw [t1, t2, t3]
      simp only [sub_eq_add_neg]
      calc α * X 0 * Y 1 + -(α * X 1 * Y 0) + -(α * X 1 * Y 0) + -(α * X 0 * Y 1)
          = (α * X 0 * Y 1 + -(α * X 0 * Y 1)) + (-(α * X 1 * Y 0) + -(α * X 1 * Y 0)) := by ac_rfl
        _ = -(α * X 1 * Y 0) + -(α * X 1 * Y 0) := by rw [add_neg_cancel, zero_add]
    rw [hinner, half_mul_two]
  · have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [leviCivita3, dot_fin3, stdBasis, bianchiV_eval0, bianchiV_eval1, bianchiV_eval2,
      Fin.val_two, h02, h12, h20, h21, ↓reduceIte, mul_zero, zero_mul, mul_one,
      zero_add, add_zero, zero_sub, sub_zero, mul_neg, neg_mul]
    have hinner :
        α * (X 0 * Y 2 - Y 0 * X 2) - α * Y 0 * X 2 + -(α * X 0 * Y 2) =
        -(α * X 2 * Y 0) + -(α * X 2 * Y 0) := by
      rw [mul_sub]
      have t1 : α * (X 0 * Y 2) = α * X 0 * Y 2 := by ac_rfl
      have t2 : α * (Y 0 * X 2) = α * X 2 * Y 0 := by ac_rfl
      have t3 : α * Y 0 * X 2 = α * X 2 * Y 0 := by ac_rfl
      rw [t1, t2, t3]
      simp only [sub_eq_add_neg]
      calc α * X 0 * Y 2 + -(α * X 2 * Y 0) + -(α * X 2 * Y 0) + -(α * X 0 * Y 2)
          = (α * X 0 * Y 2 + -(α * X 0 * Y 2)) + (-(α * X 2 * Y 0) + -(α * X 2 * Y 0)) := by ac_rfl
        _ = -(α * X 2 * Y 0) + -(α * X 2 * Y 0) := by rw [add_neg_cancel, zero_add]
    rw [hinner, half_mul_two]

private lemma bianchiV_curv {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : K) (X Y : Fin 3 → K) :
    dot (riemannCurv3 (bianchiVBracket α) X Y Y) X =
      -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
  unfold riemannCurv3
  rw [leviCivita3_bianchiV, leviCivita3_bianchiV, leviCivita3_bianchiV,
      leviCivita3_bianchiV, leviCivita3_bianchiV]
  have h20 : (2 : ℕ) ≠ 0 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  simp only [dot_fin3, Pi.sub_apply, bianchiV_eval1, bianchiV_eval2,
    Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero, h20, h21, ↓reduceIte]
  rw [← dot_fin3, ← dot_fin3, ← dot_fin3, lagrange3_eq]
  have hterm0 :
      (α * (X 1 * -(α * Y 1 * Y 0) + X 2 * -(α * Y 2 * Y 0)) -
        α * (Y 1 * -(α * X 1 * Y 0) + Y 2 * -(α * X 2 * Y 0)) -
        α * (α * (X 0 * Y 1 - Y 0 * X 1) * Y 1 + α * (X 0 * Y 2 - Y 0 * X 2) * Y 2)) * X 0 =
      -(α * α) * (X 0 * Y 1 * (X 0 * Y 1 - X 1 * Y 0) + X 0 * Y 2 * (X 0 * Y 2 - X 2 * Y 0)) := by
    simp only [mul_neg, neg_mul, mul_add, add_mul, sub_eq_add_neg, neg_add, neg_neg]
    have t1 : α * (X 1 * (α * Y 1 * Y 0)) = α * (Y 1 * (α * X 1 * Y 0)) := by ac_rfl
    have t2 : α * (X 2 * (α * Y 2 * Y 0)) = α * (Y 2 * (α * X 2 * Y 0)) := by ac_rfl
    have t3 : α * (α * (X 0 * Y 1) * Y 1) * X 0 = α * α * (X 0 * Y 1 * (X 0 * Y 1)) := by ac_rfl
    have t4 : α * (α * (Y 0 * X 1) * Y 1) * X 0 = α * α * (X 0 * Y 1 * (X 1 * Y 0)) := by ac_rfl
    have t5 : α * (α * (X 0 * Y 2) * Y 2) * X 0 = α * α * (X 0 * Y 2 * (X 0 * Y 2)) := by ac_rfl
    have t6 : α * (α * (Y 0 * X 2) * Y 2) * X 0 = α * α * (X 0 * Y 2 * (X 2 * Y 0)) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6]
    calc -(α * (Y 1 * (α * X 1 * Y 0)) * X 0) + -(α * (Y 2 * (α * X 2 * Y 0)) * X 0) +
            (α * (Y 1 * (α * X 1 * Y 0)) * X 0 + α * (Y 2 * (α * X 2 * Y 0)) * X 0) +
          (-(α * α * (X 0 * Y 1 * (X 0 * Y 1))) + α * α * (X 0 * Y 1 * (X 1 * Y 0)) +
            (-(α * α * (X 0 * Y 2 * (X 0 * Y 2))) + α * α * (X 0 * Y 2 * (X 2 * Y 0))))
        = (α * (Y 1 * (α * X 1 * Y 0)) * X 0 + -(α * (Y 1 * (α * X 1 * Y 0)) * X 0)) +
            (α * (Y 2 * (α * X 2 * Y 0)) * X 0 + -(α * (Y 2 * (α * X 2 * Y 0)) * X 0)) +
          (-(α * α * (X 0 * Y 1 * (X 0 * Y 1))) + α * α * (X 0 * Y 1 * (X 1 * Y 0)) +
            (-(α * α * (X 0 * Y 2 * (X 0 * Y 2))) + α * α * (X 0 * Y 2 * (X 2 * Y 0)))) := by ac_rfl
      _ = -(α * α * (X 0 * Y 1 * (X 0 * Y 1))) + α * α * (X 0 * Y 1 * (X 1 * Y 0)) +
            (-(α * α * (X 0 * Y 2 * (X 0 * Y 2))) + α * α * (X 0 * Y 2 * (X 2 * Y 0))) := by
              simp
  have hterm1 :
      (-(α * X 1 * (α * (Y 1 * Y 1 + Y 2 * Y 2))) -
        -(α * Y 1 * (α * (X 1 * Y 1 + X 2 * Y 2))) -
        -(α * (α * (X 0 * Y 1 - Y 0 * X 1)) * Y 0)) * X 1 =
      -(α * α) * (-(X 1 * Y 0 * (X 0 * Y 1 - X 1 * Y 0)) + X 1 * Y 2 * (X 1 * Y 2 - X 2 * Y 1)) := by
    simp only [mul_neg, neg_mul, mul_add, add_mul, sub_eq_add_neg, neg_add, neg_neg]
    have t1 : α * X 1 * (α * (Y 1 * Y 1)) = α * Y 1 * (α * (X 1 * Y 1)) := by ac_rfl
    have t2 : α * X 1 * (α * (Y 2 * Y 2)) * X 1 = α * α * (X 1 * Y 2 * (X 1 * Y 2)) := by ac_rfl
    have t3 : α * Y 1 * (α * (X 2 * Y 2)) * X 1 = α * α * (X 1 * Y 2 * (X 2 * Y 1)) := by ac_rfl
    have t4 : α * (α * (X 0 * Y 1)) * Y 0 * X 1 = α * α * (X 1 * Y 0 * (X 0 * Y 1)) := by ac_rfl
    have t5 : α * (α * (Y 0 * X 1)) * Y 0 * X 1 = α * α * (X 1 * Y 0 * (X 1 * Y 0)) := by ac_rfl
    rw [t1, t2, t3, t4, t5]
    calc -(α * Y 1 * (α * (X 1 * Y 1)) * X 1) + -(α * α * (X 1 * Y 2 * (X 1 * Y 2))) +
          (α * Y 1 * (α * (X 1 * Y 1)) * X 1 + α * α * (X 1 * Y 2 * (X 2 * Y 1))) +
          (α * α * (X 1 * Y 0 * (X 0 * Y 1)) + -(α * α * (X 1 * Y 0 * (X 1 * Y 0))))
        = (α * Y 1 * (α * (X 1 * Y 1)) * X 1 + -(α * Y 1 * (α * (X 1 * Y 1)) * X 1)) +
          (α * α * (X 1 * Y 0 * (X 0 * Y 1)) + -(α * α * (X 1 * Y 0 * (X 1 * Y 0))) +
            (-(α * α * (X 1 * Y 2 * (X 1 * Y 2))) + α * α * (X 1 * Y 2 * (X 2 * Y 1)))) := by ac_rfl
      _ = α * α * (X 1 * Y 0 * (X 0 * Y 1)) + -(α * α * (X 1 * Y 0 * (X 1 * Y 0))) +
            (-(α * α * (X 1 * Y 2 * (X 1 * Y 2))) + α * α * (X 1 * Y 2 * (X 2 * Y 1))) := by
              rw [add_neg_cancel, zero_add]
  have hterm2 :
      (-(α * X 2 * (α * (Y 1 * Y 1 + Y 2 * Y 2))) -
        -(α * Y 2 * (α * (X 1 * Y 1 + X 2 * Y 2))) -
        -(α * (α * (X 0 * Y 2 - Y 0 * X 2)) * Y 0)) * X 2 =
      -(α * α) * (-(X 2 * Y 0 * (X 0 * Y 2 - X 2 * Y 0)) - X 2 * Y 1 * (X 1 * Y 2 - X 2 * Y 1)) := by
    simp only [mul_neg, neg_mul, mul_add, add_mul, sub_eq_add_neg, neg_add, neg_neg]
    have t1 : α * X 2 * (α * (Y 2 * Y 2)) = α * Y 2 * (α * (X 2 * Y 2)) := by ac_rfl
    have t2 : α * X 2 * (α * (Y 1 * Y 1)) * X 2 = α * α * (X 2 * Y 1 * (X 2 * Y 1)) := by ac_rfl
    have t3 : α * Y 2 * (α * (X 1 * Y 1)) * X 2 = α * α * (X 2 * Y 1 * (X 1 * Y 2)) := by ac_rfl
    have t4 : α * (α * (X 0 * Y 2)) * Y 0 * X 2 = α * α * (X 2 * Y 0 * (X 0 * Y 2)) := by ac_rfl
    have t5 : α * (α * (Y 0 * X 2)) * Y 0 * X 2 = α * α * (X 2 * Y 0 * (X 2 * Y 0)) := by ac_rfl
    rw [t1, t2, t3, t4, t5]
    calc -(α * α * (X 2 * Y 1 * (X 2 * Y 1))) + -(α * Y 2 * (α * (X 2 * Y 2)) * X 2) +
          (α * α * (X 2 * Y 1 * (X 1 * Y 2)) + α * Y 2 * (α * (X 2 * Y 2)) * X 2) +
          (α * α * (X 2 * Y 0 * (X 0 * Y 2)) + -(α * α * (X 2 * Y 0 * (X 2 * Y 0))))
        = (α * Y 2 * (α * (X 2 * Y 2)) * X 2 + -(α * Y 2 * (α * (X 2 * Y 2)) * X 2)) +
          (α * α * (X 2 * Y 0 * (X 0 * Y 2)) + -(α * α * (X 2 * Y 0 * (X 2 * Y 0))) +
            (α * α * (X 2 * Y 1 * (X 1 * Y 2)) + -(α * α * (X 2 * Y 1 * (X 2 * Y 1))))) := by ac_rfl
      _ = α * α * (X 2 * Y 0 * (X 0 * Y 2)) + -(α * α * (X 2 * Y 0 * (X 2 * Y 0))) +
            (α * α * (X 2 * Y 1 * (X 1 * Y 2)) + -(α * α * (X 2 * Y 1 * (X 2 * Y 1)))) := by
              rw [add_neg_cancel, zero_add]
  rw [hterm0, hterm1, hterm2, ← mul_add, ← mul_add]
  congr 1
  rw [sub_mul, sub_mul, sub_mul]
  simp only [sub_eq_add_neg]
  ac_rfl

end Part4BianchiV

end OMA.P_mo_486709

open OMA.S_mo_486709 in
theorem OMA.solution : type_of% @OMA.S_mo_486709.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _
    exact ⟨OMA.P_mo_486709.cross3_isLieAlgebra,
           OMA.P_mo_486709.so3_no_2d_subalgebra⟩
  · intro K _ _ _ a b c tau
    have ⟨h1, h2, h3⟩ := OMA.P_mo_486709.iso4_adJ a b c tau
    exact ⟨h1, h2, h3, OMA.P_mo_486709.iso4_isLieAlgebra_iff a b c tau⟩
  · intro K _ _ _ a b c tau hac
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hc htau lam
      rw [htau]
      exact OMA.P_mo_486709.iso4_obstruction a b c hc lam
    · intro r hr hc htau
      exact OMA.P_mo_486709.iso4_iso_so3_add a b c tau r hac hr hc htau
    · intro hc
      rw [hc]
      exact ⟨fun _ => 0, OMA.P_mo_486709.iso4_subalg_c_zero a b tau⟩
    · intro htau
      exact ⟨_, OMA.P_mo_486709.iso4_subalg_tau_ne_zero a b c tau htau⟩
    · intro r hc htau
      rw [htau]
      exact OMA.P_mo_486709.iso4_subalg_c_neg a b c r hac hc
  · intro K _ _ _ α
    refine ⟨OMA.P_mo_486709.bianchiV_isLieAlgebra α, ?_⟩
    intro X Y
    have hcurv := OMA.P_mo_486709.bianchiV_curv α X Y
    refine ⟨hcurv, ?_⟩
    rw [hcurv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_self_nonneg α))
      (OMA.P_mo_486709.lagrange3_nonneg X Y)
