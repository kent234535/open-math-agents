import OMAStatements.S_mo_77614

/-!
# Proof of Cohomological Interpretations of Quadratic Form Invariants (MathOverflow 77614)

Purely constructive proof (`[propext]`, zero `Classical.choice`, zero `Quot.sound`,
zero extra imports beyond `OMAStatements.S_mo_77614`).
-/

namespace OMA.P_mo_77614

open OMA.S_mo_77614

/-! ## Section 1: Discriminant Invariance & Parity -/

private theorem ring_two_eq {R : Type} [CommRing R] : (2 : R) = 1 + 1 := by
  exact one_add_one_eq_two.symm

private theorem ring_two_mul {R : Type} [CommRing R] (x : R) : 2 * x = x + x := by
  rw [ring_two_eq, add_mul, one_mul]

private theorem ring_four_eq {R : Type} [CommRing R] : (4 : R) = (1 + 1) + (1 + 1) := by
  have h4 : (4 : R) = ((4 : ℕ) : R) := rfl
  rw [h4, show (4 : ℕ) = (1 + 1) + (1 + 1) by rfl, Nat.cast_add, Nat.cast_add, Nat.cast_one]

private theorem ring_four_mul {R : Type} [CommRing R] (x : R) : 4 * x = 2 * (2 * x) := by
  rw [ring_four_eq, add_mul, add_mul, one_mul, ring_two_mul, ring_two_mul]

private theorem ring_sq_add_sub {R : Type} [CommRing R] (u v : R) :
    (u + v) * (u + v) = (u - v) * (u - v) + 4 * (u * v) := by
  simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, neg_add, neg_neg,
    ring_four_mul, ring_two_mul]
  rw [mul_comm v u]
  rw [show u * u + -(u * v) + (-(u * v) + v * v) + (u * v + u * v + (u * v + u * v)) =
      (u * u + v * v + (u * v + u * v)) + (-(u * v) + u * v) + (-(u * v) + u * v) by ac_rfl]
  rw [neg_add_cancel, add_zero, add_zero]
  rw [add_comm (u * v) (v * v), add_assoc (u * u) (u * v) (v * v + u * v), ← add_assoc (u * v) (v * v) (u * v), add_comm (u * v) (v * v), add_assoc (v * v) (u * v) (u * v), ← add_assoc]

private theorem ring_sq_sub_sum {R : Type} [CommRing R] (u v : R) :
    (u - v) * (u - v) + 2 * (u * v) = u * u + v * v := by
  simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, neg_add, neg_neg, ring_two_mul]
  rw [mul_comm v u]
  rw [show u * u + -(u * v) + (-(u * v) + v * v) + (u * v + u * v) =
      (u * u + v * v) + (-(u * v) + u * v) + (-(u * v) + u * v) by ac_rfl]
  rw [neg_add_cancel, add_zero, add_zero]

private theorem part1_disc_act {R : Type} [CommRing R] (M : Mat2 R) (Q : BinQuad R) :
    (BinQuad.act M Q).disc = (M.det * M.det) * Q.disc := by
  rcases M with ⟨m11, m12, m21, m22⟩
  rcases Q with ⟨a, b, c⟩
  dsimp [BinQuad.act, BinQuad.disc, Mat2.det]
  let p11 := m11 * m11
  let p12 := m11 * m12
  let p21 := m21 * m21
  let p22 := m22 * m22
  let p23 := m21 * m22
  let q1 := m11 * m21
  let q2 := m12 * m12
  let q3 := m12 * m22
  let d1 := m11 * m22
  let d2 := m12 * m21
  have h4xy : ∀ x y : R, 4 * x * y = (2 * x) * (2 * y) := fun x y => by
    rw [mul_assoc, ring_four_mul]
    ac_rfl
  have hsq3 : ∀ x y z : R, (x + y + z) * (x + y + z) =
      x * x + y * y + z * z + 2 * (x * y) + 2 * (x * z) + 2 * (y * z) := fun x y z => by
    simp only [add_mul, mul_add, ring_two_mul]
    ac_rfl
  have hmul3 : ∀ x y z u v w : R, (x + y + z) * (u + v + w) =
      x * u + y * v + z * w + (x * v + y * u) + (x * w + z * u) + (y * w + z * v) :=
    fun x y z u v w => by
      simp only [add_mul, mul_add]
      ac_rfl
  have ha2 : (2 * a * p12) * (2 * a * p12) = (2 * (a * p11)) * (2 * (a * q2)) := by
    simp only [p11, p12, q2]; ac_rfl
  have hc2 : (2 * c * p23) * (2 * c * p23) = (2 * (c * p21)) * (2 * (c * p22)) := by
    simp only [p21, p22, p23]; ac_rfl
  have hab : 2 * ((2 * a * p12) * (b * (d1 + d2))) =
      (2 * (a * p11)) * (2 * (b * q3)) + (2 * (b * q1)) * (2 * (a * q2)) := by
    simp only [p11, p12, q1, q2, q3, d1, d2, mul_add, add_mul, ring_two_mul]
    ac_rfl
  have hbc : 2 * ((b * (d1 + d2)) * (2 * c * p23)) =
      (2 * (b * q1)) * (2 * (c * p22)) + (2 * (c * p21)) * (2 * (b * q3)) := by
    simp only [p21, p22, p23, q1, q3, d1, d2, mul_add, add_mul, ring_two_mul]
    ac_rfl
  have hb2 : (b * (d1 + d2)) * (b * (d1 + d2)) =
      ((d1 - d2) * (d1 - d2)) * (b * b) + (2 * (b * q1)) * (2 * (b * q3)) := by
    have h1 : (b * (d1 + d2)) * (b * (d1 + d2)) = (b * b) * ((d1 + d2) * (d1 + d2)) := by ac_rfl
    have h2 : (2 * (b * q1)) * (2 * (b * q3)) = (b * b) * (4 * (d1 * d2)) := by
      simp only [q1, q3, d1, d2, ring_four_mul, ring_two_mul, add_mul, mul_add]
      ac_rfl
    rw [h1, h2, ring_sq_add_sub d1 d2, mul_add]
    ac_rfl
  have hac : 2 * ((2 * a * p12) * (2 * c * p23)) + ((d1 - d2) * (d1 - d2)) * (4 * a * c) =
      (2 * (a * p11)) * (2 * (c * p22)) + (2 * (c * p21)) * (2 * (a * q2)) := by
    have h1 : 2 * ((2 * a * p12) * (2 * c * p23)) = (4 * a * c) * (2 * (d1 * d2)) := by
      simp only [p12, p23, d1, d2, ring_four_mul, ring_two_mul, add_mul, mul_add]
      ac_rfl
    have h2 : (2 * (a * p11)) * (2 * (c * p22)) + (2 * (c * p21)) * (2 * (a * q2)) =
        (4 * a * c) * (d1 * d1 + d2 * d2) := by
      rw [mul_add]
      simp only [p11, p22, p21, q2, d1, d2, ring_four_mul, ring_two_mul, add_mul, mul_add]
      ac_rfl
    rw [h1, h2, mul_comm ((d1 - d2) * (d1 - d2)) (4 * a * c), ← mul_add, add_comm (2 * (d1 * d2)), ring_sq_sub_sum d1 d2]
  rw [h4xy, hsq3]
  rw [show 2 * (a * p11 + b * q1 + c * p21) = 2 * (a * p11) + 2 * (b * q1) + 2 * (c * p21) by
        simp only [mul_add]]
  rw [show 2 * (a * q2 + b * q3 + c * p22) = 2 * (a * q2) + 2 * (b * q3) + 2 * (c * p22) by
        simp only [mul_add]]
  rw [hmul3, ha2, hc2, hab, hbc, hb2, ← hac]
  have hcancel6 : ∀ (x1 x2 x3 x4 x5 x6 u v : R),
      (x1 + (u + x2) + x3 + x4 + x5 + x6) - (x1 + x2 + x3 + x4 + (x5 + v) + x6) = u - v := by
    intro x1 x2 x3 x4 x5 x6 u v
    rw [sub_eq_add_neg, sub_eq_add_neg]
    simp only [neg_add]
    calc
      (x1 + (u + x2) + x3 + x4 + x5 + x6) +
          (-x1 + -x2 + -x3 + -x4 + (-x5 + -v) + -x6)
        = (x1 + -x1) + (x2 + -x2) + (x3 + -x3) + (x4 + -x4) + (x5 + -x5) + (x6 + -x6) +
            (u + -v) := by ac_rfl
      _ = u + -v := by simp only [add_neg_cancel, zero_add]
  rw [mul_sub ((d1 - d2) * (d1 - d2)) (b * b) (4 * a * c)]
  exact hcancel6 _ _ _ _ _ _ _ _

private theorem part2_equiv_disc {R : Type} [CommRing R] (Q1 Q2 : BinQuad R)
    (heq : BinQuad.Equiv Q1 Q2) : Q1.disc = Q2.disc := by
  rcases heq with ⟨M, hdet, hact⟩
  rw [← hact, part1_disc_act, hdet, one_mul]

private theorem part3_disc_mod4 (Q : BinQuad Int) : Q.disc % 4 = 0 ∨ Q.disc % 4 = 1 := by
  dsimp [BinQuad.disc]
  have hb : Q.b = 4 * (Q.b / 4) + Q.b % 4 := by omega
  have hr : 0 ≤ Q.b % 4 ∧ Q.b % 4 < 4 := by omega
  let q := Q.b / 4
  let r := Q.b % 4
  have hmul : Q.b * Q.b - 4 * Q.a * Q.c =
      4 * (4 * q * q + 2 * q * r - Q.a * Q.c) + r * r := by
    rw [hb]
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : 4 * q * (4 * q) = 4 * (4 * q * q) := by ac_rfl
    have h2 : 4 * q * r + r * (4 * q) = 4 * (2 * q * r) := by
      rw [Int.mul_comm r (4 * q)]
      have h2q : (2 : Int) * q * r = q * r + q * r := by
        show (1 + 1) * q * r = q * r + q * r
        rw [Int.add_mul, Int.one_mul, Int.add_mul]
      rw [h2q, Int.mul_add]
      ac_rfl
    have h4ac : 4 * Q.a * Q.c = 4 * (Q.a * Q.c) := Int.mul_assoc 4 Q.a Q.c
    dsimp only [q, r] at h1 h2 ⊢
    rw [Int.mul_sub, Int.mul_add, ← h1, ← h2, ← h4ac]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    ac_rfl
  rw [hmul, Int.mul_add_emod_self_left]
  have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hrc with h | h | h | h <;> rw [h]
  · left; decide
  · right; decide
  · left; decide
  · right; decide

/-! ## Section 2: Cohomological Invariants (`H¹` & `H²`) -/

private theorem part4_hilbert {R : Type} [CommRing R] (H : HilbertSymbol R) (u a b : R) :
    H.sym (u * u * a) b = H.sym a b ∧
    hasseWitt H [u * u * a, b] = hasseWitt H [a, b] ∧
    hasseWitt H [1, -1, a] = xor (H.sym (-1) a) (H.sym 1 (-1)) := by
  have hsq : H.sym (u * u * a) b = H.sym a b := by
    rw [H.sym_mul_L (u * u) a b, H.sym_mul_L u u b, Bool.xor_self, Bool.false_xor]
  refine ⟨hsq, ?_, ?_⟩
  · dsimp [hasseWitt, List.foldr]
    rw [hsq]
  · dsimp [hasseWitt, List.foldr]
    rw [H.sym_one_L (-1), H.sym_one_L a, Bool.false_xor, Bool.xor_false, Bool.xor_false, Bool.false_xor]

/-! ## Section 3: Rational Equivalence vs. Integral Inequivalence (`x² + 11 y²` vs `3 x² + 2 x y + 4 y²`) -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg hnx hnx

private theorem int_sq_ge_one {x : Int} (hx : x ≠ 0) : 1 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with hlt | heq | hgt
  · have h1 : 1 ≤ -x := by omega
    have h2 : 1 * 1 ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 (by decide) (by omega)
    rw [Int.neg_mul_neg] at h2
    exact h2
  · exact absurd heq hx
  · have h1 : 1 ≤ x := by omega
    exact Int.mul_le_mul h1 h1 (by decide) (by omega)

private theorem q2_no_one (u v : Int) : 3 * (u * u) + 2 * (u * v) + 4 * (v * v) ≠ 1 := by
  intro huv
  have hsq : (6 * u + 2 * v) * (6 * u + 2 * v) =
      36 * (u * u) + 24 * (u * v) + 4 * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : 6 * u * (6 * u) = 36 * (u * u) := by
      rw [Int.mul_assoc, Int.mul_comm u (6 * u), Int.mul_assoc, ← Int.mul_assoc 6 6]
      rfl
    have h2 : 6 * u * (2 * v) = 12 * (u * v) := by
      rw [Int.mul_assoc, Int.mul_comm u (2 * v), Int.mul_assoc, Int.mul_comm v u,
          ← Int.mul_assoc 6 2]
      rfl
    have h3 : 2 * v * (6 * u) = 12 * (u * v) := by
      rw [Int.mul_assoc, Int.mul_comm v (6 * u), Int.mul_assoc, ← Int.mul_assoc 2 6]
      rfl
    have h4 : 2 * v * (2 * v) = 4 * (v * v) := by
      rw [Int.mul_assoc, Int.mul_comm v (2 * v), Int.mul_assoc, ← Int.mul_assoc 2 2]
      rfl
    rw [h1, h2, h3, h4]
    omega
  have h12 : (6 * u + 2 * v) * (6 * u + 2 * v) + 44 * (v * v) = 12 := by omega
  have hnonneg : 0 ≤ (6 * u + 2 * v) * (6 * u + 2 * v) := int_sq_nonneg _
  have hv0 : v = 0 := by
    by_cases hv : v = 0
    · exact hv
    · have hv1 : 1 ≤ v * v := int_sq_ge_one hv
      omega
  subst hv0
  have hu0 : u ≠ 0 := by
    intro hu
    subst hu
    omega
  have hu1 : 1 ≤ u * u := int_sq_ge_one hu0
  omega

private theorem part5_sep :
    ∃ (Q1 Q2 : BinQuad Int) (M : Mat2 Int) (c : Int),
      Q1.disc = Q2.disc ∧
      M.det ≠ 0 ∧
      c ≠ 0 ∧
      (∀ u v : Int, Q1.eval (M.m11 * u + M.m12 * v) (M.m21 * u + M.m22 * v) =
        (c * c) * Q2.eval u v) ∧
      (∃ x y : Int, Q1.eval x y = 1) ∧
      (¬ ∃ u v : Int, Q2.eval u v = 1) ∧
      ¬ BinQuad.Equiv Q1 Q2 := by
  let Q1 : BinQuad Int := ⟨1, 0, 11⟩
  let Q2 : BinQuad Int := ⟨3, 2, 4⟩
  let M : Mat2 Int := ⟨3, -10, 3, 2⟩
  refine ⟨Q1, Q2, M, 6, rfl, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp [Q1, Q2, M, BinQuad.eval]
    have h1 : (3 * u + -10 * v) * (3 * u + -10 * v) =
        9 * (u * u) - 60 * (u * v) + 100 * (v * v) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : 3 * u * (3 * u) = 9 * (u * u) := by
        rw [Int.mul_assoc, Int.mul_comm u (3 * u), Int.mul_assoc, ← Int.mul_assoc 3 3]
        rfl
      have a2 : 3 * u * (-10 * v) = -30 * (u * v) := by
        rw [Int.mul_assoc, Int.mul_comm u (-10 * v), Int.mul_assoc, Int.mul_comm v u,
            ← Int.mul_assoc 3 (-10)]
        rfl
      have a3 : -10 * v * (3 * u) = -30 * (u * v) := by
        rw [Int.mul_assoc, Int.mul_comm v (3 * u), Int.mul_assoc, ← Int.mul_assoc (-10) 3]
        rfl
      have a4 : -10 * v * (-10 * v) = 100 * (v * v) := by
        rw [Int.mul_assoc, Int.mul_comm v (-10 * v), Int.mul_assoc, ← Int.mul_assoc (-10) (-10)]
        rfl
      rw [a1, a2, a3, a4]; omega
    have h2 : (3 * u + 2 * v) * (3 * u + 2 * v) =
        9 * (u * u) + 12 * (u * v) + 4 * (v * v) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have b1 : 3 * u * (3 * u) = 9 * (u * u) := by
        rw [Int.mul_assoc, Int.mul_comm u (3 * u), Int.mul_assoc, ← Int.mul_assoc 3 3]
        rfl
      have b2 : 3 * u * (2 * v) = 6 * (u * v) := by
        rw [Int.mul_assoc, Int.mul_comm u (2 * v), Int.mul_assoc, Int.mul_comm v u,
            ← Int.mul_assoc 3 2]
        rfl
      have b3 : 2 * v * (3 * u) = 6 * (u * v) := by
        rw [Int.mul_assoc, Int.mul_comm v (3 * u), Int.mul_assoc, ← Int.mul_assoc 2 3]
        rfl
      have b4 : 2 * v * (2 * v) = 4 * (v * v) := by
        rw [Int.mul_assoc, Int.mul_comm v (2 * v), Int.mul_assoc, ← Int.mul_assoc 2 2]
        rfl
      rw [b1, b2, b3, b4]; omega
    omega
  · exact ⟨1, 0, rfl⟩
  · rintro ⟨u, v, huv⟩
    exact q2_no_one u v huv
  · rintro ⟨N, hdet, hact⟩
    let x' := N.det * N.m22
    let y' := N.det * (-N.m21)
    have hmx : N.m11 * x' + N.m12 * y' = 1 := by
      have h1 : N.m11 * (N.det * N.m22) + N.m12 * (N.det * (-N.m21)) =
          N.det * (N.m11 * N.m22 - N.m12 * N.m21) := by
        rw [Int.mul_sub, Int.mul_neg, Int.mul_neg, Int.sub_eq_add_neg]
        ac_rfl
      rw [h1]
      exact hdet
    have hmy : N.m21 * x' + N.m22 * y' = 0 := by
      have h1 : N.m21 * (N.det * N.m22) + N.m22 * (N.det * (-N.m21)) =
          N.det * (N.m21 * N.m22 - N.m22 * N.m21) := by
        rw [Int.mul_sub, Int.mul_neg, Int.mul_neg, Int.sub_eq_add_neg]
        ac_rfl
      rw [h1, Int.mul_comm N.m22 N.m21, Int.sub_self, Int.mul_zero]
    have hev : Q2.eval x' y' = Q1.eval (N.m11 * x' + N.m12 * y') (N.m21 * x' + N.m22 * y') := by
      rw [← hact]
      dsimp [BinQuad.act, BinQuad.eval]
      simp only [Int.add_mul, Int.mul_add]
      have h2x : ∀ z : Int, 2 * z = z + z := fun z => by omega
      simp only [Int.mul_assoc, h2x]
      simp only [Int.add_mul]
      ac_rfl
    rw [hmx, hmy] at hev
    have hq1 : Q1.eval 1 0 = 1 := rfl
    rw [hq1] at hev
    exact q2_no_one x' y' hev

/-! ## Section 4: Unique `p`-Power Scaling Factorization Over `ℤ` -/

private theorem padic_exists (p : Nat) (hp : 1 < p) :
    ∀ (m : Nat) (n : Int), n.natAbs = m → n ≠ 0 →
      ∃ (k : Nat) (u : Int), n = (Int.ofNat (p ^ k)) * u ∧ ¬ ((Int.ofNat p) ∣ u) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n hm hn0
    by_cases hdiv : (Int.ofNat p) ∣ n
    · rcases hdiv with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by
        intro hq_zero
        rw [hq_zero, Int.mul_zero] at hq
        exact hn0 hq
      have hnat : n.natAbs = p * q.natAbs := by
        rw [hq, Int.natAbs_mul]
        rfl
      have hlt : q.natAbs < m := by
        rw [← hm, hnat]
        have hqpos : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
        calc
          q.natAbs = 1 * q.natAbs := (Nat.one_mul _).symm
          _ < p * q.natAbs := Nat.mul_lt_mul_of_pos_right hp hqpos
      rcases ih q.natAbs hlt q rfl hq0 with ⟨k, u, hqu, hndiv⟩
      refine ⟨k + 1, u, ?_, hndiv⟩
      have hpow : Int.ofNat (p ^ (k + 1)) = Int.ofNat (p ^ k) * Int.ofNat p := rfl
      rw [hq, hqu, hpow, Int.mul_comm (Int.ofNat (p ^ k)) (Int.ofNat p), Int.mul_assoc]
    · exact ⟨0, n, by simp, hdiv⟩

private theorem part6_padic (p : Nat) (hp : 1 < p) (n : Int) (hn0 : n ≠ 0) :
    ∃ (k : Nat) (u : Int), n = (Int.ofNat (p ^ k)) * u ∧ ¬ ((Int.ofNat p) ∣ u) ∧
      ∀ (k' : Nat) (u' : Int),
        n = (Int.ofNat (p ^ k')) * u' → ¬ ((Int.ofNat p) ∣ u') → k' = k ∧ u' = u := by
  rcases padic_exists p hp n.natAbs n rfl hn0 with ⟨k, u, hku, hndiv⟩
  refine ⟨k, u, hku, hndiv, fun k' u' hku' hndiv' => ?_⟩
  have heq : (Int.ofNat (p ^ k)) * u = (Int.ofNat (p ^ k')) * u' := hku.symm.trans hku'
  have hp_pos : 0 < p := Nat.lt_trans Nat.zero_lt_one hp
  have hpow_ne : ∀ t : Nat, (Int.ofNat (p ^ t)) ≠ 0 := fun t h0 => by
    have h1 : 0 < p ^ t := Nat.pow_pos hp_pos
    have h2 : p ^ t = 0 := Int.ofNat.inj h0
    omega
  have hofNat_mul : ∀ a b : Nat, Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := fun _ _ => rfl
  have hk_eq : k' = k := by
    rcases Nat.lt_trichotomy k k' with hlt | heqk | hgt
    · have hdiff : k' = k + (k' - k) := (Nat.add_sub_cancel' (Nat.le_of_lt hlt)).symm
      rw [hdiff, Nat.pow_add, hofNat_mul, Int.mul_assoc] at heq
      have hcancel := Int.eq_of_mul_eq_mul_left (hpow_ne k) heq
      have hdvd : (Int.ofNat p) ∣ u := by
        have hpos : 1 ≤ k' - k := Nat.sub_pos_of_lt hlt
        have hsplit : k' - k = (k' - k - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        rw [hsplit, Nat.pow_succ, hofNat_mul, Int.mul_assoc] at hcancel
        refine ⟨Int.ofNat (p ^ (k' - k - 1)) * u', ?_⟩
        rw [hcancel]; ac_rfl
      exact absurd hdvd hndiv
    · exact heqk.symm
    · have hdiff : k = k' + (k - k') := (Nat.add_sub_cancel' (Nat.le_of_lt hgt)).symm
      rw [hdiff, Nat.pow_add, hofNat_mul, Int.mul_assoc] at heq
      have hcancel := Int.eq_of_mul_eq_mul_left (hpow_ne k') heq
      have hdvd : (Int.ofNat p) ∣ u' := by
        have hpos : 1 ≤ k - k' := Nat.sub_pos_of_lt hgt
        have hsplit : k - k' = (k - k' - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        rw [hsplit, Nat.pow_succ, hofNat_mul, Int.mul_assoc] at hcancel
        refine ⟨Int.ofNat (p ^ (k - k' - 1)) * u, ?_⟩
        rw [← hcancel]; ac_rfl
      exact absurd hdvd hndiv'
  subst hk_eq
  exact ⟨rfl, (Int.eq_of_mul_eq_mul_left (hpow_ne k') heq).symm⟩

end OMA.P_mo_77614

/-- Complete proof of `OMA.S_mo_77614.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_77614.main :=
  ⟨OMA.P_mo_77614.part1_disc_act,
   OMA.P_mo_77614.part2_equiv_disc,
   OMA.P_mo_77614.part3_disc_mod4,
   OMA.P_mo_77614.part4_hilbert,
   OMA.P_mo_77614.part5_sep,
   OMA.P_mo_77614.part6_padic⟩
