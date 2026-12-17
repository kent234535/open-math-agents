import OMAStatements.S_mo_456836

namespace OMA.P_mo_456836

open OMA.S_mo_456836

/-! ### 1. Kirby II handle-slide invariance -/

private theorem handleSlide12_invariance (A : SymMat2) (k : ℤ) (x y : ℤ × ℤ) :
    det2 (handleSlide12 k A) = det2 A ∧
    linkingNum2 (handleSlide12 k A) (x.1, k * x.1 + x.2) (y.1, k * y.1 + y.2) =
      linkingNum2 A x y := by
  constructor
  · unfold det2 handleSlide12
    dsimp only
    have h1 : A.a * (A.c + 2 * k * A.b + k * k * A.a) =
        A.a * A.c + 2 * (k * A.a * A.b) + (k * A.a) * (k * A.a) := by
      rw [Int.mul_add, Int.mul_add]
      have t1 : A.a * (2 * k * A.b) = 2 * (k * A.a * A.b) := by
        rw [Int.mul_assoc 2 k A.b, Int.mul_left_comm A.a 2, ← Int.mul_assoc A.a k A.b,
          Int.mul_comm A.a k]
      have t2 : A.a * (k * k * A.a) = (k * A.a) * (k * A.a) := by
        rw [Int.mul_assoc k k A.a, Int.mul_left_comm A.a k, ← Int.mul_assoc A.a k A.a,
          Int.mul_comm A.a k, Int.mul_left_comm k (k * A.a) A.a]
      rw [t1, t2]
    have h2 : (A.b + k * A.a) * (A.b + k * A.a) =
        A.b * A.b + 2 * (k * A.a * A.b) + (k * A.a) * (k * A.a) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm A.b (k * A.a)]
      omega
    rw [h1, h2]
    omega
  · unfold linkingNum2 handleSlide12
    dsimp only
    have hL1 : (A.c + 2 * k * A.b + k * k * A.a) * y.1 - (A.b + k * A.a) * (k * y.1 + y.2) =
        A.c * y.1 - A.b * y.2 + k * (A.b * y.1 - A.a * y.2) := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      have s1 : 2 * k * A.b * y.1 = 2 * (k * (A.b * y.1)) := by
        rw [Int.mul_assoc 2 k A.b, Int.mul_assoc 2 (k * A.b) y.1, Int.mul_assoc k A.b y.1]
      have s2 : k * k * A.a * y.1 = k * A.a * (k * y.1) := by
        rw [Int.mul_assoc k k A.a, Int.mul_comm k (k * A.a), Int.mul_assoc (k * A.a) k y.1]
      have s3 : A.b * (k * y.1) = k * (A.b * y.1) := by
        rw [Int.mul_left_comm A.b k y.1]
      have s4 : k * A.a * y.2 = k * (A.a * y.2) := by
        rw [Int.mul_assoc k A.a y.2]
      rw [s1, s2, s3, s4, Int.mul_sub]
      omega
    have hL2 : -(A.b + k * A.a) * y.1 + A.a * (k * y.1 + y.2) = -A.b * y.1 + A.a * y.2 := by
      rw [Int.neg_add, Int.add_mul, Int.mul_add, Int.neg_mul (k * A.a) y.1,
        Int.mul_left_comm A.a k y.1, ← Int.mul_assoc k A.a y.1]
      omega
    rw [hL1, hL2, Int.add_mul, Int.mul_add, Int.mul_sub k, Int.mul_sub x.1, Int.mul_add]
    have c1 : x.1 * (k * (A.b * y.1)) = k * x.1 * (A.b * y.1) := by
      rw [← Int.mul_assoc x.1 k (A.b * y.1), Int.mul_comm x.1 k]
    have c2 : x.1 * (k * (A.a * y.2)) = k * x.1 * (A.a * y.2) := by
      rw [← Int.mul_assoc x.1 k (A.a * y.2), Int.mul_comm x.1 k]
    have c3 : k * x.1 * (-A.b * y.1) = -(k * x.1 * (A.b * y.1)) := by
      rw [Int.neg_mul, Int.mul_neg]
    rw [Int.mul_sub x.1, c1, c2, c3]
    omega

/-! ### 2. Kirby I blow-up invariance -/

private theorem blowUp1_invariance (m eps x y : ℤ) (heps : eps * eps = 1) :
    det2 (blowUp1 m eps) = eps * m ∧
    eps * det2 (blowUp1 m eps) = m ∧
    linkingNum2 (blowUp1 m eps) (x, 0) (y, 0) = eps * (x * y) ∧
    eps * linkingNum2 (blowUp1 m eps) (x, 0) (y, 0) = x * y := by
  have hd : det2 (blowUp1 m eps) = eps * m := by
    unfold det2 blowUp1
    dsimp only
    rw [Int.mul_zero, Int.sub_zero, Int.mul_comm]
  have hl : linkingNum2 (blowUp1 m eps) (x, 0) (y, 0) = eps * (x * y) := by
    unfold linkingNum2 blowUp1
    dsimp only
    rw [Int.mul_zero, Int.sub_zero, Int.zero_mul, Int.add_zero, Int.mul_left_comm]
  refine ⟨hd, ?_, hl, ?_⟩
  · rw [hd, ← Int.mul_assoc, heps, Int.one_mul]
  · rw [hl, ← Int.mul_assoc, heps, Int.one_mul]

/-! ### 3. Homeomorphism implies homotopy equivalence & equivalence relation -/

private theorem emod_zero_of_mul_left {p a b : ℤ} (h : a % p = 0) : (a * b) % p = 0 :=
  Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h))

private theorem homeo_implies_homotopy (p q1 q2 : ℤ) (h : lensHomeoEquiv p q1 q2) :
    lensHomotopyEquiv p q1 q2 := by
  rcases h with h1 | h2 | h3 | h4
  · refine ⟨q2, Or.inl ?_⟩
    rw [← Int.sub_mul]
    exact emod_zero_of_mul_left h1
  · refine ⟨q2, Or.inr ?_⟩
    rw [← Int.add_mul]
    exact emod_zero_of_mul_left h2
  · refine ⟨1, Or.inl ?_⟩
    simpa using h3
  · refine ⟨1, Or.inr ?_⟩
    simpa using h4

private theorem lensHomotopy_trans_aux (p q1 q2 q3 u s1 s2 k1 k2 : ℤ)
    (hu : (q2 * u - 1) % p = 0)
    (h1 : (q1 * q2 - s1 * (k1 * k1)) % p = 0)
    (h2 : (q2 * q3 - s2 * (k2 * k2)) % p = 0) :
    (q1 * q3 - (s1 * s2) * ((k1 * k2 * u) * (k1 * k2 * u))) % p = 0 := by
  have du : p ∣ q2 * u - 1 := Int.dvd_of_emod_eq_zero hu
  have d1 : p ∣ q1 * q2 - s1 * (k1 * k1) := Int.dvd_of_emod_eq_zero h1
  have d2 : p ∣ q2 * q3 - s2 * (k2 * k2) := Int.dvd_of_emod_eq_zero h2
  have hid :
      q1 * q3 - (s1 * s2) * ((k1 * k2 * u) * (k1 * k2 * u)) =
      -(q2 * u - 1) * (q1 * q3 * (q2 * u + 1)) +
      (q1 * q2 - s1 * (k1 * k1)) * (q2 * q3 * (u * u)) +
      (q2 * q3 - s2 * (k2 * k2)) * (s1 * (k1 * k1) * (u * u)) := by
    have e1 : -(q2 * u - 1) * (q1 * q3 * (q2 * u + 1)) =
        q1 * q3 - q1 * q3 * ((q2 * u) * (q2 * u)) := by
      have hsq : -(q2 * u - 1) * (q2 * u + 1) = 1 - (q2 * u) * (q2 * u) := by
        rw [Int.neg_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
        omega
      rw [Int.mul_left_comm (-(q2 * u - 1)) (q1 * q3) (q2 * u + 1), hsq, Int.mul_sub, Int.mul_one]
    have e2 : q1 * q3 * ((q2 * u) * (q2 * u)) = q1 * q2 * (q2 * q3 * (u * u)) := by
      have hq : (q2 * u) * (q2 * u) = q2 * q2 * (u * u) := by
        rw [Int.mul_assoc q2 u (q2 * u), Int.mul_left_comm u q2 u, ← Int.mul_assoc q2 q2 (u * u)]
      rw [hq, ← Int.mul_assoc (q1 * q3) (q2 * q2) (u * u),
        Int.mul_assoc q1 q3 (q2 * q2), Int.mul_comm q3 (q2 * q2),
        Int.mul_assoc q2 q2 q3, ← Int.mul_assoc q1 q2 (q2 * q3),
        Int.mul_assoc (q1 * q2) (q2 * q3) (u * u)]
    have e3 : s1 * (k1 * k1) * (q2 * q3 * (u * u)) = q2 * q3 * (s1 * (k1 * k1) * (u * u)) := by
      rw [← Int.mul_assoc (s1 * (k1 * k1)) (q2 * q3) (u * u),
        Int.mul_comm (s1 * (k1 * k1)) (q2 * q3),
        Int.mul_assoc (q2 * q3) (s1 * (k1 * k1)) (u * u)]
    have e4 : s2 * (k2 * k2) * (s1 * (k1 * k1) * (u * u)) =
        (s1 * s2) * ((k1 * k2 * u) * (k1 * k2 * u)) := by
      have hk : (k1 * k2 * u) * (k1 * k2 * u) = k1 * k1 * (k2 * k2) * (u * u) := by
        rw [Int.mul_assoc (k1 * k2) u (k1 * k2 * u), Int.mul_left_comm u (k1 * k2) u,
          ← Int.mul_assoc (k1 * k2) (k1 * k2) (u * u),
          Int.mul_assoc k1 k2 (k1 * k2), Int.mul_left_comm k2 k1 k2,
          ← Int.mul_assoc k1 k1 (k2 * k2)]
      rw [hk, Int.mul_assoc s2 (k2 * k2),
        ← Int.mul_assoc (k2 * k2) (s1 * (k1 * k1)) (u * u),
        Int.mul_comm (k2 * k2) (s1 * (k1 * k1)),
        Int.mul_assoc s1 (k1 * k1) (k2 * k2),
        Int.mul_assoc s1 (k1 * k1 * (k2 * k2)) (u * u),
        Int.mul_left_comm s2 s1, ← Int.mul_assoc s1 s2]
    rw [e1, e2, Int.sub_mul, Int.sub_mul, e3, e4]
    omega
  rw [hid]
  apply Int.emod_eq_zero_of_dvd
  exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_neg.mpr du))
    (Int.dvd_mul_of_dvd_left d1)) (Int.dvd_mul_of_dvd_left d2)

private theorem homotopy_equiv_rel (p q1 q2 q3 u : ℤ) :
    lensHomotopyEquiv p q1 q1 ∧
    (lensHomotopyEquiv p q1 q2 → lensHomotopyEquiv p q2 q1) ∧
    ((q2 * u - 1) % p = 0 →
      lensHomotopyEquiv p q1 q2 → lensHomotopyEquiv p q2 q3 →
        lensHomotopyEquiv p q1 q3) := by
  refine ⟨⟨q1, Or.inl (by rw [Int.sub_self, Int.zero_emod])⟩, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rwa [Int.mul_comm q2 q1]
  · intro hu ⟨k1, hk1⟩ ⟨k2, hk2⟩
    refine ⟨k1 * k2 * u, ?_⟩
    rcases hk1 with h1 | h1 <;> rcases hk2 with h2 | h2
    · left
      have h := lensHomotopy_trans_aux p q1 q2 q3 u 1 1 k1 k2 hu
        (by simpa using h1) (by simpa using h2)
      simpa using h
    · right
      have h := lensHomotopy_trans_aux p q1 q2 q3 u 1 (-1) k1 k2 hu
        (by simpa using h1) (by simpa [Int.neg_mul, Int.sub_neg] using h2)
      simpa [Int.neg_mul, Int.sub_neg] using h
    · right
      have h := lensHomotopy_trans_aux p q1 q2 q3 u (-1) 1 k1 k2 hu
        (by simpa [Int.neg_mul, Int.sub_neg] using h1) (by simpa using h2)
      simpa [Int.neg_mul, Int.sub_neg] using h
    · left
      have h := lensHomotopy_trans_aux p q1 q2 q3 u (-1) (-1) k1 k2 hu
        (by simpa [Int.neg_mul, Int.sub_neg] using h1)
        (by simpa [Int.neg_mul, Int.sub_neg] using h2)
      simpa using h

/-! ### 4. Separation between homotopy equivalence, Kirby equivalence, and `H_1` order -/

private theorem lens_7_1_2_separation :
    lensHomotopyEquiv 7 1 2 ∧
    ¬ lensHomeoEquiv 7 1 2 ∧
    det2 (chain2 4 2) = 7 ∧
    ∀ x y : ℤ, ((3 * x) * (3 * y) - linkingNum2 (chain2 4 2) (x, 0) (y, 0)) % 7 = 0 := by
  refine ⟨⟨3, Or.inl (by decide)⟩, ?_, by decide, ?_⟩
  · unfold lensHomeoEquiv
    decide
  · intro x y
    unfold linkingNum2 chain2
    dsimp only
    have h : 3 * x * (3 * y) - (x * (2 * y - 1 * 0) + 0 * (-1 * y + 4 * 0)) = x * y * 7 := by
      rw [Int.mul_zero, Int.sub_zero, Int.zero_mul, Int.add_zero,
        Int.mul_left_comm x 2 y, Int.mul_assoc 3 x (3 * y), Int.mul_left_comm x 3 y,
        ← Int.mul_assoc 3 3 (x * y)]
      omega
    rw [h]
    exact Int.mul_emod_left (x * y) 7

private theorem lens_5_1_2_obstruction :
    det2 (chain2 3 2) = 5 ∧ ¬ lensHomotopyEquiv 5 1 2 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨k, hk⟩
  have hmod : (k * k) % 5 = ((k % 5) * (k % 5)) % 5 := Int.mul_emod k k 5
  have hr0 : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
  have hr5 : k % 5 < 5 := Int.emod_lt_of_pos k (by decide)
  have hsq : (k * k) % 5 = 0 ∨ (k * k) % 5 = 1 ∨ (k * k) % 5 = 4 := by
    rw [hmod]
    have hcases : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases hcases with r | r | r | r | r <;> rw [r] <;> decide
  rcases hk with h | h
  · have hsub : (1 * 2 - k * k) % 5 = (2 - (k * k) % 5) % 5 := by
      rw [Int.sub_emod]
      rfl
    rw [hsub] at h
    rcases hsq with h0 | h0 | h0 <;> rw [h0] at h <;> exact (by decide : ¬(_ = (0 : ℤ))) h
  · have hadd : (1 * 2 + k * k) % 5 = (2 + (k * k) % 5) % 5 := by
      rw [Int.add_emod]
      rfl
    rw [hadd] at h
    rcases hsq with h0 | h0 | h0 <;> rw [h0] at h <;> exact (by decide : ¬(_ = (0 : ℤ))) h

end OMA.P_mo_456836

theorem OMA.solution : type_of% @OMA.S_mo_456836.main :=
  ⟨OMA.P_mo_456836.handleSlide12_invariance,
   OMA.P_mo_456836.blowUp1_invariance,
   OMA.P_mo_456836.homeo_implies_homotopy,
   OMA.P_mo_456836.homotopy_equiv_rel,
   OMA.P_mo_456836.lens_7_1_2_separation,
   OMA.P_mo_456836.lens_5_1_2_obstruction⟩
