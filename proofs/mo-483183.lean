import OMAStatements.S_mo_483183

namespace OMA.S_mo_483183

private theorem base_iff {K : Type} [Field K] [CharP K 5] (x : K) :
    x ^ 5 = x ↔ Base x := by
  have five : (5 : K) = 0 := CharP.cast_eq_zero K 5
  have factor : x * (x-1) * (x+1) * (x-2) * (x+2) = x^5-x := by
    linear_combination (x - x^3) * five
  rw [← sub_eq_zero, ← factor]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, Base]
  tauto

private theorem fixed_iff {K : Type} [Field K] [CharP K 5] (A : Mat K) :
    frob A = A ↔ BaseMatrix A := by
  constructor
  · intro h i j
    exact (base_iff (A i j)).mp (congrFun (congrFun h i) j)
  · intro h
    ext i j
    exact (base_iff (A i j)).mpr (h i j)

theorem complete (K : Type) [Field K] [CharP K 5] [IsAlgClosed K] :
    (∀ A : Mat K, (A.det = 1 ∧ frob A = A) ↔ simplyConnected A) ∧
    ∃ t : K, t ^ 2 = 2 ∧ ∀ A : Mat K,
      (A.det = 1 ∧ (frob A = A ∨ frob A = -A)) ↔ middle t A := by
  classical
  have five : (5 : K) = 0 := CharP.cast_eq_zero K 5
  have sc (A : Mat K) : (A.det = 1 ∧ frob A = A) ↔ simplyConnected A := by
    rw [simplyConnected, fixed_iff]
  refine ⟨sc, ?_⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (n := 2) (by decide)
  have ht4 : t ^ 4 = -1 := by
    calc
      t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = -1 := by rw [ht]; linear_combination five
  have ht5 : t ^ 5 = -t := by
    calc
      t ^ 5 = t ^ 4 * t := by ring
      _ = -t := by rw [ht4]; ring
  have htn : t ≠ 0 := by
    intro h
    have hz : (-1 : K) = 0 := by simpa [h] using ht4.symm
    exact neg_ne_zero.mpr one_ne_zero hz
  refine ⟨t, ht, fun A => ?_⟩
  constructor
  · rintro ⟨hdet, h | h⟩
    · exact Or.inl ((sc A).mp ⟨hdet, h⟩)
    · let B : Mat K := t⁻¹ • A
      have htinv4 : (t⁻¹)^4 = -1 := by rw [inv_pow, ht4]; simp
      have hBdet : B.det = -1 := by
        change Matrix.det (t⁻¹ • A) = -1
        rw [Matrix.det_smul, Fintype.card_fin, htinv4, hdet, mul_one]
      have hB : BaseMatrix B := by
        intro i j
        have hij : (A i j)^5 = -(A i j) := congrFun (congrFun h i) j
        apply (base_iff _).mp
        change (t⁻¹ * A i j)^5 = t⁻¹ * A i j
        rw [mul_pow, inv_pow, ht5, inv_neg, hij, neg_mul_neg]
      have hA : A = t • B := by
        change A = t • (t⁻¹ • A)
        rw [smul_smul, mul_inv_cancel₀ htn, one_smul]
      exact Or.inr ⟨B, hB, hBdet, hA⟩
  · rintro (h | ⟨B, hB, hdet, rfl⟩)
    · exact ⟨((sc A).mpr h).1, Or.inl ((sc A).mpr h).2⟩
    · constructor
      · rw [Matrix.det_smul, Fintype.card_fin, ht4, hdet]
        ring
      · right
        ext i j
        change (t * B i j)^5 = -(t * B i j)
        rw [mul_pow, ht5, (base_iff _).mpr (hB i j), neg_mul]

end OMA.S_mo_483183

theorem OMA.solution : type_of% @OMA.S_mo_483183.main :=
  OMA.S_mo_483183.complete
