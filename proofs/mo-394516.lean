import OMAStatements.S_mo_394516

namespace OMA.S_mo_394516.Proof

private theorem flagMinor2_mul_unitUpper (R : Type) [CommRing R] (A U : Mat4 R)
    (hU : isUnitUpper U) (i₁ i₂ : Fin 4) :
    flagMinor2 (matMul A U) i₁ i₂ = flagMinor2 A i₁ i₂ := by
  have h00 : U 0 0 = 1 := hU.1 0
  have h11 : U 1 1 = 1 := hU.1 1
  have h10 : U 1 0 = 0 := hU.2 1 0 (by decide)
  have h20 : U 2 0 = 0 := hU.2 2 0 (by decide)
  have h30 : U 3 0 = 0 := hU.2 3 0 (by decide)
  have h21 : U 2 1 = 0 := hU.2 2 1 (by decide)
  have h31 : U 3 1 = 0 := hU.2 3 1 (by decide)
  unfold flagMinor2 minor2 matMul
  rw [h00, h11, h10, h20, h30, h21, h31]
  ring

private theorem flagMinor2_mul_diag (R : Type) [CommRing R] (A : Mat4 R) (t : Fin 4 → R)
    (i₁ i₂ : Fin 4) :
    flagMinor2 (matMul A (diagMat t)) i₁ i₂ = (t 0 * t 1) * flagMinor2 A i₁ i₂ := by
  unfold flagMinor2 minor2 matMul diagMat
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

private theorem flagMinor2_cauchy_binet (R : Type) [CommRing R] (A B : Mat4 R)
    (i₁ i₂ : Fin 4) :
    flagMinor2 (matMul A B) i₁ i₂ =
      minor2 A i₁ i₂ 0 1 * flagMinor2 B 0 1 +
      minor2 A i₁ i₂ 0 2 * flagMinor2 B 0 2 +
      minor2 A i₁ i₂ 0 3 * flagMinor2 B 0 3 +
      minor2 A i₁ i₂ 1 2 * flagMinor2 B 1 2 +
      minor2 A i₁ i₂ 1 3 * flagMinor2 B 1 3 +
      minor2 A i₁ i₂ 2 3 * flagMinor2 B 2 3 := by
  unfold flagMinor2 minor2 matMul
  ring

private theorem flagMinor2_plucker (R : Type) [CommRing R] (A : Mat4 R) :
    flagMinor2 A 0 1 * flagMinor2 A 2 3 -
    flagMinor2 A 0 2 * flagMinor2 A 1 3 +
    flagMinor2 A 0 3 * flagMinor2 A 1 2 = 0 := by
  unfold flagMinor2 minor2
  ring

private def basisMat {R : Type} [CommRing R] (r₁ r₂ : Fin 4) : Mat4 R :=
  fun i j => if (i = r₁ ∧ j = 0) ∨ (i = r₂ ∧ j = 1) then 1 else 0

private theorem flagMinor2_basisMat {R : Type} [CommRing R] {r₁ r₂ i₁ i₂ : Fin 4}
    (hr : r₁ < r₂) (hi : i₁ < i₂) :
    flagMinor2 (basisMat r₁ r₂ : Mat4 R) i₁ i₂ =
      if i₁ = r₁ ∧ i₂ = r₂ then 1 else 0 := by
  unfold flagMinor2 minor2 basisMat
  simp only [Fin.reduceEq, and_true, and_false, or_false, false_or]
  have hcd : ¬ (i₁ = r₂ ∧ i₂ = r₁) := by
    rintro ⟨rfl, rfl⟩
    exact Nat.lt_asymm hr hi
  have hzero : (if i₁ = r₂ then (1 : R) else 0) * (if i₂ = r₁ then (1 : R) else 0) = 0 := by
    by_cases h3 : i₁ = r₂
    · by_cases h4 : i₂ = r₁
      · exact absurd ⟨h3, h4⟩ hcd
      · simp [h4]
    · simp [h3]
  rw [hzero, sub_zero]
  by_cases h1 : i₁ = r₁ <;> by_cases h2 : i₂ = r₂ <;> simp [h1, h2]

private theorem flagMinor2_linear_indep (R : Type) [CommRing R]
    (c01 c02 c03 c12 c13 c23 : R)
    (h : ∀ A : Mat4 R,
      c01 * flagMinor2 A 0 1 + c02 * flagMinor2 A 0 2 + c03 * flagMinor2 A 0 3 +
      c12 * flagMinor2 A 1 2 + c13 * flagMinor2 A 1 3 + c23 * flagMinor2 A 2 3 = 0) :
    c01 = 0 ∧ c02 = 0 ∧ c03 = 0 ∧ c12 = 0 ∧ c13 = 0 ∧ c23 = 0 := by
  have evalPair : ∀ (r₁ r₂ : Fin 4), r₁ < r₂ →
      c01 * (if (0 : Fin 4) = r₁ ∧ (1 : Fin 4) = r₂ then (1 : R) else 0) +
      c02 * (if (0 : Fin 4) = r₁ ∧ (2 : Fin 4) = r₂ then (1 : R) else 0) +
      c03 * (if (0 : Fin 4) = r₁ ∧ (3 : Fin 4) = r₂ then (1 : R) else 0) +
      c12 * (if (1 : Fin 4) = r₁ ∧ (2 : Fin 4) = r₂ then (1 : R) else 0) +
      c13 * (if (1 : Fin 4) = r₁ ∧ (3 : Fin 4) = r₂ then (1 : R) else 0) +
      c23 * (if (2 : Fin 4) = r₁ ∧ (3 : Fin 4) = r₂ then (1 : R) else 0) = 0 := by
    intro r₁ r₂ hr
    have hA := h (basisMat r₁ r₂)
    rw [flagMinor2_basisMat hr (by decide), flagMinor2_basisMat hr (by decide),
        flagMinor2_basisMat hr (by decide), flagMinor2_basisMat hr (by decide),
        flagMinor2_basisMat hr (by decide), flagMinor2_basisMat hr (by decide)] at hA
    exact hA
  have h01 := evalPair 0 1 (by decide)
  have h02 := evalPair 0 2 (by decide)
  have h03 := evalPair 0 3 (by decide)
  have h12 := evalPair 1 2 (by decide)
  have h13 := evalPair 1 3 (by decide)
  have h23 := evalPair 2 3 (by decide)
  simp only [Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add] at h01 h02 h03 h12 h13 h23
  exact ⟨h01, h02, h03, h12, h13, h23⟩

end OMA.S_mo_394516.Proof

theorem OMA.solution : type_of% @OMA.S_mo_394516.main :=
  ⟨OMA.S_mo_394516.Proof.flagMinor2_mul_unitUpper,
   OMA.S_mo_394516.Proof.flagMinor2_mul_diag,
   OMA.S_mo_394516.Proof.flagMinor2_cauchy_binet,
   OMA.S_mo_394516.Proof.flagMinor2_plucker,
   OMA.S_mo_394516.Proof.flagMinor2_linear_indep⟩
