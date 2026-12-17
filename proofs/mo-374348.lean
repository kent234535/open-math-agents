import OMAStatements.S_mo_374348

namespace OMA.P_mo_374348

open MvPolynomial OMA.S_mo_374348
open scoped Classical

/-! ### Part 1: Smoothness on all six standard affine charts -/

private lemma pderiv_X_pow_four {k : Type*} [Field k] (r s : Fin 3) :
    pderiv r ((X s : MvPolynomial (Fin 3) k) ^ 4) =
      if r = s then 4 * X s ^ 3 else 0 := by
  rw [Derivation.leibniz_pow]
  simp only [pderiv_X]
  split_ifs with h
  · subst h
    simp only [Pi.single_eq_same]
    ring
  · have hne : s ≠ r := Ne.symm h
    simp [Pi.single_eq_of_ne hne]

private lemma pderiv_nat_mul {k : Type*} [Field k] (r : Fin 3) (n : ℕ)
    (p : MvPolynomial (Fin 3) k) :
    pderiv r ((n : MvPolynomial (Fin 3) k) * p) = n * pderiv r p := by
  rw [show (n : MvPolynomial (Fin 3) k) = C (n : k) from (map_natCast C n).symm,
    pderiv_C_mul]

private lemma chartPoly_smooth (k : Type*) [Field k] [CharZero k]
    (i : Fin 3) (j : Fin 2) :
    Ideal.span
      ({chartPoly k i j,
        pderiv 0 (chartPoly k i j),
        pderiv 1 (chartPoly k i j),
        pderiv 2 (chartPoly k i j)} : Set (MvPolynomial (Fin 3) k)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  set I : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.span {chartPoly k i j, pderiv 0 (chartPoly k i j),
      pderiv 1 (chartPoly k i j), pderiv 2 (chartPoly k i j)}
  have hf : chartPoly k i j ∈ I := Ideal.subset_span (by simp)
  have hd0 : pderiv 0 (chartPoly k i j) ∈ I := Ideal.subset_span (by simp)
  have hd1 : pderiv 1 (chartPoly k i j) ∈ I := Ideal.subset_span (by simp)
  have hd2 : pderiv 2 (chartPoly k i j) ∈ I := Ideal.subset_span (by simp)
  have h2 : (2 : k) ≠ 0 := by norm_num
  have h4 : (4 : k) ≠ 0 := by norm_num
  have h8 : (8 : k) ≠ 0 := by norm_num
  have hC_inv : ∀ (c : k) (p : MvPolynomial (Fin 3) k), c ≠ 0 → C c * p ∈ I → p ∈ I := by
    intro c p hc hp
    have hmul := I.mul_mem_left (C c⁻¹) hp
    have heq : C c⁻¹ * (C c * p) = p := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rwa [heq] at hmul
  have hpderiv2_mul : ∀ (r : Fin 3) (p : MvPolynomial (Fin 3) k),
      pderiv r (2 * p) = 2 * pderiv r p := fun r p => pderiv_nat_mul r 2 p
  have hpderiv3_mul : ∀ (r : Fin 3) (p : MvPolynomial (Fin 3) k),
      pderiv r (3 * p) = 3 * pderiv r p := fun r p => pderiv_nat_mul r 3 p
  fin_cases i <;> fin_cases j
  · simp only [chartPoly] at hf hd0 hd1 hd2
    have hG : (1 + 2 * X 0 ^ 4 + 3 * X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      convert hd2 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hF : (1 + X 0 ^ 4 + X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      have hsub := I.sub_mem hf (I.mul_mem_left (X 2) hG)
      convert hsub using 1
      ring
    have hX0 : (2 + X 0 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem (I.mul_mem_left (C (3 : k)) hF) hG
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hX1 : (1 - X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem (I.mul_mem_left (C (2 : k)) hF) hG
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hd0' : 4 * (1 + 2 * X 2) * X 0 ^ 3 ∈ I := by
      convert hd0 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hd1' : 4 * (1 + 3 * X 2) * X 1 ^ 3 ∈ I := by
      convert hd1 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hL0 : (1 + 2 * X 2 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 8 _ h8
      have hc := I.sub_mem (I.mul_mem_left (4 * (1 + 2 * X 2)) hX0) (I.mul_mem_left (X 0) hd0')
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hL1 : (1 + 3 * X 2 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 4 _ h4
      have hc := I.add_mem (I.mul_mem_left (4 * (1 + 3 * X 2)) hX1) (I.mul_mem_left (X 1) hd1')
      convert hc using 1
      simp only [map_ofNat]
      ring
    have h1 := I.sub_mem (I.mul_mem_left (C (3 : k)) hL0) (I.mul_mem_left (C (2 : k)) hL1)
    convert h1 using 1
    simp only [map_ofNat]
    ring
  · simp only [chartPoly] at hf hd0 hd1 hd2
    have hF : (1 + X 0 ^ 4 + X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      convert hd2 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hG : (1 + 2 * X 0 ^ 4 + 3 * X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      have hsub := I.sub_mem hf (I.mul_mem_left (X 2) hF)
      convert hsub using 1
      ring
    have hX0 : (2 + X 0 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem (I.mul_mem_left (C (3 : k)) hF) hG
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hX1 : (1 - X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem (I.mul_mem_left (C (2 : k)) hF) hG
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hd0' : 4 * (X 2 + 2) * X 0 ^ 3 ∈ I := by
      convert hd0 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hd1' : 4 * (X 2 + 3) * X 1 ^ 3 ∈ I := by
      convert hd1 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hL0 : (X 2 + 2 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 8 _ h8
      have hc := I.sub_mem (I.mul_mem_left (4 * (X 2 + 2)) hX0) (I.mul_mem_left (X 0) hd0')
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hL1 : (X 2 + 3 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 4 _ h4
      have hc := I.add_mem (I.mul_mem_left (4 * (X 2 + 3)) hX1) (I.mul_mem_left (X 1) hd1')
      convert hc using 1
      simp only [map_ofNat]
      ring
    have h1 := I.sub_mem hL1 hL0
    convert h1 using 1
    ring
  · simp only [chartPoly] at hf hd0 hd1 hd2
    have hG : (X 0 ^ 4 + 2 + 3 * X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      convert hd2 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hF : (X 0 ^ 4 + 1 + X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      have hsub := I.sub_mem hf (I.mul_mem_left (X 2) hG)
      convert hsub using 1
      ring
    have hX0 : (2 * X 0 ^ 4 + 1 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem (I.mul_mem_left (C (3 : k)) hF) hG
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hX1 : (1 + 2 * X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem hG hF
      convert hc using 1
      ring
    have hd0' : 4 * (1 + X 2) * X 0 ^ 3 ∈ I := by
      convert hd0 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hd1' : 4 * (1 + 3 * X 2) * X 1 ^ 3 ∈ I := by
      convert hd1 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hL0 : (1 + X 2 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 4 _ h4
      have hc := I.sub_mem (I.mul_mem_left (4 * (1 + X 2)) hX0)
        (I.mul_mem_left (2 * X 0) hd0')
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hL1 : (1 + 3 * X 2 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 4 _ h4
      have hc := I.sub_mem (I.mul_mem_left (4 * (1 + 3 * X 2)) hX1)
        (I.mul_mem_left (2 * X 1) hd1')
      convert hc using 1
      simp only [map_ofNat]
      ring
    apply hC_inv 2 _ h2
    have h1 := I.sub_mem (I.mul_mem_left (C (3 : k)) hL0) hL1
    convert h1 using 1
    simp only [map_ofNat]
    ring
  · simp only [chartPoly] at hf hd0 hd1 hd2
    have hF : (X 0 ^ 4 + 1 + X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      convert hd2 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hG : (X 0 ^ 4 + 2 + 3 * X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      have hsub := I.sub_mem hf (I.mul_mem_left (X 2) hF)
      convert hsub using 1
      ring
    have hX0 : (2 * X 0 ^ 4 + 1 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem (I.mul_mem_left (C (3 : k)) hF) hG
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hX1 : (1 + 2 * X 1 ^ 4 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem hG hF
      convert hc using 1
      ring
    have hd0' : 4 * (X 2 + 1) * X 0 ^ 3 ∈ I := by
      convert hd0 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hd1' : 4 * (X 2 + 3) * X 1 ^ 3 ∈ I := by
      convert hd1 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hL0 : (X 2 + 1 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 4 _ h4
      have hc := I.sub_mem (I.mul_mem_left (4 * (X 2 + 1)) hX0)
        (I.mul_mem_left (2 * X 0) hd0')
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hL1 : (X 2 + 3 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 4 _ h4
      have hc := I.sub_mem (I.mul_mem_left (4 * (X 2 + 3)) hX1)
        (I.mul_mem_left (2 * X 1) hd1')
      convert hc using 1
      simp only [map_ofNat]
      ring
    apply hC_inv 2 _ h2
    have h1 := I.sub_mem hL1 hL0
    convert h1 using 1
    simp only [map_ofNat]
    ring
  · simp only [chartPoly] at hf hd0 hd1 hd2
    have hG : (X 0 ^ 4 + 2 * X 1 ^ 4 + 3 : MvPolynomial (Fin 3) k) ∈ I := by
      convert hd2 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hF : (X 0 ^ 4 + X 1 ^ 4 + 1 : MvPolynomial (Fin 3) k) ∈ I := by
      have hsub := I.sub_mem hf (I.mul_mem_left (X 2) hG)
      convert hsub using 1
      ring
    have hX0 : (X 0 ^ 4 - 1 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem (I.mul_mem_left (C (2 : k)) hF) hG
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hX1 : (X 1 ^ 4 + 2 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem hG hF
      convert hc using 1
      ring
    have hd0' : 4 * (1 + X 2) * X 0 ^ 3 ∈ I := by
      convert hd0 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hd1' : 4 * (1 + 2 * X 2) * X 1 ^ 3 ∈ I := by
      convert hd1 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hL0 : (1 + X 2 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 4 _ h4
      have hc := I.sub_mem (I.mul_mem_left (X 0) hd0') (I.mul_mem_left (4 * (1 + X 2)) hX0)
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hL1 : (1 + 2 * X 2 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 8 _ h8
      have hc := I.sub_mem (I.mul_mem_left (4 * (1 + 2 * X 2)) hX1) (I.mul_mem_left (X 1) hd1')
      convert hc using 1
      simp only [map_ofNat]
      ring
    have h1 := I.sub_mem (I.mul_mem_left (C (2 : k)) hL0) hL1
    convert h1 using 1
    simp only [map_ofNat]
    ring
  · simp only [chartPoly] at hf hd0 hd1 hd2
    have hF : (X 0 ^ 4 + X 1 ^ 4 + 1 : MvPolynomial (Fin 3) k) ∈ I := by
      convert hd2 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hG : (X 0 ^ 4 + 2 * X 1 ^ 4 + 3 : MvPolynomial (Fin 3) k) ∈ I := by
      have hsub := I.sub_mem hf (I.mul_mem_left (X 2) hF)
      convert hsub using 1
      ring
    have hX0 : (X 0 ^ 4 - 1 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem (I.mul_mem_left (C (2 : k)) hF) hG
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hX1 : (X 1 ^ 4 + 2 : MvPolynomial (Fin 3) k) ∈ I := by
      have hc := I.sub_mem hG hF
      convert hc using 1
      ring
    have hd0' : 4 * (X 2 + 1) * X 0 ^ 3 ∈ I := by
      convert hd0 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hd1' : 4 * (X 2 + 2) * X 1 ^ 3 ∈ I := by
      convert hd1 using 1
      simp only [one_pow, map_add, Derivation.leibniz, Derivation.map_one_eq_zero,
        hpderiv2_mul, hpderiv3_mul, pderiv_X_pow_four, pderiv_X, smul_eq_mul,
        Pi.single_apply, Fin.reduceEq, ↓reduceIte]
      ring
    have hL0 : (X 2 + 1 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 4 _ h4
      have hc := I.sub_mem (I.mul_mem_left (X 0) hd0') (I.mul_mem_left (4 * (X 2 + 1)) hX0)
      convert hc using 1
      simp only [map_ofNat]
      ring
    have hL1 : (X 2 + 2 : MvPolynomial (Fin 3) k) ∈ I := by
      apply hC_inv 8 _ h8
      have hc := I.sub_mem (I.mul_mem_left (4 * (X 2 + 2)) hX1) (I.mul_mem_left (X 1) hd1')
      convert hc using 1
      simp only [map_ofNat]
      ring
    have h1 := I.sub_mem hL1 hL0
    convert h1 using 1
    ring

/-! ### Part 2: Very ampleness of `L = 𝒪_X(1, 1)` (Segre chart surjectivity) -/

private lemma segreChartHom_surjective (k : Type*) [Field k] (i : Fin 3) (j : Fin 2) :
    Function.Surjective (segreChartHom k i j) := by
  unfold segreChartHom
  refine (Ideal.Quotient.mk_surjective).comp ?_
  set px : Fin 3 → MvPolynomial (Fin 3) k := fun a =>
    match i, a with
    | 0, 0 => 1 | 0, 1 => X 0 | 0, 2 => X 1
    | 1, 0 => X 0 | 1, 1 => 1 | 1, 2 => X 1
    | 2, 0 => X 0 | 2, 1 => X 1 | 2, 2 => 1
  set pu : Fin 2 → MvPolynomial (Fin 3) k := fun b => if b = j then 1 else X 2
  set φ : MvPolynomial (Fin 3 × Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval fun p : Fin 3 × Fin 2 => px p.1 * pu p.2
  have hX : ∀ r : Fin 3, ∃ q, φ q = X r := by
    intro r
    fin_cases i <;> fin_cases j <;> fin_cases r
    · exact ⟨X (1, 0), by simp [φ, px, pu]⟩
    · exact ⟨X (2, 0), by simp [φ, px, pu]⟩
    · exact ⟨X (0, 1), by simp [φ, px, pu]⟩
    · exact ⟨X (1, 1), by simp [φ, px, pu]⟩
    · exact ⟨X (2, 1), by simp [φ, px, pu]⟩
    · exact ⟨X (0, 0), by simp [φ, px, pu]⟩
    · exact ⟨X (0, 0), by simp [φ, px, pu]⟩
    · exact ⟨X (2, 0), by simp [φ, px, pu]⟩
    · exact ⟨X (1, 1), by simp [φ, px, pu]⟩
    · exact ⟨X (0, 1), by simp [φ, px, pu]⟩
    · exact ⟨X (2, 1), by simp [φ, px, pu]⟩
    · exact ⟨X (1, 0), by simp [φ, px, pu]⟩
    · exact ⟨X (0, 0), by simp [φ, px, pu]⟩
    · exact ⟨X (1, 0), by simp [φ, px, pu]⟩
    · exact ⟨X (2, 1), by simp [φ, px, pu]⟩
    · exact ⟨X (0, 1), by simp [φ, px, pu]⟩
    · exact ⟨X (1, 1), by simp [φ, px, pu]⟩
    · exact ⟨X (2, 0), by simp [φ, px, pu]⟩
  change Function.Surjective φ
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, by simp [φ]⟩
  | add p1 p2 ih1 ih2 =>
    rcases ih1 with ⟨q1, rfl⟩
    rcases ih2 with ⟨q2, rfl⟩
    exact ⟨q1 + q2, map_add φ q1 q2⟩
  | mul_X p r ih =>
    rcases ih with ⟨q, rfl⟩
    rcases hX r with ⟨qr, hqr⟩
    exact ⟨q * qr, by rw [map_mul, hqr]⟩

/-! ### Part 3: Ambient sections, exponent evaluation, and injectivity of `· P` -/

private noncomputable def evalExp {k : Type*} [Field k] {a b : ℤ}
    {I : Finset (Fin 3)} {J : Finset (Fin 2)}
    (f : AmbientSec k a b I J) (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)) : k :=
  if h : IsValidExp a b I J e then f ⟨e, h⟩ else 0

private lemma evalExp_eq_of_valid {k : Type*} [Field k] {a b : ℤ}
    {I : Finset (Fin 3)} {J : Finset (Fin 2)}
    (f : AmbientSec k a b I J) {e : (Fin 3 → ℤ) × (Fin 2 → ℤ)}
    (h : IsValidExp a b I J e) : evalExp f e = f ⟨e, h⟩ :=
  dif_pos h

private lemma evalExp_eq_zero_of_not_valid {k : Type*} [Field k] {a b : ℤ}
    {I : Finset (Fin 3)} {J : Finset (Fin 2)}
    (f : AmbientSec k a b I J) {e : (Fin 3 → ℤ) × (Fin 2 → ℤ)}
    (h : ¬ IsValidExp a b I J e) : evalExp f e = 0 :=
  dif_neg h

private lemma ambientSec_ext_evalExp {k : Type*} [Field k] {a b : ℤ}
    {I : Finset (Fin 3)} {J : Finset (Fin 2)}
    {f g : AmbientSec k a b I J}
    (h : ∀ e, IsValidExp a b I J e → evalExp f e = evalExp g e) : f = g := by
  ext ⟨e, he⟩
  have := h e he
  rwa [evalExp_eq_of_valid f he, evalExp_eq_of_valid g he] at this

private lemma evalExp_add {k : Type*} [Field k] {a b : ℤ}
    {I : Finset (Fin 3)} {J : Finset (Fin 2)}
    (f g : AmbientSec k a b I J) (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)) :
    evalExp (f + g) e = evalExp f e + evalExp g e := by
  unfold evalExp
  split_ifs
  · exact Finsupp.add_apply f g _
  · simp

private lemma evalExp_sub {k : Type*} [Field k] {a b : ℤ}
    {I : Finset (Fin 3)} {J : Finset (Fin 2)}
    (f g : AmbientSec k a b I J) (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)) :
    evalExp (f - g) e = evalExp f e - evalExp g e := by
  unfold evalExp
  split_ifs
  · exact Finsupp.sub_apply f g _
  · simp

private lemma evalExp_neg {k : Type*} [Field k] {a b : ℤ}
    {I : Finset (Fin 3)} {J : Finset (Fin 2)}
    (f : AmbientSec k a b I J) (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)) :
    evalExp (-f) e = -evalExp f e := by
  unfold evalExp
  split_ifs
  · exact Finsupp.neg_apply f _
  · simp

private lemma evalExp_zero {k : Type*} [Field k] {a b : ℤ}
    {I : Finset (Fin 3)} {J : Finset (Fin 2)}
    (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)) :
    evalExp (0 : AmbientSec k a b I J) e = 0 := by
  unfold evalExp
  split_ifs <;> simp

private lemma evalExp_ambientRes {k : Type*} [Field k] {a b : ℤ}
    {I I' : Finset (Fin 3)} {J J' : Finset (Fin 2)}
    (hI : I ⊆ I') (hJ : J ⊆ J')
    (f : AmbientSec k a b I J) (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)) :
    evalExp (ambientRes k a b hI hJ f) e = evalExp f e := by
  unfold evalExp ambientRes
  simp only [Finsupp.lmapDomain_apply]
  have hinj : Function.Injective (fun x : { e // IsValidExp a b I J e } =>
      (⟨x.1, x.2.1, x.2.2.1,
        fun i hi => x.2.2.2.1 i fun h => hi (hI h),
        fun j hj => x.2.2.2.2 j fun h => hj (hJ h)⟩ : { e // IsValidExp a b I' J' e })) := by
    intro x y hxy
    exact Subtype.ext (congrArg (Subtype.val (p := IsValidExp a b I' J')) hxy)
  by_cases h' : IsValidExp a b I' J' e
  · rw [dif_pos h']
    by_cases h : IsValidExp a b I J e
    · rw [dif_pos h]
      exact Finsupp.mapDomain_apply hinj f ⟨e, h⟩
    · rw [dif_neg h]
      by_cases hmem : (⟨e, h'⟩ : { e // IsValidExp a b I' J' e }) ∈
          Set.range (fun x : { e // IsValidExp a b I J e } =>
            (⟨x.1, x.2.1, x.2.2.1,
              fun i hi => x.2.2.2.1 i fun h0 => hi (hI h0),
              fun j hj => x.2.2.2.2 j fun h0 => hj (hJ h0)⟩ : { e // IsValidExp a b I' J' e }))
      · rcases hmem with ⟨x, hx⟩
        have heq : x.1 = e := congrArg (Subtype.val (p := IsValidExp a b I' J')) hx
        exact absurd (heq ▸ x.2) h
      · exact Finsupp.mapDomain_of_notMem_range f _ hmem
  · rw [dif_neg h']
    have hnot : ¬ IsValidExp a b I J e := fun h =>
      h' ⟨h.1, h.2.1,
        fun i hi => h.2.2.1 i fun h0 => hi (hI h0),
        fun j hj => h.2.2.2 j fun h0 => hj (hJ h0)⟩
    rw [dif_neg hnot]

private lemma ambientRes_comp_ambientMulP {k : Type*} [Field k] (a b : ℤ)
    {I I' : Finset (Fin 3)} {J J' : Finset (Fin 2)} (hI : I ⊆ I') (hJ : J ⊆ J')
    (y : AmbientSec k (a - 4) (b - 1) I J) :
    ambientRes k a b hI hJ (ambientMulP k a b I J y) =
      ambientMulP k a b I' J' (ambientRes k (a - 4) (b - 1) hI hJ y) := by
  simp only [ambientMulP, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  have hcomm : ∀ (d1 : Fin 3 → ℤ) (d2 : Fin 2 → ℤ)
      (hd1 : d1 0 + d1 1 + d1 2 = 4) (hd2 : d2 0 + d2 1 = 1)
      (hnn1 : ∀ i, 0 ≤ d1 i) (hnn2 : ∀ j, 0 ≤ d2 j),
      ambientRes k a b hI hJ (ambientShift k a b I J d1 d2 hd1 hd2 hnn1 hnn2 y) =
      ambientShift k a b I' J' d1 d2 hd1 hd2 hnn1 hnn2
        (ambientRes k (a - 4) (b - 1) hI hJ y) := fun _ _ _ _ _ _ => by
    simp only [ambientRes, ambientShift, Finsupp.lmapDomain_apply]
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  rw [hcomm, hcomm, hcomm, hcomm, hcomm, hcomm]

private noncomputable def filterSec {k : Type*} [Field k] {a b : ℤ}
    {I I' : Finset (Fin 3)} {J J' : Finset (Fin 2)}
    (P : (Fin 3 → ℤ) × (Fin 2 → ℤ) → Prop)
    (hvalid : ∀ e, IsValidExp a b I J e → P e → IsValidExp a b I' J' e)
    (f : AmbientSec k a b I J) : AmbientSec k a b I' J' :=
  Finsupp.sum f fun x c =>
    if hP : P x.1 then Finsupp.single ⟨x.1, hvalid x.1 x.2 hP⟩ c else 0

private lemma evalExp_filterSec {k : Type*} [Field k] {a b : ℤ}
    {I I' : Finset (Fin 3)} {J J' : Finset (Fin 2)}
    (P : (Fin 3 → ℤ) × (Fin 2 → ℤ) → Prop)
    (hvalid : ∀ e, IsValidExp a b I J e → P e → IsValidExp a b I' J' e)
    (f : AmbientSec k a b I J) (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)) :
    evalExp (filterSec P hvalid f) e = if P e then evalExp f e else 0 := by
  unfold filterSec
  by_cases hI : IsValidExp a b I J e
  · by_cases hP : P e
    · have hI' : IsValidExp a b I' J' e := hvalid e hI hP
      rw [if_pos hP, evalExp_eq_of_valid _ hI', evalExp_eq_of_valid _ hI,
        Finsupp.sum_apply, Finsupp.sum]
      by_cases hmem : (⟨e, hI⟩ : { x // IsValidExp a b I J x }) ∈ f.support
      · rw [Finset.sum_eq_single ⟨e, hI⟩]
        · simp [hP]
        · intro x _ hne
          split_ifs with hPx
          · apply Finsupp.single_eq_of_ne
            intro heq
            exact hne (Subtype.ext (congrArg (Subtype.val (p := IsValidExp a b I' J')) heq).symm)
          · rfl
        · intro hnot
          exact absurd hmem hnot
      · have hf0 : f ⟨e, hI⟩ = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [hf0]
        apply Finset.sum_eq_zero
        intro x hx
        split_ifs with hPx
        · apply Finsupp.single_eq_of_ne
          intro heq
          have hx' : x = ⟨e, hI⟩ :=
            Subtype.ext (congrArg (Subtype.val (p := IsValidExp a b I' J')) heq).symm
          exact hmem (hx' ▸ hx)
        · rfl
    · rw [if_neg hP]
      unfold evalExp
      split_ifs with hI'
      · rw [Finsupp.sum_apply, Finsupp.sum]
        apply Finset.sum_eq_zero
        intro x _
        split_ifs with hPx
        · apply Finsupp.single_eq_of_ne
          intro heq
          have : x.1 = e := (congrArg (Subtype.val (p := IsValidExp a b I' J')) heq).symm
          exact hP (this ▸ hPx)
        · rfl
      · rfl
  · rw [evalExp_eq_zero_of_not_valid f hI, ite_self]
    unfold evalExp
    split_ifs with hI'
    · rw [Finsupp.sum_apply, Finsupp.sum]
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with hPx
      · apply Finsupp.single_eq_of_ne
        intro heq
        have : x.1 = e := (congrArg (Subtype.val (p := IsValidExp a b I' J')) heq).symm
        exact hI (this ▸ x.2)
      · rfl
    · rfl

private lemma ambientShift_apply_eq_zero_of_ne {k : Type*} [Field k] (a b : ℤ)
    (I : Finset (Fin 3)) (J : Finset (Fin 2))
    (d1 : Fin 3 → ℤ) (d2 : Fin 2 → ℤ)
    (hd1 : d1 0 + d1 1 + d1 2 = 4) (hd2 : d2 0 + d2 1 = 1)
    (hnn1 : ∀ i, 0 ≤ d1 i) (hnn2 : ∀ j, 0 ≤ d2 j)
    (x : AmbientSec k (a - 4) (b - 1) I J)
    (t : { e // IsValidExp a b I J e })
    (hnone : ∀ e ∈ x.support, e.1.1 + d1 ≠ t.1.1 ∨ e.1.2 + d2 ≠ t.1.2) :
    ambientShift k a b I J d1 d2 hd1 hd2 hnn1 hnn2 x t = 0 := by
  unfold ambientShift
  simp only [Finsupp.lmapDomain_apply]
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro e he
  apply Finsupp.single_eq_of_ne
  intro hEq
  have hval : (e.1.1 + d1, e.1.2 + d2) = t.1 :=
    (congrArg (Subtype.val (p := IsValidExp a b I J)) hEq).symm
  rcases hnone e he with h1 | h2
  · exact h1 (congrArg Prod.fst hval)
  · exact h2 (congrArg Prod.snd hval)

private lemma ambientMulP_injective (k : Type*) [Field k] (a b : ℤ)
    (I : Finset (Fin 3)) (J : Finset (Fin 2)) :
    Function.Injective (ambientMulP k a b I J) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hne : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx0
  obtain ⟨e1, he1, hmax1⟩ := Finset.exists_max_image x.support (fun e => e.1.1 0) hne
  let S1 := x.support.filter (fun e => e.1.1 0 = e1.1.1 0)
  have hne1 : S1.Nonempty := ⟨e1, Finset.mem_filter.mpr ⟨he1, rfl⟩⟩
  obtain ⟨e0, he0S1, hmax2⟩ := Finset.exists_max_image S1 (fun e => e.1.2 0) hne1
  have he0 : e0 ∈ x.support := (Finset.mem_filter.mp he0S1).1
  have he0_fst : e0.1.1 0 = e1.1.1 0 := (Finset.mem_filter.mp he0S1).2
  let t : { e // IsValidExp a b I J e } :=
    ⟨(e0.1.1 + ![4, 0, 0], e0.1.2 + ![1, 0]),
      by have h := e0.2.1; simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; omega,
      by have h := e0.2.2.1; simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega,
      fun i hi => add_nonneg (e0.2.2.2.1 i hi) (by fin_cases i <;> decide),
      fun j hj => add_nonneg (e0.2.2.2.2 j hj) (by fin_cases j <;> decide)⟩
  have ht0 := congrArg (fun f : AmbientSec k a b I J => f t) hx
  simp only [ambientMulP, LinearMap.add_apply, LinearMap.smul_apply, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply] at ht0
  have hterm1 : ambientShift k a b I J ![4, 0, 0] ![1, 0] (by decide) (by decide)
      (by decide) (by decide) x t = x e0 := by
    unfold ambientShift
    simp only [Finsupp.lmapDomain_apply]
    have hinj : Function.Injective (fun e : { e // IsValidExp (a - 4) (b - 1) I J e } =>
        (⟨(e.1.1 + ![4, 0, 0], e.1.2 + ![1, 0]),
          by have h := e.2.1; simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; omega,
          by have h := e.2.2.1; simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega,
          fun i hi => add_nonneg (e.2.2.2.1 i hi) (by fin_cases i <;> decide),
          fun j hj => add_nonneg (e.2.2.2.2 j hj) (by fin_cases j <;> decide)⟩ :
          { e // IsValidExp a b I J e })) := by
      intro u v huv
      have hval := congrArg Subtype.val huv
      exact Subtype.ext (Prod.ext (add_right_cancel (congrArg Prod.fst hval))
        (add_right_cancel (congrArg Prod.snd hval)))
    exact Finsupp.mapDomain_apply hinj x e0
  have hterm2 : ambientShift k a b I J ![0, 4, 0] ![1, 0] (by decide) (by decide)
      (by decide) (by decide) x t = 0 := by
    apply ambientShift_apply_eq_zero_of_ne
    intro e he
    left
    intro heq
    have h0 := congrFun heq 0
    simp only [Pi.add_apply, Matrix.cons_val_zero, t] at h0
    have hle := hmax1 e he
    omega
  have hterm3 : ambientShift k a b I J ![0, 0, 4] ![1, 0] (by decide) (by decide)
      (by decide) (by decide) x t = 0 := by
    apply ambientShift_apply_eq_zero_of_ne
    intro e he
    left
    intro heq
    have h0 := congrFun heq 0
    simp only [Pi.add_apply, Matrix.cons_val_zero, t] at h0
    have hle := hmax1 e he
    omega
  have hterm4 : ambientShift k a b I J ![4, 0, 0] ![0, 1] (by decide) (by decide)
      (by decide) (by decide) x t = 0 := by
    apply ambientShift_apply_eq_zero_of_ne
    intro e he
    by_cases hfst : e.1.1 0 = e1.1.1 0
    · right
      intro heq
      have h0 := congrFun heq 0
      simp only [Pi.add_apply, Matrix.cons_val_zero, t] at h0
      have hle := hmax2 e (Finset.mem_filter.mpr ⟨he, hfst⟩)
      omega
    · left
      intro heq
      have h0 := congrFun heq 0
      simp only [Pi.add_apply, Matrix.cons_val_zero, t] at h0
      omega
  have hterm5 : ambientShift k a b I J ![0, 4, 0] ![0, 1] (by decide) (by decide)
      (by decide) (by decide) x t = 0 := by
    apply ambientShift_apply_eq_zero_of_ne
    intro e he
    left
    intro heq
    have h0 := congrFun heq 0
    simp only [Pi.add_apply, Matrix.cons_val_zero, t] at h0
    have hle := hmax1 e he
    omega
  have hterm6 : ambientShift k a b I J ![0, 0, 4] ![0, 1] (by decide) (by decide)
      (by decide) (by decide) x t = 0 := by
    apply ambientShift_apply_eq_zero_of_ne
    intro e he
    left
    intro heq
    have h0 := congrFun heq 0
    simp only [Pi.add_apply, Matrix.cons_val_zero, t] at h0
    have hle := hmax1 e he
    omega
  rw [hterm1, hterm2, hterm3, hterm4, hterm5, hterm6] at ht0
  simp only [add_zero, smul_zero] at ht0
  exact (Finsupp.mem_support_iff.mp he0) ht0

/-! ### Ambient Čech complex and explicit component formulas -/

private def AmbCechGroup (k : Type*) [Field k] (a b : ℤ) : ℕ → Type _
  | 0 => ∀ p : Fin 3 × Fin 2, AmbientSec k a b {p.1} {p.2}
  | 1 => (∀ p : Fin 3 × Fin 2, AmbientSec k a b (pair3 p.1) {p.2}) ×
      (∀ i : Fin 3, AmbientSec k a b {i} {0, 1})
  | 2 => (∀ j : Fin 2, AmbientSec k a b {0, 1, 2} {j}) ×
      (∀ i : Fin 3, AmbientSec k a b (pair3 i) {0, 1})
  | 3 => AmbientSec k a b {0, 1, 2} {0, 1}
  | _ + 4 => PUnit

private noncomputable instance instAddCommGroupAmbCechGroup (k : Type*) [Field k] (a b : ℤ) :
    ∀ q : ℕ, AddCommGroup (AmbCechGroup k a b q)
  | 0 => inferInstanceAs (AddCommGroup (∀ p : Fin 3 × Fin 2, AmbientSec k a b {p.1} {p.2}))
  | 1 => inferInstanceAs (AddCommGroup
      ((∀ p : Fin 3 × Fin 2, AmbientSec k a b (pair3 p.1) {p.2}) ×
        (∀ i : Fin 3, AmbientSec k a b {i} {0, 1})))
  | 2 => inferInstanceAs (AddCommGroup
      ((∀ j : Fin 2, AmbientSec k a b {0, 1, 2} {j}) ×
        (∀ i : Fin 3, AmbientSec k a b (pair3 i) {0, 1})))
  | 3 => inferInstanceAs (AddCommGroup (AmbientSec k a b {0, 1, 2} {0, 1}))
  | _ + 4 => inferInstanceAs (AddCommGroup PUnit)

private noncomputable instance instModuleAmbCechGroup (k : Type*) [Field k] (a b : ℤ) :
    ∀ q : ℕ, Module k (AmbCechGroup k a b q)
  | 0 => inferInstanceAs (Module k (∀ p : Fin 3 × Fin 2, AmbientSec k a b {p.1} {p.2}))
  | 1 => inferInstanceAs (Module k
      ((∀ p : Fin 3 × Fin 2, AmbientSec k a b (pair3 p.1) {p.2}) ×
        (∀ i : Fin 3, AmbientSec k a b {i} {0, 1})))
  | 2 => inferInstanceAs (Module k
      ((∀ j : Fin 2, AmbientSec k a b {0, 1, 2} {j}) ×
        (∀ i : Fin 3, AmbientSec k a b (pair3 i) {0, 1})))
  | 3 => inferInstanceAs (Module k (AmbientSec k a b {0, 1, 2} {0, 1}))
  | _ + 4 => inferInstanceAs (Module k PUnit)

private noncomputable def ambCechDiff (k : Type*) [Field k] (a b : ℤ) :
    ∀ q : ℕ, AmbCechGroup k a b q →ₗ[k] AmbCechGroup k a b (q + 1)
  | 0 =>
    let pr0 (q : Fin 3 × Fin 2) : AmbCechGroup k a b 0 →ₗ[k] AmbientSec k a b {q.1} {q.2} :=
      LinearMap.proj (R := k) (φ := fun p : Fin 3 × Fin 2 => AmbientSec k a b {p.1} {p.2}) q
    let dH : AmbCechGroup k a b 0 →ₗ[k]
        (∀ p : Fin 3 × Fin 2, AmbientSec k a b (pair3 p.1) {p.2}) :=
      LinearMap.pi fun p => match p.1 with
        | 0 =>
          (ambientRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 0)
              (Finset.Subset.refl _)).comp (pr0 (1, p.2)) -
          (ambientRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 0)
              (Finset.Subset.refl _)).comp (pr0 (0, p.2))
        | 1 =>
          (ambientRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 1)
              (Finset.Subset.refl _)).comp (pr0 (2, p.2)) -
          (ambientRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 1)
              (Finset.Subset.refl _)).comp (pr0 (0, p.2))
        | 2 =>
          (ambientRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 2)
              (Finset.Subset.refl _)).comp (pr0 (2, p.2)) -
          (ambientRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 2)
              (Finset.Subset.refl _)).comp (pr0 (1, p.2))
    let dV : AmbCechGroup k a b 0 →ₗ[k] (∀ i : Fin 3, AmbientSec k a b {i} {0, 1}) :=
      LinearMap.pi fun i =>
        (ambientRes k a b (Finset.Subset.refl _)
            (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1})).comp
          (LinearMap.proj (R := k) (φ := fun p : Fin 3 × Fin 2 => AmbientSec k a b {p.1} {p.2})
            (i, (1 : Fin 2))) -
        (ambientRes k a b (Finset.Subset.refl _)
            (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})).comp
          (LinearMap.proj (R := k) (φ := fun p : Fin 3 × Fin 2 => AmbientSec k a b {p.1} {p.2})
            (i, (0 : Fin 2)))
    LinearMap.prod dH dV
  | 1 =>
    let p1 : AmbCechGroup k a b 1 →ₗ[k]
        (∀ p : Fin 3 × Fin 2, AmbientSec k a b (pair3 p.1) {p.2}) :=
      LinearMap.fst k (∀ p : Fin 3 × Fin 2, AmbientSec k a b (pair3 p.1) {p.2})
        (∀ i : Fin 3, AmbientSec k a b {i} {0, 1})
    let p2 : AmbCechGroup k a b 1 →ₗ[k] (∀ i : Fin 3, AmbientSec k a b {i} {0, 1}) :=
      LinearMap.snd k (∀ p : Fin 3 × Fin 2, AmbientSec k a b (pair3 p.1) {p.2})
        (∀ i : Fin 3, AmbientSec k a b {i} {0, 1})
    let dH : AmbCechGroup k a b 1 →ₗ[k] (∀ j : Fin 2, AmbientSec k a b {0, 1, 2} {j}) :=
      LinearMap.pi fun j =>
        (ambientRes k a b (by decide : pair3 2 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
            ((LinearMap.proj ((2 : Fin 3), j)).comp p1) -
        (ambientRes k a b (by decide : pair3 1 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
            ((LinearMap.proj ((1 : Fin 3), j)).comp p1) +
        (ambientRes k a b (by decide : pair3 0 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
            ((LinearMap.proj ((0 : Fin 3), j)).comp p1)
    let dMix : AmbCechGroup k a b 1 →ₗ[k] (∀ i : Fin 3, AmbientSec k a b (pair3 i) {0, 1}) :=
      LinearMap.pi fun i =>
        let vert : AmbCechGroup k a b 1 →ₗ[k] AmbientSec k a b (pair3 i) {0, 1} :=
          -((ambientRes k a b (Finset.Subset.refl (pair3 i))
                (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1})).comp
                ((LinearMap.proj (i, (1 : Fin 2))).comp p1) -
            (ambientRes k a b (Finset.Subset.refl (pair3 i))
                (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})).comp
                ((LinearMap.proj (i, (0 : Fin 2))).comp p1))
        let horiz : AmbCechGroup k a b 1 →ₗ[k] AmbientSec k a b (pair3 i) {0, 1} :=
          match i with
          | 0 =>
            (ambientRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 0)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (1 : Fin 3)).comp p2) -
            (ambientRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 0)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (0 : Fin 3)).comp p2)
          | 1 =>
            (ambientRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 1)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (2 : Fin 3)).comp p2) -
            (ambientRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 1)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (0 : Fin 3)).comp p2)
          | 2 =>
            (ambientRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 2)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (2 : Fin 3)).comp p2) -
            (ambientRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 2)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (1 : Fin 3)).comp p2)
        vert + horiz
    LinearMap.prod dH dMix
  | 2 =>
    let p1 : AmbCechGroup k a b 2 →ₗ[k] (∀ j : Fin 2, AmbientSec k a b {0, 1, 2} {j}) :=
      LinearMap.fst k (∀ j : Fin 2, AmbientSec k a b {0, 1, 2} {j})
        (∀ i : Fin 3, AmbientSec k a b (pair3 i) {0, 1})
    let p2 : AmbCechGroup k a b 2 →ₗ[k] (∀ i : Fin 3, AmbientSec k a b (pair3 i) {0, 1}) :=
      LinearMap.snd k (∀ j : Fin 2, AmbientSec k a b {0, 1, 2} {j})
        (∀ i : Fin 3, AmbientSec k a b (pair3 i) {0, 1})
    ((ambientRes k a b (Finset.Subset.refl _)
        (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1})).comp ((LinearMap.proj (1 : Fin 2)).comp p1) -
     (ambientRes k a b (Finset.Subset.refl _)
        (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})).comp ((LinearMap.proj (0 : Fin 2)).comp p1)) +
    ((ambientRes k a b (by decide : pair3 2 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
        ((LinearMap.proj (2 : Fin 3)).comp p2) -
     (ambientRes k a b (by decide : pair3 1 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
        ((LinearMap.proj (1 : Fin 3)).comp p2) +
     (ambientRes k a b (by decide : pair3 0 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
        ((LinearMap.proj (0 : Fin 3)).comp p2))
  | _ + 3 => 0

private lemma ambCechDiff0_fst_0 {k : Type*} [Field k] (a b : ℤ)
    (x : AmbCechGroup k a b 0) (j : Fin 2) :
    (ambCechDiff k a b 0 x).1 (0, j) =
      ambientRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 0)
        (Finset.Subset.refl _) (x (1, j)) -
      ambientRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 0)
        (Finset.Subset.refl _) (x (0, j)) := rfl

private lemma ambCechDiff0_fst_1 {k : Type*} [Field k] (a b : ℤ)
    (x : AmbCechGroup k a b 0) (j : Fin 2) :
    (ambCechDiff k a b 0 x).1 (1, j) =
      ambientRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 1)
        (Finset.Subset.refl _) (x (2, j)) -
      ambientRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 1)
        (Finset.Subset.refl _) (x (0, j)) := rfl

private lemma ambCechDiff0_fst_2 {k : Type*} [Field k] (a b : ℤ)
    (x : AmbCechGroup k a b 0) (j : Fin 2) :
    (ambCechDiff k a b 0 x).1 (2, j) =
      ambientRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 2)
        (Finset.Subset.refl _) (x (2, j)) -
      ambientRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 2)
        (Finset.Subset.refl _) (x (1, j)) := rfl

private lemma ambCechDiff0_snd {k : Type*} [Field k] (a b : ℤ)
    (x : AmbCechGroup k a b 0) (i : Fin 3) :
    (ambCechDiff k a b 0 x).2 i =
      ambientRes k a b (Finset.Subset.refl _)
        (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (x (i, 1)) -
      ambientRes k a b (Finset.Subset.refl _)
        (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (x (i, 0)) := rfl

private lemma ambCechDiff1_fst {k : Type*} [Field k] (a b : ℤ)
    (y : AmbCechGroup k a b 1) (j : Fin 2) :
    (ambCechDiff k a b 1 y).1 j =
      ambientRes k a b (by decide : pair3 2 ⊆ {0, 1, 2}) (Finset.Subset.refl _) (y.1 (2, j)) -
      ambientRes k a b (by decide : pair3 1 ⊆ {0, 1, 2}) (Finset.Subset.refl _) (y.1 (1, j)) +
      ambientRes k a b (by decide : pair3 0 ⊆ {0, 1, 2}) (Finset.Subset.refl _) (y.1 (0, j)) := rfl

private lemma ambCechDiff1_snd_0 {k : Type*} [Field k] (a b : ℤ)
    (y : AmbCechGroup k a b 1) :
    (ambCechDiff k a b 1 y).2 0 =
      -(ambientRes k a b (Finset.Subset.refl (pair3 0))
          (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (y.1 (0, 1)) -
        ambientRes k a b (Finset.Subset.refl (pair3 0))
          (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (y.1 (0, 0))) +
      (ambientRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 0)
          (Finset.Subset.refl _) (y.2 1) -
        ambientRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 0)
          (Finset.Subset.refl _) (y.2 0)) := rfl

private lemma ambCechDiff1_snd_1 {k : Type*} [Field k] (a b : ℤ)
    (y : AmbCechGroup k a b 1) :
    (ambCechDiff k a b 1 y).2 1 =
      -(ambientRes k a b (Finset.Subset.refl (pair3 1))
          (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (y.1 (1, 1)) -
        ambientRes k a b (Finset.Subset.refl (pair3 1))
          (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (y.1 (1, 0))) +
      (ambientRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 1)
          (Finset.Subset.refl _) (y.2 2) -
        ambientRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 1)
          (Finset.Subset.refl _) (y.2 0)) := rfl

private lemma ambCechDiff1_snd_2 {k : Type*} [Field k] (a b : ℤ)
    (y : AmbCechGroup k a b 1) :
    (ambCechDiff k a b 1 y).2 2 =
      -(ambientRes k a b (Finset.Subset.refl (pair3 2))
          (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (y.1 (2, 1)) -
        ambientRes k a b (Finset.Subset.refl (pair3 2))
          (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (y.1 (2, 0))) +
      (ambientRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 2)
          (Finset.Subset.refl _) (y.2 2) -
        ambientRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 2)
          (Finset.Subset.refl _) (y.2 1)) := rfl

private lemma ambCechDiff2_apply {k : Type*} [Field k] (a b : ℤ)
    (z : AmbCechGroup k a b 2) :
    ambCechDiff k a b 2 z =
      (ambientRes k a b (Finset.Subset.refl _)
          (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (z.1 1) -
        ambientRes k a b (Finset.Subset.refl _)
          (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (z.1 0)) +
      (ambientRes k a b (by decide : pair3 2 ⊆ {0, 1, 2}) (Finset.Subset.refl _) (z.2 2) -
        ambientRes k a b (by decide : pair3 1 ⊆ {0, 1, 2}) (Finset.Subset.refl _) (z.2 1) +
        ambientRes k a b (by decide : pair3 0 ⊆ {0, 1, 2}) (Finset.Subset.refl _) (z.2 0)) := rfl

private lemma ambCechDiff_comp_ambCechDiff (k : Type*) [Field k] (a b : ℤ) (q : ℕ)
    (x : AmbCechGroup k a b q) :
    ambCechDiff k a b (q + 1) (ambCechDiff k a b q x) = 0 := by
  match q with
  | 0 =>
    apply Prod.ext
    · funext j
      apply ambientSec_ext_evalExp
      intro e _
      change evalExp ((ambCechDiff k a b 1 (ambCechDiff k a b 0 x)).1 j) e =
        evalExp (0 : AmbientSec k a b {0, 1, 2} {j}) e
      rw [ambCechDiff1_fst, ambCechDiff0_fst_2, ambCechDiff0_fst_1, ambCechDiff0_fst_0,
        evalExp_add, evalExp_sub, evalExp_ambientRes, evalExp_ambientRes, evalExp_ambientRes,
        evalExp_sub, evalExp_sub, evalExp_sub,
        evalExp_ambientRes, evalExp_ambientRes, evalExp_ambientRes,
        evalExp_ambientRes, evalExp_ambientRes, evalExp_ambientRes, evalExp_zero]
      ring
    · funext i
      apply ambientSec_ext_evalExp
      intro e _
      match i with
      | 0 =>
        change evalExp ((ambCechDiff k a b 1 (ambCechDiff k a b 0 x)).2 0) e =
          evalExp (0 : AmbientSec k a b (pair3 0) {0, 1}) e
        rw [ambCechDiff1_snd_0, ambCechDiff0_fst_0, ambCechDiff0_fst_0,
          ambCechDiff0_snd, ambCechDiff0_snd]
        simp only [evalExp_add, evalExp_sub, evalExp_neg, evalExp_ambientRes, evalExp_zero]
        ring
      | 1 =>
        change evalExp ((ambCechDiff k a b 1 (ambCechDiff k a b 0 x)).2 1) e =
          evalExp (0 : AmbientSec k a b (pair3 1) {0, 1}) e
        rw [ambCechDiff1_snd_1, ambCechDiff0_fst_1, ambCechDiff0_fst_1,
          ambCechDiff0_snd, ambCechDiff0_snd]
        simp only [evalExp_add, evalExp_sub, evalExp_neg, evalExp_ambientRes, evalExp_zero]
        ring
      | 2 =>
        change evalExp ((ambCechDiff k a b 1 (ambCechDiff k a b 0 x)).2 2) e =
          evalExp (0 : AmbientSec k a b (pair3 2) {0, 1}) e
        rw [ambCechDiff1_snd_2, ambCechDiff0_fst_2, ambCechDiff0_fst_2,
          ambCechDiff0_snd, ambCechDiff0_snd]
        simp only [evalExp_add, evalExp_sub, evalExp_neg, evalExp_ambientRes, evalExp_zero]
        ring
  | 1 =>
    apply ambientSec_ext_evalExp
    intro e _
    change evalExp (ambCechDiff k a b 2 (ambCechDiff k a b 1 x)) e =
      evalExp (0 : AmbientSec k a b {0, 1, 2} {0, 1}) e
    rw [ambCechDiff2_apply, ambCechDiff1_fst, ambCechDiff1_fst,
      ambCechDiff1_snd_2, ambCechDiff1_snd_1, ambCechDiff1_snd_0]
    simp only [evalExp_add, evalExp_sub, evalExp_neg, evalExp_ambientRes, evalExp_zero]
    ring
  | 2 => rfl
  | _ + 3 => rfl

private noncomputable def mulPCech (k : Type*) [Field k] (a b : ℤ) :
    ∀ q : ℕ, AmbCechGroup k (a - 4) (b - 1) q →ₗ[k] AmbCechGroup k a b q
  | 0 =>
    { toFun := fun u p => ambientMulP k a b {p.1} {p.2} (u p)
      map_add' := fun u v => by funext p; exact (ambientMulP k a b {p.1} {p.2}).map_add (u p) (v p)
      map_smul' := fun c u => by funext p; exact (ambientMulP k a b {p.1} {p.2}).map_smul c (u p) }
  | 1 =>
    { toFun := fun u =>
        (fun p => ambientMulP k a b (pair3 p.1) {p.2} (u.1 p),
         fun i => ambientMulP k a b {i} {0, 1} (u.2 i))
      map_add' := fun u v => by
        apply Prod.ext
        · funext p; exact (ambientMulP k a b (pair3 p.1) {p.2}).map_add (u.1 p) (v.1 p)
        · funext i; exact (ambientMulP k a b {i} {0, 1}).map_add (u.2 i) (v.2 i)
      map_smul' := fun c u => by
        apply Prod.ext
        · funext p; exact (ambientMulP k a b (pair3 p.1) {p.2}).map_smul c (u.1 p)
        · funext i; exact (ambientMulP k a b {i} {0, 1}).map_smul c (u.2 i) }
  | 2 =>
    { toFun := fun u =>
        (fun j => ambientMulP k a b {0, 1, 2} {j} (u.1 j),
         fun i => ambientMulP k a b (pair3 i) {0, 1} (u.2 i))
      map_add' := fun u v => by
        apply Prod.ext
        · funext j; exact (ambientMulP k a b {0, 1, 2} {j}).map_add (u.1 j) (v.1 j)
        · funext i; exact (ambientMulP k a b (pair3 i) {0, 1}).map_add (u.2 i) (v.2 i)
      map_smul' := fun c u => by
        apply Prod.ext
        · funext j; exact (ambientMulP k a b {0, 1, 2} {j}).map_smul c (u.1 j)
        · funext i; exact (ambientMulP k a b (pair3 i) {0, 1}).map_smul c (u.2 i) }
  | 3 => ambientMulP k a b {0, 1, 2} {0, 1}
  | _ + 4 => LinearMap.id

private noncomputable def quotCech (k : Type*) [Field k] (a b : ℤ) :
    ∀ q : ℕ, AmbCechGroup k a b q →ₗ[k] CechGroup k a b q
  | 0 =>
    { toFun := fun x p => Submodule.Quotient.mk (x p)
      map_add' := fun x y => by funext p; rfl
      map_smul' := fun c x => by funext p; rfl }
  | 1 =>
    { toFun := fun x =>
        (fun p => Submodule.Quotient.mk (x.1 p),
         fun i => Submodule.Quotient.mk (x.2 i))
      map_add' := fun x y => by apply Prod.ext <;> (funext _; rfl)
      map_smul' := fun c x => by apply Prod.ext <;> (funext _; rfl) }
  | 2 =>
    { toFun := fun x =>
        (fun j => Submodule.Quotient.mk (x.1 j),
         fun i => Submodule.Quotient.mk (x.2 i))
      map_add' := fun x y => by apply Prod.ext <;> (funext _; rfl)
      map_smul' := fun c x => by apply Prod.ext <;> (funext _; rfl) }
  | 3 => Submodule.mkQ (LinearMap.range (ambientMulP k a b {0, 1, 2} {0, 1}))
  | _ + 4 => LinearMap.id

private lemma mulPCech_injective (k : Type*) [Field k] (a b : ℤ) (q : ℕ) :
    Function.Injective (mulPCech k a b q) := by
  match q with
  | 0 =>
    intro x y h
    funext p
    exact ambientMulP_injective k a b {p.1} {p.2} (congrFun h p)
  | 1 =>
    intro x y h
    apply Prod.ext
    · funext p
      exact ambientMulP_injective k a b (pair3 p.1) {p.2} (congrFun (congrArg Prod.fst h) p)
    · funext i
      exact ambientMulP_injective k a b {i} {0, 1} (congrFun (congrArg Prod.snd h) i)
  | 2 =>
    intro x y h
    apply Prod.ext
    · funext j
      exact ambientMulP_injective k a b {0, 1, 2} {j} (congrFun (congrArg Prod.fst h) j)
    · funext i
      exact ambientMulP_injective k a b (pair3 i) {0, 1} (congrFun (congrArg Prod.snd h) i)
  | 3 => exact ambientMulP_injective k a b {0, 1, 2} {0, 1}
  | _ + 4 => exact Function.injective_id

private lemma quotCech_surjective (k : Type*) [Field k] (a b : ℤ) (q : ℕ) :
    Function.Surjective (quotCech k a b q) := by
  match q with
  | 0 =>
    intro y
    refine ⟨fun p => Classical.choose (Submodule.mkQ_surjective _ (y p)), ?_⟩
    funext p
    exact Classical.choose_spec (Submodule.mkQ_surjective _ (y p))
  | 1 =>
    intro y
    refine ⟨(fun p => Classical.choose (Submodule.mkQ_surjective _ (y.1 p)),
             fun i => Classical.choose (Submodule.mkQ_surjective _ (y.2 i))), ?_⟩
    apply Prod.ext
    · funext p
      exact Classical.choose_spec (Submodule.mkQ_surjective _ (y.1 p))
    · funext i
      exact Classical.choose_spec (Submodule.mkQ_surjective _ (y.2 i))
  | 2 =>
    intro y
    refine ⟨(fun j => Classical.choose (Submodule.mkQ_surjective _ (y.1 j)),
             fun i => Classical.choose (Submodule.mkQ_surjective _ (y.2 i))), ?_⟩
    apply Prod.ext
    · funext j
      exact Classical.choose_spec (Submodule.mkQ_surjective _ (y.1 j))
    · funext i
      exact Classical.choose_spec (Submodule.mkQ_surjective _ (y.2 i))
  | 3 => exact Submodule.mkQ_surjective _
  | _ + 4 => exact Function.surjective_id

private lemma quotCech_eq_zero_iff (k : Type*) [Field k] (a b : ℤ) (q : ℕ)
    (x : AmbCechGroup k a b q) :
    quotCech k a b q x = 0 ↔ ∃ u, mulPCech k a b q u = x := by
  match q with
  | 0 =>
    constructor
    · intro hx
      have hcomp : ∀ p, ∃ u, ambientMulP k a b {p.1} {p.2} u = x p := fun p =>
        (Submodule.Quotient.mk_eq_zero _).mp (congrFun hx p)
      refine ⟨fun p => Classical.choose (hcomp p), ?_⟩
      funext p
      exact Classical.choose_spec (hcomp p)
    · rintro ⟨u, rfl⟩
      funext p
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u p, rfl⟩
  | 1 =>
    constructor
    · intro hx
      have h1 : ∀ p, ∃ u, ambientMulP k a b (pair3 p.1) {p.2} u = x.1 p := fun p =>
        (Submodule.Quotient.mk_eq_zero _).mp (congrFun (congrArg Prod.fst hx) p)
      have h2 : ∀ i, ∃ u, ambientMulP k a b {i} {0, 1} u = x.2 i := fun i =>
        (Submodule.Quotient.mk_eq_zero _).mp (congrFun (congrArg Prod.snd hx) i)
      refine ⟨(fun p => Classical.choose (h1 p), fun i => Classical.choose (h2 i)), ?_⟩
      apply Prod.ext
      · funext p; exact Classical.choose_spec (h1 p)
      · funext i; exact Classical.choose_spec (h2 i)
    · rintro ⟨u, rfl⟩
      apply Prod.ext
      · funext p; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u.1 p, rfl⟩
      · funext i; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u.2 i, rfl⟩
  | 2 =>
    constructor
    · intro hx
      have h1 : ∀ j, ∃ u, ambientMulP k a b {0, 1, 2} {j} u = x.1 j := fun j =>
        (Submodule.Quotient.mk_eq_zero _).mp (congrFun (congrArg Prod.fst hx) j)
      have h2 : ∀ i, ∃ u, ambientMulP k a b (pair3 i) {0, 1} u = x.2 i := fun i =>
        (Submodule.Quotient.mk_eq_zero _).mp (congrFun (congrArg Prod.snd hx) i)
      refine ⟨(fun j => Classical.choose (h1 j), fun i => Classical.choose (h2 i)), ?_⟩
      apply Prod.ext
      · funext j; exact Classical.choose_spec (h1 j)
      · funext i; exact Classical.choose_spec (h2 i)
    · rintro ⟨u, rfl⟩
      apply Prod.ext
      · funext j; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u.1 j, rfl⟩
      · funext i; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u.2 i, rfl⟩
  | 3 =>
    exact Submodule.Quotient.mk_eq_zero _
  | _ + 4 =>
    exact ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩

private lemma ambCechDiff_mulPCech (k : Type*) [Field k] (a b : ℤ) (q : ℕ)
    (u : AmbCechGroup k (a - 4) (b - 1) q) :
    ambCechDiff k a b q (mulPCech k a b q u) =
      mulPCech k a b (q + 1) (ambCechDiff k (a - 4) (b - 1) q u) := by
  match q with
  | 0 =>
    apply Prod.ext
    · funext ⟨i, j⟩
      fin_cases i
      · change (ambCechDiff k a b 0 (mulPCech k a b 0 u)).1 (0, j) =
          ambientMulP k a b (pair3 0) {j} ((ambCechDiff k (a - 4) (b - 1) 0 u).1 (0, j))
        rw [ambCechDiff0_fst_0, ambCechDiff0_fst_0, map_sub]
        change ambientRes k a b _ _ (ambientMulP k a b {1} {j} (u (1, j))) -
            ambientRes k a b _ _ (ambientMulP k a b {0} {j} (u (0, j))) = _
        rw [ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP]
      · change (ambCechDiff k a b 0 (mulPCech k a b 0 u)).1 (1, j) =
          ambientMulP k a b (pair3 1) {j} ((ambCechDiff k (a - 4) (b - 1) 0 u).1 (1, j))
        rw [ambCechDiff0_fst_1, ambCechDiff0_fst_1, map_sub]
        change ambientRes k a b _ _ (ambientMulP k a b {2} {j} (u (2, j))) -
            ambientRes k a b _ _ (ambientMulP k a b {0} {j} (u (0, j))) = _
        rw [ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP]
      · change (ambCechDiff k a b 0 (mulPCech k a b 0 u)).1 (2, j) =
          ambientMulP k a b (pair3 2) {j} ((ambCechDiff k (a - 4) (b - 1) 0 u).1 (2, j))
        rw [ambCechDiff0_fst_2, ambCechDiff0_fst_2, map_sub]
        change ambientRes k a b _ _ (ambientMulP k a b {2} {j} (u (2, j))) -
            ambientRes k a b _ _ (ambientMulP k a b {1} {j} (u (1, j))) = _
        rw [ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP]
    · funext i
      change (ambCechDiff k a b 0 (mulPCech k a b 0 u)).2 i =
        ambientMulP k a b {i} {0, 1} ((ambCechDiff k (a - 4) (b - 1) 0 u).2 i)
      rw [ambCechDiff0_snd, ambCechDiff0_snd, map_sub]
      change ambientRes k a b _ _ (ambientMulP k a b {i} {1} (u (i, 1))) -
          ambientRes k a b _ _ (ambientMulP k a b {i} {0} (u (i, 0))) = _
      rw [ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP]
  | 1 =>
    apply Prod.ext
    · funext j
      change (ambCechDiff k a b 1 (mulPCech k a b 1 u)).1 j =
        ambientMulP k a b {0, 1, 2} {j} ((ambCechDiff k (a - 4) (b - 1) 1 u).1 j)
      rw [ambCechDiff1_fst, ambCechDiff1_fst, map_add, map_sub]
      change ambientRes k a b _ _ (ambientMulP k a b (pair3 2) {j} (u.1 (2, j))) -
          ambientRes k a b _ _ (ambientMulP k a b (pair3 1) {j} (u.1 (1, j))) +
          ambientRes k a b _ _ (ambientMulP k a b (pair3 0) {j} (u.1 (0, j))) = _
      rw [ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP]
    · funext i
      fin_cases i
      · change (ambCechDiff k a b 1 (mulPCech k a b 1 u)).2 0 =
          ambientMulP k a b (pair3 0) {0, 1} ((ambCechDiff k (a - 4) (b - 1) 1 u).2 0)
        rw [ambCechDiff1_snd_0, ambCechDiff1_snd_0, map_add, map_neg, map_sub, map_sub]
        change -(ambientRes k a b _ _ (ambientMulP k a b (pair3 0) {1} (u.1 (0, 1))) -
            ambientRes k a b _ _ (ambientMulP k a b (pair3 0) {0} (u.1 (0, 0)))) +
          (ambientRes k a b _ _ (ambientMulP k a b {1} {0, 1} (u.2 1)) -
            ambientRes k a b _ _ (ambientMulP k a b {0} {0, 1} (u.2 0))) = _
        rw [ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP,
          ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP]
      · change (ambCechDiff k a b 1 (mulPCech k a b 1 u)).2 1 =
          ambientMulP k a b (pair3 1) {0, 1} ((ambCechDiff k (a - 4) (b - 1) 1 u).2 1)
        rw [ambCechDiff1_snd_1, ambCechDiff1_snd_1, map_add, map_neg, map_sub, map_sub]
        change -(ambientRes k a b _ _ (ambientMulP k a b (pair3 1) {1} (u.1 (1, 1))) -
            ambientRes k a b _ _ (ambientMulP k a b (pair3 1) {0} (u.1 (1, 0)))) +
          (ambientRes k a b _ _ (ambientMulP k a b {2} {0, 1} (u.2 2)) -
            ambientRes k a b _ _ (ambientMulP k a b {0} {0, 1} (u.2 0))) = _
        rw [ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP,
          ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP]
      · change (ambCechDiff k a b 1 (mulPCech k a b 1 u)).2 2 =
          ambientMulP k a b (pair3 2) {0, 1} ((ambCechDiff k (a - 4) (b - 1) 1 u).2 2)
        rw [ambCechDiff1_snd_2, ambCechDiff1_snd_2, map_add, map_neg, map_sub, map_sub]
        change -(ambientRes k a b _ _ (ambientMulP k a b (pair3 2) {1} (u.1 (2, 1))) -
            ambientRes k a b _ _ (ambientMulP k a b (pair3 2) {0} (u.1 (2, 0)))) +
          (ambientRes k a b _ _ (ambientMulP k a b {2} {0, 1} (u.2 2)) -
            ambientRes k a b _ _ (ambientMulP k a b {1} {0, 1} (u.2 1))) = _
        rw [ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP,
          ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP]
  | 2 =>
    change ambCechDiff k a b 2 (mulPCech k a b 2 u) =
      ambientMulP k a b {0, 1, 2} {0, 1} (ambCechDiff k (a - 4) (b - 1) 2 u)
    rw [ambCechDiff2_apply, ambCechDiff2_apply, map_add, map_sub, map_add, map_sub]
    change (ambientRes k a b _ _ (ambientMulP k a b {0, 1, 2} {1} (u.1 1)) -
        ambientRes k a b _ _ (ambientMulP k a b {0, 1, 2} {0} (u.1 0))) +
      (ambientRes k a b _ _ (ambientMulP k a b (pair3 2) {0, 1} (u.2 2)) -
        ambientRes k a b _ _ (ambientMulP k a b (pair3 1) {0, 1} (u.2 1)) +
        ambientRes k a b _ _ (ambientMulP k a b (pair3 0) {0, 1} (u.2 0))) = _
    rw [ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP,
      ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP, ambientRes_comp_ambientMulP]
    rfl
  | 3 => rfl
  | _ + 4 => rfl

private lemma cechDiff_quotCech (k : Type*) [Field k] (a b : ℤ) (q : ℕ)
    (x : AmbCechGroup k a b q) :
    cechDiff k a b q (quotCech k a b q x) =
      quotCech k a b (q + 1) (ambCechDiff k a b q x) := by
  match q with
  | 0 =>
    apply Prod.ext
    · funext ⟨i, j⟩
      fin_cases i
      · change surfaceRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 0)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x (1, j))) -
          surfaceRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 0)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x (0, j))) =
          Submodule.Quotient.mk ((ambCechDiff k a b 0 x).1 (0, j))
        rw [ambCechDiff0_fst_0]
        rfl
      · change surfaceRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 1)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x (2, j))) -
          surfaceRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 1)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x (0, j))) =
          Submodule.Quotient.mk ((ambCechDiff k a b 0 x).1 (1, j))
        rw [ambCechDiff0_fst_1]
        rfl
      · change surfaceRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 2)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x (2, j))) -
          surfaceRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 2)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x (1, j))) =
          Submodule.Quotient.mk ((ambCechDiff k a b 0 x).1 (2, j))
        rw [ambCechDiff0_fst_2]
        rfl
    · funext i
      change surfaceRes k a b (Finset.Subset.refl _)
          (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (Submodule.Quotient.mk (x (i, 1))) -
        surfaceRes k a b (Finset.Subset.refl _)
          (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (Submodule.Quotient.mk (x (i, 0))) =
        Submodule.Quotient.mk ((ambCechDiff k a b 0 x).2 i)
      rw [ambCechDiff0_snd]
      rfl
  | 1 =>
    apply Prod.ext
    · funext j
      change surfaceRes k a b (by decide : pair3 2 ⊆ {0, 1, 2}) (Finset.Subset.refl _)
            (Submodule.Quotient.mk (x.1 (2, j))) -
          surfaceRes k a b (by decide : pair3 1 ⊆ {0, 1, 2}) (Finset.Subset.refl _)
            (Submodule.Quotient.mk (x.1 (1, j))) +
          surfaceRes k a b (by decide : pair3 0 ⊆ {0, 1, 2}) (Finset.Subset.refl _)
            (Submodule.Quotient.mk (x.1 (0, j))) =
        Submodule.Quotient.mk ((ambCechDiff k a b 1 x).1 j)
      rw [ambCechDiff1_fst]
      rfl
    · funext i
      fin_cases i
      · change -(surfaceRes k a b (Finset.Subset.refl (pair3 0))
            (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (Submodule.Quotient.mk (x.1 (0, 1))) -
          surfaceRes k a b (Finset.Subset.refl (pair3 0))
            (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (Submodule.Quotient.mk (x.1 (0, 0)))) +
          (surfaceRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 0)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x.2 1)) -
          surfaceRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 0)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x.2 0))) =
        Submodule.Quotient.mk ((ambCechDiff k a b 1 x).2 0)
        rw [ambCechDiff1_snd_0]
        rfl
      · change -(surfaceRes k a b (Finset.Subset.refl (pair3 1))
            (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (Submodule.Quotient.mk (x.1 (1, 1))) -
          surfaceRes k a b (Finset.Subset.refl (pair3 1))
            (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (Submodule.Quotient.mk (x.1 (1, 0)))) +
          (surfaceRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 1)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x.2 2)) -
          surfaceRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 1)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x.2 0))) =
        Submodule.Quotient.mk ((ambCechDiff k a b 1 x).2 1)
        rw [ambCechDiff1_snd_1]
        rfl
      · change -(surfaceRes k a b (Finset.Subset.refl (pair3 2))
            (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (Submodule.Quotient.mk (x.1 (2, 1))) -
          surfaceRes k a b (Finset.Subset.refl (pair3 2))
            (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (Submodule.Quotient.mk (x.1 (2, 0)))) +
          (surfaceRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 2)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x.2 2)) -
          surfaceRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 2)
            (Finset.Subset.refl _) (Submodule.Quotient.mk (x.2 1))) =
        Submodule.Quotient.mk ((ambCechDiff k a b 1 x).2 2)
        rw [ambCechDiff1_snd_2]
        rfl
  | 2 =>
    change (surfaceRes k a b (Finset.Subset.refl _)
          (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (Submodule.Quotient.mk (x.1 1)) -
        surfaceRes k a b (Finset.Subset.refl _)
          (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (Submodule.Quotient.mk (x.1 0))) +
      (surfaceRes k a b (by decide : pair3 2 ⊆ {0, 1, 2}) (Finset.Subset.refl _)
          (Submodule.Quotient.mk (x.2 2)) -
        surfaceRes k a b (by decide : pair3 1 ⊆ {0, 1, 2}) (Finset.Subset.refl _)
          (Submodule.Quotient.mk (x.2 1)) +
        surfaceRes k a b (by decide : pair3 0 ⊆ {0, 1, 2}) (Finset.Subset.refl _)
          (Submodule.Quotient.mk (x.2 0))) =
      Submodule.Quotient.mk (ambCechDiff k a b 2 x)
    rw [ambCechDiff2_apply]
    rfl
  | 3 => rfl
  | _ + 4 => rfl

/-! ### Part 4: Vertical splitting and ambient Čech cohomology computations -/

private lemma vert_exact_b_neg1 {k : Type*} [Field k] (a b : ℤ) (hb : b = -1)
    (I : Finset (Fin 3)) (f : AmbientSec k a b I {0, 1}) :
    ∃ (f0 : AmbientSec k a b I {0}) (f1 : AmbientSec k a b I {1}),
      ambientRes k a b (Finset.Subset.refl I) (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) f1 -
      ambientRes k a b (Finset.Subset.refl I) (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) f0 = f := by
  subst hb
  have hf1_v : ∀ e, IsValidExp a (-1) I {0, 1} e → 0 ≤ e.2 0 → IsValidExp a (-1) I {1} e :=
    fun e he h0 => ⟨he.1, he.2.1, he.2.2.1, fun j hj => by
      match j with
      | 0 => exact h0
      | 1 => simp at hj⟩
  have hf0_v : ∀ e, IsValidExp a (-1) I {0, 1} e → ¬ (0 ≤ e.2 0) → IsValidExp a (-1) I {0} e :=
    fun e he h0 => ⟨he.1, he.2.1, he.2.2.1, fun j hj => by
      match j with
      | 0 => simp at hj
      | 1 =>
        have hsum := he.2.1
        omega⟩
  let f1 : AmbientSec k a (-1) I {1} := filterSec (fun e => 0 ≤ e.2 0) hf1_v f
  let f0 : AmbientSec k a (-1) I {0} := -(filterSec (fun e => ¬ (0 ≤ e.2 0)) hf0_v f)
  refine ⟨f0, f1, ?_⟩
  apply ambientSec_ext_evalExp
  intro e _
  rw [evalExp_sub, evalExp_ambientRes, evalExp_ambientRes]
  dsimp only [f1, f0]
  rw [evalExp_neg, evalExp_filterSec, evalExp_filterSec]
  by_cases h0 : 0 ≤ e.2 0 <;> simp [h0]

private lemma vert_inj_b_neg1 {k : Type*} [Field k] (a b : ℤ) (hb : b = -1)
    (I : Finset (Fin 3))
    (f0 : AmbientSec k a b I {0}) (f1 : AmbientSec k a b I {1})
    (h : ambientRes k a b (Finset.Subset.refl I) (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) f1 -
      ambientRes k a b (Finset.Subset.refl I) (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) f0 = 0) :
    f0 = 0 ∧ f1 = 0 := by
  subst hb
  constructor
  · apply ambientSec_ext_evalExp
    intro e he
    have h0 := congrArg (fun g => evalExp g e) h
    rw [evalExp_sub, evalExp_ambientRes, evalExp_ambientRes, evalExp_zero] at h0
    have hnot1 : ¬ IsValidExp a (-1) I {1} e := by
      intro h1
      have hge0 : 0 ≤ e.2 0 := h1.2.2.2 0 (by decide)
      have hge1 : 0 ≤ e.2 1 := he.2.2.2 1 (by decide)
      have hsum := he.2.1
      omega
    rw [evalExp_eq_zero_of_not_valid f1 hnot1, zero_sub, neg_eq_zero] at h0
    rw [h0, evalExp_zero]
  · apply ambientSec_ext_evalExp
    intro e he
    have h0 := congrArg (fun g => evalExp g e) h
    rw [evalExp_sub, evalExp_ambientRes, evalExp_ambientRes, evalExp_zero] at h0
    have hnot0 : ¬ IsValidExp a (-1) I {0} e := by
      intro h0'
      have hge0 : 0 ≤ e.2 0 := he.2.2.2 0 (by decide)
      have hge1 : 0 ≤ e.2 1 := h0'.2.2.2 1 (by decide)
      have hsum := he.2.1
      omega
    rw [evalExp_eq_zero_of_not_valid f0 hnot0, sub_zero] at h0
    rw [h0, evalExp_zero]

private lemma ambCech_ker0_b_neg1 (k : Type*) [Field k] (a b : ℤ) (hb : b = -1)
    (x : AmbCechGroup k a b 0) (hx : ambCechDiff k a b 0 x = 0) : x = 0 := by
  funext ⟨i, j⟩
  have hV := congrFun (congrArg Prod.snd hx) i
  rw [ambCechDiff0_snd] at hV
  have ⟨h0, h1⟩ := vert_inj_b_neg1 a b hb {i} (x (i, 0)) (x (i, 1)) hV
  match j with
  | 0 => exact h0
  | 1 => exact h1

private lemma ambCech_exact_b_neg1 (k : Type*) [Field k] (a b : ℤ) (hb : b = -1) (q : ℕ)
    (y : AmbCechGroup k a b (q + 1)) (hy : ambCechDiff k a b (q + 1) y = 0) :
    ∃ x : AmbCechGroup k a b q, ambCechDiff k a b q x = y := by
  match q with
  | 0 =>
    have hsplit : ∀ i : Fin 3,
        ∃ (f0 : AmbientSec k a b {i} {0}) (f1 : AmbientSec k a b {i} {1}),
          ambientRes k a b (Finset.Subset.refl {i})
            (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) f1 -
          ambientRes k a b (Finset.Subset.refl {i})
            (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) f0 = y.2 i :=
      fun i => vert_exact_b_neg1 a b hb {i} (y.2 i)
    let x : AmbCechGroup k a b 0 := fun p =>
      match p.2 with
      | 0 => Classical.choose (hsplit p.1)
      | 1 => Classical.choose (Classical.choose_spec (hsplit p.1))
    refine ⟨x, ?_⟩
    let z : AmbCechGroup k a b 1 := y - ambCechDiff k a b 0 x
    have hz2 : z.2 = 0 := by
      funext i
      have hspec := Classical.choose_spec (Classical.choose_spec (hsplit i))
      change y.2 i - (ambCechDiff k a b 0 x).2 i = 0
      rw [ambCechDiff0_snd]
      change y.2 i - (ambientRes _ _ _ _ _ (Classical.choose (Classical.choose_spec (hsplit i))) -
        ambientRes _ _ _ _ _ (Classical.choose (hsplit i))) = 0
      rw [hspec, sub_self]
    have hdz : ambCechDiff k a b 1 z = 0 := by
      rw [map_sub, hy, ambCechDiff_comp_ambCechDiff, sub_self]
    have hz1 : z.1 = 0 := by
      funext ⟨i, j⟩
      have hzero_z2 : ∀ r : Fin 3, z.2 r = 0 := fun r => congrFun hz2 r
      have hV : ambientRes k a b (Finset.Subset.refl (pair3 i))
            (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (z.1 (i, 1)) -
          ambientRes k a b (Finset.Subset.refl (pair3 i))
            (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (z.1 (i, 0)) = 0 := by
        match i with
        | 0 =>
          have hM : (ambCechDiff k a b 1 z).2 0 = 0 := congrFun (congrArg Prod.snd hdz) 0
          rw [ambCechDiff1_snd_0, hzero_z2 1, hzero_z2 0, map_zero, map_zero, sub_self,
            add_zero, neg_eq_zero] at hM
          exact hM
        | 1 =>
          have hM : (ambCechDiff k a b 1 z).2 1 = 0 := congrFun (congrArg Prod.snd hdz) 1
          rw [ambCechDiff1_snd_1, hzero_z2 2, hzero_z2 0, map_zero, map_zero, sub_self,
            add_zero, neg_eq_zero] at hM
          exact hM
        | 2 =>
          have hM : (ambCechDiff k a b 1 z).2 2 = 0 := congrFun (congrArg Prod.snd hdz) 2
          rw [ambCechDiff1_snd_2, hzero_z2 2, hzero_z2 1, map_zero, map_zero, sub_self,
            add_zero, neg_eq_zero] at hM
          exact hM
      have ⟨h0, h1⟩ := vert_inj_b_neg1 a b hb (pair3 i) (z.1 (i, 0)) (z.1 (i, 1)) hV
      match j with
      | 0 => exact h0
      | 1 => exact h1
    have hz : z = 0 := Prod.ext hz1 hz2
    exact (sub_eq_zero.mp hz).symm
  | 1 =>
    have hsplit : ∀ i : Fin 3,
        ∃ (f0 : AmbientSec k a b (pair3 i) {0}) (f1 : AmbientSec k a b (pair3 i) {1}),
          ambientRes k a b (Finset.Subset.refl (pair3 i))
            (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) f1 -
          ambientRes k a b (Finset.Subset.refl (pair3 i))
            (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) f0 = -(y.2 i) :=
      fun i => vert_exact_b_neg1 a b hb (pair3 i) (-(y.2 i))
    let x1 : ∀ p : Fin 3 × Fin 2, AmbientSec k a b (pair3 p.1) {p.2} := fun p =>
      match p.2 with
      | 0 => Classical.choose (hsplit p.1)
      | 1 => Classical.choose (Classical.choose_spec (hsplit p.1))
    let x : AmbCechGroup k a b 1 := (x1, 0)
    refine ⟨x, ?_⟩
    let z : AmbCechGroup k a b 2 := y - ambCechDiff k a b 1 x
    have hz2 : z.2 = 0 := by
      funext i
      have hspec := Classical.choose_spec (Classical.choose_spec (hsplit i))
      match i with
      | 0 =>
        change y.2 0 - (ambCechDiff k a b 1 x).2 0 = 0
        rw [ambCechDiff1_snd_0]
        change y.2 0 - (-(ambientRes _ _ _ _ _ (Classical.choose (Classical.choose_spec (hsplit 0))) -
          ambientRes _ _ _ _ _ (Classical.choose (hsplit 0))) +
          (ambientRes _ _ _ _ _ 0 - ambientRes _ _ _ _ _ 0)) = 0
        rw [hspec, neg_neg, map_zero, map_zero, sub_self, add_zero, sub_self]
      | 1 =>
        change y.2 1 - (ambCechDiff k a b 1 x).2 1 = 0
        rw [ambCechDiff1_snd_1]
        change y.2 1 - (-(ambientRes _ _ _ _ _ (Classical.choose (Classical.choose_spec (hsplit 1))) -
          ambientRes _ _ _ _ _ (Classical.choose (hsplit 1))) +
          (ambientRes _ _ _ _ _ 0 - ambientRes _ _ _ _ _ 0)) = 0
        rw [hspec, neg_neg, map_zero, map_zero, sub_self, add_zero, sub_self]
      | 2 =>
        change y.2 2 - (ambCechDiff k a b 1 x).2 2 = 0
        rw [ambCechDiff1_snd_2]
        change y.2 2 - (-(ambientRes _ _ _ _ _ (Classical.choose (Classical.choose_spec (hsplit 2))) -
          ambientRes _ _ _ _ _ (Classical.choose (hsplit 2))) +
          (ambientRes _ _ _ _ _ 0 - ambientRes _ _ _ _ _ 0)) = 0
        rw [hspec, neg_neg, map_zero, map_zero, sub_self, add_zero, sub_self]
    have hdz : ambCechDiff k a b 2 z = 0 := by
      rw [map_sub, hy, ambCechDiff_comp_ambCechDiff, sub_self]
    have hz1 : z.1 = 0 := by
      funext j
      rw [ambCechDiff2_apply] at hdz
      have hzero_z2 : ∀ r : Fin 3, z.2 r = 0 := fun r => congrFun hz2 r
      rw [hzero_z2 2, hzero_z2 1, hzero_z2 0, map_zero, map_zero, map_zero,
        sub_self, add_zero, add_zero] at hdz
      have ⟨h0, h1⟩ := vert_inj_b_neg1 a b hb {0, 1, 2} (z.1 0) (z.1 1) hdz
      match j with
      | 0 => exact h0
      | 1 => exact h1
    have hz : z = 0 := Prod.ext hz1 hz2
    exact (sub_eq_zero.mp hz).symm
  | 2 =>
    obtain ⟨f0, f1, hf⟩ := vert_exact_b_neg1 a b hb {0, 1, 2} y
    let x : AmbCechGroup k a b 2 := (fun j => match j with | 0 => f0 | 1 => f1, 0)
    refine ⟨x, ?_⟩
    rw [ambCechDiff2_apply]
    have hsum : ((ambientRes k a b (Finset.Subset.refl {0, 1, 2})
          (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) f1 -
        ambientRes k a b (Finset.Subset.refl {0, 1, 2})
          (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) f0) +
        (ambientRes k a b (by decide : pair3 2 ⊆ {0, 1, 2}) (Finset.Subset.refl {0, 1}) 0 -
         ambientRes k a b (by decide : pair3 1 ⊆ {0, 1, 2}) (Finset.Subset.refl {0, 1}) 0 +
         ambientRes k a b (by decide : pair3 0 ⊆ {0, 1, 2}) (Finset.Subset.refl {0, 1}) 0) :
        AmbientSec k a b {0, 1, 2} {0, 1}) = y := by
      rw [map_zero, map_zero, map_zero, sub_self, add_zero, add_zero]
      exact hf
    exact hsum
  | _ + 3 =>
    exact ⟨0, PUnit.ext _ _⟩

/-! ### Vertical splitting for `b ≥ 0` and 1D `ℙ²` cohomology -/

private lemma vert_surj_b_nonneg {k : Type*} [Field k] (a b : ℤ) (hb : 0 ≤ b)
    (I : Finset (Fin 3)) (f : AmbientSec k a b I {0, 1}) :
    ∃ (f0 : AmbientSec k a b I {0}) (f1 : AmbientSec k a b I {1}),
      ambientRes k a b (Finset.Subset.refl I) (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) f1 -
      ambientRes k a b (Finset.Subset.refl I) (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) f0 = f := by
  have hf1_v : ∀ e, IsValidExp a b I {0, 1} e → 0 ≤ e.2 0 → IsValidExp a b I {1} e :=
    fun e he h0 => ⟨he.1, he.2.1, he.2.2.1, fun j hj => by
      match j with
      | 0 => exact h0
      | 1 => simp at hj⟩
  have hf0_v : ∀ e, IsValidExp a b I {0, 1} e → ¬ (0 ≤ e.2 0) → IsValidExp a b I {0} e :=
    fun e he h0 => ⟨he.1, he.2.1, he.2.2.1, fun j hj => by
      match j with
      | 0 => simp at hj
      | 1 =>
        have hsum := he.2.1
        omega⟩
  let f1 : AmbientSec k a b I {1} := filterSec (fun e => 0 ≤ e.2 0) hf1_v f
  let f0 : AmbientSec k a b I {0} := -(filterSec (fun e => ¬ (0 ≤ e.2 0)) hf0_v f)
  refine ⟨f0, f1, ?_⟩
  apply ambientSec_ext_evalExp
  intro e _
  rw [evalExp_sub, evalExp_ambientRes, evalExp_ambientRes]
  dsimp only [f1, f0]
  rw [evalExp_neg, evalExp_filterSec, evalExp_filterSec]
  by_cases h0 : 0 ≤ e.2 0 <;> simp [h0]

private lemma vert_ker_b_nonneg {k : Type*} [Field k] (a b : ℤ) (I : Finset (Fin 3))
    (f0 : AmbientSec k a b I {0}) (f1 : AmbientSec k a b I {1})
    (h : ambientRes k a b (Finset.Subset.refl I) (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) f1 -
      ambientRes k a b (Finset.Subset.refl I) (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) f0 = 0) :
    ∃ g : AmbientSec k a b I ∅,
      ambientRes k a b (Finset.Subset.refl I) (Finset.empty_subset _) g = f0 ∧
      ambientRes k a b (Finset.Subset.refl I) (Finset.empty_subset _) g = f1 := by
  have hg_v : ∀ e, IsValidExp a b I {0} e → 0 ≤ e.2 0 → IsValidExp a b I ∅ e :=
    fun e he h0 => ⟨he.1, he.2.1, he.2.2.1, fun j _ => by
      match j with
      | 0 => exact h0
      | 1 => exact he.2.2.2 1 (by decide)⟩
  let g : AmbientSec k a b I ∅ := filterSec (fun e => 0 ≤ e.2 0) hg_v f0
  refine ⟨g, ?_, ?_⟩
  · apply ambientSec_ext_evalExp
    intro e _
    rw [evalExp_ambientRes]
    dsimp only [g]
    rw [evalExp_filterSec]
    by_cases h0 : 0 ≤ e.2 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hEq := congrArg (fun u => evalExp u e) h
      rw [evalExp_sub, evalExp_ambientRes, evalExp_ambientRes, evalExp_zero] at hEq
      have hnot1 : ¬ IsValidExp a b I {1} e := fun h1 => h0 (h1.2.2.2 0 (by decide))
      rw [evalExp_eq_zero_of_not_valid f1 hnot1, zero_sub, neg_eq_zero] at hEq
      exact hEq.symm
  · apply ambientSec_ext_evalExp
    intro e he
    rw [evalExp_ambientRes]
    dsimp only [g]
    rw [evalExp_filterSec]
    have h0 : 0 ≤ e.2 0 := he.2.2.2 0 (by decide)
    rw [if_pos h0]
    have hEq := congrArg (fun u => evalExp u e) h
    rw [evalExp_sub, evalExp_ambientRes, evalExp_ambientRes, evalExp_zero] at hEq
    exact (sub_eq_zero.mp hEq).symm

private lemma ambCech_H1_zero (k : Type*) [Field k] (a b : ℤ) (hb : 0 ≤ b)
    (y : AmbCechGroup k a b 1) (hy : ambCechDiff k a b 1 y = 0) :
    ∃ x : AmbCechGroup k a b 0, ambCechDiff k a b 0 x = y := by
  have hsplit : ∀ i : Fin 3,
      ∃ (f0 : AmbientSec k a b {i} {0}) (f1 : AmbientSec k a b {i} {1}),
        ambientRes k a b (Finset.Subset.refl {i})
          (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) f1 -
        ambientRes k a b (Finset.Subset.refl {i})
          (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) f0 = y.2 i :=
    fun i => vert_surj_b_nonneg a b hb {i} (y.2 i)
  let x0 : AmbCechGroup k a b 0 := fun p =>
    match p.2 with
    | 0 => Classical.choose (hsplit p.1)
    | 1 => Classical.choose (Classical.choose_spec (hsplit p.1))
  let z : AmbCechGroup k a b 1 := y - ambCechDiff k a b 0 x0
  have hz2 : z.2 = 0 := by
    funext i
    have hspec := Classical.choose_spec (Classical.choose_spec (hsplit i))
    change y.2 i - (ambCechDiff k a b 0 x0).2 i = 0
    rw [ambCechDiff0_snd]
    change y.2 i - (ambientRes _ _ _ _ _ (Classical.choose (Classical.choose_spec (hsplit i))) -
      ambientRes _ _ _ _ _ (Classical.choose (hsplit i))) = 0
    rw [hspec, sub_self]
  have hdz : ambCechDiff k a b 1 z = 0 := by
    rw [map_sub, hy, ambCechDiff_comp_ambCechDiff, sub_self]
  have hkerV : ∀ i : Fin 3, ∃ h : AmbientSec k a b (pair3 i) ∅,
      ambientRes k a b (Finset.Subset.refl (pair3 i)) (Finset.empty_subset _) h = z.1 (i, 0) ∧
      ambientRes k a b (Finset.Subset.refl (pair3 i)) (Finset.empty_subset _) h = z.1 (i, 1) := by
    intro i
    have hzero_z2 : ∀ r : Fin 3, z.2 r = 0 := fun r => congrFun hz2 r
    have hV : ambientRes k a b (Finset.Subset.refl (pair3 i))
          (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (z.1 (i, 1)) -
        ambientRes k a b (Finset.Subset.refl (pair3 i))
          (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) (z.1 (i, 0)) = 0 := by
      match i with
      | 0 =>
        have hM : (ambCechDiff k a b 1 z).2 0 = 0 := congrFun (congrArg Prod.snd hdz) 0
        rw [ambCechDiff1_snd_0, hzero_z2 1, hzero_z2 0, map_zero, map_zero, sub_self,
          add_zero, neg_eq_zero] at hM
        exact hM
      | 1 =>
        have hM : (ambCechDiff k a b 1 z).2 1 = 0 := congrFun (congrArg Prod.snd hdz) 1
        rw [ambCechDiff1_snd_1, hzero_z2 2, hzero_z2 0, map_zero, map_zero, sub_self,
          add_zero, neg_eq_zero] at hM
        exact hM
      | 2 =>
        have hM : (ambCechDiff k a b 1 z).2 2 = 0 := congrFun (congrArg Prod.snd hdz) 2
        rw [ambCechDiff1_snd_2, hzero_z2 2, hzero_z2 1, map_zero, map_zero, sub_self,
          add_zero, neg_eq_zero] at hM
        exact hM
    exact vert_ker_b_nonneg a b (pair3 i) (z.1 (i, 0)) (z.1 (i, 1)) hV
  let h : ∀ i : Fin 3, AmbientSec k a b (pair3 i) ∅ := fun i => Classical.choose (hkerV i)
  have hh0 : ∀ i : Fin 3,
      ambientRes k a b (Finset.Subset.refl (pair3 i)) (Finset.empty_subset _) (h i) = z.1 (i, 0) :=
    fun i => (Classical.choose_spec (hkerV i)).1
  have hh1 : ∀ i : Fin 3,
      ambientRes k a b (Finset.Subset.refl (pair3 i)) (Finset.empty_subset _) (h i) = z.1 (i, 1) :=
    fun i => (Classical.choose_spec (hkerV i)).2
  have hcocyc : ∀ e, evalExp (h 2) e - evalExp (h 1) e + evalExp (h 0) e = 0 := by
    intro e
    have hH := congrFun (congrArg Prod.fst hdz) 0
    change (ambCechDiff k a b 1 z).1 0 = 0 at hH
    rw [ambCechDiff1_fst] at hH
    have hev := congrArg (fun u => evalExp u e) hH
    rw [evalExp_add, evalExp_sub, evalExp_ambientRes, evalExp_ambientRes, evalExp_ambientRes,
      evalExp_zero, ← hh0 2, ← hh0 1, ← hh0 0,
      evalExp_ambientRes, evalExp_ambientRes, evalExp_ambientRes] at hev
    exact hev
  have hg0_v : ∀ e, IsValidExp a b (pair3 0) ∅ e → (e.1 0 < 0 ∧ 0 ≤ e.1 1) → IsValidExp a b {0} ∅ e :=
    fun e he hP => ⟨he.1, he.2.1, fun r hr => by
      match r with
      | 0 => simp at hr
      | 1 => exact hP.2
      | 2 => exact he.2.2.1 2 (by decide),
      he.2.2.2⟩
  have hg1_v : ∀ e, IsValidExp a b (pair3 0) ∅ e → 0 ≤ e.1 0 → IsValidExp a b {1} ∅ e :=
    fun e he hP => ⟨he.1, he.2.1, fun r hr => by
      match r with
      | 0 => exact hP
      | 1 => simp at hr
      | 2 => exact he.2.2.1 2 (by decide),
      he.2.2.2⟩
  have hg2_v : ∀ e, IsValidExp a b (pair3 1) ∅ e → 0 ≤ e.1 0 → IsValidExp a b {2} ∅ e :=
    fun e he hP => ⟨he.1, he.2.1, fun r hr => by
      match r with
      | 0 => exact hP
      | 1 => exact he.2.2.1 1 (by decide)
      | 2 => simp at hr,
      he.2.2.2⟩
  let g0 : AmbientSec k a b {0} ∅ := -(filterSec (fun e => e.1 0 < 0 ∧ 0 ≤ e.1 1) hg0_v (h 0))
  let g1 : AmbientSec k a b {1} ∅ := filterSec (fun e => 0 ≤ e.1 0) hg1_v (h 0)
  let g2 : AmbientSec k a b {2} ∅ := filterSec (fun e => 0 ≤ e.1 0) hg2_v (h 1)
  let g : ∀ i : Fin 3, AmbientSec k a b {i} ∅ := fun i =>
    match i with | 0 => g0 | 1 => g1 | 2 => g2
  let x1 : AmbCechGroup k a b 0 := fun p =>
    ambientRes k a b (Finset.Subset.refl {p.1}) (Finset.empty_subset _) (g p.1)
  refine ⟨x0 + x1, ?_⟩
  have hdx1 : ambCechDiff k a b 0 x1 = z := by
    apply Prod.ext
    · funext ⟨i, j⟩
      have hj : ∀ (r : Fin 3) (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)),
          evalExp (z.1 (r, j)) e = evalExp (h r) e := by
        intro r e
        match j with
        | 0 => rw [← hh0 r, evalExp_ambientRes]
        | 1 => rw [← hh1 r, evalExp_ambientRes]
      match i with
      | 0 =>
        apply ambientSec_ext_evalExp
        intro e _
        rw [hj 0 e]
        rw [ambCechDiff0_fst_0, evalExp_sub]
        dsimp only [x1, g]
        simp only [evalExp_ambientRes]
        dsimp only [g0, g1]
        rw [evalExp_neg, evalExp_filterSec, evalExp_filterSec]
        by_cases hm0 : 0 ≤ e.1 0
        · have hm0' : ¬ (e.1 0 < 0 ∧ 0 ≤ e.1 1) := by omega
          simp [hm0, hm0']
        · by_cases hm1 : 0 ≤ e.1 1
          · have hm0' : e.1 0 < 0 ∧ 0 ≤ e.1 1 := ⟨by omega, hm1⟩
            simp [hm0, hm0']
          · have hm0' : ¬ (e.1 0 < 0 ∧ 0 ≤ e.1 1) := by omega
            simp only [hm0, hm0', ↓reduceIte, neg_zero, sub_zero]
            have h1z : evalExp (h 1) e = 0 :=
              evalExp_eq_zero_of_not_valid (h 1) (fun hv => hm1 (hv.2.2.1 1 (by decide)))
            have h2z : evalExp (h 2) e = 0 :=
              evalExp_eq_zero_of_not_valid (h 2) (fun hv => hm0 (hv.2.2.1 0 (by decide)))
            have hc := hcocyc e
            rw [h1z, h2z, sub_self, zero_add] at hc
            exact hc.symm
      | 1 =>
        apply ambientSec_ext_evalExp
        intro e _
        rw [hj 1 e]
        rw [ambCechDiff0_fst_1, evalExp_sub]
        dsimp only [x1, g]
        simp only [evalExp_ambientRes]
        dsimp only [g0, g2]
        rw [evalExp_neg, evalExp_filterSec, evalExp_filterSec]
        by_cases hm0 : 0 ≤ e.1 0
        · have hm0' : ¬ (e.1 0 < 0 ∧ 0 ≤ e.1 1) := by omega
          simp [hm0, hm0']
        · by_cases hm1 : 0 ≤ e.1 1
          · have hm0' : e.1 0 < 0 ∧ 0 ≤ e.1 1 := ⟨by omega, hm1⟩
            simp only [hm0, hm0', ↓reduceIte, zero_sub, neg_neg]
            have h2z : evalExp (h 2) e = 0 :=
              evalExp_eq_zero_of_not_valid (h 2) (fun hv => hm0 (hv.2.2.1 0 (by decide)))
            have hc := hcocyc e
            rw [h2z, zero_sub] at hc
            have hsub : evalExp (h 0) e - evalExp (h 1) e = -evalExp (h 1) e + evalExp (h 0) e := by ring
            exact eq_of_sub_eq_zero (hsub.trans hc)
          · have hm0' : ¬ (e.1 0 < 0 ∧ 0 ≤ e.1 1) := by omega
            simp only [hm0, hm0', ↓reduceIte, neg_zero, sub_zero]
            have h1z : evalExp (h 1) e = 0 :=
              evalExp_eq_zero_of_not_valid (h 1) (fun hv => hm1 (hv.2.2.1 1 (by decide)))
            exact h1z.symm
      | 2 =>
        apply ambientSec_ext_evalExp
        intro e _
        rw [hj 2 e]
        rw [ambCechDiff0_fst_2, evalExp_sub]
        dsimp only [x1, g]
        simp only [evalExp_ambientRes]
        dsimp only [g1, g2]
        rw [evalExp_filterSec, evalExp_filterSec]
        by_cases hm0 : 0 ≤ e.1 0
        · simp only [hm0, ↓reduceIte]
          have hc := hcocyc e
          have hsub : evalExp (h 1) e - evalExp (h 0) e - evalExp (h 2) e =
              -(evalExp (h 2) e - evalExp (h 1) e + evalExp (h 0) e) := by ring
          exact eq_of_sub_eq_zero (by rw [hsub, hc, neg_zero])
        · simp only [hm0, ↓reduceIte, sub_self]
          have h2z : evalExp (h 2) e = 0 :=
            evalExp_eq_zero_of_not_valid (h 2) (fun hv => hm0 (hv.2.2.1 0 (by decide)))
          exact h2z.symm
    · funext i
      rw [hz2]
      apply ambientSec_ext_evalExp
      intro e _
      change evalExp ((ambCechDiff k a b 0 x1).2 i) e = evalExp (0 : AmbientSec k a b {i} {0, 1}) e
      rw [ambCechDiff0_snd, evalExp_sub, evalExp_ambientRes, evalExp_ambientRes, evalExp_zero]
      dsimp only [x1]
      rw [evalExp_ambientRes, evalExp_ambientRes, sub_self]
  rw [map_add, hdx1]
  exact add_sub_cancel _ _

private lemma ambCech_H2_of_neg_zero (k : Type*) [Field k] (a b : ℤ) (hb : 0 ≤ b)
    (z : AmbCechGroup k a b 2) (hz : ambCechDiff k a b 2 z = 0)
    (hneg : ∀ e : (Fin 3 → ℤ) × (Fin 2 → ℤ),
      e.1 0 < 0 → e.1 1 < 0 → e.1 2 < 0 → evalExp (z.1 0) e = 0) :
    ∃ y : AmbCechGroup k a b 1, ambCechDiff k a b 1 y = z := by
  have hsplit : ∀ i : Fin 3,
      ∃ (f0 : AmbientSec k a b (pair3 i) {0}) (f1 : AmbientSec k a b (pair3 i) {1}),
        ambientRes k a b (Finset.Subset.refl (pair3 i))
          (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) f1 -
        ambientRes k a b (Finset.Subset.refl (pair3 i))
          (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) f0 = -(z.2 i) :=
    fun i => vert_surj_b_nonneg a b hb (pair3 i) (-(z.2 i))
  let y0 : AmbCechGroup k a b 1 :=
    (fun p => match p.2 with
      | 0 => Classical.choose (hsplit p.1)
      | 1 => Classical.choose (Classical.choose_spec (hsplit p.1)),
     0)
  let w : AmbCechGroup k a b 2 := z - ambCechDiff k a b 1 y0
  have hw2 : w.2 = 0 := by
    funext i
    have hspec := Classical.choose_spec (Classical.choose_spec (hsplit i))
    match i with
    | 0 =>
      change z.2 0 - (ambCechDiff k a b 1 y0).2 0 = 0
      rw [ambCechDiff1_snd_0]
      change z.2 0 - (-(ambientRes _ _ _ _ _ (Classical.choose (Classical.choose_spec (hsplit 0))) -
        ambientRes _ _ _ _ _ (Classical.choose (hsplit 0))) +
        (ambientRes _ _ _ _ _ 0 - ambientRes _ _ _ _ _ 0)) = 0
      rw [hspec, neg_neg, map_zero, map_zero, sub_self, add_zero, sub_self]
    | 1 =>
      change z.2 1 - (ambCechDiff k a b 1 y0).2 1 = 0
      rw [ambCechDiff1_snd_1]
      change z.2 1 - (-(ambientRes _ _ _ _ _ (Classical.choose (Classical.choose_spec (hsplit 1))) -
        ambientRes _ _ _ _ _ (Classical.choose (hsplit 1))) +
        (ambientRes _ _ _ _ _ 0 - ambientRes _ _ _ _ _ 0)) = 0
      rw [hspec, neg_neg, map_zero, map_zero, sub_self, add_zero, sub_self]
    | 2 =>
      change z.2 2 - (ambCechDiff k a b 1 y0).2 2 = 0
      rw [ambCechDiff1_snd_2]
      change z.2 2 - (-(ambientRes _ _ _ _ _ (Classical.choose (Classical.choose_spec (hsplit 2))) -
        ambientRes _ _ _ _ _ (Classical.choose (hsplit 2))) +
        (ambientRes _ _ _ _ _ 0 - ambientRes _ _ _ _ _ 0)) = 0
      rw [hspec, neg_neg, map_zero, map_zero, sub_self, add_zero, sub_self]
  have hdw : ambCechDiff k a b 2 w = 0 := by
    rw [map_sub, hz, ambCechDiff_comp_ambCechDiff, sub_self]
  rw [ambCechDiff2_apply] at hdw
  have hzero_w2 : ∀ r : Fin 3, w.2 r = 0 := fun r => congrFun hw2 r
  rw [hzero_w2 2, hzero_w2 1, hzero_w2 0, map_zero, map_zero, map_zero,
    sub_self, add_zero, add_zero] at hdw
  obtain ⟨u, hu0, hu1⟩ := vert_ker_b_nonneg a b {0, 1, 2} (w.1 0) (w.1 1) hdw
  have hu_neg : ∀ e : (Fin 3 → ℤ) × (Fin 2 → ℤ),
      e.1 0 < 0 → e.1 1 < 0 → e.1 2 < 0 → evalExp u e = 0 := by
    intro e hm0 hm1 hm2
    have h1 : evalExp u e = evalExp (w.1 0) e := by
      rw [← hu0, evalExp_ambientRes]
    rw [h1]
    change evalExp (z.1 0 - (ambCechDiff k a b 1 y0).1 0) e = 0
    rw [evalExp_sub, hneg e hm0 hm1 hm2, zero_sub, neg_eq_zero, ambCechDiff1_fst,
      evalExp_add, evalExp_sub, evalExp_ambientRes, evalExp_ambientRes, evalExp_ambientRes]
    rw [evalExp_eq_zero_of_not_valid _ (fun hv => not_le.mpr hm0 (hv.2.2.1 0 (by decide))),
      evalExp_eq_zero_of_not_valid _ (fun hv => not_le.mpr hm1 (hv.2.2.1 1 (by decide))),
      evalExp_eq_zero_of_not_valid _ (fun hv => not_le.mpr hm2 (hv.2.2.1 2 (by decide)))]
    ring
  have hh2_v : ∀ e, IsValidExp a b {0, 1, 2} ∅ e → 0 ≤ e.1 0 → IsValidExp a b (pair3 2) ∅ e :=
    fun e he hP => ⟨he.1, he.2.1, fun r hr => by
      match r with
      | 0 => exact hP
      | 1 => simp [pair3] at hr
      | 2 => simp [pair3] at hr,
      he.2.2.2⟩
  have hh1_v : ∀ e, IsValidExp a b {0, 1, 2} ∅ e → (e.1 0 < 0 ∧ 0 ≤ e.1 1) → IsValidExp a b (pair3 1) ∅ e :=
    fun e he hP => ⟨he.1, he.2.1, fun r hr => by
      match r with
      | 0 => simp [pair3] at hr
      | 1 => exact hP.2
      | 2 => simp [pair3] at hr,
      he.2.2.2⟩
  have hh0_v : ∀ e, IsValidExp a b {0, 1, 2} ∅ e → (e.1 0 < 0 ∧ e.1 1 < 0 ∧ 0 ≤ e.1 2) → IsValidExp a b (pair3 0) ∅ e :=
    fun e he hP => ⟨he.1, he.2.1, fun r hr => by
      match r with
      | 0 => simp [pair3] at hr
      | 1 => simp [pair3] at hr
      | 2 => exact hP.2.2,
      he.2.2.2⟩
  let h2 : AmbientSec k a b (pair3 2) ∅ := filterSec (fun e => 0 ≤ e.1 0) hh2_v u
  let h1 : AmbientSec k a b (pair3 1) ∅ := -(filterSec (fun e => e.1 0 < 0 ∧ 0 ≤ e.1 1) hh1_v u)
  let h0 : AmbientSec k a b (pair3 0) ∅ := filterSec (fun e => e.1 0 < 0 ∧ e.1 1 < 0 ∧ 0 ≤ e.1 2) hh0_v u
  let h : ∀ i : Fin 3, AmbientSec k a b (pair3 i) ∅ := fun i =>
    match i with | 0 => h0 | 1 => h1 | 2 => h2
  let y1 : AmbCechGroup k a b 1 :=
    (fun p => ambientRes k a b (Finset.Subset.refl (pair3 p.1)) (Finset.empty_subset _) (h p.1), 0)
  refine ⟨y0 + y1, ?_⟩
  have hdy1 : ambCechDiff k a b 1 y1 = w := by
    apply Prod.ext
    · funext j
      have hj : ∀ (s : Fin 2) (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)),
          evalExp (w.1 s) e = evalExp u e := fun s e => by
        match s with
        | 0 => rw [← hu0, evalExp_ambientRes]
        | 1 => rw [← hu1, evalExp_ambientRes]
      apply ambientSec_ext_evalExp
      intro e _
      rw [hj j e, ambCechDiff1_fst, evalExp_add, evalExp_sub,
        evalExp_ambientRes, evalExp_ambientRes, evalExp_ambientRes]
      dsimp only [y1, h]
      rw [evalExp_ambientRes, evalExp_ambientRes, evalExp_ambientRes]
      dsimp only [h0, h1, h2]
      rw [evalExp_neg, evalExp_filterSec, evalExp_filterSec, evalExp_filterSec]
      by_cases hm0 : 0 ≤ e.1 0
      · have hm1' : ¬ (e.1 0 < 0 ∧ 0 ≤ e.1 1) := by omega
        have hm2' : ¬ (e.1 0 < 0 ∧ e.1 1 < 0 ∧ 0 ≤ e.1 2) := by omega
        simp [hm0, hm1', hm2']
      · by_cases hm1 : 0 ≤ e.1 1
        · have hm1' : e.1 0 < 0 ∧ 0 ≤ e.1 1 := ⟨by omega, hm1⟩
          simp [hm0, hm1']
        · by_cases hm2 : 0 ≤ e.1 2
          · have hm2' : e.1 0 < 0 ∧ e.1 1 < 0 ∧ 0 ≤ e.1 2 := ⟨by omega, by omega, hm2⟩
            simp [hm0, hm2']
          · have hm1' : ¬ (e.1 0 < 0 ∧ 0 ≤ e.1 1) := by omega
            have hm2' : ¬ (e.1 0 < 0 ∧ e.1 1 < 0 ∧ 0 ≤ e.1 2) := by omega
            simp only [hm0, hm1', hm2', ↓reduceIte, neg_zero, sub_self, add_zero]
            exact (hu_neg e (by omega) (by omega) (by omega)).symm
    · funext i
      rw [hw2]
      match i with
      | 0 =>
        apply ambientSec_ext_evalExp
        intro e _
        change evalExp ((ambCechDiff k a b 1 y1).2 0) e = evalExp (0 : AmbientSec k a b (pair3 0) {0, 1}) e
        rw [ambCechDiff1_snd_0]
        simp only [evalExp_add, evalExp_neg, evalExp_sub, evalExp_ambientRes, evalExp_zero]
        dsimp only [y1]
        simp only [Pi.zero_apply, evalExp_ambientRes, evalExp_zero, sub_self, neg_zero, add_zero]
      | 1 =>
        apply ambientSec_ext_evalExp
        intro e _
        change evalExp ((ambCechDiff k a b 1 y1).2 1) e = evalExp (0 : AmbientSec k a b (pair3 1) {0, 1}) e
        rw [ambCechDiff1_snd_1]
        simp only [evalExp_add, evalExp_neg, evalExp_sub, evalExp_ambientRes, evalExp_zero]
        dsimp only [y1]
        simp only [Pi.zero_apply, evalExp_ambientRes, evalExp_zero, sub_self, neg_zero, add_zero]
      | 2 =>
        apply ambientSec_ext_evalExp
        intro e _
        change evalExp ((ambCechDiff k a b 1 y1).2 2) e = evalExp (0 : AmbientSec k a b (pair3 2) {0, 1}) e
        rw [ambCechDiff1_snd_2]
        simp only [evalExp_add, evalExp_neg, evalExp_sub, evalExp_ambientRes, evalExp_zero]
        dsimp only [y1]
        simp only [Pi.zero_apply, evalExp_ambientRes, evalExp_zero, sub_self, neg_zero, add_zero]
  rw [map_add, hdy1]
  exact add_sub_cancel _ _

private lemma ambCech_H2_zero (k : Type*) [Field k] (a b : ℤ) (ha : -2 ≤ a) (hb : 0 ≤ b)
    (z : AmbCechGroup k a b 2) (hz : ambCechDiff k a b 2 z = 0) :
    ∃ y : AmbCechGroup k a b 1, ambCechDiff k a b 1 y = z := by
  apply ambCech_H2_of_neg_zero k a b hb z hz
  intro e hm0 hm1 hm2
  apply evalExp_eq_zero_of_not_valid
  intro hv
  have hsum := hv.1
  omega

private lemma ambCech_H3_zero (k : Type*) [Field k] (a b : ℤ) (hb : 0 ≤ b)
    (z : AmbCechGroup k a b 3) :
    ∃ y : AmbCechGroup k a b 2, ambCechDiff k a b 2 y = z := by
  obtain ⟨f0, f1, hf⟩ := vert_surj_b_nonneg a b hb {0, 1, 2} z
  let y : AmbCechGroup k a b 2 := (fun j => match j with | 0 => f0 | 1 => f1, 0)
  refine ⟨y, ?_⟩
  rw [ambCechDiff2_apply]
  have hsum : ((ambientRes k a b (Finset.Subset.refl {0, 1, 2})
        (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) f1 -
      ambientRes k a b (Finset.Subset.refl {0, 1, 2})
        (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1}) f0) +
      (ambientRes k a b (by decide : pair3 2 ⊆ {0, 1, 2}) (Finset.Subset.refl {0, 1}) 0 -
       ambientRes k a b (by decide : pair3 1 ⊆ {0, 1, 2}) (Finset.Subset.refl {0, 1}) 0 +
       ambientRes k a b (by decide : pair3 0 ⊆ {0, 1, 2}) (Finset.Subset.refl {0, 1}) 0) :
      AmbientSec k a b {0, 1, 2} {0, 1}) = z := by
    rw [map_zero, map_zero, map_zero, sub_self, add_zero, add_zero]
    exact hf
  exact hsum

private lemma ambCech_exact_pos_of_nonneg (k : Type*) [Field k] (a b : ℤ)
    (ha : -2 ≤ a) (hb : 0 ≤ b) (q : ℕ)
    (y : AmbCechGroup k a b (q + 1)) (hy : ambCechDiff k a b (q + 1) y = 0) :
    ∃ x : AmbCechGroup k a b q, ambCechDiff k a b q x = y := by
  match q with
  | 0 => exact ambCech_H1_zero k a b hb y hy
  | 1 => exact ambCech_H2_zero k a b ha hb y hy
  | 2 => exact ambCech_H3_zero k a b hb y
  | _ + 3 => exact ⟨0, PUnit.ext _ _⟩

/-! ### Part 5: Computation of `H^0(X, 𝒪_X)`, `H^{>0}(X, 𝒪_X)`, and `H^1(X, 𝒪_X(1, 1))` -/

private def zeroExp : (Fin 3 → ℤ) × (Fin 2 → ℤ) := (0, 0)

private lemma isValidExp_zeroExp (I : Finset (Fin 3)) (J : Finset (Fin 2)) :
    IsValidExp 0 0 I J zeroExp :=
  ⟨by simp [zeroExp], by simp [zeroExp], fun _ _ => le_refl 0, fun _ _ => le_refl 0⟩

private noncomputable def ambH0_equiv (k : Type*) [Field k] :
    LinearMap.ker (ambCechDiff k 0 0 0) ≃ₗ[k] k := by
  let ev : LinearMap.ker (ambCechDiff k 0 0 0) →ₗ[k] k :=
    { toFun := fun x => evalExp (x.1 (0, 0)) zeroExp
      map_add' := fun x y => evalExp_add _ _ _
      map_smul' := fun c x => by
        rw [evalExp_eq_of_valid _ (isValidExp_zeroExp {0} {0}),
          evalExp_eq_of_valid _ (isValidExp_zeroExp {0} {0})]
        exact Finsupp.smul_apply c (x.1 (0, 0)) _ }
  refine LinearEquiv.ofBijective ev ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    funext ⟨i, j⟩
    have hxker : ambCechDiff k 0 0 0 x.1 = 0 := x.2
    have hV : ∀ r : Fin 3, ∀ e, evalExp (x.1 (r, 1)) e = evalExp (x.1 (r, 0)) e := by
      intro r e
      have hv := congrFun (congrArg Prod.snd hxker) r
      change (ambCechDiff k 0 0 0 x.1).2 r = (0 : AmbientSec k 0 0 {r} {0, 1}) at hv
      rw [ambCechDiff0_snd] at hv
      have hev := congrArg (fun u => evalExp u e) hv
      rw [evalExp_sub, evalExp_ambientRes, evalExp_ambientRes, evalExp_zero] at hev
      exact sub_eq_zero.mp hev
    have hH01 : ∀ e, evalExp (x.1 (1, 0)) e = evalExp (x.1 (0, 0)) e := by
      intro e
      have hh := congrFun (congrArg Prod.fst hxker) (0, 0)
      change (ambCechDiff k 0 0 0 x.1).1 (0, 0) = (0 : AmbientSec k 0 0 (pair3 0) {0}) at hh
      rw [ambCechDiff0_fst_0] at hh
      have hev := congrArg (fun u => evalExp u e) hh
      rw [evalExp_sub, evalExp_ambientRes, evalExp_ambientRes, evalExp_zero] at hev
      exact sub_eq_zero.mp hev
    have hH02 : ∀ e, evalExp (x.1 (2, 0)) e = evalExp (x.1 (0, 0)) e := by
      intro e
      have hh := congrFun (congrArg Prod.fst hxker) (1, 0)
      change (ambCechDiff k 0 0 0 x.1).1 (1, 0) = (0 : AmbientSec k 0 0 (pair3 1) {0}) at hh
      rw [ambCechDiff0_fst_1] at hh
      have hev := congrArg (fun u => evalExp u e) hh
      rw [evalExp_sub, evalExp_ambientRes, evalExp_ambientRes, evalExp_zero] at hev
      exact sub_eq_zero.mp hev
    have hall : ∀ (r : Fin 3) (s : Fin 2) (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)),
        evalExp (x.1 (r, s)) e = evalExp (x.1 (0, 0)) e := by
      intro r s e
      match s with
      | 0 =>
        match r with
        | 0 => rfl
        | 1 => exact hH01 e
        | 2 => exact hH02 e
      | 1 =>
        rw [hV r e]
        match r with
        | 0 => rfl
        | 1 => exact hH01 e
        | 2 => exact hH02 e
    have hzero : ∀ e, evalExp (x.1 (0, 0)) e = 0 := by
      intro e
      by_cases he : e = zeroExp
      · subst he
        exact hx
      · by_cases hm0 : 0 ≤ e.1 0
        · by_cases hm1 : 0 ≤ e.1 1
          · by_cases hm2 : 0 ≤ e.1 2
            · by_cases hn0 : 0 ≤ e.2 0
              · by_cases hn1 : 0 ≤ e.2 1
                · by_cases hvalid : IsValidExp 0 0 {0} {0} e
                  · exfalso
                    apply he
                    have hsum1 := hvalid.1
                    have hsum2 := hvalid.2.1
                    apply Prod.ext
                    · funext r; match r with
                      | 0 => simp [zeroExp]; omega
                      | 1 => simp [zeroExp]; omega
                      | 2 => simp [zeroExp]; omega
                    · funext s; match s with
                      | 0 => simp [zeroExp]; omega
                      | 1 => simp [zeroExp]; omega
                  · exact evalExp_eq_zero_of_not_valid _ hvalid
                · exact evalExp_eq_zero_of_not_valid _ (fun hv => hn1 (hv.2.2.2 1 (by decide)))
              · rw [← hall 0 1 e]
                exact evalExp_eq_zero_of_not_valid _ (fun hv => hn0 (hv.2.2.2 0 (by decide)))
            · exact evalExp_eq_zero_of_not_valid _ (fun hv => hm2 (hv.2.2.1 2 (by decide)))
          · exact evalExp_eq_zero_of_not_valid _ (fun hv => hm1 (hv.2.2.1 1 (by decide)))
        · rw [← hall 1 0 e]
          exact evalExp_eq_zero_of_not_valid _ (fun hv => hm0 (hv.2.2.1 0 (by decide)))
    change x.1 (i, j) = (0 : AmbientSec k 0 0 {i} {j})
    apply ambientSec_ext_evalExp
    intro e _
    rw [hall i j e, hzero e, evalExp_zero]
  · intro c
    let x : AmbCechGroup k 0 0 0 := fun p =>
      Finsupp.single ⟨zeroExp, isValidExp_zeroExp {p.1} {p.2}⟩ c
    have hsingle : ∀ (I : Finset (Fin 3)) (J : Finset (Fin 2)) (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)),
        evalExp (Finsupp.single ⟨zeroExp, isValidExp_zeroExp I J⟩ c) e =
          if e = zeroExp then c else 0 := by
      intro I J e
      by_cases he : e = zeroExp
      · subst he
        rw [if_pos rfl, evalExp_eq_of_valid _ (isValidExp_zeroExp I J), Finsupp.single_eq_same]
      · rw [if_neg he]
        unfold evalExp
        split_ifs with h
        · exact Finsupp.single_eq_of_ne
            (fun hEq => he (congrArg Subtype.val hEq))
        · rfl
    have hx : ambCechDiff k 0 0 0 x = 0 := by
      apply Prod.ext
      · funext ⟨i, j⟩
        apply ambientSec_ext_evalExp
        intro e _
        match i with
        | 0 =>
          rw [ambCechDiff0_fst_0, evalExp_sub, evalExp_ambientRes, evalExp_ambientRes]
          change evalExp (Finsupp.single ⟨zeroExp, isValidExp_zeroExp {1} {j}⟩ c) e -
            evalExp (Finsupp.single ⟨zeroExp, isValidExp_zeroExp {0} {j}⟩ c) e =
            evalExp (0 : AmbientSec k 0 0 (pair3 0) {j}) e
          rw [hsingle, hsingle, sub_self, evalExp_zero]
        | 1 =>
          rw [ambCechDiff0_fst_1, evalExp_sub, evalExp_ambientRes, evalExp_ambientRes]
          change evalExp (Finsupp.single ⟨zeroExp, isValidExp_zeroExp {2} {j}⟩ c) e -
            evalExp (Finsupp.single ⟨zeroExp, isValidExp_zeroExp {0} {j}⟩ c) e =
            evalExp (0 : AmbientSec k 0 0 (pair3 1) {j}) e
          rw [hsingle, hsingle, sub_self, evalExp_zero]
        | 2 =>
          rw [ambCechDiff0_fst_2, evalExp_sub, evalExp_ambientRes, evalExp_ambientRes]
          change evalExp (Finsupp.single ⟨zeroExp, isValidExp_zeroExp {2} {j}⟩ c) e -
            evalExp (Finsupp.single ⟨zeroExp, isValidExp_zeroExp {1} {j}⟩ c) e =
            evalExp (0 : AmbientSec k 0 0 (pair3 2) {j}) e
          rw [hsingle, hsingle, sub_self, evalExp_zero]
      · funext i
        apply ambientSec_ext_evalExp
        intro e _
        rw [ambCechDiff0_snd, evalExp_sub, evalExp_ambientRes, evalExp_ambientRes]
        change evalExp (Finsupp.single ⟨zeroExp, isValidExp_zeroExp {i} {1}⟩ c) e -
          evalExp (Finsupp.single ⟨zeroExp, isValidExp_zeroExp {i} {0}⟩ c) e =
          evalExp (0 : AmbientSec k 0 0 {i} {0, 1}) e
        rw [hsingle, hsingle, sub_self, evalExp_zero]
    refine ⟨⟨x, hx⟩, ?_⟩
    change evalExp (Finsupp.single ⟨zeroExp, isValidExp_zeroExp {0} {0}⟩ c) zeroExp = c
    rw [hsingle, if_pos rfl]

private lemma cechH0_equiv (k : Type*) [Field k] :
    Nonempty (CechCohomology k 0 0 0 ≃ₗ[k] k) := by
  let qmap : LinearMap.ker (ambCechDiff k 0 0 0) →ₗ[k] LinearMap.ker (cechDiff k 0 0 0) :=
    LinearMap.codRestrict (LinearMap.ker (cechDiff k 0 0 0))
      ((quotCech k 0 0 0).comp (LinearMap.ker (ambCechDiff k 0 0 0)).subtype)
      (fun x => by
        change cechDiff k 0 0 0 (quotCech k 0 0 0 x.1) = 0
        rw [cechDiff_quotCech, x.2, map_zero])
  have hbij : Function.Bijective qmap := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hq0 : quotCech k 0 0 0 x.1 = 0 := congrArg Subtype.val hx
      obtain ⟨u, hu⟩ := (quotCech_eq_zero_iff k 0 0 0 x.1).mp hq0
      have hdu : ambCechDiff k (0 - 4) (0 - 1) 0 u = 0 := by
        apply mulPCech_injective k 0 0 1
        rw [← ambCechDiff_mulPCech, hu, x.2, map_zero]
      have hu0 : u = 0 := ambCech_ker0_b_neg1 k (0 - 4) (0 - 1) (by omega) u hdu
      ext : 1
      rw [← hu, hu0, map_zero]
      rfl
    · intro y
      obtain ⟨x, hx⟩ := quotCech_surjective k 0 0 0 y.1
      have hdxq : quotCech k 0 0 1 (ambCechDiff k 0 0 0 x) = 0 := by
        rw [← cechDiff_quotCech, hx, y.2]
      obtain ⟨v, hv⟩ := (quotCech_eq_zero_iff k 0 0 1 _).mp hdxq
      have hdv : ambCechDiff k (0 - 4) (0 - 1) 1 v = 0 := by
        apply mulPCech_injective k 0 0 2
        rw [← ambCechDiff_mulPCech, hv, ambCechDiff_comp_ambCechDiff, map_zero]
      obtain ⟨u, hu⟩ := ambCech_exact_b_neg1 k (0 - 4) (0 - 1) (by omega) 0 v hdv
      let x' : AmbCechGroup k 0 0 0 := x - mulPCech k 0 0 0 u
      have hx'ker : ambCechDiff k 0 0 0 x' = 0 := by
        rw [map_sub, ambCechDiff_mulPCech, hu, hv, sub_self]
      refine ⟨⟨x', hx'ker⟩, ?_⟩
      ext : 1
      change quotCech k 0 0 0 (x - mulPCech k 0 0 0 u) = y.1
      rw [map_sub, hx, (quotCech_eq_zero_iff k 0 0 0 _).mpr ⟨u, rfl⟩, sub_zero]
  exact ⟨(LinearEquiv.ofBijective qmap hbij).symm.trans (ambH0_equiv k)⟩

private lemma cech_pos_subsingleton (k : Type*) [Field k] (q : ℕ) (hq : 0 < q) :
    Subsingleton (CechCohomology k 0 0 q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  change Subsingleton ((LinearMap.ker (cechDiff k 0 0 (m + 1))) ⧸
    ((LinearMap.range (cechDiff k 0 0 m)).comap
      (LinearMap.ker (cechDiff k 0 0 (m + 1))).subtype))
  rw [Submodule.Quotient.subsingleton_iff]
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, hx⟩ := quotCech_surjective k 0 0 (m + 1) y.1
  have hdxq : quotCech k 0 0 (m + 2) (ambCechDiff k 0 0 (m + 1) x) = 0 := by
    rw [← cechDiff_quotCech, hx, y.2]
  obtain ⟨v, hv⟩ := (quotCech_eq_zero_iff k 0 0 (m + 2) _).mp hdxq
  have hdv : ambCechDiff k (0 - 4) (0 - 1) (m + 2) v = 0 := by
    apply mulPCech_injective k 0 0 (m + 3)
    rw [← ambCechDiff_mulPCech, hv, ambCechDiff_comp_ambCechDiff, map_zero]
  obtain ⟨u, hu⟩ := ambCech_exact_b_neg1 k (0 - 4) (0 - 1) (by omega) (m + 1) v hdv
  let x' : AmbCechGroup k 0 0 (m + 1) := x - mulPCech k 0 0 (m + 1) u
  have hx'ker : ambCechDiff k 0 0 (m + 1) x' = 0 := by
    rw [map_sub, ambCechDiff_mulPCech, hu, hv, sub_self]
  obtain ⟨w, hw⟩ := ambCech_exact_pos_of_nonneg k 0 0 (by omega) (by omega) m x' hx'ker
  refine ⟨quotCech k 0 0 m w, ?_⟩
  rw [cechDiff_quotCech, hw]
  change quotCech k 0 0 (m + 1) (x - mulPCech k 0 0 (m + 1) u) = y.1
  rw [map_sub, hx, (quotCech_eq_zero_iff k 0 0 (m + 1) _).mpr ⟨u, rfl⟩, sub_zero]

/-! ### Part 6: Nonvanishing `H^1(X, 𝒪_X(1, 1)) ≃_k k` via connecting homomorphism -/

private def starExp : (Fin 3 → ℤ) × (Fin 2 → ℤ) := (![-1, -1, -1], ![0, 0])

private lemma isValidExp_starExp (j : Fin 2) :
    IsValidExp (1 - 4) (1 - 1) {0, 1, 2} {j} starExp := by
  refine ⟨by decide, by decide, fun i hi => ?_, fun s _ => ?_⟩
  · exfalso; match i with | 0 => simp at hi | 1 => simp at hi | 2 => simp at hi
  · match s with | 0 => decide | 1 => decide

private noncomputable def starFunctional {k : Type*} [Field k]
    (v : AmbCechGroup k (1 - 4) (1 - 1) 2) : k :=
  evalExp (v.1 0) starExp

private lemma starFunctional_add {k : Type*} [Field k]
    (v1 v2 : AmbCechGroup k (1 - 4) (1 - 1) 2) :
    starFunctional (v1 + v2) = starFunctional v1 + starFunctional v2 :=
  evalExp_add (v1.1 0) (v2.1 0) starExp

private lemma starFunctional_smul {k : Type*} [Field k]
    (c : k) (v : AmbCechGroup k (1 - 4) (1 - 1) 2) :
    starFunctional (c • v) = c * starFunctional v := by
  unfold starFunctional
  rw [evalExp_eq_of_valid _ (isValidExp_starExp 0),
    evalExp_eq_of_valid _ (isValidExp_starExp 0)]
  exact Finsupp.smul_apply c (v.1 0) _

private lemma starFunctional_ambCechDiff {k : Type*} [Field k]
    (u : AmbCechGroup k (1 - 4) (1 - 1) 1) :
    starFunctional (ambCechDiff k (1 - 4) (1 - 1) 1 u) = 0 := by
  unfold starFunctional
  rw [ambCechDiff1_fst, evalExp_add, evalExp_sub,
    evalExp_ambientRes, evalExp_ambientRes, evalExp_ambientRes]
  rw [evalExp_eq_zero_of_not_valid _ (fun hv => by
        have := hv.2.2.1 0 (by decide); simp [starExp] at this),
    evalExp_eq_zero_of_not_valid _ (fun hv => by
        have := hv.2.2.1 1 (by decide); simp [starExp] at this),
    evalExp_eq_zero_of_not_valid _ (fun hv => by
        have := hv.2.2.1 2 (by decide); simp [starExp] at this)]
  ring

private lemma cechH1_11_equiv (k : Type*) [Field k] :
    Nonempty (CechCohomology k 1 1 1 ≃ₗ[k] k) := by
  have hlift : ∀ y : LinearMap.ker (cechDiff k 1 1 1),
      ∃ v : AmbCechGroup k (1 - 4) (1 - 1) 2,
        ∃ x : AmbCechGroup k 1 1 1,
          quotCech k 1 1 1 x = y.1 ∧ mulPCech k 1 1 2 v = ambCechDiff k 1 1 1 x := by
    intro y
    obtain ⟨x, hx⟩ := quotCech_surjective k 1 1 1 y.1
    have hdxq : quotCech k 1 1 2 (ambCechDiff k 1 1 1 x) = 0 := by
      rw [← cechDiff_quotCech, hx, y.2]
    obtain ⟨v, hv⟩ := (quotCech_eq_zero_iff k 1 1 2 _).mp hdxq
    exact ⟨v, x, hx, hv⟩
  have hwell : ∀ (y : LinearMap.ker (cechDiff k 1 1 1))
      (v1 v2 : AmbCechGroup k (1 - 4) (1 - 1) 2) (x1 x2 : AmbCechGroup k 1 1 1),
      quotCech k 1 1 1 x1 = y.1 → mulPCech k 1 1 2 v1 = ambCechDiff k 1 1 1 x1 →
      quotCech k 1 1 1 x2 = y.1 → mulPCech k 1 1 2 v2 = ambCechDiff k 1 1 1 x2 →
      starFunctional v1 = starFunctional v2 := by
    intro y v1 v2 x1 x2 hx1 hv1 hx2 hv2
    have hqsub : quotCech k 1 1 1 (x1 - x2) = 0 := by rw [map_sub, hx1, hx2, sub_self]
    obtain ⟨u, hu⟩ := (quotCech_eq_zero_iff k 1 1 1 _).mp hqsub
    have hveq : v1 - v2 = ambCechDiff k (1 - 4) (1 - 1) 1 u := by
      apply mulPCech_injective k 1 1 2
      rw [map_sub, hv1, hv2, ← ambCechDiff_mulPCech, hu, map_sub]
    have hsub : starFunctional v1 - starFunctional v2 = 0 := by
      have : starFunctional (v1 - v2) = starFunctional v1 - starFunctional v2 := by
        rw [sub_eq_add_neg, starFunctional_add, ← neg_one_smul k v2, starFunctional_smul]
        ring
      rw [← this, hveq, starFunctional_ambCechDiff]
    exact sub_eq_zero.mp hsub
  let deltaKer : LinearMap.ker (cechDiff k 1 1 1) →ₗ[k] k :=
    { toFun := fun y => starFunctional (Classical.choose (hlift y))
      map_add' := fun y1 y2 => by
        obtain ⟨x1, hx1, hv1⟩ := Classical.choose_spec (hlift y1)
        obtain ⟨x2, hx2, hv2⟩ := Classical.choose_spec (hlift y2)
        obtain ⟨x12, hx12, hv12⟩ := Classical.choose_spec (hlift (y1 + y2))
        have heq := hwell (y1 + y2) (Classical.choose (hlift (y1 + y2)))
          (Classical.choose (hlift y1) + Classical.choose (hlift y2)) x12 (x1 + x2)
          hx12 hv12
          (by rw [map_add, hx1, hx2]; rfl)
          (by rw [map_add, hv1, hv2, map_add])
        rw [heq, starFunctional_add]
      map_smul' := fun c y => by
        obtain ⟨x, hx, hv⟩ := Classical.choose_spec (hlift y)
        obtain ⟨xc, hxc, hvc⟩ := Classical.choose_spec (hlift (c • y))
        have heq := hwell (c • y) (Classical.choose (hlift (c • y)))
          (c • Classical.choose (hlift y)) xc (c • x)
          hxc hvc
          (by rw [map_smul, hx]; rfl)
          (by rw [map_smul, hv, map_smul])
        rw [heq, starFunctional_smul, RingHom.id_apply, smul_eq_mul] }
  have hker_cob : (LinearMap.range (cechDiff k 1 1 0)).comap
      (LinearMap.ker (cechDiff k 1 1 1)).subtype ≤ LinearMap.ker deltaKer := by
    intro y hy
    rcases hy with ⟨w, hw⟩
    obtain ⟨w', hw'⟩ := quotCech_surjective k 1 1 0 w
    obtain ⟨x, hx, hv⟩ := Classical.choose_spec (hlift y)
    have h0 := hwell y (Classical.choose (hlift y)) 0 x (ambCechDiff k 1 1 0 w')
      hx hv
      (by rw [← cechDiff_quotCech, hw', hw]; rfl)
      (by rw [map_zero, ambCechDiff_comp_ambCechDiff])
    change starFunctional (Classical.choose (hlift y)) = 0
    rw [h0]
    exact evalExp_zero starExp
  let delta : CechCohomology k 1 1 1 →ₗ[k] k := Submodule.liftQ _ deltaKer hker_cob
  refine ⟨LinearEquiv.ofBijective delta ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro qy hqy
    induction qy using Submodule.Quotient.induction_on with
    | H y =>
      have hdy : starFunctional (Classical.choose (hlift y)) = 0 := hqy
      obtain ⟨x, hx, hv⟩ := Classical.choose_spec (hlift y)
      set v := Classical.choose (hlift y)
      have hdv : ambCechDiff k (1 - 4) (1 - 1) 2 v = 0 := by
        apply mulPCech_injective k 1 1 3
        rw [← ambCechDiff_mulPCech, hv, ambCechDiff_comp_ambCechDiff, map_zero]
      have hv_neg : ∀ e : (Fin 3 → ℤ) × (Fin 2 → ℤ),
          e.1 0 < 0 → e.1 1 < 0 → e.1 2 < 0 → evalExp (v.1 0) e = 0 := by
        intro e hm0 hm1 hm2
        by_cases he : IsValidExp (1 - 4) (1 - 1) {0, 1, 2} {0} e
        · have hge1 : 0 ≤ e.2 1 := he.2.2.2 1 (by decide)
          have hsum1 := he.1
          have hsum2 := he.2.1
          by_cases hge0 : 0 ≤ e.2 0
          · have heq : e = starExp := by
              apply Prod.ext
              · funext r; match r with
                | 0 => simp [starExp]; omega
                | 1 => simp [starExp]; omega
                | 2 => simp [starExp]; omega
              · funext s; match s with
                | 0 => simp [starExp]; omega
                | 1 => simp [starExp]; omega
            rw [heq]
            exact hdy
          · have h0eq : evalExp (ambCechDiff k (1 - 4) (1 - 1) 2 v) e =
                evalExp (0 : AmbientSec k (1 - 4) (1 - 1) {0, 1, 2} {0, 1}) e :=
              congrArg (fun u => evalExp u e) hdv
            rw [ambCechDiff2_apply] at h0eq
            simp only [evalExp_add, evalExp_sub, evalExp_ambientRes, evalExp_zero] at h0eq
            have hv1 : evalExp (v.1 1) e = 0 :=
              evalExp_eq_zero_of_not_valid _ (fun h1 => hge0 (h1.2.2.2 0 (by decide)))
            have hv20 : evalExp (v.2 0) e = 0 :=
              evalExp_eq_zero_of_not_valid _ (fun h1 => not_le.mpr hm2 (h1.2.2.1 2 (by decide)))
            have hv21 : evalExp (v.2 1) e = 0 :=
              evalExp_eq_zero_of_not_valid _ (fun h1 => not_le.mpr hm1 (h1.2.2.1 1 (by decide)))
            have hv22 : evalExp (v.2 2) e = 0 :=
              evalExp_eq_zero_of_not_valid _ (fun h1 => not_le.mpr hm0 (h1.2.2.1 0 (by decide)))
            rw [hv1, hv20, hv21, hv22] at h0eq
            simp only [zero_sub, sub_self, add_zero, neg_eq_zero] at h0eq
            exact h0eq
        · exact evalExp_eq_zero_of_not_valid _ he
      obtain ⟨u, hu⟩ := ambCech_H2_of_neg_zero k (1 - 4) (1 - 1) (by omega) v hdv hv_neg
      let x' : AmbCechGroup k 1 1 1 := x - mulPCech k 1 1 1 u
      have hx'ker : ambCechDiff k 1 1 1 x' = 0 := by
        rw [map_sub, ambCechDiff_mulPCech, hu, hv, sub_self]
      obtain ⟨w, hw⟩ := ambCech_H1_zero k 1 1 (by omega) x' hx'ker
      change Submodule.Quotient.mk y =
        (0 : (LinearMap.ker (cechDiff k 1 1 1)) ⧸
          ((LinearMap.range (cechDiff k 1 1 0)).comap (LinearMap.ker (cechDiff k 1 1 1)).subtype))
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨quotCech k 1 1 0 w, ?_⟩
      rw [cechDiff_quotCech, hw]
      change quotCech k 1 1 1 (x - mulPCech k 1 1 1 u) = y.1
      rw [map_sub, hx, (quotCech_eq_zero_iff k 1 1 1 _).mpr ⟨u, rfl⟩, sub_zero]
  · intro c
    let vstar : AmbCechGroup k (1 - 4) (1 - 1) 2 :=
      (fun j => Finsupp.single ⟨starExp, isValidExp_starExp j⟩ c, 0)
    have hvstar_ker : ambCechDiff k (1 - 4) (1 - 1) 2 vstar = 0 := by
      apply ambientSec_ext_evalExp
      intro e _
      change evalExp (ambCechDiff k (1 - 4) (1 - 1) 2 vstar) e =
        evalExp (0 : AmbientSec k (1 - 4) (1 - 1) {0, 1, 2} {0, 1}) e
      rw [ambCechDiff2_apply]
      simp only [evalExp_add, evalExp_sub, evalExp_ambientRes, evalExp_zero]
      dsimp only [vstar]
      simp only [Pi.zero_apply, evalExp_zero, sub_self, add_zero]
      by_cases he : e = starExp
      · subst he
        rw [evalExp_eq_of_valid _ (isValidExp_starExp 1),
          evalExp_eq_of_valid _ (isValidExp_starExp 0),
          Finsupp.single_eq_same, Finsupp.single_eq_same, sub_self]
      · have hne : ∀ j : Fin 2,
            evalExp (Finsupp.single ⟨starExp, isValidExp_starExp j⟩ c) e = 0 := by
          intro j
          unfold evalExp
          split_ifs with h
          · exact Finsupp.single_eq_of_ne
              (fun hEq => he (congrArg Subtype.val hEq))
          · rfl
        rw [hne 1, hne 0, sub_self]
    have hmul_ker : ambCechDiff k 1 1 2 (mulPCech k 1 1 2 vstar) = 0 := by
      rw [ambCechDiff_mulPCech, hvstar_ker, map_zero]
    obtain ⟨x, hx⟩ := ambCech_H2_zero k 1 1 (by omega) (by omega) _ hmul_ker
    have hy_ker : cechDiff k 1 1 1 (quotCech k 1 1 1 x) = 0 := by
      rw [cechDiff_quotCech, hx, (quotCech_eq_zero_iff k 1 1 2 _).mpr ⟨vstar, rfl⟩]
    let y : LinearMap.ker (cechDiff k 1 1 1) := ⟨quotCech k 1 1 1 x, hy_ker⟩
    refine ⟨Submodule.Quotient.mk y, ?_⟩
    obtain ⟨x0, hx0, hv0⟩ := Classical.choose_spec (hlift y)
    have heq := hwell y (Classical.choose (hlift y)) vstar x0 x hx0 hv0 rfl hx.symm
    change starFunctional (Classical.choose (hlift y)) = c
    rw [heq]
    unfold starFunctional
    change evalExp (Finsupp.single ⟨starExp, isValidExp_starExp 0⟩ c) starExp = c
    rw [evalExp_eq_of_valid _ (isValidExp_starExp 0), Finsupp.single_eq_same]

private theorem main_proof (k : Type*) [Field k] [CharZero k] :
    (∀ (i : Fin 3) (j : Fin 2),
      Ideal.span
        ({chartPoly k i j,
          pderiv 0 (chartPoly k i j),
          pderiv 1 (chartPoly k i j),
          pderiv 2 (chartPoly k i j)} : Set (MvPolynomial (Fin 3) k)) = ⊤) ∧
    (∀ (i : Fin 3) (j : Fin 2), Function.Surjective (segreChartHom k i j)) ∧
    Nonempty (CechCohomology k 0 0 0 ≃ₗ[k] k) ∧
    (∀ q : ℕ, 0 < q → Subsingleton (CechCohomology k 0 0 q)) ∧
    Nonempty (CechCohomology k 1 1 1 ≃ₗ[k] k) :=
  ⟨chartPoly_smooth k, segreChartHom_surjective k,
    cechH0_equiv k, cech_pos_subsingleton k, cechH1_11_equiv k⟩

end OMA.P_mo_374348

theorem OMA.solution : type_of% @OMA.S_mo_374348.main :=
  OMA.P_mo_374348.main_proof
