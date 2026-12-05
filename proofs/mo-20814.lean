import OMAStatements.S_mo_20814
import Mathlib.Tactic

namespace OMA.Proof_mo_20814

private lemma center_eq_one_or_neg_one (X : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hX : X ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
    (X : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨ (X : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
  obtain ⟨r, hr, hsc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hX
  rw [Fintype.card_fin] at hr
  rcases sq_eq_one_iff.mp hr with rfl | rfl
  · left
    rw [← hsc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · right
    rw [← hsc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private lemma sq_eq_neg_one_of_order_two (X : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hsq : (X : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) ^ 2 = 1)
    (hne : (X : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) ≠ 1) :
    (X : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = -1 ∧
      (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (X : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hsq
  have hX2 : ((X ^ 2 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      (X : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 :=
    Matrix.SpecialLinearGroup.coe_pow X 2
  set M : Matrix (Fin 2) (Fin 2) ℤ := (X : Matrix (Fin 2) (Fin 2) ℤ)
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact X.2
  rcases center_eq_one_or_neg_one (X ^ 2) hsq with h1 | hm1
  · exfalso
    rw [hX2] at h1
    have h00 : M 0 0 * M 0 0 + M 0 1 * M 1 0 = 1 := by
      have := congr_fun (congr_fun h1 0) 0
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : M 1 0 * M 0 1 + M 1 1 * M 1 1 = 1 := by
      have := congr_fun (congr_fun h1 1) 1
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : M 0 0 * M 0 1 + M 0 1 * M 1 1 = 0 := by
      have := congr_fun (congr_fun h1 0) 1
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h10 : M 1 0 * M 0 0 + M 1 1 * M 1 0 = 0 := by
      have := congr_fun (congr_fun h1 1) 0
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using this
    have ha : M 0 0 * (M 0 0 + M 1 1) = 2 := by linear_combination h00 + hdet
    have hd : M 1 1 * (M 0 0 + M 1 1) = 2 := by linear_combination h11 + hdet
    have htr_ne : M 0 0 + M 1 1 ≠ 0 := fun hz => by simp [hz] at ha
    have hb0 : M 0 1 = 0 := by
      have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination h01
      exact (mul_eq_zero.mp this).resolve_right htr_ne
    have hc0 : M 1 0 = 0 := by
      have : M 1 0 * (M 0 0 + M 1 1) = 0 := by linear_combination h10
      exact (mul_eq_zero.mp this).resolve_right htr_ne
    have had : M 0 0 = M 1 1 := by
      have : (M 0 0 - M 1 1) * (M 0 0 + M 1 1) = 0 := by linear_combination ha - hd
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right htr_ne)
    have ha2 : M 0 0 ^ 2 = 1 := by linear_combination h00 - M 0 1 * hc0
    apply hne
    rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨M 0 0, ?_, ?_⟩
    · simp [Fintype.card_fin, ha2]
    · rw [Matrix.scalar_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, hb0, hc0, had]
  · rw [hX2] at hm1
    refine ⟨hm1, ?_⟩
    have h00 : M 0 0 * M 0 0 + M 0 1 * M 1 0 = -1 := by
      have := congr_fun (congr_fun hm1 0) 0
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : M 1 0 * M 0 1 + M 1 1 * M 1 1 = -1 := by
      have := congr_fun (congr_fun hm1 1) 1
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using this
    have hsq0 : (M 0 0 + M 1 1) ^ 2 = 0 := by linear_combination h00 + h11 + 2 * hdet
    exact sq_eq_zero_iff.mp hsq0

private lemma trace_eq_neg_one_of_cube_eq_one (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : B.det = 1) (hcub : B ^ 3 = 1) (hne1 : B ≠ 1) :
    B 0 0 + B 1 1 = -1 := by
  have hdet' : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact hdet
  set t : ℤ := B 0 0 + B 1 1
  have hB2 : B ^ 2 = t • B - 1 := by
    ext i j
    simp only [sq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, t]
    have hdet'' : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := hdet'
    ring_nf at hdet''
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> linarith
  have hB3 : (t + 1) • (1 : Matrix (Fin 2) (Fin 2) ℤ) = (t ^ 2 - 1) • B := by
    have h : (1 : Matrix (Fin 2) (Fin 2) ℤ) = (t ^ 2 - 1) • B - t • 1 := by
      calc (1 : Matrix (Fin 2) (Fin 2) ℤ)
          = B ^ 3 := hcub.symm
        _ = B ^ 2 * B := pow_succ B 2
        _ = (t • B - 1) * B := by rw [hB2]
        _ = t • B ^ 2 - B := by rw [sub_mul, smul_mul_assoc, one_mul, ← sq]
        _ = t • (t • B - 1) - B := by rw [hB2]
        _ = (t ^ 2 - 1) • B - t • 1 := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq]
          ring
    ext i j
    have := congr_fun (congr_fun h i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    linarith
  have e00 := congr_fun (congr_fun hB3 0) 0
  have e11 := congr_fun (congr_fun hB3 1) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at e00 e11
  have ht : (t + 1) ^ 2 * (t - 2) = 0 := by
    have htr : 2 * (t + 1) = (t ^ 2 - 1) * t := by
      change 2 * (t + 1) = (t ^ 2 - 1) * (B 0 0 + B 1 1)
      linarith
    linear_combination -htr
  rcases mul_eq_zero.mp ht with htp | ht2
  · have := sq_eq_zero_iff.mp htp
    linarith
  · exfalso
    have ht' : t = 2 := by linarith
    have h3 : (3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) = (3 : ℤ) • B := by
      simpa [ht'] using hB3
    apply hne1
    ext i j
    have hij := congr_fun (congr_fun h3 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    omega

end OMA.Proof_mo_20814

theorem OMA.solution : type_of% @OMA.S_mo_20814.main := by
  intro f hf
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ2 : σ ^ 2 = 1 := by ext i; fin_cases i <;> simp [σ, sq]
  have hσ_ne : σ ≠ 1 := by
    intro h
    have := Equiv.congr_fun h 0
    simp [σ] at this
  have hτ3 : τ ^ 3 = 1 := by ext i; fin_cases i <;> simp [τ, pow_succ] <;> decide
  have hτ_ne : τ ≠ 1 := by
    intro h
    have := Equiv.congr_fun h 0
    simp [τ] at this
    exact absurd this (by decide)
  have hστ2 : (σ * τ) ^ 2 = 1 := by ext i; fin_cases i <;> simp [σ, τ, sq]
  have hστ_ne : σ * τ ≠ 1 := by
    intro h
    have := Equiv.congr_fun h 1
    simp [σ, τ] at this
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (f σ)
  obtain ⟨B₀, hB₀⟩ := QuotientGroup.mk_surjective (f τ)
  have hA2 : (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) ^ 2 = 1 := by
    rw [hA, ← map_pow, hσ2, map_one]
  have hAne : (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) ≠ 1 := by
    rw [hA, ← map_one f]
    exact fun heq => hσ_ne (hf heq)
  have hB03 : (B₀ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) ^ 3 = 1 := by
    rw [hB₀, ← map_pow, hτ3, map_one]
  have hB0ne : (B₀ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) ≠ 1 := by
    rw [hB₀, ← map_one f]
    exact fun heq => hτ_ne (hf heq)
  have hAB2 : ((A * B₀ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) ^ 2 = 1 := by
    rw [QuotientGroup.mk_mul, hA, hB₀, ← map_mul, ← map_pow, hστ2, map_one]
  have hABne : ((A * B₀ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) ≠ 1 := by
    rw [QuotientGroup.mk_mul, hA, hB₀, ← map_mul, ← map_one f]
    exact fun heq => hστ_ne (hf heq)
  obtain ⟨_, hAtr⟩ := OMA.Proof_mo_20814.sq_eq_neg_one_of_order_two A hA2 hAne
  obtain ⟨_, hABtr⟩ := OMA.Proof_mo_20814.sq_eq_neg_one_of_order_two (A * B₀) hAB2 hABne
  have hB03_center : B₀ ^ 3 ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
    rwa [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  have hB0_coe3 : ((B₀ ^ 3 : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      (B₀ : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 :=
    Matrix.SpecialLinearGroup.coe_pow B₀ 3
  have hB_ex : ∃ B : Matrix (Fin 2) (Fin 2) ℤ,
      B.det = 1 ∧ B ^ 3 = 1 ∧ B ≠ 1 ∧
      ((A : Matrix (Fin 2) (Fin 2) ℤ) * B) 0 0 + ((A : Matrix (Fin 2) (Fin 2) ℤ) * B) 1 1 = 0 := by
    rcases OMA.Proof_mo_20814.center_eq_one_or_neg_one (B₀ ^ 3) hB03_center with h1 | hm1
    · rw [hB0_coe3] at h1
      refine ⟨(B₀ : Matrix (Fin 2) (Fin 2) ℤ), B₀.2, h1, ?_, ?_⟩
      · intro heq
        apply hB0ne
        rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
        refine ⟨1, one_pow _, ?_⟩
        ext i j
        have hij := congr_fun (congr_fun heq i) j
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> exact hij.symm
      · exact hABtr
    · rw [hB0_coe3] at hm1
      refine ⟨-(B₀ : Matrix (Fin 2) (Fin 2) ℤ), ?_, ?_, ?_, ?_⟩
      · rw [Matrix.det_fin_two]
        have hdet0 : (B₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (B₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
            (B₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (B₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
          rw [← Matrix.det_fin_two]
          exact B₀.2
        simp only [Matrix.neg_apply]
        linarith
      · calc (-(B₀ : Matrix (Fin 2) (Fin 2) ℤ)) ^ 3
            = -((B₀ : Matrix (Fin 2) (Fin 2) ℤ) ^ 3) := by
              ext i j
              simp only [pow_succ, pow_zero, one_mul, Matrix.mul_apply, Matrix.neg_apply,
                Fin.sum_univ_two]
              ring
          _ = -(-1 : Matrix (Fin 2) (Fin 2) ℤ) := by rw [hm1]
          _ = 1 := neg_neg _
      · intro heq
        apply hB0ne
        rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
        refine ⟨-1, ?_, ?_⟩
        · simp [Fintype.card_fin]
        · ext i j
          have hij := congr_fun (congr_fun heq i) j
          fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
      · rw [Matrix.mul_neg]
        have htr0 := hABtr
        rw [Matrix.SpecialLinearGroup.coe_mul] at htr0
        simp only [Matrix.neg_apply]
        linarith
  obtain ⟨B, hBdet, hB3, hBne, hABtr'⟩ := hB_ex
  have hBtr := OMA.Proof_mo_20814.trace_eq_neg_one_of_cube_eq_one B hBdet hB3 hBne
  set MA : Matrix (Fin 2) (Fin 2) ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ)
  set a : ℤ := MA 0 0
  set b : ℤ := MA 0 1
  set c : ℤ := MA 1 0
  set p : ℤ := B 0 0
  set q : ℤ := B 0 1
  set r : ℤ := B 1 0
  have hd : MA 1 1 = -a := by linarith
  have hs : B 1 1 = -1 - p := by linarith
  have hdetA : a * (-a) - b * c = 1 := by
    have := A.2
    rw [Matrix.det_fin_two] at this
    change a * MA 1 1 - b * c = 1 at this
    rwa [hd] at this
  have hdetB : p * (-1 - p) - q * r = 1 := by
    rw [Matrix.det_fin_two] at hBdet
    change p * B 1 1 - q * r = 1 at hBdet
    rwa [hs] at hBdet
  have htrAB : a * p + b * r + c * q + (-a) * (-1 - p) = 0 := by
    have hAB' : MA 0 0 * B 0 0 + MA 0 1 * B 1 0 + (MA 1 0 * B 0 1 + MA 1 1 * B 1 1) = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using hABtr'
    change a * p + b * r + (c * q + MA 1 1 * B 1 1) = 0 at hAB'
    rw [hd, hs] at hAB'
    linarith
  have hcontra : (b * r - c * q) ^ 2 + 3 * a ^ 2 + (2 * p + 1) ^ 2 + 3 = 0 := by
    linear_combination
      (-(2 * p + 1) ^ 2 - 3) * hdetA +
        4 * b * c * hdetB +
        (b * r + c * q - a * (2 * p + 1)) * htrAB
  nlinarith [sq_nonneg (b * r - c * q), sq_nonneg a, sq_nonneg (2 * p + 1)]
