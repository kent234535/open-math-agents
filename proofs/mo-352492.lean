import OMAStatements.S_mo_352492
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Proof of MathOverflow 352492: Lattices of Minimal Covolume in SL₂(ℝ) × SL₂(ℝ)
-/

namespace OMA.S_mo_352492

private lemma emb1_mul_emb2 (x : O5) :
    emb1 x * emb2 x = ((x.re ^ 2 + x.re * x.im - x.im ^ 2 : ℤ) : ℝ) := by
  change ((x.re : ℝ) + (x.im : ℝ) * ((1 + Real.sqrt 5) / 2)) *
      ((x.re : ℝ) + (x.im : ℝ) * ((1 - Real.sqrt 5) / 2)) = _
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination -(x.im : ℝ) ^ 2 / 4 * hsq

private lemma sq_eq_five_mul_sq_nat (k : ℕ) : ∀ m : ℕ, m ^ 2 = 5 * k ^ 2 → k = 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro m hm
    by_contra hk
    have h5prime : Nat.Prime 5 := by decide
    have h5m2 : 5 ∣ m ^ 2 := ⟨k ^ 2, hm⟩
    have h5m : 5 ∣ m := h5prime.dvd_of_dvd_pow h5m2
    rcases h5m with ⟨m', rfl⟩
    have hk2 : k ^ 2 = 5 * m' ^ 2 := by linarith
    have h5k : 5 ∣ k := h5prime.dvd_of_dvd_pow ⟨m' ^ 2, hk2⟩
    rcases h5k with ⟨k', rfl⟩
    have hm'2 : m' ^ 2 = 5 * k' ^ 2 := by linarith
    have hk'pos : 0 < k' := by
      by_contra h0
      have hk'0 : k' = 0 := Nat.eq_zero_of_not_pos h0
      exact hk (by simp [hk'0])
    have hk'lt : k' < 5 * k' := by linarith
    exact (Nat.ne_of_gt hk'pos) (ih k' hk'lt m' hm'2)

private lemma norm_O5_eq_zero (x : O5) (h : x.re ^ 2 + x.re * x.im - x.im ^ 2 = 0) : x = 0 := by
  have hsq : (2 * x.re + x.im) ^ 2 = 5 * x.im ^ 2 := by linarith
  have hnat : (2 * x.re + x.im).natAbs ^ 2 = 5 * x.im.natAbs ^ 2 := by
    zify
    simpa [sq_abs] using hsq
  have him0 : x.im.natAbs = 0 := sq_eq_five_mul_sq_nat x.im.natAbs (2 * x.re + x.im).natAbs hnat
  have him : x.im = 0 := Int.natAbs_eq_zero.mp him0
  rw [him] at h
  have hre2 : x.re ^ 2 = 0 := by linarith
  have hre : x.re = 0 := sq_eq_zero_iff.mp hre2
  ext
  · exact hre
  · exact him

private lemma emb1_eq_zero_iff (x : O5) : emb1 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hprod : ((x.re ^ 2 + x.re * x.im - x.im ^ 2 : ℤ) : ℝ) = 0 := by
      rw [← emb1_mul_emb2 x, h, zero_mul]
    exact norm_O5_eq_zero x (Int.cast_eq_zero.mp hprod)
  · rintro rfl
    exact map_zero emb1

private lemma emb1_injective : Function.Injective emb1 := by
  intro x y h
  have hsub : emb1 (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp ((emb1_eq_zero_iff (x - y)).mp hsub)

private lemma hilbertModularEmb_injective : Function.Injective hilbertModularEmb := by
  intro A B h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have h1 := congr_arg (fun p => p.1.1 i j) h
  exact emb1_injective h1

private lemma hilbertModularEmb_discrete (A : Matrix.SpecialLinearGroup (Fin 2) O5)
    (h1 : ∀ i j : Fin 2, |(hilbertModularEmb A).1.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1)
    (h2 : ∀ i j : Fin 2, |(hilbertModularEmb A).2.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1) :
    A = 1 := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have hdiff : ∀ x : O5, |emb1 x| < 1 → |emb2 x| < 1 → x = 0 := by
    intro x hx1 hx2
    have hprod : |((x.re ^ 2 + x.re * x.im - x.im ^ 2 : ℤ) : ℝ)| < 1 := by
      rw [← emb1_mul_emb2 x, abs_mul]
      have hnonneg : 0 ≤ |emb2 x| := abs_nonneg _
      nlinarith
    have hint : |x.re ^ 2 + x.re * x.im - x.im ^ 2| < 1 := by
      exact_mod_cast hprod
    have hzero : x.re ^ 2 + x.re * x.im - x.im ^ 2 = 0 := by
      rw [abs_lt] at hint
      linarith
    exact norm_O5_eq_zero x hzero
  have he1 : emb1 (A.1 i j - (1 : Matrix (Fin 2) (Fin 2) O5) i j) =
      (hilbertModularEmb A).1.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    rw [map_sub]
    change emb1 (A.1 i j) - emb1 ((1 : Matrix (Fin 2) (Fin 2) O5) i j) =
      emb1 (A.1 i j) - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have he2 : emb2 (A.1 i j - (1 : Matrix (Fin 2) (Fin 2) O5) i j) =
      (hilbertModularEmb A).2.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    rw [map_sub]
    change emb2 (A.1 i j) - emb2 ((1 : Matrix (Fin 2) (Fin 2) O5) i j) =
      emb2 (A.1 i j) - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hsub0 : A.1 i j - (1 : Matrix (Fin 2) (Fin 2) O5) i j = 0 :=
    hdiff _ (he1 ▸ h1 i j) (he2 ▸ h2 i j)
  exact sub_eq_zero.mp hsub0

private lemma hilbertModularEmb_irreducible (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) O5,
      A ≠ 1 ∧ ∀ i j : Fin 2,
        |(hilbertModularEmb A).1.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < ε := by
  let u : O5 := ⟨-1, 1⟩
  have hu1 : emb1 u = (Real.sqrt 5 - 1) / 2 := by
    change ((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * ((1 + Real.sqrt 5) / 2) = _
    push_cast
    ring
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt5_lt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hu_pos : 0 < emb1 u := by rw [hu1]; linarith
  have hu_lt : emb1 u < 1 := by rw [hu1]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hu_lt
  let M : Matrix (Fin 2) (Fin 2) O5 := ![![1, u ^ k], ![0, 1]]
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [M]
  refine ⟨⟨M, hdet⟩, ?_, ?_⟩
  · intro h1
    have h01 : (⟨M, hdet⟩ : Matrix.SpecialLinearGroup (Fin 2) O5).1 0 1 = 0 := by
      rw [h1]
      simp
    have h01' : u ^ k = 0 := by simpa [M] using h01
    have hpow_pos : 0 < emb1 (u ^ k) := by
      rw [map_pow]
      exact pow_pos hu_pos k
    rw [h01', map_zero] at hpow_pos
    exact lt_irrefl 0 hpow_pos
  · intro i j
    change |emb1 (M i j) - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < ε
    fin_cases i <;> fin_cases j
    · simp [M]; exact hε
    · have he : emb1 (M 0 1) - (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = emb1 u ^ k := by
        simp [M]
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
        he, abs_of_pos (pow_pos hu_pos k)]
      exact hk
    · simp [M]; exact hε
    · simp [M]; exact hε

private lemma hilbertModularEmb_nonuniform :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) O5,
      A ≠ 1 ∧
      ((hilbertModularEmb A).1.1 - 1) ^ 2 = 0 ∧
      ((hilbertModularEmb A).2.1 - 1) ^ 2 = 0 := by
  let M : Matrix (Fin 2) (Fin 2) O5 := ![![1, 1], ![0, 1]]
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [M]
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hnilp : N ^ 2 = 0 := by
    apply Matrix.ext
    intro i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [N]
  refine ⟨⟨M, hdet⟩, ?_, ?_, ?_⟩
  · intro h1
    have h01 : (⟨M, hdet⟩ : Matrix.SpecialLinearGroup (Fin 2) O5).1 0 1 = 0 := by
      rw [h1]
      simp
    change M 0 1 = 0 at h01
    simp [M] at h01
  · have h1 : (hilbertModularEmb ⟨M, hdet⟩).1.1 - 1 = N := by
      apply Matrix.ext
      intro i j
      change emb1 (M i j) - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = N i j
      fin_cases i <;> fin_cases j <;> simp [M, N]
    rw [h1, hnilp]
  · have h2 : (hilbertModularEmb ⟨M, hdet⟩).2.1 - 1 = N := by
      apply Matrix.ext
      intro i j
      change emb2 (M i j) - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = N i j
      fin_cases i <;> fin_cases j <;> simp [M, N]
    rw [h2, hnilp]

private lemma prasadEPVol_Q5 :
    prasadEPVol 2 5 (2 * Real.pi ^ 4 / (75 * Real.sqrt 5)) 1 = 1 / 15 := by
  unfold prasadEPVol
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hpi, hs5]
  ring

private lemma prasadEPVol_k725 :
    prasadEPVol 4 725 (2 / 15 * (2 * Real.pi ^ 2) ^ 4 / (725 * Real.sqrt 725)) 1 / 4 = 1 / 15 := by
  unfold prasadEPVol
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs725 : Real.sqrt 725 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hpi, hs725]
  ring

private lemma prasadEPVol_strict_min (D ζ₂ prodRam : ℝ)
    (hD : 8 ≤ D) (hζ : 1 ≤ ζ₂) (hP : 1 ≤ prodRam) :
    1 / 15 < prasadEPVol 2 D ζ₂ prodRam := by
  unfold prasadEPVol
  have hDpos : 0 < D := by linarith
  have hsqrt8 : (28 / 10 : ℝ) < Real.sqrt 8 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrtD : (28 / 10 : ℝ) < Real.sqrt D :=
    lt_of_lt_of_le hsqrt8 (Real.sqrt_le_sqrt hD)
  have hnum : (224 / 10 : ℝ) < D * Real.sqrt D := by nlinarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hden_pos : 0 < (2 * Real.pi ^ 2) ^ 2 := by positivity
  have hden_lt : (2 * Real.pi ^ 2) ^ 2 < 400 := by
    have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
    nlinarith
  have hbase : 1 / 15 < 2 * (D * Real.sqrt D) / (2 * Real.pi ^ 2) ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    nlinarith
  have hbase_pos : 0 < 2 * (D * Real.sqrt D) / (2 * Real.pi ^ 2) ^ 2 := by
    linarith
  have hstep1 : 2 * (D * Real.sqrt D) / (2 * Real.pi ^ 2) ^ 2 ≤
      2 * (D * Real.sqrt D) * ζ₂ / (2 * Real.pi ^ 2) ^ 2 := by
    rw [mul_div_right_comm (2 * (D * Real.sqrt D)) ζ₂]
    exact le_mul_of_one_le_right hbase_pos.le hζ
  have hstep2 : 2 * (D * Real.sqrt D) * ζ₂ / (2 * Real.pi ^ 2) ^ 2 ≤
      2 * (D * Real.sqrt D) * ζ₂ / (2 * Real.pi ^ 2) ^ 2 * prodRam :=
    le_mul_of_one_le_right (le_trans hbase_pos.le hstep1) hP
  linarith

end OMA.S_mo_352492

theorem OMA.solution : type_of% @OMA.S_mo_352492.main :=
  ⟨OMA.S_mo_352492.hilbertModularEmb_injective,
    OMA.S_mo_352492.hilbertModularEmb_discrete,
    OMA.S_mo_352492.hilbertModularEmb_irreducible,
    OMA.S_mo_352492.hilbertModularEmb_nonuniform,
    OMA.S_mo_352492.prasadEPVol_Q5,
    OMA.S_mo_352492.prasadEPVol_k725,
    OMA.S_mo_352492.prasadEPVol_strict_min⟩
