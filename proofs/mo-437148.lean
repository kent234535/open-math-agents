import OMAStatements.S_mo_437148

namespace OMA.P_mo_437148

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open OMA.S_mo_437148

private lemma bernoulli_12_eq : bernoulli 12 = -691 / 2730 := by
  decide +kernel

private lemma E12_qExpansion_coeff_zero : (qExpansion 1 E12).coeff 0 = 1 := by
  simpa [E12] using EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 12) ⟨6, rfl⟩

private lemma E12_qExpansion_coeff_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (qExpansion 1 E12).coeff m =
      (65520 / 691 : ℂ) * (ArithmeticFunction.sigma 11 m : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 12) ⟨6, rfl⟩ m
  simp only [hm, ↓reduceIte, Nat.reduceSub, bernoulli_12_eq] at h
  change (qExpansion 1 E12).coeff m = _ at h
  rw [h]
  push_cast
  ring

private lemma E12_qExpansion_coeff_one : (qExpansion 1 E12).coeff 1 = 65520 / 691 := by
  rw [E12_qExpansion_coeff_ne_zero one_ne_zero]
  simp [ArithmeticFunction.sigma_one]

private lemma E4_qExpansion_coeff_zero : (qExpansion 1 E4).coeff 0 = 1 := by
  simpa [E4] using EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩

private lemma E4_qExpansion_coeff_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (qExpansion 1 E4).coeff m = 240 * (ArithmeticFunction.sigma 3 m : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ m
  simp only [hm, ↓reduceIte, Nat.reduceSub,
    show bernoulli 4 = -1 / 30 by decide +kernel] at h
  change (qExpansion 1 E4).coeff m = _ at h
  rw [h]
  push_cast
  ring

private lemma E6_qExpansion_coeff_zero : (qExpansion 1 E6).coeff 0 = 1 := by
  simpa [E6] using EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 6) ⟨3, rfl⟩

private lemma E6_qExpansion_coeff_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (qExpansion 1 E6).coeff m = -504 * (ArithmeticFunction.sigma 5 m : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ m
  simp only [hm, ↓reduceIte, Nat.reduceSub,
    show bernoulli 6 = 1 / 42 by decide +kernel] at h
  change (qExpansion 1 E6).coeff m = _ at h
  rw [h]
  push_cast
  ring

private lemma discriminant_qExpansion_coeff_zero :
    (qExpansion 1 CuspForm.discriminant).coeff 0 = 0 := by
  have h : ModularForm.IsCuspForm CuspForm.discriminant.toModularFormₗ :=
    CuspForm.isCuspForm_toModularFormₗ CuspForm.discriminant
  rw [ModularForm.isCuspForm_iff_coeffZero_eq_zero] at h
  simpa [CuspForm.toModularFormₗ_eq_coe] using h

private lemma cuspDiscriminant_coeff_one :
    (qExpansion 1 CuspForm.discriminant).coeff 1 = 1 := by
  simpa [CuspForm.coe_discriminant] using discriminant_qExpansion_coeff_one

private lemma qExpansion_sub_smul (f g : ModularForm 𝒮ℒ 12) (c : ℂ) :
    qExpansion 1 (f - c • g : ModularForm 𝒮ℒ 12) = qExpansion 1 f - c • qExpansion 1 g := by
  have hsub : (⇑(f - c • g) : ℍ → ℂ) = ⇑f - ⇑(c • g) := rfl
  have hsmul : (⇑(c • g) : ℍ → ℂ) = c • ⇑g := rfl
  rw [hsub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    hsmul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]

private lemma modularForm_12_decomp (f : ModularForm 𝒮ℒ 12) :
    f = (qExpansion 1 f).coeff 0 • E12 +
      ((qExpansion 1 f).coeff 1 - (65520 / 691 : ℂ) * (qExpansion 1 f).coeff 0) •
        CuspForm.discriminant.toModularFormₗ := by
  set c0 : ℂ := (qExpansion 1 f).coeff 0
  set g : ModularForm 𝒮ℒ 12 := f - c0 • E12
  have hg_q : qExpansion 1 g = qExpansion 1 f - c0 • qExpansion 1 E12 :=
    qExpansion_sub_smul f E12 c0
  have hg_cusp : ModularForm.IsCuspForm g := by
    rw [ModularForm.isCuspForm_iff_coeffZero_eq_zero]
    rw [hg_q, map_sub, PowerSeries.coeff_smul, E12_qExpansion_coeff_zero]
    simp [c0]
  obtain ⟨gC, hgC⟩ := hg_cusp
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve gC
  have hg_eq : g = c • CuspForm.discriminant.toModularFormₗ := by
    rw [← hgC, ← hc]
    rfl
  have hc_eq : c = (qExpansion 1 f).coeff 1 - (65520 / 691 : ℂ) * c0 := by
    have hq1 : qExpansion 1 g = c • qExpansion 1 CuspForm.discriminant := by
      rw [show (g : ℍ → ℂ) = c • (CuspForm.discriminant : ℍ → ℂ) from by
        ext z; exact congrArg (fun F : ModularForm 𝒮ℒ 12 => F z) hg_eq]
      exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant
    have h1 := congrArg (fun p : PowerSeries ℂ => p.coeff 1) (hg_q.symm.trans hq1)
    simp only [map_sub, PowerSeries.coeff_smul, smul_eq_mul, E12_qExpansion_coeff_one,
      cuspDiscriminant_coeff_one, mul_one] at h1
    linear_combination -h1
  rw [← hc_eq]
  have hsub : f - c0 • E12 = c • CuspForm.discriminant.toModularFormₗ := hg_eq
  exact eq_add_of_sub_eq' hsub

private lemma modularForm_12_decomp_apply (f : ModularForm 𝒮ℒ 12) (τ : ℍ) :
    f τ = (qExpansion 1 f).coeff 0 * E12 τ +
      ((qExpansion 1 f).coeff 1 - (65520 / 691 : ℂ) * (qExpansion 1 f).coeff 0) *
        CuspForm.discriminant τ := by
  have h := congrArg (fun F : ModularForm 𝒮ℒ 12 => F τ) (modularForm_12_decomp f)
  simpa [CuspForm.toModularFormₗ_apply, smul_eq_mul] using h

private noncomputable def leechForm : ModularForm 𝒮ℒ 12 :=
  E12 - ((65520 / 691 : ℂ) • CuspForm.discriminant.toModularFormₗ)

private lemma leechForm_qExpansion :
    qExpansion 1 leechForm =
      qExpansion 1 E12 - (65520 / 691 : ℂ) • qExpansion 1 CuspForm.discriminant := by
  simpa [leechForm, CuspForm.toModularFormₗ_eq_coe] using
    qExpansion_sub_smul E12 CuspForm.discriminant.toModularFormₗ (65520 / 691 : ℂ)

private lemma leechForm_coeff_zero : (qExpansion 1 leechForm).coeff 0 = 1 := by
  rw [leechForm_qExpansion, map_sub, PowerSeries.coeff_smul, E12_qExpansion_coeff_zero,
    discriminant_qExpansion_coeff_zero]
  simp

private lemma leechForm_coeff_one : (qExpansion 1 leechForm).coeff 1 = 0 := by
  rw [leechForm_qExpansion, map_sub, PowerSeries.coeff_smul, E12_qExpansion_coeff_one,
    cuspDiscriminant_coeff_one]
  simp

private lemma eq_leechForm_of_coeffs {Θ : ModularForm 𝒮ℒ 12}
    (h0 : (qExpansion 1 Θ).coeff 0 = 1) (h1 : (qExpansion 1 Θ).coeff 1 = 0) :
    Θ = leechForm := by
  ext τ
  rw [modularForm_12_decomp_apply Θ τ, h0, h1]
  change _ = E12 τ - (65520 / 691 : ℂ) * CuspForm.discriminant τ
  ring

private noncomputable def E4Cube : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E4.pow 3)

private lemma E4Cube_apply (τ : ℍ) : E4Cube τ = E4 τ ^ 3 := by
  simp only [E4Cube, coe_mcast, coe_pow, Pi.pow_apply]

private lemma E4Cube_qExpansion : qExpansion 1 E4Cube = (qExpansion 1 E4) ^ 3 := by
  simp only [E4Cube, coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private lemma coeff_mul_zero (p q : PowerSeries ℂ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide]
  simp

private lemma coeff_mul_one (p q : PowerSeries ℂ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
  simp

private lemma coeff_mul_two (p q : PowerSeries ℂ) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp
  ring

private lemma coeff_mul_three (p q : PowerSeries ℂ) :
    (p * q).coeff 3 =
      p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 +
        p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  rw [PowerSeries.coeff_mul,
    show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide]
  simp
  ring

private lemma E4Cube_coeff_zero : (qExpansion 1 E4Cube).coeff 0 = 1 := by
  rw [E4Cube_qExpansion, pow_three, coeff_mul_zero, coeff_mul_zero, E4_qExpansion_coeff_zero]
  norm_num

private lemma E4Cube_coeff_one : (qExpansion 1 E4Cube).coeff 1 = 720 := by
  have h1 : (qExpansion 1 E4).coeff 1 = 240 := by
    rw [E4_qExpansion_coeff_ne_zero one_ne_zero]
    simp [ArithmeticFunction.sigma_one]
  rw [E4Cube_qExpansion, pow_three, coeff_mul_one, coeff_mul_zero, coeff_mul_one,
    E4_qExpansion_coeff_zero, h1]
  norm_num

private lemma leechForm_eq_E4Cube_sub (τ : ℍ) :
    leechForm τ = E4 τ ^ 3 - 720 * CuspForm.discriminant τ := by
  have hE4 := modularForm_12_decomp_apply E4Cube τ
  rw [E4Cube_apply, E4Cube_coeff_zero, E4Cube_coeff_one] at hE4
  change E12 τ - (65520 / 691 : ℂ) * CuspForm.discriminant τ = _
  linear_combination -hE4

private lemma leechForm_eq_E4_E6 (τ : ℍ) :
    leechForm τ = (7 / 12 : ℂ) * E4 τ ^ 3 + (5 / 12 : ℂ) * E6 τ ^ 2 := by
  rw [leechForm_eq_E4Cube_sub τ]
  have hΔ : (CuspForm.discriminant τ : ℂ) = (E4 τ ^ 3 - E6 τ ^ 2) / 1728 := by
    simpa [E4, E6, CuspForm.coe_discriminant] using ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
  rw [hΔ]
  ring

private lemma discriminant_qExpansion_eq_E4_E6 :
    (1728 : ℂ) • qExpansion 1 CuspForm.discriminant =
      (qExpansion 1 E4) ^ 3 - (qExpansion 1 E6) ^ 2 := by
  set F : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E4.pow 3) - ModularForm.mcast (by decide) (E6.pow 2)
  have hF_eq : (1728 : ℂ) • (CuspForm.discriminant : ℍ → ℂ) = (F : ℍ → ℂ) := by
    ext τ
    change (1728 : ℂ) * ModularForm.discriminant τ = E4 τ ^ 3 - E6 τ ^ 2
    have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
    change ModularForm.discriminant τ = (E4 τ ^ 3 - E6 τ ^ 2) / 1728 at hΔ
    linear_combination 1728 * hΔ
  have hq : qExpansion 1 F = (qExpansion 1 E4) ^ 3 - (qExpansion 1 E6) ^ 2 := by
    simp only [F, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rw [← ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, hF_eq, hq]

private def sigma3Series : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (ArithmeticFunction.sigma 3 m : ℤ)

private def sigma5Series : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (ArithmeticFunction.sigma 5 m : ℤ)

private lemma E4_qExpansion_eq_map :
    qExpansion 1 E4 =
      PowerSeries.map (Int.castRingHom ℂ) (1 + PowerSeries.C (240 : ℤ) * sigma3Series) := by
  ext m
  rw [PowerSeries.coeff_map, map_add, PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
    rw [E4_qExpansion_coeff_zero]
    simp [sigma3Series]
  | succ n =>
    rw [E4_qExpansion_coeff_ne_zero (Nat.succ_ne_zero n)]
    simp [sigma3Series]

private lemma E6_qExpansion_eq_map :
    qExpansion 1 E6 =
      PowerSeries.map (Int.castRingHom ℂ) (1 - PowerSeries.C (504 : ℤ) * sigma5Series) := by
  ext m
  rw [PowerSeries.coeff_map, map_sub, PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
    rw [E6_qExpansion_coeff_zero]
    simp [sigma5Series]
  | succ n =>
    rw [E6_qExpansion_coeff_ne_zero (Nat.succ_ne_zero n)]
    simp [sigma5Series]

private lemma twelve_dvd_five_cube_add_seven_pow5 (d : ℤ) :
    (12 : ℤ) ∣ (5 * d ^ 3 + 7 * d ^ 5) := by
  have h4 : (4 : ℤ) ∣ (5 * d ^ 3 + 7 * d ^ 5) := by
    have hmod : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have hd : 4 ∣ d := Int.dvd_of_emod_eq_zero h
      obtain ⟨k, rfl⟩ := hd
      exact ⟨5 * 16 * k ^ 3 + 7 * 256 * k ^ 5, by ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, d = 4 * k + 1 := ⟨d / 4, by omega⟩
      rw [hk]
      exact ⟨80 * k ^ 3 + 60 * k ^ 2 + 15 * k + 1 +
        (1792 * k ^ 5 + 2240 * k ^ 4 + 1120 * k ^ 3 + 280 * k ^ 2 + 35 * k) + 2, by ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, d = 4 * k + 2 := ⟨d / 4, by omega⟩
      rw [hk]
      exact ⟨80 * k ^ 3 + 120 * k ^ 2 + 60 * k + 10 +
        (1792 * k ^ 5 + 4480 * k ^ 4 + 4480 * k ^ 3 + 2240 * k ^ 2 + 560 * k + 56), by ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, d = 4 * k + 3 := ⟨d / 4, by omega⟩
      rw [hk]
      exact ⟨80 * k ^ 3 + 180 * k ^ 2 + 135 * k + 33 +
        (1792 * k ^ 5 + 6720 * k ^ 4 + 10080 * k ^ 3 + 7560 * k ^ 2 + 2835 * k + 425) + 1, by ring⟩
  have h3 : (3 : ℤ) ∣ (5 * d ^ 3 + 7 * d ^ 5) := by
    have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with h | h | h
    · have hd : 3 ∣ d := Int.dvd_of_emod_eq_zero h
      obtain ⟨k, rfl⟩ := hd
      exact ⟨5 * 9 * k ^ 3 + 7 * 81 * k ^ 5, by ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, d = 3 * k + 1 := ⟨d / 3, by omega⟩
      rw [hk]
      exact ⟨45 * k ^ 3 + 45 * k ^ 2 + 15 * k +
        (567 * k ^ 5 + 945 * k ^ 4 + 630 * k ^ 3 + 210 * k ^ 2 + 35 * k) + 4, by ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, d = 3 * k + 2 := ⟨d / 3, by omega⟩
      rw [hk]
      exact ⟨45 * k ^ 3 + 90 * k ^ 2 + 60 * k +
        (567 * k ^ 5 + 1890 * k ^ 4 + 2520 * k ^ 3 + 1680 * k ^ 2 + 560 * k) + 88, by ring⟩
  have hcop : IsCoprime (4 : ℤ) 3 := by decide
  simpa using hcop.mul_dvd h4 h3

private lemma twelve_dvd_five_sigma3_add_seven_sigma5 (m : ℕ) :
    (12 : ℤ) ∣ (5 * (ArithmeticFunction.sigma 3 m : ℤ) +
      7 * (ArithmeticFunction.sigma 5 m : ℤ)) := by
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => twelve_dvd_five_cube_add_seven_pow5 (d : ℤ)

private lemma discriminant_coeff_int (m : ℕ) :
    ∃ t : ℤ, (qExpansion 1 CuspForm.discriminant).coeff m = t := by
  set A := sigma3Series
  set B := sigma5Series
  set P : PowerSeries ℤ :=
    (1 + PowerSeries.C (240 : ℤ) * A) ^ 3 - (1 - PowerSeries.C (504 : ℤ) * B) ^ 2
  have hP_decomp :
      P = PowerSeries.C (144 : ℤ) * (PowerSeries.C (5 : ℤ) * A + PowerSeries.C (7 : ℤ) * B) +
        PowerSeries.C (1728 : ℤ) *
          (PowerSeries.C (100 : ℤ) * A ^ 2 + PowerSeries.C (8000 : ℤ) * A ^ 3 -
            PowerSeries.C (147 : ℤ) * B ^ 2) := by
    have hc : ∀ (n : ℤ), PowerSeries.C n = (n : PowerSeries ℤ) := fun _ => by simp
    simp only [P, hc]
    ring
  have hdvd12 :
      (12 : ℤ) ∣ ((PowerSeries.C (5 : ℤ) * A + PowerSeries.C (7 : ℤ) * B).coeff m) := by
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    cases m with
    | zero =>
      simp [A, B, sigma3Series, sigma5Series]
    | succ n =>
      simp only [A, B, sigma3Series, sigma5Series, PowerSeries.coeff_mk, Nat.succ_ne_zero,
        ↓reduceIte]
      exact twelve_dvd_five_sigma3_add_seven_sigma5 (n + 1)
  have hdvd1728 : (1728 : ℤ) ∣ P.coeff m := by
    rw [hP_decomp, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    refine dvd_add ?_ (dvd_mul_right 1728 _)
    obtain ⟨q, hq⟩ := hdvd12
    exact ⟨q, by rw [hq]; ring⟩
  obtain ⟨t, ht⟩ := hdvd1728
  refine ⟨t, ?_⟩
  have hmap : PowerSeries.map (Int.castRingHom ℂ) P =
      (1728 : ℂ) • qExpansion 1 CuspForm.discriminant := by
    rw [discriminant_qExpansion_eq_E4_E6, E4_qExpansion_eq_map, E6_qExpansion_eq_map]
    simp only [P, map_sub, map_pow, A, B]
  have hm := congrArg (fun p : PowerSeries ℂ => p.coeff m) hmap
  rw [PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul, ht] at hm
  simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat] at hm
  linear_combination -hm / 1728

private lemma leechForm_coeff_int (m : ℕ) :
    ∃ r : ℤ, (qExpansion 1 leechForm).coeff m = r := by
  have hleech_eq : leechForm = E4Cube - (720 : ℂ) • CuspForm.discriminant.toModularFormₗ := by
    ext τ
    simpa [E4Cube_apply, CuspForm.toModularFormₗ_apply] using leechForm_eq_E4Cube_sub τ
  have hq : qExpansion 1 leechForm =
      (qExpansion 1 E4) ^ 3 - (720 : ℂ) • qExpansion 1 CuspForm.discriminant := by
    rw [hleech_eq, qExpansion_sub_smul, E4Cube_qExpansion]
    rfl
  obtain ⟨t, ht⟩ := discriminant_coeff_int m
  have hE4_3 : (qExpansion 1 E4) ^ 3 =
      PowerSeries.map (Int.castRingHom ℂ)
        ((1 + PowerSeries.C (240 : ℤ) * sigma3Series) ^ 3) := by
    rw [E4_qExpansion_eq_map, map_pow]
  refine ⟨(((1 + PowerSeries.C (240 : ℤ) * sigma3Series) ^ 3).coeff m) - 720 * t, ?_⟩
  rw [hq, map_sub, hE4_3, PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul, ht]
  simp only [eq_intCast]
  push_cast
  ring

private lemma leechForm_coeff_formula {m : ℕ} (hm : m ≠ 0) :
    (qExpansion 1 leechForm).coeff m =
      (65520 / 691 : ℂ) *
        ((ArithmeticFunction.sigma 11 m : ℂ) - (qExpansion 1 CuspForm.discriminant).coeff m) := by
  rw [leechForm_qExpansion, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
    E12_qExpansion_coeff_ne_zero hm]
  ring

private lemma ramanujan_congruence_691 {m : ℕ} (hm : m ≠ 0) :
    ∃ r t : ℤ,
      (qExpansion 1 leechForm).coeff m = r ∧
      (qExpansion 1 CuspForm.discriminant).coeff m = t ∧
      (691 : ℤ) ∣ ((ArithmeticFunction.sigma 11 m : ℤ) - t) := by
  obtain ⟨r, hr⟩ := leechForm_coeff_int m
  obtain ⟨t, ht⟩ := discriminant_coeff_int m
  refine ⟨r, t, hr, ht, ?_⟩
  have hf := leechForm_coeff_formula hm
  rw [hr, ht] at hf
  have h691C : (691 : ℂ) * (r : ℂ) =
      (65520 : ℂ) * ((ArithmeticFunction.sigma 11 m : ℂ) - (t : ℂ)) := by
    linear_combination 691 * hf
  have h691Z : (691 : ℤ) * r =
      65520 * ((ArithmeticFunction.sigma 11 m : ℤ) - t) := by
    exact_mod_cast h691C
  have hdvd : (691 : ℤ) ∣ 65520 * ((ArithmeticFunction.sigma 11 m : ℤ) - t) :=
    ⟨r, h691Z.symm⟩
  have hcop : IsCoprime (691 : ℤ) 65520 := by decide
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma sigma3_val_1 : ArithmeticFunction.sigma 3 1 = 1 := by decide
private lemma sigma3_val_2 : ArithmeticFunction.sigma 3 2 = 9 := by decide
private lemma sigma3_val_3 : ArithmeticFunction.sigma 3 3 = 28 := by decide
private lemma sigma5_val_1 : ArithmeticFunction.sigma 5 1 = 1 := by decide
private lemma sigma5_val_2 : ArithmeticFunction.sigma 5 2 = 33 := by decide
private lemma sigma5_val_3 : ArithmeticFunction.sigma 5 3 = 244 := by decide
private lemma sigma11_val_2 : ArithmeticFunction.sigma 11 2 = 2049 := by decide
private lemma sigma11_val_3 : ArithmeticFunction.sigma 11 3 = 177148 := by decide

private lemma E4_coeff_1 : (qExpansion 1 E4).coeff 1 = 240 := by
  rw [E4_qExpansion_coeff_ne_zero one_ne_zero, sigma3_val_1]; norm_num

private lemma E4_coeff_2 : (qExpansion 1 E4).coeff 2 = 2160 := by
  rw [E4_qExpansion_coeff_ne_zero (by decide), sigma3_val_2]; norm_num

private lemma E4_coeff_3 : (qExpansion 1 E4).coeff 3 = 6720 := by
  rw [E4_qExpansion_coeff_ne_zero (by decide), sigma3_val_3]; norm_num

private lemma E6_coeff_1 : (qExpansion 1 E6).coeff 1 = -504 := by
  rw [E6_qExpansion_coeff_ne_zero one_ne_zero, sigma5_val_1]; norm_num

private lemma E6_coeff_2 : (qExpansion 1 E6).coeff 2 = -16632 := by
  rw [E6_qExpansion_coeff_ne_zero (by decide), sigma5_val_2]; norm_num

private lemma E6_coeff_3 : (qExpansion 1 E6).coeff 3 = -122976 := by
  rw [E6_qExpansion_coeff_ne_zero (by decide), sigma5_val_3]; norm_num

private lemma discriminant_coeff_2 : (qExpansion 1 CuspForm.discriminant).coeff 2 = -24 := by
  have h := congrArg (fun p : PowerSeries ℂ => p.coeff 2) discriminant_qExpansion_eq_E4_E6
  rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub, pow_three, pow_two,
    coeff_mul_two, coeff_mul_two, coeff_mul_one, coeff_mul_zero, coeff_mul_two,
    E4_qExpansion_coeff_zero, E4_coeff_1, E4_coeff_2,
    E6_qExpansion_coeff_zero, E6_coeff_1, E6_coeff_2] at h
  linear_combination h / 1728

private lemma discriminant_coeff_3 : (qExpansion 1 CuspForm.discriminant).coeff 3 = 252 := by
  have h := congrArg (fun p : PowerSeries ℂ => p.coeff 3) discriminant_qExpansion_eq_E4_E6
  rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub, pow_three, pow_two,
    coeff_mul_three, coeff_mul_three, coeff_mul_two, coeff_mul_one, coeff_mul_zero,
    coeff_mul_three,
    E4_qExpansion_coeff_zero, E4_coeff_1, E4_coeff_2, E4_coeff_3,
    E6_qExpansion_coeff_zero, E6_coeff_1, E6_coeff_2, E6_coeff_3] at h
  linear_combination h / 1728

private lemma leechForm_coeff_2 : (qExpansion 1 leechForm).coeff 2 = 196560 := by
  rw [leechForm_coeff_formula (by decide), sigma11_val_2, discriminant_coeff_2]
  norm_num

private lemma leechForm_coeff_3 : (qExpansion 1 leechForm).coeff 3 = 16773120 := by
  rw [leechForm_coeff_formula (by decide), sigma11_val_3, discriminant_coeff_3]
  norm_num

private theorem main_proof : type_of% @OMA.S_mo_437148.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨E12_qExpansion_coeff_zero, fun m hm => E12_qExpansion_coeff_ne_zero hm⟩
  · exact fun f τ => modularForm_12_decomp_apply f τ
  · refine ⟨⟨leechForm, ⟨leechForm_coeff_zero, leechForm_coeff_one⟩,
      fun Θ ⟨h0, h1⟩ => eq_leechForm_of_coeffs h0 h1⟩, ?_⟩
    intro Θ h0 h1 τ
    have hΘ : Θ = leechForm := eq_leechForm_of_coeffs h0 h1
    subst hΘ
    have hΔ_coe : (CuspForm.discriminant τ : ℂ) = ModularForm.discriminant τ := rfl
    have hΔ_eta : (CuspForm.discriminant τ : ℂ) = (ModularForm.eta τ) ^ 24 := rfl
    have hΔ_prod : (CuspForm.discriminant τ : ℂ) =
        Function.Periodic.qParam 1 τ * ∏' n : ℕ, (1 - ModularForm.eta_q n τ) ^ 24 :=
      ModularForm.discriminant_eq_q_prod τ
    have hleech_def : leechForm τ = E12 τ - (65520 / 691 : ℂ) * CuspForm.discriminant τ := rfl
    have h2pi_ne : ((2 * Real.pi : ℂ) ^ 12) ≠ 0 := by
      refine pow_ne_zero 12 ?_
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    refine ⟨hleech_def, leechForm_eq_E4Cube_sub τ, leechForm_eq_E4_E6 τ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hleech_def, hΔ_eta]
      ring
    · rw [hleech_def, hΔ_prod]
      ring
    · rfl
    · rw [deltaTao, ← hΔ_coe, hleech_def]
      field_simp [h2pi_ne]
    · intro heq
      rw [hleech_def] at heq
      have hzero : (65520 / 691 : ℂ) * ModularForm.discriminant τ = 0 := by
        rw [← hΔ_coe]
        linear_combination -heq
      have hcoef : (65520 / 691 : ℂ) ≠ 0 := by norm_num
      exact ModularForm.discriminant_ne_zero τ ((mul_eq_zero.mp hzero).resolve_left hcoef)
  · refine ⟨discriminant_coeff_int, ?_⟩
    intro Θ h0 h1 m hm
    have hΘ : Θ = leechForm := eq_leechForm_of_coeffs h0 h1
    subst hΘ
    exact ⟨leechForm_coeff_formula hm, ramanujan_congruence_691 hm⟩
  · refine ⟨⟨cuspDiscriminant_coeff_one, discriminant_coeff_2, discriminant_coeff_3⟩, ?_⟩
    intro Θ h0 h1
    have hΘ : Θ = leechForm := eq_leechForm_of_coeffs h0 h1
    subst hΘ
    exact ⟨leechForm_coeff_2, leechForm_coeff_3⟩

end OMA.P_mo_437148

theorem OMA.solution : type_of% @OMA.S_mo_437148.main :=
  OMA.P_mo_437148.main_proof
