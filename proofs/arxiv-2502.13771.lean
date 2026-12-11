import OMAStatements.S_arxiv_2502_13771

open OMA.S_arxiv_2502_13771

namespace OMA.P_arxiv_2502_13771

-- ============================================================================
-- Section 0: Shared Finite-Sum Derivative & Differential Grönwall Lemmas
-- ============================================================================

private theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    (f f' : ι → ℝ → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, f' i t) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    have ha' : HasDerivAt (f a) (f' a t) t := h a (Finset.mem_insert_self a s)
    have hs' : HasDerivAt (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, f' i t) t :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have heq : (fun τ => ∑ i ∈ insert a s, f i τ) = (fun τ => f a τ + ∑ i ∈ s, f i τ) := by
      ext τ
      exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact ha'.fun_add hs'

private theorem gronwall_le (g g' : ℝ → ℝ) (α : ℝ)
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hle : ∀ t : ℝ, 0 ≤ t → g' t ≤ α * g t) :
    ∀ t : ℝ, 0 ≤ t → g t ≤ Real.exp (α * t) * g 0 := by
  let h : ℝ → ℝ := fun t => Real.exp (-α * t) * g t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (Real.exp (-α * t) * (g' t - α * g t)) t := by
    intro t
    have hexp : HasDerivAt (fun τ => Real.exp (-α * τ)) (Real.exp (-α * t) * (-α)) t := by
      have hlin : HasDerivAt (fun τ => -α * τ) (-α) t := by
        simpa using (hasDerivAt_id t).const_mul (-α)
      simpa using hlin.exp
    have hmul := hexp.fun_mul (hd t)
    exact hmul.congr_deriv (by ring)
  have hcont : ContinuousOn h (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
  have hdiff : DifferentiableOn ℝ h (interior (Set.Ici (0 : ℝ))) := fun t _ =>
    (hh_deriv t).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)), deriv h t ≤ 0 := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    rw [(hh_deriv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr (hle t ht0))
  have hanti : AntitoneOn h (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff hnonpos
  intro t ht
  have hle0 : h t ≤ h 0 := hanti (le_refl (0 : ℝ)) ht ht
  have h0_val : h 0 = g 0 := by simp [h]
  rw [h0_val] at hle0
  have hmul_pos := mul_le_mul_of_nonneg_left hle0 (le_of_lt (Real.exp_pos (α * t)))
  have hcancel : Real.exp (α * t) * h t = g t := by
    simp only [h, ← mul_assoc, ← Real.exp_add]
    have hzero : α * t + -α * t = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul_pos

-- ============================================================================
-- Section 1: Part 1 — Spectral Fractional Laplacian (-Δ)_Sp^s
-- ============================================================================

private theorem part1_spec_frac_lap (M : ℕ) (lam u v : Fin M → ℝ) (s s₁ s₂ lamMin : ℝ)
    (hlam : ∀ k, 0 < lam k)
    (hlamMin : 0 < lamMin) (hle : ∀ k, lamMin ≤ lam k)
    (hs0 : 0 < s) (_hs1 : s < 1) :
    modeDot (specFracLap lam s u) v = modeDot u (specFracLap lam s v) ∧
    specFracLap lam s₁ (specFracLap lam s₂ u) = specFracLap lam (s₁ + s₂) u ∧
    lamMin ^ s * modeNormSq u ≤ fracEnergy lam s u := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [modeDot, specFracLap]
    refine Finset.sum_congr rfl fun k _ => by ring
  · funext k
    simp only [specFracLap, ← mul_assoc, ← Real.rpow_add (hlam k)]
  · simp only [fracEnergy, modeNormSq, modeDot, specFracLap, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hrpow : lamMin ^ s ≤ (lam k) ^ s :=
      Real.rpow_le_rpow (le_of_lt hlamMin) (hle k) (le_of_lt hs0)
    have hsq : 0 ≤ u k * u k := mul_self_nonneg (u k)
    have hmul := mul_le_mul_of_nonneg_right hrpow hsq
    linarith

-- ============================================================================
-- Section 2: Part 2 — Fractional Heat Semigroup & Exponential L² Decay
-- ============================================================================

private theorem part2_frac_heat_semigroup (M : ℕ) (lam u₀ : Fin M → ℝ) (d s lamMin : ℝ)
    (hd : 0 < d) (hs0 : 0 < s) (_hs1 : s < 1)
    (hlamMin : 0 < lamMin) (hle : ∀ k, lamMin ≤ lam k) :
    (∀ (k : Fin M) (t : ℝ),
      HasDerivAt (fun τ => fracHeatSemigroup lam d s τ u₀ k)
        (-d * specFracLap lam s (fracHeatSemigroup lam d s t u₀) k) t) ∧
    (∀ t : ℝ,
      HasDerivAt (fun τ => (1 / 2 : ℝ) * modeNormSq (fracHeatSemigroup lam d s τ u₀))
        (-d * fracEnergy lam s (fracHeatSemigroup lam d s t u₀)) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      modeNormSq (fracHeatSemigroup lam d s t u₀) ≤
        Real.exp (-2 * d * lamMin ^ s * t) * modeNormSq u₀) := by
  have hmode : ∀ (k : Fin M) (t : ℝ),
      HasDerivAt (fun τ => fracHeatSemigroup lam d s τ u₀ k)
        (-d * specFracLap lam s (fracHeatSemigroup lam d s t u₀) k) t := by
    intro k t
    have hlin : HasDerivAt (fun τ => -d * (lam k) ^ s * τ) (-d * (lam k) ^ s) t := by
      simpa using (hasDerivAt_id t).const_mul (-d * (lam k) ^ s)
    have hexp : HasDerivAt (fun τ => Real.exp (-d * (lam k) ^ s * τ))
        (Real.exp (-d * (lam k) ^ s * t) * (-d * (lam k) ^ s)) t := hlin.exp
    have hmul := hexp.mul_const (u₀ k)
    refine hmul.congr_deriv ?_
    simp only [specFracLap, fracHeatSemigroup]
    ring
  refine ⟨hmode, ?_, ?_⟩
  · intro t
    have hsum : HasDerivAt
        (fun τ => ∑ k : Fin M, fracHeatSemigroup lam d s τ u₀ k * fracHeatSemigroup lam d s τ u₀ k)
        (∑ k : Fin M,
          ((-d * specFracLap lam s (fracHeatSemigroup lam d s t u₀) k) *
            fracHeatSemigroup lam d s t u₀ k +
          fracHeatSemigroup lam d s t u₀ k *
            (-d * specFracLap lam s (fracHeatSemigroup lam d s t u₀) k))) t := by
      refine hasDerivAt_finset_sum Finset.univ
        (fun k τ => fracHeatSemigroup lam d s τ u₀ k * fracHeatSemigroup lam d s τ u₀ k)
        (fun k τ => (-d * specFracLap lam s (fracHeatSemigroup lam d s τ u₀) k) *
            fracHeatSemigroup lam d s τ u₀ k +
          fracHeatSemigroup lam d s τ u₀ k *
            (-d * specFracLap lam s (fracHeatSemigroup lam d s τ u₀) k)) t ?_
      intro k _
      exact (hmode k t).fun_mul (hmode k t)
    have hhalf := hsum.const_mul (1 / 2 : ℝ)
    refine hhalf.congr_deriv ?_
    simp only [fracEnergy, modeDot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · intro t ht
    simp only [modeNormSq, modeDot, fracHeatSemigroup, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hrpow : lamMin ^ s ≤ (lam k) ^ s :=
      Real.rpow_le_rpow (le_of_lt hlamMin) (hle k) (le_of_lt hs0)
    have hexp_le : Real.exp (-2 * d * (lam k) ^ s * t) ≤ Real.exp (-2 * d * lamMin ^ s * t) := by
      apply Real.exp_le_exp.mpr
      have hdt : 0 ≤ 2 * d * t := by positivity
      have hmul := mul_le_mul_of_nonneg_left hrpow hdt
      linarith
    have hsq : 0 ≤ u₀ k * u₀ k := mul_self_nonneg (u₀ k)
    have hrew : Real.exp (-d * (lam k) ^ s * t) * u₀ k * (Real.exp (-d * (lam k) ^ s * t) * u₀ k) =
        Real.exp (-2 * d * (lam k) ^ s * t) * (u₀ k * u₀ k) := by
      have h2 : -d * (lam k) ^ s * t + -d * (lam k) ^ s * t = -2 * d * (lam k) ^ s * t := by ring
      calc Real.exp (-d * (lam k) ^ s * t) * u₀ k * (Real.exp (-d * (lam k) ^ s * t) * u₀ k)
          = (Real.exp (-d * (lam k) ^ s * t) * Real.exp (-d * (lam k) ^ s * t)) * (u₀ k * u₀ k) := by
            ring
        _ = Real.exp (-2 * d * (lam k) ^ s * t) * (u₀ k * u₀ k) := by
            rw [← Real.exp_add, h2]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hexp_le hsq

-- ============================================================================
-- Section 3: Part 3 — Multi-Species Weighted Total Mass Control
-- ============================================================================

private theorem part3_mass_control (m : ℕ) (a : Fin m → ℝ) (mass mass' : Fin m → ℝ → ℝ)
    (K₁ K₂ : ℝ)
    (hderiv : ∀ (i : Fin m) (t : ℝ), HasDerivAt (mass i) (mass' i t) t)
    (hineq : ∀ t : ℝ, 0 ≤ t →
      ∑ i : Fin m, a i * mass' i t ≤ K₁ * weightedMass a mass t + K₂) :
    (K₁ = 0 → K₂ = 0 →
      ∀ t : ℝ, 0 ≤ t → weightedMass a mass t ≤ weightedMass a mass 0) ∧
    (0 < K₁ →
      ∀ t : ℝ, 0 ≤ t →
        weightedMass a mass t ≤
          Real.exp (K₁ * t) * weightedMass a mass 0 +
            (K₂ / K₁) * (Real.exp (K₁ * t) - 1)) := by
  have hW_deriv : ∀ t : ℝ, HasDerivAt (weightedMass a mass) (∑ i : Fin m, a i * mass' i t) t := by
    intro t
    exact hasDerivAt_finset_sum Finset.univ
      (fun i τ => a i * mass i τ) (fun i τ => a i * mass' i τ) t
      fun i _ => (hderiv i t).const_mul (a i)
  constructor
  · intro hK1 hK2 t ht
    have hgr := gronwall_le (weightedMass a mass) (fun τ => ∑ i : Fin m, a i * mass' i τ) 0
      hW_deriv (fun τ hτ => by simpa [hK1, hK2] using hineq τ hτ) t ht
    simpa using hgr
  · intro hK1 t ht
    have hK1_ne : K₁ ≠ 0 := ne_of_gt hK1
    let g : ℝ → ℝ := fun τ => weightedMass a mass τ + K₂ / K₁
    have hg_deriv : ∀ τ : ℝ, HasDerivAt g (∑ i : Fin m, a i * mass' i τ) τ := fun τ =>
      (hW_deriv τ).add_const (K₂ / K₁)
    have hg_ineq : ∀ τ : ℝ, 0 ≤ τ → ∑ i : Fin m, a i * mass' i τ ≤ K₁ * g τ := by
      intro τ hτ
      have h1 := hineq τ hτ
      have h2 : K₁ * g τ = K₁ * weightedMass a mass τ + K₂ := by
        simp only [g]
        field_simp [hK1_ne]
      linarith
    have hgr := gronwall_le g (fun τ => ∑ i : Fin m, a i * mass' i τ) K₁ hg_deriv hg_ineq t ht
    simp only [g] at hgr
    linarith

-- ============================================================================
-- Section 4: Part 4 — Duhamel Representation & Global L² Energy Bound
-- ============================================================================

private theorem part4_duhamel_energy (M : ℕ) (lam : Fin M → ℝ) (u u' F : Fin M → ℝ → ℝ)
    (d s lamMin C : ℝ)
    (hd : 0 < d) (hs0 : 0 < s) (_hs1 : s < 1)
    (hlamMin : 0 < lamMin) (hle : ∀ k, lamMin ≤ lam k)
    (hu : ∀ (k : Fin M) (t : ℝ), HasDerivAt (u k) (u' k t) t)
    (hF : ∀ k : Fin M, Continuous (F k))
    (hpde : ∀ (k : Fin M) (t : ℝ), u' k t + d * (lam k) ^ s * u k t = F k t) :
    (∀ (k : Fin M) (t : ℝ),
      u k t = Real.exp (-d * (lam k) ^ s * t) * u k 0 +
        ∫ τ in (0 : ℝ)..t, Real.exp (-d * (lam k) ^ s * (t - τ)) * F k τ) ∧
    ((∀ t : ℝ, 0 ≤ t → ∑ k : Fin M, u k t * F k t ≤ C * modeNormSq (fun k => u k t)) →
      ∀ t : ℝ, 0 ≤ t →
        modeNormSq (fun k => u k t) ≤
          Real.exp (2 * (C - d * lamMin ^ s) * t) * modeNormSq (fun k => u k 0)) := by
  constructor
  · intro k t
    set c : ℝ := d * (lam k) ^ s
    have hG : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r => Real.exp (c * r) * u k r) (Real.exp (c * τ) * F k τ) τ := by
      intro τ _
      have hlin : HasDerivAt (fun r => c * r) c τ := by
        simpa using (hasDerivAt_id τ).const_mul c
      have hmul := hlin.exp.fun_mul (hu k τ)
      refine hmul.congr_deriv ?_
      have heq : u' k τ + c * u k τ = F k τ := hpde k τ
      linear_combination Real.exp (c * τ) * heq
    have hcont : Continuous (fun τ => Real.exp (c * τ) * F k τ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hF k)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 t)
    simp only [mul_zero, Real.exp_zero, one_mul] at hftc
    have hmul_int : Real.exp (-c * t) * (∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * F k τ) =
        ∫ τ in (0 : ℝ)..t, Real.exp (-c * (t - τ)) * F k τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      have harg : -c * t + c * τ = -c * (t - τ) := by ring
      calc Real.exp (-c * t) * (Real.exp (c * τ) * F k τ)
          = (Real.exp (-c * t) * Real.exp (c * τ)) * F k τ := by ring
        _ = Real.exp (-c * (t - τ)) * F k τ := by rw [← Real.exp_add, harg]
    have hcancel : Real.exp (-c * t) * (Real.exp (c * t) * u k t) = u k t := by
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : -c * t + c * t = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    have hstep := congrArg (fun x => Real.exp (-c * t) * x) hftc
    rw [hmul_int, mul_sub, hcancel] at hstep
    have hneg : -d * (lam k) ^ s = -c := by simp [c]
    rw [hneg]
    linarith
  · intro hreact t ht
    let E : ℝ → ℝ := fun τ => modeNormSq (fun k => u k τ)
    have hE_deriv : ∀ τ : ℝ, HasDerivAt E (∑ k : Fin M, 2 * u k τ * u' k τ) τ := by
      intro τ
      refine hasDerivAt_finset_sum Finset.univ
        (fun k r => u k r * u k r) (fun k r => 2 * u k r * u' k r) τ ?_
      intro k _
      exact ((hu k τ).fun_mul (hu k τ)).congr_deriv (by ring)
    have hE_ineq : ∀ τ : ℝ, 0 ≤ τ →
        ∑ k : Fin M, 2 * u k τ * u' k τ ≤ 2 * (C - d * lamMin ^ s) * E τ := by
      intro τ hτ
      have hsplit : (∑ k : Fin M, 2 * u k τ * u' k τ) =
          2 * (∑ k : Fin M, u k τ * F k τ) - 2 * d * fracEnergy lam s (fun k => u k τ) := by
        simp only [fracEnergy, modeDot, specFracLap, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have heq := hpde k τ
        linear_combination 2 * u k τ * heq
      have hpoinc : lamMin ^ s * E τ ≤ fracEnergy lam s (fun k => u k τ) := by
        simp only [E, fracEnergy, modeNormSq, modeDot, specFracLap, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hrpow : lamMin ^ s ≤ (lam k) ^ s :=
          Real.rpow_le_rpow (le_of_lt hlamMin) (hle k) (le_of_lt hs0)
        have hmul := mul_le_mul_of_nonneg_right hrpow (mul_self_nonneg (u k τ))
        linarith
      have hr := hreact τ hτ
      have hd_poinc : 2 * d * (lamMin ^ s * E τ) ≤ 2 * d * fracEnergy lam s (fun k => u k τ) :=
        mul_le_mul_of_nonneg_left hpoinc (by positivity)
      linarith
    exact gronwall_le E (fun τ => ∑ k : Fin M, 2 * u k τ * u' k τ)
      (2 * (C - d * lamMin ^ s)) hE_deriv hE_ineq t ht

end OMA.P_arxiv_2502_13771

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_13771.main :=
  ⟨OMA.P_arxiv_2502_13771.part1_spec_frac_lap,
   OMA.P_arxiv_2502_13771.part2_frac_heat_semigroup,
   OMA.P_arxiv_2502_13771.part3_mass_control,
   OMA.P_arxiv_2502_13771.part4_duhamel_energy⟩
