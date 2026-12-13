import OMAStatements.S_mo_296238
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace OMA.S_mo_296238

private lemma list_orbifold_sum_ge_half (L : List ℕ) (hL : ∀ n ∈ L, 2 ≤ n) :
    (L.length : ℚ) / 2 ≤ (L.map fun n : ℕ => (1 : ℚ) - (n : ℚ)⁻¹).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : 2 ≤ a := hL a (by simp)
    have ht : ∀ n ∈ t, 2 ≤ n := fun n hn => hL n (by simp [hn])
    have ih' := ih ht
    have ha_q : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have ha_inv : (a : ℚ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num : (0 : ℚ) < 2) ha_q
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma part1_orbifold_euler :
    (∀ n : ℕ, 2 ≤ n →
        let chi : ℚ := 2 - (1 - (n : ℚ)⁻¹)
        0 < chi ∧ ¬ ∃ N : ℕ, 1 ≤ N ∧ chi = 2 / (N : ℚ)) ∧
     (∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
        let chi : ℚ := 2 - (1 - (p : ℚ)⁻¹) - (1 - (q : ℚ)⁻¹)
        0 < chi ∧
        ((∃ N : ℕ, 1 ≤ N ∧ p ∣ N ∧ q ∣ N ∧ chi = 2 / (N : ℚ)) ↔ p = q)) ∧
     (∀ (g : ℕ) (L : List ℕ), (∀ n ∈ L, 2 ≤ n) →
        (0 : ℚ) < (2 - 2 * (g : ℚ)) - (L.map fun n : ℕ => (1 : ℚ) - (n : ℚ)⁻¹).sum →
        g = 0 ∧ L.length ≤ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Teardrop S²(n)
    intro n hn chi
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    have hchi_pos : 0 < chi := by
      have hinv : (0 : ℚ) < (n : ℚ)⁻¹ := inv_pos.mpr hn_pos
      dsimp only [chi]
      linarith
    refine ⟨hchi_pos, ?_⟩
    rintro ⟨N, hN, heq⟩
    have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
    have hmul : ((n : ℚ) + 1) * (N : ℚ) = 2 * (n : ℚ) := by
      dsimp only [chi] at heq
      have hne_n : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
      have hne_N : (N : ℚ) ≠ 0 := ne_of_gt hN_pos
      field_simp [hne_n, hne_N] at heq
      linarith
    have hnat : (n + 1) * N = 2 * n := by
      exact_mod_cast hmul
    rcases (by omega : N = 1 ∨ 2 ≤ N) with rfl | hN2 <;> nlinarith
  · -- (p, q)-Spindle S²(p, q)
    intro p q hp hq chi
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
    have hchi_pos : 0 < chi := by
      have h1 : (0 : ℚ) < (p : ℚ)⁻¹ := inv_pos.mpr hp_pos
      have h2 : (0 : ℚ) < (q : ℚ)⁻¹ := inv_pos.mpr hq_pos
      dsimp only [chi]
      linarith
    refine ⟨hchi_pos, ?_⟩
    constructor
    · rintro ⟨N, hN, ⟨a, ha⟩, ⟨b, hb⟩, heq⟩
      have ha1 : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · simp at ha; omega
        · exact hpos
      have hb1 : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · simp at hb; omega
        · exact hpos
      have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
      have hne_p : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
      have hne_q : (q : ℚ) ≠ 0 := ne_of_gt hq_pos
      have hne_N : (N : ℚ) ≠ 0 := ne_of_gt hN_pos
      have ha_q : (N : ℚ) = (p : ℚ) * (a : ℚ) := by exact_mod_cast ha
      have hb_q : (N : ℚ) = (q : ℚ) * (b : ℚ) := by exact_mod_cast hb
      have hsum_q : (a : ℚ) + (b : ℚ) = 2 := by
        dsimp only [chi] at heq
        have h1 : (p : ℚ)⁻¹ + (q : ℚ)⁻¹ = 2 / (N : ℚ) := by linarith
        have h2 : (N : ℚ) * ((p : ℚ)⁻¹ + (q : ℚ)⁻¹) = 2 := by
          rw [h1]
          field_simp [hne_N]
        have hpa : (N : ℚ) * (p : ℚ)⁻¹ = (a : ℚ) := by
          rw [ha_q]; field_simp [hne_p]
        have hqb : (N : ℚ) * (q : ℚ)⁻¹ = (b : ℚ) := by
          rw [hb_q]; field_simp [hne_q]
        linarith
      have hsum_nat : a + b = 2 := by exact_mod_cast hsum_q
      have ha_eq : a = 1 := by omega
      have hb_eq : b = 1 := by omega
      rw [ha_eq, mul_one] at ha
      rw [hb_eq, mul_one] at hb
      omega
    · rintro rfl
      refine ⟨p, by omega, dvd_refl p, dvd_refl p, ?_⟩
      dsimp only [chi]
      ring
  · -- Positive Euler characteristic classification
    intro g L hL hpos
    have hsum := list_orbifold_sum_ge_half L hL
    have hineq : (2 * (g : ℚ)) + (L.length : ℚ) / 2 < 2 := by linarith
    have h4 : (4 * g + L.length : ℚ) < 4 := by linarith
    have hnat : 4 * g + L.length < 4 := by exact_mod_cast h4
    omega

private lemma part2_jacobi_ode_obstruction
    (L K : ℝ) (p q : ℕ) (f f' f'' : ℝ → ℝ)
    (hL : 0 < L) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hode : ∀ r ∈ Set.Icc 0 L, HasDerivAt f (f' r) r ∧ HasDerivAt f' (f'' r) r ∧ f'' r + K * f r = 0)
    (hf0 : f 0 = 0) (hfL : f L = 0)
    (hf_pos : ∀ r ∈ Set.Ioo 0 L, 0 < f r)
    (hf'0 : f' 0 = (p : ℝ)⁻¹) (hf'L : f' L = -(q : ℝ)⁻¹) :
    0 < K ∧ p = q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hKpos : 0 < K := by
    by_contra hK
    have hKle : K ≤ 0 := le_of_not_gt hK
    have hf'_cont : ContinuousOn f' (Set.Icc 0 L) := fun r hr =>
      (hode r hr).2.1.continuousAt.continuousWithinAt
    have hf'_diff : ∀ r ∈ Set.Ioo 0 L, HasDerivAt f' (f'' r) r := fun r hr =>
      (hode r ⟨le_of_lt hr.1, le_of_lt hr.2⟩).2.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' hL hf'_cont hf'_diff
    have hc_icc : c ∈ Set.Icc 0 L := ⟨le_of_lt hc.1, le_of_lt hc.2⟩
    have hfc_pos : 0 < f c := hf_pos c hc
    have hf''_nonneg : 0 ≤ f'' c := by
      have heq := (hode c hc_icc).2.2
      nlinarith
    have hslope_neg : (f' L - f' 0) / (L - 0) < 0 := by
      rw [hf'0, hf'L]
      have hnum : -((q : ℝ)⁻¹) - (p : ℝ)⁻¹ < 0 := by
        have h1 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
        have h2 : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hq_pos
        linarith
      exact div_neg_of_neg_of_pos hnum (by linarith)
    linarith
  refine ⟨hKpos, ?_⟩
  -- Energy conservation: E(r) = (f'(r))² + K * (f(r))² has derivative 0 on [0, L]
  let E : ℝ → ℝ := fun r => (f' r) ^ 2 + K * (f r) ^ 2
  have hE_deriv : ∀ r ∈ Set.Icc 0 L, HasDerivAt E 0 r := by
    intro r hr
    obtain ⟨hdf, hdf', hEq⟩ := hode r hr
    have h1 : HasDerivAt (fun t : ℝ => (f' t) ^ 2) (2 * f' r * f'' r) r := by
      have hmul := hdf'.mul hdf'
      have hfun : (fun t : ℝ => (f' t) ^ 2) = fun t => f' t * f' t := by ext t; ring
      rw [hfun]
      have hv : f'' r * f' r + f' r * f'' r = 2 * f' r * f'' r := by ring
      exact hmul.congr_deriv hv
    have h2 : HasDerivAt (fun t : ℝ => K * (f t) ^ 2) (K * (2 * f r * f' r)) r := by
      have hmul := hdf.mul hdf
      have hfun : (fun t : ℝ => K * (f t) ^ 2) = fun t => K * (f t * f t) := by ext t; ring
      rw [hfun]
      have hv : f' r * f r + f r * f' r = 2 * f r * f' r := by ring
      exact (hmul.congr_deriv hv).const_mul K
    have hv : 2 * f' r * f'' r + K * (2 * f r * f' r) = 0 := by
      calc 2 * f' r * f'' r + K * (2 * f r * f' r)
          = 2 * f' r * (f'' r + K * f r) := by ring
        _ = 2 * f' r * 0 := by rw [hEq]
        _ = 0 := mul_zero _
    exact (h1.add h2).congr_deriv hv
  have hE_cont : ContinuousOn E (Set.Icc 0 L) := fun r hr =>
    (hE_deriv r hr).continuousAt.continuousWithinAt
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hL hE_cont
    (fun r hr => hE_deriv r ⟨le_of_lt hr.1, le_of_lt hr.2⟩)
  have hEL_eq_E0 : E L = E 0 := by
    have hsub : E L - E 0 = 0 := by
      have hdiv : (E L - E 0) / (L - 0) = 0 := hslope.symm
      rw [div_eq_zero_iff] at hdiv
      exact hdiv.resolve_right (by linarith)
    linarith
  have hsq : ((q : ℝ)⁻¹) ^ 2 = ((p : ℝ)⁻¹) ^ 2 := by
    simp only [E, hf0, hfL, hf'0, hf'L] at hEL_eq_E0
    linarith
  have hinv_eq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ := by
    have hdiff : ((q : ℝ)⁻¹ - (p : ℝ)⁻¹) * ((q : ℝ)⁻¹ + (p : ℝ)⁻¹) = 0 := by linarith
    have hsum_pos : (0 : ℝ) < (q : ℝ)⁻¹ + (p : ℝ)⁻¹ :=
      add_pos (inv_pos.mpr hq_pos) (inv_pos.mpr hp_pos)
    have hsub0 : (q : ℝ)⁻¹ - (p : ℝ)⁻¹ = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right (ne_of_gt hsum_pos)
    linarith
  have hpq_r : (p : ℝ) = (q : ℝ) := inv_injective hinv_eq.symm
  exact_mod_cast hpq_r

private lemma part3_good_football_existence (K : ℝ) (p : ℕ) (hK : 0 < K) (hp : 1 ≤ p) :
    ∃ (L : ℝ) (f f' f'' : ℝ → ℝ),
      0 < L ∧
      (∀ r ∈ Set.Icc 0 L, HasDerivAt f (f' r) r ∧ HasDerivAt f' (f'' r) r ∧ f'' r + K * f r = 0) ∧
      f 0 = 0 ∧ f L = 0 ∧
      (∀ r ∈ Set.Ioo 0 L, 0 < f r) ∧
      f' 0 = (p : ℝ)⁻¹ ∧ f' L = -(p : ℝ)⁻¹ := by
  let ω : ℝ := Real.sqrt K
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hK
  have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
  have hω_sq : ω ^ 2 = K := Real.sq_sqrt (le_of_lt hK)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  let L : ℝ := Real.pi / ω
  let f : ℝ → ℝ := fun r => ((p : ℝ)⁻¹ * ω⁻¹) * Real.sin (ω * r)
  let f' : ℝ → ℝ := fun r => (p : ℝ)⁻¹ * Real.cos (ω * r)
  let f'' : ℝ → ℝ := fun r => -((p : ℝ)⁻¹ * ω * Real.sin (ω * r))
  refine ⟨L, f, f', f'', div_pos Real.pi_pos hω_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r _
    have hlin : HasDerivAt (fun t : ℝ => ω * t) ω r := by
      simpa using (hasDerivAt_id r).const_mul ω
    have hdf : HasDerivAt f (f' r) r := by
      have hd := (hlin.sin).const_mul ((p : ℝ)⁻¹ * ω⁻¹)
      have hv : (p : ℝ)⁻¹ * ω⁻¹ * (Real.cos (ω * r) * ω) = f' r := by
        simp only [f']
        field_simp [hω_ne]
      exact hd.congr_deriv hv
    have hdf' : HasDerivAt f' (f'' r) r := by
      have hd := (hlin.cos).const_mul (p : ℝ)⁻¹
      have hv : (p : ℝ)⁻¹ * (-Real.sin (ω * r) * ω) = f'' r := by
        simp only [f'']; ring
      exact hd.congr_deriv hv
    have hode : f'' r + K * f r = 0 := by
      simp only [f, f'']
      rw [← hω_sq]
      field_simp [hω_ne]
      ring
    exact ⟨hdf, hdf', hode⟩
  · simp [f]
  · simp only [f, L, mul_div_cancel₀ _ hω_ne, Real.sin_pi, mul_zero]
  · intro r hr
    have h1 : 0 < ω * r := mul_pos hω_pos hr.1
    have h2 : ω * r < Real.pi := by
      have := mul_lt_mul_of_pos_left hr.2 hω_pos
      rwa [mul_div_cancel₀ _ hω_ne] at this
    exact mul_pos (mul_pos (inv_pos.mpr hp_pos) (inv_pos.mpr hω_pos))
      (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  · simp [f']
  · simp only [f', L, mul_div_cancel₀ _ hω_ne, Real.cos_pi, mul_neg_one]

end OMA.S_mo_296238

theorem OMA.solution : type_of% @OMA.S_mo_296238.main :=
  ⟨OMA.S_mo_296238.part1_orbifold_euler,
   OMA.S_mo_296238.part2_jacobi_ode_obstruction,
   OMA.S_mo_296238.part3_good_football_existence⟩
