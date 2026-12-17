import OMAStatements.S_mo_284323

namespace OMA.P_mo_284323

open OMA.S_mo_284323

private theorem vec3_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private theorem vec3_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private theorem vec3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private theorem normSq3_nonneg (x : Fin 3 → ℝ) : 0 ≤ normSq3 x := by
  unfold normSq3 dot3
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem cauchy_schwarz_sq (x y : Fin 3 → ℝ) :
    (dot3 x y) ^ 2 ≤ normSq3 x * normSq3 y := by
  unfold normSq3 dot3
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
    sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

private theorem triangle_normSq3 (x y z : Fin 3 → ℝ) :
    Real.sqrt (normSq3 (fun i => x i - z i)) ≤
      Real.sqrt (normSq3 (fun i => x i - y i)) +
      Real.sqrt (normSq3 (fun i => y i - z i)) := by
  let a : Fin 3 → ℝ := fun i => x i - y i
  let b : Fin 3 → ℝ := fun i => y i - z i
  have hsum : normSq3 (fun i => x i - z i) = normSq3 a + 2 * dot3 a b + normSq3 b := by
    unfold normSq3 dot3
    dsimp only [a, b]
    ring
  have hcs : dot3 a b ≤ Real.sqrt (normSq3 a) * Real.sqrt (normSq3 b) := by
    have h1 := cauchy_schwarz_sq a b
    have h2 : (Real.sqrt (normSq3 a) * Real.sqrt (normSq3 b)) ^ 2 = normSq3 a * normSq3 b := by
      rw [mul_pow, Real.sq_sqrt (normSq3_nonneg a), Real.sq_sqrt (normSq3_nonneg b)]
    have hnn : 0 ≤ Real.sqrt (normSq3 a) * Real.sqrt (normSq3 b) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hsq : normSq3 (fun i => x i - z i) ≤
      (Real.sqrt (normSq3 a) + Real.sqrt (normSq3 b)) ^ 2 := by
    rw [hsum]
    have ha := Real.sq_sqrt (normSq3_nonneg a)
    have hb := Real.sq_sqrt (normSq3_nonneg b)
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩

private theorem normSq3_le_of_mem_solidTorus {c u p : Fin 3 → ℝ} {R r : ℝ}
    (hu : normSq3 u = 1) (hR : 0 ≤ R) (hr : 0 ≤ r) (hp : p ∈ solidTorus c u R r) :
    normSq3 (fun i => p i - c i) ≤ (R + r) ^ 2 := by
  let d : Fin 3 → ℝ := fun i => p i - c i
  let h : ℝ := dot3 d u
  have hperp_nn : 0 ≤ normSq3 d - h ^ 2 := by
    have hcs := cauchy_schwarz_sq d u
    rw [hu, mul_one] at hcs
    linarith
  have hmem : (Real.sqrt (normSq3 d - h ^ 2) - R) ^ 2 + h ^ 2 ≤ r ^ 2 := hp
  have hρ_le : Real.sqrt (normSq3 d - h ^ 2) ≤ R + r := by
    nlinarith [sq_nonneg h]
  have hsq : Real.sqrt (normSq3 d - h ^ 2) ^ 2 = normSq3 d - h ^ 2 := Real.sq_sqrt hperp_nn
  nlinarith

private theorem mem_solidTorus_of_ball_around_core {c u q p : Fin 3 → ℝ} {R1 r1 : ℝ}
    (hu : normSq3 u = 1) (hR1 : 0 ≤ R1)
    (hqu : dot3 (fun i => q i - c i) u = 0)
    (hqR : normSq3 (fun i => q i - c i) = R1 ^ 2)
    (hpq : normSq3 (fun i => p i - q i) ≤ r1 ^ 2) :
    p ∈ solidTorus c u R1 r1 := by
  let a : Fin 3 → ℝ := fun i => q i - c i
  let b : Fin 3 → ℝ := fun i => p i - q i
  let d : Fin 3 → ℝ := fun i => p i - c i
  let h : ℝ := dot3 d u
  have hh : h = dot3 b u := by
    dsimp only [h, d, b]
    have : dot3 (fun i => p i - c i) u = dot3 a u + dot3 b u := by
      unfold dot3; dsimp only [a, b]; ring
    rw [this, hqu, zero_add]
  let w : Fin 3 → ℝ := fun i => b i - h * u i
  have hwnorm : normSq3 w = normSq3 b - h ^ 2 := by
    have hbu : dot3 b u = h := hh.symm
    have hu1 : dot3 u u = 1 := hu
    unfold normSq3 dot3 at hbu hu1 ⊢
    dsimp only [w]
    linear_combination -2 * h * hbu + h ^ 2 * hu1
  have haw : normSq3 d - h ^ 2 = normSq3 (fun i => a i + w i) := by
    have hau : dot3 a u = 0 := hqu
    have hbu : dot3 b u = h := hh.symm
    have hu1 : dot3 u u = 1 := hu
    unfold normSq3 dot3 at hau hbu hu1 ⊢
    dsimp only [a, b, d, w] at hau hbu ⊢
    linear_combination 2 * h * hau + 2 * h * hbu - h ^ 2 * hu1
  have hadd : normSq3 (fun i => a i + w i) = R1 ^ 2 + 2 * dot3 a w + normSq3 w := by
    have ha2 : normSq3 a = R1 ^ 2 := hqR
    unfold normSq3 dot3 at ha2 ⊢
    linear_combination ha2
  have hcs : (dot3 a w) ^ 2 ≤ R1 ^ 2 * normSq3 w := by
    have h1 := cauchy_schwarz_sq a w
    rw [hqR] at h1
    exact h1
  have hρ_nn : 0 ≤ normSq3 (fun i => a i + w i) := normSq3_nonneg _
  have hbound : (Real.sqrt (normSq3 (fun i => a i + w i)) - R1) ^ 2 ≤ normSq3 w := by
    have hsq : Real.sqrt (normSq3 (fun i => a i + w i)) ^ 2 = normSq3 (fun i => a i + w i) :=
      Real.sq_sqrt hρ_nn
    have hstep : R1 ^ 2 + dot3 a w ≤ R1 * Real.sqrt (normSq3 (fun i => a i + w i)) := by
      by_cases hneg : R1 ^ 2 + dot3 a w ≤ 0
      · exact hneg.trans (mul_nonneg hR1 (Real.sqrt_nonneg _))
      · push Not at hneg
        have hsq2 : (R1 ^ 2 + dot3 a w) ^ 2 ≤
            (R1 * Real.sqrt (normSq3 (fun i => a i + w i))) ^ 2 := by
          rw [mul_pow, hsq, hadd]
          nlinarith
        have hnn : 0 ≤ R1 * Real.sqrt (normSq3 (fun i => a i + w i)) :=
          mul_nonneg hR1 (Real.sqrt_nonneg _)
        nlinarith
    nlinarith
  show (Real.sqrt (normSq3 d - h ^ 2) - R1) ^ 2 + h ^ 2 ≤ r1 ^ 2
  rw [haw]
  linarith

private theorem linkAxis_normSq3 (k : ℕ) (m : Fin (2 * k)) :
    normSq3 (linkAxis k m) = 1 := by
  unfold linkAxis normSq3 dot3
  split_ifs
  · simp only [vec3_0, vec3_1, vec3_2]
    norm_num
  · simp only [vec3_0, vec3_1, vec3_2, mul_zero, add_zero]
    have h := Real.cos_sq_add_sin_sq ((m.1 : ℝ) * Real.pi / (k : ℝ))
    linear_combination h

private theorem chord_normSq3 (R θ₁ θ₂ : ℝ) :
    normSq3 (fun i =>
      (![R * Real.cos θ₁, R * Real.sin θ₁, 0] : Fin 3 → ℝ) i -
      (![R * Real.cos θ₂, R * Real.sin θ₂, 0] : Fin 3 → ℝ) i) =
      4 * R ^ 2 * (Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
  unfold normSq3 dot3
  simp only [vec3_0, vec3_1, vec3_2, sub_self, mul_zero, add_zero]
  have h1 := Real.cos_sq_add_sin_sq θ₁
  have h2 := Real.cos_sq_add_sin_sq θ₂
  have hdiff : Real.cos (θ₁ - θ₂) = Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ :=
    Real.cos_sub θ₁ θ₂
  have hhalf : Real.cos (θ₁ - θ₂) = 1 - 2 * (Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
    have htmp : Real.cos (2 * ((θ₁ - θ₂) / 2)) = 1 - 2 * (Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
      rw [Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)]
    simpa [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] using htmp
  linear_combination R ^ 2 * h1 + R ^ 2 * h2 + 2 * R ^ 2 * hdiff - 2 * R ^ 2 * hhalf

private theorem sin_pi_div_eighteen_gt : (1 : ℝ) / 6 < Real.sin (Real.pi / 18) := by
  have hpos : 0 < Real.sin (Real.pi / 18) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h3 : Real.sin (3 * (Real.pi / 18)) =
      3 * Real.sin (Real.pi / 18) - 4 * (Real.sin (Real.pi / 18)) ^ 3 :=
    Real.sin_three_mul (Real.pi / 18)
  have hpi : 3 * (Real.pi / 18) = Real.pi / 6 := by ring
  rw [hpi, Real.sin_pi_div_six] at h3
  have hcube : 0 < (Real.sin (Real.pi / 18)) ^ 3 := pow_pos hpos 3
  linarith

private theorem lower_bound_contain_r (k : ℕ) (R r R1 r1 : ℝ)
    (hk1 : 1 ≤ k) (hr1_pos : 0 < r1) (hr1_lt : r1 < R1) (hr_pos : 0 < r) (hr_lt : r < R)
    (hcontain : ∀ m : Fin (2 * k),
      linkTorus k R R1 r1 m ⊆ solidTorus ![0, 0, 0] ![0, 0, 1] R r) :
    R1 + r1 ≤ r := by
  have hR_pos : 0 < R := lt_trans hr_pos hr_lt
  have h1lt : 1 < 2 * k := by omega
  let θ1 : ℝ := (1 : ℝ) * Real.pi / (k : ℝ)
  let pTop : Fin 3 → ℝ := ![R * Real.cos θ1, R * Real.sin θ1, R1 + r1]
  have hp1 : pTop ∈ linkTorus k R R1 r1 ⟨1, h1lt⟩ := by
    show (Real.sqrt (normSq3 (fun i => pTop i - linkCenter k R ⟨1, h1lt⟩ i) -
        (dot3 (fun i => pTop i - linkCenter k R ⟨1, h1lt⟩ i) (linkAxis k ⟨1, h1lt⟩)) ^ 2) - R1) ^ 2 +
        (dot3 (fun i => pTop i - linkCenter k R ⟨1, h1lt⟩ i) (linkAxis k ⟨1, h1lt⟩)) ^ 2 ≤ r1 ^ 2
    have hdot : dot3 (fun i => pTop i - linkCenter k R ⟨1, h1lt⟩ i) (linkAxis k ⟨1, h1lt⟩) = 0 := by
      unfold dot3 linkCenter linkAxis
      simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, Nat.cast_one, vec3_0, vec3_1, vec3_2,
        pTop, θ1]
      ring
    have hnsq : normSq3 (fun i => pTop i - linkCenter k R ⟨1, h1lt⟩ i) = (R1 + r1) ^ 2 := by
      unfold normSq3 dot3 linkCenter
      simp only [Nat.cast_one, vec3_0, vec3_1, vec3_2, pTop, θ1]
      ring
    rw [hdot, hnsq, zero_pow two_ne_zero, sub_zero, add_zero,
      Real.sqrt_sq (by linarith)]
    ring_nf
    exact le_refl _
  have hpBig := hcontain ⟨1, h1lt⟩ hp1
  have hdotB : dot3 (fun i => pTop i - (![0, 0, 0] : Fin 3 → ℝ) i) ![0, 0, 1] = R1 + r1 := by
    unfold dot3
    simp only [vec3_0, vec3_1, vec3_2, pTop]
    ring
  have hnsqB : normSq3 (fun i => pTop i - (![0, 0, 0] : Fin 3 → ℝ) i) - (R1 + r1) ^ 2 = R ^ 2 := by
    unfold normSq3 dot3
    simp only [vec3_0, vec3_1, vec3_2, pTop]
    have hcs := Real.cos_sq_add_sin_sq θ1
    linear_combination R ^ 2 * hcs
  have hmemB : (Real.sqrt (R ^ 2) - R) ^ 2 + (R1 + r1) ^ 2 ≤ r ^ 2 := by
    have hpB : (Real.sqrt (normSq3 (fun i => pTop i - (![0, 0, 0] : Fin 3 → ℝ) i) -
        (dot3 (fun i => pTop i - (![0, 0, 0] : Fin 3 → ℝ) i) ![0, 0, 1]) ^ 2) - R) ^ 2 +
        (dot3 (fun i => pTop i - (![0, 0, 0] : Fin 3 → ℝ) i) ![0, 0, 1]) ^ 2 ≤ r ^ 2 := hpBig
    rw [hdotB, hnsqB] at hpB
    exact hpB
  rw [Real.sqrt_sq (le_of_lt hR_pos), sub_self, zero_pow two_ne_zero, zero_add] at hmemB
  nlinarith

private theorem lower_bound_horiz (k : ℕ) (R R1 r1 : ℝ)
    (hk2 : 2 ≤ k) (hR_pos : 0 < R) (hr1_pos : 0 < r1) (hr1_lt : r1 < R1)
    (hdisj : ∀ m₁ m₂ : Fin (2 * k), m₁ ≠ m₂ →
      Disjoint (linkTorus k R R1 r1 m₁) (linkTorus k R R1 r1 m₂)) :
    R1 + r1 < R * Real.sin (Real.pi / (k : ℝ)) := by
  have hR1_pos : 0 < R1 := lt_trans hr1_pos hr1_lt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  by_contra hle
  push Not at hle
  have h0lt : 0 < 2 * k := by omega
  have h2lt : 2 < 2 * k := by omega
  have hne02 : (⟨0, h0lt⟩ : Fin (2 * k)) ≠ ⟨2, h2lt⟩ := by
    intro h; cases h
  have hdisj02 := hdisj ⟨0, h0lt⟩ ⟨2, h2lt⟩ hne02
  let φ : ℝ := Real.pi / (k : ℝ)
  have hφ_pos : 0 < φ := div_pos Real.pi_pos hk_pos
  have hφ_le : φ ≤ Real.pi / 2 := by
    dsimp only [φ]
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hsinφ_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos])
  have hc0 : linkCenter k R ⟨0, h0lt⟩ = ![R, 0, 0] := by
    unfold linkCenter
    simp [Real.cos_zero, Real.sin_zero]
  have hc2 : linkCenter k R ⟨2, h2lt⟩ = ![R * Real.cos (2 * φ), R * Real.sin (2 * φ), 0] := by
    unfold linkCenter
    have harg : ((2 : ℕ) : ℝ) * Real.pi / (k : ℝ) = 2 * φ := by
      dsimp only [φ]; push_cast; ring
    rw [harg]
  have ha0 : linkAxis k ⟨0, h0lt⟩ = ![0, 0, 1] := by
    unfold linkAxis; simp
  have ha2 : linkAxis k ⟨2, h2lt⟩ = ![0, 0, 1] := by
    unfold linkAxis; simp
  let mid : Fin 3 → ℝ := ![R * Real.cos φ * Real.cos φ, R * Real.cos φ * Real.sin φ, 0]
  have hmid0 : normSq3 (fun i => mid i - linkCenter k R ⟨0, h0lt⟩ i) =
      (R * Real.sin φ) ^ 2 := by
    rw [hc0]
    unfold normSq3 dot3
    simp only [vec3_0, vec3_1, vec3_2, mid]
    have hcs := Real.cos_sq_add_sin_sq φ
    linear_combination R ^ 2 * (Real.cos φ ^ 2 - 1) * hcs
  have hmid2 : normSq3 (fun i => mid i - linkCenter k R ⟨2, h2lt⟩ i) =
      (R * Real.sin φ) ^ 2 := by
    rw [hc2]
    unfold normSq3 dot3
    simp only [vec3_0, vec3_1, vec3_2, mid]
    have hcs := Real.cos_sq_add_sin_sq φ
    have hc2x := Real.cos_two_mul φ
    have hs2x := Real.sin_two_mul φ
    rw [hc2x, hs2x]
    linear_combination R ^ 2 * (Real.cos φ ^ 2 - 1) * hcs
  by_cases hcase : R1 - r1 ≤ R * Real.sin φ
  · have hm0 : mid ∈ linkTorus k R R1 r1 ⟨0, h0lt⟩ := by
      show (Real.sqrt (normSq3 (fun i => mid i - linkCenter k R ⟨0, h0lt⟩ i) -
          (dot3 (fun i => mid i - linkCenter k R ⟨0, h0lt⟩ i) (linkAxis k ⟨0, h0lt⟩)) ^ 2) - R1) ^ 2 +
          (dot3 (fun i => mid i - linkCenter k R ⟨0, h0lt⟩ i) (linkAxis k ⟨0, h0lt⟩)) ^ 2 ≤ r1 ^ 2
      have hdot0 : dot3 (fun i => mid i - linkCenter k R ⟨0, h0lt⟩ i) (linkAxis k ⟨0, h0lt⟩) = 0 := by
        rw [hc0, ha0]; unfold dot3; simp [mid]
      rw [hdot0, hmid0, zero_pow two_ne_zero, sub_zero, add_zero,
        Real.sqrt_sq (by positivity)]
      nlinarith
    have hm2 : mid ∈ linkTorus k R R1 r1 ⟨2, h2lt⟩ := by
      show (Real.sqrt (normSq3 (fun i => mid i - linkCenter k R ⟨2, h2lt⟩ i) -
          (dot3 (fun i => mid i - linkCenter k R ⟨2, h2lt⟩ i) (linkAxis k ⟨2, h2lt⟩)) ^ 2) - R1) ^ 2 +
          (dot3 (fun i => mid i - linkCenter k R ⟨2, h2lt⟩ i) (linkAxis k ⟨2, h2lt⟩)) ^ 2 ≤ r1 ^ 2
      have hdot2 : dot3 (fun i => mid i - linkCenter k R ⟨2, h2lt⟩ i) (linkAxis k ⟨2, h2lt⟩) = 0 := by
        rw [hc2, ha2]; unfold dot3; simp [mid]
      rw [hdot2, hmid2, zero_pow two_ne_zero, sub_zero, add_zero,
        Real.sqrt_sq (by positivity)]
      nlinarith
    exact Set.disjoint_left.mp hdisj02 hm0 hm2
  · push Not at hcase
    have hrad_nn : 0 ≤ R1 ^ 2 - (R * Real.sin φ) ^ 2 := by
      have hpos : 0 < R * Real.sin φ := mul_pos hR_pos hsinφ_pos
      nlinarith
    let t : ℝ := Real.sqrt (R1 ^ 2 - (R * Real.sin φ) ^ 2)
    let q : Fin 3 → ℝ :=
      ![mid 0 + t * Real.cos φ, mid 1 + t * Real.sin φ, 0]
    have hq0 : normSq3 (fun i => q i - linkCenter k R ⟨0, h0lt⟩ i) = R1 ^ 2 := by
      rw [hc0]
      unfold normSq3 dot3
      simp only [vec3_0, vec3_1, vec3_2, q, mid]
      have hcs := Real.cos_sq_add_sin_sq φ
      have ht2 : t ^ 2 = R1 ^ 2 - (R * Real.sin φ) ^ 2 := Real.sq_sqrt hrad_nn
      linear_combination (R ^ 2 * (Real.cos φ ^ 2 - 1) + 2 * R * t * Real.cos φ + t ^ 2) * hcs + ht2
    have hq2 : normSq3 (fun i => q i - linkCenter k R ⟨2, h2lt⟩ i) = R1 ^ 2 := by
      rw [hc2]
      unfold normSq3 dot3
      simp only [vec3_0, vec3_1, vec3_2, q, mid]
      have hcs := Real.cos_sq_add_sin_sq φ
      have hc2x := Real.cos_two_mul φ
      have hs2x := Real.sin_two_mul φ
      have ht2 : t ^ 2 = R1 ^ 2 - (R * Real.sin φ) ^ 2 := Real.sq_sqrt hrad_nn
      rw [hc2x, hs2x]
      linear_combination (R ^ 2 * (Real.cos φ ^ 2 - 1) - 2 * R * t * Real.cos φ + t ^ 2) * hcs + ht2
    have hmem0 : q ∈ linkTorus k R R1 r1 ⟨0, h0lt⟩ := by
      show (Real.sqrt (normSq3 (fun i => q i - linkCenter k R ⟨0, h0lt⟩ i) -
          (dot3 (fun i => q i - linkCenter k R ⟨0, h0lt⟩ i) (linkAxis k ⟨0, h0lt⟩)) ^ 2) - R1) ^ 2 +
          (dot3 (fun i => q i - linkCenter k R ⟨0, h0lt⟩ i) (linkAxis k ⟨0, h0lt⟩)) ^ 2 ≤ r1 ^ 2
      have hdot0 : dot3 (fun i => q i - linkCenter k R ⟨0, h0lt⟩ i) (linkAxis k ⟨0, h0lt⟩) = 0 := by
        rw [hc0, ha0]; unfold dot3; simp [q]
      rw [hdot0, hq0, zero_pow two_ne_zero, sub_zero, add_zero,
        Real.sqrt_sq (le_of_lt hR1_pos), sub_self, zero_pow two_ne_zero]
      positivity
    have hmem2 : q ∈ linkTorus k R R1 r1 ⟨2, h2lt⟩ := by
      show (Real.sqrt (normSq3 (fun i => q i - linkCenter k R ⟨2, h2lt⟩ i) -
          (dot3 (fun i => q i - linkCenter k R ⟨2, h2lt⟩ i) (linkAxis k ⟨2, h2lt⟩)) ^ 2) - R1) ^ 2 +
          (dot3 (fun i => q i - linkCenter k R ⟨2, h2lt⟩ i) (linkAxis k ⟨2, h2lt⟩)) ^ 2 ≤ r1 ^ 2
      have hdot2 : dot3 (fun i => q i - linkCenter k R ⟨2, h2lt⟩ i) (linkAxis k ⟨2, h2lt⟩) = 0 := by
        rw [hc2, ha2]; unfold dot3; simp [q]
      rw [hdot2, hq2, zero_pow two_ne_zero, sub_zero, add_zero,
        Real.sqrt_sq (le_of_lt hR1_pos), sub_self, zero_pow two_ne_zero]
      positivity
    exact Set.disjoint_left.mp hdisj02 hmem0 hmem2

private theorem lower_bound_link (k : ℕ) (R R1 r1 : ℝ)
    (hk2 : 2 ≤ k) (hR_pos : 0 < R) (hr1_pos : 0 < r1) (hr1_lt : r1 < R1)
    (hdisj : ∀ m₁ m₂ : Fin (2 * k), m₁ ≠ m₂ →
      Disjoint (linkTorus k R R1 r1 m₁) (linkTorus k R R1 r1 m₂))
    (hlink : ∀ (j : ℕ) (hj0 : 2 * j < 2 * k) (hj1 : 2 * j + 1 < 2 * k),
      let c0 := linkCenter k R ⟨2 * j, hj0⟩
      let pm := linkPierce k R R1 ⟨2 * j + 1, hj1⟩ (-1)
      let pp := linkPierce k R R1 ⟨2 * j + 1, hj1⟩ 1
      normSq3 (fun i => pm i - c0 i) < (R1 - r1) ^ 2 ∧
      (R1 + r1) ^ 2 < normSq3 (fun i => pp i - c0 i)) :
    R * Real.sin (Real.pi / (2 * (k : ℝ))) < R1 - r1 := by
  have hR1_pos : 0 < R1 := lt_trans hr1_pos hr1_lt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h0lt : 0 < 2 * k := by omega
  have h1lt : 1 < 2 * k := by omega
  have hne01 : (⟨0, h0lt⟩ : Fin (2 * k)) ≠ ⟨1, h1lt⟩ := by
    intro h; cases h
  have hdisj01 := hdisj ⟨0, h0lt⟩ ⟨1, h1lt⟩ hne01
  let c0 := linkCenter k R ⟨0, h0lt⟩
  let c1 := linkCenter k R ⟨1, h1lt⟩
  let u1 := linkAxis k ⟨1, h1lt⟩
  let pm := linkPierce k R R1 ⟨1, h1lt⟩ (-1)
  have hpm_lt : normSq3 (fun i => pm i - c0 i) < (R1 - r1) ^ 2 := (hlink 0 h0lt h1lt).1
  have hpm_u1 : dot3 (fun i => pm i - c1 i) u1 = 0 := by
    unfold dot3
    dsimp only [pm, c1, u1]
    unfold linkPierce linkCenter linkAxis
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, vec3_0, vec3_1, vec3_2]
    ring
  have hpm_R1 : normSq3 (fun i => pm i - c1 i) = R1 ^ 2 := by
    unfold normSq3 dot3
    dsimp only [pm, c1]
    unfold linkPierce linkCenter
    simp only [Nat.cast_one, vec3_0, vec3_1, vec3_2]
    have hcs := Real.cos_sq_add_sin_sq ((1 : ℝ) * Real.pi / (k : ℝ))
    linear_combination R1 ^ 2 * hcs
  let δ : ℝ := Real.sqrt (normSq3 (fun i => pm i - c0 i))
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_lt : δ < R1 - r1 := by
    have hsq : δ ^ 2 = normSq3 (fun i => pm i - c0 i) := Real.sq_sqrt (normSq3_nonneg _)
    nlinarith
  have hδ_lt2 : δ < R1 - 2 * r1 := by
    by_contra hge
    push Not at hge
    have hex_q : ∃ q : Fin 3 → ℝ,
        q 2 = 0 ∧
        normSq3 (fun i => q i - pm i) = r1 ^ 2 ∧
        normSq3 (fun i => q i - c0 i) = (δ + r1) ^ 2 := by
      by_cases hδ0 : δ = 0
      · refine ⟨![pm 0 + r1, pm 1, 0], rfl, ?_, ?_⟩
        · unfold normSq3 dot3
          have hpm2 : pm 2 = 0 := by
            dsimp only [pm]; unfold linkPierce; rfl
          simp only [vec3_0, vec3_1, vec3_2, hpm2]
          ring
        · have hpm_eq_c0 : normSq3 (fun i => pm i - c0 i) = 0 := by
            have hsq : δ ^ 2 = normSq3 (fun i => pm i - c0 i) := Real.sq_sqrt (normSq3_nonneg _)
            nlinarith
          have h0 : pm 0 = c0 0 ∧ pm 1 = c0 1 := by
            unfold normSq3 dot3 at hpm_eq_c0
            refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (pm 0 - c0 0),
              sq_nonneg (pm 1 - c0 1), sq_nonneg (pm 2 - c0 2)]
          have hc02 : c0 2 = 0 := by
            dsimp only [c0]; unfold linkCenter; rfl
          unfold normSq3 dot3
          simp only [vec3_0, vec3_1, vec3_2, hc02, h0.1, h0.2, hδ0, zero_add]
          ring
      · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
        let q : Fin 3 → ℝ := fun i => pm i + (r1 / δ) * (pm i - c0 i)
        refine ⟨q, ?_, ?_, ?_⟩
        · dsimp only [q, pm, c0]; unfold linkPierce linkCenter; simp [vec3_2]
        · have hsq : δ ^ 2 = normSq3 (fun i => pm i - c0 i) := Real.sq_sqrt (normSq3_nonneg _)
          unfold normSq3 dot3 at hsq ⊢
          dsimp only [q]
          have hsub : ∀ i : Fin 3, pm i + (r1 / δ) * (pm i - c0 i) - pm i =
              (r1 / δ) * (pm i - c0 i) := fun i => by ring
          simp only [hsub]
          have hcalc : ((r1 / δ) * (pm 0 - c0 0)) * ((r1 / δ) * (pm 0 - c0 0)) +
              ((r1 / δ) * (pm 1 - c0 1)) * ((r1 / δ) * (pm 1 - c0 1)) +
              ((r1 / δ) * (pm 2 - c0 2)) * ((r1 / δ) * (pm 2 - c0 2)) =
              (r1 / δ) ^ 2 * ((pm 0 - c0 0) * (pm 0 - c0 0) +
                (pm 1 - c0 1) * (pm 1 - c0 1) + (pm 2 - c0 2) * (pm 2 - c0 2)) := by ring
          rw [hcalc, ← hsq]
          field_simp [ne_of_gt hδ_pos]
        · have hsq : δ ^ 2 = normSq3 (fun i => pm i - c0 i) := Real.sq_sqrt (normSq3_nonneg _)
          unfold normSq3 dot3 at hsq ⊢
          dsimp only [q]
          have hsub : ∀ i : Fin 3, pm i + (r1 / δ) * (pm i - c0 i) - c0 i =
              (1 + r1 / δ) * (pm i - c0 i) := fun i => by ring
          simp only [hsub]
          have hcalc : ((1 + r1 / δ) * (pm 0 - c0 0)) * ((1 + r1 / δ) * (pm 0 - c0 0)) +
              ((1 + r1 / δ) * (pm 1 - c0 1)) * ((1 + r1 / δ) * (pm 1 - c0 1)) +
              ((1 + r1 / δ) * (pm 2 - c0 2)) * ((1 + r1 / δ) * (pm 2 - c0 2)) =
              (1 + r1 / δ) ^ 2 * ((pm 0 - c0 0) * (pm 0 - c0 0) +
                (pm 1 - c0 1) * (pm 1 - c0 1) + (pm 2 - c0 2) * (pm 2 - c0 2)) := by ring
          rw [hcalc, ← hsq]
          field_simp [ne_of_gt hδ_pos]
    obtain ⟨q, hq2, hq_pm, hq_c0⟩ := hex_q
    have hq1 : q ∈ linkTorus k R R1 r1 ⟨1, h1lt⟩ :=
      mem_solidTorus_of_ball_around_core (linkAxis_normSq3 k ⟨1, h1lt⟩) (le_of_lt hR1_pos)
        hpm_u1 hpm_R1 (le_of_eq hq_pm)
    have hq0 : q ∈ linkTorus k R R1 r1 ⟨0, h0lt⟩ := by
      show (Real.sqrt (normSq3 (fun i => q i - c0 i) -
          (dot3 (fun i => q i - c0 i) (linkAxis k ⟨0, h0lt⟩)) ^ 2) - R1) ^ 2 +
          (dot3 (fun i => q i - c0 i) (linkAxis k ⟨0, h0lt⟩)) ^ 2 ≤ r1 ^ 2
      have hdot0 : dot3 (fun i => q i - c0 i) (linkAxis k ⟨0, h0lt⟩) = 0 := by
        unfold dot3 linkAxis; dsimp only [c0]; unfold linkCenter
        simp only [Nat.zero_mod, ↓reduceIte, vec3_0, vec3_1, vec3_2, hq2]
        ring
      rw [hdot0, hq_c0, zero_pow two_ne_zero, sub_zero, add_zero,
        Real.sqrt_sq (by linarith)]
      nlinarith
    exact Set.disjoint_left.mp hdisj01 hq0 hq1
  have htri := triangle_normSq3 c1 pm c0
  have hpm_c1_norm : Real.sqrt (normSq3 (fun i => c1 i - pm i)) = R1 := by
    have hsym : normSq3 (fun i => c1 i - pm i) = normSq3 (fun i => pm i - c1 i) := by
      unfold normSq3 dot3; ring
    rw [hsym, hpm_R1, Real.sqrt_sq (le_of_lt hR1_pos)]
  have hc1_c0 : normSq3 (fun i => c1 i - c0 i) =
      (2 * R * Real.sin (Real.pi / (2 * (k : ℝ)))) ^ 2 := by
    dsimp only [c1, c0]
    unfold linkCenter
    have h1 := chord_normSq3 R ((1 : ℝ) * Real.pi / (k : ℝ)) ((0 : ℝ) * Real.pi / (k : ℝ))
    have harg : ((1 : ℝ) * Real.pi / (k : ℝ) - (0 : ℝ) * Real.pi / (k : ℝ)) / 2 =
        Real.pi / (2 * (k : ℝ)) := by ring
    rw [harg] at h1
    simp only [Nat.cast_one, Nat.cast_zero]
    rw [h1]
    ring
  have hsin_half_pos : 0 < Real.sin (Real.pi / (2 * (k : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos])
  have hc1_c0_sqrt : Real.sqrt (normSq3 (fun i => c1 i - c0 i)) =
      2 * R * Real.sin (Real.pi / (2 * (k : ℝ))) := by
    rw [hc1_c0, Real.sqrt_sq (by positivity)]
  linarith

private theorem round_antoine_lower_bound (k : ℕ) (R r R1 r1 : ℝ)
    (hN : IsRoundAntoineNecklace k R r R1 r1) :
    3 * r1 < R1 ∧ r1 / (R1 - r1) < 1 / 2 ∧ 10 ≤ k := by
  obtain ⟨hk1, hr1_pos, hr1_lt, hr_pos, hr_lt, hsim, hcontain, hdisj, hlink⟩ := hN
  have hR1_pos : 0 < R1 := lt_trans hr1_pos hr1_lt
  have hR_pos : 0 < R := lt_trans hr_pos hr_lt
  have hR1r1_le_r : R1 + r1 ≤ r :=
    lower_bound_contain_r k R r R1 r1 hk1 hr1_pos hr1_lt hr_pos hr_lt hcontain
  have hk2 : 2 ≤ k := by
    by_contra hk_lt
    have hk_eq : k = 1 := by omega
    subst hk_eq
    have hlink0 := (hlink 0 (by omega) (by omega)).1
    have hval : normSq3 (fun i =>
        linkPierce 1 R R1 ⟨1, by omega⟩ (-1) i - linkCenter 1 R ⟨0, by omega⟩ i) =
        4 * R ^ 2 + R1 ^ 2 := by
      unfold normSq3 dot3 linkPierce linkCenter
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, div_one, zero_mul,
        Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, vec3_0, vec3_1, vec3_2]
      ring
    rw [hval] at hlink0
    nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hhoriz : R1 + r1 < R * Real.sin (Real.pi / (k : ℝ)) :=
    lower_bound_horiz k R R1 r1 hk2 hR_pos hr1_pos hr1_lt hdisj
  have hlink_bound : R * Real.sin (Real.pi / (2 * (k : ℝ))) < R1 - r1 :=
    lower_bound_link k R R1 r1 hk2 hR_pos hr1_pos hr1_lt hdisj hlink
  have hcos_le : Real.cos (Real.pi / (2 * (k : ℝ))) ≤ 1 := Real.cos_le_one _
  have hsin_dbl : Real.sin (Real.pi / (k : ℝ)) =
      2 * Real.sin (Real.pi / (2 * (k : ℝ))) * Real.cos (Real.pi / (2 * (k : ℝ))) := by
    have harg : Real.pi / (k : ℝ) = 2 * (Real.pi / (2 * (k : ℝ))) := by ring
    rw [harg, Real.sin_two_mul]
  have hsin_half_pos : 0 < Real.sin (Real.pi / (2 * (k : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos])
  have h3r1 : 3 * r1 < R1 := by
    have h1 : R * Real.sin (Real.pi / (k : ℝ)) ≤ 2 * (R * Real.sin (Real.pi / (2 * (k : ℝ)))) := by
      rw [hsin_dbl]
      nlinarith [mul_pos hR_pos hsin_half_pos]
    linarith
  have hratio : r1 / (R1 - r1) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hk10 : 10 ≤ k := by
    have hR_ge : R1 * (R1 + r1) ≤ R * r1 := by
      rw [hsim]
      exact mul_le_mul_of_nonneg_left hR1r1_le_r (le_of_lt hR1_pos)
    have hpoly : 6 * r1 * (R1 - r1) < R1 * (R1 + r1) := by
      nlinarith [mul_pos (show 0 < R1 - 2 * r1 by linarith) (show 0 < R1 - 3 * r1 by linarith)]
    have hsin_lt : Real.sin (Real.pi / (2 * (k : ℝ))) < 1 / 6 := by
      have h1 : 6 * r1 * (R * Real.sin (Real.pi / (2 * (k : ℝ)))) < 6 * r1 * (R1 - r1) :=
        mul_lt_mul_of_pos_left hlink_bound (by positivity)
      have h2 : 6 * (R * r1) * Real.sin (Real.pi / (2 * (k : ℝ))) < R * r1 := by linarith
      have hRr1_pos : 0 < R * r1 := mul_pos hR_pos hr1_pos
      nlinarith
    have hsin_lt18 : Real.sin (Real.pi / (2 * (k : ℝ))) < Real.sin (Real.pi / 18) :=
      lt_trans hsin_lt sin_pi_div_eighteen_gt
    by_contra hk_lt10
    have hk_le9 : (k : ℝ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
    have hle_ang : Real.pi / 18 ≤ Real.pi / (2 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 18) (by positivity)]
      nlinarith [Real.pi_pos]
    have hle_sin : Real.sin (Real.pi / 18) ≤ Real.sin (Real.pi / (2 * (k : ℝ))) := by
      apply Real.strictMonoOn_sin.monotoneOn
      · constructor <;> linarith [Real.pi_pos]
      · constructor
        · linarith [div_pos Real.pi_pos (show (0 : ℝ) < 2 * (k : ℝ) by positivity), Real.pi_pos]
        · have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          nlinarith [Real.pi_pos]
      · exact hle_ang
    linarith
  exact ⟨h3r1, hratio, hk10⟩

-- Part 2: Explicit 20-link 3D construction at k = 10

private theorem sin_pi_div_ten_val : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
  have hcos : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have h2 : Real.pi / 5 = 2 * (Real.pi / 10) := by ring
  rw [h2, Real.cos_two_mul'] at hcos
  have hcs := Real.cos_sq_add_sin_sq (Real.pi / 10)
  have hsq : (Real.sin (Real.pi / 10)) ^ 2 = ((Real.sqrt 5 - 1) / 4) ^ 2 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hpos1 : 0 ≤ Real.sin (Real.pi / 10) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hpos2 : 0 ≤ (Real.sqrt 5 - 1) / 4 := by
    have h5 : 1 ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  nlinarith

private theorem sin_pi_div_ten_bounds :
    (309 : ℝ) / 1000 < Real.sin (Real.pi / 10) ∧
    Real.sin (Real.pi / 10) < (309025 : ℝ) / 1000000 := by
  rw [sin_pi_div_ten_val]
  have h5_lo : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
    have h : ((2236 : ℝ) / 1000) ^ 2 < 5 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have h5_hi : Real.sqrt 5 < (22361 : ℝ) / 10000 := by
    have h : (5 : ℝ) < ((22361 : ℝ) / 10000) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  constructor <;> linarith

private theorem cos_pi_div_ten_bounds :
    (951 : ℝ) / 1000 < Real.cos (Real.pi / 10) ∧ Real.cos (Real.pi / 10) < (95125 : ℝ) / 100000 := by
  have hs := sin_pi_div_ten_bounds
  have hcs := Real.cos_sq_add_sin_sq (Real.pi / 10)
  have hpos : 0 ≤ Real.cos (Real.pi / 10) :=
    le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  constructor <;> nlinarith

private theorem poly_bounds_ten (u : ℝ) (hu_ge : -1 ≤ u) :
    let R : ℝ := 277 / 20
    let R1 : ℝ := 13 / 4
    let s : ℝ := Real.sin (Real.pi / 10)
    let c : ℝ := Real.cos (Real.pi / 10)
    let d2 : ℝ := 2 * R ^ 2 * (1 - c)
    let a0 : ℝ := d2 + 2 * R1 ^ 2 - 4
    let a1 : ℝ := 2 * R * R1 * s
    let r2 : ℝ := d2 + 2 * R * R1 * s * u + R1 ^ 2 * u ^ 2
    0 < a0 + a1 * u ∧ 0 < (a0 + a1 * u) ^ 2 - 4 * R1 ^ 2 * r2 := by
  dsimp only
  let R : ℝ := 277 / 20
  let R1 : ℝ := 13 / 4
  let s : ℝ := Real.sin (Real.pi / 10)
  let c : ℝ := Real.cos (Real.pi / 10)
  let d2 : ℝ := 2 * R ^ 2 * (1 - c)
  let a0 : ℝ := d2 + 2 * R1 ^ 2 - 4
  let a1 : ℝ := 2 * R * R1 * s
  let r2 : ℝ := d2 + 2 * R * R1 * s * u + R1 ^ 2 * u ^ 2
  have hs := sin_pi_div_ten_bounds
  have hc := cos_pi_div_ten_bounds
  have hA_pos : 0 < a0 + a1 * u := by
    dsimp only [a0, a1, d2, R, R1, s, c]
    nlinarith [hs.1, hs.2, hc.1, hc.2]
  let t : ℝ := u + 1
  have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
  let c2 : ℝ := a1 ^ 2 - 4 * R1 ^ 4
  let c1' : ℝ := 2 * a0 * a1 - 4 * R1 ^ 2 * a1 - 2 * c2
  let Pneg1 : ℝ := (a0 - a1) ^ 2 - 4 * R1 ^ 2 * (d2 - a1 + R1 ^ 2)
  have hP_expand : (a0 + a1 * u) ^ 2 - 4 * R1 ^ 2 * r2 =
      c2 * t ^ 2 + c1' * t + Pneg1 := by
    dsimp only [t, c2, c1', Pneg1, r2, a0, a1]
    ring
  have hc2_pos : 0 < c2 := by
    dsimp only [c2, a1, R, R1, s]
    nlinarith [hs.1, hs.2]
  have hc1'_pos : 0 < c1' := by
    dsimp only [c1', c2, a0, a1, d2, R, R1, s, c]
    nlinarith [hs.1, hs.2, hc.1, hc.2]
  have hPneg1_pos : 0 < Pneg1 := by
    dsimp only [Pneg1, a0, a1, d2, R, R1, s, c]
    nlinarith [hs.1, hs.2, hc.1, hc.2]
  refine ⟨hA_pos, ?_⟩
  rw [hP_expand]
  nlinarith [sq_nonneg t]

private noncomputable def rotZ (φ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos φ * p 0 - Real.sin φ * p 1, Real.sin φ * p 0 + Real.cos φ * p 1, p 2]

private def reflY (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0, -p 1, p 2]

private theorem rotZ_dot3 (φ : ℝ) (x y : Fin 3 → ℝ) :
    dot3 (rotZ φ x) (rotZ φ y) = dot3 x y := by
  unfold dot3 rotZ
  simp only [vec3_0, vec3_1, vec3_2]
  have hcs := Real.cos_sq_add_sin_sq φ
  linear_combination (x 0 * y 0 + x 1 * y 1) * hcs

private theorem reflY_dot3 (x y : Fin 3 → ℝ) :
    dot3 (reflY x) (reflY y) = dot3 x y := by
  unfold dot3 reflY
  simp only [vec3_0, vec3_1, vec3_2]
  ring

private theorem rotZ_sub (φ : ℝ) (x y : Fin 3 → ℝ) :
    (fun i => rotZ φ x i - rotZ φ y i) = rotZ φ (fun i => x i - y i) := by
  ext i
  fin_cases i
  · simp [rotZ]; ring
  · simp [rotZ]; ring
  · simp [rotZ]

private theorem reflY_sub (x y : Fin 3 → ℝ) :
    (fun i => reflY x i - reflY y i) = reflY (fun i => x i - y i) := by
  ext i
  fin_cases i
  · simp [reflY]
  · simp [reflY]; ring
  · simp [reflY]

private theorem rotZ_mem_solidTorus (φ : ℝ) (c u p : Fin 3 → ℝ) (R r : ℝ)
    (hp : p ∈ solidTorus c u R r) :
    rotZ φ p ∈ solidTorus (rotZ φ c) (rotZ φ u) R r := by
  show (Real.sqrt (normSq3 (fun i => rotZ φ p i - rotZ φ c i) -
      (dot3 (fun i => rotZ φ p i - rotZ φ c i) (rotZ φ u)) ^ 2) - R) ^ 2 +
      (dot3 (fun i => rotZ φ p i - rotZ φ c i) (rotZ φ u)) ^ 2 ≤ r ^ 2
  rw [rotZ_sub, normSq3, rotZ_dot3, rotZ_dot3]
  exact hp

private theorem reflY_mem_solidTorus (c u p : Fin 3 → ℝ) (R r : ℝ)
    (hp : p ∈ solidTorus c u R r) :
    reflY p ∈ solidTorus (reflY c) (reflY u) R r := by
  show (Real.sqrt (normSq3 (fun i => reflY p i - reflY c i) -
      (dot3 (fun i => reflY p i - reflY c i) (reflY u)) ^ 2) - R) ^ 2 +
      (dot3 (fun i => reflY p i - reflY c i) (reflY u)) ^ 2 ≤ r ^ 2
  rw [reflY_sub, normSq3, reflY_dot3, reflY_dot3]
  exact hp

private theorem exists_core_point_of_mem_solidTorus {c u p : Fin 3 → ℝ} {R1 r1 : ℝ}
    (hu : normSq3 u = 1)
    (hp : p ∈ solidTorus c u R1 r1) :
    ∃ q : Fin 3 → ℝ,
      dot3 (fun i => q i - c i) u = 0 ∧
      normSq3 (fun i => q i - c i) = R1 ^ 2 ∧
      normSq3 (fun i => p i - q i) ≤ r1 ^ 2 := by
  let d : Fin 3 → ℝ := fun i => p i - c i
  let h : ℝ := dot3 d u
  let w : Fin 3 → ℝ := fun i => d i - h * u i
  have hwu : dot3 w u = 0 := by
    have h1 : dot3 u u = 1 := hu
    have h2 : dot3 d u = h := rfl
    unfold dot3 at h1 h2 ⊢
    dsimp only [w]
    linear_combination -h * h1 + h2
  have hwnorm : normSq3 w = normSq3 d - h ^ 2 := by
    have h1 : dot3 u u = 1 := hu
    have h2 : dot3 d u = h := rfl
    unfold normSq3 dot3 at h1 h2 ⊢
    dsimp only [w]
    linear_combination h ^ 2 * h1 - 2 * h * h2
  let ρ : ℝ := Real.sqrt (normSq3 w)
  have hmem : (ρ - R1) ^ 2 + h ^ 2 ≤ r1 ^ 2 := by
    dsimp only [ρ]; rw [hwnorm]; exact hp
  by_cases hρ0 : ρ = 0
  · have hw0 : normSq3 w = 0 := by
      have hsq : ρ ^ 2 = normSq3 w := Real.sq_sqrt (normSq3_nonneg w)
      nlinarith
    have hw_eq : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
      unfold normSq3 dot3 at hw0
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have hex_v : ∃ v : Fin 3 → ℝ, dot3 v u = 0 ∧ normSq3 v = 1 := by
      by_cases hu2 : u 0 ^ 2 + u 1 ^ 2 = 0
      · refine ⟨![1, 0, 0], ?_, ?_⟩
        · unfold dot3
          simp only [vec3_0, vec3_1, vec3_2]
          nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        · unfold normSq3 dot3
          simp only [vec3_0, vec3_1, vec3_2]
          norm_num
      · have hpos : 0 < u 0 ^ 2 + u 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hu2)
        let s := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
        have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        refine ⟨![-u 1 / s, u 0 / s, 0], ?_, ?_⟩
        · unfold dot3; simp only [vec3_0, vec3_1, vec3_2]; ring
        · unfold normSq3 dot3
          simp only [vec3_0, vec3_1, vec3_2, mul_zero, add_zero]
          have hsq : s ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
          field_simp [hs]
          linarith
    obtain ⟨v, hvu, hv1⟩ := hex_v
    refine ⟨fun i => c i + R1 * v i, ?_, ?_, ?_⟩
    · have hsub : ∀ i, c i + R1 * v i - c i = R1 * v i := fun i => by ring
      simp only [hsub]
      unfold dot3 at hvu ⊢
      linear_combination R1 * hvu
    · have hsub : ∀ i, c i + R1 * v i - c i = R1 * v i := fun i => by ring
      simp only [hsub]
      unfold normSq3 dot3 at hv1 ⊢
      linear_combination R1 ^ 2 * hv1
    · have hpq : normSq3 (fun i => p i - (c i + R1 * v i)) = R1 ^ 2 + h ^ 2 := by
        have hd0 : p 0 - (c 0 + R1 * v 0) = h * u 0 - R1 * v 0 := by
          have := hw_eq.1; dsimp only [w, d] at this; linarith
        have hd1 : p 1 - (c 1 + R1 * v 1) = h * u 1 - R1 * v 1 := by
          have := hw_eq.2.1; dsimp only [w, d] at this; linarith
        have hd2 : p 2 - (c 2 + R1 * v 2) = h * u 2 - R1 * v 2 := by
          have := hw_eq.2.2; dsimp only [w, d] at this; linarith
        have hu1 : dot3 u u = 1 := hu
        unfold normSq3 dot3 at hvu hv1 hu1 ⊢
        dsimp only
        rw [hd0, hd1, hd2]
        linear_combination h ^ 2 * hu1 - 2 * h * R1 * hvu + R1 ^ 2 * hv1
      rw [hpq]
      rw [hρ0, zero_sub, neg_sq] at hmem
      exact hmem
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ0)
    have hρ2 : ρ ^ 2 = normSq3 w := Real.sq_sqrt (normSq3_nonneg w)
    refine ⟨fun i => c i + (R1 / ρ) * w i, ?_, ?_, ?_⟩
    · have hsub : ∀ i, c i + (R1 / ρ) * w i - c i = (R1 / ρ) * w i := fun i => by ring
      simp only [hsub]
      unfold dot3 at hwu ⊢
      linear_combination (R1 / ρ) * hwu
    · have hsub : ∀ i, c i + (R1 / ρ) * w i - c i = (R1 / ρ) * w i := fun i => by ring
      simp only [hsub]
      unfold normSq3 dot3 at hρ2 ⊢
      have hcalc : ((R1 / ρ) * w 0) * ((R1 / ρ) * w 0) +
          ((R1 / ρ) * w 1) * ((R1 / ρ) * w 1) +
          ((R1 / ρ) * w 2) * ((R1 / ρ) * w 2) =
          (R1 / ρ) ^ 2 * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) := by ring
      rw [hcalc, ← hρ2]
      field_simp [ne_of_gt hρ_pos]
    · have hpq : normSq3 (fun i => p i - (c i + (R1 / ρ) * w i)) = (ρ - R1) ^ 2 + h ^ 2 := by
        have hu1 : dot3 u u = 1 := hu
        have hsub : ∀ i, p i - (c i + (R1 / ρ) * w i) = (1 - R1 / ρ) * w i + h * u i := by
          intro i; dsimp only [w, d]; ring
        simp only [hsub]
        unfold normSq3 dot3 at hwu hu1 hρ2 ⊢
        have hcalc : ((1 - R1 / ρ) * w 0 + h * u 0) * ((1 - R1 / ρ) * w 0 + h * u 0) +
            ((1 - R1 / ρ) * w 1 + h * u 1) * ((1 - R1 / ρ) * w 1 + h * u 1) +
            ((1 - R1 / ρ) * w 2 + h * u 2) * ((1 - R1 / ρ) * w 2 + h * u 2) =
            (1 - R1 / ρ) ^ 2 * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) +
            2 * (1 - R1 / ρ) * h * (w 0 * u 0 + w 1 * u 1 + w 2 * u 2) +
            h ^ 2 * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) := by ring
        rw [hcalc, hwu, hu1, ← hρ2]
        field_simp [ne_of_gt hρ_pos]
        ring
      rw [hpq]
      exact hmem

private theorem disjoint_link0_link1_ten :
    Disjoint (linkTorus 10 (277 / 20) (13 / 4) 1 ⟨0, by omega⟩)
      (linkTorus 10 (277 / 20) (13 / 4) 1 ⟨1, by omega⟩) := by
  rw [Set.disjoint_left]
  intro p hp0 hp1
  let R : ℝ := 277 / 20
  let R1 : ℝ := 13 / 4
  let θ : ℝ := Real.pi / 10
  let s : ℝ := Real.sin θ
  let c : ℝ := Real.cos θ
  have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  obtain ⟨q0, hq0u, hq0R, hq0p⟩ :=
    exists_core_point_of_mem_solidTorus (linkAxis_normSq3 10 ⟨0, by omega⟩) hp0
  obtain ⟨q1, hq1u, hq1R, hq1p⟩ :=
    exists_core_point_of_mem_solidTorus (linkAxis_normSq3 10 ⟨1, by omega⟩) hp1
  have hq01 : normSq3 (fun i => q1 i - q0 i) ≤ 4 := by
    have htri := triangle_normSq3 q1 p q0
    have h1 : Real.sqrt (normSq3 (fun i => q1 i - p i)) ≤ 1 := by
      have hsym : normSq3 (fun i => q1 i - p i) = normSq3 (fun i => p i - q1 i) := by
        unfold normSq3 dot3; ring
      rw [hsym]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have h2 : Real.sqrt (normSq3 (fun i => p i - q0 i)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have h3 : Real.sqrt (normSq3 (fun i => q1 i - q0 i)) ≤ 2 := by linarith
    have hsq := Real.sq_sqrt (normSq3_nonneg (fun i => q1 i - q0 i))
    nlinarith [Real.sqrt_nonneg (normSq3 (fun i => q1 i - q0 i))]
  have hq0_z : q0 2 = 0 := by
    unfold dot3 linkCenter linkAxis at hq0u
    simp only [Nat.zero_mod, ↓reduceIte, vec3_0, vec3_1, vec3_2] at hq0u
    linarith
  have hq0_xy : (q0 0 - R) ^ 2 + (q0 1) ^ 2 = R1 ^ 2 := by
    unfold normSq3 dot3 linkCenter at hq0R
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, Real.sin_zero, mul_one,
      vec3_0, vec3_1, vec3_2, hq0_z] at hq0R
    dsimp only [R, R1]
    linarith
  have hdist_L0 : (Real.sqrt ((q1 0 - R) ^ 2 + (q1 1) ^ 2) - R1) ^ 2 + (q1 2) ^ 2 ≤ 4 := by
    let r10 : ℝ := Real.sqrt ((q1 0 - R) ^ 2 + (q1 1) ^ 2)
    have hr10_sq : r10 ^ 2 = (q1 0 - R) ^ 2 + (q1 1) ^ 2 := Real.sq_sqrt (by positivity)
    have hcs2 : (q1 0 - R) * (q0 0 - R) + q1 1 * q0 1 ≤ r10 * R1 := by
      have hlag : ((q1 0 - R) * (q0 0 - R) + q1 1 * q0 1) ^ 2 ≤
          ((q1 0 - R) ^ 2 + (q1 1) ^ 2) * ((q0 0 - R) ^ 2 + (q0 1) ^ 2) := by
        nlinarith [sq_nonneg ((q1 0 - R) * q0 1 - q1 1 * (q0 0 - R))]
      rw [← hr10_sq, hq0_xy] at hlag
      have hnn : 0 ≤ r10 * R1 := mul_nonneg (Real.sqrt_nonneg _) (by dsimp only [R1]; norm_num)
      nlinarith
    unfold normSq3 dot3 at hq01
    dsimp only at hq01
    rw [hq0_z] at hq01
    nlinarith
  have hc1_eq : linkCenter 10 R ⟨1, by omega⟩ = ![R * c, R * s, 0] := by
    unfold linkCenter
    have harg : ((1 : ℕ) : ℝ) * Real.pi / ((10 : ℕ) : ℝ) = θ := by dsimp only [θ]; push_cast; ring
    rw [harg]
  have hu1_eq : linkAxis 10 ⟨1, by omega⟩ = ![c, s, 0] := by
    unfold linkAxis
    have harg : ((1 : ℕ) : ℝ) * Real.pi / ((10 : ℕ) : ℝ) = θ := by dsimp only [θ]; push_cast; ring
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, harg]
    rfl
  have hq1_orth : (q1 0 - R * c) * c + (q1 1 - R * s) * s = 0 := by
    rw [hc1_eq, hu1_eq] at hq1u
    unfold dot3 at hq1u
    simp only [vec3_0, vec3_1, vec3_2] at hq1u
    linarith
  have hq1_rad : (q1 0 - R * c) ^ 2 + (q1 1 - R * s) ^ 2 + (q1 2) ^ 2 = R1 ^ 2 := by
    rw [hc1_eq] at hq1R
    unfold normSq3 dot3 at hq1R
    simp only [vec3_0, vec3_1, vec3_2] at hq1R
    dsimp only [R, R1] at hq1R ⊢
    linarith
  let u : ℝ := (-(q1 0 - R * c) * s + (q1 1 - R * s) * c) / R1
  have hR1_ne : R1 ≠ 0 := by dsimp only [R1]; norm_num
  have hq1_0 : q1 0 - R * c = -R1 * u * s := by
    dsimp only [u]
    field_simp [hR1_ne]
    linear_combination -(q1 0 - R * c) * hsc + c * hq1_orth
  have hq1_1 : q1 1 - R * s = R1 * u * c := by
    dsimp only [u]
    field_simp [hR1_ne]
    linear_combination -(q1 1 - R * s) * hsc + s * hq1_orth
  have hu_sq : u ^ 2 + (q1 2 / R1) ^ 2 = 1 := by
    have h1 : (q1 0 - R * c) ^ 2 + (q1 1 - R * s) ^ 2 = R1 ^ 2 * u ^ 2 := by
      rw [hq1_0, hq1_1]
      linear_combination R1 ^ 2 * u ^ 2 * hsc
    field_simp [hR1_ne]
    linear_combination hq1_rad - h1
  have hu_ge : -1 ≤ u := by nlinarith [sq_nonneg (q1 2 / R1)]
  have hq1_zsq : (q1 2) ^ 2 = R1 ^ 2 * (1 - u ^ 2) := by
    have h1 : (q1 2 / R1) ^ 2 = 1 - u ^ 2 := by linarith
    field_simp [hR1_ne] at h1
    linarith
  let d2 : ℝ := 2 * R ^ 2 * (1 - c)
  have hr2_eq : (q1 0 - R) ^ 2 + (q1 1) ^ 2 = d2 + 2 * R * R1 * s * u + R1 ^ 2 * u ^ 2 := by
    have h0 : q1 0 - R = R * (c - 1) - R1 * u * s := by linarith [hq1_0]
    have h1 : q1 1 = R * s + R1 * u * c := by linarith [hq1_1]
    rw [h0, h1]
    dsimp only [d2]
    linear_combination (R ^ 2 + R1 ^ 2 * u ^ 2) * hsc
  let r2 : ℝ := d2 + 2 * R * R1 * s * u + R1 ^ 2 * u ^ 2
  have hr2_sq : Real.sqrt r2 ^ 2 = r2 := by
    dsimp only [r2]; rw [← hr2_eq]; exact Real.sq_sqrt (by positivity)
  have hA_le : d2 + 2 * R1 ^ 2 - 4 + 2 * R * R1 * s * u ≤ 2 * R1 * Real.sqrt r2 := by
    have hdist2 : (Real.sqrt r2 - R1) ^ 2 + R1 ^ 2 * (1 - u ^ 2) ≤ 4 := by
      have hsub : (q1 0 - R) ^ 2 + (q1 1) ^ 2 = r2 := hr2_eq
      rw [hsub, hq1_zsq] at hdist_L0
      exact hdist_L0
    have hexp : (Real.sqrt r2 - R1) ^ 2 + R1 ^ 2 * (1 - u ^ 2) =
        (d2 + 2 * R1 ^ 2 + 2 * R * R1 * s * u) - 2 * R1 * Real.sqrt r2 := by
      have hr2_def : r2 = d2 + 2 * R * R1 * s * u + R1 ^ 2 * u ^ 2 := rfl
      linear_combination hr2_sq + hr2_def
    linarith only [hdist2, hexp]
  have hpoly := poly_bounds_ten u hu_ge
  dsimp only at hpoly
  have hA_pos : 0 < d2 + 2 * R1 ^ 2 - 4 + 2 * R * R1 * s * u := hpoly.1
  have hP_pos : 0 < (d2 + 2 * R1 ^ 2 - 4 + 2 * R * R1 * s * u) ^ 2 - 4 * R1 ^ 2 * r2 := hpoly.2
  have hsq : (d2 + 2 * R1 ^ 2 - 4 + 2 * R * R1 * s * u) ^ 2 ≤ (2 * R1 * Real.sqrt r2) ^ 2 := by
    have hnn : 0 ≤ 2 * R1 * Real.sqrt r2 :=
      mul_nonneg (by dsimp only [R1]; norm_num) (Real.sqrt_nonneg _)
    nlinarith only [hA_le, hA_pos, hnn]
  rw [mul_pow, hr2_sq] at hsq
  linarith only [hsq, hP_pos]

private theorem linkCenter_rotZ (R : ℝ) (a b : ℕ) (hb : b < 20) :
    rotZ (-((a : ℝ) * Real.pi / 10)) (linkCenter 10 R ⟨b, hb⟩) =
      ![R * Real.cos (((b : ℝ) - (a : ℝ)) * Real.pi / 10),
        R * Real.sin (((b : ℝ) - (a : ℝ)) * Real.pi / 10), 0] := by
  unfold rotZ linkCenter
  ext i
  fin_cases i
  · change Real.cos (-((a : ℝ) * Real.pi / 10)) * (R * Real.cos ((b : ℝ) * Real.pi / 10)) -
        Real.sin (-((a : ℝ) * Real.pi / 10)) * (R * Real.sin ((b : ℝ) * Real.pi / 10)) =
        R * Real.cos (((b : ℝ) - (a : ℝ)) * Real.pi / 10)
    rw [Real.cos_neg, Real.sin_neg]
    have h := Real.cos_sub ((b : ℝ) * Real.pi / 10) ((a : ℝ) * Real.pi / 10)
    have harg : (b : ℝ) * Real.pi / 10 - (a : ℝ) * Real.pi / 10 =
        ((b : ℝ) - (a : ℝ)) * Real.pi / 10 := by ring
    rw [harg] at h
    linear_combination -R * h
  · change Real.sin (-((a : ℝ) * Real.pi / 10)) * (R * Real.cos ((b : ℝ) * Real.pi / 10)) +
        Real.cos (-((a : ℝ) * Real.pi / 10)) * (R * Real.sin ((b : ℝ) * Real.pi / 10)) =
        R * Real.sin (((b : ℝ) - (a : ℝ)) * Real.pi / 10)
    rw [Real.cos_neg, Real.sin_neg]
    have h := Real.sin_sub ((b : ℝ) * Real.pi / 10) ((a : ℝ) * Real.pi / 10)
    have harg : (b : ℝ) * Real.pi / 10 - (a : ℝ) * Real.pi / 10 =
        ((b : ℝ) - (a : ℝ)) * Real.pi / 10 := by ring
    rw [harg] at h
    linear_combination -R * h
  · rfl

private theorem round_antoine_twenty :
    IsRoundAntoineNecklace 10 (277 / 20) (277 / 65) (13 / 4) 1 := by
  let R : ℝ := 277 / 20
  let r : ℝ := 277 / 65
  let R1 : ℝ := 13 / 4
  let r1 : ℝ := 1
  have hs := sin_pi_div_ten_bounds
  have hc := cos_pi_div_ten_bounds
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  -- 1. Containment in enclosing solid torus
  · intro m p hp
    have hball : normSq3 (fun i => p i - linkCenter 10 R m i) ≤ r ^ 2 := by
      have h1 := normSq3_le_of_mem_solidTorus (linkAxis_normSq3 10 m) (by norm_num) (by norm_num) hp
      have h2 : (R1 + r1) ^ 2 ≤ r ^ 2 := by dsimp only [R1, r1, r]; norm_num
      dsimp only [R, R1, r1, r] at h1 h2 ⊢
      linarith
    have hcu : dot3 (fun i => linkCenter 10 R m i - (![0, 0, 0] : Fin 3 → ℝ) i) ![0, 0, 1] = 0 := by
      unfold dot3 linkCenter; simp [vec3_2]
    have hcR : normSq3 (fun i => linkCenter 10 R m i - (![0, 0, 0] : Fin 3 → ℝ) i) = R ^ 2 := by
      unfold normSq3 dot3 linkCenter
      simp only [vec3_0, vec3_1, vec3_2, sub_zero, mul_zero, add_zero]
      have hcs := Real.cos_sq_add_sin_sq ((m.1 : ℝ) * Real.pi / ((10 : ℕ) : ℝ))
      linear_combination R ^ 2 * hcs
    have hu0 : normSq3 (![0, 0, 1] : Fin 3 → ℝ) = 1 := by
      unfold normSq3 dot3; simp only [vec3_0, vec3_1, vec3_2]; norm_num
    exact mem_solidTorus_of_ball_around_core hu0 (by norm_num) hcu hcR hball
  -- 2. Pairwise disjointness of all 20 links
  · intro m₁ m₂ hne
    let dmod : ℕ := (m₂.1 + 20 - m₁.1) % 20
    have hdmod_ne0 : dmod ≠ 0 := by
      dsimp only [dmod]
      intro h0
      apply hne
      apply Fin.ext
      omega
    by_cases hadj : dmod = 1 ∨ dmod = 19
    · have hpair : ∀ (a b : Fin 20), (b.1 + 20 - a.1) % 20 = 1 →
          Disjoint (linkTorus 10 R R1 r1 a) (linkTorus 10 R R1 r1 b) := by
        intro a b hab
        rw [Set.disjoint_left]
        intro p hpa hpb
        by_cases ha_even : a.1 % 2 = 0
        · let φ : ℝ := -((a.1 : ℝ) * Real.pi / 10)
          have h0 : rotZ φ p ∈ linkTorus 10 R R1 r1 ⟨0, by omega⟩ := by
            have hr := rotZ_mem_solidTorus φ (linkCenter 10 R a) (linkAxis 10 a) p R1 r1 hpa
            have hcr : rotZ φ (linkCenter 10 R a) = linkCenter 10 R ⟨0, by omega⟩ := by
              rw [linkCenter_rotZ R a.1 a.1 a.2]
              unfold linkCenter
              simp [Real.cos_zero, Real.sin_zero]
            have har : rotZ φ (linkAxis 10 a) = linkAxis 10 ⟨0, by omega⟩ := by
              unfold linkAxis rotZ
              simp [ha_even]
            rw [hcr, har] at hr
            exact hr
          have h1 : rotZ φ p ∈ linkTorus 10 R R1 r1 ⟨1, by omega⟩ := by
            have hr := rotZ_mem_solidTorus φ (linkCenter 10 R b) (linkAxis 10 b) p R1 r1 hpb
            have hb_odd : b.1 % 2 ≠ 0 := by omega
            have hdiff : ((b.1 : ℝ) - (a.1 : ℝ)) * Real.pi / 10 = Real.pi / 10 ∨
                ((b.1 : ℝ) - (a.1 : ℝ)) * Real.pi / 10 = Real.pi / 10 - 2 * Real.pi := by
              by_cases hwrap : a.1 < 19
              · left
                have hbeq : b.1 = a.1 + 1 := by omega
                rw [hbeq]; push_cast; ring
              · right
                have haeq : a.1 = 19 := by omega
                have hbeq : b.1 = 0 := by omega
                rw [haeq, hbeq]; push_cast; ring
            have hcr : rotZ φ (linkCenter 10 R b) = linkCenter 10 R ⟨1, by omega⟩ := by
              rw [linkCenter_rotZ R a.1 b.1 b.2]
              unfold linkCenter
              rcases hdiff with h | h
              · simp [h]
              · simp [h, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
            have har : rotZ φ (linkAxis 10 b) = linkAxis 10 ⟨1, by omega⟩ := by
              have hax_eq : linkAxis 10 b = ![Real.cos ((b.1 : ℝ) * Real.pi / 10),
                  Real.sin ((b.1 : ℝ) * Real.pi / 10), 0] := by
                unfold linkAxis; simp [hb_odd]
              have hax1 : linkAxis 10 ⟨1, by omega⟩ = ![Real.cos (Real.pi / 10),
                  Real.sin (Real.pi / 10), 0] := by
                unfold linkAxis; simp
              rw [hax_eq, hax1]
              have hrot1 : rotZ φ ![Real.cos ((b.1 : ℝ) * Real.pi / 10),
                  Real.sin ((b.1 : ℝ) * Real.pi / 10), 0] =
                  ![Real.cos (((b.1 : ℝ) - (a.1 : ℝ)) * Real.pi / 10),
                    Real.sin (((b.1 : ℝ) - (a.1 : ℝ)) * Real.pi / 10), 0] := by
                have h := linkCenter_rotZ 1 a.1 b.1 b.2
                unfold linkCenter at h
                simpa using h
              rw [hrot1]
              rcases hdiff with h | h
              · rw [h]
              · simp [h, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
            rw [hcr, har] at hr
            exact hr
          exact Set.disjoint_left.mp disjoint_link0_link1_ten h0 h1
        · let φ : ℝ := -((b.1 : ℝ) * Real.pi / 10)
          have hb_even : b.1 % 2 = 0 := by omega
          have h0 : reflY (rotZ φ p) ∈ linkTorus 10 R R1 r1 ⟨0, by omega⟩ := by
            have hr := reflY_mem_solidTorus _ _ _ R1 r1
              (rotZ_mem_solidTorus φ (linkCenter 10 R b) (linkAxis 10 b) p R1 r1 hpb)
            have hcr : reflY (rotZ φ (linkCenter 10 R b)) = linkCenter 10 R ⟨0, by omega⟩ := by
              rw [linkCenter_rotZ R b.1 b.1 b.2]
              unfold reflY linkCenter
              simp [Real.cos_zero, Real.sin_zero]
            have har : reflY (rotZ φ (linkAxis 10 b)) = linkAxis 10 ⟨0, by omega⟩ := by
              unfold reflY linkAxis rotZ
              simp [hb_even]
            rw [hcr, har] at hr
            exact hr
          have h1 : reflY (rotZ φ p) ∈ linkTorus 10 R R1 r1 ⟨1, by omega⟩ := by
            have hr := reflY_mem_solidTorus _ _ _ R1 r1
              (rotZ_mem_solidTorus φ (linkCenter 10 R a) (linkAxis 10 a) p R1 r1 hpa)
            have hdiff : ((a.1 : ℝ) - (b.1 : ℝ)) * Real.pi / 10 = -(Real.pi / 10) ∨
                ((a.1 : ℝ) - (b.1 : ℝ)) * Real.pi / 10 = -(Real.pi / 10) + 2 * Real.pi := by
              by_cases hwrap : a.1 < 19
              · left
                have hbeq : b.1 = a.1 + 1 := by omega
                rw [hbeq]; push_cast; ring
              · right
                have haeq : a.1 = 19 := by omega
                have hbeq : b.1 = 0 := by omega
                rw [haeq, hbeq]; push_cast; ring
            have hcr : reflY (rotZ φ (linkCenter 10 R a)) = linkCenter 10 R ⟨1, by omega⟩ := by
              rw [linkCenter_rotZ R b.1 a.1 a.2]
              unfold reflY linkCenter
              rcases hdiff with h | h
              · simp [h, Real.cos_neg, Real.sin_neg]
              · simp [h, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg]
            have har : reflY (rotZ φ (linkAxis 10 a)) = linkAxis 10 ⟨1, by omega⟩ := by
              have hax_eq : linkAxis 10 a = ![Real.cos ((a.1 : ℝ) * Real.pi / 10),
                  Real.sin ((a.1 : ℝ) * Real.pi / 10), 0] := by
                unfold linkAxis; simp [ha_even]
              have hax1 : linkAxis 10 ⟨1, by omega⟩ = ![Real.cos (Real.pi / 10),
                  Real.sin (Real.pi / 10), 0] := by
                unfold linkAxis; simp
              rw [hax_eq, hax1]
              have hrot1 : rotZ φ ![Real.cos ((a.1 : ℝ) * Real.pi / 10),
                  Real.sin ((a.1 : ℝ) * Real.pi / 10), 0] =
                  ![Real.cos (((a.1 : ℝ) - (b.1 : ℝ)) * Real.pi / 10),
                    Real.sin (((a.1 : ℝ) - (b.1 : ℝ)) * Real.pi / 10), 0] := by
                have h := linkCenter_rotZ 1 b.1 a.1 a.2
                unfold linkCenter at h
                simpa using h
              rw [hrot1]
              unfold reflY
              rcases hdiff with h | h
              · simp [h, Real.cos_neg, Real.sin_neg]
              · simp [h, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg]
            rw [hcr, har] at hr
            exact hr
          exact Set.disjoint_left.mp disjoint_link0_link1_ten h0 h1
      rcases hadj with h1 | h19
      · exact hpair m₁ m₂ h1
      · exact (hpair m₂ m₁ (by omega)).symm
    · rw [Set.disjoint_left]
      intro p hp1 hp2
      have hb1 := normSq3_le_of_mem_solidTorus (linkAxis_normSq3 10 m₁) (by norm_num) (by norm_num) hp1
      have hb2 := normSq3_le_of_mem_solidTorus (linkAxis_normSq3 10 m₂) (by norm_num) (by norm_num) hp2
      have htri := triangle_normSq3 (linkCenter 10 R m₁) p (linkCenter 10 R m₂)
      have h1 : Real.sqrt (normSq3 (fun i => linkCenter 10 R m₁ i - p i)) ≤ R1 + r1 := by
        have hsym : normSq3 (fun i => linkCenter 10 R m₁ i - p i) =
            normSq3 (fun i => p i - linkCenter 10 R m₁ i) := by
          unfold normSq3 dot3; ring
        rw [hsym]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, hb1⟩
      have h2 : Real.sqrt (normSq3 (fun i => p i - linkCenter 10 R m₂ i)) ≤ R1 + r1 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, hb2⟩
      have hdist_le : normSq3 (fun i => linkCenter 10 R m₁ i - linkCenter 10 R m₂ i) ≤
          (2 * (R1 + r1)) ^ 2 := by
        have h3 : Real.sqrt (normSq3 (fun i => linkCenter 10 R m₁ i - linkCenter 10 R m₂ i)) ≤
            2 * (R1 + r1) := by linarith
        have hsq := Real.sq_sqrt (normSq3_nonneg (fun i => linkCenter 10 R m₁ i - linkCenter 10 R m₂ i))
        nlinarith [Real.sqrt_nonneg (normSq3 (fun i => linkCenter 10 R m₁ i - linkCenter 10 R m₂ i))]
      have hchord : normSq3 (fun i => linkCenter 10 R m₁ i - linkCenter 10 R m₂ i) =
          4 * R ^ 2 * (Real.sin ((((m₁.1 : ℝ) - (m₂.1 : ℝ)) * Real.pi) / 20)) ^ 2 := by
        unfold linkCenter
        have h := chord_normSq3 R ((m₁.1 : ℝ) * Real.pi / ((10 : ℕ) : ℝ))
          ((m₂.1 : ℝ) * Real.pi / ((10 : ℕ) : ℝ))
        have harg : ((m₁.1 : ℝ) * Real.pi / ((10 : ℕ) : ℝ) -
            (m₂.1 : ℝ) * Real.pi / ((10 : ℕ) : ℝ)) / 2 =
            (((m₁.1 : ℝ) - (m₂.1 : ℝ)) * Real.pi) / 20 := by push_cast; ring
        rw [harg] at h
        exact h
      let g : ℕ := if m₁.1 ≤ m₂.1 then m₂.1 - m₁.1 else m₁.1 - m₂.1
      have hg_bounds : 2 ≤ g ∧ g ≤ 18 := by
        dsimp only [g, dmod] at hadj hdmod_ne0 ⊢
        split_ifs <;> omega
      have hsin_sq_eq : (Real.sin ((((m₁.1 : ℝ) - (m₂.1 : ℝ)) * Real.pi) / 20)) ^ 2 =
          (Real.sin ((g : ℝ) * Real.pi / 20)) ^ 2 := by
        dsimp only [g]
        split_ifs with hle
        · have harg : (((m₁.1 : ℝ) - (m₂.1 : ℝ)) * Real.pi) / 20 =
              -(((m₂.1 - m₁.1 : ℕ) : ℝ) * Real.pi / 20) := by
            rw [Nat.cast_sub hle]; ring
          rw [harg, Real.sin_neg, neg_sq]
        · have hlt : m₂.1 ≤ m₁.1 := by omega
          have harg : (((m₁.1 : ℝ) - (m₂.1 : ℝ)) * Real.pi) / 20 =
              (((m₁.1 - m₂.1 : ℕ) : ℝ) * Real.pi / 20) := by
            rw [Nat.cast_sub hlt]
          rw [harg]
      have hsin_ge : Real.sin (Real.pi / 10) ≤ Real.sin ((g : ℝ) * Real.pi / 20) := by
        by_cases hg10 : g ≤ 10
        · apply Real.strictMonoOn_sin.monotoneOn
          · constructor <;> linarith [Real.pi_pos]
          · constructor
            · linarith [Real.pi_pos, show (0 : ℝ) ≤ (g : ℝ) * Real.pi / 20 by positivity]
            · have hg10r : (g : ℝ) ≤ 10 := by exact_mod_cast hg10
              nlinarith [Real.pi_pos]
          · have hg2r : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_bounds.1
            nlinarith [Real.pi_pos]
        · have hsym : Real.sin ((g : ℝ) * Real.pi / 20) =
              Real.sin (((20 - g : ℕ) : ℝ) * Real.pi / 20) := by
            have hle20 : g ≤ 20 := by omega
            have harg : (g : ℝ) * Real.pi / 20 =
                Real.pi - (((20 - g : ℕ) : ℝ) * Real.pi / 20) := by
              rw [Nat.cast_sub hle20]; push_cast; ring
            rw [harg, Real.sin_pi_sub]
          rw [hsym]
          apply Real.strictMonoOn_sin.monotoneOn
          · constructor <;> linarith [Real.pi_pos]
          · constructor
            · linarith [Real.pi_pos, show (0 : ℝ) ≤ ((20 - g : ℕ) : ℝ) * Real.pi / 20 by positivity]
            · have hle10 : ((20 - g : ℕ) : ℝ) ≤ 10 := by exact_mod_cast (show 20 - g ≤ 10 by omega)
              nlinarith [Real.pi_pos]
          · have hge2 : (2 : ℝ) ≤ ((20 - g : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 20 - g by omega)
            nlinarith [Real.pi_pos]
      rw [hchord, hsin_sq_eq] at hdist_le
      dsimp only [R, R1, r1] at hdist_le
      nlinarith [hs.1, hsin_ge]
  -- 3. Adjacent linking for all j < 10
  · intro j hj0 hj1
    let θ0 : ℝ := ((2 * j : ℕ) : ℝ) * Real.pi / 10
    let θ1 : ℝ := ((2 * j + 1 : ℕ) : ℝ) * Real.pi / 10
    have hdiff : θ1 - θ0 = Real.pi / 10 := by
      dsimp only [θ0, θ1]; push_cast; ring
    have hnorm : ∀ sign : ℝ, sign ^ 2 = 1 →
        normSq3 (fun i =>
          linkPierce 10 R R1 ⟨2 * j + 1, hj1⟩ sign i - linkCenter 10 R ⟨2 * j, hj0⟩ i) =
        2 * R ^ 2 * (1 - Real.cos (Real.pi / 10)) +
          2 * sign * R * R1 * Real.sin (Real.pi / 10) + R1 ^ 2 := by
      intro sign hsign
      unfold normSq3 dot3 linkPierce linkCenter
      simp only [Nat.cast_ofNat, vec3_0, vec3_1, vec3_2, sub_self, mul_zero, add_zero]
      change (R * Real.cos θ1 - sign * R1 * Real.sin θ1 - R * Real.cos θ0) *
          (R * Real.cos θ1 - sign * R1 * Real.sin θ1 - R * Real.cos θ0) +
          (R * Real.sin θ1 + sign * R1 * Real.cos θ1 - R * Real.sin θ0) *
          (R * Real.sin θ1 + sign * R1 * Real.cos θ1 - R * Real.sin θ0) =
          2 * R ^ 2 * (1 - Real.cos (Real.pi / 10)) +
          2 * sign * R * R1 * Real.sin (Real.pi / 10) + R1 ^ 2
      have h1 := Real.cos_sq_add_sin_sq θ0
      have h2 := Real.cos_sq_add_sin_sq θ1
      have hcos_sub : Real.cos θ1 * Real.cos θ0 + Real.sin θ1 * Real.sin θ0 =
          Real.cos (Real.pi / 10) := by
        rw [← Real.cos_sub, hdiff]
      have hsin_sub : Real.sin θ1 * Real.cos θ0 - Real.cos θ1 * Real.sin θ0 =
          Real.sin (Real.pi / 10) := by
        rw [← Real.sin_sub, hdiff]
      linear_combination R ^ 2 * h1 + (R ^ 2 + sign ^ 2 * R1 ^ 2) * h2 -
        2 * R ^ 2 * hcos_sub + 2 * sign * R * R1 * hsin_sub + R1 ^ 2 * hsign
    constructor
    · rw [hnorm (-1) (by norm_num)]
      dsimp only [R, R1, r1]
      nlinarith [hs.1, hs.2, hc.1, hc.2]
    · rw [hnorm 1 (by norm_num)]
      dsimp only [R, R1, r1]
      nlinarith [hs.1, hs.2, hc.1, hc.2]

end OMA.P_mo_284323

theorem OMA.solution : type_of% @OMA.S_mo_284323.main :=
  ⟨OMA.P_mo_284323.round_antoine_lower_bound, OMA.P_mo_284323.round_antoine_twenty⟩
