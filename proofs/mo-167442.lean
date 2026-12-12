import OMAStatements.S_mo_167442

-- Proof of mo-167442: log structure on Witt ring and Frobenius map

namespace OMA.P_mo_167442

open OMA.S_mo_167442

private lemma scaledLogFrob_isLogPointEndo {k : Type} [CommRing k] {p m : ℕ}
    (hm : 1 ≤ m) (φ : k →+* k) (hφ : ∀ a : k, φ a = a ^ p) :
    isLogPointEndo φ (scaledLogFrob p m) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [scaledLogFrob]
  · intro x y
    simp only [scaledLogFrob, stdLogMul, mul_pow, Nat.mul_add]
  · intro x
    simp only [scaledLogFrob, stdLogMap]
    by_cases hx : x.2 = 0
    · simp only [hx, Nat.mul_zero, ↓reduceIte, Units.val_pow_eq_pow_val, hφ]
    · have hmx : m * x.2 ≠ 0 := Nat.mul_ne_zero (by omega) hx
      simp only [hx, hmx, ↓reduceIte, map_zero]

private lemma scaledLogFrob_zero_not_endo {k : Type} [CommRing k] {p : ℕ}
    (φ : k →+* k) (h01 : (0 : k) ≠ 1) :
    ¬ isLogPointEndo φ (scaledLogFrob p 0) := by
  intro ⟨_, _, hcompat⟩
  have h1 := hcompat (1, 1)
  simp only [scaledLogFrob, stdLogMap, one_pow, Nat.zero_mul, ↓reduceIte,
    Units.val_one, Nat.one_ne_zero, map_zero] at h1
  exact h01 h1.symm

private lemma no_unit_mul_pow_eq_self {W : Type} [CommRing W] [IsDomain W] {p : ℕ}
    (hp : 2 ≤ p) (hp0 : (p : W) ≠ 0) (hp_nu : ¬ IsUnit (p : W)) :
    ¬ ∃ u : Wˣ, (p : W) = (u : W) * (p : W) ^ p := by
  rintro ⟨u, hu⟩
  have hp2 : p = (p - 2) + 2 := by omega
  have hpow : (p : W) ^ p = (p : W) * ((p : W) * (p : W) ^ (p - 2)) := by
    calc
      (p : W) ^ p = (p : W) ^ ((p - 2) + 2) := by congr 1
      _ = (p : W) ^ (p - 2) * (p : W) * (p : W) := by rw [pow_succ, pow_succ]
      _ = (p : W) * ((p : W) * (p : W) ^ (p - 2)) := by ring
  have hmul : (p : W) * 1 = (p : W) * ((u : W) * (p : W) * (p : W) ^ (p - 2)) := by
    calc
      (p : W) * 1 = (p : W) := mul_one _
      _ = (u : W) * (p : W) ^ p := hu
      _ = (u : W) * ((p : W) * ((p : W) * (p : W) ^ (p - 2))) := by rw [hpow]
      _ = (p : W) * ((u : W) * (p : W) * (p : W) ^ (p - 2)) := by ring
  have h1 : (1 : W) = (u : W) * (p : W) * (p : W) ^ (p - 2) :=
    mul_left_cancel₀ hp0 hmul
  have hinv : (p : W) * ((u : W) * (p : W) ^ (p - 2)) = 1 := by
    calc
      (p : W) * ((u : W) * (p : W) ^ (p - 2)) = (u : W) * (p : W) * (p : W) ^ (p - 2) := by ring
      _ = 1 := h1.symm
  exact hp_nu (isUnit_iff_exists_inv.mpr ⟨(u : W) * (p : W) ^ (p - 2), hinv⟩)

private lemma part1_std_log_point (p : ℕ) (hp : 2 ≤ p)
    (k : Type) [CommRing k] (φ : k →+* k) (hφ : ∀ a : k, φ a = a ^ p) :
    (∀ m : ℕ, 1 ≤ m → isLogPointEndo φ (scaledLogFrob p m)) ∧
    isLogPointEndo φ (wittInducedLogFrob p) ∧
    isLogPointEndo φ (absLogFrob p) ∧
    ((0 : k) ≠ 1 → ¬ isLogPointEndo φ (scaledLogFrob p 0)) ∧
    (∀ x : kˣ × ℕ, (wittInducedLogFrob p x).2 = x.2) ∧
    (∀ n₁ n₂ : ℕ, p * n₁ = p * n₂ → n₁ = n₂) ∧
    (¬ ∃ n : ℕ, p * n = 1) ∧
    wittInducedLogFrob (k := k) p (1, 1) ≠ absLogFrob (k := k) p (1, 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    exact scaledLogFrob_isLogPointEndo hm φ hφ
  · exact scaledLogFrob_isLogPointEndo (by omega) φ hφ
  · exact scaledLogFrob_isLogPointEndo (by omega) φ hφ
  · intro h01
    exact scaledLogFrob_zero_not_endo φ h01
  · intro x
    simp [wittInducedLogFrob, scaledLogFrob]
  · intro n₁ n₂ h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  · rintro ⟨n, hn⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · omega
    · have : 2 * 1 ≤ p * n := Nat.mul_le_mul hp hn_pos
      omega
  · intro heq
    have h2 := congrArg Prod.snd heq
    simp only [wittInducedLogFrob, absLogFrob, scaledLogFrob] at h2
    omega

private lemma part2_witt_divisorial_log (p : ℕ) (hp : 2 ≤ p)
    (W : Type) [CommRing W] (σ : W →+* W) :
    σ (p : W) = (p : W) ∧
    (∀ f₁ f₂ : {x : W // x ≠ 0} → {x : W // x ≠ 0},
      (∀ x, (f₁ x).1 = σ x.1) → (∀ x, (f₂ x).1 = σ x.1) → f₁ = f₂) ∧
    (∀ (k : Type) [CommRing k] (π : W →+* k) (φ : k →+* k),
      (∀ a : k, φ a = a ^ p) → (∀ w : W, π (σ w) = φ (π w)) →
      ∀ (u : Wˣ) (n : ℕ),
        σ ((u : W) * (p : W) ^ n) = ((Units.map σ.toMonoidHom u : Wˣ) : W) * (p : W) ^ n ∧
        exactImmersionRed π (Units.map σ.toMonoidHom u) n =
          wittInducedLogFrob p (exactImmersionRed π u n)) ∧
    (IsDomain W → (p : W) ≠ 0 → ¬ IsUnit (p : W) →
      ¬ ∃ u : Wˣ, σ (p : W) = (u : W) * (p : W) ^ p) := by
  refine ⟨map_natCast σ p, ?_, ?_, ?_⟩
  · intro f₁ f₂ h₁ h₂
    funext x
    apply Subtype.ext
    rw [h₁ x, h₂ x]
  · intro k _ π φ hφ hπσ u n
    constructor
    · rw [map_mul, map_pow, map_natCast, Units.coe_map]
      rfl
    · simp only [exactImmersionRed, wittInducedLogFrob, scaledLogFrob, Nat.one_mul]
      refine Prod.ext ?_ rfl
      apply Units.ext
      simp only [Units.coe_map, Units.val_pow_eq_pow_val]
      change π (σ (u : W)) = (π (u : W)) ^ p
      rw [hπσ, hφ]
  · intro hdom hp0 hp_nu
    rw [map_natCast]
    exact no_unit_mul_pow_eq_self hp hp0 hp_nu

private lemma part3_semistable_chart (d p : ℕ) (hd : 1 ≤ d) (hp : 2 ≤ p) :
    (∀ g : ℕ → ℕ,
      (∀ n : ℕ, semistableChartFrob d p (semistableChart d n) = semistableChart d (g n)) ↔
      (∀ n : ℕ, g n = p * n)) ∧
    (∀ n : ℕ, semistableChartFrob d p (semistableChart d n) = semistableChart d (p * n)) ∧
    semistableChartFrob d p (semistableChart d 1) ≠ semistableChart d 1 := by
  let i0 : Fin d := ⟨0, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g
    constructor
    · intro h n
      have hi := congrFun (h n) i0
      simp only [semistableChartFrob, semistableChart] at hi
      exact hi.symm
    · intro h n
      funext i
      simp only [semistableChartFrob, semistableChart, h n]
  · intro n
    funext i
    rfl
  · intro h
    have hi := congrFun h i0
    simp only [semistableChartFrob, semistableChart] at hi
    omega

private lemma hkFrob_constSeries {W : Type} [CommRing W] (σ : W →+* W) {p : ℕ} (hp : 2 ≤ p)
    (c : W) :
    hkFrob σ p (constSeries c) = constSeries (σ c) := by
  funext m
  simp only [hkFrob, constSeries]
  by_cases hm : m = 0
  · subst hm
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div]
  · simp only [hm, ↓reduceIte]
    split_ifs with hdvd hdiv
    · rcases hdvd with ⟨q, rfl⟩
      rw [Nat.mul_div_right q (by omega)] at hdiv
      subst hdiv
      simp at hm
    · exact map_zero σ
    · rfl

private lemma hkFrob_seriesAdd {W : Type} [CommRing W] (σ : W →+* W) (p : ℕ) (f g : ℕ → W) :
    hkFrob σ p (seriesAdd f g) = seriesAdd (hkFrob σ p f) (hkFrob σ p g) := by
  funext m
  simp only [hkFrob, seriesAdd]
  split_ifs
  · exact map_add σ _ _
  · exact (add_zero 0).symm

private lemma hkFrob_tPow {W : Type} [CommRing W] (σ : W →+* W) {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    hkFrob σ p (tPow n) = tPow (p * n) := by
  funext m
  simp only [hkFrob, tPow]
  by_cases hdvd : p ∣ m
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, rfl⟩
    rw [Nat.mul_div_right q (by omega)]
    by_cases hqn : q = n
    · subst hqn
      simp only [↓reduceIte, map_one]
    · have hne : p * q ≠ p * n := fun h => hqn (Nat.eq_of_mul_eq_mul_left (by omega) h)
      simp only [hqn, hne, ↓reduceIte, map_zero]
  · have hne : m ≠ p * n := by
      intro h
      exact hdvd ⟨n, h⟩
    simp only [hdvd, hne, ↓reduceIte]

private lemma cauchySum_hkFrob_not_dvd {W : Type} [CommRing W] (σ : W →+* W) {p : ℕ}
    (f g : ℕ → W) {n : ℕ} (hndvd : ¬ p ∣ n) :
    ∀ k : ℕ, k ≤ n → cauchySum (hkFrob σ p f) (hkFrob σ p g) n k = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [cauchySum, hkFrob, hndvd, ↓reduceIte, mul_zero]
  | succ k ih =>
    intro hk
    simp only [cauchySum]
    rw [ih (by omega), zero_add]
    by_cases h1 : p ∣ (k + 1)
    · have h2 : ¬ p ∣ (n - (k + 1)) := by
        intro h2
        have hsum : p ∣ ((k + 1) + (n - (k + 1))) := Nat.dvd_add h1 h2
        rw [Nat.add_sub_of_le hk] at hsum
        exact hndvd hsum
      simp only [hkFrob, h2, ↓reduceIte, mul_zero]
    · simp only [hkFrob, h1, ↓reduceIte, zero_mul]

private lemma cauchySum_hkFrob_block {W : Type} [CommRing W] (σ : W →+* W) {p : ℕ}
    (f g : ℕ → W) (q j : ℕ) :
    ∀ r : ℕ, r < p →
      cauchySum (hkFrob σ p f) (hkFrob σ p g) (p * q) (p * j + r) =
        cauchySum (hkFrob σ p f) (hkFrob σ p g) (p * q) (p * j) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp
  | succ r ih =>
    intro hr
    have hndvd : ¬ p ∣ (p * j + (r + 1)) := by
      intro hdvd
      have hr_dvd : p ∣ (r + 1) := (Nat.dvd_add_right (dvd_mul_right p j)).mp hdvd
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) hr hr_dvd
    have hstep : p * j + (r + 1) = (p * j + r) + 1 := by omega
    rw [hstep]
    simp only [cauchySum]
    rw [ih (by omega)]
    rw [← hstep]
    simp only [hkFrob, hndvd, ↓reduceIte, zero_mul, add_zero]

private lemma cauchySum_hkFrob_dvd {W : Type} [CommRing W] (σ : W →+* W) {p : ℕ} (hp : 2 ≤ p)
    (f g : ℕ → W) (q : ℕ) :
    ∀ j : ℕ, j ≤ q →
      cauchySum (hkFrob σ p f) (hkFrob σ p g) (p * q) (p * j) = σ (cauchySum f g q j) := by
  have hp_pos : 0 < p := by omega
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.mul_zero, cauchySum, hkFrob, dvd_zero, dvd_mul_right, ↓reduceIte,
      Nat.zero_div, Nat.mul_div_right _ hp_pos, map_mul]
  | succ j ih =>
    intro hj
    have hidx : p * (j + 1) = (p * j + (p - 1)) + 1 := by
      have hmul : p * (j + 1) = p * j + p := Nat.mul_succ p j
      omega
    rw [hidx]
    simp only [cauchySum]
    rw [cauchySum_hkFrob_block σ f g q j (p - 1) (by omega)]
    rw [ih (by omega)]
    rw [← hidx]
    have hsub : p * q - p * (j + 1) = p * (q - (j + 1)) :=
      (Nat.mul_sub_left_distrib p q (j + 1)).symm
    rw [hsub]
    simp only [hkFrob, dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ hp_pos]
    rw [map_add, map_mul]

private lemma hkFrob_seriesMul {W : Type} [CommRing W] (σ : W →+* W) {p : ℕ} (hp : 2 ≤ p)
    (f g : ℕ → W) :
    hkFrob σ p (seriesMul f g) = seriesMul (hkFrob σ p f) (hkFrob σ p g) := by
  funext m
  simp only [hkFrob, seriesMul]
  by_cases hdvd : p ∣ m
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, rfl⟩
    rw [Nat.mul_div_right q (by omega)]
    exact (cauchySum_hkFrob_dvd σ hp f g q q (le_refl q)).symm
  · simp only [hdvd, ↓reduceIte]
    exact (cauchySum_hkFrob_not_dvd σ f g hdvd m (le_refl m)).symm

private lemma evalTrunc_tPow_sub_const_lt {W : Type} [CommRing W] {p : ℕ} (hp : 2 ≤ p)
    (a c : W) :
    ∀ d : ℕ, d < p →
      evalTrunc (seriesAdd (tPow p) (constSeries c)) a d = c := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [evalTrunc, seriesAdd, tPow, constSeries, ↓reduceIte]
    have h0p : (0 : ℕ) ≠ p := by omega
    simp [h0p]
  | succ d ih =>
    intro hd
    simp only [evalTrunc]
    rw [ih (by omega)]
    simp only [seriesAdd, tPow, constSeries]
    have hne : d + 1 ≠ p := by omega
    simp [hne]

private lemma evalTrunc_tPow_sub_const_at {W : Type} [CommRing W] {p : ℕ} (hp : 2 ≤ p)
    (a c : W) :
    evalTrunc (seriesAdd (tPow p) (constSeries c)) a p = c + a ^ p := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨m, hm⟩
  conv_lhs => arg 3; rw [hm]
  simp only [evalTrunc]
  rw [evalTrunc_tPow_sub_const_lt hp a c m (by omega)]
  have hm1 : m + 1 = p := hm.symm
  rw [hm1]
  simp only [seriesAdd, tPow, constSeries, ↓reduceIte, show p ≠ 0 by omega, add_zero, one_mul]

private lemma part4_hyodo_kato_series (p : ℕ) (hp : 2 ≤ p)
    (W : Type) [CommRing W] (σ : W →+* W) :
    hkFrob σ p (constSeries 0) = constSeries 0 ∧
    hkFrob σ p (constSeries 1) = constSeries 1 ∧
    (∀ c : W, hkFrob σ p (constSeries c) = constSeries (σ c)) ∧
    (∀ f g : ℕ → W, hkFrob σ p (seriesAdd f g) = seriesAdd (hkFrob σ p f) (hkFrob σ p g)) ∧
    (∀ f g : ℕ → W, hkFrob σ p (seriesMul f g) = seriesMul (hkFrob σ p f) (hkFrob σ p g)) ∧
    (∀ n : ℕ, hkFrob σ p (tPow n) = tPow (p * n)) ∧
    (IsDomain W → (p : W) ≠ 0 → ¬ IsUnit (p : W) →
      evalTrunc (seriesAdd (hkFrob σ p (tPow 1)) (constSeries (-(p : W)))) (p : W) p ≠ 0) := by
  refine ⟨?_, ?_, hkFrob_constSeries σ hp, hkFrob_seriesAdd σ p,
    hkFrob_seriesMul σ hp, hkFrob_tPow σ hp, ?_⟩
  · rw [hkFrob_constSeries σ hp, map_zero]
  · rw [hkFrob_constSeries σ hp, map_one]
  · intro hdom hp0 hp_nu hev
    rw [hkFrob_tPow σ hp 1, Nat.mul_one, evalTrunc_tPow_sub_const_at hp] at hev
    have hpow_eq : (p : W) = ((1 : Wˣ) : W) * (p : W) ^ p := by
      simp only [Units.val_one, one_mul]
      calc
        (p : W) = (p : W) + (-(p : W) + (p : W) ^ p) := by rw [hev, add_zero]
        _ = (p : W) ^ p := by ring
    exact no_unit_mul_pow_eq_self hp hp0 hp_nu ⟨1, hpow_eq⟩

private lemma part5_concrete_int (p : ℕ) (hp : 2 ≤ p) :
    (p : ℤ) ≠ 0 ∧ ¬ IsUnit (p : ℤ) := by
  refine ⟨by omega, ?_⟩
  intro hu
  rcases isUnit_iff_exists_inv.mp hu with ⟨b, hb⟩
  have h1 : ((p : ℤ) * b).natAbs = 1 := by
    rw [hb]
    rfl
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
  rcases Nat.eq_zero_or_pos b.natAbs with h0 | hpos
  · rw [h0, Nat.mul_zero] at h1
    omega
  · have hmul : 2 * 1 ≤ p * b.natAbs := Nat.mul_le_mul hp hpos
    omega

end OMA.P_mo_167442

theorem OMA.solution : type_of% @OMA.S_mo_167442.main := by
  exact ⟨OMA.P_mo_167442.part1_std_log_point,
    OMA.P_mo_167442.part2_witt_divisorial_log,
    OMA.P_mo_167442.part3_semistable_chart,
    OMA.P_mo_167442.part4_hyodo_kato_series,
    OMA.P_mo_167442.part5_concrete_int⟩
