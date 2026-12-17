import OMAStatements.S_mo_126365

open OMA.S_mo_126365

private lemma mul_ediv_of_dvd {m x : Int} (hm : 1 ≤ m) (h : m ∣ x) :
    m * (x / m) = x := by
  rcases h with ⟨k, rfl⟩
  rw [Int.mul_ediv_cancel_left k (by omega)]

private lemma mul_transgrCochain {G : Type} (m : Int) (hm : 1 ≤ m)
    (c : G → G → Int) (x y : G × Int) :
    m * transgrCochain m c x y =
      x.2 + y.2 + c x.1 y.1 - (x.2 + y.2 + c x.1 y.1) % m := by
  unfold transgrCochain
  have hmod := Int.mul_ediv_add_emod (x.2 + y.2 + c x.1 y.1) m
  have hsub : x.2 + y.2 + c x.1 y.1 - (x.2 + y.2 + c x.1 y.1) % m =
      m * ((x.2 + y.2 + c x.1 y.1) / m) := by omega
  rw [hsub, Int.mul_ediv_cancel_left _ (by omega)]

private lemma cobound3_cobound2 {G : Type} (mul : G → G → G)
    (hassoc : ∀ a b d : G, mul (mul a b) d = mul a (mul b d))
    (c : G → G → Int) (g₁ g₂ g₃ g₄ : G) :
    cobound3 mul (cobound2 mul c) g₁ g₂ g₃ g₄ = 0 := by
  unfold cobound3 cobound2
  rw [hassoc g₁ g₂ g₃, hassoc g₂ g₃ g₄]
  omega

private lemma cobound2_cobound1 {G : Type} (mul : G → G → G)
    (hassoc : ∀ a b d : G, mul (mul a b) d = mul a (mul b d))
    (η : G → Int) (g₁ g₂ g₃ : G) :
    cobound2 mul (cobound1 mul η) g₁ g₂ g₃ = 0 := by
  unfold cobound2 cobound1
  rw [hassoc g₁ g₂ g₃]
  omega

private lemma extMul_snd_assoc {G : Type} (mul : G → G → G) (m : Int)
    (c : G → G → Int)
    (hcoc : ∀ g₁ g₂ g₃ : G, m ∣ cobound2 mul c g₁ g₂ g₃)
    (g₁ g₂ g₃ : G) (z₁ z₂ z₃ : Int) :
    ((z₁ + z₂ + c g₁ g₂) % m + z₃ + c (mul g₁ g₂) g₃) % m =
      (z₁ + (z₂ + z₃ + c g₂ g₃) % m + c g₁ (mul g₂ g₃)) % m := by
  rcases hcoc g₁ g₂ g₃ with ⟨q, hq⟩
  unfold cobound2 at hq
  have h1 := Int.mul_ediv_add_emod (z₁ + z₂ + c g₁ g₂) m
  have h2 := Int.mul_ediv_add_emod (z₂ + z₃ + c g₂ g₃) m
  have hdiff :
      z₁ + (z₂ + z₃ + c g₂ g₃) % m + c g₁ (mul g₂ g₃) =
        ((z₁ + z₂ + c g₁ g₂) % m + z₃ + c (mul g₁ g₂) g₃) +
          m * (q + (z₁ + z₂ + c g₁ g₂) / m - (z₂ + z₃ + c g₂ g₃) / m) := by
    have hmul : m * (q + (z₁ + z₂ + c g₁ g₂) / m - (z₂ + z₃ + c g₂ g₃) / m) =
        m * q + m * ((z₁ + z₂ + c g₁ g₂) / m) - m * ((z₂ + z₃ + c g₂ g₃) / m) := by
      rw [Int.mul_sub, Int.mul_add]
    omega
  rw [hdiff, Int.add_mul_emod_self_left]

private theorem part1_bockstein :
    ∀ {G : Type} (mul : G → G → G) (m : Int),
      (∀ a b c : G, mul (mul a b) c = mul a (mul b c)) →
      1 ≤ m →
      (∀ c : G → G → Int,
        (∀ g₁ g₂ g₃ : G, m ∣ cobound2 mul c g₁ g₂ g₃) →
        ∀ g₁ g₂ g₃ g₄ : G, cobound3 mul (bockstein mul m c) g₁ g₂ g₃ g₄ = 0) ∧
      (∀ c c' : G → G → Int, ∀ η : G → Int,
        (∀ g₁ g₂ g₃ : G, m ∣ cobound2 mul c g₁ g₂ g₃) →
        (∀ g₁ g₂ : G, m ∣ (c' g₁ g₂ - c g₁ g₂ - cobound1 mul η g₁ g₂)) →
        ∃ a : G → G → Int, ∀ g₁ g₂ g₃ : G,
          bockstein mul m c' g₁ g₂ g₃ - bockstein mul m c g₁ g₂ g₃ =
            cobound2 mul a g₁ g₂ g₃) := by
  intro G mul m hassoc hm
  refine ⟨?_, ?_⟩
  · intro c hcoc g₁ g₂ g₃ g₄
    apply Int.eq_of_mul_eq_mul_left (by omega : m ≠ 0)
    have h1 := mul_ediv_of_dvd hm (hcoc g₂ g₃ g₄)
    have h2 := mul_ediv_of_dvd hm (hcoc (mul g₁ g₂) g₃ g₄)
    have h3 := mul_ediv_of_dvd hm (hcoc g₁ (mul g₂ g₃) g₄)
    have h4 := mul_ediv_of_dvd hm (hcoc g₁ g₂ (mul g₃ g₄))
    have h5 := mul_ediv_of_dvd hm (hcoc g₁ g₂ g₃)
    have hzero := cobound3_cobound2 mul hassoc c g₁ g₂ g₃ g₄
    unfold cobound3 bockstein at *
    rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_zero]
    omega
  · intro c c' η hcoc hrel
    refine ⟨fun g₁ g₂ => (c' g₁ g₂ - c g₁ g₂ - cobound1 mul η g₁ g₂) / m, ?_⟩
    intro g₁ g₂ g₃
    have ha23 := mul_ediv_of_dvd hm (hrel g₂ g₃)
    have ha12_3 := mul_ediv_of_dvd hm (hrel (mul g₁ g₂) g₃)
    have ha1_23 := mul_ediv_of_dvd hm (hrel g₁ (mul g₂ g₃))
    have ha12 := mul_ediv_of_dvd hm (hrel g₁ g₂)
    have hη := cobound2_cobound1 mul hassoc η g₁ g₂ g₃
    have hc := mul_ediv_of_dvd hm (hcoc g₁ g₂ g₃)
    have hcoc' : m ∣ cobound2 mul c' g₁ g₂ g₃ := by
      rcases hcoc g₁ g₂ g₃ with ⟨q, hq⟩
      rcases hrel g₂ g₃ with ⟨k23, hk23⟩
      rcases hrel (mul g₁ g₂) g₃ with ⟨k12_3, hk12_3⟩
      rcases hrel g₁ (mul g₂ g₃) with ⟨k1_23, hk1_23⟩
      rcases hrel g₁ g₂ with ⟨k12, hk12⟩
      refine ⟨q + k23 - k12_3 + k1_23 - k12, ?_⟩
      unfold cobound2 at *
      have hmul : m * (q + k23 - k12_3 + k1_23 - k12) =
          m * q + m * k23 - m * k12_3 + m * k1_23 - m * k12 := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add]
      omega
    have hc' := mul_ediv_of_dvd hm hcoc'
    apply Int.eq_of_mul_eq_mul_left (by omega : m ≠ 0)
    unfold bockstein cobound2 at *
    dsimp only at *
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_sub]
    omega

private theorem part2_transgression :
    ∀ {G : Type} (mul : G → G → G) (one : G) (m : Int) (c : G → G → Int),
      (∀ a b d : G, mul (mul a b) d = mul a (mul b d)) →
      (∀ g : G, mul one g = g ∧ mul g one = g) →
      1 ≤ m →
      (∀ g : G, c one g = 0 ∧ c g one = 0) →
      (∀ g₁ g₂ g₃ : G, m ∣ cobound2 mul c g₁ g₂ g₃) →
      (∀ g₁ g₂ g₃ : G, ∀ z₁ z₂ z₃ : Int,
        extMul mul m c (extMul mul m c (g₁, z₁) (g₂, z₂)) (g₃, z₃) =
          extMul mul m c (g₁, z₁) (extMul mul m c (g₂, z₂) (g₃, z₃))) ∧
      (∀ g : G, ∀ z : Int, 0 ≤ z → z < m →
        extMul mul m c (one, 0) (g, z) = (g, z) ∧
        extMul mul m c (g, z) (one, 0) = (g, z)) ∧
      (∀ z₁ z₂ : Int,
        transgrCochain m c (one, z₁) (one, z₂) = fiberFundCocycle m z₁ z₂) ∧
      (∀ g₁ g₂ g₃ : G, ∀ z₁ z₂ z₃ : Int,
        0 ≤ z₁ → z₁ < m → 0 ≤ z₂ → z₂ < m → 0 ≤ z₃ → z₃ < m →
        cobound2 (extMul mul m c) (transgrCochain m c) (g₁, z₁) (g₂, z₂) (g₃, z₃) =
          bockstein mul m c g₁ g₂ g₃) := by
  intro G mul one m c hassoc hone hm hnorm hcoc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g₁ g₂ g₃ z₁ z₂ z₃
    unfold extMul
    dsimp only
    rw [hassoc g₁ g₂ g₃, extMul_snd_assoc mul m c hcoc g₁ g₂ g₃ z₁ z₂ z₃]
  · intro g z hz0 hzm
    unfold extMul
    dsimp only
    rw [(hone g).1, (hone g).2, (hnorm g).1, (hnorm g).2]
    have h1 : (0 + z + 0) % m = z := by
      have : 0 + z + 0 = z := by omega
      rw [this]
      exact Int.emod_eq_of_lt hz0 hzm
    have h2 : (z + 0 + 0) % m = z := by
      have : z + 0 + 0 = z := by omega
      rw [this]
      exact Int.emod_eq_of_lt hz0 hzm
    exact ⟨by rw [h1], by rw [h2]⟩
  · intro z₁ z₂
    unfold transgrCochain fiberFundCocycle
    dsimp only
    rw [(hnorm one).1]
    have : z₁ + z₂ + 0 = z₁ + z₂ := by omega
    rw [this]
  · intro g₁ g₂ g₃ z₁ z₂ z₃ _ _ _ _ _ _
    apply Int.eq_of_mul_eq_mul_left (by omega : m ≠ 0)
    have h23 := mul_transgrCochain m hm c (g₂, z₂) (g₃, z₃)
    have h12_3 := mul_transgrCochain m hm c (extMul mul m c (g₁, z₁) (g₂, z₂)) (g₃, z₃)
    have h1_23 := mul_transgrCochain m hm c (g₁, z₁) (extMul mul m c (g₂, z₂) (g₃, z₃))
    have h12 := mul_transgrCochain m hm c (g₁, z₁) (g₂, z₂)
    have hrem := extMul_snd_assoc mul m c hcoc g₁ g₂ g₃ z₁ z₂ z₃
    have hb := mul_ediv_of_dvd hm (hcoc g₁ g₂ g₃)
    unfold cobound2 bockstein
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, h23, h12_3, h1_23, h12, hb]
    unfold cobound2 extMul
    dsimp only
    omega

private theorem part3_d8_witness :
    (∀ g : Bool × Bool, d8Cocycle (false, false) g = 0 ∧ d8Cocycle g (false, false) = 0) ∧
    (∀ g₁ g₂ g₃ : Bool × Bool, (2 : Int) ∣ cobound2 v4Mul d8Cocycle g₁ g₂ g₃) ∧
    (∀ η : (Bool × Bool) → (Bool × Bool) → Int,
      ¬ (∀ g₁ g₂ g₃ : Bool × Bool,
        bockstein v4Mul 2 d8Cocycle g₁ g₂ g₃ = cobound2 v4Mul η g₁ g₂ g₃)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨a, b⟩
    cases a <;> cases b <;> exact ⟨rfl, rfl⟩
  · intro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> decide
  · intro η heq
    have h1 := heq (true, false) (true, false) (false, true)
    have h2 := heq (true, false) (false, true) (true, false)
    have h3 := heq (false, true) (true, false) (true, false)
    have h4 := heq (false, true) (false, true) (false, true)
    simp [bockstein, cobound2, v4Mul, d8Cocycle] at h1 h2 h3 h4
    omega

theorem OMA.solution : type_of% @OMA.S_mo_126365.main :=
  ⟨part1_bockstein, part2_transgression, part3_d8_witness⟩
