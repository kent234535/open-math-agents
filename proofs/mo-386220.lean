import OMAStatements.S_mo_386220

open OMA.S_mo_386220

private theorem part1_sl2_cocycle :
    ∀ m₁ m₂ : Int × Int × Int × Int, ∀ τ : Int,
      mat2Det m₂ = 1 →
      let m₁₂ := mat2Mul m₁ m₂
      (m₁₂.2.2.1 * τ + m₁₂.2.2.2 =
        m₁.2.2.1 * (m₂.1 * τ + m₂.2.1) + m₁.2.2.2 * (m₂.2.2.1 * τ + m₂.2.2.2)) ∧
      (m₁₂.2.2.1 * (m₂.2.2.1 * τ + m₂.2.2.2) =
        m₁.2.2.1 + m₂.2.2.1 * (m₁₂.2.2.1 * τ + m₁₂.2.2.2)) := by
  intro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ τ hdet
  unfold mat2Det at hdet
  dsimp only at hdet
  unfold mat2Mul
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega
  · have hc : c₁ * (a₂ * d₂ - b₂ * c₂) = c₁ := by
      rw [hdet, Int.mul_one]
    rw [Int.mul_sub] at hc
    have h1 : (c₁ * a₂ + d₁ * c₂) * (c₂ * τ + d₂) =
        (c₁ * a₂ + d₁ * c₂) * (c₂ * τ) + (c₁ * a₂) * d₂ + (d₁ * c₂) * d₂ := by
      simp only [Int.mul_add, Int.add_mul]
      omega
    have h2 : c₂ * ((c₁ * a₂ + d₁ * c₂) * τ + (c₁ * b₂ + d₁ * d₂)) =
        c₂ * ((c₁ * a₂ + d₁ * c₂) * τ) + c₂ * (c₁ * b₂) + c₂ * (d₁ * d₂) := by
      simp only [Int.mul_add]
      omega
    have h3 : (c₁ * a₂ + d₁ * c₂) * (c₂ * τ) = c₂ * ((c₁ * a₂ + d₁ * c₂) * τ) := by
      rw [← Int.mul_assoc, Int.mul_comm (c₁ * a₂ + d₁ * c₂) c₂, Int.mul_assoc]
    have h4 : (d₁ * c₂) * d₂ = c₂ * (d₁ * d₂) := by
      rw [Int.mul_comm d₁ c₂, Int.mul_assoc]
    have h5 : c₂ * (c₁ * b₂) = c₁ * (b₂ * c₂) := by
      rw [Int.mul_comm c₂ (c₁ * b₂), Int.mul_assoc]
    have h6 : (c₁ * a₂) * d₂ = c₁ * (a₂ * d₂) := Int.mul_assoc c₁ a₂ d₂
    omega

private theorem part2_weier_groupoid :
    (∀ g₁ g₂ : Int × Int × Int × Int, ∀ xy : Int × Int,
      weierSubst g₁ (weierSubst g₂ xy) = weierSubst (weierComp g₁ g₂) xy) ∧
    (∀ g₁ g₂ g₃ : Int × Int × Int × Int,
      weierComp (weierComp g₁ g₂) g₃ = weierComp g₁ (weierComp g₂ g₃)) := by
  refine ⟨?_, ?_⟩
  · intro ⟨u₁, r₁, s₁, t₁⟩ ⟨u₂, r₂, s₂, t₂⟩ ⟨x, y⟩
    unfold weierSubst weierComp
    dsimp only
    apply Prod.ext
    · have h1 : u₁ * u₁ * (u₂ * u₂ * x) = u₁ * u₂ * (u₁ * u₂) * x := by
        simp only [Int.mul_assoc]
        have : u₁ * (u₂ * (u₂ * x)) = u₂ * (u₁ * (u₂ * x)) := by
          rw [← Int.mul_assoc u₁ u₂, Int.mul_comm u₁ u₂, Int.mul_assoc]
        rw [this]
      rw [Int.mul_add, h1]
      omega
    · have h1 : u₁ * u₁ * u₁ * (u₂ * u₂ * u₂ * y) =
          u₁ * u₂ * (u₁ * u₂) * (u₁ * u₂) * y := by
        have ha : u₁ * u₂ * (u₁ * u₂) = u₁ * u₁ * (u₂ * u₂) := by
          calc u₁ * u₂ * (u₁ * u₂)
              = u₁ * (u₂ * u₁) * u₂ := by simp only [Int.mul_assoc]
            _ = u₁ * (u₁ * u₂) * u₂ := by rw [Int.mul_comm u₂ u₁]
            _ = u₁ * u₁ * (u₂ * u₂) := by simp only [Int.mul_assoc]
        calc u₁ * u₁ * u₁ * (u₂ * u₂ * u₂ * y)
            = u₁ * u₁ * (u₁ * (u₂ * u₂ * u₂)) * y := by simp only [Int.mul_assoc]
          _ = u₁ * u₁ * (u₂ * u₂ * (u₁ * u₂)) * y := by
                have : u₁ * (u₂ * u₂ * u₂) = u₂ * u₂ * (u₁ * u₂) := by
                  calc u₁ * (u₂ * u₂ * u₂)
                      = (u₁ * (u₂ * u₂)) * u₂ := by simp only [Int.mul_assoc]
                    _ = ((u₂ * u₂) * u₁) * u₂ := by rw [Int.mul_comm u₁ (u₂ * u₂)]
                    _ = u₂ * u₂ * (u₁ * u₂) := by simp only [Int.mul_assoc]
                rw [this]
          _ = (u₁ * u₁ * (u₂ * u₂)) * (u₁ * u₂) * y := by simp only [Int.mul_assoc]
          _ = u₁ * u₂ * (u₁ * u₂) * (u₁ * u₂) * y := by rw [ha]
      have h2 : u₁ * u₁ * u₁ * (u₂ * u₂ * s₂ * x) =
          u₁ * u₂ * (u₁ * u₂) * (u₁ * s₂) * x := by
        have ha : u₁ * u₂ * (u₁ * u₂) = u₁ * u₁ * (u₂ * u₂) := by
          calc u₁ * u₂ * (u₁ * u₂)
              = u₁ * (u₂ * u₁) * u₂ := by simp only [Int.mul_assoc]
            _ = u₁ * (u₁ * u₂) * u₂ := by rw [Int.mul_comm u₂ u₁]
            _ = u₁ * u₁ * (u₂ * u₂) := by simp only [Int.mul_assoc]
        calc u₁ * u₁ * u₁ * (u₂ * u₂ * s₂ * x)
            = u₁ * u₁ * (u₁ * (u₂ * u₂)) * s₂ * x := by simp only [Int.mul_assoc]
          _ = u₁ * u₁ * ((u₂ * u₂) * u₁) * s₂ * x := by rw [Int.mul_comm u₁ (u₂ * u₂)]
          _ = (u₁ * u₁ * (u₂ * u₂)) * (u₁ * s₂) * x := by simp only [Int.mul_assoc]
          _ = u₁ * u₂ * (u₁ * u₂) * (u₁ * s₂) * x := by rw [ha]
      have h3 : u₁ * u₁ * s₁ * (u₂ * u₂ * x) = u₁ * u₂ * (u₁ * u₂) * s₁ * x := by
        have ha : u₁ * u₂ * (u₁ * u₂) = u₁ * u₁ * (u₂ * u₂) := by
          calc u₁ * u₂ * (u₁ * u₂)
              = u₁ * (u₂ * u₁) * u₂ := by simp only [Int.mul_assoc]
            _ = u₁ * (u₁ * u₂) * u₂ := by rw [Int.mul_comm u₂ u₁]
            _ = u₁ * u₁ * (u₂ * u₂) := by simp only [Int.mul_assoc]
        calc u₁ * u₁ * s₁ * (u₂ * u₂ * x)
            = u₁ * u₁ * (s₁ * (u₂ * u₂)) * x := by simp only [Int.mul_assoc]
          _ = u₁ * u₁ * ((u₂ * u₂) * s₁) * x := by rw [Int.mul_comm s₁ (u₂ * u₂)]
          _ = (u₁ * u₁ * (u₂ * u₂)) * s₁ * x := by simp only [Int.mul_assoc]
          _ = u₁ * u₂ * (u₁ * u₂) * s₁ * x := by rw [ha]
      simp only [Int.mul_add, Int.add_mul]
      rw [h1, h2, h3]
      omega
  · intro ⟨u₁, r₁, s₁, t₁⟩ ⟨u₂, r₂, s₂, t₂⟩ ⟨u₃, r₃, s₃, t₃⟩
    unfold weierComp
    dsimp only
    have hu2 : u₁ * u₂ * (u₁ * u₂) = u₁ * u₁ * (u₂ * u₂) := by
      calc u₁ * u₂ * (u₁ * u₂)
          = u₁ * (u₂ * u₁) * u₂ := by simp only [Int.mul_assoc]
        _ = u₁ * (u₁ * u₂) * u₂ := by rw [Int.mul_comm u₂ u₁]
        _ = u₁ * u₁ * (u₂ * u₂) := by simp only [Int.mul_assoc]
    have hu3 : u₁ * u₂ * (u₁ * u₂) * (u₁ * u₂) = u₁ * u₁ * u₁ * (u₂ * u₂ * u₂) := by
      rw [hu2]
      calc u₁ * u₁ * (u₂ * u₂) * (u₁ * u₂)
          = u₁ * u₁ * ((u₂ * u₂) * u₁) * u₂ := by simp only [Int.mul_assoc]
        _ = u₁ * u₁ * (u₁ * (u₂ * u₂)) * u₂ := by rw [Int.mul_comm (u₂ * u₂) u₁]
        _ = u₁ * u₁ * u₁ * (u₂ * u₂ * u₂) := by simp only [Int.mul_assoc]
    apply Prod.ext
    · exact Int.mul_assoc u₁ u₂ u₃
    · apply Prod.ext
      · rw [hu2]
        simp only [Int.mul_add, Int.mul_assoc]
        omega
      · apply Prod.ext
        · simp only [Int.mul_add, Int.mul_assoc]
          omega
        · dsimp only
          rw [hu3, hu2]
          have hs : u₁ * u₁ * (u₂ * u₂) * (u₁ * s₂) * r₃ =
              u₁ * u₁ * u₁ * (u₂ * u₂ * s₂ * r₃) := by
            calc u₁ * u₁ * (u₂ * u₂) * (u₁ * s₂) * r₃
                = u₁ * u₁ * ((u₂ * u₂) * u₁) * s₂ * r₃ := by simp only [Int.mul_assoc]
              _ = u₁ * u₁ * (u₁ * (u₂ * u₂)) * s₂ * r₃ := by rw [Int.mul_comm (u₂ * u₂) u₁]
              _ = u₁ * u₁ * u₁ * (u₂ * u₂ * s₂ * r₃) := by simp only [Int.mul_assoc]
          have hr : u₁ * u₁ * (u₂ * u₂) * s₁ * r₃ =
              u₁ * u₁ * s₁ * (u₂ * u₂ * r₃) := by
            calc u₁ * u₁ * (u₂ * u₂) * s₁ * r₃
                = u₁ * u₁ * ((u₂ * u₂) * s₁) * r₃ := by simp only [Int.mul_assoc]
              _ = u₁ * u₁ * (s₁ * (u₂ * u₂)) * r₃ := by rw [Int.mul_comm (u₂ * u₂) s₁]
              _ = u₁ * u₁ * s₁ * (u₂ * u₂ * r₃) := by simp only [Int.mul_assoc]
          simp only [Int.mul_add, Int.add_mul]
          rw [hs, hr, Int.mul_assoc (u₁ * u₁ * u₁) (u₂ * u₂ * u₂) t₃]
          omega

private theorem part3_order12 :
    (∀ a₁ a₂ r s : Int,
      b2Inv (a1Trans a₁ s) (a2Trans a₁ a₂ r s) - b2Inv a₁ a₂ = 12 * r) ∧
    (∀ n : Int,
      (∃ α β : Int, ∀ a₁ a₂ r s : Int, wt2Cobound α β a₁ a₂ r s = n * r) ↔
        (12 : Int) ∣ n) := by
  have hb2 : ∀ a₁ a₂ r s : Int,
      b2Inv (a1Trans a₁ s) (a2Trans a₁ a₂ r s) - b2Inv a₁ a₂ = 12 * r := by
    intro a₁ a₂ r s
    unfold b2Inv a1Trans a2Trans
    have hsq : (a₁ + 2 * s) * (a₁ + 2 * s) = a₁ * a₁ + 4 * (s * a₁) + 4 * (s * s) := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
      have hc : a₁ * (2 * s) = 2 * (s * a₁) := by
        rw [Int.mul_comm a₁ (2 * s), Int.mul_assoc]
      have hc3 : 2 * (s * (2 * s)) = 4 * (s * s) := by
        have : s * (2 * s) = 2 * (s * s) := by
          rw [← Int.mul_assoc, Int.mul_comm s 2, Int.mul_assoc]
        rw [this, ← Int.mul_assoc]
        rfl
      omega
    have h4 : 4 * (a₂ - s * a₁ + 3 * r - s * s) =
        4 * a₂ - 4 * (s * a₁) + 12 * r - 4 * (s * s) := by
      simp only [Int.mul_sub, Int.mul_add]
      omega
    omega
  refine ⟨hb2, ?_⟩
  intro n
  constructor
  · rintro ⟨α, β, h⟩
    have h1 := h 0 0 0 1
    have h2 := h 0 0 1 0
    unfold wt2Cobound a1Trans a2Trans at h1 h2
    refine ⟨α, ?_⟩
    omega
  · rintro ⟨k, rfl⟩
    refine ⟨k, 4 * k, ?_⟩
    intro a₁ a₂ r s
    have h0 := hb2 a₁ a₂ r s
    unfold wt2Cobound b2Inv at *
    have hmul : k * (a1Trans a₁ s * a1Trans a₁ s + 4 * a2Trans a₁ a₂ r s - (a₁ * a₁ + 4 * a₂)) =
        k * (12 * r) := by
      rw [h0]
    simp only [Int.mul_sub, Int.mul_add] at hmul
    have hc1 : 4 * k * a2Trans a₁ a₂ r s = k * (4 * a2Trans a₁ a₂ r s) := by
      rw [Int.mul_comm 4 k, Int.mul_assoc]
    have hc2 : 4 * k * a₂ = k * (4 * a₂) := by
      rw [Int.mul_comm 4 k, Int.mul_assoc]
    have hc3 : 12 * k * r = k * (12 * r) := by
      rw [Int.mul_comm 12 k, Int.mul_assoc]
    simp only [Int.mul_assoc] at hc1 hc2 hc3 hmul ⊢
    omega

private theorem part4_order2 :
    (∀ a₁ s : Int, a1Trans a₁ s - a₁ = 2 * s) ∧
    (∀ n : Int,
      (∃ α : Int, ∀ a₁ s : Int, wt1Cobound α a₁ s = n * s) ↔
        (2 : Int) ∣ n) := by
  refine ⟨fun a₁ s => by unfold a1Trans; omega, ?_⟩
  intro n
  constructor
  · rintro ⟨α, h⟩
    have h1 := h 0 1
    unfold wt1Cobound a1Trans at h1
    refine ⟨α, ?_⟩
    omega
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    intro a₁ s
    unfold wt1Cobound a1Trans
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm k 2, Int.mul_assoc]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_386220.main :=
  ⟨part1_sl2_cocycle, part2_weier_groupoid, part3_order12, part4_order2⟩
