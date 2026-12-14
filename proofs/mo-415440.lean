import OMAStatements.S_mo_415440

private lemma five_lemma_group
    {A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ : Type*}
    [Group A₁] [Group B₁] [Group C₁] [Group D₁] [Group E₁]
    [Group A₂] [Group B₂] [Group C₂] [Group D₂] [Group E₂]
    (f₁ : A₁ →* B₁) (g₁ : B₁ →* C₁) (h₁ : C₁ →* D₁) (k₁ : D₁ →* E₁)
    (f₂ : A₂ →* B₂) (g₂ : B₂ →* C₂) (h₂ : C₂ →* D₂) (k₂ : D₂ →* E₂)
    (α : A₁ →* A₂) (β : B₁ →* B₂) (γ : C₁ →* C₂) (δ : D₁ →* D₂) (ε : E₁ →* E₂)
    (he₁ : f₁.range = g₁.ker) (he₂ : g₁.range = h₁.ker) (he₃ : h₁.range = k₁.ker)
    (hf₁ : f₂.range = g₂.ker) (hf₂ : g₂.range = h₂.ker) (hf₃ : h₂.range = k₂.ker)
    (hc₁ : β.comp f₁ = f₂.comp α)
    (hc₂ : γ.comp g₁ = g₂.comp β)
    (hc₃ : δ.comp h₁ = h₂.comp γ)
    (hc₄ : ε.comp k₁ = k₂.comp δ)
    (hα : Function.Surjective α)
    (hβ : Function.Bijective β)
    (hδ : Function.Bijective δ)
    (hε : Function.Injective ε) :
    Function.Bijective γ := by
  have hinj : Function.Injective γ := by
    intro c₁ c₂ hγ
    set c : C₁ := c₁ * c₂⁻¹
    have hc : γ c = 1 := by
      change γ (c₁ * c₂⁻¹) = 1
      rw [map_mul, map_inv, hγ, mul_inv_cancel]
    have hδhc : δ (h₁ c) = 1 := by
      have hcomm := DFunLike.congr_fun hc₃ c
      change δ (h₁ c) = h₂ (γ c) at hcomm
      rw [hcomm, hc, map_one]
    have hh1c : h₁ c = 1 := hδ.1 (hδhc.trans (map_one δ).symm)
    have hmem : c ∈ h₁.ker := hh1c
    rw [← he₂] at hmem
    rcases hmem with ⟨b, hb⟩
    have hg2 : g₂ (β b) = 1 := by
      have hcomm := DFunLike.congr_fun hc₂ b
      change γ (g₁ b) = g₂ (β b) at hcomm
      rw [← hcomm, hb, hc]
    have hbmem : β b ∈ g₂.ker := hg2
    rw [← hf₁] at hbmem
    rcases hbmem with ⟨a₂, ha₂⟩
    rcases hα a₂ with ⟨a₁, rfl⟩
    have hβeq : β (f₁ a₁) = β b := by
      have hcomm := DFunLike.congr_fun hc₁ a₁
      change β (f₁ a₁) = f₂ (α a₁) at hcomm
      exact hcomm.trans ha₂
    have hbf : f₁ a₁ = b := hβ.1 hβeq
    have hf1mem : f₁ a₁ ∈ g₁.ker := by
      rw [← he₁]
      exact ⟨a₁, rfl⟩
    have hc1 : c = 1 := by
      rw [← hb, ← hbf]
      exact hf1mem
    exact mul_inv_eq_one.mp hc1
  have hsurj : Function.Surjective γ := by
    intro c₂
    have hk2 : k₂ (h₂ c₂) = 1 := by
      have hmem : h₂ c₂ ∈ k₂.ker := by
        rw [← hf₃]
        exact ⟨c₂, rfl⟩
      exact hmem
    rcases hδ.2 (h₂ c₂) with ⟨d₁, hd₁⟩
    have hk1 : k₁ d₁ = 1 := by
      apply hε
      have hcomm := DFunLike.congr_fun hc₄ d₁
      change ε (k₁ d₁) = k₂ (δ d₁) at hcomm
      rw [hcomm, hd₁, hk2, map_one]
    have hdmem : d₁ ∈ k₁.ker := hk1
    rw [← he₃] at hdmem
    rcases hdmem with ⟨c₁, hc₁'⟩
    have hh2 : h₂ (c₂ * (γ c₁)⁻¹) = 1 := by
      rw [map_mul, map_inv]
      have hcomm := DFunLike.congr_fun hc₃ c₁
      change δ (h₁ c₁) = h₂ (γ c₁) at hcomm
      rw [← hcomm, hc₁', hd₁, mul_inv_cancel]
    have hcmem : c₂ * (γ c₁)⁻¹ ∈ h₂.ker := hh2
    rw [← hf₂] at hcmem
    rcases hcmem with ⟨b₂, hb₂⟩
    rcases hβ.2 b₂ with ⟨b₁, rfl⟩
    refine ⟨g₁ b₁ * c₁, ?_⟩
    rw [map_mul]
    have hcomm := DFunLike.congr_fun hc₂ b₁
    change γ (g₁ b₁) = g₂ (β b₁) at hcomm
    rw [hcomm, hb₂, inv_mul_cancel_right]
  exact ⟨hinj, hsurj⟩

theorem OMA.solution : type_of% @OMA.S_mo_415440.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _
    refine ⟨?_, ?_⟩
    · constructor
      · intro hperf
        refine ⟨fun x y => ?_⟩
        induction x using Quot.inductionOn with
        | _ a =>
          induction y using Quot.inductionOn with
          | _ b =>
            have ha : a ∈ (Abelianization.of (G := P)).ker := by
              rw [Abelianization.ker_of, hperf]
              trivial
            have hb : b ∈ (Abelianization.of (G := P)).ker := by
              rw [Abelianization.ker_of, hperf]
              trivial
            change Abelianization.of a = Abelianization.of b
            rw [ha, hb]
      · intro hsub
        rw [eq_top_iff]
        intro p _
        rw [← Abelianization.ker_of]
        exact @Subsingleton.elim _ hsub (Abelianization.of p) 1
    · intro hperf A _ φ
      ext p
      have hp : p ∈ (Abelianization.of (G := P)).ker := by
        rw [Abelianization.ker_of, hperf]
        trivial
      have h1 : Abelianization.of p = 1 := hp
      rw [← Abelianization.lift_apply_of φ p, h1, map_one, MonoidHom.one_apply]
  · intro P G Q H _ _ _ _ i q hiq α
    ext p
    have hp : i p ∈ q.ker := by
      rw [← hiq]
      exact ⟨p, rfl⟩
    have hqp : q (i p) = 1 := hp
    simp only [MonoidHom.comp_apply, hqp, map_one, MonoidHom.one_apply]
  · intro P G Q _ _ _ i q hinj hiq
    let φ : P →* q.ker :=
      { toFun := fun p => ⟨i p, by rw [← hiq]; exact ⟨p, rfl⟩⟩
        map_one' := Subtype.ext (map_one i)
        map_mul' := fun x y => Subtype.ext (map_mul i x y) }
    refine ⟨MulEquiv.ofBijective φ ⟨fun x y h => hinj (congrArg Subtype.val h), fun ⟨g, hg⟩ => ?_⟩⟩
    have hmem : g ∈ i.range := hiq.symm ▸ hg
    rcases hmem with ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  · intro A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ _ _ _ _ _ _ _ _ _ _
      f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ α β γ δ ε he₁ he₂ he₃ hf₁ hf₂ hf₃ hc₁ hc₂ hc₃ hc₄ hα hβ hδ hε
    exact five_lemma_group f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ α β γ δ ε
      he₁ he₂ he₃ hf₁ hf₂ hf₃ hc₁ hc₂ hc₃ hc₄ hα hβ hδ hε
