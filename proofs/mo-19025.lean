import OMAStatements.S_mo_19025

/-!
# Proof of OMA.S_mo_19025.main

We refute question 3 of MathOverflow 19025 using `M = ℝ`, `M' = [0, ∞)` (`Set.Ici (0 : ℝ)`),
`f x = |x|`, and `g y = y * cos (π * y)`. Since `ℝ` and `[0, ∞)` are convex, straight-line
homotopies witness that `g ∘ f` and `f ∘ g` are homotopic to the respective identities.
Because `g` is surjective onto `ℝ`, both `g ∘ f` and `f ∘ g` are surjective, so every iterate
has range `Set.univ` and both infinite cores equal the whole space. Neither composite is the
identity everywhere (since `f 1 = f (-1)`), and `ℝ` is not homeomorphic to `[0, ∞)` because
removing the preimage of `0` disconnects `ℝ` while removing `0` leaves `(0, ∞)` preconnected.
-/

namespace OMA.P_mo_19025

private lemma cos_two_nat_pi (n : ℕ) : Real.cos ((2 * n : ℕ) * Real.pi) = 1 := by
  have h : ((2 * n : ℕ) : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, Real.cos_nat_mul_two_pi]

private lemma cos_two_nat_succ_pi (n : ℕ) : Real.cos (((2 * n + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
  have h : (((2 * n + 1 : ℕ) : ℝ) * Real.pi) = (2 * n : ℕ) * Real.pi + Real.pi := by
    push_cast
    ring
  rw [h, Real.cos_add_pi, cos_two_nat_pi]

private lemma g_surjective :
    Function.Surjective (fun y : Set.Ici (0 : ℝ) => (y : ℝ) * Real.cos (Real.pi * (y : ℝ))) := by
  intro r
  obtain ⟨n, hn⟩ := exists_nat_ge (|r| + 1)
  let φ : ℝ → ℝ := fun t => t * Real.cos (Real.pi * t)
  have hcont : Continuous φ := by continuity
  have ha : (2 * n : ℝ) ≤ (2 * n + 1 : ℝ) := by linarith
  have hφa : φ (2 * n : ℝ) = (2 * n : ℝ) := by
    dsimp only [φ]
    rw [mul_comm Real.pi (2 * n : ℝ)]
    have hcos : Real.cos ((2 * n : ℕ) * Real.pi) = 1 := cos_two_nat_pi n
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hcos
    rw [hcos, mul_one]
  have hφb : φ (2 * n + 1 : ℝ) = -(2 * n + 1 : ℝ) := by
    dsimp only [φ]
    rw [mul_comm Real.pi (2 * n + 1 : ℝ)]
    have hcos : Real.cos (((2 * n + 1 : ℕ) : ℝ) * Real.pi) = -1 := cos_two_nat_succ_pi n
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcos
    rw [hcos, mul_neg_one]
  have hr_upper : r ≤ φ (2 * n : ℝ) := by
    rw [hφa]
    have h1 : r ≤ |r| := le_abs_self r
    have h2 : (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
    linarith
  have hr_lower : φ (2 * n + 1 : ℝ) ≤ r := by
    rw [hφb]
    have h1 : -|r| ≤ r := neg_abs_le r
    have h2 : (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
    linarith
  have hivt := intermediate_value_Icc' ha hcont.continuousOn
  have hmem : r ∈ Set.Icc (φ (2 * n + 1 : ℝ)) (φ (2 * n : ℝ)) := ⟨hr_lower, hr_upper⟩
  rcases hivt hmem with ⟨y, hyIcc, hy⟩
  have hy0 : (0 : ℝ) ≤ y := by
    have h2n : (0 : ℝ) ≤ (2 * n : ℝ) := by positivity
    exact h2n.trans hyIcc.1
  exact ⟨⟨y, hy0⟩, hy⟩

private lemma not_preconnected_compl_singleton (x₀ : ℝ) :
    ¬ IsPreconnected ({x₀}ᶜ : Set ℝ) := by
  intro hpre
  have hsub : ({x₀}ᶜ : Set ℝ) ⊆ Set.Iio x₀ ∪ Set.Ioi x₀ := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr hgt
  have hne1 : (({x₀}ᶜ : Set ℝ) ∩ Set.Iio x₀).Nonempty :=
    ⟨x₀ - 1, Set.mem_compl (by intro h; simp at h), by simp⟩
  have hne2 : (({x₀}ᶜ : Set ℝ) ∩ Set.Ioi x₀).Nonempty :=
    ⟨x₀ + 1, Set.mem_compl (by intro h; simp at h), by simp⟩
  obtain ⟨z, _, hz1, hz2⟩ := hpre (Set.Iio x₀) (Set.Ioi x₀) isOpen_Iio isOpen_Ioi hsub hne1 hne2
  linarith [Set.mem_Iio.mp hz1, Set.mem_Ioi.mp hz2]

private lemma preconnected_Ici_compl_zero :
    IsPreconnected ({⟨(0 : ℝ), Set.mem_Ici.mpr le_rfl⟩}ᶜ : Set (Set.Ici (0 : ℝ))) := by
  let p : ℝ → Set.Ici (0 : ℝ) := fun t => ⟨max t 0, Set.mem_Ici.mpr (le_max_right t 0)⟩
  have hp_cont : Continuous p := by
    refine Continuous.subtype_mk ?_ _
    continuity
  have himg : p '' Set.Ioi (0 : ℝ) =
      ({⟨(0 : ℝ), Set.mem_Ici.mpr le_rfl⟩}ᶜ : Set (Set.Ici (0 : ℝ))) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff, p]
      have ht0 : 0 < t := ht
      simp [ht0.le, ht0.ne']
    · intro hy
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff] at hy
      have hypos : 0 < (y : ℝ) := lt_of_le_of_ne (Set.mem_Ici.mp y.2) (Ne.symm hy)
      refine ⟨(y : ℝ), hypos, ?_⟩
      ext
      simp [p, hypos.le]
  rw [← himg]
  exact isPreconnected_Ioi.image p hp_cont.continuousOn

end OMA.P_mo_19025

theorem OMA.solution : type_of% @OMA.S_mo_19025.main := by
  let f : C(ℝ, Set.Ici (0 : ℝ)) :=
    ⟨fun x => ⟨|x|, Set.mem_Ici.mpr (abs_nonneg x)⟩, by continuity⟩
  let g : C(Set.Ici (0 : ℝ), ℝ) :=
    ⟨fun y => (y : ℝ) * Real.cos (Real.pi * (y : ℝ)), by continuity⟩
  refine ⟨ℝ, Set.Ici (0 : ℝ), inferInstance, inferInstance, inferInstance,
    isClosed_Ici.locallyCompactSpace, inferInstance, inferInstance, f, g, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨fun p => (1 - (p.1 : ℝ)) * g (f p.2) + (p.1 : ℝ) * p.2, by continuity⟩,
      fun x => by simp, fun x => by simp⟩⟩
  · refine ⟨⟨⟨fun p => ⟨(1 - (p.1 : ℝ)) * (f (g p.2) : ℝ) + (p.1 : ℝ) * (p.2 : ℝ),
      Set.mem_Ici.mpr (by
        have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have ht1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
        have ha : 0 ≤ (f (g p.2) : ℝ) := Set.mem_Ici.mp (f (g p.2)).2
        have hb : 0 ≤ (p.2 : ℝ) := Set.mem_Ici.mp p.2.2
        nlinarith)⟩, by continuity⟩,
      fun y => by ext; simp, fun y => by ext; simp⟩⟩
  · have hgf_surj : Function.Surjective (⇑g ∘ ⇑f) := by
      intro x
      obtain ⟨y, hy⟩ := OMA.P_mo_19025.g_surjective x
      refine ⟨(y : ℝ), ?_⟩
      have hfy : f (y : ℝ) = y := by
        ext
        simp [f, abs_of_nonneg (Set.mem_Ici.mp y.2)]
      simp only [Function.comp_apply, hfy]
      exact hy
    rintro ⟨N, _, hfix, _⟩
    have h1 : (1 : ℝ) ∈ Set.range ((⇑g ∘ ⇑f)^[N]) := (hgf_surj.iterate N).range_eq ▸ Set.mem_univ 1
    have hm1 : (-1 : ℝ) ∈ Set.range ((⇑g ∘ ⇑f)^[N]) := (hgf_surj.iterate N).range_eq ▸ Set.mem_univ (-1)
    have hfix1 : g (f 1) = 1 := hfix 1 h1
    have hfixm1 : g (f (-1)) = -1 := hfix (-1) hm1
    have hfeq : f (1 : ℝ) = f (-1 : ℝ) := by
      ext
      simp [f]
    rw [hfeq] at hfix1
    linarith
  · have hgf_surj : Function.Surjective (⇑g ∘ ⇑f) := by
      intro x
      obtain ⟨y, hy⟩ := OMA.P_mo_19025.g_surjective x
      refine ⟨(y : ℝ), ?_⟩
      have hfy : f (y : ℝ) = y := by
        ext
        simp [f, abs_of_nonneg (Set.mem_Ici.mp y.2)]
      simp only [Function.comp_apply, hfy]
      exact hy
    have hfg_surj : Function.Surjective (⇑f ∘ ⇑g) := by
      intro y
      obtain ⟨y₀, hy₀⟩ := OMA.P_mo_19025.g_surjective (y : ℝ)
      refine ⟨y₀, ?_⟩
      ext
      dsimp only [Function.comp_apply, f, g, ContinuousMap.coe_mk] at hy₀ ⊢
      rw [hy₀, abs_of_nonneg (Set.mem_Ici.mp y.2)]
    have hrange1 : ∀ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n + 1]) = Set.univ :=
      fun n => (hgf_surj.iterate (n + 1)).range_eq
    have hrange2 : ∀ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n + 1]) = Set.univ :=
      fun n => (hfg_surj.iterate (n + 1)).range_eq
    have hinter1 : (⋂ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n + 1])) = Set.univ := by
      simp only [hrange1, Set.iInter_const]
    have hinter2 : (⋂ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n + 1])) = Set.univ := by
      simp only [hrange2, Set.iInter_const]
    rw [hinter1, hinter2]
    rintro ⟨e⟩
    let h : ℝ ≃ₜ Set.Ici (0 : ℝ) :=
      (Homeomorph.Set.univ ℝ).symm.trans (e.trans (Homeomorph.Set.univ (Set.Ici (0 : ℝ))))
    let x₀ : ℝ := h.symm ⟨0, Set.mem_Ici.mpr le_rfl⟩
    have himg : h.symm '' ({⟨(0 : ℝ), Set.mem_Ici.mpr le_rfl⟩}ᶜ : Set (Set.Ici (0 : ℝ))) =
        ({x₀}ᶜ : Set ℝ) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        intro hx
        apply hy
        apply h.symm.injective
        exact hx
      · intro hx
        refine ⟨h x, ?_, h.symm_apply_apply x⟩
        intro hy
        apply hx
        have h1 : x = h.symm ⟨0, Set.mem_Ici.mpr le_rfl⟩ := by
          rw [← hy]
          exact (h.symm_apply_apply x).symm
        exact h1
    have hpre : IsPreconnected ({x₀}ᶜ : Set ℝ) := by
      rw [← himg]
      exact OMA.P_mo_19025.preconnected_Ici_compl_zero.image h.symm h.symm.continuous.continuousOn
    exact OMA.P_mo_19025.not_preconnected_compl_singleton x₀ hpre
