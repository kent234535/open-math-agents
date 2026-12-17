import OMAStatements.S_mo_208468

open OMA.S_mo_208468

private lemma weight_ext {x y : Weight} (h1 : x.w1 = y.w1) (h2 : x.w2 = y.w2) :
    x = y := by
  cases x
  cases y
  simp only at h1 h2
  subst h1
  subst h2
  rfl

private lemma weyl_unique_dominant (μ lam : Weight) (w : WeylC2)
    (hμ : IsDominantAlgebraic μ)
    (hhol : IsHolomorphicDS lam)
    (hact : w.act lam = Weight.add μ rho) :
    lam = Weight.add μ rho := by
  rcases hμ with ⟨hμ12, hμ2⟩
  rcases hhol with ⟨⟨_, hlam12⟩, hlam2⟩
  have h1 : (w.act lam).w1 = μ.w1 + 2 := congrArg Weight.w1 hact
  have h2 : (w.act lam).w2 = μ.w2 + 1 := congrArg Weight.w2 hact
  cases w with
  | mk sw s1 s2 =>
    cases sw <;> cases s1 <;> cases s2 <;>
      dsimp [WeylC2.act] at h1 h2
    · exact weight_ext h1 h2
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

private lemma mu_add_rho_is_cohom_hol (μ : Weight) (hμ : IsDominantAlgebraic μ) :
    IsCohomological μ (Weight.add μ rho) ∧ IsHolomorphicDS (Weight.add μ rho) := by
  rcases hμ with ⟨hμ12, hμ2⟩
  have hds : IsDiscreteSeriesParam (Weight.add μ rho) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> dsimp [Weight.add, rho] <;> omega
  refine ⟨⟨hds, ⟨⟨false, false, false⟩, rfl⟩⟩, ⟨hds, ?_⟩⟩
  dsimp [Weight.add, rho]
  omega

private lemma blattner_of_mu_add_rho (μ : Weight) :
    blattnerParam (Weight.add μ rho) = ⟨μ.w1 + 3, μ.w2 + 3⟩ := by
  apply weight_ext <;> dsimp [blattnerParam, Weight.add, rho, rhoNMinusRhoC] <;> omega

private lemma cohom_hol_characterization (μ lam : Weight)
    (hμ : IsDominantAlgebraic μ)
    (hcoh : IsCohomological μ lam)
    (hhol : IsHolomorphicDS lam) :
    lam = Weight.add μ rho ∧ blattnerParam lam = ⟨μ.w1 + 3, μ.w2 + 3⟩ := by
  rcases hcoh with ⟨_, w, hact⟩
  have heq : lam = Weight.add μ rho := weyl_unique_dominant μ lam w hμ hhol hact
  refine ⟨heq, ?_⟩
  rw [heq]
  exact blattner_of_mu_add_rho μ

private lemma cohom_hol_exists_unique (μ : Weight) (hμ : IsDominantAlgebraic μ) :
    ∃ lam : Weight,
      (IsCohomological μ lam ∧ IsHolomorphicDS lam) ∧
      ∀ lam' : Weight, IsCohomological μ lam' ∧ IsHolomorphicDS lam' → lam' = lam := by
  refine ⟨Weight.add μ rho, mu_add_rho_is_cohom_hol μ hμ, ?_⟩
  intro lam' ⟨hcoh, hhol⟩
  exact (cohom_hol_characterization μ lam' hμ hcoh hhol).1

private lemma trivial_coeff_case (lam : Weight)
    (hcoh : IsCohomological ⟨0, 0⟩ lam) (hhol : IsHolomorphicDS lam) :
    lam = ⟨2, 1⟩ ∧ blattnerParam lam = ⟨3, 3⟩ := by
  have hμ : IsDominantAlgebraic ⟨0, 0⟩ := ⟨Int.le_refl 0, Int.le_refl 0⟩
  exact cohom_hol_characterization ⟨0, 0⟩ lam hμ hcoh hhol

theorem OMA.solution : type_of% @OMA.S_mo_208468.main :=
  ⟨cohom_hol_exists_unique,
   cohom_hol_characterization,
   trivial_coeff_case⟩
