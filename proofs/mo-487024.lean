import OMAStatements.S_mo_487024

open OMA.S_mo_487024

private lemma map_sub_of_linear {K M N : Type} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M → N)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsmul : ∀ c : K, ∀ a, f (c • a) = c • f a)
    (a b : M) : f (a - b) = f a - f b := by
  rw [sub_eq_add_neg, hadd, ← neg_one_smul K b, hsmul, neg_one_smul, ← sub_eq_add_neg]

private theorem part1_bernstein_splitting :
    ∀ {K G Rmod Emod Pmod : Type} [Field K]
      [AddCommGroup Emod] [Module K Emod]
      [AddCommGroup Pmod] [Module K Pmod]
      (actE : G → Emod → Emod) (actP : G → Pmod → Pmod)
      (i : Rmod → Emod) (p : Emod → Pmod) (zE : Emod → Emod) (lam mu : K),
      (∀ e₁ e₂, p (e₁ + e₂) = p e₁ + p e₂) →
      (∀ c : K, ∀ e, p (c • e) = c • p e) →
      (∀ g e, p (actE g e) = actP g (p e)) →
      (∀ g e₁ e₂, actE g (e₁ + e₂) = actE g e₁ + actE g e₂) →
      (∀ g, ∀ c : K, ∀ e, actE g (c • e) = c • actE g e) →
      (∀ x, ∃ e, p e = x) →
      (∀ e, p e = 0 → ∃ y, i y = e) →
      (∀ e₁ e₂, zE (e₁ + e₂) = zE e₁ + zE e₂) →
      (∀ c : K, ∀ e, zE (c • e) = c • zE e) →
      (∀ g e, zE (actE g e) = actE g (zE e)) →
      (∀ y, zE (i y) = lam • i y) →
      (∀ e, p (zE e) = mu • p e) →
      lam ≠ mu →
      ((∀ e₁ e₂, centralProj zE lam mu (e₁ + e₂) =
          centralProj zE lam mu e₁ + centralProj zE lam mu e₂) ∧
        (∀ c : K, ∀ e, centralProj zE lam mu (c • e) = c • centralProj zE lam mu e) ∧
        (∀ g e, centralProj zE lam mu (actE g e) = actE g (centralProj zE lam mu e)) ∧
        (∀ y, centralProj zE lam mu (i y) = 0) ∧
        (∀ e, p (centralProj zE lam mu e) = p e) ∧
        (∀ e, zE (zE e - mu • e) - lam • (zE e - mu • e) = 0) ∧
        (∀ e, centralProj zE lam mu (centralProj zE lam mu e) = centralProj zE lam mu e)) ∧
      (∃ s : Pmod → Emod,
        (∀ x, p (s x) = x) ∧
        (∀ x₁ x₂, s (x₁ + x₂) = s x₁ + s x₂) ∧
        (∀ c : K, ∀ x, s (c • x) = c • s x) ∧
        (∀ g x, s (actP g x) = actE g (s x))) := by
  intro K G Rmod Emod Pmod _ _ _ _ _ actE actP i p zE lam mu
    hp_add hp_smul hp_act hactE_add hactE_smul hsurj hexact
    hz_add hz_smul hz_act hz_i hz_p hne
  have hdiff : mu - lam ≠ 0 := by
    intro h
    exact hne (sub_eq_zero.mp h).symm
  have hT_add : ∀ e₁ e₂, centralProj zE lam mu (e₁ + e₂) =
      centralProj zE lam mu e₁ + centralProj zE lam mu e₂ := by
    intro e₁ e₂
    unfold centralProj
    rw [hz_add, smul_add, ← sub_add_sub_comm, smul_add]
  have hT_smul : ∀ c : K, ∀ e, centralProj zE lam mu (c • e) =
      c • centralProj zE lam mu e := by
    intro c e
    unfold centralProj
    rw [hz_smul, smul_smul, mul_comm lam c, ← smul_smul, ← smul_sub,
      smul_smul, mul_comm (mu - lam)⁻¹ c, ← smul_smul]
  have hT_sub : ∀ e₁ e₂, centralProj zE lam mu (e₁ - e₂) =
      centralProj zE lam mu e₁ - centralProj zE lam mu e₂ :=
    map_sub_of_linear (centralProj zE lam mu) hT_add hT_smul
  have hT_act : ∀ g e, centralProj zE lam mu (actE g e) =
      actE g (centralProj zE lam mu e) := by
    intro g e
    unfold centralProj
    rw [hz_act, ← hactE_smul g lam e,
      ← map_sub_of_linear (actE g) (hactE_add g) (hactE_smul g), hactE_smul]
  have hT_kill : ∀ y, centralProj zE lam mu (i y) = 0 := by
    intro y
    unfold centralProj
    rw [hz_i y, sub_self, smul_zero]
  have hp_sub : ∀ e₁ e₂, p (e₁ - e₂) = p e₁ - p e₂ :=
    map_sub_of_linear p hp_add hp_smul
  have hp_T : ∀ e, p (centralProj zE lam mu e) = p e := by
    intro e
    unfold centralProj
    rw [hp_smul, hp_sub, hz_p, hp_smul, ← sub_smul, smul_smul, inv_mul_cancel₀ hdiff, one_smul]
  have hquad : ∀ e, zE (zE e - mu • e) - lam • (zE e - mu • e) = 0 := by
    intro e
    have hker : p (zE e - mu • e) = 0 := by
      rw [hp_sub, hz_p, hp_smul, sub_self]
    rcases hexact (zE e - mu • e) hker with ⟨y, hy⟩
    rw [← hy, hz_i y, sub_self]
  have hT_well : ∀ e₁ e₂, p e₁ = p e₂ → centralProj zE lam mu e₁ = centralProj zE lam mu e₂ := by
    intro e₁ e₂ heq
    have hker : p (e₁ - e₂) = 0 := by rw [hp_sub, heq, sub_self]
    rcases hexact (e₁ - e₂) hker with ⟨y, hy⟩
    have hzero : centralProj zE lam mu e₁ - centralProj zE lam mu e₂ = 0 := by
      rw [← hT_sub, ← hy, hT_kill y]
    exact sub_eq_zero.mp hzero
  have hT_idem : ∀ e, centralProj zE lam mu (centralProj zE lam mu e) =
      centralProj zE lam mu e := by
    intro e
    exact hT_well (centralProj zE lam mu e) e (hp_T e)
  refine ⟨⟨hT_add, hT_smul, hT_act, hT_kill, hp_T, hquad, hT_idem⟩, ?_⟩
  let s : Pmod → Emod := fun x => centralProj zE lam mu (Classical.choose (hsurj x))
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hp_T _).trans (Classical.choose_spec (hsurj x))
  · intro x₁ x₂
    have hp12 : p (Classical.choose (hsurj (x₁ + x₂))) =
        p (Classical.choose (hsurj x₁) + Classical.choose (hsurj x₂)) := by
      rw [hp_add, Classical.choose_spec (hsurj (x₁ + x₂)),
        Classical.choose_spec (hsurj x₁), Classical.choose_spec (hsurj x₂)]
    exact (hT_well _ _ hp12).trans (hT_add _ _)
  · intro c x
    have hpc : p (Classical.choose (hsurj (c • x))) =
        p (c • Classical.choose (hsurj x)) := by
      rw [hp_smul, Classical.choose_spec (hsurj (c • x)), Classical.choose_spec (hsurj x)]
    exact (hT_well _ _ hpc).trans (hT_smul c _)
  · intro g x
    have hpg : p (Classical.choose (hsurj (actP g x))) =
        p (actE g (Classical.choose (hsurj x))) := by
      rw [hp_act, Classical.choose_spec (hsurj (actP g x)), Classical.choose_spec (hsurj x)]
    exact (hT_well _ _ hpg).trans (hT_act g _)

private theorem part2_gl2_orbit_sep :
    ∀ {K : Type} [Field K] (a₁ a₂ b₁ b₂ : K),
      (a₁ + a₂ = b₁ + b₂ ∧ a₁ * a₂ = b₁ * b₂) ↔
        ((a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁)) := by
  intro K _ a₁ a₂ b₁ b₂
  constructor
  · rintro ⟨hsum, hprod⟩
    have hfac : (a₁ - b₁) * (a₁ - b₂) = 0 := by
      calc (a₁ - b₁) * (a₁ - b₂)
          = (a₁ * a₁ - a₁ * b₂) - (a₁ * b₁ - b₁ * b₂) := by
              rw [sub_mul, mul_sub, mul_sub, mul_comm b₁ a₁]
        _ = a₁ * a₁ + (-(a₁ * b₂) + (-(a₁ * b₁) + b₁ * b₂)) := by
              rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
                add_comm (b₁ * b₂), add_assoc]
        _ = a₁ * a₁ + (-(a₁ * b₁ + a₁ * b₂) + b₁ * b₂) := by
              rw [neg_add_rev, add_assoc]
        _ = a₁ * a₁ - a₁ * (b₁ + b₂) + b₁ * b₂ := by
              rw [mul_add, sub_eq_add_neg, add_assoc]
        _ = a₁ * a₁ - a₁ * (a₁ + a₂) + a₁ * a₂ := by rw [← hsum, ← hprod]
        _ = 0 := by
              rw [mul_add, sub_eq_add_neg, neg_add_rev, add_comm (-(a₁ * a₂)),
                ← add_assoc, add_neg_cancel, zero_add, neg_add_cancel]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have ha1 : a₁ = b₁ := sub_eq_zero.mp h1
      left
      refine ⟨ha1, ?_⟩
      rw [ha1] at hsum
      exact add_left_cancel hsum
    · have ha1 : a₁ = b₂ := sub_eq_zero.mp h2
      right
      refine ⟨ha1, ?_⟩
      rw [ha1, add_comm b₁ b₂] at hsum
      exact add_left_cancel hsum
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩

private theorem part3_jordan_nonsplit :
    ∀ {K : Type} [Field K] (lam : K),
      (∀ x : K, jordanAction lam (x, 0) = (lam * x, 0)) ∧
      (∀ v : K × K, (jordanAction lam v).2 = lam * v.2) ∧
      ¬ (∃ s : K → K × K,
        (∀ y : K, (s y).2 = y) ∧
        (∀ y : K, jordanAction lam (s y) = (lam * (s y).1, lam * (s y).2))) := by
  intro K _ lam
  refine ⟨?_, fun _ => rfl, ?_⟩
  · intro x
    unfold jordanAction
    rw [add_zero, mul_zero]
  · rintro ⟨s, hp, heq⟩
    have hfst := congrArg Prod.fst (heq 1)
    unfold jordanAction at hfst
    rw [hp 1] at hfst
    have h10 : (1 : K) = 0 := by
      have : lam * (s 1).1 + 1 = lam * (s 1).1 + 0 := by
        rw [add_zero]
        exact hfst
      exact add_left_cancel this
    exact one_ne_zero h10

theorem OMA.solution : type_of% @OMA.S_mo_487024.main :=
  ⟨part1_bernstein_splitting, part2_gl2_orbit_sep, part3_jordan_nonsplit⟩
