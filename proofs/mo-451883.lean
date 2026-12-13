import OMAStatements.S_mo_451883

open OMA.S_mo_451883

private lemma mul_hom_one {G H : Type} [Group G] [Group H]
    {f : G → H} (hf : ∀ x y, f (x * y) = f x * f y) : f 1 = 1 := by
  have h : f 1 * f 1 = f 1 * 1 := by rw [← hf 1 1, mul_one, mul_one]
  exact mul_left_cancel h

private lemma mul_hom_inv {G H : Type} [Group G] [Group H]
    {f : G → H} (hf : ∀ x y, f (x * y) = f x * f y) (x : G) : f x⁻¹ = (f x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hf x⁻¹ x, inv_mul_cancel, mul_hom_one hf]

private lemma add_mul_hom_zero {A E : Type} [AddCommGroup A] [Group E]
    {ι : A → E} (hι : ∀ a b, ι (a + b) = ι a * ι b) : ι 0 = 1 := by
  have h : ι 0 * ι 0 = ι 0 * 1 := by rw [← hι 0 0, add_zero, mul_one]
  exact mul_left_cancel h

private lemma add_mul_hom_neg {A E : Type} [AddCommGroup A] [Group E]
    {ι : A → E} (hι : ∀ a b, ι (a + b) = ι a * ι b) (a : A) : ι (-a) = (ι a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hι (-a) a, neg_add_cancel, add_mul_hom_zero hι]

private lemma add_hom_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ a b, f (a + b) = f a + f b) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by rw [← hf 0 0, add_zero, add_zero]
  exact add_left_cancel h

private lemma add_hom_nsmul {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ a b, f (a + b) = f a + f b) :
    ∀ (n : ℕ) (a : A), f (n • a) = n • f a
  | 0, a => by rw [zero_nsmul, zero_nsmul, add_hom_zero hf]
  | n + 1, a => by rw [succ_nsmul, succ_nsmul, hf, add_hom_nsmul hf n a]

private lemma add_hom_sum {ι A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ a b, f (a + b) = f a + f b) (s : Finset ι) (g : ι → A) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, add_hom_zero hf]
  · intro x t hxt ih
    rw [Finset.sum_insert hxt, Finset.sum_insert hxt, hf, ih]

private lemma ext_part1 {G A E R : Type} [Group G] [AddCommGroup A] [Group E] [Group R]
    {actA : G → A → A} {actE : G → E → E} {actR : G → R → R}
    {ι : A → E} {π : E → R} {s : R → E}
    (hExt : IsEquivExt actA actE actR ι π)
    (hSplit : IsSplitting π s) :
    ∃ (rho : R → A → A) (c : G → R → A),
      (∀ r a, ι (rho r a) = s r * ι a * (s r)⁻¹) ∧
      (∀ h r, ι (c h r) = actE h (s r) * (s (actR h r))⁻¹) ∧
      IsAddGroupAct rho ∧
      (∀ h r₁ r₂, c h (r₁ * r₂) = c h r₁ + rho (actR h r₁) (c h r₂)) ∧
      (∀ h₁ h₂ r, c (h₁ * h₂) r = actA h₁ (c h₂ r) + c h₁ (actR h₂ r)) ∧
      ((∃ s' : R → E, IsEquivSplitting actE actR π s') ↔
        (∃ d : R → A, IsOneCocycle rho d ∧
          ∀ h r, c h r = d (actR h r) - actA h (d r))) := by
  rcases hExt with ⟨_, hActE, hActR, hι_hom, hι_inj, hπ_hom, hExact, hι_eq, hπ_eq⟩
  rcases hSplit with ⟨hs_hom, hπs⟩
  have hπ_ι : ∀ a : A, π (ι a) = 1 := fun a => (hExact (ι a)).2 ⟨a, rfl⟩
  have hrho_ex : ∀ r a, ∃ b : A, ι b = s r * ι a * (s r)⁻¹ := by
    intro r a
    apply (hExact _).1
    rw [hπ_hom, hπ_hom, mul_hom_inv hπ_hom, hπs, hπ_ι, mul_one, mul_inv_cancel]
  let rho : R → A → A := fun r a => Classical.choose (hrho_ex r a)
  have hrho_spec : ∀ r a, ι (rho r a) = s r * ι a * (s r)⁻¹ :=
    fun r a => Classical.choose_spec (hrho_ex r a)
  have hc_ex : ∀ h r, ∃ a : A, ι a = actE h (s r) * (s (actR h r))⁻¹ := by
    intro h r
    apply (hExact _).1
    rw [hπ_hom, mul_hom_inv hπ_hom, hπ_eq, hπs, hπs, mul_inv_cancel]
  let c : G → R → A := fun h r => Classical.choose (hc_ex h r)
  have hc_spec : ∀ h r, ι (c h r) = actE h (s r) * (s (actR h r))⁻¹ :=
    fun h r => Classical.choose_spec (hc_ex h r)
  have hrho_act : IsAddGroupAct rho := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      apply hι_inj
      rw [hrho_spec, mul_hom_one hs_hom, one_mul, inv_one, mul_one]
    · intro r₁ r₂ a
      apply hι_inj
      rw [hrho_spec, hrho_spec, hrho_spec, hs_hom, mul_inv_rev]
      simp only [mul_assoc]
    · intro r a b
      apply hι_inj
      rw [hι_hom, hrho_spec, hrho_spec, hrho_spec, hι_hom]
      simp only [mul_assoc, inv_mul_cancel_left]
  have hc_R : ∀ h r₁ r₂, c h (r₁ * r₂) = c h r₁ + rho (actR h r₁) (c h r₂) := by
    intro h r₁ r₂
    apply hι_inj
    rw [hι_hom, hc_spec, hc_spec, hrho_spec, hc_spec, hs_hom, hActE.2.2, hActR.2.2, hs_hom,
      mul_inv_rev]
    rw [mul_assoc (actE h (s r₁)) (s (actR h r₁))⁻¹,
      ← mul_assoc (s (actR h r₁))⁻¹ (s (actR h r₁) * _),
      ← mul_assoc (s (actR h r₁))⁻¹ (s (actR h r₁)), inv_mul_cancel, one_mul,
      mul_assoc, mul_assoc]
  have hc_G : ∀ h₁ h₂ r, c (h₁ * h₂) r = actA h₁ (c h₂ r) + c h₁ (actR h₂ r) := by
    intro h₁ h₂ r
    apply hι_inj
    rw [hι_hom, hc_spec, hι_eq, hc_spec, hc_spec, hActE.2.1, hActR.2.1, hActE.2.2,
      mul_hom_inv (hActE.2.2 h₁)]
    rw [mul_assoc (actE h₁ (actE h₂ (s r))),
      ← mul_assoc (actE h₁ (s (actR h₂ r)))⁻¹ (actE h₁ (s (actR h₂ r))),
      inv_mul_cancel, one_mul]
  have hiff : (∃ s' : R → E, IsEquivSplitting actE actR π s') ↔
      (∃ d : R → A, IsOneCocycle rho d ∧ ∀ h r, c h r = d (actR h r) - actA h (d r)) := by
    constructor
    · rintro ⟨s', ⟨hs'_hom, hπs'⟩, hs'_eq⟩
      have hd_ex : ∀ r, ∃ a : A, ι a = s' r * (s r)⁻¹ := by
        intro r
        apply (hExact _).1
        rw [hπ_hom, mul_hom_inv hπ_hom, hπs', hπs, mul_inv_cancel]
      let d : R → A := fun r => Classical.choose (hd_ex r)
      have hd_spec : ∀ r, ι (d r) = s' r * (s r)⁻¹ := fun r => Classical.choose_spec (hd_ex r)
      refine ⟨d, ?_, ?_⟩
      · intro r₁ r₂
        apply hι_inj
        rw [hι_hom, hd_spec, hd_spec, hrho_spec, hd_spec, hs'_hom, hs_hom, mul_inv_rev]
        rw [mul_assoc (s' r₁) (s r₁)⁻¹, ← mul_assoc (s r₁)⁻¹ (s r₁ * _),
          ← mul_assoc (s r₁)⁻¹ (s r₁), inv_mul_cancel, one_mul, mul_assoc, mul_assoc]
      · intro h r
        apply hι_inj
        rw [sub_eq_add_neg, add_comm (d (actR h r)), hι_hom, add_mul_hom_neg hι_hom,
          hι_eq, hd_spec, hd_spec, hc_spec, hActE.2.2, mul_hom_inv (hActE.2.2 h),
          mul_inv_rev, inv_inv, hs'_eq]
        rw [mul_assoc (actE h (s r)) (actE h (s' r))⁻¹,
          ← mul_assoc (actE h (s' r))⁻¹ (actE h (s' r)), inv_mul_cancel, one_mul]
    · rintro ⟨d, hd_coc, hd_cob⟩
      let s' : R → E := fun r => ι (d r) * s r
      refine ⟨s', ⟨?_, ?_⟩, ?_⟩
      · intro r₁ r₂
        dsimp only [s']
        rw [hd_coc, hι_hom, hrho_spec, hs_hom]
        rw [mul_assoc (ι (d r₁)), mul_assoc (s r₁ * ι (d r₂)) (s r₁)⁻¹,
          ← mul_assoc (s r₁)⁻¹ (s r₁), inv_mul_cancel, one_mul,
          ← mul_assoc, ← mul_assoc, mul_assoc (ι (d r₁) * s r₁)]
      · intro r
        dsimp only [s']
        rw [hπ_hom, hπ_ι, hπs, one_mul]
      · intro h r
        dsimp only [s']
        rw [hActE.2.2, ← hι_eq]
        have hstep : actE h (s r) = ι (c h r) * s (actR h r) := by
          rw [hc_spec, mul_assoc, inv_mul_cancel, mul_one]
        rw [hstep, ← mul_assoc, ← hι_hom, hd_cob h r, add_sub_cancel]
  exact ⟨rho, c, hrho_spec, hc_spec, hrho_act, hc_R, hc_G, hiff⟩

theorem OMA.solution : type_of% @OMA.S_mo_451883.main := by
  refine ⟨?_, ?_, ?_⟩
  -- Part 1: Cohomological obstruction criterion
  · intro G A E R _ _ _ _ actA actE actR ι π s hExt hSplit
    exact ext_part1 hExt hSplit
  -- Part 2: Positive averaging theorem for finite G and uniquely |G|-divisible A
  · intro G A E R _ _ _ _ _ actA actE actR ι π s hExt hSplit hDiv
    rcases ext_part1 hExt hSplit with ⟨rho, c, _, _, hrho_act, hc_R, hc_G, hiff⟩
    rcases hDiv with ⟨divG, hdiv_r, hdiv_l⟩
    have hdiv_add : ∀ a b : A, divG (a + b) = divG a + divG b := by
      intro a b
      rw [← hdiv_l (divG a + divG b), nsmul_add, hdiv_r, hdiv_r]
    have hdiv_comm : ∀ (φ : A → A), (∀ a b, φ (a + b) = φ a + φ b) →
        ∀ a : A, φ (divG a) = divG (φ a) := by
      intro φ hφ a
      rw [← hdiv_l (φ (divG a)), ← add_hom_nsmul hφ, hdiv_r]
    have hActR := hExt.2.2.1
    have hActA := hExt.1
    let d : R → A := fun r => divG (∑ k : G, c k (actR k⁻¹ r))
    apply hiff.2
    refine ⟨d, ?_, ?_⟩
    · intro r₁ r₂
      dsimp only [d]
      have hterm : ∀ k : G,
          c k (actR k⁻¹ (r₁ * r₂)) = c k (actR k⁻¹ r₁) + rho r₁ (c k (actR k⁻¹ r₂)) := by
        intro k
        rw [hActR.2.2, hc_R, ← hActR.2.1, mul_inv_cancel, hActR.1]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← add_hom_sum (hrho_act.2.2 r₁), hdiv_add,
        hdiv_comm (rho r₁) (hrho_act.2.2 r₁)]
    · intro h r
      dsimp only [d]
      have hbij : ∑ k : G, c k (actR k⁻¹ (actR h r)) =
          ∑ k : G, c (h * k) (actR (h * k)⁻¹ (actR h r)) := by
        symm
        refine Finset.sum_bijective (fun k : G => h * k) ?_ ?_ ?_
        · refine ⟨fun k₁ k₂ hk => mul_left_cancel hk, fun k => ⟨h⁻¹ * k, ?_⟩⟩
          dsimp only
          rw [← mul_assoc, mul_inv_cancel, one_mul]
        · intro k
          exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩
        · intro k _
          rfl
      have hterm : ∀ k : G,
          c (h * k) (actR (h * k)⁻¹ (actR h r)) = actA h (c k (actR k⁻¹ r)) + c h r := by
        intro k
        have harg : actR (h * k)⁻¹ (actR h r) = actR k⁻¹ r := by
          rw [← hActR.2.1, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        rw [harg, hc_G, ← hActR.2.1, mul_inv_cancel, hActR.1]
      rw [hbij]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        ← add_hom_sum (hActA.2.2 h), hdiv_add, hdiv_l,
        ← hdiv_comm (actA h) (hActA.2.2 h), add_comm, add_sub_cancel_right]
  -- Part 3: Explicit characteristic-2 counterexample on ZMod 2
  · let G : Type := Multiplicative (ZMod 2)
    let A : Type := ZMod 2
    let R : Type := Multiplicative (ZMod 2)
    let E : Type := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    let actA : G → A → A := fun _ a => a
    let actR : G → R → R := fun _ r => r
    let actE : G → E → E := fun h x =>
      (Multiplicative.ofAdd (Multiplicative.toAdd x.1 +
        Multiplicative.toAdd h * Multiplicative.toAdd x.2), x.2)
    let ι : A → E := fun a => (Multiplicative.ofAdd a, 1)
    let π : E → R := fun x => x.2
    refine ⟨G, A, E, R, inferInstance, inferInstance, inferInstance, inferInstance,
      actA, actE, actR, ι, π, ?_, ?_, ?_⟩
    · refine ⟨⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
        ⟨?_, ?_, ?_⟩,
        ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x
        ext
        · dsimp only [actE]
          change Multiplicative.toAdd x.1 + (0 : ZMod 2) * Multiplicative.toAdd x.2 =
            Multiplicative.toAdd x.1
          rw [zero_mul, add_zero]
        · rfl
      · intro g₁ g₂ x
        ext
        · dsimp only [actE]
          change Multiplicative.toAdd x.1 +
            (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) * Multiplicative.toAdd x.2 =
            (Multiplicative.toAdd x.1 + Multiplicative.toAdd g₂ * Multiplicative.toAdd x.2) +
            Multiplicative.toAdd g₁ * Multiplicative.toAdd x.2
          rw [add_mul, add_comm (Multiplicative.toAdd g₁ * Multiplicative.toAdd x.2), add_assoc]
        · rfl
      · intro g x y
        ext
        · dsimp only [actE]
          change (Multiplicative.toAdd x.1 + Multiplicative.toAdd y.1) +
            Multiplicative.toAdd g * (Multiplicative.toAdd x.2 + Multiplicative.toAdd y.2) =
            (Multiplicative.toAdd x.1 + Multiplicative.toAdd g * Multiplicative.toAdd x.2) +
            (Multiplicative.toAdd y.1 + Multiplicative.toAdd g * Multiplicative.toAdd y.2)
          rw [mul_add, add_assoc, ← add_assoc (Multiplicative.toAdd y.1),
            add_comm (Multiplicative.toAdd y.1), add_assoc, ← add_assoc]
        · rfl
      · intro a b
        ext
        · rfl
        · change (1 : R) = 1 * 1
          rw [mul_one]
      · intro a b hab
        exact congrArg (fun x : E => Multiplicative.toAdd x.1) hab
      · intro x y; rfl
      · intro x
        constructor
        · intro hx
          refine ⟨Multiplicative.toAdd x.1, ?_⟩
          ext
          · rfl
          · exact hx.symm
        · rintro ⟨a, rfl⟩; rfl
      · intro h a
        ext
        · dsimp only [ι, actA, actE]
          change a = a + Multiplicative.toAdd h * (0 : ZMod 2)
          rw [mul_zero, add_zero]
        · rfl
      · intro h x; rfl
    · refine ⟨fun r => (1, r), ?_, fun _ => rfl⟩
      intro r₁ r₂
      ext
      · change (1 : Multiplicative (ZMod 2)) = 1 * 1
        rw [mul_one]
      · rfl
    · rintro ⟨s', ⟨_, hπs'⟩, hs'_eq⟩
      let h₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
      let r₁ : R := Multiplicative.ofAdd (1 : ZMod 2)
      have heq := congrArg (fun x : E => Multiplicative.toAdd x.1) (hs'_eq h₁ r₁)
      dsimp only [actR, actE] at heq
      have h2 : (s' r₁).2 = r₁ := hπs' r₁
      rw [h2] at heq
      change Multiplicative.toAdd (s' r₁).1 =
        Multiplicative.toAdd (s' r₁).1 + (1 : ZMod 2) * (1 : ZMod 2) at heq
      rw [mul_one] at heq
      have h01 : (0 : ZMod 2) = 1 := add_left_cancel (by rw [add_zero]; exact heq)
      exact absurd h01 (by decide)
