import OMAStatements.S_mo_330649

/-!
# Proof of MathOverflow 330649: Abelianness and Galoisness of `K(j(E))`

We prove all four parts of `OMA.S_mo_330649.main`:
1. Elementary Galois-theoretic proof that `K(j₀)/K` is automatically Galois and abelian
   whenever a commutative group `G` acts simply transitively on `X` commuting with `Gal(L/K)`.
2. Exact generalized-dihedral criterion for `L/F` to be abelian under an involution `τ`
   inverting the `G`-action on `X`.
3. Concrete non-abelian-over-`ℚ` CM Hilbert class field witness for `K = ℚ(√-23)` using the
   actual Hilbert class polynomial `H_{-23}(X) = X³ + 3491750 X² - 5151296875 X + 12771880859375`.
4. Concrete abelian-over-`ℚ` CM Hilbert class field witness for `K = ℚ(√-15)` using
   `H_{-15}(X) = X² + 191025 X - 121287375`.
-/

namespace OMA.P_mo_330649

open Polynomial OMA.S_mo_330649

/-! ## Section 1: Commuting simply-transitive abelian actions and `Gal(K(j₀)/K)` -/

section CommutingAction

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {G : Type} [CommGroup G]
variable {X : Set L} {act : G → X → X}

omit [Field L] [CommGroup G] in
private lemma act_eq_of_unique
    (hact_trans : ∀ x y : X, ∃! g : G, act g x = y)
    {g₁ g₂ : G} {x : X} (h : act g₁ x = act g₂ x) : g₁ = g₂ := by
  obtain ⟨g, _, huniq⟩ := hact_trans x (act g₁ x)
  exact (huniq g₁ rfl).trans (huniq g₂ h.symm).symm

private noncomputable def galActionHom
    (hact_one : ∀ x : X, act 1 x = x)
    (hact_mul : ∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x))
    (hact_trans : ∀ x y : X, ∃! g : G, act g x = y)
    (hX : ∀ (σ : L ≃ₐ[K] L) (x : X), σ x.1 ∈ X)
    (hcomm : ∀ (σ : L ≃ₐ[K] L) (g : G) (x : X), σ (act g x).1 = (act g ⟨σ x.1, hX σ x⟩).1)
    (j₀ : X) : (L ≃ₐ[K] L) →* G where
  toFun σ := (hact_trans j₀ ⟨σ j₀.1, hX σ j₀⟩).choose
  map_one' := by
    have h1 := (hact_trans j₀ ⟨(1 : L ≃ₐ[K] L) j₀.1, hX 1 j₀⟩).choose_spec.1
    apply act_eq_of_unique hact_trans (x := j₀)
    rw [h1, hact_one]
    ext
    rfl
  map_mul' σ₁ σ₂ := by
    set g₁₂ := (hact_trans j₀ ⟨(σ₁ * σ₂) j₀.1, hX (σ₁ * σ₂) j₀⟩).choose
    set g₁ := (hact_trans j₀ ⟨σ₁ j₀.1, hX σ₁ j₀⟩).choose
    set g₂ := (hact_trans j₀ ⟨σ₂ j₀.1, hX σ₂ j₀⟩).choose
    have hg₁₂ : act g₁₂ j₀ = ⟨(σ₁ * σ₂) j₀.1, hX (σ₁ * σ₂) j₀⟩ :=
      (hact_trans j₀ ⟨(σ₁ * σ₂) j₀.1, hX (σ₁ * σ₂) j₀⟩).choose_spec.1
    have hg₁ : act g₁ j₀ = ⟨σ₁ j₀.1, hX σ₁ j₀⟩ :=
      (hact_trans j₀ ⟨σ₁ j₀.1, hX σ₁ j₀⟩).choose_spec.1
    have hg₂ : act g₂ j₀ = ⟨σ₂ j₀.1, hX σ₂ j₀⟩ :=
      (hact_trans j₀ ⟨σ₂ j₀.1, hX σ₂ j₀⟩).choose_spec.1
    apply act_eq_of_unique hact_trans (x := j₀)
    apply Subtype.ext
    calc (act g₁₂ j₀).1
        = σ₁ (σ₂ j₀.1) := by rw [hg₁₂]; rfl
      _ = σ₁ (act g₂ j₀).1 := by rw [hg₂]
      _ = (act g₂ ⟨σ₁ j₀.1, hX σ₁ j₀⟩).1 := hcomm σ₁ g₂ j₀
      _ = (act g₂ (act g₁ j₀)).1 := by rw [hg₁]
      _ = (act (g₂ * g₁) j₀).1 := by rw [← hact_mul]
      _ = (act (g₁ * g₂) j₀).1 := by rw [mul_comm]

private lemma galActionHom_spec
    (hact_one : ∀ x : X, act 1 x = x)
    (hact_mul : ∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x))
    (hact_trans : ∀ x y : X, ∃! g : G, act g x = y)
    (hX : ∀ (σ : L ≃ₐ[K] L) (x : X), σ x.1 ∈ X)
    (hcomm : ∀ (σ : L ≃ₐ[K] L) (g : G) (x : X), σ (act g x).1 = (act g ⟨σ x.1, hX σ x⟩).1)
    (j₀ : X) (σ : L ≃ₐ[K] L) (x : X) :
    (act (galActionHom hact_one hact_mul hact_trans hX hcomm j₀ σ) x).1 = σ x.1 := by
  obtain ⟨h, hh, _⟩ := hact_trans j₀ x
  have hg : act (galActionHom hact_one hact_mul hact_trans hX hcomm j₀ σ) j₀ =
      ⟨σ j₀.1, hX σ j₀⟩ :=
    (hact_trans j₀ ⟨σ j₀.1, hX σ j₀⟩).choose_spec.1
  calc (act (galActionHom hact_one hact_mul hact_trans hX hcomm j₀ σ) x).1
      = (act (galActionHom hact_one hact_mul hact_trans hX hcomm j₀ σ) (act h j₀)).1 := by rw [← hh]
    _ = (act (galActionHom hact_one hact_mul hact_trans hX hcomm j₀ σ * h) j₀).1 := by rw [← hact_mul]
    _ = (act (h * galActionHom hact_one hact_mul hact_trans hX hcomm j₀ σ) j₀).1 := by rw [mul_comm]
    _ = (act h (act (galActionHom hact_one hact_mul hact_trans hX hcomm j₀ σ) j₀)).1 := by rw [hact_mul]
    _ = (act h ⟨σ j₀.1, hX σ j₀⟩).1 := by rw [hg]
    _ = σ (act h j₀).1 := (hcomm σ h j₀).symm
    _ = σ x.1 := by rw [hh]

private lemma mem_fixingSubgroup_adjoin_singleton_iff (j₀ : L) (σ : L ≃ₐ[K] L) :
    σ ∈ (IntermediateField.adjoin K ({j₀} : Set L)).fixingSubgroup ↔ σ j₀ = j₀ := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    exact h j₀ (IntermediateField.subset_adjoin K ({j₀} : Set L) rfl)
  · intro h x hx
    let E : IntermediateField K L :=
      { carrier := {y : L | σ y = y}
        mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
        one_mem' := by simp
        add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
        zero_mem' := by simp
        inv_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
        algebraMap_mem' := fun r => by simp }
    have hle : IntermediateField.adjoin K ({j₀} : Set L) ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (by simpa [E] using h)
    exact hle hx

private lemma fixingSubgroup_eq_ker
    (hact_one : ∀ x : X, act 1 x = x)
    (hact_mul : ∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x))
    (hact_trans : ∀ x y : X, ∃! g : G, act g x = y)
    (hX : ∀ (σ : L ≃ₐ[K] L) (x : X), σ x.1 ∈ X)
    (hcomm : ∀ (σ : L ≃ₐ[K] L) (g : G) (x : X), σ (act g x).1 = (act g ⟨σ x.1, hX σ x⟩).1)
    (j₀ : X) :
    (IntermediateField.adjoin K ({j₀.1} : Set L)).fixingSubgroup =
      (galActionHom hact_one hact_mul hact_trans hX hcomm j₀).ker := by
  ext σ
  rw [mem_fixingSubgroup_adjoin_singleton_iff, MonoidHom.mem_ker]
  constructor
  · intro hfix
    apply act_eq_of_unique hact_trans (x := j₀)
    apply Subtype.ext
    rw [galActionHom_spec, hfix, hact_one]
  · intro h1
    have hs := galActionHom_spec hact_one hact_mul hact_trans hX hcomm j₀ σ j₀
    rw [h1, hact_one] at hs
    exact hs.symm

end CommutingAction

private theorem part1_galois_abelian :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
      (G : Type) [CommGroup G] (X : Set L) (act : G → X → X),
      (∀ x : X, act 1 x = x) →
      (∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x)) →
      (∀ x y : X, ∃! g : G, act g x = y) →
      (hX : ∀ (σ : L ≃ₐ[K] L) (x : X), σ x.1 ∈ X) →
      (∀ (σ : L ≃ₐ[K] L) (g : G) (x : X), σ (act g x).1 = (act g ⟨σ x.1, hX σ x⟩).1) →
      ∀ j₀ : X,
        let M := IntermediateField.adjoin K ({j₀.1} : Set L)
        M = IntermediateField.adjoin K X ∧
        IsGalois K M ∧
        (∃ Φ : (M ≃ₐ[K] M) →* G, Function.Injective Φ) ∧
        (∀ σ₁ σ₂ : M ≃ₐ[K] M, σ₁ * σ₂ = σ₂ * σ₁) := by
  intro K L _ _ _ _ _ G _ X act hact_one hact_mul hact_trans hX hcomm j₀
  let M : IntermediateField K L := IntermediateField.adjoin K ({j₀.1} : Set L)
  let ψ : (L ≃ₐ[K] L) →* G := galActionHom hact_one hact_mul hact_trans hX hcomm j₀
  have hker : M.fixingSubgroup = ψ.ker :=
    fixingSubgroup_eq_ker hact_one hact_mul hact_trans hX hcomm j₀
  have hfixM : IntermediateField.fixedField M.fixingSubgroup = M :=
    IsGalois.fixedField_fixingSubgroup M
  have hMeq : M = IntermediateField.adjoin K X := by
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (by
        intro y hy
        simp only [Set.mem_singleton_iff] at hy
        rw [hy]
        exact IntermediateField.subset_adjoin K X j₀.2)
    · rw [← hfixM]
      apply IntermediateField.adjoin_le_iff.mpr
      intro y hy
      change y ∈ IntermediateField.fixedField M.fixingSubgroup
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      rw [hker, MonoidHom.mem_ker] at hσ
      have hs := galActionHom_spec hact_one hact_mul hact_trans hX hcomm j₀ σ ⟨y, hy⟩
      rw [hσ, hact_one] at hs
      exact hs.symm
  have hnorm : M.fixingSubgroup.Normal := by
    rw [hker]
    infer_instance
  have hGalM : IsGalois K M := by
    have h1 := IsGalois.of_fixedField_normal_subgroup M.fixingSubgroup
    rw [hfixM] at h1
    exact h1
  have hj₀M : j₀.1 ∈ M := IntermediateField.subset_adjoin K ({j₀.1} : Set L) rfl
  let Φ : (M ≃ₐ[K] M) →* G :=
    { toFun := fun μ => ψ (μ.liftNormal L)
      map_one' := by
        have hlift : ((1 : M ≃ₐ[K] M).liftNormal L) j₀.1 = j₀.1 := by
          have hc := AlgEquiv.liftNormal_commutes (1 : M ≃ₐ[K] M) L ⟨j₀.1, hj₀M⟩
          exact hc
        have hmem : (1 : M ≃ₐ[K] M).liftNormal L ∈ ψ.ker := by
          rw [← hker, mem_fixingSubgroup_adjoin_singleton_iff]
          exact hlift
        exact MonoidHom.mem_ker.mp hmem
      map_mul' := fun μ₁ μ₂ => by
        have h12 : ((μ₁ * μ₂).liftNormal L) j₀.1 =
            ((μ₁.liftNormal L) * (μ₂.liftNormal L)) j₀.1 := by
          have hc12 : ((μ₁ * μ₂).liftNormal L) j₀.1 = ((μ₁ * μ₂) ⟨j₀.1, hj₀M⟩).1 :=
            AlgEquiv.liftNormal_commutes (μ₁ * μ₂) L ⟨j₀.1, hj₀M⟩
          have hc2 : (μ₂.liftNormal L) j₀.1 = (μ₂ ⟨j₀.1, hj₀M⟩).1 :=
            AlgEquiv.liftNormal_commutes μ₂ L ⟨j₀.1, hj₀M⟩
          have hc1 : (μ₁.liftNormal L) (μ₂ ⟨j₀.1, hj₀M⟩).1 = (μ₁ (μ₂ ⟨j₀.1, hj₀M⟩)).1 :=
            AlgEquiv.liftNormal_commutes μ₁ L (μ₂ ⟨j₀.1, hj₀M⟩)
          calc ((μ₁ * μ₂).liftNormal L) j₀.1
              = ((μ₁ * μ₂) ⟨j₀.1, hj₀M⟩).1 := hc12
            _ = (μ₁ (μ₂ ⟨j₀.1, hj₀M⟩)).1 := rfl
            _ = (μ₁.liftNormal L) (μ₂ ⟨j₀.1, hj₀M⟩).1 := hc1.symm
            _ = (μ₁.liftNormal L) ((μ₂.liftNormal L) j₀.1) := by rw [hc2]
            _ = ((μ₁.liftNormal L) * (μ₂.liftNormal L)) j₀.1 := rfl
        have hdiff : ((μ₁.liftNormal L * μ₂.liftNormal L)⁻¹ * (μ₁ * μ₂).liftNormal L) j₀.1 = j₀.1 := by
          change (μ₁.liftNormal L * μ₂.liftNormal L).symm (((μ₁ * μ₂).liftNormal L) j₀.1) = j₀.1
          rw [h12]
          exact (μ₁.liftNormal L * μ₂.liftNormal L).symm_apply_apply j₀.1
        have hmem : (μ₁.liftNormal L * μ₂.liftNormal L)⁻¹ * (μ₁ * μ₂).liftNormal L ∈ ψ.ker := by
          rw [← hker, mem_fixingSubgroup_adjoin_singleton_iff]
          exact hdiff
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul] at hmem
        exact (eq_of_inv_mul_eq_one hmem).symm }
  have hΦ_inj : Function.Injective Φ := by
    intro μ₁ μ₂ heq
    have hlift_eq : (μ₁.liftNormal L) j₀.1 = (μ₂.liftNormal L) j₀.1 := by
      rw [← galActionHom_spec hact_one hact_mul hact_trans hX hcomm j₀ (μ₁.liftNormal L) j₀,
          ← galActionHom_spec hact_one hact_mul hact_trans hX hcomm j₀ (μ₂.liftNormal L) j₀]
      exact congrArg (fun g => (act g j₀).1) heq
    have hdiff : ((μ₂.liftNormal L)⁻¹ * (μ₁.liftNormal L)) j₀.1 = j₀.1 := by
      change (μ₂.liftNormal L).symm ((μ₁.liftNormal L) j₀.1) = j₀.1
      rw [hlift_eq]
      exact (μ₂.liftNormal L).symm_apply_apply j₀.1
    have hfix_all : (μ₂.liftNormal L)⁻¹ * (μ₁.liftNormal L) ∈ M.fixingSubgroup :=
      (mem_fixingSubgroup_adjoin_singleton_iff j₀.1 _).mpr hdiff
    ext ⟨x, hx⟩
    have hfx := (IntermediateField.mem_fixingSubgroup_iff M _).mp hfix_all x hx
    have hfx' : (μ₁.liftNormal L) x = (μ₂.liftNormal L) x := by
      have := congrArg (μ₂.liftNormal L) hfx
      simpa using this
    have hc1 : (μ₁.liftNormal L) x = (μ₁ ⟨x, hx⟩).1 := AlgEquiv.liftNormal_commutes μ₁ L ⟨x, hx⟩
    have hc2 : (μ₂.liftNormal L) x = (μ₂ ⟨x, hx⟩).1 := AlgEquiv.liftNormal_commutes μ₂ L ⟨x, hx⟩
    exact hc1.symm.trans (hfx'.trans hc2)
  have hab : ∀ σ₁ σ₂ : M ≃ₐ[K] M, σ₁ * σ₂ = σ₂ * σ₁ := by
    intro σ₁ σ₂
    apply hΦ_inj
    rw [map_mul, map_mul, mul_comm]
  exact ⟨hMeq, hGalM, ⟨Φ, hΦ_inj⟩, hab⟩

/-! ## Section 2: Generalized dihedral criterion under complex conjugation -/

private theorem part2_dihedral_criterion :
    ∀ (F K L : Type) [Field F] [Field K] [Field L]
      [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
      [FiniteDimensional F L] [IsGalois F L]
      (G : Type) [CommGroup G] (X : Set L) (act : G → X → X),
      (∀ x : X, act 1 x = x) →
      (∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x)) →
      (∀ x y : X, ∃! g : G, act g x = y) →
      (hX : ∀ (σ : L ≃ₐ[K] L) (x : X), σ x.1 ∈ X) →
      (∀ (σ : L ≃ₐ[K] L) (g : G) (x : X), σ (act g x).1 = (act g ⟨σ x.1, hX σ x⟩).1) →
      ∀ (j₀ : X) (τ : L ≃ₐ[F] L) (hτX : ∀ x : X, τ x.1 ∈ X),
      (∀ (g : G) (x : X), τ (act g x).1 = (act g⁻¹ ⟨τ x.1, hτX x⟩).1) →
      τ * τ = 1 →
      (∀ a : K, τ (algebraMap K L a) ∈ Set.range (algebraMap K L)) →
      IntermediateField.adjoin K ({j₀.1} : Set L) = ⊤ →
      (∀ ρ : L ≃ₐ[F] L,
        (∃ σ : L ≃ₐ[K] L, ρ = σ.restrictScalars F) ∨
        (∃ σ : L ≃ₐ[K] L, ρ = τ * σ.restrictScalars F)) →
      ((∀ ρ₁ ρ₂ : L ≃ₐ[F] L, ρ₁ * ρ₂ = ρ₂ * ρ₁) ↔
       (∀ σ : L ≃ₐ[K] L, σ * σ = 1)) := by
  intro F K L _ _ _ _ _ _ _ _ _ G _ X act hact_one hact_mul hact_trans hX hcomm
    j₀ τ hτX hτ_inv hτ2 hτK htop hgen
  let ψ : (L ≃ₐ[K] L) →* G := galActionHom hact_one hact_mul hact_trans hX hcomm j₀
  have hψ_inj : Function.Injective ψ := by
    intro σ₁ σ₂ heq
    have hdiff : (σ₂⁻¹ * σ₁) ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    rw [← fixingSubgroup_eq_ker hact_one hact_mul hact_trans hX hcomm j₀, htop] at hdiff
    have hall := (IntermediateField.mem_fixingSubgroup_iff (⊤ : IntermediateField K L) _).mp hdiff
    ext y
    have hy := hall y trivial
    have := congrArg σ₂ hy
    simpa using this
  have hK_ab : ∀ σ₁ σ₂ : L ≃ₐ[K] L, σ₁ * σ₂ = σ₂ * σ₁ := by
    intro σ₁ σ₂
    apply hψ_inj
    rw [map_mul, map_mul, mul_comm]
  have hτ_conj_X : ∀ (σ : L ≃ₐ[K] L) (x : X), τ (σ x.1) = (σ⁻¹) (τ x.1) := by
    intro σ x
    calc τ (σ x.1)
        = τ (act (ψ σ) x).1 := by rw [galActionHom_spec]
      _ = (act (ψ σ)⁻¹ ⟨τ x.1, hτX x⟩).1 := hτ_inv (ψ σ) x
      _ = (act (ψ σ⁻¹) ⟨τ x.1, hτX x⟩).1 := by rw [map_inv]
      _ = (σ⁻¹) (τ x.1) := galActionHom_spec hact_one hact_mul hact_trans hX hcomm j₀ σ⁻¹ ⟨τ x.1, hτX x⟩
  constructor
  · intro hab σ
    have hc := congrArg (fun f : L ≃ₐ[F] L => f j₀.1) (hab τ (σ.restrictScalars F))
    change τ (σ j₀.1) = σ (τ j₀.1) at hc
    rw [hτ_conj_X σ j₀] at hc
    have hsq : (σ * σ) (τ j₀.1) = τ j₀.1 := by
      change σ (σ (τ j₀.1)) = τ j₀.1
      rw [← hc]
      exact σ.apply_symm_apply (τ j₀.1)
    apply hψ_inj
    rw [map_one]
    apply act_eq_of_unique hact_trans (x := ⟨τ j₀.1, hτX j₀⟩)
    apply Subtype.ext
    rw [galActionHom_spec, hsq, hact_one]
  · intro hsq
    have hcomm_τ : ∀ σ : L ≃ₐ[K] L, τ * σ.restrictScalars F = σ.restrictScalars F * τ := by
      intro σ
      have hinv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (hsq σ)
      let E : IntermediateField K L :=
        { carrier := {y : L | τ (σ y) = σ (τ y)}
          mul_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq] at ha hb ⊢
            rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
          one_mem' := by simp
          add_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq] at ha hb ⊢
            rw [map_add, map_add, map_add, map_add, ha, hb]
          zero_mem' := by simp
          inv_mem' := fun {a} ha => by
            simp only [Set.mem_ofPred_eq] at ha ⊢
            rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀, ha]
          algebraMap_mem' := fun a => by
            simp only [Set.mem_ofPred_eq, AlgEquiv.commutes]
            rcases hτK a with ⟨b, hb⟩
            rw [← hb, AlgEquiv.commutes] }
      have hle : IntermediateField.adjoin K ({j₀.1} : Set L) ≤ E := by
        apply IntermediateField.adjoin_le_iff.mpr
        intro y hy
        simp only [Set.mem_singleton_iff] at hy
        rw [hy]
        change τ (σ j₀.1) = σ (τ j₀.1)
        rw [hτ_conj_X σ j₀, hinv]
      rw [htop] at hle
      ext y
      exact hle (trivial : y ∈ (⊤ : IntermediateField K L))
    have hres_comm : ∀ σ₁ σ₂ : L ≃ₐ[K] L,
        σ₁.restrictScalars F * σ₂.restrictScalars F = σ₂.restrictScalars F * σ₁.restrictScalars F := by
      intro σ₁ σ₂
      ext y
      exact congrArg (fun f : L ≃ₐ[K] L => f y) (hK_ab σ₁ σ₂)
    intro ρ₁ ρ₂
    rcases hgen ρ₁ with ⟨σ₁, rfl⟩ | ⟨σ₁, rfl⟩ <;> rcases hgen ρ₂ with ⟨σ₂, rfl⟩ | ⟨σ₂, rfl⟩
    · exact hres_comm σ₁ σ₂
    · calc σ₁.restrictScalars F * (τ * σ₂.restrictScalars F)
          = (σ₁.restrictScalars F * τ) * σ₂.restrictScalars F := by rw [mul_assoc]
        _ = (τ * σ₁.restrictScalars F) * σ₂.restrictScalars F := by rw [hcomm_τ σ₁]
        _ = τ * (σ₁.restrictScalars F * σ₂.restrictScalars F) := by rw [mul_assoc]
        _ = τ * (σ₂.restrictScalars F * σ₁.restrictScalars F) := by rw [hres_comm σ₁ σ₂]
        _ = (τ * σ₂.restrictScalars F) * σ₁.restrictScalars F := by rw [← mul_assoc]
    · calc (τ * σ₁.restrictScalars F) * σ₂.restrictScalars F
          = τ * (σ₁.restrictScalars F * σ₂.restrictScalars F) := by rw [mul_assoc]
        _ = τ * (σ₂.restrictScalars F * σ₁.restrictScalars F) := by rw [hres_comm σ₁ σ₂]
        _ = (τ * σ₂.restrictScalars F) * σ₁.restrictScalars F := by rw [← mul_assoc]
        _ = (σ₂.restrictScalars F * τ) * σ₁.restrictScalars F := by rw [hcomm_τ σ₂]
        _ = σ₂.restrictScalars F * (τ * σ₁.restrictScalars F) := by rw [mul_assoc]
    · calc (τ * σ₁.restrictScalars F) * (τ * σ₂.restrictScalars F)
          = τ * (σ₁.restrictScalars F * τ) * σ₂.restrictScalars F := by simp only [mul_assoc]
        _ = (τ * τ) * (σ₁.restrictScalars F * σ₂.restrictScalars F) := by
            rw [← hcomm_τ σ₁]; simp only [mul_assoc]
        _ = σ₁.restrictScalars F * σ₂.restrictScalars F := by rw [hτ2, one_mul]
        _ = σ₂.restrictScalars F * σ₁.restrictScalars F := hres_comm σ₁ σ₂
        _ = (τ * τ) * (σ₂.restrictScalars F * σ₁.restrictScalars F) := by rw [hτ2, one_mul]
        _ = τ * (σ₂.restrictScalars F * τ) * σ₁.restrictScalars F := by
            rw [← hcomm_τ σ₂]; simp only [mul_assoc]
        _ = (τ * σ₂.restrictScalars F) * (τ * σ₁.restrictScalars F) := by simp only [mul_assoc]

/-! ## Section 3: Concrete non-abelian-over-`ℚ` witness `H_{-23}(X)` -/

private lemma hilbertPoly23_monic : hilbertPoly23.Monic := by
  have hdeg : (C (3491750 : ℚ) * X ^ 2 - C 5151296875 * X + C 12771880859375).degree < (X ^ 3 : ℚ[X]).degree := by
    compute_degree!
  have hmon : (X ^ 3 : ℚ[X]).Monic := monic_X_pow 3
  have heq : hilbertPoly23 = X ^ 3 + (C (3491750 : ℚ) * X ^ 2 - C 5151296875 * X + C 12771880859375) := by
    unfold hilbertPoly23; ring
  rw [heq]
  exact hmon.add_of_left hdeg

private lemma hilbertPoly23_natDegree : hilbertPoly23.natDegree = 3 := by
  unfold hilbertPoly23
  compute_degree!

private lemma hilbertPoly23_no_rat_root (q : ℚ) : hilbertPoly23.eval q ≠ 0 := by
  intro h0
  unfold hilbertPoly23 at h0
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h0
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq] at h0
  have hclr : ((q.num : ℚ) ^ 3 + 3491750 * (q.num : ℚ) ^ 2 * (q.den : ℚ) -
      5151296875 * (q.num : ℚ) * (q.den : ℚ) ^ 2 + 12771880859375 * (q.den : ℚ) ^ 3) /
      (q.den : ℚ) ^ 3 = 0 := by
    rw [← h0]; field_simp [hden]
  have hnum_q : (q.num : ℚ) ^ 3 + 3491750 * (q.num : ℚ) ^ 2 * (q.den : ℚ) -
      5151296875 * (q.num : ℚ) * (q.den : ℚ) ^ 2 + 12771880859375 * (q.den : ℚ) ^ 3 = 0 :=
    (div_eq_zero_iff.mp hclr).resolve_right (pow_ne_zero 3 hden)
  have hnum_z : q.num ^ 3 + 3491750 * q.num ^ 2 * (q.den : ℤ) -
      5151296875 * q.num * (q.den : ℤ) ^ 2 + 12771880859375 * (q.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hnum_q
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hmod2 : (q.num ^ 3 + q.num * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3) % 2 = 0 := by
    have hdiff : (q.num ^ 3 + q.num * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3) -
        (q.num ^ 3 + 3491750 * q.num ^ 2 * (q.den : ℤ) -
         5151296875 * q.num * (q.den : ℤ) ^ 2 + 12771880859375 * (q.den : ℤ) ^ 3) =
        2 * (-1745875 * q.num ^ 2 * (q.den : ℤ) + 2575648438 * q.num * (q.den : ℤ) ^ 2 -
             6385940429687 * (q.den : ℤ) ^ 3) := by ring
    omega
  have hnot_both_even : ¬ (q.num % 2 = 0 ∧ (q.den : ℤ) % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have h1' : 2 ∣ q.num.natAbs := by omega
    have h2' : 2 ∣ q.den := by omega
    have hd := Nat.dvd_gcd h1' h2'
    rw [hcop.gcd_eq_one] at hd
    omega
  have hpow2 : ∀ x : ℤ, (x ^ 2) % 2 = x % 2 := by
    intro x
    set m := x / 2
    have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hxm with h | h
    · have hdef : x = 2 * m := by omega
      have : x ^ 2 = 2 * (2 * m ^ 2) := by rw [hdef]; ring
      omega
    · have hdef : x = 2 * m + 1 := by omega
      have : x ^ 2 = 2 * (2 * m ^ 2 + 2 * m) + 1 := by rw [hdef]; ring
      omega
  have hpow3 : ∀ x : ℤ, (x ^ 3) % 2 = x % 2 := by
    intro x
    set m := x / 2
    have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hxm with h | h
    · have hdef : x = 2 * m := by omega
      have : x ^ 3 = 2 * (4 * m ^ 3) := by rw [hdef]; ring
      omega
    · have hdef : x = 2 * m + 1 := by omega
      have : x ^ 3 = 2 * (4 * m ^ 3 + 6 * m ^ 2 + 3 * m) + 1 := by rw [hdef]; ring
      omega
  have ha : q.num % 2 = 0 ∨ q.num % 2 = 1 := by omega
  have hb : (q.den : ℤ) % 2 = 0 ∨ (q.den : ℤ) % 2 = 1 := by omega
  have hp3a := hpow3 q.num
  have hp3b := hpow3 (q.den : ℤ)
  have hp2b := hpow2 (q.den : ℤ)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hnot_both_even ⟨ha, hb⟩
  · have hm1 : (q.num * (q.den : ℤ) ^ 2) % 2 = 0 := by rw [Int.mul_emod, ha]; simp
    omega
  · have hm1 : (q.num * (q.den : ℤ) ^ 2) % 2 = 0 := by rw [Int.mul_emod, hp2b, hb]; simp
    omega
  · have hm1 : (q.num * (q.den : ℤ) ^ 2) % 2 = 1 := by rw [Int.mul_emod, ha, hp2b, hb]; decide
    omega

private lemma irreducible_of_natDegree_le_three_of_no_root {f : ℚ[X]}
    (hdeg : 1 ≤ f.natDegree) (hdeg3 : f.natDegree ≤ 3)
    (hroot : ∀ q : ℚ, f.eval q ≠ 0) : Irreducible f := by
  have hne0 : f ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hne0 hab
    have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hne0 hab
    have hsum : a.natDegree + b.natDegree = f.natDegree := by
      rw [hab, natDegree_mul ha0 hb0]
    by_cases ha1 : a.natDegree = 0
    · left
      exact isUnit_iff_degree_eq_zero.mpr (natDegree_eq_zero_iff_degree_le_zero.mp ha1 |>.antisymm
        (zero_le_degree_iff.mpr ha0))
    · by_cases hb1 : b.natDegree = 0
      · right
        exact isUnit_iff_degree_eq_zero.mpr (natDegree_eq_zero_iff_degree_le_zero.mp hb1 |>.antisymm
          (zero_le_degree_iff.mpr hb0))
      · exfalso
        have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases hlin with h1 | h1
        · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_degree_eq_one (by rw [degree_eq_natDegree ha0, h1]; rfl)
          apply hroot q
          rw [hab, eval_mul, hq, zero_mul]
        · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hb0, h1]; rfl)
          apply hroot q
          rw [hab, eval_mul, hq, mul_zero]

private lemma associated_of_dvd_of_irreducible {p q : ℚ[X]}
    (hq : Irreducible q) (hp : ¬ IsUnit p) (hdvd : p ∣ q) : Associated p q := by
  rcases hdvd with ⟨c, hc⟩
  rcases hq.isUnit_or_isUnit hc with hu | hu
  · exact (hp hu).elim
  · exact ⟨hu.unit, hc.symm⟩

private lemma natDegree_eq_of_associated {p q : ℚ[X]} (h : Associated p q) :
    p.natDegree = q.natDegree := by
  rcases h with ⟨u, rfl⟩
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [natDegree_mul hp0 u.ne_zero, natDegree_eq_zero_of_isUnit u.isUnit, add_zero]

private lemma irreducible_hilbertPoly23 : Irreducible hilbertPoly23 :=
  irreducible_of_natDegree_le_three_of_no_root
    (by rw [hilbertPoly23_natDegree]; omega)
    (by rw [hilbertPoly23_natDegree])
    hilbertPoly23_no_rat_root

private lemma fin3_perm_not_abelian :
    ∃ p₁ p₂ : Equiv.Perm (Fin 3), p₁ * p₂ ≠ p₂ * p₁ := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  intro h
  have := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
  revert this
  decide

private lemma cubic_disc_eq {R : Type*} [CommRing R] (r₁ r₂ r₃ : R) :
    ((r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)) ^ 2 =
      (r₁ + r₂ + r₃) ^ 2 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) ^ 2 -
      4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) ^ 3 -
      4 * (r₁ + r₂ + r₃) ^ 3 * (r₁ * r₂ * r₃) -
      27 * (r₁ * r₂ * r₃) ^ 2 +
      18 * (r₁ + r₂ + r₃) * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * (r₁ * r₂ * r₃) := by
  ring

private theorem part3_hilbert23 :
    Irreducible hilbertPoly23 ∧
    IsGalois ℚ hilbertPoly23.SplittingField ∧
    (∃ ρ₁ ρ₂ : hilbertPoly23.SplittingField ≃ₐ[ℚ] hilbertPoly23.SplittingField,
      ρ₁ * ρ₂ ≠ ρ₂ * ρ₁) ∧
    (∃ δ : hilbertPoly23.SplittingField,
      δ ^ 2 = algebraMap ℚ hilbertPoly23.SplittingField (-23) ∧
      let K := IntermediateField.adjoin ℚ ({δ} : Set hilbertPoly23.SplittingField)
      (∀ σ₁ σ₂ : hilbertPoly23.SplittingField ≃ₐ[K] hilbertPoly23.SplittingField,
        σ₁ * σ₂ = σ₂ * σ₁) ∧
      (∃ σ : hilbertPoly23.SplittingField ≃ₐ[K] hilbertPoly23.SplittingField, σ ≠ 1)) := by
  classical
  have hirr : Irreducible hilbertPoly23 := irreducible_hilbertPoly23
  have hsep : hilbertPoly23.Separable := hirr.separable
  let L := hilbertPoly23.SplittingField
  have hGalL : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  have hFDL : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L hilbertPoly23
  -- Extract the 3 distinct roots of hilbertPoly23 in L
  let pL : L[X] := hilbertPoly23.map (algebraMap ℚ L)
  have hsplits : pL.Splits := Polynomial.SplittingField.splits hilbertPoly23
  have hmonL : pL.Monic := hilbertPoly23_monic.map (algebraMap ℚ L)
  have hdegL : pL.natDegree = 3 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ L).injective, hilbertPoly23_natDegree]
  have hcard_roots : pL.roots.card = 3 := by
    rw [← hsplits.natDegree_eq_card_roots, hdegL]
  have hnodup : pL.roots.Nodup := Polynomial.nodup_roots (hsep.map)
  have hne0 : pL.roots ≠ 0 := by intro h; rw [h] at hcard_roots; simp at hcard_roots
  obtain ⟨r₁, hr₁m⟩ := Multiset.exists_mem_of_ne_zero hne0
  let s₁ := pL.roots.erase r₁
  have hs₁ : pL.roots = r₁ ::ₘ s₁ := (Multiset.cons_erase hr₁m).symm
  have hs₁_card : s₁.card = 2 := by rw [hs₁, Multiset.card_cons] at hcard_roots; omega
  have hne1 : s₁ ≠ 0 := by intro h; rw [h] at hs₁_card; simp at hs₁_card
  obtain ⟨r₂, hr₂m⟩ := Multiset.exists_mem_of_ne_zero hne1
  let s₂ := s₁.erase r₂
  have hs₂ : s₁ = r₂ ::ₘ s₂ := (Multiset.cons_erase hr₂m).symm
  have hs₂_card : s₂.card = 1 := by rw [hs₂, Multiset.card_cons] at hs₁_card; omega
  have hne2 : s₂ ≠ 0 := by intro h; rw [h] at hs₂_card; simp at hs₂_card
  obtain ⟨r₃, hr₃m⟩ := Multiset.exists_mem_of_ne_zero hne2
  let s₃ := s₂.erase r₃
  have hs₃ : s₂ = r₃ ::ₘ s₃ := (Multiset.cons_erase hr₃m).symm
  have hs₃_zero : s₃ = 0 := Multiset.card_eq_zero.mp (by rw [hs₃, Multiset.card_cons] at hs₂_card; omega)
  have hroots_eq : pL.roots = {r₁, r₂, r₃} := by
    rw [hs₁, hs₂, hs₃, hs₃_zero]; rfl
  have hr_ne : r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ := by
    rw [hroots_eq] at hnodup
    have h1 := Multiset.nodup_cons.mp hnodup
    have h2 := Multiset.nodup_cons.mp h1.2
    refine ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h]), fun h => h2.1 (by simp [h])⟩
  have hprod : pL = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    have hp := hsplits.eq_prod_roots
    rw [hmonL.leadingCoeff, map_one, one_mul, hroots_eq] at hp
    simpa [mul_assoc] using hp
  -- Vieta identities by comparing coefficients of pL
  have hcoeff2 : pL.coeff 2 = algebraMap ℚ L 3491750 := by
    change (hilbertPoly23.map (algebraMap ℚ L)).coeff 2 = _
    rw [coeff_map]
    congr 1
    unfold hilbertPoly23
    simp [coeff_X_pow]
  have hcoeff1 : pL.coeff 1 = algebraMap ℚ L (-5151296875) := by
    change (hilbertPoly23.map (algebraMap ℚ L)).coeff 1 = _
    rw [coeff_map]
    congr 1
    unfold hilbertPoly23
    simp [coeff_X_pow]
  have hcoeff0 : pL.coeff 0 = algebraMap ℚ L 12771880859375 := by
    change (hilbertPoly23.map (algebraMap ℚ L)).coeff 0 = _
    rw [coeff_map]
    congr 1
    unfold hilbertPoly23
    simp [coeff_X_pow]
  have hvieta1 : r₁ + r₂ + r₃ = -algebraMap ℚ L 3491750 := by
    have hc := congrArg (fun f : L[X] => f.coeff 2) hprod
    rw [hcoeff2] at hc
    have hexp : ((X - C r₁) * (X - C r₂) * (X - C r₃)).coeff 2 = -(r₁ + r₂ + r₃) := by
      have : (X - C r₁) * (X - C r₂) * (X - C r₃) =
          X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X - C (r₁ * r₂ * r₃) := by
        simp only [map_add, map_mul]; ring
      rw [this]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    rw [hexp] at hc
    exact neg_eq_iff_eq_neg.mp hc.symm
  have hvieta2 : r₁ * r₂ + r₂ * r₃ + r₃ * r₁ = algebraMap ℚ L (-5151296875) := by
    have hc := congrArg (fun f : L[X] => f.coeff 1) hprod
    rw [hcoeff1] at hc
    have hexp : ((X - C r₁) * (X - C r₂) * (X - C r₃)).coeff 1 = r₁ * r₂ + r₂ * r₃ + r₃ * r₁ := by
      have : (X - C r₁) * (X - C r₂) * (X - C r₃) =
          X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X - C (r₁ * r₂ * r₃) := by
        simp only [map_add, map_mul]; ring
      rw [this]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    rw [hexp] at hc
    exact hc.symm
  have hvieta3 : r₁ * r₂ * r₃ = -algebraMap ℚ L 12771880859375 := by
    have hc := congrArg (fun f : L[X] => f.coeff 0) hprod
    rw [hcoeff0] at hc
    have hexp : ((X - C r₁) * (X - C r₂) * (X - C r₃)).coeff 0 = -(r₁ * r₂ * r₃) := by
      have : (X - C r₁) * (X - C r₂) * (X - C r₃) =
          X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * X - C (r₁ * r₂ * r₃) := by
        simp only [map_add, map_mul]; ring
      rw [this]
      simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    rw [hexp] at hc
    exact neg_eq_iff_eq_neg.mp hc.symm
  -- Discriminant and δ = √(-23) ∈ L
  let Δ : L := (r₁ - r₂) * (r₂ - r₃) * (r₃ - r₁)
  have hΔ_sq : Δ ^ 2 = algebraMap ℚ L (-23) * (algebraMap ℚ L 8980616927734375) ^ 2 := by
    have hpoly : Δ ^ 2 =
        (r₁ + r₂ + r₃) ^ 2 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) ^ 2 -
        4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) ^ 3 -
        4 * (r₁ + r₂ + r₃) ^ 3 * (r₁ * r₂ * r₃) -
        27 * (r₁ * r₂ * r₃) ^ 2 +
        18 * (r₁ + r₂ + r₃) * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) * (r₁ * r₂ * r₃) :=
      cubic_disc_eq r₁ r₂ r₃
    rw [hpoly, hvieta1, hvieta2, hvieta3]
    have hnum : ((-3491750 : ℚ) ^ 2 * (-5151296875) ^ 2 - 4 * (-5151296875) ^ 3 -
        4 * (-3491750) ^ 3 * (-12771880859375) - 27 * (-12771880859375) ^ 2 +
        18 * (-3491750) * (-5151296875) * (-12771880859375) : ℚ) =
        (-23) * (8980616927734375) ^ 2 := by norm_num
    have hmap := congrArg (algebraMap ℚ L) hnum
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hmap ⊢
    linear_combination hmap
  let c0 : L := algebraMap ℚ L 8980616927734375
  have hc0_ne : c0 ≠ 0 := by
    intro h
    have h0 : algebraMap ℚ L 8980616927734375 = algebraMap ℚ L 0 := by rw [map_zero]; exact h
    have : (8980616927734375 : ℚ) = 0 := (algebraMap ℚ L).injective h0
    norm_num at this
  let δ : L := Δ / c0
  have hδ_sq : δ ^ 2 = algebraMap ℚ L (-23) := by
    dsimp only [δ]
    rw [div_pow, hΔ_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hc0_ne)]
  let K : IntermediateField ℚ L := IntermediateField.adjoin ℚ ({δ} : Set L)
  have hfinK : Module.finrank ℚ K = 2 := by
    have hint : IsIntegral ℚ δ := Algebra.IsIntegral.isIntegral δ
    rw [IntermediateField.adjoin.finrank hint]
    have hmin_dvd : minpoly ℚ δ ∣ X ^ 2 + C (23 : ℚ) := by
      apply minpoly.dvd ℚ δ
      simp [aeval_def, hδ_sq]
    have hdeg23 : (X ^ 2 + C (23 : ℚ)).natDegree = 2 := by compute_degree!
    have hirr23 : Irreducible (X ^ 2 + C (23 : ℚ)) := by
      apply irreducible_of_natDegree_le_three_of_no_root
      · rw [hdeg23]; omega
      · rw [hdeg23]; omega
      · intro q
        simp only [eval_add, eval_pow, eval_X, eval_C]
        nlinarith [sq_nonneg q]
    have hassoc := associated_of_dvd_of_irreducible hirr23 (minpoly.not_isUnit ℚ δ) hmin_dvd
    have hdeg_eq : (minpoly ℚ δ).natDegree = (X ^ 2 + C (23 : ℚ)).natDegree :=
      natDegree_eq_of_associated hassoc
    rw [hdeg_eq, hdeg23]
  -- Show [ℚ(r₁) : ℚ] = 3, so 3 ∣ [L : ℚ], hence 6 ∣ [L : ℚ]
  have hr₁_root : aeval r₁ hilbertPoly23 = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    change pL.eval r₁ = 0
    rw [hprod]; simp
  have hfinR1 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({r₁} : Set L)) = 3 := by
    have hint : IsIntegral ℚ r₁ := Algebra.IsIntegral.isIntegral r₁
    rw [IntermediateField.adjoin.finrank hint]
    have hmin_dvd : minpoly ℚ r₁ ∣ hilbertPoly23 := minpoly.dvd ℚ r₁ hr₁_root
    have hassoc := associated_of_dvd_of_irreducible hirr (minpoly.not_isUnit ℚ r₁) hmin_dvd
    rw [natDegree_eq_of_associated hassoc, hilbertPoly23_natDegree]
  have hdvd2 : 2 ∣ Module.finrank ℚ L := by
    rw [← hfinK]
    exact ⟨Module.finrank K L, (Module.finrank_mul_finrank ℚ K L).symm⟩
  have hdvd3 : 3 ∣ Module.finrank ℚ L := by
    rw [← hfinR1]
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({r₁} : Set L)) L,
      (Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({r₁} : Set L)) L).symm⟩
  have hdvd6 : 6 ∣ Module.finrank ℚ L := by
    have h := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hdvd2 hdvd3
    exact h
  -- Embed Gal(L/ℚ) injectively into Equiv.Perm (Fin 3) via action on roots (r₁, r₂, r₃)
  let rvec : Fin 3 → L := ![r₁, r₂, r₃]
  have hrvec_inj : Function.Injective rvec := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [rvec] at hij ⊢
    · exact (hr_ne.1 hij).elim
    · exact (hr_ne.2.1 hij).elim
    · exact (hr_ne.1 hij.symm).elim
    · exact (hr_ne.2.2 hij).elim
    · exact (hr_ne.2.1 hij.symm).elim
    · exact (hr_ne.2.2 hij.symm).elim
  have hroot_mem : ∀ x : L, x ∈ hilbertPoly23.rootSet L ↔ x = r₁ ∨ x = r₂ ∨ x = r₃ := by
    intro x
    rw [Polynomial.mem_rootSet_of_ne hirr.ne_zero]
    rw [aeval_def, eval₂_eq_eval_map]
    change pL.eval x = 0 ↔ _
    rw [hprod]
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
    tauto
  have hmap_rvec : ∀ (ρ : L ≃ₐ[ℚ] L) (i : Fin 3), ∃ j : Fin 3, ρ (rvec i) = rvec j := by
    intro ρ i
    have hi_root : rvec i ∈ hilbertPoly23.rootSet L := by
      rw [hroot_mem]
      fin_cases i <;> simp [rvec]
    have hρ_root : ρ (rvec i) ∈ hilbertPoly23.rootSet L := by
      rw [Polynomial.mem_rootSet_of_ne hirr.ne_zero] at hi_root ⊢
      change (aeval (ρ.toAlgHom (rvec i))) hilbertPoly23 = 0
      rw [Polynomial.aeval_algHom_apply, hi_root, map_zero]
    rw [hroot_mem] at hρ_root
    rcases hρ_root with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let toPermFun (ρ : L ≃ₐ[ℚ] L) : Fin 3 → Fin 3 := fun i => (hmap_rvec ρ i).choose
  have htoPermFun : ∀ (ρ : L ≃ₐ[ℚ] L) (i : Fin 3), ρ (rvec i) = rvec (toPermFun ρ i) :=
    fun ρ i => (hmap_rvec ρ i).choose_spec
  let toPerm (ρ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective (toPermFun ρ) (Finite.injective_iff_bijective.mp fun i j hij => by
      apply hrvec_inj
      apply ρ.injective
      rw [htoPermFun ρ i, htoPermFun ρ j, hij])
  let Φ : (L ≃ₐ[ℚ] L) →* Equiv.Perm (Fin 3) :=
    { toFun := toPerm
      map_one' := by
        apply Equiv.ext
        intro i
        apply hrvec_inj
        simpa [toPerm] using (htoPermFun 1 i).symm
      map_mul' := fun ρ₁ ρ₂ => by
        apply Equiv.ext
        intro i
        apply hrvec_inj
        change rvec (toPermFun (ρ₁ * ρ₂) i) = rvec (toPermFun ρ₁ (toPermFun ρ₂ i))
        rw [← htoPermFun (ρ₁ * ρ₂) i, ← htoPermFun ρ₁ (toPermFun ρ₂ i), ← htoPermFun ρ₂ i]
        rfl }
  have hΦ_inj : Function.Injective Φ := by
    intro ρ₁ ρ₂ heq
    have hroots_eq_fn : ∀ x ∈ hilbertPoly23.rootSet L, ρ₁ x = ρ₂ x := by
      intro x hx
      rw [hroot_mem] at hx
      have h0 : ρ₁ (rvec 0) = ρ₂ (rvec 0) := by
        rw [htoPermFun ρ₁ 0, htoPermFun ρ₂ 0]
        exact congrArg (fun p : Equiv.Perm (Fin 3) => rvec (p 0)) heq
      have h1 : ρ₁ (rvec 1) = ρ₂ (rvec 1) := by
        rw [htoPermFun ρ₁ 1, htoPermFun ρ₂ 1]
        exact congrArg (fun p : Equiv.Perm (Fin 3) => rvec (p 1)) heq
      have h2 : ρ₁ (rvec 2) = ρ₂ (rvec 2) := by
        rw [htoPermFun ρ₁ 2, htoPermFun ρ₂ 2]
        exact congrArg (fun p : Equiv.Perm (Fin 3) => rvec (p 2)) heq
      rcases hx with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    have htop_adjoin : Algebra.adjoin ℚ (hilbertPoly23.rootSet L) = ⊤ :=
      Polynomial.SplittingField.adjoin_rootSet hilbertPoly23
    have heq_hom : ρ₁.toAlgHom = ρ₂.toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top htop_adjoin
      exact hroots_eq_fn
    exact AlgEquiv.coe_toAlgHom_injective heq_hom
  -- Cardinality equality: |Gal(L/ℚ)| = 6 = |Perm (Fin 3)|, so Φ is bijective
  have hcard_gal : Nat.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L :=
    IsGalois.card_aut_eq_finrank ℚ L
  have hcard_le : Nat.card (L ≃ₐ[ℚ] L) ≤ 6 := by
    have hle := Nat.card_le_card_of_injective Φ hΦ_inj
    have hc6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    omega
  have hfinL_pos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hfinL_eq : Module.finrank ℚ L = 6 := by
    rcases hdvd6 with ⟨m, hm⟩
    have hm1 : m = 1 := by omega
    omega
  have hΦ_bij : Function.Bijective Φ := by
    have : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, hcard_gal, hfinL_eq]
    decide
  -- Non-abelianness of Gal(L/ℚ) from S₃
  have hnonab : ∃ ρ₁ ρ₂ : L ≃ₐ[ℚ] L, ρ₁ * ρ₂ ≠ ρ₂ * ρ₁ := by
    obtain ⟨p₁, p₂, hpne⟩ := fin3_perm_not_abelian
    obtain ⟨ρ₁, hρ₁⟩ := hΦ_bij.2 p₁
    obtain ⟨ρ₂, hρ₂⟩ := hΦ_bij.2 p₂
    refine ⟨ρ₁, ρ₂, fun heq => hpne ?_⟩
    rw [← hρ₁, ← hρ₂, ← map_mul, ← map_mul, heq]
  -- Abelianness and nontriviality of Gal(L/K) (order 3)
  have hGalLK : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have hfinLK : Module.finrank K L = 3 := by
    have hmul := Module.finrank_mul_finrank ℚ K L
    rw [hfinK, hfinL_eq] at hmul
    omega
  have hcard_LK : Nat.card (L ≃ₐ[K] L) = 3 := by
    rw [IsGalois.card_aut_eq_finrank K L, hfinLK]
  -- Any group of order 3 is cyclic (hence abelian) and nontrivial
  have hLK_nontriv : ∃ σ : L ≃ₐ[K] L, σ ≠ 1 := by
    by_contra hall
    push Not at hall
    have : Subsingleton (L ≃ₐ[K] L) := ⟨fun a b => by rw [hall a, hall b]⟩
    have : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
    have h1 : Fintype.card (L ≃ₐ[K] L) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    rw [← Nat.card_eq_fintype_card, hcard_LK] at h1
    omega
  have hLK_ab : ∀ σ₁ σ₂ : L ≃ₐ[K] L, σ₁ * σ₂ = σ₂ * σ₁ := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard_LK
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
    intro σ₁ σ₂
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg σ₁)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg σ₂)
    rw [← zpow_add, add_comm, zpow_add]
  exact ⟨hirr, hGalL, hnonab, ⟨δ, hδ_sq, hLK_ab, hLK_nontriv⟩⟩

/-! ## Section 4: Concrete abelian-over-`ℚ` witness `H_{-15}(X)` -/

private lemma not_sq_five_rat (q : ℚ) : q ^ 2 ≠ 5 := by
  intro h
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 hden)] at h
  have hz : q.num ^ 2 = 5 * (q.den : ℤ) ^ 2 := by exact_mod_cast h
  have hmod5 : (q.num ^ 2) % 5 = 0 := by omega
  have h5_dvd_of_sq : ∀ x : ℤ, (x ^ 2) % 5 = 0 → 5 ∣ x := by
    intro x hx
    set m := x / 5
    have hrem : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    rcases hrem with hr | hr | hr | hr | hr
    · exact Int.dvd_of_emod_eq_zero hr
    · have hdef : x = 5 * m + 1 := by omega
      have : x ^ 2 = 5 * (5 * m ^ 2 + 2 * m) + 1 := by rw [hdef]; ring
      omega
    · have hdef : x = 5 * m + 2 := by omega
      have : x ^ 2 = 5 * (5 * m ^ 2 + 4 * m) + 4 := by rw [hdef]; ring
      omega
    · have hdef : x = 5 * m + 3 := by omega
      have : x ^ 2 = 5 * (5 * m ^ 2 + 6 * m + 1) + 4 := by rw [hdef]; ring
      omega
    · have hdef : x = 5 * m + 4 := by omega
      have : x ^ 2 = 5 * (5 * m ^ 2 + 8 * m + 3) + 1 := by rw [hdef]; ring
      omega
  have h5_num : 5 ∣ q.num := h5_dvd_of_sq q.num hmod5
  rcases h5_num with ⟨k, hk⟩
  rw [hk] at hz
  have hz' : 5 * k ^ 2 = (q.den : ℤ) ^ 2 := by linarith
  have h5_den : 5 ∣ (q.den : ℤ) := h5_dvd_of_sq (q.den : ℤ) (by omega)
  have h1 : 5 ∣ q.num.natAbs := by
    have : 5 ∣ (5 * k).natAbs := by rw [Int.natAbs_mul]; exact dvd_mul_right 5 _
    simpa [hk] using this
  have h2 : 5 ∣ q.den := by exact_mod_cast h5_den
  have hd := Nat.dvd_gcd h1 h2
  rw [q.reduced.gcd_eq_one] at hd
  omega

private lemma irreducible_X_sq_add_15 : Irreducible (X ^ 2 + C (15 : ℚ)) := by
  have hd : (X ^ 2 + C (15 : ℚ)).natDegree = 2 := by compute_degree!
  apply irreducible_of_natDegree_le_three_of_no_root
  · rw [hd]; omega
  · rw [hd]; omega
  · intro q
    simp only [eval_add, eval_pow, eval_X, eval_C]
    nlinarith [sq_nonneg q]

private lemma irreducible_hilbertPoly15 : Irreducible hilbertPoly15 := by
  have hd : hilbertPoly15.natDegree = 2 := by unfold hilbertPoly15; compute_degree!
  apply irreducible_of_natDegree_le_three_of_no_root
  · rw [hd]; omega
  · rw [hd]; omega
  · intro q hq
    unfold hilbertPoly15 at hq
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hq
    apply not_sq_five_rat ((2 * q + 191025) / 85995)
    have : (2 * q + 191025) ^ 2 = 5 * 85995 ^ 2 := by linarith
    field_simp
    linarith

private theorem part4_hilbert15 :
    Irreducible (X ^ 2 + C (15 : ℚ)) ∧
    Irreducible hilbertPoly15 ∧
    IsGalois ℚ cmPoly15.SplittingField ∧
    (∀ ρ₁ ρ₂ : cmPoly15.SplittingField ≃ₐ[ℚ] cmPoly15.SplittingField,
      ρ₁ * ρ₂ = ρ₂ * ρ₁) := by
  have hirr1 : Irreducible (X ^ 2 + C (15 : ℚ)) := irreducible_X_sq_add_15
  have hirr2 : Irreducible hilbertPoly15 := irreducible_hilbertPoly15
  have hcop : IsCoprime (X ^ 2 + C (15 : ℚ)) hilbertPoly15 := by
    apply EuclideanDomain.isCoprime_of_dvd
    · intro ⟨h0, _⟩; exact hirr1.ne_zero h0
    · intro p hp _ h1 h2
      have ha1 := associated_of_dvd_of_irreducible hirr1 hp h1
      have ha2 := associated_of_dvd_of_irreducible hirr2 hp h2
      have hassoc : Associated (X ^ 2 + C (15 : ℚ)) hilbertPoly15 := ha1.symm.trans ha2
      rcases hassoc with ⟨u, hu⟩
      have hdeg_u : (u : ℚ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hu_eq : (u : ℚ[X]) = C ((u : ℚ[X]).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_u
      have hc2 := congrArg (fun f : ℚ[X] => f.coeff 2) hu
      have hc1 := congrArg (fun f : ℚ[X] => f.coeff 1) hu
      rw [hu_eq] at hc2 hc1
      unfold hilbertPoly15 at hc2 hc1
      simp [coeff_X_pow] at hc2 hc1
  have hsep : cmPoly15.Separable := by
    unfold cmPoly15
    exact hirr1.separable.mul hirr2.separable hcop
  let L := cmPoly15.SplittingField
  have hGalL : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  have hab : ∀ ρ₁ ρ₂ : L ≃ₐ[ℚ] L, ρ₁ * ρ₂ = ρ₂ * ρ₁ := by
    intro ρ₁ ρ₂
    have htop : Algebra.adjoin ℚ (cmPoly15.rootSet L) = ⊤ :=
      Polynomial.SplittingField.adjoin_rootSet cmPoly15
    have hcm_ne : cmPoly15 ≠ 0 := mul_ne_zero hirr1.ne_zero hirr2.ne_zero
    have hcomm_roots : ∀ x ∈ cmPoly15.rootSet L, (ρ₁ * ρ₂) x = (ρ₂ * ρ₁) x := by
      intro x hx
      rw [Polynomial.mem_rootSet_of_ne hcm_ne] at hx
      change aeval x ((X ^ 2 + C 15) * hilbertPoly15) = 0 at hx
      rw [map_mul, mul_eq_zero] at hx
      rcases hx with h1 | h2
      · -- x² = -15, so any ρ maps x to ±x
        have hx2 : x ^ 2 = algebraMap ℚ L (-15) := by
          simp only [map_add, map_pow, aeval_X, aeval_C, map_neg] at h1 ⊢
          linear_combination h1
        have hpm : ∀ ρ : L ≃ₐ[ℚ] L, ρ x = x ∨ ρ x = -x := by
          intro ρ
          have hρ2 : (ρ x) ^ 2 = x ^ 2 := by
            rw [← map_pow, hx2, AlgEquiv.commutes]
          have hfac : (ρ x - x) * (ρ x + x) = 0 := by linear_combination hρ2
          rcases mul_eq_zero.mp hfac with h | h
          · left; linear_combination h
          · right; linear_combination h
        rcases hpm ρ₁ with h1' | h1' <;> rcases hpm ρ₂ with h2' | h2' <;>
          simp [AlgEquiv.mul_apply, h1', h2']
      · -- x² + 191025 x - 121287375 = 0, so y = 2x + 191025 satisfies y² = 5 * 85995²
        let y : L := 2 * x + algebraMap ℚ L 191025
        have hy2 : y ^ 2 = algebraMap ℚ L (5 * 85995 ^ 2) := by
          unfold hilbertPoly15 at h2
          simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] at h2
          have hnum : (algebraMap ℚ L (5 * 85995 ^ 2)) =
              algebraMap ℚ L 191025 ^ 2 + 4 * algebraMap ℚ L 121287375 := by
            have : (5 * 85995 ^ 2 : ℚ) = 191025 ^ 2 + 4 * 121287375 := by norm_num
            simpa [map_add, map_mul, map_pow] using congrArg (algebraMap ℚ L) this
          dsimp only [y]
          rw [hnum]
          linear_combination 4 * h2
        have hpm : ∀ ρ : L ≃ₐ[ℚ] L, ρ y = y ∨ ρ y = -y := by
          intro ρ
          have hρ2 : (ρ y) ^ 2 = y ^ 2 := by
            rw [← map_pow, hy2, AlgEquiv.commutes]
          have hfac : (ρ y - y) * (ρ y + y) = 0 := by linear_combination hρ2
          rcases mul_eq_zero.mp hfac with h | h
          · left; linear_combination h
          · right; linear_combination h
        have hy_comm : ρ₁ (ρ₂ y) = ρ₂ (ρ₁ y) := by
          rcases hpm ρ₁ with h1' | h1' <;> rcases hpm ρ₂ with h2' | h2' <;>
            simp [h1', h2']
        have hmap_y : ∀ ρ : L ≃ₐ[ℚ] L, ρ y = 2 * ρ x + algebraMap ℚ L 191025 := by
          intro ρ
          dsimp only [y]
          rw [map_add, map_mul, map_ofNat, AlgEquiv.commutes]
        simp only [hmap_y, map_add, map_mul, map_ofNat] at hy_comm
        have h2ne : (2 : L) ≠ 0 := two_ne_zero
        exact mul_left_cancel₀ h2ne (by change 2 * ρ₁ (ρ₂ x) = 2 * ρ₂ (ρ₁ x); linear_combination hy_comm)
    have heq_hom : (ρ₁ * ρ₂).toAlgHom = (ρ₂ * ρ₁).toAlgHom :=
      AlgHom.ext_of_adjoin_eq_top htop hcomm_roots
    exact AlgEquiv.coe_toAlgHom_injective heq_hom
  exact ⟨hirr1, hirr2, hGalL, hab⟩

end OMA.P_mo_330649

theorem OMA.solution : type_of% @OMA.S_mo_330649.main :=
  ⟨OMA.P_mo_330649.part1_galois_abelian,
   OMA.P_mo_330649.part2_dihedral_criterion,
   OMA.P_mo_330649.part3_hilbert23,
   OMA.P_mo_330649.part4_hilbert15⟩
