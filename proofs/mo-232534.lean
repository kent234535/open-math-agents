import OMAStatements.S_mo_232534
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace OMA.S_mo_232534

private lemma bundle_morphism_bijection :
    ∀ (r : ℕ),
      (∀ a : ℝ → Fin r → ℝ, IsBundleMorphism (pathBundleMorphism a)) ∧
      (∀ a : ℝ → Fin r → ℝ, ∀ t : ℝ, pathBundleMorphism a t 1 = a t) ∧
      (∀ Φ : ℝ → ℝ → Fin r → ℝ, IsBundleMorphism Φ →
        pathBundleMorphism (fun t => Φ t 1) = Φ) := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · intro a
    constructor
    · intro t v₁ v₂
      funext α
      unfold pathBundleMorphism
      ring
    · intro t c v
      funext α
      unfold pathBundleMorphism
      ring
  · intro a t
    funext α
    unfold pathBundleMorphism
    ring
  · intro Φ hΦ
    funext t v α
    unfold pathBundleMorphism
    have hmul := hΦ.2 t v 1
    rw [mul_one] at hmul
    exact (congrFun hmul α).symm

private lemma anchor_compat_iff_apath :
    ∀ (n r : ℕ) (ρ : (Fin n → ℝ) → Fin n → Fin r → ℝ)
        (γ γ' : Fin n → ℝ) (a : ℝ → Fin r → ℝ) (t : ℝ),
      IsAnchorCompatible ρ γ γ' (pathBundleMorphism a) t ↔ IsAPathAt ρ γ γ' a t := by
  intro n r ρ γ γ' a t
  constructor
  · intro h
    unfold IsAPathAt
    have h1 := h 1
    have hp : pathBundleMorphism a t 1 = a t := (bundle_morphism_bijection r).2.1 a t
    rw [hp] at h1
    funext i
    simpa using congrFun h1 i
  · intro h v
    funext i
    unfold anchorEval pathBundleMorphism
    have hsum : ∑ α : Fin r, ρ γ i α * (v * a t α) = v * ∑ α : Fin r, ρ γ i α * a t α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro α _
      ring
    rw [hsum]
    have hi : ∑ α : Fin r, ρ γ i α * a t α = γ' i := congrFun h i
    rw [hi]

private lemma pullback_alternating_zero {r m : ℕ} (hm : 2 ≤ m)
    (a : ℝ → Fin r → ℝ) (η : (Fin m → Fin r → ℝ) → ℝ)
    (hη : IsAlternatingForm η) (t : ℝ) (v : Fin m → ℝ) :
    pullbackForm a η t v = 0 := by
  let j₀ : Fin m := ⟨0, by omega⟩
  let j₁ : Fin m := ⟨1, by omega⟩
  have hjne : j₀ ≠ j₁ := by
    intro h
    have := congrArg Fin.val h
    simp [j₀, j₁] at this
  let u : Fin m → Fin r → ℝ := fun j => pathBundleMorphism a t (v j)
  let u₀ : Fin m → Fin r → ℝ := Function.update (Function.update u j₀ (a t)) j₁ (a t)
  have hη₀ : η u₀ = 0 := by
    refine hη.2 u₀ j₀ j₁ hjne ?_
    simp [u₀, hjne]
  let u₁ : Fin m → Fin r → ℝ := Function.update u₀ j₀ (fun α => v j₀ * u₀ j₀ α)
  have hη₁ : η u₁ = 0 := by
    have h := hη.1 u₀ j₀ (v j₀)
    dsimp only [u₁]
    rw [h, hη₀, mul_zero]
  have hu_eq : u = Function.update u₁ j₁ (fun α => v j₁ * u₁ j₁ α) := by
    funext j α
    by_cases h1 : j = j₁
    · subst h1
      simp [u₁, u₀, hjne.symm, u, pathBundleMorphism]
    · by_cases h0 : j = j₀
      · subst h0
        simp [u₁, u₀, hjne, u, pathBundleMorphism]
      · simp [u₁, u₀, h1, h0]
  unfold pullbackForm
  change η u = 0
  rw [hu_eq, hη.1 u₁ j₁ (v j₁), hη₁, mul_zero]

private lemma ce_chain_map_equiv :
    ∀ (n r : ℕ) (ρ : (Fin n → ℝ) → Fin n → Fin r → ℝ)
        (γ : ℝ → Fin n → ℝ) (γ' : Fin n → ℝ) (a : ℝ → Fin r → ℝ) (t : ℝ),
      HasDerivAt γ γ' t →
      ((IsAPathAt ρ (γ t) γ' a t ↔
        ∀ (f : (Fin n → ℝ) → ℝ) (df : (Fin n → ℝ) →L[ℝ] ℝ),
          HasFDerivAt f df (γ t) →
          HasDerivAt (fun s => f (γ s)) (df (anchorEval ρ (γ t) (a t))) t) ∧
       (∀ (m : ℕ), 2 ≤ m → ∀ (η : (Fin m → Fin r → ℝ) → ℝ),
          IsAlternatingForm η → ∀ (v : Fin m → ℝ), pullbackForm a η t v = 0)) := by
  intro n r ρ γ γ' a t hγ
  refine ⟨?_, ?_⟩
  · constructor
    · intro hapath f df hf
      have hcomp := hf.comp_hasDerivAt t hγ
      rw [hapath]
      exact hcomp
    · intro hall
      funext i
      let proj : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
      have h1 : HasDerivAt (fun s => proj (γ s)) (proj (anchorEval ρ (γ t) (a t))) t :=
        hall proj proj (proj.hasFDerivAt)
      have h2 : HasDerivAt (fun s => proj (γ s)) (proj γ') t :=
        proj.hasFDerivAt.comp_hasDerivAt t hγ
      exact h1.unique h2
  · intro m hm η hη v
    exact pullback_alternating_zero hm a η hη t v

private lemma higgins_mackenzie_compat :
    ∀ (r : ℕ) (C : Fin r → Fin r → Fin r → ℝ), IsSkewStructure C →
      ∀ (f₁ f₂ : ℝ → ℝ) (f₁' f₂' : ℝ) (a : ℝ → Fin r → ℝ) (a' : Fin r → ℝ) (t : ℝ),
        HasDerivAt f₁ f₁' t → HasDerivAt f₂ f₂' t →
        (∀ α : Fin r, HasDerivAt (fun s => a s α) (a' α) t) →
        ∀ α : Fin r,
          HasDerivAt (fun s => f₂ s * a s α) (f₂' * a t α + f₂ t * a' α) t ∧
          HasDerivAt (fun s => f₁ s * a s α) (f₁' * a t α + f₁ t * a' α) t ∧
          (f₁ t * (f₂' * a t α + f₂ t * a' α) - f₂ t * (f₁' * a t α + f₁ t * a' α)) +
            ∑ β : Fin r, ∑ γ : Fin r,
              (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ =
          pathBundleMorphism a t (f₁ t * f₂' - f₂ t * f₁') α := by
  intro r C hC f₁ f₂ f₁' f₂' a a' t hf₁ hf₂ ha α
  refine ⟨hf₂.mul (ha α), hf₁.mul (ha α), ?_⟩
  set S : ℝ := ∑ β : Fin r, ∑ γ : Fin r, (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ
  have hS_neg : S = -S := by
    calc
      S = ∑ γ : Fin r, ∑ β : Fin r, (f₁ t * a t β) * (f₂ t * a t γ) * C α β γ :=
            Finset.sum_comm
      _ = ∑ γ : Fin r, ∑ β : Fin r, -((f₁ t * a t γ) * (f₂ t * a t β) * C α γ β) := by
            refine Finset.sum_congr rfl ?_
            intro γ _
            refine Finset.sum_congr rfl ?_
            intro β _
            rw [hC α β γ]
            ring
      _ = -S := by
            simp only [Finset.sum_neg_distrib, S]
  have hS_zero : S = 0 := by linarith
  rw [hS_zero]
  unfold pathBundleMorphism
  ring

private lemma so3_action_algebroid_example :
    IsSkewStructure so3Bracket ∧
      ∀ (R ω t : ℝ),
        let γ : ℝ → Fin 3 → ℝ := fun s => ![R * Real.cos (ω * s), R * Real.sin (ω * s), 0]
        let γ' : Fin 3 → ℝ := ![-(R * ω * Real.sin (ω * t)), R * ω * Real.cos (ω * t), 0]
        let a : ℝ → Fin 3 → ℝ := fun _ => ![0, 0, ω]
        HasDerivAt γ γ' t ∧
        IsAPathAt so3Anchor (γ t) γ' a t ∧
        IsAnchorCompatible so3Anchor (γ t) γ' (pathBundleMorphism a) t := by
  constructor
  · intro α β γ
    fin_cases α <;> fin_cases β <;> fin_cases γ <;> simp [so3Bracket]
  · intro R ω t
    dsimp only
    have hderiv : HasDerivAt
        (fun s => ![R * Real.cos (ω * s), R * Real.sin (ω * s), (0 : ℝ)])
        ![-(R * ω * Real.sin (ω * t)), R * ω * Real.cos (ω * t), (0 : ℝ)] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · change HasDerivAt (fun s => R * Real.cos (ω * s)) (-(R * ω * Real.sin (ω * t))) t
        have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
          simpa using (hasDerivAt_id t).const_mul ω
        exact (hlin.cos.const_mul R).congr_deriv (by ring)
      · change HasDerivAt (fun s => R * Real.sin (ω * s)) (R * ω * Real.cos (ω * t)) t
        have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
          simpa using (hasDerivAt_id t).const_mul ω
        exact (hlin.sin.const_mul R).congr_deriv (by ring)
      · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) (0 : ℝ) t
        exact hasDerivAt_const t (0 : ℝ)
    have hapath : IsAPathAt so3Anchor
        ![R * Real.cos (ω * t), R * Real.sin (ω * t), (0 : ℝ)]
        ![-(R * ω * Real.sin (ω * t)), R * ω * Real.cos (ω * t), (0 : ℝ)]
        (fun _ => ![(0 : ℝ), 0, ω]) t := by
      funext i
      fin_cases i <;>
        simp [anchorEval, so3Anchor, Fin.sum_univ_three] <;>
        ring
    refine ⟨hderiv, hapath, ?_⟩
    exact (anchor_compat_iff_apath 3 3 so3Anchor _ _ _ t).mpr hapath

end OMA.S_mo_232534

theorem OMA.solution : type_of% @OMA.S_mo_232534.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_232534.bundle_morphism_bijection
  · exact OMA.S_mo_232534.anchor_compat_iff_apath
  · exact OMA.S_mo_232534.ce_chain_map_equiv
  · exact OMA.S_mo_232534.higgins_mackenzie_compat
  · exact OMA.S_mo_232534.so3_action_algebroid_example
