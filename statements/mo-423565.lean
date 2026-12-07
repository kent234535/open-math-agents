import Mathlib

/-!
Problem: Can the Lie group $\operatorname{Aff}(1)$ of affine transformations $x \mapsto ax + b$ ($a \neq 0$)
be strictly extended to a larger finite-dimensional Lie group acting smoothly and faithfully on $\mathbb{R}$?
Source: https://mathoverflow.net/questions/423565

Answer: No. Any finite-dimensional real Lie group $G$ acting smoothly and faithfully on $\mathbb{R}$
into which $\operatorname{Aff}(1)$ embeds smoothly as a subgroup of affine transformations must coincide
with $\operatorname{Aff}(1)$ (the embedding is bijective and $\dim G = 2$).
-/

namespace OMA.S_mo_423565

open scoped Manifold ContDiff

/-- The affine group $\operatorname{Aff}(1)$ of invertible affine transformations $x \mapsto ax + b$
on $\mathbb{R}$ ($a \neq 0$). -/
structure Aff1 where
  a : ℝ
  b : ℝ
  ha : a ≠ 0

noncomputable instance : Group Aff1 where
  mul p q := ⟨p.a * q.a, p.a * q.b + p.b, mul_ne_zero p.ha q.ha⟩
  one := ⟨1, 0, one_ne_zero⟩
  inv p := ⟨p.a⁻¹, -p.a⁻¹ * p.b, inv_ne_zero p.ha⟩
  mul_assoc p q r := by
    change Aff1.mk _ _ _ = Aff1.mk _ _ _
    rw [Aff1.mk.injEq]
    refine ⟨?_, ?_⟩
    · change (p.a * q.a) * r.a = p.a * (q.a * r.a); ring
    · change (p.a * q.a) * r.b + (p.a * q.b + p.b) = p.a * (q.a * r.b + q.b) + p.b; ring
  one_mul p := by
    cases p
    change Aff1.mk _ _ _ = Aff1.mk _ _ _
    rw [Aff1.mk.injEq]
    refine ⟨?_, ?_⟩
    · change 1 * _ = _; ring
    · change 1 * _ + 0 = _; ring
  mul_one p := by
    cases p
    change Aff1.mk _ _ _ = Aff1.mk _ _ _
    rw [Aff1.mk.injEq]
    refine ⟨?_, ?_⟩
    · change _ * 1 = _; ring
    · change _ * 0 + _ = _; ring
  inv_mul_cancel p := by
    change Aff1.mk _ _ _ = Aff1.mk _ _ _
    rw [Aff1.mk.injEq]
    exact ⟨inv_mul_cancel₀ p.ha, by ring⟩

/-- Any finite-dimensional real Lie group $G$ acting smoothly and faithfully on $\mathbb{R}$
containing $\operatorname{Aff}(1)$ via a smooth homomorphism preserving the affine action
is isomorphic (bijective) to $\operatorname{Aff}(1)$ and has dimension $2$. -/
theorem main :
    ∀ {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G]
      [LieGroup 𝓘(ℝ, E) ∞ G] [MulAction G ℝ],
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : G × ℝ => p.1 • p.2) →
      (∀ g : G, (∀ x : ℝ, g • x = x) → g = 1) →
      ∀ ι : Aff1 →* G,
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
          (fun p : ℝ × ℝ => ι ⟨Real.exp p.1, p.2, Real.exp_ne_zero p.1⟩) →
        (∀ (p : Aff1) (x : ℝ), ι p • x = p.a * x + p.b) →
        Function.Bijective ι ∧ Module.finrank ℝ E = 2 := by
  sorry

end OMA.S_mo_423565
