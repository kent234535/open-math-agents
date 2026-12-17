import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
The geometric meaning of two Lie derivatives.

Use the definition of Lie differentiation by pullback along the local flow.
On the bundle of pairs (x,u,v) with u,v tangent at x the lifted flow sends
(x,u,v) to (Φ_t x, dΦ_t u, dΦ_t v). Thus the pullback of the metric evaluated
on that pair is the scalar function g of the transported pair. The proof
works for any scalar observation and any such local action. Values outside
the time domain are arbitrary. Only germs around zero are used.
-/

namespace OMA.S_mo_225366
open Filter Topology

abbrev PairAt {M : Type} (T : M → Type) := Σ x, T x × T x

noncomputable def lie {P : Type} (F : ℝ → P → P) (g : P → ℝ) (z : P) : ℝ :=
  deriv (fun t => g (F t z)) 0

/-- The acceleration at zero is scale times the initial metric exactly
when the twice Lie-differentiated metric is that multiple. We also
distinguish the mixed derivative of two successive pullbacks from
travelling for time t twice and taking the second derivative in t. -/
theorem main :
    ∀ (M : Type) (T : M → Type) (F : ℝ → PairAt T → PairAt T)
      (g : PairAt T → ℝ) (scale : M → ℝ),
    (∀ z, F 0 z = z) →
    (∀ z, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), F s (F t z) = F (t+s) z) →
    (∀ z, ∀ᶠ t in 𝓝 (0 : ℝ), F t (F t z) = F (t+t) z) →
    (∀ z, DifferentiableAt ℝ (deriv (fun t => g (F t z))) 0) →
    ((∀ z, lie F (lie F g) z = scale z.1 * g z) ↔
      (∀ z, HasDerivAt (deriv (fun t => g (F t z))) (scale z.1 * g (F 0 z)) 0)) ∧
    (∀ z, deriv (fun t => deriv (fun s => g (F s (F t z))) 0) 0 =
      deriv (deriv (fun t => g (F t z))) 0) ∧
    (∀ z, deriv (deriv (fun t => g (F t (F t z)))) 0 = 4 * lie F (lie F g) z) := by
  sorry

end OMA.S_mo_225366
