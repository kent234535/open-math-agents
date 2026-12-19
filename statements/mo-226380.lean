import Mathlib

/-!
# Euler structures modulo p (MathOverflow 226380)

The question also asks for a homotopy-theoretic sense of a nonvanishing
field modulo p. Use the Euler-chain definition of a combinatorial Euler
structure, with coefficients reduced modulo p. This answers that alternative
question and makes no assertion about actual sections of a spectrum bundle.

For any finite cell decomposition of a compact connected smooth manifold,
put one marked point in each cell. An Euler chain cancels the signed
zero-cycle of these points, with weight (-1)^dimension. We work with genuine
continuous singular paths modulo boundaries of continuous triangles.
The resulting classes exist exactly when the alternating cell count is zero
modulo p. In that case the first singular homology group acts simply
transitively by addition. The proof only needs path connectedness, so the
statement allows arbitrary finite marked data and does not need a choice
of triangulation theorem.
-/

namespace OMA.S_mo_226380

abbrev Triangle := {s : unitInterval × unitInterval // s.1 ≤ s.2}

def edge01 : C(unitInterval, Triangle) :=
  ⟨fun t => ⟨(0,t), bot_le⟩, by fun_prop⟩

def edge12 : C(unitInterval, Triangle) :=
  ⟨fun t => ⟨(t,1), le_top⟩, by fun_prop⟩

def edge02 : C(unitInterval, Triangle) :=
  ⟨fun t => ⟨(t,t), le_rfl⟩, by fun_prop⟩

variable (X : Type) [TopologicalSpace X] (p : ℕ)

abbrev Chains := C(unitInterval, X) →₀ ZMod p

noncomputable def boundary : Chains X p →ₗ[ZMod p] (X →₀ ZMod p) :=
  Finsupp.linearCombination (ZMod p) fun γ =>
    Finsupp.single (γ 1) 1 - Finsupp.single (γ 0) 1

noncomputable def faces (s : C(Triangle, X)) : Chains X p :=
  Finsupp.single (s.comp edge12) 1 - Finsupp.single (s.comp edge02) 1 +
    Finsupp.single (s.comp edge01) 1

noncomputable def boundaries : Submodule (ZMod p) (Chains X p) :=
  Submodule.span (ZMod p) (Set.range (faces X p))

abbrev Classes := Chains X p ⧸ boundaries X p

def represents (z : X →₀ ZMod p) (c : Classes X p) : Prop :=
  ∃ γ : Chains X p, (boundaries X p).mkQ γ = c ∧ boundary X p γ = z

noncomputable def eulerCycle {ι : Type} [Fintype ι] (dim : ι → ℕ) (point : ι → X) :
    X →₀ ZMod p := ∑ i, (-1 : ZMod p) ^ dim i • Finsupp.single (point i) 1

theorem main : ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (p : ℕ) (ι : Type) [Fintype ι] (dim : ι → ℕ) (point : ι → X),
    boundaries X p ≤ LinearMap.ker (boundary X p) ∧
    ((∃ c, represents X p (eulerCycle X p dim point) c) ↔
      (∑ i, (-1 : ZMod p) ^ dim i) = 0) ∧
    (∀ c, represents X p (eulerCycle X p dim point) c →
      ∀ d, represents X p (eulerCycle X p dim point) d ↔
        ∃! h, represents X p 0 h ∧ h + c = d) := by
  sorry

end OMA.S_mo_226380
