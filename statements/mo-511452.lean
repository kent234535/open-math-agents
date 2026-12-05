import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Path

/-!
For Nate River's question (https://mathoverflow.net/questions/511452), the volume
ratio converges to the relative volume of a closed body determined by finite
paths. For each integer displacement `z`, let `c(z)` be the infimum of the
lengths of paths in the tubes from the origin to `z`. Take the closure of the
union of the radial intervals from zero to `z / c(z)` over all nonzero `z`.
The limiting ratio is the volume of this body divided by the Euclidean unit
ball volume. The function `u` is the Lipschitz extension stipulated in the
question.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

noncomputable section

namespace OMA.S_mo_511452

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The closed intervals surviving the first `k` removals. -/
def stages (α : ℝ) : ℕ → Set (ℝ × ℝ)
  | 0 => {(-1 / 2, 1 / 2)}
  | k + 1 => {q | ∃ p ∈ stages α k,
      q = (p.1, (p.1 + p.2 - α ^ (k + 1)) / 2) ∨
      q = ((p.1 + p.2 + α ^ (k + 1)) / 2, p.2)}

/-- The open middle gaps at all stages, repeated by integer translation. -/
def gaps (α : ℝ) : Set ℝ :=
  {x | ∃ (j : ℤ) (k : ℕ) (p : ℝ × ℝ), p ∈ stages α k ∧
    (p.1 + p.2 - α ^ (k + 1)) / 2 < x - (j : ℝ) ∧
    x - (j : ℝ) < (p.1 + p.2 + α ^ (k + 1)) / 2}

/-- The complement of the Cartesian power of the periodic Cantor set. -/
def tubes (n : ℕ) (α : ℝ) : Set (E n) := {x | ∃ i, x i ∈ gaps α}

/-- Integer coordinates as a point in Euclidean space. -/
def lattice {n : ℕ} (z : Fin n → ℤ) : E n := WithLp.toLp 2 (fun i => (z i : ℝ))

/-- Euclidean arclength, with value infinity for a nonrectifiable path. -/
def curveLength {X : Type*} [PseudoEMetricSpace X] {x y : X} (p : Path x y) : ℝ≥0∞ :=
  eVariationOn p.extend (Icc 0 1)

/-- The path distance with curves constrained to the given region. -/
def intrinsic {X : Type*} [PseudoEMetricSpace X] (T : Set X) (x y : X) : ℝ≥0∞ :=
  ⨅ p : {p : Path x y // range p ⊆ T}, curveLength p.1

/-- All velocities obtained by scaling a lattice displacement and its travel time. -/
def speedPoints {n : ℕ} (u : E n → ℝ) : Set (E n) :=
  {x | ∃ (z : Fin n → ℤ) (a : ℝ), 0 ≤ a ∧ a * u (lattice z) ≤ 1 ∧ x = a • lattice z}

/-- The closed body of lattice velocities for the prescribed travel cost. -/
def effectiveBody {n : ℕ} (u : E n → ℝ) : Set (E n) := closure (speedPoints u)

/-- The time sublevel set in coordinates rescaled by time. -/
def normalized {n : ℕ} (u : E n → ℝ) (t : ℝ) : Set (E n) := {x | u (t • x) ≤ t}

/-- The volume ratio converges to the relative volume of the finite-path body. -/
theorem main : ∀ (n : ℕ) (α : ℝ) (L : ℝ≥0) (u : E n → ℝ),
    2 ≤ n → 0 < α → α < 1 / 3 → LipschitzWith L u →
    (∀ x ∈ tubes n α, 0 ≤ u x ∧ intrinsic (tubes n α) 0 x = ENNReal.ofReal (u x)) →
    Tendsto
      (fun t : ℝ => (volume {x : E n | u x ≤ t}).toReal /
        (volume (closedBall (0 : E n) t)).toReal)
      atTop
      (𝓝 ((volume (effectiveBody (fun z : E n => (intrinsic (tubes n α) 0 z).toReal))).toReal /
        (volume (closedBall (0 : E n) 1)).toReal)) := by sorry

end OMA.S_mo_511452
