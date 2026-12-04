import Mathlib

/-!
# Greedy shortest paths and lack of inverse metric control

Source: https://mathoverflow.net/questions/285808

The question asks what its hypotheses say about the inclusion of the graph
vertex set into the metric space. This answers that explicit question by
giving a connected example with a transitive group of preserving ambient
isometries, infinitely many neighbors of unbounded ambient distance at each
vertex, and all nearest-neighbor choices giving shortest graph walks.
At a fixed vertex, arbitrarily small ambient balls have unbounded graph radius.
-/

namespace OMA.S_mo_285808

def GreedyNext {X V : Type*} [MetricSpace X] (graph : SimpleGraph V) (ι : V → X)
    (x t v : V) : Prop :=
  graph.Adj x v ∧ ∀ w, graph.Adj x w → dist (ι v) (ι t) ≤ dist (ι w) (ι t)

inductive GreedyWalk {X V : Type*} [MetricSpace X] (graph : SimpleGraph V) (ι : V → X)
    (target : V) : V → ℕ → Prop
  | stop : GreedyWalk graph ι target target 0
  | step {x v : V} {n : ℕ} :
      x ≠ target → GreedyNext graph ι x target v →
      GreedyWalk graph ι target v n → GreedyWalk graph ι target x (n + 1)

/-- The group of simultaneous ambient isometries and graph automorphisms. -/
def symmetries {X V : Type*} [MetricSpace X] (graph : SimpleGraph V) (ι : V → X) :
    Subgroup ((X ≃ᵢ X) × Equiv.Perm V) where
  carrier := {p | (∀ x, p.1 (ι x) = ι (p.2 x)) ∧
    (∀ x y, graph.Adj (p.2 x) (p.2 y) ↔ graph.Adj x y)}
  one_mem' := ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩
  mul_mem' := by
    rintro p q ⟨hp, hpG⟩ ⟨hq, hqG⟩
    refine ⟨?_, ?_⟩
    · intro x
      change p.1 (q.1 (ι x)) = ι (p.2 (q.2 x))
      rw [hq, hp]
    · intro x y
      change graph.Adj (p.2 (q.2 x)) (p.2 (q.2 y)) ↔ graph.Adj x y
      rw [hpG, hqG]
  inv_mem' := by
    rintro p ⟨hp, hpG⟩
    refine ⟨?_, ?_⟩
    · intro x
      change p.1⁻¹ (ι x) = ι (p.2⁻¹ x)
      apply p.1.injective
      simpa using (hp (p.2⁻¹ x)).symm
    · intro x y
      change graph.Adj (p.2⁻¹ x) (p.2⁻¹ y) ↔ graph.Adj x y
      simpa using (hpG (p.2⁻¹ x) (p.2⁻¹ y)).symm

/-- The subgroup of ambient isometries that preserve the embedded vertices and edges. -/
def ambientSymmetries {X V : Type*} [MetricSpace X] (graph : SimpleGraph V) (ι : V → X) :
    Subgroup (X ≃ᵢ X) :=
  (symmetries graph ι).map (MonoidHom.fst _ _)

theorem main :
  ∃ (X V : Type) (m : MetricSpace X) (graph : SimpleGraph V) (ι : V → X),
    letI : MetricSpace X := m
    Function.Injective ι ∧ graph.Connected ∧
    (∀ u v, ∃ e : ambientSymmetries graph ι, e.val (ι u) = ι v) ∧
    (∀ u, {v | graph.Adj u v}.Infinite) ∧
    (∀ u (R : ℝ), ∃ v, graph.Adj u v ∧ R < dist (ι u) (ι v)) ∧
    (∀ u t, u ≠ t → (∃ v, GreedyNext graph ι u t v) ∧
      ∀ v, GreedyNext graph ι u t v → graph.dist v t + 1 = graph.dist u t) ∧
    (∀ u t n, GreedyWalk graph ι t u n ↔ n = graph.dist u t) ∧
    ∃ u, ∀ (ε : ℝ), 0 < ε → ∀ N : ℕ,
      ∃ v, dist (ι u) (ι v) < ε ∧ N < graph.dist u v := by
  sorry

end OMA.S_mo_285808
