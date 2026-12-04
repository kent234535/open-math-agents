import Mathlib

/-!
# Expansion of random subgraphs of a bi-regular bipartite graph
Source: https://mathoverflow.net/questions/371370
Credit: @kent234535

This answers the source question whether every sufficiently small left set in the
sampled graph typically has at least half as many neighbors as vertices. A
uniform sample of size k from the right side has a left set of size d with one
sampled neighbor with probability tending to one as k grows. Here d > 4 is the fixed
right degree and the original left side has 4k vertices. The upper condition
on the right size expresses a bounded aspect ratio and covers any fixed large
aspect ratio in the post. The conclusion holds for every graph with these
degree bounds, so it applies in particular under the post's spectral assumption.
The powerset of fixed cardinality is the support of the uniform sampling law.
-/

namespace OMA.S_mo_371370

open Finset

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

abbrev Graph (L R : Type) := SimpleGraph (L ⊕ R)

def IsBipartite (G : Graph L R) : Prop :=
  (∀ u v : L, ¬ G.Adj (.inl u) (.inl v)) ∧
  (∀ u v : R, ¬ G.Adj (.inr u) (.inr v))

noncomputable def active (G : Graph L R) (S : Finset R) : Finset L := by
  classical
  exact univ.filter fun u => ∃ r ∈ S, G.Adj (.inl u) (.inr r)

noncomputable def sampledNeighbors (G : Graph L R) (S : Finset R) (X : Finset L) : Finset R := by
  classical
  exact S.filter fun r => ∃ u ∈ X, G.Adj (.inl u) (.inr r)

def sampleVertices (G : Graph L R) (S : Finset R) : Set (L ⊕ R) :=
  {v | Sum.elim (fun u : L => u ∈ active G S) (fun r : R => r ∈ S) v}

noncomputable def leftOf (G : Graph L R) (r : R) : Finset L := by
  classical
  exact univ.filter fun u => G.Adj (.inl u) (.inr r)

noncomputable def rightOf (G : Graph L R) (u : L) : Finset R := by
  classical
  exact univ.filter fun r => G.Adj (.inl u) (.inr r)

noncomputable def samplesWithoutWitness (G : Graph L R) (k d : ℕ) : Finset (Finset R) := by
  classical
  exact (univ.powersetCard k).filter fun S => ¬ ∃ X : Finset L,
    X ⊆ active G S ∧ X.card = d ∧ (sampledNeighbors G S X).card = 1

theorem main : ∀ (d D B : ℕ), 4 < d → 0 < D → 2 ≤ B →
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ (L R : Type) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
      (G : Graph L R),
      IsBipartite G → Fintype.card L = 4 * k →
      2 * k ≤ Fintype.card R → Fintype.card R ≤ B * k →
      (∀ r, (leftOf G r).card = d) → (∀ u, (rightOf G u).card = D) →
      ((samplesWithoutWitness G k d).card : ℝ) ≤ ε * (Nat.choose (Fintype.card R) k : ℝ) := by
  sorry

end OMA.S_mo_371370
