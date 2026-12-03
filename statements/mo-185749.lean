import Mathlib

/-!
# Clustering in a graph on Boolean functions

Source: https://mathoverflow.net/questions/185749
Credit: @kent234535

The vertices are maps from n-bit words to n-bit words. An edge from f to g
is labeled by a map h such that f = h ∘ g and h depends only on some k
coordinates. Dependence on fewer coordinates is allowed when the determining
set can be enlarged to size k. Loops are retained. Each edge with at least
one endpoint in S contributes once to the incident count, including a loop.
We count only subsets with a defined proportion, namely positive incident count.
The literature question is separate from this exact counting question.
-/

namespace OMA.S_mo_185749

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Vertex (n : ℕ) := Word n → Word n

def Depends {n : ℕ} (K : Finset (Fin n)) (h : Vertex n) : Prop :=
  ∀ x y, (∀ i ∈ K, x i = y i) → h x = h y

def Labels {n : ℕ} (k : ℕ) (f g h : Vertex n) : Prop :=
  (∃ K : Finset (Fin n), K.card = k ∧ Depends K h) ∧ f = h ∘ g

noncomputable def edgeCount {n : ℕ} (k : ℕ) (f g : Vertex n) : ℕ := by
  classical
  exact (Finset.univ.filter (Labels k f g)).card

def project {n : ℕ} (K : Finset (Fin n)) (x : Word n) :
    {i : Fin n // i ∈ K} → Bool :=
  fun i => x i

/-- Generate the edge labels from tables on just the chosen coordinates. -/
noncomputable def tables {n : ℕ} (K : Finset (Fin n)) (f g : Vertex n) :
    Finset (Vertex n) := by
  classical
  exact
    (Finset.univ.filter (fun t : ({i : Fin n // i ∈ K} → Bool) → Word n =>
      ∀ x, t (project K (g x)) = f x)).image
      (fun t => t ∘ project K)

noncomputable def tableCount {n : ℕ} (k : ℕ) (f g : Vertex n) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin n)).powersetCard k).biUnion
    fun K => tables K f g).card

/-- Count a-element subsets whose internal edges are at least a b fraction
of their incident edges, using the supplied edge multiplicities. -/
noncomputable def clusterCount {n : ℕ} (a : ℕ) (b : ℝ)
    (count : Vertex n → Vertex n → ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Vertex n)).powersetCard a |>.filter fun S =>
    let internal := ∑ f ∈ S, ∑ g ∈ S, count f g
    let incident := ∑ f : Vertex n, ∑ g : Vertex n,
      if f ∈ S ∨ g ∈ S then count f g else 0
    0 < incident ∧ b * (incident : ℝ) ≤ (internal : ℝ)).card

/-- An exact finite formula for all the requested subset counts. The union of
the generated tables counts each label only once across coordinate choices. -/
theorem main :
    ∀ n k a : ℕ, ∀ b : ℝ,
      clusterCount (n := n) a b (edgeCount k) = clusterCount (n := n) a b (tableCount k) := by
  sorry

end OMA.S_mo_185749
