import Mathlib

/-!
Non-embedding on geometric points, already for g=1 and n=0.

Take the standard Néron polygons over an algebraically closed field.
Glue ∞ of line i to 0 of line i+1 cyclically, starting with one or more
projective lines. These are connected, genus one (one circuit), semistable
(two branches on each normalization component). We work with their actual
closed points: a node per gluing, and a copy of the multiplicative group
per smooth component. A nonempty open on a component contains all but
finitely many smooth points there; the smooth part of a component is open.
This is the Zariski topology since the normalization is finite surjective.

On such geometric points the operation in the question leaves a smooth
mark alone. At a node it inserts a projective line, with 0 and ∞ attached
and 1 marked. Label this new line first, numbering the others cyclically.
These prescriptions fix the output up to isomorphism independently of
any extension of the operation to families.

We exhibit inputs with identical pointed output for which there is not
even a continuous surjection on closed points in one direction. In
particular they cannot be isomorphic. An immersion of stacks is a
monomorphism and must be injective on geometric isomorphism classes.
-/
namespace OMA.S_mo_483541

abbrev NeronPolygon (K : Type) [Field K] (m : ℕ) := Fin m ⊕ (Fin m × Kˣ)
abbrev Pointed (K : Type) [Field K] := Σ n : ℕ, NeronPolygon K (n+1)

variable {K : Type} [Field K] {m : ℕ}

def onLine (i : Fin m) (p : NeronPolygon K m) : Prop :=
  match p with
  | .inl j => i = j ∨ i.val = (j.val + 1) % m
  | .inr q => i = q.1

def zOpen (U : Set (NeronPolygon K m)) : Prop :=
  ∀ i : Fin m, (∃ p ∈ U, onLine i p) →
    {t : Kˣ | Sum.inr (i, t) ∉ U}.Finite

def mark : Pointed K → Pointed K
  | ⟨n, .inl _⟩ => ⟨n+1, .inr (0, 1)⟩
  | ⟨n, .inr p⟩ => ⟨n, .inr p⟩

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [Infinite kˣ],
    ∃ a b : Pointed k, mark a = mark b ∧
      ¬ ∃ f : NeronPolygon k (a.1+1) → NeronPolygon k (b.1+1),
        Function.Surjective f ∧ ∀ U, zOpen U → zOpen (f ⁻¹' U) := by
  sorry
end OMA.S_mo_483541
