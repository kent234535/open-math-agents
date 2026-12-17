import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace

/-!
Genus-one one-point version, to every finite order N, allowing the
insertions to depend on the cutoff. Use the higher Zhu realization
(Dong, Li and Mason, Vertex operator algebras and associative algebras,
arXiv:q-alg/9612010). For a rational VOA take A = A_N(V), q the quotient
of the state space, and M i n the degree n subspace of the i-th simple
module. In degrees 0 through N the action of q(v) is the zero mode o(v).
The algebra is semisimple and the nonzero graded pieces are simple,
with top spaces distinguished by the module label and grade. These
structural facts of higher Zhu theory are used, not reproved.

After removing the usual leading power of the series and dividing by
the top dimension, coeff gives the actual graded zero-mode trace.
We construct insertions isolating the modules simultaneously to order N.
Summing products over these insertions gives Kronecker orthogonality
at (0,0), with all other bidegrees in the square through N vanishing.
No unitarity of an S-matrix, trace separation, or choice of matrix units
is assumed. This is a pairing using insertions, not an assertion that
the ordinary characters have to distinguish modules.
-/
namespace OMA.S_mo_326956

noncomputable def coeff {ι V A : Type} [Ring A] (q : V → A)
    (M : ι → ℕ → Type) [∀ i n, AddCommGroup (M i n)]
    [∀ i n, Module ℂ (M i n)] [∀ i n, Module A (M i n)]
    [∀ i n, SMulCommClass A ℂ (M i n)] [∀ i n, FiniteDimensional ℂ (M i n)]
    (i : ι) (n : ℕ) (v : V) : ℂ :=
  LinearMap.trace ℂ (M i n) (DistribSMul.toLinearMap ℂ (M i n) (q v)) /
    (Module.finrank ℂ (M i 0) : ℂ)

theorem main :
    ∀ (N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
      (V A : Type) [Ring A] [IsSemisimpleRing A] (q : V → A)
      (M : ι → ℕ → Type) [∀ i n, AddCommGroup (M i n)]
      [∀ i n, Module ℂ (M i n)] [∀ i n, Module A (M i n)]
      [∀ i n, SMulCommClass A ℂ (M i n)] [∀ i n, FiniteDimensional ℂ (M i n)],
    Function.Surjective q →
    (∀ i, IsSimpleModule A (M i 0)) →
    (∀ i n, n ≤ N → IsSimpleModule A (M i n) ∨ Subsingleton (M i n)) →
    (∀ i j n, n ≤ N → Nonempty (M i 0 ≃ₗ[A] M j n) → i = j ∧ n = 0) →
    ∃ v : ι → V,
      (∀ i j n, n ≤ N → coeff q M j n (v i) = if i = j ∧ n = 0 then 1 else 0) ∧
      ∀ i j n m, n ≤ N → m ≤ N →
        (∑ k, coeff q M i n (v k) * star (coeff q M j m (v k))) =
          if i = j ∧ n = 0 ∧ m = 0 then 1 else 0 := by
  sorry
end OMA.S_mo_326956
