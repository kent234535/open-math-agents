import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Separable extensions & topology vs inseparable extensions and algebra (MathOverflow 322457)

We formalize the dichotomy behind Osserman's yoga:
"Phenomena relating to topology can only change under separable extensions, while
phenomena relating to algebra can only change under inseparable extensions."

1. **Purely inseparable extensions preserve topology universally**: For any
   purely inseparable field extension `K / k` and any `k`-algebra `R`, the
   induced map `Spec (R ⊗[k] K) → Spec R` is a homeomorphism.
2. **Nontrivial purely inseparable extensions destroy reducedness / unramifiedness**:
   For any purely inseparable extension `L / K` with `(algebraMap K L).range ≠ ⊤`,
   `L / K` is not formally unramified and `L ⊗[K] L` is not reduced.
3. **Separable extensions preserve algebra**: Any algebraic separable field
   extension `L / K` is formally unramified, and if `L / K` is essentially of
   finite type then `L ⊗[K] L` is reduced.
4. **Separable extensions can change topology**: `ℂ / ℝ` is separable (and
   formally unramified), yet `Spec (ℂ ⊗[ℝ] ℂ) → Spec ℂ` is not injective
   (hence not a homeomorphism), since `ℂ ⊗[ℝ] ℂ` has distinct prime ideals
   lying over `(0) ⊂ ℂ`.
-/

namespace OMA.S_mo_322457

open TensorProduct

/-- **Main Theorem (MO 322457)**:
1. Purely inseparable field extensions induce universal homeomorphisms on `PrimeSpectrum`.
2. Any nontrivial purely inseparable extension `L / K` (`(algebraMap K L).range ≠ ⊤`)
   fails to be formally unramified and has non-reduced `L ⊗[K] L`.
3. Any separable field extension `L / K` is formally unramified, and if
   `Algebra.EssFiniteType K L` then `L ⊗[K] L` is reduced.
4. `Algebra.IsSeparable ℝ ℂ` holds, yet `PrimeSpectrum.comap (algebraMap ℂ (ℂ ⊗[ℝ] ℂ))`
   is not a homeomorphism (in fact not injective). -/
theorem main :
    (∀ (k K R : Type) [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra k R]
      [IsPurelyInseparable k K],
      IsHomeomorph (PrimeSpectrum.comap (algebraMap R (R ⊗[k] K)))) ∧
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L],
      (algebraMap K L).range ≠ ⊤ →
      (Algebra.EssFiniteType K L → ¬ Algebra.FormallyUnramified K L) ∧ ¬ IsReduced (L ⊗[K] L)) ∧
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L],
      Algebra.FormallyUnramified K L ∧
      (Algebra.EssFiniteType K L → IsReduced (L ⊗[K] L))) ∧
    (Algebra.IsSeparable ℝ ℂ ∧
      ¬ IsHomeomorph (PrimeSpectrum.comap (algebraMap ℂ (ℂ ⊗[ℝ] ℂ)))) := by
  sorry

end OMA.S_mo_322457
