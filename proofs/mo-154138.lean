import OMAStatements.S_mo_154138
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.IntegralDomain

namespace OMA.P_mo_154138

private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hp
  by_cases h : P = ⊥
  · subst P
    apply le_antisymm _ bot_le
    intro x hx
    have hu := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    rw [Ideal.mem_bot]
    omega
  · have hmax : P.IsMaximal := hp.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem finite_field (R : Type) [Field R] [Algebra.FiniteType ℤ R] : Finite R := by
  let : IsJacobsonRing ℤ := int_jacobson
  have hfin : Module.Finite ℤ R := finite_of_finite_type_of_isJacobsonRing ℤ R
  let J : Ideal ℤ := RingHom.ker (algebraMap ℤ R)
  have hJ : J.IsMaximal := Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ R
  have hne : J ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hJ Int.not_isField
  have hq : Finite (ℤ ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hne
  let : Algebra (ℤ ⧸ J) R :=
    (Ideal.Quotient.lift J (algebraMap ℤ R) (fun _ h => h)).toAlgebra
  have hm : Module.Finite (ℤ ⧸ J) R := Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ J) R
  exact Module.finite_of_finite (ℤ ⧸ J)

private theorem criterion (R K : Type) [CommRing R] [IsDomain R] [Field K]
    [Algebra.FiniteType ℤ R] [Algebra R K] [IsFractionRing R K] :
    ringKrullDim R = 0 ↔ Finite K := by
  constructor
  · intro h
    have hdim : Ring.KrullDimLE 0 R := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr h
    have hf : IsField R := Ring.KrullDimLE.isField_of_isDomain
    have hsur : Function.Surjective (algebraMap R K) := IsFractionRing.surjective_iff_isField.mpr hf
    suffices Finite R from Finite.of_surjective _ hsur
    let := hf.toField
    exact finite_field R
  · intro h
    have hr : Finite R := Finite.of_injective (algebraMap R K) (IsFractionRing.injective R K)
    exact ringKrullDim_eq_zero_of_isField (Finite.isField_of_domain R)

end OMA.P_mo_154138

open OMA.P_mo_154138

theorem OMA.solution : type_of% @OMA.S_mo_154138.main := by
  refine ⟨criterion, ?_, ?_⟩
  · intro K _ h
    exact ⟨inferInstance, inferInstance, ringKrullDim_eq_zero_of_field K⟩
  · exact ⟨inferInstance, inferInstance, IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField⟩
