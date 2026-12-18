import OMAStatements.S_mo_42775

open Polynomial OMA.S_mo_42775

open PrimeSpectrum IsLocalization PowerSeries Module

namespace OMA.P_mo_42775

universe u

private lemma toPowerSeries_injective (k : Type u) [Field k] :
    Function.Injective (toPowerSeries k) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨⟨p, s⟩, rfl⟩ := mk'_surjective (Ideal.span {(X : k[X])}).primeCompl a
  have hspec := congrArg (OMA.S_mo_42775.toPowerSeries k) (mk'_spec' (A k) p s)
  dsimp only at ha
  rw [map_mul, ha, mul_zero] at hspec
  have hlift : (0 : PowerSeries k) = Polynomial.coeToPowerSeries.ringHom p := by
    simpa [OMA.S_mo_42775.toPowerSeries, lift_eq] using hspec
  have hp : p = 0 := by
    ext n
    have hcoeff := congrArg (PowerSeries.coeff n) hlift.symm
    simpa [Polynomial.coeToPowerSeries.ringHom_apply] using hcoeff
  dsimp only
  rw [hp, mk'_zero]

private lemma isTorsionFree_powerSeries (k : Type u) [Field k] :
    IsTorsionFree (A k) (PowerSeries k) := by
  refine IsTorsionFree.of_smul_eq_zero fun {a f} h => ?_
  rw [Algebra.smul_def] at h
  rcases mul_eq_zero.mp h with ha | hf
  · left
    exact toPowerSeries_injective k (by simpa [RingHom.algebraMap_toAlgebra] using ha)
  · exact Or.inr hf

private lemma eq_maximalIdeal_of_ne_bot (k : Type u) [Field k]
    (q : PrimeSpectrum (PowerSeries k)) (hq : q.asIdeal ≠ ⊥) :
    q.asIdeal = IsLocalRing.maximalIdeal (PowerSeries k) := by
  have hmax := q.isPrime.isMaximal hq
  exact IsLocalRing.eq_maximalIdeal hmax

private lemma isOpen_of_stableUnderGeneralization (k : Type u) [Field k]
    (S : Set (PrimeSpectrum (PowerSeries k)))
    (hgen : StableUnderGeneralization S) : IsOpen S := by
  by_cases hne : S.Nonempty
  · let botPt : PrimeSpectrum (PowerSeries k) := ⟨⊥, Ideal.isPrime_bot⟩
    have hbot : botPt ∈ S := by
      rcases hne with ⟨q, hq⟩
      have hspec := (le_iff_specializes botPt q).mp bot_le
      exact hgen hspec hq
    by_cases hall : ∀ q : PrimeSpectrum (PowerSeries k), q ∈ S
    · convert isOpen_univ
      ext q
      simp [hall q]
    · push Not at hall
      rcases hall with ⟨q₀, hq₀⟩
      have hsub : S = (basicOpen (X : PowerSeries k) :
          Set (PrimeSpectrum (PowerSeries k))) := by
        ext q
        constructor
        · intro hq
          change (X : PowerSeries k) ∉ q.asIdeal
          intro hX
          have hq_ne_bot : q.asIdeal ≠ ⊥ := by
            intro hbotq
            rw [hbotq, Ideal.mem_bot] at hX
            exact X_ne_zero hX
          have hq₀_ne_bot : q₀.asIdeal ≠ ⊥ := by
            intro hbotq₀
            have : q₀ = botPt := PrimeSpectrum.ext hbotq₀
            exact hq₀ (this ▸ hbot)
          have hq_eq := eq_maximalIdeal_of_ne_bot k q hq_ne_bot
          have hq₀_eq := eq_maximalIdeal_of_ne_bot k q₀ hq₀_ne_bot
          have : q = q₀ := PrimeSpectrum.ext (hq_eq.trans hq₀_eq.symm)
          exact hq₀ (this ▸ hq)
        · intro hq
          change (X : PowerSeries k) ∉ q.asIdeal at hq
          by_cases h0 : q.asIdeal = ⊥
          · have : q = botPt := PrimeSpectrum.ext h0
            exact this ▸ hbot
          · exfalso
            apply hq
            rw [eq_maximalIdeal_of_ne_bot k q h0, IsLocalRing.mem_maximalIdeal]
            intro hu
            rw [isUnit_iff_constantCoeff] at hu
            simp at hu
      rw [hsub]
      exact isOpen_basicOpen
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isOpen_empty

private lemma isOpenMap_comap_baseChange (k : Type u) [Field k] :
    IsOpenMap (comap
      (algebraMap (PowerSeries k) (TensorProduct (A k) (PowerSeries k) (PowerSeries k)))) := by
  have : IsTorsionFree (A k) (PowerSeries k) := isTorsionFree_powerSeries k
  have : Flat (A k) (PowerSeries k) := inferInstance
  have : Flat (PowerSeries k)
      (TensorProduct (A k) (PowerSeries k) (PowerSeries k)) :=
    Flat.baseChange (A k) (PowerSeries k) (PowerSeries k)
  have : Algebra.HasGoingDown (PowerSeries k)
      (TensorProduct (A k) (PowerSeries k) (PowerSeries k)) :=
    Algebra.HasGoingDown.of_flat
  have hgen : GeneralizingMap (comap
      (algebraMap (PowerSeries k) (TensorProduct (A k) (PowerSeries k) (PowerSeries k)))) :=
    Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance
  intro U hU
  apply isOpen_of_stableUnderGeneralization k
  rintro x y hxy ⟨P, hPU, rfl⟩
  rcases hgen hxy with ⟨Q, hQP, hQx⟩
  exact ⟨Q, hU.stableUnderGeneralization hQP hPU, hQx⟩

end OMA.P_mo_42775

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42775.main) := by
  intro h
  exact h (ULift ℚ) (OMA.P_mo_42775.isOpenMap_comap_baseChange (ULift ℚ))
