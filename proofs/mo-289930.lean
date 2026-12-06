import OMAStatements.S_mo_289930
import Mathlib

/-!
# Disproof for MathOverflow 289930

Shows that the on-`Ω` coupling reading in `OMA.S_mo_289930.main` fails on `Ω = Bool` equipped
with `P = (1 / 3) • dirac false + (2 / 3) • dirac true`, `X = ![2, 1]`, `Y = ![1, 2]`
(indexing `false ↦ 0`, `true ↦ 1`): `Y` stochastically dominates `X`, yet `false` has nonzero
measure `1 / 3` and is the unique atom of mass `1 / 3`, forcing any coupling `X' =ᵈ X`, `Y' =ᵈ Y`
on `Ω \ N` to satisfy `X' false = 2 > 1 = Y' false`.
-/

namespace OMA.P_mo_289930

end OMA.P_mo_289930

open MeasureTheory

/-- Disproves `OMA.S_mo_289930.main` via the two-atom space `Bool` with weights `1/3` and `2/3`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := by
  intro hmain
  let p1 : ENNReal := ENNReal.ofReal (1 / 3)
  let p2 : ENNReal := ENNReal.ofReal (2 / 3)
  let P : Measure Bool := p1 • Measure.dirac false + p2 • Measure.dirac true
  have hp1_ne0 : p1 ≠ 0 := by simp [p1]
  have hp12_sum : p1 + p2 = 1 := by
    dsimp [p1, p2]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hp_univ : P Set.univ = 1 := by
    simp [P, hp12_sum]
  have : IsProbabilityMeasure P := ⟨hp_univ⟩
  have hP_false : P {false} = p1 := by
    simp [P]
  have hP_true : P {true} = p2 := by
    simp [P]
  have hp1_ne_p2 : p1 ≠ p2 := by
    intro h
    have h' := congr_arg ENNReal.toReal h
    dsimp [p1, p2] at h'
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at h'
    norm_num at h'
  let X : Bool → ℝ := fun b => if b then 1 else 2
  let Y : Bool → ℝ := fun b => if b then 2 else 1
  have hXm : Measurable X := Measurable.of_discrete
  have hYm : Measurable Y := Measurable.of_discrete
  have hXpos : ∀ ω, 0 < X ω := by intro ω; cases ω <;> norm_num [X]
  have hYpos : ∀ ω, 0 < Y ω := by intro ω; cases ω <;> norm_num [Y]
  have hdom : ∀ x : ℝ, P {ω | x < X ω} ≤ P {ω | x < Y ω} := by
    intro x
    by_cases hx1 : x < 1
    · have hsx : {ω | x < X ω} = Set.univ := by
        ext b; cases b <;> simp [X] <;> linarith
      have hsy : {ω | x < Y ω} = Set.univ := by
        ext b; cases b <;> simp [Y] <;> linarith
      rw [hsx, hsy]
    · by_cases hx2 : x < 2
      · have hsx : {ω | x < X ω} = {false} := by
          ext b; cases b <;> simp [X] <;> linarith
        have hsy : {ω | x < Y ω} = {true} := by
          ext b; cases b <;> simp [Y] <;> linarith
        rw [hsx, hsy, hP_false, hP_true]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · have hsx : {ω | x < X ω} = ∅ := by
          ext b; cases b <;> simp [X] <;> linarith
        have hsy : {ω | x < Y ω} = ∅ := by
          ext b; cases b <;> simp [Y] <;> linarith
        rw [hsx, hsy]
  obtain ⟨N, hN0, X', Y', Z, hX'm, hY'm, _, hmapX, hmapY, hZ⟩ :=
    hmain Bool P X Y hXm hYm hXpos hYpos hdom
  have hfN : false ∉ N := by
    intro hf
    have hle : P {false} ≤ P N := measure_mono (Set.singleton_subset_iff.mpr hf)
    rw [hN0, hP_false] at hle
    exact hp1_ne0 (le_antisymm hle zero_le)
  have hX'f : X' false = 2 := by
    have hm : P {ω | X' ω = 2} = p1 := by
      have h0 := congr_arg (fun μ : Measure ℝ => μ {2}) hmapX
      rw [Measure.map_apply hX'm (measurableSet_singleton 2),
        Measure.map_apply hXm (measurableSet_singleton 2)] at h0
      have hpre : X ⁻¹' {2} = {false} := by
        ext b; cases b <;> simp [X]
      rw [hpre, hP_false] at h0
      exact h0
    by_contra hne
    by_cases hXt : X' true = 2
    · have hset : {ω | X' ω = 2} = {true} := by
        ext b; cases b <;> simp [hne, hXt]
      rw [hset, hP_true] at hm
      exact hp1_ne_p2 hm.symm
    · have hset : {ω | X' ω = 2} = ∅ := by
        ext b; cases b <;> simp [hne, hXt]
      rw [hset, measure_empty] at hm
      exact hp1_ne0 hm.symm
  have hY'f : Y' false = 1 := by
    have hm : P {ω | Y' ω = 1} = p1 := by
      have h0 := congr_arg (fun μ : Measure ℝ => μ {1}) hmapY
      rw [Measure.map_apply hY'm (measurableSet_singleton 1),
        Measure.map_apply hYm (measurableSet_singleton 1)] at h0
      have hpre : Y ⁻¹' {1} = {false} := by
        ext b; cases b <;> simp [Y]
      rw [hpre, hP_false] at h0
      exact h0
    by_contra hne
    by_cases hYt : Y' true = 1
    · have hset : {ω | Y' ω = 1} = {true} := by
        ext b; cases b <;> simp [hne, hYt]
      rw [hset, hP_true] at hm
      exact hp1_ne_p2 hm.symm
    · have hset : {ω | Y' ω = 1} = ∅ := by
        ext b; cases b <;> simp [hne, hYt]
      rw [hset, measure_empty] at hm
      exact hp1_ne0 hm.symm
  obtain ⟨hZnn, hYeq⟩ := hZ false hfN
  rw [hX'f, hY'f] at hYeq
  linarith
