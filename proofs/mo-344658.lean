import OMAStatements.S_mo_344658
import Mathlib

/-!
# Smoothness and explicit formula for the negative-entropy conjugate

Proves `OMA.S_mo_344658.main` for any nonempty finite type `ι` and `ε > 0`:
1. Defines the Gibbs distribution `q i = exp(y i / ε) / ∑ j, exp(y j / ε)` in `stdSimplex ℝ ι`,
   shows `entropyValue ε y p ≤ ε * Real.log (∑ j, exp(y j / ε))` for all `p ∈ stdSimplex ℝ ι`
   using `log u ≤ u - 1` (`Real.log_le_sub_one_of_pos`), and verifies equality at `p = q`.
2. Deduces `ContDiff ℝ ⊤` directly from the closed-form log-sum-exp expression.
-/

open Finset Set
open OMA.S_mo_344658

namespace OMA.P_mo_344658

private lemma entropyConjugate_eq {ι : Type} [Fintype ι] [Nonempty ι]
    (ε : ℝ) (hε : 0 < ε) (y : ι → ℝ) :
    entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
  let Z : ℝ := ∑ i : ι, Real.exp (y i / ε)
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  let q : ι → ℝ := fun i => Real.exp (y i / ε) / Z
  have hq_pos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZ
  have hq_sum : ∑ i : ι, q i = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self hZ.ne'
  have hq_mem : q ∈ stdSimplex ℝ ι := ⟨fun i => (hq_pos i).le, hq_sum⟩
  have hy_eq : ∀ i, y i = ε * (Real.log (q i) + Real.log Z) := by
    intro i
    dsimp [q]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    field_simp [hε.ne']
    ring
  have h_ub : ∀ p ∈ stdSimplex ℝ ι, entropyValue ε y p ≤ ε * Real.log Z := by
    intro p hp
    rcases hp with ⟨hp0, hp_sum⟩
    have hterm : ∀ i, p i * y i - ε * (p i * Real.log (p i)) ≤
        ε * (p i * Real.log Z) + ε * (q i - p i) := by
      intro i
      have hlog : p i * Real.log (q i) - p i * Real.log (p i) ≤ q i - p i := by
        by_cases hpi : p i = 0
        · simp [hpi, (hq_pos i).le]
        · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi)
          have hdiv : p i * Real.log (q i) - p i * Real.log (p i) = p i * Real.log (q i / p i) := by
            rw [Real.log_div (hq_pos i).ne' hpi]
            ring
          rw [hdiv]
          have hineq := Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hpi_pos)
          have hmul := mul_le_mul_of_nonneg_left hineq hpi_pos.le
          have hrhs : p i * (q i / p i - 1) = q i - p i := by
            field_simp [hpi]
          exact hmul.trans_eq hrhs
      have hleft : p i * y i - ε * (p i * Real.log (p i)) =
          ε * (p i * Real.log Z) + ε * (p i * Real.log (q i) - p i * Real.log (p i)) := by
        rw [hy_eq i]
        ring
      rw [hleft]
      linarith [mul_le_mul_of_nonneg_left hlog hε.le]
    have hsum : entropyValue ε y p ≤
        ∑ i : ι, (ε * (p i * Real.log Z) + ε * (q i - p i)) :=
      Finset.sum_le_sum fun i _ => hterm i
    have hrhs : (∑ i : ι, (ε * (p i * Real.log Z) + ε * (q i - p i))) = ε * Real.log Z := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hp_sum, hq_sum]
      ring
    exact hsum.trans_eq hrhs
  have hq_val : entropyValue ε y q = ε * Real.log Z := by
    unfold entropyValue
    have hterm : ∀ i, q i * y i - ε * (q i * Real.log (q i)) = ε * Real.log Z * q i := by
      intro i
      rw [hy_eq i]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hq_sum, mul_one]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨entropyValue ε y q, Set.mem_image_of_mem _ hq_mem⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact h_ub p hp
  · refine le_csSup ⟨ε * Real.log Z, ?_⟩ ⟨q, hq_mem, hq_val⟩
    rintro _ ⟨p, hp, rfl⟩
    exact h_ub p hp

end OMA.P_mo_344658

open OMA.S_mo_344658 OMA.P_mo_344658 in
theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  refine ⟨entropyConjugate_eq ε hε, ?_⟩
  have hfun : entropyConjugate (ι := ι) ε =
      fun y : ι → ℝ => ε * Real.log (∑ i : ι, Real.exp (y i / ε)) :=
    funext (entropyConjugate_eq ε hε)
  rw [hfun]
  refine contDiff_const.mul (ContDiff.log ?_ fun y =>
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne')
  exact ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).div_const ε).exp
