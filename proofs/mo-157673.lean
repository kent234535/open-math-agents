import OMAStatements.S_mo_157673
import Mathlib

/-!
# Disproof of polynomial box-count growth in fixed `B` (`mo-157673`)

Taking `n = 2`, the polynomial `F = X₀ - X₁^2` from the source discussion
(which has `totalDegree = 2 > 0`), and fixed `B = 10 > 0`, every vector `x` in
the counted set lies in the finite box `[-20, 20]^2`, so `count F X 10 ≤ 1681`
uniformly in `X`, contradicting a lower bound `c * X ^ (2 / 2) = c * X` for
all sufficiently large `X`.
-/

namespace OMA.P_mo_157673

open OMA.S_mo_157673

private noncomputable def F0 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2

private lemma F0_totalDegree : F0.totalDegree = 2 := by
  have hx0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 1 := by
    simp [MvPolynomial.X, MvPolynomial.totalDegree_monomial]
  have hs : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℤ) := by
    simp [MvPolynomial.X, MvPolynomial.monomial_pow]
  have h2 : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℤ).totalDegree = 2 := by
    rw [hs]
    simp [MvPolynomial.totalDegree_monomial]
  have hle : F0.totalDegree ≤ 2 := by
    dsimp [F0]
    exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by omega) h2.le)
  have hge : 2 ≤ F0.totalDegree := by
    have hneq : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single (1 : Fin 2) 2 := by
      intro heq
      have := congr_arg (fun f => f 1) heq
      simp at this
    have hcoeff : F0.coeff (Finsupp.single (1 : Fin 2) 2) = -1 := by
      dsimp [F0]
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, hs, MvPolynomial.coeff_monomial]
      simp [hneq]
    have hmem : Finsupp.single (1 : Fin 2) 2 ∈ F0.support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      norm_num
    have hsum := MvPolynomial.le_totalDegree hmem
    simpa using hsum
  omega

private lemma count_le_box (X : ℝ) : count F0 X 10 ≤ 1681 := by
  let S : Set (Fin 2 → ℤ) :=
    {x : Fin 2 → ℤ | -(X) ≤ (MvPolynomial.eval x F0 : ℤ) ∧
      (MvPolynomial.eval x F0 : ℤ) ≤ X ∧
      (∃ i, (10 : ℝ) < |(x i : ℝ)|) ∧ (∀ i, |(x i : ℝ)| ≤ 2 * (10 : ℝ))}
  let Bset : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-20 : ℤ) 20)
  have hsub : S ⊆ (Bset : Set (Fin 2 → ℤ)) := by
    intro x hx
    simp only [Finset.mem_coe, Bset, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi : |(x i : ℝ)| ≤ 2 * (10 : ℝ) := hx.2.2.2 i
    have hi2 : -20 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ 20 := abs_le.mp (by linarith)
    exact ⟨by exact_mod_cast hi2.1, by exact_mod_cast hi2.2⟩
  have hcard : Bset.card = 1681 := by
    dsimp [Bset]
    rw [Fintype.card_piFinset]
    simp
  have hncard := Set.ncard_le_ncard hsub Bset.finite_toSet
  rw [Set.ncard_coe_finset, hcard] at hncard
  exact hncard

private lemma refute_main :
    ¬ ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (B : ℝ),
      0 < n → 0 < F.totalDegree → 0 < B →
      ∃ (c C X₀ : ℝ), 0 < c ∧ 0 < C ∧
        ∀ X ≥ X₀, c * X ^ ((n : ℝ) / (F.totalDegree : ℝ)) ≤ count F X B ∧
          (count F X B : ℝ) ≤ C * X ^ ((n : ℝ) / (F.totalDegree : ℝ)) := by
  intro h
  obtain ⟨c, _, X₀, hcpos, _, hX⟩ :=
    h 2 F0 10 (by omega) (by rw [F0_totalDegree]; omega) (by norm_num)
  let X : ℝ := max X₀ (1682 / c)
  have hX_ge : X ≥ X₀ := le_max_left _ _
  have hX_pos : 0 ≤ X := le_trans (by positivity) (le_max_right X₀ (1682 / c))
  have hbound := (hX X hX_ge).1
  have hexp : ((2 : ℕ) : ℝ) / (F0.totalDegree : ℝ) = 1 := by
    rw [F0_totalDegree]
    norm_num
  rw [hexp, Real.rpow_one] at hbound
  have hcX : 1682 ≤ c * X := by
    have h1 : 1682 / c ≤ X := le_max_right _ _
    have h2 : c * (1682 / c) ≤ c * X := mul_le_mul_of_nonneg_left h1 hcpos.le
    rw [mul_div_cancel₀ _ hcpos.ne'] at h2
    exact h2
  have hcnt : (count F0 X 10 : ℝ) ≤ 1681 := by
    exact_mod_cast count_le_box X
  linarith

end OMA.P_mo_157673

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673.main) :=
  OMA.P_mo_157673.refute_main
