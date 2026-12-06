import OMAStatements.S_mo_355738
import Mathlib

open Filter
open scoped Topology

namespace OMA.P_mo_355738

private lemma main_disproof : ¬ (∀ F : ℝ × ℝ → ℝ, ConvexOn ℝ Set.univ F →
    (∀ p, ∃ a b : ℝ, ∀ q : ℝ × ℝ, F p + a * (q.1 - p.1) + b * (q.2 - p.2) ≤ F q) →
    F (0, 0) = 0 → HasDerivAt (fun x => F (x, 0)) 1 0 →
    (∀ y : ℝ, ∃! x : ℝ, F (x, y) = 0) →
    ∃ g : ℝ → ℝ, (∀ᶠ y in nhds 0, F (g y, y) = 0) ∧
      (DifferentiableAt ℝ g 0 ∨ ∃ s : ℝ, ∀ᶠ y in nhds 0, g 0 + s * y ≤ g y)) := by
  intro hmain
  let F : ℝ × ℝ → ℝ := fun p => p.1 + |p.2|
  have hconv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro p _ q _ a b ha hb hab
    simp only [F, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have h1 : |a * p.2 + b * q.2| ≤ a * |p.2| + b * |q.2| := by
      calc
        |a * p.2 + b * q.2| ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
        _ = a * |p.2| + b * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  have hsub : ∀ p, ∃ a b : ℝ, ∀ q : ℝ × ℝ, F p + a * (q.1 - p.1) + b * (q.2 - p.2) ≤ F q := by
    intro p
    by_cases hp : 0 ≤ p.2
    · refine ⟨1, 1, fun q => ?_⟩
      simp only [F, abs_of_nonneg hp]
      linarith [le_abs_self q.2]
    · refine ⟨1, -1, fun q => ?_⟩
      simp only [F, abs_of_neg (lt_of_not_ge hp)]
      linarith [neg_le_abs q.2]
  have hF0 : F (0, 0) = 0 := by simp [F]
  have hderiv : HasDerivAt (fun x => F (x, 0)) 1 0 := by
    have hfun : (fun x : ℝ => F (x, 0)) = fun x => x := funext fun x => by simp [F]
    rw [hfun]
    exact hasDerivAt_id' (0 : ℝ)
  have huniq : ∀ y : ℝ, ∃! x : ℝ, F (x, y) = 0 := by
    intro y
    refine ⟨-|y|, by simp [F], fun x hx => ?_⟩
    simp only [F] at hx
    linarith
  rcases hmain F hconv hsub hF0 hderiv huniq with ⟨g, hg_ev, hg_diff | ⟨s, hs⟩⟩
  · have hg_eq : g =ᶠ[𝓝 (0 : ℝ)] fun y => -|y| := by
      filter_upwards [hg_ev] with y hy
      simp only [F] at hy
      linarith
    have hneg_abs_diff : DifferentiableAt ℝ (fun y : ℝ => -|y|) 0 :=
      hg_diff.congr_of_eventuallyEq hg_eq.symm
    have habs_diff : DifferentiableAt ℝ (fun y : ℝ => |y|) 0 := by
      simpa using hneg_abs_diff.neg
    exact not_differentiableAt_abs_zero habs_diff
  · have hg0 : g 0 = 0 := by
      have h0 : F (g 0, 0) = 0 := hg_ev.self_of_nhds
      simp only [F, abs_zero, add_zero] at h0
      exact h0
    have hboth : ∀ᶠ y in 𝓝 (0 : ℝ), s * y ≤ -|y| := by
      filter_upwards [hg_ev, hs] with y hy hsy
      simp only [F] at hy
      rw [hg0, zero_add] at hsy
      linarith
    rcases Metric.eventually_nhds_iff.mp hboth with ⟨ε, hε, hball⟩
    have hpos : s * (ε / 2) ≤ -|ε / 2| := by
      apply hball
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hneg : s * (-(ε / 2)) ≤ -|-(ε / 2)| := by
      apply hball
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      linarith
    rw [abs_of_pos (by positivity)] at hpos
    rw [abs_neg, abs_of_pos (by positivity)] at hneg
    linarith

end OMA.P_mo_355738

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355738.main) :=
  OMA.P_mo_355738.main_disproof
