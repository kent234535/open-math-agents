import OMAStatements.S_mo_244105
import Mathlib

open Filter Metric Set Topology
open scoped ENNReal

namespace AnalyticInverseCounterexample

private noncomputable abbrev E := lp (fun _ : ℂ => ℂ) 2
private noncomputable abbrev F := E × ℂ

private noncomputable def center (z : ℂ) : E := lp.single 2 z 3

private theorem separated {a b : ℂ} (hab : a ≠ b) : (3 : ℝ) ≤ dist (center a) (center b) := by
  have h : (center a - center b) a = 3 := by
    rw [lp.coeFn_sub, Pi.sub_apply]
    rw [center, lp.single_apply_self, center, lp.single_apply_ne _ _ _ hab, sub_zero]
  rw [dist_eq_norm]
  have hb := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (center a - center b) a
  rw [h] at hb
  simpa using hb

private theorem branch_unique {x : E} {a b : ℂ} (ha : x ∈ ball (center a) 1)
    (hb : x ∈ ball (center b) 1) : a = b := by
  by_contra h
  have h1 : dist (center a) x < 1 := by
    rw [dist_comm]
    exact ha
  have h2 : dist x (center b) < 1 := hb
  linarith [separated h, dist_triangle (center a) x (center b)]

private def U : Set E := ⋃ z : ℂ, ball (center z) 1
private def V : Set F := {y | y.1 ∈ ball (0 : E) 1}

private noncomputable def f (x : E) : F := by
  classical
  exact if h : ∃ z : ℂ, x ∈ ball (center z) 1 then (x - center h.choose, h.choose) else 0

private theorem f_at {x : E} {a : ℂ} (ha : x ∈ ball (center a) 1) :
    f x = (x - center a, a) := by
  classical
  have he : ∃ z : ℂ, x ∈ ball (center z) 1 := ⟨a, ha⟩
  rw [f, dif_pos he, branch_unique he.choose_spec ha]

private theorem U_open : IsOpen U := isOpen_iUnion fun _ => isOpen_ball

private theorem V_open : IsOpen V := isOpen_ball.preimage continuous_fst

private theorem f_analytic : AnalyticOnNhd ℂ f U := by
  intro x hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  have ht : AnalyticAt ℂ (fun y : E => y - center a) x :=
    analyticAt_id.sub analyticAt_const
  have hpair : AnalyticAt ℂ (fun y : E => (y - center a, a)) x :=
    ht.prod analyticAt_const
  refine hpair.congr ?_
  filter_upwards [isOpen_ball.mem_nhds ha] with y hy
  exact (f_at hy).symm

private theorem f_maps : MapsTo f U V := by
  intro x hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  rw [f_at ha]
  change dist (x - center a) 0 < 1
  change dist x (center a) < 1 at ha
  simpa only [dist_eq_norm, sub_zero] using ha

private theorem f_inj : InjOn f U := by
  intro x hx y hy he
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  obtain ⟨b, hb⟩ := mem_iUnion.mp hy
  rw [f_at ha, f_at hb] at he
  have hab : a = b := congrArg Prod.snd he
  subst b
  have hs : x - center a = y - center a := congrArg Prod.fst he
  simpa only [sub_add_cancel] using congrArg (fun u : E => u + center a) hs

private theorem f_surj : SurjOn f U V := by
  intro y hy
  let x := y.1 + center y.2
  have hx : x ∈ ball (center y.2) 1 := by
    change dist (y.1 + center y.2) (center y.2) < 1
    have h : dist y.1 (0 : E) < 1 := hy
    simpa only [dist_eq_norm, add_sub_cancel_right, sub_zero] using h
  refine ⟨x, mem_iUnion.mpr ⟨y.2, hx⟩, ?_⟩
  rw [f_at hx]
  simp [x]

private theorem center_in (z : ℂ) : center z ∈ U :=
  mem_iUnion.mpr ⟨z, mem_ball_self zero_lt_one⟩

private theorem f_center (z : ℂ) : f (center z) = (0, z) := by
  simpa only [sub_self] using f_at (mem_ball_self (x := center z) zero_lt_one)

private theorem zero_fiber (z : ℂ) : ((0 : E), z) ∈ V :=
  mem_ball_self zero_lt_one

private theorem no_continuous_inverse (g : F → E)
    (hinv : ∀ x ∈ U, g (f x) = x) : ¬ ContinuousAt g ((0 : E), (0 : ℂ)) := by
  intro hcont
  have hc (z : ℂ) : g ((0 : E), z) = center z := by
    rw [← f_center z]
    exact hinv (center z) (center_in z)
  obtain ⟨δ, hδ, hr⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let a : ℂ := ((δ / 2 : ℝ) : ℂ)
  have hhalf : 0 < δ / 2 := half_pos hδ
  have ha : a ≠ 0 := by
    simpa [a] using hhalf.ne'
  have hd : dist ((0 : E), a) ((0 : E), (0 : ℂ)) < δ := by
    have hnorm : ‖a‖ = δ / 2 := by
      rw [show a = ((δ / 2 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hhalf]
    change max (dist (0 : E) 0) (dist a 0) < δ
    rw [dist_self, dist_zero_right, hnorm, max_eq_right hhalf.le]
    exact half_lt_self hδ
  have hab := hr hd
  rw [hc a, hc 0] at hab
  linarith [separated ha]

private theorem refutes : ¬ (type_of% @OMA.S_mo_244105.main) := by
  intro h
  obtain ⟨g, hg, hi⟩ := h E F U V f U_open V_open f_analytic ⟨f_maps, f_inj, f_surj⟩
  exact no_continuous_inverse g hi (hg _ (zero_fiber 0)).continuousAt

end AnalyticInverseCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244105.main) := AnalyticInverseCounterexample.refutes
