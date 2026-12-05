import OMAStatements.S_mo_476945
import Mathlib

open scoped Topology

/-!
# Proof for MO 476945

Characterizes bijections `e : X ≃ Y` that preserve and reflect local minima of
every real-valued objective `f : X → ℝ` as precisely the homeomorphisms
(`Continuous e ∧ Continuous e.symm`), tested using `{0, -1}`-valued indicator
functions of neighborhoods.
-/

/-- Proof of `OMA.S_mo_476945.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by
  classical
  intro X Y _ _ e
  constructor
  · intro h
    rw [continuous_iff_continuousAt, continuous_iff_continuousAt]
    constructor
    · intro x
      rw [ContinuousAt, Filter.tendsto_def]
      intro s hs
      have hx : e x ∈ s := mem_of_mem_nhds hs
      let f : X → ℝ := fun u => if e u ∈ s then 0 else -1
      have hmin_y : IsLocalMin (f ∘ e.symm) (e x) := by
        change ∀ᶠ y in 𝓝 (e x), (f ∘ e.symm) (e x) ≤ (f ∘ e.symm) y
        filter_upwards [hs] with y hy
        simp [f, hx, hy]
      have hmin_x : ∀ᶠ u in 𝓝 x, f x ≤ f u := (h f x).mpr hmin_y
      filter_upwards [hmin_x] with u hu
      change e u ∈ s
      by_contra hnu
      simp [f, hx, hnu] at hu
      norm_num at hu
    · intro y
      rw [ContinuousAt, Filter.tendsto_def]
      intro s hs
      have hy : e.symm y ∈ s := mem_of_mem_nhds hs
      let f : X → ℝ := fun u => if u ∈ s then 0 else -1
      have hmin_x : IsLocalMin f (e.symm y) := by
        change ∀ᶠ u in 𝓝 (e.symm y), f (e.symm y) ≤ f u
        filter_upwards [hs] with u hu
        simp [f, hy, hu]
      have hmin_y : IsLocalMin (f ∘ e.symm) (e (e.symm y)) := (h f (e.symm y)).mp hmin_x
      rw [e.apply_symm_apply y] at hmin_y
      change ∀ᶠ z in 𝓝 y, (f ∘ e.symm) y ≤ (f ∘ e.symm) z at hmin_y
      filter_upwards [hmin_y] with z hz
      change e.symm z ∈ s
      by_contra hnz
      simp [f, hy, hnz] at hz
      norm_num at hz
  · rintro ⟨he, hes⟩ f x
    constructor
    · intro hmin
      change ∀ᶠ z in 𝓝 (e x), (f ∘ e.symm) (e x) ≤ (f ∘ e.symm) z
      have ht : Filter.Tendsto e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) := hes.continuousAt
      have hcont : Filter.Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
        simpa [e.symm_apply_apply] using ht
      filter_upwards [hcont.eventually hmin] with z hz
      simpa using hz
    · intro hmin
      change ∀ᶠ u in 𝓝 x, f x ≤ f u
      have hcont : Filter.Tendsto e (𝓝 x) (𝓝 (e x)) := he.continuousAt
      filter_upwards [hcont.eventually hmin] with u hu
      simpa using hu
