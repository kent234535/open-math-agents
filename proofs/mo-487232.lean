import OMAStatements.S_mo_487232
import Mathlib

/-!
# Proof of mo-487232

The graph of a continuous function `u : EuclideanSpace ℝ (Fin n) → ℝ` is the image
of `Set.univ` under the continuous map `x ↦ (x, u x)`. Since `Set.univ` in
`EuclideanSpace ℝ (Fin n)` is convex and nonempty, it is path-connected, and hence
its continuous image is path-connected.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ := fun x => (x, u x)
  have himg : g '' Set.univ = {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} := by
    ext ⟨x, y⟩
    simp [g, eq_comm]
  rw [← himg]
  exact (convex_univ.isPathConnected ⟨0, Set.mem_univ 0⟩).image (continuous_id.prodMk hu)
