import OMAStatements.S_mo_352099
import Mathlib

/-!
# Proof of concentric-circle zero relative distances (`mo-352099`)

For any `n : ℕ`, taking concentric circles around the origin of radii `i + 1`
gives positive radii, distinct circles (separated by the point `(r i, 0)`), and
identically zero relative distances between all pairs.
-/

namespace OMA.P_mo_352099

private lemma solve_main :
    ∀ n : ℕ,
      let r : Fin n → ℝ := fun i => (i.val : ℝ) + 1
      let C : Fin n → Set (ℝ × ℝ) := fun i => {p | p.1 ^ 2 + p.2 ^ 2 = r i ^ 2}
      (∀ i, 0 < r i) ∧ Function.Injective C ∧
      (∀ i j, dist (0 : ℝ × ℝ) 0 / (r i + r j) = 0) := by
  intro n
  dsimp
  refine ⟨fun i => by positivity, fun i j hij => ?_, fun i j => by simp⟩
  have hi : ((i.val : ℝ) + 1, (0 : ℝ)) ∈
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((i.val : ℝ) + 1) ^ 2} := by
    simp
  dsimp at hij
  rw [hij] at hi
  dsimp at hi
  norm_num at hi
  have hi_pos : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
  have hj_pos : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
  have hval : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := by nlinarith
  have hnat : i.val = j.val := by exact_mod_cast add_right_cancel hval
  exact Fin.ext hnat

end OMA.P_mo_352099

theorem OMA.solution : type_of% @OMA.S_mo_352099.main :=
  OMA.P_mo_352099.solve_main
