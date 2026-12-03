import OMAStatements.S_mo_354390
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α _ hα n
  have hrec : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    calc
      _ = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by
        simp only [pow_add]
        ring
      _ = 0 := by rw [hα, mul_zero]
  let b : ℤ := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋
  have hb : (b : ℝ) =
      (⌊α ^ (n + 3)⌋ : ℝ) - 2 * (⌊α ^ (n + 2)⌋ : ℝ) + (⌊α ^ (n + 1)⌋ : ℝ) - (⌊α ^ n⌋ : ℝ) := by
    dsimp [b]
    push_cast <;> rfl
  have hlo : (-2 : ℝ) < (b : ℝ) := by
    rw [hb]
    linarith [Int.lt_floor_add_one (α ^ (n + 3)), Int.floor_le (α ^ (n + 2)),
      Int.lt_floor_add_one (α ^ (n + 1)), Int.floor_le (α ^ n)]
  have hhi : (b : ℝ) < 3 := by
    rw [hb]
    linarith [Int.floor_le (α ^ (n + 3)), Int.lt_floor_add_one (α ^ (n + 2)),
      Int.floor_le (α ^ (n + 1)), Int.lt_floor_add_one (α ^ n)]
  have hlow : (-2 : ℤ) ≤ b := by exact_mod_cast (le_of_lt hlo)
  have hhigh : b ≤ (3 : ℤ) := by exact_mod_cast (le_of_lt hhi)
  change (∏ i ∈ Finset.Icc (-2 : ℤ) 3, (b - i)) = 0
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hlow,hhigh⟩) (sub_self b)
