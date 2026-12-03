import OMAStatements.S_mo_260424

open Matrix
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_260424.main := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![3, 4; 0, 0]
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![15, 20; 0, 0]
  let B := Mᴴ * M
  refine ⟨A, B, ?_, ?_, 0, ?_⟩
  · simpa [B] using (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)).conjTranspose_mul_mul_same M
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, M, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat, Fin.sum_univ_two]
  · have b00 : B 0 0 = (9 : ℂ) := by
      norm_num [B, M, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat, Fin.sum_univ_two]
    rw [b00]
    change (9 : ℂ).re < ‖(15 : ℂ)‖
    norm_num
