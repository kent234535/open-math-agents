import OMAStatements.S_mo_57501

/-!
Proof of `OMA.S_mo_57501.main`:
The third equation `(1 * 1) * q = (1 * qi) * (1 * qi)` forces `q = qi * qi = -1`.
In the first equation, `(qj * qj) * (-1) = (-1) * (-1) = 1`, while `(qj * qi) * (qj * qi) = -1`,
contradicting `1 = -1` in `Quaternion ℚ`.
-/

private theorem eq_of_qmul {a b c : Quaternion ℚ}
    (hre : ((a : QuaternionAlgebra ℚ (-1) 0 (-1)) * b).re = (c : QuaternionAlgebra ℚ (-1) 0 (-1)).re)
    (hi : ((a : QuaternionAlgebra ℚ (-1) 0 (-1)) * b).imI = (c : QuaternionAlgebra ℚ (-1) 0 (-1)).imI)
    (hj : ((a : QuaternionAlgebra ℚ (-1) 0 (-1)) * b).imJ = (c : QuaternionAlgebra ℚ (-1) 0 (-1)).imJ)
    (hk : ((a : QuaternionAlgebra ℚ (-1) 0 (-1)) * b).imK = (c : QuaternionAlgebra ℚ (-1) 0 (-1)).imK) :
    a * b = c :=
  QuaternionAlgebra.ext hre hi hj hk

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, _, h3⟩
  let qk : Quaternion ℚ := ⟨0, 0, 0, -1⟩
  have hqi2 : OMA.S_mo_57501.qi * OMA.S_mo_57501.qi = -1 := by
    refine eq_of_qmul ?_ ?_ ?_ ?_ <;>
      first
      | (erw [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_neg, QuaternionAlgebra.re_one]; simp [OMA.S_mo_57501.qi] <;> norm_num)
      | (erw [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imI_one]; simp [OMA.S_mo_57501.qi] <;> norm_num)
      | (erw [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imJ_one]; simp [OMA.S_mo_57501.qi] <;> norm_num)
      | (erw [QuaternionAlgebra.imK_mul, QuaternionAlgebra.imK_neg, QuaternionAlgebra.imK_one]; simp [OMA.S_mo_57501.qi] <;> norm_num)
  have hqj2 : OMA.S_mo_57501.qj * OMA.S_mo_57501.qj = -1 := by
    refine eq_of_qmul ?_ ?_ ?_ ?_ <;>
      first
      | (erw [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_neg, QuaternionAlgebra.re_one]; simp [OMA.S_mo_57501.qj] <;> norm_num)
      | (erw [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imI_one]; simp [OMA.S_mo_57501.qj] <;> norm_num)
      | (erw [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imJ_one]; simp [OMA.S_mo_57501.qj] <;> norm_num)
      | (erw [QuaternionAlgebra.imK_mul, QuaternionAlgebra.imK_neg, QuaternionAlgebra.imK_one]; simp [OMA.S_mo_57501.qj] <;> norm_num)
  have hqji : OMA.S_mo_57501.qj * OMA.S_mo_57501.qi = qk := by
    refine eq_of_qmul ?_ ?_ ?_ ?_ <;>
      first
      | (erw [QuaternionAlgebra.re_mul]; simp [OMA.S_mo_57501.qi, OMA.S_mo_57501.qj, qk] <;> norm_num)
      | (erw [QuaternionAlgebra.imI_mul]; simp [OMA.S_mo_57501.qi, OMA.S_mo_57501.qj, qk] <;> norm_num)
      | (erw [QuaternionAlgebra.imJ_mul]; simp [OMA.S_mo_57501.qi, OMA.S_mo_57501.qj, qk] <;> norm_num)
      | (erw [QuaternionAlgebra.imK_mul]; simp [OMA.S_mo_57501.qi, OMA.S_mo_57501.qj, qk] <;> norm_num)
  have hqk2 : qk * qk = -1 := by
    refine eq_of_qmul ?_ ?_ ?_ ?_ <;>
      first
      | (erw [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_neg, QuaternionAlgebra.re_one]; simp [qk] <;> norm_num)
      | (erw [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imI_one]; simp [qk] <;> norm_num)
      | (erw [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imJ_one]; simp [qk] <;> norm_num)
      | (erw [QuaternionAlgebra.imK_mul, QuaternionAlgebra.imK_neg, QuaternionAlgebra.imK_one]; simp [qk] <;> norm_num)
  have hq : q = -1 := by simpa [hqi2] using h3
  rw [hq, hqj2, hqji, hqk2, neg_mul_neg, one_mul] at h1
  have hre : (1 : ℚ) = -1 := congrArg QuaternionAlgebra.re h1
  norm_num at hre
