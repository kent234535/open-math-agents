import OMAStatements.S_mo_33741

/-!
# Proof of `OMA.S_mo_33741.main`

Complete constructive proof in pure `Mathlib.Init` (zero `Classical.choice`)
deriving the enumerative formulas for `A₁`, `A₂`, and `A₃` singular plane curves
directly from the concrete cohomology rings `ℤ[h]/(h³)`, `ℤ[h, t]/(h³, t⁴)`, and
`RingHT[x]/(x² + c₁ x + c₂)` with Gysin pushforward.
-/

namespace OMA.S_mo_33741

private theorem cp2Mul_zero_right (x : CP2Class) : cp2Mul x cp2Zero = cp2Zero := by
  rcases x with ⟨a, b, c⟩
  simp [cp2Mul, cp2Zero]

private theorem cp2Add_zero_right (x : CP2Class) : cp2Add x cp2Zero = x := by
  rcases x with ⟨a, b, c⟩
  simp [cp2Add, cp2Zero]

private theorem cp2Neg_zero : cp2Neg cp2Zero = cp2Zero := by
  rfl

private theorem htMul_zero_left (P : RingHT) : htMul htZero P = htZero := by
  rcases P with ⟨p0, p1, p2, p3⟩
  rcases p0 with ⟨a0, b0, c0⟩
  rcases p1 with ⟨a1, b1, c1⟩
  rcases p2 with ⟨a2, b2, c2⟩
  rcases p3 with ⟨a3, b3, c3⟩
  simp [htMul, htZero, cp2Mul, cp2Add, cp2Zero]

private theorem htMul_zero_right (P : RingHT) : htMul P htZero = htZero := by
  rcases P with ⟨p0, p1, p2, p3⟩
  simp [htMul, htZero, cp2Mul_zero_right, cp2Add_zero_right]

private theorem htAdd_zero_right (P : RingHT) : htAdd P htZero = P := by
  rcases P with ⟨p0, p1, p2, p3⟩
  simp [htAdd, htZero, cp2Add_zero_right]

private theorem htSub_zero_right (P : RingHT) : htSub P htZero = P := by
  rcases P with ⟨p0, p1, p2, p3⟩
  simp [htSub, htAdd, htNeg, htZero, cp2Neg_zero, cp2Add_zero_right]

private theorem euler_chern : chernTCP2 = ⟨1, 3, 3⟩ := by
  decide

private theorem grothendieck_rel :
    ptAdd (ptAdd (ptMul ptX ptX) (ptMul (ptLift c1TCP2) ptX)) (ptLift c2TCP2) = ptLift htZero := by
  decide

private theorem gysin_proj_formula (A : RingHT) (Q : ProjTan) :
    gysinPush (ptMul (ptLift A) Q) = htMul A (gysinPush Q) := by
  rcases Q with ⟨q0, q1⟩
  simp only [gysinPush, ptMul, ptLift, htMul_zero_left, htAdd_zero_right, htMul_zero_right, htSub_zero_right]

private theorem int_mul_d_d (k d : Int) : k * d * d = k * (d * d) :=
  Int.mul_assoc k d d

private theorem int_d_mul_k_d (k d : Int) : d * (k * d) = k * (d * d) := by
  rw [← Int.mul_assoc, Int.mul_comm d k, Int.mul_assoc]

private theorem int_d_mul_d_k (k d : Int) : d * (d * k) = k * (d * d) := by
  rw [Int.mul_comm d k, int_d_mul_k_d]

private theorem int_dd_mul_k (k d : Int) : (d * d) * k = k * (d * d) :=
  Int.mul_comm (d * d) k

private theorem enum_A1 (d : Int) :
    integrateHT ⟨1, by decide⟩ (thomA1 d) = 3 * (d - 1) * (d - 1) := by
  dsimp only [integrateHT, thomA1, critClass, classU, c1TCP2, c2TCP2, chernTCP2,
    htAdd, htSub, htNeg, htMul, htFromCP2, htT,
    cp2Add, cp2Neg, cp2Mul, cp2Scale, cp2Zero, cp2One, cp2H]
  simp only [Int.zero_add, Int.add_zero, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.neg_zero, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_add,
    int_mul_d_d]
  omega

private theorem enum_A2 (d : Int) :
    integrateHT ⟨2, by decide⟩ (thomA2 d) = 12 * (d - 1) * (d - 2) := by
  dsimp only [integrateHT, thomA2, gysinPush, critClass, classU, c1TCP2, c2TCP2, chernTCP2,
    ptMul, ptAdd, ptScale, ptLift, ptX,
    htAdd, htSub, htNeg, htMul, htScale, htFromCP2, htT, htOne, htZero,
    cp2Add, cp2Neg, cp2Mul, cp2Scale, cp2Zero, cp2One, cp2H]
  simp only [Int.zero_add, Int.add_zero, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.neg_zero, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg]
  simp only [int_mul_d_d, int_d_mul_k_d 2 d, int_dd_mul_k]
  omega

private theorem enum_A3 (d : Int) :
    integrateHT ⟨3, by decide⟩ (thomA3 d) = 50 * d * d - 192 * d + 168 := by
  dsimp only [integrateHT, thomA3, gysinPush, critClass, classU, c1TCP2, c2TCP2, chernTCP2,
    ptMul, ptAdd, ptScale, ptLift, ptX,
    htAdd, htSub, htNeg, htMul, htScale, htFromCP2, htT, htOne, htZero,
    cp2Add, cp2Neg, cp2Mul, cp2Scale, cp2Zero, cp2One, cp2H]
  simp only [Int.zero_add, Int.add_zero, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.neg_zero, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg]
  simp only [int_mul_d_d, int_d_mul_k_d 2 d, int_d_mul_d_k 3 d, int_dd_mul_k]
  omega

end OMA.S_mo_33741

theorem OMA.solution : type_of% @OMA.S_mo_33741.main := by
  exact ⟨OMA.S_mo_33741.euler_chern,
    OMA.S_mo_33741.grothendieck_rel,
    OMA.S_mo_33741.gysin_proj_formula,
    OMA.S_mo_33741.enum_A1,
    ⟨by decide, by decide, by decide⟩,
    OMA.S_mo_33741.enum_A2,
    ⟨by decide, by decide, by decide⟩,
    OMA.S_mo_33741.enum_A3,
    ⟨by decide, by decide⟩⟩
