import OMAStatements.S_mo_273651

/-!
# Proof of mo-273651: Trace on a KLR algebra

Purely constructive proof (axioms `[propext, Quot.sound]`, zero custom structures) of
the main theorem for mo-273651.
-/

namespace OMA.P_mo_273651

open OMA.S_mo_273651

section RingAndMatrixHelpers

variable {B : Type*} [CommRing B]

private lemma neg_mul_r (a b : B) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by
    rw [← add_mul, neg_add_cancel, zero_mul]
  calc (-a) * b = (-a) * b + 0 := (add_zero _).symm
    _ = (-a) * b + (a * b + -(a * b)) := by rw [add_neg_cancel]
    _ = ((-a) * b + a * b) + -(a * b) := (add_assoc _ _ _).symm
    _ = 0 + -(a * b) := by rw [h]
    _ = -(a * b) := zero_add _

private lemma mul_neg_r (a b : B) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul_r, mul_comm]

private lemma neg_neg_r (a : B) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [neg_add_cancel]
    _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add _

private lemma neg_zero_r : -(0 : B) = 0 := by
  calc -(0 : B) = -0 + 0 := (add_zero _).symm
    _ = 0 := neg_add_cancel 0

private lemma sub_self_r (a : B) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private lemma sub_zero_r (a : B) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero_r, add_zero]

private lemma zero_sub_r (a : B) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private lemma add_sub_cancel_r (a b : B) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

omit [CommRing B] in
private lemma mat2_ext {M N : Fin 2 → Fin 2 → B}
    (h00 : M ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = N ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩)
    (h01 : M ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ = N ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩)
    (h10 : M ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = N ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩)
    (h11 : M ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ = N ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩) :
    M = N := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact h11

private lemma matMul_assoc (M N P : Fin 2 → Fin 2 → B) :
    matMul (matMul M N) P = matMul M (matMul N P) := by
  funext i j
  simp only [matMul, add_mul, mul_add, mul_assoc]
  rw [add_assoc, ← add_assoc (M i ⟨1, _⟩ * (N ⟨1, _⟩ ⟨0, _⟩ * P ⟨0, _⟩ j)),
    add_comm (M i ⟨1, _⟩ * (N ⟨1, _⟩ ⟨0, _⟩ * P ⟨0, _⟩ j))
      (M i ⟨0, _⟩ * (N ⟨0, _⟩ ⟨1, _⟩ * P ⟨1, _⟩ j)),
    add_assoc (M i ⟨0, _⟩ * (N ⟨0, _⟩ ⟨1, _⟩ * P ⟨1, _⟩ j)), ← add_assoc]

private lemma matMul_one_left (M : Fin 2 → Fin 2 → B) : matMul matOne M = M := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero, one_mul, zero_mul, add_zero, zero_add]

private lemma matMul_one_right (M : Fin 2 → Fin 2 → B) : matMul M matOne = M := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [matMul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, add_zero, zero_add]

omit [CommRing B] in
private lemma matTranspose_transpose (M : Fin 2 → Fin 2 → B) :
    matTranspose (matTranspose M) = M := rfl

private lemma matTranspose_mul (M N : Fin 2 → Fin 2 → B) :
    matTranspose (matMul M N) = matMul (matTranspose N) (matTranspose M) := by
  funext i j
  simp only [matTranspose, matMul, mul_comm]

private lemma matTrace_transpose (M : Fin 2 → Fin 2 → B) :
    matTrace (matTranspose M) = matTrace M := rfl

private lemma matTrace_mul_comm (M N : Fin 2 → Fin 2 → B) :
    matTrace (matMul M N) = matTrace (matMul N M) := by
  simp only [matTrace, matMul]
  rw [mul_comm (M ⟨0, _⟩ ⟨0, _⟩) (N ⟨0, _⟩ ⟨0, _⟩),
    mul_comm (M ⟨0, _⟩ ⟨1, _⟩) (N ⟨1, _⟩ ⟨0, _⟩),
    mul_comm (M ⟨1, _⟩ ⟨0, _⟩) (N ⟨0, _⟩ ⟨1, _⟩),
    mul_comm (M ⟨1, _⟩ ⟨1, _⟩) (N ⟨1, _⟩ ⟨1, _⟩)]
  rw [add_assoc, ← add_assoc (N ⟨1, _⟩ ⟨0, _⟩ * M ⟨0, _⟩ ⟨1, _⟩),
    add_comm (N ⟨1, _⟩ ⟨0, _⟩ * M ⟨0, _⟩ ⟨1, _⟩) (N ⟨0, _⟩ ⟨1, _⟩ * M ⟨1, _⟩ ⟨0, _⟩),
    add_assoc (N ⟨0, _⟩ ⟨1, _⟩ * M ⟨1, _⟩ ⟨0, _⟩), ← add_assoc]

end RingAndMatrixHelpers

section Part1_NilHecke

variable {B : Type*} [CommRing B]

private lemma nh_y1_y2 (e1 e2 : B) :
    matMul (nhY1 e1 e2) (nhY2 e1 e2) = matSmul e2 matOne := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [matMul, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_neg_r, mul_one, neg_neg_r, zero_add]
  · simp only [matMul, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero]
  · simp only [matMul, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      one_mul, mul_neg_r, mul_one, mul_zero, add_neg_cancel]
  · simp only [matMul, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      one_mul, mul_zero, add_zero, mul_one]

private lemma nh_y2_y1 (e1 e2 : B) :
    matMul (nhY2 e1 e2) (nhY1 e1 e2) = matSmul e2 matOne := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [matMul, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      mul_zero, mul_one, zero_add]
  · simp only [matMul, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      mul_neg_r, mul_comm e2 e1, neg_add_cancel, mul_zero]
  · simp only [matMul, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      mul_zero, zero_mul, add_zero]
  · simp only [matMul, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      neg_mul_r, mul_neg_r, one_mul, neg_neg_r, zero_mul, add_zero, mul_one]

private lemma nh_y1_add_y2 (e1 e2 : B) :
    matAdd (nhY1 e1 e2) (nhY2 e1 e2) = matSmul e1 matOne := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [matAdd, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, zero_add, mul_one]
  · simp only [matAdd, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      neg_add_cancel, mul_zero]
  · simp only [matAdd, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      add_neg_cancel, mul_zero]
  · simp only [matAdd, nhY1, nhY2, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      add_zero, mul_one]

private lemma nh_psi1_sq : matMul (nhPsi1 : Fin 2 → Fin 2 → B) nhPsi1 = matZero := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [matMul, nhPsi1, matZero, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero]

private lemma nh_psi1_y1_comm (e1 e2 : B) :
    matSub (matMul nhPsi1 (nhY1 e1 e2)) (matMul (nhY2 e1 e2) nhPsi1) = matOne := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [matSub, matMul, nhPsi1, nhY1, nhY2, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      one_mul, mul_zero, zero_add, add_zero, sub_zero_r]
  · simp only [matSub, matMul, nhPsi1, nhY1, nhY2, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, one_mul, mul_one, mul_zero, zero_add, add_zero, sub_self_r]
  · simp only [matSub, matMul, nhPsi1, nhY1, nhY2, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, sub_self_r]
  · simp only [matSub, matMul, nhPsi1, nhY1, nhY2, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_one, add_zero, zero_sub_r, neg_neg_r]

private lemma nh_y1_psi1_comm (e1 e2 : B) :
    matSub (matMul (nhY1 e1 e2) nhPsi1) (matMul nhPsi1 (nhY2 e1 e2)) = matOne := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [matSub, matMul, nhPsi1, nhY1, nhY2, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, one_mul, zero_add, add_zero, zero_sub_r, neg_neg_r]
  · simp only [matSub, matMul, nhPsi1, nhY1, nhY2, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, sub_self_r]
  · simp only [matSub, matMul, nhPsi1, nhY1, nhY2, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, sub_self_r]
  · simp only [matSub, matMul, nhPsi1, nhY1, nhY2, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      mul_one, mul_zero, zero_mul, add_zero, sub_zero_r]

private lemma nh_trace_pbw (e1 e2 a0 a1 b0 b1 : B) :
    matTrace (matAdd (matAdd (matSmul a0 matOne) (matSmul a1 (nhY1 e1 e2)))
      (matAdd (matSmul b0 nhPsi1) (matSmul b1 (matMul (nhY1 e1 e2) nhPsi1)))) =
      (a0 + a0) + e1 * a1 + b1 := by
  simp only [matTrace, matAdd, matSmul, matMul, matOne, nhY1, nhPsi1, mat2, ↓reduceIte,
    Nat.one_ne_zero, mul_one, mul_zero, add_zero, zero_add]
  rw [mul_comm a1 e1, ← add_assoc, ← add_assoc]

private lemma matTrace_commutator (M N : Fin 2 → Fin 2 → B) :
    matTrace (matSub (matMul M N) (matMul N M)) = 0 := by
  have hsub : matTrace (matSub (matMul M N) (matMul N M)) =
      matTrace (matMul M N) - matTrace (matMul N M) := by
    simp only [matTrace, matSub, sub_eq_add_neg]
    have hneg : ∀ x y : B, -(x + y) = -x + -y := by
      intro x y
      have h : (x + y) + (-x + -y) = 0 := by
        calc (x + y) + (-x + -y) = (x + -x) + (y + -y) := by
              rw [add_assoc, ← add_assoc y (-x), add_comm y (-x), add_assoc (-x) y, ← add_assoc]
          _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
          _ = 0 := add_zero 0
      calc -(x + y) = -(x + y) + 0 := (add_zero _).symm
        _ = -(x + y) + ((x + y) + (-x + -y)) := by rw [h]
        _ = (-(x + y) + (x + y)) + (-x + -y) := (add_assoc _ _ _).symm
        _ = 0 + (-x + -y) := by rw [neg_add_cancel]
        _ = -x + -y := zero_add _
    rw [hneg, add_assoc, ← add_assoc (-matMul N M ⟨0, _⟩ ⟨0, _⟩),
      add_comm (-matMul N M ⟨0, _⟩ ⟨0, _⟩) (matMul M N ⟨1, _⟩ ⟨1, _⟩),
      add_assoc (matMul M N ⟨1, _⟩ ⟨1, _⟩), ← add_assoc]
  rw [hsub, matTrace_mul_comm, sub_self_r]

end Part1_NilHecke

section Part2_FrobeniusDuality

variable {B : Type*} [CommRing B]

private lemma nhDualPBW_0 (e1 e2 : B) :
    nhDualPBW e1 e2 ⟨0, by decide⟩ = mat2 1 0 0 0 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [nhDualPBW, matSub, matMul, matOne, nhY1, nhPsi1, mat2, ↓reduceIte,
      Nat.one_ne_zero, zero_mul, mul_zero, one_mul, add_zero, sub_zero_r, sub_self_r]

private lemma nhDualPBW_1 (e1 e2 : B) :
    nhDualPBW e1 e2 ⟨1, by decide⟩ = mat2 0 1 0 0 := rfl

private lemma nhDualPBW_2 (e1 e2 : B) :
    nhDualPBW e1 e2 ⟨2, by decide⟩ = mat2 0 e2 1 0 := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [nhDualPBW, matSub, matAdd, matSmul, matMul, nhY1, nhPsi1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, add_zero, sub_zero_r]
  · simp only [nhDualPBW, matSub, matAdd, matSmul, matMul, nhY1, nhPsi1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, mul_one, add_zero, sub_zero_r]
    rw [← add_assoc, neg_add_cancel, zero_add]
  · simp only [nhDualPBW, matSub, matAdd, matSmul, matMul, nhY1, nhPsi1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, add_zero, sub_zero_r]
  · simp only [nhDualPBW, matSub, matAdd, matSmul, matMul, nhY1, nhPsi1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, add_zero, mul_one, sub_self_r]

private lemma nhDualPBW_3 (e1 e2 : B) :
    nhDualPBW e1 e2 ⟨3, by decide⟩ = mat2 (-1) (-e1) 0 1 := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [nhDualPBW, matSub, matAdd, matSmul, matMul, matOne, nhY1, nhPsi1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, add_zero, zero_sub_r, sub_zero_r]
  · simp only [nhDualPBW, matSub, matAdd, matSmul, matMul, matOne, nhY1, nhPsi1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, mul_one, add_zero, sub_zero_r, zero_sub_r]
  · simp only [nhDualPBW, matSub, matAdd, matSmul, matMul, matOne, nhY1, nhPsi1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, add_zero, sub_zero_r]
  · simp only [nhDualPBW, matSub, matAdd, matSmul, matMul, matOne, nhY1, nhPsi1, mat2, ↓reduceIte,
      Nat.one_ne_zero, one_mul, mul_zero, add_zero, add_sub_cancel_r, sub_zero_r]

private lemma nhPBW_3 (e1 e2 : B) :
    nhPBW e1 e2 ⟨3, by decide⟩ = mat2 0 0 0 1 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [nhPBW, matMul, nhY1, nhPsi1, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, one_mul, add_zero]

private lemma nh_biorthogonal (e1 e2 : B) (r s : Fin 4) :
    matTrace (matMul (nhPBW e1 e2 r) (nhDualPBW e1 e2 s)) = if r = s then 1 else 0 := by
  have h0 := nhDualPBW_0 e1 e2
  have h1 := nhDualPBW_1 e1 e2
  have h2 := nhDualPBW_2 e1 e2
  have h3 := nhDualPBW_3 e1 e2
  have hp3 := nhPBW_3 e1 e2
  match r, s with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    rw [h0]
    simp only [nhPBW, matTrace, matMul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      one_mul, mul_zero, add_zero]
  | ⟨0, _⟩, ⟨1, _⟩ =>
    rw [h1]
    simp only [nhPBW, matTrace, matMul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, Fin.mk.injEq, Nat.zero_ne_one]
  | ⟨0, _⟩, ⟨2, _⟩ =>
    rw [h2]
    simp only [nhPBW, matTrace, matMul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, Fin.mk.injEq]
    rfl
  | ⟨0, _⟩, ⟨3, _⟩ =>
    rw [h3]
    simp only [nhPBW, matTrace, matMul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      one_mul, zero_mul, mul_zero, add_zero, zero_add, neg_add_cancel, Fin.mk.injEq]
    rfl
  | ⟨1, _⟩, ⟨0, _⟩ =>
    rw [h0]
    simp only [nhPBW, nhY1, matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, Fin.mk.injEq, Nat.one_ne_zero]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    rw [h1]
    simp only [nhPBW, nhY1, matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      mul_zero, one_mul, add_zero, zero_add]
  | ⟨1, _⟩, ⟨2, _⟩ =>
    rw [h2]
    simp only [nhPBW, nhY1, matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      mul_zero, one_mul, mul_one, zero_add, add_zero, neg_add_cancel, Fin.mk.injEq]
    rfl
  | ⟨1, _⟩, ⟨3, _⟩ =>
    rw [h3]
    simp only [nhPBW, nhY1, matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, neg_add_cancel, Fin.mk.injEq]
    rfl
  | ⟨2, _⟩, ⟨0, _⟩ =>
    rw [h0]
    simp only [nhPBW, nhPsi1, matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, Fin.mk.injEq]
    rfl
  | ⟨2, _⟩, ⟨1, _⟩ =>
    rw [h1]
    simp only [nhPBW, nhPsi1, matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, Fin.mk.injEq]
    rfl
  | ⟨2, _⟩, ⟨2, _⟩ =>
    rw [h2]
    simp only [nhPBW, nhPsi1, matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, one_mul, zero_add, add_zero]
  | ⟨2, _⟩, ⟨3, _⟩ =>
    rw [h3]
    simp only [nhPBW, nhPsi1, matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, Fin.mk.injEq]
    rfl
  | ⟨3, _⟩, ⟨0, _⟩ =>
    rw [hp3, h0]
    simp only [matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, Fin.mk.injEq]
    rfl
  | ⟨3, _⟩, ⟨1, _⟩ =>
    rw [hp3, h1]
    simp only [matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, Fin.mk.injEq]
    rfl
  | ⟨3, _⟩, ⟨2, _⟩ =>
    rw [hp3, h2]
    simp only [matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero, Fin.mk.injEq]
    rfl
  | ⟨3, _⟩, ⟨3, _⟩ =>
    rw [hp3, h3]
    simp only [matTrace, matMul, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, one_mul, zero_add, add_zero]

private lemma nh_reconstruct_primal (e1 e2 : B) (A : Fin 2 → Fin 2 → B) :
    A = matAdd
          (matAdd (matSmul (matTrace (matMul A (nhDualPBW e1 e2 ⟨0, by decide⟩)))
                    (nhPBW e1 e2 ⟨0, by decide⟩))
                  (matSmul (matTrace (matMul A (nhDualPBW e1 e2 ⟨1, by decide⟩)))
                    (nhPBW e1 e2 ⟨1, by decide⟩)))
          (matAdd (matSmul (matTrace (matMul A (nhDualPBW e1 e2 ⟨2, by decide⟩)))
                    (nhPBW e1 e2 ⟨2, by decide⟩))
                  (matSmul (matTrace (matMul A (nhDualPBW e1 e2 ⟨3, by decide⟩)))
                    (nhPBW e1 e2 ⟨3, by decide⟩))) := by
  rw [nhDualPBW_0, nhDualPBW_1, nhDualPBW_2, nhDualPBW_3, nhPBW_3]
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [matAdd, matSmul, matTrace, matMul, nhPBW, matOne, nhY1, nhPsi1, mat2,
      ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, add_zero, zero_add]
  · simp only [matAdd, matSmul, matTrace, matMul, nhPBW, matOne, nhY1, nhPsi1, mat2,
      ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, mul_neg_r, add_zero, zero_add]
    rw [add_comm (A ⟨0, _⟩ ⟨1, _⟩), ← add_assoc, neg_add_cancel, zero_add]
  · simp only [matAdd, matSmul, matTrace, matMul, nhPBW, matOne, nhY1, nhPsi1, mat2,
      ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, add_zero, zero_add]
  · simp only [matAdd, matSmul, matTrace, matMul, nhPBW, matOne, nhY1, nhPsi1, mat2,
      ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, mul_neg_r, add_zero, zero_add]
    have h4 : (A ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ +
        A ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ * e1) +
        (-(A ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩) +
          (-(A ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ * e1) +
            A ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩)) =
        A ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ := by
      rw [add_assoc, ← add_assoc (A ⟨1, _⟩ ⟨0, _⟩ * e1),
        add_comm (A ⟨1, _⟩ ⟨0, _⟩ * e1) (-A ⟨0, _⟩ ⟨0, _⟩),
        add_assoc (-A ⟨0, _⟩ ⟨0, _⟩), ← add_assoc (A ⟨1, _⟩ ⟨0, _⟩ * e1),
        add_neg_cancel, zero_add, ← add_assoc, add_neg_cancel, zero_add]
    exact h4.symm

private lemma nh_reconstruct_dual (e1 e2 : B) (A : Fin 2 → Fin 2 → B) :
    A = matAdd
          (matAdd (matSmul (matTrace (matMul A (nhPBW e1 e2 ⟨0, by decide⟩)))
                    (nhDualPBW e1 e2 ⟨0, by decide⟩))
                  (matSmul (matTrace (matMul A (nhPBW e1 e2 ⟨1, by decide⟩)))
                    (nhDualPBW e1 e2 ⟨1, by decide⟩)))
          (matAdd (matSmul (matTrace (matMul A (nhPBW e1 e2 ⟨2, by decide⟩)))
                    (nhDualPBW e1 e2 ⟨2, by decide⟩))
                  (matSmul (matTrace (matMul A (nhPBW e1 e2 ⟨3, by decide⟩)))
                    (nhDualPBW e1 e2 ⟨3, by decide⟩))) := by
  rw [nhDualPBW_0, nhDualPBW_1, nhDualPBW_2, nhDualPBW_3, nhPBW_3]
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [matAdd, matSmul, matTrace, matMul, nhPBW, matOne, nhY1, nhPsi1, mat2,
      ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, mul_neg_r, add_zero, zero_add]
    rw [add_assoc, add_neg_cancel, add_zero]
  · simp only [matAdd, matSmul, matTrace, matMul, nhPBW, matOne, nhY1, nhPsi1, mat2,
      ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, mul_neg_r, add_zero, zero_add]
    have h1 : A ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ +
        (-(A ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ * e2) +
          A ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ * e1) +
        (A ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ * e2 +
          -(A ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ * e1)) =
        A ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ := by
      rw [add_assoc, add_assoc (-(A ⟨1, _⟩ ⟨0, _⟩ * e2)),
        ← add_assoc (A ⟨1, _⟩ ⟨1, _⟩ * e1),
        add_comm (A ⟨1, _⟩ ⟨1, _⟩ * e1) (A ⟨1, _⟩ ⟨0, _⟩ * e2),
        add_assoc (A ⟨1, _⟩ ⟨0, _⟩ * e2), add_neg_cancel, add_zero,
        neg_add_cancel, add_zero]
    exact h1.symm
  · simp only [matAdd, matSmul, matTrace, matMul, nhPBW, matOne, nhY1, nhPsi1, mat2,
      ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, add_zero, zero_add]
  · simp only [matAdd, matSmul, matTrace, matMul, nhPBW, matOne, nhY1, nhPsi1, mat2,
      ↓reduceIte, Nat.one_ne_zero, mul_one, mul_zero, add_zero, zero_add]

private lemma nh_trace_nondegenerate (e1 e2 : B) (A : Fin 2 → Fin 2 → B)
    (h : ∀ r : Fin 4, matTrace (matMul A (nhPBW e1 e2 r)) = 0) :
    A = matZero := by
  rw [nh_reconstruct_dual e1 e2 A]
  rw [h ⟨0, by decide⟩, h ⟨1, by decide⟩, h ⟨2, by decide⟩, h ⟨3, by decide⟩]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [matAdd, matSmul, matZero, mat2, ↓reduceIte, Nat.one_ne_zero, zero_mul, add_zero]

end Part2_FrobeniusDuality

section Part3_KLRAntiInv

variable {B : Type*} [CommRing B]

private lemma klrJ_mul_inv (e1 : B) : matMul (klrJ e1) (klrJInv e1) = matOne := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [matMul, klrJ, klrJInv, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      mul_zero, one_mul, zero_add]
  · simp only [matMul, klrJ, klrJInv, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      mul_one, one_mul, neg_add_cancel]
  · simp only [matMul, klrJ, klrJInv, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      mul_zero, zero_mul, add_zero]
  · simp only [matMul, klrJ, klrJInv, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      one_mul, zero_mul, add_zero]

private lemma klrJInv_mul_J (e1 : B) : matMul (klrJInv e1) (klrJ e1) = matOne := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [matMul, klrJ, klrJInv, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, one_mul, zero_add]
  · simp only [matMul, klrJ, klrJInv, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      zero_mul, mul_zero, add_zero]
  · simp only [matMul, klrJ, klrJInv, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      one_mul, mul_one, neg_add_cancel]
  · simp only [matMul, klrJ, klrJInv, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      one_mul, mul_zero, add_zero]

private lemma klrJ_transpose (e1 : B) : matTranspose (klrJ e1) = klrJ e1 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [matTranspose, klrJ, mat2, ↓reduceIte, Nat.one_ne_zero]

private lemma klrJInv_transpose (e1 : B) : matTranspose (klrJInv e1) = klrJInv e1 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [matTranspose, klrJInv, mat2, ↓reduceIte, Nat.one_ne_zero]

private lemma klrAntiInv_invol (e1 : B) (M : Fin 2 → Fin 2 → B) :
    klrAntiInv e1 (klrAntiInv e1 M) = M := by
  unfold klrAntiInv
  rw [matTranspose_mul, matTranspose_mul, klrJInv_transpose, klrJ_transpose,
    matTranspose_transpose]
  rw [← matMul_assoc, klrJ_mul_inv, matMul_one_left, matMul_assoc, klrJ_mul_inv, matMul_one_right]

private lemma klrAntiInv_mul (e1 : B) (M N : Fin 2 → Fin 2 → B) :
    klrAntiInv e1 (matMul M N) = matMul (klrAntiInv e1 N) (klrAntiInv e1 M) := by
  unfold klrAntiInv
  rw [matTranspose_mul]
  calc matMul (matMul (klrJ e1) (matMul (matTranspose N) (matTranspose M))) (klrJInv e1)
      = matMul (matMul (klrJ e1) (matMul (matTranspose N) (matMul matOne (matTranspose M)))) (klrJInv e1) := by
        rw [matMul_one_left]
    _ = matMul (matMul (klrJ e1) (matMul (matTranspose N) (matMul (matMul (klrJInv e1) (klrJ e1)) (matTranspose M)))) (klrJInv e1) := by
        rw [klrJInv_mul_J]
    _ = matMul (matMul (matMul (klrJ e1) (matTranspose N)) (klrJInv e1))
          (matMul (matMul (klrJ e1) (matTranspose M)) (klrJInv e1)) := by
        simp only [matMul_assoc]

private lemma klrAntiInv_y1 (e1 e2 : B) :
    klrAntiInv e1 (nhY1 e1 e2) = nhY1 e1 e2 := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [klrAntiInv, matMul, matTranspose, klrJ, klrJInv, nhY1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_add_cancel]
  · simp only [klrAntiInv, matMul, matTranspose, klrJ, klrJInv, nhY1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_add_cancel, zero_mul]
  · simp only [klrAntiInv, matMul, matTranspose, klrJ, klrJInv, nhY1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, one_mul, zero_mul, add_zero, zero_add]
  · simp only [klrAntiInv, matMul, matTranspose, klrJ, klrJInv, nhY1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, one_mul, zero_mul, mul_one, add_zero, zero_add]

private lemma klrAntiInv_y2 (e1 e2 : B) :
    klrAntiInv e1 (nhY2 e1 e2) = nhY2 e1 e2 := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [klrAntiInv, matMul, matTranspose, klrJ, klrJInv, nhY2, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_mul_r, mul_neg_r,
      neg_neg_r]
  · simp only [klrAntiInv, matMul, matTranspose, klrJ, klrJInv, nhY2, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, one_mul, mul_one, add_zero, mul_neg_r, neg_mul_r, neg_neg_r]
    rw [add_comm (-(e1 * e1)) e2, add_assoc, neg_add_cancel, add_zero]
  · simp only [klrAntiInv, matMul, matTranspose, klrJ, klrJInv, nhY2, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, one_mul, mul_one, zero_mul, add_zero, zero_add]
  · simp only [klrAntiInv, matMul, matTranspose, klrJ, klrJInv, nhY2, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, one_mul, zero_mul, mul_one, add_zero, neg_mul_r, add_neg_cancel]

private lemma klrAntiInv_psi1 (e1 : B) :
    klrAntiInv e1 (nhPsi1 : Fin 2 → Fin 2 → B) = nhPsi1 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [klrAntiInv, matMul, matTranspose, klrJ, klrJInv, nhPsi1, mat2, ↓reduceIte,
      Nat.one_ne_zero, mul_zero, zero_mul, mul_one, add_zero, zero_add]

private lemma klrAntiInv_trace (e1 : B) (M : Fin 2 → Fin 2 → B) :
    matTrace (klrAntiInv e1 M) = matTrace M := by
  unfold klrAntiInv
  rw [matTrace_mul_comm, ← matMul_assoc, klrJInv_mul_J, matMul_one_left, matTrace_transpose]

private lemma klrAntiInv_pairing (e1 : B) (M N : Fin 2 → Fin 2 → B) :
    matTrace (matMul (klrAntiInv e1 M) (klrAntiInv e1 N)) = matTrace (matMul M N) := by
  rw [← klrAntiInv_mul, klrAntiInv_trace, matTrace_mul_comm]

end Part3_KLRAntiInv

section Part4_MultiColorQuiver

variable {B : Type*} [CommRing B]

private lemma signGauge_sq :
    matMul (signGauge : Fin 2 → Fin 2 → B) signGauge = matOne := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [matMul, signGauge, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
      one_mul, zero_mul, mul_zero, neg_mul_r, mul_neg_r, neg_neg_r, neg_zero_r, add_zero, zero_add]

private lemma part4_multicolor (x1 x2 pij pji : B) (M N : Fin 2 → Fin 2 → B) :
    matMul (colEij : Fin 2 → Fin 2 → B) colEij = colEij ∧
    matMul (colEji : Fin 2 → Fin 2 → B) colEji = colEji ∧
    matMul (colEij : Fin 2 → Fin 2 → B) colEji = matZero ∧
    matAdd (colEij : Fin 2 → Fin 2 → B) colEji = matOne ∧
    matMul (colPsi1 pij pji) colEij = matMul colEji (colPsi1 pij pji) ∧
    matMul (colPsi1 pij pji) colEji = matMul colEij (colPsi1 pij pji) ∧
    matMul (colPsi1 pij pji) (colPsi1 pij pji) = matSmul (pij * pji) matOne ∧
    matMul (colPsi1 pij pji) (colY1 x1 x2) = matMul (colY2 x1 x2) (colPsi1 pij pji) ∧
    matMul (colY1 x1 x2) (colPsi1 pij pji) = matMul (colPsi1 pij pji) (colY2 x1 x2) ∧
    matTranspose (colEij : Fin 2 → Fin 2 → B) = colEij ∧
    matTranspose (colEji : Fin 2 → Fin 2 → B) = colEji ∧
    matTranspose (colY1 x1 x2) = colY1 x1 x2 ∧
    matTranspose (colY2 x1 x2) = colY2 x1 x2 ∧
    matTranspose (colPsi1 pij pji) = colPsi1 pji pij ∧
    matTrace (matTranspose M) = matTrace M ∧
    matTrace (matMul (matTranspose M) (matTranspose N)) = matTrace (matMul M N) ∧
    matMul (matMul signGauge (colPsi1 pij pji)) signGauge = colPsi1 (-pij) (-pji) ∧
    matTrace (matMul (matMul signGauge M) signGauge) = matTrace M ∧
    matTrace (matMul (matMul (matMul signGauge M) signGauge)
                     (matMul (matMul signGauge N) signGauge)) = matTrace (matMul M N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matMul, colEij, mat2, ↓reduceIte, Nat.one_ne_zero, one_mul, zero_mul, add_zero]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matMul, colEji, mat2, ↓reduceIte, Nat.one_ne_zero, one_mul, zero_mul, add_zero, zero_add]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matMul, colEij, colEji, matZero, mat2, ↓reduceIte, Nat.one_ne_zero,
        zero_mul, mul_zero, add_zero]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matAdd, colEij, colEji, matOne, mat2, ↓reduceIte, Nat.one_ne_zero, add_zero, zero_add]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matMul, colPsi1, colEij, colEji, mat2, ↓reduceIte, Nat.one_ne_zero,
        one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matMul, colPsi1, colEij, colEji, mat2, ↓reduceIte, Nat.one_ne_zero,
        one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matMul, colPsi1, matSmul, matOne, mat2, ↓reduceIte, Nat.one_ne_zero,
        zero_mul, mul_zero, mul_one, add_zero, zero_add, mul_comm pji pij]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matMul, colPsi1, colY1, colY2, mat2, ↓reduceIte, Nat.one_ne_zero,
        mul_zero, add_zero, zero_add, mul_comm]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matMul, colPsi1, colY1, colY2, mat2, ↓reduceIte, Nat.one_ne_zero,
        mul_zero, add_zero, zero_add, mul_comm]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matTranspose, colEij, mat2, ↓reduceIte, Nat.one_ne_zero]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matTranspose, colEji, mat2, ↓reduceIte, Nat.one_ne_zero]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matTranspose, colY1, mat2, ↓reduceIte, Nat.one_ne_zero]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matTranspose, colY2, mat2, ↓reduceIte, Nat.one_ne_zero]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matTranspose, colPsi1, mat2, ↓reduceIte, Nat.one_ne_zero]
  · exact matTrace_transpose M
  · rw [← matTranspose_mul, matTrace_transpose, matTrace_mul_comm]
  · refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp only [matMul, signGauge, colPsi1, mat2, ↓reduceIte, Nat.one_ne_zero,
        one_mul, mul_one, zero_mul, mul_zero, neg_mul_r, mul_neg_r, neg_zero_r, add_zero, zero_add]
  · rw [matTrace_mul_comm, ← matMul_assoc, signGauge_sq, matMul_one_left]
  · have hprod :
        matMul (matMul (matMul signGauge M) signGauge)
               (matMul (matMul signGauge N) signGauge) =
        matMul (matMul signGauge (matMul M N)) signGauge := by
      calc matMul (matMul (matMul signGauge M) signGauge) (matMul (matMul signGauge N) signGauge)
          = matMul (matMul (matMul signGauge M) (matMul signGauge signGauge)) (matMul N signGauge) := by
            simp only [matMul_assoc]
        _ = matMul (matMul signGauge (matMul M N)) signGauge := by
            rw [signGauge_sq, matMul_one_right]
            simp only [matMul_assoc]
    rw [hprod, matTrace_mul_comm, ← matMul_assoc, signGauge_sq, matMul_one_left]

end Part4_MultiColorQuiver

end OMA.P_mo_273651

theorem OMA.solution : type_of% @OMA.S_mo_273651.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B _ e1 e2 a0 a1 b0 b1 M N
    exact ⟨OMA.P_mo_273651.nh_y1_y2 e1 e2,
      OMA.P_mo_273651.nh_y2_y1 e1 e2,
      OMA.P_mo_273651.nh_y1_add_y2 e1 e2,
      OMA.P_mo_273651.nh_psi1_sq,
      OMA.P_mo_273651.nh_psi1_y1_comm e1 e2,
      OMA.P_mo_273651.nh_y1_psi1_comm e1 e2,
      OMA.P_mo_273651.nh_trace_pbw e1 e2 a0 a1 b0 b1,
      OMA.P_mo_273651.matTrace_mul_comm M N,
      OMA.P_mo_273651.matTrace_commutator M N⟩
  · intro B _ e1 e2
    exact ⟨OMA.P_mo_273651.nh_biorthogonal e1 e2,
      fun A => ⟨OMA.P_mo_273651.nh_reconstruct_primal e1 e2 A,
        OMA.P_mo_273651.nh_reconstruct_dual e1 e2 A,
        OMA.P_mo_273651.nh_trace_nondegenerate e1 e2 A⟩⟩
  · intro B _ e1 e2 M N
    exact ⟨OMA.P_mo_273651.klrJ_mul_inv e1,
      OMA.P_mo_273651.klrJInv_mul_J e1,
      OMA.P_mo_273651.klrAntiInv_invol e1 M,
      OMA.P_mo_273651.klrAntiInv_mul e1 M N,
      OMA.P_mo_273651.klrAntiInv_y1 e1 e2,
      OMA.P_mo_273651.klrAntiInv_y2 e1 e2,
      OMA.P_mo_273651.klrAntiInv_psi1 e1,
      OMA.P_mo_273651.klrAntiInv_trace e1 M,
      OMA.P_mo_273651.klrAntiInv_pairing e1 M N⟩
  · intro B _ x1 x2 pij pji M N
    exact OMA.P_mo_273651.part4_multicolor x1 x2 pij pji M N
