import OMAStatements.S_mo_384481

open Polynomial OMA.S_mo_384481

private theorem originCoeff {k : Type} [Field k] (p : Polynomial k) :
    p.toLaurent.coeff 0 = constantCoeff p := by
  rw [LaurentPolynomial.coeff_toLaurent]
  change _ = p.coeff 0
  rw [← Polynomial.toFinsupp_apply]
  exact Finsupp.mapDomain_apply (Nat.castEmbedding : ℕ ↪ ℤ).injective p.toFinsupp.coeff 0

private theorem originMatrix {k : Type} [Field k] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial k)) :
    Polynomial.constantCoeff.mapMatrix ((X : Polynomial k) • A) = 0 := by
  ext i j
  change Polynomial.coeff (X * A i j) 0 = 0
  exact Polynomial.coeff_X_mul_zero _

private theorem matrixObstruction {k : Type} [Field k] {n : ℕ} [Nonempty (Fin n)]
    (U V : Matrix (Fin n) (Fin n) (LaurentPolynomial k)) (huv : U * V = 1) :
    ¬ ∃ A B : Matrix (Fin n) (Fin n) (Polynomial k), eulerBoundary U A B = U := by
  rintro ⟨A, B, h⟩
  let P := (X : Polynomial k) • A
  let Q := (1 : Matrix (Fin n) (Fin n) (Polynomial k)) - (X : Polynomial k) • B
  have he : Polynomial.toLaurent.mapMatrix P * U = U * (atInfinity k).mapMatrix Q := by
    unfold eulerBoundary at h
    unfold Q
    rw [map_sub, map_one, mul_sub, mul_one]
    exact eq_sub_of_add_eq h
  have hu : U.det * V.det = 1 := by
    rw [← Matrix.det_mul, huv, Matrix.det_one]
  have hd : Polynomial.toLaurent P.det = atInfinity k Q.det := by
    have e := congrArg Matrix.det he
    rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det,
      mul_comm U.det] at e
    have ee := congrArg (fun x => x * V.det) e
    simpa only [mul_assoc, hu, mul_one] using ee
  have hc := congrArg (fun f : LaurentPolynomial k => f.coeff 0) hd
  change P.det.toLaurent.coeff 0 = (LaurentPolynomial.invert Q.det.toLaurent).coeff 0 at hc
  rw [LaurentPolynomial.invert_apply, neg_zero, originCoeff, originCoeff,
    RingHom.map_det, RingHom.map_det] at hc
  unfold P Q at hc
  rw [originMatrix, map_sub, map_one, originMatrix, sub_zero] at hc
  simp only [Matrix.det_zero, Matrix.det_one] at hc
  exact zero_ne_one hc

theorem OMA.solution : type_of% @OMA.S_mo_384481.main := by
  intro k _ n _ A B R _ _ _ C
  rintro ⟨a, b, h⟩
  apply matrixObstruction C.U C.V C.inv
  refine ⟨C.mA a, C.mB b, ?_⟩
  have he := congrArg (fun z => C.mR z * C.U) h
  change C.mR (C.left (C.t * a) + C.right (C.u * b)) * C.U = C.mR 1 * C.U at he
  rw [map_add, map_one, one_mul, add_mul, C.glueLeft, C.glueRight,
    map_mul C.mA, map_mul C.mB, C.coordA, C.coordB,
    smul_mul_assoc, one_mul, smul_mul_assoc, one_mul] at he
  exact he
