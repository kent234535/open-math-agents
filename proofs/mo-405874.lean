import OMAStatements.S_mo_405874

open OMA.S_mo_405874

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact hmul

private theorem mul_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

private theorem eq_zero_of_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  Int.mul_eq_zero.mp h

private theorem trace_zero_of_sq_neg_diag
    {a b c d m : Int}
    (hm : 0 < m)
    (h11 : a * a + b * c = -m)
    (h12 : a * b + b * d = 0) :
    a + d = 0 ∧ b * c = -(m + a * a) := by
  have hfac : b * (a + d) = 0 := by
    calc
      b * (a + d) = b * a + b * d := Int.mul_add b a d
      _ = a * b + b * d := by rw [Int.mul_comm b a]
      _ = 0 := h12
  cases eq_zero_of_mul_eq_zero hfac with
  | inl hb0 =>
    exfalso
    rw [hb0, Int.zero_mul, Int.add_zero] at h11
    have hsq : 0 ≤ a * a := sq_nonneg a
    omega
  | inr had =>
    refine ⟨had, ?_⟩
    omega

private theorem lagrange_identity (a b c e f g p D : Int)
    (hbc : b * c = -(D * D + a * a))
    (hfg : f * g = -(p * (D * D) + e * e))
    (htr : b * g + c * f = -(2 * (a * e))) :
    (b * g - c * f) * (b * g - c * f) +
      4 * (D * D) * (p * (D * D) + e * e + p * (a * a)) = 0 := by
  have h1 : (b * g - c * f) * (b * g - c * f) =
      (b * g + c * f) * (b * g + c * f) - 4 * ((b * c) * (f * g)) := by
    have hL : (b * g - c * f) * (b * g - c * f) =
        (b * g) * (b * g) - 2 * ((b * g) * (c * f)) + (c * f) * (c * f) := by
      have s1 : (b * g - c * f) * (b * g - c * f) =
          (b * g) * (b * g - c * f) - (c * f) * (b * g - c * f) :=
        Int.sub_mul (b * g) (c * f) (b * g - c * f)
      rw [s1, Int.mul_sub, Int.mul_sub]
      have hc : (c * f) * (b * g) = (b * g) * (c * f) := Int.mul_comm (c * f) (b * g)
      rw [hc]
      omega
    have hR : (b * g + c * f) * (b * g + c * f) =
        (b * g) * (b * g) + 2 * ((b * g) * (c * f)) + (c * f) * (c * f) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hc : (c * f) * (b * g) = (b * g) * (c * f) := Int.mul_comm (c * f) (b * g)
      rw [hc]
      omega
    have h4 : (b * c) * (f * g) = (b * g) * (c * f) := by
      calc
        (b * c) * (f * g) = b * (c * (f * g)) := Int.mul_assoc b c (f * g)
        _ = b * ((c * f) * g) := by rw [Int.mul_assoc c f g]
        _ = b * (g * (c * f)) := by rw [Int.mul_comm (c * f) g]
        _ = (b * g) * (c * f) := (Int.mul_assoc b g (c * f)).symm
    rw [hL, hR, h4]
    omega
  have h2 : (b * g + c * f) * (b * g + c * f) = 4 * ((a * a) * (e * e)) := by
    rw [htr, Int.neg_mul_neg]
    have hstep : (2 * (a * e)) * (2 * (a * e)) = 4 * ((a * e) * (a * e)) := by
      calc
        (2 * (a * e)) * (2 * (a * e)) = 2 * ((a * e) * (2 * (a * e))) := Int.mul_assoc 2 (a * e) _
        _ = 2 * (2 * ((a * e) * (a * e))) := by rw [Int.mul_left_comm (a * e) 2 (a * e)]
        _ = (2 * 2) * ((a * e) * (a * e)) := (Int.mul_assoc 2 2 _).symm
        _ = 4 * ((a * e) * (a * e)) := rfl
    have hae : (a * e) * (a * e) = (a * a) * (e * e) := by
      calc
        (a * e) * (a * e) = a * (e * (a * e)) := Int.mul_assoc a e (a * e)
        _ = a * (a * (e * e)) := by rw [Int.mul_left_comm e a e]
        _ = (a * a) * (e * e) := (Int.mul_assoc a a (e * e)).symm
    rw [hstep, hae]
  have h3 : (b * c) * (f * g) =
      (D * D) * (p * (D * D) + e * e + p * (a * a)) + (a * a) * (e * e) := by
    rw [hbc, hfg, Int.neg_mul_neg]
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hcomm : (a * a) * (p * (D * D)) = (D * D) * (p * (a * a)) := by
      calc
        (a * a) * (p * (D * D)) = p * ((a * a) * (D * D)) := Int.mul_left_comm (a * a) p (D * D)
        _ = p * ((D * D) * (a * a)) := by rw [Int.mul_comm (a * a) (D * D)]
        _ = (D * D) * (p * (a * a)) := Int.mul_left_comm p (D * D) (a * a)
    rw [hcomm, Int.mul_add, Int.mul_add]
    omega
  rw [h1, h2, h3]
  have hdist : 4 * ((D * D) * (p * (D * D) + e * e + p * (a * a)) + (a * a) * (e * e)) =
      4 * ((D * D) * (p * (D * D) + e * e + p * (a * a))) + 4 * ((a * a) * (e * e)) :=
    Int.mul_add 4 _ _
  rw [hdist, Int.mul_assoc 4 (D * D)]
  omega

private theorem quaternion_obstruction
    (p D : Int) (I J : Int × Int × Int × Int)
    (hp : p > 0) (hD : D > 0)
    (hI2 : mat2Mul I I = mat2Id (-(D * D)))
    (hJ2 : mat2Mul J J = mat2Id (-(p * (D * D))))
    (hAnti : mat2Mul I J = mat2Scale (-1) (mat2Mul J I)) :
    False := by
  rcases I with ⟨a, b, c, d⟩
  rcases J with ⟨e, f, g, h⟩
  simp only [mat2Mul, mat2Id, mat2Scale, Prod.mk.injEq] at hI2 hJ2 hAnti
  have hD2 : 0 < D * D := mul_pos_of_pos hD hD
  have hpD2 : 0 < p * (D * D) := mul_pos_of_pos hp hD2
  have hI_tr : a + d = 0 ∧ b * c = -(D * D + a * a) :=
    trace_zero_of_sq_neg_diag hD2 hI2.1 hI2.2.1
  have hJ_tr : e + h = 0 ∧ f * g = -(p * (D * D) + e * e) :=
    trace_zero_of_sq_neg_diag hpD2 hJ2.1 hJ2.2.1
  have htr : b * g + c * f = -(2 * (a * e)) := by
    have h1 : a * e + b * g = (-1) * (e * a + f * c) := hAnti.1
    have hcomm1 : e * a = a * e := Int.mul_comm e a
    have hcomm2 : f * c = c * f := Int.mul_comm f c
    rw [hcomm1, hcomm2] at h1
    omega
  have hLag := lagrange_identity a b c e f g p D hI_tr.2 hJ_tr.2 htr
  have hsq1 : 0 ≤ (b * g - c * f) * (b * g - c * f) := sq_nonneg (b * g - c * f)
  have hsqe : 0 ≤ e * e := sq_nonneg e
  have hsqa : 0 ≤ p * (a * a) := Int.mul_nonneg (Int.le_of_lt hp) (sq_nonneg a)
  have hpos_inner : 0 < p * (D * D) + e * e + p * (a * a) := by omega
  have hpos_term : 0 < 4 * (D * D) * (p * (D * D) + e * e + p * (a * a)) :=
    mul_pos_of_pos (by omega) hpos_inner
  omega

private theorem det_mat2Mul (a b c d e f g h : Int) :
    (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) =
    (a * d - b * c) * (e * h - f * g) := by
  have hL1 : (a * e + b * g) * (c * f + d * h) =
      (a * e) * (c * f) + (a * e) * (d * h) + ((b * g) * (c * f) + (b * g) * (d * h)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hL2 : (a * f + b * h) * (c * e + d * g) =
      (a * f) * (c * e) + (a * f) * (d * g) + ((b * h) * (c * e) + (b * h) * (d * g)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hR : (a * d - b * c) * (e * h - f * g) =
      (a * d) * (e * h) - (a * d) * (f * g) - ((b * c) * (e * h) - (b * c) * (f * g)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have c1 : (a * e) * (c * f) = (a * f) * (c * e) := by
    calc
      (a * e) * (c * f) = a * (e * (c * f)) := Int.mul_assoc a e (c * f)
      _ = a * (f * (c * e)) := by
        rw [Int.mul_comm c f, Int.mul_left_comm e f c, Int.mul_comm e c]
      _ = (a * f) * (c * e) := (Int.mul_assoc a f (c * e)).symm
  have c2 : (b * g) * (d * h) = (b * h) * (d * g) := by
    calc
      (b * g) * (d * h) = b * (g * (d * h)) := Int.mul_assoc b g (d * h)
      _ = b * (h * (d * g)) := by
        rw [Int.mul_comm d h, Int.mul_left_comm g h d, Int.mul_comm g d]
      _ = (b * h) * (d * g) := (Int.mul_assoc b h (d * g)).symm
  have c3 : (a * e) * (d * h) = (a * d) * (e * h) := by
    calc
      (a * e) * (d * h) = a * (e * (d * h)) := Int.mul_assoc a e (d * h)
      _ = a * (d * (e * h)) := by rw [Int.mul_left_comm e d h]
      _ = (a * d) * (e * h) := (Int.mul_assoc a d (e * h)).symm
  have c4 : (a * f) * (d * g) = (a * d) * (f * g) := by
    calc
      (a * f) * (d * g) = a * (f * (d * g)) := Int.mul_assoc a f (d * g)
      _ = a * (d * (f * g)) := by rw [Int.mul_left_comm f d g]
      _ = (a * d) * (f * g) := (Int.mul_assoc a d (f * g)).symm
  have c5 : (b * h) * (c * e) = (b * c) * (e * h) := by
    calc
      (b * h) * (c * e) = b * (h * (c * e)) := Int.mul_assoc b h (c * e)
      _ = b * (c * (e * h)) := by rw [Int.mul_left_comm h c e, Int.mul_comm h e]
      _ = (b * c) * (e * h) := (Int.mul_assoc b c (e * h)).symm
  have c6 : (b * g) * (c * f) = (b * c) * (f * g) := by
    calc
      (b * g) * (c * f) = b * (g * (c * f)) := Int.mul_assoc b g (c * f)
      _ = b * (c * (f * g)) := by rw [Int.mul_left_comm g c f, Int.mul_comm g f]
      _ = (b * c) * (f * g) := (Int.mul_assoc b c (f * g)).symm
  rw [hL1, hL2, hR, c1, c2, c3, c4, c5, c6]
  omega

private theorem cancel_scale_neg {D u v : Int} (hD : D > 0) (heq : D * u = -D * v) :
    u = (-1) * v := by
  have hDne : D ≠ 0 := by omega
  have h1 : D * (u + v) = 0 := by
    rw [Int.mul_add]
    have hneg : (-D) * v = -(D * v) := Int.neg_mul D v
    rw [hneg] at heq
    omega
  cases eq_zero_of_mul_eq_zero h1 with
  | inl hd => exact False.elim (hDne hd)
  | inr huv => omega

private theorem q8_no_faithful_2d_rep
    (D : Int) (I J Z : Int × Int × Int × Int)
    (hD : D > 0)
    (hZ2 : mat2Mul Z Z = mat2Id (D * D))
    (hZne : Z ≠ mat2Id D)
    (hI2 : mat2Mul I I = mat2Scale D Z)
    (hJ2 : mat2Mul J J = mat2Scale D Z)
    (hAnti : mat2Scale D (mat2Mul I J) = mat2Mul Z (mat2Mul J I)) :
    False := by
  rcases Z with ⟨z1, z2, z3, z4⟩
  have hZ2_eq := hZ2
  simp only [mat2Mul, mat2Id, Prod.mk.injEq] at hZ2_eq
  have htr12 : z2 * (z1 + z4) = 0 := by
    calc
      z2 * (z1 + z4) = z2 * z1 + z2 * z4 := Int.mul_add z2 z1 z4
      _ = z1 * z2 + z2 * z4 := by rw [Int.mul_comm z2 z1]
      _ = 0 := hZ2_eq.2.1
  have htr21 : z3 * (z1 + z4) = 0 := by
    calc
      z3 * (z1 + z4) = z3 * z1 + z3 * z4 := Int.mul_add z3 z1 z4
      _ = z3 * z1 + z4 * z3 := by rw [Int.mul_comm z3 z4]
      _ = 0 := hZ2_eq.2.2.1
  if htr : z1 + z4 = 0 then
    rcases I with ⟨a, b, c, d⟩
    have hI2_eq := hI2
    simp only [mat2Mul, mat2Scale, Prod.mk.injEq] at hI2_eq
    have hdetI2 : (a * d - b * c) * (a * d - b * c) =
        (D * z1) * (D * z4) - (D * z2) * (D * z3) := by
      rw [← det_mat2Mul a b c d a b c d, hI2_eq.1, hI2_eq.2.1, hI2_eq.2.2.1, hI2_eq.2.2.2]
    have hz4 : z4 = -z1 := by omega
    have hdetZ : (D * z1) * (D * z4) - (D * z2) * (D * z3) = -((D * D) * (D * D)) := by
      rw [hz4]
      have t1 : (D * z1) * (D * (-z1)) = -((D * D) * (z1 * z1)) := by
        calc
          (D * z1) * (D * (-z1)) = (D * z1) * (-(D * z1)) := by rw [Int.mul_neg]
          _ = -((D * z1) * (D * z1)) := Int.mul_neg (D * z1) (D * z1)
          _ = -((D * D) * (z1 * z1)) := by
            congr 1
            calc
              (D * z1) * (D * z1) = D * (z1 * (D * z1)) := Int.mul_assoc D z1 (D * z1)
              _ = D * (D * (z1 * z1)) := by rw [Int.mul_left_comm z1 D z1]
              _ = (D * D) * (z1 * z1) := (Int.mul_assoc D D (z1 * z1)).symm
      have t2 : (D * z2) * (D * z3) = (D * D) * (z2 * z3) := by
        calc
          (D * z2) * (D * z3) = D * (z2 * (D * z3)) := Int.mul_assoc D z2 (D * z3)
          _ = D * (D * (z2 * z3)) := by rw [Int.mul_left_comm z2 D z3]
          _ = (D * D) * (z2 * z3) := (Int.mul_assoc D D (z2 * z3)).symm
      rw [t1, t2]
      have hsum : -((D * D) * (z1 * z1)) - (D * D) * (z2 * z3) =
          -((D * D) * (z1 * z1 + z2 * z3)) := by
        rw [Int.mul_add]
        omega
      rw [hsum, hZ2_eq.1]
    rw [hdetZ] at hdetI2
    have hsq : 0 ≤ (a * d - b * c) * (a * d - b * c) := sq_nonneg (a * d - b * c)
    have hD2 : 0 < D * D := mul_pos_of_pos hD hD
    have hD4 : 0 < (D * D) * (D * D) := mul_pos_of_pos hD2 hD2
    omega
  else
    have hz2 : z2 = 0 := by
      cases eq_zero_of_mul_eq_zero htr12 with
      | inl h => exact h
      | inr h => exact False.elim (htr h)
    have hz3 : z3 = 0 := by
      cases eq_zero_of_mul_eq_zero htr21 with
      | inl h => exact h
      | inr h => exact False.elim (htr h)
    have hz1sq : (z1 - D) * (z1 + D) = 0 := by
      have h1 : z1 * z1 = D * D := by
        have h := hZ2_eq.1
        rw [hz2, Int.zero_mul, Int.add_zero] at h
        exact h
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm D z1, h1]
      omega
    have hz4sq : (z4 - D) * (z4 + D) = 0 := by
      have h4 : z4 * z4 = D * D := by
        have h := hZ2_eq.2.2.2
        rw [hz3, Int.zero_mul, Int.zero_add] at h
        exact h
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm D z4, h4]
      omega
    have hz1_cases : z1 = D ∨ z1 = -D := by
      cases eq_zero_of_mul_eq_zero hz1sq with
      | inl h => exact Or.inl (by omega)
      | inr h => exact Or.inr (by omega)
    have hz4_cases : z4 = D ∨ z4 = -D := by
      cases eq_zero_of_mul_eq_zero hz4sq with
      | inl h => exact Or.inl (by omega)
      | inr h => exact Or.inr (by omega)
    have hZ_neg : (z1, z2, z3, z4) = (-D, 0, 0, -D) := by
      cases hz1_cases with
      | inl hz1D =>
        cases hz4_cases with
        | inl hz4D =>
          exfalso
          apply hZne
          simp [mat2Id, hz1D, hz2, hz3, hz4D]
        | inr hz4mD =>
          exfalso
          apply htr
          omega
      | inr hz1mD =>
        cases hz4_cases with
        | inl hz4D =>
          exfalso
          apply htr
          omega
        | inr hz4mD =>
          simp [hz1mD, hz2, hz3, hz4mD]
    rw [hZ_neg] at hI2 hJ2 hAnti
    have hI2' : mat2Mul I I = mat2Id (-(D * D)) := by
      rw [hI2]
      simp [mat2Scale, mat2Id, Int.mul_neg]
    have hJ2' : mat2Mul J J = mat2Id (-(1 * (D * D))) := by
      rw [hJ2]
      simp [mat2Scale, mat2Id, Int.mul_neg]
    have hAnti' : mat2Mul I J = mat2Scale (-1) (mat2Mul J I) := by
      generalize mat2Mul I J = U at hAnti ⊢
      generalize mat2Mul J I = V at hAnti ⊢
      rcases U with ⟨u1, u2, u3, u4⟩
      rcases V with ⟨v1, v2, v3, v4⟩
      simp only [mat2Scale, mat2Mul, Int.zero_mul, Int.add_zero, Int.zero_add,
        Prod.mk.injEq] at hAnti ⊢
      exact ⟨cancel_scale_neg hD hAnti.1,
             cancel_scale_neg hD hAnti.2.1,
             cancel_scale_neg hD hAnti.2.2.1,
             cancel_scale_neg hD hAnti.2.2.2⟩
    exact quaternion_obstruction 1 D I J (by omega) hD hI2' hJ2' hAnti'

private theorem q8_2d_rep_over_gaussian :
    ∃ I J : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int),
      mat2GMul I I = mat2GNegId ∧
      mat2GMul J J = mat2GNegId ∧
      mat2GMul I J = mat2GNeg (mat2GMul J I) ∧
      mat2GMul I J ≠ mat2GMul J I := by
  refine ⟨((0, 1), (0, 0), (0, 0), (0, -1)), ((0, 0), (1, 0), (-1, 0), (0, 0)), ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

private theorem quaternion_4d_rep_over_int (p : Int) :
    ∃ I4 J4 : (Int × Int × Int × Int) → (Int × Int × Int × Int),
      (∀ v, I4 (I4 v) = vec4Scale (-1) v) ∧
      (∀ v, J4 (J4 v) = vec4Scale (-p) v) ∧
      (∀ v, I4 (J4 v) = vec4Scale (-1) (J4 (I4 v))) := by
  let I4 : (Int × Int × Int × Int) → (Int × Int × Int × Int) :=
    fun (x0, x1, x2, x3) => (-x1, x0, -x3, x2)
  let J4 : (Int × Int × Int × Int) → (Int × Int × Int × Int) :=
    fun (x0, x1, x2, x3) => (-(p * x2), p * x3, x0, -x1)
  refine ⟨I4, J4, ?_, ?_, ?_⟩
  · intro ⟨x0, x1, x2, x3⟩
    simp [I4, vec4Scale]
  · intro ⟨x0, x1, x2, x3⟩
    simp [J4, vec4Scale, Int.neg_mul, Int.mul_neg]
  · intro ⟨x0, x1, x2, x3⟩
    simp [I4, J4, vec4Scale, Int.mul_neg]

theorem OMA.solution : type_of% @OMA.S_mo_405874.main :=
  ⟨quaternion_obstruction, q8_no_faithful_2d_rep, q8_2d_rep_over_gaussian,
   quaternion_4d_rep_over_int⟩
