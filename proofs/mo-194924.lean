import OMAStatements.S_mo_194924

namespace OMA.S_mo_194924

private theorem part1_hirzebruch_L :
    ∀ p1 p2 p3 q1 q2 q3 : Int,
      hirzebruchL1 (p1 + q1) = hirzebruchL1 p1 + hirzebruchL1 q1 ∧
      hirzebruchL2 (p1 + q1) (p2 + p1 * q1 + q2) =
        hirzebruchL2 p1 p2 + 5 * hirzebruchL1 p1 * hirzebruchL1 q1 + hirzebruchL2 q1 q2 ∧
      hirzebruchL3 (p1 + q1) (p2 + p1 * q1 + q2) (p3 + p2 * q1 + p1 * q2 + q3) =
        hirzebruchL3 p1 p2 p3 + 7 * hirzebruchL2 p1 p2 * hirzebruchL1 q1 +
        7 * hirzebruchL1 p1 * hirzebruchL2 q1 q2 + hirzebruchL3 q1 q2 q3 := by
  intro p1 p2 p3 q1 q2 q3
  refine ⟨rfl, ?_, ?_⟩
  · unfold hirzebruchL1 hirzebruchL2
    have hcomm : q1 * p1 = p1 * q1 := Int.mul_comm q1 p1
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, hcomm]
    omega
  · unfold hirzebruchL1 hirzebruchL2 hirzebruchL3
    have h1 : q1 * p1 = p1 * q1 := Int.mul_comm q1 p1
    have h4 : q1 * (p1 * q1) = p1 * (q1 * q1) := by
      rw [← Int.mul_assoc, Int.mul_comm q1 p1, Int.mul_assoc]
    have h6 : q2 * p1 = p1 * q2 := Int.mul_comm q2 p1
    have h7 : p1 * (7 * q2) = 7 * (p1 * q2) := Int.mul_left_comm p1 7 q2
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, h1, h4, h6, h7]
    omega

private theorem posCount_append (xs ys : List Int) :
    posCount (xs ++ ys) = posCount xs + posCount ys := by
  induction xs with
  | nil => simp [posCount]
  | cons x xs ih =>
    simp [posCount, ih, Nat.add_assoc]

private theorem negCount_append (xs ys : List Int) :
    negCount (xs ++ ys) = negCount xs + negCount ys := by
  induction xs with
  | nil => simp [negCount]
  | cons x xs ih =>
    simp [negCount, ih, Nat.add_assoc]

private theorem signature_append (xs ys : List Int) :
    signature (xs ++ ys) = signature xs + signature ys := by
  unfold signature
  rw [posCount_append, negCount_append]
  omega

private theorem posCount_negForm (xs : List Int) :
    posCount (negForm xs) = negCount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold negForm at ih ⊢
    simp only [List.map_cons, posCount, negCount]
    refine Decidable.byCases (p := x < 0) (fun h => ?_) (fun h => ?_)
    · simp [h, ih]
    · simp [h, ih]

private theorem negCount_negForm (xs : List Int) :
    negCount (negForm xs) = posCount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold negForm at ih ⊢
    simp only [List.map_cons, posCount, negCount]
    refine Decidable.byCases (p := 0 < x) (fun h => ?_) (fun h => ?_)
    · simp [h, ih]
    · simp [h, ih]

private theorem signature_hyperbolic (xs : List Int) :
    signature (xs ++ negForm xs) = 0 := by
  rw [signature_append]
  unfold signature
  rw [posCount_negForm, negCount_negForm]
  omega

private theorem mul_pos_iff_pos_of_pos {x y : Int} (hx : 0 < x) :
    0 < x * y ↔ 0 < y := by
  constructor
  · intro hxy
    refine Decidable.byCases (p := 0 < y) (fun hy => ?_) (fun hy => ?_)
    · exact hy
    · have hle : y ≤ 0 := by omega
      have hmul : x * y ≤ 0 := by
        have := Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ x)
        simpa using this
      omega
  · intro hy
    exact Int.mul_pos hx hy

private theorem mul_neg_iff_neg_of_pos {x y : Int} (hx : 0 < x) :
    x * y < 0 ↔ y < 0 := by
  have h := mul_pos_iff_pos_of_pos (x := x) (y := -y) hx
  rw [Int.mul_neg] at h
  omega

private theorem posCount_scale_pos {x : Int} (hx : 0 < x) (ys : List Int) :
    posCount (ys.map (fun y => x * y)) = posCount ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, posCount]
    refine Decidable.byCases (p := 0 < y) (fun hy => ?_) (fun hy => ?_)
    · have hxy : 0 < x * y := (mul_pos_iff_pos_of_pos hx).mpr hy
      simp [hy, hxy, ih]
    · have hxy : ¬ (0 < x * y) := fun h => hy ((mul_pos_iff_pos_of_pos hx).mp h)
      simp [hy, hxy, ih]

private theorem negCount_scale_pos {x : Int} (hx : 0 < x) (ys : List Int) :
    negCount (ys.map (fun y => x * y)) = negCount ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, negCount]
    refine Decidable.byCases (p := y < 0) (fun hy => ?_) (fun hy => ?_)
    · have hxy : x * y < 0 := (mul_neg_iff_neg_of_pos hx).mpr hy
      simp [hy, hxy, ih]
    · have hxy : ¬ (x * y < 0) := fun h => hy ((mul_neg_iff_neg_of_pos hx).mp h)
      simp [hy, hxy, ih]

private theorem signature_scale_pos {x : Int} (hx : 0 < x) (ys : List Int) :
    signature (ys.map (fun y => x * y)) = signature ys := by
  unfold signature
  rw [posCount_scale_pos hx, negCount_scale_pos hx]

private theorem signature_scale_neg {x : Int} (hx : x < 0) (ys : List Int) :
    signature (ys.map (fun y => x * y)) = -signature ys := by
  have hneg : 0 < -x := by omega
  have hmap : ys.map (fun y => x * y) = negForm (ys.map (fun y => (-x) * y)) := by
    unfold negForm
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, ih, Int.neg_mul, Int.neg_neg]
  rw [hmap]
  have hsig : signature (negForm (ys.map (fun y => (-x) * y))) =
      -signature (ys.map (fun y => (-x) * y)) := by
    unfold signature
    rw [posCount_negForm, negCount_negForm]
    omega
  rw [hsig, signature_scale_pos hneg]

private theorem posCount_map_zero (ys : List Int) :
    posCount (ys.map (fun _ => (0 : Int))) = 0 := by
  induction ys with
  | nil => rfl
  | cons _ ys ih =>
    simp only [List.map_cons, posCount, ih]
    rfl

private theorem negCount_map_zero (ys : List Int) :
    negCount (ys.map (fun _ => (0 : Int))) = 0 := by
  induction ys with
  | nil => rfl
  | cons _ ys ih =>
    simp only [List.map_cons, negCount, ih]
    rfl

private theorem signature_scale_zero (ys : List Int) :
    signature (ys.map (fun _ => (0 : Int))) = 0 := by
  unfold signature
  rw [posCount_map_zero, negCount_map_zero]
  rfl

private theorem signature_tensor (xs ys : List Int) :
    signature (tensorForm xs ys) = signature xs * signature ys := by
  induction xs with
  | nil =>
    simp [tensorForm, signature, posCount, negCount]
  | cons x xs ih =>
    simp only [tensorForm]
    rw [signature_append, ih]
    have hstep : signature (x :: xs) =
        (if 0 < x then (1 : Int) else if x < 0 then -1 else 0) + signature xs := by
      unfold signature
      simp only [posCount, negCount]
      refine Decidable.byCases (p := 0 < x) (fun hp => ?_) (fun hp => ?_)
      · have hn : ¬ (x < 0) := by omega
        simp [hp, hn]
        omega
      · refine Decidable.byCases (p := x < 0) (fun hn => ?_) (fun hn => ?_)
        · simp [hp, hn]
          omega
        · simp [hp, hn]
    rw [hstep, Int.add_mul]
    refine Decidable.byCases (p := 0 < x) (fun hp => ?_) (fun hp => ?_)
    · simp only [hp, ite_true, Int.one_mul]
      rw [signature_scale_pos hp]
    · refine Decidable.byCases (p := x < 0) (fun hn => ?_) (fun hn => ?_)
      · simp only [hp, hn, ite_false, ite_true, Int.neg_mul, Int.one_mul]
        rw [signature_scale_neg hn]
      · have hz : x = 0 := by omega
        subst hz
        simp only [hp, ite_false, Int.zero_mul]
        rw [signature_scale_zero]

private theorem part2_signature :
    ∀ xs ys : List Int,
      signature (xs ++ ys) = signature xs + signature ys ∧
      signature (xs ++ negForm xs) = 0 ∧
      signature (tensorForm xs ys) = signature xs * signature ys := by
  intro xs ys
  exact ⟨signature_append xs ys, signature_hyperbolic xs, signature_tensor xs ys⟩

private theorem sumFin_congr {n : Nat} (F G : Fin n → Int) (h : ∀ i, F i = G i) :
    sumFin F = sumFin G := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => G ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨k, Nat.lt_succ_self k⟩]

private theorem sumFin_zero {n : Nat} (F : Fin n → Int) (h : ∀ i, F i = 0) :
    sumFin F = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨k, Nat.lt_succ_self k⟩]
    rfl

private theorem sumFin_mul_right {n : Nat} (F : Fin n → Int) (c : Int) :
    sumFin (fun i => F i * c) = sumFin F * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.add_mul]

private def delta {n : Nat} (i0 : Fin n) (i : Fin n) : Int :=
  if i.val = i0.val then 1 else 0

private theorem sumFin_delta {n : Nat} (F : Fin n → Int) (i0 : Fin n) :
    sumFin (fun i => F i * delta i0 i) = F i0 := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [sumFin]
    refine Decidable.byCases (p := i0.val = k) (fun hlast => ?_) (fun hlast => ?_)
    · have hzero :
          sumFin (fun i : Fin k =>
            F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ *
            delta i0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        apply sumFin_zero
        intro i
        unfold delta
        have hne : i.val ≠ i0.val := by omega
        simp [hne]
      rw [hzero, Int.zero_add]
      have hfin : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = i0 := Fin.ext hlast.symm
      rw [hfin]
      unfold delta
      simp
    · have hlt : i0.val < k := by omega
      let i0' : Fin k := ⟨i0.val, hlt⟩
      have htail : delta i0 ⟨k, Nat.lt_succ_self k⟩ = 0 := by
        unfold delta
        have hne : k ≠ i0.val := by omega
        simp [hne]
      rw [htail, Int.mul_zero, Int.add_zero]
      have hcongr :
          sumFin (fun i : Fin k =>
            F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ *
            delta i0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          sumFin (fun i : Fin k =>
            F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * delta i0' i) := by
        apply sumFin_congr
        intro i
        rfl
      rw [hcongr, ih (fun i : Fin k => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) i0']

private theorem kroneckerProd_delta {m n : Nat} (c : Fin m → Fin n → Int)
    (i0 : Fin m) (j0 : Fin n) :
    kroneckerProd c (delta i0) (delta j0) = c i0 j0 := by
  unfold kroneckerProd
  have h1 :
      sumFin (fun i : Fin m => sumFin (fun j : Fin n => c i j * (delta i0 i * delta j0 j))) =
      sumFin (fun i : Fin m => sumFin (fun j : Fin n => c i j * delta j0 j) * delta i0 i) := by
    apply sumFin_congr
    intro i
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro j
    rw [Int.mul_comm (delta i0 i) (delta j0 j), ← Int.mul_assoc]
  rw [h1, sumFin_delta (fun i => sumFin (fun j => c i j * delta j0 j)) i0,
      sumFin_delta (fun j => c i0 j) j0]

private theorem part3_kronecker_nondeg :
    ∀ (m n : Nat) (c1 c2 : Fin m → Fin n → Int),
      (∀ (a : Fin m → Int) (b : Fin n → Int), kroneckerProd c1 a b = kroneckerProd c2 a b) →
      ∀ (i : Fin m) (j : Fin n), c1 i j = c2 i j := by
  intro m n c1 c2 h i j
  have hij := h (delta i) (delta j)
  rw [kroneckerProd_delta, kroneckerProd_delta] at hij
  exact hij

private theorem part4_comb_l_mult :
    ∀ (m n : Nat) (lM : Fin m → Int) (lN : Fin n → Int) (lMN : Fin m → Fin n → Int)
      (formM : Fin m → List Int) (formN : Fin n → List Int) (offDiag : Fin m → Fin n → List Int),
      (∀ i : Fin m, lM i = signature (formM i)) →
      (∀ j : Fin n, lN j = signature (formN j)) →
      (∀ (i : Fin m) (j : Fin n),
        lMN i j = signature (tensorForm (formM i) (formN j) ++ (offDiag i j ++ negForm (offDiag i j)))) →
      (∀ (a : Fin m → Int) (b : Fin n → Int),
        kroneckerProd lMN a b = kronecker lM a * kronecker lN b) ∧
      (∀ (i : Fin m) (j : Fin n), lMN i j = crossProd lM lN i j) := by
  intro m n lM lN lMN formM formN offDiag hM hN hMN
  have hpt : ∀ (i : Fin m) (j : Fin n), lMN i j = crossProd lM lN i j := by
    intro i j
    unfold crossProd
    rw [hMN i j, signature_append, signature_hyperbolic, Int.add_zero,
        signature_tensor, ← hM i, ← hN j]
  refine ⟨?_, hpt⟩
  intro a b
  unfold kroneckerProd kronecker
  have h1 :
      sumFin (fun i : Fin m => sumFin (fun j : Fin n => lMN i j * (a i * b j))) =
      sumFin (fun i : Fin m => (lM i * a i) * sumFin (fun j : Fin n => lN j * b j)) := by
    apply sumFin_congr
    intro i
    rw [Int.mul_comm (lM i * a i), ← sumFin_mul_right]
    apply sumFin_congr
    intro j
    rw [hpt i j]
    unfold crossProd
    calc lM i * lN j * (a i * b j)
        = lM i * (lN j * (a i * b j)) := Int.mul_assoc (lM i) (lN j) (a i * b j)
      _ = lM i * (a i * (lN j * b j)) := by
            rw [← Int.mul_assoc (lN j) (a i) (b j), Int.mul_comm (lN j) (a i),
                Int.mul_assoc (a i) (lN j) (b j)]
      _ = (lM i * a i) * (lN j * b j) := (Int.mul_assoc (lM i) (a i) (lN j * b j)).symm
      _ = (lN j * b j) * (lM i * a i) := Int.mul_comm (lM i * a i) (lN j * b j)
  rw [h1, sumFin_mul_right]

end OMA.S_mo_194924

theorem OMA.solution : type_of% @OMA.S_mo_194924.main :=
  ⟨OMA.S_mo_194924.part1_hirzebruch_L,
   OMA.S_mo_194924.part2_signature,
   OMA.S_mo_194924.part3_kronecker_nondeg,
   OMA.S_mo_194924.part4_comb_l_mult⟩
