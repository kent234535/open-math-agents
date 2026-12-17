import OMAStatements.S_mo_255650

namespace OMA.S_mo_255650

private theorem negCurvExcess_add_four_len :
    ∀ xs : List Nat, (∀ d ∈ xs, 4 ≤ d) →
      negCurvExcess xs + 4 * xs.length = listSum xs
  | [], _ => rfl
  | x :: xs, hall => by
    have hx : 4 ≤ x := hall x (List.Mem.head xs)
    have hxs : ∀ d ∈ xs, 4 ≤ d := fun d hd => hall d (List.Mem.tail x hd)
    have ih := negCurvExcess_add_four_len xs hxs
    unfold negCurvExcess
    simp only [List.map_cons, listSum, List.length_cons]
    have h4 : 4 * (xs.length + 1) = 4 + 4 * xs.length := by
      rw [Nat.mul_succ, Nat.add_comm]
    rw [h4]
    have hrearr : (x - 4 + negCurvExcess xs) + (4 + 4 * xs.length) =
                  ((x - 4) + 4) + (negCurvExcess xs + 4 * xs.length) := by
      rw [Nat.add_assoc, ← Nat.add_assoc (negCurvExcess xs) 4 (4 * xs.length),
          Nat.add_comm (negCurvExcess xs) 4, Nat.add_assoc 4 (negCurvExcess xs) (4 * xs.length),
          ← Nat.add_assoc]
    change (x - 4 + negCurvExcess xs) + (4 + 4 * xs.length) = x + listSum xs
    rw [hrearr, Nat.sub_add_cancel hx, ih]

private theorem listSum_ge_length :
    ∀ xs : List Nat, (∀ d ∈ xs, 1 ≤ d) → xs.length ≤ listSum xs
  | [], _ => Nat.le_refl 0
  | x :: xs, hall => by
    have hx : 1 ≤ x := hall x (List.Mem.head xs)
    have hxs : ∀ d ∈ xs, 1 ≤ d := fun d hd => hall d (List.Mem.tail x hd)
    have ih := listSum_ge_length xs hxs
    simp only [List.length_cons, listSum]
    rw [Nat.add_comm xs.length 1]
    exact Nat.add_le_add hx ih

private theorem countGe5_le_negCurvExcess :
    ∀ xs : List Nat, countGe5 xs ≤ negCurvExcess xs
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := countGe5_le_negCurvExcess xs
    unfold negCurvExcess
    simp only [countGe5, List.map_cons, listSum]
    change (if 5 ≤ x then 1 else 0) + countGe5 xs ≤ (x - 4) + negCurvExcess xs
    apply Nat.add_le_add _ ih
    cases Nat.lt_or_ge x 5 with
    | inl hlt =>
      rw [if_neg (Nat.not_le_of_gt hlt)]
      exact Nat.zero_le _
    | inr hge =>
      rw [if_pos hge]
      exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hge)

private theorem countEq4_add_countGe5 :
    ∀ xs : List Nat, (∀ d ∈ xs, 4 ≤ d) →
      countEq4 xs + countGe5 xs = xs.length
  | [], _ => rfl
  | x :: xs, hall => by
    have hx : 4 ≤ x := hall x (List.Mem.head xs)
    have hxs : ∀ d ∈ xs, 4 ≤ d := fun d hd => hall d (List.Mem.tail x hd)
    have ih := countEq4_add_countGe5 xs hxs
    simp only [countEq4, countGe5, List.length_cons]
    have h1 : (if x = 4 then 1 else 0) + (if 5 ≤ x then 1 else 0) = 1 := by
      cases Nat.eq_or_lt_of_le hx with
      | inl heq =>
        have hx4 : x = 4 := heq.symm
        rw [hx4]
        decide
      | inr hlt =>
        have hne : x ≠ 4 := Nat.ne_of_gt hlt
        have hge5 : 5 ≤ x := hlt
        rw [if_neg hne, if_pos hge5]
    have hrearr :
        ((if x = 4 then 1 else 0) + countEq4 xs) + ((if 5 ≤ x then 1 else 0) + countGe5 xs) =
        ((if x = 4 then 1 else 0) + (if 5 ≤ x then 1 else 0)) + (countEq4 xs + countGe5 xs) := by
      rw [Nat.add_assoc, ← Nat.add_assoc (countEq4 xs), Nat.add_comm (countEq4 xs) (if 5 ≤ x then 1 else 0),
          Nat.add_assoc (if 5 ≤ x then 1 else 0), ← Nat.add_assoc]
    rw [hrearr, h1, ih, Nat.add_comm]

private theorem part1_gauss_bonnet (dInt dBd : List Nat) (A eInt : Nat)
    (heuler : (dInt.length + dBd.length) + A = (eInt + dBd.length) + 1)
    (hinc : 4 * A = 2 * eInt + dBd.length)
    (hhand : listSum dInt + listSum dBd = 4 * A)
    (hcat0 : ∀ d ∈ dInt, 4 ≤ d) :
    4 * dInt.length + 2 * dBd.length = 4 * A + 4 ∧
    negCurvExcess dInt + listSum dBd + 4 = 2 * dBd.length := by
  have heuler' : dInt.length + A = eInt + 1 := by
    have h1 : (dInt.length + A) + dBd.length = (eInt + 1) + dBd.length := by
      calc (dInt.length + A) + dBd.length
          = (dInt.length + dBd.length) + A := by
            rw [Nat.add_assoc, Nat.add_comm A dBd.length, ← Nat.add_assoc]
        _ = (eInt + dBd.length) + 1 := heuler
        _ = (eInt + 1) + dBd.length := by
            rw [Nat.add_assoc, Nat.add_comm dBd.length 1, ← Nat.add_assoc]
    exact Nat.add_right_cancel h1
  have h4int : 4 * dInt.length + 2 * dBd.length = 4 * A + 4 := by
    have hmul4 : 4 * (dInt.length + A) = 4 * (eInt + 1) := congrArg (4 * ·) heuler'
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul4
    have h4e : 4 * eInt + 2 * dBd.length = 4 * A + 4 * A := by
      have hmul2 : 2 * (4 * A) = 2 * (2 * eInt + dBd.length) := congrArg (2 * ·) hinc
      rw [Nat.two_mul, Nat.mul_add, ← Nat.mul_assoc] at hmul2
      exact hmul2.symm
    have hcomb : (4 * dInt.length + 2 * dBd.length) + 4 * A = (4 * A + 4) + 4 * A := by
      calc (4 * dInt.length + 2 * dBd.length) + 4 * A
          = (4 * dInt.length + 4 * A) + 2 * dBd.length := by
            rw [Nat.add_assoc, Nat.add_comm (2 * dBd.length) (4 * A), ← Nat.add_assoc]
        _ = (4 * eInt + 4) + 2 * dBd.length := by rw [hmul4]
        _ = (4 * eInt + 2 * dBd.length) + 4 := by
            rw [Nat.add_assoc, Nat.add_comm 4 (2 * dBd.length), ← Nat.add_assoc]
        _ = (4 * A + 4 * A) + 4 := by rw [h4e]
        _ = (4 * A + 4) + 4 * A := Nat.add_right_comm (4 * A) (4 * A) 4
    exact Nat.add_right_cancel hcomb
  have hgb : negCurvExcess dInt + listSum dBd + 4 = 2 * dBd.length := by
    have hsum := negCurvExcess_add_four_len dInt hcat0
    have hcomb : (negCurvExcess dInt + listSum dBd + 4) + 4 * dInt.length =
                 2 * dBd.length + 4 * dInt.length := by
      calc (negCurvExcess dInt + listSum dBd + 4) + 4 * dInt.length
          = (negCurvExcess dInt + 4 * dInt.length) + listSum dBd + 4 := by
            rw [Nat.add_assoc (negCurvExcess dInt) (listSum dBd) 4,
                Nat.add_assoc (negCurvExcess dInt),
                Nat.add_comm (listSum dBd + 4) (4 * dInt.length),
                ← Nat.add_assoc, ← Nat.add_assoc]
        _ = listSum dInt + listSum dBd + 4 := by rw [hsum]
        _ = 4 * A + 4 := by rw [hhand]
        _ = 4 * dInt.length + 2 * dBd.length := h4int.symm
        _ = 2 * dBd.length + 4 * dInt.length := Nat.add_comm _ _
    exact Nat.add_right_cancel hcomb
  exact ⟨h4int, hgb⟩

private theorem part2_curvature_and_flat_density (dInt dBd : List Nat) (A eInt : Nat)
    (heuler : (dInt.length + dBd.length) + A = (eInt + dBd.length) + 1)
    (hinc : 4 * A = 2 * eInt + dBd.length)
    (hhand : listSum dInt + listSum dBd = 4 * A)
    (hcat0 : ∀ d ∈ dInt, 4 ≤ d)
    (hbd1 : ∀ d ∈ dBd, 1 ≤ d) :
    negCurvExcess dInt + 4 ≤ dBd.length ∧
    countGe5 dInt + 4 ≤ dBd.length ∧
    4 * A + 20 ≤ 4 * countEq4 dInt + 6 * dBd.length ∧
    (∀ p q : Nat,
      3 * q ≤ p * dBd.length →
      p * dBd.length * dBd.length < q * A →
      p * dBd.length * dBd.length < 2 * q * countEq4 dInt) := by
  have ⟨h4int, hgb⟩ := part1_gauss_bonnet dInt dBd A eInt heuler hinc hhand hcat0
  have hbd_len : dBd.length ≤ listSum dBd := listSum_ge_length dBd hbd1
  have hexcess : negCurvExcess dInt + 4 ≤ dBd.length := by
    have h1 : (negCurvExcess dInt + 4) + dBd.length ≤ dBd.length + dBd.length := by
      calc (negCurvExcess dInt + 4) + dBd.length
          ≤ (negCurvExcess dInt + 4) + listSum dBd := Nat.add_le_add_left hbd_len _
        _ = negCurvExcess dInt + listSum dBd + 4 := by
            rw [Nat.add_assoc, Nat.add_comm 4 (listSum dBd), ← Nat.add_assoc]
        _ = 2 * dBd.length := hgb
        _ = dBd.length + dBd.length := Nat.two_mul _
    exact Nat.le_of_add_le_add_right h1
  have hge5 : countGe5 dInt + 4 ≤ dBd.length :=
    Nat.le_trans (Nat.add_le_add_right (countGe5_le_negCurvExcess dInt) 4) hexcess
  have hflat : 4 * A + 20 ≤ 4 * countEq4 dInt + 6 * dBd.length := by
    have hpart := countEq4_add_countGe5 dInt hcat0
    have h4part : 4 * countEq4 dInt + 4 * countGe5 dInt = 4 * dInt.length := by
      rw [← Nat.mul_add, hpart]
    have h4ge5 : 4 * countGe5 dInt + 16 ≤ 4 * dBd.length := by
      have h := Nat.mul_le_mul_left 4 hge5
      rw [Nat.mul_add] at h
      exact h
    have h6n : 4 * dBd.length + 2 * dBd.length = 6 * dBd.length := by
      rw [← Nat.add_mul]
    calc 4 * A + 20
        = (4 * A + 4) + 16 := by rw [Nat.add_assoc]
      _ = (4 * dInt.length + 2 * dBd.length) + 16 := by rw [← h4int]
      _ = ((4 * countEq4 dInt + 4 * countGe5 dInt) + 2 * dBd.length) + 16 := by rw [← h4part]
      _ = 4 * countEq4 dInt + ((4 * countGe5 dInt + 16) + 2 * dBd.length) := by
          rw [Nat.add_assoc (4 * countEq4 dInt),
              Nat.add_assoc (4 * countEq4 dInt),
              Nat.add_right_comm (4 * countGe5 dInt) (2 * dBd.length) 16]
      _ ≤ 4 * countEq4 dInt + (4 * dBd.length + 2 * dBd.length) :=
          Nat.add_le_add_left (Nat.add_le_add_right h4ge5 _) _
      _ = 4 * countEq4 dInt + 6 * dBd.length := by rw [h6n]
  refine ⟨hexcess, hge5, hflat, ?_⟩
  intro p q hthresh harea
  have hflat0 : 4 * A ≤ 4 * countEq4 dInt + 6 * dBd.length :=
    Nat.le_trans (Nat.le_add_right (4 * A) 20) hflat
  have hqflat : q * (4 * A) ≤ q * (4 * countEq4 dInt + 6 * dBd.length) :=
    Nat.mul_le_mul_left q hflat0
  have h4area : 4 * (p * dBd.length * dBd.length) < 4 * (q * A) :=
    Nat.mul_lt_mul_of_pos_left harea (by decide)
  have hstep1 : 4 * (p * dBd.length * dBd.length) <
      4 * q * countEq4 dInt + 6 * q * dBd.length := by
    have hL : 4 * (q * A) = q * (4 * A) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 4 q, Nat.mul_assoc]
    have hR : q * (4 * countEq4 dInt + 6 * dBd.length) =
        4 * q * countEq4 dInt + 6 * q * dBd.length := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm q 4,
          ← Nat.mul_assoc, Nat.mul_comm q 6]
    exact Nat.lt_of_lt_of_le (hL ▸ h4area) (hR ▸ hqflat)
  have h6le : 6 * q * dBd.length ≤ 2 * (p * dBd.length * dBd.length) := by
    have h2n := Nat.mul_le_mul_right (2 * dBd.length) hthresh
    have hL : 3 * q * (2 * dBd.length) = 6 * q * dBd.length := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm 3 q 2]
    have hR : p * dBd.length * (2 * dBd.length) = 2 * (p * dBd.length * dBd.length) := by
      rw [Nat.mul_comm (p * dBd.length) (2 * dBd.length),
          Nat.mul_assoc 2 dBd.length (p * dBd.length),
          Nat.mul_comm dBd.length (p * dBd.length)]
    exact hL ▸ hR ▸ h2n
  have hstep2 : 2 * (p * dBd.length * dBd.length) + 2 * (p * dBd.length * dBd.length) <
      4 * q * countEq4 dInt + 2 * (p * dBd.length * dBd.length) := by
    have h42 : 4 * (p * dBd.length * dBd.length) =
        2 * (p * dBd.length * dBd.length) + 2 * (p * dBd.length * dBd.length) := by
      rw [← Nat.add_mul]
    rw [← h42]
    exact Nat.lt_of_lt_of_le hstep1 (Nat.add_le_add_left h6le _)
  have hstep3 : 2 * (p * dBd.length * dBd.length) < 2 * (2 * q * countEq4 dInt) := by
    have h42 : 4 * q * countEq4 dInt = 2 * (2 * q * countEq4 dInt) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [← h42]
    exact Nat.lt_of_add_lt_add_right hstep2
  exact Nat.lt_of_mul_lt_mul_left hstep3

private theorem exists_zero_of_sum_lt_length :
    ∀ blocks : List Nat, listSum blocks < blocks.length → ∃ b ∈ blocks, b = 0
  | [], h => absurd h (Nat.not_lt_zero 0)
  | b :: bs, h => by
    cases b with
    | zero => exact ⟨0, List.Mem.head bs, rfl⟩
    | succ b' =>
      simp only [listSum, List.length_cons] at h
      have hlt : listSum bs < bs.length := by
        have h1 : (b' + 1) + listSum bs = (b' + listSum bs) + 1 := by
          rw [Nat.add_assoc, Nat.add_comm 1 (listSum bs), ← Nat.add_assoc]
        rw [h1] at h
        have h2 : b' + listSum bs < bs.length := Nat.lt_of_succ_lt_succ h
        exact Nat.lt_of_le_of_lt (Nat.le_add_left (listSum bs) b') h2
      obtain ⟨x, hx, hx0⟩ := exists_zero_of_sum_lt_length bs hlt
      exact ⟨x, List.Mem.tail (b' + 1) hx, hx0⟩

private theorem part3_flat_subdisc_pigeonhole :
    (∀ blocks : List Nat, listSum blocks < blocks.length → ∃ b ∈ blocks, b = 0) ∧
    (∀ (dInt dBd blocks : List Nat) (A eInt : Nat),
      (dInt.length + dBd.length) + A = (eInt + dBd.length) + 1 →
      4 * A = 2 * eInt + dBd.length →
      listSum dInt + listSum dBd = 4 * A →
      (∀ d ∈ dInt, 4 ≤ d) →
      (∀ d ∈ dBd, 1 ≤ d) →
      listSum blocks ≤ countGe5 dInt →
      dBd.length ≤ blocks.length + 3 →
      ∃ b ∈ blocks, b = 0) := by
  refine ⟨exists_zero_of_sum_lt_length, ?_⟩
  intro dInt dBd blocks A eInt heuler hinc hhand hcat0 hbd1 hsum hblen
  have hge5 := (part2_curvature_and_flat_density dInt dBd A eInt heuler hinc hhand hcat0 hbd1).2.1
  have hlt : listSum blocks < blocks.length := by
    have h1 : listSum blocks + 4 ≤ blocks.length + 3 :=
      Nat.le_trans (Nat.add_le_add_right hsum 4) (Nat.le_trans hge5 hblen)
    have h2 : (listSum blocks + 1) + 3 ≤ blocks.length + 3 := by
      rw [Nat.add_assoc]
      exact h1
    exact Nat.le_of_add_le_add_right h2
  exact exists_zero_of_sum_lt_length blocks hlt

private theorem part4_quadratic_flat_subdisc (blocks : List Nat) (A n p q k s r : Nat)
    (hlen : blocks.length = k)
    (hdef : listSum blocks < k)
    (hpart : A ≤ k * s + r)
    (hrem : r ≤ k)
    (harea : p * n * n < q * A)
    (hthresh : 2 * q * k ≤ p * n * n) :
    (∃ b ∈ blocks, b = 0) ∧ p * n * n < 2 * q * k * s := by
  have hflat : ∃ b ∈ blocks, b = 0 :=
    exists_zero_of_sum_lt_length blocks (hlen.symm ▸ hdef)
  refine ⟨hflat, ?_⟩
  have h2area : 2 * (p * n * n) < 2 * (q * A) :=
    Nat.mul_lt_mul_of_pos_left harea (by decide)
  have hqA : 2 * (q * A) ≤ 2 * q * k * s + 2 * q * k := by
    have h1 : 2 * (q * A) ≤ 2 * (q * (k * s + r)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left q hpart)
    have h2 : 2 * (q * (k * s + r)) = 2 * q * k * s + 2 * q * r := by
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [h2] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * q) hrem) _)
  have hstep : p * n * n + p * n * n < 2 * q * k * s + p * n * n := by
    rw [← Nat.two_mul]
    exact Nat.lt_of_lt_of_le h2area (Nat.le_trans hqA (Nat.add_le_add_left hthresh _))
  exact Nat.lt_of_add_lt_add_right hstep

end OMA.S_mo_255650

theorem OMA.solution : type_of% @OMA.S_mo_255650.main :=
  ⟨OMA.S_mo_255650.part1_gauss_bonnet,
   OMA.S_mo_255650.part2_curvature_and_flat_density,
   OMA.S_mo_255650.part3_flat_subdisc_pigeonhole,
   OMA.S_mo_255650.part4_quadratic_flat_subdisc⟩
