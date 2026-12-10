import OMAStatements.S_mo_428420

namespace OMA.S_mo_428420

section FieldAndGroupHelpers

private theorem ab_add_right_neg (A : AbGrp) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_left_cancel (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_eq_of_sub_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun x => A.add x b) h
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem kf_add_left_cancel (k : KField) {a b c : k.Carrier}
    (h : k.add a b = k.add a c) : b = c := by
  have h1 := congrArg (k.add (k.neg a)) h
  rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
  exact h1

private theorem kf_add_right_neg (k : KField) (a : k.Carrier) :
    k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

private theorem kf_neg_zero (k : KField) : k.neg k.zero = k.zero := by
  have h := k.add_left_neg k.zero
  rw [k.add_zero] at h
  exact h

private theorem kf_eq_of_sub_eq_zero (k : KField) {a b : k.Carrier}
    (h : k.add a (k.neg b) = k.zero) : a = b := by
  have h1 := congrArg (fun x => k.add x b) h
  rw [k.add_assoc, k.add_left_neg, k.add_zero, k.zero_add] at h1
  exact h1

private theorem kf_mul_zero (k : KField) (a : k.Carrier) :
    k.mul a k.zero = k.zero := by
  apply kf_add_left_cancel k (a := k.mul a k.zero)
  rw [← k.left_distrib, k.zero_add, k.add_zero]

private theorem kf_inv_mul_cancel (k : KField) (a : k.Carrier) (ha : a ≠ k.zero) :
    k.mul (k.inv a) a = k.one := by
  rw [k.mul_comm, k.mul_inv_cancel a ha]

private theorem kf_mul_left_eq_zero_imp (k : KField) {a b : k.Carrier}
    (ha : a ≠ k.zero) (h : k.mul a b = k.zero) : b = k.zero := by
  calc b = k.mul k.one b := (k.one_mul b).symm
    _ = k.mul (k.mul (k.inv a) a) b := by rw [kf_inv_mul_cancel k a ha]
    _ = k.mul (k.inv a) (k.mul a b) := k.mul_assoc _ _ _
    _ = k.mul (k.inv a) k.zero := by rw [h]
    _ = k.zero := kf_mul_zero k (k.inv a)

end FieldAndGroupHelpers

section Part1_Z2HomologySplitting

private def homologyProdTo {A0 A1 B0 B1 C0 C1 : AbGrp}
    (dIn0 : AbHom A0 B0) (dIn1 : AbHom A1 B1)
    (dOut0 : AbHom B0 C0) (dOut1 : AbHom B1 C1) :
    Homology (AbHom.prod dIn0 dIn1) (AbHom.prod dOut0 dOut1) →
      Homology dIn0 dOut0 × Homology dIn1 dOut1 :=
  Quot.lift
    (fun x =>
      (Quot.mk _ ⟨x.val.1, congrArg Prod.fst x.property⟩,
       Quot.mk _ ⟨x.val.2, congrArg Prod.snd x.property⟩))
    (fun _ _ ⟨a, ha⟩ =>
      Prod.ext
        (Quot.sound ⟨a.1, congrArg Prod.fst ha⟩)
        (Quot.sound ⟨a.2, congrArg Prod.snd ha⟩))

private def homologyProdInv {A0 A1 B0 B1 C0 C1 : AbGrp}
    (dIn0 : AbHom A0 B0) (dIn1 : AbHom A1 B1)
    (dOut0 : AbHom B0 C0) (dOut1 : AbHom B1 C1)
    (p : Homology dIn0 dOut0 × Homology dIn1 dOut1) :
    Homology (AbHom.prod dIn0 dIn1) (AbHom.prod dOut0 dOut1) :=
  Quot.lift
    (fun x0 =>
      Quot.lift
        (fun x1 => Quot.mk _ ⟨(x0.val, x1.val), Prod.ext x0.property x1.property⟩)
        (fun y1 z1 ⟨a1, ha1⟩ =>
          Quot.sound ⟨(A0.zero, a1),
            Prod.ext (by dsimp only [AbGrp.prod, AbHom.prod]; rw [ab_add_right_neg, dIn0.map_zero]) ha1⟩)
        p.2)
    (fun y0 z0 ⟨a0, ha0⟩ => by
      induction p.2 using Quot.ind with
      | _ x1 =>
        exact Quot.sound ⟨(a0, A1.zero),
          Prod.ext ha0 (by dsimp only [AbGrp.prod, AbHom.prod]; rw [ab_add_right_neg, dIn1.map_zero])⟩)
    p.1

private def homologyProdEquiv {A0 A1 B0 B1 C0 C1 : AbGrp}
    (dIn0 : AbHom A0 B0) (dIn1 : AbHom A1 B1)
    (dOut0 : AbHom B0 C0) (dOut1 : AbHom B1 C1) :
    Homology (AbHom.prod dIn0 dIn1) (AbHom.prod dOut0 dOut1) ≃
      Homology dIn0 dOut0 × Homology dIn1 dOut1 where
  toFun := homologyProdTo dIn0 dIn1 dOut0 dOut1
  invFun := homologyProdInv dIn0 dIn1 dOut0 dOut1
  left_inv q := by
    induction q using Quot.ind with
    | _ x =>
      cases x with
      | mk v hv =>
        cases v with
        | mk b0 b1 => rfl
  right_inv p := by
    cases p with
    | mk q0 q1 =>
      induction q0 using Quot.ind with
      | _ x0 =>
        induction q1 using Quot.ind with
        | _ x1 => rfl

end Part1_Z2HomologySplitting

section Part2_Z2DegreePreservation

private theorem totalZ2Deg_append {ι : Type} (deg : ι → Bool) (xs ys : List ι) :
    totalZ2Deg deg (xs ++ ys) = xor (totalZ2Deg deg xs) (totalZ2Deg deg ys) := by
  induction xs with
  | nil =>
    dsimp only [List.nil_append, totalZ2Deg]
    exact (Bool.false_xor _).symm
  | cons x xs ih =>
    dsimp only [List.cons_append, totalZ2Deg]
    rw [ih, Bool.xor_assoc]

private theorem totalZ2Deg_mul_face {ι : Type} (deg : ι → Bool) (mul : ι → ι → ι)
    (hmul : ∀ a b, deg (mul a b) = xor (deg a) (deg b))
    (pre suf : List ι) (a b : ι) :
    totalZ2Deg deg (pre ++ [mul a b] ++ suf) = totalZ2Deg deg (pre ++ [a, b] ++ suf) := by
  rw [totalZ2Deg_append, totalZ2Deg_append, totalZ2Deg_append, totalZ2Deg_append]
  dsimp only [totalZ2Deg]
  rw [hmul a b, Bool.xor_false, Bool.xor_false]

private theorem totalZ2Deg_cyclic {ι : Type} (deg : ι → Bool) (xs : List ι) (a : ι) :
    totalZ2Deg deg (a :: xs) = totalZ2Deg deg (xs ++ [a]) := by
  rw [totalZ2Deg_append]
  dsimp only [totalZ2Deg]
  rw [Bool.xor_false, Bool.xor_comm]

end Part2_Z2DegreePreservation

section Part3_DualNumbersSignsAndHH

private theorem dualLastFaceSign_super (n : Nat) (hn : 1 ≤ n) :
    dualLastFaceSign 1 n = -1 := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m =>
    dsimp only [dualLastFaceSign, signPow]
    have h1 : m + 1 + 1 * (m + 1 - 1) * 1 = 2 * m + 1 := by
      rw [Nat.one_mul, Nat.mul_one, Nat.add_sub_cancel, Nat.two_mul,
          Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc]
    rw [h1]
    have hmod : (2 * m + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    rw [hmod]
    rfl

private theorem dualCyclicSign_super (n : Nat) :
    dualCyclicSign 1 n = 1 := by
  dsimp only [dualCyclicSign, signPow]
  have h1 : n + 1 * n * 1 = 2 * n := by
    rw [Nat.one_mul, Nat.mul_one, Nat.two_mul]
  rw [h1, Nat.mul_mod_right]
  rfl

private theorem omega_parities (m : Nat) :
    omega1Parity (2 * m) = false ∧ omega2Parity (2 * m) = true ∧
    omega1Parity (2 * m + 1) = true ∧ omega2Parity (2 * m + 1) = false := by
  have he : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
  have ho : (2 * m + 1) % 2 = 1 := by
    rw [Nat.add_mod, he, Nat.zero_add, Nat.mod_mod]
  have he2 : (2 * m + 1 + 1) % 2 = 0 := by
    rw [Nat.add_mod, ho]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [omega1Parity]; rw [he]; rfl
  · dsimp only [omega2Parity]; rw [ho]; rfl
  · dsimp only [omega1Parity]; rw [ho]; rfl
  · dsimp only [omega2Parity]; rw [he2]; rfl

private def dualHHEquiv (k : KField) :
    Homology (dualHHB k) (dualHHB k) ≃ k.Carrier where
  toFun := Quot.lift (fun x => x.val ⟨0, Nat.zero_lt_one⟩) (fun x y ⟨_, ha⟩ => by
    have h0 := congrFun ha ⟨0, Nat.zero_lt_one⟩
    exact kf_eq_of_sub_eq_zero k h0)
  invFun c := Quot.mk _ ⟨fun _ => c, rfl⟩
  left_inv q := by
    induction q using Quot.ind with
    | _ x =>
      cases x with
      | mk f hf =>
        have hEq : (fun _ : Fin 1 => f ⟨0, Nat.zero_lt_one⟩) = f := by
          funext ⟨i, hi⟩
          cases i with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
        exact congrArg (Quot.mk _) (Subtype.ext hEq)
  right_inv _ := rfl

end Part3_DualNumbersSignsAndHH

section Part4_DualNumbersHC

private def hc_even_even_equiv_aux (k : CharZeroField) (m : Nat) :
    HCEvenDegEvenPart k.toKField m ≃ k.Carrier where
  toFun := Quot.lift (fun x => x.val ⟨0, Nat.zero_lt_succ m⟩) (fun x y ⟨a, ha⟩ => by
    have h0 := congrFun ha ⟨0, Nat.zero_lt_succ m⟩
    exact kf_eq_of_sub_eq_zero k.toKField h0)
  invFun c := Quot.mk _ ⟨fun j =>
    match j with
    | ⟨0, _⟩ => c
    | ⟨_ + 1, _⟩ => k.zero, rfl⟩
  left_inv q := by
    induction q using Quot.ind with
    | _ x =>
      cases x with
      | mk f hf =>
        apply Quot.sound
        let a : Fin (m + 1) → k.Carrier := fun r =>
          if h : r.val + 1 < m + 1 then
            k.mul (k.inv (k.ofNat (2 * r.val + 2)))
              (k.neg (f ⟨r.val + 1, h⟩))
          else k.zero
        refine ⟨a, ?_⟩
        funext ⟨j, hj⟩
        cases j with
        | zero =>
          dsimp only [finVecGrp, dualCEvenOddToEven]
          exact kf_add_right_neg k.toKField (f ⟨0, Nat.zero_lt_succ m⟩)
        | succ r =>
          dsimp only [finVecGrp, dualCEvenOddToEven, a]
          have hlt : r + 1 < m + 1 := hj
          rw [dif_pos hlt]
          have hne : k.ofNat (2 * r + 2) ≠ k.zero := k.nat_succ_ne_zero (2 * r + 1)
          rw [k.zero_add, ← k.mul_assoc, k.mul_inv_cancel _ hne, k.one_mul]
  right_inv _ := rfl

private def hc_even_odd_equiv_aux (k : CharZeroField) (m : Nat) :
    HCEvenDegOddPart k.toKField m ≃ k.Carrier where
  toFun := Quot.lift (fun x => x.val ⟨m, Nat.lt_succ_self m⟩) (fun x y ⟨_, ha⟩ => by
    have hm := congrFun ha ⟨m, Nat.lt_succ_self m⟩
    exact kf_eq_of_sub_eq_zero k.toKField hm)
  invFun c := Quot.mk _ ⟨fun j => if j.val = m then c else k.zero, by
    cases m with
    | zero => rfl
    | succ m' =>
      funext r
      dsimp only [dualCOddEvenOut, dualCOddEvenToOdd, finVecGrp]
      have hne : r.val ≠ m' + 1 := Nat.ne_of_lt r.isLt
      rw [if_neg hne]
      exact kf_mul_zero k.toKField _⟩
  left_inv q := by
    induction q using Quot.ind with
    | _ x =>
      cases x with
      | mk g hg =>
        have hEq : (fun j : Fin (m + 1) => if j.val = m then g ⟨m, Nat.lt_succ_self m⟩ else k.zero) = g := by
          funext ⟨j, hj⟩
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
          | inr heq =>
            subst heq
            rw [if_pos rfl]
          | inl hlt =>
            rw [if_neg (Nat.ne_of_lt hlt)]
            cases m with
            | zero => exact False.elim (Nat.not_lt_zero j hlt)
            | succ m' =>
              have hrow := congrFun hg ⟨j, hlt⟩
              dsimp only [dualCOddEvenOut, dualCOddEvenToOdd, finVecGrp] at hrow
              exact (kf_mul_left_eq_zero_imp k.toKField (k.nat_succ_ne_zero (2 * j)) hrow).symm
        exact congrArg (Quot.mk _) (Subtype.ext hEq)
  right_inv c := by
    dsimp only
    rw [if_pos rfl]

private def hc_odd_even_equiv_aux (k : CharZeroField) (m : Nat) :
    HCOddDegEvenPart k.toKField m ≃ k.Carrier where
  toFun := Quot.lift (fun x => x.val ⟨m, Nat.lt_succ_self m⟩) (fun x y ⟨_, ha⟩ => by
    have hm := congrFun ha ⟨m, Nat.lt_succ_self m⟩
    exact kf_eq_of_sub_eq_zero k.toKField hm)
  invFun c := Quot.mk _ ⟨fun j => if j.val = m then c else k.zero, by
    funext ⟨j, hj⟩
    cases j with
    | zero => rfl
    | succ r =>
      dsimp only [dualCEvenOddToEven, finVecGrp]
      have hlt : r < m := Nat.lt_of_succ_lt_succ hj
      rw [if_neg (Nat.ne_of_lt hlt)]
      exact kf_mul_zero k.toKField _⟩
  left_inv q := by
    induction q using Quot.ind with
    | _ x =>
      cases x with
      | mk f hf =>
        have hEq : (fun j : Fin (m + 1) => if j.val = m then f ⟨m, Nat.lt_succ_self m⟩ else k.zero) = f := by
          funext ⟨j, hj⟩
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
          | inr heq =>
            subst heq
            rw [if_pos rfl]
          | inl hlt =>
            rw [if_neg (Nat.ne_of_lt hlt)]
            have hrow := congrFun hf ⟨j + 1, Nat.succ_lt_succ hlt⟩
            dsimp only [dualCEvenOddToEven, finVecGrp] at hrow
            exact (kf_mul_left_eq_zero_imp k.toKField (k.nat_succ_ne_zero (2 * j + 1)) hrow).symm
        exact congrArg (Quot.mk _) (Subtype.ext hEq)
  right_inv c := by
    dsimp only
    rw [if_pos rfl]

private def hc_odd_odd_equiv_aux (k : CharZeroField) (m : Nat) :
    HCOddDegOddPart k.toKField m ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := Quot.mk _ ⟨fun _ => k.zero, rfl⟩
  left_inv q := by
    induction q using Quot.ind with
    | _ x =>
      cases x with
      | mk f hf =>
        apply Quot.sound
        let g : Fin (m + 2) → k.Carrier := fun r =>
          if h : r.val < m + 1 then
            k.mul (k.inv (k.ofNat (2 * r.val + 1))) (k.neg (f ⟨r.val, h⟩))
          else k.zero
        refine ⟨g, ?_⟩
        funext r
        dsimp only [finVecGrp, dualCOddEvenToOdd, g]
        rw [dif_pos r.isLt, k.zero_add, ← k.mul_assoc,
            k.mul_inv_cancel _ (k.nat_succ_ne_zero (2 * r.val)), k.one_mul]
  right_inv u := by
    cases u
    rfl

end Part4_DualNumbersHC

section Part5_NegativeWitnesses

private def f3Inv (a : Fin 3) : Fin 3 :=
  match a with
  | 0 => 0
  | 1 => 1
  | 2 => 2

private abbrev f3Field : KField where
  Carrier := Fin 3
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := f3Inv
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

private def f3Eval1 : HCOddDegOddPart f3Field 1 → Fin 3 :=
  Quot.lift (fun x => x.val ⟨1, by decide⟩) (fun x y ⟨g, hg⟩ => by
    have h1 := congrFun hg ⟨1, by decide⟩
    dsimp only [finVecGrp, dualCOddEvenToOdd] at h1
    have h3 : f3Field.ofNat (2 * 1 + 1) = (0 : Fin 3) := by decide
    rw [h3] at h1
    exact (by decide : ∀ a b c : Fin 3, a + -b = 0 * c → a = b) _ _ _ h1)

private theorem char3_negative_witness :
    ∃ (k3 : KField) (cls0 cls1 : HCOddDegOddPart k3 1),
      k3.ofNat 3 = k3.zero ∧ cls1 ≠ cls0 := by
  let cls0 : HCOddDegOddPart f3Field 1 := Quot.mk _ ⟨fun _ => (0 : Fin 3), rfl⟩
  let cls1 : HCOddDegOddPart f3Field 1 :=
    Quot.mk _ ⟨fun r => if r.val = 1 then (1 : Fin 3) else 0, rfl⟩
  refine ⟨f3Field, cls0, cls1, by decide, ?_⟩
  intro hEq
  have hv : f3Eval1 cls1 = f3Eval1 cls0 := congrArg f3Eval1 hEq
  have h10 : (1 : Fin 3) = (0 : Fin 3) := hv
  exact (by decide : (1 : Fin 3) ≠ (0 : Fin 3)) h10

end Part5_NegativeWitnesses

end OMA.S_mo_428420

open OMA.S_mo_428420 in
theorem OMA.solution : type_of% @OMA.S_mo_428420.main :=
  ⟨fun _ _ _ _ _ _ dIn0 dIn1 dOut0 dOut1 =>
      ⟨homologyProdEquiv dIn0 dIn1 dOut0 dOut1⟩,
   fun _ deg mul hmul =>
      ⟨totalZ2Deg_mul_face deg mul hmul, totalZ2Deg_cyclic deg⟩,
   ⟨dualLastFaceSign_super, dualCyclicSign_super, omega_parities,
    fun k => ⟨dualHHEquiv k⟩⟩,
   fun k m =>
      ⟨⟨hc_even_even_equiv_aux k m⟩,
       ⟨hc_even_odd_equiv_aux k m⟩,
       ⟨hc_odd_even_equiv_aux k m⟩,
       ⟨hc_odd_odd_equiv_aux k m⟩⟩,
   ⟨⟨by decide, by decide⟩, char3_negative_witness⟩⟩
