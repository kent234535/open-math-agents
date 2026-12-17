import OMAStatements.S_mo_431086

namespace OMA.S_mo_431086

private theorem char0_collapse (R : Type) [CommRing R]
    (h2 : ∃ inv2 : R, (2 : R) * inv2 = 1)
    (h3 : ∃ inv3 : R, (3 : R) * inv3 = 1)
    (F : CommFGL3 R) :
    ∃ l2 l3 : R,
      IsIsoToAdditive F 1 l2 l3 ∧
      ∀ l2' l3' : R, IsIsoToAdditive F 1 l2' l3' → l2' = l2 ∧ l3' = l3 := by
  rcases h2 with ⟨inv2, hinv2⟩
  rcases h3 with ⟨inv3, hinv3⟩
  let l2 : R := -(F.a * inv2)
  let l3 : R := (F.a * F.a - F.b) * inv3
  have h2l2 : (2 : R) * l2 = -F.a := by
    calc (2 : R) * -(F.a * inv2)
        = -((2 : R) * (F.a * inv2)) := mul_neg (2 : R) (F.a * inv2)
      _ = -(F.a * ((2 : R) * inv2)) := by rw [mul_left_comm (2 : R) F.a inv2]
      _ = -(F.a * 1) := by rw [hinv2]
      _ = -F.a := by rw [mul_one]
  have h3l3 : (3 : R) * l3 = F.a * F.a - F.b := by
    calc (3 : R) * ((F.a * F.a - F.b) * inv3)
        = (F.a * F.a - F.b) * ((3 : R) * inv3) := mul_left_comm (3 : R) (F.a * F.a - F.b) inv3
      _ = (F.a * F.a - F.b) * 1 := by rw [hinv3]
      _ = F.a * F.a - F.b := mul_one _
  have h2al2 : (2 : R) * F.a * l2 = -(F.a * F.a) := by
    calc (2 : R) * F.a * l2
        = F.a * ((2 : R) * l2) := by rw [mul_comm (2 : R) F.a, mul_assoc]
      _ = F.a * -F.a := by rw [h2l2]
      _ = -(F.a * F.a) := mul_neg F.a F.a
  refine ⟨l2, l3, ⟨⟨1, mul_one 1⟩, ?_, ?_⟩, ?_⟩
  · rw [one_mul, h2l2, add_neg_cancel]
  · rw [one_mul, h2al2, h3l3, sub_eq_add_neg]
    calc F.b + -(F.a * F.a) + (F.a * F.a + -F.b)
        = F.b + (-(F.a * F.a) + F.a * F.a) + -F.b := by
          rw [← add_assoc (F.b + -(F.a * F.a)), add_assoc F.b (-(F.a * F.a)) (F.a * F.a)]
      _ = F.b + -F.b := by rw [neg_add_cancel, add_zero]
      _ = 0 := add_neg_cancel F.b
  · rintro l2' l3' ⟨_, h1', h2'⟩
    have hl2 : l2' = l2 := by
      have hmul : (2 : R) * l2' = -F.a := by
        rw [one_mul] at h1'
        exact eq_neg_of_add_eq_zero_right h1'
      calc l2'
          = 1 * l2' := (one_mul l2').symm
        _ = (2 : R) * inv2 * l2' := by rw [hinv2]
        _ = inv2 * ((2 : R) * l2') := by rw [mul_comm (2 : R) inv2, mul_assoc]
        _ = inv2 * -F.a := by rw [hmul]
        _ = -(inv2 * F.a) := mul_neg inv2 F.a
        _ = -(F.a * inv2) := by rw [mul_comm inv2 F.a]
    refine ⟨hl2, ?_⟩
    rw [hl2, one_mul, h2al2] at h2'
    have hmul3 : (3 : R) * l3' = F.a * F.a - F.b := by
      have hneg := eq_neg_of_add_eq_zero_right h2'
      rw [hneg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
    calc l3'
        = 1 * l3' := (one_mul l3').symm
      _ = (3 : R) * inv3 * l3' := by rw [hinv3]
      _ = inv3 * ((3 : R) * l3') := by rw [mul_comm (3 : R) inv3, mul_assoc]
      _ = inv3 * (F.a * F.a - F.b) := by rw [hmul3]
      _ = (F.a * F.a - F.b) * inv3 := mul_comm inv3 _

private theorem char2_obstruction :
    doubleSeries (multFGL3 F2) ≠ doubleSeries (additiveFGL3 F2) ∧
    ¬ ∃ u l2 l3 : F2, IsIsoToAdditive (multFGL3 F2) u l2 l3 := by
  refine ⟨(fun h => by cases h), ?_⟩
  rintro ⟨u, l2, l3, ⟨v, huv⟩, h1, _⟩
  cases u with
  | z0 => cases v <;> cases huv
  | z1 => cases l2 <;> cases h1

private theorem char3_obstruction :
    tripleSeries cubicF3FGL3 ≠ tripleSeries (additiveFGL3 F3) ∧
    ¬ ∃ u l2 l3 : F3, IsIsoToAdditive cubicF3FGL3 u l2 l3 := by
  refine ⟨(fun h => by cases h), ?_⟩
  rintro ⟨u, l2, l3, ⟨v, huv⟩, _, h2⟩
  cases u with
  | z0 => cases v <;> cases huv
  | z1 => cases l2 <;> cases l3 <;> cases h2
  | z2 => cases l2 <;> cases l3 <;> cases h2

private theorem sub_add_sub_comm {V : Type} [AddCommGroup V] (a b c d : V) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  calc a + b + (-c + -d)
      = a + (b + -c) + -d := by rw [← add_assoc (a + b), add_assoc a b (-c)]
    _ = a + (-c + b) + -d := by rw [add_comm b (-c)]
    _ = (a + -c) + (b + -d) := by rw [← add_assoc a (-c) b, add_assoc (a + -c) b (-d)]

private theorem add_sub_add_right_cancel {V : Type} [AddCommGroup V] (a b s : V) :
    (a + s) - (b + s) = a - b := by
  rw [sub_add_sub_comm, sub_self, add_zero]

private theorem fgl_B_zero_left {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (y : V) :
    F.B 0 y = 0 := by
  have h1 : F.B 0 y = F.B 0 y + F.B 0 y := by
    have h := F.B_add_left 0 0 y
    rw [zero_add] at h
    exact h
  have h2 : F.B 0 y + 0 = F.B 0 y + F.B 0 y := by
    rw [add_zero]
    exact h1
  exact (add_left_cancel h2).symm

private theorem fgl_B_zero_right {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (x : V) :
    F.B x 0 = 0 := by
  have h1 : F.B x 0 = F.B x 0 + F.B x 0 := by
    have h := F.B_add_right x 0 0
    rw [zero_add] at h
    exact h
  have h2 : F.B x 0 + 0 = F.B x 0 + F.B x 0 := by
    rw [add_zero]
    exact h1
  exact (add_left_cancel h2).symm

private theorem fgl_B_neg_left {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (x y : V) :
    F.B (-x) y = -F.B x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← F.B_add_left, neg_add_cancel, fgl_B_zero_left]

private theorem fgl_B_neg_right {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (x y : V) :
    F.B x (-y) = -F.B x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← F.B_add_right, neg_add_cancel, fgl_B_zero_right]

private theorem fgl_B_sub_left {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (x₁ x₂ y : V) :
    F.B (x₁ - x₂) y = F.B x₁ y - F.B x₂ y := by
  rw [sub_eq_add_neg, F.B_add_left, fgl_B_neg_left, ← sub_eq_add_neg]

private theorem fgl_B_sub_right {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (x y₁ y₂ : V) :
    F.B x (y₁ - y₂) = F.B x y₁ - F.B x y₂ := by
  rw [sub_eq_add_neg, F.B_add_right, fgl_B_neg_right, ← sub_eq_add_neg]

private theorem sub_sub_sub_eq {V : Type} [AddCommGroup V] (a b c d : V) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    sub_eq_add_neg, neg_add, neg_add, neg_neg]
  calc a + -b + (-c + d)
      = a + (-b + -c) + d := by rw [← add_assoc (a + -b), add_assoc a (-b) (-c)]
    _ = a + (-c + -b) + d := by rw [add_comm (-b) (-c)]
    _ = (a + -c) + (-b + d) := by rw [← add_assoc a (-c) (-b), add_assoc (a + -c) (-b) d]

private theorem cyclic_sub_cancel {V : Type} [AddCommGroup V] (u v w : V) :
    (u - v) + (v - w) + (w - u) = 0 := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  calc u + -v + (v + -w) + (w + -u)
      = (u + (-v + v) + -w) + (w + -u) := by
        rw [← add_assoc (u + -v) v (-w), add_assoc u (-v) v]
    _ = (u + (-w + w)) + -u := by
        rw [neg_add_cancel, add_zero, ← add_assoc (u + -w) w (-u), add_assoc u (-w) w]
    _ = 0 := by rw [neg_add_cancel, add_zero, add_neg_cancel]

private theorem jacobi_rearrange {V : Type} [AddCommGroup V]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : V) :
    ((a₁ - b₁) - (c₁ - d₁)) + ((a₂ - b₂) - (c₂ - d₂)) + ((a₃ - b₃) - (c₃ - d₃)) =
    ((a₁ - c₂) - (b₁ - d₃)) + ((a₂ - c₃) - (b₂ - d₁)) + ((a₃ - c₁) - (b₃ - d₂)) := by
  have hsplit : ∀ x y z w : V, (x - y) - (z - w) = (x - y) + (w - z) := by
    intro x y z w
    rw [sub_eq_add_neg (x - y), neg_sub]
  have h1 : ∀ p₁ q₁ p₂ q₂ p₃ q₃ : V,
      (p₁ + q₁) + (p₂ + q₂) + (p₃ + q₃) = (p₁ + p₂ + p₃) + (q₁ + q₂ + q₃) := by
    intro p₁ q₁ p₂ q₂ p₃ q₃
    calc (p₁ + q₁) + (p₂ + q₂) + (p₃ + q₃)
        = (p₁ + (q₁ + p₂) + q₂) + (p₃ + q₃) := by
          rw [← add_assoc (p₁ + q₁) p₂ q₂, add_assoc p₁ q₁ p₂]
      _ = ((p₁ + p₂) + (q₁ + q₂)) + (p₃ + q₃) := by
          rw [add_comm q₁ p₂, ← add_assoc p₁ p₂ q₁, add_assoc (p₁ + p₂) q₁ q₂]
      _ = (p₁ + p₂) + ((q₁ + q₂) + p₃) + q₃ := by
          rw [← add_assoc ((p₁ + p₂) + (q₁ + q₂)) p₃ q₃, add_assoc (p₁ + p₂) (q₁ + q₂) p₃]
      _ = (p₁ + p₂ + p₃) + (q₁ + q₂ + q₃) := by
          rw [add_comm (q₁ + q₂) p₃, ← add_assoc (p₁ + p₂) p₃ (q₁ + q₂),
            add_assoc (p₁ + p₂ + p₃) (q₁ + q₂) q₃]
  have hcyc : ∀ x y z w u v : V,
      (x - y) + (z - w) + (u - v) = (u - w) + (x - v) + (z - y) := by
    intro x y z w u v
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, h1, h1]
    congr 1
    · rw [add_comm (x + z) u, ← add_assoc u x z]
    · rw [add_comm (-y) (-w), add_assoc (-w), add_comm (-y) (-v), ← add_assoc]
  rw [hsplit, hsplit, hsplit, h1]
  rw [sub_sub_sub_eq a₁ c₂ b₁ d₃, sub_sub_sub_eq a₂ c₃ b₂ d₁, sub_sub_sub_eq a₃ c₁ b₃ d₂]
  rw [hsplit, hsplit, hsplit, h1]
  congr 1
  exact hcyc d₁ c₁ d₂ c₂ d₃ c₃

private theorem fgl_jacobi {V : Type} [AddCommGroup V] (F : NonCommFGL3 V) (x y z : V) :
    fglBracket F (fglBracket F x y) z +
    fglBracket F (fglBracket F y z) x +
    fglBracket F (fglBracket F z x) y = 0 := by
  have hexp : ∀ u v w : V,
      fglBracket F (fglBracket F u v) w =
      (F.B (F.B u v) w - F.B (F.B v u) w) - (F.B w (F.B u v) - F.B w (F.B v u)) := by
    intro u v w
    unfold fglBracket
    rw [fgl_B_sub_left, fgl_B_sub_right]
  rw [hexp x y z, hexp y z x, hexp z x y, jacobi_rearrange]
  rw [F.assoc_111 x y z, F.assoc_111 y x z, F.assoc_111 y z x,
    F.assoc_111 z y x, F.assoc_111 z x y, F.assoc_111 x z y]
  have hcancel : ∀ u v w : V,
      (F.P12 u v w - F.P21 u v w) - (F.P12 v u w - F.P21 v u w) =
      F.P12 u v w - F.P12 v u w := by
    intro u v w
    rw [F.P21_symm v u w, sub_sub_sub_eq, sub_self, sub_zero]
  rw [hcancel x y z, hcancel y z x, hcancel z x y]
  rw [F.P12_symm y x z, F.P12_symm z y x, F.P12_symm x z y]
  exact cyclic_sub_cancel (F.P12 x y z) (F.P12 y z x) (F.P12 z x y)

private theorem lie_skew {R L : Type} [CommRing R] [AddCommGroup L] [Module R L]
    (A : LieAlg R L) (x y : L) : A.bracket x y = -A.bracket y x := by
  apply eq_neg_of_add_eq_zero_left
  have h := A.alt (x + y)
  rw [A.add_left, A.add_right, A.add_right, A.alt x, A.alt y, zero_add, add_zero] at h
  exact h

private theorem lie_neg_right {R L : Type} [CommRing R] [AddCommGroup L] [Module R L]
    (A : LieAlg R L) (x y : L) : A.bracket x (-y) = -A.bracket x y := by
  have h : -y = (-1 : R) • y := by rw [neg_smul, one_smul]
  rw [h, A.smul_right, neg_smul, one_smul]

private theorem smul_two (R : Type) {L : Type} [CommRing R] [AddCommGroup L] [Module R L] (x : L) :
    (2 : R) • x = x + x := by
  have h2 : (2 : R) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, add_smul, one_smul]

private theorem smul_three (R : Type) {L : Type} [CommRing R] [AddCommGroup L] [Module R L]
    (x : L) : (3 : R) • x = x + x + x := by
  have h3 : (3 : R) = (2 : R) + 1 := by
    rw [← Nat.cast_ofNat (n := 3), ← Nat.cast_ofNat (n := 2)]
    exact Nat.cast_succ 2
  rw [h3, add_smul, smul_two R x, one_smul]

private theorem bch_converse (R L : Type) [CommRing R] [AddCommGroup L] [Module R L]
    (h2 : ∃ inv2 : R, (2 : R) * inv2 = 1)
    (h3 : ∃ inv3 : R, (3 : R) * inv3 = 1)
    (A : LieAlg R L) :
    ∃ F : NonCommFGL3 L,
      (∀ x y, fglBracket F x y = A.bracket x y) ∧
      ((∀ x y, A.bracket x y = 0) →
        (∀ x y, F.B x y = 0) ∧
        (∀ x₁ x₂ y, F.P21 x₁ x₂ y = 0) ∧
        (∀ x y₁ y₂, F.P12 x y₁ y₂ = 0)) := by
  rcases h2 with ⟨inv2, hinv2⟩
  rcases h3 with ⟨inv3, hinv3⟩
  let inv12 : R := inv2 * inv2 * inv3
  let F : NonCommFGL3 L := {
    B := fun x y => inv2 • A.bracket x y
    B_add_left := fun x₁ x₂ y => by rw [A.add_left, smul_add]
    B_add_right := fun x y₁ y₂ => by rw [A.add_right, smul_add]
    P21 := fun x₁ x₂ y =>
      inv12 • (A.bracket x₁ (A.bracket x₂ y) + A.bracket x₂ (A.bracket x₁ y))
    P21_symm := fun x₁ x₂ y => by rw [add_comm]
    P12 := fun x y₁ y₂ =>
      inv12 • (A.bracket y₁ (A.bracket y₂ x) + A.bracket y₂ (A.bracket y₁ x))
    P12_symm := fun x y₁ y₂ => by rw [add_comm]
    assoc_111 := fun x y z => by
      let u : L := A.bracket (A.bracket x y) z - A.bracket x (A.bracket y z)
      have hlhs :
          inv2 • A.bracket (inv2 • A.bracket x y) z -
            inv2 • A.bracket x (inv2 • A.bracket y z) =
          (inv2 * inv2) • u := by
        rw [A.smul_left, A.smul_right, smul_smul, smul_smul, ← smul_sub]
      have hyzx : A.bracket y (A.bracket z x) = u := by
        have hj := A.jacobi x y z
        have h1 : A.bracket (A.bracket y z) x = -A.bracket x (A.bracket y z) :=
          lie_skew A (A.bracket y z) x
        have h2' : A.bracket (A.bracket z x) y = -A.bracket y (A.bracket z x) :=
          lie_skew A (A.bracket z x) y
        rw [h1, h2', ← sub_eq_add_neg, ← sub_eq_add_neg] at hj
        exact (sub_eq_zero.mp hj).symm
      have hzyx : A.bracket z (A.bracket y x) = A.bracket (A.bracket x y) z := by
        rw [lie_skew A y x, lie_neg_right, lie_skew A z (A.bracket x y), neg_neg]
      have hyxz : -A.bracket y (A.bracket x z) = u := by
        rw [lie_skew A x z, lie_neg_right, neg_neg, hyzx]
      have hinner :
          (A.bracket y (A.bracket z x) + A.bracket z (A.bracket y x)) -
            (A.bracket x (A.bracket y z) + A.bracket y (A.bracket x z)) =
          (3 : R) • u := by
        rw [sub_add_sub_comm, hzyx, hyzx]
        have hsub : A.bracket (A.bracket x y) z - A.bracket y (A.bracket x z) =
            A.bracket (A.bracket x y) z + u := by
          rw [sub_eq_add_neg, hyxz]
        have hsub2 : u - A.bracket x (A.bracket y z) + (A.bracket (A.bracket x y) z + u) =
            u + u + u := by
          calc u - A.bracket x (A.bracket y z) + (A.bracket (A.bracket x y) z + u)
              = u + (-A.bracket x (A.bracket y z) + A.bracket (A.bracket x y) z) + u := by
                rw [sub_eq_add_neg, ← add_assoc (u + -A.bracket x (A.bracket y z)),
                  add_assoc u (-A.bracket x (A.bracket y z)) (A.bracket (A.bracket x y) z)]
            _ = u + u + u := by
                rw [add_comm (-A.bracket x (A.bracket y z)) (A.bracket (A.bracket x y) z),
                  ← sub_eq_add_neg]
        rw [hsub, hsub2, smul_three R u]
      rw [hlhs, ← smul_sub, hinner, smul_smul]
      have hcoef : inv12 * (3 : R) = inv2 * inv2 := by
        dsimp [inv12]
        rw [mul_assoc (inv2 * inv2) inv3 (3 : R), mul_comm inv3 (3 : R), hinv3, mul_one]
      rw [hcoef]
  }
  refine ⟨F, ?_, ?_⟩
  · intro x y
    change inv2 • A.bracket x y - inv2 • A.bracket y x = A.bracket x y
    rw [lie_skew A y x, smul_neg, sub_neg_eq_add, ← smul_two R, smul_smul, hinv2, one_smul]
  · intro hab
    refine ⟨fun x y => by change inv2 • A.bracket x y = 0; rw [hab, smul_zero],
      fun x₁ x₂ y => by
        change inv12 • (A.bracket x₁ (A.bracket x₂ y) + A.bracket x₂ (A.bracket x₁ y)) = 0
        rw [hab, hab, add_zero, smul_zero],
      fun x y₁ y₂ => by
        change inv12 • (A.bracket y₁ (A.bracket y₂ x) + A.bracket y₂ (A.bracket y₁ x)) = 0
        rw [hab, hab, add_zero, smul_zero]⟩

end OMA.S_mo_431086

theorem OMA.solution : type_of% @OMA.S_mo_431086.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_431086.char0_collapse
  · exact ⟨OMA.S_mo_431086.char2_obstruction, OMA.S_mo_431086.char3_obstruction⟩
  · intro V _ F
    refine ⟨fun x₁ x₂ y => by
        unfold OMA.S_mo_431086.fglBracket
        rw [F.B_add_left, F.B_add_right, OMA.S_mo_431086.sub_add_sub_comm],
      fun x y₁ y₂ => by
        unfold OMA.S_mo_431086.fglBracket
        rw [F.B_add_right, F.B_add_left, OMA.S_mo_431086.sub_add_sub_comm],
      fun x => sub_self (F.B x x),
      fun x y => by
        unfold OMA.S_mo_431086.fglBracket
        rw [sub_eq_add_neg, sub_eq_add_neg, ← add_assoc, add_assoc (F.B x y),
          neg_add_cancel, add_zero, add_neg_cancel],
      OMA.S_mo_431086.fgl_jacobi F,
      fun G S hS hGB x y => by
        unfold OMA.S_mo_431086.fglBracket
        rw [hGB x y, hGB y x, hS y x, OMA.S_mo_431086.add_sub_add_right_cancel]⟩
  · exact OMA.S_mo_431086.bch_converse
