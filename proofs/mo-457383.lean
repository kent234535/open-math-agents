import OMAStatements.S_mo_457383

namespace OMA.P_mo_457383

open OMA.S_mo_457383

/-! ### Section 1: General quasi-bialgebra gauge transformation laws -/

private lemma hom_mul_inv {A B : Type*} [Ring A] [Ring B] (f : A → B)
    (hmul : ∀ x y, f (x * y) = f x * f y) (hone : f 1 = 1) {x y : A} (hxy : x * y = 1) :
    f x * f y = 1 := by
  rw [← hmul, hxy, hone]

private lemma part1 :
    ∀ (A1 A2 A3 : Type*) [Ring A1] [Ring A2] [Ring A3]
      (Q : QuasiBialgData A1 A2 A3) (F G : GaugeElem A2) (x : A1),
      twistCoprod Q GaugeElem.one x = Q.Delta x ∧
      twistR Q GaugeElem.one = Q.R ∧
      twistPhi Q GaugeElem.one = Q.Phi ∧
      twistCoprod Q (G.mul F) x = G.val * twistCoprod Q F x * G.inv ∧
      twistR Q (G.mul F) = Q.tau G.val * twistR Q F * G.inv ∧
      twistPhi Q (G.mul F) =
        Q.iota23 G.val * (Q.iota23 F.val * Q.DeltaR G.val * Q.iota23 F.inv) *
          twistPhi Q F * (Q.iota12 F.val * Q.DeltaL G.inv * Q.iota12 F.inv) * Q.iota12 G.inv ∧
      (∀ (S : GaugeElem A2), Q.tau S.val = S.val → S.val * Q.R = Q.R * S.val →
        twistR Q (F.mul S) = twistR Q F) := by
  intro A1 A2 A3 _ _ _ Q F G x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [twistCoprod, GaugeElem.one]
  · simp [twistR, GaugeElem.one, Q.tau_one]
  · simp [twistPhi, GaugeElem.one, Q.iota23_one, Q.DeltaR_one, Q.DeltaL_one, Q.iota12_one]
  · simp only [twistCoprod, GaugeElem.mul, mul_assoc]
  · simp only [twistR, GaugeElem.mul, Q.tau_mul, mul_assoc]
  · have h23 : Q.iota23 F.inv * Q.iota23 F.val = 1 :=
      hom_mul_inv Q.iota23 Q.iota23_mul Q.iota23_one F.inv_mul
    have h12 : Q.iota12 F.inv * Q.iota12 F.val = 1 :=
      hom_mul_inv Q.iota12 Q.iota12_mul Q.iota12_one F.inv_mul
    simp only [twistPhi, GaugeElem.mul, Q.iota23_mul, Q.DeltaR_mul, Q.DeltaL_mul, Q.iota12_mul]
    calc
      Q.iota23 G.val * Q.iota23 F.val * (Q.DeltaR G.val * Q.DeltaR F.val) * Q.Phi *
          (Q.DeltaL F.inv * Q.DeltaL G.inv) * (Q.iota12 F.inv * Q.iota12 G.inv)
        = Q.iota23 G.val * Q.iota23 F.val * Q.DeltaR G.val *
            (1 * Q.DeltaR F.val * Q.Phi * Q.DeltaL F.inv) *
            (1 * Q.DeltaL G.inv * Q.iota12 F.inv * Q.iota12 G.inv) := by
            simp only [one_mul, mul_assoc]
      _ = Q.iota23 G.val * Q.iota23 F.val * Q.DeltaR G.val *
            ((Q.iota23 F.inv * Q.iota23 F.val) * Q.DeltaR F.val * Q.Phi * Q.DeltaL F.inv) *
            ((Q.iota12 F.inv * Q.iota12 F.val) * Q.DeltaL G.inv * Q.iota12 F.inv * Q.iota12 G.inv) := by
            rw [h23, h12]
      _ = Q.iota23 G.val * (Q.iota23 F.val * Q.DeltaR G.val * Q.iota23 F.inv) *
            (Q.iota23 F.val * Q.DeltaR F.val * Q.Phi * Q.DeltaL F.inv * Q.iota12 F.inv) *
            (Q.iota12 F.val * Q.DeltaL G.inv * Q.iota12 F.inv) * Q.iota12 G.inv := by
            simp only [mul_assoc]
  · intro S htau hcomm
    simp only [twistR, GaugeElem.mul, Q.tau_mul, htau]
    calc
      Q.tau F.val * S.val * Q.R * (S.inv * F.inv)
        = Q.tau F.val * (S.val * Q.R) * (S.inv * F.inv) := by simp only [mul_assoc]
      _ = Q.tau F.val * (Q.R * S.val) * (S.inv * F.inv) := by rw [hcomm]
      _ = Q.tau F.val * Q.R * ((S.val * S.inv) * F.inv) := by simp only [mul_assoc]
      _ = Q.tau F.val * Q.R * F.inv := by rw [S.mul_inv, one_mul]

/-! ### Section 2: Universal first-order (`mod h^2`) `sl_2` gauge transformation -/

private lemma add_hom_zero {A B : Type*} [Ring A] [Ring B] (f : A → B)
    (hadd : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by rw [← hadd, add_zero, add_zero]
  exact add_left_cancel h

private lemma add_hom_neg {A B : Type*} [Ring A] [Ring B] (f : A → B)
    (hadd : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  have h : f x + f (-x) = 0 := by rw [← hadd, add_neg_cancel, add_hom_zero f hadd]
  exact eq_neg_of_add_eq_zero_right h

private lemma add_hom_sub {A B : Type*} [Ring A] [Ring B] (f : A → B)
    (hadd : ∀ x y, f (x + y) = f x + f y) (x y : A) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hadd, add_hom_neg f hadd]

private lemma half_add_half {k : Type*} [CommRing k] (half : k) (h2 : (2 : k) * half = 1) :
    half + half = 1 := by
  rw [← two_mul, h2]

private lemma sl2_quarter_add_quarter {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    S.sc (S.half * S.half) + S.sc (S.half * S.half) = S.sc S.half := by
  rw [← S.sc_add, ← add_mul, half_add_half S.half S.two_half, one_mul]

private lemma sl2_tau_e2 {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    S.tau S.e2 = S.e1 := by rw [← S.tau_e1, S.tau_invol]

private lemma sl2_tau_f2 {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    S.tau S.f2 = S.f1 := by rw [← S.tau_f1, S.tau_invol]

private lemma sl2_tau_h2 {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    S.tau S.h2 = S.h1 := by rw [← S.tau_h1, S.tau_invol]

private lemma sl2_comm {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2)
    {a b : A2} (ha : a = S.e1 ∨ a = S.f1 ∨ a = S.h1) (hb : b = S.e2 ∨ b = S.f2 ∨ b = S.h2) :
    a * b = b * a :=
  S.comm12 a b ha hb

private lemma sl2_h1e1 {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    S.h1 * S.e1 = S.e1 * S.h1 + S.sc 2 * S.e1 := eq_add_of_sub_eq' S.he1

private lemma sl2_h1f1 {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    S.h1 * S.f1 = S.f1 * S.h1 - S.sc 2 * S.f1 := by
  rw [sub_eq_add_neg]; exact eq_add_of_sub_eq' S.hf1

private lemma sl2_e1f1 {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    S.e1 * S.f1 = S.f1 * S.e1 + S.h1 := eq_add_of_sub_eq' S.ef1

private lemma sl2_h2e2 {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    S.h2 * S.e2 = S.e2 * S.h2 + S.sc 2 * S.e2 := eq_add_of_sub_eq' S.he2

private lemma sl2_h2f2 {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    S.h2 * S.f2 = S.f2 * S.h2 - S.sc 2 * S.f2 := by
  rw [sub_eq_add_neg]; exact eq_add_of_sub_eq' S.hf2

private lemma sl2_e2f2 {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    S.e2 * S.f2 = S.f2 * S.e2 + S.h2 := eq_add_of_sub_eq' S.ef2

private lemma add_cancel_pair {G : Type*} [AddCommGroup G] (a b c : G) :
    a + c + (b + -c) = a + b := by
  calc
    a + c + (b + -c) = a + b + (c + -c) := by ac_rfl
    _ = a + b := by rw [add_neg_cancel, add_zero]

private lemma sl2_comm_h_ef {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    (S.h1 + S.h2) * (S.e1 * S.f2) = (S.e1 * S.f2) * (S.h1 + S.h2) := by
  have he1h2 : S.e1 * S.h2 = S.h2 * S.e1 := sl2_comm S (Or.inl rfl) (Or.inr (Or.inr rfl))
  have hh1f2 : S.h1 * S.f2 = S.f2 * S.h1 := sl2_comm S (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  calc
    (S.h1 + S.h2) * (S.e1 * S.f2)
      = (S.h1 * S.e1) * S.f2 + (S.h2 * S.e1) * S.f2 := by rw [add_mul, mul_assoc, mul_assoc]
    _ = (S.e1 * S.h1 + S.sc 2 * S.e1) * S.f2 + (S.e1 * S.h2) * S.f2 := by rw [sl2_h1e1, ← he1h2]
    _ = S.e1 * (S.h1 * S.f2) + (S.sc 2 * S.e1) * S.f2 + S.e1 * (S.h2 * S.f2) := by
        rw [add_mul, mul_assoc, mul_assoc, mul_assoc]
    _ = S.e1 * (S.f2 * S.h1) + S.sc 2 * (S.e1 * S.f2) +
        S.e1 * (S.f2 * S.h2 - S.sc 2 * S.f2) := by rw [hh1f2, sl2_h2f2, mul_assoc]
    _ = S.e1 * S.f2 * S.h1 + S.sc 2 * (S.e1 * S.f2) +
        (S.e1 * S.f2 * S.h2 + -(S.sc 2 * (S.e1 * S.f2))) := by
        rw [mul_sub, sub_eq_add_neg, mul_assoc, mul_assoc, ← mul_assoc S.e1 (S.sc 2),
            ← S.sc_comm 2 S.e1, mul_assoc]
    _ = S.e1 * S.f2 * S.h1 + S.e1 * S.f2 * S.h2 := add_cancel_pair _ _ _
    _ = (S.e1 * S.f2) * (S.h1 + S.h2) := (mul_add _ _ _).symm

private lemma sl2_comm_h_fe {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    (S.h1 + S.h2) * (S.f1 * S.e2) = (S.f1 * S.e2) * (S.h1 + S.h2) := by
  have hf1h2 : S.f1 * S.h2 = S.h2 * S.f1 := sl2_comm S (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have hh1e2 : S.h1 * S.e2 = S.e2 * S.h1 := sl2_comm S (Or.inr (Or.inr rfl)) (Or.inl rfl)
  calc
    (S.h1 + S.h2) * (S.f1 * S.e2)
      = (S.h1 * S.f1) * S.e2 + (S.h2 * S.f1) * S.e2 := by rw [add_mul, mul_assoc, mul_assoc]
    _ = (S.f1 * S.h1 - S.sc 2 * S.f1) * S.e2 + (S.f1 * S.h2) * S.e2 := by rw [sl2_h1f1, ← hf1h2]
    _ = S.f1 * (S.h1 * S.e2) - (S.sc 2 * S.f1) * S.e2 + S.f1 * (S.h2 * S.e2) := by
        rw [sub_mul, mul_assoc, mul_assoc, mul_assoc]
    _ = S.f1 * (S.e2 * S.h1) - S.sc 2 * (S.f1 * S.e2) +
        S.f1 * (S.e2 * S.h2 + S.sc 2 * S.e2) := by rw [hh1e2, sl2_h2e2, mul_assoc]
    _ = (S.f1 * S.e2 * S.h2 + S.sc 2 * (S.f1 * S.e2)) +
        (S.f1 * S.e2 * S.h1 + -(S.sc 2 * (S.f1 * S.e2))) := by
        rw [mul_add, sub_eq_add_neg, mul_assoc, mul_assoc, ← mul_assoc S.f1 (S.sc 2),
            ← S.sc_comm 2 S.f1, mul_assoc, add_comm]
    _ = S.f1 * S.e2 * S.h2 + S.f1 * S.e2 * S.h1 := add_cancel_pair _ _ _
    _ = (S.f1 * S.e2) * (S.h1 + S.h2) := by rw [add_comm, ← mul_add]

private lemma sl2_comm_e_t {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    (S.e1 + S.e2) * sl2CasimirT S = sl2CasimirT S * (S.e1 + S.e2) := by
  have he1h2 : S.e1 * S.h2 = S.h2 * S.e1 := sl2_comm S (Or.inl rfl) (Or.inr (Or.inr rfl))
  have hh1e2 : S.h1 * S.e2 = S.e2 * S.h1 := sl2_comm S (Or.inr (Or.inr rfl)) (Or.inl rfl)
  have he1e2 : S.e1 * S.e2 = S.e2 * S.e1 := sl2_comm S (Or.inl rfl) (Or.inl rfl)
  have he1f2 : S.e1 * S.f2 = S.f2 * S.e1 := sl2_comm S (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hf1e2 : S.f1 * S.e2 = S.e2 * S.f1 := sl2_comm S (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have h1 : (S.e1 + S.e2) * (S.sc S.half * (S.h1 * S.h2)) =
      S.sc S.half * (S.h1 * S.h2) * (S.e1 + S.e2) + -(S.e1 * S.h2 + S.h1 * S.e2) := by
    have hmul : S.sc S.half * S.sc 2 = 1 := by
      rw [← S.sc_mul, mul_comm, S.two_half, S.sc_one]
    have hsub1 : S.e1 * S.h1 = S.h1 * S.e1 - S.sc 2 * S.e1 := by
      rw [sl2_h1e1, add_sub_cancel_right]
    have hsub2 : S.e2 * S.h2 = S.h2 * S.e2 - S.sc 2 * S.e2 := by
      rw [sl2_h2e2, add_sub_cancel_right]
    calc
      (S.e1 + S.e2) * (S.sc S.half * (S.h1 * S.h2))
        = S.sc S.half * ((S.e1 * S.h1) * S.h2 + S.h1 * (S.e2 * S.h2)) := by
          rw [← mul_assoc, ← S.sc_comm, mul_assoc, add_mul, mul_assoc,
              ← mul_assoc S.e2 S.h1, ← hh1e2, mul_assoc]
      _ = S.sc S.half * ((S.h1 * S.e1 - S.sc 2 * S.e1) * S.h2 +
            S.h1 * (S.h2 * S.e2 - S.sc 2 * S.e2)) := by rw [hsub1, hsub2]
      _ = S.sc S.half * ((S.h1 * S.h2) * S.e1 - S.sc 2 * (S.e1 * S.h2) +
            ((S.h1 * S.h2) * S.e2 - S.sc 2 * (S.h1 * S.e2))) := by
          have hhe : S.h1 * S.e1 * S.h2 = (S.h1 * S.h2) * S.e1 := by
            rw [mul_assoc, he1h2, ← mul_assoc]
          rw [sub_mul, mul_sub S.h1, hhe, mul_assoc (S.sc 2), ← mul_assoc S.h1 (S.sc 2),
              ← S.sc_comm 2 S.h1, mul_assoc (S.sc 2), ← mul_assoc S.h1 S.h2]
      _ = S.sc S.half * (S.h1 * S.h2) * (S.e1 + S.e2) +
            -((S.sc S.half * S.sc 2) * (S.e1 * S.h2) +
              (S.sc S.half * S.sc 2) * (S.h1 * S.e2)) := by
          rw [mul_add, mul_sub, mul_sub, mul_add (S.sc S.half * (S.h1 * S.h2)),
              mul_assoc (S.sc S.half) (S.h1 * S.h2), mul_assoc (S.sc S.half) (S.h1 * S.h2),
              ← mul_assoc (S.sc S.half) (S.sc 2), ← mul_assoc (S.sc S.half) (S.sc 2),
              sub_eq_add_neg, sub_eq_add_neg, neg_add]
          simp only [add_assoc, add_left_comm]
      _ = S.sc S.half * (S.h1 * S.h2) * (S.e1 + S.e2) + -(S.e1 * S.h2 + S.h1 * S.e2) := by
          rw [hmul, one_mul, one_mul]
  have h2 : (S.e1 + S.e2) * (S.e1 * S.f2 + S.f1 * S.e2) =
      (S.e1 * S.f2 + S.f1 * S.e2) * (S.e1 + S.e2) + (S.e1 * S.h2 + S.h1 * S.e2) := by
    have a1 : S.e1 * (S.e1 * S.f2) = S.e1 * S.f2 * S.e1 := by
      calc S.e1 * (S.e1 * S.f2) = S.e1 * (S.f2 * S.e1) := by rw [he1f2]
        _ = S.e1 * S.f2 * S.e1 := (mul_assoc _ _ _).symm
    have a2 : S.f1 * S.e1 * S.e2 = S.f1 * S.e2 * S.e1 := by
      rw [mul_assoc, he1e2, ← mul_assoc]
    calc
      (S.e1 + S.e2) * (S.e1 * S.f2 + S.f1 * S.e2)
        = S.e1 * (S.e1 * S.f2) + (S.e1 * S.f1) * S.e2 +
          (S.e1 * (S.e2 * S.f2) + S.f1 * (S.e2 * S.e2)) := by
          rw [add_mul, mul_add, mul_add]
          rw [← mul_assoc S.e1 S.f1, ← mul_assoc S.e2 S.e1, ← he1e2, mul_assoc S.e1 S.e2,
              ← mul_assoc S.e2 S.f1, ← hf1e2, mul_assoc S.f1 S.e2]
      _ = S.e1 * S.f2 * S.e1 + (S.f1 * S.e1 + S.h1) * S.e2 +
          (S.e1 * (S.f2 * S.e2 + S.h2) + S.f1 * (S.e2 * S.e2)) := by rw [a1, sl2_e1f1, sl2_e2f2]
      _ = (S.e1 * S.f2 * S.e1 + S.f1 * S.e2 * S.e1 +
           (S.e1 * S.f2 * S.e2 + S.f1 * S.e2 * S.e2)) + (S.e1 * S.h2 + S.h1 * S.e2) := by
          rw [add_mul, mul_add, a2, ← mul_assoc S.e1 S.f2, ← mul_assoc S.f1 S.e2]
          simp only [add_assoc, add_comm, add_left_comm]
      _ = (S.e1 * S.f2 + S.f1 * S.e2) * (S.e1 + S.e2) + (S.e1 * S.h2 + S.h1 * S.e2) := by
          rw [mul_add, add_mul, add_mul]
  calc
    (S.e1 + S.e2) * sl2CasimirT S
      = (S.e1 + S.e2) * (S.sc S.half * (S.h1 * S.h2)) +
        (S.e1 + S.e2) * (S.e1 * S.f2 + S.f1 * S.e2) := by
        simp only [sl2CasimirT, add_assoc, mul_add]
    _ = ((S.e1 * S.f2 + S.f1 * S.e2) * (S.e1 + S.e2) + (S.e1 * S.h2 + S.h1 * S.e2)) +
        (S.sc S.half * (S.h1 * S.h2) * (S.e1 + S.e2) + -(S.e1 * S.h2 + S.h1 * S.e2)) := by
        rw [h1, h2, add_comm]
    _ = (S.e1 * S.f2 + S.f1 * S.e2) * (S.e1 + S.e2) +
        S.sc S.half * (S.h1 * S.h2) * (S.e1 + S.e2) := add_cancel_pair _ _ _
    _ = sl2CasimirT S * (S.e1 + S.e2) := by
        simp only [sl2CasimirT, add_assoc, add_mul, add_comm, add_left_comm]

private lemma sl2_comm_f_t {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    (S.f1 + S.f2) * sl2CasimirT S = sl2CasimirT S * (S.f1 + S.f2) := by
  have hf1h2 : S.f1 * S.h2 = S.h2 * S.f1 := sl2_comm S (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have hh1f2 : S.h1 * S.f2 = S.f2 * S.h1 := sl2_comm S (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  have hf1f2 : S.f1 * S.f2 = S.f2 * S.f1 := sl2_comm S (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have he1f2 : S.e1 * S.f2 = S.f2 * S.e1 := sl2_comm S (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hf1e2 : S.f1 * S.e2 = S.e2 * S.f1 := sl2_comm S (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have h1 : (S.f1 + S.f2) * (S.sc S.half * (S.h1 * S.h2)) =
      S.sc S.half * (S.h1 * S.h2) * (S.f1 + S.f2) + (S.f1 * S.h2 + S.h1 * S.f2) := by
    have hmul : S.sc S.half * S.sc 2 = 1 := by
      rw [← S.sc_mul, mul_comm, S.two_half, S.sc_one]
    have hadd1 : S.f1 * S.h1 = S.h1 * S.f1 + S.sc 2 * S.f1 := by
      rw [sl2_h1f1, sub_add_cancel]
    have hadd2 : S.f2 * S.h2 = S.h2 * S.f2 + S.sc 2 * S.f2 := by
      rw [sl2_h2f2, sub_add_cancel]
    calc
      (S.f1 + S.f2) * (S.sc S.half * (S.h1 * S.h2))
        = S.sc S.half * ((S.f1 * S.h1) * S.h2 + S.h1 * (S.f2 * S.h2)) := by
          rw [← mul_assoc, ← S.sc_comm, mul_assoc, add_mul, mul_assoc,
              ← mul_assoc S.f2 S.h1, ← hh1f2, mul_assoc]
      _ = S.sc S.half * ((S.h1 * S.f1 + S.sc 2 * S.f1) * S.h2 +
            S.h1 * (S.h2 * S.f2 + S.sc 2 * S.f2)) := by rw [hadd1, hadd2]
      _ = S.sc S.half * ((S.h1 * S.h2) * S.f1 + S.sc 2 * (S.f1 * S.h2) +
            ((S.h1 * S.h2) * S.f2 + S.sc 2 * (S.h1 * S.f2))) := by
          have hhf : S.h1 * S.f1 * S.h2 = (S.h1 * S.h2) * S.f1 := by
            rw [mul_assoc, hf1h2, ← mul_assoc]
          rw [add_mul, mul_add S.h1, hhf, mul_assoc (S.sc 2), ← mul_assoc S.h1 (S.sc 2),
              ← S.sc_comm 2 S.h1, mul_assoc (S.sc 2), ← mul_assoc S.h1 S.h2]
      _ = S.sc S.half * (S.h1 * S.h2) * (S.f1 + S.f2) +
            ((S.sc S.half * S.sc 2) * (S.f1 * S.h2) +
             (S.sc S.half * S.sc 2) * (S.h1 * S.f2)) := by
          rw [mul_add, mul_add, mul_add, mul_add (S.sc S.half * (S.h1 * S.h2)),
              mul_assoc (S.sc S.half) (S.h1 * S.h2), mul_assoc (S.sc S.half) (S.h1 * S.h2),
              ← mul_assoc (S.sc S.half) (S.sc 2), ← mul_assoc (S.sc S.half) (S.sc 2)]
          simp only [add_assoc, add_left_comm]
      _ = S.sc S.half * (S.h1 * S.h2) * (S.f1 + S.f2) + (S.f1 * S.h2 + S.h1 * S.f2) := by
          rw [hmul, one_mul, one_mul]
  have h2 : (S.f1 + S.f2) * (S.e1 * S.f2 + S.f1 * S.e2) =
      (S.e1 * S.f2 + S.f1 * S.e2) * (S.f1 + S.f2) + -(S.f1 * S.h2 + S.h1 * S.f2) := by
    have hfe1 : S.f1 * S.e1 = S.e1 * S.f1 - S.h1 := by rw [sl2_e1f1, add_sub_cancel_right]
    have hfe2 : S.f2 * S.e2 = S.e2 * S.f2 - S.h2 := by rw [sl2_e2f2, add_sub_cancel_right]
    have a1 : S.e1 * S.f1 * S.f2 = S.e1 * S.f2 * S.f1 := by
      rw [mul_assoc, hf1f2, ← mul_assoc]
    have a2 : S.f1 * (S.f1 * S.e2) = S.f1 * S.e2 * S.f1 := by
      calc S.f1 * (S.f1 * S.e2) = S.f1 * (S.e2 * S.f1) := by rw [hf1e2]
        _ = S.f1 * S.e2 * S.f1 := (mul_assoc _ _ _).symm
    calc
      (S.f1 + S.f2) * (S.e1 * S.f2 + S.f1 * S.e2)
        = (S.f1 * S.e1) * S.f2 + S.f1 * (S.f1 * S.e2) +
          (S.e1 * (S.f2 * S.f2) + S.f1 * (S.f2 * S.e2)) := by
          rw [add_mul, mul_add, mul_add]
          rw [← mul_assoc S.f1 S.e1, ← mul_assoc S.f2 S.e1, ← he1f2, mul_assoc S.e1 S.f2,
              ← mul_assoc S.f2 S.f1, ← hf1f2, mul_assoc S.f1 S.f2]
      _ = (S.e1 * S.f1 - S.h1) * S.f2 + S.f1 * S.e2 * S.f1 +
          (S.e1 * (S.f2 * S.f2) + S.f1 * (S.e2 * S.f2 - S.h2)) := by rw [hfe1, a2, hfe2]
      _ = (S.e1 * S.f2 * S.f1 + S.f1 * S.e2 * S.f1 +
           (S.e1 * S.f2 * S.f2 + S.f1 * S.e2 * S.f2)) + -(S.f1 * S.h2 + S.h1 * S.f2) := by
          rw [sub_mul, mul_sub, a1, ← mul_assoc S.e1 S.f2, ← mul_assoc S.f1 S.e2,
              sub_eq_add_neg, sub_eq_add_neg, neg_add]
          simp only [add_assoc, add_left_comm]; rw [add_comm (-(S.h1 * S.f2))]
      _ = (S.e1 * S.f2 + S.f1 * S.e2) * (S.f1 + S.f2) + -(S.f1 * S.h2 + S.h1 * S.f2) := by
          rw [mul_add, add_mul, add_mul]
  calc
    (S.f1 + S.f2) * sl2CasimirT S
      = (S.f1 + S.f2) * (S.sc S.half * (S.h1 * S.h2)) +
        (S.f1 + S.f2) * (S.e1 * S.f2 + S.f1 * S.e2) := by
        simp only [sl2CasimirT, add_assoc, mul_add]
    _ = (S.sc S.half * (S.h1 * S.h2) * (S.f1 + S.f2) + (S.f1 * S.h2 + S.h1 * S.f2)) +
        ((S.e1 * S.f2 + S.f1 * S.e2) * (S.f1 + S.f2) + -(S.f1 * S.h2 + S.h1 * S.f2)) := by
        rw [h1, h2]
    _ = S.sc S.half * (S.h1 * S.h2) * (S.f1 + S.f2) +
        (S.e1 * S.f2 + S.f1 * S.e2) * (S.f1 + S.f2) := add_cancel_pair _ _ _
    _ = sl2CasimirT S * (S.f1 + S.f2) := by
        simp only [sl2CasimirT, add_assoc, add_mul]

private lemma sl2_tau_canF1 {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) :
    S.tau (sl2CanF1 S) = -sl2CanF1 S := by
  have he1f2 : S.e1 * S.f2 = S.f2 * S.e1 := sl2_comm S (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hf1e2 : S.f1 * S.e2 = S.e2 * S.f1 := sl2_comm S (Or.inr (Or.inl rfl)) (Or.inl rfl)
  simp only [sl2CanF1]
  rw [S.tau_mul, S.tau_sc, add_hom_sub S.tau S.tau_add, S.tau_mul, S.tau_mul,
      S.tau_f1, sl2_tau_e2, S.tau_e1, sl2_tau_f2, ← he1f2, ← hf1e2, ← neg_sub, mul_neg]

private lemma part2 :
    ∀ (k A2 : Type*) [CommRing k] [Ring A2] (S : Sl2Square k A2),
      S.tau (sl2CasimirT S) = sl2CasimirT S ∧
      sl2ClassicalR S + S.tau (sl2ClassicalR S) = sl2CasimirT S ∧
      (S.h1 + S.h2) * sl2CasimirT S = sl2CasimirT S * (S.h1 + S.h2) ∧
      (S.e1 + S.e2) * sl2CasimirT S = sl2CasimirT S * (S.e1 + S.e2) ∧
      (S.f1 + S.f2) * sl2CasimirT S = sl2CasimirT S * (S.f1 + S.f2) ∧
      dualMul (1, sl2CanF1 S) (1, -sl2CanF1 S) = (1, 0) ∧
      dualMul (1, -sl2CanF1 S) (1, sl2CanF1 S) = (1, 0) ∧
      dualMul (1, S.tau (sl2CanF1 S))
        (dualMul (1, S.sc S.half * sl2CasimirT S) (1, -sl2CanF1 S)) =
        (1, sl2ClassicalR S) ∧
      dualMul (1, sl2CanF1 S) (dualMul (S.h1 + S.h2, 0) (1, -sl2CanF1 S)) =
        (S.h1 + S.h2, 0) ∧
      dualMul (1, sl2CanF1 S) (dualMul (S.e1 + S.e2, 0) (1, -sl2CanF1 S)) =
        (S.e1 + S.e2, S.sc (S.half * S.half) * (S.e1 * S.h2 - S.h1 * S.e2)) ∧
      dualMul (1, sl2CanF1 S) (dualMul (S.f1 + S.f2, 0) (1, -sl2CanF1 S)) =
        (S.f1 + S.f2, S.sc (S.half * S.half) * (S.f1 * S.h2 - S.h1 * S.f2)) ∧
      (∀ (f1 : A2),
        dualMul (1, S.tau f1) (dualMul (1, S.sc S.half * sl2CasimirT S) (1, -f1)) =
          (1, sl2ClassicalR S) ↔
        S.tau (f1 - sl2CanF1 S) = f1 - sl2CanF1 S) := by
  intro k A2 _ _ S
  have hh1h2 : S.h1 * S.h2 = S.h2 * S.h1 := sl2_comm S (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
  have he1f2 : S.e1 * S.f2 = S.f2 * S.e1 := sl2_comm S (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hf1e2 : S.f1 * S.e2 = S.e2 * S.f1 := sl2_comm S (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have he1e2 : S.e1 * S.e2 = S.e2 * S.e1 := sl2_comm S (Or.inl rfl) (Or.inl rfl)
  have hf1f2 : S.f1 * S.f2 = S.f2 * S.f1 := sl2_comm S (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have hR_eq : S.sc S.half * sl2CasimirT S + S.tau (sl2CanF1 S) - sl2CanF1 S = sl2ClassicalR S := by
    have hq : S.sc S.half + S.sc S.half = 1 := by
      rw [← S.sc_add, half_add_half S.half S.two_half, S.sc_one]
    have h2f : -(sl2CanF1 S) + -(sl2CanF1 S) =
        S.sc S.half * (S.e1 * S.f2) + -(S.sc S.half * (S.f1 * S.e2)) := by
      simp only [sl2CanF1]
      rw [← neg_add, ← add_mul, sl2_quarter_add_quarter, mul_sub, sub_eq_add_neg, neg_add, neg_neg,
          add_comm]
    rw [sl2_tau_canF1, sub_eq_add_neg, add_assoc, h2f]
    simp only [sl2CasimirT, sl2ClassicalR]
    rw [mul_add, mul_add, ← mul_assoc, ← S.sc_mul]
    calc
      S.sc (S.half * S.half) * (S.h1 * S.h2) + S.sc S.half * (S.e1 * S.f2) +
          S.sc S.half * (S.f1 * S.e2) +
          (S.sc S.half * (S.e1 * S.f2) + -(S.sc S.half * (S.f1 * S.e2)))
        = (S.sc (S.half * S.half) * (S.h1 * S.h2) + S.sc S.half * (S.e1 * S.f2)) +
          S.sc S.half * (S.e1 * S.f2) := add_cancel_pair _ _ _
      _ = S.sc (S.half * S.half) * (S.h1 * S.h2) +
          (S.sc S.half + S.sc S.half) * (S.e1 * S.f2) := by rw [add_assoc, ← add_mul]
      _ = S.sc (S.half * S.half) * (S.h1 * S.h2) + S.e1 * S.f2 := by rw [hq, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tau t = t
    simp only [sl2CasimirT]
    rw [S.tau_add, S.tau_add, S.tau_mul, S.tau_sc, S.tau_mul, S.tau_h1, sl2_tau_h2, ← hh1h2,
        S.tau_mul, S.tau_e1, sl2_tau_f2, ← hf1e2,
        S.tau_mul, S.tau_f1, sl2_tau_e2, ← he1f2]
    ac_rfl
  · -- r + tau r = t
    simp only [sl2ClassicalR, sl2CasimirT]
    rw [S.tau_add, S.tau_mul, S.tau_sc, S.tau_mul, S.tau_h1, sl2_tau_h2, ← hh1h2,
        S.tau_mul, S.tau_e1, sl2_tau_f2, ← hf1e2]
    calc
      S.sc (S.half * S.half) * (S.h1 * S.h2) + S.e1 * S.f2 +
          (S.sc (S.half * S.half) * (S.h1 * S.h2) + S.f1 * S.e2)
        = (S.sc (S.half * S.half) + S.sc (S.half * S.half)) * (S.h1 * S.h2) +
          S.e1 * S.f2 + S.f1 * S.e2 := by rw [add_mul]; ac_rfl
      _ = S.sc S.half * (S.h1 * S.h2) + S.e1 * S.f2 + S.f1 * S.e2 := by
          rw [sl2_quarter_add_quarter]
  · -- [h1 + h2, t] = 0
    have h0 : (S.h1 + S.h2) * (S.sc S.half * (S.h1 * S.h2)) =
        S.sc S.half * (S.h1 * S.h2) * (S.h1 + S.h2) := by
      have c1 : S.h1 * (S.h1 * S.h2) = (S.h1 * S.h2) * S.h1 := by
        rw [mul_assoc, hh1h2, ← mul_assoc]
      have c2 : S.h2 * (S.h1 * S.h2) = (S.h1 * S.h2) * S.h2 := by
        rw [← mul_assoc, ← hh1h2, mul_assoc]
      calc
        (S.h1 + S.h2) * (S.sc S.half * (S.h1 * S.h2))
          = S.sc S.half * (S.h1 * (S.h1 * S.h2) + S.h2 * (S.h1 * S.h2)) := by
            rw [← mul_assoc, ← S.sc_comm, mul_assoc, add_mul]
        _ = S.sc S.half * ((S.h1 * S.h2) * S.h1 + (S.h1 * S.h2) * S.h2) := by rw [c1, c2]
        _ = S.sc S.half * (S.h1 * S.h2) * (S.h1 + S.h2) := by rw [← mul_add, ← mul_assoc]
    simp only [sl2CasimirT]
    rw [mul_add (S.h1 + S.h2), mul_add (S.h1 + S.h2), add_mul _ _ (S.h1 + S.h2), add_mul _ _ (S.h1 + S.h2), h0, sl2_comm_h_ef, sl2_comm_h_fe]
  · exact sl2_comm_e_t S
  · exact sl2_comm_f_t S
  · simp [dualMul]
  · simp [dualMul]
  · -- R_F = R_h mod h^2
    simp only [dualMul, one_mul, mul_one]
    refine Prod.ext rfl ?_
    calc
      -sl2CanF1 S + S.sc S.half * sl2CasimirT S + S.tau (sl2CanF1 S)
        = S.sc S.half * sl2CasimirT S + S.tau (sl2CanF1 S) - sl2CanF1 S := by
          simp only [sub_eq_add_neg, add_assoc, add_comm]
      _ = sl2ClassicalR S := hR_eq
  · -- Delta_F(H) = H1 + H2 mod h^2
    simp only [dualMul, one_mul, mul_one, mul_neg, add_zero]
    refine Prod.ext rfl ?_
    simp only [sl2CanF1]
    rw [← mul_assoc (S.h1 + S.h2), ← S.sc_comm, mul_assoc, mul_sub,
        sl2_comm_h_fe, sl2_comm_h_ef, ← sub_mul, ← mul_assoc, neg_add_cancel]
  · -- Delta_F(E) = (E1 + E2) + (1/4) h (E1 H2 - H1 E2) mod h^2
    simp only [dualMul, one_mul, mul_one, mul_neg, add_zero]
    refine Prod.ext rfl ?_
    simp only [sl2CanF1]
    have hcomm : (S.f1 * S.e2 - S.e1 * S.f2) * (S.e1 + S.e2) -
        (S.e1 + S.e2) * (S.f1 * S.e2 - S.e1 * S.f2) = S.e1 * S.h2 - S.h1 * S.e2 := by
      have h1 : (S.f1 * S.e2) * (S.e1 + S.e2) - (S.e1 + S.e2) * (S.f1 * S.e2) = -(S.h1 * S.e2) := by
        calc
          (S.f1 * S.e2) * (S.e1 + S.e2) - (S.e1 + S.e2) * (S.f1 * S.e2)
            = S.f1 * (S.e2 * S.e1) + S.f1 * (S.e2 * S.e2) -
              ((S.e1 * S.f1) * S.e2 + (S.e2 * S.f1) * S.e2) := by
              rw [mul_add, add_mul]; simp only [mul_assoc]
          _ = (S.f1 * S.e1) * S.e2 + S.f1 * (S.e2 * S.e2) -
              ((S.f1 * S.e1 + S.h1) * S.e2 + S.f1 * (S.e2 * S.e2)) := by
              rw [← he1e2, ← mul_assoc S.f1 S.e1, ← hf1e2, mul_assoc S.f1 S.e2, sl2_e1f1]
          _ = -(S.h1 * S.e2) := by
              rw [add_mul, add_right_comm (S.f1 * S.e1 * S.e2) (S.h1 * S.e2), sub_add_cancel_left]
      have h2 : (S.e1 * S.f2) * (S.e1 + S.e2) - (S.e1 + S.e2) * (S.e1 * S.f2) = -(S.e1 * S.h2) := by
        calc
          (S.e1 * S.f2) * (S.e1 + S.e2) - (S.e1 + S.e2) * (S.e1 * S.f2)
            = S.e1 * (S.f2 * S.e1) + S.e1 * (S.f2 * S.e2) -
              (S.e1 * (S.e1 * S.f2) + (S.e2 * S.e1) * S.f2) := by
              rw [mul_add, add_mul]; simp only [mul_assoc]
          _ = S.e1 * (S.e1 * S.f2) + S.e1 * (S.f2 * S.e2) -
              (S.e1 * (S.e1 * S.f2) + S.e1 * (S.f2 * S.e2 + S.h2)) := by
              rw [← he1f2, ← he1e2, mul_assoc S.e1 S.e2, sl2_e2f2]
          _ = -(S.e1 * S.h2) := by
              rw [mul_add, ← add_assoc, sub_add_cancel_left]
      calc
        (S.f1 * S.e2 - S.e1 * S.f2) * (S.e1 + S.e2) -
            (S.e1 + S.e2) * (S.f1 * S.e2 - S.e1 * S.f2)
          = ((S.f1 * S.e2) * (S.e1 + S.e2) - (S.e1 + S.e2) * (S.f1 * S.e2)) -
            ((S.e1 * S.f2) * (S.e1 + S.e2) - (S.e1 + S.e2) * (S.e1 * S.f2)) := by
            rw [sub_mul, mul_sub]
            simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]
        _ = -(S.h1 * S.e2) - -(S.e1 * S.h2) := by rw [h1, h2]
        _ = S.e1 * S.h2 - S.h1 * S.e2 := by rw [sub_neg_eq_add, add_comm, sub_eq_add_neg]
    calc
      -((S.e1 + S.e2) * (S.sc (S.half * S.half) * (S.f1 * S.e2 - S.e1 * S.f2))) +
          S.sc (S.half * S.half) * (S.f1 * S.e2 - S.e1 * S.f2) * (S.e1 + S.e2)
        = S.sc (S.half * S.half) * ((S.f1 * S.e2 - S.e1 * S.f2) * (S.e1 + S.e2) -
            (S.e1 + S.e2) * (S.f1 * S.e2 - S.e1 * S.f2)) := by
          rw [← mul_assoc (S.e1 + S.e2), ← S.sc_comm, mul_assoc, mul_assoc,
              add_comm, ← sub_eq_add_neg, ← mul_sub]
      _ = S.sc (S.half * S.half) * (S.e1 * S.h2 - S.h1 * S.e2) := by rw [hcomm]
  · -- Delta_F(F) = (F1 + F2) + (1/4) h (F1 H2 - H1 F2) mod h^2
    simp only [dualMul, one_mul, mul_one, mul_neg, add_zero]
    refine Prod.ext rfl ?_
    simp only [sl2CanF1]
    have hcomm : (S.f1 * S.e2 - S.e1 * S.f2) * (S.f1 + S.f2) -
        (S.f1 + S.f2) * (S.f1 * S.e2 - S.e1 * S.f2) = S.f1 * S.h2 - S.h1 * S.f2 := by
      have h1 : (S.f1 * S.e2) * (S.f1 + S.f2) - (S.f1 + S.f2) * (S.f1 * S.e2) = S.f1 * S.h2 := by
        calc
          (S.f1 * S.e2) * (S.f1 + S.f2) - (S.f1 + S.f2) * (S.f1 * S.e2)
            = S.f1 * (S.e2 * S.f1) + S.f1 * (S.e2 * S.f2) -
              (S.f1 * (S.f1 * S.e2) + (S.f2 * S.f1) * S.e2) := by
              rw [mul_add, add_mul]; simp only [mul_assoc]
          _ = S.f1 * (S.f1 * S.e2) + S.f1 * (S.f2 * S.e2 + S.h2) -
              (S.f1 * (S.f1 * S.e2) + S.f1 * (S.f2 * S.e2)) := by
              rw [← hf1e2, sl2_e2f2, ← hf1f2, mul_assoc S.f1 S.f2]
          _ = S.f1 * S.h2 := by
              rw [mul_add, ← add_assoc, add_sub_cancel_left]
      have h2 : (S.e1 * S.f2) * (S.f1 + S.f2) - (S.f1 + S.f2) * (S.e1 * S.f2) = S.h1 * S.f2 := by
        calc
          (S.e1 * S.f2) * (S.f1 + S.f2) - (S.f1 + S.f2) * (S.e1 * S.f2)
            = S.e1 * (S.f2 * S.f1) + S.e1 * (S.f2 * S.f2) -
              ((S.f1 * S.e1) * S.f2 + (S.f2 * S.e1) * S.f2) := by
              rw [mul_add, add_mul]; simp only [mul_assoc]
          _ = (S.f1 * S.e1 + S.h1) * S.f2 + S.e1 * (S.f2 * S.f2) -
              ((S.f1 * S.e1) * S.f2 + S.e1 * (S.f2 * S.f2)) := by
              rw [← hf1f2, ← mul_assoc S.e1 S.f1, sl2_e1f1, ← he1f2, mul_assoc S.e1 S.f2]
          _ = S.h1 * S.f2 := by
              rw [add_mul, add_right_comm (S.f1 * S.e1 * S.f2) (S.h1 * S.f2), add_sub_cancel_left]
      calc
        (S.f1 * S.e2 - S.e1 * S.f2) * (S.f1 + S.f2) -
            (S.f1 + S.f2) * (S.f1 * S.e2 - S.e1 * S.f2)
          = ((S.f1 * S.e2) * (S.f1 + S.f2) - (S.f1 + S.f2) * (S.f1 * S.e2)) -
            ((S.e1 * S.f2) * (S.f1 + S.f2) - (S.f1 + S.f2) * (S.e1 * S.f2)) := by
            rw [sub_mul, mul_sub]
            simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]
        _ = S.f1 * S.h2 - S.h1 * S.f2 := by rw [h1, h2]
    calc
      -((S.f1 + S.f2) * (S.sc (S.half * S.half) * (S.f1 * S.e2 - S.e1 * S.f2))) +
          S.sc (S.half * S.half) * (S.f1 * S.e2 - S.e1 * S.f2) * (S.f1 + S.f2)
        = S.sc (S.half * S.half) * ((S.f1 * S.e2 - S.e1 * S.f2) * (S.f1 + S.f2) -
            (S.f1 + S.f2) * (S.f1 * S.e2 - S.e1 * S.f2)) := by
          rw [← mul_assoc (S.f1 + S.f2), ← S.sc_comm, mul_assoc, mul_assoc,
              add_comm, ← sub_eq_add_neg, ← mul_sub]
      _ = S.sc (S.half * S.half) * (S.f1 * S.h2 - S.h1 * S.f2) := by rw [hcomm]
  · -- Classification of first-order gauge transformations up to symmetric 2-tensors
    intro f1
    simp only [dualMul, one_mul, mul_one, Prod.mk.injEq, true_and]
    rw [add_hom_sub S.tau S.tau_add]
    constructor
    · intro h
      have h1 : S.sc S.half * sl2CasimirT S + (S.tau f1 - f1) =
          S.sc S.half * sl2CasimirT S + (S.tau (sl2CanF1 S) - sl2CanF1 S) := by
        rw [← add_sub_assoc (S.sc S.half * sl2CasimirT S) (S.tau (sl2CanF1 S)), hR_eq, ← h]; simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
      have h2 : S.tau f1 - f1 = S.tau (sl2CanF1 S) - sl2CanF1 S := add_left_cancel h1
      calc
        S.tau f1 - S.tau (sl2CanF1 S)
          = (S.tau f1 - f1) + f1 - S.tau (sl2CanF1 S) := by rw [sub_add_cancel]
        _ = (S.tau (sl2CanF1 S) - sl2CanF1 S) + f1 - S.tau (sl2CanF1 S) := by rw [h2]
        _ = (f1 + -sl2CanF1 S) + S.tau (sl2CanF1 S) + -S.tau (sl2CanF1 S) := by
            simp only [sub_eq_add_neg]; ac_rfl
        _ = f1 - sl2CanF1 S := by rw [add_neg_cancel_right, ← sub_eq_add_neg]
    · intro h
      have h1 : S.tau f1 - f1 = S.tau (sl2CanF1 S) - sl2CanF1 S := by
        calc
          S.tau f1 - f1 = (S.tau f1 - S.tau (sl2CanF1 S)) + S.tau (sl2CanF1 S) - f1 := by
            rw [sub_add_cancel]
          _ = (f1 - sl2CanF1 S) + S.tau (sl2CanF1 S) - f1 := by rw [h]
          _ = (S.tau (sl2CanF1 S) + -sl2CanF1 S) + f1 + -f1 := by
              simp only [sub_eq_add_neg]; ac_rfl
          _ = S.tau (sl2CanF1 S) - sl2CanF1 S := by rw [add_neg_cancel_right, ← sub_eq_add_neg]
      calc
        -f1 + S.sc S.half * sl2CasimirT S + S.tau f1
          = S.sc S.half * sl2CasimirT S + (S.tau f1 - f1) := by simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
        _ = S.sc S.half * sl2CasimirT S + (S.tau (sl2CanF1 S) - sl2CanF1 S) := by rw [h1]
        _ = S.sc S.half * sl2CasimirT S + S.tau (sl2CanF1 S) - sl2CanF1 S := by rw [add_sub_assoc]
        _ = sl2ClassicalR S := hR_eq

/-! ### Section 3: Universal second-order (`mod h^3`) associator equation -/

private lemma part3 :
    ∀ (A1 A2 A3 : Type*) [Ring A1] [Ring A2] [Ring A3]
      (Q : QuasiBialgData A1 A2 A3) (f1 f2 : A2) (phi2 : A3),
      dHoch Q f1 = 0 →
      let F3 : A2 × A2 × A2 := (1, f1, f2)
      let F3inv : A2 × A2 × A2 := (1, -f1, f1 * f1 - f2)
      let PhiF : A3 × A3 × A3 :=
        trunc3Mul (mapTrunc3 Q.iota23 F3)
          (trunc3Mul (mapTrunc3 Q.DeltaR F3)
            (trunc3Mul (1, 0, phi2)
              (trunc3Mul (mapTrunc3 Q.DeltaL F3inv) (mapTrunc3 Q.iota12 F3inv))))
      PhiF = (1, 0, dHoch Q f2 + phi2 + Q.iota23 f1 * Q.DeltaR f1 - Q.iota12 f1 * Q.DeltaL f1) ∧
      (PhiF = (1, 0, 0) ↔
        dHoch Q f2 = -(phi2 + Q.iota23 f1 * Q.DeltaR f1 - Q.iota12 f1 * Q.DeltaL f1)) := by
  intro A1 A2 A3 _ _ _ Q f1 f2 phi2 hd1
  dsimp only
  let a := Q.iota23 f1
  let b := Q.DeltaR f1
  let c := Q.DeltaL f1
  let d := Q.iota12 f1
  let a2 := Q.iota23 f2
  let b2 := Q.DeltaR f2
  let c2 := Q.DeltaL f2
  let d2 := Q.iota12 f2
  have hLneg : Q.DeltaL (-f1) = -c := add_hom_neg Q.DeltaL Q.DeltaL_add f1
  have h12neg : Q.iota12 (-f1) = -d := add_hom_neg Q.iota12 Q.iota12_add f1
  have hL2 : Q.DeltaL (f1 * f1 - f2) = c * c - c2 := by
    rw [add_hom_sub Q.DeltaL Q.DeltaL_add, Q.DeltaL_mul]
  have h122 : Q.iota12 (f1 * f1 - f2) = d * d - d2 := by
    rw [add_hom_sub Q.iota12 Q.iota12_add, Q.iota12_mul]
  have habcd : a + b = c + d := by
    have h0 : a + b - c - d = 0 := hd1
    have h1 : a + b - c = d := sub_eq_zero.mp h0
    have h2 : a + b = d + c := eq_add_of_sub_eq h1
    rw [h2, add_comm]
  have hPhi :
      trunc3Mul (mapTrunc3 Q.iota23 (1, f1, f2))
        (trunc3Mul (mapTrunc3 Q.DeltaR (1, f1, f2))
          (trunc3Mul (1, 0, phi2)
            (trunc3Mul (mapTrunc3 Q.DeltaL (1, -f1, f1 * f1 - f2))
              (mapTrunc3 Q.iota12 (1, -f1, f1 * f1 - f2))))) =
      (1, 0, dHoch Q f2 + phi2 + a * b - d * c) := by
    simp only [mapTrunc3, trunc3Mul, Q.iota23_one, Q.DeltaR_one, Q.DeltaL_one, Q.iota12_one,
      hLneg, h12neg, hL2, h122, one_mul, mul_one, zero_mul, add_zero,
      neg_mul_neg]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · calc
        -d + -c + b + a = a + b - c - d := by simp only [sub_eq_add_neg]; ac_rfl
        _ = 0 := hd1
    · have hstep1 : b * (-d + -c) + a * (-d + -c + b) = -((a + b) * (c + d)) + a * b := by
        calc
          b * (-d + -c) + a * (-d + -c + b)
            = (a + b) * (-d + -c) + a * b := by
              rw [mul_add a (-d + -c) b, ← add_assoc, add_comm (b * (-d + -c)), ← add_mul]
          _ = (a + b) * -(c + d) + a * b := by rw [add_comm (-d), ← neg_add]
          _ = -((a + b) * (c + d)) + a * b := by rw [mul_neg]
      have hstep2 : -((c + d) * (c + d)) + (c * d + c * c + d * d) = -(d * c) := by
        have h : (c + d) * (c + d) = (c * d + c * c + d * d) + d * c := by
          rw [add_mul, mul_add, mul_add]; ac_rfl
        rw [h, neg_add, add_comm (-(c * d + c * c + d * d)), add_assoc, neg_add_cancel, add_zero]
      have hquad :
          b * (-d + -c) + a * (-d + -c + b) + (c * d + (c * c + -c2) + (d * d + -d2)) =
          a * b - d * c - c2 - d2 := by
        rw [hstep1, habcd]
        calc
          -((c + d) * (c + d)) + a * b + (c * d + (c * c + -c2) + (d * d + -d2))
            = (-((c + d) * (c + d)) + (c * d + c * c + d * d)) + (a * b + -c2 + -d2) := by ac_rfl
          _ = -(d * c) + (a * b + -c2 + -d2) := by rw [hstep2]
          _ = a * b - d * c - c2 - d2 := by simp only [sub_eq_add_neg]; ac_rfl
      calc
        d * d - d2 + c * d + (c * c - c2) + phi2 + b * (-d + -c) + b2 +
            a * (-d + -c + b) + a2
          = (b * (-d + -c) + a * (-d + -c + b) + (c * d + (c * c + -c2) + (d * d + -d2))) +
            a2 + b2 + phi2 := by simp only [sub_eq_add_neg]; ac_rfl
        _ = (a * b - d * c - c2 - d2) + a2 + b2 + phi2 := by rw [hquad]
        _ = dHoch Q f2 + phi2 + a * b - d * c := by simp only [dHoch, a2, b2, c2, d2, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  refine ⟨hPhi, ?_⟩
  rw [hPhi]
  simp only [Prod.mk.injEq, true_and]
  constructor
  · intro h
    have h' : dHoch Q f2 + (phi2 + a * b - d * c) = 0 := by
      rw [← h]; simp only [sub_eq_add_neg]; ac_rfl
    exact eq_neg_of_add_eq_zero_left h'
  · intro h
    calc
      dHoch Q f2 + phi2 + a * b - d * c
        = dHoch Q f2 + (phi2 + a * b - d * c) := by simp only [sub_eq_add_neg]; ac_rfl
      _ = 0 := by rw [h, neg_add_cancel]

/-! ### Section 4: All-orders explicit matrix gauge transformation on `V_1 tensor V_1` -/

private lemma mat4_ext {R : Type*} {A B : Mat4 R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h03 : A 0 3 = B 0 3)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h13 : A 1 3 = B 1 3)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) (h23 : A 2 3 = B 2 3)
    (h30 : A 3 0 = B 3 0) (h31 : A 3 1 = B 3 1) (h32 : A 3 2 = B 3 2) (h33 : A 3 3 = B 3 3) :
    A = B := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨0, _⟩, ⟨2, _⟩ => exact h02
  | ⟨0, _⟩, ⟨3, _⟩ => exact h03
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact h11
  | ⟨1, _⟩, ⟨2, _⟩ => exact h12
  | ⟨1, _⟩, ⟨3, _⟩ => exact h13
  | ⟨2, _⟩, ⟨0, _⟩ => exact h20
  | ⟨2, _⟩, ⟨1, _⟩ => exact h21
  | ⟨2, _⟩, ⟨2, _⟩ => exact h22
  | ⟨2, _⟩, ⟨3, _⟩ => exact h23
  | ⟨3, _⟩, ⟨0, _⟩ => exact h30
  | ⟨3, _⟩, ⟨1, _⟩ => exact h31
  | ⟨3, _⟩, ⟨2, _⟩ => exact h32
  | ⟨3, _⟩, ⟨3, _⟩ => exact h33

private lemma comm_half_add_half {R : Type*} [CommRing R] {half : R} (h2 : (2 : R) * half = 1)
    (x : R) : half * x + half * x = x := by
  rw [← add_mul, half_add_half half h2, one_mul]

private lemma comm_half_pair_add {R : Type*} [CommRing R] {half : R} (h2 : (2 : R) * half = 1)
    (a b : R) : half * (a + b) + half * (a - b) = a := by
  calc
    half * (a + b) + half * (a - b)
      = (half * a + half * b) + (half * a + -(half * b)) := by
        rw [mul_add, mul_sub, sub_eq_add_neg]
    _ = half * a + half * a := add_cancel_pair _ _ _
    _ = a := comm_half_add_half h2 a

private lemma comm_half_pair_sub {R : Type*} [CommRing R] {half : R} (h2 : (2 : R) * half = 1)
    (a b : R) : half * (a - b) + half * (a + b) = a := by
  rw [add_comm]; exact comm_half_pair_add h2 a b

private lemma comm_half_prod_add {R : Type*} [CommRing R] {half : R} (h2 : (2 : R) * half = 1)
    (a b c d : R) :
    half * (a + b) * (half * (c + d)) + half * (a - b) * (half * (c - d)) =
    half * (a * c + b * d) := by
  have hexp : (a + b) * (c + d) + (a - b) * (c - d) = (a * c + a * c) + (b * d + b * d) := by
    have h1 : (a + b) * (c + d) = (a * c + b * d) + (a * d + b * c) := by
      rw [add_mul, mul_add, mul_add]; ac_rfl
    have h2' : (a - b) * (c - d) = (a * c + b * d) + -(a * d + b * c) := by
      rw [sub_mul, mul_sub, mul_sub]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]
    rw [h1, h2', add_cancel_pair]
    simp only [add_assoc, add_comm, add_left_comm]
  calc
    half * (a + b) * (half * (c + d)) + half * (a - b) * (half * (c - d))
      = half * (half * ((a + b) * (c + d))) + half * (half * ((a - b) * (c - d))) := by
        congr 1 <;> simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = half * (half * ((a + b) * (c + d) + (a - b) * (c - d))) := by
        rw [← mul_add, ← mul_add]
    _ = half * ((half * (a * c) + half * (a * c)) + (half * (b * d) + half * (b * d))) := by
        rw [hexp, mul_add half (a * c + a * c), mul_add half (a * c), mul_add half (b * d)]
    _ = half * (a * c + b * d) := by rw [comm_half_add_half h2, comm_half_add_half h2]

private lemma comm_half_prod_sub {R : Type*} [CommRing R] {half : R} (h2 : (2 : R) * half = 1)
    (a b c d : R) :
    half * (a + b) * (half * (c - d)) + half * (a - b) * (half * (c + d)) =
    half * (a * c - b * d) := by
  have h := comm_half_prod_add h2 a b c (-d)
  simp only [← sub_eq_add_neg, sub_neg_eq_add, mul_neg] at h
  exact h

private lemma comm_cancel_two {R : Type*} [CommRing R] {half : R} (h2 : (2 : R) * half = 1)
    {x : R} (hx : (2 : R) * x = 0) : x = 0 := by
  calc
    x = 1 * x := (one_mul x).symm
    _ = half * (2 * x) := by rw [← mul_assoc, mul_comm half 2, h2]
    _ = 0 := by rw [hx, mul_zero]

private lemma mat4_r_intertwine {R : Type*} [CommRing R] (half s si lam : R)
    (h2 : (2 : R) * half = 1) (hs : s * si = 1) :
    mat4Mul (mat4Mul flip4 (mat4Mul (gauge4 half s si lam) flip4)) (rKZ4 half s si) =
      mat4Mul (rQ4 s si) (gauge4 half s si lam) := by
  have hsi : si * s = 1 := by rw [mul_comm, hs]
  have hsi3s : si * si * si * s = si * si := by rw [mul_assoc, mul_assoc, hsi, mul_one]
  have hssi3 : s * (si * si * si) = si * si := by rw [← mul_assoc, ← mul_assoc, hs, one_mul]
  refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mat4Mul, flip4, gauge4, rKZ4, rQ4, zero_mul, mul_zero, zero_add, add_zero,
    one_mul, mul_one]
  · -- (1, 1)
    rw [comm_half_prod_add h2]
    calc
      half * (s * s + lam * si * (si * si * si))
        = half * ((s * s + lam * si * (si * si * si)) + (si * si + lam) + -(si * si + lam)) := by
          rw [add_neg_cancel_right]
      _ = half * (si * (si + lam * s) + (s - si * si * si) * (s - lam * si)) := by
          congr 1
          rw [mul_add, sub_mul, mul_sub, mul_sub]
          have t1 : si * (lam * s) = lam := by rw [← mul_assoc, mul_comm si lam, mul_assoc, hsi, mul_one]
          have t2 : s * (lam * si) = lam := by rw [← mul_assoc, mul_comm s lam, mul_assoc, hs, mul_one]
          have t3 : si * si * si * (lam * si) = lam * si * (si * si * si) := by ac_rfl
          rw [t1, t2, hsi3s, t3]
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]
      _ = si * (half * (si + lam * s)) + (s - si * si * si) * (half * (s - lam * si)) := by
          rw [mul_add]; congr 1 <;> ac_rfl
  · -- (1, 2)
    rw [comm_half_prod_sub h2]
    calc
      half * (s * s - lam * si * (si * si * si))
        = half * ((s * s + -(lam * si * (si * si * si))) + (si * si + -lam) + -(si * si + -lam)) := by
          rw [add_neg_cancel_right, sub_eq_add_neg]
      _ = half * (si * (si - lam * s) + (s - si * si * si) * (s + lam * si)) := by
          congr 1
          rw [mul_sub, sub_mul, mul_add, mul_add]
          have t1 : si * (lam * s) = lam := by rw [← mul_assoc, mul_comm si lam, mul_assoc, hsi, mul_one]
          have t2 : s * (lam * si) = lam := by rw [← mul_assoc, mul_comm s lam, mul_assoc, hs, mul_one]
          have t3 : si * si * si * (lam * si) = lam * si * (si * si * si) := by ac_rfl
          rw [t1, t2, hsi3s, t3]
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]
      _ = si * (half * (si - lam * s)) + (s - si * si * si) * (half * (s + lam * si)) := by
          rw [mul_add]; congr 1 <;> ac_rfl
  · -- (2, 1)
    have t1 : lam * s * (si * si * si) = si * (lam * si) := by
      calc
        lam * s * (si * si * si) = lam * (s * (si * si * si)) := by rw [mul_assoc]
        _ = lam * (si * si) := by rw [hssi3]
        _ = si * (lam * si) := by simp only [mul_comm, mul_left_comm]
    rw [add_comm, comm_half_prod_sub h2, t1, ← mul_sub si, mul_left_comm half si]
  · -- (2, 2)
    have t1 : lam * s * (si * si * si) = si * (lam * si) := by
      calc
        lam * s * (si * si * si) = lam * (s * (si * si * si)) := by rw [mul_assoc]
        _ = lam * (si * si) := by rw [hssi3]
        _ = si * (lam * si) := by simp only [mul_comm, mul_left_comm]
    rw [add_comm, comm_half_prod_add h2, t1, ← mul_add si, mul_left_comm half si]
  · rw [mul_comm]

private lemma mat4_coprod_intertwine {R : Type*} [CommRing R] (half s si lam : R)
    (h2 : (2 : R) * half = 1) (hs : s * si = 1) :
    mat4Mul (gauge4 half s si lam) d0H = mat4Mul d0H (gauge4 half s si lam) ∧
    mat4Mul (gauge4 half s si lam) (mat4Scale (gamma4 half s si) d0E) =
      mat4Mul (dqE s si) (gauge4 half s si lam) ∧
    mat4Mul (gauge4 half s si lam) d0F = mat4Mul (dqF s si) (gauge4 half s si lam) := by
  have hsi : si * s = 1 := by rw [mul_comm, hs]
  have hgam_eq1 :
      si * (half * (si + lam * s)) + s * (half * (s - lam * si)) = gamma4 half s si := by
    have t1 : si * (lam * s) = lam := by rw [← mul_assoc, mul_comm si lam, mul_assoc, hsi, mul_one]
    have t2 : s * (lam * si) = lam := by rw [← mul_assoc, mul_comm s lam, mul_assoc, hs, mul_one]
    calc
      si * (half * (si + lam * s)) + s * (half * (s - lam * si))
        = half * ((si * si + lam) + (s * s + -lam)) := by
          rw [mul_left_comm si half, mul_left_comm s half, ← mul_add, mul_add si, mul_sub s, t1, t2,
              sub_eq_add_neg]
      _ = half * (si * si + s * s) := by rw [add_cancel_pair]
      _ = gamma4 half s si := by rw [add_comm, gamma4]
  have hgam_eq2 :
      si * (half * (si - lam * s)) + s * (half * (s + lam * si)) = gamma4 half s si := by
    have t1 : si * (lam * s) = lam := by rw [← mul_assoc, mul_comm si lam, mul_assoc, hsi, mul_one]
    have t2 : s * (lam * si) = lam := by rw [← mul_assoc, mul_comm s lam, mul_assoc, hs, mul_one]
    calc
      si * (half * (si - lam * s)) + s * (half * (s + lam * si))
        = half * ((s * s + lam) + (si * si + -lam)) := by
          rw [mul_left_comm si half, mul_left_comm s half, ← mul_add, mul_sub si, mul_add s, t1, t2,
              sub_eq_add_neg, add_comm]
      _ = half * (s * s + si * si) := by rw [add_cancel_pair]
      _ = gamma4 half s si := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [mat4Mul, gauge4, d0H, zero_mul, mul_zero, zero_add, add_zero,
      one_mul, mul_one]
    rw [mul_comm]
  · refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [mat4Mul, gauge4, mat4Scale, d0E, dqE, zero_mul, mul_zero,
      zero_add, add_zero, one_mul, mul_one]
    · exact hgam_eq1.symm
    · exact hgam_eq2.symm
    · rw [← add_mul, comm_half_pair_add h2]
    · rw [← add_mul, comm_half_pair_sub h2]
  · refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [mat4Mul, gauge4, d0F, dqF, zero_mul, mul_zero, zero_add, add_zero,
      mul_one]
    · exact comm_half_pair_add h2 si (lam * s)
    · exact comm_half_pair_sub h2 s (lam * si)
    · exact hgam_eq1.symm
    · exact hgam_eq2.symm

private lemma mat4_gauge_inv {R : Type*} [CommRing R] (half s si lam li gi : R)
    (h2 : (2 : R) * half = 1) (hlam : lam * li = 1)
    (hgam : gamma4 half s si * gi = 1) :
    mat4Mul (gauge4 half s si lam) (gauge4Inv half s si lam li gi) = mat4Id ∧
    mat4Mul (gauge4Inv half s si lam li gi) (gauge4 half s si lam) = mat4Id := by
  have hdet :
      half * (si + lam * s) * (half * (s + lam * si)) +
      half * (si - lam * s) * (half * (lam * si - s)) =
      lam * gamma4 half s si := by
    have h := comm_half_prod_add h2 si (lam * s) (lam * si) s
    have h1 : lam * si + s = s + lam * si := add_comm _ _
    rw [h1] at h
    rw [h]
    simp only [gamma4]
    rw [mul_add half, mul_add half, mul_add lam, add_comm]
    congr 1 <;> simp only [mul_comm, mul_left_comm]
  have hdet2 :
      half * (s - lam * si) * (half * (lam * s - si)) +
      half * (s + lam * si) * (half * (si + lam * s)) =
      lam * gamma4 half s si := by
    have hneg : (s - lam * si) * (lam * s - si) = (si - lam * s) * (lam * si - s) := by
      rw [← neg_sub (lam * si) s, ← neg_sub si (lam * s), neg_mul_neg, mul_comm]
    calc
      half * (s - lam * si) * (half * (lam * s - si)) +
          half * (s + lam * si) * (half * (si + lam * s))
        = half * (si + lam * s) * (half * (s + lam * si)) +
          half * (si - lam * s) * (half * (lam * si - s)) := by
          rw [add_comm, mul_comm (half * (s + lam * si))]
          congr 1
          calc
            half * (s - lam * si) * (half * (lam * s - si))
              = (half * half) * ((s - lam * si) * (lam * s - si)) := by ac_rfl
            _ = (half * half) * ((si - lam * s) * (lam * si - s)) := by rw [hneg]
            _ = half * (si - lam * s) * (half * (lam * si - s)) := by ac_rfl
      _ = lam * gamma4 half s si := hdet
  have hlgi : li * gi * (lam * gamma4 half s si) = 1 := by
    calc
      li * gi * (lam * gamma4 half s si) = (lam * li) * (gamma4 half s si * gi) := by ac_rfl
      _ = 1 := by rw [hlam, hgam, one_mul]
  have hgi_gam : gi * gamma4 half s si = 1 := by rw [mul_comm, hgam]
  refine ⟨?_, ?_⟩
  · refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp only [mat4Mul, gauge4, gauge4Inv, mat4Id, zero_mul, mul_zero, zero_add,
      add_zero, mul_one]; try rfl)
    · rw [← mul_left_comm (li * gi), ← mul_left_comm (li * gi), ← mul_add, hdet, hlgi]; rfl
    · have h0 : half * (si + lam * s) * (half * (lam * s - si)) +
          half * (si - lam * s) * (half * (si + lam * s)) = 0 := by
        rw [mul_comm (half * (si - lam * s)), ← mul_add, ← mul_add,
            ← neg_sub si (lam * s), neg_add_cancel, mul_zero, mul_zero]
      rw [← mul_left_comm (li * gi), ← mul_left_comm (li * gi), ← mul_add, h0, mul_zero]; rfl
    · have h0 : half * (s - lam * si) * (half * (s + lam * si)) +
          half * (s + lam * si) * (half * (lam * si - s)) = 0 := by
        rw [mul_comm (half * (s - lam * si)), ← mul_add, ← mul_add,
            ← neg_sub (lam * si) s, neg_add_cancel, mul_zero, mul_zero]
      rw [← mul_left_comm (li * gi), ← mul_left_comm (li * gi), ← mul_add, h0, mul_zero]; rfl
    · rw [← mul_left_comm (li * gi), ← mul_left_comm (li * gi), ← mul_add, hdet2, hlgi]; rfl
    · exact hgam.trans rfl
  · refine mat4_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp only [mat4Mul, gauge4, gauge4Inv, mat4Id, zero_mul, mul_zero, zero_add,
      add_zero, mul_one]; try rfl)
    · rw [mul_assoc (li * gi), mul_assoc (li * gi), ← mul_add,
          mul_comm (half * (lam * s - si)), add_comm, hdet2, hlgi]; rfl
    · have h0 : half * (s + lam * si) * (half * (si - lam * s)) +
          half * (lam * s - si) * (half * (s + lam * si)) = 0 := by
        rw [mul_comm (half * (lam * s - si)), ← mul_add, ← mul_add,
            ← neg_sub (lam * s) si, neg_add_cancel, mul_zero, mul_zero]
      rw [mul_assoc (li * gi), mul_assoc (li * gi), ← mul_add, h0, mul_zero]; rfl
    · have h0 : half * (lam * si - s) * (half * (si + lam * s)) +
          half * (si + lam * s) * (half * (s - lam * si)) = 0 := by
        rw [mul_comm (half * (lam * si - s)), ← mul_add, ← mul_add,
            ← neg_sub s (lam * si), neg_add_cancel, mul_zero, mul_zero]
      rw [mul_assoc (li * gi), mul_assoc (li * gi), ← mul_add, h0, mul_zero]; rfl
    · rw [mul_assoc (li * gi), mul_assoc (li * gi), ← mul_add,
          mul_comm (half * (lam * si - s)), add_comm, hdet, hlgi]; rfl
    · exact hgi_gam.trans rfl

private lemma mat4_classify {R : Type*} [CommRing R] (half s si : R)
    (h2 : (2 : R) * half = 1) (hs : s * si = 1) (M : Mat4 R)
    (h00 : M 0 0 = 1)
    (hH : mat4Mul M d0H = mat4Mul d0H M)
    (hE : mat4Mul M (mat4Scale (gamma4 half s si) d0E) = mat4Mul (dqE s si) M)
    (hF : mat4Mul M d0F = mat4Mul (dqF s si) M) :
    M = gauge4 half s si ((M 1 1 - M 1 2) * si) := by
  have hsi : si * s = 1 := by rw [mul_comm, hs]
  have hHe : ∀ i j, mat4Mul M d0H i j = mat4Mul d0H M i j := fun i j =>
    congrFun (congrFun hH i) j
  have hEe : ∀ i j, mat4Mul M (mat4Scale (gamma4 half s si) d0E) i j =
      mat4Mul (dqE s si) M i j := fun i j => congrFun (congrFun hE i) j
  have hFe : ∀ i j, mat4Mul M d0F i j = mat4Mul (dqF s si) M i j := fun i j =>
    congrFun (congrFun hF i) j
  have m01 : M 0 1 = 0 := comm_cancel_two h2 (by
    have h := hHe 0 1; simp only [mat4Mul, d0H, zero_mul, mul_zero, add_zero] at h; exact h.symm)
  have m02 : M 0 2 = 0 := comm_cancel_two h2 (by
    have h := hHe 0 2; simp only [mat4Mul, d0H, zero_mul, mul_zero, add_zero] at h; exact h.symm)
  have m10 : M 1 0 = 0 := comm_cancel_two h2 (by
    have h := hHe 1 0; simp only [mat4Mul, d0H, zero_mul, mul_zero, add_zero] at h
    rw [mul_comm]; exact h)
  have m20 : M 2 0 = 0 := comm_cancel_two h2 (by
    have h := hHe 2 0; simp only [mat4Mul, d0H, zero_mul, mul_zero, add_zero] at h
    rw [mul_comm]; exact h)
  have m13 : M 1 3 = 0 := comm_cancel_two h2 (by
    have h := hHe 1 3; simp only [mat4Mul, d0H, zero_mul, mul_zero, zero_add, add_zero, mul_neg] at h
    rw [mul_comm]; exact neg_eq_zero.mp h)
  have m23 : M 2 3 = 0 := comm_cancel_two h2 (by
    have h := hHe 2 3; simp only [mat4Mul, d0H, zero_mul, mul_zero, zero_add, add_zero, mul_neg] at h
    rw [mul_comm]; exact neg_eq_zero.mp h)
  have m31 : M 3 1 = 0 := comm_cancel_two h2 (by
    have h := hHe 3 1; simp only [mat4Mul, d0H, zero_mul, mul_zero, zero_add, add_zero, neg_mul] at h
    exact neg_eq_zero.mp h.symm)
  have m32 : M 3 2 = 0 := comm_cancel_two h2 (by
    have h := hHe 3 2; simp only [mat4Mul, d0H, zero_mul, mul_zero, zero_add, add_zero, neg_mul] at h
    exact neg_eq_zero.mp h.symm)
  have m03 : M 0 3 = 0 := by
    have h := hHe 0 3
    simp only [mat4Mul, d0H, zero_mul, mul_zero, zero_add, add_zero, mul_neg] at h
    rw [mul_comm (M 0 3) 2] at h
    have h4 : (2 : R) * ((2 : R) * M 0 3) = 0 := by
      rw [two_mul]
      exact (congrArg (· + (2 : R) * M 0 3) h.symm).trans (neg_add_cancel _)
    exact comm_cancel_two h2 (comm_cancel_two h2 h4)
  have m30 : M 3 0 = 0 := by
    have h := hHe 3 0
    simp only [mat4Mul, d0H, zero_mul, mul_zero, zero_add, add_zero, neg_mul] at h
    rw [mul_comm (M 3 0) 2] at h
    have h4 : (2 : R) * ((2 : R) * M 3 0) = 0 := by
      rw [two_mul]
      exact (congrArg (· + (2 : R) * M 3 0) h).trans (neg_add_cancel _)
    exact comm_cancel_two h2 (comm_cancel_two h2 h4)
  have h10F : M 1 1 + M 1 2 = si := by
    have h := hFe 1 0
    simp only [mat4Mul, d0F, dqF, h00, zero_mul, mul_zero, zero_add, add_zero, mul_one] at h
    exact h
  have h20F : M 2 1 + M 2 2 = s := by
    have h := hFe 2 0
    simp only [mat4Mul, d0F, dqF, h00, zero_mul, mul_zero, zero_add, add_zero, mul_one] at h
    exact h
  have h01E : si * M 1 1 + s * M 2 1 = gamma4 half s si := by
    have h := hEe 0 1
    simp only [mat4Mul, mat4Scale, d0E, dqE, h00, zero_mul, mul_zero, zero_add, add_zero,
      mul_one, one_mul] at h
    exact h.symm
  have h31F : M 3 3 = si * M 1 1 + s * M 2 1 := by
    have h := hFe 3 1
    simp only [mat4Mul, d0F, dqF, zero_mul, mul_zero, zero_add, add_zero, mul_one] at h
    exact h
  let lam := (M 1 1 - M 1 2) * si
  have hlam_s : lam * s = M 1 1 - M 1 2 := by simp only [lam, mul_assoc, hsi, mul_one]
  have m11 : M 1 1 = half * (si + lam * s) := by
    rw [hlam_s, ← h10F, add_assoc, add_sub_cancel, mul_add, comm_half_add_half h2]
  have m12 : M 1 2 = half * (si - lam * s) := by
    rw [hlam_s, ← h10F]
    have h : M 1 1 + M 1 2 - (M 1 1 - M 1 2) = M 1 2 + M 1 2 := by
      calc
        M 1 1 + M 1 2 - (M 1 1 - M 1 2) = (M 1 2 + M 1 2) + M 1 1 + -M 1 1 := by
          simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
        _ = M 1 2 + M 1 2 := add_neg_cancel_right _ _
    rw [h, mul_add, comm_half_add_half h2]
  have m21 : M 2 1 = half * (s - lam * si) := by
    have hmul : s * M 2 1 = s * (half * (s - lam * si)) := by
      calc
        s * M 2 1 = gamma4 half s si - si * M 1 1 := eq_sub_of_add_eq' h01E
        _ = half * (s * s + si * si) - si * (half * (si + lam * s)) := by rw [m11]; rfl
        _ = half * ((s * s + -lam) + si * si + -(si * si)) := by
            rw [mul_left_comm si half, ← mul_sub, mul_add, mul_left_comm si lam, hsi, mul_one]
            simp only [sub_eq_add_neg, neg_add]; congr 1; ac_rfl
        _ = half * (s * s - lam) := by rw [add_neg_cancel_right, ← sub_eq_add_neg]
        _ = s * (half * (s - lam * si)) := by
            rw [mul_left_comm s half, mul_sub s s, mul_left_comm s lam, hs, mul_one]
    calc
      M 2 1 = (si * s) * M 2 1 := by rw [hsi, one_mul]
      _ = si * (s * M 2 1) := by rw [mul_assoc]
      _ = si * (s * (half * (s - lam * si))) := by rw [hmul]
      _ = half * (s - lam * si) := by rw [← mul_assoc, hsi, one_mul]
  have m22 : M 2 2 = half * (s + lam * si) := by
    calc
      M 2 2 = s - M 2 1 := eq_sub_of_add_eq' h20F
      _ = (half * s + half * s) - (half * s - half * (lam * si)) := by
          rw [m21, mul_sub, comm_half_add_half h2]
      _ = (half * s + half * (lam * si)) + half * s + -(half * s) := by
          simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      _ = half * (s + lam * si) := by rw [add_neg_cancel_right, ← mul_add]
  have m33 : M 3 3 = gamma4 half s si := by rw [h31F, h01E]
  refine mat4_ext h00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33

private lemma mat4_no_unrescaled {R : Type*} [CommRing R] (s si : R) (hs : s * si = 1)
    (M : Mat4 R)
    (hE : mat4Mul M d0E = mat4Mul (dqE s si) M)
    (hF : mat4Mul M d0F = mat4Mul (dqF s si) M) :
    (s - si) * (s - si) * M 0 0 = 0 := by
  have hsi : si * s = 1 := by rw [mul_comm, hs]
  have hEe : ∀ i j, mat4Mul M d0E i j = mat4Mul (dqE s si) M i j := fun i j =>
    congrFun (congrFun hE i) j
  have hFe : ∀ i j, mat4Mul M d0F i j = mat4Mul (dqF s si) M i j := fun i j =>
    congrFun (congrFun hF i) j
  have e01 : M 0 0 = si * M 1 1 + s * M 2 1 := by
    have h := hEe 0 1; simp only [mat4Mul, d0E, dqE, zero_mul, mul_zero, zero_add, add_zero, mul_one] at h; exact h
  have e02 : M 0 0 = si * M 1 2 + s * M 2 2 := by
    have h := hEe 0 2; simp only [mat4Mul, d0E, dqE, zero_mul, mul_zero, zero_add, add_zero, mul_one] at h; exact h
  have f10 : M 1 1 + M 1 2 = si * M 0 0 := by
    have h := hFe 1 0; simp only [mat4Mul, d0F, dqF, zero_mul, mul_zero, zero_add, add_zero, mul_one] at h; exact h
  have f20 : M 2 1 + M 2 2 = s * M 0 0 := by
    have h := hFe 2 0; simp only [mat4Mul, d0F, dqF, zero_mul, mul_zero, zero_add, add_zero, mul_one] at h; exact h
  have hsum : (s * s + si * si) * M 0 0 = (2 : R) * M 0 0 := by
    calc
      (s * s + si * si) * M 0 0
        = si * (si * M 0 0) + s * (s * M 0 0) := by
          rw [add_mul, mul_assoc, mul_assoc, add_comm]
      _ = si * (M 1 1 + M 1 2) + s * (M 2 1 + M 2 2) := by rw [f10, f20]
      _ = (si * M 1 1 + s * M 2 1) + (si * M 1 2 + s * M 2 2) := by rw [mul_add, mul_add]; ac_rfl
      _ = M 0 0 + M 0 0 := by rw [← e01, ← e02]
      _ = (2 : R) * M 0 0 := (two_mul (M 0 0)).symm
  have hsq : (s - si) * (s - si) = s * s + si * si - 2 := by
    rw [sub_mul, mul_sub, mul_sub, hs, hsi, ← one_add_one_eq_two]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  rw [hsq, sub_mul, hsum, sub_self]

private lemma part4 :
    ∀ (R : Type*) [CommRing R] (half s si : R),
      (2 : R) * half = 1 → s * si = 1 →
      (∀ (lam : R),
        let G := gauge4 half s si lam
        mat4Mul (mat4Mul flip4 (mat4Mul G flip4)) (rKZ4 half s si) =
          mat4Mul (rQ4 s si) G ∧
        mat4Mul G d0H = mat4Mul d0H G ∧
        mat4Mul G (mat4Scale (gamma4 half s si) d0E) = mat4Mul (dqE s si) G ∧
        mat4Mul G d0F = mat4Mul (dqF s si) G ∧
        (∀ (li gi : R), lam * li = 1 → gamma4 half s si * gi = 1 →
          mat4Mul G (gauge4Inv half s si lam li gi) = mat4Id ∧
          mat4Mul (gauge4Inv half s si lam li gi) G = mat4Id)) ∧
      (∀ (M : Mat4 R),
        M 0 0 = 1 →
        mat4Mul M d0H = mat4Mul d0H M →
        mat4Mul M (mat4Scale (gamma4 half s si) d0E) = mat4Mul (dqE s si) M →
        mat4Mul M d0F = mat4Mul (dqF s si) M →
        M = gauge4 half s si ((M 1 1 - M 1 2) * si)) ∧
      (∀ (M : Mat4 R),
        mat4Mul M d0E = mat4Mul (dqE s si) M →
        mat4Mul M d0F = mat4Mul (dqF s si) M →
        (s - si) * (s - si) * M 0 0 = 0) := by
  intro R _ half s si h2 hs
  refine ⟨?_, ?_, ?_⟩
  · intro lam
    have hcop := mat4_coprod_intertwine half s si lam h2 hs
    exact ⟨mat4_r_intertwine half s si lam h2 hs, hcop.1, hcop.2.1, hcop.2.2,
      fun li gi hlam hgam => mat4_gauge_inv half s si lam li gi h2 hlam hgam⟩
  · exact fun M h00 hH hE hF => mat4_classify half s si h2 hs M h00 hH hE hF
  · exact fun M hE hF => mat4_no_unrescaled s si hs M hE hF

end OMA.P_mo_457383

theorem OMA.solution : type_of% @OMA.S_mo_457383.main :=
  ⟨OMA.P_mo_457383.part1, OMA.P_mo_457383.part2, OMA.P_mo_457383.part3, OMA.P_mo_457383.part4⟩
