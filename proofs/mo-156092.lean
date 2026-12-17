import OMAStatements.S_mo_156092

namespace OMA.S_mo_156092

private theorem add_left_cancel (R : CommRing) (z x y : R.Carrier)
    (h : R.add z x = R.add z y) : x = y := by
  have h1 := congrArg (R.add (R.neg z)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_comm (R.neg z) z, R.add_neg_cancel,
      R.zero_add, R.zero_add] at h1
  exact h1

private theorem neg_eq_of_add_eq_zero (R : CommRing) (x y : R.Carrier)
    (h : R.add x y = R.zero) : R.neg x = y :=
  add_left_cancel R x (R.neg x) y (by rw [R.add_neg_cancel, h])

private theorem neg_zero (R : CommRing) : R.neg R.zero = R.zero :=
  neg_eq_of_add_eq_zero R R.zero R.zero (R.add_zero R.zero)

private theorem neg_neg (R : CommRing) (x : R.Carrier) : R.neg (R.neg x) = x :=
  neg_eq_of_add_eq_zero R (R.neg x) x (by rw [R.add_comm, R.add_neg_cancel])

private theorem neg_add (R : CommRing) (x y : R.Carrier) :
    R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  apply neg_eq_of_add_eq_zero
  calc R.add (R.add x y) (R.add (R.neg x) (R.neg y))
      = R.add (R.add x (R.neg x)) (R.add y (R.neg y)) := by
        rw [R.add_assoc, ← R.add_assoc y (R.neg x) (R.neg y), R.add_comm y (R.neg x),
            R.add_assoc (R.neg x) y (R.neg y), ← R.add_assoc]
    _ = R.add R.zero R.zero := by rw [R.add_neg_cancel, R.add_neg_cancel]
    _ = R.zero := R.add_zero R.zero

private theorem right_distrib (R : CommRing) (x y z : R.Carrier) :
    R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm z x, R.mul_comm z y]

private theorem mul_zero (R : CommRing) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  apply add_left_cancel R (R.mul x R.zero)
  rw [← R.left_distrib, R.add_zero, R.add_zero]

private theorem zero_mul (R : CommRing) (x : R.Carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm, mul_zero]

private theorem mul_one (R : CommRing) (x : R.Carrier) : R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

private theorem mul_neg (R : CommRing) (x y : R.Carrier) :
    R.mul x (R.neg y) = R.neg (R.mul x y) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← R.left_distrib, R.add_neg_cancel, mul_zero]

private theorem neg_mul (R : CommRing) (x y : R.Carrier) :
    R.mul (R.neg x) y = R.neg (R.mul x y) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

private theorem neg_mul_neg (R : CommRing) (x y : R.Carrier) :
    R.mul (R.neg x) (R.neg y) = R.mul x y := by
  rw [neg_mul, mul_neg, neg_neg]

private theorem inSOS_mul_sq (R : CommRing) {x : R.Carrier} (hx : InSOS R x) (b : R.Carrier) :
    InSOS R (R.mul x (R.mul b b)) := by
  induction hx with
  | zero =>
    rw [zero_mul]
    exact InSOS.zero
  | sq a =>
    have hsq : R.mul (R.mul a a) (R.mul b b) = R.mul (R.mul a b) (R.mul a b) := by
      rw [R.mul_assoc, ← R.mul_assoc a b b, R.mul_comm a b, R.mul_assoc b a b,
          ← R.mul_assoc a b (R.mul a b), R.mul_comm b a]
    rw [hsq]
    exact InSOS.sq (R.mul a b)
  | add u v _ _ ihu ihv =>
    rw [right_distrib]
    exact InSOS.add _ _ ihu ihv

private theorem inSOS_mul (R : CommRing) {x y : R.Carrier}
    (hx : InSOS R x) (hy : InSOS R y) : InSOS R (R.mul x y) := by
  induction hy with
  | zero =>
    rw [mul_zero]
    exact InSOS.zero
  | sq b => exact inSOS_mul_sq R hx b
  | add u v _ _ ihu ihv =>
    rw [R.left_distrib]
    exact InSOS.add _ _ ihu ihv

private theorem part1_sos_minimal (R : CommRing) :
    IsPreordering R (InSOS R) ∧
    (∀ T : R.Carrier → Prop, IsPreordering R T → ∀ x : R.Carrier, InSOS R x → T x) := by
  refine ⟨⟨InSOS.zero, ?_, fun _ _ hx hy => InSOS.add _ _ hx hy,
           fun _ _ hx hy => inSOS_mul R hx hy, InSOS.sq⟩, ?_⟩
  · have h1 : R.one = R.mul R.one R.one := (R.one_mul R.one).symm
    rw [h1]
    exact InSOS.sq R.one
  · intro T ⟨h0, _, hadd, _, hsq⟩ x hx
    induction hx with
    | zero => exact h0
    | sq a => exact hsq a
    | add _ _ _ _ ih1 ih2 => exact hadd _ _ ih1 ih2

private theorem diff_of_two_squares (R : CommRing) (half : R.Carrier)
    (hhalf : R.mul (R.add R.one R.one) half = R.one) (x : R.Carrier) :
    let u := R.mul (R.add x R.one) half
    let v := R.mul (R.add x (R.neg R.one)) half
    x = R.add (R.mul u u) (R.neg (R.mul v v)) := by
  intro u v
  have hdiff : R.add (R.mul u u) (R.neg (R.mul v v)) = R.mul (R.add u v) (R.add u (R.neg v)) := by
    rw [R.left_distrib, right_distrib, right_distrib, mul_neg, mul_neg, R.mul_comm v u,
        R.add_assoc (R.mul u u), ← R.add_assoc (R.mul u v), R.add_comm (R.mul u v),
        ← R.add_assoc (R.mul u u), R.add_comm (R.neg (R.mul u v)) (R.mul u v),
        R.add_neg_cancel, R.add_zero]
  have huv_add : R.add u v = x := by
    show R.add (R.mul (R.add x R.one) half) (R.mul (R.add x (R.neg R.one)) half) = x
    rw [← right_distrib, R.add_assoc, ← R.add_assoc R.one x (R.neg R.one), R.add_comm R.one x,
        R.add_assoc x R.one (R.neg R.one), R.add_neg_cancel, R.add_zero]
    have h2x : R.add x x = R.mul (R.add R.one R.one) x := by
      rw [right_distrib, R.one_mul]
    rw [h2x, R.mul_comm (R.add R.one R.one) x, R.mul_assoc, hhalf, mul_one]
  have huv_sub : R.add u (R.neg v) = R.one := by
    show R.add (R.mul (R.add x R.one) half) (R.neg (R.mul (R.add x (R.neg R.one)) half)) = R.one
    rw [← neg_mul, ← right_distrib, neg_add, neg_neg,
        R.add_assoc, ← R.add_assoc R.one (R.neg x) R.one, R.add_comm R.one (R.neg x),
        R.add_assoc (R.neg x) R.one R.one, ← R.add_assoc x (R.neg x),
        R.add_neg_cancel, R.zero_add, hhalf]
  rw [hdiff, huv_add, huv_sub, mul_one]

private theorem part2_polarization_and_support (R : CommRing)
    (h2 : ∃ half : R.Carrier, R.mul (R.add R.one R.one) half = R.one) :
    (∀ x : R.Carrier, ∃ u v : R.Carrier, x = R.add (R.mul u u) (R.neg (R.mul v v))) ∧
    (∀ T : R.Carrier → Prop, IsPreordering R T →
      Support R T R.zero ∧
      (∀ a b : R.Carrier, Support R T a → Support R T b → Support R T (R.add a b)) ∧
      (∀ a : R.Carrier, Support R T a → Support R T (R.neg a)) ∧
      (∀ x a : R.Carrier, Support R T a → Support R T (R.mul x a)) ∧
      (T (R.neg R.one) → ∀ x : R.Carrier, T x)) := by
  obtain ⟨half, hhalf⟩ := h2
  have hpol : ∀ x : R.Carrier, ∃ u v : R.Carrier, x = R.add (R.mul u u) (R.neg (R.mul v v)) :=
    fun x => ⟨R.mul (R.add x R.one) half, R.mul (R.add x (R.neg R.one)) half,
              diff_of_two_squares R half hhalf x⟩
  refine ⟨hpol, ?_⟩
  intro T ⟨h0, _, hadd, hmul, hsq⟩
  refine ⟨⟨h0, by rw [neg_zero]; exact h0⟩, ?_, ?_, ?_, ?_⟩
  · intro a b ⟨ha, hna⟩ ⟨hb, hnb⟩
    refine ⟨hadd a b ha hb, ?_⟩
    rw [neg_add]
    exact hadd (R.neg a) (R.neg b) hna hnb
  · intro a ⟨ha, hna⟩
    exact ⟨hna, by rw [neg_neg]; exact ha⟩
  · intro x a ⟨ha, hna⟩
    obtain ⟨u, v, hx⟩ := hpol x
    rw [hx, right_distrib, neg_mul]
    refine ⟨hadd _ _ (hmul _ _ (hsq u) ha) ?_, ?_⟩
    · rw [← mul_neg]
      exact hmul _ _ (hsq v) hna
    · rw [neg_add, neg_neg, ← mul_neg]
      exact hadd _ _ (hmul _ _ (hsq u) hna) (hmul _ _ (hsq v) ha)
  · intro hneg1 x
    obtain ⟨u, v, hx⟩ := hpol x
    rw [hx]
    have hnv : T (R.neg (R.mul v v)) := by
      have heq : R.neg (R.mul v v) = R.mul (R.neg R.one) (R.mul v v) := by
        rw [neg_mul, R.one_mul]
      rw [heq]
      exact hmul _ _ hneg1 (hsq v)
    exact hadd _ _ (hsq u) hnv

private theorem part3_prime_cone_real_spectrum (R : CommRing) (P : R.Carrier → Prop)
    (hP : IsPrimeCone R P) :
    (∀ a : R.Carrier, P a ∨ P (R.neg a)) ∧
    ¬ Support R P R.one ∧
    (∀ a b : R.Carrier, Support R P (R.mul a b) → Support R P a ∨ Support R P b) := by
  obtain ⟨⟨_, _, _, _, hsq⟩, hneg1, hprime⟩ := hP
  refine ⟨?_, fun ⟨_, hn1⟩ => hneg1 hn1, ?_⟩
  · intro a
    have hsqa : P (R.mul (R.neg a) (R.neg a)) := by
      rw [neg_mul_neg]
      exact hsq a
    cases hprime (R.neg a) (R.neg a) hsqa with
    | inl hna => exact Or.inr hna
    | inr hnna =>
      rw [neg_neg] at hnna
      exact Or.inl hnna
  · intro a b ⟨hab, hnab⟩
    have h1 : P a ∨ P (R.neg b) := hprime a b hab
    have h2 : P (R.neg a) ∨ P (R.neg b) :=
      hprime (R.neg a) b (by rw [neg_mul]; exact hnab)
    have h3 : P a ∨ P b := by
      cases hprime a (R.neg b) (by rw [mul_neg]; exact hnab) with
      | inl ha => exact Or.inl ha
      | inr hnnb => rw [neg_neg] at hnnb; exact Or.inr hnnb
    have h4 : P (R.neg a) ∨ P b := by
      cases hprime (R.neg a) (R.neg b) (by rw [neg_mul_neg]; exact hab) with
      | inl hna => exact Or.inl hna
      | inr hnnb => rw [neg_neg] at hnnb; exact Or.inr hnnb
    cases h1 with
    | inl ha =>
      cases h2 with
      | inl hna => exact Or.inl ⟨ha, hna⟩
      | inr hnb =>
        cases h4 with
        | inl hna => exact Or.inl ⟨ha, hna⟩
        | inr hb => exact Or.inr ⟨hb, hnb⟩
    | inr hnb =>
      cases h3 with
      | inl ha =>
        cases h4 with
        | inl hna => exact Or.inl ⟨ha, hna⟩
        | inr hb => exact Or.inr ⟨hb, hnb⟩
      | inr hb => exact Or.inr ⟨hb, hnb⟩

private theorem part4_functoriality (A B : CommRing) (φ : RingHom A B) :
    (∀ a : A.Carrier, InSOS A a → InSOS B (φ.toFun a)) ∧
    (∀ T : B.Carrier → Prop, IsPreordering B T →
      IsPreordering A (fun a => T (φ.toFun a))) ∧
    (∀ P : B.Carrier → Prop, IsPrimeCone B P →
      IsPrimeCone A (fun a => P (φ.toFun a))) := by
  have hpre : ∀ T : B.Carrier → Prop, IsPreordering B T →
      IsPreordering A (fun a => T (φ.toFun a)) := by
    intro T ⟨h0, h1, hadd, hmul, hsq⟩
    refine ⟨by dsimp only; rw [φ.map_zero]; exact h0,
            by dsimp only; rw [φ.map_one]; exact h1,
            fun x y hx hy => by dsimp only at *; rw [φ.map_add]; exact hadd _ _ hx hy,
            fun x y hx hy => by dsimp only at *; rw [φ.map_mul]; exact hmul _ _ hx hy,
            fun x => by dsimp only; rw [φ.map_mul]; exact hsq (φ.toFun x)⟩
  refine ⟨?_, hpre, ?_⟩
  · intro a ha
    induction ha with
    | zero =>
      rw [φ.map_zero]
      exact InSOS.zero
    | sq x =>
      rw [φ.map_mul]
      exact InSOS.sq (φ.toFun x)
    | add _ _ _ _ ih1 ih2 =>
      rw [φ.map_add]
      exact InSOS.add _ _ ih1 ih2
  · intro P ⟨hPpre, hPneg1, hPprime⟩
    refine ⟨hpre P hPpre, ?_, ?_⟩
    · intro h
      rw [φ.map_neg, φ.map_one] at h
      exact hPneg1 h
    · intro a b hab
      rw [φ.map_mul] at hab
      cases hPprime (φ.toFun a) (φ.toFun b) hab with
      | inl ha => exact Or.inl ha
      | inr hnb => exact Or.inr (by dsimp only; rw [φ.map_neg]; exact hnb)

end OMA.S_mo_156092

theorem OMA.solution : type_of% @OMA.S_mo_156092.main :=
  ⟨OMA.S_mo_156092.part1_sos_minimal,
   OMA.S_mo_156092.part2_polarization_and_support,
   OMA.S_mo_156092.part3_prime_cone_real_spectrum,
   OMA.S_mo_156092.part4_functoriality⟩
