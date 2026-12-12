import OMAStatements.S_mo_22999

namespace OMA.P_mo_22999

open OMA.S_mo_22999

/-! ### Auxiliary `Rat` cancellation lemmas -/

private theorem rat_neg_neg (a : Rat) : -(-a) = a := by
  have h1 : -(-a) + (-a) + a = 0 + a := congrArg (· + a) (Rat.neg_add_cancel (-a))
  rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h1
  exact h1

private theorem rat_sub_neg (a b : Rat) : a - -b = a + b := by
  rw [Rat.sub_eq_add_neg, rat_neg_neg]

private theorem rat_neg_mul_neg (a b : Rat) : (-a) * (-b) = a * b := by
  rw [Rat.neg_mul, Rat.mul_neg, rat_neg_neg]

private theorem rat_cancel_pairs (a b : Rat) : -a + a + -b + b = 0 := by
  rw [Rat.neg_add_cancel, Rat.zero_add, Rat.neg_add_cancel]

private theorem rat_cancel_swap (a b : Rat) : -a + b + a + -b = 0 := by
  rw [Rat.add_assoc (-a) b a, Rat.add_comm b a, ← Rat.add_assoc (-a) a b,
    Rat.neg_add_cancel, Rat.zero_add, Rat.add_neg_cancel]

private theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := by
  intro h
  have hne : (2 : Rat) != 0 := rfl
  rw [h] at hne
  exact Bool.noConfusion hne

/-! ### Part 1: Gysin-sequence criterion -/

private theorem gysin_criterion :
    ∀ (m : Nat) (W : Type) (zeroW : W) (pull : (Fin m → Rat) → W) (e ω : Fin m → Rat),
      (∀ u : Fin m → Rat, pull u = zeroW ↔ ∃ c : Rat, ∀ i, u i = c * e i) →
      (pull ω = zeroW ↔ ∃ c : Rat, ∀ i, ω i = c * e i) ∧
      ((∃ i, ω i ≠ 0) → ∀ c : Rat, (∀ i, ω i = c * e i) → c ≠ 0) := by
  intro m W zeroW pull e ω hker
  refine ⟨hker ω, fun ⟨i, hωi⟩ c hc hc0 => hωi ?_⟩
  rw [hc i, hc0, Rat.zero_mul]

/-! ### Part 2: Boothby-Wang volume nondegeneracy and exact-perturbation caveat -/

private theorem boothby_wang_volume :
    ∀ c ωTop : Rat, ωTop ≠ 0 →
      (c * ωTop ≠ 0 ↔ c ≠ 0) ∧
      (c + (-c)) * ωTop = 0 := by
  intro c ωTop hω
  refine ⟨?_, ?_⟩
  · constructor
    · intro h hc0
      rw [hc0, Rat.zero_mul] at h
      exact h rfl
    · intro hc h0
      cases Rat.mul_eq_zero.mp h0 with
      | inl hc0 => exact hc hc0
      | inr hω0 => exact hω hω0
  · rw [Rat.add_neg_cancel, Rat.zero_mul]

/-! ### Part 3: Explicit Hopf bundle `S³ → S²` quaternionic frame and contact structure -/

private theorem hopf_contact_structure :
    ∀ p : Vec4, onS3 p →
      isTangentS3 p (hopfReeb p) ∧
      isTangentS3 p (hopfHoriz1 p) ∧
      isTangentS3 p (hopfHoriz2 p) ∧
      hopfAlpha p (hopfReeb p) = 1 ∧
      hopfAlpha p (hopfHoriz1 p) = 0 ∧
      hopfAlpha p (hopfHoriz2 p) = 0 ∧
      (∀ v : Vec4, isTangentS3 p v → hopfDAlpha (hopfReeb p) v = 0) ∧
      hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p) = 2 ∧
      ∀ c : Rat,
        (c * hopfAlpha p (hopfReeb p)) * (c * hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p)) =
          2 * (c * c) ∧
        ((c * hopfAlpha p (hopfReeb p)) * (c * hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p)) ≠ 0 ↔
          c ≠ 0) := by
  intro p hp
  unfold onS3 dot4 at hp
  have hR : isTangentS3 p (hopfReeb p) := by
    unfold isTangentS3 dot4 hopfReeb
    dsimp only
    rw [Rat.mul_neg, Rat.mul_neg, Rat.mul_comm p.y1 p.x1, Rat.mul_comm p.y2 p.x2]
    exact rat_cancel_pairs (p.x1 * p.y1) (p.x2 * p.y2)
  have hv1 : isTangentS3 p (hopfHoriz1 p) := by
    unfold isTangentS3 dot4 hopfHoriz1
    dsimp only
    rw [Rat.mul_neg, Rat.mul_neg, Rat.mul_comm p.x2 p.x1, Rat.mul_comm p.y2 p.y1]
    exact rat_cancel_swap (p.x1 * p.x2) (p.y1 * p.y2)
  have hv2 : isTangentS3 p (hopfHoriz2 p) := by
    unfold isTangentS3 dot4 hopfHoriz2
    dsimp only
    rw [Rat.mul_neg, Rat.mul_neg, Rat.mul_comm p.x2 p.y1, Rat.mul_comm p.y2 p.x1]
    rw [Rat.add_assoc (-(p.x1 * p.y2)) (-(p.y1 * p.x2)) (p.y1 * p.x2),
      Rat.neg_add_cancel, Rat.add_zero, Rat.neg_add_cancel]
  have haR : hopfAlpha p (hopfReeb p) = 1 := by
    unfold hopfAlpha hopfReeb
    dsimp only
    rw [Rat.mul_neg, Rat.mul_neg, rat_sub_neg, rat_sub_neg]
    exact hp
  have hav1 : hopfAlpha p (hopfHoriz1 p) = 0 := by
    unfold hopfAlpha hopfHoriz1
    dsimp only
    rw [Rat.mul_neg, Rat.mul_neg, rat_sub_neg, Rat.sub_eq_add_neg,
      Rat.mul_comm p.y1 p.x2, Rat.mul_comm p.x2 p.y1, Rat.mul_comm p.y2 p.x1]
    rw [Rat.add_assoc (p.x1 * p.y2) (p.y1 * p.x2) (-(p.y1 * p.x2)),
      Rat.add_neg_cancel, Rat.add_zero, Rat.add_neg_cancel]
  have hav2 : hopfAlpha p (hopfHoriz2 p) = 0 := by
    unfold hopfAlpha hopfHoriz2
    dsimp only
    rw [Rat.mul_neg, Rat.mul_neg, rat_sub_neg, Rat.sub_eq_add_neg,
      Rat.mul_comm p.x2 p.x1, Rat.mul_comm p.y2 p.y1]
    exact rat_cancel_swap (p.x1 * p.x2) (p.y1 * p.y2)
  have hbasic : ∀ v : Vec4, isTangentS3 p v → hopfDAlpha (hopfReeb p) v = 0 := by
    intro v hv
    unfold isTangentS3 dot4 at hv
    unfold hopfDAlpha hopfReeb
    dsimp only
    have hinner :
        -p.y1 * v.y1 - p.x1 * v.x1 + -p.y2 * v.y2 - p.x2 * v.x2 =
          -(p.x1 * v.x1 + p.y1 * v.y1 + p.x2 * v.x2 + p.y2 * v.y2) := by
      have hneg_add : ∀ a b : Rat, -(a + b) = -a + -b := by
        intro a b
        have h1 : (a + b) + (-a + -b) = 0 := by
          rw [Rat.add_assoc a b (-a + -b), ← Rat.add_assoc b (-a) (-b),
            Rat.add_comm b (-a), Rat.add_assoc (-a) b (-b), Rat.add_neg_cancel,
            Rat.add_zero, Rat.add_neg_cancel]
        have h2 : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 := congrArg (-(a + b) + ·) h1
        rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_zero] at h2
        exact h2.symm
      rw [hneg_add, hneg_add, hneg_add]
      rw [Rat.neg_mul, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      rw [Rat.add_comm (-(p.y1 * v.y1)) (-(p.x1 * v.x1)),
        Rat.add_assoc (-(p.x1 * v.x1) + -(p.y1 * v.y1)) (-(p.y2 * v.y2)) (-(p.x2 * v.x2)),
        Rat.add_comm (-(p.y2 * v.y2)) (-(p.x2 * v.x2)),
        ← Rat.add_assoc (-(p.x1 * v.x1) + -(p.y1 * v.y1)) (-(p.x2 * v.x2)) (-(p.y2 * v.y2))]
    rw [hinner, hv]
    have hneg0 : -(0 : Rat) = 0 := by
      rw [← Rat.zero_add (-(0 : Rat)), Rat.add_neg_cancel]
    rw [hneg0, Rat.mul_zero]
  have hd12 : hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p) = 2 := by
    unfold hopfDAlpha hopfHoriz1 hopfHoriz2
    dsimp only
    rw [rat_neg_mul_neg, Rat.mul_neg, rat_sub_neg, Rat.neg_mul, rat_sub_neg]
    have hreord :
        p.x2 * p.x2 + p.y2 * p.y2 + p.x1 * p.x1 + p.y1 * p.y1 =
          p.x1 * p.x1 + p.y1 * p.y1 + p.x2 * p.x2 + p.y2 * p.y2 := by
      rw [Rat.add_assoc (p.x2 * p.x2 + p.y2 * p.y2) (p.x1 * p.x1) (p.y1 * p.y1),
        Rat.add_comm (p.x2 * p.x2 + p.y2 * p.y2) (p.x1 * p.x1 + p.y1 * p.y1),
        ← Rat.add_assoc (p.x1 * p.x1 + p.y1 * p.y1) (p.x2 * p.x2) (p.y2 * p.y2)]
    rw [hreord, hp, Rat.mul_one]
  refine ⟨hR, hv1, hv2, haR, hav1, hav2, hbasic, hd12, fun c => ?_⟩
  rw [haR, hd12, Rat.mul_one]
  have hvol : c * (c * 2) = 2 * (c * c) := by
    rw [Rat.mul_comm c 2, ← Rat.mul_assoc, Rat.mul_comm c 2, Rat.mul_assoc]
  refine ⟨hvol, ?_⟩
  rw [hvol]
  constructor
  · intro h hc0
    rw [hc0, Rat.mul_zero, Rat.mul_zero] at h
    exact h rfl
  · intro hc h0
    cases Rat.mul_eq_zero.mp h0 with
    | inl h20 => exact rat_two_ne_zero h20
    | inr hcc0 =>
      cases Rat.mul_eq_zero.mp hcc0 with
      | inl hc0 => exact hc hc0
      | inr hc0 => exact hc hc0

end OMA.P_mo_22999

open OMA.S_mo_22999 OMA.P_mo_22999 in
theorem OMA.solution : type_of% @OMA.S_mo_22999.main :=
  ⟨gysin_criterion,
   boothby_wang_volume,
   hopf_contact_structure⟩
