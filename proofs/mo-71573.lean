import OMAStatements.S_mo_71573

/-!
# Proof of MathOverflow 71573: Galois Theory for Real Algebraic Sets

Complete first-principles constructive proof of `OMA.S_mo_71573.main` in pure `Mathlib.Init`
with zero `Classical.choice` (`[propext, Quot.sound]`):
1. General `OrderedField` algebra, order, and formal reality (`-1` is not a sum of squares).
2. Concrete `OrderedField` witness `RatQ` (`ℚ` via `Quotient` of `Int × Nat`).
3. Quadratic Galois extensions `QuadExt K d` (`Gal(K(√d)/K) ≅ C₂`, fixed field `K`, and
   non-reality of complexification `K(i)`).
4. Concrete polynomial domain `PolyQ F` (`F[t]`) and ordered rational function field
   `RatFunc F` (`F(t)` with the ordering at `t = +∞`) with transcendental indeterminate `t`.
5. Exact Galois-vs-real-covering dichotomy on `F(t)`: non-real `F(t)(√(-(t² + 1)))` with empty
   real locus vs. formally real `F(t)(√t)` (via `t ↦ u², √t ↦ u` into `F(u)`) with empty,
   ramified, and 2-sheeted real fibers.
-/

namespace OMA.S_mo_71573

/-! ### Part 1: Basic `OrderedField` algebra, order, and formal reality -/

private theorem of_add_zero (K : OrderedField) (a : K.F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem of_neg_add (K : OrderedField) (a : K.F) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem of_add_left_cancel (K : OrderedField) {a b c : K.F}
    (h : K.add c a = K.add c b) : a = b := by
  have h1 := congrArg (K.add (K.neg c)) h
  rw [← K.add_assoc, ← K.add_assoc, of_neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem of_neg_unique (K : OrderedField) {a b : K.F}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply of_add_left_cancel K (c := a)
  rw [h, K.add_neg]

private theorem of_neg_zero (K : OrderedField) : K.neg K.zero = K.zero :=
  (of_neg_unique K (K.zero_add K.zero)).symm

private theorem of_neg_neg (K : OrderedField) (a : K.F) : K.neg (K.neg a) = a :=
  (of_neg_unique K (of_neg_add K a)).symm

private theorem of_neg_add_distrib (K : OrderedField) (a b : K.F) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm; apply of_neg_unique K
  calc K.add (K.add a b) (K.add (K.neg a) (K.neg b))
      = K.add (K.add a (K.neg a)) (K.add b (K.neg b)) := by
        rw [K.add_assoc, ← K.add_assoc b (K.neg a), K.add_comm b (K.neg a),
            K.add_assoc (K.neg a) b, ← K.add_assoc]
    _ = K.zero := by rw [K.add_neg, K.add_neg, K.zero_add]

private theorem of_mul_one (K : OrderedField) (a : K.F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem of_right_distrib (K : OrderedField) (a b c : K.F) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem of_mul_zero (K : OrderedField) (a : K.F) : K.mul a K.zero = K.zero := by
  apply of_add_left_cancel K (c := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, of_add_zero]

private theorem of_zero_mul (K : OrderedField) (a : K.F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, of_mul_zero]

private theorem of_mul_neg (K : OrderedField) (a b : K.F) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply of_neg_unique K
  rw [← K.left_distrib, K.add_neg, of_mul_zero]

private theorem of_neg_mul (K : OrderedField) (a b : K.F) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, of_mul_neg, K.mul_comm]

private theorem of_neg_mul_neg (K : OrderedField) (a b : K.F) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [of_neg_mul, of_mul_neg, of_neg_neg]

private theorem of_inv_mul (K : OrderedField) {a : K.F} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv a ha]

private theorem of_decEq (K : OrderedField) (a b : K.F) : a = b ∨ a ≠ b := by
  cases h : K.cmp a b with
  | eq => exact Or.inl ((K.cmp_eq a b).mp h)
  | lt => exact Or.inr (fun heq => by rw [(K.cmp_eq a b).mpr heq] at h; cases h)
  | gt => exact Or.inr (fun heq => by rw [(K.cmp_eq a b).mpr heq] at h; cases h)

private theorem of_lt_trichotomy (K : OrderedField) (a b : K.F) :
    K.lt a b ∨ a = b ∨ K.lt b a := by
  cases h : K.cmp a b with
  | lt => exact Or.inl ((K.cmp_lt a b).mp h)
  | eq => exact Or.inr (Or.inl ((K.cmp_eq a b).mp h))
  | gt => exact Or.inr (Or.inr ((K.cmp_gt a b).mp h))

private theorem of_lt_asymm (K : OrderedField) {a b : K.F} (h1 : K.lt a b) (h2 : K.lt b a) :
    False :=
  K.lt_irrefl a (K.lt_trans a b a h1 h2)

private theorem of_lt_ne (K : OrderedField) {a b : K.F} (h : K.lt a b) : a ≠ b :=
  fun heq => K.lt_irrefl a (heq ▸ h)

private theorem of_neg_lt_zero (K : OrderedField) {a : K.F} (h : K.lt K.zero a) :
    K.lt (K.neg a) K.zero := by
  have h1 := K.add_lt_add_left K.zero a (K.neg a) h
  rw [of_add_zero, of_neg_add] at h1
  exact h1

private theorem of_zero_lt_neg (K : OrderedField) {a : K.F} (h : K.lt a K.zero) :
    K.lt K.zero (K.neg a) := by
  have h1 := K.add_lt_add_left a K.zero (K.neg a) h
  rw [of_neg_add, of_add_zero] at h1
  exact h1

private theorem of_add_pos (K : OrderedField) {a b : K.F}
    (ha : K.lt K.zero a) (hb : K.lt K.zero b) : K.lt K.zero (K.add a b) := by
  have h1 := K.add_lt_add_left K.zero b a hb
  rw [of_add_zero] at h1
  exact K.lt_trans K.zero a (K.add a b) ha h1

private theorem of_sq_pos (K : OrderedField) {a : K.F} (ha : a ≠ K.zero) :
    K.lt K.zero (K.mul a a) := by
  rcases of_lt_trichotomy K K.zero a with hpos | heq | hneg
  · exact K.mul_pos a a hpos hpos
  · exact False.elim (ha heq.symm)
  · have hnp : K.lt K.zero (K.neg a) := of_zero_lt_neg K hneg
    have hmul := K.mul_pos (K.neg a) (K.neg a) hnp hnp
    rw [of_neg_mul_neg] at hmul
    exact hmul

private theorem of_sq_nonneg (K : OrderedField) (a : K.F) :
    K.lt K.zero (K.mul a a) ∨ K.mul a a = K.zero := by
  rcases of_decEq K a K.zero with rfl | hne
  · exact Or.inr (of_mul_zero K K.zero)
  · exact Or.inl (of_sq_pos K hne)

private theorem of_zero_lt_one (K : OrderedField) : K.lt K.zero K.one := by
  have h := of_sq_pos K K.zero_ne_one.symm
  rw [K.one_mul] at h
  exact h

private theorem of_add_nonneg (K : OrderedField) {a b : K.F}
    (ha : K.lt K.zero a ∨ a = K.zero) (hb : K.lt K.zero b ∨ b = K.zero) :
    K.lt K.zero (K.add a b) ∨ K.add a b = K.zero := by
  rcases ha with hap | rfl
  · rcases hb with hbp | rfl
    · exact Or.inl (of_add_pos K hap hbp)
    · rw [of_add_zero]; exact Or.inl hap
  · rw [K.zero_add]; exact hb

private theorem of_mul_eq_zero (K : OrderedField) {a b : K.F} (h : K.mul a b = K.zero) :
    a = K.zero ∨ b = K.zero := by
  rcases of_decEq K a K.zero with ha | ha
  · exact Or.inl ha
  · right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, of_inv_mul K ha, K.one_mul, of_mul_zero] at h1
    exact h1

private theorem of_add_self_eq_zero (K : OrderedField) {a : K.F} (h : K.add a a = K.zero) :
    a = K.zero := by
  have h1 : K.mul (K.add K.one K.one) a = K.zero := by
    rw [of_right_distrib, K.one_mul]; exact h
  rcases of_mul_eq_zero K h1 with h2 | ha
  · exfalso
    have hpos := of_add_pos K (of_zero_lt_one K) (of_zero_lt_one K)
    exact of_lt_ne K hpos h2.symm
  · exact ha

private theorem of_sumOfSquares_nonneg (K : OrderedField) {s : K.F}
    (hs : SumOfSquares K.zero K.add K.mul s) : K.lt K.zero s ∨ s = K.zero := by
  induction hs with
  | zero => exact Or.inr rfl
  | add_sq _ x _ ih => exact of_add_nonneg K ih (of_sq_nonneg K x)

private theorem of_formallyReal (K : OrderedField) :
    IsFormallyReal K.zero K.one K.add K.neg K.mul := by
  intro hs
  have hnn := of_sumOfSquares_nonneg K hs
  have hneg : K.lt (K.neg K.one) K.zero := of_neg_lt_zero K (of_zero_lt_one K)
  rcases hnn with hpos | heq
  · exact of_lt_asymm K hneg hpos
  · exact of_lt_ne K hneg heq

private theorem of_neg_nonSquare (K : OrderedField) {d : K.F} (hd : K.lt d K.zero) :
    IsNonSquare K d := by
  intro a ha
  have hnn := of_sq_nonneg K a
  rw [ha] at hnn
  rcases hnn with hpos | heq
  · exact of_lt_asymm K hd hpos
  · exact of_lt_ne K hd heq

/-! ### Part 2: Concrete `OrderedField` witness `RatQ` (`ℚ`) -/

private def ratDen (b : Nat) : Int := ((b + 1 : Nat) : Int)

private theorem ratDen_pos (b : Nat) : 0 < ratDen b := by
  unfold ratDen; omega

private def ratRel (x y : Int × Nat) : Prop :=
  x.1 * ratDen y.2 = y.1 * ratDen x.2

private theorem ratRel_refl (x : Int × Nat) : ratRel x x := rfl

private theorem ratRel_symm {x y : Int × Nat} (h : ratRel x y) : ratRel y x := h.symm

private theorem ratRel_trans {x y z : Int × Nat} (h1 : ratRel x y) (h2 : ratRel y z) :
    ratRel x z := by
  unfold ratRel at h1 h2 ⊢
  have hy : ratDen y.2 ≠ 0 := by have := ratDen_pos y.2; omega
  apply Int.eq_of_mul_eq_mul_right hy
  calc x.1 * ratDen z.2 * ratDen y.2
      = (x.1 * ratDen y.2) * ratDen z.2 := by rw [Int.mul_assoc, Int.mul_comm (ratDen z.2), ← Int.mul_assoc]
    _ = (y.1 * ratDen x.2) * ratDen z.2 := by rw [h1]
    _ = (y.1 * ratDen z.2) * ratDen x.2 := by rw [Int.mul_assoc, Int.mul_comm (ratDen x.2), ← Int.mul_assoc]
    _ = (z.1 * ratDen y.2) * ratDen x.2 := by rw [h2]
    _ = z.1 * ratDen x.2 * ratDen y.2 := by rw [Int.mul_assoc, Int.mul_comm (ratDen y.2), ← Int.mul_assoc]

private def ratSetoid : Setoid (Int × Nat) where
  r := ratRel
  iseqv := ⟨ratRel_refl, ratRel_symm, ratRel_trans⟩

private def RatQ : Type := Quotient ratSetoid

private def ratMulDen (b d : Nat) : Nat := b * d + b + d

private theorem ratDen_mulDen (b d : Nat) : ratDen (ratMulDen b d) = ratDen b * ratDen d := by
  unfold ratDen ratMulDen
  have h : b * d + b + d + 1 = (b + 1) * (d + 1) := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  rw [h, Int.natCast_mul]

private def ratAddRaw (x y : Int × Nat) : Int × Nat :=
  (x.1 * ratDen y.2 + y.1 * ratDen x.2, ratMulDen x.2 y.2)

private def ratNegRaw (x : Int × Nat) : Int × Nat := (-x.1, x.2)

private def ratMulRaw (x y : Int × Nat) : Int × Nat :=
  (x.1 * y.1, ratMulDen x.2 y.2)

private def ratInvRaw (x : Int × Nat) : Int × Nat :=
  if 0 < x.1 then (ratDen x.2, x.1.toNat - 1)
  else if x.1 < 0 then (-ratDen x.2, (-x.1).toNat - 1)
  else (0, 0)

private theorem ratAddRaw_wd {x1 x2 y1 y2 : Int × Nat}
    (hx : ratRel x1 x2) (hy : ratRel y1 y2) : ratRel (ratAddRaw x1 y1) (ratAddRaw x2 y2) := by
  unfold ratRel at hx hy ⊢; unfold ratAddRaw
  dsimp only
  rw [ratDen_mulDen, ratDen_mulDen, Int.add_mul, Int.add_mul]
  have h1 : x1.1 * ratDen y1.2 * (ratDen x2.2 * ratDen y2.2) =
      x2.1 * ratDen y2.2 * (ratDen x1.2 * ratDen y1.2) := by
    calc x1.1 * ratDen y1.2 * (ratDen x2.2 * ratDen y2.2)
        = (x1.1 * ratDen x2.2) * (ratDen y1.2 * ratDen y2.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (ratDen y1.2) (ratDen x2.2), ← Int.mul_assoc]
      _ = (x2.1 * ratDen x1.2) * (ratDen y1.2 * ratDen y2.2) := by rw [hx]
      _ = x2.1 * ratDen y2.2 * (ratDen x1.2 * ratDen y1.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (ratDen y1.2) (ratDen y2.2),
              Int.mul_left_comm (ratDen x1.2) (ratDen y2.2), ← Int.mul_assoc]
  have h2 : y1.1 * ratDen x1.2 * (ratDen x2.2 * ratDen y2.2) =
      y2.1 * ratDen x2.2 * (ratDen x1.2 * ratDen y1.2) := by
    calc y1.1 * ratDen x1.2 * (ratDen x2.2 * ratDen y2.2)
        = (y1.1 * ratDen y2.2) * (ratDen x1.2 * ratDen x2.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (ratDen x2.2) (ratDen y2.2),
              Int.mul_left_comm (ratDen x1.2) (ratDen y2.2), ← Int.mul_assoc]
      _ = (y2.1 * ratDen y1.2) * (ratDen x1.2 * ratDen x2.2) := by rw [hy]
      _ = y2.1 * ratDen x2.2 * (ratDen x1.2 * ratDen y1.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (ratDen x1.2) (ratDen x2.2),
              Int.mul_left_comm (ratDen y1.2) (ratDen x2.2), Int.mul_comm (ratDen y1.2) (ratDen x1.2), ← Int.mul_assoc]
  rw [h1, h2]

private theorem ratNegRaw_wd {x1 x2 : Int × Nat} (hx : ratRel x1 x2) :
    ratRel (ratNegRaw x1) (ratNegRaw x2) := by
  unfold ratRel at hx ⊢; unfold ratNegRaw; dsimp only
  rw [Int.neg_mul, Int.neg_mul, hx]

private theorem ratMulRaw_wd {x1 x2 y1 y2 : Int × Nat}
    (hx : ratRel x1 x2) (hy : ratRel y1 y2) : ratRel (ratMulRaw x1 y1) (ratMulRaw x2 y2) := by
  unfold ratRel at hx hy ⊢; unfold ratMulRaw; dsimp only
  rw [ratDen_mulDen, ratDen_mulDen]
  calc x1.1 * y1.1 * (ratDen x2.2 * ratDen y2.2)
      = (x1.1 * ratDen x2.2) * (y1.1 * ratDen y2.2) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm y1.1 (ratDen x2.2), ← Int.mul_assoc]
    _ = (x2.1 * ratDen x1.2) * (y2.1 * ratDen y1.2) := by rw [hx, hy]
    _ = x2.1 * y2.1 * (ratDen x1.2 * ratDen y1.2) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (ratDen x1.2) y2.1, ← Int.mul_assoc]

private theorem ratInvRaw_wd {x1 x2 : Int × Nat} (hx : ratRel x1 x2) :
    ratRel (ratInvRaw x1) (ratInvRaw x2) := by
  unfold ratRel at hx
  have hd1 := ratDen_pos x1.2
  have hd2 := ratDen_pos x2.2
  have hsign_pos : 0 < x1.1 ↔ 0 < x2.1 := by
    constructor
    · intro h
      have hmul : 0 < x1.1 * ratDen x2.2 := Int.mul_pos h hd2
      rw [hx] at hmul
      by_cases h2 : 0 < x2.1
      · exact h2
      · exfalso
        have hle : x2.1 * ratDen x1.2 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    · intro h
      have hmul : 0 < x2.1 * ratDen x1.2 := Int.mul_pos h hd1
      rw [← hx] at hmul
      by_cases h1 : 0 < x1.1
      · exact h1
      · exfalso
        have hle : x1.1 * ratDen x2.2 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
  have hsign_neg : x1.1 < 0 ↔ x2.1 < 0 := by
    constructor
    · intro h
      have hmul : x1.1 * ratDen x2.2 < 0 := Int.mul_neg_of_neg_of_pos h hd2
      rw [hx] at hmul
      by_cases h2 : x2.1 < 0
      · exact h2
      · exfalso
        have hge : 0 ≤ x2.1 * ratDen x1.2 := Int.mul_nonneg (by omega) (by omega)
        omega
    · intro h
      have hmul : x2.1 * ratDen x1.2 < 0 := Int.mul_neg_of_neg_of_pos h hd1
      rw [← hx] at hmul
      by_cases h1 : x1.1 < 0
      · exact h1
      · exfalso
        have hge : 0 ≤ x1.1 * ratDen x2.2 := Int.mul_nonneg (by omega) (by omega)
        omega
  unfold ratInvRaw ratRel
  by_cases h1p : 0 < x1.1
  · have h2p : 0 < x2.1 := hsign_pos.mp h1p
    rw [if_pos h1p, if_pos h2p]; dsimp only [ratDen]
    have e1 : (((x1.1.toNat - 1 + 1 : Nat) : Int)) = x1.1 := by omega
    have e2 : (((x2.1.toNat - 1 + 1 : Nat) : Int)) = x2.1 := by omega
    rw [e1, e2, Int.mul_comm _ x2.1, Int.mul_comm _ x1.1]; exact hx.symm
  · have h2np : ¬ 0 < x2.1 := fun h => h1p (hsign_pos.mpr h)
    rw [if_neg h1p, if_neg h2np]
    by_cases h1n : x1.1 < 0
    · have h2n : x2.1 < 0 := hsign_neg.mp h1n
      rw [if_pos h1n, if_pos h2n]; dsimp only [ratDen]
      have e1 : ((((-x1.1).toNat - 1 + 1 : Nat) : Int)) = -x1.1 := by omega
      have e2 : ((((-x2.1).toNat - 1 + 1 : Nat) : Int)) = -x2.1 := by omega
      rw [e1, e2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm _ x2.1, Int.mul_comm _ x1.1]
      exact hx.symm
    · have h2nn : ¬ x2.1 < 0 := fun h => h1n (hsign_neg.mpr h)
      rw [if_neg h1n, if_neg h2nn]

private def ratZero : RatQ := Quotient.mk ratSetoid (0, 0)
private def ratOne : RatQ := Quotient.mk ratSetoid (1, 0)
private def ratAdd : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun x y => Quotient.mk ratSetoid (ratAddRaw x y))
    (fun _ _ _ _ hx hy => Quotient.sound (ratAddRaw_wd hx hy))
private def ratNeg : RatQ → RatQ :=
  Quotient.lift (fun x => Quotient.mk ratSetoid (ratNegRaw x))
    (fun _ _ hx => Quotient.sound (ratNegRaw_wd hx))
private def ratMul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun x y => Quotient.mk ratSetoid (ratMulRaw x y))
    (fun _ _ _ _ hx hy => Quotient.sound (ratMulRaw_wd hx hy))
private def ratInv : RatQ → RatQ :=
  Quotient.lift (fun x => Quotient.mk ratSetoid (ratInvRaw x))
    (fun _ _ hx => Quotient.sound (ratInvRaw_wd hx))

private def ratCmpRaw (x y : Int × Nat) : Ordering :=
  compare (x.1 * ratDen y.2) (y.1 * ratDen x.2)

private theorem ratCmpRaw_wd {x1 x2 y1 y2 : Int × Nat}
    (hx : ratRel x1 x2) (hy : ratRel y1 y2) : ratCmpRaw x1 y1 = ratCmpRaw x2 y2 := by
  unfold ratRel at hx hy; unfold ratCmpRaw
  have hd1 := ratDen_pos x1.2
  have hd2 := ratDen_pos x2.2
  have he1 := ratDen_pos y1.2
  have he2 := ratDen_pos y2.2
  have hmul : (x1.1 * ratDen y1.2) * (ratDen x2.2 * ratDen y2.2) =
      (x2.1 * ratDen y2.2) * (ratDen x1.2 * ratDen y1.2) := by
    calc (x1.1 * ratDen y1.2) * (ratDen x2.2 * ratDen y2.2)
        = (x1.1 * ratDen x2.2) * (ratDen y1.2 * ratDen y2.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (ratDen y1.2) (ratDen x2.2), ← Int.mul_assoc]
      _ = (x2.1 * ratDen x1.2) * (ratDen y1.2 * ratDen y2.2) := by rw [hx]
      _ = (x2.1 * ratDen y2.2) * (ratDen x1.2 * ratDen y1.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (ratDen y1.2) (ratDen y2.2),
              Int.mul_left_comm (ratDen x1.2) (ratDen y2.2), ← Int.mul_assoc]
  have hmul2 : (y1.1 * ratDen x1.2) * (ratDen x2.2 * ratDen y2.2) =
      (y2.1 * ratDen x2.2) * (ratDen x1.2 * ratDen y1.2) := by
    calc (y1.1 * ratDen x1.2) * (ratDen x2.2 * ratDen y2.2)
        = (y1.1 * ratDen y2.2) * (ratDen x1.2 * ratDen x2.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (ratDen x2.2) (ratDen y2.2),
              Int.mul_left_comm (ratDen x1.2) (ratDen y2.2), ← Int.mul_assoc]
      _ = (y2.1 * ratDen y1.2) * (ratDen x1.2 * ratDen x2.2) := by rw [hy]
      _ = (y2.1 * ratDen x2.2) * (ratDen x1.2 * ratDen y1.2) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (ratDen x1.2) (ratDen x2.2),
              Int.mul_left_comm (ratDen y1.2) (ratDen x2.2), Int.mul_comm (ratDen y1.2) (ratDen x1.2), ← Int.mul_assoc]
  have hp1 : 0 < ratDen x2.2 * ratDen y2.2 := Int.mul_pos hd2 he2
  have hp2 : 0 < ratDen x1.2 * ratDen y1.2 := Int.mul_pos hd1 he1
  have hlt : x1.1 * ratDen y1.2 < y1.1 * ratDen x1.2 ↔ x2.1 * ratDen y2.2 < y2.1 * ratDen x2.2 := by
    constructor
    · intro h
      have h1 := Int.mul_lt_mul_of_pos_right h hp1
      rw [hmul, hmul2] at h1
      exact Int.lt_of_mul_lt_mul_right h1 (by omega)
    · intro h
      have h1 := Int.mul_lt_mul_of_pos_right h hp2
      rw [← hmul, ← hmul2] at h1
      exact Int.lt_of_mul_lt_mul_right h1 (by omega)
  have heq : x1.1 * ratDen y1.2 = y1.1 * ratDen x1.2 ↔ x2.1 * ratDen y2.2 = y2.1 * ratDen x2.2 := by
    constructor
    · intro h
      have h1 : (x1.1 * ratDen y1.2) * (ratDen x2.2 * ratDen y2.2) =
          (y1.1 * ratDen x1.2) * (ratDen x2.2 * ratDen y2.2) := congrArg (· * _) h
      rw [hmul, hmul2] at h1
      exact Int.eq_of_mul_eq_mul_right (by omega) h1
    · intro h
      have h1 : (x2.1 * ratDen y2.2) * (ratDen x1.2 * ratDen y1.2) =
          (y2.1 * ratDen x2.2) * (ratDen x1.2 * ratDen y1.2) := congrArg (· * _) h
      rw [← hmul, ← hmul2] at h1
      exact Int.eq_of_mul_eq_mul_right (by omega) h1
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : x1.1 * ratDen y1.2 < y1.1 * ratDen x1.2
  · rw [if_pos h1, if_pos (hlt.mp h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (hlt.mpr h))]
    by_cases h2 : x1.1 * ratDen y1.2 = y1.1 * ratDen x1.2
    · rw [if_pos h2, if_pos (heq.mp h2)]
    · rw [if_neg h2, if_neg (fun h => h2 (heq.mpr h))]

private def ratCmp : RatQ → RatQ → Ordering :=
  Quotient.lift₂ ratCmpRaw (fun _ _ _ _ hx hy => ratCmpRaw_wd hx hy)

private def ratLt (x y : RatQ) : Prop := ratCmp x y = Ordering.lt

private theorem ratLt_mk (x y : Int × Nat) :
    ratLt (Quotient.mk ratSetoid x) (Quotient.mk ratSetoid y) ↔
      x.1 * ratDen y.2 < y.1 * ratDen x.2 := by
  change ratCmpRaw x y = Ordering.lt ↔ _
  unfold ratCmpRaw; simp only [compare, compareOfLessAndEq]
  by_cases h : x.1 * ratDen y.2 < y.1 * ratDen x.2
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    by_cases he : x.1 * ratDen y.2 = y.1 * ratDen x.2
    · rw [if_pos he]; exact ⟨fun h1 => (by cases h1), fun h1 => False.elim (h h1)⟩
    · rw [if_neg he]; exact ⟨fun h1 => (by cases h1), fun h1 => False.elim (h h1)⟩

private def ratOrderedField : OrderedField where
  F := RatQ
  zero := ratZero
  one := ratOne
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  inv := ratInv
  lt := ratLt
  cmp := ratCmp
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound; change ratRel _ _
    unfold ratRel ratAddRaw; dsimp only
    simp only [ratDen_mulDen]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have t1 : x.1 * ratDen y.2 * ratDen z.2 * (ratDen x.2 * (ratDen y.2 * ratDen z.2)) =
        x.1 * (ratDen y.2 * ratDen z.2) * (ratDen x.2 * ratDen y.2 * ratDen z.2) := by
      simp only [Int.mul_assoc]
    have t2 : y.1 * ratDen x.2 * ratDen z.2 * (ratDen x.2 * (ratDen y.2 * ratDen z.2)) =
        y.1 * ratDen z.2 * ratDen x.2 * (ratDen x.2 * ratDen y.2 * ratDen z.2) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm (ratDen x.2) (ratDen z.2)]
    have t3 : z.1 * (ratDen x.2 * ratDen y.2) * (ratDen x.2 * (ratDen y.2 * ratDen z.2)) =
        z.1 * ratDen y.2 * ratDen x.2 * (ratDen x.2 * ratDen y.2 * ratDen z.2) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm (ratDen x.2) (ratDen y.2)]
    rw [t1, t2, t3, Int.add_assoc]
  add_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound; change ratRel _ _
    unfold ratRel ratAddRaw; dsimp only
    rw [ratDen_mulDen, ratDen_mulDen, Int.mul_comm (ratDen y.2) (ratDen x.2), Int.add_comm]
  zero_add := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound; change ratRel _ _
    unfold ratRel ratAddRaw; dsimp only
    rw [ratDen_mulDen]; unfold ratDen; simp only [Int.zero_mul, Int.zero_add, Nat.zero_add, Int.natCast_one, Int.mul_one, Int.one_mul]
  add_neg := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound; change ratRel _ _
    unfold ratRel ratAddRaw ratNegRaw; dsimp only
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound; change ratRel _ _
    unfold ratRel ratMulRaw; dsimp only
    simp only [ratDen_mulDen]
    simp only [Int.mul_assoc]
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound; change ratRel _ _
    unfold ratRel ratMulRaw; dsimp only
    rw [ratDen_mulDen, ratDen_mulDen, Int.mul_comm x.1 y.1, Int.mul_comm (ratDen y.2) (ratDen x.2)]
  one_mul := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound; change ratRel _ _
    unfold ratRel ratMulRaw; dsimp only
    rw [ratDen_mulDen]; unfold ratDen; simp only [Nat.zero_add, Int.natCast_one, Int.one_mul]
  left_distrib := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound; change ratRel _ _
    unfold ratRel ratAddRaw ratMulRaw; dsimp only
    simp only [ratDen_mulDen]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have t1 : x.1 * (y.1 * ratDen z.2) * (ratDen x.2 * ratDen y.2 * (ratDen x.2 * ratDen z.2)) =
        x.1 * y.1 * (ratDen x.2 * ratDen z.2) * (ratDen x.2 * (ratDen y.2 * ratDen z.2)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (ratDen z.2) (ratDen x.2),
          Int.mul_left_comm (ratDen y.2) (ratDen x.2)]
    have t2 : x.1 * (z.1 * ratDen y.2) * (ratDen x.2 * ratDen y.2 * (ratDen x.2 * ratDen z.2)) =
        x.1 * z.1 * (ratDen x.2 * ratDen y.2) * (ratDen x.2 * (ratDen y.2 * ratDen z.2)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (ratDen y.2) (ratDen x.2),
          Int.mul_left_comm (ratDen y.2) (ratDen x.2)]
    rw [t1, t2]
  zero_ne_one := by
    intro h
    have hr : ratRel (0, 0) (1, 0) := Quotient.exact h
    unfold ratRel ratDen at hr; dsimp only at hr; omega
  mul_inv := by
    intro a ha
    refine Quotient.inductionOn a (fun x hx => ?_) ha
    have hne : x.1 ≠ 0 := by
      intro h0; apply hx; apply Quotient.sound; change ratRel _ _
      unfold ratRel; dsimp only; rw [h0, Int.zero_mul, Int.zero_mul]
    apply Quotient.sound; change ratRel _ _
    unfold ratRel ratMulRaw ratInvRaw
    by_cases hpos : 0 < x.1
    · rw [if_pos hpos]; dsimp only
      rw [ratDen_mulDen]; unfold ratDen
      have e1 : (((x.1.toNat - 1 + 1 : Nat) : Int)) = x.1 := by omega
      rw [e1, Int.mul_comm _ x.1]; simp only [Nat.zero_add, Int.natCast_one, Int.mul_one, Int.one_mul]
    · have hneg : x.1 < 0 := by omega
      rw [if_neg hpos, if_pos hneg]; dsimp only
      rw [ratDen_mulDen]; unfold ratDen
      have e1 : ((((-x.1).toNat - 1 + 1 : Nat) : Int)) = -x.1 := by omega
      rw [e1, Int.mul_neg, Int.mul_neg, Int.mul_comm x.1]; simp only [Nat.zero_add, Int.natCast_one, Int.mul_one, Int.one_mul]
  lt_irrefl := by
    intro a h
    refine Quotient.inductionOn a (fun x hx => ?_) h
    have := (ratLt_mk x x).mp hx; omega
  lt_trans := by
    intro a b c hab hbc
    refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_) hab hbc
    have h1' := (ratLt_mk x y).mp h1
    have h2' := (ratLt_mk y z).mp h2
    apply (ratLt_mk x z).mpr
    have m1 := Int.mul_lt_mul_of_pos_right h1' (ratDen_pos z.2)
    have m2 := Int.mul_lt_mul_of_pos_right h2' (ratDen_pos x.2)
    have eqy : y.1 * ratDen x.2 * ratDen z.2 = y.1 * ratDen z.2 * ratDen x.2 := by
      rw [Int.mul_assoc, Int.mul_comm (ratDen x.2), ← Int.mul_assoc]
    rw [eqy] at m1
    have htr := Int.lt_trans m1 m2
    have eq1 : x.1 * ratDen y.2 * ratDen z.2 = (x.1 * ratDen z.2) * ratDen y.2 := by
      rw [Int.mul_assoc, Int.mul_comm (ratDen y.2), ← Int.mul_assoc]
    have eq2 : z.1 * ratDen y.2 * ratDen x.2 = (z.1 * ratDen x.2) * ratDen y.2 := by
      rw [Int.mul_assoc, Int.mul_comm (ratDen y.2), ← Int.mul_assoc]
    rw [eq1, eq2] at htr
    exact Int.lt_of_mul_lt_mul_right htr (by have := ratDen_pos y.2; omega)
  add_lt_add_left := by
    intro a b c hab
    refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) hab
    have h' := (ratLt_mk x y).mp h
    apply (ratLt_mk (ratAddRaw z x) (ratAddRaw z y)).mpr
    unfold ratAddRaw; dsimp only
    rw [ratDen_mulDen, ratDen_mulDen, Int.add_mul, Int.add_mul]
    have eqz : z.1 * ratDen x.2 * (ratDen z.2 * ratDen y.2) =
        z.1 * ratDen y.2 * (ratDen z.2 * ratDen x.2) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (ratDen x.2) (ratDen z.2),
          Int.mul_left_comm (ratDen y.2) (ratDen z.2),
          Int.mul_comm (ratDen x.2) (ratDen y.2)]
    rw [eqz]
    have hpos : 0 < ratDen z.2 * ratDen z.2 := Int.mul_pos (ratDen_pos z.2) (ratDen_pos z.2)
    have hlt := Int.mul_lt_mul_of_pos_right h' hpos
    have e1 : x.1 * ratDen z.2 * (ratDen z.2 * ratDen y.2) =
        x.1 * ratDen y.2 * (ratDen z.2 * ratDen z.2) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (ratDen z.2) (ratDen y.2), Int.mul_left_comm (ratDen z.2) (ratDen y.2), ← Int.mul_assoc]
    have e2 : y.1 * ratDen z.2 * (ratDen z.2 * ratDen x.2) =
        y.1 * ratDen x.2 * (ratDen z.2 * ratDen z.2) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (ratDen z.2) (ratDen x.2), Int.mul_left_comm (ratDen z.2) (ratDen x.2), ← Int.mul_assoc]
    rw [e1, e2]; exact Int.add_lt_add_left hlt _
  mul_pos := by
    intro a b ha hb
    refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
    have hx' := (ratLt_mk (0, 0) x).mp hx
    have hy' := (ratLt_mk (0, 0) y).mp hy
    apply (ratLt_mk (0, 0) (ratMulRaw x y)).mpr
    unfold ratMulRaw ratDen at hx' hy' ⊢; dsimp only at hx' hy' ⊢
    have hxp : 0 < x.1 := by omega
    have hyp : 0 < y.1 := by omega
    have hm : 0 < x.1 * y.1 := Int.mul_pos hxp hyp
    omega
  cmp_lt := fun _ _ => Iff.rfl
  cmp_eq := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    change ratCmpRaw x y = Ordering.eq ↔ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y
    unfold ratCmpRaw; simp only [compare, compareOfLessAndEq]
    constructor
    · intro h
      by_cases h1 : x.1 * ratDen y.2 < y.1 * ratDen x.2
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h
        by_cases h2 : x.1 * ratDen y.2 = y.1 * ratDen x.2
        · exact Quotient.sound h2
        · rw [if_neg h2] at h; cases h
    · intro h
      have hr : x.1 * ratDen y.2 = y.1 * ratDen x.2 := Quotient.exact h
      rw [if_neg (by omega), if_pos hr]
  cmp_gt := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    change ratCmpRaw x y = Ordering.gt ↔ ratLt (Quotient.mk ratSetoid y) (Quotient.mk ratSetoid x)
    rw [ratLt_mk]
    unfold ratCmpRaw; simp only [compare, compareOfLessAndEq]
    by_cases h1 : x.1 * ratDen y.2 < y.1 * ratDen x.2
    · rw [if_pos h1]; exact ⟨fun h => (by cases h), fun h => by omega⟩
    · rw [if_neg h1]
      by_cases h2 : x.1 * ratDen y.2 = y.1 * ratDen x.2
      · rw [if_pos h2]; exact ⟨fun h => (by cases h), fun h => by omega⟩
      · rw [if_neg h2]; exact ⟨fun _ => by omega, fun _ => rfl⟩

/-! ### Part 3: Quadratic Galois Extensions `QuadExt K d` & Complexification -/

private theorem qe_isField (K : OrderedField) (d : K.F) (hd : IsNonSquare K d) :
    IsQuadField K d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩; unfold qeAdd; dsimp only; rw [K.add_assoc, K.add_assoc]
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩; unfold qeAdd; dsimp only; rw [K.add_comm x1, K.add_comm x2]
  · rintro ⟨x1, x2⟩; unfold qeAdd qeZero; dsimp only; rw [K.zero_add, K.zero_add]
  · rintro ⟨x1, x2⟩; unfold qeAdd qeNeg qeZero; dsimp only; rw [K.add_neg, K.add_neg]
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩; unfold qeMul; dsimp only; apply Prod.ext
    · dsimp only; simp only [K.left_distrib, of_right_distrib, K.mul_assoc]
      have c1 : K.mul x2 (K.mul y2 (K.mul d z1)) = K.mul x2 (K.mul y2 (K.mul z1 d)) := by
        rw [K.mul_comm d z1]
      rw [c1, K.add_assoc, K.add_assoc]; congr 1
      rw [K.add_comm (K.mul x2 (K.mul y2 (K.mul z1 d))), K.add_assoc]
    · dsimp only; simp only [K.left_distrib, of_right_distrib, K.mul_assoc]
      have c2 : K.mul x2 (K.mul y2 (K.mul d z2)) = K.mul x2 (K.mul y2 (K.mul z2 d)) := by
        rw [K.mul_comm d z2]
      rw [c2, K.add_assoc, K.add_assoc]; congr 1
      rw [K.add_comm (K.mul x2 (K.mul y1 z1)), K.add_comm, K.add_assoc]; congr 1
      rw [K.add_comm]
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩; unfold qeMul; dsimp only; apply Prod.ext
    · dsimp only; rw [K.mul_comm x1 y1, K.mul_comm x2 y2]
    · dsimp only; rw [K.mul_comm x1 y2, K.mul_comm x2 y1, K.add_comm]
  · rintro ⟨x1, x2⟩; unfold qeMul qeOne; dsimp only
    rw [K.one_mul, K.one_mul, of_zero_mul, of_zero_mul, of_zero_mul, of_add_zero, of_add_zero]
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩; unfold qeMul qeAdd; dsimp only; apply Prod.ext
    · dsimp only; simp only [K.left_distrib, of_right_distrib]
      rw [K.add_assoc, K.add_assoc]; congr 1
      rw [← K.add_assoc, K.add_comm (K.mul (K.mul x2 y2) d), K.add_assoc, K.add_assoc,
          K.add_comm (K.mul (K.mul x2 y2) d)]
    · dsimp only; simp only [K.left_distrib]
      rw [K.add_assoc, K.add_assoc]; congr 1
      rw [← K.add_assoc, K.add_comm (K.mul x2 y1), K.add_assoc, K.add_assoc,
          K.add_comm (K.mul x2 y1)]
  · intro h; exact K.zero_ne_one (congrArg Prod.fst h)
  · rintro ⟨x1, x2⟩ hx
    let norm := K.add (K.mul x1 x1) (K.neg (K.mul (K.mul x2 x2) d))
    have hnorm : norm ≠ K.zero := by
      intro h0
      rcases of_decEq K x2 K.zero with hb0 | hbne
      · have ha0 : x1 ≠ K.zero := fun ha => hx (Prod.ext ha hb0)
        have : norm = K.mul x1 x1 := by
          dsimp only [norm]; rw [hb0, of_mul_zero, of_zero_mul, of_neg_zero, of_add_zero]
        rw [this] at h0
        exact of_lt_ne K (of_sq_pos K ha0) h0.symm
      · have hsq : K.mul x1 x1 = K.mul (K.mul x2 x2) d := by
          have := congrArg K.neg (of_neg_unique K h0)
          rw [of_neg_neg, of_neg_neg] at this; exact this.symm
        apply hd (K.mul x1 (K.inv x2))
        calc K.mul (K.mul x1 (K.inv x2)) (K.mul x1 (K.inv x2))
            = K.mul (K.mul x1 x1) (K.mul (K.inv x2) (K.inv x2)) := by
              rw [K.mul_assoc, ← K.mul_assoc (K.inv x2) x1, K.mul_comm (K.inv x2) x1,
                  K.mul_assoc x1 (K.inv x2), ← K.mul_assoc]
          _ = K.mul (K.mul (K.mul x2 x2) d) (K.mul (K.inv x2) (K.inv x2)) := by rw [hsq]
          _ = K.mul d (K.mul (K.mul x2 (K.inv x2)) (K.mul x2 (K.inv x2))) := by
              rw [K.mul_comm (K.mul x2 x2) d, K.mul_assoc]; congr 1
              rw [K.mul_assoc, ← K.mul_assoc x2 (K.inv x2), K.mul_comm x2 (K.inv x2),
                  K.mul_assoc, ← K.mul_assoc x2 (K.inv x2), K.mul_comm (K.inv x2) x2]
          _ = d := by rw [K.mul_inv x2 hbne, K.one_mul, of_mul_one]
    refine ⟨(K.mul x1 (K.inv norm), K.mul (K.neg x2) (K.inv norm)), ?_⟩
    unfold qeMul qeOne; dsimp only; apply Prod.ext
    · dsimp only
      have h1 : K.add (K.mul x1 (K.mul x1 (K.inv norm)))
          (K.mul (K.mul x2 (K.mul (K.neg x2) (K.inv norm))) d) =
          K.mul norm (K.inv norm) := by
        dsimp only [norm]
        rw [of_right_distrib, of_neg_mul]
        congr 1
        · rw [← K.mul_assoc]
        · calc K.mul (K.mul x2 (K.neg (K.mul x2 (K.inv norm)))) d
              = K.mul (K.neg (K.mul x2 (K.mul x2 (K.inv norm)))) d := by rw [of_mul_neg]
            _ = K.neg (K.mul (K.mul x2 (K.mul x2 (K.inv norm))) d) := by rw [of_neg_mul]
            _ = K.neg (K.mul (K.mul (K.mul x2 x2) d) (K.inv norm)) := by
                congr 1; rw [← K.mul_assoc x2 x2, K.mul_assoc, K.mul_comm (K.inv norm) d, ← K.mul_assoc]
            _ = K.mul (K.neg (K.mul (K.mul x2 x2) d)) (K.inv norm) := (of_neg_mul K _ _).symm
      rw [h1, K.mul_inv norm hnorm]
    · dsimp only
      rw [of_neg_mul, of_mul_neg, ← K.mul_assoc, ← K.mul_assoc, K.mul_comm x2 x1,
          of_neg_add]

private theorem qe_conj_aut (K : OrderedField) (d : K.F) : IsQuadKAut K d (qeConj K d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold qeConj qeOne; dsimp only; rw [of_neg_zero]
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩; unfold qeConj qeAdd; dsimp only; rw [of_neg_add_distrib]
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩; unfold qeConj qeMul; dsimp only; apply Prod.ext
    · dsimp only; rw [of_neg_mul_neg]
    · dsimp only; rw [of_mul_neg, of_neg_mul, of_neg_add_distrib]
  · intro a; unfold qeConj qeEmbed; dsimp only; rw [of_neg_zero]

private theorem qe_conj_invol (K : OrderedField) (d : K.F) (x : QuadExt K d) :
    qeConj K d (qeConj K d x) = x := by
  rcases x with ⟨x1, x2⟩; unfold qeConj; dsimp only; rw [of_neg_neg]

private theorem qe_conj_ne_id (K : OrderedField) (d : K.F) :
    ∃ x : QuadExt K d, qeConj K d x ≠ x := by
  refine ⟨(K.zero, K.one), fun h => ?_⟩
  have h1 : K.neg K.one = K.one := congrArg Prod.snd h
  have h2 : K.add K.one K.one = K.zero := by
    calc K.add K.one K.one = K.add K.one (K.neg K.one) := congrArg (K.add K.one) h1.symm
      _ = K.zero := K.add_neg K.one
  exact K.zero_ne_one (of_add_self_eq_zero K h2).symm

private theorem qe_conj_fixed_iff (K : OrderedField) (d : K.F) (x : QuadExt K d) :
    qeConj K d x = x ↔ x.2 = K.zero := by
  rcases x with ⟨x1, x2⟩
  constructor
  · intro h
    have h2 : K.neg x2 = x2 := congrArg Prod.snd h
    have h3 : K.add x2 x2 = K.zero := by
      calc K.add x2 x2 = K.add x2 (K.neg x2) := congrArg (K.add x2) h2.symm
        _ = K.zero := K.add_neg x2
    exact of_add_self_eq_zero K h3
  · intro h; dsimp only at h; change (x1, K.neg x2) = (x1, x2); rw [h, of_neg_zero]

private theorem qe_galois_group (K : OrderedField) (d : K.F) (hd : IsNonSquare K d)
    (σ : QuadExt K d → QuadExt K d) (hσ : IsQuadKAut K d σ) :
    (∀ x, σ x = x) ∨ (∀ x, σ x = qeConj K d x) := by
  rcases hσ with ⟨_, hadd, hmul, hembed⟩
  let g : QuadExt K d := (K.zero, K.one)
  let u := (σ g).1
  let v := (σ g).2
  have hsq_gen : qeMul K d g g = qeEmbed K d d := by
    unfold qeMul qeEmbed; dsimp only [g]
    rw [of_mul_zero, K.one_mul, K.one_mul, K.zero_add, of_zero_mul, of_mul_zero, K.zero_add]
  have hsq : qeMul K d (u, v) (u, v) = qeEmbed K d d := by
    have hsg : (u, v) = σ g := rfl
    rw [hsg, ← hmul g g, hsq_gen, hembed]
  have h1 : K.add (K.mul u u) (K.mul (K.mul v v) d) = d := congrArg Prod.fst hsq
  have h2 : K.add (K.mul u v) (K.mul v u) = K.zero := congrArg Prod.snd hsq
  rw [K.mul_comm v u] at h2
  have huv : K.mul u v = K.zero := of_add_self_eq_zero K h2
  have hu0 : u = K.zero := by
    rcases of_mul_eq_zero K huv with hu | hv
    · exact hu
    · exfalso
      rw [hv, of_mul_zero, of_zero_mul, of_add_zero] at h1
      exact hd u h1
  rw [hu0, of_mul_zero, K.zero_add] at h1
  have hd0 : d ≠ K.zero := fun h0 => hd K.zero (by rw [of_mul_zero, h0])
  have hvsq : K.mul v v = K.one := by
    have := congrArg (K.mul (K.inv d)) h1
    rw [K.mul_comm (K.inv d), K.mul_assoc, K.mul_inv d hd0, of_mul_one, of_inv_mul K hd0] at this
    exact this
  have hfact : K.mul (K.add v (K.neg K.one)) (K.add v K.one) = K.zero := by
    rw [K.left_distrib, of_right_distrib, of_right_distrib, hvsq, of_mul_one, of_neg_mul,
        K.one_mul, of_neg_mul, K.one_mul]
    rw [K.add_assoc, ← K.add_assoc (K.neg v) v, of_neg_add, K.zero_add, K.add_neg]
  have hdecomp : ∀ x1 x2 : K.F,
      σ (x1, x2) = qeAdd K d (qeEmbed K d x1) (qeMul K d (qeEmbed K d x2) (u, v)) := by
    intro x1 x2
    have hx : ((x1, x2) : QuadExt K d) = qeAdd K d (qeEmbed K d x1) (qeMul K d (qeEmbed K d x2) g) := by
      unfold qeAdd qeEmbed qeMul; dsimp only [g]
      rw [of_mul_zero, of_zero_mul, of_zero_mul, of_add_zero, of_add_zero, of_mul_one,
          of_zero_mul, of_add_zero, K.zero_add]
    calc σ (x1, x2)
        = σ (qeAdd K d (qeEmbed K d x1) (qeMul K d (qeEmbed K d x2) g)) := congrArg σ hx
      _ = qeAdd K d (σ (qeEmbed K d x1)) (σ (qeMul K d (qeEmbed K d x2) g)) := hadd _ _
      _ = qeAdd K d (qeEmbed K d x1) (qeMul K d (qeEmbed K d x2) (u, v)) := by
          rw [hmul, hembed, hembed]; rfl
  rcases of_mul_eq_zero K hfact with hvm1 | hvp1
  · left; rintro ⟨x1, x2⟩
    have hv1 : v = K.one := by
      rw [K.add_comm] at hvm1
      have h' := of_neg_unique K hvm1
      rw [of_neg_neg] at h'; exact h'
    rw [hdecomp x1 x2, hu0, hv1]
    unfold qeAdd qeEmbed qeMul; dsimp only
    rw [of_mul_zero, of_zero_mul, of_zero_mul, of_add_zero, of_add_zero, of_mul_one,
        of_zero_mul, of_add_zero, K.zero_add]
  · right; rintro ⟨x1, x2⟩
    have hvn1 : v = K.neg K.one := by
      rw [K.add_comm] at hvp1; exact of_neg_unique K hvp1
    rw [hdecomp x1 x2, hu0, hvn1]
    unfold qeAdd qeEmbed qeMul qeConj; dsimp only
    rw [of_mul_zero, of_zero_mul, of_zero_mul, of_add_zero, of_add_zero, of_mul_neg,
        of_mul_one, of_zero_mul, of_add_zero, K.zero_add]

private theorem qe_complex_not_formallyReal (K : OrderedField) :
    ¬ IsFormallyReal (qeZero K (K.neg K.one)) (qeOne K (K.neg K.one))
        (qeAdd K (K.neg K.one)) (qeNeg K (K.neg K.one)) (qeMul K (K.neg K.one)) := by
  intro hfr; apply hfr
  have hsq : qeAdd K (K.neg K.one) (qeZero K (K.neg K.one))
      (qeMul K (K.neg K.one) (K.zero, K.one) (K.zero, K.one)) = qeNeg K (K.neg K.one) (qeOne K (K.neg K.one)) := by
    unfold qeAdd qeZero qeMul qeNeg qeOne; dsimp only
    rw [of_mul_zero, K.one_mul, K.one_mul, K.zero_add, K.zero_add, of_zero_mul, of_mul_zero,
        K.zero_add, K.zero_add, of_neg_zero]
  rw [← hsq]
  exact SumOfSquares.add_sq _ (K.zero, K.one) SumOfSquares.zero

/-! ### Part 4: Polynomial Domain `PolyQ F` & Ordered Rational Function Field `RatFunc F` -/

private def pCoeff (F : OrderedField) : List F.F → Nat → F.F
  | [], _ => F.zero
  | c :: _, 0 => c
  | _ :: cs, n + 1 => pCoeff F cs n

private def pEq (F : OrderedField) (p q : List F.F) : Prop :=
  ∀ n : Nat, pCoeff F p n = pCoeff F q n

private theorem pEq_refl (F : OrderedField) (p : List F.F) : pEq F p p := fun _ => rfl
private theorem pEq_symm (F : OrderedField) {p q : List F.F} (h : pEq F p q) : pEq F q p :=
  fun n => (h n).symm
private theorem pEq_trans (F : OrderedField) {p q r : List F.F}
    (h1 : pEq F p q) (h2 : pEq F q r) : pEq F p r :=
  fun n => Eq.trans (h1 n) (h2 n)

private def polySetoid (F : OrderedField) : Setoid (List F.F) where
  r := pEq F
  iseqv := ⟨pEq_refl F, pEq_symm F, pEq_trans F⟩

private def PolyQ (F : OrderedField) : Type := Quotient (polySetoid F)

private def pAdd (F : OrderedField) : List F.F → List F.F → List F.F
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => F.add a b :: pAdd F ps qs

private theorem pCoeff_add (F : OrderedField) (p q : List F.F) (n : Nat) :
    pCoeff F (pAdd F p q) n = F.add (pCoeff F p n) (pCoeff F q n) := by
  induction p generalizing q n with
  | nil => simp only [pAdd, pCoeff, F.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp only [pAdd, pCoeff, of_add_zero]
    | cons b qs =>
      cases n with
      | zero => rfl
      | succ k => exact ih qs k

private def pNeg (F : OrderedField) : List F.F → List F.F
  | [] => []
  | a :: ps => F.neg a :: pNeg F ps

private theorem pCoeff_neg (F : OrderedField) (p : List F.F) (n : Nat) :
    pCoeff F (pNeg F p) n = F.neg (pCoeff F p n) := by
  induction p generalizing n with
  | nil => simp only [pNeg, pCoeff, of_neg_zero]
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

private def pScale (F : OrderedField) (c : F.F) : List F.F → List F.F
  | [] => []
  | a :: ps => F.mul c a :: pScale F c ps

private theorem pCoeff_scale (F : OrderedField) (c : F.F) (p : List F.F) (n : Nat) :
    pCoeff F (pScale F c p) n = F.mul c (pCoeff F p n) := by
  induction p generalizing n with
  | nil => simp only [pScale, pCoeff, of_mul_zero]
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

private def pMul (F : OrderedField) : List F.F → List F.F → List F.F
  | [], _ => []
  | c :: cs, q => pAdd F (pScale F c q) (F.zero :: pMul F cs q)

private def finSumF (F : OrderedField) (g : Nat → F.F) : Nat → F.F
  | 0 => F.zero
  | n + 1 => F.add (finSumF F g n) (g n)

private theorem finSumF_congr (F : OrderedField) (f g : Nat → F.F) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : finSumF F f n = finSumF F g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSumF
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem finSumF_succ_shift (F : OrderedField) (g : Nat → F.F) (n : Nat) :
    finSumF F g (n + 1) = F.add (g 0) (finSumF F (fun i => g (i + 1)) n) := by
  induction n with
  | zero => change F.add F.zero (g 0) = F.add (g 0) F.zero; rw [F.zero_add, of_add_zero]
  | succ k ih =>
    change F.add (finSumF F g (k + 1)) (g (k + 1)) =
      F.add (g 0) (F.add (finSumF F (fun i => g (i + 1)) k) (g (k + 1)))
    rw [ih, F.add_assoc]

private theorem finSumF_add (F : OrderedField) (f g : Nat → F.F) (n : Nat) :
    finSumF F (fun i => F.add (f i) (g i)) n = F.add (finSumF F f n) (finSumF F g n) := by
  induction n with
  | zero => unfold finSumF; rw [F.zero_add]
  | succ k ih =>
    unfold finSumF; rw [ih]
    rw [F.add_assoc, ← F.add_assoc (finSumF F g k), F.add_comm (finSumF F g k),
        F.add_assoc (f k), ← F.add_assoc]

private theorem finSumF_zero (F : OrderedField) (g : Nat → F.F) (n : Nat)
    (h : ∀ i, i < n → g i = F.zero) : finSumF F g n = F.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSumF
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), F.zero_add]

private theorem finSumF_mul_left (F : OrderedField) (c : F.F) (g : Nat → F.F) (n : Nat) :
    F.mul c (finSumF F g n) = finSumF F (fun i => F.mul c (g i)) n := by
  induction n with
  | zero => unfold finSumF; exact of_mul_zero F c
  | succ k ih => unfold finSumF; rw [F.left_distrib, ih]

private theorem finSumF_mul_right (F : OrderedField) (g : Nat → F.F) (c : F.F) (n : Nat) :
    F.mul (finSumF F g n) c = finSumF F (fun i => F.mul (g i) c) n := by
  rw [F.mul_comm, finSumF_mul_left]
  exact finSumF_congr F _ _ n (fun i _ => F.mul_comm c (g i))

private theorem finSumF_rev (F : OrderedField) (g : Nat → F.F) (n : Nat) :
    finSumF F g (n + 1) = finSumF F (fun i => g (n - i)) (n + 1) := by
  induction n generalizing g with
  | zero => unfold finSumF; rfl
  | succ k ih =>
    rw [finSumF_succ_shift F g (k + 1)]
    have h1 : finSumF F (fun i => g (k + 1 - i)) (k + 2) =
        F.add (finSumF F (fun i => g (k + 1 - i)) (k + 1)) (g 0) := by
      change F.add (finSumF F (fun i => g (k + 1 - i)) (k + 1)) (g (k + 1 - (k + 1))) = _
      rw [Nat.sub_self]
    rw [h1, F.add_comm]
    congr 1
    rw [ih (fun i => g (i + 1))]
    apply finSumF_congr F _ _ (k + 1)
    intro i hi
    have hsub : k - i + 1 = k + 1 - i := by omega
    rw [hsub]

private theorem finSumF_swap (F : OrderedField) (f : Nat → Nat → F.F) (m n : Nat) :
    finSumF F (fun i => finSumF F (fun j => f i j) n) m =
      finSumF F (fun j => finSumF F (fun i => f i j) m) n := by
  induction m with
  | zero =>
    change F.zero = finSumF F (fun _ => F.zero) n
    symm; exact finSumF_zero F _ n (fun _ _ => rfl)
  | succ k ih =>
    change F.add (finSumF F (fun i => finSumF F (fun j => f i j) n) k) (finSumF F (fun j => f k j) n) = _
    rw [ih, ← finSumF_add]; rfl

private theorem finSumF_extend (F : OrderedField) (g : Nat → F.F) (m n : Nat) (hle : m ≤ n)
    (h0 : ∀ i, m ≤ i → i < n → g i = F.zero) : finSumF F g n = finSumF F g m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]
  | succ k ih =>
    by_cases hmk : m ≤ k
    · change F.add (finSumF F g k) (g k) = finSumF F g m
      rw [ih hmk (fun i hi1 hi2 => h0 i hi1 (Nat.lt_succ_of_lt hi2)),
          h0 k hmk (Nat.lt_succ_self k), of_add_zero]
    · have : m = k + 1 := by omega
      rw [this]

private theorem finSumF_single (F : OrderedField) (g : Nat → F.F) (n j : Nat) (hj : j < n)
    (h0 : ∀ i, i < n → i ≠ j → g i = F.zero) : finSumF F g n = g j := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold finSumF
    by_cases hjk : j = k
    · rw [hjk, finSumF_zero F g k (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega)), F.zero_add]
    · rw [ih (by omega) (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 k (Nat.lt_succ_self k) (fun h => hjk h.symm), of_add_zero]

private theorem pCoeff_mul (F : OrderedField) (p q : List F.F) (n : Nat) :
    pCoeff F (pMul F p q) n =
      finSumF F (fun i => F.mul (pCoeff F p i) (pCoeff F q (n - i))) (n + 1) := by
  induction p generalizing n with
  | nil =>
    unfold pMul pCoeff; symm
    exact finSumF_zero F _ (n + 1) (fun _ _ => of_zero_mul F _)
  | cons c cs ih =>
    unfold pMul
    rw [pCoeff_add, pCoeff_scale]
    cases n with
    | zero =>
      change F.add (F.mul c (pCoeff F q 0)) F.zero = F.add F.zero (F.mul c (pCoeff F q 0))
      rw [F.zero_add, of_add_zero]
    | succ k =>
      change F.add (F.mul c (pCoeff F q (k + 1))) (pCoeff F (pMul F cs q) k) = _
      rw [ih k, finSumF_succ_shift F _ (k + 1)]
      congr 1
      apply finSumF_congr
      intro i _
      dsimp only [pCoeff]
      rw [Nat.succ_sub_succ]

private def pqMk (F : OrderedField) (p : List F.F) : PolyQ F := Quotient.mk (polySetoid F) p
private def pqZero (F : OrderedField) : PolyQ F := pqMk F []
private def pqOne (F : OrderedField) : PolyQ F := pqMk F [F.one]
private def pqX (F : OrderedField) : PolyQ F := pqMk F [F.zero, F.one]

private def pqAdd (F : OrderedField) : PolyQ F → PolyQ F → PolyQ F :=
  Quotient.lift₂ (fun p q => pqMk F (pAdd F p q))
    (fun _ _ _ _ hp hq => Quotient.sound (fun n => by rw [pCoeff_add, pCoeff_add, hp n, hq n]))

private def pqNeg (F : OrderedField) : PolyQ F → PolyQ F :=
  Quotient.lift (fun p => pqMk F (pNeg F p))
    (fun _ _ hp => Quotient.sound (fun n => by rw [pCoeff_neg, pCoeff_neg, hp n]))

private def pqMul (F : OrderedField) : PolyQ F → PolyQ F → PolyQ F :=
  Quotient.lift₂ (fun p q => pqMk F (pMul F p q))
    (fun _ _ _ _ hp hq => Quotient.sound (fun n => by
      rw [pCoeff_mul, pCoeff_mul]
      exact finSumF_congr F _ _ (n + 1) (fun i _ => by rw [hp i, hq (n - i)])))

private theorem pq_add_assoc {F : OrderedField} (a b c : PolyQ F) :
    pqAdd F (pqAdd F a b) c = pqAdd F a (pqAdd F b c) :=
  Quotient.inductionOn₃ a b c (fun _ _ _ => Quotient.sound (fun n => by
    rw [pCoeff_add, pCoeff_add, pCoeff_add, pCoeff_add, F.add_assoc]))

private theorem pq_add_comm {F : OrderedField} (a b : PolyQ F) :
    pqAdd F a b = pqAdd F b a :=
  Quotient.inductionOn₂ a b (fun _ _ => Quotient.sound (fun n => by
    rw [pCoeff_add, pCoeff_add, F.add_comm]))

private theorem pq_zero_add {F : OrderedField} (a : PolyQ F) :
    pqAdd F (pqZero F) a = a :=
  Quotient.inductionOn a (fun _ => Quotient.sound (fun _ => rfl))

private theorem pq_add_zero {F : OrderedField} (a : PolyQ F) :
    pqAdd F a (pqZero F) = a := by
  rw [pq_add_comm, pq_zero_add]

private theorem pq_add_neg {F : OrderedField} (a : PolyQ F) :
    pqAdd F a (pqNeg F a) = pqZero F :=
  Quotient.inductionOn a (fun _ => Quotient.sound (fun n => by
    rw [pCoeff_add, pCoeff_neg, F.add_neg]; rfl))

private theorem pq_neg_add {F : OrderedField} (a : PolyQ F) :
    pqAdd F (pqNeg F a) a = pqZero F := by
  rw [pq_add_comm, pq_add_neg]

private theorem pq_neg_neg {F : OrderedField} (a : PolyQ F) :
    pqNeg F (pqNeg F a) = a :=
  Quotient.inductionOn a (fun _ => Quotient.sound (fun n => by
    rw [pCoeff_neg, pCoeff_neg, of_neg_neg]))

private theorem pq_neg_add_distrib {F : OrderedField} (a b : PolyQ F) :
    pqNeg F (pqAdd F a b) = pqAdd F (pqNeg F a) (pqNeg F b) :=
  Quotient.inductionOn₂ a b (fun _ _ => Quotient.sound (fun n => by
    rw [pCoeff_neg, pCoeff_add, pCoeff_add, pCoeff_neg, pCoeff_neg, of_neg_add_distrib]))

private theorem pq_mul_comm {F : OrderedField} (a b : PolyQ F) :
    pqMul F a b = pqMul F b a :=
  Quotient.inductionOn₂ a b (fun p q => Quotient.sound (fun n => by
    rw [pCoeff_mul, pCoeff_mul, finSumF_rev F _ n]
    apply finSumF_congr F _ _ (n + 1); intro i hi
    have hsub : n - (n - i) = i := by omega
    rw [hsub, F.mul_comm]))

private theorem pq_one_mul {F : OrderedField} (a : PolyQ F) :
    pqMul F (pqOne F) a = a :=
  Quotient.inductionOn a (fun p => Quotient.sound (fun n => by
    rw [pCoeff_mul, finSumF_succ_shift]
    have h0 : finSumF F (fun i => F.mul (pCoeff F [F.one] (i + 1)) (pCoeff F p (n - (i + 1)))) n = F.zero :=
      finSumF_zero F _ n (fun _ _ => of_zero_mul F _)
    rw [h0, of_add_zero]; exact F.one_mul (pCoeff F p n)))

private theorem pq_mul_one {F : OrderedField} (a : PolyQ F) :
    pqMul F a (pqOne F) = a := by
  rw [pq_mul_comm, pq_one_mul]

private theorem pq_zero_mul {F : OrderedField} (a : PolyQ F) :
    pqMul F (pqZero F) a = pqZero F :=
  Quotient.inductionOn a (fun _ => Quotient.sound (fun _ => rfl))

private theorem pq_mul_zero {F : OrderedField} (a : PolyQ F) :
    pqMul F a (pqZero F) = pqZero F := by
  rw [pq_mul_comm, pq_zero_mul]

private theorem pq_left_distrib {F : OrderedField} (a b c : PolyQ F) :
    pqMul F a (pqAdd F b c) = pqAdd F (pqMul F a b) (pqMul F a c) :=
  Quotient.inductionOn₃ a b c (fun _ _ _ => Quotient.sound (fun n => by
    rw [pCoeff_mul, pCoeff_add, pCoeff_mul, pCoeff_mul, ← finSumF_add]
    exact finSumF_congr F _ _ (n + 1) (fun i _ => by rw [pCoeff_add, F.left_distrib])))

private theorem pq_right_distrib {F : OrderedField} (a b c : PolyQ F) :
    pqMul F (pqAdd F a b) c = pqAdd F (pqMul F a c) (pqMul F b c) := by
  rw [pq_mul_comm, pq_left_distrib, pq_mul_comm c a, pq_mul_comm c b]

private theorem pq_mul_neg {F : OrderedField} (a b : PolyQ F) :
    pqMul F a (pqNeg F b) = pqNeg F (pqMul F a b) := by
  have h : pqAdd F (pqMul F a b) (pqMul F a (pqNeg F b)) = pqZero F := by
    rw [← pq_left_distrib, pq_add_neg, pq_mul_zero]
  have h1 := congrArg (pqAdd F (pqNeg F (pqMul F a b))) h
  rw [← pq_add_assoc, pq_neg_add, pq_zero_add, pq_add_zero] at h1
  exact h1

private theorem pq_neg_mul {F : OrderedField} (a b : PolyQ F) :
    pqMul F (pqNeg F a) b = pqNeg F (pqMul F a b) := by
  rw [pq_mul_comm, pq_mul_neg, pq_mul_comm]

private theorem pq_mul_assoc {F : OrderedField} (a b c : PolyQ F) :
    pqMul F (pqMul F a b) c = pqMul F a (pqMul F b c) :=
  Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound (fun n => by
    rw [pCoeff_mul, pCoeff_mul]
    have hL : finSumF F (fun k => F.mul (pCoeff F (pMul F p q) k) (pCoeff F r (n - k))) (n + 1) =
        finSumF F (fun i => finSumF F (fun j =>
          if i + j ≤ n then F.mul (F.mul (pCoeff F p i) (pCoeff F q j)) (pCoeff F r (n - (i + j)))
          else F.zero) (n + 1)) (n + 1) := by
      have s1 : finSumF F (fun k => F.mul (pCoeff F (pMul F p q) k) (pCoeff F r (n - k))) (n + 1) =
          finSumF F (fun k => finSumF F (fun i =>
            if i ≤ k then F.mul (F.mul (pCoeff F p i) (pCoeff F q (k - i))) (pCoeff F r (n - k))
            else F.zero) (n + 1)) (n + 1) := by
        apply finSumF_congr F _ _ (n + 1); intro k hk
        rw [pCoeff_mul, finSumF_mul_right]; symm
        rw [finSumF_extend F _ (k + 1) (n + 1) (by omega) (fun i hi _ => if_neg (by omega))]
        exact finSumF_congr F _ _ (k + 1) (fun i hi => if_pos (by omega))
      rw [s1, finSumF_swap]
      apply finSumF_congr F _ _ (n + 1); intro i _
      have s2 : finSumF F (fun k =>
          if i ≤ k then F.mul (F.mul (pCoeff F p i) (pCoeff F q (k - i))) (pCoeff F r (n - k))
          else F.zero) (n + 1) =
          finSumF F (fun k => finSumF F (fun j =>
            if k = i + j then F.mul (F.mul (pCoeff F p i) (pCoeff F q j)) (pCoeff F r (n - (i + j)))
            else F.zero) (n + 1)) (n + 1) := by
        apply finSumF_congr F _ _ (n + 1); intro k hk
        by_cases hik : i ≤ k
        · rw [if_pos hik, finSumF_single F _ (n + 1) (k - i) (by omega)]
          · have heq : i + (k - i) = k := by omega
            rw [if_pos heq.symm, heq]
          · intro j _ hne; rw [if_neg (fun hm => hne (by omega))]
        · rw [if_neg hik]; symm
          exact finSumF_zero F _ (n + 1) (fun j _ => if_neg (fun hm => hik (by omega)))
      rw [s2, finSumF_swap]
      apply finSumF_congr F _ _ (n + 1); intro j _
      by_cases hij : i + j ≤ n
      · rw [if_pos hij, finSumF_single F _ (n + 1) (i + j) (by omega) (fun k _ hne => if_neg hne), if_pos rfl]
      · rw [if_neg hij]
        exact finSumF_zero F _ (n + 1) (fun k hk => if_neg (fun hm => hij (by omega)))
    have hR : finSumF F (fun i => F.mul (pCoeff F p i) (pCoeff F (pMul F q r) (n - i))) (n + 1) =
        finSumF F (fun i => finSumF F (fun j =>
          if i + j ≤ n then F.mul (F.mul (pCoeff F p i) (pCoeff F q j)) (pCoeff F r (n - (i + j)))
          else F.zero) (n + 1)) (n + 1) := by
      apply finSumF_congr F _ _ (n + 1); intro i hi
      rw [pCoeff_mul, finSumF_mul_left]; symm
      rw [finSumF_extend F _ (n - i + 1) (n + 1) (by omega) (fun j hj _ => if_neg (by omega))]
      apply finSumF_congr F _ _ (n - i + 1); intro j hj
      have hij : i + j ≤ n := by omega
      have hsub : n - i - j = n - (i + j) := by omega
      rw [if_pos hij, hsub, F.mul_assoc]
    rw [hL, hR]))

private theorem pq_mul_left_comm {F : OrderedField} (a b c : PolyQ F) :
    pqMul F a (pqMul F b c) = pqMul F b (pqMul F a c) := by
  rw [← pq_mul_assoc, pq_mul_comm a b, pq_mul_assoc]

private def pIsZeroF (F : OrderedField) (c : F.F) : Bool :=
  match F.cmp c F.zero with
  | Ordering.eq => true
  | _ => false

private theorem pIsZeroF_iff (F : OrderedField) (c : F.F) :
    pIsZeroF F c = true ↔ c = F.zero := by
  unfold pIsZeroF
  cases h : F.cmp c F.zero with
  | eq => exact ⟨fun _ => (F.cmp_eq c F.zero).mp h, fun _ => rfl⟩
  | lt => exact ⟨fun hc => (by cases hc), fun heq => by rw [(F.cmp_eq c F.zero).mpr heq] at h; cases h⟩
  | gt => exact ⟨fun hc => (by cases hc), fun heq => by rw [(F.cmp_eq c F.zero).mpr heq] at h; cases h⟩

private def pTrim (F : OrderedField) : List F.F → List F.F
  | [] => []
  | c :: cs =>
    match pTrim F cs with
    | [] => if pIsZeroF F c then [] else [c]
    | t => c :: t

private theorem pTrim_pEq (F : OrderedField) (p : List F.F) : pEq F (pTrim F p) p := by
  induction p with
  | nil => exact pEq_refl F []
  | cons c cs ih =>
    intro n; unfold pTrim
    cases ht : pTrim F cs with
    | nil =>
      have hcs : ∀ k, pCoeff F cs k = F.zero := fun k => by
        have := ih k; rw [ht] at this; exact this.symm
      cases hz : pIsZeroF F c with
      | true =>
        have hc0 : c = F.zero := (pIsZeroF_iff F c).mp hz
        cases n with | zero => exact hc0.symm | succ k => exact (hcs k).symm
      | false =>
        cases n with | zero => rfl | succ k => exact (hcs k).symm
    | cons d ds =>
      cases n with | zero => rfl | succ k => have := ih k; rw [ht] at this; exact this

private theorem pTrim_last_ne_zero (F : OrderedField) (p : List F.F) :
    pTrim F p ≠ [] → pCoeff F (pTrim F p) ((pTrim F p).length - 1) ≠ F.zero := by
  induction p with
  | nil => intro h; exact False.elim (h rfl)
  | cons c cs ih =>
    unfold pTrim
    cases ht : pTrim F cs with
    | nil =>
      cases hz : pIsZeroF F c with
      | true => intro h; exact False.elim (h rfl)
      | false =>
        intro _ hc0
        have := (pIsZeroF_iff F c).mpr hc0; rw [hz] at this; cases this
    | cons d ds =>
      intro _
      have hne : pTrim F cs ≠ [] := by rw [ht]; intro h; cases h
      have h1 := ih hne; rw [ht] at h1; exact h1

private theorem pCoeff_ge_length (F : OrderedField) (p : List F.F) (n : Nat) (hn : p.length ≤ n) :
    pCoeff F p n = F.zero := by
  induction p generalizing n with
  | nil => rfl
  | cons _ cs ih =>
    cases n with
    | zero => simp at hn
    | succ k => exact ih k (by simp at hn; omega)

private def pDeg (F : OrderedField) (p : List F.F) : Nat := (pTrim F p).length - 1
private def pLead (F : OrderedField) (p : List F.F) : F.F := pCoeff F (pTrim F p) (pDeg F p)

private theorem pTrim_eq_nil_iff (F : OrderedField) (p : List F.F) :
    pTrim F p = [] ↔ pEq F p [] := by
  constructor
  · intro h n; have := pTrim_pEq F p n; rw [h] at this; exact this.symm
  · intro h
    cases ht : pTrim F p with
    | nil => rfl
    | cons _ _ =>
      exfalso
      have hne : pTrim F p ≠ [] := by rw [ht]; intro h0; cases h0
      have hnz := pTrim_last_ne_zero F p hne
      have heq := pTrim_pEq F p ((pTrim F p).length - 1)
      rw [h] at heq; exact hnz heq

private theorem pLead_ne_zero (F : OrderedField) {p : List F.F} (hp : pTrim F p ≠ []) :
    pLead F p ≠ F.zero := pTrim_last_ne_zero F p hp

private theorem pCoeff_gt_deg (F : OrderedField) (p : List F.F) (n : Nat)
    (hp : pTrim F p ≠ []) (hn : pDeg F p < n) : pCoeff F p n = F.zero := by
  rw [← pTrim_pEq F p n]
  apply pCoeff_ge_length F (pTrim F p) n
  have hpos : 0 < (pTrim F p).length := by
    cases h : pTrim F p with | nil => exact False.elim (hp h) | cons _ _ => simp
  unfold pDeg at hn; omega

private theorem pCoeff_at_deg (F : OrderedField) (p : List F.F) :
    pCoeff F p (pDeg F p) = pLead F p := (pTrim_pEq F p (pDeg F p)).symm

private theorem pDeg_lead_wd (F : OrderedField) {p q : List F.F} (h : pEq F p q) :
    pDeg F p = pDeg F q ∧ pLead F p = pLead F q := by
  cases ht : pTrim F p with
  | nil =>
    have hp0 := (pTrim_eq_nil_iff F p).mp ht
    have hq0 : pTrim F q = [] := (pTrim_eq_nil_iff F q).mpr (pEq_trans F (pEq_symm F h) hp0)
    unfold pDeg pLead; rw [ht, hq0]; exact ⟨rfl, rfl⟩
  | cons _ _ =>
    have hp : pTrim F p ≠ [] := by rw [ht]; intro h0; cases h0
    have hq : pTrim F q ≠ [] := by
      intro hq0; exact hp ((pTrim_eq_nil_iff F p).mpr (pEq_trans F h ((pTrim_eq_nil_iff F q).mp hq0)))
    have hle1 : pDeg F p ≤ pDeg F q := by
      by_cases hlt : pDeg F q < pDeg F p
      · exfalso
        have h0 := pCoeff_gt_deg F q (pDeg F p) hq hlt
        rw [← h (pDeg F p), pCoeff_at_deg] at h0
        exact pLead_ne_zero F hp h0
      · omega
    have hle2 : pDeg F q ≤ pDeg F p := by
      by_cases hlt : pDeg F p < pDeg F q
      · exfalso
        have h0 := pCoeff_gt_deg F p (pDeg F q) hp hlt
        rw [h (pDeg F q), pCoeff_at_deg] at h0
        exact pLead_ne_zero F hq h0
      · omega
    have hdeg : pDeg F p = pDeg F q := by omega
    refine ⟨hdeg, ?_⟩
    rw [← pCoeff_at_deg F p, h (pDeg F p), hdeg, pCoeff_at_deg F q]

private def pqDeg (F : OrderedField) : PolyQ F → Nat :=
  Quotient.lift (pDeg F) (fun _ _ h => (pDeg_lead_wd F h).1)

private def pqLead (F : OrderedField) : PolyQ F → F.F :=
  Quotient.lift (pLead F) (fun _ _ h => (pDeg_lead_wd F h).2)

private theorem pqLead_eq_zero_iff (F : OrderedField) (a : PolyQ F) :
    pqLead F a = F.zero ↔ a = pqZero F :=
  Quotient.inductionOn a (fun p => by
    change pLead F p = F.zero ↔ pqMk F p = pqMk F []
    constructor
    · intro h
      cases ht : pTrim F p with
      | nil => exact Quotient.sound ((pTrim_eq_nil_iff F p).mp ht)
      | cons _ _ => exact False.elim (pLead_ne_zero F (by rw [ht]; intro h0; cases h0) h)
    · intro h
      have h0 := (pTrim_eq_nil_iff F p).mpr (Quotient.exact h)
      unfold pLead; rw [h0]; rfl)

private theorem pq_mul_deg_lead (F : OrderedField) {a b : PolyQ F}
    (ha : a ≠ pqZero F) (hb : b ≠ pqZero F) :
    pqMul F a b ≠ pqZero F ∧
    pqDeg F (pqMul F a b) = pqDeg F a + pqDeg F b ∧
    pqLead F (pqMul F a b) = F.mul (pqLead F a) (pqLead F b) := by
  refine Quotient.inductionOn₂ a b (fun p q hp hq => ?_) ha hb
  have htp : pTrim F p ≠ [] := fun h0 => hp (Quotient.sound ((pTrim_eq_nil_iff F p).mp h0))
  have htq : pTrim F q ≠ [] := fun h0 => hq (Quotient.sound ((pTrim_eq_nil_iff F q).mp h0))
  have hlead_nz : F.mul (pLead F p) (pLead F q) ≠ F.zero := by
    intro h0
    rcases of_mul_eq_zero F h0 with h1 | h2
    · exact pLead_ne_zero F htp h1
    · exact pLead_ne_zero F htq h2
  have hcoeff_top : pCoeff F (pMul F p q) (pDeg F p + pDeg F q) = F.mul (pLead F p) (pLead F q) := by
    rw [pCoeff_mul, finSumF_single F _ (pDeg F p + pDeg F q + 1) (pDeg F p) (by omega)]
    · have hsub : pDeg F p + pDeg F q - pDeg F p = pDeg F q := by omega
      rw [hsub, pCoeff_at_deg, pCoeff_at_deg]
    · intro i hi hne
      by_cases hgt : pDeg F p < i
      · rw [pCoeff_gt_deg F p i htp hgt, of_zero_mul]
      · have hgtq : pDeg F q < pDeg F p + pDeg F q - i := by omega
        rw [pCoeff_gt_deg F q (pDeg F p + pDeg F q - i) htq hgtq, of_mul_zero]
  have hcoeff_above : ∀ n, pDeg F p + pDeg F q < n → pCoeff F (pMul F p q) n = F.zero := by
    intro n hn
    rw [pCoeff_mul]
    apply finSumF_zero F _ (n + 1); intro i hi
    by_cases hgt : pDeg F p < i
    · rw [pCoeff_gt_deg F p i htp hgt, of_zero_mul]
    · have hgtq : pDeg F q < n - i := by omega
      rw [pCoeff_gt_deg F q (n - i) htq hgtq, of_mul_zero]
  have hne : pTrim F (pMul F p q) ≠ [] := by
    intro h0
    have := (pTrim_eq_nil_iff F (pMul F p q)).mp h0 (pDeg F p + pDeg F q)
    rw [hcoeff_top] at this; exact hlead_nz this
  have hdeg : pDeg F (pMul F p q) = pDeg F p + pDeg F q := by
    by_cases hgt : pDeg F p + pDeg F q < pDeg F (pMul F p q)
    · exfalso
      have h0 := hcoeff_above (pDeg F (pMul F p q)) hgt
      rw [pCoeff_at_deg] at h0; exact pLead_ne_zero F hne h0
    · by_cases hlt : pDeg F (pMul F p q) < pDeg F p + pDeg F q
      · exfalso
        have h0 := pCoeff_gt_deg F (pMul F p q) (pDeg F p + pDeg F q) hne hlt
        rw [hcoeff_top] at h0; exact hlead_nz h0
      · omega
  refine ⟨fun h0 => hne ((pTrim_eq_nil_iff F _).mpr (Quotient.exact h0)), hdeg, ?_⟩
  change pLead F (pMul F p q) = F.mul (pLead F p) (pLead F q)
  rw [← pCoeff_at_deg F (pMul F p q), hdeg, hcoeff_top]

private theorem pq_mul_ne_zero (F : OrderedField) {a b : PolyQ F}
    (ha : a ≠ pqZero F) (hb : b ≠ pqZero F) : pqMul F a b ≠ pqZero F :=
  (pq_mul_deg_lead F ha hb).1

private theorem pq_mul_eq_zero (F : OrderedField) {a b : PolyQ F}
    (h : pqMul F a b = pqZero F) : a = pqZero F ∨ b = pqZero F := by
  rcases of_decEq F (pqLead F a) F.zero with ha | ha
  · exact Or.inl ((pqLead_eq_zero_iff F a).mp ha)
  · rcases of_decEq F (pqLead F b) F.zero with hb | hb
    · exact Or.inr ((pqLead_eq_zero_iff F b).mp hb)
    · exfalso
      have ha' : a ≠ pqZero F := fun h0 => ha ((pqLead_eq_zero_iff F a).mpr h0)
      have hb' : b ≠ pqZero F := fun h0 => hb ((pqLead_eq_zero_iff F b).mpr h0)
      exact pq_mul_ne_zero F ha' hb' h

private theorem pq_mul_cancel_right (F : OrderedField) {a b c : PolyQ F}
    (hc : c ≠ pqZero F) (h : pqMul F a c = pqMul F b c) : a = b := by
  have hsub : pqMul F (pqAdd F a (pqNeg F b)) c = pqZero F := by
    rw [pq_right_distrib, pq_neg_mul, h, pq_add_neg]
  rcases pq_mul_eq_zero F hsub with h0 | hc0
  · have h1 := congrArg (pqAdd F · b) h0
    rw [pq_add_assoc, pq_neg_add, pq_add_zero, pq_zero_add] at h1
    exact h1
  · exact False.elim (hc hc0)

private theorem pqLead_add_pos (F : OrderedField) {a b : PolyQ F}
    (ha : F.lt F.zero (pqLead F a)) (hb : F.lt F.zero (pqLead F b)) :
    F.lt F.zero (pqLead F (pqAdd F a b)) := by
  refine Quotient.inductionOn₂ a b (fun p q hp hq => ?_) ha hb
  have hne_p : pTrim F p ≠ [] := fun h0 => of_lt_ne F hp ((pLead_eq_zero_iff F p).mpr h0).symm
  have hne_q : pTrim F q ≠ [] := fun h0 => of_lt_ne F hq ((pLead_eq_zero_iff F q).mpr h0).symm
  let d := Nat.max (pDeg F p) (pDeg F q)
  have htop_pos : F.lt F.zero (pCoeff F (pAdd F p q) d) := by
    rw [pCoeff_add]
    by_cases h1 : pDeg F p < pDeg F q
    · have hd : d = pDeg F q := Nat.max_eq_right (Nat.le_of_lt h1)
      rw [hd, pCoeff_gt_deg F p (pDeg F q) hne_p h1, F.zero_add, pCoeff_at_deg]; exact hq
    · by_cases h2 : pDeg F q < pDeg F p
      · have hd : d = pDeg F p := Nat.max_eq_left (Nat.le_of_lt h2)
        rw [hd, pCoeff_gt_deg F q (pDeg F p) hne_q h2, of_add_zero, pCoeff_at_deg]; exact hp
      · have heq : pDeg F p = pDeg F q := by omega
        have hd : d = pDeg F p := by dsimp only [d]; rw [heq]; exact Nat.max_eq_left (Nat.le_refl _)
        rw [hd, pCoeff_at_deg, heq, pCoeff_at_deg]
        exact of_add_pos F hp hq
  have hdp : pDeg F p ≤ d := Nat.le_max_left _ _
  have hdq : pDeg F q ≤ d := Nat.le_max_right _ _
  have habove : ∀ n, d < n → pCoeff F (pAdd F p q) n = F.zero := by
    intro n hn
    rw [pCoeff_add, pCoeff_gt_deg F p n hne_p (by omega), pCoeff_gt_deg F q n hne_q (by omega), F.zero_add]
  have hne_add : pTrim F (pAdd F p q) ≠ [] := by
    intro h0; exact of_lt_ne F htop_pos ((pTrim_eq_nil_iff F _).mp h0 d).symm
  have hdeg_add : pDeg F (pAdd F p q) = d := by
    by_cases hgt : d < pDeg F (pAdd F p q)
    · exfalso
      have h0 := habove (pDeg F (pAdd F p q)) hgt
      rw [pCoeff_at_deg] at h0; exact pLead_ne_zero F hne_add h0
    · by_cases hlt : pDeg F (pAdd F p q) < d
      · exfalso
        have h0 := pCoeff_gt_deg F (pAdd F p q) d hne_add hlt
        exact of_lt_ne F htop_pos h0.symm
      · omega
  change F.lt F.zero (pLead F (pAdd F p q))
  rw [← pCoeff_at_deg F (pAdd F p q), hdeg_add]; exact htop_pos
where
  pLead_eq_zero_iff (F : OrderedField) (p : List F.F) : pLead F p = F.zero ↔ pTrim F p = [] := by
    constructor
    · intro h
      cases ht : pTrim F p with
      | nil => rfl
      | cons _ _ => exact False.elim (pLead_ne_zero F (by rw [ht]; intro h0; cases h0) h)
    · intro h; unfold pLead; rw [h]; rfl

private theorem pqLead_neg (F : OrderedField) (a : PolyQ F) :
    pqLead F (pqNeg F a) = F.neg (pqLead F a) := by
  refine Quotient.inductionOn a (fun p => ?_)
  cases ht : pTrim F p with
  | nil =>
    have h0 := (pTrim_eq_nil_iff F p).mp ht
    have ha0 : pqMk F p = pqZero F := Quotient.sound h0
    change pqLead F (pqNeg F (pqMk F p)) = F.neg (pqLead F (pqMk F p))
    rw [ha0]
    have hnz : pqNeg F (pqZero F) = pqZero F := by
      have := pq_add_neg (pqZero F); rw [pq_zero_add] at this; exact this
    rw [hnz, (pqLead_eq_zero_iff F (pqZero F)).mpr rfl, of_neg_zero]
  | cons _ _ =>
    have hne : pTrim F p ≠ [] := by rw [ht]; intro h0; cases h0
    have hne_neg : pTrim F (pNeg F p) ≠ [] := by
      intro h0
      have hn0 : pCoeff F (pNeg F p) (pDeg F p) = F.zero := (pTrim_eq_nil_iff F _).mp h0 (pDeg F p)
      rw [pCoeff_neg, pCoeff_at_deg] at hn0
      have hlp := congrArg F.neg hn0; rw [of_neg_neg, of_neg_zero] at hlp
      exact pLead_ne_zero F hne hlp
    have hdeg : pDeg F (pNeg F p) = pDeg F p := by
      by_cases hgt : pDeg F p < pDeg F (pNeg F p)
      · exfalso
        have h0 := pCoeff_gt_deg F p (pDeg F (pNeg F p)) hne hgt
        have h1 : pCoeff F (pNeg F p) (pDeg F (pNeg F p)) = F.zero := by
          rw [pCoeff_neg, h0, of_neg_zero]
        rw [pCoeff_at_deg] at h1; exact pLead_ne_zero F hne_neg h1
      · by_cases hlt : pDeg F (pNeg F p) < pDeg F p
        · exfalso
          have h0 := pCoeff_gt_deg F (pNeg F p) (pDeg F p) hne_neg hlt
          rw [pCoeff_neg, pCoeff_at_deg] at h0
          have h1 := congrArg F.neg h0; rw [of_neg_neg, of_neg_zero] at h1
          exact pLead_ne_zero F hne h1
        · omega
    change pLead F (pNeg F p) = F.neg (pLead F p)
    rw [← pCoeff_at_deg F (pNeg F p), hdeg, pCoeff_neg, pCoeff_at_deg]

private theorem pqOne_ne_zero (F : OrderedField) : pqOne F ≠ pqZero F := by
  intro h
  have h0 := Quotient.exact h 0
  exact F.zero_ne_one h0.symm

private theorem pqX_ne_zero (F : OrderedField) : pqX F ≠ pqZero F := by
  intro h
  have h1 := Quotient.exact h 1
  exact F.zero_ne_one h1.symm

private theorem pqDeg_X (F : OrderedField) : pqDeg F (pqX F) = 1 := by
  change (pTrim F [F.zero, F.one]).length - 1 = 1
  have hnz : pIsZeroF F F.one = false := by
    cases h : pIsZeroF F F.one with
    | false => rfl
    | true => exact False.elim (F.zero_ne_one ((pIsZeroF_iff F F.one).mp h).symm)
  have ht1 : pTrim F [F.one] = [F.one] := by unfold pTrim; rw [hnz]; rfl
  unfold pTrim; rw [ht1]; rfl

private theorem pqLead_const (F : OrderedField) (a : F.F) : pqLead F (pqMk F [a]) = a := by
  change pLead F [a] = a
  unfold pLead pDeg pTrim
  cases hz : pIsZeroF F a with
  | true => exact ((pIsZeroF_iff F a).mp hz).symm
  | false => rfl

/-! #### Ordered rational function field `RatFunc F` over `PolyQ F` -/

private abbrev RFRaw (F : OrderedField) := { pq : PolyQ F × PolyQ F // pq.2 ≠ pqZero F }

private def rfRel (F : OrderedField) (x y : RFRaw F) : Prop :=
  pqMul F x.1.1 y.1.2 = pqMul F y.1.1 x.1.2

private theorem rfRel_refl (F : OrderedField) (x : RFRaw F) : rfRel F x x := rfl
private theorem rfRel_symm (F : OrderedField) {x y : RFRaw F} (h : rfRel F x y) : rfRel F y x := h.symm
private theorem rfRel_trans (F : OrderedField) {x y z : RFRaw F}
    (h1 : rfRel F x y) (h2 : rfRel F y z) : rfRel F x z := by
  apply pq_mul_cancel_right F y.2
  calc pqMul F (pqMul F x.1.1 z.1.2) y.1.2
      = pqMul F (pqMul F x.1.1 y.1.2) z.1.2 := by rw [pq_mul_assoc, pq_mul_comm z.1.2, ← pq_mul_assoc]
    _ = pqMul F (pqMul F y.1.1 x.1.2) z.1.2 := by rw [h1]
    _ = pqMul F (pqMul F y.1.1 z.1.2) x.1.2 := by rw [pq_mul_assoc, pq_mul_comm x.1.2, ← pq_mul_assoc]
    _ = pqMul F (pqMul F z.1.1 y.1.2) x.1.2 := by rw [h2]
    _ = pqMul F (pqMul F z.1.1 x.1.2) y.1.2 := by rw [pq_mul_assoc, pq_mul_comm y.1.2, ← pq_mul_assoc]

private def rfSetoid (F : OrderedField) : Setoid (RFRaw F) where
  r := rfRel F
  iseqv := ⟨rfRel_refl F, rfRel_symm F, rfRel_trans F⟩

private def RatFunc (F : OrderedField) : Type := Quotient (rfSetoid F)

private def rfZeroRaw (F : OrderedField) : RFRaw F := ⟨(pqZero F, pqOne F), pqOne_ne_zero F⟩
private def rfOneRaw (F : OrderedField) : RFRaw F := ⟨(pqOne F, pqOne F), pqOne_ne_zero F⟩
private def rfVarRaw (F : OrderedField) : RFRaw F := ⟨(pqX F, pqOne F), pqOne_ne_zero F⟩

private def rfAddRaw (F : OrderedField) (x y : RFRaw F) : RFRaw F :=
  ⟨(pqAdd F (pqMul F x.1.1 y.1.2) (pqMul F y.1.1 x.1.2), pqMul F x.1.2 y.1.2),
   pq_mul_ne_zero F x.2 y.2⟩

private def rfNegRaw (F : OrderedField) (x : RFRaw F) : RFRaw F :=
  ⟨(pqNeg F x.1.1, x.1.2), x.2⟩

private def rfMulRaw (F : OrderedField) (x y : RFRaw F) : RFRaw F :=
  ⟨(pqMul F x.1.1 y.1.1, pqMul F x.1.2 y.1.2), pq_mul_ne_zero F x.2 y.2⟩

private def rfInvRaw (F : OrderedField) (x : RFRaw F) : RFRaw F :=
  match h : F.cmp (pqLead F x.1.1) F.zero with
  | Ordering.eq => rfZeroRaw F
  | Ordering.lt => ⟨(x.1.2, x.1.1), fun h0 => by rw [(pqLead_eq_zero_iff F _).mpr h0, (F.cmp_eq _ _).mpr rfl] at h; cases h⟩
  | Ordering.gt => ⟨(x.1.2, x.1.1), fun h0 => by rw [(pqLead_eq_zero_iff F _).mpr h0, (F.cmp_eq _ _).mpr rfl] at h; cases h⟩

private theorem rfAddRaw_wd (F : OrderedField) {x1 x2 y1 y2 : RFRaw F}
    (hx : rfRel F x1 x2) (hy : rfRel F y1 y2) : rfRel F (rfAddRaw F x1 y1) (rfAddRaw F x2 y2) := by
  unfold rfRel rfAddRaw; dsimp only
  rw [pq_right_distrib, pq_right_distrib]
  have h1 : pqMul F (pqMul F x1.1.1 y1.1.2) (pqMul F x2.1.2 y2.1.2) =
      pqMul F (pqMul F x2.1.1 y2.1.2) (pqMul F x1.1.2 y1.1.2) := by
    calc pqMul F (pqMul F x1.1.1 y1.1.2) (pqMul F x2.1.2 y2.1.2)
        = pqMul F (pqMul F x1.1.1 x2.1.2) (pqMul F y1.1.2 y2.1.2) := by
          rw [pq_mul_assoc, pq_mul_left_comm y1.1.2 x2.1.2, ← pq_mul_assoc]
      _ = pqMul F (pqMul F x2.1.1 x1.1.2) (pqMul F y1.1.2 y2.1.2) := by rw [hx]
      _ = pqMul F (pqMul F x2.1.1 y2.1.2) (pqMul F x1.1.2 y1.1.2) := by
          rw [pq_mul_assoc, pq_mul_comm y1.1.2 y2.1.2, pq_mul_left_comm x1.1.2 y2.1.2, ← pq_mul_assoc]
  have h2 : pqMul F (pqMul F y1.1.1 x1.1.2) (pqMul F x2.1.2 y2.1.2) =
      pqMul F (pqMul F y2.1.1 x2.1.2) (pqMul F x1.1.2 y1.1.2) := by
    calc pqMul F (pqMul F y1.1.1 x1.1.2) (pqMul F x2.1.2 y2.1.2)
        = pqMul F (pqMul F y1.1.1 y2.1.2) (pqMul F x1.1.2 x2.1.2) := by
          rw [pq_mul_assoc, pq_mul_comm x2.1.2 y2.1.2, pq_mul_left_comm x1.1.2 y2.1.2, ← pq_mul_assoc]
      _ = pqMul F (pqMul F y2.1.1 y1.1.2) (pqMul F x1.1.2 x2.1.2) := by rw [hy]
      _ = pqMul F (pqMul F y2.1.1 x2.1.2) (pqMul F x1.1.2 y1.1.2) := by
          rw [pq_mul_assoc, pq_mul_comm x1.1.2 x2.1.2, pq_mul_left_comm y1.1.2 x2.1.2,
              pq_mul_comm y1.1.2 x1.1.2, ← pq_mul_assoc]
  rw [h1, h2]

private theorem rfNegRaw_wd (F : OrderedField) {x1 x2 : RFRaw F} (hx : rfRel F x1 x2) :
    rfRel F (rfNegRaw F x1) (rfNegRaw F x2) := by
  unfold rfRel rfNegRaw; dsimp only; rw [pq_neg_mul, pq_neg_mul, hx]

private theorem rfMulRaw_wd (F : OrderedField) {x1 x2 y1 y2 : RFRaw F}
    (hx : rfRel F x1 x2) (hy : rfRel F y1 y2) : rfRel F (rfMulRaw F x1 y1) (rfMulRaw F x2 y2) := by
  unfold rfRel rfMulRaw; dsimp only
  calc pqMul F (pqMul F x1.1.1 y1.1.1) (pqMul F x2.1.2 y2.1.2)
      = pqMul F (pqMul F x1.1.1 x2.1.2) (pqMul F y1.1.1 y2.1.2) := by
        rw [pq_mul_assoc, pq_mul_left_comm y1.1.1 x2.1.2, ← pq_mul_assoc]
    _ = pqMul F (pqMul F x2.1.1 x1.1.2) (pqMul F y2.1.1 y1.1.2) := by rw [hx, hy]
    _ = pqMul F (pqMul F x2.1.1 y2.1.1) (pqMul F x1.1.2 y1.1.2) := by
        rw [pq_mul_assoc, pq_mul_left_comm x1.1.2 y2.1.1, ← pq_mul_assoc]

private theorem rfInvRaw_wd (F : OrderedField) {x1 x2 : RFRaw F} (hx : rfRel F x1 x2) :
    rfRel F (rfInvRaw F x1) (rfInvRaw F x2) := by
  have hz_iff : x1.1.1 = pqZero F ↔ x2.1.1 = pqZero F := by
    constructor
    · intro h1
      have hx' : pqMul F x1.1.1 x2.1.2 = pqMul F x2.1.1 x1.1.2 := hx
      rw [h1, pq_zero_mul] at hx'
      rcases pq_mul_eq_zero F hx'.symm with h2 | h0
      · exact h2
      · exact False.elim (x1.2 h0)
    · intro h2
      have hx' : pqMul F x1.1.1 x2.1.2 = pqMul F x2.1.1 x1.1.2 := hx
      rw [h2, pq_zero_mul] at hx'
      rcases pq_mul_eq_zero F hx' with h1 | h0
      · exact h1
      · exact False.elim (x2.2 h0)
  unfold rfInvRaw
  split <;> split
  · rfl
  · rename_i h1 h2
    have hx10 := (pqLead_eq_zero_iff F x1.1.1).mp ((F.cmp_eq _ _).mp h1)
    have hx20 := hz_iff.mp hx10
    rw [(pqLead_eq_zero_iff F _).mpr hx20, (F.cmp_eq _ _).mpr rfl] at h2; cases h2
  · rename_i h1 h2
    have hx10 := (pqLead_eq_zero_iff F x1.1.1).mp ((F.cmp_eq _ _).mp h1)
    have hx20 := hz_iff.mp hx10
    rw [(pqLead_eq_zero_iff F _).mpr hx20, (F.cmp_eq _ _).mpr rfl] at h2; cases h2
  · rename_i h1 h2
    have hx20 := (pqLead_eq_zero_iff F x2.1.1).mp ((F.cmp_eq _ _).mp h2)
    have hx10 := hz_iff.mpr hx20
    rw [(pqLead_eq_zero_iff F _).mpr hx10, (F.cmp_eq _ _).mpr rfl] at h1; cases h1
  · unfold rfRel; dsimp only; rw [pq_mul_comm x1.1.2, pq_mul_comm x2.1.2, hx]
  · unfold rfRel; dsimp only; rw [pq_mul_comm x1.1.2, pq_mul_comm x2.1.2, hx]
  · rename_i h1 h2
    have hx20 := (pqLead_eq_zero_iff F x2.1.1).mp ((F.cmp_eq _ _).mp h2)
    have hx10 := hz_iff.mpr hx20
    rw [(pqLead_eq_zero_iff F _).mpr hx10, (F.cmp_eq _ _).mpr rfl] at h1; cases h1
  · unfold rfRel; dsimp only; rw [pq_mul_comm x1.1.2, pq_mul_comm x2.1.2, hx]
  · unfold rfRel; dsimp only; rw [pq_mul_comm x1.1.2, pq_mul_comm x2.1.2, hx]

private def rfZero (F : OrderedField) : RatFunc F := Quotient.mk (rfSetoid F) (rfZeroRaw F)
private def rfOne (F : OrderedField) : RatFunc F := Quotient.mk (rfSetoid F) (rfOneRaw F)
private def rfVar (F : OrderedField) : RatFunc F := Quotient.mk (rfSetoid F) (rfVarRaw F)
private def rfAdd (F : OrderedField) : RatFunc F → RatFunc F → RatFunc F :=
  Quotient.lift₂ (fun x y => Quotient.mk (rfSetoid F) (rfAddRaw F x y))
    (fun _ _ _ _ hx hy => Quotient.sound (rfAddRaw_wd F hx hy))
private def rfNeg (F : OrderedField) : RatFunc F → RatFunc F :=
  Quotient.lift (fun x => Quotient.mk (rfSetoid F) (rfNegRaw F x))
    (fun _ _ hx => Quotient.sound (rfNegRaw_wd F hx))
private def rfMul (F : OrderedField) : RatFunc F → RatFunc F → RatFunc F :=
  Quotient.lift₂ (fun x y => Quotient.mk (rfSetoid F) (rfMulRaw F x y))
    (fun _ _ _ _ hx hy => Quotient.sound (rfMulRaw_wd F hx hy))
private def rfInv (F : OrderedField) : RatFunc F → RatFunc F :=
  Quotient.lift (fun x => Quotient.mk (rfSetoid F) (rfInvRaw F x))
    (fun _ _ hx => Quotient.sound (rfInvRaw_wd F hx))

private def rfDiffNum (F : OrderedField) (x y : RFRaw F) : PolyQ F :=
  pqMul F (pqAdd F (pqMul F y.1.1 x.1.2) (pqNeg F (pqMul F x.1.1 y.1.2))) (pqMul F x.1.2 y.1.2)

private def rfCmpRaw (F : OrderedField) (x y : RFRaw F) : Ordering :=
  F.cmp F.zero (pqLead F (rfDiffNum F x y))

private theorem of_cmp_mul_pos (F : OrderedField) {a c : F.F} (hc : F.lt F.zero c) :
    F.cmp F.zero (F.mul a c) = F.cmp F.zero a := by
  rcases of_lt_trichotomy F F.zero a with hpos | heq | hneg
  · rw [(F.cmp_lt _ _).mpr hpos, (F.cmp_lt _ _).mpr (F.mul_pos a c hpos hc)]
  · rw [← heq, of_zero_mul]
  · have hnp := of_zero_lt_neg F hneg
    have hmul := F.mul_pos (F.neg a) c hnp hc
    rw [of_neg_mul] at hmul
    have hlt := of_neg_lt_zero F hmul; rw [of_neg_neg] at hlt
    rw [(F.cmp_gt _ _).mpr hneg, (F.cmp_gt _ _).mpr hlt]

private theorem pqLead_sq_pos (F : OrderedField) {a : PolyQ F} (ha : a ≠ pqZero F) :
    pqMul F a a ≠ pqZero F ∧ F.lt F.zero (pqLead F (pqMul F a a)) := by
  have h := pq_mul_deg_lead F ha ha
  exact ⟨h.1, h.2.2 ▸ of_sq_pos F (fun h0 => ha ((pqLead_eq_zero_iff F a).mp h0))⟩

private theorem rfCmpRaw_wd (F : OrderedField) {x1 x2 y1 y2 : RFRaw F}
    (hx : rfRel F x1 x2) (hy : rfRel F y1 y2) : rfCmpRaw F x1 y1 = rfCmpRaw F x2 y2 := by
  unfold rfCmpRaw
  let d1 := pqMul F x1.1.2 y1.1.2
  let d2 := pqMul F x2.1.2 y2.1.2
  have hd1 : d1 ≠ pqZero F := pq_mul_ne_zero F x1.2 y1.2
  have hd2 : d2 ≠ pqZero F := pq_mul_ne_zero F x2.2 y2.2
  have hs1 := pqLead_sq_pos F hd2
  have hs2 := pqLead_sq_pos F hd1
  have hdiff : pqMul F (pqAdd F (pqMul F y1.1.1 x1.1.2) (pqNeg F (pqMul F x1.1.1 y1.1.2))) d2 =
      pqMul F (pqAdd F (pqMul F y2.1.1 x2.1.2) (pqNeg F (pqMul F x2.1.1 y2.1.2))) d1 := by
    dsimp only [d1, d2]
    rw [pq_right_distrib, pq_right_distrib, pq_neg_mul, pq_neg_mul]
    congr 1
    · calc pqMul F (pqMul F y1.1.1 x1.1.2) (pqMul F x2.1.2 y2.1.2)
          = pqMul F (pqMul F y1.1.1 y2.1.2) (pqMul F x1.1.2 x2.1.2) := by
            rw [pq_mul_assoc, pq_mul_comm x2.1.2 y2.1.2, pq_mul_left_comm x1.1.2 y2.1.2, ← pq_mul_assoc]
        _ = pqMul F (pqMul F y2.1.1 y1.1.2) (pqMul F x1.1.2 x2.1.2) := by rw [hy]
        _ = pqMul F (pqMul F y2.1.1 x2.1.2) (pqMul F x1.1.2 y1.1.2) := by
            rw [pq_mul_assoc, pq_mul_comm x1.1.2 x2.1.2, pq_mul_left_comm y1.1.2 x2.1.2,
                pq_mul_comm y1.1.2 x1.1.2, ← pq_mul_assoc]
    · congr 1
      calc pqMul F (pqMul F x1.1.1 y1.1.2) (pqMul F x2.1.2 y2.1.2)
          = pqMul F (pqMul F x1.1.1 x2.1.2) (pqMul F y1.1.2 y2.1.2) := by
            rw [pq_mul_assoc, pq_mul_left_comm y1.1.2 x2.1.2, ← pq_mul_assoc]
        _ = pqMul F (pqMul F x2.1.1 x1.1.2) (pqMul F y1.1.2 y2.1.2) := by rw [hx]
        _ = pqMul F (pqMul F x2.1.1 y2.1.2) (pqMul F x1.1.2 y1.1.2) := by
            rw [pq_mul_assoc, pq_mul_comm y1.1.2 y2.1.2, pq_mul_left_comm x1.1.2 y2.1.2, ← pq_mul_assoc]
  have heq : pqMul F (rfDiffNum F x1 y1) (pqMul F d2 d2) =
      pqMul F (rfDiffNum F x2 y2) (pqMul F d1 d1) := by
    unfold rfDiffNum
    calc pqMul F (pqMul F (pqAdd F (pqMul F y1.1.1 x1.1.2) (pqNeg F (pqMul F x1.1.1 y1.1.2))) d1) (pqMul F d2 d2)
        = pqMul F (pqMul F (pqAdd F (pqMul F y1.1.1 x1.1.2) (pqNeg F (pqMul F x1.1.1 y1.1.2))) d2) (pqMul F d1 d2) := by
          rw [pq_mul_assoc, pq_mul_left_comm d1 d2, ← pq_mul_assoc]
      _ = pqMul F (pqMul F (pqAdd F (pqMul F y2.1.1 x2.1.2) (pqNeg F (pqMul F x2.1.1 y2.1.2))) d1) (pqMul F d1 d2) := by
          rw [hdiff]
      _ = pqMul F (pqMul F (pqAdd F (pqMul F y2.1.1 x2.1.2) (pqNeg F (pqMul F x2.1.1 y2.1.2))) d2) (pqMul F d1 d1) := by
          rw [pq_mul_assoc, pq_mul_comm d1 d2, pq_mul_left_comm d1 d2, ← pq_mul_assoc]
  rcases of_decEq F (pqLead F (rfDiffNum F x1 y1)) F.zero with h1z | h1nz
  · have hz1 := (pqLead_eq_zero_iff F _).mp h1z
    rw [hz1, pq_zero_mul] at heq
    rcases pq_mul_eq_zero F heq.symm with hz2 | hs2z
    · rw [h1z, (pqLead_eq_zero_iff F _).mpr hz2]
    · exact False.elim (hs2.1 hs2z)
  · have hne1 : rfDiffNum F x1 y1 ≠ pqZero F := fun h0 => h1nz ((pqLead_eq_zero_iff F _).mpr h0)
    have hne2 : rfDiffNum F x2 y2 ≠ pqZero F := by
      intro h0; rw [h0, pq_zero_mul] at heq
      exact pq_mul_ne_zero F hne1 hs1.1 heq
    have hm1 := pq_mul_deg_lead F hne1 hs1.1
    have hm2 := pq_mul_deg_lead F hne2 hs2.1
    rw [← of_cmp_mul_pos F hs1.2, ← hm1.2.2, heq, hm2.2.2, of_cmp_mul_pos F hs2.2]

private def rfCmp (F : OrderedField) : RatFunc F → RatFunc F → Ordering :=
  Quotient.lift₂ (rfCmpRaw F) (fun _ _ _ _ hx hy => rfCmpRaw_wd F hx hy)

private def rfLt (F : OrderedField) (x y : RatFunc F) : Prop := rfCmp F x y = Ordering.lt

private def ratFuncField (F : OrderedField) : OrderedField where
  F := RatFunc F
  zero := rfZero F
  one := rfOne F
  add := rfAdd F
  neg := rfNeg F
  mul := rfMul F
  inv := rfInv F
  lt := rfLt F
  cmp := rfCmp F
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound; change rfRel F _ _; unfold rfRel rfAddRaw; dsimp only
    simp only [pq_right_distrib, pq_add_assoc, pq_mul_assoc]
    congr 1
    congr 1
    · congr 1; rw [pq_mul_left_comm z.1.2 x.1.2, pq_mul_left_comm x.1.2 z.1.2, pq_mul_left_comm x.1.2 z.1.2]
    · congr 1; rw [pq_mul_left_comm y.1.2 x.1.2, pq_mul_left_comm x.1.2 y.1.2, pq_mul_left_comm x.1.2 y.1.2]
  add_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound; change rfRel F _ _; unfold rfRel rfAddRaw; dsimp only
    rw [pq_add_comm, pq_mul_comm y.1.2 x.1.2]
  zero_add := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound; change rfRel F _ _; unfold rfRel rfAddRaw rfZeroRaw; dsimp only
    rw [pq_zero_mul, pq_zero_add, pq_mul_one, pq_one_mul]
  add_neg := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound; change rfRel F _ _; unfold rfRel rfAddRaw rfNegRaw rfZeroRaw; dsimp only
    rw [pq_neg_mul, pq_add_neg, pq_zero_mul, pq_zero_mul]
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound; change rfRel F _ _; unfold rfRel rfMulRaw; dsimp only
    simp only [pq_mul_assoc]
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound; change rfRel F _ _; unfold rfRel rfMulRaw; dsimp only
    rw [pq_mul_comm x.1.1 y.1.1, pq_mul_comm y.1.2 x.1.2]
  one_mul := by
    intro a
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound; change rfRel F _ _; unfold rfRel rfMulRaw rfOneRaw; dsimp only
    rw [pq_one_mul, pq_one_mul]
  left_distrib := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound; change rfRel F _ _; unfold rfRel rfAddRaw rfMulRaw; dsimp only
    rw [pq_left_distrib, pq_right_distrib, pq_right_distrib]
    congr 1
    · calc pqMul F (pqMul F x.1.1 (pqMul F y.1.1 z.1.2)) (pqMul F (pqMul F x.1.2 y.1.2) (pqMul F x.1.2 z.1.2))
          = pqMul F (pqMul F x.1.1 y.1.1) (pqMul F z.1.2 (pqMul F (pqMul F x.1.2 y.1.2) (pqMul F x.1.2 z.1.2))) := by
            rw [← pq_mul_assoc x.1.1 y.1.1 z.1.2, pq_mul_assoc]
        _ = pqMul F (pqMul F (pqMul F x.1.1 y.1.1) (pqMul F x.1.2 z.1.2)) (pqMul F x.1.2 (pqMul F y.1.2 z.1.2)) := by
            simp only [pq_mul_assoc]; congr 1; congr 1
            rw [pq_mul_left_comm z.1.2 x.1.2, pq_mul_left_comm z.1.2 y.1.2, pq_mul_left_comm z.1.2 x.1.2]
            congr 1
            rw [pq_mul_left_comm y.1.2 x.1.2, pq_mul_left_comm y.1.2 z.1.2, pq_mul_left_comm x.1.2 z.1.2]
    · calc pqMul F (pqMul F x.1.1 (pqMul F z.1.1 y.1.2)) (pqMul F (pqMul F x.1.2 y.1.2) (pqMul F x.1.2 z.1.2))
          = pqMul F (pqMul F x.1.1 z.1.1) (pqMul F y.1.2 (pqMul F (pqMul F x.1.2 y.1.2) (pqMul F x.1.2 z.1.2))) := by
            rw [← pq_mul_assoc x.1.1 z.1.1 y.1.2, pq_mul_assoc]
        _ = pqMul F (pqMul F (pqMul F x.1.1 z.1.1) (pqMul F x.1.2 y.1.2)) (pqMul F x.1.2 (pqMul F y.1.2 z.1.2)) := by
            simp only [pq_mul_assoc]; congr 1; congr 1
            rw [pq_mul_left_comm y.1.2 x.1.2]
            congr 1; rw [pq_mul_left_comm y.1.2 x.1.2]
  zero_ne_one := by
    intro h
    have hr : rfRel F (rfZeroRaw F) (rfOneRaw F) := Quotient.exact h
    unfold rfRel rfZeroRaw rfOneRaw at hr; dsimp only at hr
    rw [pq_zero_mul, pq_one_mul] at hr
    exact pqOne_ne_zero F hr.symm
  mul_inv := by
    intro a ha
    refine Quotient.inductionOn a (fun x hx => ?_) ha
    have hne : x.1.1 ≠ pqZero F := fun h0 => hx (Quotient.sound (by
      change rfRel F _ _; unfold rfRel rfZeroRaw; dsimp only; rw [h0, pq_zero_mul, pq_zero_mul]))
    apply Quotient.sound; change rfRel F _ _; unfold rfRel rfMulRaw rfInvRaw rfOneRaw
    split
    · rename_i h; exact False.elim (hne ((pqLead_eq_zero_iff F _).mp ((F.cmp_eq _ _).mp h)))
    · dsimp only; rw [pq_mul_one, pq_one_mul, pq_mul_comm]
    · dsimp only; rw [pq_mul_one, pq_one_mul, pq_mul_comm]
  lt_irrefl := by
    intro a h
    refine Quotient.inductionOn a (fun x hx => ?_) h
    have h0 : rfDiffNum F x x = pqZero F := by
      unfold rfDiffNum; rw [pq_add_neg, pq_zero_mul]
    have hlt : F.lt F.zero (pqLead F (rfDiffNum F x x)) := (F.cmp_lt _ _).mp hx
    rw [h0, (pqLead_eq_zero_iff F (pqZero F)).mpr rfl] at hlt
    exact F.lt_irrefl F.zero hlt
  lt_trans := by
    intro a b c hab hbc
    refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_) hab hbc
    have h1' : F.lt F.zero (pqLead F (rfDiffNum F x y)) := (F.cmp_lt _ _).mp h1
    have h2' : F.lt F.zero (pqLead F (rfDiffNum F y z)) := (F.cmp_lt _ _).mp h2
    change F.cmp F.zero (pqLead F (rfDiffNum F x z)) = Ordering.lt
    apply (F.cmp_lt _ _).mpr
    have hzsq := pqLead_sq_pos F z.2
    have hxsq := pqLead_sq_pos F x.2
    have hysq := pqLead_sq_pos F y.2
    have hne1 : rfDiffNum F x y ≠ pqZero F := fun h0 => of_lt_ne F h1' ((pqLead_eq_zero_iff F _).mpr h0).symm
    have hne2 : rfDiffNum F y z ≠ pqZero F := fun h0 => of_lt_ne F h2' ((pqLead_eq_zero_iff F _).mpr h0).symm
    have hm1 := pq_mul_deg_lead F hne1 hzsq.1
    have hm2 := pq_mul_deg_lead F hne2 hxsq.1
    have hp1 : F.lt F.zero (pqLead F (pqMul F (rfDiffNum F x y) (pqMul F z.1.2 z.1.2))) :=
      hm1.2.2 ▸ F.mul_pos _ _ h1' hzsq.2
    have hp2 : F.lt F.zero (pqLead F (pqMul F (rfDiffNum F y z) (pqMul F x.1.2 x.1.2))) :=
      hm2.2.2 ▸ F.mul_pos _ _ h2' hxsq.2
    have hsum_pos := pqLead_add_pos F hp1 hp2
    have hid : pqAdd F (pqMul F (rfDiffNum F x y) (pqMul F z.1.2 z.1.2))
                       (pqMul F (rfDiffNum F y z) (pqMul F x.1.2 x.1.2)) =
               pqMul F (rfDiffNum F x z) (pqMul F y.1.2 y.1.2) := by
      unfold rfDiffNum
      rw [pq_mul_assoc _ (pqMul F x.1.2 y.1.2), pq_mul_assoc _ (pqMul F y.1.2 z.1.2),
          pq_mul_assoc _ (pqMul F x.1.2 z.1.2), pq_right_distrib, pq_right_distrib,
          pq_right_distrib, pq_neg_mul, pq_neg_mul, pq_neg_mul]
      have hmid : pqMul F (pqMul F y.1.1 x.1.2) (pqMul F (pqMul F x.1.2 y.1.2) (pqMul F z.1.2 z.1.2)) =
          pqMul F (pqMul F y.1.1 z.1.2) (pqMul F (pqMul F y.1.2 z.1.2) (pqMul F x.1.2 x.1.2)) := by
        rw [pq_mul_assoc y.1.1, pq_mul_assoc y.1.1]; congr 1
        calc pqMul F x.1.2 (pqMul F (pqMul F x.1.2 y.1.2) (pqMul F z.1.2 z.1.2))
            = pqMul F (pqMul F x.1.2 (pqMul F x.1.2 y.1.2)) (pqMul F z.1.2 z.1.2) := (pq_mul_assoc _ _ _).symm
          _ = pqMul F (pqMul F (pqMul F x.1.2 x.1.2) y.1.2) (pqMul F z.1.2 z.1.2) := by rw [← pq_mul_assoc x.1.2 x.1.2 y.1.2]
          _ = pqMul F (pqMul F x.1.2 x.1.2) (pqMul F y.1.2 (pqMul F z.1.2 z.1.2)) := pq_mul_assoc _ _ _
          _ = pqMul F (pqMul F y.1.2 (pqMul F z.1.2 z.1.2)) (pqMul F x.1.2 x.1.2) := pq_mul_comm _ _
          _ = pqMul F (pqMul F (pqMul F y.1.2 z.1.2) z.1.2) (pqMul F x.1.2 x.1.2) := by rw [← pq_mul_assoc y.1.2 z.1.2 z.1.2]
          _ = pqMul F (pqMul F z.1.2 (pqMul F y.1.2 z.1.2)) (pqMul F x.1.2 x.1.2) := by rw [pq_mul_comm (pqMul F y.1.2 z.1.2) z.1.2]
          _ = pqMul F z.1.2 (pqMul F (pqMul F y.1.2 z.1.2) (pqMul F x.1.2 x.1.2)) := pq_mul_assoc _ _ _
      have hterm1 : pqMul F (pqMul F z.1.1 y.1.2) (pqMul F (pqMul F y.1.2 z.1.2) (pqMul F x.1.2 x.1.2)) =
          pqMul F (pqMul F z.1.1 x.1.2) (pqMul F (pqMul F x.1.2 z.1.2) (pqMul F y.1.2 y.1.2)) := by
        rw [pq_mul_assoc z.1.1, pq_mul_assoc z.1.1]; congr 1
        calc pqMul F y.1.2 (pqMul F (pqMul F y.1.2 z.1.2) (pqMul F x.1.2 x.1.2))
            = pqMul F (pqMul F y.1.2 (pqMul F y.1.2 z.1.2)) (pqMul F x.1.2 x.1.2) := (pq_mul_assoc _ _ _).symm
          _ = pqMul F (pqMul F (pqMul F y.1.2 y.1.2) z.1.2) (pqMul F x.1.2 x.1.2) := by rw [← pq_mul_assoc y.1.2 y.1.2 z.1.2]
          _ = pqMul F (pqMul F y.1.2 y.1.2) (pqMul F z.1.2 (pqMul F x.1.2 x.1.2)) := pq_mul_assoc _ _ _
          _ = pqMul F (pqMul F z.1.2 (pqMul F x.1.2 x.1.2)) (pqMul F y.1.2 y.1.2) := pq_mul_comm _ _
          _ = pqMul F (pqMul F (pqMul F x.1.2 x.1.2) z.1.2) (pqMul F y.1.2 y.1.2) := by rw [pq_mul_comm z.1.2 (pqMul F x.1.2 x.1.2)]
          _ = pqMul F (pqMul F x.1.2 (pqMul F x.1.2 z.1.2)) (pqMul F y.1.2 y.1.2) := by rw [pq_mul_assoc x.1.2 x.1.2 z.1.2]
          _ = pqMul F x.1.2 (pqMul F (pqMul F x.1.2 z.1.2) (pqMul F y.1.2 y.1.2)) := pq_mul_assoc _ _ _
      have hterm2 : pqMul F (pqMul F x.1.1 y.1.2) (pqMul F (pqMul F x.1.2 y.1.2) (pqMul F z.1.2 z.1.2)) =
          pqMul F (pqMul F x.1.1 z.1.2) (pqMul F (pqMul F x.1.2 z.1.2) (pqMul F y.1.2 y.1.2)) := by
        rw [pq_mul_assoc x.1.1, pq_mul_assoc x.1.1]; congr 1
        calc pqMul F y.1.2 (pqMul F (pqMul F x.1.2 y.1.2) (pqMul F z.1.2 z.1.2))
            = pqMul F (pqMul F y.1.2 (pqMul F y.1.2 x.1.2)) (pqMul F z.1.2 z.1.2) := by
                rw [pq_mul_comm x.1.2 y.1.2, ← pq_mul_assoc]
          _ = pqMul F (pqMul F (pqMul F y.1.2 y.1.2) x.1.2) (pqMul F z.1.2 z.1.2) := by rw [← pq_mul_assoc y.1.2 y.1.2 x.1.2]
          _ = pqMul F (pqMul F y.1.2 y.1.2) (pqMul F x.1.2 (pqMul F z.1.2 z.1.2)) := pq_mul_assoc _ _ _
          _ = pqMul F (pqMul F x.1.2 (pqMul F z.1.2 z.1.2)) (pqMul F y.1.2 y.1.2) := pq_mul_comm _ _
          _ = pqMul F (pqMul F (pqMul F x.1.2 z.1.2) z.1.2) (pqMul F y.1.2 y.1.2) := by rw [← pq_mul_assoc x.1.2 z.1.2 z.1.2]
          _ = pqMul F (pqMul F z.1.2 (pqMul F x.1.2 z.1.2)) (pqMul F y.1.2 y.1.2) := by rw [pq_mul_comm (pqMul F x.1.2 z.1.2) z.1.2]
          _ = pqMul F z.1.2 (pqMul F (pqMul F x.1.2 z.1.2) (pqMul F y.1.2 y.1.2)) := pq_mul_assoc _ _ _
      rw [hmid, hterm1, hterm2]
      let A := pqMul F (pqMul F y.1.1 z.1.2) (pqMul F (pqMul F y.1.2 z.1.2) (pqMul F x.1.2 x.1.2))
      let B := pqMul F (pqMul F x.1.1 z.1.2) (pqMul F (pqMul F x.1.2 z.1.2) (pqMul F y.1.2 y.1.2))
      let C := pqMul F (pqMul F z.1.1 x.1.2) (pqMul F (pqMul F x.1.2 z.1.2) (pqMul F y.1.2 y.1.2))
      change pqAdd F (pqAdd F A (pqNeg F B)) (pqAdd F C (pqNeg F A)) = pqAdd F C (pqNeg F B)
      calc pqAdd F (pqAdd F A (pqNeg F B)) (pqAdd F C (pqNeg F A))
          = pqAdd F (pqAdd F C (pqNeg F B)) (pqAdd F A (pqNeg F A)) := by
            rw [pq_add_assoc, pq_add_comm (pqNeg F B), pq_add_assoc C, ← pq_add_assoc A C,
                pq_add_comm A C, pq_add_assoc C A, pq_add_comm (pqNeg F A), ← pq_add_assoc A (pqNeg F B),
                pq_add_comm A (pqNeg F B), pq_add_assoc (pqNeg F B) A, ← pq_add_assoc]
        _ = pqAdd F C (pqNeg F B) := by rw [pq_add_neg, pq_add_zero]
    rw [hid] at hsum_pos
    have hne_xz : rfDiffNum F x z ≠ pqZero F := by
      intro h0; rw [h0, pq_zero_mul, (pqLead_eq_zero_iff F _).mpr rfl] at hsum_pos
      exact F.lt_irrefl F.zero hsum_pos
    have hm3 := pq_mul_deg_lead F hne_xz hysq.1
    rw [hm3.2.2] at hsum_pos
    have hcmp := of_cmp_mul_pos F (a := pqLead F (rfDiffNum F x z)) hysq.2
    exact (F.cmp_lt _ _).mp (hcmp.symm.trans ((F.cmp_lt _ _).mpr hsum_pos))
  add_lt_add_left := by
    intro a b c hab
    refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) hab
    have h' : F.lt F.zero (pqLead F (rfDiffNum F x y)) := (F.cmp_lt _ _).mp h
    change F.cmp F.zero (pqLead F (rfDiffNum F (rfAddRaw F z x) (rfAddRaw F z y))) = Ordering.lt
    apply (F.cmp_lt _ _).mpr
    have hzsq := pqLead_sq_pos F z.2
    have hzzsq := pqLead_sq_pos F hzsq.1
    have hne : rfDiffNum F x y ≠ pqZero F := fun h0 => of_lt_ne F h' ((pqLead_eq_zero_iff F _).mpr h0).symm
    have hid : rfDiffNum F (rfAddRaw F z x) (rfAddRaw F z y) =
        pqMul F (rfDiffNum F x y) (pqMul F (pqMul F z.1.2 z.1.2) (pqMul F z.1.2 z.1.2)) := by
      unfold rfDiffNum rfAddRaw; dsimp only
      rw [pq_right_distrib (pqMul F z.1.1 y.1.2), pq_right_distrib (pqMul F z.1.1 x.1.2), pq_neg_add_distrib]
      have hz_eq : pqMul F (pqMul F z.1.1 y.1.2) (pqMul F z.1.2 x.1.2) =
          pqMul F (pqMul F z.1.1 x.1.2) (pqMul F z.1.2 y.1.2) := by
        simp only [pq_mul_assoc]; congr 1
        rw [pq_mul_left_comm y.1.2 z.1.2, pq_mul_comm y.1.2 x.1.2, pq_mul_left_comm x.1.2 z.1.2]
      rw [hz_eq]
      let Z := pqMul F (pqMul F z.1.1 x.1.2) (pqMul F z.1.2 y.1.2)
      let A := pqMul F (pqMul F y.1.1 z.1.2) (pqMul F z.1.2 x.1.2)
      let B := pqMul F (pqMul F x.1.1 z.1.2) (pqMul F z.1.2 y.1.2)
      have hcancel : pqAdd F (pqAdd F Z A) (pqAdd F (pqNeg F Z) (pqNeg F B)) = pqAdd F A (pqNeg F B) := by
        calc pqAdd F (pqAdd F Z A) (pqAdd F (pqNeg F Z) (pqNeg F B))
            = pqAdd F (pqAdd F Z (pqNeg F Z)) (pqAdd F A (pqNeg F B)) := by
              rw [pq_add_assoc, ← pq_add_assoc A (pqNeg F Z), pq_add_comm A (pqNeg F Z),
                  pq_add_assoc (pqNeg F Z) A, ← pq_add_assoc]
          _ = pqAdd F A (pqNeg F B) := by rw [pq_add_neg, pq_zero_add]
      rw [hcancel]
      have hAB : pqAdd F A (pqNeg F B) =
          pqMul F (pqAdd F (pqMul F y.1.1 x.1.2) (pqNeg F (pqMul F x.1.1 y.1.2))) (pqMul F z.1.2 z.1.2) := by
        dsimp only [A, B]
        rw [pq_right_distrib, pq_neg_mul]
        congr 1
        · simp only [pq_mul_assoc]; congr 1
          rw [pq_mul_comm z.1.2 x.1.2, pq_mul_left_comm z.1.2 x.1.2]
        · congr 1; simp only [pq_mul_assoc]; congr 1
          rw [pq_mul_comm z.1.2 y.1.2, pq_mul_left_comm z.1.2 y.1.2]
      rw [hAB]
      have hden : pqMul F (pqMul F z.1.2 x.1.2) (pqMul F z.1.2 y.1.2) =
          pqMul F (pqMul F x.1.2 y.1.2) (pqMul F z.1.2 z.1.2) := by
        simp only [pq_mul_assoc]
        rw [pq_mul_left_comm x.1.2 z.1.2, ← pq_mul_assoc z.1.2 z.1.2, pq_mul_comm (pqMul F z.1.2 z.1.2), pq_mul_assoc]
      rw [hden, pq_mul_assoc, pq_mul_left_comm (pqMul F z.1.2 z.1.2) (pqMul F x.1.2 y.1.2), ← pq_mul_assoc]
    rw [hid, (pq_mul_deg_lead F hne hzzsq.1).2.2]
    exact F.mul_pos _ _ h' hzzsq.2
  mul_pos := by
    intro a b ha hb
    refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
    have hx' : F.lt F.zero (pqLead F (rfDiffNum F (rfZeroRaw F) x)) := (F.cmp_lt _ _).mp hx
    have hy' : F.lt F.zero (pqLead F (rfDiffNum F (rfZeroRaw F) y)) := (F.cmp_lt _ _).mp hy
    change F.cmp F.zero (pqLead F (rfDiffNum F (rfZeroRaw F) (rfMulRaw F x y))) = Ordering.lt
    apply (F.cmp_lt _ _).mpr
    have hsimp : ∀ u : RFRaw F, rfDiffNum F (rfZeroRaw F) u = pqMul F u.1.1 u.1.2 := by
      intro u; unfold rfDiffNum rfZeroRaw; dsimp only
      have hneg0 : pqNeg F (pqZero F) = pqZero F := by
        have := pq_add_neg (pqZero F); rw [pq_zero_add] at this; exact this
      rw [pq_mul_one, pq_zero_mul, hneg0, pq_add_zero, pq_one_mul]
    rw [hsimp x] at hx'; rw [hsimp y] at hy'; rw [hsimp (rfMulRaw F x y)]
    unfold rfMulRaw; dsimp only
    have h1 : pqMul F x.1.1 x.1.2 ≠ pqZero F := fun h0 => of_lt_ne F hx' ((pqLead_eq_zero_iff F _).mpr h0).symm
    have h2 : pqMul F y.1.1 y.1.2 ≠ pqZero F := fun h0 => of_lt_ne F hy' ((pqLead_eq_zero_iff F _).mpr h0).symm
    have hrew : pqMul F (pqMul F x.1.1 y.1.1) (pqMul F x.1.2 y.1.2) =
        pqMul F (pqMul F x.1.1 x.1.2) (pqMul F y.1.1 y.1.2) := by
      rw [pq_mul_assoc, pq_mul_left_comm y.1.1 x.1.2, ← pq_mul_assoc]
    rw [hrew, (pq_mul_deg_lead F h1 h2).2.2]
    exact F.mul_pos _ _ hx' hy'
  cmp_lt := fun _ _ => Iff.rfl
  cmp_eq := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    change F.cmp F.zero (pqLead F (rfDiffNum F x y)) = Ordering.eq ↔
      Quotient.mk (rfSetoid F) x = Quotient.mk (rfSetoid F) y
    rw [F.cmp_eq, eq_comm, pqLead_eq_zero_iff]
    constructor
    · intro h
      apply Quotient.sound; change rfRel F _ _; unfold rfRel
      unfold rfDiffNum at h
      rcases pq_mul_eq_zero F h with hsub | hd0
      · have h1 := congrArg (pqAdd F · (pqMul F x.1.1 y.1.2)) hsub
        rw [pq_add_assoc, pq_neg_add, pq_add_zero, pq_zero_add] at h1
        exact h1.symm
      · exact False.elim (pq_mul_ne_zero F x.2 y.2 hd0)
    · intro h
      have hr : rfRel F x y := Quotient.exact h
      unfold rfDiffNum; rw [hr, pq_add_neg, pq_zero_mul]
  cmp_gt := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    change F.cmp F.zero (pqLead F (rfDiffNum F x y)) = Ordering.gt ↔
      F.cmp F.zero (pqLead F (rfDiffNum F y x)) = Ordering.lt
    rw [F.cmp_gt, F.cmp_lt]
    have hneg : rfDiffNum F x y = pqNeg F (rfDiffNum F y x) := by
      unfold rfDiffNum; symm
      rw [← pq_neg_mul, pq_neg_add_distrib, pq_neg_neg, pq_add_comm, pq_mul_comm y.1.2 x.1.2]
    rw [hneg, pqLead_neg]
    constructor
    · intro h; have := of_zero_lt_neg F h; rw [of_neg_neg] at this; exact this
    · intro h; exact of_neg_lt_zero F h

/-! ### Part 5: Embedding `F ↪ F(t)`, Transcendentality, and Real Galois Dichotomy -/

private def rfEmbed (F : OrderedField) (a : F.F) : RatFunc F :=
  Quotient.mk (rfSetoid F) ⟨(pqMk F [a], pqOne F), pqOne_ne_zero F⟩

private theorem rfEmbed_is_embedding (F : OrderedField) :
    IsOrderedFieldEmbedding F (ratFuncField F) (rfEmbed F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Quotient.sound; change rfRel F _ _; unfold rfRel rfZeroRaw; dsimp only
    rw [pq_mul_one, pq_zero_mul]
    exact Quotient.sound (fun n => by cases n <;> rfl)
  · rfl
  · intro a b; apply Quotient.sound; change rfRel F _ _; unfold rfRel rfAddRaw; dsimp only
    simp only [pq_mul_one]
    exact Quotient.sound (fun n => by
      rw [pCoeff_add]; cases n with | zero => rfl | succ k => simp [pCoeff, F.zero_add])
  · intro a b; apply Quotient.sound; change rfRel F _ _; unfold rfRel rfMulRaw; dsimp only
    simp only [pq_mul_one]
    exact Quotient.sound (fun n => by
      rw [pCoeff_mul, finSumF_succ_shift]
      cases n with
      | zero => change F.mul a b = F.add (F.mul a b) F.zero; rw [of_add_zero]
      | succ k =>
        have h0 : finSumF F (fun i => F.mul (pCoeff F [a] (i + 1)) (pCoeff F [b] (k + 1 - (i + 1)))) (k + 1) = F.zero :=
          finSumF_zero F _ (k + 1) (fun _ _ => of_zero_mul F _)
        rw [h0, of_add_zero]; unfold pCoeff; exact (of_mul_zero F a).symm)
  · intro a b hab
    change F.cmp F.zero (pqLead F (rfDiffNum F ⟨(pqMk F [a], pqOne F), pqOne_ne_zero F⟩
                                             ⟨(pqMk F [b], pqOne F), pqOne_ne_zero F⟩)) = Ordering.lt
    apply (F.cmp_lt _ _).mpr
    have hdiff : rfDiffNum F ⟨(pqMk F [a], pqOne F), pqOne_ne_zero F⟩
                             ⟨(pqMk F [b], pqOne F), pqOne_ne_zero F⟩ = pqMk F [F.add b (F.neg a)] := by
      unfold rfDiffNum; dsimp only
      rw [pq_mul_one, pq_mul_one, pq_mul_one, pq_mul_one]
      exact Quotient.sound (fun n => by
        rw [pCoeff_add, pCoeff_neg]
        cases n with | zero => rfl | succ k => simp [pCoeff, of_neg_zero, F.zero_add])
    rw [hdiff, pqLead_const]
    have h1 := F.add_lt_add_left a b (F.neg a) hab
    rw [of_neg_add, F.add_comm] at h1
    exact h1

private theorem polyEvalAt_ratFunc (F : OrderedField) (p : List F.F) :
    polyEvalAt F (ratFuncField F) (rfEmbed F) (rfVar F) p =
      Quotient.mk (rfSetoid F) ⟨(pqMk F p, pqOne F), pqOne_ne_zero F⟩ := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    change (ratFuncField F).add (rfEmbed F c) ((ratFuncField F).mul (rfVar F) (polyEvalAt F (ratFuncField F) (rfEmbed F) (rfVar F) cs)) = _
    rw [ih]
    apply Quotient.sound; change rfRel F _ _; unfold rfRel rfAddRaw rfMulRaw rfVarRaw; dsimp only
    simp only [pq_mul_one]
    exact Quotient.sound (fun n => by
      rw [pCoeff_add, pCoeff_mul]
      cases n with
      | zero =>
        change F.add c (F.add F.zero (F.mul F.zero (pCoeff F cs 0))) = c
        rw [of_zero_mul, F.zero_add, of_add_zero]
      | succ k =>
        rw [finSumF_succ_shift, finSumF_succ_shift]
        have h0 : finSumF F (fun i => F.mul (pCoeff F [F.zero, F.one] (i + 2)) (pCoeff F cs (k + 1 - (i + 2)))) k = F.zero :=
          finSumF_zero F _ k (fun _ _ => of_zero_mul F _)
        rw [h0, of_add_zero]
        change F.add F.zero (F.add (F.mul F.zero (pCoeff F cs (k + 1))) (F.mul F.one (pCoeff F cs (k + 1 - 1)))) = pCoeff F cs k
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub, of_zero_mul, F.one_mul, F.zero_add, F.zero_add])

private theorem rfVar_transcendental (F : OrderedField) :
    IsTranscendental F (ratFuncField F) (rfEmbed F) (rfVar F) := by
  intro p hp
  rw [polyEvalAt_ratFunc] at hp
  have hr : rfRel F ⟨(pqMk F p, pqOne F), pqOne_ne_zero F⟩ (rfZeroRaw F) := Quotient.exact hp
  unfold rfRel rfZeroRaw at hr; dsimp only at hr
  rw [pq_mul_one, pq_zero_mul] at hr
  have hpeq : pEq F p [] := Quotient.exact hr
  have hall : ∀ q : List F.F, pEq F q [] → allZeroCoeffs F q := by
    intro q
    induction q with
    | nil => intro _; trivial
    | cons c cs ih => intro hq; exact ⟨hq 0, ih (fun n => hq (n + 1))⟩
  exact hall p hpeq

private theorem rf_dNeg_properties (F : OrderedField) :
    let K := ratFuncField F
    let t := rfVar F
    let dNeg := K.neg (K.add (K.mul t t) K.one)
    IsNonSquare K dNeg ∧
    ¬ IsFormallyReal (qeZero K dNeg) (qeOne K dNeg) (qeAdd K dNeg) (qeNeg K dNeg) (qeMul K dNeg) ∧
    (∀ x y : F.F, F.add (F.mul y y) (F.add (F.mul x x) F.one) ≠ F.zero) := by
  dsimp only
  let K := ratFuncField F
  let t : K.F := rfVar F
  let dNeg : K.F := K.neg (K.add (K.mul t t) K.one)
  have hpos : K.lt K.zero (K.add (K.mul t t) K.one) :=
    match of_sq_nonneg K t with
    | Or.inl hp => of_add_pos K hp (of_zero_lt_one K)
    | Or.inr h0 => by rw [h0, K.zero_add]; exact of_zero_lt_one K
  refine ⟨of_neg_nonSquare K (of_neg_lt_zero K hpos), ?_, ?_⟩
  · intro hfr; apply hfr
    have hsum : qeAdd K dNeg (qeAdd K dNeg (qeZero K dNeg) (qeMul K dNeg (K.zero, K.one) (K.zero, K.one)))
        (qeMul K dNeg (t, K.zero) (t, K.zero)) = qeNeg K dNeg (qeOne K dNeg) := by
      unfold qeAdd qeZero qeMul qeNeg qeOne; dsimp only
      apply Prod.ext
      · dsimp only
        rw [of_mul_zero, K.one_mul, K.one_mul, K.zero_add, K.zero_add, of_zero_mul, of_add_zero]
        dsimp only [dNeg]
        rw [of_neg_add_distrib, K.add_comm (K.neg (K.mul t t)), K.add_assoc, of_neg_add, of_add_zero]
      · dsimp only
        rw [of_zero_mul, of_mul_zero, K.zero_add, K.zero_add, of_mul_zero, of_zero_mul, K.zero_add, K.zero_add, of_neg_zero]
    rw [← hsum]
    exact SumOfSquares.add_sq _ (t, K.zero) (SumOfSquares.add_sq _ (K.zero, K.one) SumOfSquares.zero)
  · intro x y
    have h1 : F.lt F.zero (F.add (F.mul x x) F.one) :=
      match of_sq_nonneg F x with
      | Or.inl hp => of_add_pos F hp (of_zero_lt_one F)
      | Or.inr h0 => by rw [h0, F.zero_add]; exact of_zero_lt_one F
    have h2 : F.lt F.zero (F.add (F.mul y y) (F.add (F.mul x x) F.one)) :=
      match of_sq_nonneg F y with
      | Or.inl hp => of_add_pos F hp h1
      | Or.inr h0 => by rw [h0, F.zero_add]; exact h1
    exact (of_lt_ne F h2).symm

/-! #### Part 5b: `F(t)(√t)` is non-square, formally real (via `t ↦ u²`), with ramified 2-sheeted fibers -/

private theorem rfVar_nonSquare (F : OrderedField) : IsNonSquare (ratFuncField F) (rfVar F) := by
  intro a ha
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hr : rfRel F (rfMulRaw F x x) (rfVarRaw F) := Quotient.exact hx
  unfold rfRel rfMulRaw rfVarRaw at hr; dsimp only at hr
  rw [pq_mul_one] at hr
  have hq2 := pq_mul_ne_zero F x.2 x.2
  have hR_ne := pq_mul_ne_zero F (pqX_ne_zero F) hq2
  have hp_ne : x.1.1 ≠ pqZero F := by
    intro h0; rw [h0, pq_zero_mul] at hr; exact hR_ne hr.symm
  have hdegL := (pq_mul_deg_lead F hp_ne hp_ne).2.1
  have hdegR1 := (pq_mul_deg_lead F (pqX_ne_zero F) hq2).2.1
  have hdegR2 := (pq_mul_deg_lead F x.2 x.2).2.1
  have hdegEq : pqDeg F (pqMul F x.1.1 x.1.1) = pqDeg F (pqMul F (pqX F) (pqMul F x.1.2 x.1.2)) :=
    congrArg (pqDeg F) hr
  rw [hdegL, hdegR1, hdegR2, pqDeg_X] at hdegEq
  omega

private def pSubstSq (F : OrderedField) : List F.F → List F.F
  | [] => []
  | c :: cs => c :: F.zero :: pSubstSq F cs

private theorem pCoeff_substSq (F : OrderedField) (p : List F.F) (n : Nat) :
    pCoeff F (pSubstSq F p) n = if n % 2 = 0 then pCoeff F p (n / 2) else F.zero := by
  induction p generalizing n with
  | nil =>
    unfold pSubstSq pCoeff
    by_cases h : n % 2 = 0
    · rw [if_pos h]
    · rw [if_neg h]
  | cons c cs ih =>
    unfold pSubstSq
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ m =>
        change pCoeff F (pSubstSq F cs) m = _
        rw [ih m]
        have hmod : (m + 2) % 2 = m % 2 := by omega
        have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
        rw [hmod, hdiv]
        rfl

private def pqSubstSq (F : OrderedField) : PolyQ F → PolyQ F :=
  Quotient.lift (fun p => pqMk F (pSubstSq F p)) (fun p q hp => Quotient.sound (fun n => by
    rw [pCoeff_substSq, pCoeff_substSq]
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_pos h, hp (n / 2)]
    · rw [if_neg h, if_neg h]))

private theorem pqSubstSq_zero (F : OrderedField) : pqSubstSq F (pqZero F) = pqZero F := rfl

private theorem pqSubstSq_one (F : OrderedField) : pqSubstSq F (pqOne F) = pqOne F :=
  Quotient.sound (fun n => by
    rw [pCoeff_substSq]
    cases n with
    | zero => rfl
    | succ k =>
      by_cases h : (k + 1) % 2 = 0
      · rw [if_pos h]; exact pCoeff_ge_length F [F.one] ((k + 1) / 2) (by dsimp; omega)
      · rw [if_neg h]; rfl)

private theorem pqSubstSq_X (F : OrderedField) : pqSubstSq F (pqX F) = pqMul F (pqX F) (pqX F) :=
  Quotient.sound (fun n => by
    rw [pCoeff_substSq, pCoeff_mul]
    cases n with
    | zero =>
      change F.zero = F.add F.zero (F.mul F.zero F.zero)
      rw [F.zero_add, of_zero_mul]
    | succ k =>
      cases k with
      | zero =>
        change F.zero = F.add (F.add F.zero (F.mul F.zero F.one)) (F.mul F.one F.zero)
        rw [F.zero_add, of_zero_mul, of_mul_zero, F.zero_add]
      | succ m =>
        cases m with
        | zero =>
          change F.one = F.add (F.add (F.add F.zero (F.mul F.zero F.zero)) (F.mul F.one F.one)) (F.mul F.zero F.zero)
          rw [F.zero_add, of_zero_mul, F.zero_add, F.one_mul, of_add_zero]
        | succ r =>
          have h0 : finSumF F (fun i => F.mul (pCoeff F [F.zero, F.one] i)
              (pCoeff F [F.zero, F.one] (r + 3 - i))) (r + 4) = F.zero := by
            apply finSumF_zero F _ (r + 4); intro i _
            cases i with
            | zero => exact of_zero_mul F _
            | succ j =>
              cases j with
              | zero =>
                rw [pCoeff_ge_length F [F.zero, F.one] (r + 3 - 1) (by dsimp; omega), of_mul_zero]
              | succ l => exact of_zero_mul F _
          rw [h0]
          by_cases hm : (r + 3) % 2 = 0
          · rw [if_pos hm]
            exact pCoeff_ge_length F [F.zero, F.one] ((r + 3) / 2) (by dsimp; omega)
          · rw [if_neg hm])

private theorem pqSubstSq_add (F : OrderedField) (a b : PolyQ F) :
    pqSubstSq F (pqAdd F a b) = pqAdd F (pqSubstSq F a) (pqSubstSq F b) :=
  Quotient.inductionOn₂ a b (fun p q => Quotient.sound (fun n => by
    rw [pCoeff_substSq, pCoeff_add F (pSubstSq F p), pCoeff_substSq, pCoeff_substSq]
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_pos h, if_pos h, pCoeff_add]
    · rw [if_neg h, if_neg h, if_neg h, F.zero_add]))

private theorem pqSubstSq_neg (F : OrderedField) (a : PolyQ F) :
    pqSubstSq F (pqNeg F a) = pqNeg F (pqSubstSq F a) :=
  Quotient.inductionOn a (fun p => Quotient.sound (fun n => by
    rw [pCoeff_substSq, pCoeff_neg F (pSubstSq F p), pCoeff_substSq]
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_pos h, pCoeff_neg]
    · rw [if_neg h, if_neg h, of_neg_zero]))

private theorem pqSubstSq_mul (F : OrderedField) (a b : PolyQ F) :
    pqSubstSq F (pqMul F a b) = pqMul F (pqSubstSq F a) (pqSubstSq F b) :=
  Quotient.inductionOn₂ a b (fun p q => Quotient.sound (fun n => by
    rw [pCoeff_substSq, pCoeff_mul]
    by_cases hn : n % 2 = 0
    · rw [if_pos hn, pCoeff_mul]
      let m := n / 2
      have hnm : n = 2 * m := by omega
      rw [hnm]
      have hsum : finSumF F (fun i => F.mul (pCoeff F (pSubstSq F p) i) (pCoeff F (pSubstSq F q) (2 * m - i))) (2 * m + 1) =
          finSumF F (fun k => F.mul (pCoeff F p k) (pCoeff F q (m - k))) (m + 1) := by
        induction m with
        | zero =>
          change F.add F.zero (F.mul (pCoeff F (pSubstSq F p) 0) (pCoeff F (pSubstSq F q) 0)) =
            F.add F.zero (F.mul (pCoeff F p 0) (pCoeff F q 0))
          rw [F.zero_add, F.zero_add, pCoeff_substSq, pCoeff_substSq]; rfl
        | succ k _ =>
          have hstep : ∀ (t : Nat) (g : Nat → F.F),
              finSumF F g (2 * (t + 1) + 1) =
              F.add (F.add (finSumF F g (2 * t + 1)) (g (2 * t + 1))) (g (2 * t + 2)) := fun _ _ => rfl
          rw [hstep k]
          have hodd : F.mul (pCoeff F (pSubstSq F p) (2 * k + 1)) (pCoeff F (pSubstSq F q) (2 * (k + 1) - (2 * k + 1))) = F.zero := by
            rw [pCoeff_substSq, if_neg (by omega), of_zero_mul]
          have heven : F.mul (pCoeff F (pSubstSq F p) (2 * k + 2)) (pCoeff F (pSubstSq F q) (2 * (k + 1) - (2 * k + 2))) =
              F.mul (pCoeff F p (k + 1)) (pCoeff F q 0) := by
            rw [pCoeff_substSq, pCoeff_substSq, if_pos (by omega), if_pos (by omega)]
            have h1 : (2 * k + 2) / 2 = k + 1 := by omega
            have h2 : (2 * (k + 1) - (2 * k + 2)) / 2 = 0 := by omega
            rw [h1, h2]
          rw [hodd, of_add_zero, heven]
          change F.add _ _ = F.add (finSumF F (fun j => F.mul (pCoeff F p j) (pCoeff F q (k + 1 - j))) (k + 1))
              (F.mul (pCoeff F p (k + 1)) (pCoeff F q (k + 1 - (k + 1))))
          have hsub0 : k + 1 - (k + 1) = 0 := Nat.sub_self _
          rw [hsub0]; congr 1
          have hgen : ∀ (q' : List F.F) (r : Nat),
              finSumF F (fun i => F.mul (pCoeff F (pSubstSq F p) i) (pCoeff F (pSubstSq F q') (2 * r + 2 - i))) (2 * r + 1) =
              finSumF F (fun j => F.mul (pCoeff F p j) (pCoeff F q' (r + 1 - j))) (r + 1) := by
            intro q' r
            induction r generalizing q' with
            | zero =>
              change F.add F.zero (F.mul (pCoeff F (pSubstSq F p) 0) (pCoeff F (pSubstSq F q') 2)) =
                F.add F.zero (F.mul (pCoeff F p 0) (pCoeff F q' 1))
              rw [F.zero_add, F.zero_add, pCoeff_substSq, pCoeff_substSq, if_pos rfl, if_pos (by decide)]
            | succ s ihs =>
              rw [hstep s]
              have ho : F.mul (pCoeff F (pSubstSq F p) (2 * s + 1)) (pCoeff F (pSubstSq F q') (2 * (s + 1) + 2 - (2 * s + 1))) = F.zero := by
                rw [pCoeff_substSq, if_neg (by omega), of_zero_mul]
              have he : F.mul (pCoeff F (pSubstSq F p) (2 * s + 2)) (pCoeff F (pSubstSq F q') (2 * (s + 1) + 2 - (2 * s + 2))) =
                  F.mul (pCoeff F p (s + 1)) (pCoeff F q' 1) := by
                rw [pCoeff_substSq, pCoeff_substSq, if_pos (by omega), if_pos (by omega)]
                have e1 : (2 * s + 2) / 2 = s + 1 := by omega
                have e2 : (2 * (s + 1) + 2 - (2 * s + 2)) / 2 = 1 := by omega
                rw [e1, e2]
              rw [ho, of_add_zero, he]
              change F.add _ _ = F.add (finSumF F (fun j => F.mul (pCoeff F p j) (pCoeff F q' (s + 1 + 1 - j))) (s + 1))
                  (F.mul (pCoeff F p (s + 1)) (pCoeff F q' (s + 1 + 1 - (s + 1))))
              have e3 : s + 1 + 1 - (s + 1) = 1 := by omega
              rw [e3]; congr 1
              cases q' with
              | nil =>
                rw [finSumF_zero F _ (2 * s + 1) (fun i _ => by
                      change F.mul _ F.zero = F.zero; exact of_mul_zero F _),
                    finSumF_zero F _ (s + 1) (fun j _ => by
                      change F.mul _ F.zero = F.zero; exact of_mul_zero F _)]
              | cons c qs =>
                have eqL : finSumF F (fun i => F.mul (pCoeff F (pSubstSq F p) i) (pCoeff F (pSubstSq F (c :: qs)) (2 * (s + 1) + 2 - i))) (2 * s + 1) =
                    finSumF F (fun i => F.mul (pCoeff F (pSubstSq F p) i) (pCoeff F (pSubstSq F qs) (2 * s + 2 - i))) (2 * s + 1) := by
                  apply finSumF_congr F _ _ (2 * s + 1); intro i hi
                  have hsub : 2 * (s + 1) + 2 - i = (2 * s + 2 - i) + 2 := by omega
                  rw [hsub]; rfl
                have eqR : finSumF F (fun j => F.mul (pCoeff F p j) (pCoeff F (c :: qs) (s + 1 + 1 - j))) (s + 1) =
                    finSumF F (fun j => F.mul (pCoeff F p j) (pCoeff F qs (s + 1 - j))) (s + 1) := by
                  apply finSumF_congr F _ _ (s + 1); intro j hj
                  have hsub : s + 1 + 1 - j = (s + 1 - j) + 1 := by omega
                  rw [hsub]; rfl
                rw [eqL, eqR]; exact ihs qs
          exact hgen q k
      have hdiv : 2 * m / 2 = m := by omega
      rw [hdiv]; exact hsum.symm
    · rw [if_neg hn, pCoeff_mul]; symm
      apply finSumF_zero F _ (n + 1); intro i hi
      rw [pCoeff_substSq, pCoeff_substSq]
      by_cases hi2 : i % 2 = 0
      · have hni : (n - i) % 2 ≠ 0 := by omega
        rw [if_neg hni, of_mul_zero]
      · rw [if_neg hi2, of_zero_mul]))

private theorem pqSubstSq_ne_zero (F : OrderedField) {a : PolyQ F} (ha : a ≠ pqZero F) :
    pqSubstSq F a ≠ pqZero F := by
  refine Quotient.inductionOn a (fun p hp => ?_) ha
  intro h0
  have hpeq : pEq F (pSubstSq F p) [] := Quotient.exact h0
  apply hp; apply Quotient.sound; intro k
  have h2k := hpeq (2 * k)
  rw [pCoeff_substSq, if_pos (by omega)] at h2k
  have hdiv : 2 * k / 2 = k := by omega
  rw [hdiv] at h2k; exact h2k

private def rfSubstSqRaw (F : OrderedField) (x : RFRaw F) : RFRaw F :=
  ⟨(pqSubstSq F x.1.1, pqSubstSq F x.1.2), pqSubstSq_ne_zero F x.2⟩

private def rfSubstSq (F : OrderedField) : RatFunc F → RatFunc F :=
  Quotient.lift (fun x => Quotient.mk (rfSetoid F) (rfSubstSqRaw F x)) (fun x y h => by
    apply Quotient.sound; change rfRel F _ _; unfold rfRel rfSubstSqRaw; dsimp only
    rw [← pqSubstSq_mul, ← pqSubstSq_mul, h])

private theorem rfSubstSq_zero (F : OrderedField) : rfSubstSq F (rfZero F) = rfZero F := by
  apply Quotient.sound; change rfRel F _ _; unfold rfRel rfSubstSqRaw rfZeroRaw; dsimp only
  rw [pqSubstSq_zero, pq_zero_mul, pq_zero_mul]

private theorem rfSubstSq_one (F : OrderedField) : rfSubstSq F (rfOne F) = rfOne F := by
  apply Quotient.sound; change rfRel F _ _; unfold rfRel rfSubstSqRaw rfOneRaw; dsimp only
  rw [pqSubstSq_one]

private theorem rfSubstSq_var (F : OrderedField) :
    rfSubstSq F (rfVar F) = rfMul F (rfVar F) (rfVar F) := by
  apply Quotient.sound; change rfRel F _ _; unfold rfRel rfSubstSqRaw rfMulRaw rfVarRaw; dsimp only
  rw [pqSubstSq_X, pqSubstSq_one, pq_mul_one, pq_mul_one]

private theorem rfSubstSq_add (F : OrderedField) (a b : RatFunc F) :
    rfSubstSq F (rfAdd F a b) = rfAdd F (rfSubstSq F a) (rfSubstSq F b) :=
  Quotient.inductionOn₂ a b (fun x y => Quotient.sound (by
    change rfRel F _ _; unfold rfRel rfSubstSqRaw rfAddRaw; dsimp only
    rw [pqSubstSq_add, pqSubstSq_mul, pqSubstSq_mul, pqSubstSq_mul]))

private theorem rfSubstSq_neg (F : OrderedField) (a : RatFunc F) :
    rfSubstSq F (rfNeg F a) = rfNeg F (rfSubstSq F a) :=
  Quotient.inductionOn a (fun x => Quotient.sound (by
    change rfRel F _ _; unfold rfRel rfSubstSqRaw rfNegRaw; dsimp only
    rw [pqSubstSq_neg]))

private theorem rfSubstSq_mul (F : OrderedField) (a b : RatFunc F) :
    rfSubstSq F (rfMul F a b) = rfMul F (rfSubstSq F a) (rfSubstSq F b) :=
  Quotient.inductionOn₂ a b (fun x y => Quotient.sound (by
    change rfRel F _ _; unfold rfRel rfSubstSqRaw rfMulRaw; dsimp only
    rw [pqSubstSq_mul, pqSubstSq_mul]))

private theorem qe_sqrtT_formallyReal (F : OrderedField) :
    let K := ratFuncField F
    let t := rfVar F
    IsFormallyReal (qeZero K t) (qeOne K t) (qeAdd K t) (qeNeg K t) (qeMul K t) := by
  dsimp only
  let K := ratFuncField F
  let t : K.F := rfVar F
  let φ : QuadExt K t → K.F := fun x => K.add (rfSubstSq F x.1) (K.mul (rfSubstSq F x.2) t)
  have hφ0 : φ (qeZero K t) = K.zero := by
    dsimp only [φ, qeZero]
    change K.add (rfSubstSq F (rfZero F)) (K.mul (rfSubstSq F (rfZero F)) t) = K.zero
    rw [rfSubstSq_zero]; change K.add K.zero (K.mul K.zero t) = K.zero; rw [of_zero_mul, K.zero_add]
  have hφ1 : φ (qeOne K t) = K.one := by
    dsimp only [φ, qeOne]
    change K.add (rfSubstSq F (rfOne F)) (K.mul (rfSubstSq F (rfZero F)) t) = K.one
    rw [rfSubstSq_one, rfSubstSq_zero]; change K.add K.one (K.mul K.zero t) = K.one; rw [of_zero_mul, of_add_zero]
  have hφNeg : ∀ x, φ (qeNeg K t x) = K.neg (φ x) := by
    rintro ⟨x1, x2⟩; dsimp only [φ, qeNeg]
    let x1' : RatFunc F := x1; let x2' : RatFunc F := x2
    change K.add (rfSubstSq F (rfNeg F x1')) (K.mul (rfSubstSq F (rfNeg F x2')) t) =
      K.neg (K.add (rfSubstSq F x1') (K.mul (rfSubstSq F x2') t))
    rw [rfSubstSq_neg, rfSubstSq_neg]
    let a : K.F := rfSubstSq F x1'; let b : K.F := rfSubstSq F x2'
    change K.add (K.neg a) (K.mul (K.neg b) t) = K.neg (K.add a (K.mul b t))
    rw [of_neg_mul, of_neg_add_distrib]
  have hφAdd : ∀ x y, φ (qeAdd K t x y) = K.add (φ x) (φ y) := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩; dsimp only [φ, qeAdd]
    let x1' : RatFunc F := x1; let x2' : RatFunc F := x2
    let y1' : RatFunc F := y1; let y2' : RatFunc F := y2
    change K.add (rfSubstSq F (rfAdd F x1' y1')) (K.mul (rfSubstSq F (rfAdd F x2' y2')) t) = _
    rw [rfSubstSq_add, rfSubstSq_add]
    let a : K.F := rfSubstSq F x1'; let b : K.F := rfSubstSq F x2'
    let c : K.F := rfSubstSq F y1'; let d : K.F := rfSubstSq F y2'
    change K.add (K.add a c) (K.mul (K.add b d) t) = K.add (K.add a (K.mul b t)) (K.add c (K.mul d t))
    rw [of_right_distrib, K.add_assoc, ← K.add_assoc c, K.add_comm c,
        K.add_assoc (K.mul b t), ← K.add_assoc]
  have hφMul : ∀ x y, φ (qeMul K t x y) = K.mul (φ x) (φ y) := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩; dsimp only [φ, qeMul]
    let x1' : RatFunc F := x1; let x2' : RatFunc F := x2
    let y1' : RatFunc F := y1; let y2' : RatFunc F := y2
    change K.add (rfSubstSq F (rfAdd F (rfMul F x1' y1') (rfMul F (rfMul F x2' y2') (rfVar F))))
        (K.mul (rfSubstSq F (rfAdd F (rfMul F x1' y2') (rfMul F x2' y1'))) t) = _
    rw [rfSubstSq_add, rfSubstSq_mul, rfSubstSq_mul, rfSubstSq_mul, rfSubstSq_var,
        rfSubstSq_add, rfSubstSq_mul, rfSubstSq_mul]
    let a : K.F := rfSubstSq F x1'; let b : K.F := rfSubstSq F x2'
    let c : K.F := rfSubstSq F y1'; let d : K.F := rfSubstSq F y2'
    change K.add (K.add (K.mul a c) (K.mul (K.mul b d) (K.mul t t)))
        (K.mul (K.add (K.mul a d) (K.mul b c)) t) =
      K.mul (K.add a (K.mul b t)) (K.add c (K.mul d t))
    rw [K.left_distrib, of_right_distrib, of_right_distrib, of_right_distrib]
    have h1 : K.mul (K.mul b d) (K.mul t t) = K.mul (K.mul b t) (K.mul d t) := by
      rw [K.mul_assoc, ← K.mul_assoc d t, K.mul_comm d t, K.mul_assoc t d, ← K.mul_assoc, K.mul_comm t d]
    have h2 : K.mul (K.mul a d) t = K.mul a (K.mul d t) := K.mul_assoc a d t
    have h3 : K.mul (K.mul b c) t = K.mul (K.mul b t) c := by
      rw [K.mul_assoc, K.mul_comm c t, ← K.mul_assoc]
    rw [h1, h2, h3, K.add_assoc, K.add_assoc]
    congr 1
    rw [K.add_comm (K.mul (K.mul b t) (K.mul d t)), K.add_assoc,
        ← K.add_assoc (K.mul a (K.mul d t)), K.add_comm (K.mul a (K.mul d t)), K.add_assoc]
  have hpush : ∀ s, SumOfSquares (qeZero K t) (qeAdd K t) (qeMul K t) s →
      SumOfSquares K.zero K.add K.mul (φ s) := by
    intro s hs
    induction hs with
    | zero => rw [hφ0]; exact SumOfSquares.zero
    | add_sq _ x _ ih => rw [hφAdd, hφMul]; exact SumOfSquares.add_sq _ (φ x) ih
  intro hs
  have hneg1 := hpush _ hs
  rw [hφNeg, hφ1] at hneg1
  exact of_formallyReal K hneg1

private theorem real_sqrt_fibers (F : OrderedField) :
    (∀ x : F.F, F.lt x F.zero → ∀ y : F.F, F.mul y y ≠ x) ∧
    (∀ y : F.F, F.mul y y = F.zero ↔ y = F.zero) ∧
    (∀ s : F.F, F.lt F.zero s →
      s ≠ F.neg s ∧ (∀ y : F.F, F.mul y y = F.mul s s ↔ y = s ∨ y = F.neg s)) := by
  refine ⟨fun x hx => of_neg_nonSquare F hx, ?_, ?_⟩
  · intro y
    constructor
    · intro h; rcases of_mul_eq_zero F h with h0 | h0 <;> exact h0
    · intro h; rw [h, of_mul_zero]
  · intro s hs
    refine ⟨fun h => of_lt_asymm F hs (h ▸ of_neg_lt_zero F hs), fun y => ?_⟩
    constructor
    · intro hsq
      have hfact : F.mul (F.add y (F.neg s)) (F.add y s) = F.zero := by
        rw [F.left_distrib, of_right_distrib, of_right_distrib, hsq, of_neg_mul, of_neg_mul,
            F.mul_comm s y, F.add_assoc, ← F.add_assoc (F.neg (F.mul y s)), of_neg_add,
            F.zero_add, F.add_neg]
      rcases of_mul_eq_zero F hfact with h1 | h2
      · left; rw [F.add_comm] at h1
        have := of_neg_unique F h1; rw [of_neg_neg] at this; exact this
      · right; rw [F.add_comm] at h2; exact of_neg_unique F h2
    · rintro (rfl | rfl)
      · rfl
      · exact of_neg_mul_neg F s s

end OMA.S_mo_71573

theorem OMA.solution : type_of% @OMA.S_mo_71573.main :=
  ⟨⟨OMA.S_mo_71573.ratOrderedField⟩,
   OMA.S_mo_71573.of_formallyReal,
   fun K d hd =>
     ⟨OMA.S_mo_71573.qe_isField K d hd,
      OMA.S_mo_71573.qe_conj_aut K d,
      OMA.S_mo_71573.qe_conj_invol K d,
      OMA.S_mo_71573.qe_conj_ne_id K d,
      OMA.S_mo_71573.qe_conj_fixed_iff K d,
      OMA.S_mo_71573.qe_galois_group K d hd⟩,
   fun K =>
     ⟨OMA.S_mo_71573.of_neg_nonSquare K (OMA.S_mo_71573.of_neg_lt_zero K (OMA.S_mo_71573.of_zero_lt_one K)),
      OMA.S_mo_71573.qe_complex_not_formallyReal K⟩,
   fun F =>
     ⟨OMA.S_mo_71573.ratFuncField F,
      OMA.S_mo_71573.rfEmbed F,
      OMA.S_mo_71573.rfVar F,
      OMA.S_mo_71573.rfEmbed_is_embedding F,
      OMA.S_mo_71573.rfVar_transcendental F,
      OMA.S_mo_71573.rf_dNeg_properties F,
      OMA.S_mo_71573.rfVar_nonSquare F,
      OMA.S_mo_71573.qe_sqrtT_formallyReal F,
      OMA.S_mo_71573.real_sqrt_fibers F⟩⟩
