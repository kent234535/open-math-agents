import OMAStatements.S_mo_461939

/-!
# Proof for mo-461939: Smooth Infinitesimal Analysis in Constructive Set Theory

Constructive (zero `Classical.choice`) proof of all five parts of `OMA.S_mo_461939.main`:
1. Basic `CRing` algebra and microcancellation / non-degeneracy of `D(R)`.
2. Undecidability of equality to `0` on `D(R)` in any nontrivial Kock–Lawvere ring.
3. Non-existence of an even piecewise absolute value function `abs : R → R` when `2` is cancellable.
4. Smooth infinitesimal calculus (unique derivatives, sum, Leibniz product, and chain rules).
5. Constructive consistency via the generic ring object in `Set^CRing` using dual numbers `A[ε]/(ε²)`.
-/

namespace OMA.S_mo_461939.Proof

open OMA.S_mo_461939

/-! ## Part 0: First-principles commutative ring arithmetic -/

private theorem add_zero (R : CRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem add_right_neg (R : CRing) (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem mul_one (R : CRing) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem right_distrib (R : CRing) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem add_left_cancel (R : CRing) {a b c : R.carrier}
    (h : R.add a b = R.add a c) : b = c := by
  calc b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [R.add_left_neg]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) (R.add a c) := by rw [h]
    _ = R.add (R.add (R.neg a) a) c := (R.add_assoc _ _ _).symm
    _ = R.add R.zero c := by rw [R.add_left_neg]
    _ = c := R.zero_add c

private theorem mul_zero (R : CRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  apply add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, add_zero]

private theorem zero_mul (R : CRing) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

private theorem neg_unique (R : CRing) {a b : R.carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply add_left_cancel R (a := a)
  rw [h, add_right_neg]

private theorem mul_neg (R : CRing) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply neg_unique R
  rw [← R.left_distrib, add_right_neg, mul_zero]

private theorem neg_mul (R : CRing) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

private theorem neg_eq_zero (R : CRing) {a : R.carrier} (h : R.neg a = R.zero) :
    a = R.zero := by
  calc a = R.add R.zero a := (R.zero_add a).symm
    _ = R.add (R.neg a) a := by rw [h]
    _ = R.zero := R.add_left_neg a

private theorem add_four_swap (R : CRing) (a b c d : R.carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  calc R.add (R.add a b) (R.add c d)
      = R.add a (R.add b (R.add c d)) := R.add_assoc _ _ _
    _ = R.add a (R.add (R.add b c) d) := by rw [R.add_assoc]
    _ = R.add a (R.add (R.add c b) d) := by rw [R.add_comm b c]
    _ = R.add a (R.add c (R.add b d)) := by rw [R.add_assoc]
    _ = R.add (R.add a c) (R.add b d) := (R.add_assoc _ _ _).symm

private def negD (R : CRing) (d : D R) : D R :=
  ⟨R.neg d.val, by
    rw [neg_mul, mul_neg]
    have hnn : R.neg (R.neg (R.mul d.val d.val)) = R.mul d.val d.val :=
      (neg_unique R (R.add_left_neg _)).symm
    rw [hnn, d.property]⟩

private def scaleD (R : CRing) (c : R.carrier) (d : D R) : D R :=
  ⟨R.mul c d.val, by
    calc R.mul (R.mul c d.val) (R.mul c d.val)
        = R.mul c (R.mul d.val (R.mul c d.val)) := R.mul_assoc _ _ _
      _ = R.mul c (R.mul (R.mul d.val c) d.val) := by rw [R.mul_assoc]
      _ = R.mul c (R.mul (R.mul c d.val) d.val) := by rw [R.mul_comm d.val c]
      _ = R.mul c (R.mul c (R.mul d.val d.val)) := by rw [R.mul_assoc]
      _ = R.mul c (R.mul c R.zero) := by rw [d.property]
      _ = R.zero := by rw [mul_zero, mul_zero]⟩

/-! ## Part 1: Microcancellation and non-degeneracy of `D(R)` -/

private theorem microcancel (R : CRing) (hkl : KockLawvere R) (a b : R.carrier)
    (h : ∀ d : D R, R.mul a d.val = R.mul b d.val) : a = b := by
  obtain ⟨c, _, huniq⟩ := hkl (fun d => R.mul a d.val)
  have ha : a = c := huniq a (fun d => by
    change R.mul a d.val = R.add (R.mul a R.zero) (R.mul a d.val)
    rw [mul_zero, R.zero_add])
  have hb : b = c := huniq b (fun d => by
    change R.mul a d.val = R.add (R.mul a R.zero) (R.mul b d.val)
    rw [mul_zero, R.zero_add, h d])
  rw [ha, hb]

private theorem d_nondegenerate (R : CRing) (hkl : KockLawvere R)
    (hne : R.zero ≠ R.one) : ¬ ∀ d : D R, d.val = R.zero := by
  intro hall
  apply hne
  apply microcancel R hkl R.zero R.one
  intro d
  rw [hall d, mul_zero, mul_zero]

/-! ## Part 2: Undecidability of equality to `0` on `D(R)` -/

private theorem no_decidable_eq_zero_D (R : CRing) (hkl : KockLawvere R)
    (hne : R.zero ≠ R.one) :
    ¬ ∃ eqZero : D R → Bool, ∀ d : D R, eqZero d = true ↔ d.val = R.zero := by
  rintro ⟨eqZero, heq⟩
  let blip : D R → R.carrier := fun d => if eqZero d then R.zero else R.one
  have h0 : eqZero (zeroD R) = true := (heq (zeroD R)).mpr rfl
  have hblip0 : blip (zeroD R) = R.zero := by
    change (if eqZero (zeroD R) then R.zero else R.one) = R.zero
    rw [h0]
    rfl
  obtain ⟨b, hb, _⟩ := hkl blip
  apply d_nondegenerate R hkl hne
  intro d
  cases h : eqZero d with
  | true => exact (heq d).mp h
  | false =>
    have hbd := hb d
    rw [hblip0, R.zero_add] at hbd
    have h1 : R.one = R.mul b d.val := by
      have : blip d = R.one := by
        change (if eqZero d then R.zero else R.one) = R.one
        rw [h]
        rfl
      rw [← this]
      exact hbd
    calc d.val = R.mul R.one d.val := (R.one_mul d.val).symm
      _ = R.mul (R.mul b d.val) d.val := by rw [h1]
      _ = R.mul b (R.mul d.val d.val) := R.mul_assoc _ _ _
      _ = R.mul b R.zero := by rw [d.property]
      _ = R.zero := mul_zero R b

/-! ## Part 3: Obstruction from an even piecewise absolute value function -/

private theorem no_even_piecewise_abs (R : CRing) (hkl : KockLawvere R)
    (hne : R.zero ≠ R.one)
    (h2 : ∀ x : R.carrier, R.add x x = R.zero → x = R.zero) :
    ¬ ∃ abs : R.carrier → R.carrier,
      abs R.zero = R.zero ∧
      (∀ x : R.carrier, abs (R.neg x) = abs x) ∧
      (∀ x : R.carrier, abs x = x ∨ abs x = R.neg x) := by
  rintro ⟨abs, habs0, heven, hpm⟩
  obtain ⟨b, hb, _⟩ := hkl (fun d => abs d.val)
  have hbd : ∀ d : D R, abs d.val = R.mul b d.val := by
    intro d
    have h := hb d
    change abs d.val = R.add (abs R.zero) (R.mul b d.val) at h
    rw [habs0, R.zero_add] at h
    exact h
  have h2b : R.add b b = R.zero := by
    apply microcancel R hkl (R.add b b) R.zero
    intro d
    have hpos : abs d.val = R.mul b d.val := hbd d
    have hneg : abs (R.neg d.val) = R.mul b (R.neg d.val) := hbd (negD R d)
    rw [heven d.val, hpos, mul_neg] at hneg
    calc R.mul (R.add b b) d.val
        = R.add (R.mul b d.val) (R.mul b d.val) := right_distrib R b b d.val
      _ = R.add (R.neg (R.mul b d.val)) (R.mul b d.val) := by rw [← hneg]
      _ = R.zero := R.add_left_neg _
      _ = R.mul R.zero d.val := (zero_mul R d.val).symm
  have hb0 : b = R.zero := h2 b h2b
  apply d_nondegenerate R hkl hne
  intro d
  have h0 : abs d.val = R.zero := by
    rw [hbd d, hb0, zero_mul]
  cases hpm d.val with
  | inl hp => rw [← hp, h0]
  | inr hn => exact neg_eq_zero R (by rw [← hn, h0])

/-! ## Part 4: Smooth infinitesimal calculus from Kock–Lawvere -/

private theorem deriv_exists_unique (R : CRing) (hkl : KockLawvere R)
    (f : R.carrier → R.carrier) (x : R.carrier) :
    ∃ y : R.carrier, HasDeriv R f x y ∧ ∀ y' : R.carrier, HasDeriv R f x y' → y' = y := by
  obtain ⟨y, hy, huniq⟩ := hkl (fun d => f (R.add x d.val))
  have hf0 : f (R.add x (zeroD R).val) = f x := by
    change f (R.add x R.zero) = f x
    rw [add_zero]
  refine ⟨y, ?_, ?_⟩
  · intro d
    have h := hy d
    rw [hf0] at h
    exact h
  · intro y' hy'
    apply huniq y'
    intro d
    rw [hf0]
    exact hy' d

private theorem deriv_add (R : CRing) (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier)
    (hf : HasDeriv R f x y₁) (hg : HasDeriv R g x y₂) :
    HasDeriv R (fun t => R.add (f t) (g t)) x (R.add y₁ y₂) := by
  intro d
  dsimp only
  rw [hf d, hg d, add_four_swap, right_distrib]

private theorem deriv_mul (R : CRing) (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier)
    (hf : HasDeriv R f x y₁) (hg : HasDeriv R g x y₂) :
    HasDeriv R (fun t => R.mul (f t) (g t)) x (R.add (R.mul y₁ (g x)) (R.mul (f x) y₂)) := by
  intro d
  have hquad : R.mul (R.mul y₁ d.val) (R.mul y₂ d.val) = R.zero := by
    calc R.mul (R.mul y₁ d.val) (R.mul y₂ d.val)
        = R.mul y₁ (R.mul d.val (R.mul y₂ d.val)) := R.mul_assoc _ _ _
      _ = R.mul y₁ (R.mul (R.mul d.val y₂) d.val) := by rw [R.mul_assoc]
      _ = R.mul y₁ (R.mul (R.mul y₂ d.val) d.val) := by rw [R.mul_comm d.val y₂]
      _ = R.mul y₁ (R.mul y₂ (R.mul d.val d.val)) := by rw [R.mul_assoc]
      _ = R.mul y₁ (R.mul y₂ R.zero) := by rw [d.property]
      _ = R.zero := by rw [mul_zero, mul_zero]
  have hterm1 : R.mul (R.mul y₁ d.val) (g x) = R.mul (R.mul y₁ (g x)) d.val := by
    calc R.mul (R.mul y₁ d.val) (g x)
        = R.mul y₁ (R.mul d.val (g x)) := R.mul_assoc _ _ _
      _ = R.mul y₁ (R.mul (g x) d.val) := by rw [R.mul_comm d.val (g x)]
      _ = R.mul (R.mul y₁ (g x)) d.val := (R.mul_assoc _ _ _).symm
  have hterm2 : R.mul (f x) (R.mul y₂ d.val) = R.mul (R.mul (f x) y₂) d.val :=
    (R.mul_assoc _ _ _).symm
  dsimp only
  rw [hf d, hg d]
  calc R.mul (R.add (f x) (R.mul y₁ d.val)) (R.add (g x) (R.mul y₂ d.val))
      = R.add (R.mul (f x) (R.add (g x) (R.mul y₂ d.val)))
              (R.mul (R.mul y₁ d.val) (R.add (g x) (R.mul y₂ d.val))) := right_distrib _ _ _ _
    _ = R.add (R.add (R.mul (f x) (g x)) (R.mul (f x) (R.mul y₂ d.val)))
              (R.add (R.mul (R.mul y₁ d.val) (g x)) (R.mul (R.mul y₁ d.val) (R.mul y₂ d.val))) := by
        rw [R.left_distrib, R.left_distrib]
    _ = R.add (R.add (R.mul (f x) (g x)) (R.mul (R.mul (f x) y₂) d.val))
              (R.add (R.mul (R.mul y₁ (g x)) d.val) R.zero) := by
        rw [hterm1, hterm2, hquad]
    _ = R.add (R.mul (f x) (g x))
              (R.add (R.mul (R.mul (f x) y₂) d.val) (R.mul (R.mul y₁ (g x)) d.val)) := by
        rw [add_zero, R.add_assoc]
    _ = R.add (R.mul (f x) (g x))
              (R.add (R.mul (R.mul y₁ (g x)) d.val) (R.mul (R.mul (f x) y₂) d.val)) := by
        rw [R.add_comm (R.mul (R.mul (f x) y₂) d.val)]
    _ = R.add (R.mul (f x) (g x))
              (R.mul (R.add (R.mul y₁ (g x)) (R.mul (f x) y₂)) d.val) := by
        rw [← right_distrib]

private theorem deriv_comp (R : CRing) (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier)
    (hf : HasDeriv R f x y₁) (hg : HasDeriv R g (f x) y₂) :
    HasDeriv R (fun t => g (f t)) x (R.mul y₂ y₁) := by
  intro d
  have h1 := hf d
  have h2 := hg (scaleD R y₁ d)
  change g (R.add (f x) (R.mul y₁ d.val)) = R.add (g (f x)) (R.mul y₂ (R.mul y₁ d.val)) at h2
  dsimp only
  rw [h1, h2, R.mul_assoc]

/-! ## Part 5: Constructive consistency via the Zariski/Weil presheaf topos `Set^CRing` -/

private def intCRing : CRing where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

private def dualRing (A : CRing) : CRing where
  carrier := A.carrier × A.carrier
  zero := (A.zero, A.zero)
  one := (A.one, A.zero)
  add p q := (A.add p.1 q.1, A.add p.2 q.2)
  mul p q := (A.mul p.1 q.1, A.add (A.mul p.1 q.2) (A.mul p.2 q.1))
  neg p := (A.neg p.1, A.neg p.2)
  add_assoc p q r := Prod.ext (A.add_assoc p.1 q.1 r.1) (A.add_assoc p.2 q.2 r.2)
  zero_add p := Prod.ext (A.zero_add p.1) (A.zero_add p.2)
  add_comm p q := Prod.ext (A.add_comm p.1 q.1) (A.add_comm p.2 q.2)
  add_left_neg p := Prod.ext (A.add_left_neg p.1) (A.add_left_neg p.2)
  mul_assoc p q r := by
    apply Prod.ext
    · exact A.mul_assoc p.1 q.1 r.1
    · dsimp only
      rw [right_distrib, A.left_distrib, A.mul_assoc, A.mul_assoc, A.mul_assoc, A.add_assoc]
  one_mul p := by
    apply Prod.ext
    · exact A.one_mul p.1
    · dsimp only
      rw [A.one_mul, zero_mul, add_zero]
  mul_comm p q := by
    apply Prod.ext
    · exact A.mul_comm p.1 q.1
    · dsimp only
      rw [A.mul_comm p.1 q.2, A.mul_comm p.2 q.1, A.add_comm]
  left_distrib p q r := by
    apply Prod.ext
    · exact A.left_distrib p.1 q.1 r.1
    · dsimp only
      rw [A.left_distrib, A.left_distrib, add_four_swap]

private def dualInl (A : CRing) : RingHom A (dualRing A) where
  toFun x := (x, A.zero)
  map_zero := rfl
  map_one := rfl
  map_add x y := Prod.ext rfl (A.zero_add A.zero).symm
  map_mul x y := Prod.ext rfl (by
    dsimp only [dualRing]
    rw [mul_zero, zero_mul, A.zero_add])

private def epsD (A : CRing) : D (dualRing A) :=
  ⟨(A.zero, A.one), Prod.ext (mul_zero A A.zero) (by
    dsimp only [dualRing]
    rw [zero_mul, mul_zero, A.zero_add])⟩

private def dualEval {A B : CRing} (φ : RingHom A B) (d : D B) : RingHom (dualRing A) B where
  toFun p := B.add (φ.toFun p.1) (B.mul (φ.toFun p.2) d.val)
  map_zero := by
    dsimp only [dualRing]
    rw [φ.map_zero, zero_mul, B.zero_add]
  map_one := by
    dsimp only [dualRing]
    rw [φ.map_one, φ.map_zero, zero_mul, add_zero]
  map_add p q := by
    dsimp only [dualRing]
    rw [φ.map_add, φ.map_add, right_distrib, add_four_swap]
  map_mul p q := by
    dsimp only [dualRing]
    rw [φ.map_mul, φ.map_add, φ.map_mul, φ.map_mul, right_distrib]
    have hquad : B.mul (B.mul (φ.toFun p.2) d.val) (B.mul (φ.toFun q.2) d.val) = B.zero := by
      calc B.mul (B.mul (φ.toFun p.2) d.val) (B.mul (φ.toFun q.2) d.val)
          = B.mul (φ.toFun p.2) (B.mul d.val (B.mul (φ.toFun q.2) d.val)) := B.mul_assoc _ _ _
        _ = B.mul (φ.toFun p.2) (B.mul (B.mul d.val (φ.toFun q.2)) d.val) := by rw [B.mul_assoc]
        _ = B.mul (φ.toFun p.2) (B.mul (B.mul (φ.toFun q.2) d.val) d.val) := by
            rw [B.mul_comm d.val (φ.toFun q.2)]
        _ = B.mul (φ.toFun p.2) (B.mul (φ.toFun q.2) (B.mul d.val d.val)) := by rw [B.mul_assoc]
        _ = B.mul (φ.toFun p.2) (B.mul (φ.toFun q.2) B.zero) := by rw [d.property]
        _ = B.zero := by rw [mul_zero, mul_zero]
    have ht1 : B.mul (φ.toFun p.1) (B.mul (φ.toFun q.2) d.val) =
        B.mul (B.mul (φ.toFun p.1) (φ.toFun q.2)) d.val := (B.mul_assoc _ _ _).symm
    have ht2 : B.mul (B.mul (φ.toFun p.2) d.val) (φ.toFun q.1) =
        B.mul (B.mul (φ.toFun p.2) (φ.toFun q.1)) d.val := by
      calc B.mul (B.mul (φ.toFun p.2) d.val) (φ.toFun q.1)
          = B.mul (φ.toFun p.2) (B.mul d.val (φ.toFun q.1)) := B.mul_assoc _ _ _
        _ = B.mul (φ.toFun p.2) (B.mul (φ.toFun q.1) d.val) := by rw [B.mul_comm d.val]
        _ = B.mul (B.mul (φ.toFun p.2) (φ.toFun q.1)) d.val := (B.mul_assoc _ _ _).symm
    symm
    calc B.mul (B.add (φ.toFun p.1) (B.mul (φ.toFun p.2) d.val))
               (B.add (φ.toFun q.1) (B.mul (φ.toFun q.2) d.val))
        = B.add (B.mul (φ.toFun p.1) (B.add (φ.toFun q.1) (B.mul (φ.toFun q.2) d.val)))
                (B.mul (B.mul (φ.toFun p.2) d.val) (B.add (φ.toFun q.1) (B.mul (φ.toFun q.2) d.val))) :=
          right_distrib _ _ _ _
      _ = B.add (B.add (B.mul (φ.toFun p.1) (φ.toFun q.1))
                       (B.mul (φ.toFun p.1) (B.mul (φ.toFun q.2) d.val)))
                (B.add (B.mul (B.mul (φ.toFun p.2) d.val) (φ.toFun q.1))
                       (B.mul (B.mul (φ.toFun p.2) d.val) (B.mul (φ.toFun q.2) d.val))) := by
          rw [B.left_distrib, B.left_distrib]
      _ = B.add (B.add (B.mul (φ.toFun p.1) (φ.toFun q.1))
                       (B.mul (B.mul (φ.toFun p.1) (φ.toFun q.2)) d.val))
                (B.add (B.mul (B.mul (φ.toFun p.2) (φ.toFun q.1)) d.val) B.zero) := by
          rw [ht1, ht2, hquad]
      _ = B.add (B.mul (φ.toFun p.1) (φ.toFun q.1))
                (B.add (B.mul (B.mul (φ.toFun p.1) (φ.toFun q.2)) d.val)
                       (B.mul (B.mul (φ.toFun p.2) (φ.toFun q.1)) d.val)) := by
          rw [add_zero, B.add_assoc]

private theorem ringHom_ext {A B : CRing} {φ ψ : RingHom A B}
    (h : ∀ x : A.carrier, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ
  cases ψ
  congr
  funext x
  exact h x

private theorem dualEval_comp_dualInl {A B : CRing} (φ : RingHom A B) (d : D B) :
    RingHom.comp (dualEval φ d) (dualInl A) = φ := by
  apply ringHom_ext
  intro x
  change B.add (φ.toFun x) (B.mul (φ.toFun A.zero) d.val) = φ.toFun x
  rw [φ.map_zero, zero_mul, add_zero]

private theorem mapD_dualEval_epsD {A B : CRing} (φ : RingHom A B) (d : D B) :
    mapD (dualEval φ d) (epsD A) = d := by
  apply Subtype.ext
  change B.add (φ.toFun A.zero) (B.mul (φ.toFun A.one) d.val) = d.val
  rw [φ.map_zero, φ.map_one, B.one_mul, B.zero_add]

private theorem internal_kock_lawvere (A : CRing) (f : InternalDFun A) :
    ∃ b : A.carrier,
      (∀ (B : CRing) (φ : RingHom A B) (d : D B),
        f.app B φ d =
          B.add (φ.toFun (f.app A (RingHom.id A) (zeroD A))) (B.mul (φ.toFun b) d.val)) ∧
      (∀ b' : A.carrier,
        (∀ (B : CRing) (φ : RingHom A B) (d : D B),
          f.app B φ d =
            B.add (φ.toFun (f.app A (RingHom.id A) (zeroD A))) (B.mul (φ.toFun b') d.val)) →
        b' = b) := by
  let p := f.app (dualRing A) (dualInl A) (epsD A)
  have hp1 : p.1 = f.app A (RingHom.id A) (zeroD A) := by
    have hnat := f.natural (dualEval (RingHom.id A) (zeroD A)) (dualInl A) (epsD A)
    rw [dualEval_comp_dualInl, mapD_dualEval_epsD] at hnat
    have heval : (dualEval (RingHom.id A) (zeroD A)).toFun p = p.1 := by
      change A.add p.1 (A.mul p.2 A.zero) = p.1
      rw [mul_zero, add_zero]
    rw [← heval]
    exact hnat
  refine ⟨p.2, ?_, ?_⟩
  · intro B φ d
    have hnat := f.natural (dualEval φ d) (dualInl A) (epsD A)
    rw [dualEval_comp_dualInl, mapD_dualEval_epsD] at hnat
    rw [← hnat]
    change B.add (φ.toFun p.1) (B.mul (φ.toFun p.2) d.val) = _
    rw [hp1]
  · intro b' hb'
    have hspec := hb' (dualRing A) (dualInl A) (epsD A)
    have h2 : p.2 = ((dualRing A).add ((dualInl A).toFun (f.app A (RingHom.id A) (zeroD A)))
        ((dualRing A).mul ((dualInl A).toFun b') (epsD A).val)).2 :=
      congrArg Prod.snd hspec
    dsimp only [dualRing, dualInl, epsD] at h2
    rw [mul_one, zero_mul, add_zero, A.zero_add] at h2
    exact h2.symm

private theorem internal_smoothness (A : CRing) (f : InternalRFun A) (x : A.carrier) :
    ∃ y : A.carrier,
      (∀ (B : CRing) (φ : RingHom A B) (d : D B),
        f.app B φ (B.add (φ.toFun x) d.val) =
          B.add (f.app B φ (φ.toFun x)) (B.mul (φ.toFun y) d.val)) ∧
      (∀ y' : A.carrier,
        (∀ (B : CRing) (φ : RingHom A B) (d : D B),
          f.app B φ (B.add (φ.toFun x) d.val) =
            B.add (f.app B φ (φ.toFun x)) (B.mul (φ.toFun y') d.val)) →
        y' = y) := by
  let g : InternalDFun A :=
    { app := fun B φ d => f.app B φ (B.add (φ.toFun x) d.val)
      natural := fun ψ φ d => by
        rw [f.natural ψ φ, ψ.map_add]
        rfl }
  have hg0 : ∀ (B : CRing) (φ : RingHom A B),
      φ.toFun (g.app A (RingHom.id A) (zeroD A)) = f.app B φ (φ.toFun x) := by
    intro B φ
    have hcomp : RingHom.comp φ (RingHom.id A) = φ := ringHom_ext (fun _ => rfl)
    change φ.toFun (f.app A (RingHom.id A) (A.add x A.zero)) = f.app B φ (φ.toFun x)
    rw [add_zero, f.natural φ (RingHom.id A) x, hcomp]
  obtain ⟨y, hy, huniq⟩ := internal_kock_lawvere A g
  refine ⟨y, ?_, ?_⟩
  · intro B φ d
    have h := hy B φ d
    rw [hg0 B φ] at h
    exact h
  · intro y' hy'
    apply huniq y'
    intro B φ d
    rw [hg0 B φ]
    exact hy' B φ d

/-! ## Assembly of `OMA.solution` -/

theorem main_proved :
    (∀ R : CRing, KockLawvere R →
      (∀ a b : R.carrier, (∀ d : D R, R.mul a d.val = R.mul b d.val) → a = b) ∧
      (R.zero ≠ R.one → ¬ ∀ d : D R, d.val = R.zero)) ∧
    (∀ R : CRing, KockLawvere R → R.zero ≠ R.one →
      ¬ ∃ eqZero : D R → Bool, ∀ d : D R, eqZero d = true ↔ d.val = R.zero) ∧
    (∀ R : CRing, KockLawvere R → R.zero ≠ R.one →
      (∀ x : R.carrier, R.add x x = R.zero → x = R.zero) →
      ¬ ∃ abs : R.carrier → R.carrier,
        abs R.zero = R.zero ∧
        (∀ x : R.carrier, abs (R.neg x) = abs x) ∧
        (∀ x : R.carrier, abs x = x ∨ abs x = R.neg x)) ∧
    (∀ R : CRing, KockLawvere R →
      (∀ (f : R.carrier → R.carrier) (x : R.carrier),
        ∃ y : R.carrier, HasDeriv R f x y ∧ ∀ y' : R.carrier, HasDeriv R f x y' → y' = y) ∧
      (∀ (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier),
        HasDeriv R f x y₁ → HasDeriv R g x y₂ →
        HasDeriv R (fun t => R.add (f t) (g t)) x (R.add y₁ y₂)) ∧
      (∀ (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier),
        HasDeriv R f x y₁ → HasDeriv R g x y₂ →
        HasDeriv R (fun t => R.mul (f t) (g t)) x (R.add (R.mul y₁ (g x)) (R.mul (f x) y₂))) ∧
      (∀ (f g : R.carrier → R.carrier) (x y₁ y₂ : R.carrier),
        HasDeriv R f x y₁ → HasDeriv R g (f x) y₂ →
        HasDeriv R (fun t => g (f t)) x (R.mul y₂ y₁))) ∧
    ((∃ A : CRing, A.zero ≠ A.one) ∧
      (∀ (A : CRing) (f : InternalDFun A),
        ∃ b : A.carrier,
          (∀ (B : CRing) (φ : RingHom A B) (d : D B),
            f.app B φ d = B.add (φ.toFun (f.app A (RingHom.id A) (zeroD A))) (B.mul (φ.toFun b) d.val)) ∧
          (∀ b' : A.carrier,
            (∀ (B : CRing) (φ : RingHom A B) (d : D B),
              f.app B φ d = B.add (φ.toFun (f.app A (RingHom.id A) (zeroD A))) (B.mul (φ.toFun b') d.val)) →
            b' = b)) ∧
      (∀ (A : CRing) (f : InternalRFun A) (x : A.carrier),
        ∃ y : A.carrier,
          (∀ (B : CRing) (φ : RingHom A B) (d : D B),
            f.app B φ (B.add (φ.toFun x) d.val) =
              B.add (f.app B φ (φ.toFun x)) (B.mul (φ.toFun y) d.val)) ∧
          (∀ y' : A.carrier,
            (∀ (B : CRing) (φ : RingHom A B) (d : D B),
              f.app B φ (B.add (φ.toFun x) d.val) =
                B.add (f.app B φ (φ.toFun x)) (B.mul (φ.toFun y') d.val)) →
            y' = y))) :=
  ⟨fun R hkl => ⟨microcancel R hkl, d_nondegenerate R hkl⟩,
   no_decidable_eq_zero_D,
   no_even_piecewise_abs,
   fun R hkl => ⟨deriv_exists_unique R hkl, deriv_add R, deriv_mul R, deriv_comp R⟩,
   ⟨⟨intCRing, show (0 : Int) ≠ 1 by decide⟩, internal_kock_lawvere, internal_smoothness⟩⟩

end OMA.S_mo_461939.Proof

theorem OMA.solution : type_of% @OMA.S_mo_461939.main :=
  OMA.S_mo_461939.Proof.main_proved
