import OMAStatements.S_mo_30350

open OMA.S_mo_30350

namespace OMA.P_mo_30350

/-! ### Part 1: Natural van der Kallen isomorphism K_2(R[ε]/(ε^2), (ε)) ≃+ Ω^1_{R/ℤ} -/

private abbrev kd {R : Type} [CommRing R] (a b : R) : KaehlerDiff R :=
  Quot.mk _ (KaehlerExpr.diff a b)

private abbrev rkSym {R : Type} [CommRing R] (x y : DualNum R)
    (h : x.re = 0 ∨ y.re = 0) : RelK2Dual R :=
  Quot.mk _ (RelK2Expr.sym x y h)

private lemma kd_add_left {R : Type} [CommRing R] (a₁ a₂ b : R) :
    kd (a₁ + a₂) b = kd a₁ b + kd a₂ b :=
  Quot.sound (KaehlerRel.add_left a₁ a₂ b)

private lemma kd_add_right {R : Type} [CommRing R] (a b₁ b₂ : R) :
    kd a (b₁ + b₂) = kd a b₁ + kd a b₂ :=
  Quot.sound (KaehlerRel.add_right a b₁ b₂)

private lemma kd_leibniz {R : Type} [CommRing R] (a b c : R) :
    kd a (b * c) = kd (a * b) c + kd (a * c) b :=
  Quot.sound (KaehlerRel.leibniz a b c)

private lemma kd_zero_left {R : Type} [CommRing R] (b : R) :
    kd (0 : R) b = 0 := by
  have h : kd (0 : R) b + kd 0 b = kd 0 b := by
    rw [← kd_add_left, zero_add]
  simpa using congrArg (fun z => z - kd (0 : R) b) h

private lemma kd_zero_right {R : Type} [CommRing R] (a : R) :
    kd a (0 : R) = 0 := by
  have h : kd a (0 : R) + kd a 0 = kd a 0 := by
    rw [← kd_add_right, zero_add]
  simpa using congrArg (fun z => z - kd a (0 : R)) h

private lemma kd_neg_left {R : Type} [CommRing R] (a b : R) :
    kd (-a) b = -kd a b := by
  have h : kd (-a) b + kd a b = 0 := by
    rw [← kd_add_left, neg_add_cancel, kd_zero_left]
  exact eq_neg_of_add_eq_zero_left h

private lemma kd_neg_right {R : Type} [CommRing R] (a b : R) :
    kd a (-b) = -kd a b := by
  have h : kd a (-b) + kd a b = 0 := by
    rw [← kd_add_right, neg_add_cancel, kd_zero_right]
  exact eq_neg_of_add_eq_zero_left h

private def phiExpr {R : Type} [CommRing R] : RelK2Expr R → KaehlerDiff R
  | .zero => 0
  | .add a b => phiExpr a + phiExpr b
  | .neg a => -phiExpr a
  | .sym x y _ => kd x.eps y.re - kd y.eps x.re

private lemma phiExpr_respects {R : Type} [CommRing R]
    {a b : RelK2Expr R} (h : RelK2Rel R a b) :
    phiExpr a = phiExpr b := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
  | neg_congr _ ih => exact congrArg Neg.neg ih
  | add_assoc a b c => exact add_assoc _ _ _
  | zero_add a => exact zero_add _
  | add_comm a b => exact add_comm _ _
  | neg_add_cancel a => exact neg_add_cancel _
  | ds1 x y _ _ =>
      simp only [phiExpr, DualNum.neg, kd_neg_left, kd_neg_right, neg_neg, sub_eq_add_neg]
      rw [add_comm (kd x.eps y.re) (-kd y.eps x.re), add_assoc,
          add_left_comm (kd x.eps y.re), add_neg_cancel, add_zero, neg_add_cancel]
  | ds2 x y z hxy hxz _ =>
      simp only [phiExpr, DualNum.add, DualNum.mul]
      cases hxy with
      | inl hx =>
          rw [hx, zero_mul, add_zero, kd_zero_right, kd_zero_right, kd_zero_right,
              sub_zero, sub_zero, sub_zero, kd_add_right]
      | inr hy =>
          cases hxz with
          | inl hx =>
              rw [hx, zero_mul, add_zero, kd_zero_right, kd_zero_right, kd_zero_right,
                  sub_zero, sub_zero, sub_zero, kd_add_right]
          | inr hz =>
              simp only [hy, hz, mul_zero, zero_mul, add_zero, kd_zero_right, zero_sub,
                  kd_add_left, neg_add]
  | ds3 x y z _ _ _ =>
      simp only [phiExpr, DualNum.mul]
      rw [kd_leibniz x.eps y.re z.re, kd_add_left (y.re * z.eps) (y.eps * z.re) x.re,
          kd_add_left (x.re * y.eps) (x.eps * y.re) z.re, kd_leibniz z.eps x.re y.re,
          kd_add_left (x.re * z.eps) (x.eps * z.re) y.re, kd_leibniz y.eps x.re z.re]
      have h1 : z.eps * x.re = x.re * z.eps := mul_comm _ _
      have h2 : y.eps * x.re = x.re * y.eps := mul_comm _ _
      have h3 : z.eps * y.re = y.re * z.eps := mul_comm _ _
      rw [h1, h2, h3]
      simp only [sub_eq_add_neg, neg_add, add_assoc]
      have cancel1 : ∀ (u v w t p q : KaehlerDiff R),
          u + (v + (-w + -t)) = p + (u + (-q + (-w + (q + (v + (-p + -t)))))) := by
        intro u v w t p q
        calc u + (v + (-w + -t))
            = (u + (v + (-w + -t))) + (p + -p) + (q + -q) := by
                rw [add_neg_cancel, add_neg_cancel, add_zero, add_zero]
          _ = p + (u + (-q + (-w + (q + (v + (-p + -t)))))) := by
                simp only [add_assoc, add_left_comm, add_comm]
      exact cancel1 _ _ _ _ _ _

private def phiHom (R : Type) [CommRing R] : RelK2Dual R →+ KaehlerDiff R where
  toFun := Quot.lift phiExpr (fun _ _ h => phiExpr_respects h)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private lemma phiHom_natural {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : RelK2Dual R) :
    phiHom S (RelK2Dual.map f x) = KaehlerDiff.map f (phiHom R x) := by
  refine Quot.inductionOn x fun e => ?_
  induction e with
  | zero => rfl
  | add a b iha ihb =>
      change phiHom S (RelK2Dual.map f (Quot.mk _ a) + RelK2Dual.map f (Quot.mk _ b)) =
             KaehlerDiff.map f (phiHom R (Quot.mk _ a) + phiHom R (Quot.mk _ b))
      rw [map_add, map_add, iha, ihb]
  | neg a iha =>
      change phiHom S (-RelK2Dual.map f (Quot.mk _ a)) =
             KaehlerDiff.map f (-phiHom R (Quot.mk _ a))
      rw [map_neg, map_neg, iha]
  | sym u v h =>
      change kd (f u.eps) (f v.re) - kd (f v.eps) (f u.re) =
             KaehlerDiff.map f (kd u.eps v.re - kd v.eps u.re)
      rw [map_sub]
      rfl

/-! ### Inverse map ψ : Ω^1_{R/ℤ} →+ K_2(R[ε]/(ε^2), (ε)) -/

private lemma rkSym_ds1 {R : Type} [CommRing R] (x y : DualNum R)
    (h : x.re = 0 ∨ y.re = 0)
    (h' : (DualNum.neg y).re = 0 ∨ (DualNum.neg x).re = 0) :
    rkSym x y h + rkSym (DualNum.neg y) (DualNum.neg x) h' = 0 :=
  Quot.sound (RelK2Rel.ds1 x y h h')

private lemma rkSym_ds2 {R : Type} [CommRing R] (x y z : DualNum R)
    (hxy : x.re = 0 ∨ y.re = 0)
    (hxz : x.re = 0 ∨ z.re = 0)
    (hxyz : x.re = 0 ∨
      (DualNum.add (DualNum.add y z) (DualNum.mul x (DualNum.mul y z))).re = 0) :
    rkSym x y hxy + rkSym x z hxz =
      rkSym x (DualNum.add (DualNum.add y z) (DualNum.mul x (DualNum.mul y z))) hxyz :=
  Quot.sound (RelK2Rel.ds2 x y z hxy hxz hxyz)

private lemma rkSym_ds3 {R : Type} [CommRing R] (x y z : DualNum R)
    (h1 : x.re = 0 ∨ (DualNum.mul y z).re = 0)
    (h2 : (DualNum.mul x y).re = 0 ∨ z.re = 0)
    (h3 : (DualNum.mul x z).re = 0 ∨ y.re = 0) :
    rkSym x (DualNum.mul y z) h1 =
      rkSym (DualNum.mul x y) z h2 + rkSym (DualNum.mul x z) y h3 :=
  Quot.sound (RelK2Rel.ds3 x y z h1 h2 h3)

private lemma rkSym_zero_right {R : Type} [CommRing R] (x : DualNum R)
    (h : x.re = 0 ∨ (⟨0, 0⟩ : DualNum R).re = 0) :
    rkSym x ⟨0, 0⟩ h = 0 := by
  have h1 := rkSym_ds2 x ⟨0, 0⟩ ⟨0, 0⟩ h h (Or.inr (by simp [DualNum.add, DualNum.mul]))
  have h0 : DualNum.add (DualNum.add (⟨0, 0⟩ : DualNum R) ⟨0, 0⟩)
      (DualNum.mul x (DualNum.mul ⟨0, 0⟩ ⟨0, 0⟩)) = ⟨0, 0⟩ := by
    simp [DualNum.add, DualNum.mul]
  simp only [h0] at h1
  simpa using congrArg (fun w => w - rkSym x ⟨0, 0⟩ h) h1

private lemma rkSym_zero_left {R : Type} [CommRing R] (y : DualNum R)
    (h : (⟨0, 0⟩ : DualNum R).re = 0 ∨ y.re = 0) :
    rkSym ⟨0, 0⟩ y h = 0 := by
  have h1 := rkSym_ds1 ⟨0, 0⟩ y h (Or.inr (by simp [DualNum.neg]))
  have hneg : DualNum.neg (⟨0, 0⟩ : DualNum R) = ⟨0, 0⟩ := by simp [DualNum.neg]
  simp only [hneg] at h1
  rw [rkSym_zero_right (DualNum.neg y) (Or.inr rfl), add_zero] at h1
  exact h1

private lemma rkSym_add_left {R : Type} [CommRing R] (a₁ a₂ : R) (y : DualNum R) :
    rkSym ⟨0, a₁ + a₂⟩ y (Or.inl rfl) =
      rkSym ⟨0, a₁⟩ y (Or.inl rfl) + rkSym ⟨0, a₂⟩ y (Or.inl rfl) := by
  have h1 := rkSym_ds1 ⟨0, a₁⟩ y (Or.inl rfl) (Or.inr (by simp [DualNum.neg]))
  have h2 := rkSym_ds1 ⟨0, a₂⟩ y (Or.inl rfl) (Or.inr (by simp [DualNum.neg]))
  have h3 := rkSym_ds1 ⟨0, a₁ + a₂⟩ y (Or.inl rfl) (Or.inr (by simp [DualNum.neg]))
  have e1 : rkSym ⟨0, a₁⟩ y (Or.inl rfl) =
      -rkSym (DualNum.neg y) ⟨0, -a₁⟩ (Or.inr rfl) := by
    have : DualNum.neg (⟨0, a₁⟩ : DualNum R) = ⟨0, -a₁⟩ := by simp [DualNum.neg]
    simp only [this] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have e2 : rkSym ⟨0, a₂⟩ y (Or.inl rfl) =
      -rkSym (DualNum.neg y) ⟨0, -a₂⟩ (Or.inr rfl) := by
    have : DualNum.neg (⟨0, a₂⟩ : DualNum R) = ⟨0, -a₂⟩ := by simp [DualNum.neg]
    simp only [this] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have e3 : rkSym ⟨0, a₁ + a₂⟩ y (Or.inl rfl) =
      -rkSym (DualNum.neg y) ⟨0, -(a₁ + a₂)⟩ (Or.inr rfl) := by
    have : DualNum.neg (⟨0, a₁ + a₂⟩ : DualNum R) = ⟨0, -(a₁ + a₂)⟩ := by simp [DualNum.neg]
    simp only [this] at h3
    exact eq_neg_of_add_eq_zero_left h3
  have hd2 := rkSym_ds2 (DualNum.neg y) ⟨0, -a₁⟩ ⟨0, -a₂⟩ (Or.inr rfl) (Or.inr rfl)
    (Or.inr (by simp [DualNum.add, DualNum.mul]))
  have hsum : DualNum.add (DualNum.add (⟨0, -a₁⟩ : DualNum R) ⟨0, -a₂⟩)
      (DualNum.mul (DualNum.neg y) (DualNum.mul ⟨0, -a₁⟩ ⟨0, -a₂⟩)) = ⟨0, -(a₁ + a₂)⟩ := by
    simp only [DualNum.add, DualNum.mul, mul_zero, zero_mul, add_zero, neg_add_rev, add_comm]
  simp only [hsum] at hd2
  rw [e1, e2, e3, ← neg_add, hd2]

private lemma rkSym_eps_one {R : Type} [CommRing R] (h2 : IsUnit (2 : R)) (a : R) :
    rkSym ⟨0, a⟩ ⟨0, 1⟩ (Or.inl rfl) = 0 := by
  have htwice : ∀ b : R, rkSym ⟨0, b⟩ ⟨0, 1⟩ (Or.inl rfl) + rkSym ⟨0, b⟩ ⟨0, 1⟩ (Or.inl rfl) = 0 := by
    intro b
    have h1 := rkSym_ds1 ⟨0, b⟩ ⟨0, 1⟩ (Or.inl rfl) (Or.inl (by simp [DualNum.neg]))
    have hn1 : DualNum.neg (⟨0, 1⟩ : DualNum R) = ⟨0, -1⟩ := by simp [DualNum.neg]
    have hnb : DualNum.neg (⟨0, b⟩ : DualNum R) = ⟨0, -b⟩ := by simp [DualNum.neg]
    simp only [hn1, hnb] at h1
    have hprod : (⟨0, -b⟩ : DualNum R) = DualNum.mul ⟨0, 1⟩ ⟨-b, 0⟩ := by
      simp [DualNum.mul]
    have h3 := rkSym_ds3 (⟨0, -1⟩ : DualNum R) ⟨0, 1⟩ ⟨-b, 0⟩
      (Or.inl rfl) (Or.inl (by simp [DualNum.mul])) (Or.inr rfl)
    have hm1 : DualNum.mul (⟨0, -1⟩ : DualNum R) ⟨0, 1⟩ = ⟨0, 0⟩ := by simp [DualNum.mul]
    have hm2 : DualNum.mul (⟨0, -1⟩ : DualNum R) ⟨-b, 0⟩ = ⟨0, b⟩ := by simp [DualNum.mul]
    simp only [← hprod, hm1, hm2] at h3
    rw [rkSym_zero_left ⟨-b, 0⟩ (Or.inl rfl), zero_add] at h3
    rw [h3] at h1
    exact h1
  rcases h2 with ⟨u, hu⟩
  let b : R := ↑u⁻¹ * a
  have hb : b + b = a := by
    have htwo : (2 : R) * (↑u⁻¹ : R) = 1 := by
      rw [← hu]
      exact u.mul_inv
    calc b + b = (1 + 1) * (↑u⁻¹ * a) := by rw [add_mul, one_mul]
      _ = (2 * (↑u⁻¹ : R)) * a := by rw [one_add_one_eq_two, mul_assoc]
      _ = 1 * a := by rw [htwo]
      _ = a := one_mul a
  rw [← hb, rkSym_add_left, htwice b]

private lemma rkSym_eps_eps {R : Type} [CommRing R] (h2 : IsUnit (2 : R)) (a b : R) :
    rkSym ⟨0, a⟩ ⟨0, b⟩ (Or.inl rfl) = 0 := by
  have hprod : (⟨0, b⟩ : DualNum R) = DualNum.mul ⟨0, 1⟩ ⟨b, 0⟩ := by
    simp [DualNum.mul]
  have h3 := rkSym_ds3 (⟨0, a⟩ : DualNum R) ⟨0, 1⟩ ⟨b, 0⟩
    (Or.inl rfl) (Or.inl (by simp [DualNum.mul])) (Or.inr rfl)
  have hm1 : DualNum.mul (⟨0, a⟩ : DualNum R) ⟨0, 1⟩ = ⟨0, 0⟩ := by simp [DualNum.mul]
  have hm2 : DualNum.mul (⟨0, a⟩ : DualNum R) ⟨b, 0⟩ = ⟨0, a * b⟩ := by simp [DualNum.mul]
  simp only [← hprod, hm1, hm2] at h3
  rw [h3, rkSym_zero_left ⟨b, 0⟩ (Or.inl rfl), rkSym_eps_one h2 (a * b), zero_add]

private lemma rkSym_drop_eps {R : Type} [CommRing R] (h2 : IsUnit (2 : R)) (a b c : R) :
    rkSym ⟨0, a⟩ ⟨b, c⟩ (Or.inl rfl) = rkSym ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl) := by
  have hd2 := rkSym_ds2 (⟨0, a⟩ : DualNum R) ⟨b, 0⟩ ⟨0, c⟩ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hsum : DualNum.add (DualNum.add (⟨b, 0⟩ : DualNum R) ⟨0, c⟩)
      (DualNum.mul ⟨0, a⟩ (DualNum.mul ⟨b, 0⟩ ⟨0, c⟩)) = ⟨b, c⟩ := by
    simp [DualNum.add, DualNum.mul]
  simp only [hsum] at hd2
  rw [← hd2, rkSym_eps_eps h2 a c, add_zero]

private lemma rkSym_add_right {R : Type} [CommRing R] (h2 : IsUnit (2 : R)) (a b₁ b₂ : R) :
    rkSym ⟨0, a⟩ ⟨b₁ + b₂, 0⟩ (Or.inl rfl) =
      rkSym ⟨0, a⟩ ⟨b₁, 0⟩ (Or.inl rfl) + rkSym ⟨0, a⟩ ⟨b₂, 0⟩ (Or.inl rfl) := by
  have hd2 := rkSym_ds2 (⟨0, a⟩ : DualNum R) ⟨b₁, 0⟩ ⟨b₂, 0⟩ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hsum : DualNum.add (DualNum.add (⟨b₁, 0⟩ : DualNum R) ⟨b₂, 0⟩)
      (DualNum.mul ⟨0, a⟩ (DualNum.mul ⟨b₁, 0⟩ ⟨b₂, 0⟩)) = ⟨b₁ + b₂, a * (b₁ * b₂)⟩ := by
    simp [DualNum.add, DualNum.mul]
  simp only [hsum] at hd2
  rw [← rkSym_drop_eps h2 a (b₁ + b₂) (a * (b₁ * b₂)), ← hd2]

private lemma rkSym_neg_left {R : Type} [CommRing R] (a b : R) :
    rkSym ⟨0, -a⟩ ⟨b, 0⟩ (Or.inl rfl) = -rkSym ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl) := by
  have h : rkSym ⟨0, -a⟩ ⟨b, 0⟩ (Or.inl rfl) + rkSym ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl) = 0 := by
    rw [← rkSym_add_left, neg_add_cancel, rkSym_zero_left]
  exact eq_neg_of_add_eq_zero_left h

private lemma rkSym_neg_right {R : Type} [CommRing R] (h2 : IsUnit (2 : R)) (a b : R) :
    rkSym ⟨0, a⟩ ⟨-b, 0⟩ (Or.inl rfl) = -rkSym ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl) := by
  have h : rkSym ⟨0, a⟩ ⟨-b, 0⟩ (Or.inl rfl) + rkSym ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl) = 0 := by
    rw [← rkSym_add_right h2, neg_add_cancel, rkSym_zero_right]
  exact eq_neg_of_add_eq_zero_left h

private lemma rkSym_swap {R : Type} [CommRing R] (h2 : IsUnit (2 : R)) (b c a : R) :
    rkSym ⟨b, c⟩ ⟨0, a⟩ (Or.inr rfl) = -rkSym ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl) := by
  have h1 := rkSym_ds1 (⟨b, c⟩ : DualNum R) ⟨0, a⟩ (Or.inr rfl) (Or.inl (by simp [DualNum.neg]))
  have hn1 : DualNum.neg (⟨0, a⟩ : DualNum R) = ⟨0, -a⟩ := by simp [DualNum.neg]
  have hn2 : DualNum.neg (⟨b, c⟩ : DualNum R) = ⟨-b, -c⟩ := by simp [DualNum.neg]
  simp only [hn1, hn2] at h1
  rw [rkSym_drop_eps h2 (-a) (-b) (-c), rkSym_neg_left, rkSym_neg_right h2, neg_neg] at h1
  exact eq_neg_of_add_eq_zero_left h1

private def psiExpr {R : Type} [CommRing R] : KaehlerExpr R → RelK2Dual R
  | .zero => 0
  | .add a b => psiExpr a + psiExpr b
  | .neg a => -psiExpr a
  | .diff a b => rkSym ⟨0, a⟩ ⟨b, 0⟩ (Or.inl rfl)

private lemma psiExpr_respects {R : Type} [CommRing R] (h2 : IsUnit (2 : R))
    {a b : KaehlerExpr R} (h : KaehlerRel R a b) :
    psiExpr a = psiExpr b := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
  | neg_congr _ ih => exact congrArg Neg.neg ih
  | add_assoc _ _ _ => exact add_assoc _ _ _
  | zero_add _ => exact zero_add _
  | add_comm _ _ => exact add_comm _ _
  | neg_add_cancel _ => exact neg_add_cancel _
  | add_left a₁ a₂ b => exact rkSym_add_left a₁ a₂ ⟨b, 0⟩
  | add_right a b₁ b₂ => exact rkSym_add_right h2 a b₁ b₂
  | leibniz a b c =>
      have hprod : (⟨b * c, 0⟩ : DualNum R) = DualNum.mul ⟨b, 0⟩ ⟨c, 0⟩ := by
        simp [DualNum.mul]
      have h3 := rkSym_ds3 (⟨0, a⟩ : DualNum R) ⟨b, 0⟩ ⟨c, 0⟩
        (Or.inl rfl) (Or.inl (by simp [DualNum.mul])) (Or.inl (by simp [DualNum.mul]))
      have hm1 : DualNum.mul (⟨0, a⟩ : DualNum R) ⟨b, 0⟩ = ⟨0, a * b⟩ := by simp [DualNum.mul]
      have hm2 : DualNum.mul (⟨0, a⟩ : DualNum R) ⟨c, 0⟩ = ⟨0, a * c⟩ := by simp [DualNum.mul]
      simp only [← hprod, hm1, hm2] at h3
      exact h3

private def psiHom (R : Type) [CommRing R] (h2 : IsUnit (2 : R)) :
    KaehlerDiff R →+ RelK2Dual R where
  toFun := Quot.lift psiExpr (fun _ _ h => psiExpr_respects h2 h)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private def vdKIso (R : CommRing2) : RelK2Dual R.carrier ≃+ KaehlerDiff R.carrier where
  toFun := phiHom R.carrier
  invFun := psiHom R.carrier R.two_isUnit
  left_inv x := by
    refine Quot.inductionOn x fun e => ?_
    induction e with
    | zero => rfl
    | add a b iha ihb =>
        change psiHom R.carrier R.two_isUnit (phiHom R.carrier (Quot.mk _ a) + phiHom R.carrier (Quot.mk _ b)) =
               Quot.mk _ a + Quot.mk _ b
        rw [map_add, iha, ihb]
    | neg a iha =>
        change psiHom R.carrier R.two_isUnit (-phiHom R.carrier (Quot.mk _ a)) = -Quot.mk _ a
        rw [map_neg, iha]
    | sym u v h =>
        change psiHom R.carrier R.two_isUnit (kd u.eps v.re - kd v.eps u.re) = rkSym u v h
        cases u with
        | mk ure ueps =>
          cases v with
          | mk vre veps =>
            cases h with
            | inl hu =>
                simp only at hu
                subst hu
                rw [kd_zero_right, sub_zero]
                exact (rkSym_drop_eps R.two_isUnit ueps vre veps).symm
            | inr hv =>
                simp only at hv
                subst hv
                rw [kd_zero_right, zero_sub, map_neg]
                exact (rkSym_swap R.two_isUnit ure ueps veps).symm
  right_inv y := by
    refine Quot.inductionOn y fun e => ?_
    induction e with
    | zero => rfl
    | add a b iha ihb =>
        change phiHom R.carrier (psiHom R.carrier R.two_isUnit (Quot.mk _ a) + psiHom R.carrier R.two_isUnit (Quot.mk _ b)) =
               Quot.mk _ a + Quot.mk _ b
        rw [map_add, iha, ihb]
    | neg a iha =>
        change phiHom R.carrier (-psiHom R.carrier R.two_isUnit (Quot.mk _ a)) = -Quot.mk _ a
        rw [map_neg, iha]
    | diff a b =>
        change kd a b - kd 0 0 = kd a b
        rw [kd_zero_left, sub_zero]
  map_add' := map_add (phiHom R.carrier)

/-! ### Part 2: Global Cech H^2 splitting for first-order thickenings -/

private def cechH2MapIso {I : Type} (F G : PresheafAb I)
    (e : ∀ s, F.obj s ≃+ G.obj s)
    (hnat : ∀ (s t : List I) (hst : ∀ x, x ∈ s → x ∈ t) (u : F.obj s),
      e t (F.res s t hst u) = G.res s t hst (e s u)) :
    CechH2 F ≃+ CechH2 G where
  toFun := Quot.lift
    (fun β => Quot.mk _ ⟨fun i j k => e [i, j, k] (β.1 i j k), fun i j k l => by
      have h0 : e [i, j, k, l] (cechD2 F β.1 i j k l) = 0 := by
        rw [β.2 i j k l, map_zero]
      simp only [cechD2, map_sub, map_add, hnat] at h0 ⊢
      exact h0⟩)
    (fun β₁ β₂ ⟨α, hα⟩ => Quot.sound ⟨fun i j => e [i, j] (α i j), fun i j k => by
      have h0 := congrArg (e [i, j, k]) (hα i j k)
      simp only [cechD1, map_sub, map_add, hnat] at h0 ⊢
      exact h0⟩)
  invFun := Quot.lift
    (fun β => Quot.mk _ ⟨fun i j k => (e [i, j, k]).symm (β.1 i j k), fun i j k l => by
      have hnatInv : ∀ (s t : List I) (hst : ∀ x, x ∈ s → x ∈ t) (u : G.obj s),
          (e t).symm (G.res s t hst u) = F.res s t hst ((e s).symm u) := by
        intro s t hst u
        apply (e t).injective
        rw [AddEquiv.apply_symm_apply, hnat, AddEquiv.apply_symm_apply]
      have h0 : (e [i, j, k, l]).symm (cechD2 G β.1 i j k l) = 0 := by
        rw [β.2 i j k l, map_zero]
      simp only [cechD2, map_sub, map_add, hnatInv] at h0 ⊢
      exact h0⟩)
    (fun β₁ β₂ ⟨α, hα⟩ => Quot.sound ⟨fun i j => (e [i, j]).symm (α i j), fun i j k => by
      have hnatInv : ∀ (s t : List I) (hst : ∀ x, x ∈ s → x ∈ t) (u : G.obj s),
          (e t).symm (G.res s t hst u) = F.res s t hst ((e s).symm u) := by
        intro s t hst u
        apply (e t).injective
        rw [AddEquiv.apply_symm_apply, hnat, AddEquiv.apply_symm_apply]
      have h0 := congrArg (e [i, j, k]).symm (hα i j k)
      simp only [cechD1, map_sub, map_add, hnatInv] at h0 ⊢
      exact h0⟩)
  left_inv x := Quot.inductionOn x fun β =>
    Quot.sound ⟨fun _ _ => 0, fun i j k => by
      simp only [cechD1, map_zero, sub_self, add_zero]
      rw [AddEquiv.symm_apply_apply, sub_self]⟩
  right_inv y := Quot.inductionOn y fun β =>
    Quot.sound ⟨fun _ _ => 0, fun i j k => by
      simp only [cechD1, map_zero, sub_self, add_zero]
      rw [AddEquiv.apply_symm_apply, sub_self]⟩
  map_add' x y := Quot.inductionOn x fun β₁ => Quot.inductionOn y fun β₂ =>
    Quot.sound ⟨fun _ _ => 0, fun i j k => by
      simp only [cechD1, map_zero, sub_self, add_zero]
      exact (map_add (e [i, j, k]) (β₁.1 i j k) (β₂.1 i j k) ▸ sub_self _)⟩

private def cechH2RelK2ToKaehler {I : Type} (O : PresheafRing I) :
    CechH2 (RelK2Presheaf O) ≃+ CechH2 (KaehlerPresheaf O) :=
  cechH2MapIso (RelK2Presheaf O) (KaehlerPresheaf O)
    (fun s => vdKIso (O.obj s))
    (fun _ _ _ u => phiHom_natural _ u)

private def cechH2Snd {I : Type} (F G : PresheafAb I) :
    CechH2 (ProdPresheaf F G) →+ CechH2 G where
  toFun := Quot.lift
    (fun β => Quot.mk _ ⟨fun i j k => (β.1 i j k).2, fun i j k l => congrArg Prod.snd (β.2 i j k l)⟩)
    (fun _ _ ⟨α, hα⟩ => Quot.sound ⟨fun i j => (α i j).2, fun i j k => congrArg Prod.snd (hα i j k)⟩)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private def cechH2ProdInv {I : Type} (F G : PresheafAb I)
    (p : CechH2 F × CechH2 G) : CechH2 (ProdPresheaf F G) :=
  Quot.lift₂
    (fun β₁ β₂ => Quot.mk _ ⟨fun i j k => (β₁.1 i j k, β₂.1 i j k), fun i j k l =>
      Prod.ext (β₁.2 i j k l) (β₂.2 i j k l)⟩)
    (fun β₁ _ _ ⟨α₂, hα₂⟩ => Quot.sound ⟨fun i j => (0, α₂ i j), fun i j k =>
      Prod.ext
        (by
          change β₁.1 i j k - β₁.1 i j k =
            F.res [j, k] [i, j, k] _ 0 - F.res [i, k] [i, j, k] _ 0 + F.res [i, j] [i, j, k] _ 0
          simp)
        (hα₂ i j k)⟩)
    (fun _ _ β₃ ⟨α₁, hα₁⟩ => Quot.sound ⟨fun i j => (α₁ i j, 0), fun i j k =>
      Prod.ext
        (hα₁ i j k)
        (by
          change β₃.1 i j k - β₃.1 i j k =
            G.res [j, k] [i, j, k] _ 0 - G.res [i, k] [i, j, k] _ 0 + G.res [i, j] [i, j, k] _ 0
          simp)⟩)
    p.1 p.2

private def cechH2ProdIso {I : Type} (F G : PresheafAb I) :
    CechH2 (ProdPresheaf F G) ≃+ (CechH2 F × CechH2 G) where
  toFun x := (cechH2Fst F G x, cechH2Snd F G x)
  invFun := cechH2ProdInv F G
  left_inv x := Quot.inductionOn x fun β =>
    Quot.sound ⟨fun _ _ => 0, fun i j k => by
      simp only [cechD1, map_zero, sub_self, add_zero]
      exact sub_self (β.1 i j k)⟩
  right_inv p := by
    rcases p with ⟨x, y⟩
    refine Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  map_add' x y := Prod.ext (map_add (cechH2Fst F G) x y) (map_add (cechH2Snd F G) x y)

private def cechH2Split {I : Type} (O : PresheafRing I) (K2X : PresheafAb I) :
    CechH2 (ProdPresheaf K2X (RelK2Presheaf O)) ≃+ (CechH2 K2X × CechH2 (KaehlerPresheaf O)) :=
  (cechH2ProdIso K2X (RelK2Presheaf O)).trans
    (AddEquiv.prodCongr (AddEquiv.refl (CechH2 K2X)) (cechH2RelK2ToKaehler O))

/-! ### Part 3: Explicit non-triviality on ℚ[x] -/

private noncomputable def polyDerivExpr : KaehlerExpr (Polynomial ℚ) → Polynomial ℚ
  | .zero => 0
  | .add a b => polyDerivExpr a + polyDerivExpr b
  | .neg a => -polyDerivExpr a
  | .diff a b => a * Polynomial.derivative b

private lemma polyDerivExpr_respects {a b : KaehlerExpr (Polynomial ℚ)}
    (h : KaehlerRel (Polynomial ℚ) a b) :
    polyDerivExpr a = polyDerivExpr b := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
  | neg_congr _ ih => exact congrArg Neg.neg ih
  | add_assoc _ _ _ => exact add_assoc _ _ _
  | zero_add _ => exact zero_add _
  | add_comm _ _ => exact add_comm _ _
  | neg_add_cancel _ => exact neg_add_cancel _
  | add_left a₁ a₂ b => exact add_mul a₁ a₂ (Polynomial.derivative b)
  | add_right a b₁ b₂ =>
      simp only [polyDerivExpr, map_add, mul_add]
  | leibniz a b c =>
      simp only [polyDerivExpr, Polynomial.derivative_mul, mul_add]
      have h1 : a * (Polynomial.derivative b * c) = a * c * Polynomial.derivative b := by
        rw [mul_comm (Polynomial.derivative b) c, mul_assoc]
      have h2 : a * (b * Polynomial.derivative c) = a * b * Polynomial.derivative c := by
        rw [mul_assoc]
      rw [h1, h2, add_comm]

private noncomputable def polyDerivEval : KaehlerDiff (Polynomial ℚ) →+ Polynomial ℚ where
  toFun := Quot.lift polyDerivExpr (fun _ _ h => polyDerivExpr_respects h)
  map_zero' := rfl
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private theorem main_proof :
    (∃ Φ : ∀ R : CommRing2, RelK2Dual R.carrier ≃+ KaehlerDiff R.carrier,
      ∀ {R S : CommRing2} (f : R.carrier →+* S.carrier) (x : RelK2Dual R.carrier),
        Φ S (RelK2Dual.map f x) = KaehlerDiff.map f (Φ R x)) ∧
    (∀ (I : Type) (O : PresheafRing I) (K2X : PresheafAb I),
      (∃ e : CechH2 (ProdPresheaf K2X (RelK2Presheaf O)) ≃+
             (CechH2 K2X × CechH2 (KaehlerPresheaf O)),
        ∀ x, (e x).1 = cechH2Fst K2X (RelK2Presheaf O) x) ∧
      Function.Surjective (cechH2Fst K2X (RelK2Presheaf O)) ∧
      (Function.Injective (cechH2Fst K2X (RelK2Presheaf O)) ↔
        ∀ ω : CechH2 (KaehlerPresheaf O), ω = 0)) ∧
    (∃ x : RelK2Dual (Polynomial ℚ), x ≠ 0) := by
  refine ⟨⟨vdKIso, fun f x => phiHom_natural f x⟩, ?_, ?_⟩
  · intro I O K2X
    let e := cechH2Split O K2X
    have he1 : ∀ x, (e x).1 = cechH2Fst K2X (RelK2Presheaf O) x := fun _ => rfl
    refine ⟨⟨e, he1⟩, ?_, ?_⟩
    · intro y
      refine ⟨e.symm (y, 0), ?_⟩
      rw [← he1, e.apply_symm_apply]
    · constructor
      · intro hinj ω
        have hEq : cechH2Fst K2X (RelK2Presheaf O) (e.symm (0, ω)) =
            cechH2Fst K2X (RelK2Presheaf O) (e.symm (0, 0)) := by
          rw [← he1, ← he1, e.apply_symm_apply, e.apply_symm_apply]
        have hSym := hinj hEq
        have hPair := congrArg e hSym
        rw [e.apply_symm_apply, e.apply_symm_apply] at hPair
        exact congrArg Prod.snd hPair
      · intro htriv x₁ x₂ hfst
        apply e.injective
        apply Prod.ext
        · rw [he1, he1, hfst]
        · rw [htriv (e x₁).2, htriv (e x₂).2]
  · refine ⟨rkSym ⟨0, 1⟩ ⟨Polynomial.X, 0⟩ (Or.inl rfl), ?_⟩
    intro hzero
    have heval := congrArg (fun z => polyDerivEval (phiHom (Polynomial ℚ) z)) hzero
    have hL : polyDerivEval (phiHom (Polynomial ℚ) (rkSym ⟨0, 1⟩ ⟨Polynomial.X, 0⟩ (Or.inl rfl))) = 1 := by
      change polyDerivEval (kd (1 : Polynomial ℚ) Polynomial.X - kd 0 0) = 1
      rw [map_sub]
      change 1 * Polynomial.derivative Polynomial.X - 0 * Polynomial.derivative (0 : Polynomial ℚ) = 1
      rw [Polynomial.derivative_X, mul_one, zero_mul, sub_zero]
    have hR : polyDerivEval (phiHom (Polynomial ℚ) 0) = 0 := by
      rw [map_zero, map_zero]
    rw [hL, hR] at heval
    exact one_ne_zero heval

end OMA.P_mo_30350

theorem OMA.solution : type_of% @OMA.S_mo_30350.main :=
  OMA.P_mo_30350.main_proof
