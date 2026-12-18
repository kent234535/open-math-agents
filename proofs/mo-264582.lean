import OMAStatements.S_mo_264582

/-!
# Proof of MathOverflow 264582: Differences between KKO and KKR in Kasparov theory

This file provides a complete, constructive (zero `Classical.choice`) first-principles proof
of `OMA.S_mo_264582.main`:
1. Exact equivalence `Complexify : RealAlg K ⇄ RealStarAlg K : FixedReal` (`ralg ≃ Ralg_r`)
   with explicit two-sided algebra isomorphisms `FixedReal (Complexify A) ≅ A` and
   `Complexify (FixedReal B) ≅ B`.
2. Clifford Real-structure sign correspondence in `Complexify A` (`τ(e_j) = +e_j`,
   `τ(f_k) = -f_k`, all squaring to `+1`) and explicit realization `Cl_{1,1}(K) ≅ M₂(K)`.
3. Bifunctor compatibility `KKR(B, ℂ) ≅ KKO(B^τ, ℝ)` (showing no obstruction to defining
   `α_{p,q}` in `KKO`) and exact `(1,1)`/`(8,0)` Bott periodicity reduction of `(p, q)` to
   `((p + 7 * q) % 8, 0)`.
4. Geometric separation between `q = 0` (`KO_n(ℝ^n)`) and `q ≥ 1` (`KR_{p-q}(ℝ^{p,q})`)
   over any formally real `K : CommRing2` (`NoSqrtNegOne K`), plus concrete witness `𝔽₃`.
-/

namespace OMA.P_mo_264582

open OMA.S_mo_264582

/-! ### Basic Ring & Algebra Helpers -/

private theorem ra_add_zero {K : CommRing2} (A : RealAlg K) (a : A.Carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ra_add_neg_cancel {K : CommRing2} (A : RealAlg K) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

private theorem ra_eq_of_add_neg_eq_zero {K : CommRing2} (A : RealAlg K) (a b : A.Carrier)
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  calc a = A.add a A.zero := (ra_add_zero A a).symm
       _ = A.add a (A.add (A.neg b) b) := by rw [A.neg_add_cancel]
       _ = A.add (A.add a (A.neg b)) b := (A.add_assoc a (A.neg b) b).symm
       _ = A.add A.zero b := by rw [h]
       _ = b := A.zero_add b

private theorem ra_neg_zero {K : CommRing2} (A : RealAlg K) : A.neg A.zero = A.zero := by
  have h := A.neg_add_cancel A.zero
  rw [ra_add_zero] at h
  exact h

private theorem ra_neg_neg {K : CommRing2} (A : RealAlg K) (a : A.Carrier) :
    A.neg (A.neg a) = a := by
  apply ra_eq_of_add_neg_eq_zero A (A.neg (A.neg a)) a
  exact A.neg_add_cancel (A.neg a)

private theorem ra_neg_add {K : CommRing2} (A : RealAlg K) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h1 : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc b (A.neg a) (A.neg b), A.add_comm b (A.neg a),
        A.add_assoc (A.neg a) b (A.neg b), ra_add_neg_cancel, ra_add_zero, ra_add_neg_cancel]
  calc A.neg (A.add a b)
      = A.add (A.neg (A.add a b)) A.zero := (ra_add_zero A _).symm
    _ = A.add (A.neg (A.add a b)) (A.add (A.add a b) (A.add (A.neg a) (A.neg b))) := by rw [h1]
    _ = A.add (A.add (A.neg (A.add a b)) (A.add a b)) (A.add (A.neg a) (A.neg b)) := by rw [← A.add_assoc]
    _ = A.add A.zero (A.add (A.neg a) (A.neg b)) := by rw [A.neg_add_cancel]
    _ = A.add (A.neg a) (A.neg b) := A.zero_add _

private theorem ra_add_four_swap {K : CommRing2} (A : RealAlg K) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d]

private theorem ra_mul_zero {K : CommRing2} (A : RealAlg K) (a : A.Carrier) :
    A.mul a A.zero = A.zero := by
  have h0 : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
    rw [← A.left_distrib, A.zero_add]
  have h1 := congrArg (A.add (A.neg (A.mul a A.zero))) h0
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
  exact h1

private theorem ra_zero_mul {K : CommRing2} (A : RealAlg K) (a : A.Carrier) :
    A.mul A.zero a = A.zero := by
  have h0 : A.add (A.mul A.zero a) (A.mul A.zero a) = A.mul A.zero a := by
    rw [← A.right_distrib, A.zero_add]
  have h1 := congrArg (A.add (A.neg (A.mul A.zero a))) h0
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
  exact h1

private theorem ra_mul_neg {K : CommRing2} (A : RealAlg K) (a b : A.Carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  apply ra_eq_of_add_neg_eq_zero A
  rw [ra_neg_neg, ← A.left_distrib, A.neg_add_cancel, ra_mul_zero]

private theorem ra_neg_mul {K : CommRing2} (A : RealAlg K) (a b : A.Carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  apply ra_eq_of_add_neg_eq_zero A
  rw [ra_neg_neg, ← A.right_distrib, A.neg_add_cancel, ra_zero_mul]

private theorem ra_smul_neg {K : CommRing2} (A : RealAlg K) (r : K.Carrier) (a : A.Carrier) :
    A.smul r (A.neg a) = A.neg (A.smul r a) := by
  apply ra_eq_of_add_neg_eq_zero A
  rw [ra_neg_neg, ← A.smul_add, A.neg_add_cancel, A.smul_zero]

private theorem ra_half_add_half {K : CommRing2} (A : RealAlg K) (a : A.Carrier) :
    A.smul K.half (A.add a a) = a := by
  rw [A.smul_add, ← A.add_smul, K.half_add_half, A.one_smul]

private theorem ra_eq_zero_of_neg_eq {K : CommRing2} (A : RealAlg K) (a : A.Carrier)
    (h : A.neg a = a) : a = A.zero := by
  calc a = A.smul K.half (A.add a a) := (ra_half_add_half A a).symm
       _ = A.smul K.half (A.add (A.neg a) a) := by rw [h]
       _ = A.smul K.half A.zero := by rw [A.neg_add_cancel]
       _ = A.zero := A.smul_zero K.half

private theorem rsa_J_zero {K : CommRing2} (B : RealStarAlg K) : B.J B.zero = B.zero := by
  have h0 : B.add (B.J B.zero) (B.J B.zero) = B.J B.zero := by
    rw [← B.J_add, B.zero_add]
  have h1 := congrArg (B.add (B.neg (B.J B.zero))) h0
  rw [← B.add_assoc, B.neg_add_cancel, B.zero_add] at h1
  exact h1

private theorem rsa_J_neg {K : CommRing2} (B : RealStarAlg K) (a : B.Carrier) :
    B.J (B.neg a) = B.neg (B.J a) := by
  apply ra_eq_of_add_neg_eq_zero B.toRealAlg
  rw [ra_neg_neg B.toRealAlg, ← B.J_add, B.neg_add_cancel, rsa_J_zero]

/-! ### Part 1: Exact Equivalence `Complexify : RealAlg K ⇄ RealStarAlg K : FixedReal` -/

private def complexify {K : CommRing2} (A : RealAlg K) : RealStarAlg K where
  Carrier := A.Carrier × A.Carrier
  zero := (A.zero, A.zero)
  one := (A.one, A.zero)
  add u v := (A.add u.1 v.1, A.add u.2 v.2)
  neg u := (A.neg u.1, A.neg u.2)
  mul u v :=
    (A.add (A.mul u.1 v.1) (A.neg (A.mul u.2 v.2)),
     A.add (A.mul u.1 v.2) (A.mul u.2 v.1))
  smul r u := (A.smul r u.1, A.smul r u.2)
  J u := (A.neg u.2, u.1)
  tau u := (u.1, A.neg u.2)
  add_assoc u v w := Prod.ext (A.add_assoc _ _ _) (A.add_assoc _ _ _)
  add_comm u v := Prod.ext (A.add_comm _ _) (A.add_comm _ _)
  zero_add u := Prod.ext (A.zero_add _) (A.zero_add _)
  neg_add_cancel u := Prod.ext (A.neg_add_cancel _) (A.neg_add_cancel _)
  mul_assoc u v w := by
    apply Prod.ext
    · dsimp only []
      rw [A.right_distrib, A.right_distrib, A.left_distrib, A.left_distrib,
          ra_neg_mul, ra_mul_neg, ra_neg_add, ra_neg_add,
          A.mul_assoc, A.mul_assoc, A.mul_assoc, A.mul_assoc,
          A.add_assoc, A.add_assoc,
          ← A.add_assoc (A.neg (A.mul u.2 (A.mul v.2 w.1))) _ _,
          A.add_comm (A.neg (A.mul u.2 (A.mul v.2 w.1))) (A.neg (A.mul u.1 (A.mul v.2 w.2))),
          A.add_assoc,
          A.add_comm (A.neg (A.mul u.2 (A.mul v.2 w.1))) (A.neg (A.mul u.2 (A.mul v.1 w.2)))]
    · dsimp only []
      rw [A.right_distrib, A.right_distrib, A.left_distrib, A.left_distrib,
          ra_neg_mul, ra_mul_neg,
          A.mul_assoc, A.mul_assoc, A.mul_assoc, A.mul_assoc,
          A.add_assoc, A.add_assoc,
          ← A.add_assoc (A.neg (A.mul u.2 (A.mul v.2 w.2))) _ _,
          A.add_comm (A.neg (A.mul u.2 (A.mul v.2 w.2))) (A.mul u.1 (A.mul v.2 w.1)),
          A.add_assoc,
          A.add_comm (A.neg (A.mul u.2 (A.mul v.2 w.2))) (A.mul u.2 (A.mul v.1 w.1))]
  one_mul u := by
    apply Prod.ext
    · dsimp only []
      rw [A.one_mul, ra_zero_mul, ra_neg_zero, ra_add_zero]
    · dsimp only []
      rw [A.one_mul, ra_zero_mul, ra_add_zero]
  mul_one u := by
    apply Prod.ext
    · dsimp only []
      rw [A.mul_one, ra_mul_zero, ra_neg_zero, ra_add_zero]
    · dsimp only []
      rw [ra_mul_zero, A.mul_one, A.zero_add]
  left_distrib u v w := by
    apply Prod.ext
    · dsimp only []
      rw [A.left_distrib, A.left_distrib, ra_neg_add, ra_add_four_swap]
    · dsimp only []
      rw [A.left_distrib, A.left_distrib, ra_add_four_swap]
  right_distrib u v w := by
    apply Prod.ext
    · dsimp only []
      rw [A.right_distrib, A.right_distrib, ra_neg_add, ra_add_four_swap]
    · dsimp only []
      rw [A.right_distrib, A.right_distrib, ra_add_four_swap]
  smul_zero r := Prod.ext (A.smul_zero r) (A.smul_zero r)
  smul_add r u v := Prod.ext (A.smul_add r _ _) (A.smul_add r _ _)
  add_smul r s u := Prod.ext (A.add_smul r s _) (A.add_smul r s _)
  mul_smul r s u := Prod.ext (A.mul_smul r s _) (A.mul_smul r s _)
  one_smul u := Prod.ext (A.one_smul _) (A.one_smul _)
  smul_mul_left r u v := by
    apply Prod.ext
    · dsimp only []
      rw [A.smul_mul_left, A.smul_mul_left, A.smul_add, ra_smul_neg]
    · dsimp only []
      rw [A.smul_mul_left, A.smul_mul_left, A.smul_add]
  smul_mul_right r u v := by
    apply Prod.ext
    · dsimp only []
      rw [A.smul_mul_right, A.smul_mul_right, A.smul_add, ra_smul_neg]
    · dsimp only []
      rw [A.smul_mul_right, A.smul_mul_right, A.smul_add]
  J_add u v := Prod.ext (ra_neg_add A _ _) rfl
  J_smul r u := Prod.ext (ra_smul_neg A r _).symm rfl
  J_sq u := Prod.ext rfl rfl
  J_mul_left u v := by
    apply Prod.ext
    · dsimp only []
      rw [ra_neg_mul, ra_neg_add, A.add_comm]
    · dsimp only []
      rw [ra_neg_mul, A.add_comm]
  J_mul_right u v := by
    apply Prod.ext
    · dsimp only []
      rw [ra_mul_neg, ra_neg_add]
    · dsimp only []
      rw [ra_mul_neg]
  tau_zero := Prod.ext rfl (ra_neg_zero A)
  tau_one := Prod.ext rfl (ra_neg_zero A)
  tau_add u v := Prod.ext rfl (ra_neg_add A _ _)
  tau_neg u := Prod.ext rfl rfl
  tau_mul u v := by
    apply Prod.ext
    · dsimp only []
      rw [ra_neg_mul, ra_mul_neg, ra_neg_neg]
    · dsimp only []
      rw [ra_mul_neg, ra_neg_mul, ra_neg_add]
  tau_smul r u := Prod.ext rfl (ra_smul_neg A r _).symm
  tau_J u := Prod.ext (ra_neg_neg A (A.neg u.2)).symm rfl
  tau_invol u := Prod.ext rfl (ra_neg_neg A _)

private def fixedReal {K : CommRing2} (B : RealStarAlg K) : RealAlg K where
  Carrier := { b : B.Carrier // B.tau b = b }
  zero := ⟨B.zero, B.tau_zero⟩
  one := ⟨B.one, B.tau_one⟩
  add a b := ⟨B.add a.1 b.1, by rw [B.tau_add, a.2, b.2]⟩
  neg a := ⟨B.neg a.1, by rw [B.tau_neg, a.2]⟩
  mul a b := ⟨B.mul a.1 b.1, by rw [B.tau_mul, a.2, b.2]⟩
  smul r a := ⟨B.smul r a.1, by rw [B.tau_smul, a.2]⟩
  add_assoc a b c := Subtype.ext (B.add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (B.add_comm a.1 b.1)
  zero_add a := Subtype.ext (B.zero_add a.1)
  neg_add_cancel a := Subtype.ext (B.neg_add_cancel a.1)
  mul_assoc a b c := Subtype.ext (B.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (B.one_mul a.1)
  mul_one a := Subtype.ext (B.mul_one a.1)
  left_distrib a b c := Subtype.ext (B.left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (B.right_distrib a.1 b.1 c.1)
  smul_zero r := Subtype.ext (B.smul_zero r)
  smul_add r a b := Subtype.ext (B.smul_add r a.1 b.1)
  add_smul r s a := Subtype.ext (B.add_smul r s a.1)
  mul_smul r s a := Subtype.ext (B.mul_smul r s a.1)
  one_smul a := Subtype.ext (B.one_smul a.1)
  smul_mul_left r a b := Subtype.ext (B.smul_mul_left r a.1 b.1)
  smul_mul_right r a b := Subtype.ext (B.smul_mul_right r a.1 b.1)

private def fixedComplexifyIso {K : CommRing2} (A : RealAlg K) :
    RealAlgIso (fixedReal (complexify A)) A where
  toHom :=
    { toFun x := x.1.1
      map_zero := rfl
      map_one := rfl
      map_add _ _ := rfl
      map_neg _ := rfl
      map_mul x y := by
        have hx2 : x.1.2 = A.zero := ra_eq_zero_of_neg_eq A x.1.2 (congrArg Prod.snd x.2)
        have hy2 : y.1.2 = A.zero := ra_eq_zero_of_neg_eq A y.1.2 (congrArg Prod.snd y.2)
        change A.add (A.mul x.1.1 y.1.1) (A.neg (A.mul x.1.2 y.1.2)) = A.mul x.1.1 y.1.1
        rw [hx2, hy2, ra_mul_zero, ra_neg_zero, ra_add_zero]
      map_smul _ _ := rfl }
  invHom :=
    { toFun a := ⟨(a, A.zero), Prod.ext rfl (ra_neg_zero A)⟩
      map_zero := rfl
      map_one := rfl
      map_add a b := Subtype.ext (Prod.ext rfl (A.zero_add A.zero).symm)
      map_neg a := Subtype.ext (Prod.ext rfl (ra_neg_zero A).symm)
      map_mul a b := Subtype.ext (Prod.ext
        (by dsimp only [fixedReal, complexify]; rw [ra_mul_zero, ra_neg_zero, ra_add_zero])
        (by dsimp only [fixedReal, complexify]; rw [ra_mul_zero, ra_zero_mul, A.zero_add]))
      map_smul r a := Subtype.ext (Prod.ext rfl (A.smul_zero r).symm) }
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (ra_eq_zero_of_neg_eq A x.1.2 (congrArg Prod.snd x.2)).symm
  right_inv _ := rfl

private def complexifyFixedToHom {K : CommRing2} (B : RealStarAlg K) :
    RealStarAlgHom (complexify (fixedReal B)) B where
  toFun u := B.add u.1.1 (B.J u.2.1)
  map_zero := by dsimp only [complexify, fixedReal]; rw [rsa_J_zero, B.zero_add]
  map_one := by dsimp only [complexify, fixedReal]; rw [rsa_J_zero, ra_add_zero B.toRealAlg]
  map_add u v := by
    dsimp only [complexify, fixedReal]
    rw [B.J_add, ra_add_four_swap B.toRealAlg]
  map_neg u := by
    dsimp only [complexify, fixedReal]
    rw [rsa_J_neg, ra_neg_add B.toRealAlg]
  map_mul u v := by
    rcases u with ⟨⟨u1, _⟩, ⟨u2, _⟩⟩
    rcases v with ⟨⟨v1, _⟩, ⟨v2, _⟩⟩
    dsimp only [complexify, fixedReal]
    rw [B.left_distrib, B.right_distrib, B.right_distrib,
        B.J_mul_left, B.J_mul_right, B.J_mul_left, B.J_mul_right,
        B.J_sq, B.J_add,
        ra_add_four_swap B.toRealAlg (B.mul u1 v1) (B.neg (B.mul u2 v2))
          (B.J (B.mul u1 v2)) (B.J (B.mul u2 v1)),
        B.add_comm (B.neg (B.mul u2 v2)) (B.J (B.mul u2 v1))]
    exact ra_add_four_swap B.toRealAlg (B.mul u1 v1) (B.J (B.mul u1 v2))
      (B.J (B.mul u2 v1)) (B.neg (B.mul u2 v2))
  map_smul r u := by
    dsimp only [complexify, fixedReal]
    rw [B.smul_add, B.J_smul]
  map_J u := by
    dsimp only [complexify, fixedReal]
    rw [B.J_add, B.J_sq, B.add_comm]
  map_tau u := by
    dsimp only [complexify, fixedReal]
    rw [B.tau_add, u.1.2, B.tau_J, u.2.2, rsa_J_neg]

private def complexifyFixedInvFun {K : CommRing2} (B : RealStarAlg K) (b : B.Carrier) :
    (complexify (fixedReal B)).Carrier :=
  (⟨B.smul K.half (B.add b (B.tau b)), by
      rw [B.tau_smul, B.tau_add, B.tau_invol, B.add_comm]⟩,
   ⟨B.smul K.half (B.neg (B.J (B.add b (B.neg (B.tau b))))), by
      have hsub : B.add (B.tau b) (B.neg b) = B.neg (B.add b (B.neg (B.tau b))) := by
        rw [ra_neg_add B.toRealAlg, ra_neg_neg B.toRealAlg, B.add_comm]
      rw [B.tau_smul, B.tau_neg, B.tau_J, B.tau_add, B.tau_neg, B.tau_invol,
          ra_neg_neg B.toRealAlg, hsub, rsa_J_neg]⟩)

private theorem complexifyFixed_right_inv {K : CommRing2} (B : RealStarAlg K) (b : B.Carrier) :
    (complexifyFixedToHom B).toFun (complexifyFixedInvFun B b) = b := by
  dsimp only [complexifyFixedToHom, complexifyFixedInvFun]
  rw [B.J_smul, rsa_J_neg, B.J_sq, ra_neg_neg B.toRealAlg, ← B.smul_add,
      ra_add_four_swap B.toRealAlg b (B.tau b) b (B.neg (B.tau b)),
      ra_add_neg_cancel B.toRealAlg, ra_add_zero B.toRealAlg,
      ra_half_add_half B.toRealAlg]

private theorem complexifyFixed_left_inv {K : CommRing2} (B : RealStarAlg K)
    (u : (complexify (fixedReal B)).Carrier) :
    complexifyFixedInvFun B ((complexifyFixedToHom B).toFun u) = u := by
  rcases u with ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
  apply Prod.ext
  · apply Subtype.ext
    dsimp only [complexifyFixedInvFun, complexifyFixedToHom]
    rw [B.tau_add, ha, B.tau_J, hc,
        ra_add_four_swap B.toRealAlg a (B.J c) a (B.neg (B.J c)),
        ra_add_neg_cancel B.toRealAlg, ra_add_zero B.toRealAlg,
        ra_half_add_half B.toRealAlg]
  · apply Subtype.ext
    dsimp only [complexifyFixedInvFun, complexifyFixedToHom]
    rw [B.tau_add, ha, B.tau_J, hc, ra_neg_add B.toRealAlg, ra_neg_neg B.toRealAlg,
        ra_add_four_swap B.toRealAlg a (B.J c) (B.neg a) (B.J c),
        ra_add_neg_cancel B.toRealAlg, B.zero_add,
        B.J_add, B.J_sq, ← ra_neg_add B.toRealAlg, ra_neg_neg B.toRealAlg,
        ra_half_add_half B.toRealAlg]

private def complexifyFixedIso {K : CommRing2} (B : RealStarAlg K) :
    RealStarAlgIso (complexify (fixedReal B)) B :=
  let toH := complexifyFixedToHom B
  let invF := complexifyFixedInvFun B
  have hlinv := complexifyFixed_left_inv B
  have hrinv := complexifyFixed_right_inv B
  have hinj : ∀ x y, toH.toFun x = toH.toFun y → x = y := fun x y h => by
    rw [← hlinv x, ← hlinv y, h]
  { toHom := toH
    invHom :=
      { toFun := invF
        map_zero := hinj _ _ (by rw [hrinv, toH.map_zero])
        map_one := hinj _ _ (by rw [hrinv, toH.map_one])
        map_add a b := hinj _ _ (by rw [hrinv, toH.map_add, hrinv, hrinv])
        map_neg a := hinj _ _ (by rw [hrinv, toH.map_neg, hrinv])
        map_mul a b := hinj _ _ (by rw [hrinv, toH.map_mul, hrinv, hrinv])
        map_smul r a := hinj _ _ (by rw [hrinv, toH.map_smul, hrinv])
        map_J a := hinj _ _ (by rw [hrinv, toH.map_J, hrinv])
        map_tau a := hinj _ _ (by rw [hrinv, toH.map_tau, hrinv]) }
    left_inv := hlinv
    right_inv := hrinv }

/-! ### Part 2: Clifford Real-Structure Sign Correspondence & `Cl_{1,1}(K) ≅ M₂(K)` -/

private theorem part2a_clifford_real_structure {K : CommRing2} (p q : Nat) (A : RealAlg K)
    (C : CliffordGen K p q A) :
    ∃ (e : Fin p → (complexify A).Carrier) (f : Fin q → (complexify A).Carrier),
      (∀ j, (complexify A).mul (e j) (e j) = (complexify A).one) ∧
      (∀ k, (complexify A).mul (f k) (f k) = (complexify A).one) ∧
      (∀ j, (complexify A).tau (e j) = e j) ∧
      (∀ k, (complexify A).tau (f k) = (complexify A).neg (f k)) ∧
      (∀ j k, (complexify A).add ((complexify A).mul (e j) (f k))
        ((complexify A).mul (f k) (e j)) = (complexify A).zero) := by
  refine ⟨fun j => (C.pos j, A.zero), fun k => (A.zero, C.negGen k), ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    apply Prod.ext
    · dsimp only [complexify]
      rw [C.pos_sq j, ra_mul_zero, ra_neg_zero, ra_add_zero]
    · dsimp only [complexify]
      rw [ra_mul_zero, ra_zero_mul, A.zero_add]
  · intro k
    apply Prod.ext
    · dsimp only [complexify]
      rw [ra_mul_zero, C.neg_sq k, ra_neg_neg, A.zero_add]
    · dsimp only [complexify]
      rw [ra_zero_mul, ra_mul_zero, A.zero_add]
  · intro j
    exact Prod.ext rfl (ra_neg_zero A)
  · intro k
    exact Prod.ext (ra_neg_zero A).symm rfl
  · intro j k
    apply Prod.ext
    · dsimp only [complexify]
      simp [ra_mul_zero, ra_zero_mul, ra_neg_zero, A.zero_add]
    · dsimp only [complexify]
      simp [ra_mul_zero, ra_add_zero, A.zero_add, C.mixed_anti]

/-- Concrete 2×2 matrix algebra `M₂(K)` realizing `Cl_{1,1}(K)`. -/
private structure Mat2 (K : CommRing2) where
  a11 : K.Carrier
  a12 : K.Carrier
  a21 : K.Carrier
  a22 : K.Carrier

private theorem cr_add_zero (K : CommRing2) (a : K.Carrier) : K.add a K.zero = a :=
  ra_add_zero (ScalarAlg K) a

private theorem cr_neg_zero (K : CommRing2) : K.neg K.zero = K.zero :=
  ra_neg_zero (ScalarAlg K)

private theorem cr_neg_neg (K : CommRing2) (a : K.Carrier) : K.neg (K.neg a) = a :=
  ra_neg_neg (ScalarAlg K) a

private theorem cr_mul_one (K : CommRing2) (a : K.Carrier) : K.mul a K.one = a :=
  (ScalarAlg K).mul_one a

private theorem cr_mul_zero (K : CommRing2) (a : K.Carrier) : K.mul a K.zero = K.zero :=
  ra_mul_zero (ScalarAlg K) a

private theorem cr_zero_mul (K : CommRing2) (a : K.Carrier) : K.mul K.zero a = K.zero :=
  ra_zero_mul (ScalarAlg K) a

private theorem cr_mul_neg (K : CommRing2) (a b : K.Carrier) : K.mul a (K.neg b) = K.neg (K.mul a b) :=
  ra_mul_neg (ScalarAlg K) a b

private theorem cr_neg_mul (K : CommRing2) (a b : K.Carrier) : K.mul (K.neg a) b = K.neg (K.mul a b) :=
  ra_neg_mul (ScalarAlg K) a b

private theorem cr_right_distrib (K : CommRing2) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) :=
  (ScalarAlg K).right_distrib a b c

private theorem cr_add_four_swap (K : CommRing2) (a b c d : K.Carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) :=
  ra_add_four_swap (ScalarAlg K) a b c d

private def mat2Alg (K : CommRing2) : RealAlg K where
  Carrier := Mat2 K
  zero := ⟨K.zero, K.zero, K.zero, K.zero⟩
  one := ⟨K.one, K.zero, K.zero, K.one⟩
  add X Y := ⟨K.add X.a11 Y.a11, K.add X.a12 Y.a12, K.add X.a21 Y.a21, K.add X.a22 Y.a22⟩
  neg X := ⟨K.neg X.a11, K.neg X.a12, K.neg X.a21, K.neg X.a22⟩
  mul X Y :=
    ⟨K.add (K.mul X.a11 Y.a11) (K.mul X.a12 Y.a21),
     K.add (K.mul X.a11 Y.a12) (K.mul X.a12 Y.a22),
     K.add (K.mul X.a21 Y.a11) (K.mul X.a22 Y.a21),
     K.add (K.mul X.a21 Y.a12) (K.mul X.a22 Y.a22)⟩
  smul r X := ⟨K.mul r X.a11, K.mul r X.a12, K.mul r X.a21, K.mul r X.a22⟩
  add_assoc X Y Z := by
    cases X; cases Y; cases Z
    simp [K.add_assoc]
  add_comm X Y := by
    cases X; cases Y
    simp [K.add_comm]
  zero_add X := by
    cases X
    simp [K.zero_add]
  neg_add_cancel X := by
    cases X
    simp [K.neg_add_cancel]
  mul_assoc X Y Z := by
    cases X; cases Y; cases Z
    simp only [Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [cr_right_distrib, cr_right_distrib, K.left_distrib, K.left_distrib,
          K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc, cr_add_four_swap]
  one_mul X := by
    cases X
    simp [K.one_mul, cr_zero_mul, cr_add_zero, K.zero_add]
  mul_one X := by
    cases X
    simp [cr_mul_one, cr_mul_zero, cr_add_zero, K.zero_add]
  left_distrib X Y Z := by
    cases X; cases Y; cases Z
    simp only [Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [K.left_distrib, K.left_distrib, cr_add_four_swap]
  right_distrib X Y Z := by
    cases X; cases Y; cases Z
    simp only [Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [cr_right_distrib, cr_right_distrib, cr_add_four_swap]
  smul_zero r := by simp [cr_mul_zero]
  smul_add r X Y := by cases X; cases Y; simp [K.left_distrib]
  add_smul r s X := by cases X; simp [cr_right_distrib]
  mul_smul r s X := by cases X; simp [K.mul_assoc]
  one_smul X := by cases X; simp [K.one_mul]
  smul_mul_left r X Y := by
    cases X; cases Y
    simp only [Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [K.left_distrib, K.mul_assoc, K.mul_assoc]
  smul_mul_right r X Y := by
    have hmr : ∀ a b : K.Carrier, K.mul a (K.mul r b) = K.mul r (K.mul a b) := fun a b => by
      rw [← K.mul_assoc, K.mul_comm a r, K.mul_assoc]
    cases X; cases Y
    simp only [Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [K.left_distrib, hmr, hmr]

private def cl11Gen (K : CommRing2) : CliffordGen K 1 1 (mat2Alg K) where
  pos _ := ⟨K.one, K.zero, K.zero, K.neg K.one⟩
  negGen _ := ⟨K.zero, K.neg K.one, K.one, K.zero⟩
  pos_sq _ := by
    dsimp only [mat2Alg]
    simp [K.one_mul, cr_mul_zero, cr_zero_mul, cr_neg_mul, cr_mul_neg, cr_neg_neg,
          cr_add_zero, K.zero_add, cr_neg_zero]
  neg_sq _ := by
    dsimp only [mat2Alg]
    simp [K.one_mul, cr_mul_one, cr_mul_zero, cr_mul_neg,
          cr_add_zero, K.zero_add, cr_neg_zero]
  pos_anti j1 j2 hne := absurd (Subsingleton.elim j1 j2) hne
  neg_anti k1 k2 hne := absurd (Subsingleton.elim k1 k2) hne
  mixed_anti _ _ := by
    dsimp only [mat2Alg]
    simp [K.one_mul, cr_mul_one, cr_mul_zero, cr_mul_neg,
          cr_neg_neg, cr_add_zero, K.zero_add, K.neg_add_cancel, cr_neg_zero]

/-! ### Part 3: KKO–KKR Compatibility & `(1,1)`/`(8,0)` Bott Periodicity Reduction -/

private def abIsoSymm {G H : AbGrp} (e : AbIso G H) : AbIso H G where
  toFun := e.invFun
  invFun := e.toFun
  map_add := e.inv_add
  inv_add := e.map_add
  left_inv := e.right_inv
  right_inv := e.left_inv

private def abIsoTrans {A B C : AbGrp} (e1 : AbIso A B) (e2 : AbIso B C) : AbIso A C where
  toFun a := e2.toFun (e1.toFun a)
  invFun c := e1.invFun (e2.invFun c)
  map_add a b := by rw [e1.map_add, e2.map_add]
  inv_add a b := by rw [e2.inv_add, e1.inv_add]
  left_inv a := by rw [e2.left_inv, e1.left_inv]
  right_inv c := by rw [e1.right_inv, e2.right_inv]

private def part3a_kkr_kko_iso {K : CommRing2} (KK : CompatibleKK K complexify)
    (B : RealStarAlg K) :
    AbIso (KK.KKR B (complexify (ScalarAlg K))) (KK.KKO (fixedReal B) (ScalarAlg K)) :=
  abIsoTrans
    (abIsoSymm (KK.KKR_iso_left (complexifyFixedIso B)))
    (abIsoSymm (KK.compat (fixedReal B) (ScalarAlg K)))

private theorem periodEquiv_mod8 {x y : Nat × Nat} (h : PeriodEquiv x y) :
    (x.1 + 7 * x.2) % 8 = (y.1 + 7 * y.2) % 8 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | step11 p q => omega
  | step80 p q => omega

private theorem periodEquiv_add8 (k p q : Nat) : PeriodEquiv (p + 8 * k, q) (p, q) := by
  induction k with
  | zero => exact PeriodEquiv.refl (p, q)
  | succ k' ih =>
    have h1 : (p + 8 * (k' + 1), q) = ((p + 8 * k') + 8, q) := Prod.ext (by omega) rfl
    rw [h1]
    exact PeriodEquiv.trans (PeriodEquiv.step80 (p + 8 * k') q) ih

private theorem periodEquiv_add11 (k p q : Nat) : PeriodEquiv (p + k, q + k) (p, q) := by
  induction k with
  | zero => exact PeriodEquiv.refl (p, q)
  | succ k' ih =>
    have h1 : (p + (k' + 1), q + (k' + 1)) = ((p + k') + 1, (q + k') + 1) :=
      Prod.ext (by omega) (by omega)
    rw [h1]
    exact PeriodEquiv.trans (PeriodEquiv.step11 (p + k') (q + k')) ih

private theorem periodEquiv_reduce (p q : Nat) : PeriodEquiv (p, q) ((p + 7 * q) % 8, 0) := by
  have h1 : PeriodEquiv (p, q) (p + 8 * q, q) := PeriodEquiv.symm (periodEquiv_add8 q p q)
  have h2 : PeriodEquiv (p + 8 * q, q) (p + 7 * q, 0) := by
    have heq : (p + 8 * q, q) = ((p + 7 * q) + q, 0 + q) := by
      congr 1 <;> omega
    rw [heq]
    exact periodEquiv_add11 q (p + 7 * q) 0
  have h3 : PeriodEquiv (p + 7 * q, 0) ((p + 7 * q) % 8, 0) := by
    have heq : p + 7 * q = (p + 7 * q) % 8 + 8 * ((p + 7 * q) / 8) := by omega
    conv => lhs; rw [heq]
    exact periodEquiv_add8 ((p + 7 * q) / 8) ((p + 7 * q) % 8) 0
  exact PeriodEquiv.trans h1 (PeriodEquiv.trans h2 h3)

private theorem part3b_bott_reduction :
    (∀ p q : Nat, ∃ n : Nat, n < 8 ∧ n = (p + 7 * q) % 8 ∧ PeriodEquiv (p, q) (n, 0)) ∧
    (∀ p1 q1 p2 q2 : Nat,
      PeriodEquiv (p1, q1) (p2, q2) ↔ (p1 + 7 * q1) % 8 = (p2 + 7 * q2) % 8) := by
  constructor
  · intro p q
    exact ⟨(p + 7 * q) % 8, by omega, rfl, periodEquiv_reduce p q⟩
  · intro p1 q1 p2 q2
    constructor
    · exact periodEquiv_mod8
    · intro hmod
      have hr1 := periodEquiv_reduce p1 q1
      have hr2 := periodEquiv_reduce p2 q2
      rw [hmod] at hr1
      exact PeriodEquiv.trans hr1 (PeriodEquiv.symm hr2)

/-! ### Part 4: Geometric Separation (`q = 0` vs `q ≥ 1`) & Concrete Witness `𝔽₃` -/

private theorem part4a_geometric_separation (K : CommRing2) (hreal : NoSqrtNegOne K) :
    (∀ (p : Nat) (f : RealSpaceCarrier K p 0),
      realSpaceTau K p 0 f = f →
      ∀ x y, (f x y).2 = K.zero ∧ cMul K (f x y) (f x y) ≠ (K.neg K.one, K.zero)) ∧
    (∀ (p q : Nat), 1 ≤ q →
      ∃ (f : RealSpaceCarrier K p q) (x : Fin p → K.Carrier) (y : Fin q → K.Carrier),
        realSpaceTau K p q f = f ∧
        cMul K (f x y) (f x y) = (K.neg K.one, K.zero)) := by
  constructor
  · intro p f hfix x y
    have hy : (fun k : Fin 0 => K.neg (y k)) = y := funext fun k => Fin.elim0 k
    have hpt := congrFun (congrFun hfix x) y
    dsimp only [realSpaceTau] at hpt
    rw [hy] at hpt
    have hneg2 : K.neg (f x y).2 = (f x y).2 := congrArg Prod.snd hpt
    have h2 : (f x y).2 = K.zero := ra_eq_zero_of_neg_eq (ScalarAlg K) (f x y).2 hneg2
    refine ⟨h2, ?_⟩
    intro hsq
    have h1 := congrArg Prod.fst hsq
    dsimp only [cMul] at h1
    rw [h2, cr_mul_zero, cr_neg_zero, cr_add_zero] at h1
    exact hreal (f x y).1 h1
  · intro p q hq
    let i0 : Fin q := ⟨0, by omega⟩
    let f : RealSpaceCarrier K p q := fun _ y => (K.zero, y i0)
    refine ⟨f, fun _ => K.zero, fun _ => K.one, ?_, ?_⟩
    · funext x y
      dsimp only [realSpaceTau, f]
      exact Prod.ext rfl (cr_neg_neg K (y i0))
    · apply Prod.ext
      · dsimp only [cMul, f]; rw [cr_mul_zero, K.one_mul, K.zero_add]
      · dsimp only [cMul, f]; rw [cr_zero_mul, cr_mul_zero, K.zero_add]

private def f3Ring2 : CommRing2 where
  Carrier := Fin 3
  zero := 0
  one := 1
  half := 2
  add a b := a + b
  neg a := -a
  mul a b := a * b
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  half_add_half := by decide

private theorem f3_noSqrtNegOne : NoSqrtNegOne f3Ring2 := by
  unfold NoSqrtNegOne f3Ring2
  decide

end OMA.P_mo_264582

/-- Complete constructive proof of `OMA.S_mo_264582.main` (zero `Classical.choice`). -/
theorem OMA.solution : type_of% @OMA.S_mo_264582.main :=
  ⟨fun K =>
     ⟨OMA.P_mo_264582.complexify, OMA.P_mo_264582.fixedReal,
      fun A => ⟨OMA.P_mo_264582.fixedComplexifyIso A⟩,
      fun B => ⟨OMA.P_mo_264582.complexifyFixedIso B⟩,
      OMA.P_mo_264582.part2a_clifford_real_structure,
      ⟨OMA.P_mo_264582.mat2Alg K, ⟨OMA.P_mo_264582.cl11Gen K⟩⟩,
      fun KK B => ⟨OMA.P_mo_264582.part3a_kkr_kko_iso KK B⟩⟩,
   OMA.P_mo_264582.part3b_bott_reduction,
   ⟨OMA.P_mo_264582.part4a_geometric_separation,
    ⟨OMA.P_mo_264582.f3Ring2, OMA.P_mo_264582.f3_noSqrtNegOne⟩⟩⟩
