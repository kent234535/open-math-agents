import OMAStatements.S_mo_231456

open OMA.S_mo_231456

/-!
# Proof of `mo-231456` — Normal Bundle Relation under a Ramified Finite Quotient Map

Pure `Mathlib.Init`, zero `Classical.choice` (`[propext, Quot.sound]`).
-/

/-! ## Section 1: Basic Commutative Ring & Power Lemmas -/

private theorem c_add_zero (R : CRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem c_neg_add (R : CRing) (a : R.carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem c_add_cancel_right (R : CRing) {a b c : R.carrier}
    (h : R.add a c = R.add b c) : a = b := by
  have h1 := congrArg (fun z => R.add z (R.neg c)) h
  rw [R.add_assoc, R.add_assoc, R.add_neg, c_add_zero, c_add_zero] at h1
  exact h1

private theorem c_neg_unique (R : CRing) {a b : R.carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply c_add_cancel_right R (c := a)
  rw [R.add_comm b a, h, c_neg_add]

private theorem c_neg_zero (R : CRing) : R.neg R.zero = R.zero :=
  (c_neg_unique R (R.zero_add R.zero)).symm

private theorem c_neg_neg (R : CRing) (a : R.carrier) : R.neg (R.neg a) = a :=
  (c_neg_unique R (c_neg_add R a)).symm

private theorem c_add_four (R : CRing) (a b c d : R.carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem c_neg_add_distrib (R : CRing) (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm; apply c_neg_unique R
  rw [c_add_four, R.add_neg, R.add_neg, R.zero_add]

private theorem c_mul_one (R : CRing) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem c_right_distrib (R : CRing) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem c_mul_zero (R : CRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add R.zero (R.mul a R.zero) := by
    rw [← R.left_distrib, R.zero_add, R.zero_add]
  exact c_add_cancel_right R h

private theorem c_zero_mul (R : CRing) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, c_mul_zero]

private theorem c_mul_neg (R : CRing) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply c_neg_unique R
  rw [← R.left_distrib, R.add_neg, c_mul_zero]

private theorem c_neg_mul (R : CRing) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, c_mul_neg, R.mul_comm]

private theorem c_mul_four (R : CRing) (a b c d : R.carrier) :
    R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
  rw [R.mul_assoc, ← R.mul_assoc b c d, R.mul_comm b c, R.mul_assoc c b d, ← R.mul_assoc]

private theorem cPow_add (R : CRing) (a : R.carrier) (m : Nat) :
    ∀ n : Nat, cPow R a (m + n) = R.mul (cPow R a m) (cPow R a n)
  | 0 => (c_mul_one R (cPow R a m)).symm
  | n + 1 => by
      change R.mul (cPow R a (m + n)) a = R.mul (cPow R a m) (R.mul (cPow R a n) a)
      rw [cPow_add R a m n, R.mul_assoc]

private theorem cPow_mul (R : CRing) (a b : R.carrier) :
    ∀ n : Nat, cPow R (R.mul a b) n = R.mul (cPow R a n) (cPow R b n)
  | 0 => (R.one_mul R.one).symm
  | n + 1 => by
      change R.mul (cPow R (R.mul a b) n) (R.mul a b) =
        R.mul (R.mul (cPow R a n) a) (R.mul (cPow R b n) b)
      rw [cPow_mul R a b n, c_mul_four]

private theorem hom_map_pow {R S : CRing} (h : CRingHom R S) (a : R.carrier) :
    ∀ n : Nat, h.toFun (cPow R a n) = cPow S (h.toFun a) n
  | 0 => h.map_one
  | n + 1 => by
      change h.toFun (R.mul (cPow R a n) a) = S.mul (cPow S (h.toFun a) n) (h.toFun a)
      rw [h.map_mul, hom_map_pow h a n]

private theorem cPow_nonZeroDiv (R : CRing) (f : R.carrier) (hf : IsNonZeroDiv R f) :
    ∀ n : Nat, IsNonZeroDiv R (cPow R f n)
  | 0 => fun a b h => by
      change R.mul a R.one = R.mul b R.one at h
      rw [c_mul_one, c_mul_one] at h; exact h
  | n + 1 => fun a b h => by
      change R.mul a (R.mul (cPow R f n) f) = R.mul b (R.mul (cPow R f n) f) at h
      rw [← R.mul_assoc, ← R.mul_assoc] at h
      exact cPow_nonZeroDiv R f hf n a b (hf _ _ h)

private def mapUnit {R S : CRing} (h : CRingHom R S) (u : CUnit R) : CUnit S where
  val := h.toFun u.val
  inv := h.toFun u.inv
  val_mul_inv := by rw [← h.map_mul, u.val_mul_inv, h.map_one]

private def unitMul {R : CRing} (u v : CUnit R) : CUnit R where
  val := R.mul u.val v.val
  inv := R.mul u.inv v.inv
  val_mul_inv := by
    rw [c_mul_four, u.val_mul_inv, v.val_mul_inv, R.one_mul]

private def unitInv {R : CRing} (u : CUnit R) : CUnit R where
  val := u.inv
  inv := u.val
  val_mul_inv := by rw [R.mul_comm, u.val_mul_inv]

private def unitOne (R : CRing) : CUnit R where
  val := R.one
  inv := R.one
  val_mul_inv := R.one_mul R.one

/-! ## Section 2: Part 1 — Cech 1-Cocycle & Normal Bundle Tensor-Power Isomorphism -/

private theorem lbPow_tau_val {I : Type} {C : CechCover I} (L : LineBundleData C)
    (i j : I) : ∀ r : Nat, ((lbPow L r).tau i j).val = cPow (C.overlap i j) (L.tau i j).val r
  | 0 => rfl
  | r + 1 => by
      change (C.overlap i j).mul ((lbPow L r).tau i j).val (L.tau i j).val =
        (C.overlap i j).mul (cPow (C.overlap i j) (L.tau i j).val r) (L.tau i j).val
      rw [lbPow_tau_val L i j r]

private theorem part1_global {I : Type} {CY CX : CechCover I} (q : CechCoverMap CY CX)
    (E : CartierDivisor CY) (D : CartierDivisor CX) (r : Nat)
    (hram : RamifiedPullback q E D r) :
    LineBundleIso (lbPullback q (divisorBundle E)) (lbPow (divisorBundle D) r) := by
  rcases hram with ⟨u, hu⟩
  refine ⟨u, fun i j => ?_⟩
  let R := CX.overlap i j
  have hL : (CX.resL i j).toFun ((q.onOpen i).toFun (E.locEq i)) =
      R.mul ((CX.resL i j).toFun (u i).val)
        (R.mul (cPow R (D.trans.tau i j).val r) (cPow R ((CX.resR i j).toFun (D.locEq j)) r)) := by
    rw [hu i, (CX.resL i j).map_mul, hom_map_pow (CX.resL i j), D.glue i j, cPow_mul]
  have hR : (CX.resL i j).toFun ((q.onOpen i).toFun (E.locEq i)) =
      R.mul (R.mul ((q.onOverlap i j).toFun (E.trans.tau i j).val) ((CX.resR i j).toFun (u j).val))
        (cPow R ((CX.resR i j).toFun (D.locEq j)) r) := by
    rw [← q.commL i j (E.locEq i), E.glue i j, (q.onOverlap i j).map_mul,
        q.commR i j (E.locEq j), hu j, (CX.resR i j).map_mul, hom_map_pow (CX.resR i j),
        ← R.mul_assoc]
  have heq : R.mul (R.mul ((q.onOverlap i j).toFun (E.trans.tau i j).val) ((CX.resR i j).toFun (u j).val))
        (cPow R ((CX.resR i j).toFun (D.locEq j)) r) =
      R.mul (R.mul ((CX.resL i j).toFun (u i).val) (cPow R (D.trans.tau i j).val r))
        (cPow R ((CX.resR i j).toFun (D.locEq j)) r) := by
    rw [← hR, hL, R.mul_assoc]
  have hcancel := cPow_nonZeroDiv R _ (D.locEq_regular_overlap i j) r _ _ heq
  change R.mul ((q.onOverlap i j).toFun (E.trans.tau i j).val) ((CX.resR i j).toFun (u j).val) =
    R.mul ((CX.resL i j).toFun (u i).val) ((lbPow (divisorBundle D) r).tau i j).val
  rw [lbPow_tau_val (divisorBundle D) i j r]
  exact hcancel

private theorem part1_normal {I : Type} {CY CX CE CD : CechCover I}
    (q : CechCoverMap CY CX) (inclE : CechCoverMap CY CE)
    (inclD : CechCoverMap CX CD) (qD : CechCoverMap CE CD)
    (E : CartierDivisor CY) (D : CartierDivisor CX) (r : Nat)
    (hcomm : CommutesOnDivisor q inclE inclD qD)
    (hram : RamifiedPullback q E D r) :
    LineBundleIso (lbPullback qD (normalBundle inclE E)) (lbPow (normalBundle inclD D) r) := by
  rcases part1_global q E D r hram with ⟨u, hu⟩
  refine ⟨fun i => mapUnit (inclD.onOpen i) (u i), fun i j => ?_⟩
  have hmap := congrArg (inclD.onOverlap i j).toFun (hu i j)
  rw [(inclD.onOverlap i j).map_mul, (inclD.onOverlap i j).map_mul,
      inclD.commR i j (u j).val, inclD.commL i j (u i).val] at hmap
  change (CD.overlap i j).mul
      ((qD.onOverlap i j).toFun ((inclE.onOverlap i j).toFun (E.trans.tau i j).val))
      ((CD.resR i j).toFun ((inclD.onOpen j).toFun (u j).val)) =
    (CD.overlap i j).mul
      ((CD.resL i j).toFun ((inclD.onOpen i).toFun (u i).val))
      ((lbPow (normalBundle inclD D) r).tau i j).val
  rw [hcomm i j (E.trans.tau i j).val, lbPow_tau_val (normalBundle inclD D) i j r]
  have hpow : (inclD.onOverlap i j).toFun ((lbPow (divisorBundle D) r).tau i j).val =
      cPow (CD.overlap i j) (((normalBundle inclD D).tau i j).val) r := by
    rw [lbPow_tau_val (divisorBundle D) i j r]
    exact hom_map_pow (inclD.onOverlap i j) (D.trans.tau i j).val r
  rw [← hpow]
  exact hmap

private theorem part1_unramified {I : Type} {CY CX CE CD : CechCover I}
    (q : CechCoverMap CY CX) (inclE : CechCoverMap CY CE)
    (inclD : CechCoverMap CX CD) (qD : CechCoverMap CE CD)
    (E : CartierDivisor CY) (D : CartierDivisor CX)
    (hcomm : CommutesOnDivisor q inclE inclD qD)
    (hram : RamifiedPullback q E D 1) :
    LineBundleIso (lbPullback qD (normalBundle inclE E)) (normalBundle inclD D) := by
  rcases part1_normal q inclE inclD qD E D 1 hcomm hram with ⟨u, hu⟩
  refine ⟨u, fun i j => ?_⟩
  have h1 := hu i j
  have htau : ((lbPow (normalBundle inclD D) 1).tau i j).val = ((normalBundle inclD D).tau i j).val := by
    change (CD.overlap i j).mul (CD.overlap i j).one ((normalBundle inclD D).tau i j).val = _
    exact (CD.overlap i j).one_mul _
  rw [htau] at h1
  exact h1

private theorem part1_all : Part1NormalBundleCocycleIso :=
  ⟨fun q E D r h => part1_global q E D r h,
   fun q iE iD qD E D r hc hr => part1_normal q iE iD qD E D r hc hr,
   fun q iE iD qD E D hc hr => part1_unramified q iE iD qD E D hc hr⟩

/-! ## Section 3: Part 2 — Conormal Vanishing for `r >= 2` and `r`-th Order Bijection -/

private theorem modPrincipalPow_refl (R : CRing) (f : R.carrier) (m : Nat) (x : R.carrier) :
    ModPrincipalPow R f m x x :=
  ⟨R.zero, by rw [R.add_neg, c_zero_mul]⟩

private theorem modPrincipalPow_symm (R : CRing) (f : R.carrier) (m : Nat) {x y : R.carrier}
    (h : ModPrincipalPow R f m x y) : ModPrincipalPow R f m y x := by
  rcases h with ⟨a, ha⟩
  refine ⟨R.neg a, ?_⟩
  rw [c_neg_mul, ← ha, c_neg_add_distrib, c_neg_neg, R.add_comm]

private theorem modPrincipalPow_trans (R : CRing) (f : R.carrier) (m : Nat) {x y z : R.carrier}
    (h1 : ModPrincipalPow R f m x y) (h2 : ModPrincipalPow R f m y z) :
    ModPrincipalPow R f m x z := by
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  refine ⟨R.add a b, ?_⟩
  rw [c_right_distrib, ← ha, ← hb, R.add_assoc, ← R.add_assoc (R.neg y) y (R.neg z),
      c_neg_add, R.zero_add]

private theorem idealPowRel_exact (R : CRing) (f : R.carrier) (m : Nat)
    (x y : PrincipalIdealPow R f m)
    (h : Quot.mk (IdealPowRel R f m) x = Quot.mk (IdealPowRel R f m) y) :
    IdealPowRel R f m x y := by
  let P : IdealGradedPiece R f m → Prop :=
    Quot.lift (fun z => IdealPowRel R f m x z) (fun z₁ z₂ h12 => propext
      ⟨fun hxz => modPrincipalPow_trans R f (m + 1) hxz h12,
       fun hxz => modPrincipalPow_trans R f (m + 1) hxz (modPrincipalPow_symm R f (m + 1) h12)⟩)
  have hx : P (Quot.mk (IdealPowRel R f m) x) := modPrincipalPow_refl R f (m + 1) x.1
  rw [h] at hx
  exact hx

private theorem part2_all : Part2ConormalVanishingAndHigherPower := by
  refine ⟨?_, ?_, ?_⟩
  · intro B A phi g f u r hr hphi y hy
    rcases hy with ⟨b, hb⟩
    have hpow1 : cPow B g 1 = g := B.one_mul g
    rw [hpow1] at hb
    rw [hb, phi.map_mul, hphi]
    have hsplit : r = (r - 2) + 2 := by omega
    rw [hsplit, cPow_add, ← A.mul_assoc, ← A.mul_assoc]
    exact ⟨A.mul (A.mul (phi.toFun b) u.val) (cPow A f (r - 2)), rfl⟩
  · intro B A phi g f u r _ hphi y hy
    rcases hy with ⟨b, hb⟩
    have hpow1 : cPow B g 1 = g := B.one_mul g
    rw [hpow1] at hb
    rw [hb, phi.map_mul, hphi, ← A.mul_assoc]
    exact ⟨A.mul (phi.toFun b) u.val, rfl⟩
  · intro A f r hf
    have hresp : ∀ a b : A.carrier, ModPrincipalPow A f 1 a b →
        scaleGenRaw A f r a = scaleGenRaw A f r b := by
      intro a b hab
      rcases hab with ⟨c, hc⟩
      have hf1 : cPow A f 1 = f := A.one_mul f
      rw [hf1] at hc
      apply Quot.sound
      refine ⟨c, ?_⟩
      change A.add (A.mul a (cPow A f r)) (A.neg (A.mul b (cPow A f r))) =
        A.mul c (A.mul (cPow A f r) f)
      rw [← c_neg_mul, ← c_right_distrib, hc, A.mul_assoc, A.mul_comm f (cPow A f r), ← A.mul_assoc]
    let Ψ : RingModPrincipal A f → IdealGradedPiece A f r :=
      Quot.lift (scaleGenRaw A f r) hresp
    refine ⟨Ψ, fun _ => rfl, ?_, ?_⟩
    · intro x y hxy
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      have hrel := idealPowRel_exact A f r _ _ hxy
      rcases hrel with ⟨c, hc⟩
      change A.add (A.mul a (cPow A f r)) (A.neg (A.mul b (cPow A f r))) =
        A.mul c (A.mul (cPow A f r) f) at hc
      rw [← c_neg_mul, ← c_right_distrib, A.mul_comm (cPow A f r) f, ← A.mul_assoc] at hc
      have hsub := cPow_nonZeroDiv A f hf r _ _ hc
      apply Quot.sound
      refine ⟨c, ?_⟩
      change A.add a (A.neg b) = A.mul c (A.mul A.one f)
      rw [A.one_mul f]; exact hsub
    · intro z
      induction z using Quot.ind with | _ w =>
      rcases w with ⟨val, ⟨a, hval⟩⟩
      refine ⟨Quot.mk (ModPrincipalPow A f 1) a, ?_⟩
      change Quot.mk (IdealPowRel A f r) ⟨A.mul a (cPow A f r), ⟨a, rfl⟩⟩ =
        Quot.mk (IdealPowRel A f r) ⟨val, ⟨a, hval⟩⟩
      apply Quot.sound
      change ModPrincipalPow A f (r + 1) (A.mul a (cPow A f r)) val
      rw [hval]
      exact modPrincipalPow_refl A f (r + 1) _

/-! ## Section 4: Part 3 — Riemann-Hurwitz Adjunction & Laurent Ring `Z[t, t^{-1}]` -/

private theorem part3_log_canonical {I : Type} {CY CX : CechCover I}
    (q : CechCoverMap CY CX) (KY : LineBundleData CY) (KX : LineBundleData CX)
    (E : CartierDivisor CY) (D : CartierDivisor CX) (r : Nat) (hr : 1 ≤ r)
    (hram : RamifiedPullback q E D r)
    (hrh : LineBundleIso KX (lbTensor (lbPullback q KY) (lbPow (divisorBundle D) (r - 1)))) :
    LineBundleIso (lbTensor KX (divisorBundle D)) (lbPullback q (lbTensor KY (divisorBundle E))) := by
  rcases hrh with ⟨u, hu⟩
  rcases part1_global q E D r hram with ⟨v, hv⟩
  refine ⟨fun i => unitMul (u i) (unitInv (v i)), fun i j => ?_⟩
  let R := CX.overlap i j
  have h1 := hu i j
  have h2 := hv i j
  have hpow : cPow R (D.trans.tau i j).val r =
      R.mul (cPow R (D.trans.tau i j).val (r - 1)) (D.trans.tau i j).val := by
    have hreq : r = (r - 1) + 1 := by omega
    rw [hreq]; rfl
  -- From h2: q(E_ij) * resR(v_j) = resL(v_i) * D_ij^r
  -- Multiply by resR(v_j)^{-1} and resL(v_i)^{-1} to get resL(v_i)^{-1} * q(E_ij) = D_ij^r * resR(v_j)^{-1}
  have h2' : R.mul ((CX.resL i j).toFun (v i).inv) ((q.onOverlap i j).toFun (E.trans.tau i j).val) =
      R.mul (cPow R (D.trans.tau i j).val r) ((CX.resR i j).toFun (v j).inv) := by
    have hmul := congrArg (fun z => R.mul ((CX.resL i j).toFun (v i).inv)
        (R.mul z ((CX.resR i j).toFun (v j).inv))) h2
    have hLinv : R.mul ((CX.resL i j).toFun (v i).inv) ((CX.resL i j).toFun (v i).val) = R.one := by
      rw [← (CX.resL i j).map_mul, (CX.ring i).mul_comm, (v i).val_mul_inv, (CX.resL i j).map_one]
    have hRinv : R.mul ((CX.resR i j).toFun (v j).val) ((CX.resR i j).toFun (v j).inv) = R.one := by
      rw [← (CX.resR i j).map_mul, (v j).val_mul_inv, (CX.resR i j).map_one]
    change R.mul ((CX.resL i j).toFun (v i).inv)
        (R.mul (R.mul ((q.onOverlap i j).toFun (E.trans.tau i j).val) ((CX.resR i j).toFun (v j).val))
          ((CX.resR i j).toFun (v j).inv)) =
      R.mul ((CX.resL i j).toFun (v i).inv)
        (R.mul (R.mul ((CX.resL i j).toFun (v i).val) ((lbPow (divisorBundle D) r).tau i j).val)
          ((CX.resR i j).toFun (v j).inv)) at hmul
    rw [R.mul_assoc ((q.onOverlap i j).toFun (E.trans.tau i j).val), hRinv, c_mul_one] at hmul
    rw [← R.mul_assoc ((CX.resL i j).toFun (v i).inv),
        ← R.mul_assoc ((CX.resL i j).toFun (v i).inv), hLinv, R.one_mul,
        lbPow_tau_val (divisorBundle D) i j r] at hmul
    exact hmul
  change R.mul (R.mul (KX.tau i j).val (D.trans.tau i j).val)
      ((CX.resR i j).toFun ((CX.ring j).mul (u j).val (v j).inv)) =
    R.mul ((CX.resL i j).toFun ((CX.ring i).mul (u i).val (v i).inv))
      ((q.onOverlap i j).toFun ((CY.overlap i j).mul (KY.tau i j).val (E.trans.tau i j).val))
  rw [(CX.resR i j).map_mul, (CX.resL i j).map_mul, (q.onOverlap i j).map_mul]
  change R.mul (KX.tau i j).val ((CX.resR i j).toFun (u j).val) =
    R.mul ((CX.resL i j).toFun (u i).val)
      (R.mul ((q.onOverlap i j).toFun (KY.tau i j).val) ((lbPow (divisorBundle D) (r - 1)).tau i j).val) at h1
  rw [lbPow_tau_val (divisorBundle D) i j (r - 1)] at h1
  calc R.mul (R.mul (KX.tau i j).val (D.trans.tau i j).val)
          (R.mul ((CX.resR i j).toFun (u j).val) ((CX.resR i j).toFun (v j).inv))
      = R.mul (R.mul (KX.tau i j).val ((CX.resR i j).toFun (u j).val))
          (R.mul (D.trans.tau i j).val ((CX.resR i j).toFun (v j).inv)) := c_mul_four R _ _ _ _
    _ = R.mul (R.mul ((CX.resL i j).toFun (u i).val)
            (R.mul ((q.onOverlap i j).toFun (KY.tau i j).val) (cPow R (D.trans.tau i j).val (r - 1))))
          (R.mul (D.trans.tau i j).val ((CX.resR i j).toFun (v j).inv)) := by rw [h1]; rfl
    _ = R.mul (R.mul ((CX.resL i j).toFun (u i).val) ((q.onOverlap i j).toFun (KY.tau i j).val))
          (R.mul (R.mul (cPow R (D.trans.tau i j).val (r - 1)) (D.trans.tau i j).val)
            ((CX.resR i j).toFun (v j).inv)) := by
        simp only [R.mul_assoc]
    _ = R.mul (R.mul ((CX.resL i j).toFun (u i).val) ((q.onOverlap i j).toFun (KY.tau i j).val))
          (R.mul (cPow R (D.trans.tau i j).val r) ((CX.resR i j).toFun (v j).inv)) := by rw [← hpow]
    _ = R.mul (R.mul ((CX.resL i j).toFun (u i).val) ((q.onOverlap i j).toFun (KY.tau i j).val))
          (R.mul ((CX.resL i j).toFun (v i).inv) ((q.onOverlap i j).toFun (E.trans.tau i j).val)) := by rw [← h2']
    _ = R.mul (R.mul ((CX.resL i j).toFun (u i).val) ((CX.resL i j).toFun (v i).inv))
          (R.mul ((q.onOverlap i j).toFun (KY.tau i j).val) ((q.onOverlap i j).toFun (E.trans.tau i j).val)) :=
        c_mul_four R _ _ _ _

/-! ### Construction of `Z[t, t^{-1}]` (`CRingOn ZLaurent`) -/

private theorem intNatSum_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) : intNatSum n f = intNatSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intNatSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem intNatSum_zero (n : Nat) (f : Nat → Int)
    (h : ∀ i, i < n → f i = 0) : intNatSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intNatSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega), Int.add_zero]

private theorem intNatSum_add (n : Nat) (f g : Nat → Int) :
    intNatSum n (fun i => f i + g i) = intNatSum n f + intNatSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intNatSum]
    rw [ih]; omega

private theorem intNatSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    intNatSum n (fun i => c * f i) = c * intNatSum n f := by
  induction n with
  | zero => simp [intNatSum]
  | succ n ih =>
    simp only [intNatSum]
    rw [ih, Int.mul_add]

private theorem intNatSum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    intNatSum n (fun i => f i * c) = intNatSum n f * c := by
  induction n with
  | zero => simp [intNatSum]
  | succ n ih =>
    simp only [intNatSum]
    rw [ih, Int.add_mul]

private theorem intNatSum_swap (m n : Nat) (F : Nat → Nat → Int) :
    intNatSum m (fun i => intNatSum n (fun j => F i j)) =
      intNatSum n (fun j => intNatSum m (fun i => F i j)) := by
  induction m with
  | zero => exact (intNatSum_zero n _ (fun _ _ => rfl)).symm
  | succ m ih =>
    simp only [intNatSum]
    rw [ih, ← intNatSum_add]

private theorem intNatSum_single (n idx : Nat) (hidx : idx < n) (f : Nat → Int)
    (hz : ∀ i, i < n → i ≠ idx → f i = 0) :
    intNatSum n f = f idx := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [intNatSum]
    cases (inferInstance : Decidable (idx = n)) with
    | isTrue heq =>
      subst heq
      rw [intNatSum_zero idx f (fun i hi => hz i (by omega) (by omega)), Int.zero_add]
    | isFalse hne =>
      rw [ih (by omega) (fun i hi hne' => hz i (by omega) hne'), hz n (by omega) (fun h => hne h.symm), Int.add_zero]

private theorem intNatSum_extend_right (n m : Nat) (hnm : n ≤ m) (f : Nat → Int)
    (hz : ∀ i, n ≤ i → i < m → f i = 0) :
    intNatSum n f = intNatSum m f := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ m ih =>
    cases (inferInstance : Decidable (n ≤ m)) with
    | isTrue hle =>
      simp only [intNatSum]
      rw [hz m hle (by omega), Int.add_zero]
      exact ih hle (fun i hi1 hi2 => hz i hi1 (by omega))
    | isFalse hgt =>
      have : n = m + 1 := by omega
      subst this; rfl

private theorem intNatSum_shift (n d : Nat) (f : Nat → Int)
    (hz : ∀ i, i < d → f i = 0) :
    intNatSum (d + n) f = intNatSum n (fun i => f (d + i)) := by
  induction n with
  | zero => exact intNatSum_zero d f hz
  | succ n ih =>
    have h1 : d + (n + 1) = (d + n) + 1 := by omega
    rw [h1]
    simp only [intNatSum]
    rw [ih]

private theorem intNatSum_rev (n : Nat) (f : Nat → Int) :
    intNatSum n (fun i => f (n - 1 - i)) = intNatSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hshift : intNatSum (n + 1) (fun i => f (n + 1 - 1 - i)) =
        f n + intNatSum n (fun j => f (n - 1 - j)) := by
      have hrec : ∀ m : Nat, ∀ g : Nat → Int,
          intNatSum (m + 1) g = g 0 + intNatSum m (fun j => g (j + 1)) := by
        intro m
        induction m with
        | zero => intro g; simp [intNatSum]
        | succ m ihm =>
          intro g
          have h1 : intNatSum (m + 1 + 1) g = intNatSum (m + 1) g + g (m + 1) := rfl
          have h2 : intNatSum (m + 1) (fun j => g (j + 1)) = intNatSum m (fun j => g (j + 1)) + g (m + 1) := rfl
          rw [h1, h2, ihm g, Int.add_assoc]
      rw [hrec n (fun i => f (n + 1 - 1 - i))]
      have h0 : n + 1 - 1 - 0 = n := by omega
      rw [h0]
      congr 1
      apply intNatSum_congr; intro j hj
      have hsub : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      rw [hsub]
    rw [hshift, ih]
    simp only [intNatSum, Int.add_comm]

private theorem list_getD_ofFn {α : Type} (n : Nat) (f : Fin n → α) (d : α) (i : Nat) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  cases (inferInstance : Decidable (i < n)) with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

private def quotLift2 {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (x : Quot ra) (y : Quot rb) (f : α → β → γ)
    (hL : ∀ a₁ a₂ b, ra a₁ a₂ → f a₁ b = f a₂ b)
    (hR : ∀ a b₁ b₂, rb b₁ b₂ → f a b₁ = f a b₂) : γ :=
  Quot.lift
    (fun a => Quot.lift (f a) (fun b₁ b₂ hb => hR a b₁ b₂ hb) y)
    (fun a₁ a₂ ha => by
      induction y using Quot.ind with | _ b => exact hL a₁ a₂ b ha)
    x

private theorem zLaurent_ext {p q : ZLaurent} (h : ∀ k : Int, p.coeff k = q.coeff k) : p = q := by
  induction p using Quot.ind with | _ rp =>
  induction q using Quot.ind with | _ rq =>
  exact Quot.sound h

private theorem lpolyZ_coeff_out (p : LPolyZ) (k : Int)
    (hk : k < p.lo ∨ p.lo + (p.coeffs.length : Int) ≤ k) : p.coeff k = 0 := by
  unfold LPolyZ.coeff
  cases hk with
  | inl hlt => simp [hlt]
  | inr hge =>
    have hnot : ¬ (k < p.lo) := by omega
    simp only [hnot, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD]
    have hlen : p.coeffs.length ≤ (k - p.lo).toNat := by omega
    rw [List.getElem?_eq_none hlen]; rfl

private theorem lpolyZ_sum_shift (p : LPolyZ) (lo : Int) (len : Nat)
    (hlo : lo ≤ p.lo) (hhi : p.lo + (p.coeffs.length : Int) ≤ lo + (len : Int))
    (g : Int → Int) :
    intNatSum p.coeffs.length (fun i => p.coeff (p.lo + (i : Int)) * g (p.lo + (i : Int))) =
      intNatSum len (fun j => p.coeff (lo + (j : Int)) * g (lo + (j : Int))) := by
  let d : Nat := (p.lo - lo).toNat
  have hd : (d : Int) = p.lo - lo := by omega
  have hle : d + p.coeffs.length ≤ len := by omega
  have h1 : intNatSum len (fun j => p.coeff (lo + (j : Int)) * g (lo + (j : Int))) =
      intNatSum (d + p.coeffs.length) (fun j => p.coeff (lo + (j : Int)) * g (lo + (j : Int))) :=
    (intNatSum_extend_right (d + p.coeffs.length) len hle _ (fun j hj1 _ => by
      rw [lpolyZ_coeff_out p _ (Or.inr (by omega)), Int.zero_mul])).symm
  rw [h1, intNatSum_shift p.coeffs.length d _ (fun j hj => by
    rw [lpolyZ_coeff_out p _ (Or.inl (by omega)), Int.zero_mul])]
  apply intNatSum_congr; intro i _
  have heq : lo + ((d + i : Nat) : Int) = p.lo + (i : Int) := by omega
  rw [heq]

private def lpOne : LPolyZ := { lo := 0, coeffs := [1] }

private def lpAddRaw (p q : LPolyZ) : LPolyZ :=
  let lo := min p.lo q.lo
  let hi := max (p.lo + (p.coeffs.length : Int)) (q.lo + (q.coeffs.length : Int))
  let len := (hi - lo).toNat
  { lo := lo, coeffs := List.ofFn (fun i : Fin len => p.coeff (lo + (i.1 : Int)) + q.coeff (lo + (i.1 : Int))) }

private theorem lpAddRaw_coeff (p q : LPolyZ) (k : Int) :
    (lpAddRaw p q).coeff k = p.coeff k + q.coeff k := by
  unfold lpAddRaw LPolyZ.coeff
  dsimp only
  cases (inferInstance : Decidable (k < min p.lo q.lo)) with
  | isTrue hlt =>
    simp only [hlt, ↓reduceIte]
    have hp : k < p.lo := by omega
    have hq : k < q.lo := by omega
    simp [hp, hq]
  | isFalse hge =>
    simp only [hge, ↓reduceIte, list_getD_ofFn]
    cases (inferInstance : Decidable ((k - min p.lo q.lo).toNat <
        (max (p.lo + (p.coeffs.length : Int)) (q.lo + (q.coeffs.length : Int)) - min p.lo q.lo).toNat)) with
    | isTrue hlt =>
      simp only [hlt, ↓reduceDIte]
      have hk : min p.lo q.lo + (((k - min p.lo q.lo).toNat : Nat) : Int) = k := by omega
      rw [hk]
    | isFalse hge2 =>
      simp only [hge2, ↓reduceDIte]
      have hp : p.coeff k = 0 := lpolyZ_coeff_out p k (Or.inr (by omega))
      have hq : q.coeff k = 0 := lpolyZ_coeff_out q k (Or.inr (by omega))
      change 0 = p.coeff k + q.coeff k
      rw [hp, hq]; rfl

private def lpNegRaw (p : LPolyZ) : LPolyZ :=
  { lo := p.lo, coeffs := List.ofFn (fun i : Fin p.coeffs.length => -(p.coeff (p.lo + (i.1 : Int)))) }

private theorem lpNegRaw_coeff (p : LPolyZ) (k : Int) :
    (lpNegRaw p).coeff k = -(p.coeff k) := by
  have hdef : (lpNegRaw p).coeff k =
      if k < p.lo then 0
      else (List.ofFn (fun i : Fin p.coeffs.length => -(p.coeff (p.lo + (i.1 : Int))))).getD (k - p.lo).toNat 0 := rfl
  rw [hdef]
  cases (inferInstance : Decidable (k < p.lo)) with
  | isTrue hlt =>
    simp only [hlt, ↓reduceIte]
    rw [lpolyZ_coeff_out p k (Or.inl hlt)]; rfl
  | isFalse hge =>
    simp only [hge, ↓reduceIte, list_getD_ofFn]
    cases (inferInstance : Decidable ((k - p.lo).toNat < p.coeffs.length)) with
    | isTrue hlt =>
      simp only [hlt, ↓reduceDIte]
      have hk : p.lo + (((k - p.lo).toNat : Nat) : Int) = k := by omega
      rw [hk]
    | isFalse hge2 =>
      simp only [hge2, ↓reduceDIte]
      rw [lpolyZ_coeff_out p k (Or.inr (by omega))]; rfl

private def lpMulRaw (p q : LPolyZ) : LPolyZ :=
  let lo := p.lo + q.lo
  let len := p.coeffs.length + q.coeffs.length
  { lo := lo
    coeffs := List.ofFn (fun m : Fin len =>
      intNatSum p.coeffs.length (fun i =>
        p.coeff (p.lo + (i : Int)) * q.coeff (lo + (m.1 : Int) - (p.lo + (i : Int))))) }

private theorem lpMulRaw_coeff (p q : LPolyZ) (k : Int) :
    (lpMulRaw p q).coeff k =
      intNatSum p.coeffs.length (fun i => p.coeff (p.lo + (i : Int)) * q.coeff (k - (p.lo + (i : Int)))) := by
  have hdef : (lpMulRaw p q).coeff k =
      if k < p.lo + q.lo then 0
      else (List.ofFn (fun m : Fin (p.coeffs.length + q.coeffs.length) =>
        intNatSum p.coeffs.length (fun i =>
          p.coeff (p.lo + (i : Int)) * q.coeff (p.lo + q.lo + (m.1 : Int) - (p.lo + (i : Int)))))).getD
        (k - (p.lo + q.lo)).toNat 0 := rfl
  rw [hdef]
  cases (inferInstance : Decidable (k < p.lo + q.lo)) with
  | isTrue hlt =>
    simp only [hlt, ↓reduceIte]
    symm; apply intNatSum_zero; intro i _
    rw [lpolyZ_coeff_out q _ (Or.inl (by omega)), Int.mul_zero]
  | isFalse hge =>
    simp only [hge, ↓reduceIte, list_getD_ofFn]
    cases (inferInstance : Decidable ((k - (p.lo + q.lo)).toNat < p.coeffs.length + q.coeffs.length)) with
    | isTrue hlt =>
      simp only [hlt, ↓reduceDIte]
      have hk : p.lo + q.lo + (((k - (p.lo + q.lo)).toNat : Nat) : Int) = k := by omega
      rw [hk]
    | isFalse hge2 =>
      simp only [hge2, ↓reduceDIte]
      symm; apply intNatSum_zero; intro i hi
      rw [lpolyZ_coeff_out q _ (Or.inr (by omega)), Int.mul_zero]

private theorem lpMulRaw_congr_left {p₁ p₂ : LPolyZ} (hp : LPolyZRel p₁ p₂) (q : LPolyZ) :
    LPolyZRel (lpMulRaw p₁ q) (lpMulRaw p₂ q) := by
  intro k
  rw [lpMulRaw_coeff, lpMulRaw_coeff]
  let lo := min p₁.lo p₂.lo
  let hi := max (p₁.lo + (p₁.coeffs.length : Int)) (p₂.lo + (p₂.coeffs.length : Int))
  let len := (hi - lo).toNat
  rw [lpolyZ_sum_shift p₁ lo len (by omega) (by omega) (fun t => q.coeff (k - t)),
      lpolyZ_sum_shift p₂ lo len (by omega) (by omega) (fun t => q.coeff (k - t))]
  apply intNatSum_congr; intro j _
  rw [hp (lo + (j : Int))]

private theorem lpMulRaw_congr_right (p : LPolyZ) {q₁ q₂ : LPolyZ} (hq : LPolyZRel q₁ q₂) :
    LPolyZRel (lpMulRaw p q₁) (lpMulRaw p q₂) := by
  intro k
  rw [lpMulRaw_coeff, lpMulRaw_coeff]
  apply intNatSum_congr; intro i _
  rw [hq (k - (p.lo + (i : Int)))]

private theorem lpMulRaw_comm (p q : LPolyZ) :
    LPolyZRel (lpMulRaw p q) (lpMulRaw q p) := by
  intro k
  rw [lpMulRaw_coeff, lpMulRaw_coeff]
  cases (inferInstance : Decidable (k < p.lo + q.lo ∨ p.lo + q.lo + ((p.coeffs.length + q.coeffs.length : Nat) : Int) ≤ k)) with
  | isTrue hout =>
    have hL : intNatSum p.coeffs.length (fun i => p.coeff (p.lo + (i : Int)) * q.coeff (k - (p.lo + (i : Int)))) = 0 := by
      apply intNatSum_zero; intro i hi
      cases hout with
      | inl hlt => rw [lpolyZ_coeff_out q _ (Or.inl (by omega)), Int.mul_zero]
      | inr hge => rw [lpolyZ_coeff_out q _ (Or.inr (by omega)), Int.mul_zero]
    have hR : intNatSum q.coeffs.length (fun j => q.coeff (q.lo + (j : Int)) * p.coeff (k - (q.lo + (j : Int)))) = 0 := by
      apply intNatSum_zero; intro j hj
      cases hout with
      | inl hlt => rw [lpolyZ_coeff_out p _ (Or.inl (by omega)), Int.mul_zero]
      | inr hge => rw [lpolyZ_coeff_out p _ (Or.inr (by omega)), Int.mul_zero]
    rw [hL, hR]
  | isFalse hin =>
    let lo1 := min p.lo (k - (q.lo + (q.coeffs.length : Int)))
    let hi1 := max (p.lo + (p.coeffs.length : Int)) (k - q.lo + 1)
    let len := (hi1 - lo1).toNat
    have hlen : lo1 + (len : Int) = hi1 := by omega
    have hL := lpolyZ_sum_shift p lo1 len (by omega) (by omega) (fun t => q.coeff (k - t))
    let lo2 := k - (hi1 - 1)
    have hR := lpolyZ_sum_shift q lo2 len (by omega) (by omega) (fun s => p.coeff (k - s))
    rw [hL, hR, ← intNatSum_rev len (fun j => q.coeff (lo2 + (j : Int)) * p.coeff (k - (lo2 + (j : Int))))]
    apply intNatSum_congr; intro j hj
    have heq1 : k - (lo2 + ((len - 1 - j : Nat) : Int)) = lo1 + (j : Int) := by omega
    have heq2 : lo2 + ((len - 1 - j : Nat) : Int) = k - (lo1 + (j : Int)) := by omega
    rw [heq1, heq2, Int.mul_comm]

private theorem lpMulRaw_assoc (p q r : LPolyZ) :
    LPolyZRel (lpMulRaw (lpMulRaw p q) r) (lpMulRaw p (lpMulRaw q r)) := by
  intro k
  rw [lpMulRaw_coeff, lpMulRaw_coeff]
  have hL : intNatSum (lpMulRaw p q).coeffs.length
      (fun m => (lpMulRaw p q).coeff ((lpMulRaw p q).lo + (m : Int)) * r.coeff (k - ((lpMulRaw p q).lo + (m : Int)))) =
      intNatSum p.coeffs.length (fun i =>
        p.coeff (p.lo + (i : Int)) *
          intNatSum q.coeffs.length (fun j =>
            q.coeff (q.lo + (j : Int)) * r.coeff (k - (p.lo + (i : Int)) - (q.lo + (j : Int))))) := by
    have h1 : intNatSum (lpMulRaw p q).coeffs.length
        (fun m => (lpMulRaw p q).coeff ((lpMulRaw p q).lo + (m : Int)) * r.coeff (k - ((lpMulRaw p q).lo + (m : Int)))) =
        intNatSum (p.coeffs.length + q.coeffs.length) (fun m =>
          intNatSum p.coeffs.length (fun i =>
            p.coeff (p.lo + (i : Int)) * q.coeff (p.lo + q.lo + (m : Int) - (p.lo + (i : Int))) *
              r.coeff (k - (p.lo + q.lo + (m : Int))))) := by
      have hlen : (lpMulRaw p q).coeffs.length = p.coeffs.length + q.coeffs.length := by simp [lpMulRaw]
      rw [hlen]
      apply intNatSum_congr; intro m _
      change (lpMulRaw p q).coeff (p.lo + q.lo + (m : Int)) * r.coeff (k - (p.lo + q.lo + (m : Int))) = _
      rw [lpMulRaw_coeff, ← intNatSum_mul_right]
    rw [h1, intNatSum_swap]
    apply intNatSum_congr; intro i hi
    rw [← intNatSum_mul_left]
    have h2 : intNatSum (p.coeffs.length + q.coeffs.length)
        (fun m => p.coeff (p.lo + (i : Int)) * q.coeff (p.lo + q.lo + (m : Int) - (p.lo + (i : Int))) *
          r.coeff (k - (p.lo + q.lo + (m : Int)))) =
        intNatSum (i + q.coeffs.length)
          (fun m => p.coeff (p.lo + (i : Int)) * q.coeff (p.lo + q.lo + (m : Int) - (p.lo + (i : Int))) *
            r.coeff (k - (p.lo + q.lo + (m : Int)))) :=
      (intNatSum_extend_right (i + q.coeffs.length) (p.coeffs.length + q.coeffs.length) (by omega) _
        (fun m hm1 _ => by
          rw [lpolyZ_coeff_out q _ (Or.inr (by omega)), Int.mul_zero, Int.zero_mul])).symm
    rw [h2, intNatSum_shift q.coeffs.length i _ (fun m hm => by
      rw [lpolyZ_coeff_out q _ (Or.inl (by omega)), Int.mul_zero, Int.zero_mul])]
    apply intNatSum_congr; intro j _
    have ha1 : p.lo + q.lo + ((i + j : Nat) : Int) - (p.lo + (i : Int)) = q.lo + (j : Int) := by omega
    have ha2 : k - (p.lo + q.lo + ((i + j : Nat) : Int)) = k - (p.lo + (i : Int)) - (q.lo + (j : Int)) := by omega
    rw [ha1, ha2, Int.mul_assoc]
  rw [hL]
  apply intNatSum_congr; intro i _
  rw [lpMulRaw_coeff]

private def zLaurentAdd (p q : ZLaurent) : ZLaurent :=
  quotLift2 p q (fun rp rq => Quot.mk LPolyZRel (lpAddRaw rp rq))
    (fun _ _ _ hp => Quot.sound (fun k => by rw [lpAddRaw_coeff, lpAddRaw_coeff, hp k]))
    (fun _ _ _ hq => Quot.sound (fun k => by rw [lpAddRaw_coeff, lpAddRaw_coeff, hq k]))

private def zLaurentNeg (p : ZLaurent) : ZLaurent :=
  Quot.lift (fun rp => Quot.mk LPolyZRel (lpNegRaw rp))
    (fun _ _ hp => Quot.sound (fun k => by rw [lpNegRaw_coeff, lpNegRaw_coeff, hp k])) p

private def zLaurentMul (p q : ZLaurent) : ZLaurent :=
  quotLift2 p q (fun rp rq => Quot.mk LPolyZRel (lpMulRaw rp rq))
    (fun _ _ rq hp => Quot.sound (lpMulRaw_congr_left hp rq))
    (fun rp _ _ hq => Quot.sound (lpMulRaw_congr_right rp hq))

private theorem zLaurentAdd_coeff (p q : ZLaurent) (k : Int) :
    (zLaurentAdd p q).coeff k = p.coeff k + q.coeff k := by
  induction p using Quot.ind with | _ rp =>
  induction q using Quot.ind with | _ rq =>
  exact lpAddRaw_coeff rp rq k

private theorem zLaurentNeg_coeff (p : ZLaurent) (k : Int) :
    (zLaurentNeg p).coeff k = -(p.coeff k) := by
  induction p using Quot.ind with | _ rp =>
  exact lpNegRaw_coeff rp k

private theorem zLaurentMonom_coeff (c n k : Int) :
    (zLaurentMonom c n).coeff k = if k = n then c else 0 := by
  change (LPolyZ.mk n [c]).coeff k = _
  unfold LPolyZ.coeff
  cases (inferInstance : Decidable (k = n)) with
  | isTrue heq =>
    subst heq
    have hnot : ¬ (k < k) := by omega
    simp [hnot]
  | isFalse hne =>
    cases (inferInstance : Decidable (k < n)) with
    | isTrue hlt => simp [hlt, hne]
    | isFalse hge =>
      simp only [hge, hne, ↓reduceIte]
      have hpos : 1 ≤ (k - n).toNat := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

private def zLaurentRing : CRingOn ZLaurent where
  zero := zLaurentMonom 0 0
  one := zLaurentMonom 1 0
  add := zLaurentAdd
  neg := zLaurentNeg
  mul := zLaurentMul
  add_assoc a b c := zLaurent_ext fun k => by
    simp only [zLaurentAdd_coeff]; omega
  zero_add a := zLaurent_ext fun k => by
    rw [zLaurentAdd_coeff, zLaurentMonom_coeff]
    cases (inferInstance : Decidable (k = 0)) with
    | isTrue h => simp [h]
    | isFalse h => simp [h]
  add_comm a b := zLaurent_ext fun k => by
    simp only [zLaurentAdd_coeff]; omega
  add_neg a := zLaurent_ext fun k => by
    rw [zLaurentAdd_coeff, zLaurentNeg_coeff, zLaurentMonom_coeff]
    cases (inferInstance : Decidable (k = 0)) with
    | isTrue h => simp only [h, ↓reduceIte]; omega
    | isFalse h => simp only [h, ↓reduceIte]; omega
  mul_assoc a b c := by
    induction a using Quot.ind with | _ ra =>
    induction b using Quot.ind with | _ rb =>
    induction c using Quot.ind with | _ rc =>
    exact Quot.sound (lpMulRaw_assoc ra rb rc)
  one_mul a := by
    induction a using Quot.ind with | _ ra =>
    apply zLaurent_ext; intro k
    change (lpMulRaw { lo := 0, coeffs := [1] } ra).coeff k = ra.coeff k
    rw [lpMulRaw_coeff]
    simp only [List.length, intNatSum, Int.ofNat_zero, Int.zero_add, Int.sub_zero]
    have h1 : (LPolyZ.mk 0 [1]).coeff 0 = 1 := zLaurentMonom_coeff 1 0 0
    rw [h1, Int.one_mul]
  mul_comm a b := by
    induction a using Quot.ind with | _ ra =>
    induction b using Quot.ind with | _ rb =>
    exact Quot.sound (lpMulRaw_comm ra rb)
  left_distrib a b c := by
    induction a using Quot.ind with | _ ra =>
    induction b using Quot.ind with | _ rb =>
    induction c using Quot.ind with | _ rc =>
    apply zLaurent_ext; intro k
    change (lpMulRaw ra (lpAddRaw rb rc)).coeff k =
      (lpAddRaw (lpMulRaw ra rb) (lpMulRaw ra rc)).coeff k
    rw [lpMulRaw_coeff, lpAddRaw_coeff, lpMulRaw_coeff, lpMulRaw_coeff, ← intNatSum_add]
    apply intNatSum_congr; intro i _
    rw [lpAddRaw_coeff, Int.mul_add]

private theorem zLaurentRing_std : IsStandardLaurentRing zLaurentRing :=
  ⟨rfl, rfl, fun p q k => zLaurentAdd_coeff p q k, fun p q k => lpMulRaw_coeff p q k⟩

/-! ### Constructive Unit Rigidity in `Z[t]` and `Z[t^{-1}]` (Zero `Classical.choice`) -/

/-- Find the largest index `i < l.length` with `l[i] ≠ 0`, returning `none` if all are 0. -/
private def listMaxNonZero : List Int → Option Nat
  | [] => none
  | c :: rest =>
    match listMaxNonZero rest with
    | some j => some (j + 1)
    | none => if c = 0 then none else some 0

private theorem listMaxNonZero_none : ∀ l : List Int,
    listMaxNonZero l = none → ∀ i : Nat, l.getD i 0 = 0
  | [], _, _ => rfl
  | c :: rest, h, i => by
    simp only [listMaxNonZero] at h
    cases hrest : listMaxNonZero rest with
    | some j => rw [hrest] at h; cases h
    | none =>
      rw [hrest] at h
      have hc : c = 0 := by
        cases (inferInstance : Decidable (c = 0)) with
        | isTrue hc => exact hc
        | isFalse hne => simp [hne] at h
      cases i with
      | zero => exact hc
      | succ i' => exact listMaxNonZero_none rest hrest i'

private theorem listMaxNonZero_some : ∀ (l : List Int) (m : Nat),
    listMaxNonZero l = some m →
    m < l.length ∧ l.getD m 0 ≠ 0 ∧ ∀ i : Nat, m < i → l.getD i 0 = 0
  | [], _, h => by simp [listMaxNonZero] at h
  | c :: rest, m, h => by
    simp only [listMaxNonZero] at h
    cases hrest : listMaxNonZero rest with
    | some j =>
      rw [hrest] at h
      have hm : m = j + 1 := by injection h with h'; exact h'.symm
      subst hm
      have ⟨hlt, hne, hall⟩ := listMaxNonZero_some rest j hrest
      refine ⟨by simp; omega, hne, fun i hi => ?_⟩
      cases i with
      | zero => omega
      | succ i' => exact hall i' (by omega)
    | none =>
      rw [hrest] at h
      cases (inferInstance : Decidable (c = 0)) with
      | isTrue hc => simp [hc] at h
      | isFalse hne =>
        simp only [hne, ↓reduceIte] at h
        have hm : m = 0 := by injection h with h'; exact h'.symm
        subst hm
        refine ⟨by simp, hne, fun i hi => ?_⟩
        cases i with
        | zero => omega
        | succ i' => exact listMaxNonZero_none rest hrest i'

/-- Find the smallest index `i < l.length` with `l[i] ≠ 0`, returning `none` if all are 0. -/
private def listMinNonZero : List Int → Option Nat
  | [] => none
  | c :: rest =>
    if c = 0 then
      match listMinNonZero rest with
      | some j => some (j + 1)
      | none => none
    else some 0

private theorem listMinNonZero_none : ∀ l : List Int,
    listMinNonZero l = none → ∀ i : Nat, l.getD i 0 = 0
  | [], _, _ => rfl
  | c :: rest, h, i => by
    simp only [listMinNonZero] at h
    cases (inferInstance : Decidable (c = 0)) with
    | isFalse hne => simp [hne] at h
    | isTrue hc =>
      simp only [hc, ↓reduceIte] at h
      cases hrest : listMinNonZero rest with
      | some j => rw [hrest] at h; cases h
      | none =>
        cases i with
        | zero => exact hc
        | succ i' => exact listMinNonZero_none rest hrest i'

private theorem listMinNonZero_some : ∀ (l : List Int) (m : Nat),
    listMinNonZero l = some m →
    m < l.length ∧ l.getD m 0 ≠ 0 ∧ ∀ i : Nat, i < m → l.getD i 0 = 0
  | [], _, h => by simp [listMinNonZero] at h
  | c :: rest, m, h => by
    simp only [listMinNonZero] at h
    cases (inferInstance : Decidable (c = 0)) with
    | isFalse hne =>
      simp only [hne, ↓reduceIte] at h
      have hm : m = 0 := by injection h with h'; exact h'.symm
      subst hm
      exact ⟨by simp, hne, fun _ hi => by omega⟩
    | isTrue hc =>
      simp only [hc, ↓reduceIte] at h
      cases hrest : listMinNonZero rest with
      | none => rw [hrest] at h; cases h
      | some j =>
        rw [hrest] at h
        have hm : m = j + 1 := by injection h with h'; exact h'.symm
        subst hm
        have ⟨hlt, hne, hall⟩ := listMinNonZero_some rest j hrest
        refine ⟨by simp; omega, hne, fun i hi => ?_⟩
        cases i with
        | zero => exact hc
        | succ i' => exact hall i' (by omega)

private theorem nonNeg_unit_is_const (u v : LPolyZ)
    (hu : ∀ k : Int, k < 0 → u.coeff k = 0)
    (hv : ∀ k : Int, k < 0 → v.coeff k = 0)
    (hmul : LPolyZRel (lpMulRaw u v) lpOne) :
    u.coeff 0 ≠ 0 ∧ ∀ k : Int, k ≠ 0 → u.coeff k = 0 := by
  have hone0 : (lpMulRaw u v).coeff 0 = 1 := by
    have := hmul 0
    have h1 : lpOne.coeff 0 = 1 := zLaurentMonom_coeff 1 0 0
    rw [this, h1]
  cases hmu : listMaxNonZero u.coeffs with
  | none =>
    have hu0 : ∀ k, u.coeff k = 0 := fun k => by
      unfold LPolyZ.coeff
      cases (inferInstance : Decidable (k < u.lo)) with
      | isTrue h => simp [h]
      | isFalse h => simp only [h, ↓reduceIte]; exact listMaxNonZero_none u.coeffs hmu _
    have h0 : (lpMulRaw u v).coeff 0 = 0 := by
      rw [lpMulRaw_coeff]
      exact intNatSum_zero _ _ (fun i _ => by rw [hu0, Int.zero_mul])
    rw [h0] at hone0; omega
  | some mu =>
    cases hmv : listMaxNonZero v.coeffs with
    | none =>
      have hv0 : ∀ k, v.coeff k = 0 := fun k => by
        unfold LPolyZ.coeff
        cases (inferInstance : Decidable (k < v.lo)) with
        | isTrue h => simp [h]
        | isFalse h => simp only [h, ↓reduceIte]; exact listMaxNonZero_none v.coeffs hmv _
      have h0 : (lpMulRaw u v).coeff 0 = 0 := by
        rw [lpMulRaw_coeff]
        exact intNatSum_zero _ _ (fun i _ => by rw [hv0, Int.mul_zero])
      rw [h0] at hone0; omega
    | some mv =>
      have ⟨hmu_lt, hmu_ne, hmu_gt⟩ := listMaxNonZero_some u.coeffs mu hmu
      have ⟨hmv_lt, hmv_ne, hmv_gt⟩ := listMaxNonZero_some v.coeffs mv hmv
      let du : Int := u.lo + (mu : Int)
      let dv : Int := v.lo + (mv : Int)
      have hdu_ne : u.coeff du ≠ 0 := by
        unfold LPolyZ.coeff
        have hnot : ¬ (du < u.lo) := by omega
        have hidx : (du - u.lo).toNat = mu := by omega
        simp only [hnot, hidx, ↓reduceIte]; exact hmu_ne
      have hdv_ne : v.coeff dv ≠ 0 := by
        unfold LPolyZ.coeff
        have hnot : ¬ (dv < v.lo) := by omega
        have hidx : (dv - v.lo).toNat = mv := by omega
        simp only [hnot, hidx, ↓reduceIte]; exact hmv_ne
      have hdu_nonneg : 0 ≤ du := by
        cases (inferInstance : Decidable (du < 0)) with
        | isTrue hlt => exact absurd (hu du hlt) hdu_ne
        | isFalse hge => omega
      have hdv_nonneg : 0 ≤ dv := by
        cases (inferInstance : Decidable (dv < 0)) with
        | isTrue hlt => exact absurd (hv dv hlt) hdv_ne
        | isFalse hge => omega
      have hu_gt : ∀ k : Int, du < k → u.coeff k = 0 := by
        intro k hk
        unfold LPolyZ.coeff
        have hnot : ¬ (k < u.lo) := by omega
        simp only [hnot, ↓reduceIte]
        exact hmu_gt (k - u.lo).toNat (by omega)
      have hv_gt : ∀ k : Int, dv < k → v.coeff k = 0 := by
        intro k hk
        unfold LPolyZ.coeff
        have hnot : ¬ (k < v.lo) := by omega
        simp only [hnot, ↓reduceIte]
        exact hmv_gt (k - v.lo).toNat (by omega)
      have hprod_top : (lpMulRaw u v).coeff (du + dv) = u.coeff du * v.coeff dv := by
        rw [lpMulRaw_coeff]
        rw [intNatSum_single u.coeffs.length mu hmu_lt _ (fun i _ hne => by
          cases (inferInstance : Decidable (i < mu)) with
          | isTrue hlt =>
            rw [hv_gt (du + dv - (u.lo + (i : Int))) (by omega), Int.mul_zero]
          | isFalse hge =>
            rw [hu_gt (u.lo + (i : Int)) (by omega), Int.zero_mul])]
        have hsub : du + dv - (u.lo + (mu : Int)) = dv := by omega
        rw [hsub]
      have htop_ne : (lpMulRaw u v).coeff (du + dv) ≠ 0 := by
        rw [hprod_top]
        intro h0
        cases Int.mul_eq_zero.mp h0 with
        | inl h => exact hdu_ne h
        | inr h => exact hdv_ne h
      have hsum_zero : du + dv = 0 := by
        cases (inferInstance : Decidable (du + dv = 0)) with
        | isTrue h => exact h
        | isFalse hne =>
          have h1 : lpOne.coeff (du + dv) = 0 := by
            have h2 : lpOne.coeff (du + dv) = if du + dv = 0 then 1 else 0 :=
              zLaurentMonom_coeff 1 0 (du + dv)
            rw [h2, if_neg hne]
          exact absurd ((hmul (du + dv)).trans h1) htop_ne
      have hdu0 : du = 0 := by omega
      rw [hdu0] at hdu_ne hu_gt
      refine ⟨hdu_ne, fun k hk => ?_⟩
      cases (inferInstance : Decidable (k < 0)) with
      | isTrue hlt => exact hu k hlt
      | isFalse hge => exact hu_gt k (by omega)

private theorem nonPos_unit_is_const (u v : LPolyZ)
    (hu : ∀ k : Int, 0 < k → u.coeff k = 0)
    (hv : ∀ k : Int, 0 < k → v.coeff k = 0)
    (hmul : LPolyZRel (lpMulRaw u v) lpOne) :
    u.coeff 0 ≠ 0 ∧ ∀ k : Int, k ≠ 0 → u.coeff k = 0 := by
  have hone0 : (lpMulRaw u v).coeff 0 = 1 := by
    have := hmul 0
    have h1 : lpOne.coeff 0 = 1 := zLaurentMonom_coeff 1 0 0
    rw [this, h1]
  cases hmu : listMinNonZero u.coeffs with
  | none =>
    have hu0 : ∀ k, u.coeff k = 0 := fun k => by
      unfold LPolyZ.coeff
      cases (inferInstance : Decidable (k < u.lo)) with
      | isTrue h => simp [h]
      | isFalse h => simp only [h, ↓reduceIte]; exact listMinNonZero_none u.coeffs hmu _
    have h0 : (lpMulRaw u v).coeff 0 = 0 := by
      rw [lpMulRaw_coeff]
      exact intNatSum_zero _ _ (fun i _ => by rw [hu0, Int.zero_mul])
    rw [h0] at hone0; omega
  | some mu =>
    cases hmv : listMinNonZero v.coeffs with
    | none =>
      have hv0 : ∀ k, v.coeff k = 0 := fun k => by
        unfold LPolyZ.coeff
        cases (inferInstance : Decidable (k < v.lo)) with
        | isTrue h => simp [h]
        | isFalse h => simp only [h, ↓reduceIte]; exact listMinNonZero_none v.coeffs hmv _
      have h0 : (lpMulRaw u v).coeff 0 = 0 := by
        rw [lpMulRaw_coeff]
        exact intNatSum_zero _ _ (fun i _ => by rw [hv0, Int.mul_zero])
      rw [h0] at hone0; omega
    | some mv =>
      have ⟨hmu_lt, hmu_ne, hmu_lt0⟩ := listMinNonZero_some u.coeffs mu hmu
      have ⟨hmv_lt, hmv_ne, hmv_lt0⟩ := listMinNonZero_some v.coeffs mv hmv
      let du : Int := u.lo + (mu : Int)
      let dv : Int := v.lo + (mv : Int)
      have hdu_ne : u.coeff du ≠ 0 := by
        unfold LPolyZ.coeff
        have hnot : ¬ (du < u.lo) := by omega
        have hidx : (du - u.lo).toNat = mu := by omega
        simp only [hnot, hidx, ↓reduceIte]; exact hmu_ne
      have hdv_ne : v.coeff dv ≠ 0 := by
        unfold LPolyZ.coeff
        have hnot : ¬ (dv < v.lo) := by omega
        have hidx : (dv - v.lo).toNat = mv := by omega
        simp only [hnot, hidx, ↓reduceIte]; exact hmv_ne
      have hdu_nonpos : du ≤ 0 := by
        cases (inferInstance : Decidable (0 < du)) with
        | isTrue hgt => exact absurd (hu du hgt) hdu_ne
        | isFalse hle => omega
      have hdv_nonpos : dv ≤ 0 := by
        cases (inferInstance : Decidable (0 < dv)) with
        | isTrue hgt => exact absurd (hv dv hgt) hdv_ne
        | isFalse hle => omega
      have hu_lt : ∀ k : Int, k < du → u.coeff k = 0 := by
        intro k hk
        unfold LPolyZ.coeff
        cases (inferInstance : Decidable (k < u.lo)) with
        | isTrue hlt => simp [hlt]
        | isFalse hge =>
          simp only [hge, ↓reduceIte]
          exact hmu_lt0 (k - u.lo).toNat (by omega)
      have hv_lt : ∀ k : Int, k < dv → v.coeff k = 0 := by
        intro k hk
        unfold LPolyZ.coeff
        cases (inferInstance : Decidable (k < v.lo)) with
        | isTrue hlt => simp [hlt]
        | isFalse hge =>
          simp only [hge, ↓reduceIte]
          exact hmv_lt0 (k - v.lo).toNat (by omega)
      have hprod_bot : (lpMulRaw u v).coeff (du + dv) = u.coeff du * v.coeff dv := by
        rw [lpMulRaw_coeff]
        rw [intNatSum_single u.coeffs.length mu hmu_lt _ (fun i _ hne => by
          cases (inferInstance : Decidable (i < mu)) with
          | isTrue hlt =>
            rw [hu_lt (u.lo + (i : Int)) (by omega), Int.zero_mul]
          | isFalse hge =>
            rw [hv_lt (du + dv - (u.lo + (i : Int))) (by omega), Int.mul_zero])]
        have hsub : du + dv - (u.lo + (mu : Int)) = dv := by omega
        rw [hsub]
      have hbot_ne : (lpMulRaw u v).coeff (du + dv) ≠ 0 := by
        rw [hprod_bot]
        intro h0
        cases Int.mul_eq_zero.mp h0 with
        | inl h => exact hdu_ne h
        | inr h => exact hdv_ne h
      have hsum_zero : du + dv = 0 := by
        cases (inferInstance : Decidable (du + dv = 0)) with
        | isTrue h => exact h
        | isFalse hne =>
          have h1 : lpOne.coeff (du + dv) = 0 := by
            have h2 : lpOne.coeff (du + dv) = if du + dv = 0 then 1 else 0 :=
              zLaurentMonom_coeff 1 0 (du + dv)
            rw [h2, if_neg hne]
          exact absurd ((hmul (du + dv)).trans h1) hbot_ne
      have hdu0 : du = 0 := by omega
      rw [hdu0] at hdu_ne hu_lt
      refine ⟨hdu_ne, fun k hk => ?_⟩
      cases (inferInstance : Decidable (0 < k)) with
      | isTrue hgt => exact hu k hgt
      | isFalse hle => exact hu_lt k (by omega)

private theorem laurent_monom_mul_const (a c : Int) (p : ZLaurent)
    (hp : ∀ k : Int, k ≠ 0 → p.coeff k = 0) (hp0 : p.coeff 0 = c) :
    ∀ k : Int, (zLaurentRing.mul (zLaurentMonom 1 a) p).coeff k = if k = a then c else 0 := by
  induction p using Quot.ind with | _ rp =>
  intro k
  change (lpMulRaw { lo := a, coeffs := [1] } rp).coeff k = _
  rw [lpMulRaw_coeff]
  simp only [List.length, intNatSum, Int.ofNat_zero, Int.zero_add, Int.add_zero]
  have h1 : (LPolyZ.mk a [1]).coeff a = 1 := by
    have h2 : (LPolyZ.mk a [1]).coeff a = if a = a then 1 else 0 := zLaurentMonom_coeff 1 a a
    rw [h2, if_pos rfl]
  rw [h1, Int.one_mul]
  cases (inferInstance : Decidable (k = a)) with
  | isTrue heq =>
    subst heq; simp only [Int.sub_self, ↓reduceIte]; exact hp0
  | isFalse hne =>
    simp only [hne, ↓reduceIte]
    exact hp (k - a) (by omega)

private theorem pic_p1_rigidity (a b : Int) :
    (∃ (u₁ u₂ : CUnit zLaurentRing.toCRing),
      IsNonNegLaurent u₁.val ∧ IsNonNegLaurent u₁.inv ∧
      IsNonPosLaurent u₂.val ∧ IsNonPosLaurent u₂.inv ∧
      zLaurentRing.mul (zLaurentMonom 1 a) u₂.val = zLaurentRing.mul u₁.val (zLaurentMonom 1 b)) ↔
    a = b := by
  constructor
  · rintro ⟨u₁, u₂, hu1v, hu1i, hu2v, hu2i, heq⟩
    rcases u₁ with ⟨u1v, u1i, hu1m⟩
    rcases u₂ with ⟨u2v, u2i, hu2m⟩
    dsimp only at hu1v hu1i hu2v hu2i heq
    induction u1v using Quot.ind with | _ r1v =>
    induction u1i using Quot.ind with | _ r1i =>
    induction u2v using Quot.ind with | _ r2v =>
    induction u2i using Quot.ind with | _ r2i =>
    have h1rel : LPolyZRel (lpMulRaw r1v r1i) lpOne := fun k => by
      have := congrArg (fun z : ZLaurent => z.coeff k) hu1m; exact this
    have h2rel : LPolyZRel (lpMulRaw r2v r2i) lpOne := fun k => by
      have := congrArg (fun z : ZLaurent => z.coeff k) hu2m; exact this
    have ⟨hc1_ne, hc1_0⟩ := nonNeg_unit_is_const r1v r1i hu1v hu1i h1rel
    have ⟨hc2_ne, hc2_0⟩ := nonPos_unit_is_const r2v r2i hu2v hu2i h2rel
    have hL := laurent_monom_mul_const a (r2v.coeff 0) (Quot.mk LPolyZRel r2v) hc2_0 rfl a
    have hR := laurent_monom_mul_const b (r1v.coeff 0) (Quot.mk LPolyZRel r1v) hc1_0 rfl a
    have hcomm : zLaurentRing.mul (Quot.mk LPolyZRel r1v) (zLaurentMonom 1 b) =
        zLaurentRing.mul (zLaurentMonom 1 b) (Quot.mk LPolyZRel r1v) :=
      zLaurentRing.mul_comm _ _
    have hca := congrArg (fun z : ZLaurent => z.coeff a) (heq.trans hcomm)
    rw [hL, hR] at hca
    simp only [↓reduceIte] at hca
    cases (inferInstance : Decidable (a = b)) with
    | isTrue hab => exact hab
    | isFalse hne =>
      simp only [hne, ↓reduceIte] at hca
      exact absurd hca hc2_ne
  · intro hab
    subst hab
    refine ⟨unitOne zLaurentRing.toCRing, unitOne zLaurentRing.toCRing,
      fun k hk => by change (zLaurentMonom 1 0).coeff k = 0; rw [zLaurentMonom_coeff]; simp [show k ≠ 0 by omega],
      fun k hk => by change (zLaurentMonom 1 0).coeff k = 0; rw [zLaurentMonom_coeff]; simp [show k ≠ 0 by omega],
      fun k hk => by change (zLaurentMonom 1 0).coeff k = 0; rw [zLaurentMonom_coeff]; simp [show k ≠ 0 by omega],
      fun k hk => by change (zLaurentMonom 1 0).coeff k = 0; rw [zLaurentMonom_coeff]; simp [show k ≠ 0 by omega], ?_⟩
    exact (c_mul_one zLaurentRing.toCRing (zLaurentMonom 1 a)).trans (zLaurentRing.one_mul (zLaurentMonom 1 a)).symm

private theorem part3_all : Part3LogCanonicalAndDegreeFormula := by
  refine ⟨fun q KY KX E D r hr hram hrh => part3_log_canonical q KY KX E D r hr hram hrh,
    ⟨zLaurentRing, zLaurentRing_std, pic_p1_rigidity, ?_⟩⟩
  intro f r d mE mD hex
  have hdeg : f * mE = r * mD := (pic_p1_rigidity (f * mE) (r * mD)).mp hex
  refine ⟨hdeg, ?_, ?_⟩
  · intro hrf
    calc d * mE = (r * f) * mE := by rw [hrf]
      _ = r * (f * mE) := Int.mul_assoc r f mE
      _ = r * (r * mD) := by rw [hdeg]
      _ = r * r * mD := (Int.mul_assoc r r mD).symm
  · intro hf1 hrd
    rw [hf1, Int.one_mul, hrd] at hdeg
    exact hdeg

/-! ## Section 5: Part 4 — Explicit Geometric Witnesses (`Z[x, y]` & `P^2 -> P^2`) -/

private def biMaxY : BiPolyZ → Nat
  | [] => 0
  | row :: rest => max row.length (biMaxY rest)

private theorem biCoeff_out_x (p : BiPolyZ) (i j : Nat) (hi : p.length ≤ i) :
    biCoeff p i j = 0 := by
  unfold biCoeff
  have hget : p.getD i [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl
  rw [hget]; rfl

private theorem biCoeff_out_y : ∀ (p : BiPolyZ) (i j : Nat), biMaxY p ≤ j → biCoeff p i j = 0
  | [], _, _, _ => rfl
  | row :: rest, 0, j, hj => by
    have hget : biCoeff (row :: rest) 0 j = row.getD j 0 := rfl
    rw [hget, List.getD_eq_getElem?_getD]
    have hle : row.length ≤ j := by simp [biMaxY] at hj; omega
    rw [List.getElem?_eq_none hle]; rfl
  | row :: rest, i + 1, j, hj => by
    have hj' : biMaxY rest ≤ j := by simp [biMaxY] at hj; omega
    exact biCoeff_out_y rest i j hj'

private def biAddRaw (p q : BiPolyZ) : BiPolyZ :=
  let nx := max p.length q.length
  let ny := max (biMaxY p) (biMaxY q)
  List.ofFn (fun i : Fin nx =>
    List.ofFn (fun j : Fin ny => biCoeff p i.1 j.1 + biCoeff q i.1 j.1))

private theorem biAddRaw_coeff (p q : BiPolyZ) (i j : Nat) :
    biCoeff (biAddRaw p q) i j = biCoeff p i j + biCoeff q i j := by
  unfold biAddRaw biCoeff
  dsimp only
  rw [list_getD_ofFn]
  cases (inferInstance : Decidable (i < max p.length q.length)) with
  | isFalse hi =>
    simp only [hi, ↓reduceDIte]
    have hp : biCoeff p i j = 0 := biCoeff_out_x p i j (by omega)
    have hq : biCoeff q i j = 0 := biCoeff_out_x q i j (by omega)
    change 0 = biCoeff p i j + biCoeff q i j
    rw [hp, hq]; rfl
  | isTrue hi =>
    simp only [hi, ↓reduceDIte, list_getD_ofFn]
    cases (inferInstance : Decidable (j < max (biMaxY p) (biMaxY q))) with
    | isTrue hj => simp [hj]
    | isFalse hj =>
      simp only [hj, ↓reduceDIte]
      have hp : biCoeff p i j = 0 := biCoeff_out_y p i j (by omega)
      have hq : biCoeff q i j = 0 := biCoeff_out_y q i j (by omega)
      change 0 = biCoeff p i j + biCoeff q i j
      rw [hp, hq]; rfl

private def biNegRaw (p : BiPolyZ) : BiPolyZ :=
  List.ofFn (fun i : Fin p.length =>
    List.ofFn (fun j : Fin (biMaxY p) => -(biCoeff p i.1 j.1)))

private theorem biNegRaw_coeff (p : BiPolyZ) (i j : Nat) :
    biCoeff (biNegRaw p) i j = -(biCoeff p i j) := by
  unfold biNegRaw biCoeff
  rw [list_getD_ofFn]
  cases (inferInstance : Decidable (i < p.length)) with
  | isFalse hi =>
    simp only [hi, ↓reduceDIte]
    have hp : biCoeff p i j = 0 := biCoeff_out_x p i j (by omega)
    change 0 = -(biCoeff p i j)
    rw [hp]; rfl
  | isTrue hi =>
    simp only [hi, ↓reduceDIte, list_getD_ofFn]
    cases (inferInstance : Decidable (j < biMaxY p)) with
    | isTrue hj => simp [hj]
    | isFalse hj =>
      simp only [hj, ↓reduceDIte]
      have hp : biCoeff p i j = 0 := biCoeff_out_y p i j (by omega)
      change 0 = -(biCoeff p i j)
      rw [hp]; rfl

private def biMulRaw (p q : BiPolyZ) : BiPolyZ :=
  let nx := p.length + q.length
  let ny := biMaxY p + biMaxY q
  List.ofFn (fun i : Fin nx =>
    List.ofFn (fun j : Fin ny =>
      intNatSum (i.1 + 1) (fun a =>
        intNatSum (j.1 + 1) (fun b => biCoeff p a b * biCoeff q (i.1 - a) (j.1 - b)))))

private theorem biMulRaw_coeff (p q : BiPolyZ) (i j : Nat) :
    biCoeff (biMulRaw p q) i j =
      intNatSum (i + 1) (fun a =>
        intNatSum (j + 1) (fun b => biCoeff p a b * biCoeff q (i - a) (j - b))) := by
  have hdef : biCoeff (biMulRaw p q) i j =
      ((List.ofFn (fun i' : Fin (p.length + q.length) =>
        List.ofFn (fun j' : Fin (biMaxY p + biMaxY q) =>
          intNatSum (i'.1 + 1) (fun a =>
            intNatSum (j'.1 + 1) (fun b => biCoeff p a b * biCoeff q (i'.1 - a) (j'.1 - b)))))).getD i []).getD j 0 := rfl
  rw [hdef, list_getD_ofFn]
  cases (inferInstance : Decidable (i < p.length + q.length)) with
  | isFalse hi =>
    simp only [hi, ↓reduceDIte]
    change 0 = _
    symm; apply intNatSum_zero; intro a ha
    apply intNatSum_zero; intro b _
    cases (inferInstance : Decidable (a < p.length)) with
    | isTrue ha' => rw [biCoeff_out_x q (i - a) (j - b) (by omega), Int.mul_zero]
    | isFalse ha' => rw [biCoeff_out_x p a b (by omega), Int.zero_mul]
  | isTrue hi =>
    simp only [hi, ↓reduceDIte, list_getD_ofFn]
    cases (inferInstance : Decidable (j < biMaxY p + biMaxY q)) with
    | isTrue hj => simp [hj]
    | isFalse hj =>
      simp only [hj, ↓reduceDIte]
      symm; apply intNatSum_zero; intro a _
      apply intNatSum_zero; intro b hb
      cases (inferInstance : Decidable (b < biMaxY p)) with
      | isTrue hb' => rw [biCoeff_out_y q (i - a) (j - b) (by omega), Int.mul_zero]
      | isFalse hb' => rw [biCoeff_out_y p a b (by omega), Int.zero_mul]

private theorem zxy_ext {p q : ZXY} (h : ∀ i j : Nat, p.coeff i j = q.coeff i j) : p = q := by
  induction p using Quot.ind with | _ rp =>
  induction q using Quot.ind with | _ rq =>
  exact Quot.sound h

private def zxyAdd (p q : ZXY) : ZXY :=
  quotLift2 p q (fun rp rq => Quot.mk BiPolyZRel (biAddRaw rp rq))
    (fun _ _ _ hp => Quot.sound (fun i j => by rw [biAddRaw_coeff, biAddRaw_coeff, hp i j]))
    (fun _ _ _ hq => Quot.sound (fun i j => by rw [biAddRaw_coeff, biAddRaw_coeff, hq i j]))

private def zxyNeg (p : ZXY) : ZXY :=
  Quot.lift (fun rp => Quot.mk BiPolyZRel (biNegRaw rp))
    (fun _ _ hp => Quot.sound (fun i j => by rw [biNegRaw_coeff, biNegRaw_coeff, hp i j])) p

private def zxyMul (p q : ZXY) : ZXY :=
  quotLift2 p q (fun rp rq => Quot.mk BiPolyZRel (biMulRaw rp rq))
    (fun _ _ _ hp => Quot.sound (fun i j => by
      rw [biMulRaw_coeff, biMulRaw_coeff]
      exact intNatSum_congr _ _ _ (fun a _ => intNatSum_congr _ _ _ (fun b _ => by rw [hp a b]))))
    (fun _ _ _ hq => Quot.sound (fun i j => by
      rw [biMulRaw_coeff, biMulRaw_coeff]
      exact intNatSum_congr _ _ _ (fun a _ => intNatSum_congr _ _ _ (fun b _ => by rw [hq (i - a) (j - b)]))))

private theorem zxyAdd_coeff (p q : ZXY) (i j : Nat) :
    (zxyAdd p q).coeff i j = p.coeff i j + q.coeff i j := by
  induction p using Quot.ind with | _ rp =>
  induction q using Quot.ind with | _ rq =>
  exact biAddRaw_coeff rp rq i j

private theorem zxyNeg_coeff (p : ZXY) (i j : Nat) :
    (zxyNeg p).coeff i j = -(p.coeff i j) := by
  induction p using Quot.ind with | _ rp =>
  exact biNegRaw_coeff rp i j

private theorem zxyMul_coeff (p q : ZXY) (i j : Nat) :
    (zxyMul p q).coeff i j =
      intNatSum (i + 1) (fun a => intNatSum (j + 1) (fun b => p.coeff a b * q.coeff (i - a) (j - b))) := by
  induction p using Quot.ind with | _ rp =>
  induction q using Quot.ind with | _ rq =>
  exact biMulRaw_coeff rp rq i j

private theorem cauchy_assoc_1d (n : Nat) (F : Nat → Nat → Nat → Int) :
    intNatSum (n + 1) (fun m => intNatSum (m + 1) (fun a => F a (m - a) (n - m))) =
      intNatSum (n + 1) (fun a => intNatSum (n - a + 1) (fun b => F a b (n - a - b))) := by
  have hL : intNatSum (n + 1) (fun m => intNatSum (m + 1) (fun a => F a (m - a) (n - m))) =
      intNatSum (n + 1) (fun m => intNatSum (n + 1) (fun a => if a ≤ m then F a (m - a) (n - m) else 0)) := by
    apply intNatSum_congr; intro m hm
    rw [← intNatSum_extend_right (m + 1) (n + 1) (by omega) _ (fun a ha _ => by simp [show ¬ (a ≤ m) by omega])]
    apply intNatSum_congr; intro a ha
    simp [show a ≤ m by omega]
  rw [hL, intNatSum_swap]
  apply intNatSum_congr; intro a ha
  have hsplit : n + 1 = a + (n - a + 1) := by omega
  rw [hsplit, intNatSum_shift (n - a + 1) a _ (fun m hm => by simp [show ¬ (a ≤ m) by omega])]
  apply intNatSum_congr; intro b hb
  have hle : a ≤ a + b := by omega
  have h1 : a + b - a = b := by omega
  have h2 : n - (a + b) = n - a - b := by omega
  simp [hle, h1, h2]

private def zxyRing : CRingOn ZXY where
  zero := (Quot.mk BiPolyZRel [] : ZXY)
  one := (Quot.mk BiPolyZRel [[1]] : ZXY)
  add := zxyAdd
  neg := zxyNeg
  mul := zxyMul
  add_assoc a b c := zxy_ext fun i j => by simp only [zxyAdd_coeff]; omega
  zero_add a := zxy_ext fun i j => by
    have hadd := zxyAdd_coeff (Quot.mk BiPolyZRel [] : ZXY) a i j
    have h0 : ZXY.coeff (Quot.mk BiPolyZRel []) i j = 0 := by cases i <;> rfl
    exact hadd.trans (by rw [h0, Int.zero_add])
  add_comm a b := zxy_ext fun i j => by simp only [zxyAdd_coeff]; omega
  add_neg a := zxy_ext fun i j => by
    rw [zxyAdd_coeff, zxyNeg_coeff]
    have h0 : ZXY.coeff (Quot.mk BiPolyZRel []) i j = 0 := by cases i <;> rfl
    change a.coeff i j + -(a.coeff i j) = ZXY.coeff (Quot.mk BiPolyZRel []) i j
    rw [h0]; omega
  mul_assoc p q r := zxy_ext fun i j => by
    rw [zxyMul_coeff, zxyMul_coeff]
    have hL : intNatSum (i + 1) (fun m =>
        intNatSum (j + 1) (fun n => (zxyMul p q).coeff m n * r.coeff (i - m) (j - n))) =
        intNatSum (i + 1) (fun m => intNatSum (m + 1) (fun a =>
          intNatSum (j + 1) (fun n => intNatSum (n + 1) (fun b =>
            p.coeff a b * q.coeff (m - a) (n - b) * r.coeff (i - m) (j - n))))) := by
      apply intNatSum_congr; intro m _
      have h1 : intNatSum (j + 1) (fun n => (zxyMul p q).coeff m n * r.coeff (i - m) (j - n)) =
          intNatSum (j + 1) (fun n =>
            intNatSum (m + 1) (fun a =>
              intNatSum (n + 1) (fun b =>
                p.coeff a b * q.coeff (m - a) (n - b) * r.coeff (i - m) (j - n)))) := by
        apply intNatSum_congr; intro n _
        rw [zxyMul_coeff, ← intNatSum_mul_right]
        apply intNatSum_congr; intro a _
        rw [← intNatSum_mul_right]
      rw [h1, intNatSum_swap]
    have hR : intNatSum (i + 1) (fun a =>
        intNatSum (j + 1) (fun b => p.coeff a b * (zxyMul q r).coeff (i - a) (j - b))) =
        intNatSum (i + 1) (fun a => intNatSum (i - a + 1) (fun c =>
          intNatSum (j + 1) (fun b => intNatSum (j - b + 1) (fun d =>
            p.coeff a b * q.coeff c d * r.coeff (i - a - c) (j - b - d))))) := by
      apply intNatSum_congr; intro a _
      have h1 : intNatSum (j + 1) (fun b => p.coeff a b * (zxyMul q r).coeff (i - a) (j - b)) =
          intNatSum (j + 1) (fun b =>
            intNatSum (i - a + 1) (fun c =>
              intNatSum (j - b + 1) (fun d =>
                p.coeff a b * q.coeff c d * r.coeff (i - a - c) (j - b - d)))) := by
        apply intNatSum_congr; intro b _
        rw [zxyMul_coeff, ← intNatSum_mul_left]
        apply intNatSum_congr; intro c _
        rw [← intNatSum_mul_left]
        apply intNatSum_congr; intro d _
        exact (Int.mul_assoc _ _ _).symm
      rw [h1, intNatSum_swap]
    rw [hL, hR]
    rw [cauchy_assoc_1d i (fun a c e =>
      intNatSum (j + 1) (fun n => intNatSum (n + 1) (fun b =>
        p.coeff a b * q.coeff c (n - b) * r.coeff e (j - n))))]
    apply intNatSum_congr; intro a _
    apply intNatSum_congr; intro c _
    exact cauchy_assoc_1d j (fun b d f => p.coeff a b * q.coeff c d * r.coeff (i - a - c) f)
  one_mul p := zxy_ext fun i j => by
    refine (zxyMul_coeff (Quot.mk BiPolyZRel [[1]] : ZXY) p i j).trans ?_
    have h1 : ∀ a b : Nat, ZXY.coeff (Quot.mk BiPolyZRel [[1]]) a b = if a = 0 ∧ b = 0 then 1 else 0 := by
      intro a b
      cases a with
      | zero => cases b with | zero => rfl | succ _ => rfl
      | succ _ => rfl
    rw [intNatSum_single (i + 1) 0 (by omega) _ (fun a _ ha => by
      exact intNatSum_zero _ _ (fun b _ => by rw [h1, if_neg (by omega), Int.zero_mul]))]
    rw [intNatSum_single (j + 1) 0 (by omega) _ (fun b _ hb => by
      rw [h1, if_neg (by omega), Int.zero_mul])]
    rw [h1]; simp
  mul_comm p q := zxy_ext fun i j => by
    rw [zxyMul_coeff, zxyMul_coeff, ← intNatSum_rev (i + 1)]
    apply intNatSum_congr; intro a ha
    rw [← intNatSum_rev (j + 1)]
    apply intNatSum_congr; intro b hb
    have h1 : i + 1 - 1 - a = i - a := by omega
    have h2 : i - (i - a) = a := by omega
    have h3 : j + 1 - 1 - b = j - b := by omega
    have h4 : j - (j - b) = b := by omega
    rw [h1, h2, h3, h4, Int.mul_comm]
  left_distrib p q r := zxy_ext fun i j => by
    rw [zxyMul_coeff, zxyAdd_coeff, zxyMul_coeff, zxyMul_coeff, ← intNatSum_add]
    apply intNatSum_congr; intro a _
    rw [← intNatSum_add]
    apply intNatSum_congr; intro b _
    rw [zxyAdd_coeff, Int.mul_add]

private theorem zxyRing_std : IsStandardBivarRing zxyRing := by
  refine ⟨fun i j => by cases i <;> rfl,
          fun i j => by cases i with | zero => cases j <;> rfl | succ _ => rfl,
          fun p q i j => zxyAdd_coeff p q i j,
          fun p q i j => zxyMul_coeff p q i j⟩

private theorem zxyX_coeff (i j : Nat) :
    zxyX.coeff i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  cases i with
  | zero => rfl
  | succ i' =>
    cases i' with
    | zero => cases j with | zero => rfl | succ _ => rfl
    | succ _ => rfl

private theorem zxyY_coeff (i j : Nat) :
    zxyY.coeff i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j' => cases j' with | zero => rfl | succ _ => rfl
  | succ _ => rfl

private theorem zxy_mul_x_coeff (p : ZXY) (i j : Nat) :
    (zxyRing.mul p zxyX).coeff i j = if i = 0 then 0 else p.coeff (i - 1) j := by
  change (zxyMul p zxyX).coeff i j = _
  rw [zxyMul_coeff]
  cases i with
  | zero =>
    simp only [↓reduceIte]
    apply intNatSum_zero; intro a ha
    apply intNatSum_zero; intro b hb
    rw [zxyX_coeff, if_neg (by omega), Int.mul_zero]
  | succ i' =>
    have hne : ¬ (i' + 1 = 0) := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    rw [intNatSum_single (i' + 1 + 1) i' (by omega) _ (fun a ha hne' => by
      exact intNatSum_zero _ _ (fun b _ => by rw [zxyX_coeff, if_neg (by omega), Int.mul_zero]))]
    rw [intNatSum_single (j + 1) j (by omega) _ (fun b hb hne' => by
      rw [zxyX_coeff, if_neg (by omega), Int.mul_zero])]
    rw [zxyX_coeff, if_pos (by omega), Int.mul_one]

private theorem zxyX_nonZeroDiv : IsNonZeroDiv zxyRing.toCRing zxyX := by
  intro p q hpq
  apply zxy_ext; intro i j
  have h := congrArg (fun z : ZXY => z.coeff (i + 1) j) hpq
  have hp : (zxyRing.mul p zxyX).coeff (i + 1) j = p.coeff i j := by
    rw [zxy_mul_x_coeff p (i + 1) j]; simp
  have hq : (zxyRing.mul q zxyX).coeff (i + 1) j = q.coeff i j := by
    rw [zxy_mul_x_coeff q (i + 1) j]; simp
  exact hp.symm.trans (h.trans hq)

private theorem zxyX_pow_coeff : ∀ (r i j : Nat),
    (cPow zxyRing.toCRing zxyX r).coeff i j = if i = r ∧ j = 0 then 1 else 0
  | 0, i, j => by
    change zxyRing.one.coeff i j = _
    exact zxyRing_std.2.1 i j
  | r + 1, i, j => by
    refine (zxy_mul_x_coeff (cPow zxyRing.toCRing zxyX r) i j).trans ?_
    cases i with
    | zero => simp
    | succ i' =>
      have hne : ¬ (i' + 1 = 0) := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel, zxyX_pow_coeff r i' j]
      cases (inferInstance : Decidable (i' = r ∧ j = 0)) with
      | isTrue h => simp [h]
      | isFalse h => simp [h]

private theorem zxy_mul_xPow_coeff (p : ZXY) (r : Nat) :
    ∀ i j : Nat,
      (zxyRing.mul p (cPow zxyRing.toCRing zxyX r)).coeff i j =
        if r ≤ i then p.coeff (i - r) j else 0 := by
  induction r with
  | zero =>
    intro i j
    have h1 : zxyRing.mul p zxyRing.one = p := c_mul_one zxyRing.toCRing p
    change (zxyRing.mul p zxyRing.one).coeff i j = _
    rw [h1]; simp
  | succ r ih =>
    intro i j
    have hassoc : zxyRing.mul p (cPow zxyRing.toCRing zxyX (r + 1)) =
        zxyRing.mul (zxyRing.mul p (cPow zxyRing.toCRing zxyX r)) zxyX :=
      (zxyRing.mul_assoc p (cPow zxyRing.toCRing zxyX r) zxyX).symm
    rw [hassoc, zxy_mul_x_coeff]
    cases i with
    | zero => simp
    | succ i' =>
      have hne : ¬ (i' + 1 = 0) := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel, ih i' j]
      cases (inferInstance : Decidable (r ≤ i')) with
      | isTrue h =>
        have h' : r + 1 ≤ i' + 1 := by omega
        have hsub : i' + 1 - (r + 1) = i' - r := by omega
        simp [h, h', hsub]
      | isFalse h =>
        have h' : ¬ (r + 1 ≤ i' + 1) := by omega
        simp [h, h']

/-- Cyclic quotient pullback `phi_r : Z[x, y] -> Z[x, y]`, `x |-> x^r, y |-> y`. -/
private def biSubstXRaw (r : Nat) (p : BiPolyZ) : BiPolyZ :=
  let nx := r * p.length + 1
  let ny := biMaxY p
  List.ofFn (fun i : Fin nx =>
    List.ofFn (fun j : Fin ny => if i.1 % r = 0 then biCoeff p (i.1 / r) j.1 else 0))

private theorem biSubstXRaw_coeff (r : Nat) (_hr : 1 ≤ r) (p : BiPolyZ) (i j : Nat) :
    biCoeff (biSubstXRaw r p) i j = if i % r = 0 then biCoeff p (i / r) j else 0 := by
  unfold biSubstXRaw biCoeff
  dsimp only
  rw [list_getD_ofFn]
  cases (inferInstance : Decidable (i < r * p.length + 1)) with
  | isFalse hi =>
    simp only [hi, ↓reduceDIte]
    cases (inferInstance : Decidable (i % r = 0)) with
    | isFalse hmod => simp [hmod]
    | isTrue hmod =>
      simp only [hmod, ↓reduceIte]
      have hdiv : p.length ≤ i / r := by
        have hmul : r * (i / r) = i := by
          have := Nat.div_add_mod i r; omega
        have : r * p.length < r * (i / r) := by omega
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left this)
      exact (biCoeff_out_x p (i / r) j hdiv).symm
  | isTrue hi =>
    simp only [hi, ↓reduceDIte, list_getD_ofFn]
    cases (inferInstance : Decidable (j < biMaxY p)) with
    | isTrue hj => simp [hj]
    | isFalse hj =>
      simp only [hj, ↓reduceDIte]
      cases (inferInstance : Decidable (i % r = 0)) with
      | isFalse hmod => simp [hmod]
      | isTrue hmod =>
        simp only [hmod, ↓reduceIte]
        exact (biCoeff_out_y p (i / r) j (by omega)).symm

private def zxySubstX (r : Nat) (hr : 1 ≤ r) : CRingHom zxyRing.toCRing zxyRing.toCRing where
  toFun := Quot.lift (fun rp => Quot.mk BiPolyZRel (biSubstXRaw r rp))
    (fun _ _ hp => Quot.sound (fun i j => by
      rw [biSubstXRaw_coeff r hr, biSubstXRaw_coeff r hr, hp (i / r) j]))
  map_zero := zxy_ext fun i j => by
    change biCoeff (biSubstXRaw r []) i j = ZXY.coeff (Quot.mk BiPolyZRel []) i j
    rw [biSubstXRaw_coeff r hr]
    have h0 : ∀ a, biCoeff [] a j = 0 := fun _ => rfl
    have h0' : ZXY.coeff (Quot.mk BiPolyZRel []) i j = 0 := by cases i <;> rfl
    rw [h0', h0]; simp
  map_one := zxy_ext fun i j => by
    change biCoeff (biSubstXRaw r [[1]]) i j = zxyRing.one.coeff i j
    rw [biSubstXRaw_coeff r hr, zxyRing_std.2.1 i j]
    have h1 : ∀ a b, biCoeff [[1]] a b = if a = 0 ∧ b = 0 then 1 else 0 := fun a b =>
      zxyRing_std.2.1 a b
    rw [h1]
    cases i with
    | zero => simp
    | succ i' =>
      have hne : ¬ (i' + 1 = 0 ∧ j = 0) := by omega
      simp only [hne, ↓reduceIte]
      cases (inferInstance : Decidable ((i' + 1) % r = 0)) with
      | isFalse hmod => simp [hmod]
      | isTrue hmod =>
        simp only [hmod, ↓reduceIte]
        have hpos : (i' + 1) / r ≠ 0 := by
          intro h0
          have := Nat.div_add_mod (i' + 1) r
          rw [h0, hmod] at this; omega
        simp [hpos]
  map_add p q := by
    induction p using Quot.ind with | _ rp =>
    induction q using Quot.ind with | _ rq =>
    apply zxy_ext; intro i j
    change biCoeff (biSubstXRaw r (biAddRaw rp rq)) i j =
      biCoeff (biAddRaw (biSubstXRaw r rp) (biSubstXRaw r rq)) i j
    rw [biSubstXRaw_coeff r hr, biAddRaw_coeff, biAddRaw_coeff,
        biSubstXRaw_coeff r hr, biSubstXRaw_coeff r hr]
    cases (inferInstance : Decidable (i % r = 0)) with
    | isTrue h => simp [h]
    | isFalse h => simp [h]
  map_mul p q := by
    induction p using Quot.ind with | _ rp =>
    induction q using Quot.ind with | _ rq =>
    apply zxy_ext; intro i j
    change biCoeff (biSubstXRaw r (biMulRaw rp rq)) i j =
      biCoeff (biMulRaw (biSubstXRaw r rp) (biSubstXRaw r rq)) i j
    rw [biSubstXRaw_coeff r hr, biMulRaw_coeff (biSubstXRaw r rp) (biSubstXRaw r rq)]
    cases (inferInstance : Decidable (i % r = 0)) with
    | isFalse hmod =>
      simp only [hmod, ↓reduceIte]
      symm; apply intNatSum_zero; intro a ha
      apply intNatSum_zero; intro b hb
      rw [biSubstXRaw_coeff r hr, biSubstXRaw_coeff r hr]
      cases (inferInstance : Decidable (a % r = 0)) with
      | isFalse ha0 => simp [ha0]
      | isTrue ha0 =>
        have hia : ¬ ((i - a) % r = 0) := by
          intro hia0
          have h1 := Nat.div_add_mod a r
          have h2 := Nat.div_add_mod (i - a) r
          have h3 : i = r * (a / r + (i - a) / r) := by rw [Nat.mul_add]; omega
          rw [h3, Nat.mul_mod_right] at hmod; exact hmod rfl
        simp [hia]
    | isTrue hmod =>
      simp only [hmod, ↓reduceIte, biMulRaw_coeff]
      let q0 := i / r
      have hi : i = r * q0 := by
        have := Nat.div_add_mod i r
        rw [hmod, Nat.add_zero] at this
        exact this.symm
      have hterm : ∀ a : Nat,
          intNatSum (j + 1) (fun b =>
            biCoeff (biSubstXRaw r rp) a b *
            biCoeff (biSubstXRaw r rq) (i - a) (j - b)) =
          if a % r = 0 then
            intNatSum (j + 1) (fun b => biCoeff rp (a / r) b * biCoeff rq (q0 - a / r) (j - b))
          else 0 := by
        intro a
        cases (inferInstance : Decidable (a % r = 0)) with
        | isFalse ha0 =>
          simp only [ha0, ↓reduceIte]
          apply intNatSum_zero; intro b _
          rw [biSubstXRaw_coeff r hr, if_neg ha0, Int.zero_mul]
        | isTrue ha0 =>
          simp only [ha0, ↓reduceIte]
          apply intNatSum_congr; intro b _
          rw [biSubstXRaw_coeff r hr, biSubstXRaw_coeff r hr, if_pos ha0]
          have ha_eq : a = r * (a / r) := by have := Nat.div_add_mod a r; omega
          cases (inferInstance : Decidable (a ≤ i)) with
          | isTrue hale =>
            have hdiv_le : a / r ≤ q0 := by
              have : r * (a / r) ≤ r * q0 := by omega
              exact Nat.le_of_mul_le_mul_left this (by omega)
            have hsub : i - a = r * (q0 - a / r) := by rw [Nat.mul_sub, ← hi, ← ha_eq]
            have hmod2 : (i - a) % r = 0 := by rw [hsub, Nat.mul_mod_right]
            have hdiv2 : (i - a) / r = q0 - a / r := by rw [hsub, Nat.mul_div_right _ (by omega)]
            rw [if_pos hmod2, hdiv2]
          | isFalse hagt =>
            have hsub0 : i - a = 0 := by omega
            have hq0 : q0 - a / r = 0 := by
              have : r * q0 < r * (a / r) := by omega
              have : q0 < a / r := Nat.lt_of_mul_lt_mul_left this
              omega
            rw [hsub0, hq0]; simp
      rw [intNatSum_congr (i + 1) _ _ (fun a _ => hterm a)]
      -- Now sum over a in [0..r*q0] with a % r = 0 equals sum over k in [0..q0]
      have hstride : ∀ (m : Nat) (F : Nat → Int),
          intNatSum (r * m + 1) (fun a => if a % r = 0 then F (a / r) else 0) =
            intNatSum (m + 1) F := by
        intro m F
        induction m with
        | zero =>
          simp only [Nat.mul_zero, intNatSum, Int.zero_add, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
        | succ m ihm =>
          have hlast : r * (m + 1) + 1 = ((r * m + 1) + (r - 1)) + 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
          have htail : ∀ (t : Nat), t ≤ r - 1 →
              intNatSum ((r * m + 1) + t) (fun a => if a % r = 0 then F (a / r) else 0) =
                intNatSum (r * m + 1) (fun a => if a % r = 0 then F (a / r) else 0) := by
            intro t
            induction t with
            | zero => intro _; rfl
            | succ t iht =>
              intro ht
              have h1 : (r * m + 1) + (t + 1) = ((r * m + 1) + t) + 1 := by omega
              rw [h1]
              change intNatSum ((r * m + 1) + t) (fun a => if a % r = 0 then F (a / r) else 0) +
                (if ((r * m + 1) + t) % r = 0 then F (((r * m + 1) + t) / r) else 0) = _
              have hnz : ¬ (((r * m + 1) + t) % r = 0) := by
                have hrem : ((r * m + 1) + t) = r * m + (t + 1) := by omega
                rw [hrem, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                omega
              rw [if_neg hnz, Int.add_zero, iht (by omega)]
          rw [hlast]
          change intNatSum ((r * m + 1) + (r - 1)) (fun a => if a % r = 0 then F (a / r) else 0) +
            (if ((r * m + 1) + (r - 1)) % r = 0 then F (((r * m + 1) + (r - 1)) / r) else 0) =
            intNatSum (m + 1) F + F (m + 1)
          rw [htail (r - 1) (Nat.le_refl _), ihm]
          have htop : (r * m + 1) + (r - 1) = r * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [htop, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_right _ (by omega)]
      have hfin := (hstride q0 (fun k => intNatSum (j + 1) (fun b => biCoeff rp k b * biCoeff rq (q0 - k) (j - b)))).symm
      simpa only [← hi] using hfin

/-- Laurent ring endomorphism `t |-> t^r` on `Z[t, t^{-1}]` for `r >= 1`. -/
private def lpPowRaw (r : Nat) (p : LPolyZ) : LPolyZ :=
  let lo := (r : Int) * p.lo
  let len := r * p.coeffs.length + 1
  { lo := lo
    coeffs := List.ofFn (fun m : Fin len =>
      let k := lo + (m.1 : Int)
      if k % (r : Int) = 0 then p.coeff (k / (r : Int)) else 0) }

private theorem lpPowRaw_coeff (r : Nat) (hr : 1 ≤ r) (p : LPolyZ) (k : Int) :
    (lpPowRaw r p).coeff k = if k % (r : Int) = 0 then p.coeff (k / (r : Int)) else 0 := by
  unfold lpPowRaw LPolyZ.coeff
  dsimp only
  cases (inferInstance : Decidable (k < (r : Int) * p.lo)) with
  | isTrue hlt =>
    simp only [hlt, ↓reduceIte]
    cases (inferInstance : Decidable (k % (r : Int) = 0)) with
    | isFalse hmod => simp [hmod]
    | isTrue hmod =>
      simp only [hmod, ↓reduceIte]
      have hdiv : k / (r : Int) < p.lo := by
        have hm : (r : Int) * (k / (r : Int)) + k % (r : Int) = k := Int.mul_ediv_add_emod k (r : Int)
        rw [hmod, Int.add_zero] at hm
        cases (inferInstance : Decidable (k / (r : Int) < p.lo)) with
        | isTrue h => exact h
        | isFalse hge =>
          have h1 : (r : Int) * p.lo ≤ (r : Int) * (k / (r : Int)) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      exact (lpolyZ_coeff_out p (k / (r : Int)) (Or.inl hdiv)).symm
  | isFalse hge =>
    simp only [hge, ↓reduceIte, list_getD_ofFn]
    cases (inferInstance : Decidable ((k - (r : Int) * p.lo).toNat < r * p.coeffs.length + 1)) with
    | isTrue hlt =>
      simp only [hlt, ↓reduceDIte]
      have hk : (r : Int) * p.lo + (((k - (r : Int) * p.lo).toNat : Nat) : Int) = k := by omega
      rw [hk]
    | isFalse hge2 =>
      simp only [hge2, ↓reduceDIte]
      cases (inferInstance : Decidable (k % (r : Int) = 0)) with
      | isFalse hmod => simp [hmod]
      | isTrue hmod =>
        simp only [hmod, ↓reduceIte]
        have hdiv : p.lo + (p.coeffs.length : Int) ≤ k / (r : Int) := by
          have hm : (r : Int) * (k / (r : Int)) + k % (r : Int) = k := Int.mul_ediv_add_emod k (r : Int)
          rw [hmod, Int.add_zero] at hm
          cases (inferInstance : Decidable (p.lo + (p.coeffs.length : Int) ≤ k / (r : Int))) with
          | isTrue h => exact h
          | isFalse hlt2 =>
            have h1 : k / (r : Int) ≤ p.lo + (p.coeffs.length : Int) - 1 := by omega
            have h2 : (r : Int) * (k / (r : Int)) ≤ (r : Int) * (p.lo + (p.coeffs.length : Int) - 1) :=
              Int.mul_le_mul_of_nonneg_left h1 (by omega)
            have h3 : (r : Int) * (p.lo + (p.coeffs.length : Int) - 1) =
                (r : Int) * p.lo + ((r * p.coeffs.length : Nat) : Int) - (r : Int) := by
              rw [Int.mul_sub, Int.mul_add, Int.mul_one]; rfl
            omega
        exact (lpolyZ_coeff_out p (k / (r : Int)) (Or.inr hdiv)).symm

private def lpPowHom (r : Nat) (hr : 1 ≤ r) : CRingHom zLaurentRing.toCRing zLaurentRing.toCRing where
  toFun := Quot.lift (fun rp => Quot.mk LPolyZRel (lpPowRaw r rp))
    (fun _ _ hp => Quot.sound (fun k => by
      rw [lpPowRaw_coeff r hr, lpPowRaw_coeff r hr, hp (k / (r : Int))]))
  map_zero := zLaurent_ext fun k => by
    change (lpPowRaw r { lo := 0, coeffs := [0] }).coeff k = (zLaurentMonom 0 0).coeff k
    rw [lpPowRaw_coeff r hr, zLaurentMonom_coeff]
    have h0 : ∀ m : Int, (LPolyZ.mk 0 [0]).coeff m = 0 := fun m => by
      have h2 : (LPolyZ.mk 0 [0]).coeff m = if m = 0 then 0 else 0 := zLaurentMonom_coeff 0 0 m
      rw [h2]; simp
    rw [h0]; simp
  map_one := zLaurent_ext fun k => by
    change (lpPowRaw r { lo := 0, coeffs := [1] }).coeff k = (zLaurentMonom 1 0).coeff k
    rw [lpPowRaw_coeff r hr, zLaurentMonom_coeff]
    have h1 : ∀ m : Int, (LPolyZ.mk 0 [1]).coeff m = if m = 0 then 1 else 0 := fun m => by
      have := zLaurentMonom_coeff 1 0 m; exact this
    rw [h1]
    cases (inferInstance : Decidable (k = 0)) with
    | isTrue hk0 => subst hk0; simp
    | isFalse hkne =>
      simp only [hkne, ↓reduceIte]
      cases (inferInstance : Decidable (k % (r : Int) = 0)) with
      | isFalse hmod => simp [hmod]
      | isTrue hmod =>
        simp only [hmod, ↓reduceIte]
        have hnz : k / (r : Int) ≠ 0 := by
          intro h0
          have hm := Int.mul_ediv_add_emod k (r : Int)
          rw [h0, hmod, Int.mul_zero, Int.add_zero] at hm
          exact hkne hm.symm
        simp [hnz]
  map_add p q := by
    induction p using Quot.ind with | _ rp =>
    induction q using Quot.ind with | _ rq =>
    apply zLaurent_ext; intro k
    change (lpPowRaw r (lpAddRaw rp rq)).coeff k =
      (lpAddRaw (lpPowRaw r rp) (lpPowRaw r rq)).coeff k
    rw [lpPowRaw_coeff r hr, lpAddRaw_coeff, lpAddRaw_coeff,
        lpPowRaw_coeff r hr, lpPowRaw_coeff r hr]
    cases (inferInstance : Decidable (k % (r : Int) = 0)) with
    | isTrue h => simp [h]
    | isFalse h => simp [h]
  map_mul p q := by
    induction p using Quot.ind with | _ rp =>
    induction q using Quot.ind with | _ rq =>
    apply zLaurent_ext; intro k
    change (lpPowRaw r (lpMulRaw rp rq)).coeff k =
      (lpMulRaw (lpPowRaw r rp) (lpPowRaw r rq)).coeff k
    rw [lpPowRaw_coeff r hr, lpMulRaw_coeff]
    cases (inferInstance : Decidable (k % (r : Int) = 0)) with
    | isFalse hmod =>
      simp only [hmod, ↓reduceIte]
      rw [lpMulRaw_coeff]
      symm; apply intNatSum_zero; intro i _
      rw [lpPowRaw_coeff r hr, lpPowRaw_coeff r hr]
      let x := (lpPowRaw r rp).lo + (i : Int)
      cases (inferInstance : Decidable (x % (r : Int) = 0)) with
      | isFalse hx => simp [x, hx]
      | isTrue hx =>
        have hkx : ¬ ((k - x) % (r : Int) = 0) := by
          intro hkx0
          have h1 := Int.mul_ediv_add_emod x (r : Int)
          have h2 := Int.mul_ediv_add_emod (k - x) (r : Int)
          rw [hx, Int.add_zero] at h1
          rw [hkx0, Int.add_zero] at h2
          have h3 : k = (r : Int) * (x / (r : Int) + (k - x) / (r : Int)) := by
            rw [Int.mul_add]; omega
          rw [h3, Int.mul_emod_right] at hmod
          exact hmod rfl
        simp [x, hkx]
    | isTrue hmod =>
      simp only [hmod, ↓reduceIte, lpMulRaw_coeff]
      have hk_eq : k = (r : Int) * (k / (r : Int)) := by
        have := Int.mul_ediv_add_emod k (r : Int); rw [hmod, Int.add_zero] at this; exact this.symm
      have hlen : (lpPowRaw r rp).coeffs.length = r * rp.coeffs.length + 1 := by
        simp [lpPowRaw]
      have hlo : (lpPowRaw r rp).lo = (r : Int) * rp.lo := rfl
      rw [hlen]
      have hterm : ∀ i : Nat,
          (lpPowRaw r rp).coeff ((lpPowRaw r rp).lo + (i : Int)) *
          (lpPowRaw r rq).coeff (k - ((lpPowRaw r rp).lo + (i : Int))) =
          if i % r = 0 then
            rp.coeff (rp.lo + ((i / r : Nat) : Int)) *
            rq.coeff (k / (r : Int) - (rp.lo + ((i / r : Nat) : Int)))
          else 0 := by
        intro i
        rw [hlo, lpPowRaw_coeff r hr, lpPowRaw_coeff r hr]
        have hmod_iff : ((r : Int) * rp.lo + (i : Int)) % (r : Int) = 0 ↔ i % r = 0 := by
          have h1 : ((r : Int) * rp.lo + (i : Int)) % (r : Int) = (i : Int) % (r : Int) := by
            rw [Int.add_comm, Int.add_mul_emod_self_left]
          rw [h1]
          have h2 : (i : Int) % (r : Int) = ((i % r : Nat) : Int) := rfl
          rw [h2]
          constructor
          · intro h; omega
          · intro h; rw [h]; rfl
        cases (inferInstance : Decidable (i % r = 0)) with
        | isFalse hi =>
          have hi' : ¬ (((r : Int) * rp.lo + (i : Int)) % (r : Int) = 0) := fun h => hi (hmod_iff.mp h)
          rw [if_neg hi', if_neg hi, Int.zero_mul]
        | isTrue hi =>
          have hi' : ((r : Int) * rp.lo + (i : Int)) % (r : Int) = 0 := hmod_iff.mpr hi
          have hi_eq : (i : Int) = (r : Int) * ((i / r : Nat) : Int) := by
            have := Nat.div_add_mod i r; rw [hi, Nat.add_zero] at this; exact_mod_cast this.symm
          have hnum : (r : Int) * rp.lo + (i : Int) = (r : Int) * (rp.lo + ((i / r : Nat) : Int)) := by
            rw [Int.mul_add, ← hi_eq]
          have hdiv1 : ((r : Int) * rp.lo + (i : Int)) / (r : Int) = rp.lo + ((i / r : Nat) : Int) := by
            rw [hnum, Int.mul_ediv_cancel_left _ (by omega)]
          have hsub : k - ((r : Int) * rp.lo + (i : Int)) =
              (r : Int) * (k / (r : Int) - (rp.lo + ((i / r : Nat) : Int))) := by
            rw [Int.mul_sub, ← hk_eq, ← hnum]
          have hmod2 : (k - ((r : Int) * rp.lo + (i : Int))) % (r : Int) = 0 := by
            rw [hsub, Int.mul_emod_right]
          have hdiv2 : (k - ((r : Int) * rp.lo + (i : Int))) / (r : Int) =
              k / (r : Int) - (rp.lo + ((i / r : Nat) : Int)) := by
            rw [hsub, Int.mul_ediv_cancel_left _ (by omega)]
          simp [hi, hi', hdiv1, hmod2, hdiv2]
      rw [intNatSum_congr (r * rp.coeffs.length + 1) _ _ (fun i _ => hterm i)]
      have hstride : ∀ (m : Nat) (F : Nat → Int),
          intNatSum (r * m + 1) (fun a => if a % r = 0 then F (a / r) else 0) =
            intNatSum (m + 1) F := by
        intro m F
        induction m with
        | zero =>
          simp only [Nat.mul_zero, intNatSum, Int.zero_add, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
        | succ m ihm =>
          have hlast : r * (m + 1) + 1 = ((r * m + 1) + (r - 1)) + 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
          have htail : ∀ (t : Nat), t ≤ r - 1 →
              intNatSum ((r * m + 1) + t) (fun a => if a % r = 0 then F (a / r) else 0) =
                intNatSum (r * m + 1) (fun a => if a % r = 0 then F (a / r) else 0) := by
            intro t
            induction t with
            | zero => intro _; rfl
            | succ t iht =>
              intro ht
              have h1 : (r * m + 1) + (t + 1) = ((r * m + 1) + t) + 1 := by omega
              rw [h1]
              change intNatSum ((r * m + 1) + t) (fun a => if a % r = 0 then F (a / r) else 0) +
                (if ((r * m + 1) + t) % r = 0 then F (((r * m + 1) + t) / r) else 0) = _
              have hnz : ¬ (((r * m + 1) + t) % r = 0) := by
                have hrem : ((r * m + 1) + t) = r * m + (t + 1) := by omega
                rw [hrem, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                omega
              rw [if_neg hnz, Int.add_zero, iht (by omega)]
          rw [hlast]
          change intNatSum ((r * m + 1) + (r - 1)) (fun a => if a % r = 0 then F (a / r) else 0) +
            (if ((r * m + 1) + (r - 1)) % r = 0 then F (((r * m + 1) + (r - 1)) / r) else 0) =
            intNatSum (m + 1) F + F (m + 1)
          rw [htail (r - 1) (Nat.le_refl _), ihm]
          have htop : (r * m + 1) + (r - 1) = r * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [htop, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_right _ (by omega)]
      rw [hstride rp.coeffs.length (fun j =>
        rp.coeff (rp.lo + (j : Int)) * rq.coeff (k / (r : Int) - (rp.lo + (j : Int))))]
      simp only [intNatSum]
      rw [lpolyZ_coeff_out rp (rp.lo + (rp.coeffs.length : Int)) (Or.inr (by omega)),
          Int.zero_mul, Int.add_zero]

private theorem lpPowHom_monom (r : Nat) (hr : 1 ≤ r) (n : Int) :
    (lpPowHom r hr).toFun (zLaurentMonom 1 n) = zLaurentMonom 1 ((r : Int) * n) := by
  apply zLaurent_ext; intro k
  change (lpPowRaw r { lo := n, coeffs := [1] }).coeff k = (zLaurentMonom 1 ((r : Int) * n)).coeff k
  rw [lpPowRaw_coeff r hr, zLaurentMonom_coeff]
  have hm : ∀ m : Int, (LPolyZ.mk n [1]).coeff m = if m = n then 1 else 0 := fun m =>
    zLaurentMonom_coeff 1 n m
  rw [hm]
  cases (inferInstance : Decidable (k = (r : Int) * n)) with
  | isTrue heq =>
    subst heq
    rw [Int.mul_emod_right, if_pos rfl, Int.mul_ediv_cancel_left _ (by omega), if_pos rfl, if_pos rfl]
  | isFalse hne =>
    simp only [hne, ↓reduceIte]
    cases (inferInstance : Decidable (k % (r : Int) = 0)) with
    | isFalse hmod => simp [hmod]
    | isTrue hmod =>
      simp only [hmod, ↓reduceIte]
      have hdiv_ne : k / (r : Int) ≠ n := by
        intro h0
        have hm' := Int.mul_ediv_add_emod k (r : Int)
        rw [h0, hmod, Int.add_zero] at hm'
        exact hne hm'.symm
      simp [hdiv_ne]

private theorem zLaurent_monom_mul (a b : Int) :
    zLaurentRing.mul (zLaurentMonom 1 a) (zLaurentMonom 1 b) = zLaurentMonom 1 (a + b) := by
  apply zLaurent_ext; intro k
  change (lpMulRaw { lo := a, coeffs := [1] } { lo := b, coeffs := [1] }).coeff k =
    (zLaurentMonom 1 (a + b)).coeff k
  rw [lpMulRaw_coeff, zLaurentMonom_coeff]
  simp only [List.length, intNatSum, Int.ofNat_zero, Int.zero_add, Int.add_zero]
  have h1 : (LPolyZ.mk a [1]).coeff a = 1 := by
    have h1' : (LPolyZ.mk a [1]).coeff a = if a = a then 1 else 0 := zLaurentMonom_coeff 1 a a
    rw [h1', if_pos rfl]
  have h2 : (LPolyZ.mk b [1]).coeff (k - a) = if k - a = b then 1 else 0 :=
    zLaurentMonom_coeff 1 b (k - a)
  rw [h1, Int.one_mul, h2]
  cases (inferInstance : Decidable (k = a + b)) with
  | isTrue h =>
    have h' : k - a = b := by omega
    rw [if_pos h', if_pos h]
  | isFalse h =>
    have h' : ¬ (k - a = b) := by omega
    rw [if_neg h', if_neg h]

private theorem zLaurent_cPow_monom (n : Int) :
    ∀ r : Nat, cPow zLaurentRing.toCRing (zLaurentMonom 1 n) r = zLaurentMonom 1 ((r : Int) * n)
  | 0 => by
    change zLaurentMonom 1 0 = zLaurentMonom 1 ((0 : Int) * n)
    rw [Int.zero_mul]
  | r + 1 => by
    change zLaurentRing.mul (cPow zLaurentRing.toCRing (zLaurentMonom 1 n) r) (zLaurentMonom 1 n) = _
    rw [zLaurent_cPow_monom n r, zLaurent_monom_mul]
    congr 1
    have h1 : (((r + 1 : Nat) : Int)) * n = (r : Int) * n + n := by
      have : ((r + 1 : Nat) : Int) = (r : Int) + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul]
    exact h1.symm

private def zLaurentMonomUnit (n : Int) : CUnit zLaurentRing.toCRing where
  val := zLaurentMonom 1 n
  inv := zLaurentMonom 1 (-n)
  val_mul_inv := by
    change zLaurentRing.mul (zLaurentMonom 1 n) (zLaurentMonom 1 (-n)) = zLaurentMonom 1 0
    rw [zLaurent_monom_mul, Int.add_right_neg]

private theorem part4_all : Part4ExplicitGeometricWitnesses := by
  constructor
  · refine ⟨zxyRing, zxyRing_std, zxyX_nonZeroDiv, fun r hr => ?_⟩
    refine ⟨zxySubstX r hr, ?_, ?_, ?_, ?_⟩
    · apply zxy_ext; intro i j
      change biCoeff (biSubstXRaw r [[], [1]]) i j = (cPow zxyRing.toCRing zxyX r).coeff i j
      rw [biSubstXRaw_coeff r hr, zxyX_pow_coeff r i j]
      have hx : ∀ a b, biCoeff [[], [1]] a b = if a = 1 ∧ b = 0 then 1 else 0 := fun a b =>
        zxyX_coeff a b
      rw [hx]
      cases (inferInstance : Decidable (i = r ∧ j = 0)) with
      | isTrue h =>
        rcases h with ⟨hi, hj⟩
        subst hi; subst hj
        rw [Nat.mod_self, if_pos rfl, Nat.div_self (by omega), if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
      | isFalse h =>
        simp only [h, ↓reduceIte]
        cases (inferInstance : Decidable (i % r = 0)) with
        | isFalse hmod => simp [hmod]
        | isTrue hmod =>
          simp only [hmod, ↓reduceIte]
          have hne : ¬ (i / r = 1 ∧ j = 0) := by
            intro ⟨h1, h2⟩
            have h3 := Nat.div_add_mod i r
            rw [h1, hmod, Nat.mul_one, Nat.add_zero] at h3
            exact h ⟨h3.symm, h2⟩
          simp [hne]
    · apply zxy_ext; intro i j
      change biCoeff (biSubstXRaw r [[0, 1]]) i j = zxyY.coeff i j
      rw [biSubstXRaw_coeff r hr, zxyY_coeff i j]
      have hy : ∀ a b, biCoeff [[0, 1]] a b = if a = 0 ∧ b = 1 then 1 else 0 := fun a b =>
        zxyY_coeff a b
      rw [hy]
      cases i with
      | zero => simp
      | succ i' =>
        have hne : ¬ (i' + 1 = 0 ∧ j = 1) := by omega
        simp only [hne, ↓reduceIte]
        cases (inferInstance : Decidable ((i' + 1) % r = 0)) with
        | isFalse hmod => simp [hmod]
        | isTrue hmod =>
          simp only [hmod, ↓reduceIte]
          have hpos : (i' + 1) / r ≠ 0 := by
            intro h0
            have := Nat.div_add_mod (i' + 1) r
            rw [h0, hmod] at this; omega
          simp [hpos]
    · intro hr2 y hy
      have hphi : (zxySubstX r hr).toFun zxyX =
          zxyRing.toCRing.mul (unitOne zxyRing.toCRing).val (cPow zxyRing.toCRing zxyX r) := by
        change (zxySubstX r hr).toFun zxyX =
          zxyRing.toCRing.mul zxyRing.toCRing.one (cPow zxyRing.toCRing zxyX r)
        rw [zxyRing.toCRing.one_mul]
        apply zxy_ext; intro i j
        change biCoeff (biSubstXRaw r [[], [1]]) i j = (cPow zxyRing.toCRing zxyX r).coeff i j
        rw [biSubstXRaw_coeff r hr, zxyX_pow_coeff r i j]
        have hx : ∀ a b, biCoeff [[], [1]] a b = if a = 1 ∧ b = 0 then 1 else 0 := fun a b =>
          zxyX_coeff a b
        rw [hx]
        cases (inferInstance : Decidable (i = r ∧ j = 0)) with
        | isTrue h =>
          rcases h with ⟨hi, hj⟩; subst hi; subst hj
          rw [Nat.mod_self, if_pos rfl, Nat.div_self (by omega), if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
        | isFalse h =>
          simp only [h, ↓reduceIte]
          cases (inferInstance : Decidable (i % r = 0)) with
          | isFalse hmod => simp [hmod]
          | isTrue hmod =>
            simp only [hmod, ↓reduceIte]
            have hne : ¬ (i / r = 1 ∧ j = 0) := by
              intro ⟨h1, h2⟩
              have h3 := Nat.div_add_mod i r
              rw [h1, hmod, Nat.mul_one, Nat.add_zero] at h3
              exact h ⟨h3.symm, h2⟩
            simp [hne]
      exact part2_all.1 (zxySubstX r hr) zxyX zxyX (unitOne zxyRing.toCRing) r hr2 hphi y hy
    · intro heq
      have hrel := idealPowRel_exact zxyRing.toCRing zxyX r _ _ heq
      rcases hrel with ⟨a, ha⟩
      rw [c_neg_zero zxyRing.toCRing, c_add_zero zxyRing.toCRing] at ha
      have hcoeff := congrArg (fun z : ZXY => z.coeff r 0) ha
      change (cPow zxyRing.toCRing zxyX r).coeff r 0 =
        (zxyRing.mul a (cPow zxyRing.toCRing zxyX (r + 1))).coeff r 0 at hcoeff
      rw [zxyX_pow_coeff r r 0, zxy_mul_xPow_coeff a (r + 1) r 0] at hcoeff
      have hnot : ¬ (r + 1 ≤ r) := by omega
      simp [hnot] at hcoeff
  · refine ⟨zLaurentRing, zLaurentRing_std, fun r hr => ?_⟩
    let C : CechCover Bool :=
      { ring := fun _ => zLaurentRing.toCRing
        overlap := fun _ _ => zLaurentRing.toCRing
        resL := fun _ _ =>
          { toFun := fun x => x, map_zero := rfl, map_one := rfl,
            map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
        resR := fun _ _ =>
          { toFun := fun x => x, map_zero := rfl, map_one := rfl,
            map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl } }
    let qD : CechCoverMap C C :=
      { onOpen := fun _ => lpPowHom r hr
        onOverlap := fun _ _ => lpPowHom r hr
        commL := fun _ _ _ => rfl
        commR := fun _ _ _ => rfl }
    let O1 : LineBundleData C :=
      { tau := fun b₁ b₂ =>
          match b₁, b₂ with
          | false, true => zLaurentMonomUnit 1
          | true, false => zLaurentMonomUnit (-1)
          | _, _ => zLaurentMonomUnit 0 }
    refine ⟨qD, O1, O1, rfl, rfl, ?_, ?_⟩
    · change (lpPowHom r hr).toFun (zLaurentMonom 1 1) = zLaurentMonom 1 (r : Int)
      rw [lpPowHom_monom r hr 1, Int.mul_one]
    · refine ⟨fun _ => unitOne zLaurentRing.toCRing, fun b₁ b₂ => ?_⟩
      change zLaurentRing.toCRing.mul ((lpPowHom r hr).toFun (O1.tau b₁ b₂).val) zLaurentRing.toCRing.one =
        zLaurentRing.toCRing.mul zLaurentRing.toCRing.one ((lbPow O1 r).tau b₁ b₂).val
      rw [c_mul_one zLaurentRing.toCRing, zLaurentRing.toCRing.one_mul, lbPow_tau_val O1 b₁ b₂ r]
      cases b₁ <;> cases b₂
      · change (lpPowHom r hr).toFun (zLaurentMonom 1 0) = cPow zLaurentRing.toCRing (zLaurentMonom 1 0) r
        rw [lpPowHom_monom r hr 0, zLaurent_cPow_monom 0 r]
      · change (lpPowHom r hr).toFun (zLaurentMonom 1 1) = cPow zLaurentRing.toCRing (zLaurentMonom 1 1) r
        rw [lpPowHom_monom r hr 1, zLaurent_cPow_monom 1 r]
      · change (lpPowHom r hr).toFun (zLaurentMonom 1 (-1)) = cPow zLaurentRing.toCRing (zLaurentMonom 1 (-1)) r
        rw [lpPowHom_monom r hr (-1), zLaurent_cPow_monom (-1) r]
      · change (lpPowHom r hr).toFun (zLaurentMonom 1 0) = cPow zLaurentRing.toCRing (zLaurentMonom 1 0) r
        rw [lpPowHom_monom r hr 0, zLaurent_cPow_monom 0 r]

/-! ## Section 6: Main Theorem Assembly (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_231456.main :=
  ⟨part1_all, part2_all, part3_all, part4_all⟩
