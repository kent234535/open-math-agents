import OMAStatements.S_mo_507226

namespace OMA.P_mo_507226

open OMA.S_mo_507226

-- F_2 vector space helper lemmas
private lemma f2_add_zero (V : F2Space) (a : V.Carrier) : V.add a V.zero = a := by
  rw [V.add_comm, V.zero_add]

private lemma f2_eq_of_add_eq_zero (V : F2Space) {a b : V.Carrier}
    (h : V.add a b = V.zero) : a = b := by
  calc
    a = V.add a V.zero := (f2_add_zero V a).symm
    _ = V.add a (V.add b b) := by rw [V.add_self]
    _ = V.add (V.add a b) b := (V.add_assoc _ _ _).symm
    _ = V.add V.zero b := by rw [h]
    _ = b := V.zero_add b

private lemma f2_add4_swap (V : F2Space) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private lemma f2_cancel_left (V : F2Space) (a b : V.Carrier) :
    V.add a (V.add a b) = b := by
  rw [← V.add_assoc, V.add_self, V.zero_add]

-- Part 1: Total differential squares to zero & d_1 induces a square-zero differential on E_1
private lemma totalDiff_sq (C : Multicomplex) (x : C.space.Carrier) :
    totalDiffFun C (totalDiffFun C x) = C.space.zero := by
  unfold totalDiffFun
  rw [C.d0.map_add, C.d0.map_add, C.d1.map_add, C.d1.map_add, C.d2.map_add, C.d2.map_add]
  rw [C.d0_sq, C.space.zero_add, C.d2_sq, f2_add_zero]
  let a01 := C.d0.toFun (C.d1.toFun x)
  let a02 := C.d0.toFun (C.d2.toFun x)
  let a10 := C.d1.toFun (C.d0.toFun x)
  let a11 := C.d1.toFun (C.d1.toFun x)
  let a12 := C.d1.toFun (C.d2.toFun x)
  let a20 := C.d2.toFun (C.d0.toFun x)
  let a21 := C.d2.toFun (C.d1.toFun x)
  have h01 : C.space.add a01 a10 = C.space.zero := C.d0_d1 x
  have h12 : C.space.add a12 a21 = C.space.zero := C.d1_d2 x
  have hmid : C.space.add (C.space.add a02 a11) a20 = C.space.zero := C.d0_d2_d1_sq x
  calc
    C.space.add (C.space.add (C.space.add a01 a02) (C.space.add (C.space.add a10 a11) a12))
        (C.space.add a20 a21)
        = C.space.add
            (C.space.add (C.space.add (C.space.add a01 a02) (C.space.add a10 a11)) a12)
            (C.space.add a20 a21) := by
          rw [C.space.add_assoc (C.space.add a01 a02) (C.space.add a10 a11) a12]
    _ = C.space.add
          (C.space.add (C.space.add (C.space.add a01 a10) (C.space.add a02 a11)) a12)
          (C.space.add a20 a21) := by
          rw [f2_add4_swap C.space a01 a02 a10 a11]
    _ = C.space.add (C.space.add (C.space.add a02 a11) a12) (C.space.add a20 a21) := by
          rw [h01, C.space.zero_add]
    _ = C.space.add (C.space.add (C.space.add a02 a11) a20) (C.space.add a12 a21) :=
          f2_add4_swap C.space (C.space.add a02 a11) a12 a20 a21
    _ = C.space.add C.space.zero C.space.zero := by rw [hmid, h12]
    _ = C.space.zero := C.space.zero_add _

private lemma d1_preserves_ker (C : Multicomplex) (x : C.space.Carrier)
    (hx : InKer C.space C.d0 x) : InKer C.space C.d0 (C.d1.toFun x) := by
  have h := C.d0_d1 x
  rw [hx, C.d1.map_zero, f2_add_zero] at h
  exact h

private lemma d1_preserves_im (C : Multicomplex) (x : C.space.Carrier)
    (hx : InIm C.space C.d0 x) : InIm C.space C.d0 (C.d1.toFun x) := by
  rcases hx with ⟨y, rfl⟩
  exact ⟨C.d1.toFun y, f2_eq_of_add_eq_zero C.space (C.d0_d1 y)⟩

private lemma d1_sq_in_im (C : Multicomplex) (x : C.space.Carrier)
    (hx : InKer C.space C.d0 x) : InIm C.space C.d0 (C.d1.toFun (C.d1.toFun x)) := by
  have h := C.d0_d2_d1_sq x
  rw [hx, C.d2.map_zero, f2_add_zero] at h
  exact ⟨C.d2.toFun x, f2_eq_of_add_eq_zero C.space h⟩

private lemma multicomplex_spectral_basics (C : Multicomplex) :
    (∀ x, totalDiffFun C (totalDiffFun C x) = C.space.zero) ∧
    (∀ x, InKer C.space C.d0 x → InKer C.space C.d0 (C.d1.toFun x)) ∧
    (∀ x, InIm C.space C.d0 x → InIm C.space C.d0 (C.d1.toFun x)) ∧
    (∀ x, InKer C.space C.d0 x → InIm C.space C.d0 (C.d1.toFun (C.d1.toFun x))) :=
  ⟨totalDiff_sq C, d1_preserves_ker C, d1_preserves_im C, d1_sq_in_im C⟩

-- Part 2: Filtered isomorphism invariance of E_1, E_2, and E_∞
private lemma filteredTotal_zero {A B : Multicomplex} (F : FilteredMap A B) :
    filteredTotal F A.space.zero = B.space.zero := by
  unfold filteredTotal
  rw [F.f0.map_zero, F.f1.map_zero, F.f2.map_zero, B.space.zero_add, B.space.zero_add]

private lemma filteredTotal_add {A B : Multicomplex} (F : FilteredMap A B)
    (x y : A.space.Carrier) :
    filteredTotal F (A.space.add x y) = B.space.add (filteredTotal F x) (filteredTotal F y) := by
  unfold filteredTotal
  rw [F.f0.map_add, F.f1.map_add, F.f2.map_add]
  rw [f2_add4_swap B.space (F.f0.toFun x) (F.f0.toFun y) (F.f1.toFun x) (F.f1.toFun y)]
  exact f2_add4_swap B.space
    (B.space.add (F.f0.toFun x) (F.f1.toFun x))
    (B.space.add (F.f0.toFun y) (F.f1.toFun y))
    (F.f2.toFun x) (F.f2.toFun y)

private def e1Map {A B : Multicomplex} (F : FilteredMap A B) : E1Page A → E1Page B :=
  Quot.lift
    (fun a => Quot.mk _ ⟨F.f0.toFun a.val, by
      change B.d0.toFun (F.f0.toFun a.val) = B.space.zero
      rw [F.comm0, a.property, F.f0.map_zero]⟩)
    (by
      intro a b hab
      rcases hab with ⟨y, hy⟩
      apply Quot.sound
      refine ⟨F.f0.toFun y, ?_⟩
      rw [F.comm0, hy, F.f0.map_add])

private def e2Map {A B : Multicomplex} (F : FilteredMap A B) : E2Page A → E2Page B :=
  Quot.lift
    (fun a => Quot.mk _ ⟨F.f0.toFun a.val, by
      rcases a.property with ⟨hker, ⟨y, hy⟩⟩
      refine ⟨?_, ?_⟩
      · change B.d0.toFun (F.f0.toFun a.val) = B.space.zero
        rw [F.comm0, hker, F.f0.map_zero]
      · refine ⟨B.space.add (F.f1.toFun a.val) (F.f0.toFun y), ?_⟩
        rw [B.d0.map_add, F.comm0, hy]
        have hc := F.comm1 a.val
        rw [hker, F.f1.map_zero, f2_add_zero] at hc
        calc
          B.space.add (B.d0.toFun (F.f1.toFun a.val)) (F.f0.toFun (A.d1.toFun a.val))
              = B.space.add (B.d0.toFun (F.f1.toFun a.val))
                  (B.space.add (B.d0.toFun (F.f1.toFun a.val)) (B.d1.toFun (F.f0.toFun a.val))) := by
                rw [hc]
          _ = B.d1.toFun (F.f0.toFun a.val) := f2_cancel_left B.space _ _⟩)
    (by
      intro a b hab
      rcases hab with ⟨u, v, hu, huv⟩
      apply Quot.sound
      refine ⟨F.f0.toFun u, B.space.add (F.f0.toFun v) (F.f1.toFun u), ?_, ?_⟩
      · change B.d0.toFun (F.f0.toFun u) = B.space.zero
        rw [F.comm0, hu, F.f0.map_zero]
      · have hc := F.comm1 u
        rw [hu, F.f1.map_zero, f2_add_zero] at hc
        calc
          B.space.add (B.d0.toFun (B.space.add (F.f0.toFun v) (F.f1.toFun u)))
              (B.d1.toFun (F.f0.toFun u))
              = B.space.add (B.space.add (B.d0.toFun (F.f0.toFun v)) (B.d0.toFun (F.f1.toFun u)))
                  (B.d1.toFun (F.f0.toFun u)) := by rw [B.d0.map_add]
          _ = B.space.add (B.d0.toFun (F.f0.toFun v))
                (B.space.add (B.d0.toFun (F.f1.toFun u)) (B.d1.toFun (F.f0.toFun u))) :=
                B.space.add_assoc _ _ _
          _ = B.space.add (F.f0.toFun (A.d0.toFun v)) (F.f0.toFun (A.d1.toFun u)) := by
                rw [F.comm0, hc]
          _ = F.f0.toFun (A.space.add (A.d0.toFun v) (A.d1.toFun u)) := (F.f0.map_add _ _).symm
          _ = F.f0.toFun (A.space.add a.val b.val) := by rw [huv]
          _ = B.space.add (F.f0.toFun a.val) (F.f0.toFun b.val) := F.f0.map_add _ _)

private def eInfMap {A B : Multicomplex} (F : FilteredMap A B) : EInfPage A → EInfPage B :=
  Quot.lift
    (fun a => Quot.mk _ ⟨filteredTotal F a.val, by
      have hc : totalDiffFun B (filteredTotal F a.val) = filteredTotal F (totalDiffFun A a.val) :=
        F.comm_tot a.val
      rw [hc, a.property, filteredTotal_zero]⟩)
    (by
      intro a b hab
      rcases hab with ⟨y, hy⟩
      apply Quot.sound
      refine ⟨filteredTotal F y, ?_⟩
      have hc : totalDiffFun B (filteredTotal F y) = filteredTotal F (totalDiffFun A y) :=
        F.comm_tot y
      rw [hc, hy, filteredTotal_add])

private lemma filteredIso_invariance (A B : Multicomplex) (h : FilteredIso A B) :
    TypeBijection (E1Page A) (E1Page B) ∧
    TypeBijection (E2Page A) (E2Page B) ∧
    TypeBijection (EInfPage A) (EInfPage B) := by
  rcases h with ⟨F, G, hgf0, hfg0, hgft, hfgt⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨e1Map F, e1Map G, ?_, ?_⟩
    · refine Quot.ind (fun x => ?_)
      change Quot.mk _ ⟨G.f0.toFun (F.f0.toFun x.val), _⟩ = Quot.mk _ x
      congr 1
      exact Subtype.ext (hgf0 x.val)
    · refine Quot.ind (fun y => ?_)
      change Quot.mk _ ⟨F.f0.toFun (G.f0.toFun y.val), _⟩ = Quot.mk _ y
      congr 1
      exact Subtype.ext (hfg0 y.val)
  · refine ⟨e2Map F, e2Map G, ?_, ?_⟩
    · refine Quot.ind (fun x => ?_)
      change Quot.mk _ ⟨G.f0.toFun (F.f0.toFun x.val), _⟩ = Quot.mk _ x
      congr 1
      exact Subtype.ext (hgf0 x.val)
    · refine Quot.ind (fun y => ?_)
      change Quot.mk _ ⟨F.f0.toFun (G.f0.toFun y.val), _⟩ = Quot.mk _ y
      congr 1
      exact Subtype.ext (hfg0 y.val)
  · refine ⟨eInfMap F, eInfMap G, ?_, ?_⟩
    · refine Quot.ind (fun x => ?_)
      change Quot.mk _ ⟨filteredTotal G (filteredTotal F x.val), _⟩ = Quot.mk _ x
      congr 1
      exact Subtype.ext (hgft x.val)
    · refine Quot.ind (fun y => ?_)
      change Quot.mk _ ⟨filteredTotal F (filteredTotal G y.val), _⟩ = Quot.mk _ y
      congr 1
      exact Subtype.ext (hfgt y.val)

-- Part 3: Explicit 4-dimensional F_2 multicomplexes with d_0 ≠ 0 separating E_2 from (E_1, E_∞)
private structure V4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool

private def v4Zero : V4 := ⟨false, false, false, false⟩

private def v4Add (x y : V4) : V4 :=
  ⟨xor x.b0 y.b0, xor x.b1 y.b1, xor x.b2 y.b2, xor x.b3 y.b3⟩

private def F2V4 : F2Space where
  Carrier := V4
  zero := v4Zero
  add := v4Add
  add_assoc := fun a b c => by
    rcases a with ⟨a0, a1, a2, a3⟩
    rcases b with ⟨b0, b1, b2, b3⟩
    rcases c with ⟨c0, c1, c2, c3⟩
    simp only [v4Add, Bool.xor_assoc]
  add_comm := fun a b => by
    rcases a with ⟨a0, a1, a2, a3⟩
    rcases b with ⟨b0, b1, b2, b3⟩
    simp only [v4Add, Bool.xor_comm]
  zero_add := fun a => by
    rcases a with ⟨a0, a1, a2, a3⟩
    simp only [v4Add, v4Zero, Bool.false_xor]
  add_self := fun a => by
    rcases a with ⟨a0, a1, a2, a3⟩
    simp only [v4Add, v4Zero, Bool.xor_self]

private def d0Map : F2LinearMap F2V4 F2V4 where
  toFun := fun x => ⟨false, false, false, x.b2⟩
  map_zero := rfl
  map_add := fun a b => by
    rcases a with ⟨a0, a1, a2, a3⟩
    rcases b with ⟨b0, b1, b2, b3⟩
    rfl

private def dShiftMap : F2LinearMap F2V4 F2V4 where
  toFun := fun x => ⟨false, x.b0, false, false⟩
  map_zero := rfl
  map_add := fun a b => by
    rcases a with ⟨a0, a1, a2, a3⟩
    rcases b with ⟨b0, b1, b2, b3⟩
    rfl

private def zeroMap : F2LinearMap F2V4 F2V4 where
  toFun := fun _ => v4Zero
  map_zero := rfl
  map_add := fun _ _ => rfl

private def mcX : Multicomplex where
  space := F2V4
  d0 := d0Map
  d1 := dShiftMap
  d2 := zeroMap
  d0_sq := fun _ => rfl
  d0_d1 := fun _ => rfl
  d0_d2_d1_sq := fun _ => rfl
  d1_d2 := fun _ => rfl
  d2_sq := fun _ => rfl

private def mcY : Multicomplex where
  space := F2V4
  d0 := d0Map
  d1 := zeroMap
  d2 := dShiftMap
  d0_sq := fun _ => rfl
  d0_d1 := fun _ => rfl
  d0_d2_d1_sq := fun _ => rfl
  d1_d2 := fun _ => rfl
  d2_sq := fun _ => rfl

private lemma totalDiff_mcX_eq_mcY (x : V4) :
    totalDiffFun mcX x = totalDiffFun mcY x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  cases x0 <;> cases x2 <;> rfl

private lemma e2_mcX_subsingleton (p q : E2Page mcX) : p = q := by
  induction p using Quot.ind with
  | _ a =>
  induction q using Quot.ind with
  | _ b =>
  apply Quot.sound
  rcases a with ⟨⟨a0, a1, a2, a3⟩, ha_ker, ⟨ya, hya⟩⟩
  rcases b with ⟨⟨b0, b1, b2, b3⟩, hb_ker, ⟨yb, hyb⟩⟩
  have ha2 : a2 = false := by
    have := congrArg V4.b3 ha_ker
    exact this
  have hb2 : b2 = false := by
    have := congrArg V4.b3 hb_ker
    exact this
  have ha0 : a0 = false := by
    have := congrArg V4.b1 hya
    exact this.symm
  have hb0 : b0 = false := by
    have := congrArg V4.b1 hyb
    exact this.symm
  subst ha2; subst hb2; subst ha0; subst hb0
  refine ⟨⟨xor a1 b1, false, false, false⟩, ⟨false, false, xor a3 b3, false⟩, rfl, ?_⟩
  change v4Add ⟨false, false, false, xor a3 b3⟩ ⟨false, xor a1 b1, false, false⟩ =
    v4Add ⟨false, a1, false, a3⟩ ⟨false, b1, false, b3⟩
  cases a1 <;> cases b1 <;> cases a3 <;> cases b3 <;> rfl

private def mcYBit0 : E2Page mcY → Bool :=
  Quot.lift (fun a => a.val.b0) (by
    intro a b hab
    rcases hab with ⟨u, v, _, huv⟩
    have hb0 : false = xor a.val.b0 b.val.b0 := congrArg V4.b0 huv
    cases ha : a.val.b0 with
    | false =>
      cases hb : b.val.b0 with
      | false => rfl
      | true => rw [ha, hb] at hb0; cases hb0
    | true =>
      cases hb : b.val.b0 with
      | false => rw [ha, hb] at hb0; cases hb0
      | true => rfl)

private lemma e2_mcY_nontrivial :
    ∃ p q : E2Page mcY, p ≠ q := by
  let p : E2Page mcY := Quot.mk _ ⟨v4Zero, rfl, ⟨v4Zero, rfl⟩⟩
  let q : E2Page mcY := Quot.mk _ ⟨⟨true, false, false, false⟩, rfl, ⟨v4Zero, rfl⟩⟩
  refine ⟨p, q, ?_⟩
  intro heq
  have h := congrArg mcYBit0 heq
  cases h

private lemma strict_strength_E2 :
    ∃ X Y : Multicomplex,
      (∃ x, X.d0.toFun x ≠ X.space.zero) ∧
      (∃ y, Y.d0.toFun y ≠ Y.space.zero) ∧
      TypeBijection (E1Page X) (E1Page Y) ∧
      TypeBijection (EInfPage X) (EInfPage Y) ∧
      ¬ TypeBijection (E2Page X) (E2Page Y) ∧
      ¬ FilteredIso X Y := by
  refine ⟨mcX, mcY, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨false, false, true, false⟩, ?_⟩
    intro h
    have := congrArg V4.b3 h
    cases this
  · refine ⟨⟨false, false, true, false⟩, ?_⟩
    intro h
    have := congrArg V4.b3 h
    cases this
  · exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  · let fwd : EInfPage mcX → EInfPage mcY :=
      Quot.lift
        (fun a => Quot.mk _ ⟨a.val, (totalDiff_mcX_eq_mcY a.val).symm.trans a.property⟩)
        (by
          intro a b hab
          rcases hab with ⟨y, hy⟩
          apply Quot.sound
          exact ⟨y, (totalDiff_mcX_eq_mcY y).symm.trans hy⟩)
    let bwd : EInfPage mcY → EInfPage mcX :=
      Quot.lift
        (fun a => Quot.mk _ ⟨a.val, (totalDiff_mcX_eq_mcY a.val).trans a.property⟩)
        (by
          intro a b hab
          rcases hab with ⟨y, hy⟩
          apply Quot.sound
          exact ⟨y, (totalDiff_mcX_eq_mcY y).trans hy⟩)
    refine ⟨fwd, bwd, ?_, ?_⟩
    · exact Quot.ind (fun _ => rfl)
    · exact Quot.ind (fun _ => rfl)
  · intro hbij
    rcases hbij with ⟨fwd, bwd, _, hfb⟩
    rcases e2_mcY_nontrivial with ⟨p, q, hpq⟩
    have hbpq : bwd p = bwd q := e2_mcX_subsingleton (bwd p) (bwd q)
    have : p = q := by
      calc
        p = fwd (bwd p) := (hfb p).symm
        _ = fwd (bwd q) := by rw [hbpq]
        _ = q := hfb q
    exact hpq this
  · intro hiso
    have hbij := (filteredIso_invariance mcX mcY hiso).2.1
    rcases hbij with ⟨fwd, bwd, _, hfb⟩
    rcases e2_mcY_nontrivial with ⟨p, q, hpq⟩
    have hbpq : bwd p = bwd q := e2_mcX_subsingleton (bwd p) (bwd q)
    have : p = q := by
      calc
        p = fwd (bwd p) := (hfb p).symm
        _ = fwd (bwd q) := by rw [hbpq]
        _ = q := hfb q
    exact hpq this

end OMA.P_mo_507226

theorem OMA.solution : type_of% @OMA.S_mo_507226.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.P_mo_507226.multicomplex_spectral_basics
  · exact OMA.P_mo_507226.filteredIso_invariance
  · exact OMA.P_mo_507226.strict_strength_E2
