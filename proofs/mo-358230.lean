import OMAStatements.S_mo_358230

open OMA.S_mo_358230

namespace OMA.S_mo_358230.Proof

universe u

/-! ## Section 0: Abelian group, cochain, and quotient effectiveness helpers -/

private theorem int_add_right_cancel {a b c : Int} (h : a + c = b + c) : a = b := by
  have h1 := congrArg (fun t => t - c) h
  rw [Int.add_sub_cancel, Int.add_sub_cancel] at h1
  exact h1

private theorem group_cast_zero (F : Int → AbGroup.{u}) {a b : Int} (h : a = b) :
    h ▸ (F a).zero = (F b).zero := by
  cases h
  rfl

private theorem ab_neg_zero (G : AbGroup.{u}) : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rw [G.add_zero] at h
  exact h

private theorem ab_sub_self (G : AbGroup.{u}) (x : G.carrier) : G.sub x x = G.zero := by
  unfold AbGroup.sub
  rw [G.add_comm, G.add_left_neg]

private theorem ab_sub_zero (G : AbGroup.{u}) (x : G.carrier) : G.sub x G.zero = x := by
  unfold AbGroup.sub
  rw [ab_neg_zero, G.add_zero]

private theorem ab_neg_neg (G : AbGroup.{u}) (x : G.carrier) : G.neg (G.neg x) = x := by
  have h1 : G.add (G.neg (G.neg x)) (G.neg x) = G.zero := G.add_left_neg (G.neg x)
  have h2 := congrArg (fun z => G.add z x) h1
  rw [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] at h2
  exact h2

private theorem ab_neg_add (G : AbGroup.{u}) (x y : G.carrier) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  have h1 : G.add (G.add (G.neg x) (G.neg y)) (G.add x y) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc (G.neg y) x y, G.add_comm (G.neg y) x,
        G.add_assoc x (G.neg y) y, G.add_left_neg, G.add_zero, G.add_left_neg]
  have h2 := congrArg (fun z => G.add z (G.neg (G.add x y))) h1
  rw [G.add_assoc, G.add_comm (G.add x y), G.add_left_neg, G.add_zero, G.zero_add] at h2
  exact h2.symm

private theorem ab_sub_symm (G : AbGroup.{u}) (x y : G.carrier) :
    G.sub y x = G.neg (G.sub x y) := by
  unfold AbGroup.sub
  rw [ab_neg_add, ab_neg_neg, G.add_comm]

private theorem ab_sub_trans (G : AbGroup.{u}) (x y z : G.carrier) :
    G.add (G.sub x y) (G.sub y z) = G.sub x z := by
  unfold AbGroup.sub
  rw [G.add_assoc, ← G.add_assoc (G.neg y) y (G.neg z), G.add_left_neg, G.zero_add]

private theorem ab_eq_of_sub_zero (G : AbGroup.{u}) {x y : G.carrier}
    (h : G.sub x y = G.zero) : x = y := by
  unfold AbGroup.sub at h
  have h1 := congrArg (fun z => G.add z y) h
  rw [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] at h1
  exact h1

private theorem ab_negPow_zero (G : AbGroup.{u}) (m : Int) : G.negPow m G.zero = G.zero := by
  unfold AbGroup.negPow
  split
  · rfl
  · exact ab_neg_zero G

private theorem cochain_d_neg (C : CochainComplex.{u}) (n : Int) (x : (C.group n).carrier) :
    C.d n ((C.group n).neg x) = (C.group (n + 1)).neg (C.d n x) := by
  have h1 : (C.group (n + 1)).add (C.d n ((C.group n).neg x)) (C.d n x) =
      (C.group (n + 1)).zero := by
    rw [← C.d_add, (C.group n).add_left_neg, C.d_zero]
  have h2 := congrArg (fun z => (C.group (n + 1)).add z ((C.group (n + 1)).neg (C.d n x))) h1
  rw [(C.group (n + 1)).add_assoc, (C.group (n + 1)).add_comm (C.d n x),
      (C.group (n + 1)).add_left_neg, (C.group (n + 1)).add_zero,
      (C.group (n + 1)).zero_add] at h2
  exact h2

private theorem cohomRel_refl (C : CochainComplex.{u}) (n : Int) (x : Cocycle C n) :
    CohomRel C n x x := by
  refine ⟨n - 1, Int.sub_add_cancel n 1, (C.group (n - 1)).zero, ?_⟩
  rw [C.d_zero, ab_sub_self]
  exact group_cast_zero C.group (Int.sub_add_cancel n 1)

private theorem cohomRel_symm (C : CochainComplex.{u}) (n : Int) {x y : Cocycle C n}
    (h : CohomRel C n x y) : CohomRel C n y x := by
  rcases h with ⟨m, hm, w, hw⟩
  refine ⟨m, hm, (C.group m).neg w, ?_⟩
  cases hm
  change C.d m ((C.group m).neg w) = (C.group (m + 1)).sub y.1 x.1
  change C.d m w = (C.group (m + 1)).sub x.1 y.1 at hw
  rw [cochain_d_neg, hw, ab_sub_symm, ab_neg_neg]

private theorem cohomRel_trans (C : CochainComplex.{u}) (n : Int) {x y z : Cocycle C n}
    (h1 : CohomRel C n x y) (h2 : CohomRel C n y z) : CohomRel C n x z := by
  rcases h1 with ⟨m1, hm1, w1, hw1⟩
  rcases h2 with ⟨m2, hm2, w2, hw2⟩
  cases hm1
  have hm : m2 = m1 := int_add_right_cancel hm2
  cases hm
  refine ⟨m1, rfl, (C.group m1).add w1 w2, ?_⟩
  change C.d m1 ((C.group m1).add w1 w2) = (C.group (m1 + 1)).sub x.1 z.1
  change C.d m1 w1 = (C.group (m1 + 1)).sub x.1 y.1 at hw1
  change C.d m1 w2 = (C.group (m1 + 1)).sub y.1 z.1 at hw2
  rw [C.d_add, hw1, hw2, ab_sub_trans]

private theorem cohom_exact (C : CochainComplex.{u}) (n : Int) {x y : Cocycle C n}
    (h : Quot.mk (CohomRel C n) x = Quot.mk (CohomRel C n) y) : CohomRel C n x y := by
  let P : Cohom C n → Prop :=
    Quot.lift (fun w => CohomRel C n x w) (fun w1 w2 h12 =>
      propext ⟨fun hx1 => cohomRel_trans C n hx1 h12,
               fun hx2 => cohomRel_trans C n hx2 (cohomRel_symm C n h12)⟩)
  have hx : P (Quot.mk (CohomRel C n) x) := cohomRel_refl C n x
  rw [h] at hx
  exact hx

private theorem truncQuotRel_refl (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) (X Y : C.Obj) (n : Int)
    (x : ((C.hom X Y).group n).carrier) : TruncQuotRel A C L X Y n x x := by
  unfold TruncQuotRel
  rw [ab_sub_self]
  exact TruncIdealSub.zero n

private theorem truncQuotRel_symm (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) (X Y : C.Obj) (n : Int)
    {x y : ((C.hom X Y).group n).carrier}
    (h : TruncQuotRel A C L X Y n x y) : TruncQuotRel A C L X Y n y x := by
  unfold TruncQuotRel at h ⊢
  rw [ab_sub_symm]
  exact TruncIdealSub.neg h

private theorem truncQuotRel_trans (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) (X Y : C.Obj) (n : Int)
    {x y z : ((C.hom X Y).group n).carrier}
    (h1 : TruncQuotRel A C L X Y n x y) (h2 : TruncQuotRel A C L X Y n y z) :
    TruncQuotRel A C L X Y n x z := by
  unfold TruncQuotRel at h1 h2 ⊢
  rw [← ab_sub_trans ((C.hom X Y).group n) x y z]
  exact TruncIdealSub.add h1 h2

private theorem truncQuot_exact (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) (X Y : C.Obj) (n : Int)
    {x y : ((C.hom X Y).group n).carrier}
    (h : Quot.mk (TruncQuotRel A C L X Y n) x = Quot.mk (TruncQuotRel A C L X Y n) y) :
    TruncIdealSub A C L X Y n (((C.hom X Y).group n).sub x y) := by
  let P : Quot (TruncQuotRel A C L X Y n) → Prop :=
    Quot.lift (fun w => TruncQuotRel A C L X Y n x w) (fun w1 w2 h12 =>
      propext ⟨fun hx1 => truncQuotRel_trans A C L X Y n hx1 h12,
               fun hx2 => truncQuotRel_trans A C L X Y n hx2 (truncQuotRel_symm A C L X Y n h12)⟩)
  have hx : P (Quot.mk (TruncQuotRel A C L X Y n) x) := truncQuotRel_refl A C L X Y n x
  rw [h] at hx
  exact hx

private theorem discreteH0_coboundary_zero (A : DGGerstenhaberAlg.{u}) (n : Int)
    {x : ((discreteH0 A).group n).carrier}
    (h : IsCoboundary (discreteH0 A).toCochainComplex n x) :
    x = ((discreteH0 A).group n).zero := by
  rcases h with ⟨m, hm, _, hw⟩
  cases hm
  exact hw.symm

private theorem int_add_one_eq_zero {m : Int} (h : m + 1 = 0) : m = Int.negSucc 0 := by
  have h1 : m + 1 = Int.negSucc 0 + 1 := h
  exact int_add_right_cancel h1

private theorem int_add_one_eq_negSucc {m : Int} {k : Nat} (h : m + 1 = Int.negSucc k) :
    m = Int.negSucc (k + 1) := by
  have h1 : m + 1 = Int.negSucc (k + 1) + 1 := h
  exact int_add_right_cancel h1

/-! ## Section 1: Part 1 (Canonical truncation zig-zag, uniqueness, strict section) -/

private theorem cohom_discreteH0_ne_zero (A : DGGerstenhaberAlg.{u}) (n : Int) (hn : n ≠ 0)
    (c : Cohom (discreteH0 A).toCochainComplex n) :
    c = Cohom.zero (discreteH0 A).toCochainComplex n := by
  induction c using Quot.ind with
  | _ z =>
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact absurd rfl hn
      | succ k' =>
        have hz : z = ⟨((discreteH0 A).group (Int.ofNat (k' + 1))).zero,
            (discreteH0 A).d_zero _⟩ := by
          apply Subtype.ext
          cases z.1
          rfl
        rw [hz]
        rfl
    | negSucc k' =>
      have hz : z = ⟨((discreteH0 A).group (Int.negSucc k')).zero,
          (discreteH0 A).d_zero _⟩ := by
        apply Subtype.ext
        cases z.1
        rfl
      rw [hz]
      rfl

private theorem cohom_tau_pos (A : DGGerstenhaberAlg.{u}) (k : Nat)
    (c : Cohom (tauLeZero A).toCochainComplex (Int.ofNat (k + 1))) :
    c = Cohom.zero (tauLeZero A).toCochainComplex (Int.ofNat (k + 1)) := by
  induction c using Quot.ind with
  | _ z =>
    have hz : z = ⟨((tauLeZero A).group (Int.ofNat (k + 1))).zero,
        (tauLeZero A).d_zero _⟩ := by
      apply Subtype.ext
      cases z.1
      rfl
    rw [hz]
    rfl

private theorem cohom_tauProj_zero_bij (A : DGGerstenhaberAlg.{u}) :
    Bijective ((tauProj A).toCochainMap.cohomMap 0) := by
  constructor
  · intro c1 c2 hEq
    induction c1 using Quot.ind with
    | _ z1 =>
      induction c2 using Quot.ind with
      | _ z2 =>
        have hrel := cohom_exact (discreteH0 A).toCochainComplex 0 hEq
        have hsub0 := discreteH0_coboundary_zero A 0 hrel
        have hq : (tauProj A).f 0 z1.1 = (tauProj A).f 0 z2.1 :=
          ab_eq_of_sub_zero ((discreteH0 A).group 0) hsub0
        have hrelA : CohomRel A.toCochainComplex 0 z1.1 z2.1 :=
          cohom_exact A.toCochainComplex 0 hq
        apply Quot.sound
        rcases hrelA with ⟨m, hm, w, hw⟩
        have hm' : m = Int.negSucc 0 := int_add_one_eq_zero hm
        cases hm'
        refine ⟨Int.negSucc 0, rfl, w, ?_⟩
        apply Subtype.ext
        exact hw
  · intro c
    induction c using Quot.ind with
    | _ y =>
      rcases y with ⟨q, hq⟩
      induction q using Quot.ind with
      | _ z =>
        refine ⟨Quot.mk (CohomRel (tauLeZero A).toCochainComplex 0) ⟨z, rfl⟩, ?_⟩
        rfl

private theorem part1_qiso_iff (A : DGGerstenhaberAlg.{u}) :
    IsQuasiIso (tauProj A).toCochainMap ↔ IsCohomCoconnective A.toCochainComplex := by
  constructor
  · intro hqiso n hn c
    cases n with
    | ofNat k => exact absurd hn (Int.not_lt.mpr (Int.natCast_nonneg k))
    | negSucc k =>
      induction c using Quot.ind with
      | _ z =>
        have hz_tau : IsCocycle (tauLeZero A).toCochainComplex (Int.negSucc k) z.1 := by
          cases k with
          | zero =>
            apply Subtype.ext
            exact z.2
          | succ k' => exact z.2
        let ctau : Cohom (tauLeZero A).toCochainComplex (Int.negSucc k) :=
          Quot.mk (CohomRel (tauLeZero A).toCochainComplex (Int.negSucc k)) ⟨z.1, hz_tau⟩
        have hne : Int.negSucc k ≠ 0 := by intro h; cases h
        have hmap : (tauProj A).toCochainMap.cohomMap (Int.negSucc k) ctau =
            (tauProj A).toCochainMap.cohomMap (Int.negSucc k)
              (Cohom.zero (tauLeZero A).toCochainComplex (Int.negSucc k)) := by
          exact (cohom_discreteH0_ne_zero A (Int.negSucc k) hne _).trans
            (cohom_discreteH0_ne_zero A (Int.negSucc k) hne _).symm
        have htau0 : ctau = Cohom.zero (tauLeZero A).toCochainComplex (Int.negSucc k) :=
          (hqiso (Int.negSucc k)).1 _ _ hmap
        have hrel := cohom_exact (tauLeZero A).toCochainComplex (Int.negSucc k) htau0
        apply Quot.sound
        rcases hrel with ⟨m, hm, w, hw⟩
        have hm' : m = Int.negSucc (k + 1) := int_add_one_eq_negSucc hm
        cases hm'
        refine ⟨Int.negSucc (k + 1), rfl, w, hw⟩
  · intro hcoconn n
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact cohom_tauProj_zero_bij A
      | succ k' =>
        have hne : Int.ofNat (k' + 1) ≠ 0 := by intro h; cases h
        constructor
        · intro x y _
          rw [cohom_tau_pos A k' x, cohom_tau_pos A k' y]
        · intro y
          refine ⟨Cohom.zero (tauLeZero A).toCochainComplex (Int.ofNat (k' + 1)), ?_⟩
          exact (cohom_discreteH0_ne_zero A (Int.ofNat (k' + 1)) hne _).trans
            (cohom_discreteH0_ne_zero A (Int.ofNat (k' + 1)) hne y).symm
    | negSucc k =>
      have hne : Int.negSucc k ≠ 0 := by intro h; cases h
      have hneg : Int.negSucc k < 0 := Int.negSucc_lt_zero k
      have htau_triv : ∀ c : Cohom (tauLeZero A).toCochainComplex (Int.negSucc k),
          c = Cohom.zero (tauLeZero A).toCochainComplex (Int.negSucc k) := by
        intro c
        induction c using Quot.ind with
        | _ z =>
          have hzA : IsCocycle A.toCochainComplex (Int.negSucc k) z.1 := by
            cases k with
            | zero => exact congrArg Subtype.val z.2
            | succ k' => exact z.2
          have hA0 : Quot.mk (CohomRel A.toCochainComplex (Int.negSucc k)) ⟨z.1, hzA⟩ =
              Cohom.zero A.toCochainComplex (Int.negSucc k) :=
            hcoconn (Int.negSucc k) hneg _
          have hrelA := cohom_exact A.toCochainComplex (Int.negSucc k) hA0
          apply Quot.sound
          rcases hrelA with ⟨m, hm, w, hw⟩
          have hm' : m = Int.negSucc (k + 1) := int_add_one_eq_negSucc hm
          cases hm'
          exact ⟨Int.negSucc (k + 1), rfl, w, hw⟩
      constructor
      · intro x y _
        rw [htau_triv x, htau_triv y]
      · intro y
        refine ⟨Cohom.zero (tauLeZero A).toCochainComplex (Int.negSucc k), ?_⟩
        exact (cohom_discreteH0_ne_zero A (Int.negSucc k) hne _).trans
          (cohom_discreteH0_ne_zero A (Int.negSucc k) hne y).symm

private theorem part1_unique (A : DGGerstenhaberAlg.{u})
    (φ : DGGerstenhaberHom (tauLeZero A) (discreteH0 A))
    (hH0 : ∀ c : Cohom (tauLeZero A).toCochainComplex 0,
      φ.toCochainMap.cohomMap 0 c = (tauProj A).toCochainMap.cohomMap 0 c)
    (n : Int) (x : ((tauLeZero A).group n).carrier) :
    φ.f n x = (tauProj A).f n x := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      have hEq := hH0 (Quot.mk (CohomRel (tauLeZero A).toCochainComplex 0) ⟨x, rfl⟩)
      have hrel := cohom_exact (discreteH0 A).toCochainComplex 0 hEq
      have hsub0 := discreteH0_coboundary_zero A 0 hrel
      exact ab_eq_of_sub_zero ((discreteH0 A).group 0) hsub0
    | succ _ =>
      cases φ.f _ x
      cases (tauProj A).f _ x
      rfl
  | negSucc _ =>
    cases φ.f _ x
    cases (tauProj A).f _ x
    rfl

private def strictSectionFn (A : DGGerstenhaberAlg.{u})
    (hstrict : IsStrictlyCoconnective A.toCochainComplex) :
    ∀ n : Int, ((discreteH0 A).group n).carrier → (A.group n).carrier
  | Int.ofNat 0, c =>
    Quot.lift (fun z : Cocycle A.toCochainComplex 0 => z.1)
      (fun z1 z2 hrel => by
        rcases hrel with ⟨m, hm, w, hw⟩
        have hm' : m = Int.negSucc 0 := int_add_one_eq_zero hm
        cases hm'
        have hw0 : w = (A.group (Int.negSucc 0)).zero :=
          hstrict (Int.negSucc 0) (Int.negSucc_lt_zero 0) w
        rw [hw0, A.d_zero] at hw
        exact ab_eq_of_sub_zero (A.group 0) hw.symm)
      c
  | n, _ => (A.group n).zero

private theorem part1_strict_section (A : DGGerstenhaberAlg.{u})
    (hstrict : IsStrictlyCoconnective A.toCochainComplex) :
    ∃ (ψ : DGGerstenhaberHom (discreteH0 A) A),
      ∀ (n : Int) (x : ((tauLeZero A).group n).carrier),
        ψ.f n ((tauProj A).f n x) = (tauIncl A).f n x := by
  have hzero : ∀ n : Int, strictSectionFn A hstrict n ((discreteH0 A).group n).zero =
      (A.group n).zero := by
    intro n
    cases n with
    | ofNat k => cases k <;> rfl
    | negSucc _ => rfl
  let ψ : DGGerstenhaberHom (discreteH0 A) A :=
    { f := strictSectionFn A hstrict
      map_zero := hzero
      map_add := fun n x y => by
        cases n with
        | ofNat k =>
          cases k with
          | zero =>
            induction x using Quot.ind with
            | _ z1 =>
              induction y using Quot.ind with
              | _ z2 => rfl
          | succ _ => exact ((A.group _).zero_add _).symm
        | negSucc _ => exact ((A.group _).zero_add _).symm
      map_d := fun n x => by
        cases n with
        | ofNat k =>
          cases k with
          | zero =>
            induction x using Quot.ind with
            | _ z => exact z.2.symm
          | succ _ => exact (hzero _).trans (A.d_zero _).symm
        | negSucc _ => exact (hzero _).trans (A.d_zero _).symm
      map_one := rfl
      map_mul := fun {p q} x y => by
        cases p with
        | ofNat kp =>
          cases kp with
          | zero =>
            cases q with
            | ofNat kq =>
              cases kq with
              | zero =>
                induction x using Quot.ind with
                | _ z1 =>
                  induction y using Quot.ind with
                  | _ z2 => rfl
              | succ _ => exact (hzero _).trans (A.mul_zero_right _).symm
            | negSucc _ => exact (hzero _).trans (A.mul_zero_right _).symm
          | succ _ => exact (hzero _).trans (A.mul_zero_left _).symm
        | negSucc _ => exact (hzero _).trans (A.mul_zero_left _).symm
      map_bracket := fun {p q} x y => by
        cases p with
        | ofNat kp =>
          cases kp with
          | zero =>
            cases q with
            | ofNat kq =>
              cases kq with
              | zero =>
                exact (hstrict (Int.negSucc 0) (Int.negSucc_lt_zero 0) _).symm
              | succ _ => exact (hzero _).trans (A.bracket_zero_right _).symm
            | negSucc _ => exact (hzero _).trans (A.bracket_zero_right _).symm
          | succ _ => exact (hzero _).trans (A.bracket_zero_left _).symm
        | negSucc _ => exact (hzero _).trans (A.bracket_zero_left _).symm }
  refine ⟨ψ, fun n x => ?_⟩
  cases n with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ _ => rfl
  | negSucc k =>
    exact (hstrict (Int.negSucc k) (Int.negSucc_lt_zero k) x).symm

/-! ## Section 2: Part 2 (Base-change quasi-equivalence and strict $H^0(A)$-linearity) -/

private theorem d_sub (C : CochainComplex.{u}) (n : Int) (x y : (C.group n).carrier) :
    C.d n ((C.group n).sub x y) = (C.group (n + 1)).sub (C.d n x) (C.d n y) := by
  unfold AbGroup.sub
  rw [C.d_add, cochain_d_neg]

private theorem part2_quasi_equiv (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C)
    (hacyc : HasAcyclicTruncIdeal A C L) :
    IsQuasiEquiv (quotProj A C L) := by
  refine ⟨⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩, fun X Y n => ?_⟩
  constructor
  · intro c1 c2 hEq
    induction c1 using Quot.ind with
    | _ z1 =>
      induction c2 using Quot.ind with
      | _ z2 =>
        have hrel := cohom_exact (quotHomComplex A C L X Y) n hEq
        rcases hrel with ⟨m, hm, q, hq⟩
        cases hm
        induction q using Quot.ind with
        | _ w =>
          change Quot.mk (TruncQuotRel A C L X Y (m + 1)) ((C.hom X Y).d m w) =
            Quot.mk (TruncQuotRel A C L X Y (m + 1)) (((C.hom X Y).group (m + 1)).sub z1.1 z2.1) at hq
          have huI : TruncIdealSub A C L X Y (m + 1)
              (((C.hom X Y).group (m + 1)).sub ((C.hom X Y).d m w)
                (((C.hom X Y).group (m + 1)).sub z1.1 z2.1)) :=
            truncQuot_exact A C L X Y (m + 1) hq
          have huZ : IsCocycle (C.hom X Y) (m + 1)
              (((C.hom X Y).group (m + 1)).sub ((C.hom X Y).d m w)
                (((C.hom X Y).group (m + 1)).sub z1.1 z2.1)) := by
            rw [IsCocycle, d_sub, (C.hom X Y).d_comp, d_sub, z1.2, z2.2,
                ab_sub_self, ab_sub_self]
          rcases hacyc X Y (m + 1) _ huI huZ with ⟨m', hm', v, _, hv⟩
          have hmm : m' = m := int_add_right_cancel hm'
          cases hmm
          change (C.hom X Y).d m v =
            ((C.hom X Y).group (m + 1)).sub ((C.hom X Y).d m w)
              (((C.hom X Y).group (m + 1)).sub z1.1 z2.1) at hv
          apply Quot.sound
          refine ⟨m, rfl, ((C.hom X Y).group m).sub w v, ?_⟩
          change (C.hom X Y).d m (((C.hom X Y).group m).sub w v) =
            ((C.hom X Y).group (m + 1)).sub z1.1 z2.1
          rw [d_sub, hv]
          let G := (C.hom X Y).group (m + 1)
          have hsub_cancel : G.sub ((C.hom X Y).d m w)
              (G.sub ((C.hom X Y).d m w) (G.sub z1.1 z2.1)) = G.sub z1.1 z2.1 := by
            unfold AbGroup.sub
            rw [ab_neg_add, ab_neg_neg, G.add_comm (G.neg ((C.hom X Y).d m w)),
                ← G.add_assoc, G.add_comm ((C.hom X Y).d m w), G.add_assoc,
                G.add_comm ((C.hom X Y).d m w), G.add_left_neg, G.add_zero]
          exact hsub_cancel
  · intro c
    induction c using Quot.ind with
    | _ q =>
      rcases q with ⟨q0, hq0⟩
      induction q0 using Quot.ind with
      | _ f =>
        let f0 : ((C.hom X Y).group n).carrier := f
        change Quot.mk (TruncQuotRel A C L X Y (n + 1)) ((C.hom X Y).d n f0) =
          Quot.mk (TruncQuotRel A C L X Y (n + 1)) ((C.hom X Y).group (n + 1)).zero at hq0
        have hdfI : TruncIdealSub A C L X Y (n + 1) ((C.hom X Y).d n f0) := by
          have h1 := truncQuot_exact A C L X Y (n + 1) hq0
          rw [ab_sub_zero] at h1
          exact h1
        have hdfZ : IsCocycle (C.hom X Y) (n + 1) ((C.hom X Y).d n f0) :=
          (C.hom X Y).d_comp n f0
        rcases hacyc X Y (n + 1) ((C.hom X Y).d n f0) hdfI hdfZ with ⟨m, hm, y, hyI, hy⟩
        have hmn : m = n := int_add_right_cancel hm
        cases hmn
        change (C.hom X Y).d n y = (C.hom X Y).d n f0 at hy
        let f' : ((C.hom X Y).group n).carrier := ((C.hom X Y).group n).sub f0 y
        have hf'Z : IsCocycle (C.hom X Y) n f' := by
          change (C.hom X Y).d n (((C.hom X Y).group n).sub f0 y) = ((C.hom X Y).group (n + 1)).zero
          rw [d_sub, hy, ab_sub_self]
        refine ⟨Quot.mk (CohomRel (C.hom X Y) n) ⟨f', hf'Z⟩, ?_⟩
        have hquot_eq : Quot.mk (TruncQuotRel A C L X Y n) f' =
            Quot.mk (TruncQuotRel A C L X Y n) f0 := by
          apply Quot.sound
          unfold TruncQuotRel
          let G := (C.hom X Y).group n
          have hsub : G.sub (G.sub f0 y) f0 = G.neg y := by
            unfold AbGroup.sub
            rw [G.add_comm f0 (G.neg y), G.add_assoc, G.add_comm f0 (G.neg f0),
                G.add_left_neg, G.add_zero]
          change TruncIdealSub A C L X Y n (G.sub (G.sub f0 y) f0)
          rw [hsub]
          exact TruncIdealSub.neg hyI
        have hcoc_eq : (⟨Quot.mk (TruncQuotRel A C L X Y n) f',
            by change ((quotProj A C L).map.f (n + 1) ((C.hom X Y).d n f')) = _; rw [hf'Z, (quotProj A C L).map.map_zero]; rfl⟩ :
            Cocycle (quotHomComplex A C L X Y) n) = ⟨Quot.mk (TruncQuotRel A C L X Y n) f0, hq0⟩ := by
          apply Subtype.ext
          exact hquot_eq
        exact congrArg (Quot.mk (CohomRel (quotHomComplex A C L X Y) n)) hcoc_eq

private theorem act_neg_right {B : DGGerstenhaberAlg.{u}} {C : DGCategory.{u}}
    (L : DGLinear B C) {X Y : C.Obj} {p q : Int}
    (b : (B.group p).carrier) (f : ((C.hom X Y).group q).carrier) :
    L.act b (((C.hom X Y).group q).neg f) = ((C.hom X Y).group (p + q)).neg (L.act b f) := by
  let G := (C.hom X Y).group (p + q)
  have hsum : G.add (L.act b (((C.hom X Y).group q).neg f)) (L.act b f) = G.zero := by
    rw [← L.act_add_right, ((C.hom X Y).group q).add_left_neg, L.act_zero_right]
  have h1 := congrArg (fun z => G.add z (G.neg (L.act b f))) hsum
  rw [G.add_assoc, G.add_comm (L.act b f), G.add_left_neg, G.add_zero, G.zero_add] at h1
  exact h1

private theorem act_neg_left {B : DGGerstenhaberAlg.{u}} {C : DGCategory.{u}}
    (L : DGLinear B C) {X Y : C.Obj} {p q : Int}
    (b : (B.group p).carrier) (f : ((C.hom X Y).group q).carrier) :
    L.act ((B.group p).neg b) f = ((C.hom X Y).group (p + q)).neg (L.act b f) := by
  let G := (C.hom X Y).group (p + q)
  have hsum : G.add (L.act ((B.group p).neg b) f) (L.act b f) = G.zero := by
    rw [← L.act_add_left, (B.group p).add_left_neg, L.act_zero_left]
  have h1 := congrArg (fun z => G.add z (G.neg (L.act b f))) hsum
  rw [G.add_assoc, G.add_comm (L.act b f), G.add_left_neg, G.add_zero, G.zero_add] at h1
  exact h1

private theorem truncIdeal_act (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) (X Y : C.Obj) {p q : Int}
    (b : ((tauLeZero A).group p).carrier) {f : ((C.hom X Y).group q).carrier}
    (hf : TruncIdealSub A C L X Y q f) :
    TruncIdealSub A C L X Y (p + q) (L.act b f) := by
  induction hf with
  | zero n =>
    rw [L.act_zero_right]
    exact TruncIdealSub.zero (p + n)
  | @gen p0 q0 b0 f0 hb0 =>
    rw [← L.mul_act]
    have hmul0 : (tauProj A).f (p + p0) ((tauLeZero A).mul b b0) =
        ((discreteH0 A).group (p + p0)).zero := by
      rw [(tauProj A).map_mul, hb0, (discreteH0 A).mul_zero_right]
    have hgen := TruncIdealSub.gen (A := A) (C := C) (L := L) (X := X) (Y := Y)
      ((tauLeZero A).mul b b0) f0 hmul0
    have hcast : ∀ {a1 a2 : Int} (h : a1 = a2) {u : ((C.hom X Y).group a1).carrier},
        TruncIdealSub A C L X Y a1 u → TruncIdealSub A C L X Y a2 (h ▸ u) := by
      intro _ _ h _ hu; cases h; exact hu
    exact hcast (Int.add_assoc p p0 q0) hgen
  | add _ _ ih1 ih2 =>
    rw [L.act_add_right]
    exact TruncIdealSub.add ih1 ih2
  | neg _ ih =>
    rw [act_neg_right]
    exact TruncIdealSub.neg ih

private def quotActFn (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) {X Y : C.Obj} :
    ∀ {p q : Int}, ((discreteH0 A).group p).carrier →
      (((quotBaseChange A C L).hom X Y).group q).carrier →
      (((quotBaseChange A C L).hom X Y).group (p + q)).carrier
  | Int.ofNat 0, q, a, g =>
    Quot.lift
      (fun (z : Cocycle A.toCochainComplex 0) =>
        Quot.lift
          (fun (f : ((C.hom X Y).group q).carrier) =>
            Quot.mk (TruncQuotRel A C L X Y (0 + q)) (L.act (p := 0) z f))
          (fun f1 f2 hf => Quot.sound (by
            unfold TruncQuotRel at hf ⊢
            let z' : ((tauLeZero A).group 0).carrier := z
            change TruncIdealSub A C L X Y (0 + q)
              (((C.hom X Y).group (0 + q)).add (L.act z' f1)
                (((C.hom X Y).group (0 + q)).neg (L.act z' f2)))
            rw [← act_neg_right, ← L.act_add_right]
            exact truncIdeal_act A C L X Y z' hf)))
      (fun z1 z2 hz => by
        funext g'
        induction g' using Quot.ind with
        | _ f =>
          apply Quot.sound
          unfold TruncQuotRel
          let z1' : ((tauLeZero A).group 0).carrier := z1
          let z2' : ((tauLeZero A).group 0).carrier := z2
          change TruncIdealSub A C L X Y (0 + q)
            (((C.hom X Y).group (0 + q)).add (L.act z1' f)
              (((C.hom X Y).group (0 + q)).neg (L.act z2' f)))
          rw [← act_neg_left, ← L.act_add_left]
          have hproj0 : (tauProj A).f 0 (((tauLeZero A).group 0).sub z1 z2) =
              ((discreteH0 A).group 0).zero := by
            change Quot.mk (CohomRel A.toCochainComplex 0)
              ((cocycle0Group A.toCochainComplex).sub z1 z2) =
              Cohom.zero A.toCochainComplex 0
            apply Quot.sound
            rcases hz with ⟨m, hm, w, hw⟩
            have hm' : m = Int.negSucc 0 := int_add_one_eq_zero hm
            cases hm'
            refine ⟨Int.negSucc 0, rfl, w, ?_⟩
            change A.d (Int.negSucc 0) w = (A.group 0).sub ((A.group 0).sub z1.1 z2.1) (A.group 0).zero
            rw [ab_sub_zero]
            exact hw
          exact TruncIdealSub.gen (((tauLeZero A).group 0).sub z1 z2) f hproj0)
      a g
  | p, q, _, _ => (((quotBaseChange A C L).hom X Y).group (p + q)).zero

private theorem quot_cast_mk (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) {X Y : C.Obj} {n m : Int} (h : n = m)
    (x : ((C.hom X Y).group n).carrier) :
    h ▸ (Quot.mk (TruncQuotRel A C L X Y n) x : (((quotBaseChange A C L).hom X Y).group n).carrier) =
      Quot.mk (TruncQuotRel A C L X Y m) (h ▸ x) := by
  cases h
  rfl

private theorem quot_cast_zero (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) {X Y : C.Obj} {n m : Int} (h : n = m) :
    h ▸ (((quotBaseChange A C L).hom X Y).group n).zero =
      (((quotBaseChange A C L).hom X Y).group m).zero := by
  cases h
  rfl

private theorem quot_negPow_mk (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) {X Y : C.Obj} (n m : Int)
    (x : ((C.hom X Y).group n).carrier) :
    (((quotBaseChange A C L).hom X Y).group n).negPow m (Quot.mk (TruncQuotRel A C L X Y n) x) =
      Quot.mk (TruncQuotRel A C L X Y n) (((C.hom X Y).group n).negPow m x) := by
  unfold AbGroup.negPow
  cases (inferInstance : Decidable (m % 2 = 0)) with
  | isTrue hm => exact (if_pos hm).trans (congrArg (Quot.mk _) (if_pos hm)).symm
  | isFalse hm => exact (if_neg hm).trans (congrArg (Quot.mk _) (if_neg hm)).symm

private theorem quotActFn_zero_left (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) {X Y : C.Obj} {p q : Int}
    (g : (((quotBaseChange A C L).hom X Y).group q).carrier) :
    quotActFn A C L ((discreteH0 A).group p).zero g =
      (((quotBaseChange A C L).hom X Y).group (p + q)).zero := by
  cases p with
  | ofNat kp =>
    cases kp with
    | zero =>
      induction g using Quot.ind with
      | _ f => exact congrArg (Quot.mk _) (L.act_zero_left (p := 0) f)
    | succ _ => rfl
  | negSucc _ => rfl

private theorem dg_d_zero_rhs (D : DGCategory.{u}) {X Y : D.Obj} (p q : Int) :
    (D.hom X Y).d (p + q) ((D.hom X Y).group (p + q)).zero =
      ((D.hom X Y).group (p + q + 1)).add
        ((Int.add_right_comm p 1 q) ▸ ((D.hom X Y).group (p + 1 + q)).zero)
        (((D.hom X Y).group (p + q + 1)).negPow p
          ((Int.add_assoc p q 1).symm ▸ ((D.hom X Y).group (p + (q + 1))).zero)) := by
  rw [(D.hom X Y).d_zero, group_cast_zero (D.hom X Y).group (Int.add_right_comm p 1 q),
      group_cast_zero (D.hom X Y).group (Int.add_assoc p q 1).symm,
      ab_negPow_zero, ((D.hom X Y).group (p + q + 1)).zero_add]

private theorem dg_comp_zero_left_cast (D : DGCategory.{u}) {X Y Z : D.Obj} {p q r : Int}
    (f : ((D.hom X Y).group r).carrier) :
    (Int.add_assoc p q r) ▸ D.comp ((D.hom Y Z).group (p + q)).zero f =
      ((D.hom X Z).group (p + (q + r))).zero := by
  rw [D.comp_zero_left]
  exact group_cast_zero (D.hom X Z).group (Int.add_assoc p q r)

private theorem dg_comp_zero_right_cast (D : DGCategory.{u}) {X Y Z : D.Obj} {p q r : Int}
    (g : ((D.hom Y Z).group q).carrier) :
    (Int.add_left_comm q p r) ▸ D.comp g ((D.hom X Y).group (p + r)).zero =
      ((D.hom X Z).group (p + (q + r))).negPow (p * q) ((D.hom X Z).group (p + (q + r))).zero := by
  rw [D.comp_zero_right, ab_negPow_zero]
  exact group_cast_zero (D.hom X Z).group (Int.add_left_comm q p r)

private theorem part2_linear_action (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) :
    ∃ (L' : DGLinear (discreteH0 A) (quotBaseChange A C L)),
      ∀ {X Y : C.Obj} {p q : Int} (b : ((tauLeZero A).group p).carrier)
        (f : ((C.hom X Y).group q).carrier),
        (quotProj A C L).map.f (p + q) (L.act b f) =
          L'.act ((tauProj A).f p b) ((quotProj A C L).map.f q f) := by
  let L' : DGLinear (discreteH0 A) (quotBaseChange A C L) :=
    { act := quotActFn A C L
      act_zero_left := fun {X Y : C.Obj} {p q} g => by
        cases p with
        | ofNat kp =>
          cases kp with
          | zero =>
            induction g using Quot.ind with
            | _ f => exact congrArg (Quot.mk _) (L.act_zero_left (p := 0) f)
          | succ _ => rfl
        | negSucc _ => rfl
      act_zero_right := fun {X Y : C.Obj} {p q} a => by
        cases p with
        | ofNat kp =>
          cases kp with
          | zero =>
            induction a using Quot.ind with
            | _ z => exact congrArg (Quot.mk _) (L.act_zero_right (p := 0) z)
          | succ _ => rfl
        | negSucc _ => rfl
      act_add_left := fun {X Y : C.Obj} {p q} a1 a2 g => by
        cases p with
        | ofNat kp =>
          cases kp with
          | zero =>
            induction a1 using Quot.ind with
            | _ z1 =>
              induction a2 using Quot.ind with
              | _ z2 =>
                induction g using Quot.ind with
                | _ f => exact congrArg (Quot.mk _) (L.act_add_left (p := 0) z1 z2 f)
          | succ _ => exact ((((quotBaseChange A C L).hom X Y).group _).zero_add _).symm
        | negSucc _ => exact ((((quotBaseChange A C L).hom X Y).group _).zero_add _).symm
      act_add_right := fun {X Y : C.Obj} {p q} a g1 g2 => by
        cases p with
        | ofNat kp =>
          cases kp with
          | zero =>
            induction a using Quot.ind with
            | _ z =>
              induction g1 using Quot.ind with
              | _ f1 =>
                induction g2 using Quot.ind with
                | _ f2 => exact congrArg (Quot.mk _) (L.act_add_right (p := 0) z f1 f2)
          | succ _ => exact ((((quotBaseChange A C L).hom X Y).group _).zero_add _).symm
        | negSucc _ => exact ((((quotBaseChange A C L).hom X Y).group _).zero_add _).symm
      one_act := fun {X Y : C.Obj} {q} g => by
        induction g using Quot.ind with
        | _ f =>
          exact (quot_cast_mk A C L (Int.zero_add q) (L.act (tauLeZero A).one f)).trans
            (congrArg (Quot.mk _) (L.one_act f))
      mul_act := fun {X Y : C.Obj} {p q r} a1 a2 g => by
        cases p with
        | ofNat kp =>
          cases kp with
          | zero =>
            cases q with
            | ofNat kq =>
              cases kq with
              | zero =>
                induction a1 using Quot.ind with
                | _ z1 =>
                  induction a2 using Quot.ind with
                  | _ z2 =>
                    induction g using Quot.ind with
                    | _ f =>
                      exact (quot_cast_mk A C L (Int.add_assoc 0 0 r)
                        (L.act (p := 0 + 0) ((tauLeZero A).mul (p := 0) (q := 0) z1 z2) f)).trans
                        (congrArg (Quot.mk _) (L.mul_act (p := 0) (q := 0) z1 z2 f))
              | succ kq' =>
                induction a1 using Quot.ind with
                | _ z1 =>
                  exact (quot_cast_zero A C L (Int.add_assoc 0 (Int.ofNat (kq' + 1)) r)).trans
                    (congrArg (Quot.mk _) (L.act_zero_right (p := 0) (q := Int.ofNat (kq' + 1) + r) z1)).symm
            | negSucc kq' =>
              induction a1 using Quot.ind with
              | _ z1 =>
                exact (quot_cast_zero A C L (Int.add_assoc 0 (Int.negSucc kq') r)).trans
                  (congrArg (Quot.mk _) (L.act_zero_right (p := 0) (q := Int.negSucc kq' + r) z1)).symm
          | succ kp' =>
            exact (congrArg (fun t => (Int.add_assoc (Int.ofNat (kp' + 1)) q r) ▸ t)
              (quotActFn_zero_left A C L (p := Int.ofNat (kp' + 1) + q) g)).trans
              (quot_cast_zero A C L (Int.add_assoc (Int.ofNat (kp' + 1)) q r))
        | negSucc kp' =>
          exact (congrArg (fun t => (Int.add_assoc (Int.negSucc kp') q r) ▸ t)
            (quotActFn_zero_left A C L (p := Int.negSucc kp' + q) g)).trans
            (quot_cast_zero A C L (Int.add_assoc (Int.negSucc kp') q r))
      d_act := fun {X Y : C.Obj} {p q} a g => by
        cases p with
        | ofNat kp =>
          cases kp with
          | zero =>
            induction a using Quot.ind with
            | _ z =>
              induction g using Quot.ind with
              | _ f =>
                let z' : ((tauLeZero A).group 0).carrier := z
                have hczC := group_cast_zero (C.hom X Y).group (Int.add_right_comm (0 : Int) 1 q)
                have hdz : (tauLeZero A).d 0 z' = ((tauLeZero A).group (0 + 1)).zero := rfl
                have h1 : (C.hom X Y).d (0 + q) (L.act z' f) =
                    ((C.hom X Y).group (0 + q + 1)).negPow 0
                      ((Int.add_assoc 0 q 1).symm ▸ L.act z' ((C.hom X Y).d q f)) := by
                  have hda := L.d_act z' f
                  rw [hdz, L.act_zero_left, hczC, ((C.hom X Y).group (0 + q + 1)).zero_add] at hda
                  exact hda
                have h2 : Quot.mk (TruncQuotRel A C L X Y (0 + q + 1)) ((C.hom X Y).d (0 + q) (L.act z' f)) =
                    (((quotBaseChange A C L).hom X Y).group (0 + q + 1)).negPow 0
                      ((Int.add_assoc 0 q 1).symm ▸
                        (Quot.mk (TruncQuotRel A C L X Y (0 + (q + 1))) (L.act z' ((C.hom X Y).d q f)) :
                          (((quotBaseChange A C L).hom X Y).group (0 + (q + 1))).carrier)) :=
                  (congrArg (Quot.mk _) h1).trans
                    ((quot_negPow_mk A C L (0 + q + 1) 0 _).symm.trans
                      (congrArg ((((quotBaseChange A C L).hom X Y).group (0 + q + 1)).negPow 0)
                        (quot_cast_mk A C L (Int.add_assoc 0 q 1).symm _).symm))
                have h3 : (((quotBaseChange A C L).hom X Y).group (0 + q + 1)).add
                    ((Int.add_right_comm (0 : Int) 1 q) ▸
                      (((quotBaseChange A C L).hom X Y).group (0 + 1 + q)).zero)
                    ((((quotBaseChange A C L).hom X Y).group (0 + q + 1)).negPow 0
                      ((Int.add_assoc 0 q 1).symm ▸
                        (Quot.mk (TruncQuotRel A C L X Y (0 + (q + 1))) (L.act z' ((C.hom X Y).d q f)) :
                          (((quotBaseChange A C L).hom X Y).group (0 + (q + 1))).carrier))) =
                    (((quotBaseChange A C L).hom X Y).group (0 + q + 1)).negPow 0
                      ((Int.add_assoc 0 q 1).symm ▸
                        (Quot.mk (TruncQuotRel A C L X Y (0 + (q + 1))) (L.act z' ((C.hom X Y).d q f)) :
                          (((quotBaseChange A C L).hom X Y).group (0 + (q + 1))).carrier)) := by
                  rw [quot_cast_zero A C L (Int.add_right_comm (0 : Int) 1 q),
                      (((quotBaseChange A C L).hom X Y).group (0 + q + 1)).zero_add]
                exact h2.trans h3.symm
          | succ kp' => exact dg_d_zero_rhs (quotBaseChange A C L) (Int.ofNat (kp' + 1)) q
        | negSucc kp' =>
          exact (dg_d_zero_rhs (quotBaseChange A C L) (Int.negSucc kp') q).trans
            (congrArg (fun t => (((quotBaseChange A C L).hom X Y).group (Int.negSucc kp' + q + 1)).add
              ((Int.add_right_comm (Int.negSucc kp') 1 q) ▸ t) _)
              (quotActFn_zero_left A C L (p := Int.negSucc kp' + 1) g).symm)
      act_comp_left := fun {X Y Z : C.Obj} {p q r} a g f => by
        cases p with
        | ofNat kp =>
          cases kp with
          | zero =>
            induction a using Quot.ind with
            | _ z =>
              induction g using Quot.ind with
              | _ g0 =>
                induction f using Quot.ind with
                | _ f0 =>
                  exact (quot_cast_mk A C L (Int.add_assoc 0 q r) (C.comp (L.act (p := 0) z g0) f0)).trans
                    (congrArg (Quot.mk _) (L.act_comp_left (p := 0) z g0 f0))
          | succ kp' => exact dg_comp_zero_left_cast (quotBaseChange A C L) (p := Int.ofNat (kp' + 1)) f
        | negSucc kp' => exact dg_comp_zero_left_cast (quotBaseChange A C L) (p := Int.negSucc kp') f
      act_comp_right := fun {X Y Z : C.Obj} {p q r} a g f => by
        cases p with
        | ofNat kp =>
          cases kp with
          | zero =>
            induction a using Quot.ind with
            | _ z =>
              induction g using Quot.ind with
              | _ g0 =>
                induction f using Quot.ind with
                | _ f0 =>
                  exact (quot_cast_mk A C L (Int.add_left_comm q 0 r) (C.comp g0 (L.act (p := 0) z f0))).trans
                    ((congrArg (Quot.mk _) (L.act_comp_right (p := 0) z g0 f0)).trans
                      (quot_negPow_mk A C L (0 + (q + r)) (0 * q) _).symm)
          | succ kp' => exact dg_comp_zero_right_cast (quotBaseChange A C L) (p := Int.ofNat (kp' + 1)) g
        | negSucc kp' => exact dg_comp_zero_right_cast (quotBaseChange A C L) (p := Int.negSucc kp') g }
  refine ⟨L', fun {X Y p q} b f => ?_⟩
  cases p with
  | ofNat kp =>
    cases kp with
    | zero => rfl
    | succ kp' =>
      apply Quot.sound
      change TruncIdealSub A C L X Y (Int.ofNat (kp' + 1) + q)
        (((C.hom X Y).group (Int.ofNat (kp' + 1) + q)).sub (L.act b f)
          ((C.hom X Y).group (Int.ofNat (kp' + 1) + q)).zero)
      rw [ab_sub_zero]
      exact TruncIdealSub.gen b f rfl
  | negSucc kp' =>
    apply Quot.sound
    change TruncIdealSub A C L X Y (Int.negSucc kp' + q)
      (((C.hom X Y).group (Int.negSucc kp' + q)).sub (L.act b f)
        ((C.hom X Y).group (Int.negSucc kp' + q)).zero)
    rw [ab_sub_zero]
    exact TruncIdealSub.gen b f rfl

/-! ## Section 3: Part 3 (Positive and negative concrete witnesses) -/

private theorem posAlg_coconn : IsCohomCoconnective posAlg.toCochainComplex := by
  intro n hn c
  cases n with
  | ofNat k => exact absurd hn (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc k =>
    induction c using Quot.ind with
    | _ z =>
      cases k with
      | zero =>
        have hz0 : z.1 = (0 : Int) := congrArg Prod.snd z.2
        have hzEq : z = ⟨(posAlg.group (Int.negSucc 0)).zero, posAlg.d_zero _⟩ := by
          apply Subtype.ext
          exact hz0
        rw [hzEq]
        rfl
      | succ k' =>
        have hzEq : z = ⟨(posAlg.group (Int.negSucc (k' + 1))).zero, posAlg.d_zero _⟩ := by
          apply Subtype.ext
          cases z.1
          rfl
        rw [hzEq]
        rfl

private theorem posAlg_not_strict : ¬ IsStrictlyCoconnective posAlg.toCochainComplex := by
  intro h
  have h10 : (1 : Int) = (0 : Int) := h (Int.negSucc 0) (Int.negSucc_lt_zero 0) (1 : Int)
  exact absurd h10 (by decide)

private def InPosIdeal : ∀ n : Int, ((tauLeZero posAlg).group n).carrier → Prop
  | Int.ofNat 0, x => x.1.1 = (0 : Int)
  | _, _ => True

private theorem truncIdeal_pos_subset {n : Int}
    {x : (((oneObjDG (tauLeZero posAlg)).hom PUnit.unit PUnit.unit).group n).carrier}
    (hx : TruncIdealSub posAlg (oneObjDG (tauLeZero posAlg)) tauPosSelfLinear PUnit.unit PUnit.unit n x) :
    InPosIdeal n x := by
  induction hx with
  | zero n =>
    cases n with
    | ofNat k => cases k <;> trivial
    | negSucc _ => trivial
  | @gen p q b f hb =>
    cases p with
    | ofNat kp =>
      cases kp with
      | zero =>
        cases q with
        | ofNat kq =>
          cases kq with
          | zero =>
            have hrel := cohom_exact posAlg.toCochainComplex 0 hb
            rcases hrel with ⟨m, hm, w, hw⟩
            have hm' : m = Int.negSucc 0 := int_add_one_eq_zero hm
            cases hm'
            rw [ab_sub_zero (posAlg.group 0)] at hw
            have hb1 : b.1.1 = (0 : Int) := (congrArg Prod.fst hw).symm
            change b.1.1 * f.1.1 = 0
            rw [hb1, Int.zero_mul]
          | succ _ => trivial
        | negSucc _ => trivial
      | succ kp' =>
        have hzero : tauPosSelfLinear.act b f =
            ((tauLeZero posAlg).group (Int.ofNat (kp' + 1) + q)).zero := by
          have hb0 : b = ((tauLeZero posAlg).group (Int.ofNat (kp' + 1))).zero := by
            cases b; rfl
          rw [hb0]
          exact tauPosSelfLinear.act_zero_left f
        rw [hzero]
        generalize Int.ofNat (kp' + 1) + q = n'
        cases n' with
        | ofNat k => cases k <;> trivial
        | negSucc _ => trivial
    | negSucc kp' =>
      cases q with
      | ofNat kq =>
        cases kq with
        | zero => trivial
        | succ kq' =>
          have hzero : tauPosSelfLinear.act b f =
              ((tauLeZero posAlg).group (Int.negSucc kp' + Int.ofNat (kq' + 1))).zero := by
            have hf0 : f = (((oneObjDG (tauLeZero posAlg)).hom PUnit.unit PUnit.unit).group (Int.ofNat (kq' + 1))).zero := by
              cases f; rfl
            rw [hf0]
            exact tauPosSelfLinear.act_zero_right b
          rw [hzero]
          generalize Int.negSucc kp' + Int.ofNat (kq' + 1) = n'
          cases n' with
          | ofNat k => cases k <;> trivial
          | negSucc _ => trivial
      | negSucc _ => trivial
  | @add n x y _ _ ih1 ih2 =>
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        change x.1.1 + y.1.1 = 0
        change x.1.1 = 0 at ih1
        change y.1.1 = 0 at ih2
        rw [ih1, ih2]
        rfl
      | succ _ => trivial
    | negSucc _ => trivial
  | @neg n x _ ih =>
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        change -x.1.1 = 0
        change x.1.1 = 0 at ih
        rw [ih]
        rfl
      | succ _ => trivial
    | negSucc _ => trivial

private theorem posAlg_acyc :
    HasAcyclicTruncIdeal posAlg (oneObjDG (tauLeZero posAlg)) tauPosSelfLinear := by
  intro X Y n x hxI hxZ
  cases X
  cases Y
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      have hx1 : x.1.1 = (0 : Int) := truncIdeal_pos_subset hxI
      refine ⟨Int.negSucc 0, rfl, x.1.2, ?_, ?_⟩
      · have hact : tauPosSelfLinear.act (X := PUnit.unit) (Y := PUnit.unit)
            (p := Int.negSucc 0) (q := 0) x.1.2 (tauLeZero posAlg).one = x.1.2 := by
          exact Int.mul_one x.1.2
        have hgen := TruncIdealSub.gen (A := posAlg) (C := oneObjDG (tauLeZero posAlg))
          (L := tauPosSelfLinear) (X := PUnit.unit) (Y := PUnit.unit)
          (p := Int.negSucc 0) (q := 0) x.1.2 (tauLeZero posAlg).one rfl
        rw [hact] at hgen
        exact hgen
      · apply Subtype.ext
        apply Prod.ext
        · exact hx1.symm
        · rfl
    | succ k' =>
      refine ⟨Int.ofNat k', rfl, ((tauLeZero posAlg).group (Int.ofNat k')).zero,
        TruncIdealSub.zero _, ?_⟩
      cases x
      rfl
  | negSucc k =>
    cases k with
    | zero =>
      have hx0 : x = (0 : Int) := congrArg Prod.snd (congrArg Subtype.val hxZ)
      refine ⟨Int.negSucc 1, rfl, ((tauLeZero posAlg).group (Int.negSucc 1)).zero,
        TruncIdealSub.zero _, ?_⟩
      rw [hx0]
      rfl
    | succ k' =>
      refine ⟨Int.negSucc (k' + 2), rfl, ((tauLeZero posAlg).group (Int.negSucc (k' + 2))).zero,
        TruncIdealSub.zero _, ?_⟩
      cases x
      rfl

private theorem negAlg_not_coconn : ¬ IsCohomCoconnective negAlg.toCochainComplex := by
  intro h
  have h0 : Quot.mk (CohomRel negAlg.toCochainComplex (Int.negSucc 0)) ⟨(1 : Int), rfl⟩ =
      Cohom.zero negAlg.toCochainComplex (Int.negSucc 0) :=
    h (Int.negSucc 0) (Int.negSucc_lt_zero 0) _
  have hrel := cohom_exact negAlg.toCochainComplex (Int.negSucc 0) h0
  rcases hrel with ⟨m, hm, w, hw⟩
  have hm' : m = Int.negSucc 1 := int_add_one_eq_negSucc hm
  cases hm'
  rw [ab_sub_zero (negAlg.group (Int.negSucc 0))] at hw
  have h01 : (0 : Int) = (1 : Int) := hw
  exact absurd h01 (by decide)

end OMA.S_mo_358230.Proof

theorem OMA.solution : type_of% @OMA.S_mo_358230.main := by
  refine ⟨fun A => ?_, fun A C L hacyc => ?_, ?_⟩
  · exact ⟨OMA.S_mo_358230.Proof.part1_qiso_iff A,
      OMA.S_mo_358230.Proof.part1_unique A,
      OMA.S_mo_358230.Proof.part1_strict_section A⟩
  · exact ⟨OMA.S_mo_358230.Proof.part2_quasi_equiv A C L hacyc,
      OMA.S_mo_358230.Proof.part2_linear_action A C L⟩
  · exact ⟨OMA.S_mo_358230.Proof.posAlg_coconn,
      OMA.S_mo_358230.Proof.posAlg_not_strict,
      (OMA.S_mo_358230.Proof.part1_qiso_iff posAlg).mpr OMA.S_mo_358230.Proof.posAlg_coconn,
      OMA.S_mo_358230.Proof.posAlg_acyc,
      OMA.S_mo_358230.Proof.negAlg_not_coconn,
      fun hq => OMA.S_mo_358230.Proof.negAlg_not_coconn
        ((OMA.S_mo_358230.Proof.part1_qiso_iff negAlg).mp hq)⟩
