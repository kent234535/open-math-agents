import OMAStatements.S_mo_361408

open OMA.S_mo_361408

/-!
# Proof of `mo-361408` (*Computing `π₂` of 2-knot complements and spaces with aspherical splittings*)

Constructive, zero-`Classical.choice` proof (`[propext, Quot.sound]` only) of all pillars
in `OMA.S_mo_361408.main`.
-/

-- ============================================================================
-- Section 1: Basic R-module arithmetic and cokernel quotient characterization
-- ============================================================================

private theorem add_zero_mod {R : RingData} (M : RMod R) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem add_right_neg_mod {R : RingData} (M : RMod R) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem add_left_cancel_mod {R : RingData} (M : RMod R) {a b c : M.carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem neg_neg_mod {R : RingData} (M : RMod R) (x : M.carrier) :
    M.neg (M.neg x) = x := by
  apply add_left_cancel_mod M (a := M.neg x)
  rw [add_right_neg_mod, M.add_left_neg]

private theorem neg_zero_mod {R : RingData} (M : RMod R) :
    M.neg M.zero = M.zero := by
  apply add_left_cancel_mod M (a := M.zero)
  rw [add_right_neg_mod, M.zero_add]

private theorem neg_add_mod {R : RingData} (M : RMod R) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply add_left_cancel_mod M (a := M.add x y)
  rw [add_right_neg_mod, M.add_assoc x y (M.add (M.neg x) (M.neg y)),
    M.add_comm (M.neg x) (M.neg y), ← M.add_assoc y (M.neg y) (M.neg x),
    add_right_neg_mod, M.zero_add, add_right_neg_mod]

private theorem eq_of_sub_zero_mod {R : RingData} (M : RMod R) {x y : M.carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  apply add_left_cancel_mod M (a := M.neg y)
  rw [M.add_comm (M.neg y) x, h, M.add_left_neg]

private theorem hom_zero {R : RingData} {M N : RMod R} (f : RHom M N) :
    f.toFun M.zero = N.zero := by
  apply add_left_cancel_mod N (a := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, add_zero_mod]

private theorem hom_neg {R : RingData} {M N : RMod R} (f : RHom M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply add_left_cancel_mod N (a := f.toFun x)
  rw [← f.map_add, add_right_neg_mod, hom_zero, add_right_neg_mod]

private theorem cokerRel_refl {R : RingData} {M N : RMod R} (f : RHom M N) (y : N.carrier) :
    CokerRel f y y :=
  ⟨M.zero, by rw [add_right_neg_mod, hom_zero]⟩

private theorem cokerRel_symm {R : RingData} {M N : RMod R} {f : RHom M N} {y₁ y₂ : N.carrier}
    (h : CokerRel f y₁ y₂) : CokerRel f y₂ y₁ := by
  rcases h with ⟨x, hx⟩
  refine ⟨M.neg x, ?_⟩
  rw [hom_neg, ← hx, neg_add_mod, neg_neg_mod, N.add_comm]

private theorem cokerRel_trans {R : RingData} {M N : RMod R} {f : RHom M N}
    {y₁ y₂ y₃ : N.carrier} (h₁₂ : CokerRel f y₁ y₂) (h₂₃ : CokerRel f y₂ y₃) :
    CokerRel f y₁ y₃ := by
  rcases h₁₂ with ⟨x₁, hx₁⟩
  rcases h₂₃ with ⟨x₂, hx₂⟩
  refine ⟨M.add x₁ x₂, ?_⟩
  rw [f.map_add, ← hx₁, ← hx₂, N.add_assoc y₁ (N.neg y₂) (N.add y₂ (N.neg y₃)),
    ← N.add_assoc (N.neg y₂) y₂ (N.neg y₃), N.add_left_neg, N.zero_add]

private theorem coker_mk_eq_iff {R : RingData} {M N : RMod R} (f : RHom M N)
    (y₁ y₂ : N.carrier) :
    Quot.mk (CokerRel f) y₁ = Quot.mk (CokerRel f) y₂ ↔ CokerRel f y₁ y₂ := by
  constructor
  · intro heq
    let P : (cokerMod f).carrier → Prop :=
      Quot.lift (fun y => CokerRel f y₁ y) (by
        intro a b hab
        exact propext ⟨fun ha => cokerRel_trans ha hab,
          fun hb => cokerRel_trans hb (cokerRel_symm hab)⟩)
    have h1 : P (Quot.mk (CokerRel f) y₁) := cokerRel_refl f y₁
    rw [heq] at h1
    exact h1
  · intro h
    exact Quot.sound h

-- ============================================================================
-- Section 2: Pillar 1 — Universal-Cover Mayer-Vietoris SES, Lomonaco 7.1 & 7.4
-- ============================================================================

private theorem mv_short_exact {R : RingData} (D : MayerVietorisCoverData R) :
    IsShortExact (mvCokerToPi2 D) (mvPi2ToKer D) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of coker(α₂) → π₂(X)
    intro q₁ q₂ hq
    induction q₁ using Quot.ind with
    | _ y₁ =>
      induction q₂ using Quot.ind with
      | _ y₂ =>
        change D.j2.toFun y₁ = D.j2.toFun y₂ at hq
        have hdiff : D.j2.toFun ((directSum D.H2A D.H2B).add y₁
            ((directSum D.H2A D.H2B).neg y₂)) = D.pi2X.zero := by
          rw [D.j2.map_add, hom_neg, hq, add_right_neg_mod]
        rcases (D.exact_H2AB _).mp hdiff with ⟨x, hx⟩
        exact Quot.sound ⟨x, hx.symm⟩
  · -- Surjectivity of π₂(X) → ker(ψ₁)
    rintro ⟨z, hz⟩
    rcases (D.exact_H1C z).mp hz with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  · -- Exactness at π₂(X)
    intro y
    constructor
    · intro hpi
      have hb : D.bdry.toFun y = D.H1C.zero := congrArg Subtype.val hpi
      rcases (D.exact_pi2 y).mp hb with ⟨v, hv⟩
      exact ⟨Quot.mk (CokerRel D.alpha2) v, hv⟩
    · rintro ⟨q, rfl⟩
      induction q using Quot.ind with
      | _ v =>
        apply Subtype.ext
        exact (D.exact_pi2 (D.j2.toFun v)).mpr ⟨v, rfl⟩

private theorem pillar1_lomonaco (R : RingData) (D : MayerVietorisCoverData R) :
    IsShortExact (mvCokerToPi2 D) (mvPi2ToKer D) ∧
    ((IsTrivialMod D.H2A ∧ IsTrivialMod D.H2B) → IsRBijective (mvPi2ToKer D)) ∧
    (IsRBijective (mvPi2ToKer D) ↔ IsZeroRHom D.j2) ∧
    (IsZeroRHom D.j2 ↔ IsRSurjective D.alpha2) ∧
    (IsRSurjective D.alpha2 ↔ IsTrivialMod (cokerMod D.alpha2)) := by
  have hses := mv_short_exact D
  have hbij_j2 : IsRBijective (mvPi2ToKer D) ↔ IsZeroRHom D.j2 := by
    constructor
    · rintro ⟨hinj, _⟩ v
      apply hinj
      have h1 : (mvPi2ToKer D).toFun (D.j2.toFun v) = (kerMod D.psi1).zero := by
        apply Subtype.ext
        exact (D.exact_pi2 (D.j2.toFun v)).mpr ⟨v, rfl⟩
      rw [h1, hom_zero]
    · intro hj0
      refine ⟨?_, hses.2.1⟩
      intro x₁ x₂ hx
      have hdiff : (mvPi2ToKer D).toFun (D.pi2X.add x₁ (D.pi2X.neg x₂)) =
          (kerMod D.psi1).zero := by
        rw [(mvPi2ToKer D).map_add, hom_neg, hx, add_right_neg_mod]
      have hb : D.bdry.toFun (D.pi2X.add x₁ (D.pi2X.neg x₂)) = D.H1C.zero :=
        congrArg Subtype.val hdiff
      rcases (D.exact_pi2 _).mp hb with ⟨v, hv⟩
      rw [hj0 v] at hv
      exact eq_of_sub_zero_mod D.pi2X hv.symm
  have hj2_surj : IsZeroRHom D.j2 ↔ IsRSurjective D.alpha2 := by
    constructor
    · intro hj0 v
      exact (D.exact_H2AB v).mp (hj0 v)
    · intro hsurj v
      exact (D.exact_H2AB v).mpr (hsurj v)
  have hsurj_coker : IsRSurjective D.alpha2 ↔ IsTrivialMod (cokerMod D.alpha2) := by
    constructor
    · intro hsurj q
      induction q using Quot.ind with
      | _ y =>
        rcases hsurj y with ⟨x, hx⟩
        exact Quot.sound ⟨x, by rw [neg_zero_mod, add_zero_mod, hx]⟩
    · intro htriv y
      have heq : Quot.mk (CokerRel D.alpha2) y =
          Quot.mk (CokerRel D.alpha2) (directSum D.H2A D.H2B).zero := htriv _
      rcases (coker_mk_eq_iff D.alpha2 y _).mp heq with ⟨x, hx⟩
      rw [neg_zero_mod, add_zero_mod] at hx
      exact ⟨x, hx.symm⟩
  have hasph : (IsTrivialMod D.H2A ∧ IsTrivialMod D.H2B) → IsRBijective (mvPi2ToKer D) := by
    rintro ⟨hA, hB⟩
    refine hbij_j2.mpr ?_
    intro v
    have hv0 : v = (directSum D.H2A D.H2B).zero := Prod.ext (hA v.1) (hB v.2)
    rw [hv0, hom_zero]
  exact ⟨hses, hasph, hbij_j2, hj2_surj, hsurj_coker⟩

-- ============================================================================
-- Section 3: Pillar 2 — 3-Piece Aspherical Splitting & Spectral Sequence
-- ============================================================================

private theorem chain_trivial_C2 (R : RingData) (C : ChainComplex3 R)
    (hC2 : IsTrivialMod C.C2) :
    IsTrivialMod (chainH2 C) ∧ IsRBijective (chainH1Proj C) := by
  constructor
  · intro x
    exact Subtype.ext (hC2 x.val)
  · constructor
    · intro x₁ x₂ hq
      rcases (coker_mk_eq_iff (chainD2Lift C) x₁ x₂).mp hq with ⟨c, hc⟩
      have hc0 : c = C.C2.zero := hC2 c
      rw [hc0, hom_zero] at hc
      exact eq_of_sub_zero_mod (kerMod C.d1) hc
    · intro q
      induction q using Quot.ind with
      | _ x => exact ⟨x, rfl⟩

private theorem three_piece_collapse (R : RingData) (T : ThreePieceAsphericalData R) :
    ((IsTrivialMod (chainH2 T.row0) ∨ IsRInjective T.d2) → IsRBijective T.filtIncl) ∧
    (IsTrivialMod (chainH1 T.row1) → IsRBijective T.filtProj) := by
  constructor
  · intro h
    have hker : IsTrivialMod (kerMod T.d2) := by
      rcases h with htriv | hinj
      · intro x
        exact Subtype.ext (htriv x.val)
      · intro x
        apply Subtype.ext
        apply hinj
        exact x.property.trans (hom_zero T.d2).symm
    refine ⟨T.filt_exact.1, ?_⟩
    intro y
    exact (T.filt_exact.2.2 y).mp (hker (T.filtProj.toFun y))
  · intro hH1
    refine ⟨?_, T.filt_exact.2.1⟩
    intro x₁ x₂ hx
    have hdiff : T.filtProj.toFun (T.pi2X.add x₁ (T.pi2X.neg x₂)) = (kerMod T.d2).zero := by
      rw [T.filtProj.map_add, hom_neg, hx, add_right_neg_mod]
    rcases (T.filt_exact.2.2 _).mp hdiff with ⟨u, hu⟩
    rw [hH1 u, hom_zero] at hu
    exact eq_of_sub_zero_mod T.pi2X hu.symm

-- ============================================================================
-- Section 4: Pillar 3 — Concrete Non-Degenerate Benchmarks over ℤ
-- ============================================================================

private def intMod : RMod intRing where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul

private def zeroMod (R : RingData) : RMod R where
  carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  smul _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

private def zeroHom {R : RingData} (M N : RMod R) : RHom M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add N.zero).symm
  map_smul r _ := by
    apply add_left_cancel_mod N (a := N.smul r N.zero)
    rw [← N.smul_add, N.zero_add, add_zero_mod]

private def idHom {R : RingData} (M : RMod R) : RHom M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

private theorem intMod_nontrivial : ¬ IsTrivialMod intMod := by
  intro h
  have h1 : (1 : Int) = (0 : Int) := h (1 : Int)
  cases h1

/-- Benchmark A: Aspherical 2-piece splitting (`S² = D²₊ ∪_{S¹} D²₋`), `π₂ = ℤ ≅ ker(ψ₁)`. -/
private def benchAspherical2Piece : MayerVietorisCoverData intRing where
  H2C := zeroMod intRing
  H2A := zeroMod intRing
  H2B := zeroMod intRing
  pi2X := intMod
  H1C := intMod
  H1A := zeroMod intRing
  H1B := zeroMod intRing
  alpha2 := zeroHom (zeroMod intRing) (directSum (zeroMod intRing) (zeroMod intRing))
  j2 := zeroHom (directSum (zeroMod intRing) (zeroMod intRing)) intMod
  bdry := idHom intMod
  psi1 := zeroHom intMod (directSum (zeroMod intRing) (zeroMod intRing))
  exact_H2AB _ := ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩
  exact_pi2 _ := ⟨fun hy => ⟨(PUnit.unit, PUnit.unit), hy.symm⟩, fun ⟨_, hx⟩ => hx.symm⟩
  exact_H1C y := ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩

/-- Benchmark B: Non-aspherical 2-piece gap (`A = S²` non-aspherical, `ker(ψ₁) = 0`, `π₂ = ℤ`). -/
private def benchNonAsphericalGap : MayerVietorisCoverData intRing where
  H2C := zeroMod intRing
  H2A := intMod
  H2B := zeroMod intRing
  pi2X := intMod
  H1C := zeroMod intRing
  H1A := zeroMod intRing
  H1B := zeroMod intRing
  alpha2 := zeroHom (zeroMod intRing) (directSum intMod (zeroMod intRing))
  j2 :=
    { toFun := fun p => p.1
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  bdry := zeroHom intMod (zeroMod intRing)
  psi1 := zeroHom (zeroMod intRing) (directSum (zeroMod intRing) (zeroMod intRing))
  exact_H2AB _ :=
    ⟨fun hp => ⟨PUnit.unit, Prod.ext hp.symm rfl⟩,
     fun ⟨_, hx⟩ => (congrArg Prod.fst hx).symm⟩
  exact_pi2 y := ⟨fun _ => ⟨(y, PUnit.unit), rfl⟩, fun _ => rfl⟩
  exact_H1C _ := ⟨fun _ => ⟨(0 : Int), rfl⟩, fun _ => rfl⟩

/-- Benchmark C: 3-piece aspherical splitting with `E²_{1,1} = 0` and `E²_{2,0} = ℤ ≅ π₂`. -/
private def benchRow0 : ChainComplex3 intRing where
  C2 := intMod
  C1 := zeroMod intRing
  C0 := zeroMod intRing
  d2 := zeroHom intMod (zeroMod intRing)
  d1 := zeroHom (zeroMod intRing) (zeroMod intRing)
  dd_zero _ := rfl

private def benchRow1 : ChainComplex3 intRing where
  C2 := zeroMod intRing
  C1 := zeroMod intRing
  C0 := zeroMod intRing
  d2 := zeroHom (zeroMod intRing) (zeroMod intRing)
  d1 := zeroHom (zeroMod intRing) (zeroMod intRing)
  dd_zero _ := rfl

private def bench3PieceD2 : RHom (chainH2 benchRow0) (chainH0 benchRow1) :=
  zeroHom (chainH2 benchRow0) (chainH0 benchRow1)

private def bench3Piece : ThreePieceAsphericalData intRing where
  row0 := benchRow0
  row1 := benchRow1
  pi2X := intMod
  d2 := bench3PieceD2
  filtIncl := zeroHom (chainH1 benchRow1) intMod
  filtProj :=
    { toFun := fun n => ⟨⟨n, rfl⟩, rfl⟩
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  filt_exact := by
    refine ⟨?_, ?_, ?_⟩
    · intro q₁ q₂ _
      induction q₁ using Quot.ind with
      | _ x₁ =>
        induction q₂ using Quot.ind with
        | _ x₂ =>
          have hx : x₁ = x₂ := Subtype.ext rfl
          rw [hx]
    · rintro ⟨⟨n, _⟩, _⟩
      exact ⟨n, rfl⟩
    · intro n
      constructor
      · intro hn
        have hn0 : n = (0 : Int) := congrArg (fun x => x.val.val) hn
        exact ⟨Quot.mk (CokerRel (chainD2Lift benchRow1)) ⟨PUnit.unit, rfl⟩, hn0.symm⟩
      · rintro ⟨_, rfl⟩
        rfl

private theorem pillar3_benchmarks :
    (∃ D : MayerVietorisCoverData intRing,
      IsTrivialMod D.H2A ∧ IsTrivialMod D.H2B ∧
      ¬ IsTrivialMod D.pi2X ∧ IsRBijective (mvPi2ToKer D)) ∧
    (∃ D : MayerVietorisCoverData intRing,
      IsTrivialMod (kerMod D.psi1) ∧ ¬ IsTrivialMod D.pi2X ∧
      ¬ IsRBijective (mvPi2ToKer D)) ∧
    (∃ T : ThreePieceAsphericalData intRing,
      IsTrivialMod (chainH1 T.row1) ∧ ¬ IsTrivialMod (chainH2 T.row0) ∧
      ¬ IsTrivialMod T.pi2X ∧ IsRBijective T.filtProj) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨benchAspherical2Piece, fun _ => rfl, fun _ => rfl, intMod_nontrivial, ?_⟩
    exact (pillar1_lomonaco intRing benchAspherical2Piece).2.1 ⟨fun _ => rfl, fun _ => rfl⟩
  · refine ⟨benchNonAsphericalGap, fun x => Subtype.ext rfl, intMod_nontrivial, ?_⟩
    intro hbij
    have hj0 := (pillar1_lomonaco intRing benchNonAsphericalGap).2.2.1.mp hbij
    have h1 : (1 : Int) = (0 : Int) := hj0 ((1 : Int), PUnit.unit)
    cases h1
  · refine ⟨bench3Piece, ?_, ?_, intMod_nontrivial, ?_⟩
    · intro q
      induction q using Quot.ind with
      | _ x =>
        have hx : x = (kerMod benchRow1.d1).zero := Subtype.ext rfl
        rw [hx]
        rfl
    · intro htriv
      have h1 : (⟨(1 : Int), rfl⟩ : (chainH2 benchRow0).carrier) = (chainH2 benchRow0).zero :=
        htriv ⟨(1 : Int), rfl⟩
      have h10 : (1 : Int) = (0 : Int) := congrArg Subtype.val h1
      cases h10
    · exact (three_piece_collapse intRing bench3Piece).2 (fun q => by
        induction q using Quot.ind with
        | _ x =>
          have hx : x = (kerMod benchRow1.d1).zero := Subtype.ext rfl
          rw [hx]
          rfl)

-- ============================================================================
-- Section 5: Final assembly of OMA.solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_361408.main :=
  ⟨pillar1_lomonaco, ⟨chain_trivial_C2, three_piece_collapse⟩, pillar3_benchmarks⟩
