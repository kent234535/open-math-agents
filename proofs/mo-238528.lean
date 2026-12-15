import OMAStatements.S_mo_238528

/-!
# Proof of `mo-238528` (de Rham-Type Cohomology for Covariant Derivatives)

Purely constructive (`[propext, Quot.sound]`), 0 custom structures, single leaf import via
`OMAStatements.S_mo_238528`.
-/

namespace OMA.P_mo_238528

open OMA.S_mo_238528

/-! ### 1. Elementary `AddCommGroup` and `signAct` helpers -/

private lemma map_zero_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h : f (0 + 0) = f 0 + f 0 := hf 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun t => t + -f 0) h
  rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2.symm

private lemma map_neg_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  have h : f (-x) + f x = 0 := by
    rw [← hf (-x) x, neg_add_cancel, map_zero_of_add hf]
  have h2 := congrArg (fun t => t + -f x) h
  rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  exact h2

private lemma map_sub_of_add {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) (x y : A) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hf, map_neg_of_add hf]

private lemma neg_zero_g {G : Type} [AddCommGroup G] : -(0 : G) = 0 := by
  have h := neg_add_cancel (0 : G)
  rw [add_zero] at h
  exact h

private lemma neg_neg_g {G : Type} [AddCommGroup G] (x : G) : -(-x) = x := by
  have h : -(-x) + -x = 0 := neg_add_cancel (-x)
  have h2 := congrArg (fun t => t + x) h
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
  exact h2

private lemma neg_add_g {G : Type} [AddCommGroup G] (x y : G) : -(x + y) = -x + -y := by
  have h : (-x + -y) + (x + y) = 0 := by
    rw [add_assoc, ← add_assoc (-y) x y, add_comm (-y) x, add_assoc x (-y) y,
      neg_add_cancel, add_zero, neg_add_cancel]
  have h2 := congrArg (fun t => t + -(x + y)) h
  rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  exact h2.symm

private lemma eq_of_sub_eq_zero {G : Type} [AddCommGroup G] {x y : G} (h : x - y = 0) : x = y := by
  rw [sub_eq_add_neg] at h
  have h2 := congrArg (fun t => t + y) h
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
  exact h2

private lemma signAct_add {G : Type} [AddCommGroup G] (p : Nat) (x y : G) :
    signAct p (x + y) = signAct p x + signAct p y := by
  unfold signAct
  split
  · rfl
  · exact neg_add_g x y

private lemma signAct_neg {G : Type} [AddCommGroup G] (p : Nat) (x : G) :
    signAct p (-x) = -signAct p x := by
  unfold signAct
  split
  · rfl
  · rfl

private lemma signAct_succ {G : Type} [AddCommGroup G] (p : Nat) (x : G) :
    signAct (p + 1) x = -signAct p x := by
  unfold signAct
  by_cases hp : p % 2 = 0
  · have h1 : ¬((p + 1) % 2 = 0) := by omega
    simp only [hp, h1, ↓reduceIte]
  · have h1 : (p + 1) % 2 = 0 := by omega
    simp only [hp, h1, ↓reduceIte]
    exact (neg_neg_g x).symm

private lemma signAct_invol {G : Type} [AddCommGroup G] (p : Nat) (x : G) :
    signAct p (signAct p x) = x := by
  unfold signAct
  split
  · rfl
  · exact neg_neg_g x

private lemma signAct_map {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) (p : Nat) (x : A) :
    f (signAct p x) = signAct p (f x) := by
  unfold signAct
  split
  · rfl
  · exact map_neg_of_add hf x

/-! ### 2. Part (1): Curvature tensoriality, flatness, Bianchi identity, gauge invariance -/

private lemma part1
    (Ω E : Type) [AddCommGroup Ω] [AddCommGroup E]
    (d : Ω → Ω) (IsHomog : Nat → Ω → Prop) (act : Ω → E → E) (D : E → E)
    (hMod : IsGradedDGAModule d IsHomog act)
    (hCov : IsCovariantDerivative d IsHomog act D) :
    (∀ s t, curv D (s + t) = curv D s + curv D t) ∧
    (∀ p α s, IsHomog p α → curv D (act α s) = act α (curv D s)) ∧
    ((∀ s, D (D s) = 0) ↔ (∀ s, curv D s = 0)) ∧
    (∀ s, D (curv D s) = curv D (D s)) ∧
    (∀ g gInv, IsGaugeAuto act g gInv →
      IsCovariantDerivative d IsHomog act (gaugeConj g gInv D) ∧
      (∀ s, curv (gaugeConj g gInv D) s = gInv (curv D (g s))) ∧
      (∀ s, gaugeConj gInv g (gaugeConj g gInv D) s = D s)) := by
  rcases hMod with ⟨hd2, hdHomog, hact0⟩
  rcases hCov with ⟨hDadd, hDleib⟩
  refine ⟨?_, ?_, Iff.rfl, fun _ => rfl, ?_⟩
  · intro s t
    unfold curv
    rw [hDadd, hDadd]
  · intro p α s hα
    unfold curv
    rw [hDleib p α s hα, hDadd]
    rw [hDleib (p + 1) (d α) s (hdHomog p α hα), hd2 α, hact0 s, zero_add]
    rw [signAct_map hDadd p (act α (D s))]
    rw [hDleib p α (D s) hα, signAct_add, signAct_invol]
    rw [signAct_succ p (act (d α) (D s)), ← add_assoc, neg_add_cancel, zero_add]
  · intro g gInv hGauge
    rcases hGauge with ⟨hgAdd, hgInvAdd, hgInvg, hggInv, hgAct, hgInvAct⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro s t
      unfold gaugeConj
      rw [hgAdd, hDadd, hgInvAdd]
    · intro p α s hα
      unfold gaugeConj
      rw [hgAct α s, hDleib p α (g s) hα, hgInvAdd, hgInvAct (d α) (g s), hgInvg s]
      rw [signAct_map hgInvAdd p (act α (D (g s))), hgInvAct α (D (g s))]
    · intro s
      unfold curv gaugeConj
      rw [hggInv (D (g s))]
    · intro s
      unfold gaugeConj
      rw [hggInv s, hggInv (D s)]

/-! ### 3. Part (2): Genuine quotient cochain cohomology -/

private lemma part2
    (C : Nat → Type) [∀ p, AddCommGroup (C p)] (δ : ∀ p, C p → C (p + 1))
    (hC : IsCochainComplex C δ) :
    ∃ (hAdd : ∀ p, Cohom δ p → Cohom δ p → Cohom δ p)
      (hZero : ∀ p, Cohom δ p)
      (hNeg : ∀ p, Cohom δ p → Cohom δ p),
      (∀ p x y z, hAdd p (hAdd p x y) z = hAdd p x (hAdd p y z)) ∧
      (∀ p x y, hAdd p x y = hAdd p y x) ∧
      (∀ p x, hAdd p (hZero p) x = x ∧ hAdd p (hNeg p x) x = hZero p) ∧
      (∀ p (x : Cocycle δ p), cohomClass x = hZero p ↔ ∃ u : C p, x.1 = δ p u) ∧
      (∀ (C' : Nat → Type) [∀ p, AddCommGroup (C' p)] (δ' : ∀ p, C' p → C' (p + 1)),
        IsCochainComplex C' δ' →
        ∀ (f g : ∀ p, C p → C' p),
          IsCochainMap δ δ' f → IsCochainMap δ δ' g →
          ∃ (Hf Hg : ∀ p, Cohom δ p → Cohom δ' p),
            (∀ p (x : Cocycle δ p) (hx : δ' (p + 1) (f (p + 1) x.1) = 0),
              Hf p (cohomClass x) = cohomClass ⟨f (p + 1) x.1, hx⟩) ∧
            (∀ p (x : Cocycle δ p) (hx : δ' (p + 1) (g (p + 1) x.1) = 0),
              Hg p (cohomClass x) = cohomClass ⟨g (p + 1) x.1, hx⟩) ∧
            ((∃ h : ∀ p, C (p + 1) → C' p,
                ∀ p (x : C (p + 1)),
                  f (p + 1) x - g (p + 1) x = δ' p (h p x) + h (p + 1) (δ (p + 1) x)) →
              ∀ p q, Hf p q = Hg p q)) := by
  let cocZero : ∀ p, Cocycle δ p := fun p => ⟨0, map_zero_of_add (hC.1 (p + 1))⟩
  let cocAdd : ∀ p, Cocycle δ p → Cocycle δ p → Cocycle δ p := fun p x y =>
    ⟨x.1 + y.1, by rw [hC.1 (p + 1), x.2, y.2, add_zero]⟩
  let cocNeg : ∀ p, Cocycle δ p → Cocycle δ p := fun p x =>
    ⟨-x.1, by rw [map_neg_of_add (hC.1 (p + 1)), x.2, neg_zero_g]⟩
  let addRight : ∀ p, Cocycle δ p → Cohom δ p → Cohom δ p := fun p x =>
    Quot.lift (fun y => cohomClass (cocAdd p x y)) (by
      intro y1 y2 ⟨u, hu⟩
      apply Quot.sound
      refine ⟨u, ?_⟩
      change (x.1 + y1.1) - (x.1 + y2.1) = δ p u
      rw [sub_eq_add_neg, neg_add_g, add_comm (x.1) (y1.1), add_assoc (y1.1) (x.1),
        ← add_assoc (x.1) (-x.1), add_neg_cancel, zero_add, ← sub_eq_add_neg, hu])
  let hAdd : ∀ p, Cohom δ p → Cohom δ p → Cohom δ p := fun p =>
    Quot.lift (fun x => addRight p x) (by
      intro x1 x2 ⟨u, hu⟩
      funext q
      induction q using Quot.ind with
      | _ y =>
        apply Quot.sound
        refine ⟨u, ?_⟩
        change (x1.1 + y.1) - (x2.1 + y.1) = δ p u
        rw [sub_eq_add_neg, neg_add_g, add_assoc (x1.1) (y.1), ← add_assoc (y.1) (-x2.1),
          add_comm (y.1) (-x2.1), add_assoc (-x2.1) (y.1), add_neg_cancel, add_zero,
          ← sub_eq_add_neg, hu])
  let hZero : ∀ p, Cohom δ p := fun p => cohomClass (cocZero p)
  let hNeg : ∀ p, Cohom δ p → Cohom δ p := fun p =>
    Quot.lift (fun x => cohomClass (cocNeg p x)) (by
      intro x1 x2 ⟨u, hu⟩
      apply Quot.sound
      refine ⟨-u, ?_⟩
      change -x1.1 - -x2.1 = δ p (-u)
      rw [map_neg_of_add (hC.1 p), ← hu, sub_eq_add_neg, sub_eq_add_neg, neg_add_g])
  refine ⟨hAdd, hZero, hNeg, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q1 q2 q3
    induction q1 using Quot.ind with
    | _ x =>
      induction q2 using Quot.ind with
      | _ y =>
        induction q3 using Quot.ind with
        | _ z =>
          apply congrArg cohomClass
          apply Subtype.ext
          exact add_assoc x.1 y.1 z.1
  · intro p q1 q2
    induction q1 using Quot.ind with
    | _ x =>
      induction q2 using Quot.ind with
      | _ y =>
        apply congrArg cohomClass
        apply Subtype.ext
        exact add_comm x.1 y.1
  · intro p q
    constructor
    · induction q using Quot.ind with
      | _ x =>
        apply congrArg cohomClass
        apply Subtype.ext
        exact zero_add x.1
    · induction q using Quot.ind with
      | _ x =>
        apply congrArg cohomClass
        apply Subtype.ext
        exact neg_add_cancel x.1
  · intro p x
    constructor
    · intro hEq
      let isCob : Cohom δ p → Prop := Quot.lift (fun y : Cocycle δ p => ∃ u : C p, y.1 = δ p u) (by
        intro y1 y2 ⟨w, hw⟩
        apply propext
        constructor
        · rintro ⟨u, hu⟩
          refine ⟨u - w, ?_⟩
          rw [map_sub_of_add (hC.1 p), ← hu, ← hw, sub_eq_add_neg, sub_eq_add_neg, neg_add_g,
            neg_neg_g, add_comm (-y1.1) y2.1, ← add_assoc, add_comm y1.1 y2.1,
            add_assoc y2.1 y1.1 (-y1.1), add_neg_cancel, add_zero]
        · rintro ⟨u, hu⟩
          refine ⟨w + u, ?_⟩
          rw [hC.1 p, ← hw, ← hu, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero])
      have h0 : isCob (hZero p) := ⟨0, (map_zero_of_add (hC.1 p)).symm⟩
      have h1 : isCob (cohomClass x) = isCob (hZero p) := congrArg isCob hEq
      exact Eq.mp h1.symm h0
    · rintro ⟨u, hu⟩
      apply Quot.sound
      refine ⟨u, ?_⟩
      change x.1 - 0 = δ p u
      rw [sub_eq_add_neg, neg_zero_g, add_zero, hu]
  · intro C' _ δ' _ f g hf hg
    let mapCoc : ∀ (m : ∀ p, C p → C' p), IsCochainMap δ δ' m →
        ∀ p, Cocycle δ p → Cocycle δ' p := fun m hm p x =>
      ⟨m (p + 1) x.1, by rw [hm.2 (p + 1) x.1, x.2, map_zero_of_add (hm.1 (p + 1 + 1))]⟩
    let liftMap : ∀ (m : ∀ p, C p → C' p), IsCochainMap δ δ' m →
        ∀ p, Cohom δ p → Cohom δ' p := fun m hm p =>
      Quot.lift (fun x => cohomClass (mapCoc m hm p x)) (by
        intro x1 x2 ⟨u, hu⟩
        apply Quot.sound
        refine ⟨m p u, ?_⟩
        change m (p + 1) x1.1 - m (p + 1) x2.1 = δ' p (m p u)
        rw [← map_sub_of_add (hm.1 (p + 1)), hu, hm.2 p u])
    refine ⟨liftMap f hf, liftMap g hg, ?_, ?_, ?_⟩
    · intro p x hx
      apply congrArg cohomClass
      apply Subtype.ext
      rfl
    · intro p x hx
      apply congrArg cohomClass
      apply Subtype.ext
      rfl
    · rintro ⟨h, hh⟩ p q
      induction q using Quot.ind with
      | _ x =>
        apply Quot.sound
        have h0eq : (0 : C' (p + 1)) = δ' p (h p 0) + h (p + 1) 0 := by
          have h0 := hh p 0
          rw [map_zero_of_add (hf.1 (p + 1)), map_zero_of_add (hg.1 (p + 1)),
            sub_eq_add_neg, neg_zero_g, add_zero, map_zero_of_add (hC.1 (p + 1))] at h0
          exact h0
        have hh0 : h (p + 1) 0 = -δ' p (h p 0) := by
          have h1 := congrArg (fun t => -δ' p (h p 0) + t) h0eq
          rw [add_zero, ← add_assoc, neg_add_cancel, zero_add] at h1
          exact h1.symm
        refine ⟨h p x.1 - h p 0, ?_⟩
        change f (p + 1) x.1 - g (p + 1) x.1 = δ' p (h p x.1 - h p 0)
        rw [hh p x.1, x.2, hh0, map_sub_of_add (‹IsCochainComplex C' δ'›.1 p), sub_eq_add_neg]

/-! ### 4. Concrete `AddCommGroup` instances for explicit non-flat witnesses -/

local instance intAddCommGroup : AddCommGroup Int :=
  { add := Int.add
    add_assoc := Int.add_assoc
    zero := 0
    zero_add := Int.zero_add
    add_zero := Int.add_zero
    nsmul := @nsmulRec _ ⟨0⟩ ⟨Int.add⟩
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    neg := Int.neg
    zsmul := @zsmulRec _ ⟨0⟩ ⟨Int.add⟩ ⟨Int.neg⟩ (@nsmulRec _ ⟨0⟩ ⟨Int.add⟩)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := Int.add_left_neg
    add_comm := Int.add_comm }

local instance prodAddCommGroup (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    AddCommGroup (A × B) :=
  { add := fun x y => (x.1 + y.1, x.2 + y.2)
    add_assoc := fun x y z => Prod.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
    zero := (0, 0)
    zero_add := fun x => Prod.ext (zero_add x.1) (zero_add x.2)
    add_zero := fun x => Prod.ext (add_zero x.1) (add_zero x.2)
    nsmul := @nsmulRec _ ⟨(0, 0)⟩ ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    neg := fun x => (-x.1, -x.2)
    zsmul := @zsmulRec _ ⟨(0, 0)⟩ ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩
      ⟨fun x => (-x.1, -x.2)⟩ (@nsmulRec _ ⟨(0, 0)⟩ ⟨fun x y => (x.1 + y.1, x.2 + y.2)⟩)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := fun x => Prod.ext (neg_add_cancel x.1) (neg_add_cancel x.2)
    add_comm := fun x y => Prod.ext (add_comm x.1 y.1) (add_comm x.2 y.2) }

/-! ### 5. Part (3): Non-flat special case I (Holomorphic / Dolbeault splitting) -/

private lemma part3 :
    (∀ (E : Type) [AddCommGroup E] (D' D'' : E → E),
      (∀ s t, D' (s + t) = D' s + D' t) →
      (∀ s t, D'' (s + t) = D'' s + D'' t) →
      (∀ s, curv (fun x => D' x + D'' x) s =
        D' (D' s) + (D' (D'' s) + D'' (D' s)) + D'' (D'' s)) ∧
      ((∀ s, D'' (D'' s) = 0) → IsCochainComplex (fun _ => E) (fun _ => D''))) ∧
    (∃ (E : Type) (_ : AddCommGroup E) (D' D'' : E → E),
      (∀ s t, D' (s + t) = D' s + D' t) ∧
      (∀ s t, D'' (s + t) = D'' s + D'' t) ∧
      (∀ s, D' (D' s) = 0) ∧
      (∀ s, D'' (D'' s) = 0) ∧
      (∃ s : E, curv (fun x => D' x + D'' x) s ≠ 0) ∧
      (∃ x y : Cocycle (C := fun _ => E) (fun _ => D'') 0,
        cohomClass x ≠ cohomClass y)) := by
  constructor
  · intro E _ D' D'' hD' hD''
    constructor
    · intro s
      unfold curv
      dsimp only
      rw [hD', hD'', add_assoc (D' (D' s)), ← add_assoc (D' (D'' s)) (D'' (D' s)) (D'' (D'' s)),
        ← add_assoc (D' (D' s))]
    · intro h2
      exact ⟨fun _ s t => hD'' s t, fun _ s => h2 s⟩
  · -- Explicit bigraded witness E = (Int × Int) × (Int × Int) representing ((a00, a10), (a01, a11))
    let E : Type := (Int × Int) × (Int × Int)
    let D' : E → E := fun p => ((0, p.1.1), (0, p.2.1))
    let D'' : E → E := fun p => ((0, 0), (p.1.1, 0))
    refine ⟨E, prodAddCommGroup (Int × Int) (Int × Int), D', D'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s t; rfl
    · intro s t; rfl
    · intro s; rfl
    · intro s; rfl
    · refine ⟨((1, 0), (0, 0)), ?_⟩
      intro h
      have h11 := congrArg (fun p : E => p.2.2) h
      exact absurd h11 (by decide)
    · let x : Cocycle (C := fun _ => E) (fun _ => D'') 0 := ⟨((0, 1), (0, 0)), rfl⟩
      let y : Cocycle (C := fun _ => E) (fun _ => D'') 0 := ⟨((0, 0), (0, 0)), rfl⟩
      refine ⟨x, y, ?_⟩
      intro hEq
      let coord10 : Cohom (C := fun _ => E) (fun _ => D'') 0 → Int :=
        Quot.lift (fun c => c.1.1.2) (by
          intro c1 c2 ⟨u, hu⟩
          have h10 := congrArg (fun p : E => p.1.2) hu
          exact eq_of_sub_eq_zero h10)
      have hval := congrArg coord10 hEq
      exact absurd hval (by decide)

/-! ### 6. Part (4): Non-flat special case II (Projectively flat connections & End(E)) -/

private lemma part4 :
    (∀ (E : Type) [AddCommGroup E] (D Φ : E → E) (k : Nat),
      (∀ s t, D (s + t) = D s + D t) →
      (∀ s t, Φ (s + t) = Φ s + Φ t) →
      ∀ s, endoDeriv D (k + 1) (endoDeriv D k Φ) s = curv D (Φ s) - Φ (curv D s)) ∧
    (∀ (Ω E : Type) [AddCommGroup Ω] [AddCommGroup E]
      (act : Ω → E → E) (D Φ : E → E) (k : Nat),
      (∀ s t, D (s + t) = D s + D t) →
      (∀ s t, Φ (s + t) = Φ s + Φ t) →
      (∃ ω : Ω, ∀ s, curv D s = act ω s) →
      (∀ α s, Φ (act α s) = act α (Φ s)) →
      ∀ s, endoDeriv D (k + 1) (endoDeriv D k Φ) s = 0) ∧
    (∃ (Ω E : Type) (_ : AddCommGroup Ω) (_ : AddCommGroup E)
      (act : Ω → E → E) (D : E → E),
      (∀ s t, D (s + t) = D s + D t) ∧
      (∃ ω : Ω, ∀ s, curv D s = act ω s) ∧
      (∃ s : E, curv D s ≠ 0) ∧
      (∀ (Φ : E → E) (k : Nat),
        (∀ s t, Φ (s + t) = Φ s + Φ t) →
        (∀ α s, Φ (act α s) = act α (Φ s)) →
        ∀ s, endoDeriv D (k + 1) (endoDeriv D k Φ) s = 0)) := by
  have hComm : ∀ (E : Type) [AddCommGroup E] (D Φ : E → E) (k : Nat),
      (∀ s t, D (s + t) = D s + D t) →
      (∀ s t, Φ (s + t) = Φ s + Φ t) →
      ∀ s, endoDeriv D (k + 1) (endoDeriv D k Φ) s = curv D (Φ s) - Φ (curv D s) := by
    intro E _ D Φ k hD hΦ s
    unfold endoDeriv curv
    rw [map_sub_of_add hD, signAct_map hD k, signAct_succ k]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_neg_g]
    rw [signAct_add, signAct_neg, signAct_invol]
    rw [add_assoc (D (D (Φ s))), ← add_assoc (-signAct k (D (Φ (D s)))) (signAct k (D (Φ (D s)))),
      neg_add_cancel, zero_add, ← sub_eq_add_neg]
  have hProj : ∀ (Ω E : Type) [AddCommGroup Ω] [AddCommGroup E]
      (act : Ω → E → E) (D Φ : E → E) (k : Nat),
      (∀ s t, D (s + t) = D s + D t) →
      (∀ s t, Φ (s + t) = Φ s + Φ t) →
      (∃ ω : Ω, ∀ s, curv D s = act ω s) →
      (∀ α s, Φ (act α s) = act α (Φ s)) →
      ∀ s, endoDeriv D (k + 1) (endoDeriv D k Φ) s = 0 := by
    intro Ω E _ _ act D Φ k hD hΦ ⟨ω, hω⟩ hLin s
    rw [hComm E D Φ k hD hΦ s, hω (Φ s), hω s, hLin ω s, sub_eq_add_neg, add_neg_cancel]
  refine ⟨hComm, hProj, ?_⟩
  -- Explicit non-flat projectively flat witness on truncated polynomial module Z[t]/(t^3)
  let Ω : Type := Int × (Int × Int)
  let act : Ω → Ω → Ω := fun a v =>
    (a.1 * v.1, (a.1 * v.2.1 + a.2.1 * v.1, a.1 * v.2.2 + a.2.1 * v.2.1 + a.2.2 * v.1))
  let D : Ω → Ω := fun v => (0, (v.1, v.2.1))
  refine ⟨Ω, Ω, prodAddCommGroup Int (Int × Int), prodAddCommGroup Int (Int × Int), act, D,
    ?_, ?_, ?_, ?_⟩
  · intro s t; rfl
  · refine ⟨(0, (0, 1)), fun v => ?_⟩
    unfold curv
    change (0, (0, v.1)) = (0 * v.1, (0 * v.2.1 + 0 * v.1, 0 * v.2.2 + 0 * v.2.1 + 1 * v.1))
    simp only [Int.zero_mul, Int.one_mul, Int.zero_add]
  · refine ⟨(1, (0, 0)), ?_⟩
    intro h
    have h2 := congrArg (fun p : Ω => p.2.2) h
    exact absurd h2 (by decide)
  · intro Φ k hΦ hLin s
    exact hProj Ω Ω act D Φ k (fun _ _ => rfl) hΦ
      ⟨(0, (0, 1)), fun v => by
        unfold curv
        change (0, (0, v.1)) = (0 * v.1, (0 * v.2.1 + 0 * v.1, 0 * v.2.2 + 0 * v.2.1 + 1 * v.1))
        simp only [Int.zero_mul, Int.one_mul, Int.zero_add]⟩
      hLin s

/-! ### 7. Part (5): Common feature & universal kernel/quotient complexes -/

private lemma part5
    (E : Type) [AddCommGroup E] (D : E → E)
    (hD : ∀ s t, D (s + t) = D s + D t) :
    (∀ s, curv D s = 0 → curv D (D s) = 0) ∧
    (∀ (S : E → Prop), (∀ s, S s → S (D s)) →
      (∀ s, S s → D (D s) = 0) → (∀ s, S s → curv D s = 0 ∧ curv D (D s) = 0)) ∧
    (∃ (Dbar : CurvQuot D → CurvQuot D),
      (∀ s, Dbar (curvQuotMk D s) = curvQuotMk D (D s)) ∧
      (∀ q, Dbar (Dbar q) = curvQuotMk D 0)) ∧
    (∀ (G : Type) [AddCommGroup G] (f : E → G),
      (∀ s t, f (s + t) = f s + f t) →
      (∀ s, f (curv D s) = 0) →
      ∃ (fbar : CurvQuot D → G),
        (∀ s, fbar (curvQuotMk D s) = f s) ∧
        (∀ g : CurvQuot D → G, (∀ s, g (curvQuotMk D s) = f s) → ∀ q, g q = fbar q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    calc curv D (D s) = D (curv D s) := rfl
      _ = D 0 := by rw [hs]
      _ = 0 := map_zero_of_add hD
  · intro S hSD hS2 s hs
    exact ⟨hS2 s hs, hS2 (D s) (hSD s hs)⟩
  · let Dbar : CurvQuot D → CurvQuot D :=
      Quot.lift (fun s => curvQuotMk D (D s)) (by
        intro x y ⟨u, hu⟩
        apply Quot.sound
        refine ⟨D u, ?_⟩
        rw [← map_sub_of_add hD, hu]
        rfl)
    refine ⟨Dbar, fun _ => rfl, ?_⟩
    intro q
    induction q using Quot.ind with
    | _ s =>
      apply Quot.sound
      refine ⟨s, ?_⟩
      change curv D s - 0 = curv D s
      rw [sub_eq_add_neg, neg_zero_g, add_zero]
  · intro G _ f hf hfc
    let fbar : CurvQuot D → G :=
      Quot.lift f (by
        intro x y ⟨u, hu⟩
        apply eq_of_sub_eq_zero
        rw [← map_sub_of_add hf, hu, hfc u])
    refine ⟨fbar, fun _ => rfl, ?_⟩
    intro g hg q
    induction q using Quot.ind with
    | _ s => exact hg s

end OMA.P_mo_238528

theorem OMA.solution : type_of% @OMA.S_mo_238528.main :=
  ⟨OMA.P_mo_238528.part1,
   OMA.P_mo_238528.part2,
   OMA.P_mo_238528.part3,
   OMA.P_mo_238528.part4,
   OMA.P_mo_238528.part5⟩
