import OMAStatements.S_mo_309560

/-!
# Proof of MathOverflow 309560: What is the filtration in Leray's spectral sequence?

First-principles, pure-`Mathlib.Init` (`[propext, Classical.choice, Quot.sound]`) proof of all four parts of
the MathOverflow 309560 formalization.
-/

namespace OMA.P_mo_309560

open OMA.S_mo_309560

/-! ## Section 1: Abelian Group, Quotient, and Subquotient Infrastructure -/

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add]

private theorem ab_neg_eq (A : AbGrp) (a b : A.Carrier) (h : A.add a b = A.zero) :
    a = A.neg b := by
  have h2 := congrArg (fun t => A.add t (A.neg b)) h
  rw [A.zero_add, A.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero :=
  (ab_neg_eq A A.zero A.zero (A.zero_add A.zero)).symm

private theorem ab_neg_add_rev (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_eq
  rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
      A.add_assoc a (A.neg b) b, A.neg_add, ab_add_zero, A.neg_add]

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a := by
  symm
  apply ab_neg_eq
  exact ab_add_neg A a

private theorem ab_eq_of_sub_zero (A : AbGrp) (a b : A.Carrier)
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h2 := congrArg (fun t => A.add t b) h
  rw [A.zero_add, A.add_assoc, A.neg_add, ab_add_zero] at h2
  exact h2

private theorem ab_sub_swap (A : AbGrp) (a b : A.Carrier) :
    A.add b (A.neg a) = A.neg (A.add a (A.neg b)) := by
  rw [ab_neg_add_rev, ab_neg_neg, A.add_comm]

private theorem ab_add_sub_add (A : AbGrp) (a1 a2 b1 b2 : A.Carrier) :
    A.add (A.add a1 b1) (A.neg (A.add a2 b2)) =
    A.add (A.add a1 (A.neg a2)) (A.add b1 (A.neg b2)) := by
  rw [ab_neg_add_rev, A.add_assoc a1 b1, ← A.add_assoc b1 (A.neg a2),
      A.add_comm b1 (A.neg a2), A.add_assoc (A.neg a2) b1, ← A.add_assoc a1 (A.neg a2)]

private theorem ab_hom_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_neg_eq
  rw [← f.map_add, A.neg_add, f.map_zero]

private def quotRel (A : AbGrp) (H : Subgrp A) (a b : A.Carrier) : Prop :=
  H.mem (A.add a (A.neg b))

private theorem quotRel_refl (A : AbGrp) (H : Subgrp A) (a : A.Carrier) :
    quotRel A H a a := by
  unfold quotRel; rw [ab_add_neg]; exact H.zero_mem

private theorem quotRel_symm {A : AbGrp} {H : Subgrp A} {a b : A.Carrier}
    (h : quotRel A H a b) : quotRel A H b a := by
  unfold quotRel at h ⊢; rw [ab_sub_swap]; exact H.neg_mem h

private theorem quotRel_add {A : AbGrp} {H : Subgrp A} {a1 a2 b1 b2 : A.Carrier}
    (ha : quotRel A H a1 a2) (hb : quotRel A H b1 b2) :
    quotRel A H (A.add a1 b1) (A.add a2 b2) := by
  unfold quotRel at ha hb ⊢; rw [ab_add_sub_add]; exact H.add_mem ha hb

private theorem quotRel_neg {A : AbGrp} {H : Subgrp A} {a b : A.Carrier}
    (h : quotRel A H a b) : quotRel A H (A.neg a) (A.neg b) := by
  unfold quotRel at h ⊢; rw [← ab_neg_add_rev]; exact H.neg_mem h

private def quotAb (A : AbGrp) (H : Subgrp A) : AbGrp where
  Carrier := Quot (quotRel A H)
  zero := Quot.mk _ A.zero
  add := Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk _ (A.add a b))
      (fun _ _ h => Quot.sound (quotRel_add (quotRel_refl A H a) h)))
    (fun _ _ h => funext fun q => by
      induction q using Quot.ind with | _ b =>
      exact Quot.sound (quotRel_add h (quotRel_refl A H b)))
  neg := Quot.lift (fun a => Quot.mk _ (A.neg a)) (fun _ _ h => Quot.sound (quotRel_neg h))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (A.add_assoc a b c)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (A.add_comm a b)
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (A.zero_add a)
  neg_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (A.neg_add a)

private def quotProj (A : AbGrp) (H : Subgrp A) : AbHom A (quotAb A H) where
  toFun := Quot.mk (quotRel A H)
  map_zero := rfl
  map_add := fun _ _ => rfl

private theorem quotAb_isQuot (A : AbGrp) (H : Subgrp A) :
    IsAbQuot A H (quotAb A H) (quotProj A H) where
  surj := fun q => by
    induction q using Quot.ind with | _ a => exact ⟨a, rfl⟩
  ker_iff := fun a => by
    constructor
    · intro h
      have h0 : Quot.lift (fun x => H.mem x)
          (fun x y hxy => propext ⟨fun hx => by
              have hyx := quotRel_symm hxy
              have heq : y = A.add (A.add y (A.neg x)) x := by
                rw [A.add_assoc, A.neg_add, ab_add_zero]
              rw [heq]; exact H.add_mem hyx hx,
            fun hy => by
              have heq : x = A.add (A.add x (A.neg y)) y := by
                rw [A.add_assoc, A.neg_add, ab_add_zero]
              rw [heq]; exact H.add_mem hxy hy⟩) (quotAb A H).zero := H.zero_mem
      rw [← h] at h0
      exact h0
    · intro ha
      apply Quot.sound
      unfold quotRel
      rw [ab_neg_zero, ab_add_zero]
      exact ha

private def quotAbLift {A B : AbGrp} (H : Subgrp A) (f : AbHom A B)
    (hker : ∀ a : A.Carrier, H.mem a → f.toFun a = B.zero) :
    AbHom (quotAb A H) B where
  toFun := Quot.lift f.toFun (fun a b hab => by
    apply ab_eq_of_sub_zero
    rw [← ab_hom_map_neg, ← f.map_add]
    exact hker _ hab)
  map_zero := f.map_zero
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact f.map_add a b

private def subQuotRel (A : AbGrp) (M N : Subgrp A)
    (a b : { x : A.Carrier // M.mem x }) : Prop :=
  N.mem (A.add a.val (A.neg b.val))

private theorem subQuotRel_refl (A : AbGrp) (M N : Subgrp A)
    (a : { x : A.Carrier // M.mem x }) : subQuotRel A M N a a := by
  unfold subQuotRel; rw [ab_add_neg]; exact N.zero_mem

private theorem subQuotRel_symm {A : AbGrp} {M N : Subgrp A}
    {a b : { x : A.Carrier // M.mem x }} (h : subQuotRel A M N a b) :
    subQuotRel A M N b a := by
  unfold subQuotRel at h ⊢; rw [ab_sub_swap]; exact N.neg_mem h

private theorem subQuotRel_add {A : AbGrp} {M N : Subgrp A}
    {a1 a2 b1 b2 : { x : A.Carrier // M.mem x }}
    (ha : subQuotRel A M N a1 a2) (hb : subQuotRel A M N b1 b2) :
    subQuotRel A M N ⟨A.add a1.val b1.val, M.add_mem a1.property b1.property⟩
      ⟨A.add a2.val b2.val, M.add_mem a2.property b2.property⟩ := by
  unfold subQuotRel at ha hb ⊢; dsimp only; rw [ab_add_sub_add]; exact N.add_mem ha hb

private theorem subQuotRel_neg {A : AbGrp} {M N : Subgrp A}
    {a b : { x : A.Carrier // M.mem x }} (h : subQuotRel A M N a b) :
    subQuotRel A M N ⟨A.neg a.val, M.neg_mem a.property⟩
      ⟨A.neg b.val, M.neg_mem b.property⟩ := by
  unfold subQuotRel at h ⊢; dsimp only; rw [← ab_neg_add_rev]; exact N.neg_mem h

private def subquotAb (A : AbGrp) (M N : Subgrp A) : AbGrp where
  Carrier := Quot (subQuotRel A M N)
  zero := Quot.mk _ ⟨A.zero, M.zero_mem⟩
  add := Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk _ ⟨A.add a.val b.val, M.add_mem a.property b.property⟩)
      (fun _ _ h => Quot.sound (subQuotRel_add (subQuotRel_refl A M N a) h)))
    (fun _ _ h => funext fun q => by
      induction q using Quot.ind with | _ b =>
      exact Quot.sound (subQuotRel_add h (subQuotRel_refl A M N b)))
  neg := Quot.lift (fun a => Quot.mk _ ⟨A.neg a.val, M.neg_mem a.property⟩)
    (fun _ _ h => Quot.sound (subQuotRel_neg h))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_assoc a.val b.val c.val))
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.add_comm a.val b.val))
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.zero_add a.val))
  neg_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (Subtype.ext (A.neg_add a.val))

private def subquotProj (A : AbGrp) (M N : Subgrp A) (a : A.Carrier) (ha : M.mem a) :
    (subquotAb A M N).Carrier :=
  Quot.mk (subQuotRel A M N) ⟨a, ha⟩

private theorem subquotProj_congr {A : AbGrp} {M N : Subgrp A}
    {a b : A.Carrier} (ha : M.mem a) (hb : M.mem b) (h : a = b) :
    subquotProj A M N a ha = subquotProj A M N b hb := by
  subst h; rfl

private theorem subquotAb_isSubquot (A : AbGrp) (M N : Subgrp A) :
    IsSubquot A M N (subquotAb A M N) (subquotProj A M N) where
  map_zero := rfl
  map_add := fun _ _ => rfl
  surj := fun q => by
    induction q using Quot.ind with | _ a => exact ⟨a.val, a.property, rfl⟩
  ker_iff := fun {a} ha => by
    constructor
    · intro h
      have h0 : Quot.lift (fun x : { y : A.Carrier // M.mem y } => N.mem x.val)
          (fun x y hxy => propext ⟨fun hx => by
              have hyx := subQuotRel_symm hxy
              have heq : y.val = A.add (A.add y.val (A.neg x.val)) x.val := by
                rw [A.add_assoc, A.neg_add, ab_add_zero]
              rw [heq]; exact N.add_mem hyx hx,
            fun hy => by
              have heq : x.val = A.add (A.add x.val (A.neg y.val)) y.val := by
                rw [A.add_assoc, A.neg_add, ab_add_zero]
              rw [heq]; exact N.add_mem hxy hy⟩) (subquotAb A M N).zero := N.zero_mem
      rw [← h] at h0
      exact h0
    · intro hn
      apply Quot.sound
      unfold subQuotRel; dsimp only
      rw [ab_neg_zero, ab_add_zero]
      exact hn

private theorem subquot_eq_iff {A : AbGrp} {M N : Subgrp A}
    {a b : A.Carrier} (ha : M.mem a) (hb : M.mem b) :
    subquotProj A M N a ha = subquotProj A M N b hb ↔ N.mem (A.add a (A.neg b)) := by
  constructor
  · intro h
    have h0 : subquotProj A M N (A.add a (A.neg b)) (M.add_mem ha (M.neg_mem hb)) = (subquotAb A M N).zero := by
      change (subquotAb A M N).add (subquotProj A M N a ha) ((subquotAb A M N).neg (subquotProj A M N b hb)) = _
      rw [h, ab_add_neg]
    exact ((subquotAb_isSubquot A M N).ker_iff _).mp h0
  · intro h
    exact Quot.sound h

private def subquotLift {A B : AbGrp} (M N : Subgrp A)
    (f : ∀ a : A.Carrier, M.mem a → B.Carrier)
    (hzero : f A.zero M.zero_mem = B.zero)
    (hadd : ∀ {a b : A.Carrier} (ha : M.mem a) (hb : M.mem b),
      f (A.add a b) (M.add_mem ha hb) = B.add (f a ha) (f b hb))
    (hker : ∀ {a : A.Carrier} (ha : M.mem a), N.mem a → f a ha = B.zero) :
    AbHom (subquotAb A M N) B where
  toFun := Quot.lift (fun x => f x.val x.property) (fun x y hxy => by
    apply ab_eq_of_sub_zero
    have hneg : f (A.neg y.val) (M.neg_mem y.property) = B.neg (f y.val y.property) := by
      apply ab_neg_eq
      rw [← hadd]
      have hz : ∀ (z : A.Carrier) (hz : M.mem z), z = A.zero → f z hz = B.zero := by
        rintro _ _ rfl; exact hzero
      exact hz _ _ (A.neg_add y.val)
    rw [← hneg, ← hadd]
    exact hker (M.add_mem x.property (M.neg_mem y.property)) hxy)
  map_zero := hzero
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact hadd a.property b.property

private theorem ab_iso_of_ker_zero {A B : AbGrp} (f : AbHom A B)
    (hker : ∀ a : A.Carrier, f.toFun a = B.zero → a = A.zero)
    (hsurj : ∀ b : B.Carrier, ∃ a : A.Carrier, f.toFun a = b) :
    IsAbIso f := by
  refine ⟨?_, hsurj⟩
  intro x y hxy
  apply ab_eq_of_sub_zero
  apply hker
  rw [f.map_add, ab_hom_map_neg, hxy, ab_add_neg]

/-! ## Section 2: Cohomology, Skeletal Quotient & Spectral Sequence of a Filtered Cochain Complex -/

private def cocycleSub (C : CochainCpx) (n : Nat) : Subgrp (C.obj n) where
  mem := IsCocycle C n
  zero_mem := (C.d n).map_zero
  add_mem := fun {a b} ha hb => by
    unfold IsCocycle at ha hb ⊢
    rw [(C.d n).map_add, ha, hb, (C.obj (n + 1)).zero_add]
  neg_mem := fun {a} ha => by
    unfold IsCocycle at ha ⊢
    rw [ab_hom_map_neg, ha, ab_neg_zero]

private def cobdrySub (C : CochainCpx) (n : Nat) : Subgrp (C.obj n) where
  mem := IsCobdry C n
  zero_mem := by
    cases n with
    | zero => rfl
    | succ m => exact ⟨(C.obj m).zero, (C.d m).map_zero⟩
  add_mem := fun {a b} ha hb => by
    cases n with
    | zero =>
        change a = (C.obj 0).zero at ha
        change b = (C.obj 0).zero at hb
        change (C.obj 0).add a b = (C.obj 0).zero
        rw [ha, hb, (C.obj 0).zero_add]
    | succ m =>
        rcases ha with ⟨ya, hya⟩
        rcases hb with ⟨yb, hyb⟩
        exact ⟨(C.obj m).add ya yb, by rw [(C.d m).map_add, hya, hyb]⟩
  neg_mem := fun {a} ha => by
    cases n with
    | zero =>
        change a = (C.obj 0).zero at ha
        change (C.obj 0).neg a = (C.obj 0).zero
        rw [ha, ab_neg_zero]
    | succ m =>
        rcases ha with ⟨y, hy⟩
        exact ⟨(C.obj m).neg y, by rw [ab_hom_map_neg, hy]⟩

private def cohomAb (C : CochainCpx) (n : Nat) : AbGrp :=
  subquotAb (C.obj n) (cocycleSub C n) (cobdrySub C n)

private def cohomProj (C : CochainCpx) (n : Nat) (x : (C.obj n).Carrier) (hx : IsCocycle C n x) :
    (cohomAb C n).Carrier :=
  subquotProj (C.obj n) (cocycleSub C n) (cobdrySub C n) x hx

private theorem cohomAb_isCohom (C : CochainCpx) (n : Nat) :
    IsCohomology C n (cohomAb C n) (cohomProj C n) :=
  ⟨(subquotAb_isSubquot _ _ _).surj,
   fun _ hx => (subquotAb_isSubquot _ _ _).ker_iff hx,
   fun _ _ _ _ _ => rfl⟩

private theorem filt_mono (FC : FilteredCochainCpx) {p1 p2 : Nat} (hle : p1 ≤ p2)
    (n : Nat) {x : (FC.cpx.obj n).Carrier} (hx : (FC.filt p2 n).mem x) :
    (FC.filt p1 n).mem x := by
  induction hle with
  | refl => exact hx
  | step _ ih => exact ih (FC.filt_antitone _ n x hx)

private def quotCpx (FC : FilteredCochainCpx) (p : Nat) : CochainCpx where
  obj := fun n => quotAb (FC.cpx.obj n) (FC.filt p n)
  d := fun n =>
    quotAbLift (FC.filt p n)
      { toFun := fun x => (quotProj (FC.cpx.obj (n + 1)) (FC.filt p (n + 1))).toFun ((FC.cpx.d n).toFun x)
        map_zero := by rw [(FC.cpx.d n).map_zero]; rfl
        map_add := fun a b => by rw [(FC.cpx.d n).map_add]; rfl }
      (fun a ha => ((quotAb_isQuot _ _).ker_iff _).mpr (FC.d_preserves p n a ha))
  d_sq := fun n q => by
    induction q using Quot.ind with | _ a =>
    change Quot.mk _ ((FC.cpx.d (n + 1)).toFun ((FC.cpx.d n).toFun a)) = _
    rw [FC.cpx.d_sq n a]
    rfl

private def quotCohomMap (FC : FilteredCochainCpx) (p n : Nat) :
    AbHom (cohomAb FC.cpx n) (cohomAb (quotCpx FC p) n) :=
  subquotLift (cocycleSub FC.cpx n) (cobdrySub FC.cpx n)
    (fun x hx => cohomProj (quotCpx FC p) n ((quotProj (FC.cpx.obj n) (FC.filt p n)).toFun x)
      (by
        change Quot.mk _ ((FC.cpx.d n).toFun x) = Quot.mk _ _
        rw [hx]))
    rfl
    (fun _ _ => rfl)
    (fun {x} _ hx => by
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      cases n with
      | zero =>
          change x = (FC.cpx.obj 0).zero at hx
          change Quot.mk _ x = Quot.mk _ _
          rw [hx]
      | succ m =>
          rcases hx with ⟨y, hy⟩
          exact ⟨(quotProj (FC.cpx.obj m) (FC.filt p m)).toFun y, by
            change Quot.mk _ ((FC.cpx.d m).toFun y) = Quot.mk _ x
            rw [hy]⟩)

private theorem skeletal_kernel_iff (FC : FilteredCochainCpx) (p n : Nat)
    (c : (cohomAb FC.cpx n).Carrier) :
    InCohomFilt FC p n (cohomAb FC.cpx n) (cohomProj FC.cpx n) c ↔
    (quotCohomMap FC p n).toFun c = (cohomAb (quotCpx FC p) n).zero := by
  constructor
  · rintro ⟨x, hx, hfx, rfl⟩
    change cohomProj (quotCpx FC p) n (Quot.mk _ x) _ = _
    apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
    have hqz : (quotProj (FC.cpx.obj n) (FC.filt p n)).toFun x = ((quotCpx FC p).obj n).zero :=
      ((quotAb_isQuot _ _).ker_iff x).mpr hfx
    change IsCobdry (quotCpx FC p) n ((quotProj (FC.cpx.obj n) (FC.filt p n)).toFun x)
    rw [hqz]
    exact (cobdrySub (quotCpx FC p) n).zero_mem
  · intro hzero
    induction c using Quot.ind with | _ xc =>
    rcases xc with ⟨x, hx⟩
    have hbdry : IsCobdry (quotCpx FC p) n ((quotProj (FC.cpx.obj n) (FC.filt p n)).toFun x) :=
      ((subquotAb_isSubquot _ _ _).ker_iff _).mp hzero
    cases n with
    | zero =>
        have hfx : (FC.filt p 0).mem x := ((quotAb_isQuot _ _).ker_iff x).mp hbdry
        exact ⟨x, hx, hfx, rfl⟩
    | succ m =>
        rcases hbdry with ⟨qy, hqy⟩
        rcases (quotAb_isQuot (FC.cpx.obj m) (FC.filt p m)).surj qy with ⟨y, rfl⟩
        have hdiff_zero : (quotProj (FC.cpx.obj (m + 1)) (FC.filt p (m + 1))).toFun
            ((FC.cpx.obj (m + 1)).add x ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y))) =
            ((quotCpx FC p).obj (m + 1)).zero := by
          rw [(quotProj _ _).map_add, ab_hom_map_neg]
          have hqy' : (quotProj (FC.cpx.obj (m + 1)) (FC.filt p (m + 1))).toFun ((FC.cpx.d m).toFun y) =
              (quotProj (FC.cpx.obj (m + 1)) (FC.filt p (m + 1))).toFun x := hqy
          rw [hqy', ab_add_neg]; rfl
        have hfx' : (FC.filt p (m + 1)).mem
            ((FC.cpx.obj (m + 1)).add x ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y))) :=
          ((quotAb_isQuot _ _).ker_iff _).mp hdiff_zero
        have hcoc' : IsCocycle FC.cpx (m + 1)
            ((FC.cpx.obj (m + 1)).add x ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y))) := by
          unfold IsCocycle
          rw [(FC.cpx.d (m + 1)).map_add, ab_hom_map_neg, hx, FC.cpx.d_sq m y, ab_neg_zero,
              (FC.cpx.obj (m + 2)).zero_add]
        refine ⟨(FC.cpx.obj (m + 1)).add x ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y)),
                hcoc', hfx', ?_⟩
        apply (subquot_eq_iff hcoc' hx).mpr
        refine ⟨(FC.cpx.obj m).neg y, ?_⟩
        rw [ab_hom_map_neg]
        have heq : (FC.cpx.obj (m + 1)).add
            ((FC.cpx.obj (m + 1)).add x ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y)))
            ((FC.cpx.obj (m + 1)).neg x) =
            (FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y) := by
          rw [(FC.cpx.obj (m + 1)).add_comm x _, (FC.cpx.obj (m + 1)).add_assoc,
              ab_add_neg, ab_add_zero]
        exact heq.symm

private def pageZSub (FC : FilteredCochainCpx) (r p n : Nat) : Subgrp (FC.cpx.obj n) where
  mem := InPageZ FC r p n
  zero_mem := ⟨(FC.filt p n).zero_mem, by rw [(FC.cpx.d n).map_zero]; exact (FC.filt (p + r) (n + 1)).zero_mem⟩
  add_mem := fun {a b} ha hb =>
    ⟨(FC.filt p n).add_mem ha.1 hb.1, by
      rw [(FC.cpx.d n).map_add]; exact (FC.filt (p + r) (n + 1)).add_mem ha.2 hb.2⟩
  neg_mem := fun {a} ha =>
    ⟨(FC.filt p n).neg_mem ha.1, by
      rw [ab_hom_map_neg]; exact (FC.filt (p + r) (n + 1)).neg_mem ha.2⟩

private def pageBSub (FC : FilteredCochainCpx) (r p n : Nat) : Subgrp (FC.cpx.obj n) where
  mem := InPageB FC r p n
  zero_mem := by
    cases n with
    | zero => rfl
    | succ m => exact ⟨(FC.filt p (m + 1)).zero_mem, (FC.cpx.obj m).zero, (FC.filt (p - r) m).zero_mem, (FC.cpx.d m).map_zero⟩
  add_mem := fun {a b} ha hb => by
    cases n with
    | zero =>
        change a = (FC.cpx.obj 0).zero at ha
        change b = (FC.cpx.obj 0).zero at hb
        change (FC.cpx.obj 0).add a b = (FC.cpx.obj 0).zero
        rw [ha, hb, (FC.cpx.obj 0).zero_add]
    | succ m =>
        rcases ha with ⟨hfa, ya, hya, hda⟩
        rcases hb with ⟨hfb, yb, hyb, hdb⟩
        exact ⟨(FC.filt p (m + 1)).add_mem hfa hfb, (FC.cpx.obj m).add ya yb,
          (FC.filt (p - r) m).add_mem hya hyb, by rw [(FC.cpx.d m).map_add, hda, hdb]⟩
  neg_mem := fun {a} ha => by
    cases n with
    | zero =>
        change a = (FC.cpx.obj 0).zero at ha
        change (FC.cpx.obj 0).neg a = (FC.cpx.obj 0).zero
        rw [ha, ab_neg_zero]
    | succ m =>
        rcases ha with ⟨hfa, y, hy, hd⟩
        exact ⟨(FC.filt p (m + 1)).neg_mem hfa, (FC.cpx.obj m).neg y,
          (FC.filt (p - r) m).neg_mem hy, by rw [ab_hom_map_neg, hd]⟩

private def pageDSub (FC : FilteredCochainCpx) (r p n : Nat) : Subgrp (FC.cpx.obj n) where
  mem := InPageD FC r p n
  zero_mem := by
    cases r with
    | zero => exact (FC.filt (p + 1) n).zero_mem
    | succ k =>
        exact ⟨(FC.cpx.obj n).zero, (FC.cpx.obj n).zero,
          (pageZSub FC k (p + 1) n).zero_mem, (pageBSub FC k p n).zero_mem,
          ((FC.cpx.obj n).zero_add _).symm⟩
  add_mem := fun {a b} ha hb => by
    cases r with
    | zero => exact (FC.filt (p + 1) n).add_mem ha hb
    | succ k =>
        rcases ha with ⟨ua, va, hua, hva, rfl⟩
        rcases hb with ⟨ub, vb, hub, hvb, rfl⟩
        refine ⟨(FC.cpx.obj n).add ua ub, (FC.cpx.obj n).add va vb,
          (pageZSub FC k (p + 1) n).add_mem hua hub,
          (pageBSub FC k p n).add_mem hva hvb, ?_⟩
        rw [(FC.cpx.obj n).add_assoc ua va, ← (FC.cpx.obj n).add_assoc va ub,
            (FC.cpx.obj n).add_comm va ub, (FC.cpx.obj n).add_assoc ub va,
            ← (FC.cpx.obj n).add_assoc ua ub]
  neg_mem := fun {a} ha => by
    cases r with
    | zero => exact (FC.filt (p + 1) n).neg_mem ha
    | succ k =>
        rcases ha with ⟨u, v, hu, hv, rfl⟩
        exact ⟨(FC.cpx.obj n).neg u, (FC.cpx.obj n).neg v,
          (pageZSub FC k (p + 1) n).neg_mem hu,
          (pageBSub FC k p n).neg_mem hv,
          ab_neg_add_rev (FC.cpx.obj n) u v⟩

private def pageAb (FC : FilteredCochainCpx) (r p n : Nat) : AbGrp :=
  subquotAb (FC.cpx.obj n) (pageZSub FC r p n) (pageDSub FC r p n)

private def pageProj (FC : FilteredCochainCpx) (r p n : Nat)
    (x : (FC.cpx.obj n).Carrier) (hx : InPageZ FC r p n x) :
    (pageAb FC r p n).Carrier :=
  subquotProj (FC.cpx.obj n) (pageZSub FC r p n) (pageDSub FC r p n) x hx

private theorem pageAb_isPage (FC : FilteredCochainCpx) (r p n : Nat) :
    IsPage FC r p n (pageAb FC r p n) (pageProj FC r p n) :=
  ⟨(subquotAb_isSubquot _ _ _).surj,
   fun _ hx => (subquotAb_isSubquot _ _ _).ker_iff hx,
   fun _ _ _ _ _ => rfl⟩

private theorem inPageZ_d (FC : FilteredCochainCpx) {r p n : Nat}
    {x : (FC.cpx.obj n).Carrier} (hx : InPageZ FC r p n x) :
    InPageZ FC r (p + r) (n + 1) ((FC.cpx.d n).toFun x) :=
  ⟨hx.2, by rw [FC.cpx.d_sq n x]; exact (FC.filt (p + r + r) (n + 2)).zero_mem⟩

private theorem inPageD_d (FC : FilteredCochainCpx) {r p n : Nat}
    {x : (FC.cpx.obj n).Carrier} (hx : InPageD FC r p n x) :
    InPageD FC r (p + r) (n + 1) ((FC.cpx.d n).toFun x) := by
  cases r with
  | zero =>
      exact FC.d_preserves (p + 1) n x hx
  | succ k =>
      rcases hx with ⟨u, v, hu, hv, rfl⟩
      have hdv : (FC.cpx.d n).toFun v = (FC.cpx.obj (n + 1)).zero := by
        cases n with
        | zero =>
            change v = (FC.cpx.obj 0).zero at hv
            rw [hv, (FC.cpx.d 0).map_zero]
        | succ m =>
            rcases hv with ⟨_, y, _, rfl⟩
            exact FC.cpx.d_sq m y
      rw [(FC.cpx.d n).map_add, hdv, ab_add_zero]
      refine ⟨(FC.cpx.obj (n + 1)).zero, (FC.cpx.d n).toFun u,
        (pageZSub FC k (p + (k + 1) + 1) (n + 1)).zero_mem, ?_,
        ((FC.cpx.obj (n + 1)).zero_add _).symm⟩
      have hsub : p + (k + 1) - k = p + 1 := by omega
      have hadd : p + 1 + k = p + (k + 1) := by omega
      refine ⟨hadd ▸ hu.2, u, hsub.symm ▸ hu.1, rfl⟩

private def pageDiff (FC : FilteredCochainCpx) (r p n : Nat) :
    AbHom (pageAb FC r p n) (pageAb FC r (p + r) (n + 1)) :=
  subquotLift (pageZSub FC r p n) (pageDSub FC r p n)
    (fun x hx => pageProj FC r (p + r) (n + 1) ((FC.cpx.d n).toFun x) (inPageZ_d FC hx))
    (by
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      rw [(FC.cpx.d n).map_zero]
      exact (pageDSub FC r (p + r) (n + 1)).zero_mem)
    (fun {a b} ha hb => by
      change pageProj FC r (p + r) (n + 1) ((FC.cpx.d n).toFun ((FC.cpx.obj n).add a b)) _ =
        pageProj FC r (p + r) (n + 1) ((FC.cpx.obj (n + 1)).add ((FC.cpx.d n).toFun a) ((FC.cpx.d n).toFun b)) _
      exact subquotProj_congr _ _ ((FC.cpx.d n).map_add a b))
    (fun {_} _ hx => ((subquotAb_isSubquot _ _ _).ker_iff _).mpr (inPageD_d FC hx))

private theorem pageDiff_sq (FC : FilteredCochainCpx) (r p n : Nat) (e : (pageAb FC r p n).Carrier) :
    (pageDiff FC r (p + r) (n + 1)).toFun ((pageDiff FC r p n).toFun e) =
    (pageAb FC r (p + r + r) (n + 2)).zero := by
  induction e using Quot.ind with | _ x =>
  change pageProj FC r (p + r + r) (n + 2) ((FC.cpx.d (n + 1)).toFun ((FC.cpx.d n).toFun x.val)) _ = _
  apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
  rw [FC.cpx.d_sq n x.val]
  exact (pageDSub FC r (p + r + r) (n + 2)).zero_mem

private def pageKerSub (FC : FilteredCochainCpx) (r p n : Nat) : Subgrp (pageAb FC r p n) where
  mem := fun e => (pageDiff FC r p n).toFun e = (pageAb FC r (p + r) (n + 1)).zero
  zero_mem := (pageDiff FC r p n).map_zero
  add_mem := fun {a b} ha hb => by
    rw [(pageDiff FC r p n).map_add, ha, hb, (pageAb FC r (p + r) (n + 1)).zero_add]
  neg_mem := fun {a} ha => by
    rw [ab_hom_map_neg, ha, ab_neg_zero]

private def pageImSub (FC : FilteredCochainCpx) (r p n : Nat) : Subgrp (pageAb FC r p n) where
  mem := fun e =>
    e = (pageAb FC r p n).zero ∨
    ∃ (p' m : Nat) (hp : p' + r = p) (hn : m + 1 = n) (y : (pageAb FC r p' m).Carrier),
      (hp ▸ hn ▸ (pageDiff FC r p' m).toFun y) = e
  zero_mem := Or.inl rfl
  add_mem := fun {a b} ha hb => by
    rcases ha with rfl | ⟨p1, m1, hp1, hn1, y1, rfl⟩
    · rw [(pageAb FC r p n).zero_add]; exact hb
    · rcases hb with rfl | ⟨p2, m2, hp2, hn2, y2, rfl⟩
      · rw [ab_add_zero]; exact Or.inr ⟨p1, m1, hp1, hn1, y1, rfl⟩
      · subst hp1; subst hn1
        have hp_eq : p2 = p1 := by omega
        have hm_eq : m2 = m1 := by omega
        cases hp_eq; cases hm_eq
        refine Or.inr ⟨p1, m1, rfl, rfl, (pageAb FC r p1 m1).add y1 y2, ?_⟩
        dsimp only
        exact (pageDiff FC r p1 m1).map_add y1 y2
  neg_mem := fun {a} ha => by
    rcases ha with rfl | ⟨p1, m1, hp1, hn1, y1, rfl⟩
    · exact Or.inl (ab_neg_zero (pageAb FC r p n))
    · subst hp1; subst hn1
      refine Or.inr ⟨p1, m1, rfl, rfl, (pageAb FC r p1 m1).neg y1, ?_⟩
      dsimp only
      exact ab_hom_map_neg (pageDiff FC r p1 m1) y1

private theorem inPageZ_succ_to_base (FC : FilteredCochainCpx) {r p n : Nat}
    {x : (FC.cpx.obj n).Carrier} (hx : InPageZ FC (r + 1) p n x) :
    InPageZ FC r p n x :=
  ⟨hx.1, filt_mono FC (by omega) (n + 1) hx.2⟩

private theorem inPageZ_succ_in_ker (FC : FilteredCochainCpx) {r p n : Nat}
    {x : (FC.cpx.obj n).Carrier} (hx : InPageZ FC (r + 1) p n x) :
    (pageKerSub FC r p n).mem (pageProj FC r p n x (inPageZ_succ_to_base FC hx)) := by
  change pageProj FC r (p + r) (n + 1) ((FC.cpx.d n).toFun x) _ = _
  apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
  cases r with
  | zero => exact hx.2
  | succ k =>
      refine ⟨(FC.cpx.d n).toFun x, (FC.cpx.obj (n + 1)).zero, ?_,
        (pageBSub FC k (p + (k + 1)) (n + 1)).zero_mem, (ab_add_zero _ _).symm⟩
      have hadd : p + (k + 1) + 1 = p + (k + 1 + 1) := by omega
      exact ⟨hadd ▸ hx.2, by rw [FC.cpx.d_sq n x]; exact (FC.filt _ _).zero_mem⟩

private theorem inPageD_succ_of_inPageD (FC : FilteredCochainCpx) {r p n : Nat}
    {x : (FC.cpx.obj n).Carrier} (hxZ : InPageZ FC (r + 1) p n x) (hxD : InPageD FC r p n x) :
    InPageD FC (r + 1) p n x := by
  cases r with
  | zero =>
      refine ⟨x, (FC.cpx.obj n).zero, ⟨hxD, hxZ.2⟩,
        (pageBSub FC 0 p n).zero_mem, (ab_add_zero _ _).symm⟩
  | succ k =>
      rcases hxD with ⟨u, v, hu, hv, rfl⟩
      have hdv : (FC.cpx.d n).toFun v = (FC.cpx.obj (n + 1)).zero := by
        cases n with
        | zero =>
            change v = (FC.cpx.obj 0).zero at hv
            rw [hv, (FC.cpx.d 0).map_zero]
        | succ m =>
            rcases hv with ⟨_, y, _, rfl⟩
            exact FC.cpx.d_sq m y
      have hdu : (FC.cpx.d n).toFun u = (FC.cpx.d n).toFun ((FC.cpx.obj n).add u v) := by
        rw [(FC.cpx.d n).map_add, hdv, ab_add_zero]
      have hu' : InPageZ FC (k + 1) (p + 1) n u := by
        have hadd : p + 1 + (k + 1) = p + (k + 1 + 1) := by omega
        exact ⟨hu.1, hadd ▸ (hdu ▸ hxZ.2)⟩
      have hv' : InPageB FC (k + 1) p n v := by
        cases n with
        | zero => exact hv
        | succ m =>
            rcases hv with ⟨hfv, y, hy, hdy⟩
            exact ⟨hfv, y, filt_mono FC (by omega) m hy, hdy⟩
      exact ⟨u, v, hu', hv', rfl⟩

private def pageCohomAb (FC : FilteredCochainCpx) (r p n : Nat) : AbGrp :=
  subquotAb (pageAb FC r p n) (pageKerSub FC r p n) (pageImSub FC r p n)

private def pageCohomProj (FC : FilteredCochainCpx) (r p n : Nat)
    (e : (pageAb FC r p n).Carrier) (he : (pageKerSub FC r p n).mem e) :
    (pageCohomAb FC r p n).Carrier :=
  subquotProj (pageAb FC r p n) (pageKerSub FC r p n) (pageImSub FC r p n) e he

private def pageCohomMap (FC : FilteredCochainCpx) (r p n : Nat) :
    AbHom (pageAb FC (r + 1) p n) (pageCohomAb FC r p n) :=
  subquotLift (pageZSub FC (r + 1) p n) (pageDSub FC (r + 1) p n)
    (fun x hx => pageCohomProj FC r p n
      (pageProj FC r p n x (inPageZ_succ_to_base FC hx))
      (inPageZ_succ_in_ker FC hx))
    rfl
    (fun _ _ => rfl)
    (fun {x} hx hxD => by
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      rcases hxD with ⟨u, v, hu, hv, rfl⟩
      have hvZ : InPageZ FC r p n v := by
        cases n with
        | zero =>
            change v = (FC.cpx.obj 0).zero at hv
            rw [hv]; exact (pageZSub FC r p 0).zero_mem
        | succ m =>
            rcases hv with ⟨hfv, y, _, rfl⟩
            exact ⟨hfv, by rw [FC.cpx.d_sq m y]; exact (FC.filt _ _).zero_mem⟩
      have huZ : InPageZ FC r p n u :=
        ⟨FC.filt_antitone p n u hu.1, filt_mono FC (by omega) (n + 1) hu.2⟩
      have heq_proj : pageProj FC r p n ((FC.cpx.obj n).add u v) (inPageZ_succ_to_base FC hx) =
          (pageAb FC r p n).add (pageProj FC r p n u huZ) (pageProj FC r p n v hvZ) := rfl
      have hu_zero : pageProj FC r p n u huZ = (pageAb FC r p n).zero := by
        apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
        cases r with
        | zero => exact hu.1
        | succ k =>
            exact ⟨u, (FC.cpx.obj n).zero, inPageZ_succ_to_base FC hu,
              (pageBSub FC k p n).zero_mem, (ab_add_zero _ _).symm⟩
      rw [heq_proj, hu_zero, (pageAb FC r p n).zero_add]
      cases n with
      | zero =>
          change v = (FC.cpx.obj 0).zero at hv
          left
          apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
          rw [hv]; exact (pageDSub FC r p 0).zero_mem
      | succ m =>
          rcases hv with ⟨hfv, y, hy, rfl⟩
          by_cases hpr : r ≤ p
          · right
            have hadd : (p - r) + r = p := by omega
            have hyZ : InPageZ FC r (p - r) m y := ⟨hy, hadd.symm ▸ hfv⟩
            refine ⟨p - r, m, hadd, rfl, pageProj FC r (p - r) m y hyZ, ?_⟩
            have hcast : ∀ (p1 p2 : Nat) (hp : p1 = p2) (z : (FC.cpx.obj (m + 1)).Carrier)
                (hz1 : InPageZ FC r p1 (m + 1) z) (hz2 : InPageZ FC r p2 (m + 1) z),
                (hp ▸ pageProj FC r p1 (m + 1) z hz1) = pageProj FC r p2 (m + 1) z hz2 := by
              intro p1 p2 hp z hz1 hz2; subst hp; rfl
            exact hcast ((p - r) + r) p hadd ((FC.cpx.d m).toFun y) (inPageZ_d FC hyZ) hvZ
          · left
            apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
            cases r with
            | zero => omega
            | succ k =>
                have hsub : p - k = p - (k + 1) := by omega
                exact ⟨(FC.cpx.obj (m + 1)).zero, (FC.cpx.d m).toFun y,
                  (pageZSub FC k (p + 1) (m + 1)).zero_mem,
                  ⟨hfv, y, hsub ▸ hy, rfl⟩,
                  ((FC.cpx.obj (m + 1)).zero_add _).symm⟩)

private theorem pageCohomMap_isIso (FC : FilteredCochainCpx) (r p n : Nat) :
    IsAbIso (pageCohomMap FC r p n) := by
  apply ab_iso_of_ker_zero
  · intro q hq
    induction q using Quot.ind with | _ xc =>
    rcases xc with ⟨x, hx⟩
    have him : (pageImSub FC r p n).mem (pageProj FC r p n x (inPageZ_succ_to_base FC hx)) :=
      ((subquotAb_isSubquot _ _ _).ker_iff _).mp hq
    apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
    rcases him with hzero | ⟨p', m, hp, hn, y, hy⟩
    · have hxD : InPageD FC r p n x := ((subquotAb_isSubquot _ _ _).ker_iff _).mp hzero
      exact inPageD_succ_of_inPageD FC hx hxD
    · subst hp; subst hn
      induction y using Quot.ind with | _ yc =>
      rcases yc with ⟨y0, hy0⟩
      have hdiff_zero : pageProj FC r (p' + r) (m + 1)
          ((FC.cpx.obj (m + 1)).add x ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y0)))
          ((pageZSub FC r (p' + r) (m + 1)).add_mem (inPageZ_succ_to_base FC hx)
            ((pageZSub FC r (p' + r) (m + 1)).neg_mem (inPageZ_d FC hy0))) =
          (pageAb FC r (p' + r) (m + 1)).zero := by
        change (pageAb FC r (p' + r) (m + 1)).add
          (pageProj FC r (p' + r) (m + 1) x (inPageZ_succ_to_base FC hx))
          ((pageAb FC r (p' + r) (m + 1)).neg (pageProj FC r (p' + r) (m + 1) ((FC.cpx.d m).toFun y0) (inPageZ_d FC hy0))) = _
        have hy' : pageProj FC r (p' + r) (m + 1) ((FC.cpx.d m).toFun y0) (inPageZ_d FC hy0) =
            pageProj FC r (p' + r) (m + 1) x (inPageZ_succ_to_base FC hx) := hy
        rw [hy', ab_add_neg]
      have hdiffD : InPageD FC r (p' + r) (m + 1)
          ((FC.cpx.obj (m + 1)).add x ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y0))) :=
        ((subquotAb_isSubquot _ _ _).ker_iff _).mp hdiff_zero
      have hdiffZ : InPageZ FC (r + 1) (p' + r) (m + 1)
          ((FC.cpx.obj (m + 1)).add x ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y0))) := by
        refine ⟨(FC.filt (p' + r) (m + 1)).add_mem hx.1 ((FC.filt (p' + r) (m + 1)).neg_mem hy0.2), ?_⟩
        rw [(FC.cpx.d (m + 1)).map_add, ab_hom_map_neg, FC.cpx.d_sq m y0, ab_neg_zero, ab_add_zero]
        exact hx.2
      have hdiffD' : InPageD FC (r + 1) (p' + r) (m + 1)
          ((FC.cpx.obj (m + 1)).add x ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y0))) :=
        inPageD_succ_of_inPageD FC hdiffZ hdiffD
      have hdyD' : InPageD FC (r + 1) (p' + r) (m + 1) ((FC.cpx.d m).toFun y0) := by
        have hsub : (p' + r) - r = p' := by omega
        exact ⟨(FC.cpx.obj (m + 1)).zero, (FC.cpx.d m).toFun y0,
          (pageZSub FC r ((p' + r) + 1) (m + 1)).zero_mem,
          ⟨hy0.2, y0, hsub.symm ▸ hy0.1, rfl⟩,
          ((FC.cpx.obj (m + 1)).zero_add _).symm⟩
      have heq : x = (FC.cpx.obj (m + 1)).add
          ((FC.cpx.obj (m + 1)).add x ((FC.cpx.obj (m + 1)).neg ((FC.cpx.d m).toFun y0)))
          ((FC.cpx.d m).toFun y0) := by
        rw [(FC.cpx.obj (m + 1)).add_assoc, (FC.cpx.obj (m + 1)).neg_add, ab_add_zero]
      rw [heq]
      exact (pageDSub FC (r + 1) (p' + r) (m + 1)).add_mem hdiffD' hdyD'
  · intro c
    induction c using Quot.ind with | _ ec =>
    rcases ec with ⟨e, he⟩
    induction e using Quot.ind with | _ xc =>
    rcases xc with ⟨x, hx⟩
    have hdxD : InPageD FC r (p + r) (n + 1) ((FC.cpx.d n).toFun x) :=
      ((subquotAb_isSubquot _ _ _).ker_iff _).mp he
    cases r with
    | zero =>
        have hx1 : InPageZ FC 1 p n x := ⟨hx.1, hdxD⟩
        exact ⟨pageProj FC 1 p n x hx1, rfl⟩
    | succ k =>
        rcases hdxD with ⟨u, v, hu, hv, hdx_eq⟩
        rcases hv with ⟨hfv, y, hy, hdy⟩
        have hsub : p + (k + 1) - k = p + 1 := by omega
        have hy_p1 : (FC.filt (p + 1) n).mem y := hsub ▸ hy
        have hadd1 : p + 1 + k = p + (k + 1) := by omega
        have hyZ : InPageZ FC k (p + 1) n y := ⟨hy_p1, hadd1.symm ▸ (hdy.symm ▸ hfv)⟩
        have hx'Z : InPageZ FC (k + 2) p n ((FC.cpx.obj n).add x ((FC.cpx.obj n).neg y)) := by
          refine ⟨(FC.filt p n).add_mem hx.1 ((FC.filt p n).neg_mem (FC.filt_antitone p n y hy_p1)), ?_⟩
          rw [(FC.cpx.d n).map_add, ab_hom_map_neg, hdy, hdx_eq,
              (FC.cpx.obj (n + 1)).add_assoc, ab_add_neg, ab_add_zero]
          have hadd2 : p + (k + 1) + 1 = p + (k + 2) := by omega
          exact hadd2 ▸ hu.1
        refine ⟨pageProj FC (k + 2) p n ((FC.cpx.obj n).add x ((FC.cpx.obj n).neg y)) hx'Z, ?_⟩
        change pageCohomProj FC (k + 1) p n
          (pageProj FC (k + 1) p n ((FC.cpx.obj n).add x ((FC.cpx.obj n).neg y)) (inPageZ_succ_to_base FC hx'Z)) _ =
          pageCohomProj FC (k + 1) p n (pageProj FC (k + 1) p n x hx) he
        apply subquotProj_congr
        apply (subquot_eq_iff _ _).mpr
        have heq : (FC.cpx.obj n).add ((FC.cpx.obj n).add x ((FC.cpx.obj n).neg y)) ((FC.cpx.obj n).neg x) =
            (FC.cpx.obj n).neg y := by
          rw [(FC.cpx.obj n).add_comm x _, (FC.cpx.obj n).add_assoc, ab_add_neg, ab_add_zero]
        rw [heq]
        exact ⟨(FC.cpx.obj n).neg y, (FC.cpx.obj n).zero,
          (pageZSub FC k (p + 1) n).neg_mem hyZ,
          (pageBSub FC k p n).zero_mem, (ab_add_zero _ _).symm⟩

private def cohomFiltSub (FC : FilteredCochainCpx) (p n : Nat) : Subgrp (cohomAb FC.cpx n) where
  mem := InCohomFilt FC p n (cohomAb FC.cpx n) (cohomProj FC.cpx n)
  zero_mem := ⟨(FC.cpx.obj n).zero, (cocycleSub FC.cpx n).zero_mem, (FC.filt p n).zero_mem, rfl⟩
  add_mem := fun {a b} ha hb => by
    rcases ha with ⟨xa, hxa, hfa, rfl⟩
    rcases hb with ⟨xb, hxb, hfb, rfl⟩
    exact ⟨(FC.cpx.obj n).add xa xb, (cocycleSub FC.cpx n).add_mem hxa hxb,
      (FC.filt p n).add_mem hfa hfb, rfl⟩
  neg_mem := fun {a} ha => by
    rcases ha with ⟨x, hx, hf, rfl⟩
    exact ⟨(FC.cpx.obj n).neg x, (cocycleSub FC.cpx n).neg_mem hx, (FC.filt p n).neg_mem hf, rfl⟩

private def grCohomAb (FC : FilteredCochainCpx) (p n : Nat) : AbGrp :=
  subquotAb (cohomAb FC.cpx n) (cohomFiltSub FC p n) (cohomFiltSub FC (p + 1) n)

private def grCohomProj (FC : FilteredCochainCpx) (p n : Nat)
    (c : (cohomAb FC.cpx n).Carrier) (hc : (cohomFiltSub FC p n).mem c) :
    (grCohomAb FC p n).Carrier :=
  subquotProj (cohomAb FC.cpx n) (cohomFiltSub FC p n) (cohomFiltSub FC (p + 1) n) c hc

private theorem bounded_pageZ_isCocycle (FC : FilteredCochainCpx) (hB : IsBoundedFilt FC)
    {r p n : Nat} (hpn : p ≤ n) (hr2 : n - p + 1 < r)
    {x : (FC.cpx.obj n).Carrier} (hx : InPageZ FC r p n x) :
    IsCocycle FC.cpx n x :=
  hB (p + r) (n + 1) ((FC.cpx.d n).toFun x) (by omega) hx.2

private def boundedConvMap (FC : FilteredCochainCpx) (hB : IsBoundedFilt FC)
    (r p n : Nat) (hpn : p ≤ n) (hr1 : p < r) (hr2 : n - p + 1 < r) :
    AbHom (pageAb FC r p n) (grCohomAb FC p n) :=
  subquotLift (pageZSub FC r p n) (pageDSub FC r p n)
    (fun x hx =>
      let hxC : IsCocycle FC.cpx n x := bounded_pageZ_isCocycle FC hB hpn hr2 hx
      grCohomProj FC p n (cohomProj FC.cpx n x hxC) ⟨x, hxC, hx.1, rfl⟩)
    rfl
    (fun _ _ => rfl)
    (fun {x} hx hxD => by
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      cases r with
      | zero => omega
      | succ k =>
          rcases hxD with ⟨u, v, hu, hv, rfl⟩
          have hvB : IsCobdry FC.cpx n v := by
            cases n with
            | zero => exact hv
            | succ m =>
                rcases hv with ⟨_, y, _, hdy⟩
                exact ⟨y, hdy⟩
          have hdv : (FC.cpx.d n).toFun v = (FC.cpx.obj (n + 1)).zero := by
            cases n with
            | zero =>
                change v = (FC.cpx.obj 0).zero at hvB
                rw [hvB, (FC.cpx.d 0).map_zero]
            | succ m =>
                rcases hvB with ⟨y, rfl⟩
                exact FC.cpx.d_sq m y
          have hxC : IsCocycle FC.cpx n ((FC.cpx.obj n).add u v) :=
            bounded_pageZ_isCocycle FC hB hpn hr2 hx
          have huC : IsCocycle FC.cpx n u := by
            unfold IsCocycle at hxC ⊢
            rw [(FC.cpx.d n).map_add, hdv, ab_add_zero] at hxC
            exact hxC
          refine ⟨u, huC, hu.1, ?_⟩
          apply (subquot_eq_iff huC hxC).mpr
          have heq : (FC.cpx.obj n).add u ((FC.cpx.obj n).neg ((FC.cpx.obj n).add u v)) =
              (FC.cpx.obj n).neg v := by
            rw [ab_neg_add_rev, ← (FC.cpx.obj n).add_assoc, ab_add_neg, (FC.cpx.obj n).zero_add]
          rw [heq]
          exact (cobdrySub FC.cpx n).neg_mem hvB)

private theorem boundedConvMap_isIso (FC : FilteredCochainCpx) (hB : IsBoundedFilt FC)
    (r p n : Nat) (hpn : p ≤ n) (hr1 : p < r) (hr2 : n - p + 1 < r) :
    IsAbIso (boundedConvMap FC hB r p n hpn hr1 hr2) := by
  apply ab_iso_of_ker_zero
  · intro q hq
    induction q using Quot.ind with | _ xc =>
    rcases xc with ⟨x, hx⟩
    have hxC : IsCocycle FC.cpx n x := bounded_pageZ_isCocycle FC hB hpn hr2 hx
    have hfp1 : (cohomFiltSub FC (p + 1) n).mem (cohomProj FC.cpx n x hxC) :=
      ((subquotAb_isSubquot _ _ _).ker_iff _).mp hq
    rcases hfp1 with ⟨u, huC, hfu, hequ⟩
    have hdiffB : IsCobdry FC.cpx n ((FC.cpx.obj n).add x ((FC.cpx.obj n).neg u)) :=
      (subquot_eq_iff hxC huC).mp hequ.symm
    apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
    cases r with
    | zero => omega
    | succ k =>
        have huZ : InPageZ FC k (p + 1) n u :=
          ⟨hfu, by rw [huC]; exact (FC.filt _ _).zero_mem⟩
        have hvF : (FC.filt p n).mem ((FC.cpx.obj n).add x ((FC.cpx.obj n).neg u)) :=
          (FC.filt p n).add_mem hx.1 ((FC.filt p n).neg_mem (FC.filt_antitone p n u hfu))
        have hvB : InPageB FC k p n ((FC.cpx.obj n).add x ((FC.cpx.obj n).neg u)) := by
          cases n with
          | zero => exact hdiffB
          | succ m =>
              rcases hdiffB with ⟨y, hdy⟩
              have hsub : p - k = 0 := by omega
              exact ⟨hvF, y, hsub.symm ▸ FC.filt_zero m y, hdy⟩
        refine ⟨u, (FC.cpx.obj n).add x ((FC.cpx.obj n).neg u), huZ, hvB, ?_⟩
        rw [(FC.cpx.obj n).add_comm x _, ← (FC.cpx.obj n).add_assoc, ab_add_neg,
            (FC.cpx.obj n).zero_add]
  · intro g
    induction g using Quot.ind with | _ cg =>
    rcases cg with ⟨c, hc⟩
    rcases hc with ⟨x, hxC, hfx, rfl⟩
    have hxZ : InPageZ FC r p n x := ⟨hfx, by rw [hxC]; exact (FC.filt _ _).zero_mem⟩
    exact ⟨pageProj FC r p n x hxZ, rfl⟩

/-! ## Section 3: First-Quadrant Double Complex `Tot(K)` and `E_0, E_1, E_2` -/

private def abCast {p q1 q2 : Nat} (K : DoubleCpx) (hq : q1 = q2) (x : (K.obj p q1).Carrier) :
    (K.obj p q2).Carrier :=
  hq ▸ x

private theorem abCast_zero {p q1 q2 : Nat} (K : DoubleCpx) (hq : q1 = q2) :
    abCast K hq (K.obj p q1).zero = (K.obj p q2).zero := by
  subst hq; rfl

private theorem abCast_add {p q1 q2 : Nat} (K : DoubleCpx) (hq : q1 = q2)
    (a b : (K.obj p q1).Carrier) :
    abCast K hq ((K.obj p q1).add a b) = (K.obj p q2).add (abCast K hq a) (abCast K hq b) := by
  subst hq; rfl

private theorem abCast_neg {p q1 q2 : Nat} (K : DoubleCpx) (hq : q1 = q2)
    (a : (K.obj p q1).Carrier) :
    abCast K hq ((K.obj p q1).neg a) = (K.obj p q2).neg (abCast K hq a) := by
  subst hq; rfl

private theorem abCast_comp {p q1 q2 q3 : Nat} (K : DoubleCpx) (h1 : q1 = q2) (h2 : q2 = q3)
    (a : (K.obj p q1).Carrier) :
    abCast K h2 (abCast K h1 a) = abCast K (h1.trans h2) a := by
  subst h1; subst h2; rfl

private theorem abCast_dh {p q1 q2 : Nat} (K : DoubleCpx) (hq : q1 = q2)
    (a : (K.obj p q1).Carrier) :
    (K.dh p q2).toFun (abCast K hq a) = abCast K hq ((K.dh p q1).toFun a) := by
  subst hq; rfl

private theorem abCast_dv {p q1 q2 : Nat} (K : DoubleCpx) (hq : q1 = q2)
    (a : (K.obj p q1).Carrier) :
    (K.dv p q2).toFun (abCast K hq a) =
    abCast K (congrArg (· + 1) hq) ((K.dv p q1).toFun a) := by
  subst hq; rfl

private def totObj (K : DoubleCpx) (n : Nat) : AbGrp where
  Carrier := ∀ (i : Nat), i ≤ n → (K.obj i (n - i)).Carrier
  zero := fun i _ => (K.obj i (n - i)).zero
  add := fun x y i hi => (K.obj i (n - i)).add (x i hi) (y i hi)
  neg := fun x i hi => (K.obj i (n - i)).neg (x i hi)
  add_assoc := fun _ _ _ => funext fun i => funext fun _ => (K.obj i (n - i)).add_assoc _ _ _
  add_comm := fun _ _ => funext fun i => funext fun _ => (K.obj i (n - i)).add_comm _ _
  zero_add := fun _ => funext fun i => funext fun _ => (K.obj i (n - i)).zero_add _
  neg_add := fun _ => funext fun i => funext fun _ => (K.obj i (n - i)).neg_add _

private def totCast (K : DoubleCpx) {n1 n2 : Nat} (hn : n1 = n2) (x : (totObj K n1).Carrier) :
    (totObj K n2).Carrier :=
  hn ▸ x

private theorem totCast_at (K : DoubleCpx) {n1 n2 i q : Nat} (hn : n1 = n2)
    (x : (totObj K n1).Carrier) (h1 : i ≤ n1) (h2 : i ≤ n2)
    (hq1 : n1 - i = q) (hq2 : n2 - i = q) :
    abCast K hq2 (totCast K hn x i h2) = abCast K hq1 (x i h1) := by
  subst hn; rfl

private theorem totCast_add (K : DoubleCpx) {n1 n2 : Nat} (hn : n1 = n2)
    (a b : (totObj K n1).Carrier) :
    totCast K hn ((totObj K n1).add a b) = (totObj K n2).add (totCast K hn a) (totCast K hn b) := by
  subst hn; rfl

private theorem totCast_symm_cancel (K : DoubleCpx) {n1 n2 : Nat} (hn : n1 = n2)
    (x : (totObj K n1).Carrier) :
    totCast K hn.symm (totCast K hn x) = x := by
  subst hn; rfl

private def totDhTerm (K : DoubleCpx) (n : Nat) (x : (totObj K n).Carrier) (i : Nat) (hi : i ≤ n + 1) :
    (K.obj i ((n + 1) - i)).Carrier :=
  match i, hi with
  | 0, _ => (K.obj 0 ((n + 1) - 0)).zero
  | j + 1, hj =>
      abCast K (Nat.succ_sub_succ_eq_sub n j).symm
        ((K.dh j (n - j)).toFun (x j (Nat.le_of_succ_le_succ hj)))

private def totDvTerm (K : DoubleCpx) (n : Nat) (x : (totObj K n).Carrier) (i : Nat) (_hi : i ≤ n + 1) :
    (K.obj i ((n + 1) - i)).Carrier :=
  if h : i ≤ n then
    abCast K (Nat.sub_add_comm h).symm ((K.dv i (n - i)).toFun (x i h))
  else
    (K.obj i ((n + 1) - i)).zero

private theorem totDhTerm_zero (K : DoubleCpx) (n i : Nat) (hi : i ≤ n + 1) :
    totDhTerm K n (totObj K n).zero i hi = (K.obj i ((n + 1) - i)).zero := by
  cases i with
  | zero => rfl
  | succ j =>
      change abCast K _ ((K.dh j (n - j)).toFun (K.obj j (n - j)).zero) = _
      rw [(K.dh j (n - j)).map_zero, abCast_zero]

private theorem totDhTerm_add (K : DoubleCpx) (n : Nat) (a b : (totObj K n).Carrier)
    (i : Nat) (hi : i ≤ n + 1) :
    totDhTerm K n ((totObj K n).add a b) i hi =
    (K.obj i ((n + 1) - i)).add (totDhTerm K n a i hi) (totDhTerm K n b i hi) := by
  cases i with
  | zero => exact ((K.obj 0 ((n + 1) - 0)).zero_add _).symm
  | succ j =>
      change abCast K _ ((K.dh j (n - j)).toFun ((K.obj j (n - j)).add _ _)) = _
      rw [(K.dh j (n - j)).map_add, abCast_add]; rfl

private theorem totDvTerm_zero (K : DoubleCpx) (n i : Nat) (hi : i ≤ n + 1) :
    totDvTerm K n (totObj K n).zero i hi = (K.obj i ((n + 1) - i)).zero := by
  unfold totDvTerm
  split
  · change abCast K _ ((K.dv i (n - i)).toFun (K.obj i (n - i)).zero) = _
    rw [(K.dv i (n - i)).map_zero, abCast_zero]
  · rfl

private theorem totDvTerm_add (K : DoubleCpx) (n : Nat) (a b : (totObj K n).Carrier)
    (i : Nat) (hi : i ≤ n + 1) :
    totDvTerm K n ((totObj K n).add a b) i hi =
    (K.obj i ((n + 1) - i)).add (totDvTerm K n a i hi) (totDvTerm K n b i hi) := by
  unfold totDvTerm
  split
  · change abCast K _ ((K.dv i (n - i)).toFun ((K.obj i (n - i)).add _ _)) = _
    rw [(K.dv i (n - i)).map_add, abCast_add]
  · exact ((K.obj i ((n + 1) - i)).zero_add _).symm

private def totD (K : DoubleCpx) (n : Nat) : AbHom (totObj K n) (totObj K (n + 1)) where
  toFun := fun x i hi => (K.obj i ((n + 1) - i)).add (totDhTerm K n x i hi) (totDvTerm K n x i hi)
  map_zero := funext fun i => funext fun hi => by
    change (K.obj i ((n + 1) - i)).add (totDhTerm K n (totObj K n).zero i hi)
      (totDvTerm K n (totObj K n).zero i hi) = (K.obj i ((n + 1) - i)).zero
    rw [totDhTerm_zero, totDvTerm_zero, (K.obj i ((n + 1) - i)).zero_add]
  map_add := fun a b => funext fun i => funext fun hi => by
    change (K.obj i ((n + 1) - i)).add (totDhTerm K n ((totObj K n).add a b) i hi)
      (totDvTerm K n ((totObj K n).add a b) i hi) =
      (K.obj i ((n + 1) - i)).add
        ((K.obj i ((n + 1) - i)).add (totDhTerm K n a i hi) (totDvTerm K n a i hi))
        ((K.obj i ((n + 1) - i)).add (totDhTerm K n b i hi) (totDvTerm K n b i hi))
    rw [totDhTerm_add, totDvTerm_add]
    rw [(K.obj i ((n + 1) - i)).add_assoc (totDhTerm K n a i hi),
        ← (K.obj i ((n + 1) - i)).add_assoc (totDhTerm K n b i hi) (totDvTerm K n a i hi),
        (K.obj i ((n + 1) - i)).add_comm (totDhTerm K n b i hi) (totDvTerm K n a i hi),
        (K.obj i ((n + 1) - i)).add_assoc (totDvTerm K n a i hi) (totDhTerm K n b i hi),
        ← (K.obj i ((n + 1) - i)).add_assoc (totDhTerm K n a i hi)]

private theorem totD_sq (K : DoubleCpx) (n : Nat) (x : (totObj K n).Carrier) :
    (totD K (n + 1)).toFun ((totD K n).toFun x) = (totObj K (n + 2)).zero := by
  funext i; funext hi
  change (K.obj i ((n + 2) - i)).add
    (totDhTerm K (n + 1) ((totD K n).toFun x) i hi)
    (totDvTerm K (n + 1) ((totD K n).toFun x) i hi) = (K.obj i ((n + 2) - i)).zero
  cases i with
  | zero =>
      change (K.obj 0 ((n + 2) - 0)).add (K.obj 0 ((n + 2) - 0)).zero
        (totDvTerm K (n + 1) ((totD K n).toFun x) 0 hi) = (K.obj 0 ((n + 2) - 0)).zero
      rw [(K.obj 0 ((n + 2) - 0)).zero_add]
      unfold totDvTerm
      rw [dif_pos (Nat.zero_le (n + 1))]
      change abCast K _ ((K.dv 0 ((n + 1) - 0)).toFun ((K.obj 0 ((n + 1) - 0)).add (K.obj 0 ((n + 1) - 0)).zero
        (if h : 0 ≤ n then abCast K (Nat.sub_add_comm h).symm ((K.dv 0 (n - 0)).toFun (x 0 h))
         else (K.obj 0 ((n + 1) - 0)).zero))) = _
      rw [(K.obj 0 ((n + 1) - 0)).zero_add, dif_pos (Nat.zero_le n), abCast_dv, K.dv_sq, abCast_zero, abCast_zero]
  | succ j =>
      have hj : j ≤ n + 1 := Nat.le_of_succ_le_succ hi
      have hdh_dh : (K.dh j ((n + 1) - j)).toFun (totDhTerm K n x j hj) =
          (K.obj (j + 1) ((n + 1) - j)).zero := by
        cases j with
        | zero => exact (K.dh 0 ((n + 1) - 0)).map_zero
        | succ k =>
            change (K.dh (k + 1) ((n + 1) - (k + 1))).toFun
              (abCast K (Nat.succ_sub_succ_eq_sub n k).symm
                ((K.dh k (n - k)).toFun (x k (Nat.le_of_succ_le_succ hj)))) = _
            rw [abCast_dh, K.dh_sq k (n - k) (x k (Nat.le_of_succ_le_succ hj)), abCast_zero]
      have hdh_part : totDhTerm K (n + 1) ((totD K n).toFun x) (j + 1) hi =
          abCast K (Nat.succ_sub_succ_eq_sub (n + 1) j).symm
            ((K.dh j ((n + 1) - j)).toFun (totDvTerm K n x j hj)) := by
        change abCast K _ ((K.dh j ((n + 1) - j)).toFun
          ((K.obj j ((n + 1) - j)).add (totDhTerm K n x j hj) (totDvTerm K n x j hj))) = _
        rw [(K.dh j ((n + 1) - j)).map_add, hdh_dh, (K.obj (j + 1) ((n + 1) - j)).zero_add]
      rw [hdh_part]
      by_cases hjn : j ≤ n
      · have hjn1 : j + 1 ≤ n + 1 := Nat.succ_le_succ hjn
        have hdv_dv : (K.dv (j + 1) ((n + 1) - (j + 1))).toFun (totDvTerm K n x (j + 1) hjn1) =
            (K.obj (j + 1) (((n + 1) - (j + 1)) + 1)).zero := by
          unfold totDvTerm
          by_cases h1 : j + 1 ≤ n
          · rw [dif_pos h1, abCast_dv, K.dv_sq, abCast_zero]
          · rw [dif_neg h1, (K.dv (j + 1) ((n + 1) - (j + 1))).map_zero]
        have hdv_part : totDvTerm K (n + 1) ((totD K n).toFun x) (j + 1) hi =
            abCast K (by omega : (n - j) + 1 = (n + 2) - (j + 1))
              ((K.dv (j + 1) (n - j)).toFun ((K.dh j (n - j)).toFun (x j hjn))) := by
          unfold totDvTerm
          rw [dif_pos hjn1]
          change abCast K _ ((K.dv (j + 1) ((n + 1) - (j + 1))).toFun
            ((K.obj (j + 1) ((n + 1) - (j + 1))).add
              (abCast K (Nat.succ_sub_succ_eq_sub n j).symm ((K.dh j (n - j)).toFun (x j hjn)))
              (totDvTerm K n x (j + 1) hjn1))) = _
          rw [(K.dv (j + 1) _).map_add, hdv_dv, ab_add_zero, abCast_dv, abCast_comp]
        have hdh_dv : abCast K (Nat.succ_sub_succ_eq_sub (n + 1) j).symm
            ((K.dh j ((n + 1) - j)).toFun (totDvTerm K n x j hj)) =
            abCast K (by omega : (n - j) + 1 = (n + 2) - (j + 1))
              ((K.dh j ((n - j) + 1)).toFun ((K.dv j (n - j)).toFun (x j hjn))) := by
          unfold totDvTerm
          rw [dif_pos hjn, abCast_dh, abCast_comp]
        rw [hdv_part, hdh_dv, ← abCast_add, K.anti_comm j (n - j) (x j hjn), abCast_zero]
      · have hnot : ¬ (j + 1 ≤ n + 1) := by omega
        unfold totDvTerm
        rw [dif_neg hjn, dif_neg hnot, (K.dh j ((n + 1) - j)).map_zero, abCast_zero,
            (K.obj (j + 1) ((n + 2) - (j + 1))).zero_add]

private def totCpx (K : DoubleCpx) : CochainCpx where
  obj := totObj K
  d := totD K
  d_sq := totD_sq K

private def totFiltSub (K : DoubleCpx) (p n : Nat) : Subgrp (totObj K n) where
  mem := fun x => ∀ (i : Nat) (hi : i ≤ n), i < p → x i hi = (K.obj i (n - i)).zero
  zero_mem := fun _ _ _ => rfl
  add_mem := fun {a b} ha hb i hi hip => by
    change (K.obj i (n - i)).add (a i hi) (b i hi) = (K.obj i (n - i)).zero
    rw [ha i hi hip, hb i hi hip, (K.obj i (n - i)).zero_add]
  neg_mem := fun {a} ha i hi hip => by
    change (K.obj i (n - i)).neg (a i hi) = (K.obj i (n - i)).zero
    rw [ha i hi hip, ab_neg_zero]

private def totFiltCpx (K : DoubleCpx) : FilteredCochainCpx where
  cpx := totCpx K
  filt := totFiltSub K
  filt_zero := fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  filt_antitone := fun _ _ _ hx i hi hip => hx i hi (Nat.lt_succ_of_lt hip)
  d_preserves := fun p n x hx i hi hip => by
    change (K.obj i ((n + 1) - i)).add (totDhTerm K n x i hi) (totDvTerm K n x i hi) =
      (K.obj i ((n + 1) - i)).zero
    have hdh : totDhTerm K n x i hi = (K.obj i ((n + 1) - i)).zero := by
      cases i with
      | zero => rfl
      | succ j =>
          change abCast K _ ((K.dh j (n - j)).toFun (x j (Nat.le_of_succ_le_succ hi))) = _
          rw [hx j (Nat.le_of_succ_le_succ hi) (by omega), (K.dh j (n - j)).map_zero, abCast_zero]
    have hdv : totDvTerm K n x i hi = (K.obj i ((n + 1) - i)).zero := by
      unfold totDvTerm
      split
      · rename_i hle
        rw [hx i hle hip, (K.dv i (n - i)).map_zero, abCast_zero]
      · rfl
    rw [hdh, hdv, (K.obj i ((n + 1) - i)).zero_add]

private theorem totFiltCpx_bounded (K : DoubleCpx) : IsBoundedFilt (totFiltCpx K) := by
  intro p n x hnp hx
  funext i; funext hi
  exact hx i hi (by omega)

private def singleTotEntry (K : DoubleCpx) (n p q i : Nat) (hn : n = p + q) (hi : i = p)
    (a : (K.obj p q).Carrier) : (K.obj i (n - i)).Carrier := by
  subst hn; subst hi
  exact abCast K (Nat.add_sub_cancel_left i q).symm a

private def singleTot (K : DoubleCpx) (p q : Nat) (a : (K.obj p q).Carrier) :
    (totObj K (p + q)).Carrier :=
  fun i _ =>
    if h : i = p then
      singleTotEntry K (p + q) p q i rfl h a
    else
      (K.obj i ((p + q) - i)).zero

private theorem singleTot_self (K : DoubleCpx) (p q : Nat) (a : (K.obj p q).Carrier) :
    abCast K (Nat.add_sub_cancel_left p q) (singleTot K p q a p (Nat.le_add_right p q)) = a := by
  unfold singleTot singleTotEntry
  rw [dif_pos rfl, abCast_comp]
  rfl

private theorem singleTot_ne (K : DoubleCpx) (p q : Nat) (a : (K.obj p q).Carrier)
    {i : Nat} (hi : i ≤ p + q) (hne : i ≠ p) :
    singleTot K p q a i hi = (K.obj i ((p + q) - i)).zero := by
  unfold singleTot
  rw [dif_neg hne]

private theorem singleTot_mem_filt (K : DoubleCpx) (p q : Nat) (a : (K.obj p q).Carrier) :
    ((totFiltCpx K).filt p (p + q)).mem (singleTot K p q a) := fun i hi hip =>
  singleTot_ne K p q a hi (by omega)

private def totComp (K : DoubleCpx) (p q : Nat) (x : (totObj K (p + q)).Carrier) :
    (K.obj p q).Carrier :=
  abCast K (Nat.add_sub_cancel_left p q) (x p (Nat.le_add_right p q))

private theorem totComp_zero (K : DoubleCpx) (p q : Nat) :
    totComp K p q (totObj K (p + q)).zero = (K.obj p q).zero :=
  abCast_zero K (Nat.add_sub_cancel_left p q)

private theorem totComp_add (K : DoubleCpx) (p q : Nat) (a b : (totObj K (p + q)).Carrier) :
    totComp K p q ((totObj K (p + q)).add a b) =
    (K.obj p q).add (totComp K p q a) (totComp K p q b) :=
  abCast_add K (Nat.add_sub_cancel_left p q) _ _

private theorem totD_comp_p (K : DoubleCpx) (p q : Nat) (x : (totObj K (p + q)).Carrier)
    (hx : ((totFiltCpx K).filt p (p + q)).mem x) :
    totComp K p (q + 1) ((totD K (p + q)).toFun x) = (K.dv p q).toFun (totComp K p q x) := by
  unfold totComp
  change abCast K (Nat.add_sub_cancel_left p (q + 1))
    ((K.obj p ((p + (q + 1)) - p)).add
      (totDhTerm K (p + q) x p (Nat.le_add_right p (q + 1)))
      (totDvTerm K (p + q) x p (Nat.le_add_right p (q + 1)))) = _
  have hdh : totDhTerm K (p + q) x p (Nat.le_add_right p (q + 1)) =
      (K.obj p ((p + (q + 1)) - p)).zero := by
    cases p with
    | zero => rfl
    | succ j =>
        change abCast K _ ((K.dh j ((j + 1 + q) - j)).toFun (x j (by omega))) = _
        rw [hx j (by omega) (by omega), (K.dh j _).map_zero, abCast_zero]; rfl
  rw [hdh, (K.obj p _).zero_add]
  unfold totDvTerm
  rw [dif_pos (Nat.le_add_right p q), abCast_comp, abCast_dv]

private theorem totD_comp_p1_zero (K : DoubleCpx) (p : Nat) (x : (totObj K (p + 0)).Carrier) :
    totComp K (p + 1) 0 (totCast K (Nat.succ_add p 0).symm ((totD K (p + 0)).toFun x)) =
    (K.dh p 0).toFun (totComp K p 0 x) := by
  unfold totComp
  rw [totCast_at K (Nat.succ_add p 0).symm ((totD K (p + 0)).toFun x)
      (by omega) (Nat.le_add_right (p + 1) 0) (by omega) (Nat.add_sub_cancel_left (p + 1) 0)]
  change abCast K _ ((K.obj (p + 1) (((p + 0) + 1) - (p + 1))).add
    (abCast K (Nat.succ_sub_succ_eq_sub (p + 0) p).symm
      ((K.dh p ((p + 0) - p)).toFun (x p (Nat.le_add_right p 0))))
    (totDvTerm K (p + 0) x (p + 1) (by omega))) = _
  unfold totDvTerm
  rw [dif_neg (by omega), ab_add_zero, abCast_comp, abCast_dh]

private theorem totD_comp_p1_succ (K : DoubleCpx) (p m : Nat) (x : (totObj K (p + (m + 1))).Carrier) :
    totComp K (p + 1) (m + 1) (totCast K (Nat.succ_add p (m + 1)).symm ((totD K (p + (m + 1))).toFun x)) =
    (K.obj (p + 1) (m + 1)).add
      ((K.dh p (m + 1)).toFun (totComp K p (m + 1) x))
      ((K.dv (p + 1) m).toFun (totComp K (p + 1) m (totCast K (Nat.succ_add p m).symm x))) := by
  unfold totComp
  rw [totCast_at K (Nat.succ_add p (m + 1)).symm ((totD K (p + (m + 1))).toFun x)
      (by omega) (Nat.le_add_right (p + 1) (m + 1)) (by omega) (Nat.add_sub_cancel_left (p + 1) (m + 1))]
  rw [totCast_at K (Nat.succ_add p m).symm x
      (by omega) (Nat.le_add_right (p + 1) m) (by omega) (Nat.add_sub_cancel_left (p + 1) m)]
  change abCast K _ ((K.obj (p + 1) (((p + (m + 1)) + 1) - (p + 1))).add
    (abCast K (Nat.succ_sub_succ_eq_sub (p + (m + 1)) p).symm
      ((K.dh p ((p + (m + 1)) - p)).toFun (x p (Nat.le_add_right p (m + 1)))))
    (totDvTerm K (p + (m + 1)) x (p + 1) (by omega))) = _
  unfold totDvTerm
  rw [dif_pos (by omega : p + 1 ≤ p + (m + 1)), abCast_add, abCast_comp, abCast_comp, abCast_dh, abCast_dv]; rfl

private def totIso0 (K : DoubleCpx) (p q : Nat) :
    AbHom (pageAb (totFiltCpx K) 0 p (p + q)) (K.obj p q) :=
  subquotLift (pageZSub (totFiltCpx K) 0 p (p + q)) (pageDSub (totFiltCpx K) 0 p (p + q))
    (fun x _ => totComp K p q x)
    (totComp_zero K p q)
    (fun _ _ => totComp_add K p q _ _)
    (fun {x} _ hxD => by
      unfold totComp
      rw [hxD p (Nat.le_add_right p q) (by omega), abCast_zero])

private theorem totIso0_isIso (K : DoubleCpx) (p q : Nat) : IsAbIso (totIso0 K p q) := by
  apply ab_iso_of_ker_zero
  · intro e he
    induction e using Quot.ind with | _ xc =>
    rcases xc with ⟨x, hx⟩
    apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
    intro i hi hip1
    by_cases hip : i < p
    · exact hx.1 i hi hip
    · have hieq : i = p := by omega
      subst hieq
      have h0 : abCast K (Nat.add_sub_cancel_left i q) (x i hi) = (K.obj i q).zero := he
      have h1 := congrArg (abCast K (Nat.add_sub_cancel_left i q).symm) h0
      rw [abCast_comp, abCast_zero] at h1
      exact h1
  · intro a
    have hxZ : InPageZ (totFiltCpx K) 0 p (p + q) (singleTot K p q a) :=
      ⟨singleTot_mem_filt K p q a, (totFiltCpx K).d_preserves p (p + q) _ (singleTot_mem_filt K p q a)⟩
    exact ⟨pageProj (totFiltCpx K) 0 p (p + q) (singleTot K p q a) hxZ, singleTot_self K p q a⟩

private theorem totIso0_comm (K : DoubleCpx) (p q : Nat)
    (e : (pageAb (totFiltCpx K) 0 p (p + q)).Carrier) :
    (totIso0 K p (q + 1)).toFun ((pageDiff (totFiltCpx K) 0 p (p + q)).toFun e) =
    (K.dv p q).toFun ((totIso0 K p q).toFun e) := by
  induction e using Quot.ind with | _ xc =>
  rcases xc with ⟨x, hx⟩
  exact totD_comp_p K p q x hx.1

private theorem dh_preserves_vert_cocycle (K : DoubleCpx) (p q : Nat)
    (a : (K.obj p q).Carrier) (ha : IsCocycle (vertCpx K p) q a) :
    IsCocycle (vertCpx K (p + 1)) q ((K.dh p q).toFun a) := by
  unfold IsCocycle vertCpx at ha ⊢
  dsimp only at ha ⊢
  have h := K.anti_comm p q a
  rw [ha, (K.dh p (q + 1)).map_zero, (K.obj (p + 1) (q + 1)).zero_add] at h
  exact h

private def vertCohomCpx (K : DoubleCpx) (q : Nat) : CochainCpx where
  obj := fun p => cohomAb (vertCpx K p) q
  d := fun p =>
    subquotLift (cocycleSub (vertCpx K p) q) (cobdrySub (vertCpx K p) q)
      (fun a ha => cohomProj (vertCpx K (p + 1)) q ((K.dh p q).toFun a)
        (dh_preserves_vert_cocycle K p q a ha))
      (by
        apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
        change IsCobdry (vertCpx K (p + 1)) q ((K.dh p q).toFun (K.obj p q).zero)
        rw [(K.dh p q).map_zero]
        exact (cobdrySub (vertCpx K (p + 1)) q).zero_mem)
      (fun {a b} _ _ => by
        exact subquotProj_congr _ _ ((K.dh p q).map_add a b))
      (fun {a} _ haB => by
        apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
        cases q with
        | zero =>
            change a = (K.obj p 0).zero at haB
            change (K.dh p 0).toFun a = (K.obj (p + 1) 0).zero
            rw [haB, (K.dh p 0).map_zero]
        | succ m =>
            rcases haB with ⟨b, rfl⟩
            refine ⟨(K.obj (p + 1) m).neg ((K.dh p m).toFun b), ?_⟩
            change (K.dv (p + 1) m).toFun ((K.obj (p + 1) m).neg ((K.dh p m).toFun b)) =
              (K.dh p (m + 1)).toFun ((K.dv p m).toFun b)
            rw [ab_hom_map_neg]
            exact (ab_neg_eq (K.obj (p + 1) (m + 1)) _ _ (K.anti_comm p m b)).symm)
  d_sq := fun p c => by
    induction c using Quot.ind with | _ ac =>
    rcases ac with ⟨a, _⟩
    apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
    change IsCobdry (vertCpx K (p + 2)) q ((K.dh (p + 1) q).toFun ((K.dh p q).toFun a))
    rw [K.dh_sq p q a]
    exact (cobdrySub (vertCpx K (p + 2)) q).zero_mem

private theorem pageZ1_totComp_cocycle (K : DoubleCpx) (p q : Nat)
    (x : (totObj K (p + q)).Carrier) (hx : InPageZ (totFiltCpx K) 1 p (p + q) x) :
    IsCocycle (vertCpx K p) q (totComp K p q x) := by
  unfold IsCocycle vertCpx; dsimp only
  rw [← totD_comp_p K p q x hx.1]
  unfold totComp
  have h0 : (totD K (p + q)).toFun x p (Nat.le_add_right p (q + 1)) =
      (K.obj p ((p + (q + 1)) - p)).zero := hx.2 p (Nat.le_add_right p (q + 1)) (by omega)
  rw [h0, abCast_zero]

private def totIso1 (K : DoubleCpx) (p q : Nat) :
    AbHom (pageAb (totFiltCpx K) 1 p (p + q)) ((vertCohomCpx K q).obj p) :=
  subquotLift (pageZSub (totFiltCpx K) 1 p (p + q)) (pageDSub (totFiltCpx K) 1 p (p + q))
    (fun x hx => cohomProj (vertCpx K p) q (totComp K p q x) (pageZ1_totComp_cocycle K p q x hx))
    (by
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      change IsCobdry (vertCpx K p) q (totComp K p q (totObj K (p + q)).zero)
      rw [totComp_zero]
      exact (cobdrySub (vertCpx K p) q).zero_mem)
    (fun {a b} _ _ => by
      exact subquotProj_congr _ _ (totComp_add K p q a b))
    (fun {x} _ hxD => by
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      rcases hxD with ⟨u, v, hu, hv, rfl⟩
      have hadd : totComp K p q ((totObj K (p + q)).add u v) =
          (K.obj p q).add (totComp K p q u) (totComp K p q v) := totComp_add K p q u v
      change IsCobdry (vertCpx K p) q (totComp K p q ((totObj K (p + q)).add u v))
      rw [hadd]
      have hu0 : totComp K p q u = (K.obj p q).zero := by
        unfold totComp
        have h := hu.1 p (Nat.le_add_right p q) (by omega)
        rw [h, abCast_zero]
      rw [hu0, (K.obj p q).zero_add]
      cases q with
      | zero =>
          cases p with
          | zero =>
              change v = (totObj K 0).zero at hv
              change totComp K 0 0 v = (K.obj 0 0).zero
              rw [hv, totComp_zero]
          | succ p' =>
              rcases hv with ⟨_, y, hy, rfl⟩
              have hsub : p' + 1 - 0 = p' + 1 := rfl
              have hy_zero : y = (totObj K p').zero :=
                totFiltCpx_bounded K (p' + 1) p' y (by omega) (hsub ▸ hy)
              change totComp K (p' + 1) 0 ((totD K p').toFun y) = (K.obj (p' + 1) 0).zero
              rw [hy_zero, (totD K p').map_zero, totComp_zero]
      | succ m =>
          rcases hv with ⟨_, y, hy, rfl⟩
          exact ⟨totComp K p m y, (totD_comp_p K p m y hy).symm⟩)

private theorem totIso1_isIso (K : DoubleCpx) (p q : Nat) : IsAbIso (totIso1 K p q) := by
  apply ab_iso_of_ker_zero
  · intro e he
    induction e using Quot.ind with | _ xc =>
    rcases xc with ⟨x, hx⟩
    have hxB : IsCobdry (vertCpx K p) q (totComp K p q x) :=
      ((subquotAb_isSubquot _ _ _).ker_iff _).mp he
    apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
    cases q with
    | zero =>
        change totComp K p 0 x = (K.obj p 0).zero at hxB
        have hxF1 : ((totFiltCpx K).filt (p + 1) (p + 0)).mem x := by
          intro i hi hip1
          by_cases hip : i < p
          · exact hx.1 i hi hip
          · have hieq : i = p := by omega
            subst hieq
            have h1 := congrArg (abCast K (Nat.add_sub_cancel_left i 0).symm) hxB
            unfold totComp at h1
            rw [abCast_comp, abCast_zero] at h1
            exact h1
        exact ⟨x, (totObj K (p + 0)).zero,
          ⟨hxF1, (totFiltCpx K).d_preserves (p + 1) (p + 0) x hxF1⟩,
          (pageBSub (totFiltCpx K) 0 p (p + 0)).zero_mem, (ab_add_zero _ _).symm⟩
    | succ m =>
        rcases hxB with ⟨b, hb⟩
        let y := singleTot K p m b
        have hyF : ((totFiltCpx K).filt p (p + m)).mem y := singleTot_mem_filt K p m b
        have hdyF : ((totFiltCpx K).filt p (p + (m + 1))).mem ((totD K (p + m)).toFun y) :=
          (totFiltCpx K).d_preserves p (p + m) y hyF
        let u := (totObj K (p + (m + 1))).add x ((totObj K (p + (m + 1))).neg ((totD K (p + m)).toFun y))
        have huF1 : ((totFiltCpx K).filt (p + 1) (p + (m + 1))).mem u := by
          intro i hi hip1
          by_cases hip : i < p
          · change (K.obj i _).add (x i hi) ((K.obj i _).neg ((totD K (p + m)).toFun y i hi)) = _
            have hx0 : x i hi = (K.obj i (p + (m + 1) - i)).zero := hx.1 i hi hip
            have hdy0 : (totD K (p + m)).toFun y i hi = (K.obj i (p + (m + 1) - i)).zero := hdyF i hi hip
            rw [hx0, hdy0, ab_neg_zero, (K.obj i (p + (m + 1) - i)).zero_add]
          · have hieq : i = p := by omega
            subst hieq
            have hcomp : totComp K i (m + 1) u = (K.obj i (m + 1)).zero := by
              dsimp only [u]
              rw [totComp_add K i (m + 1) x _]
              change (K.obj i (m + 1)).add (totComp K i (m + 1) x)
                (abCast K (Nat.add_sub_cancel_left i (m + 1))
                  ((K.obj i _).neg ((totD K (i + m)).toFun y i _))) = _
              rw [abCast_neg]
              change (K.obj i (m + 1)).add (totComp K i (m + 1) x)
                ((K.obj i (m + 1)).neg (totComp K i (m + 1) ((totD K (i + m)).toFun y))) = _
              rw [totD_comp_p K i m y hyF]
              change (K.obj i (m + 1)).add (totComp K i (m + 1) x)
                ((K.obj i (m + 1)).neg ((K.dv i m).toFun (abCast K _ (singleTot K i m b i _)))) = _
              change (K.dv i m).toFun b = _ at hb
              rw [singleTot_self K i m b, hb, ab_add_neg]
            have h1 := congrArg (abCast K (Nat.add_sub_cancel_left i (m + 1)).symm) hcomp
            unfold totComp at h1
            rw [abCast_comp, abCast_zero] at h1
            exact h1
        refine ⟨u, (totD K (p + m)).toFun y,
          ⟨huF1, (totFiltCpx K).d_preserves (p + 1) (p + (m + 1)) u huF1⟩,
          ⟨hdyF, y, hyF, rfl⟩, ?_⟩
        dsimp only [u]
        have h1 : (totObj K (p + (m + 1))).add
          ((totObj K (p + (m + 1))).add x ((totObj K (p + (m + 1))).neg ((totD K (p + m)).toFun y)))
          ((totD K (p + m)).toFun y) = x := by
          rw [(totObj K (p + (m + 1))).add_assoc x _ _, (totObj K (p + (m + 1))).neg_add]
          exact ab_add_zero (totObj K (p + (m + 1))) x
        exact h1.symm
  · intro c
    induction c using Quot.ind with | _ ac =>
    rcases ac with ⟨a, ha⟩
    let x := singleTot K p q a
    have hxF : ((totFiltCpx K).filt p (p + q)).mem x := singleTot_mem_filt K p q a
    have hdxF1 : ((totFiltCpx K).filt (p + 1) (p + (q + 1))).mem ((totD K (p + q)).toFun x) := by
      intro i hi hip1
      by_cases hip : i < p
      · exact (totFiltCpx K).d_preserves p (p + q) x hxF i hi hip
      · have hieq : i = p := by omega
        subst hieq
        have hcomp : totComp K i (q + 1) ((totD K (i + q)).toFun x) = (K.obj i (q + 1)).zero := by
          rw [totD_comp_p K i q x hxF]
          change (K.dv i q).toFun (abCast K _ (singleTot K i q a i _)) = _
          rw [singleTot_self K i q a]; exact ha
        have h1 := congrArg (abCast K (Nat.add_sub_cancel_left i (q + 1)).symm) hcomp
        unfold totComp at h1
        rw [abCast_comp, abCast_zero] at h1
        exact h1
    refine ⟨pageProj (totFiltCpx K) 1 p (p + q) x ⟨hxF, hdxF1⟩, ?_⟩
    exact subquotProj_congr _ _ (singleTot_self K p q a)

private def totD1 (K : DoubleCpx) (p q : Nat) :
    AbHom (pageAb (totFiltCpx K) 1 p (p + q)) (pageAb (totFiltCpx K) 1 (p + 1) ((p + 1) + q)) where
  toFun := fun e => (Nat.succ_add p q).symm ▸ (pageDiff (totFiltCpx K) 1 p (p + q)).toFun e
  map_zero := by
    rw [(pageDiff (totFiltCpx K) 1 p (p + q)).map_zero]
    have h : ∀ (n1 n2 : Nat) (hn : n1 = n2),
        (hn ▸ (pageAb (totFiltCpx K) 1 (p + 1) n1).zero) = (pageAb (totFiltCpx K) 1 (p + 1) n2).zero := by
      intro n1 n2 hn; subst hn; rfl
    exact h _ _ (Nat.succ_add p q).symm
  map_add := fun a b => by
    rw [(pageDiff (totFiltCpx K) 1 p (p + q)).map_add]
    have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (u v : (pageAb (totFiltCpx K) 1 (p + 1) n1).Carrier),
        (hn ▸ (pageAb (totFiltCpx K) 1 (p + 1) n1).add u v) =
        (pageAb (totFiltCpx K) 1 (p + 1) n2).add (hn ▸ u) (hn ▸ v) := by
      intro n1 n2 hn u v; subst hn; rfl
    exact h _ _ (Nat.succ_add p q).symm _ _

private theorem totD1_proj (K : DoubleCpx) (p q : Nat) (x : (totObj K (p + q)).Carrier)
    (hx : InPageZ (totFiltCpx K) 1 p (p + q) x)
    (hdx : InPageZ (totFiltCpx K) 1 (p + 1) ((p + 1) + q) ((Nat.succ_add p q).symm ▸ (totD K (p + q)).toFun x)) :
    (totD1 K p q).toFun (pageProj (totFiltCpx K) 1 p (p + q) x hx) =
    pageProj (totFiltCpx K) 1 (p + 1) ((p + 1) + q) ((Nat.succ_add p q).symm ▸ (totD K (p + q)).toFun x) hdx := by
  have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (y : (totObj K n1).Carrier)
      (hy1 : InPageZ (totFiltCpx K) 1 (p + 1) n1 y)
      (hy2 : InPageZ (totFiltCpx K) 1 (p + 1) n2 (hn ▸ y)),
      (hn ▸ pageProj (totFiltCpx K) 1 (p + 1) n1 y hy1) =
      pageProj (totFiltCpx K) 1 (p + 1) n2 (hn ▸ y) hy2 := by
    intro n1 n2 hn y hy1 hy2; subst hn; rfl
  exact h _ _ (Nat.succ_add p q).symm ((totD K (p + q)).toFun x) (inPageZ_d (totFiltCpx K) hx) hdx

private theorem totIso1_comm (K : DoubleCpx) (p q : Nat)
    (e : (pageAb (totFiltCpx K) 1 p (p + q)).Carrier) :
    (totIso1 K (p + 1) q).toFun ((totD1 K p q).toFun e) =
    ((vertCohomCpx K q).d p).toFun ((totIso1 K p q).toFun e) := by
  induction e using Quot.ind with | _ xc =>
  rcases xc with ⟨x, hx⟩
  have hdx : InPageZ (totFiltCpx K) 1 (p + 1) ((p + 1) + q) ((Nat.succ_add p q).symm ▸ (totD K (p + q)).toFun x) := by
    have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (y : (totObj K n1).Carrier),
        InPageZ (totFiltCpx K) 1 (p + 1) n1 y → InPageZ (totFiltCpx K) 1 (p + 1) n2 (hn ▸ y) := by
      intro n1 n2 hn y hy; subst hn; exact hy
    exact h _ _ (Nat.succ_add p q).symm _ (inPageZ_d (totFiltCpx K) hx)
  change (totIso1 K (p + 1) q).toFun ((totD1 K p q).toFun (pageProj (totFiltCpx K) 1 p (p + q) x hx)) = _
  rw [totD1_proj K p q x hx hdx]
  change cohomProj (vertCpx K (p + 1)) q
    (totComp K (p + 1) q (totCast K (Nat.succ_add p q).symm ((totD K (p + q)).toFun x))) _ =
    cohomProj (vertCpx K (p + 1)) q ((K.dh p q).toFun (totComp K p q x)) _
  apply (subquot_eq_iff _ _).mpr
  cases q with
  | zero =>
      change (K.obj (p + 1) 0).add
        (totComp K (p + 1) 0 (totCast K (Nat.succ_add p 0).symm ((totD K (p + 0)).toFun x)))
        ((K.obj (p + 1) 0).neg ((K.dh p 0).toFun (totComp K p 0 x))) = (K.obj (p + 1) 0).zero
      rw [totD_comp_p1_zero K p x, ab_add_neg]
  | succ m =>
      change IsCobdry (vertCpx K (p + 1)) (m + 1) ((K.obj (p + 1) (m + 1)).add
        (totComp K (p + 1) (m + 1) (totCast K (Nat.succ_add p (m + 1)).symm ((totD K (p + (m + 1))).toFun x)))
        ((K.obj (p + 1) (m + 1)).neg ((K.dh p (m + 1)).toFun (totComp K p (m + 1) x))))
      rw [totD_comp_p1_succ K p m x,
          (K.obj (p + 1) (m + 1)).add_comm ((K.dh p (m + 1)).toFun _) _,
          (K.obj (p + 1) (m + 1)).add_assoc, ab_add_neg, ab_add_zero]
      exact ⟨totComp K (p + 1) m (totCast K (Nat.succ_add p m).symm x), rfl⟩

private theorem pageZ2_in_hv_cocycle (K : DoubleCpx) (p q : Nat)
    (x : (totObj K (p + q)).Carrier) (hx : InPageZ (totFiltCpx K) 2 p (p + q) x) :
    IsCocycle (vertCohomCpx K q) p
      (cohomProj (vertCpx K p) q (totComp K p q x)
        (pageZ1_totComp_cocycle K p q x (inPageZ_succ_to_base (totFiltCpx K) hx))) := by
  change cohomProj (vertCpx K (p + 1)) q ((K.dh p q).toFun (totComp K p q x)) _ = _
  apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
  have hdx_p1 : totComp K (p + 1) q (totCast K (Nat.succ_add p q).symm ((totD K (p + q)).toFun x)) =
      (K.obj (p + 1) q).zero := by
    unfold totComp
    rw [totCast_at K (Nat.succ_add p q).symm ((totD K (p + q)).toFun x)
        (by omega) (Nat.le_add_right (p + 1) q) (by omega) (Nat.add_sub_cancel_left (p + 1) q)]
    have h0 : (totD K (p + q)).toFun x (p + 1) (by omega) =
        (K.obj (p + 1) (((p + q) + 1) - (p + 1))).zero := hx.2 (p + 1) (by omega) (by omega)
    rw [h0, abCast_zero]
  cases q with
  | zero =>
      change (K.dh p 0).toFun (totComp K p 0 x) = (K.obj (p + 1) 0).zero
      rw [← totD_comp_p1_zero K p x]; exact hdx_p1
  | succ m =>
      rw [totD_comp_p1_succ K p m x] at hdx_p1
      refine ⟨(K.obj (p + 1) m).neg (totComp K (p + 1) m (totCast K (Nat.succ_add p m).symm x)), ?_⟩
      change (K.dv (p + 1) m).toFun ((K.obj (p + 1) m).neg _) = (K.dh p (m + 1)).toFun (totComp K p (m + 1) x)
      rw [ab_hom_map_neg]
      exact (ab_neg_eq (K.obj (p + 1) (m + 1)) _ _ hdx_p1).symm

private def totIso2 (K : DoubleCpx) (p q : Nat) :
    AbHom (pageAb (totFiltCpx K) 2 p (p + q)) (cohomAb (vertCohomCpx K q) p) :=
  subquotLift (pageZSub (totFiltCpx K) 2 p (p + q)) (pageDSub (totFiltCpx K) 2 p (p + q))
    (fun x hx => cohomProj (vertCohomCpx K q) p
      (cohomProj (vertCpx K p) q (totComp K p q x)
        (pageZ1_totComp_cocycle K p q x (inPageZ_succ_to_base (totFiltCpx K) hx)))
      (pageZ2_in_hv_cocycle K p q x hx))
    (by
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      have h0 : cohomProj (vertCpx K p) q (totComp K p q (totObj K (p + q)).zero)
          (pageZ1_totComp_cocycle K p q _ (pageZSub (totFiltCpx K) 1 p (p + q)).zero_mem) =
          (cohomAb (vertCpx K p) q).zero := by
        apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
        change IsCobdry (vertCpx K p) q (totComp K p q (totObj K (p + q)).zero)
        rw [totComp_zero]; exact (cobdrySub (vertCpx K p) q).zero_mem
      change IsCobdry (vertCohomCpx K q) p
        (cohomProj (vertCpx K p) q (totComp K p q (totObj K (p + q)).zero)
          (pageZ1_totComp_cocycle K p q _ (pageZSub (totFiltCpx K) 1 p (p + q)).zero_mem))
      rw [h0]; exact (cobdrySub (vertCohomCpx K q) p).zero_mem)
    (fun {a b} ha hb => by
      have heq : cohomProj (vertCpx K p) q (totComp K p q ((totObj K (p + q)).add a b))
          (pageZ1_totComp_cocycle K p q _ (inPageZ_succ_to_base (totFiltCpx K)
            ((pageZSub (totFiltCpx K) 2 p (p + q)).add_mem ha hb))) =
          (cohomAb (vertCpx K p) q).add
            (cohomProj (vertCpx K p) q (totComp K p q a)
              (pageZ1_totComp_cocycle K p q a (inPageZ_succ_to_base (totFiltCpx K) ha)))
            (cohomProj (vertCpx K p) q (totComp K p q b)
              (pageZ1_totComp_cocycle K p q b (inPageZ_succ_to_base (totFiltCpx K) hb))) :=
        subquotProj_congr _ _ (totComp_add K p q a b)
      exact subquotProj_congr _ _ heq)
    (fun {x} hx hxD => by
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      rcases hxD with ⟨u, v, hu, hv, rfl⟩
      have hu0 : totComp K p q u = (K.obj p q).zero := by
        unfold totComp
        have h := hu.1 p (Nat.le_add_right p q) (by omega)
        rw [h, abCast_zero]
      have hcomp_uv : totComp K p q ((totObj K (p + q)).add u v) = totComp K p q v := by
        have hadd := totComp_add K p q u v
        rw [hadd, hu0, (K.obj p q).zero_add]
      have hv_coc : IsCocycle (vertCpx K p) q (totComp K p q v) := by
        rw [← hcomp_uv]
        exact pageZ1_totComp_cocycle K p q _ (inPageZ_succ_to_base (totFiltCpx K) hx)
      have hproj_eq : cohomProj (vertCpx K p) q (totComp K p q ((totObj K (p + q)).add u v))
          (pageZ1_totComp_cocycle K p q _ (inPageZ_succ_to_base (totFiltCpx K) hx)) =
          cohomProj (vertCpx K p) q (totComp K p q v) hv_coc :=
        subquotProj_congr _ _ hcomp_uv
      change IsCobdry (vertCohomCpx K q) p
        (cohomProj (vertCpx K p) q (totComp K p q ((totObj K (p + q)).add u v))
          (pageZ1_totComp_cocycle K p q _ (inPageZ_succ_to_base (totFiltCpx K) hx)))
      rw [hproj_eq]
      cases p with
      | zero =>
          change cohomProj (vertCpx K 0) q (totComp K 0 q v) hv_coc = (cohomAb (vertCpx K 0) q).zero
          apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
          cases q with
          | zero =>
              change v = (totObj K 0).zero at hv
              change totComp K 0 0 v = (K.obj 0 0).zero
              rw [hv, totComp_zero]
          | succ m =>
              rcases hv with ⟨_, y, hy, rfl⟩
              exact ⟨totComp K 0 m y, (totD_comp_p K 0 m y hy).symm⟩
      | succ p' =>
          have hsub_eq : p' + 1 - 1 = p' := by omega
          have hadd_eq : (p' + 1) + q = (p' + q) + 1 := Nat.succ_add p' q
          have hv_cast : ∀ (n : Nat) (hn : n = (p' + q) + 1) (w : (totObj K n).Carrier),
              InPageB (totFiltCpx K) 1 (p' + 1) n w →
              ∃ y : (totObj K (p' + q)).Carrier,
                ((totFiltCpx K).filt p' (p' + q)).mem y ∧
                ((totFiltCpx K).filt (p' + 1) ((p' + q) + 1)).mem ((totD K (p' + q)).toFun y) ∧
                totCast K hn w = (totD K (p' + q)).toFun y := by
            intro n hn w hw; subst hn
            rcases hw with ⟨hfw, y, hy, rfl⟩
            have hy' : ((totFiltCpx K).filt p' (p' + q)).mem y := by
              change ((totFiltCpx K).filt (p' + 1 - 1) (p' + q)).mem y at hy
              rwa [hsub_eq] at hy
            exact ⟨y, hy', hfw, rfl⟩
          rcases hv_cast ((p' + 1) + q) hadd_eq v hv with ⟨y, hyF, hdyF, hv_eq⟩
          have hyZ1 : InPageZ (totFiltCpx K) 1 p' (p' + q) y := ⟨hyF, hdyF⟩
          have hy_coc : IsCocycle (vertCpx K p') q (totComp K p' q y) :=
            pageZ1_totComp_cocycle K p' q y hyZ1
          refine ⟨cohomProj (vertCpx K p') q (totComp K p' q y) hy_coc, ?_⟩
          change cohomProj (vertCpx K (p' + 1)) q ((K.dh p' q).toFun (totComp K p' q y)) _ =
            cohomProj (vertCpx K (p' + 1)) q (totComp K (p' + 1) q v) hv_coc
          have hv_symm : v = totCast K (Nat.succ_add p' q).symm ((totD K (p' + q)).toFun y) := by
            rw [← hv_eq, totCast_symm_cancel K hadd_eq v]
          apply (subquot_eq_iff _ _).mpr
          rw [hv_symm]
          cases q with
          | zero =>
              change (K.obj (p' + 1) 0).add ((K.dh p' 0).toFun (totComp K p' 0 y))
                ((K.obj (p' + 1) 0).neg (totComp K (p' + 1) 0 (totCast K (Nat.succ_add p' 0).symm ((totD K (p' + 0)).toFun y)))) =
                (K.obj (p' + 1) 0).zero
              rw [totD_comp_p1_zero K p' y, ab_add_neg]
          | succ m =>
              change IsCobdry (vertCpx K (p' + 1)) (m + 1)
                ((K.obj (p' + 1) (m + 1)).add ((K.dh p' (m + 1)).toFun (totComp K p' (m + 1) y))
                  ((K.obj (p' + 1) (m + 1)).neg (totComp K (p' + 1) (m + 1) (totCast K (Nat.succ_add p' (m + 1)).symm ((totD K (p' + (m + 1))).toFun y)))))
              rw [totD_comp_p1_succ K p' m y, ab_neg_add_rev,
                  ← (K.obj (p' + 1) (m + 1)).add_assoc, ab_add_neg, (K.obj (p' + 1) (m + 1)).zero_add]
              exact ⟨(K.obj (p' + 1) m).neg (totComp K (p' + 1) m (totCast K (Nat.succ_add p' m).symm y)),
                ab_hom_map_neg (K.dv (p' + 1) m) _⟩)

private theorem totIso2_isIso (K : DoubleCpx) (p q : Nat) : IsAbIso (totIso2 K p q) := by
  apply ab_iso_of_ker_zero
  · intro e he
    induction e using Quot.ind with | _ xc =>
    rcases xc with ⟨x, hx⟩
    have hxB : IsCobdry (vertCohomCpx K q) p
        (cohomProj (vertCpx K p) q (totComp K p q x)
          (pageZ1_totComp_cocycle K p q x (inPageZ_succ_to_base (totFiltCpx K) hx))) :=
      ((subquotAb_isSubquot _ _ _).ker_iff _).mp he
    apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
    cases p with
    | zero =>
        have hx0B : IsCobdry (vertCpx K 0) q (totComp K 0 q x) :=
          ((subquotAb_isSubquot _ _ _).ker_iff _).mp hxB
        cases q with
        | zero =>
            have hxF1 : ((totFiltCpx K).filt 1 (0 + 0)).mem x := by
              intro i hi hi1
              have hi0 : i = 0 := by omega
              subst hi0
              exact hx0B
            exact ⟨x, (totObj K 0).zero, ⟨hxF1, hx.2⟩,
              (pageBSub (totFiltCpx K) 1 0 0).zero_mem, (ab_add_zero _ _).symm⟩
        | succ m =>
            rcases hx0B with ⟨b, hb⟩
            let y := singleTot K 0 m b
            have hyF : ((totFiltCpx K).filt 0 (0 + m)).mem y := singleTot_mem_filt K 0 m b
            let v := (totD K (0 + m)).toFun y
            have hvF : ((totFiltCpx K).filt 0 (0 + (m + 1))).mem v :=
              (totFiltCpx K).d_preserves 0 (0 + m) y hyF
            let u := (totObj K (0 + (m + 1))).add x ((totObj K (0 + (m + 1))).neg v)
            have huF1 : ((totFiltCpx K).filt 1 (0 + (m + 1))).mem u := by
              intro i hi hi1
              have hi0 : i = 0 := by omega
              subst hi0
              have hcomp : totComp K 0 (m + 1) u = (K.obj 0 (m + 1)).zero := by
                dsimp only [u]
                rw [totComp_add K 0 (m + 1) x _]
                change (K.obj 0 (m + 1)).add (totComp K 0 (m + 1) x)
                  (abCast K _ ((K.obj 0 _).neg (v 0 _))) = _
                rw [abCast_neg]
                change (K.obj 0 (m + 1)).add (totComp K 0 (m + 1) x)
                  ((K.obj 0 (m + 1)).neg (totComp K 0 (m + 1) ((totD K (0 + m)).toFun y))) = _
                rw [totD_comp_p K 0 m y hyF]
                change (K.obj 0 (m + 1)).add (totComp K 0 (m + 1) x)
                  ((K.obj 0 (m + 1)).neg ((K.dv 0 m).toFun (abCast K _ (singleTot K 0 m b 0 _)))) = _
                change (K.dv 0 m).toFun b = _ at hb
                rw [singleTot_self K 0 m b, hb, ab_add_neg]
              have h1 := congrArg (abCast K (Nat.add_sub_cancel_left 0 (m + 1)).symm) hcomp
              unfold totComp at h1
              rw [abCast_comp, abCast_zero] at h1
              exact h1
            have hduF2 : ((totFiltCpx K).filt 2 (0 + (m + 1) + 1)).mem ((totD K (0 + (m + 1))).toFun u) := by
              dsimp only [u, v]
              rw [(totD K (0 + (m + 1))).map_add x _, ab_hom_map_neg]
              have hsq : (totD K (0 + (m + 1))).toFun ((totD K (0 + m)).toFun y) = (totObj K (0 + (m + 1) + 1)).zero :=
                totD_sq K (0 + m) y
              rw [hsq, ab_neg_zero, ab_add_zero]
              exact hx.2
            refine ⟨u, v, ⟨huF1, hduF2⟩, ⟨hvF, y, hyF, rfl⟩, ?_⟩
            have h1 : (totObj K (0 + (m + 1))).add u v = x := by
              dsimp only [u]
              rw [(totObj K (0 + (m + 1))).add_assoc x _ _, (totObj K (0 + (m + 1))).neg_add]
              exact ab_add_zero (totObj K (0 + (m + 1))) x
            exact h1.symm
    | succ p' =>
        rcases hxB with ⟨cy, hcy⟩
        induction cy using Quot.ind with | _ ac =>
        rcases ac with ⟨a, ha⟩
        have hdiffB : IsCobdry (vertCpx K (p' + 1)) q
            ((K.obj (p' + 1) q).add (totComp K (p' + 1) q x)
              ((K.obj (p' + 1) q).neg ((K.dh p' q).toFun a))) :=
          (subquot_eq_iff _ _).mp hcy.symm
        have hsub_eq : p' + 1 - 1 = p' := by omega
        cases q with
        | zero =>
            change (K.obj (p' + 1) 0).add (totComp K (p' + 1) 0 x)
              ((K.obj (p' + 1) 0).neg ((K.dh p' 0).toFun a)) = (K.obj (p' + 1) 0).zero at hdiffB
            have hxp1 : totComp K (p' + 1) 0 x = (K.dh p' 0).toFun a :=
              ab_eq_of_sub_zero _ _ _ hdiffB
            let y := singleTot K p' 0 a
            have hyF : ((totFiltCpx K).filt p' (p' + 0)).mem y := singleTot_mem_filt K p' 0 a
            let v : (totObj K ((p' + 1) + 0)).Carrier :=
              totCast K (Nat.succ_add p' 0).symm ((totD K (p' + 0)).toFun y)
            have hvF_raw : ((totFiltCpx K).filt (p' + 1) ((p' + 0) + 1)).mem ((totD K (p' + 0)).toFun y) := by
              intro i hi hip1
              by_cases hip : i < p'
              · exact (totFiltCpx K).d_preserves p' (p' + 0) y hyF i hi hip
              · have hieq : i = p' := by omega
                subst hieq
                have hcomp : totComp K i 1 ((totD K (i + 0)).toFun y) = (K.obj i 1).zero := by
                  rw [totD_comp_p K i 0 y hyF]
                  change (K.dv i 0).toFun (abCast K _ (singleTot K i 0 a i _)) = _
                  rw [singleTot_self K i 0 a]; exact ha
                have h1 := congrArg (abCast K (Nat.add_sub_cancel_left i 1).symm) hcomp
                unfold totComp at h1
                rw [abCast_comp, abCast_zero] at h1
                exact h1
            have hvF : ((totFiltCpx K).filt (p' + 1) ((p' + 1) + 0)).mem v := by
              have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (w : (totObj K n1).Carrier),
                  ((totFiltCpx K).filt (p' + 1) n1).mem w → ((totFiltCpx K).filt (p' + 1) n2).mem (totCast K hn w) := by
                intro n1 n2 hn w hw; subst hn; exact hw
              exact h _ _ (Nat.succ_add p' 0).symm _ hvF_raw
            have hvB : InPageB (totFiltCpx K) 1 (p' + 1) ((p' + 1) + 0) v := by
              have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (w : (totObj K n1).Carrier),
                  InPageB (totFiltCpx K) 1 (p' + 1) n1 w → InPageB (totFiltCpx K) 1 (p' + 1) n2 (totCast K hn w) := by
                intro n1 n2 hn w hw; subst hn; exact hw
              exact h _ _ (Nat.succ_add p' 0).symm _ ⟨hvF_raw, y, hsub_eq.symm ▸ hyF, rfl⟩
            let u := (totObj K ((p' + 1) + 0)).add x ((totObj K ((p' + 1) + 0)).neg v)
            have huF2 : ((totFiltCpx K).filt (p' + 2) ((p' + 1) + 0)).mem u := by
              intro i hi hip2
              by_cases hip1 : i < p' + 1
              · change (K.obj i _).add (x i hi) ((K.obj i _).neg (v i hi)) = _
                have hx0 : x i hi = (K.obj i _).zero := hx.1 i hi hip1
                have hv0 : v i hi = (K.obj i _).zero := hvF i hi hip1
                rw [hx0, hv0, ab_neg_zero, (K.obj i _).zero_add]
              · have hieq : i = p' + 1 := by omega
                subst hieq
                have hcomp : totComp K (p' + 1) 0 u = (K.obj (p' + 1) 0).zero := by
                  dsimp only [u]
                  rw [totComp_add K (p' + 1) 0 x _]
                  change (K.obj (p' + 1) 0).add (totComp K (p' + 1) 0 x)
                    (abCast K _ ((K.obj (p' + 1) _).neg (v (p' + 1) _))) = _
                  rw [abCast_neg]
                  change (K.obj (p' + 1) 0).add (totComp K (p' + 1) 0 x)
                    ((K.obj (p' + 1) 0).neg (totComp K (p' + 1) 0 v)) = _
                  dsimp only [v]
                  rw [totD_comp_p1_zero K p' y]
                  change (K.obj (p' + 1) 0).add (totComp K (p' + 1) 0 x)
                    ((K.obj (p' + 1) 0).neg ((K.dh p' 0).toFun (abCast K _ (singleTot K p' 0 a p' _)))) = _
                  rw [singleTot_self K p' 0 a, hxp1, ab_add_neg]
                have h1 := congrArg (abCast K (Nat.add_sub_cancel_left (p' + 1) 0).symm) hcomp
                unfold totComp at h1
                rw [abCast_comp, abCast_zero] at h1
                exact h1
            have hdv0 : (totD K ((p' + 1) + 0)).toFun v = (totObj K (((p' + 1) + 0) + 1)).zero := by
              have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (w : (totObj K n1).Carrier),
                  (totD K n1).toFun w = (totObj K (n1 + 1)).zero →
                  (totD K n2).toFun (totCast K hn w) = (totObj K (n2 + 1)).zero := by
                intro n1 n2 hn w hw; subst hn; exact hw
              exact h _ _ (Nat.succ_add p' 0).symm _ (totD_sq K (p' + 0) y)
            have hduF3 : ((totFiltCpx K).filt ((p' + 1) + 1 + 1) (((p' + 1) + 0) + 1)).mem
                ((totD K ((p' + 1) + 0)).toFun u) := by
              dsimp only [u]
              rw [(totD K ((p' + 1) + 0)).map_add x _, ab_hom_map_neg, hdv0, ab_neg_zero, ab_add_zero]
              exact hx.2
            refine ⟨u, v, ⟨huF2, hduF3⟩, hvB, ?_⟩
            have h1 : (totObj K ((p' + 1) + 0)).add u v = x := by
              dsimp only [u]
              rw [(totObj K ((p' + 1) + 0)).add_assoc x _ _, (totObj K ((p' + 1) + 0)).neg_add]
              exact ab_add_zero (totObj K ((p' + 1) + 0)) x
            exact h1.symm
        | succ m =>
            rcases hdiffB with ⟨b, hb⟩
            let y1 := singleTot K p' (m + 1) a
            let y2 : (totObj K (p' + (m + 1))).Carrier :=
              totCast K (Nat.succ_add p' m) (singleTot K (p' + 1) m b)
            let y := (totObj K (p' + (m + 1))).add y1 y2
            have hy1F : ((totFiltCpx K).filt p' (p' + (m + 1))).mem y1 := singleTot_mem_filt K p' (m + 1) a
            have hy2F1 : ((totFiltCpx K).filt (p' + 1) (p' + (m + 1))).mem y2 := by
              have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (w : (totObj K n1).Carrier),
                  ((totFiltCpx K).filt (p' + 1) n1).mem w → ((totFiltCpx K).filt (p' + 1) n2).mem (totCast K hn w) := by
                intro n1 n2 hn w hw; subst hn; exact hw
              exact h _ _ (Nat.succ_add p' m) _ (singleTot_mem_filt K (p' + 1) m b)
            have hyF : ((totFiltCpx K).filt p' (p' + (m + 1))).mem y :=
              ((totFiltCpx K).filt p' (p' + (m + 1))).add_mem hy1F
                ((totFiltCpx K).filt_antitone p' (p' + (m + 1)) y2 hy2F1)
            let v : (totObj K ((p' + 1) + (m + 1))).Carrier :=
              totCast K (Nat.succ_add p' (m + 1)).symm ((totD K (p' + (m + 1))).toFun y)
            have hy_p : totComp K p' (m + 1) y = a := by
              have hy2p : totComp K p' (m + 1) y2 = (K.obj p' (m + 1)).zero := by
                unfold totComp
                have h := hy2F1 p' (Nat.le_add_right p' (m + 1)) (by omega)
                rw [h, abCast_zero]
              dsimp only [y]
              rw [totComp_add]
              change (K.obj p' (m + 1)).add (abCast K _ (singleTot K p' (m + 1) a p' _)) (totComp K p' (m + 1) y2) = a
              rw [singleTot_self K p' (m + 1) a, hy2p]
              exact ab_add_zero (K.obj p' (m + 1)) a
            have hvF_raw : ((totFiltCpx K).filt (p' + 1) ((p' + (m + 1)) + 1)).mem
                ((totD K (p' + (m + 1))).toFun y) := by
              intro i hi hip1
              by_cases hip : i < p'
              · exact (totFiltCpx K).d_preserves p' (p' + (m + 1)) y hyF i hi hip
              · have hieq : i = p' := by omega
                subst hieq
                have hcomp : totComp K i (m + 2) ((totD K (i + (m + 1))).toFun y) = (K.obj i (m + 2)).zero := by
                  rw [totD_comp_p K i (m + 1) y hyF, hy_p]; exact ha
                have h1 := congrArg (abCast K (Nat.add_sub_cancel_left i (m + 2)).symm) hcomp
                unfold totComp at h1
                rw [abCast_comp, abCast_zero] at h1
                exact h1
            have hvF : ((totFiltCpx K).filt (p' + 1) ((p' + 1) + (m + 1))).mem v := by
              have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (w : (totObj K n1).Carrier),
                  ((totFiltCpx K).filt (p' + 1) n1).mem w → ((totFiltCpx K).filt (p' + 1) n2).mem (totCast K hn w) := by
                intro n1 n2 hn w hw; subst hn; exact hw
              exact h _ _ (Nat.succ_add p' (m + 1)).symm _ hvF_raw
            have hvB : InPageB (totFiltCpx K) 1 (p' + 1) ((p' + 1) + (m + 1)) v := by
              have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (w : (totObj K n1).Carrier),
                  InPageB (totFiltCpx K) 1 (p' + 1) n1 w → InPageB (totFiltCpx K) 1 (p' + 1) n2 (totCast K hn w) := by
                intro n1 n2 hn w hw; subst hn; exact hw
              exact h _ _ (Nat.succ_add p' (m + 1)).symm _ ⟨hvF_raw, y, hsub_eq.symm ▸ hyF, rfl⟩
            have hv_p1 : totComp K (p' + 1) (m + 1) v = totComp K (p' + 1) (m + 1) x := by
              dsimp only [v]
              rw [totD_comp_p1_succ K p' m y, hy_p]
              have hy_p1 : totComp K (p' + 1) m (totCast K (Nat.succ_add p' m).symm y) = b := by
                have htc : totCast K (Nat.succ_add p' m).symm y =
                    (totObj K ((p' + 1) + m)).add (totCast K (Nat.succ_add p' m).symm y1) (totCast K (Nat.succ_add p' m).symm y2) :=
                  totCast_add K (Nat.succ_add p' m).symm y1 y2
                rw [htc, totComp_add]
                have hy1_p1 : totComp K (p' + 1) m (totCast K (Nat.succ_add p' m).symm y1) = (K.obj (p' + 1) m).zero := by
                  unfold totComp
                  rw [totCast_at K (Nat.succ_add p' m).symm y1 (by omega) (Nat.le_add_right (p' + 1) m)
                      (by omega) (Nat.add_sub_cancel_left (p' + 1) m)]
                  dsimp only [y1]
                  rw [singleTot_ne K p' (m + 1) a (by omega) (by omega)]
                  exact abCast_zero K _
                have hy2_cancel : totCast K (Nat.succ_add p' m).symm y2 = singleTot K (p' + 1) m b :=
                  totCast_symm_cancel K (Nat.succ_add p' m) _
                rw [hy1_p1, hy2_cancel]
                change (K.obj (p' + 1) m).add (K.obj (p' + 1) m).zero (abCast K _ (singleTot K (p' + 1) m b (p' + 1) _)) = b
                rw [singleTot_self K (p' + 1) m b]
                exact (K.obj (p' + 1) m).zero_add b
              rw [hy_p1]
              change (K.dv (p' + 1) m).toFun b = _ at hb
              change (K.obj (p' + 1) (m + 1)).add ((K.dh p' (m + 1)).toFun a) ((K.dv (p' + 1) m).toFun b) = _
              rw [hb, (K.obj (p' + 1) (m + 1)).add_comm ((K.dh p' (m + 1)).toFun a),
                  (K.obj (p' + 1) (m + 1)).add_assoc, (K.obj (p' + 1) (m + 1)).neg_add, ab_add_zero]
            let u := (totObj K ((p' + 1) + (m + 1))).add x ((totObj K ((p' + 1) + (m + 1))).neg v)
            have huF2 : ((totFiltCpx K).filt (p' + 2) ((p' + 1) + (m + 1))).mem u := by
              intro i hi hip2
              by_cases hip1 : i < p' + 1
              · change (K.obj i _).add (x i hi) ((K.obj i _).neg (v i hi)) = _
                have hx0 : x i hi = (K.obj i _).zero := hx.1 i hi hip1
                have hv0 : v i hi = (K.obj i _).zero := hvF i hi hip1
                rw [hx0, hv0, ab_neg_zero, (K.obj i _).zero_add]
              · have hieq : i = p' + 1 := by omega
                subst hieq
                have hcomp : totComp K (p' + 1) (m + 1) u = (K.obj (p' + 1) (m + 1)).zero := by
                  dsimp only [u]
                  rw [totComp_add K (p' + 1) (m + 1) x _]
                  change (K.obj (p' + 1) (m + 1)).add (totComp K (p' + 1) (m + 1) x)
                    (abCast K _ ((K.obj (p' + 1) _).neg (v (p' + 1) _))) = _
                  rw [abCast_neg]
                  change (K.obj (p' + 1) (m + 1)).add (totComp K (p' + 1) (m + 1) x)
                    ((K.obj (p' + 1) (m + 1)).neg (totComp K (p' + 1) (m + 1) v)) = _
                  rw [hv_p1, ab_add_neg]
                have h1 := congrArg (abCast K (Nat.add_sub_cancel_left (p' + 1) (m + 1)).symm) hcomp
                unfold totComp at h1
                rw [abCast_comp, abCast_zero] at h1
                exact h1
            have hdv0 : (totD K ((p' + 1) + (m + 1))).toFun v =
                (totObj K (((p' + 1) + (m + 1)) + 1)).zero := by
              have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (w : (totObj K n1).Carrier),
                  (totD K n1).toFun w = (totObj K (n1 + 1)).zero →
                  (totD K n2).toFun (totCast K hn w) = (totObj K (n2 + 1)).zero := by
                intro n1 n2 hn w hw; subst hn; exact hw
              exact h _ _ (Nat.succ_add p' (m + 1)).symm _ (totD_sq K (p' + (m + 1)) y)
            have hduF3 : ((totFiltCpx K).filt ((p' + 1) + 1 + 1) (((p' + 1) + (m + 1)) + 1)).mem
                ((totD K ((p' + 1) + (m + 1))).toFun u) := by
              dsimp only [u]
              rw [(totD K ((p' + 1) + (m + 1))).map_add x _, ab_hom_map_neg, hdv0, ab_neg_zero, ab_add_zero]
              exact hx.2
            refine ⟨u, v, ⟨huF2, hduF3⟩, hvB, ?_⟩
            have h1 : (totObj K ((p' + 1) + (m + 1))).add u v = x := by
              dsimp only [u]
              rw [(totObj K ((p' + 1) + (m + 1))).add_assoc x _ _, (totObj K ((p' + 1) + (m + 1))).neg_add]
              exact ab_add_zero (totObj K ((p' + 1) + (m + 1))) x
            exact h1.symm
  · intro c
    induction c using Quot.ind with | _ hc =>
    rcases hc with ⟨ca, hca⟩
    induction ca using Quot.ind with | _ ac =>
    rcases ac with ⟨a, ha⟩
    have hdhaB : IsCobdry (vertCpx K (p + 1)) q ((K.dh p q).toFun a) :=
      ((subquotAb_isSubquot _ _ _).ker_iff _).mp hca
    cases q with
    | zero =>
        change (K.dh p 0).toFun a = (K.obj (p + 1) 0).zero at hdhaB
        let x := singleTot K p 0 a
        have hxF : ((totFiltCpx K).filt p (p + 0)).mem x := singleTot_mem_filt K p 0 a
        have hdxF2 : ((totFiltCpx K).filt (p + 2) ((p + 0) + 1)).mem ((totD K (p + 0)).toFun x) := by
          intro i hi hip2
          by_cases hip : i < p
          · exact (totFiltCpx K).d_preserves p (p + 0) x hxF i hi hip
          · by_cases hieq : i = p
            · subst hieq
              have hcomp : totComp K i 1 ((totD K (i + 0)).toFun x) = (K.obj i 1).zero := by
                rw [totD_comp_p K i 0 x hxF]
                change (K.dv i 0).toFun (abCast K _ (singleTot K i 0 a i _)) = _
                rw [singleTot_self K i 0 a]; exact ha
              have h1 := congrArg (abCast K (Nat.add_sub_cancel_left i 1).symm) hcomp
              unfold totComp at h1
              rw [abCast_comp, abCast_zero] at h1
              exact h1
            · have hi1 : i = p + 1 := by omega
              subst hi1
              have hcomp : totComp K (p + 1) 0 (totCast K (Nat.succ_add p 0).symm ((totD K (p + 0)).toFun x)) =
                  (K.obj (p + 1) 0).zero := by
                rw [totD_comp_p1_zero K p x]
                change (K.dh p 0).toFun (abCast K _ (singleTot K p 0 a p _)) = _
                rw [singleTot_self K p 0 a]; exact hdhaB
              unfold totComp at hcomp
              rw [totCast_at K (Nat.succ_add p 0).symm ((totD K (p + 0)).toFun x)
                  hi (Nat.le_add_right (p + 1) 0) (by omega) (Nat.add_sub_cancel_left (p + 1) 0)] at hcomp
              have h1 := congrArg (abCast K (by omega : 0 = ((p + 0) + 1) - (p + 1))) hcomp
              rw [abCast_comp, abCast_zero] at h1
              exact h1
        refine ⟨pageProj (totFiltCpx K) 2 p (p + 0) x ⟨hxF, hdxF2⟩, ?_⟩
        exact subquotProj_congr _ _ (subquotProj_congr _ _ (singleTot_self K p 0 a))
    | succ m =>
        rcases hdhaB with ⟨b, hb⟩
        let x1 := singleTot K p (m + 1) a
        let x2 : (totObj K (p + (m + 1))).Carrier :=
          totCast K (Nat.succ_add p m) (singleTot K (p + 1) m ((K.obj (p + 1) m).neg b))
        let x := (totObj K (p + (m + 1))).add x1 x2
        have hx1F : ((totFiltCpx K).filt p (p + (m + 1))).mem x1 := singleTot_mem_filt K p (m + 1) a
        have hx2F1 : ((totFiltCpx K).filt (p + 1) (p + (m + 1))).mem x2 := by
          have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (w : (totObj K n1).Carrier),
              ((totFiltCpx K).filt (p + 1) n1).mem w → ((totFiltCpx K).filt (p + 1) n2).mem (totCast K hn w) := by
            intro n1 n2 hn w hw; subst hn; exact hw
          exact h _ _ (Nat.succ_add p m) _ (singleTot_mem_filt K (p + 1) m _)
        have hxF : ((totFiltCpx K).filt p (p + (m + 1))).mem x :=
          ((totFiltCpx K).filt p (p + (m + 1))).add_mem hx1F
            ((totFiltCpx K).filt_antitone p (p + (m + 1)) x2 hx2F1)
        have hx_p : totComp K p (m + 1) x = a := by
          have hx2p : totComp K p (m + 1) x2 = (K.obj p (m + 1)).zero := by
            unfold totComp
            have h := hx2F1 p (Nat.le_add_right p (m + 1)) (by omega)
            rw [h, abCast_zero]
          dsimp only [x]
          rw [totComp_add]
          change (K.obj p (m + 1)).add (abCast K _ (singleTot K p (m + 1) a p _)) (totComp K p (m + 1) x2) = a
          rw [singleTot_self K p (m + 1) a, hx2p]
          exact ab_add_zero (K.obj p (m + 1)) a
        have hx_p1 : totComp K (p + 1) m (totCast K (Nat.succ_add p m).symm x) = (K.obj (p + 1) m).neg b := by
          have htc : totCast K (Nat.succ_add p m).symm x =
              (totObj K ((p + 1) + m)).add (totCast K (Nat.succ_add p m).symm x1) (totCast K (Nat.succ_add p m).symm x2) :=
            totCast_add K (Nat.succ_add p m).symm x1 x2
          rw [htc, totComp_add]
          have hx1_p1 : totComp K (p + 1) m (totCast K (Nat.succ_add p m).symm x1) = (K.obj (p + 1) m).zero := by
            unfold totComp
            rw [totCast_at K (Nat.succ_add p m).symm x1 (by omega) (Nat.le_add_right (p + 1) m)
                (by omega) (Nat.add_sub_cancel_left (p + 1) m)]
            dsimp only [x1]
            rw [singleTot_ne K p (m + 1) a (by omega) (by omega)]
            exact abCast_zero K _
          have hx2_cancel : totCast K (Nat.succ_add p m).symm x2 = singleTot K (p + 1) m ((K.obj (p + 1) m).neg b) :=
            totCast_symm_cancel K (Nat.succ_add p m) _
          rw [hx1_p1, hx2_cancel]
          change (K.obj (p + 1) m).add (K.obj (p + 1) m).zero (abCast K _ (singleTot K (p + 1) m _ (p + 1) _)) = _
          rw [singleTot_self K (p + 1) m _, (K.obj (p + 1) m).zero_add]
        have hdxF2 : ((totFiltCpx K).filt (p + 2) ((p + (m + 1)) + 1)).mem ((totD K (p + (m + 1))).toFun x) := by
          intro i hi hip2
          by_cases hip : i < p
          · exact (totFiltCpx K).d_preserves p (p + (m + 1)) x hxF i hi hip
          · by_cases hieq : i = p
            · subst hieq
              have hcomp : totComp K i (m + 2) ((totD K (i + (m + 1))).toFun x) = (K.obj i (m + 2)).zero := by
                rw [totD_comp_p K i (m + 1) x hxF, hx_p]; exact ha
              have h1 := congrArg (abCast K (Nat.add_sub_cancel_left i (m + 2)).symm) hcomp
              unfold totComp at h1
              rw [abCast_comp, abCast_zero] at h1
              exact h1
            · have hi1 : i = p + 1 := by omega
              subst hi1
              have hcomp : totComp K (p + 1) (m + 1)
                  (totCast K (Nat.succ_add p (m + 1)).symm ((totD K (p + (m + 1))).toFun x)) =
                  (K.obj (p + 1) (m + 1)).zero := by
                rw [totD_comp_p1_succ K p m x, hx_p, hx_p1]
                change (K.dv (p + 1) m).toFun b = _ at hb
                rw [ab_hom_map_neg (K.dv (p + 1) m) b, hb, ab_add_neg]
              unfold totComp at hcomp
              rw [totCast_at K (Nat.succ_add p (m + 1)).symm ((totD K (p + (m + 1))).toFun x)
                  hi (Nat.le_add_right (p + 1) (m + 1)) (by omega) (Nat.add_sub_cancel_left (p + 1) (m + 1))] at hcomp
              have h1 := congrArg (abCast K (by omega : m + 1 = ((p + (m + 1)) + 1) - (p + 1))) hcomp
              rw [abCast_comp, abCast_zero] at h1
              exact h1
        refine ⟨pageProj (totFiltCpx K) 2 p (p + (m + 1)) x ⟨hxF, hdxF2⟩, ?_⟩
        exact subquotProj_congr _ _ (subquotProj_congr _ _ hx_p)

/-! ## Section 4: Functoriality for Filtered Cochain Maps & Sharpness Counterexample -/

private theorem filtMap_cocycle {FC FD : FilteredCochainCpx} (φ : FilteredCochainMap FC FD)
    (n : Nat) (x : (FC.cpx.obj n).Carrier) (hx : IsCocycle FC.cpx n x) :
    IsCocycle FD.cpx n ((φ.f n).toFun x) := by
  unfold IsCocycle at hx ⊢
  rw [← φ.comm_d n x, hx, (φ.f (n + 1)).map_zero]

private def filtMapCohom {FC FD : FilteredCochainCpx} (φ : FilteredCochainMap FC FD) (n : Nat) :
    AbHom (cohomAb FC.cpx n) (cohomAb FD.cpx n) :=
  subquotLift (cocycleSub FC.cpx n) (cobdrySub FC.cpx n)
    (fun x hx => cohomProj FD.cpx n ((φ.f n).toFun x) (filtMap_cocycle φ n x hx))
    (by
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      change IsCobdry FD.cpx n ((φ.f n).toFun (FC.cpx.obj n).zero)
      rw [(φ.f n).map_zero]; exact (cobdrySub FD.cpx n).zero_mem)
    (fun {a b} _ _ => subquotProj_congr _ _ ((φ.f n).map_add a b))
    (fun {x} _ hxB => by
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      cases n with
      | zero =>
          change x = (FC.cpx.obj 0).zero at hxB
          change (φ.f 0).toFun x = (FD.cpx.obj 0).zero
          rw [hxB, (φ.f 0).map_zero]
      | succ m =>
          rcases hxB with ⟨y, rfl⟩
          exact ⟨(φ.f m).toFun y, (φ.comm_d m y).symm⟩)

private theorem filtMap_inPageZ {FC FD : FilteredCochainCpx} (φ : FilteredCochainMap FC FD)
    (r p n : Nat) (x : (FC.cpx.obj n).Carrier) (hx : InPageZ FC r p n x) :
    InPageZ FD r p n ((φ.f n).toFun x) :=
  ⟨φ.preserves_filt p n x hx.1, by
    rw [← φ.comm_d n x]
    exact φ.preserves_filt (p + r) (n + 1) _ hx.2⟩

private theorem filtMap_inPageB {FC FD : FilteredCochainCpx} (φ : FilteredCochainMap FC FD)
    (r p n : Nat) (x : (FC.cpx.obj n).Carrier) (hx : InPageB FC r p n x) :
    InPageB FD r p n ((φ.f n).toFun x) := by
  cases n with
  | zero =>
      change x = (FC.cpx.obj 0).zero at hx
      change (φ.f 0).toFun x = (FD.cpx.obj 0).zero
      rw [hx, (φ.f 0).map_zero]
  | succ m =>
      rcases hx with ⟨hfx, y, hy, rfl⟩
      exact ⟨φ.preserves_filt p (m + 1) _ hfx, (φ.f m).toFun y,
        φ.preserves_filt (p - r) m y hy, (φ.comm_d m y).symm⟩

private theorem filtMap_inPageD {FC FD : FilteredCochainCpx} (φ : FilteredCochainMap FC FD)
    (r p n : Nat) (x : (FC.cpx.obj n).Carrier) (hx : InPageD FC r p n x) :
    InPageD FD r p n ((φ.f n).toFun x) := by
  cases r with
  | zero => exact φ.preserves_filt (p + 1) n x hx
  | succ k =>
      rcases hx with ⟨u, v, hu, hv, rfl⟩
      exact ⟨(φ.f n).toFun u, (φ.f n).toFun v,
        filtMap_inPageZ φ k (p + 1) n u hu,
        filtMap_inPageB φ k p n v hv,
        (φ.f n).map_add u v⟩

private def filtMapPage {FC FD : FilteredCochainCpx} (φ : FilteredCochainMap FC FD)
    (r p n : Nat) : AbHom (pageAb FC r p n) (pageAb FD r p n) :=
  subquotLift (pageZSub FC r p n) (pageDSub FC r p n)
    (fun x hx => pageProj FD r p n ((φ.f n).toFun x) (filtMap_inPageZ φ r p n x hx))
    (by
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      change InPageD FD r p n ((φ.f n).toFun (FC.cpx.obj n).zero)
      rw [(φ.f n).map_zero]; exact (pageDSub FD r p n).zero_mem)
    (fun {a b} _ _ => subquotProj_congr _ _ ((φ.f n).map_add a b))
    (fun {x} _ hxD => ((subquotAb_isSubquot _ _ _).ker_iff _).mpr (filtMap_inPageD φ r p n x hxD))

private def intProdAbGrp : AbGrp where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun a b => (a.1 + b.1, a.2 + b.2)
  neg := fun a => (-a.1, -a.2)
  add_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  add_comm := fun a b => Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
  zero_add := fun a => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  neg_add := fun a => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)

private def swapObj (n : Nat) : AbGrp :=
  match n with
  | 1 => intProdAbGrp
  | _ => zeroAbGrp

private def fullSubgrp (A : AbGrp) : Subgrp A where
  mem := fun _ => True
  zero_mem := trivial
  add_mem := fun _ _ => trivial
  neg_mem := fun _ => trivial

private def trivSubgrp (A : AbGrp) : Subgrp A where
  mem := fun x => x = A.zero
  zero_mem := rfl
  add_mem := fun {a b} ha hb => by rw [ha, hb, A.zero_add]
  neg_mem := fun {a} ha => by rw [ha, ab_neg_zero]

private def secondAxisSubgrp : Subgrp intProdAbGrp where
  mem := fun x => x.1 = 0
  zero_mem := rfl
  add_mem := fun {a b} ha hb => by change a.1 + b.1 = 0; rw [ha, hb]; rfl
  neg_mem := fun {a} ha => by change -a.1 = 0; rw [ha]; rfl

private def swapCpx : FilteredCochainCpx where
  cpx :=
    { obj := swapObj
      d := fun n => zeroAbHom (swapObj n) (swapObj (n + 1))
      d_sq := fun _ _ => rfl }
  filt := fun p n =>
    match p, n with
    | 0, n => fullSubgrp (swapObj n)
    | 1, 1 => secondAxisSubgrp
    | _, n => trivSubgrp (swapObj n)
  filt_zero := fun _ _ => trivial
  filt_antitone := fun p n x hx => by
    match p, n with
    | 0, _ => exact trivial
    | 1, 1 =>
        change x = (0, 0) at hx
        change x.1 = 0
        rw [hx]
    | 1, 0 => exact hx
    | 1, _ + 2 => exact hx
    | _ + 2, _ => exact hx
  d_preserves := fun p n _ _ => by
    match p, n with
    | 0, _ => exact trivial
    | 1, 0 => rfl
    | 1, _ + 1 => rfl
    | _ + 2, _ => rfl

private def swapAuto (n : Nat) : AbHom (swapObj n) (swapObj n) :=
  match n with
  | 1 =>
      { toFun := fun x => (x.2, x.1)
        map_zero := rfl
        map_add := fun _ _ => rfl }
  | 0 => idAbHom zeroAbGrp
  | _ + 2 => idAbHom zeroAbGrp

/-! ## Section 5: Concrete Hopf Fibration Double Complex (`hopfDoubleCpx`) -/

private def hopfTot : FilteredCochainCpx := totFiltCpx hopfDoubleCpx

private theorem hopfTot_d1_eval (x : (totObj hopfDoubleCpx 1).Carrier) :
    (totD hopfDoubleCpx 1).toFun x 1 (by omega) =
      Int.add (x 0 (by omega)) (x 1 (by omega)) ∧
    (totD hopfDoubleCpx 1).toFun x 2 (by omega) = x 1 (by omega) := by
  constructor
  · unfold totD totDhTerm totDvTerm abCast
    dsimp only
    rfl
  · unfold totD totDhTerm totDvTerm abCast
    dsimp only
    exact Int.add_zero _

private theorem hopfTot_d0_zero (x : (totObj hopfDoubleCpx 0).Carrier) :
    (totD hopfDoubleCpx 0).toFun x = (totObj hopfDoubleCpx 1).zero := by
  funext i; funext hi
  match i with
  | 0 => rfl
  | 1 =>
      unfold totD totDhTerm totDvTerm abCast
      dsimp only
      rfl
  | _ + 2 => omega

private theorem hopfTot_d2_zero (x : (totObj hopfDoubleCpx 2).Carrier) :
    (totD hopfDoubleCpx 2).toFun x = (totObj hopfDoubleCpx 3).zero := by
  funext i; funext hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 =>
      unfold totD totDhTerm totDvTerm abCast
      dsimp only
      rfl
  | 3 => rfl
  | _ + 4 => omega

private theorem hopfTot_d3_zero (x : (totObj hopfDoubleCpx 3).Carrier) :
    (totD hopfDoubleCpx 3).toFun x = (totObj hopfDoubleCpx 4).zero := by
  funext i; funext hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | _ + 5 => omega

private def hopfVec1 (a b : Int) : (totObj hopfDoubleCpx 1).Carrier :=
  fun i hi =>
    match i with
    | 0 => a
    | 1 => b
    | _ + 2 => absurd hi (by omega)

private theorem hopf_d1_in_D2_zero (x : (totObj hopfDoubleCpx 1).Carrier)
    (hdxD : InPageD hopfTot 2 2 2 ((totD hopfDoubleCpx 1).toFun x)) :
    (totD hopfDoubleCpx 1).toFun x 2 (by omega) = (0 : Int) := by
  rcases hdxD with ⟨u, v, hu, hv, hdx_eq⟩
  have hu0 : u = (totObj hopfDoubleCpx 2).zero :=
    totFiltCpx_bounded hopfDoubleCpx 3 2 u (by omega) hu.1
  rcases hv with ⟨hfv, y, hy, hdy⟩
  let y' : (totObj hopfDoubleCpx 1).Carrier := y
  let v' : (totObj hopfDoubleCpx 2).Carrier := v
  have hy0 : y' 0 (by omega) = (0 : Int) := hy 0 (Nat.zero_le 1) (Nat.zero_lt_one)
  have hvy1 : v' 1 (by omega) = (0 : Int) := hfv 1 (by omega) (by omega)
  have hdy' : (totD hopfDoubleCpx 1).toFun y' = v' := hdy
  have hdy_eval := hopfTot_d1_eval y'
  have hy1 : y' 1 (by omega) = (0 : Int) := by
    have h1 : Int.add (y' 0 (by omega)) (y' 1 (by omega)) = v' 1 (by omega) := by
      have h1' : (totD hopfDoubleCpx 1).toFun y' 1 (by omega) = v' 1 (by omega) :=
        congrFun (congrFun hdy' 1) (by omega)
      rw [← h1']; exact hdy_eval.1.symm
    rw [hy0, hvy1] at h1
    exact (Int.zero_add _).symm.trans h1
  have hv2 : v' 2 (by omega) = (0 : Int) := by
    have h2 : y' 1 (by omega) = v' 2 (by omega) := by
      have h2' : (totD hopfDoubleCpx 1).toFun y' 2 (by omega) = v' 2 (by omega) :=
        congrFun (congrFun hdy' 2) (by omega)
      rw [← h2']; exact hdy_eval.2.symm
    rw [hy1] at h2; exact h2.symm
  have hdx_eq' : (totD hopfDoubleCpx 1).toFun x = (totObj hopfDoubleCpx 2).add u v' := hdx_eq
  rw [hdx_eq', hu0, (totObj hopfDoubleCpx 2).zero_add v']
  exact hv2

private theorem hopf_d2_isIso : IsAbIso (pageDiff hopfTot 2 0 1) := by
  apply ab_iso_of_ker_zero
  · intro e he
    induction e using Quot.ind with | _ xc =>
    rcases xc with ⟨x, hx⟩
    have hdxD : InPageD hopfTot 2 2 2 ((totD hopfDoubleCpx 1).toFun x) :=
      ((subquotAb_isSubquot _ _ _).ker_iff _).mp he
    let x' : (totObj hopfDoubleCpx 1).Carrier := x
    have hdx_eval := hopfTot_d1_eval x'
    have hdx1 : Int.add (x' 0 (by omega)) (x' 1 (by omega)) = (0 : Int) := by
      have h : (totD hopfDoubleCpx 1).toFun x' 1 (by omega) = (0 : Int) := hx.2 1 (by omega) (by omega)
      rw [hdx_eval.1] at h; exact h
    have hx1 : x' 1 (by omega) = (0 : Int) := by
      have h2 : (totD hopfDoubleCpx 1).toFun x' 2 (by omega) = (0 : Int) :=
        hopf_d1_in_D2_zero x' hdxD
      rw [hdx_eval.2] at h2; exact h2
    have hx0 : x' 0 (by omega) = (0 : Int) := by
      rw [hx1] at hdx1
      exact (Int.add_zero _).symm.trans hdx1
    have hx_zero : x = (totObj hopfDoubleCpx 1).zero := by
      funext i; funext hi
      match i with
      | 0 => exact hx0
      | 1 => exact hx1
      | _ + 2 => omega
    apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
    rw [hx_zero]; exact (pageDSub hopfTot 2 0 1).zero_mem
  · intro target
    induction target using Quot.ind with | _ tc =>
    rcases tc with ⟨t, ht⟩
    let t' : (totObj hopfDoubleCpx 2).Carrier := t
    let c : Int := t' 2 (by omega)
    let x := hopfVec1 (-c) c
    have hdx_eval := hopfTot_d1_eval x
    have hxZ : InPageZ hopfTot 2 0 1 x := by
      refine ⟨(totFiltCpx hopfDoubleCpx).filt_zero 1 x, fun i hi hi2 => ?_⟩
      match i with
      | 0 => rfl
      | 1 =>
          change (totD hopfDoubleCpx 1).toFun x 1 (by omega) = (0 : Int)
          rw [hdx_eval.1]
          exact Int.add_left_neg c
      | _ + 2 => omega
    refine ⟨pageProj hopfTot 2 0 1 x hxZ, ?_⟩
    apply (subquot_eq_iff _ _).mpr
    have heq : (totD hopfDoubleCpx 1).toFun x = t' := by
      funext i; funext hi
      match i with
      | 0 => rfl
      | 1 =>
          have ht1 : t' 1 (by omega) = (0 : Int) := ht.1 1 (by omega) (by omega)
          change (totD hopfDoubleCpx 1).toFun x 1 (by omega) = t' 1 (by omega)
          rw [ht1, hdx_eval.1]
          exact Int.add_left_neg c
      | 2 =>
          change (totD hopfDoubleCpx 1).toFun x 2 (by omega) = c
          exact hdx_eval.2
      | _ + 3 => omega
    change InPageD hopfTot 2 2 2 ((totObj hopfDoubleCpx 2).add ((totD hopfDoubleCpx 1).toFun x) ((totObj hopfDoubleCpx 2).neg t'))
    rw [heq, ab_add_neg (totObj hopfDoubleCpx 2) t']
    exact (pageDSub hopfTot 2 2 2).zero_mem

private theorem hopf_d2_nonzero :
    ∃ e : (pageAb hopfTot 2 0 1).Carrier,
      (pageDiff hopfTot 2 0 1).toFun e ≠ (pageAb hopfTot 2 2 2).zero := by
  let x := hopfVec1 (-1) 1
  have hdx_eval := hopfTot_d1_eval x
  have hxZ : InPageZ hopfTot 2 0 1 x := by
    refine ⟨(totFiltCpx hopfDoubleCpx).filt_zero 1 x, fun i hi hi2 => ?_⟩
    match i with
    | 0 => rfl
    | 1 =>
        change (totD hopfDoubleCpx 1).toFun x 1 (by omega) = (0 : Int)
        rw [hdx_eval.1]; rfl
    | _ + 2 => omega
  refine ⟨pageProj hopfTot 2 0 1 x hxZ, fun hzero => ?_⟩
  have hdxD : InPageD hopfTot 2 2 2 ((totD hopfDoubleCpx 1).toFun x) :=
    ((subquotAb_isSubquot _ _ _).ker_iff _).mp hzero
  have h2 : (totD hopfDoubleCpx 1).toFun x 2 (by omega) = (0 : Int) :=
    hopf_d1_in_D2_zero x hdxD
  rw [hdx_eval.2] at h2
  change (1 : Int) = 0 at h2
  omega

private theorem hopf_e3_01_zero (e : (pageAb hopfTot 3 0 1).Carrier) :
    e = (pageAb hopfTot 3 0 1).zero := by
  induction e using Quot.ind with | _ xc =>
  rcases xc with ⟨x, hx⟩
  have hdx0 : (totD hopfDoubleCpx 1).toFun x = (totObj hopfDoubleCpx 2).zero :=
    totFiltCpx_bounded hopfDoubleCpx 3 2 _ (by omega) hx.2
  have hdx_eval := hopfTot_d1_eval x
  have hx1 : (x : (totObj hopfDoubleCpx 1).Carrier) 1 (by omega) = (0 : Int) := by
    have h2 : (totD hopfDoubleCpx 1).toFun x 2 (by omega) = (0 : Int) :=
      congrFun (congrFun hdx0 2) (by omega)
    rw [hdx_eval.2] at h2; exact h2
  have hx0 : (x : (totObj hopfDoubleCpx 1).Carrier) 0 (by omega) = (0 : Int) := by
    have h1 : (totD hopfDoubleCpx 1).toFun x 1 (by omega) = (0 : Int) :=
      congrFun (congrFun hdx0 1) (by omega)
    rw [hdx_eval.1, hx1] at h1; exact (Int.add_zero _).symm.trans h1
  have hx_zero : x = (totObj hopfDoubleCpx 1).zero := by
    funext i; funext hi
    match i with
    | 0 => exact hx0
    | 1 => exact hx1
    | _ + 2 => omega
  apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
  rw [hx_zero]; exact (pageDSub hopfTot 3 0 1).zero_mem

private theorem hopf_e3_22_zero (e : (pageAb hopfTot 3 2 2).Carrier) :
    e = (pageAb hopfTot 3 2 2).zero := by
  induction e using Quot.ind with | _ xc =>
  rcases xc with ⟨x, hx⟩
  apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
  let c : Int := (x : (totObj hopfDoubleCpx 2).Carrier) 2 (by omega)
  let y := hopfVec1 (-c) c
  have hdy_eval := hopfTot_d1_eval y
  have hdy : (totD hopfDoubleCpx 1).toFun y = x := by
    funext i; funext hi
    match i with
    | 0 => rfl
    | 1 =>
        have hx1 : (x : (totObj hopfDoubleCpx 2).Carrier) 1 (by omega) = (0 : Int) :=
          hx.1 1 (by omega) (by omega)
        change (totD hopfDoubleCpx 1).toFun y 1 (by omega) = (x : (totObj hopfDoubleCpx 2).Carrier) 1 (by omega)
        rw [hx1, hdy_eval.1]
        exact Int.add_left_neg c
    | 2 =>
        change (totD hopfDoubleCpx 1).toFun y 2 (by omega) = c
        exact hdy_eval.2
    | _ + 3 => omega
  exact ⟨(totObj hopfDoubleCpx 2).zero, x,
    (pageZSub hopfTot 2 3 2).zero_mem,
    ⟨hx.1, y, (totFiltCpx hopfDoubleCpx).filt_zero 1 y, hdy⟩,
    ((totObj hopfDoubleCpx 2).zero_add _).symm⟩

private def hopfIso300 : AbHom (pageAb hopfTot 3 0 0) intAbGrp :=
  subquotLift (pageZSub hopfTot 3 0 0) (pageDSub hopfTot 3 0 0)
    (fun x _ => (x : (totObj hopfDoubleCpx 0).Carrier) 0 (by omega))
    rfl
    (fun _ _ => rfl)
    (fun {x} _ hxD => by
      rcases hxD with ⟨u, v, hu, hv, rfl⟩
      have hu0 : u = (totObj hopfDoubleCpx 0).zero :=
        totFiltCpx_bounded hopfDoubleCpx 1 0 u (by omega) hu.1
      change v = (totObj hopfDoubleCpx 0).zero at hv
      rw [hu0, hv]; rfl)

private theorem hopfIso300_isIso : IsAbIso hopfIso300 := by
  apply ab_iso_of_ker_zero
  · intro e he
    induction e using Quot.ind with | _ xc =>
    rcases xc with ⟨x, _⟩
    have hx0 : x = (totObj hopfDoubleCpx 0).zero := by
      funext i; funext hi
      match i with
      | 0 => exact he
      | _ + 1 => omega
    apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
    rw [hx0]; exact (pageDSub hopfTot 3 0 0).zero_mem
  · intro a
    let x : (totObj hopfDoubleCpx 0).Carrier := fun i hi =>
      match i with
      | 0 => a
      | _ + 1 => absurd hi (by omega)
    have hxZ : InPageZ hopfTot 3 0 0 x :=
      ⟨(totFiltCpx hopfDoubleCpx).filt_zero 0 x, by
        change ((totFiltCpx hopfDoubleCpx).filt 3 1).mem ((totD hopfDoubleCpx 0).toFun x)
        rw [hopfTot_d0_zero x]; exact ((totFiltCpx hopfDoubleCpx).filt 3 1).zero_mem⟩
    exact ⟨pageProj hopfTot 3 0 0 x hxZ, rfl⟩

private def hopfIso323 : AbHom (pageAb hopfTot 3 2 3) intAbGrp :=
  subquotLift (pageZSub hopfTot 3 2 3) (pageDSub hopfTot 3 2 3)
    (fun x _ => (x : (totObj hopfDoubleCpx 3).Carrier) 2 (by omega))
    rfl
    (fun _ _ => rfl)
    (fun {x} _ hxD => by
      rcases hxD with ⟨u, v, hu, hv, rfl⟩
      have hu2 : (u : (totObj hopfDoubleCpx 3).Carrier) 2 (by omega) = (0 : Int) :=
        hu.1 2 (by omega) (by omega)
      rcases hv with ⟨_, y, _, rfl⟩
      have hdy0 : (totD hopfDoubleCpx 2).toFun y = (totObj hopfDoubleCpx 3).zero :=
        hopfTot_d2_zero y
      change Int.add ((u : (totObj hopfDoubleCpx 3).Carrier) 2 (by omega))
        ((totD hopfDoubleCpx 2).toFun y 2 (by omega)) = (0 : Int)
      rw [hu2, hdy0]; rfl)

private theorem hopfIso323_isIso : IsAbIso hopfIso323 := by
  apply ab_iso_of_ker_zero
  · intro e he
    induction e using Quot.ind with | _ xc =>
    rcases xc with ⟨x, _⟩
    have hx0 : x = (totObj hopfDoubleCpx 3).zero := by
      funext i; funext hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => exact he
      | 3 => rfl
      | _ + 4 => omega
    apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
    rw [hx0]; exact (pageDSub hopfTot 3 2 3).zero_mem
  · intro a
    let x : (totObj hopfDoubleCpx 3).Carrier := fun i hi =>
      match i with
      | 0 => ()
      | 1 => ()
      | 2 => a
      | 3 => ()
      | _ + 4 => absurd hi (by omega)
    have hxZ : InPageZ hopfTot 3 2 3 x :=
      ⟨fun i hi hi2 => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | _ + 2 => omega,
       by
         change ((totFiltCpx hopfDoubleCpx).filt 5 4).mem ((totD hopfDoubleCpx 3).toFun x)
         rw [hopfTot_d3_zero x]; exact ((totFiltCpx hopfDoubleCpx).filt 5 4).zero_mem⟩
    exact ⟨pageProj hopfTot 3 2 3 x hxZ, rfl⟩

/-! ## Section 6: Assembly of `OMA.solution` -/

private theorem main_part1 (FC : FilteredCochainCpx) :
    ∃ (H : Nat → AbGrp)
      (hProj : ∀ n x, IsCocycle FC.cpx n x → (H n).Carrier)
      (E : Nat → Nat → Nat → AbGrp)
      (eProj : ∀ r p n x, InPageZ FC r p n x → (E r p n).Carrier)
      (dPage : ∀ r p n, AbHom (E r p n) (E r (p + r) (n + 1))),
      (∀ n, IsCohomology FC.cpx n (H n) (hProj n)) ∧
      (∀ r p n, IsPage FC r p n (E r p n) (eProj r p n)) ∧
      (∀ p : Nat,
        ∃ (QC : CochainCpx) (qMap : ∀ n, AbHom (FC.cpx.obj n) (QC.obj n))
          (QH : Nat → AbGrp) (qhProj : ∀ n x, IsCocycle QC n x → (QH n).Carrier)
          (qHMap : ∀ n, AbHom (H n) (QH n)),
          (∀ n, IsAbQuot (FC.cpx.obj n) (FC.filt p n) (QC.obj n) (qMap n)) ∧
          (∀ n x, (qMap (n + 1)).toFun ((FC.cpx.d n).toFun x) = (QC.d n).toFun ((qMap n).toFun x)) ∧
          (∀ n, IsCohomology QC n (QH n) (qhProj n)) ∧
          (∀ n x hx hqx, (qHMap n).toFun (hProj n x hx) = qhProj n ((qMap n).toFun x) hqx) ∧
          (∀ n c, InCohomFilt FC p n (H n) (hProj n) c ↔ (qHMap n).toFun c = (QH n).zero)) ∧
      (∀ r p n x hx hdx,
        (dPage r p n).toFun (eProj r p n x hx) = eProj r (p + r) (n + 1) ((FC.cpx.d n).toFun x) hdx) ∧
      (∀ r p n e, (dPage r (p + r) (n + 1)).toFun ((dPage r p n).toFun e) = (E r (p + r + r) (n + 2)).zero) ∧
      (∀ r p n,
        ∃ (kerE imE : Subgrp (E r p n)) (HE : AbGrp)
          (heProj : ∀ e, kerE.mem e → HE.Carrier) (iso : AbHom (E (r + 1) p n) HE),
          (∀ e, kerE.mem e ↔ (dPage r p n).toFun e = (E r (p + r) (n + 1)).zero) ∧
          (∀ e, imE.mem e ↔
            e = (E r p n).zero ∨
            ∃ (p' m : Nat) (hp : p' + r = p) (hn : m + 1 = n) (y : (E r p' m).Carrier),
              (hp ▸ hn ▸ (dPage r p' m).toFun y) = e) ∧
          IsSubquot (E r p n) kerE imE HE heProj ∧
          IsAbIso iso) ∧
      (IsBoundedFilt FC →
        (∀ n c, InCohomFilt FC 0 n (H n) (hProj n) c) ∧
        (∀ n c, InCohomFilt FC (n + 1) n (H n) (hProj n) c → c = (H n).zero) ∧
        (∀ r p n, p ≤ n → p < r → n - p + 1 < r →
          (∀ e, (dPage r p n).toFun e = (E r (p + r) (n + 1)).zero) ∧
          ∃ (Fp Fp1 : Subgrp (H n)) (grH : AbGrp)
            (grProj : ∀ c, Fp.mem c → grH.Carrier) (convIso : AbHom (E r p n) grH),
            (∀ c, Fp.mem c ↔ InCohomFilt FC p n (H n) (hProj n) c) ∧
            (∀ c, Fp1.mem c ↔ InCohomFilt FC (p + 1) n (H n) (hProj n) c) ∧
            IsSubquot (H n) Fp Fp1 grH grProj ∧
            IsAbIso convIso ∧
            (∀ x (hxZ : InPageZ FC r p n x) (hxC : IsCocycle FC.cpx n x)
               (hxF : Fp.mem (hProj n x hxC)),
              convIso.toFun (eProj r p n x hxZ) = grProj (hProj n x hxC) hxF))) := by
  refine ⟨cohomAb FC.cpx, cohomProj FC.cpx, pageAb FC, pageProj FC, pageDiff FC,
    cohomAb_isCohom FC.cpx, pageAb_isPage FC, ?_, ?_, pageDiff_sq FC, ?_, ?_⟩
  · intro p
    refine ⟨quotCpx FC p, fun n => quotProj (FC.cpx.obj n) (FC.filt p n),
      cohomAb (quotCpx FC p), cohomProj (quotCpx FC p), quotCohomMap FC p,
      fun n => quotAb_isQuot (FC.cpx.obj n) (FC.filt p n),
      fun _ _ => rfl,
      cohomAb_isCohom (quotCpx FC p),
      fun _ _ _ _ => rfl,
      skeletal_kernel_iff FC p⟩
  · intro r p n x hx hdx; rfl
  · intro r p n
    exact ⟨pageKerSub FC r p n, pageImSub FC r p n, pageCohomAb FC r p n,
      pageCohomProj FC r p n, pageCohomMap FC r p n,
      fun _ => Iff.rfl, fun _ => Iff.rfl,
      subquotAb_isSubquot _ _ _, pageCohomMap_isIso FC r p n⟩
  · intro hB
    refine ⟨?_, ?_, ?_⟩
    · intro n c
      induction c using Quot.ind with | _ xc =>
      exact ⟨xc.val, xc.property, FC.filt_zero n xc.val, rfl⟩
    · intro n c ⟨x, hx, hfx, hcx⟩
      rw [← hcx]
      have hx0 : x = (FC.cpx.obj n).zero := hB (n + 1) n x (by omega) hfx
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      rw [hx0]; exact (cobdrySub FC.cpx n).zero_mem
    · intro r p n hpn hr1 hr2
      refine ⟨?_, cohomFiltSub FC p n, cohomFiltSub FC (p + 1) n, grCohomAb FC p n,
        grCohomProj FC p n, boundedConvMap FC hB r p n hpn hr1 hr2,
        fun _ => Iff.rfl, fun _ => Iff.rfl, subquotAb_isSubquot _ _ _,
        boundedConvMap_isIso FC hB r p n hpn hr1 hr2, fun _ _ _ _ => rfl⟩
      intro e
      induction e using Quot.ind with | _ xc =>
      apply ((subquotAb_isSubquot _ _ _).ker_iff _).mpr
      rw [bounded_pageZ_isCocycle FC hB hpn hr2 xc.property]
      exact (pageDSub FC r (p + r) (n + 1)).zero_mem

private theorem main_part2 (K : DoubleCpx) :
    ∃ (Tot : FilteredCochainCpx),
      IsBoundedFilt Tot ∧
      ∃ (E0 E1 E2 : Nat → Nat → AbGrp)
        (e0Proj : ∀ p q x, InPageZ Tot 0 p (p + q) x → (E0 p q).Carrier)
        (e1Proj : ∀ p q x, InPageZ Tot 1 p (p + q) x → (E1 p q).Carrier)
        (e2Proj : ∀ p q x, InPageZ Tot 2 p (p + q) x → (E2 p q).Carrier)
        (d0 : ∀ p q, AbHom (E0 p q) (E0 p (q + 1)))
        (d1 : ∀ p q, AbHom (E1 p q) (E1 (p + 1) q))
        (HvCpx : Nat → CochainCpx)
        (hvProj : ∀ p q x, IsCocycle (vertCpx K p) q x → ((HvCpx q).obj p).Carrier)
        (HhHv : Nat → Nat → AbGrp)
        (hhProj : ∀ p q y, IsCocycle (HvCpx q) p y → (HhHv p q).Carrier)
        (iso0 : ∀ p q, AbHom (E0 p q) (K.obj p q))
        (iso1 : ∀ p q, AbHom (E1 p q) ((HvCpx q).obj p))
        (iso2 : ∀ p q, AbHom (E2 p q) (HhHv p q)),
        (∀ p q, IsPage Tot 0 p (p + q) (E0 p q) (e0Proj p q)) ∧
        (∀ p q, IsPage Tot 1 p (p + q) (E1 p q) (e1Proj p q)) ∧
        (∀ p q, IsPage Tot 2 p (p + q) (E2 p q) (e2Proj p q)) ∧
        (∀ p q, IsCohomology (vertCpx K p) q ((HvCpx q).obj p) (hvProj p q)) ∧
        (∀ p q, IsCohomology (HvCpx q) p (HhHv p q) (hhProj p q)) ∧
        (∀ p q x (hx : InPageZ Tot 0 p (p + q) x)
           (hdx : InPageZ Tot 0 p (p + (q + 1)) ((Tot.cpx.d (p + q)).toFun x)),
          (d0 p q).toFun (e0Proj p q x hx) = e0Proj p (q + 1) ((Tot.cpx.d (p + q)).toFun x) hdx) ∧
        (∀ p q x (hx : InPageZ Tot 1 p (p + q) x)
           (hdx : InPageZ Tot 1 (p + 1) ((p + 1) + q) ((Nat.succ_add p q).symm ▸ (Tot.cpx.d (p + q)).toFun x)),
          (d1 p q).toFun (e1Proj p q x hx) =
            e1Proj (p + 1) q ((Nat.succ_add p q).symm ▸ (Tot.cpx.d (p + q)).toFun x) hdx) ∧
        (∀ p q, IsAbIso (iso0 p q)) ∧
        (∀ p q e, (iso0 p (q + 1)).toFun ((d0 p q).toFun e) = (K.dv p q).toFun ((iso0 p q).toFun e)) ∧
        (∀ p q, IsAbIso (iso1 p q)) ∧
        (∀ p q e, (iso1 (p + 1) q).toFun ((d1 p q).toFun e) = ((HvCpx q).d p).toFun ((iso1 p q).toFun e)) ∧
        (∀ p q, IsAbIso (iso2 p q)) ∧
        (∀ p q x hx hdx,
          ((HvCpx q).d p).toFun (hvProj p q x hx) = hvProj (p + 1) q ((K.dh p q).toFun x) hdx) := by
  refine ⟨totFiltCpx K, totFiltCpx_bounded K,
    fun p q => pageAb (totFiltCpx K) 0 p (p + q),
    fun p q => pageAb (totFiltCpx K) 1 p (p + q),
    fun p q => pageAb (totFiltCpx K) 2 p (p + q),
    fun p q => pageProj (totFiltCpx K) 0 p (p + q),
    fun p q => pageProj (totFiltCpx K) 1 p (p + q),
    fun p q => pageProj (totFiltCpx K) 2 p (p + q),
    fun p q => pageDiff (totFiltCpx K) 0 p (p + q),
    totD1 K,
    vertCohomCpx K,
    fun p q => cohomProj (vertCpx K p) q,
    fun p q => cohomAb (vertCohomCpx K q) p,
    fun p q => cohomProj (vertCohomCpx K q) p,
    totIso0 K, totIso1 K, totIso2 K,
    fun p q => pageAb_isPage (totFiltCpx K) 0 p (p + q),
    fun p q => pageAb_isPage (totFiltCpx K) 1 p (p + q),
    fun p q => pageAb_isPage (totFiltCpx K) 2 p (p + q),
    fun p q => cohomAb_isCohom (vertCpx K p) q,
    fun p q => cohomAb_isCohom (vertCohomCpx K q) p,
    fun _ _ _ _ _ => rfl,
    totD1_proj K,
    totIso0_isIso K, totIso0_comm K,
    totIso1_isIso K, totIso1_comm K,
    totIso2_isIso K,
    fun _ _ _ _ _ => rfl⟩

private theorem main_part3_functoriality (FC FD : FilteredCochainCpx) (φ : FilteredCochainMap FC FD) :
    ∃ (HC HD : Nat → AbGrp)
      (hC : ∀ n x, IsCocycle FC.cpx n x → (HC n).Carrier)
      (hD : ∀ n x, IsCocycle FD.cpx n x → (HD n).Carrier)
      (φH : ∀ n, AbHom (HC n) (HD n))
      (EC ED : Nat → Nat → Nat → AbGrp)
      (eC : ∀ r p n x, InPageZ FC r p n x → (EC r p n).Carrier)
      (eD : ∀ r p n x, InPageZ FD r p n x → (ED r p n).Carrier)
      (dC : ∀ r p n, AbHom (EC r p n) (EC r (p + r) (n + 1)))
      (dD : ∀ r p n, AbHom (ED r p n) (ED r (p + r) (n + 1)))
      (φE : ∀ r p n, AbHom (EC r p n) (ED r p n)),
      (∀ n, IsCohomology FC.cpx n (HC n) (hC n)) ∧
      (∀ n, IsCohomology FD.cpx n (HD n) (hD n)) ∧
      (∀ n x hx hfx, (φH n).toFun (hC n x hx) = hD n ((φ.f n).toFun x) hfx) ∧
      (∀ p n c, InCohomFilt FC p n (HC n) (hC n) c →
        InCohomFilt FD p n (HD n) (hD n) ((φH n).toFun c)) ∧
      (∀ r p n, IsPage FC r p n (EC r p n) (eC r p n)) ∧
      (∀ r p n, IsPage FD r p n (ED r p n) (eD r p n)) ∧
      (∀ r p n x hx hdx, (dC r p n).toFun (eC r p n x hx) = eC r (p + r) (n + 1) ((FC.cpx.d n).toFun x) hdx) ∧
      (∀ r p n x hx hdx, (dD r p n).toFun (eD r p n x hx) = eD r (p + r) (n + 1) ((FD.cpx.d n).toFun x) hdx) ∧
      (∀ r p n x hx hfx, (φE r p n).toFun (eC r p n x hx) = eD r p n ((φ.f n).toFun x) hfx) ∧
      (∀ r p n e, (dD r p n).toFun ((φE r p n).toFun e) = (φE r (p + r) (n + 1)).toFun ((dC r p n).toFun e)) := by
  refine ⟨cohomAb FC.cpx, cohomAb FD.cpx, cohomProj FC.cpx, cohomProj FD.cpx, filtMapCohom φ,
    pageAb FC, pageAb FD, pageProj FC, pageProj FD, pageDiff FC, pageDiff FD, filtMapPage φ,
    cohomAb_isCohom FC.cpx, cohomAb_isCohom FD.cpx, fun _ _ _ _ => rfl, ?_,
    pageAb_isPage FC, pageAb_isPage FD, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, ?_⟩
  · intro p n c ⟨x, hx, hfx, hcx⟩
    rw [← hcx]
    exact ⟨(φ.f n).toFun x, filtMap_cocycle φ n x hx, φ.preserves_filt p n x hfx, rfl⟩
  · intro r p n e
    induction e using Quot.ind with | _ xc =>
    exact subquotProj_congr _ _ (φ.comm_d n xc.val).symm

private theorem main_part3_counterexample :
    ∃ (FC : FilteredCochainCpx) (σ : ∀ n, AbHom (FC.cpx.obj n) (FC.cpx.obj n)),
      IsBoundedFilt FC ∧
      (∀ n, IsAbIso (σ n)) ∧
      (∀ n x, (σ (n + 1)).toFun ((FC.cpx.d n).toFun x) = (FC.cpx.d n).toFun ((σ n).toFun x)) ∧
      ∀ (H : Nat → AbGrp) (hProj : ∀ n x, IsCocycle FC.cpx n x → (H n).Carrier)
        (σH : AbHom (H 1) (H 1)),
        (∀ n, IsCohomology FC.cpx n (H n) (hProj n)) →
        (∀ x hx hsx, σH.toFun (hProj 1 x hx) = hProj 1 ((σ 1).toFun x) hsx) →
        ∃ c : (H 1).Carrier,
          InCohomFilt FC 1 1 (H 1) (hProj 1) c ∧
          ¬ InCohomFilt FC 1 1 (H 1) (hProj 1) (σH.toFun c) := by
  refine ⟨swapCpx, swapAuto, ?_, ?_, ?_, ?_⟩
  · intro p n x hnp hx
    match p, n with
    | 0, _ => omega
    | 1, 0 => exact rfl
    | 1, _ + 1 => omega
    | _ + 2, 0 => exact rfl
    | _ + 2, 1 => exact hx
    | _ + 2, _ + 2 => exact rfl
  · intro n
    match n with
    | 0 => exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
    | 1 =>
        refine ⟨fun a b h => ?_, fun y => ⟨(y.2, y.1), rfl⟩⟩
        have h1 : a.2 = b.2 := congrArg Prod.fst h
        have h2 : a.1 = b.1 := congrArg Prod.snd h
        exact Prod.ext h2 h1
    | _ + 2 => exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  · intro n _
    match n with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  · intro H hProj σH hCoh hσH
    have hc_coc : IsCocycle swapCpx.cpx 1 ((0, 1) : Int × Int) := rfl
    have hsc_coc : IsCocycle swapCpx.cpx 1 ((1, 0) : Int × Int) := rfl
    refine ⟨hProj 1 (0, 1) hc_coc, ⟨(0, 1), hc_coc, rfl, rfl⟩, ?_⟩
    rw [hσH (0, 1) hc_coc hsc_coc]
    rintro ⟨x, hx, hfx, hxeq⟩
    have hneg_coc : IsCocycle swapCpx.cpx 1 (intProdAbGrp.neg (1, 0)) := rfl
    have hdiff_coc : IsCocycle swapCpx.cpx 1 (intProdAbGrp.add x (intProdAbGrp.neg (1, 0))) := rfl
    have hzero_neg : (H 1).add (hProj 1 (1, 0) hsc_coc) (hProj 1 (intProdAbGrp.neg (1, 0)) hneg_coc) =
        (H 1).zero := by
      have hsum := (hCoh 1).2.2 (1, 0) (intProdAbGrp.neg (1, 0)) hsc_coc hneg_coc rfl
      rw [← hsum]
      exact ((hCoh 1).2.1 _ rfl).mpr ⟨(), rfl⟩
    have hdiff_zero : hProj 1 (intProdAbGrp.add x (intProdAbGrp.neg (1, 0))) hdiff_coc = (H 1).zero := by
      have hadd := (hCoh 1).2.2 x (intProdAbGrp.neg (1, 0)) hx hneg_coc hdiff_coc
      change hProj 1 (intProdAbGrp.add x (intProdAbGrp.neg (1, 0))) hdiff_coc = _ at hadd
      rw [hadd, hxeq]; exact hzero_neg
    rcases ((hCoh 1).2.1 _ hdiff_coc).mp hdiff_zero with ⟨_, hy⟩
    have h1 : x.1 + (-1) = 0 := congrArg Prod.fst hy.symm
    change x.1 = 0 at hfx
    rw [hfx] at h1
    omega

private theorem main_part4 :
    ∃ (Tot : FilteredCochainCpx)
      (E : Nat → Nat → Nat → AbGrp)
      (eProj : ∀ r p n x, InPageZ Tot r p n x → (E r p n).Carrier)
      (dPage : ∀ r p n, AbHom (E r p n) (E r (p + r) (n + 1)))
      (iso0 : ∀ p q, AbHom (E 0 p (p + q)) (hopfDoubleCpx.obj p q)),
      IsBoundedFilt Tot ∧
      (∀ r p n, IsPage Tot r p n (E r p n) (eProj r p n)) ∧
      (∀ r p n x hx hdx,
        (dPage r p n).toFun (eProj r p n x hx) = eProj r (p + r) (n + 1) ((Tot.cpx.d n).toFun x) hdx) ∧
      (∀ p q, IsAbIso (iso0 p q)) ∧
      (∀ p q e, (iso0 p (q + 1)).toFun ((dPage 0 p (p + q)).toFun e) =
        (hopfDoubleCpx.dv p q).toFun ((iso0 p q).toFun e)) ∧
      IsAbIso (dPage 2 0 1) ∧
      (∃ e : (E 2 0 1).Carrier, (dPage 2 0 1).toFun e ≠ (E 2 2 2).zero) ∧
      (∀ e : (E 3 0 1).Carrier, e = (E 3 0 1).zero) ∧
      (∀ e : (E 3 2 2).Carrier, e = (E 3 2 2).zero) ∧
      (∃ iso00 : AbHom (E 3 0 0) intAbGrp, IsAbIso iso00) ∧
      (∃ iso21 : AbHom (E 3 2 3) intAbGrp, IsAbIso iso21) :=
  ⟨hopfTot, pageAb hopfTot, pageProj hopfTot, pageDiff hopfTot, totIso0 hopfDoubleCpx,
    totFiltCpx_bounded hopfDoubleCpx, pageAb_isPage hopfTot, fun _ _ _ _ _ _ => rfl,
    totIso0_isIso hopfDoubleCpx, totIso0_comm hopfDoubleCpx,
    hopf_d2_isIso, hopf_d2_nonzero, hopf_e3_01_zero, hopf_e3_22_zero,
    ⟨hopfIso300, hopfIso300_isIso⟩, ⟨hopfIso323, hopfIso323_isIso⟩⟩

end OMA.P_mo_309560

theorem OMA.solution : type_of% @OMA.S_mo_309560.main :=
  ⟨OMA.P_mo_309560.main_part1,
   OMA.P_mo_309560.main_part2,
   ⟨OMA.P_mo_309560.main_part3_functoriality, OMA.P_mo_309560.main_part3_counterexample⟩,
   OMA.P_mo_309560.main_part4⟩
