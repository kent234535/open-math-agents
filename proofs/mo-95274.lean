import OMAStatements.S_mo_95274

open OMA.S_mo_95274

namespace OMA.P_mo_95274

/-! ### Part 1: Elementary Group Lemmas -/

private theorem grp_mul_inv_cancel (G : Grp) (a : G.Carrier) :
    G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) (G.mul a (G.inv a))) =
      G.mul (G.inv (G.inv a)) (G.inv a) := by
    rw [← G.mul_assoc (G.inv a) a (G.inv a), G.inv_mul_cancel, G.one_mul]
  rw [← G.mul_assoc (G.inv (G.inv a)) (G.inv a) (G.mul a (G.inv a)),
    G.inv_mul_cancel, G.one_mul] at h1
  exact h1

private theorem grp_mul_one (G : Grp) (a : G.Carrier) :
    G.mul a G.one = a := by
  rw [← G.inv_mul_cancel a, ← G.mul_assoc, grp_mul_inv_cancel, G.one_mul]

private theorem grp_inv_inv (G : Grp) (a : G.Carrier) :
    G.inv (G.inv a) = a := by
  have h := congrArg (fun x => G.mul x a) (G.inv_mul_cancel (G.inv a))
  rw [G.mul_assoc, G.inv_mul_cancel, grp_mul_one, G.one_mul] at h
  exact h

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.inv_mul_cancel G.one
  rw [grp_mul_one] at h
  exact h

private theorem grp_inv_mul_rev (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.inv (G.mul a b)) (G.mul a b) =
      G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) := by
    rw [G.inv_mul_cancel, G.mul_assoc, ← G.mul_assoc (G.inv a) a b,
      G.inv_mul_cancel, G.one_mul, G.inv_mul_cancel]
  have h2 := congrArg (fun x => G.mul x (G.inv (G.mul a b))) h
  rw [G.mul_assoc, grp_mul_inv_cancel, grp_mul_one,
    G.mul_assoc, grp_mul_inv_cancel, grp_mul_one] at h2
  exact h2

/-! ### Part 2: Quotient Constructions, Actions, Fiber, Induction-Restriction, and Gluing -/

private theorem rel_equiv (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S) :
    Equivalence (Rel G H S act) where
  refl p := ⟨G.one, H.one_mem, by rw [grp_inv_one, grp_mul_one], (act.act_one p.2).symm⟩
  symm := by
    rintro p q ⟨h, hh, h1, h2⟩
    refine ⟨G.inv h, H.inv_mem h hh, ?_, ?_⟩
    · rw [h1, G.mul_assoc, grp_inv_inv, G.inv_mul_cancel, grp_mul_one]
    · rw [h2, ← act.act_mul (G.inv h) h (H.inv_mem h hh) hh p.2]
      have hinv : G.mul (G.inv h) h = G.one := G.inv_mul_cancel h
      have hact : ∀ (k : G.Carrier) (hk : H.mem k), k = G.one → act.act k hk p.2 = p.2 := by
        intro k hk heq
        subst heq
        exact act.act_one p.2
      exact (hact _ _ hinv).symm
  trans := by
    rintro p q r ⟨h1, hh1, hg1, hs1⟩ ⟨h2, hh2, hg2, hs2⟩
    refine ⟨G.mul h2 h1, H.mul_mem h2 h1 hh2 hh1, ?_, ?_⟩
    · rw [hg2, hg1, grp_inv_mul_rev, G.mul_assoc]
    · rw [hs2, hs1, act.act_mul]

private theorem cosetRel_equiv (G : Grp) (H : SubGrp G) :
    Equivalence (CosetRel G H) where
  refl g := by
    unfold CosetRel
    rw [G.inv_mul_cancel]
    exact H.one_mem
  symm := by
    intro g1 g2 h
    unfold CosetRel at h ⊢
    have hinv := H.inv_mem _ h
    rw [grp_inv_mul_rev, grp_inv_inv] at hinv
    exact hinv
  trans := by
    intro g1 g2 g3 h12 h23
    unfold CosetRel at h12 h23 ⊢
    have hm := H.mul_mem _ _ h23 h12
    rw [G.mul_assoc, ← G.mul_assoc g2 (G.inv g2) g1, grp_mul_inv_cancel, G.one_mul] at hm
    exact hm

private theorem coset_exact (G : Grp) (H : SubGrp G) {g1 g2 : G.Carrier}
    (heq : mkCoset G H g1 = mkCoset G H g2) : CosetRel G H g1 g2 := by
  let P : CosetSpace G H → Prop :=
    Quot.lift (fun g => CosetRel G H g g2) (fun a b hab =>
      propext ⟨fun ha => (cosetRel_equiv G H).trans ((cosetRel_equiv G H).symm hab) ha,
               fun hb => (cosetRel_equiv G H).trans hab hb⟩)
  have h1 : P (mkCoset G H g1) = P (mkCoset G H g2) := congrArg P heq
  exact h1.mpr ((cosetRel_equiv G H).refl g2)

private theorem mkBundle_twist (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S)
    (g h : G.Carrier) (hh : H.mem h) (s : S) :
    mkBundle G H S act (G.mul g h) s = mkBundle G H S act g (act.act h hh s) := by
  apply Quot.sound
  refine ⟨h, hh, ?_, rfl⟩
  rw [G.mul_assoc, grp_mul_inv_cancel, grp_mul_one]

private theorem act_congr (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S)
    {h1 h2 : G.Carrier} (hh1 : H.mem h1) (hh2 : H.mem h2) (heq : h1 = h2) (s : S) :
    act.act h1 hh1 s = act.act h2 hh2 s := by
  subst heq
  rfl

private def bundleGAct (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S) :
    GroupAction G (AssocBundle G H S act) where
  act g' := Quot.lift (fun p => mkBundle G H S act (G.mul g' p.1) p.2) (by
    rintro p q ⟨h, hh, h1, h2⟩
    apply Quot.sound
    refine ⟨h, hh, ?_, h2⟩
    rw [h1, G.mul_assoc])
  act_one p := by
    induction p using Quot.ind with
    | _ q => exact congrArg (fun x => mkBundle G H S act x q.2) (G.one_mul q.1)
  act_mul g1 g2 p := by
    induction p using Quot.ind with
    | _ q => exact congrArg (fun x => mkBundle G H S act x q.2) (G.mul_assoc g1 g2 q.1)

private def cosetGAct (G : Grp) (H : SubGrp G) : GroupAction G (CosetSpace G H) where
  act g' := Quot.lift (fun g => mkCoset G H (G.mul g' g)) (by
    intro a b hab
    apply Quot.sound
    unfold CosetRel at hab ⊢
    rw [grp_inv_mul_rev, G.mul_assoc, ← G.mul_assoc (G.inv g') g' a,
      G.inv_mul_cancel, G.one_mul]
    exact hab)
  act_one x := by
    induction x using Quot.ind with
    | _ g => exact congrArg (mkCoset G H) (G.one_mul g)
  act_mul g1 g2 x := by
    induction x using Quot.ind with
    | _ g => exact congrArg (mkCoset G H) (G.mul_assoc g1 g2 g)

private def bundleProj (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S) :
    AssocBundle G H S act → CosetSpace G H :=
  Quot.lift (fun p => mkCoset G H p.1) (by
    rintro p q ⟨h, hh, h1, _⟩
    apply Quot.sound
    unfold CosetRel
    rw [h1, grp_inv_mul_rev, grp_inv_inv, G.mul_assoc, G.inv_mul_cancel, grp_mul_one]
    exact hh)

private theorem bundleProj_equivariant (G : Grp) (H : SubGrp G) (S : Type)
    (act : LeftAction G H S) (g' : G.Carrier) (p : AssocBundle G H S act) :
    bundleProj G H S act ((bundleGAct G H S act).act g' p) =
      (cosetGAct G H).act g' (bundleProj G H S act p) := by
  induction p using Quot.ind with
  | _ q => rfl

private theorem coset_one_mem (G : Grp) (H : SubGrp G) {g : G.Carrier}
    (h : mkCoset G H g = mkCoset G H G.one) : H.mem g := by
  have hrel := coset_exact G H h
  unfold CosetRel at hrel
  rw [grp_inv_one, G.one_mul] at hrel
  exact hrel

private theorem prop_hfunext {P Q : Prop} {β : Type} {f : P → β} {g : Q → β}
    (hpq : P = Q) (h : ∀ (hp : P) (hq : Q), f hp = g hq) : HEq f g := by
  cases hpq
  exact heq_of_eq (funext fun hp => h hp hp)

private def fromFiberMap (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S)
    (p : { p : AssocBundle G H S act // bundleProj G H S act p = mkCoset G H G.one }) : S :=
  Quot.hrecOn (motive := fun q => bundleProj G H S act q = mkCoset G H G.one → S)
    p.1
    (fun pair hproj => act.act pair.1 (coset_one_mem G H hproj) pair.2)
    (by
      rintro ⟨g1, s1⟩ ⟨g2, s2⟩ ⟨h, hh, hg, hs⟩
      have hq : Quot.mk (Rel G H S act) (g1, s1) = Quot.mk (Rel G H S act) (g2, s2) :=
        Quot.sound ⟨h, hh, hg, hs⟩
      dsimp only at hg hs
      exact prop_hfunext (by rw [hq]) (fun hp1 hp2 => by
        dsimp only
        have hm1 : H.mem g1 := coset_one_mem G H hp1
        have hm2 : H.mem g2 := coset_one_mem G H hp2
        rw [hs, ← act.act_mul g2 h hm2 hh s1]
        apply act_congr G H S act hm1 (H.mul_mem g2 h hm2 hh)
        rw [hg, G.mul_assoc, G.inv_mul_cancel, grp_mul_one]))
    p.2

private def transCocycle (G : Grp) (H : SubGrp G) (atlas : LocalSectionAtlas G H)
    (i j : atlas.Idx) (x : CosetSpace G H) (hi : atlas.openSet i x) (hj : atlas.openSet j x) :
    { g : G.Carrier // H.mem g } :=
  ⟨G.mul (G.inv (atlas.sectionMap i ⟨x, hi⟩)) (atlas.sectionMap j ⟨x, hj⟩), by
    have heq : mkCoset G H (atlas.sectionMap j ⟨x, hj⟩) =
        mkCoset G H (atlas.sectionMap i ⟨x, hi⟩) := by
      rw [atlas.section_proj j ⟨x, hj⟩, atlas.section_proj i ⟨x, hi⟩]
    exact coset_exact G H heq⟩

private def localTriv (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S)
    (atlas : LocalSectionAtlas G H) (i : atlas.Idx)
    (u : { x : CosetSpace G H // atlas.openSet i x } × S) :
    { p : AssocBundle G H S act // atlas.openSet i (bundleProj G H S act p) } :=
  ⟨mkBundle G H S act (atlas.sectionMap i u.1) u.2, by
    change atlas.openSet i (mkCoset G H (atlas.sectionMap i u.1))
    rw [atlas.section_proj i u.1]
    exact u.1.2⟩

private def localInvTrivFiber (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S)
    (atlas : LocalSectionAtlas G H) (i : atlas.Idx)
    (p : AssocBundle G H S act) (hp : atlas.openSet i (bundleProj G H S act p)) : S :=
  Quot.hrecOn (motive := fun q => atlas.openSet i (bundleProj G H S act q) → S)
    p
    (fun pair hopen =>
      let σ := atlas.sectionMap i ⟨mkCoset G H pair.1, hopen⟩
      have hmem : H.mem (G.mul (G.inv σ) pair.1) := by
        have heq : mkCoset G H pair.1 = mkCoset G H σ := by
          rw [atlas.section_proj i ⟨mkCoset G H pair.1, hopen⟩]
        exact coset_exact G H heq
      act.act (G.mul (G.inv σ) pair.1) hmem pair.2)
    (by
      rintro ⟨g1, s1⟩ ⟨g2, s2⟩ ⟨h, hh, hg, hs⟩
      have hq : Quot.mk (Rel G H S act) (g1, s1) = Quot.mk (Rel G H S act) (g2, s2) :=
        Quot.sound ⟨h, hh, hg, hs⟩
      dsimp only at hg hs
      exact prop_hfunext (by rw [hq]) (fun ho1 ho2 => by
        dsimp only
        have hcos : mkCoset G H g1 = mkCoset G H g2 := congrArg (bundleProj G H S act) hq
        let σ1 := atlas.sectionMap i ⟨mkCoset G H g1, ho1⟩
        let σ2 := atlas.sectionMap i ⟨mkCoset G H g2, ho2⟩
        have hσ : σ1 = σ2 := by
          dsimp only [σ1, σ2]
          congr 1
          exact Subtype.ext hcos
        have hm1 : H.mem (G.mul (G.inv σ1) g1) :=
          coset_exact G H (atlas.section_proj i ⟨mkCoset G H g1, ho1⟩).symm
        have hm2 : H.mem (G.mul (G.inv σ2) g2) :=
          coset_exact G H (atlas.section_proj i ⟨mkCoset G H g2, ho2⟩).symm
        rw [hs, ← act.act_mul (G.mul (G.inv σ2) g2) h hm2 hh s1]
        apply act_congr G H S act hm1 (H.mul_mem _ _ hm2 hh)
        rw [hσ, hg, G.mul_assoc, G.mul_assoc, G.inv_mul_cancel, grp_mul_one]))
    hp

private def localInvTriv (G : Grp) (H : SubGrp G) (S : Type) (act : LeftAction G H S)
    (atlas : LocalSectionAtlas G H) (i : atlas.Idx)
    (q : { p : AssocBundle G H S act // atlas.openSet i (bundleProj G H S act p) }) :
    { x : CosetSpace G H // atlas.openSet i x } × S :=
  (⟨bundleProj G H S act q.1, q.2⟩, localInvTrivFiber G H S act atlas i q.1 q.2)

/-! ### Part 3: Invariant Subring Construction -/

private def invSubringCRing (G : Grp) (H : SubGrp G) (A : CRing) (ract : RingAction G H A) :
    CRing where
  Carrier := { a : A.Carrier // ∀ h hh, ract.act h hh a = a }
  zero := ⟨A.zero, fun h hh => ract.act_zero h hh⟩
  one := ⟨A.one, fun h hh => ract.act_one_ring h hh⟩
  add x y := ⟨A.add x.1 y.1, fun h hh => by rw [ract.act_add, x.2 h hh, y.2 h hh]⟩
  neg x := ⟨A.neg x.1, fun h hh => by rw [ract.act_neg, x.2 h hh]⟩
  mul x y := ⟨A.mul x.1 y.1, fun h hh => by rw [ract.act_mul_ring, x.2 h hh, y.2 h hh]⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (A.zero_add x.1)
  add_neg x := Subtype.ext (A.add_neg x.1)
  add_comm x y := Subtype.ext (A.add_comm x.1 y.1)
  mul_assoc x y z := Subtype.ext (A.mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (A.one_mul x.1)
  mul_comm x y := Subtype.ext (A.mul_comm x.1 y.1)
  left_distrib x y z := Subtype.ext (A.left_distrib x.1 y.1 z.1)

private theorem ringHom_ext {R A : CRing} {f g : RingHom R A}
    (h : ∀ r, f.toFun r = g.toFun r) : f = g := by
  cases f
  cases g
  have hf : _ = _ := funext h
  cases hf
  rfl

/-! ### Part 4: Elementary Commutative Ring / Discrete Field Lemmas and `SL₂(F) / B` -/

private theorem cr_add_zero (R : CRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem cr_neg_add (R : CRing) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem cr_add_left_cancel (R : CRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (fun x => R.add (R.neg a) x) h
  rw [← R.add_assoc, ← R.add_assoc, cr_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem cr_neg_zero (R : CRing) : R.neg R.zero = R.zero := by
  apply cr_add_left_cancel R (a := R.zero)
  rw [R.add_neg, R.zero_add]

private theorem cr_neg_neg (R : CRing) (a : R.Carrier) : R.neg (R.neg a) = a := by
  apply cr_add_left_cancel R (a := R.neg a)
  rw [R.add_neg, cr_neg_add]

private theorem cr_neg_add_distrib (R : CRing) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply cr_add_left_cancel R (a := R.add a b)
  rw [R.add_neg, R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b),
    R.add_comm b (R.neg a), R.add_assoc (R.neg a) b (R.neg b),
    R.add_neg, cr_add_zero, R.add_neg]

private theorem cr_mul_one (R : CRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem cr_right_distrib (R : CRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem cr_mul_zero (R : CRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply cr_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, cr_add_zero]

private theorem cr_zero_mul (R : CRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cr_mul_zero]

private theorem cr_mul_neg (R : CRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply cr_add_left_cancel R (a := R.mul a b)
  rw [← R.left_distrib, R.add_neg, cr_mul_zero, R.add_neg]

private theorem cr_neg_mul (R : CRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, cr_mul_neg, R.mul_comm]

private theorem cr_neg_mul_neg (R : CRing) (a b : R.Carrier) :
    R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [cr_neg_mul, cr_mul_neg, cr_neg_neg]

private theorem cr_add_add_add_comm (R : CRing) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem df_inv_mul_cancel (F : DiscreteField) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem df_mul_ne_zero (F : DiscreteField) {a b : F.Carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro hab
  have h1 := congrArg (fun x => F.mul (F.inv a) x) hab
  rw [← F.mul_assoc, df_inv_mul_cancel F ha, F.one_mul, cr_mul_zero F.toCRing] at h1
  exact hb h1

private theorem df_mul_eq_one_left_ne_zero (F : DiscreteField) {a b : F.Carrier}
    (h : F.mul a b = F.one) : a ≠ F.zero := by
  intro ha
  rw [ha, cr_zero_mul F.toCRing] at h
  exact F.zero_ne_one h

private theorem df_inv_mul (F : DiscreteField) {a b : F.Carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  have hab : F.mul a b ≠ F.zero := df_mul_ne_zero F ha hb
  have h1 : F.mul (F.mul a b) (F.inv (F.mul a b)) =
      F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b)) := by
    rw [F.mul_inv_cancel _ hab]
    rw [F.mul_assoc, ← F.mul_assoc b (F.inv a) (F.inv b), F.mul_comm b (F.inv a),
      F.mul_assoc (F.inv a) b (F.inv b), F.mul_inv_cancel b hb, cr_mul_one F.toCRing,
      F.mul_inv_cancel a ha]
  have h2 := congrArg (fun x => F.mul (F.inv (F.mul a b)) x) h1
  rw [← F.mul_assoc, df_inv_mul_cancel F hab, F.one_mul,
    ← F.mul_assoc, df_inv_mul_cancel F hab, F.one_mul] at h2
  exact h2

private theorem df_cancel_ratio (F : DiscreteField) {x y t : F.Carrier}
    (hy : y ≠ F.zero) (ht : t ≠ F.zero) :
    F.mul (F.mul x t) (F.inv (F.mul y t)) = F.mul x (F.inv y) := by
  rw [df_inv_mul F hy ht, F.mul_assoc, ← F.mul_assoc t (F.inv y) (F.inv t),
    F.mul_comm t (F.inv y), F.mul_assoc (F.inv y) t (F.inv t),
    F.mul_inv_cancel t ht, cr_mul_one F.toCRing]

private def inv2 (F : DiscreteField) (m : Mat2 F) : Mat2 F where
  a := m.d
  b := F.neg m.b
  c := F.neg m.c
  d := m.a

private theorem mat2_ext {F : DiscreteField} {m n : Mat2 F}
    (ha : m.a = n.a) (hb : m.b = n.b) (hc : m.c = n.c) (hd : m.d = n.d) : m = n := by
  cases m
  cases n
  cases ha; cases hb; cases hc; cases hd
  rfl

private theorem mul2_assoc (F : DiscreteField) (x y z : Mat2 F) :
    mul2 F (mul2 F x y) z = mul2 F x (mul2 F y z) := by
  let R := F.toCRing
  apply mat2_ext
  · dsimp only [mul2]
    rw [cr_right_distrib R, cr_right_distrib R, R.left_distrib, R.left_distrib,
      R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc, cr_add_add_add_comm R]
  · dsimp only [mul2]
    rw [cr_right_distrib R, cr_right_distrib R, R.left_distrib, R.left_distrib,
      R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc, cr_add_add_add_comm R]
  · dsimp only [mul2]
    rw [cr_right_distrib R, cr_right_distrib R, R.left_distrib, R.left_distrib,
      R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc, cr_add_add_add_comm R]
  · dsimp only [mul2]
    rw [cr_right_distrib R, cr_right_distrib R, R.left_distrib, R.left_distrib,
      R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc, cr_add_add_add_comm R]

private theorem id2_mul2 (F : DiscreteField) (m : Mat2 F) :
    mul2 F (id2 F) m = m := by
  let R := F.toCRing
  apply mat2_ext <;> dsimp only [mul2, id2]
  · rw [R.one_mul, cr_zero_mul R, cr_add_zero R]
  · rw [R.one_mul, cr_zero_mul R, cr_add_zero R]
  · rw [cr_zero_mul R, R.one_mul, R.zero_add]
  · rw [cr_zero_mul R, R.one_mul, R.zero_add]

private theorem det2_id2 (F : DiscreteField) : det2 F (id2 F) = F.one := by
  let R := F.toCRing
  dsimp only [det2, id2]
  rw [R.one_mul, cr_zero_mul R, cr_neg_zero R, cr_add_zero R]

private theorem det2_inv2 (F : DiscreteField) (m : Mat2 F) :
    det2 F (inv2 F m) = det2 F m := by
  let R := F.toCRing
  dsimp only [det2, inv2]
  rw [R.mul_comm m.d m.a, cr_neg_mul_neg R]

private theorem inv2_mul2 (F : DiscreteField) (m : Mat2 F) (hdet : det2 F m = F.one) :
    mul2 F (inv2 F m) m = id2 F := by
  let R := F.toCRing
  apply mat2_ext <;> dsimp only [mul2, inv2, id2]
  · rw [R.mul_comm m.d m.a, cr_neg_mul R]
    exact hdet
  · rw [R.mul_comm m.d m.b, cr_neg_mul R, R.add_neg]
  · rw [cr_neg_mul R, R.mul_comm m.c m.a, cr_neg_add R]
  · rw [cr_neg_mul R, R.mul_comm m.c m.b, R.add_comm]
    exact hdet

private theorem det2_mul2 (F : DiscreteField) (m n : Mat2 F) :
    det2 F (mul2 F m n) = F.mul (det2 F m) (det2 F n) := by
  let R := F.toCRing
  dsimp only [det2, mul2]
  -- Expand LHS: (ma*na + mb*nc)*(mc*nb + md*nd) - (ma*nb + mb*nd)*(mc*na + md*nc)
  have hL1 : R.mul (R.add (R.mul m.a n.a) (R.mul m.b n.c))
                   (R.add (R.mul m.c n.b) (R.mul m.d n.d)) =
      R.add (R.add (R.mul (R.mul m.a n.a) (R.mul m.c n.b))
                   (R.mul (R.mul m.a n.a) (R.mul m.d n.d)))
            (R.add (R.mul (R.mul m.b n.c) (R.mul m.c n.b))
                   (R.mul (R.mul m.b n.c) (R.mul m.d n.d))) := by
    rw [cr_right_distrib R, R.left_distrib, R.left_distrib]
  have hL2 : R.mul (R.add (R.mul m.a n.b) (R.mul m.b n.d))
                   (R.add (R.mul m.c n.a) (R.mul m.d n.c)) =
      R.add (R.add (R.mul (R.mul m.a n.b) (R.mul m.c n.a))
                   (R.mul (R.mul m.a n.b) (R.mul m.d n.c)))
            (R.add (R.mul (R.mul m.b n.d) (R.mul m.c n.a))
                   (R.mul (R.mul m.b n.d) (R.mul m.d n.c))) := by
    rw [cr_right_distrib R, R.left_distrib, R.left_distrib]
  have hmul4 : ∀ p q r s : R.Carrier,
      R.mul (R.mul p q) (R.mul r s) = R.mul (R.mul p r) (R.mul q s) := by
    intro p q r s
    rw [R.mul_assoc, ← R.mul_assoc q r s, R.mul_comm q r, R.mul_assoc r q s, ← R.mul_assoc]
  have hc1 : R.mul (R.mul m.a n.a) (R.mul m.c n.b) = R.mul (R.mul m.a n.b) (R.mul m.c n.a) := by
    rw [hmul4 m.a n.a m.c n.b, hmul4 m.a n.b m.c n.a, R.mul_comm n.a n.b]
  have hc2 : R.mul (R.mul m.b n.c) (R.mul m.d n.d) = R.mul (R.mul m.b n.d) (R.mul m.d n.c) := by
    rw [hmul4 m.b n.c m.d n.d, hmul4 m.b n.d m.d n.c, R.mul_comm n.c n.d]
  have hR : R.mul (R.add (R.mul m.a m.d) (R.neg (R.mul m.b m.c)))
                  (R.add (R.mul n.a n.d) (R.neg (R.mul n.b n.c))) =
      R.add (R.add (R.mul (R.mul m.a n.a) (R.mul m.d n.d))
                   (R.mul (R.mul m.b n.c) (R.mul m.c n.b)))
            (R.add (R.neg (R.mul (R.mul m.a n.b) (R.mul m.d n.c)))
                   (R.neg (R.mul (R.mul m.b n.d) (R.mul m.c n.a)))) := by
    rw [cr_right_distrib R, R.left_distrib, R.left_distrib,
      cr_mul_neg R, cr_neg_mul R, cr_neg_mul_neg R]
    rw [hmul4 m.a n.a m.d n.d, hmul4 m.b n.c m.c n.b,
      hmul4 m.a n.b m.d n.c, hmul4 m.b n.d m.c n.a,
      R.mul_comm n.c n.b, R.mul_comm n.d n.a]
    rw [cr_add_add_add_comm R, R.add_comm (R.neg (R.mul (R.mul m.a m.d) (R.mul n.b n.c)))
      (R.mul (R.mul m.b m.c) (R.mul n.b n.c))]
    rw [cr_add_add_add_comm R]
    rw [R.add_comm (R.neg (R.mul (R.mul m.b m.c) (R.mul n.a n.d)))
      (R.neg (R.mul (R.mul m.a m.d) (R.mul n.b n.c)))]
  rw [hL1, hL2, hR, cr_neg_add_distrib R, cr_neg_add_distrib R, cr_neg_add_distrib R]
  rw [hc1, hc2]
  -- Cancel the two matching pairs: (X + A) + (B + Y) + ((-X + -C) + (-D + -Y)) = (A + B) + (-C + -D)
  generalize R.mul (R.mul m.a n.b) (R.mul m.c n.a) = X
  generalize R.mul (R.mul m.a n.a) (R.mul m.d n.d) = A
  generalize R.mul (R.mul m.b n.c) (R.mul m.c n.b) = B
  generalize R.mul (R.mul m.b n.d) (R.mul m.d n.c) = Y
  generalize R.mul (R.mul m.a n.b) (R.mul m.d n.c) = C
  generalize R.mul (R.mul m.b n.d) (R.mul m.c n.a) = D
  rw [cr_add_add_add_comm R (R.add X A) (R.add B Y) (R.add (R.neg X) (R.neg C)) (R.add (R.neg D) (R.neg Y))]
  rw [cr_add_add_add_comm R X A (R.neg X) (R.neg C), R.add_neg, R.zero_add]
  rw [R.add_comm (R.neg D) (R.neg Y), R.add_assoc B Y (R.add (R.neg Y) (R.neg D)),
    ← R.add_assoc Y (R.neg Y) (R.neg D), R.add_neg, R.zero_add]
  rw [cr_add_add_add_comm R A (R.neg C) B (R.neg D)]

private def sl2Grp (F : DiscreteField) : Grp where
  Carrier := SL2Carrier F
  one := ⟨id2 F, det2_id2 F⟩
  mul x y := ⟨mul2 F x.1 y.1, by rw [det2_mul2, x.2, y.2, F.one_mul]⟩
  inv x := ⟨inv2 F x.1, by rw [det2_inv2, x.2]⟩
  mul_assoc x y z := Subtype.ext (mul2_assoc F x.1 y.1 z.1)
  one_mul x := Subtype.ext (id2_mul2 F x.1)
  inv_mul_cancel x := Subtype.ext (inv2_mul2 F x.1 x.2)

private def borelSubGrp (F : DiscreteField) : SubGrp (sl2Grp F) where
  mem := BorelPred F
  one_mem := rfl
  mul_mem x y hx hy := by
    change (mul2 F x.1 y.1).c = F.zero
    dsimp only [mul2]
    unfold BorelPred at hx hy
    rw [hx, hy, cr_zero_mul F.toCRing, cr_mul_zero F.toCRing, F.zero_add]
  inv_mem x hx := by
    change (inv2 F x.1).c = F.zero
    dsimp only [inv2]
    unfold BorelPred at hx
    rw [hx, cr_neg_zero F.toCRing]

private theorem borel_coset_entries (F : DiscreteField) {m1 m2 : (sl2Grp F).Carrier}
    (hrel : CosetRel (sl2Grp F) (borelSubGrp F) m1 m2) :
    ∃ t : F.Carrier, t ≠ F.zero ∧ m1.1.a = F.mul m2.1.a t ∧ m1.1.c = F.mul m2.1.c t := by
  let b : (sl2Grp F).Carrier := (sl2Grp F).mul ((sl2Grp F).inv m2) m1
  have hb : b.1.c = F.zero := hrel
  have hm1 : (sl2Grp F).mul m2 b = m1 := by
    dsimp only [b]
    rw [← (sl2Grp F).mul_assoc, grp_mul_inv_cancel (sl2Grp F), (sl2Grp F).one_mul]
  have hdetb : F.mul b.1.a b.1.d = F.one := by
    have hd := b.2
    unfold det2 at hd
    rw [hb, cr_mul_zero F.toCRing, cr_neg_zero F.toCRing, cr_add_zero F.toCRing] at hd
    exact hd
  refine ⟨b.1.a, df_mul_eq_one_left_ne_zero F hdetb, ?_, ?_⟩
  · have ha := congrArg (fun x : SL2Carrier F => x.1.a) hm1.symm
    dsimp only [sl2Grp, mul2] at ha
    rw [hb, cr_mul_zero F.toCRing, cr_add_zero F.toCRing] at ha
    exact ha
  · have hc := congrArg (fun x : SL2Carrier F => x.1.c) hm1.symm
    dsimp only [sl2Grp, mul2] at hc
    rw [hb, cr_mul_zero F.toCRing, cr_add_zero F.toCRing] at hc
    exact hc

private def bruhatOpen0 (F : DiscreteField) : CosetSpace (sl2Grp F) (borelSubGrp F) → Prop :=
  Quot.lift (fun m => m.1.a ≠ F.zero) (by
    intro m1 m2 hrel
    rcases borel_coset_entries F hrel with ⟨t, ht, ha, _⟩
    exact propext ⟨fun h1 h2 => h1 (by rw [ha, h2, cr_zero_mul F.toCRing]),
                   fun h2 => by rw [ha]; exact df_mul_ne_zero F h2 ht⟩)

private def bruhatOpen1 (F : DiscreteField) : CosetSpace (sl2Grp F) (borelSubGrp F) → Prop :=
  Quot.lift (fun m => m.1.c ≠ F.zero) (by
    intro m1 m2 hrel
    rcases borel_coset_entries F hrel with ⟨t, ht, _, hc⟩
    exact propext ⟨fun h1 h2 => h1 (by rw [hc, h2, cr_zero_mul F.toCRing]),
                   fun h2 => by rw [hc]; exact df_mul_ne_zero F h2 ht⟩)

private def rawSec0 (F : DiscreteField) (m : SL2Carrier F) : SL2Carrier F :=
  match F.decZero m.1.a with
  | isTrue _ => ⟨id2 F, det2_id2 F⟩
  | isFalse _ =>
      ⟨⟨F.one, F.zero, F.mul m.1.c (F.inv m.1.a), F.one⟩, by
        dsimp only [det2]
        rw [F.one_mul, cr_zero_mul F.toCRing, cr_neg_zero F.toCRing, cr_add_zero F.toCRing]⟩

private def rawSec1 (F : DiscreteField) (m : SL2Carrier F) : SL2Carrier F :=
  match F.decZero m.1.c with
  | isTrue _ => ⟨id2 F, det2_id2 F⟩
  | isFalse _ =>
      ⟨⟨F.mul m.1.a (F.inv m.1.c), F.neg F.one, F.one, F.zero⟩, by
        dsimp only [det2]
        rw [cr_mul_zero F.toCRing, cr_mul_one F.toCRing, cr_neg_neg F.toCRing, F.zero_add]⟩

private def bruhatSec0 (F : DiscreteField) :
    CosetSpace (sl2Grp F) (borelSubGrp F) → SL2Carrier F :=
  Quot.lift (rawSec0 F) (by
    intro m1 m2 hrel
    rcases borel_coset_entries F hrel with ⟨t, ht, ha, hc⟩
    unfold rawSec0
    cases h1 : F.decZero m1.1.a with
    | isTrue hz1 =>
      cases h2 : F.decZero m2.1.a with
      | isTrue _ => rfl
      | isFalse hnz2 =>
        exfalso
        exact df_mul_ne_zero F hnz2 ht (ha ▸ hz1)
    | isFalse hnz1 =>
      cases h2 : F.decZero m2.1.a with
      | isTrue hz2 =>
        exfalso
        exact hnz1 (by rw [ha, hz2, cr_zero_mul F.toCRing])
      | isFalse hnz2 =>
        apply Subtype.ext
        dsimp only
        refine mat2_ext rfl rfl ?_ rfl
        rw [ha, hc, df_cancel_ratio F hnz2 ht])

private def bruhatSec1 (F : DiscreteField) :
    CosetSpace (sl2Grp F) (borelSubGrp F) → SL2Carrier F :=
  Quot.lift (rawSec1 F) (by
    intro m1 m2 hrel
    rcases borel_coset_entries F hrel with ⟨t, ht, ha, hc⟩
    unfold rawSec1
    cases h1 : F.decZero m1.1.c with
    | isTrue hz1 =>
      cases h2 : F.decZero m2.1.c with
      | isTrue _ => rfl
      | isFalse hnz2 =>
        exfalso
        exact df_mul_ne_zero F hnz2 ht (hc ▸ hz1)
    | isFalse hnz1 =>
      cases h2 : F.decZero m2.1.c with
      | isTrue hz2 =>
        exfalso
        exact hnz1 (by rw [hc, hz2, cr_zero_mul F.toCRing])
      | isFalse hnz2 =>
        apply Subtype.ext
        dsimp only
        refine mat2_ext ?_ rfl rfl rfl
        rw [ha, hc, df_cancel_ratio F hnz2 ht])

private def bruhatAtlas (F : DiscreteField) : LocalSectionAtlas (sl2Grp F) (borelSubGrp F) where
  Idx := Bool
  openSet i x := if i then bruhatOpen1 F x else bruhatOpen0 F x
  cover x := by
    induction x using Quot.ind with
    | _ m =>
      cases F.decZero m.1.a with
      | isFalse ha => exact ⟨false, ha⟩
      | isTrue ha =>
        refine ⟨true, ?_⟩
        intro hc
        have hd := m.2
        unfold det2 at hd
        rw [ha, hc, cr_zero_mul F.toCRing, cr_mul_zero F.toCRing,
          cr_neg_zero F.toCRing, F.zero_add] at hd
        exact F.zero_ne_one hd
  sectionMap i x := if i then bruhatSec1 F x.1 else bruhatSec0 F x.1
  section_proj i x := by
    rcases x with ⟨q, hq⟩
    induction q using Quot.ind with
    | _ m =>
      cases i with
      | false =>
        dsimp only at hq ⊢
        apply Quot.sound
        change ((sl2Grp F).mul ((sl2Grp F).inv m) (rawSec0 F m)).1.c = F.zero
        unfold rawSec0
        cases hdec : F.decZero m.1.a with
        | isTrue hz => exact absurd hz hq
        | isFalse hnz =>
          dsimp only [sl2Grp, mul2, inv2]
          rw [cr_neg_mul F.toCRing, cr_mul_one F.toCRing,
            ← F.mul_assoc, F.mul_comm m.1.a m.1.c, F.mul_assoc,
            F.mul_inv_cancel m.1.a hnz, cr_mul_one F.toCRing, cr_neg_add F.toCRing]
      | true =>
        dsimp only at hq ⊢
        apply Quot.sound
        change ((sl2Grp F).mul ((sl2Grp F).inv m) (rawSec1 F m)).1.c = F.zero
        unfold rawSec1
        cases hdec : F.decZero m.1.c with
        | isTrue hz => exact absurd hz hq
        | isFalse hnz =>
          dsimp only [sl2Grp, mul2, inv2]
          rw [cr_neg_mul F.toCRing, cr_mul_one F.toCRing,
            ← F.mul_assoc, F.mul_comm m.1.c m.1.a, F.mul_assoc,
            F.mul_inv_cancel m.1.c hnz, cr_mul_one F.toCRing, cr_neg_add F.toCRing]

end OMA.P_mo_95274

open OMA.P_mo_95274

theorem OMA.solution : type_of% @OMA.S_mo_95274.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Pillar 1 & 2: Quotient, Universal Property, Actions, Fiber, Frobenius Reciprocity, Gluing
    intro G H S act
    refine ⟨rel_equiv G H S act, cosetRel_equiv G H, ?_, ?_⟩
    · -- Universal property of AssocBundle
      intro Y f hf
      refine ⟨Quot.lift f (by
        rintro ⟨g1, s1⟩ ⟨g2, s2⟩ ⟨h, hh, hg, hs⟩
        dsimp only at hg hs
        rw [hg, hs]
        exact (hf g1 s1 h hh).symm), ?_, ?_⟩
      · intro g s; rfl
      · intro fbar' hfbar'
        funext p
        induction p using Quot.ind with
        | _ q => exact hfbar' q.1 q.2
    · -- Actions, Projection, Fiber, Induction-Restriction, Local Triviality
      refine ⟨bundleGAct G H S act, cosetGAct G H, bundleProj G H S act,
        fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        bundleProj_equivariant G H S act, ?_, ?_, ?_⟩
      · -- Fiber identification
        refine ⟨fromFiberMap G H S act, ?_, ?_, ?_⟩
        · intro s hs
          exact act.act_one s
        · rintro ⟨p, hp⟩
          induction p using Quot.ind with
          | _ q =>
            dsimp only [fromFiberMap]
            have hm : H.mem q.1 := coset_one_mem G H hp
            have htw := mkBundle_twist G H S act G.one q.1 hm q.2
            rw [G.one_mul] at htw
            exact htw.symm
        · intro h hh p hp
          rcases p with ⟨q, hq⟩
          induction q using Quot.ind with
          | _ pair =>
            dsimp only [fromFiberMap]
            have hm1 : H.mem (G.mul h pair.1) := coset_one_mem G H hp
            have hm2 : H.mem pair.1 := coset_one_mem G H hq
            rw [← act.act_mul h pair.1 hh hm2 pair.2]
            exact act_congr G H S act hm1 (H.mul_mem h pair.1 hh hm2) rfl pair.2
      · -- Induction-Restriction adjunction
        intro Y yAct φ hφ
        refine ⟨Quot.lift (fun pair => yAct.act pair.1 (φ pair.2)) (by
          rintro ⟨g1, s1⟩ ⟨g2, s2⟩ ⟨h, hh, hg, hs⟩
          dsimp only at hg hs
          rw [hg, hs, hφ h hh s1, ← yAct.act_mul, G.mul_assoc,
            G.inv_mul_cancel, grp_mul_one]), ?_, ?_, ?_⟩
        · intro g p
          induction p using Quot.ind with
          | _ pair => exact yAct.act_mul g pair.1 (φ pair.2)
        · intro s
          exact yAct.act_one (φ s)
        · intro Φ' hΦ' hΦ1
          funext p
          induction p using Quot.ind with
          | _ pair =>
            have h1 : mkBundle G H S act pair.1 pair.2 =
                (bundleGAct G H S act).act pair.1 (mkBundle G H S act G.one pair.2) := by
              change mkBundle G H S act pair.1 pair.2 =
                mkBundle G H S act (G.mul pair.1 G.one) pair.2
              rw [grp_mul_one]
            change Φ' (mkBundle G H S act pair.1 pair.2) = yAct.act pair.1 (φ pair.2)
            rw [h1, hΦ', hΦ1]
      · -- Local triviality and gluing
        intro atlas
        refine ⟨transCocycle G H atlas, localTriv G H S act atlas,
          localInvTriv G H S act atlas, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j x hi hj; rfl
        · intro i x hi
          exact G.inv_mul_cancel (atlas.sectionMap i ⟨x, hi⟩)
        · intro i j x hi hj
          dsimp only [transCocycle]
          rw [G.mul_assoc, ← G.mul_assoc (atlas.sectionMap j ⟨x, hj⟩),
            grp_mul_inv_cancel, G.one_mul, G.inv_mul_cancel]
        · intro i j k x hi hj hk
          dsimp only [transCocycle]
          rw [G.mul_assoc, ← G.mul_assoc (atlas.sectionMap j ⟨x, hj⟩),
            grp_mul_inv_cancel, G.one_mul]
        · intro i x s; rfl
        · intro i u
          rcases u with ⟨⟨x, hx⟩, s⟩
          apply Prod.ext
          · apply Subtype.ext
            exact atlas.section_proj i ⟨x, hx⟩
          · dsimp only [localInvTriv, localTriv, localInvTrivFiber]
            have hx' : atlas.openSet i (mkCoset G H (atlas.sectionMap i ⟨x, hx⟩)) := by
              rw [atlas.section_proj i ⟨x, hx⟩]; exact hx
            have hσ : atlas.sectionMap i ⟨mkCoset G H (atlas.sectionMap i ⟨x, hx⟩), hx'⟩ =
                atlas.sectionMap i ⟨x, hx⟩ := by
              congr 1
              exact Subtype.ext (atlas.section_proj i ⟨x, hx⟩)
            have heq : G.mul (G.inv (atlas.sectionMap i
                ⟨mkCoset G H (atlas.sectionMap i ⟨x, hx⟩), hx'⟩))
                (atlas.sectionMap i ⟨x, hx⟩) = G.one := by
              rw [hσ, G.inv_mul_cancel]
            exact (act_congr G H S act _ H.one_mem heq s).trans (act.act_one s)
        · intro i q
          rcases q with ⟨p, hp⟩
          induction p using Quot.ind with
          | _ pair =>
            apply Subtype.ext
            dsimp only [localTriv, localInvTriv, localInvTrivFiber]
            let σ := atlas.sectionMap i ⟨mkCoset G H pair.1, hp⟩
            have hmem : H.mem (G.mul (G.inv σ) pair.1) :=
              coset_exact G H (atlas.section_proj i ⟨mkCoset G H pair.1, hp⟩).symm
            have htw := mkBundle_twist G H S act σ (G.mul (G.inv σ) pair.1) hmem pair.2
            rw [← G.mul_assoc, grp_mul_inv_cancel, G.one_mul] at htw
            exact htw.symm
        · intro i j x hi hj s hq
          apply Prod.ext
          · apply Subtype.ext
            exact atlas.section_proj i ⟨x, hi⟩
          · dsimp only [localInvTriv, localTriv, localInvTrivFiber, transCocycle]
            have hσ : atlas.sectionMap j ⟨mkCoset G H (atlas.sectionMap i ⟨x, hi⟩), hq⟩ =
                atlas.sectionMap j ⟨x, hj⟩ := by
              congr 1
              exact Subtype.ext (atlas.section_proj i ⟨x, hi⟩)
            apply act_congr G H S act
            rw [hσ]
  · -- Pillar 3a: Invariant Subring Universal Property
    intro G H A ract
    refine ⟨invSubringCRing G H A ract,
      ⟨Subtype.val, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
      fun _ _ h => Subtype.ext h, ?_, ?_⟩
    · intro a
      constructor
      · rintro ⟨⟨b, hb⟩, rfl⟩
        exact hb
      · intro ha
        exact ⟨⟨a, ha⟩, rfl⟩
    · intro R f hf
      refine ⟨⟨fun r => ⟨f.toFun r, fun h hh => hf h hh r⟩,
        Subtype.ext f.map_zero, Subtype.ext f.map_one,
        fun x y => Subtype.ext (f.map_add x y),
        fun x => Subtype.ext (f.map_neg x),
        fun x y => Subtype.ext (f.map_mul x y)⟩,
        fun _ => rfl, ?_⟩
      intro g' hg'
      apply ringHom_ext
      intro r
      exact Subtype.ext (hg' r)
  · -- Pillar 3b: Function Ring Identification
    intro G H S act R
    refine ⟨fun φ => ⟨fun p => φ (mkBundle G H S act p.1 p.2), by
        intro h hh g s
        exact congrArg φ (Quot.sound ⟨h, hh, rfl, rfl⟩).symm⟩,
      fun F => Quot.lift F.1 (by
        rintro ⟨g1, s1⟩ ⟨g2, s2⟩ ⟨h, hh, hg, hs⟩
        dsimp only at hg hs
        rw [hg, hs]
        exact (F.2 h hh g1 s1).symm),
      fun _ _ _ => rfl, ?_, ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    · intro φ
      funext p
      induction p using Quot.ind with
      | _ q => rfl
    · intro F
      apply Subtype.ext
      rfl
  · -- Pillar 4: Explicit Parabolic Instantiation SL₂(F) / B
    intro F
    refine ⟨sl2Grp F, borelSubGrp F, bruhatAtlas F, id, id, false, true,
      fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ => Iff.rfl,
      Bool.false_ne_true, fun i => by cases i; exact Or.inl rfl; exact Or.inr rfl, ?_⟩
    intro m
    refine ⟨Iff.rfl, Iff.rfl, ?_, ?_, ?_⟩
    · intro h0
      change (rawSec0 F m).1 = _
      unfold rawSec0
      cases hdec : F.decZero m.1.a with
      | isTrue hz => exact absurd hz h0
      | isFalse _ => rfl
    · intro h1
      change (rawSec1 F m).1 = _
      unfold rawSec1
      cases hdec : F.decZero m.1.c with
      | isTrue hz => exact absurd hz h1
      | isFalse _ => rfl
    · intro h0 h1
      have hs0 : (bruhatAtlas F).sectionMap false ⟨mkCoset (sl2Grp F) (borelSubGrp F) m, h0⟩ =
          rawSec0 F m := rfl
      have hs1 : (bruhatAtlas F).sectionMap true ⟨mkCoset (sl2Grp F) (borelSubGrp F) m, h1⟩ =
          rawSec1 F m := rfl
      have hm0 : (rawSec0 F m).1 = ⟨F.one, F.zero, F.mul m.1.c (F.inv m.1.a), F.one⟩ := by
        unfold rawSec0
        cases hdec : F.decZero m.1.a with
        | isTrue hz => exact absurd hz h0
        | isFalse _ => rfl
      have hm1 : (rawSec1 F m).1 = ⟨F.mul m.1.a (F.inv m.1.c), F.neg F.one, F.one, F.zero⟩ := by
        unfold rawSec1
        cases hdec : F.decZero m.1.c with
        | isTrue hz => exact absurd hz h1
        | isFalse _ => rfl
      have ht : ((sl2Grp F).mul ((sl2Grp F).inv
          ((bruhatAtlas F).sectionMap true ⟨mkCoset (sl2Grp F) (borelSubGrp F) m, h1⟩))
          ((bruhatAtlas F).sectionMap false ⟨mkCoset (sl2Grp F) (borelSubGrp F) m, h0⟩)).1 =
          ⟨F.mul m.1.c (F.inv m.1.a), F.one, F.zero, F.mul m.1.a (F.inv m.1.c)⟩ := by
        rw [hs0, hs1]
        change mul2 F (inv2 F (rawSec1 F m).1) (rawSec0 F m).1 = _
        rw [hm0, hm1]
        let R := F.toCRing
        apply mat2_ext <;> dsimp only [mul2, inv2]
        · rw [cr_zero_mul R, R.zero_add, cr_neg_neg R, R.one_mul]
        · rw [cr_zero_mul R, R.zero_add, cr_neg_neg R, R.one_mul]
        · rw [cr_neg_mul R, R.one_mul]
          have ha0 : m.1.a ≠ F.zero := h0
          have hc1 : m.1.c ≠ F.zero := h1
          have hprod : F.mul (F.mul m.1.a (F.inv m.1.c)) (F.mul m.1.c (F.inv m.1.a)) = F.one := by
            rw [F.mul_assoc, ← F.mul_assoc (F.inv m.1.c) m.1.c (F.inv m.1.a),
              df_inv_mul_cancel F hc1, F.one_mul, F.mul_inv_cancel m.1.a ha0]
          rw [hprod, cr_neg_add R]
        · rw [cr_mul_zero R, R.zero_add, cr_mul_one R]
      refine ⟨?_, ht⟩
      change ((sl2Grp F).mul ((sl2Grp F).inv
          ((bruhatAtlas F).sectionMap true ⟨mkCoset (sl2Grp F) (borelSubGrp F) m, h1⟩))
          ((bruhatAtlas F).sectionMap false ⟨mkCoset (sl2Grp F) (borelSubGrp F) m, h0⟩)).1.c = F.zero
      rw [ht]
