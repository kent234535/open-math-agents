import OMAStatements.S_mo_171757

open OMA.S_mo_171757

/-! ### Section 1: Abelian group arithmetic and constructive quotient helpers -/

private theorem ab_add_right_neg (A : AbGrp) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGrp) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h : A.add (A.neg (A.neg a)) (A.add (A.neg a) a) = A.add (A.neg (A.neg a)) A.zero := by
    rw [A.add_left_neg]
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h
  exact h.symm

private theorem ab_neg_add (A : AbGrp) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
      A.add_assoc a (A.neg b) b, A.add_left_neg, A.add_zero, A.add_left_neg]
  have h2 : A.add (A.add (A.neg a) (A.neg b)) (A.add (A.add a b) (A.neg (A.add a b))) =
      A.add A.zero (A.neg (A.add a b)) := by
    rw [← A.add_assoc, h]
  rw [ab_add_right_neg, A.add_zero, A.zero_add] at h2
  exact h2.symm

private theorem ab_sub_add_sub (A : AbGrp) (a b c : A.carrier) :
    A.add (A.add a (A.neg b)) (A.add b (A.neg c)) = A.add a (A.neg c) := by
  rw [A.add_assoc, ← A.add_assoc (A.neg b) b (A.neg c), A.add_left_neg, A.zero_add]

private theorem ab_add_sub_add (A : AbGrp) (a b c d : A.carrier) :
    A.add (A.add a b) (A.neg (A.add c d)) = A.add (A.add a (A.neg c)) (A.add b (A.neg d)) := by
  rw [ab_neg_add, A.add_assoc, ← A.add_assoc b (A.neg c) (A.neg d),
    A.add_comm b (A.neg c), A.add_assoc (A.neg c) b (A.neg d), ← A.add_assoc]

private theorem ab_neg_sub (A : AbGrp) (a b : A.carrier) :
    A.neg (A.add a (A.neg b)) = A.add b (A.neg a) := by
  rw [ab_neg_add, ab_neg_neg, A.add_comm]

private theorem ab_add_eq_zero_iff (A : AbGrp) (a b : A.carrier) :
    A.add a b = A.zero ↔ a = A.neg b := by
  constructor
  · intro h
    have h1 : A.add (A.add a b) (A.neg b) = A.add A.zero (A.neg b) := congrArg (fun x => A.add x (A.neg b)) h
    rw [A.add_assoc, ab_add_right_neg, A.add_zero, A.zero_add] at h1
    exact h1
  · intro h
    rw [h, A.add_left_neg]

private theorem ab_sub_eq_zero_iff (A : AbGrp) (a b : A.carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  rw [ab_add_eq_zero_iff, ab_neg_neg]

private theorem quotInd2 {α β : Type} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    {P : Quot r₁ → Quot r₂ → Prop}
    (h : ∀ a b, P (Quot.mk r₁ a) (Quot.mk r₂ b)) (x : Quot r₁) (y : Quot r₂) : P x y :=
  @Quot.ind α r₁ (fun x => P x y)
    (fun a => @Quot.ind β r₂ (fun y => P (Quot.mk r₁ a) y) (fun b => h a b) y) x

private theorem quotInd3 {α β γ : Type} {r₁ : α → α → Prop} {r₂ : β → β → Prop} {r₃ : γ → γ → Prop}
    {P : Quot r₁ → Quot r₂ → Quot r₃ → Prop}
    (h : ∀ a b c, P (Quot.mk r₁ a) (Quot.mk r₂ b) (Quot.mk r₃ c))
    (x : Quot r₁) (y : Quot r₂) (z : Quot r₃) : P x y z :=
  @Quot.ind α r₁ (fun x => P x y z)
    (fun a => quotInd2 (P := fun y z => P (Quot.mk r₁ a) y z) (fun b c => h a b c) y z) x

private def quotLift2 {α β γ : Type} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β → γ)
    (h₁ : ∀ a₁ a₂ b, r₁ a₁ a₂ → f a₁ b = f a₂ b)
    (h₂ : ∀ a b₁ b₂, r₂ b₁ b₂ → f a b₁ = f a b₂) :
    Quot r₁ → Quot r₂ → γ :=
  Quot.lift
    (fun a => Quot.lift (f a) (fun b₁ b₂ hb => h₂ a b₁ b₂ hb))
    (fun a₁ a₂ ha => funext (fun q =>
      @Quot.ind β r₂ (fun q =>
        Quot.lift (f a₁) (fun b₁ b₂ hb => h₂ a₁ b₁ b₂ hb) q =
        Quot.lift (f a₂) (fun b₁ b₂ hb => h₂ a₂ b₁ b₂ hb) q)
        (fun b => h₁ a₁ a₂ b ha) q))

private theorem quotExact {α : Type} {r : α → α → Prop}
    (hrefl : ∀ a, r a a)
    (hsym : ∀ {a b}, r a b → r b a)
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop :=
    Quot.lift (fun x => r a x)
      (fun _ _ hxy => propext ⟨fun hax => htrans hax hxy, fun hay => htrans hay (hsym hxy)⟩)
  have hP : P (Quot.mk r a) = P (Quot.mk r b) := congrArg P h
  have ha : P (Quot.mk r a) := hrefl a
  rw [hP] at ha
  exact ha

private def mkQuotAbGrp {α : Type} (r : α → α → Prop)
    (z : α) (addOp : α → α → α) (negOp : α → α)
    (haddL : ∀ a₁ a₂ b, r a₁ a₂ → r (addOp a₁ b) (addOp a₂ b))
    (haddR : ∀ a b₁ b₂, r b₁ b₂ → r (addOp a b₁) (addOp a b₂))
    (hneg : ∀ a₁ a₂, r a₁ a₂ → r (negOp a₁) (negOp a₂))
    (hassoc : ∀ a b c, addOp (addOp a b) c = addOp a (addOp b c))
    (hzeroL : ∀ a, addOp z a = a)
    (hzeroR : ∀ a, addOp a z = a)
    (hnegL : ∀ a, addOp (negOp a) a = z)
    (hcomm : ∀ a b, addOp a b = addOp b a) : AbGrp where
  carrier := Quot r
  zero := Quot.mk r z
  add := quotLift2 (fun a b => Quot.mk r (addOp a b))
    (fun a₁ a₂ b h => Quot.sound (haddL a₁ a₂ b h))
    (fun a b₁ b₂ h => Quot.sound (haddR a b₁ b₂ h))
  neg := Quot.lift (fun a => Quot.mk r (negOp a))
    (fun a₁ a₂ h => Quot.sound (hneg a₁ a₂ h))
  add_assoc := by
    intro a b c
    refine quotInd3 (P := fun x y w =>
      quotLift2 (fun u v => Quot.mk r (addOp u v)) (fun a₁ a₂ b h => Quot.sound (haddL a₁ a₂ b h))
        (fun a b₁ b₂ h => Quot.sound (haddR a b₁ b₂ h))
        (quotLift2 (fun u v => Quot.mk r (addOp u v)) (fun a₁ a₂ b h => Quot.sound (haddL a₁ a₂ b h))
          (fun a b₁ b₂ h => Quot.sound (haddR a b₁ b₂ h)) x y) w =
      quotLift2 (fun u v => Quot.mk r (addOp u v)) (fun a₁ a₂ b h => Quot.sound (haddL a₁ a₂ b h))
        (fun a b₁ b₂ h => Quot.sound (haddR a b₁ b₂ h)) x
        (quotLift2 (fun u v => Quot.mk r (addOp u v)) (fun a₁ a₂ b h => Quot.sound (haddL a₁ a₂ b h))
          (fun a b₁ b₂ h => Quot.sound (haddR a b₁ b₂ h)) y w))
      (fun x y w => congrArg (Quot.mk r) (hassoc x y w)) a b c
  zero_add := by
    intro a
    refine @Quot.ind α r (fun x =>
      quotLift2 (fun u v => Quot.mk r (addOp u v)) (fun a₁ a₂ b h => Quot.sound (haddL a₁ a₂ b h))
        (fun a b₁ b₂ h => Quot.sound (haddR a b₁ b₂ h)) (Quot.mk r z) x = x)
      (fun x => congrArg (Quot.mk r) (hzeroL x)) a
  add_zero := by
    intro a
    refine @Quot.ind α r (fun x =>
      quotLift2 (fun u v => Quot.mk r (addOp u v)) (fun a₁ a₂ b h => Quot.sound (haddL a₁ a₂ b h))
        (fun a b₁ b₂ h => Quot.sound (haddR a b₁ b₂ h)) x (Quot.mk r z) = x)
      (fun x => congrArg (Quot.mk r) (hzeroR x)) a
  add_left_neg := by
    intro a
    refine @Quot.ind α r (fun x =>
      quotLift2 (fun u v => Quot.mk r (addOp u v)) (fun a₁ a₂ b h => Quot.sound (haddL a₁ a₂ b h))
        (fun a b₁ b₂ h => Quot.sound (haddR a b₁ b₂ h))
        (Quot.lift (fun u => Quot.mk r (negOp u)) (fun a₁ a₂ h => Quot.sound (hneg a₁ a₂ h)) x) x = Quot.mk r z)
      (fun x => congrArg (Quot.mk r) (hnegL x)) a
  add_comm := by
    intro a b
    refine quotInd2 (P := fun x y =>
      quotLift2 (fun u v => Quot.mk r (addOp u v)) (fun a₁ a₂ b h => Quot.sound (haddL a₁ a₂ b h))
        (fun a b₁ b₂ h => Quot.sound (haddR a b₁ b₂ h)) x y =
      quotLift2 (fun u v => Quot.mk r (addOp u v)) (fun a₁ a₂ b h => Quot.sound (haddL a₁ a₂ b h))
        (fun a b₁ b₂ h => Quot.sound (haddR a b₁ b₂ h)) y x)
      (fun x y => congrArg (Quot.mk r) (hcomm x y)) a b

/-! ### Section 2: Constructing the nine canonical abelian groups -/

private def unitGrp (A : PicardBrauerSpectrum) : AbGrp where
  carrier := UnitCarrier A
  zero := ⟨A.deg2.zero, A.d2.map_zero⟩
  add := fun x y => ⟨A.deg2.add x.1 y.1, by rw [A.d2.map_add, x.2, y.2, A.deg1.zero_add]⟩
  neg := fun x => ⟨A.deg2.neg x.1, by rw [A.d2.map_neg, x.2, ab_neg_zero]⟩
  add_assoc := fun a b c => Subtype.ext (A.deg2.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (A.deg2.zero_add a.1)
  add_zero := fun a => Subtype.ext (A.deg2.add_zero a.1)
  add_left_neg := fun a => Subtype.ext (A.deg2.add_left_neg a.1)
  add_comm := fun a b => Subtype.ext (A.deg2.add_comm a.1 b.1)

private def relUnitGrp {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) : AbGrp where
  carrier := RelUnitCarrier f
  zero := ⟨A.deg2.zero, ⟨A.d2.map_zero, f.f2.map_zero⟩⟩
  add := fun x y => ⟨A.deg2.add x.1 y.1,
    ⟨by rw [A.d2.map_add, x.2.1, y.2.1, A.deg1.zero_add],
     by rw [f.f2.map_add, x.2.2, y.2.2, B.deg2.zero_add]⟩⟩
  neg := fun x => ⟨A.deg2.neg x.1,
    ⟨by rw [A.d2.map_neg, x.2.1, ab_neg_zero],
     by rw [f.f2.map_neg, x.2.2, ab_neg_zero]⟩⟩
  add_assoc := fun a b c => Subtype.ext (A.deg2.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (A.deg2.zero_add a.1)
  add_zero := fun a => Subtype.ext (A.deg2.add_zero a.1)
  add_left_neg := fun a => Subtype.ext (A.deg2.add_left_neg a.1)
  add_comm := fun a b => Subtype.ext (A.deg2.add_comm a.1 b.1)

private theorem picRel_refl (A : PicardBrauerSpectrum) (u : PicCycle A) : PicRel A u u :=
  ⟨A.deg2.zero, by rw [ab_add_right_neg, A.d2.map_zero]⟩

private theorem picRel_symm (A : PicardBrauerSpectrum) {u v : PicCycle A}
    (h : PicRel A u v) : PicRel A v u := by
  rcases h with ⟨x, hx⟩
  refine ⟨A.deg2.neg x, ?_⟩
  rw [A.d2.map_neg, ← hx, ab_neg_sub]

private theorem picRel_trans (A : PicardBrauerSpectrum) {u v w : PicCycle A}
    (h1 : PicRel A u v) (h2 : PicRel A v w) : PicRel A u w := by
  rcases h1 with ⟨x1, hx1⟩
  rcases h2 with ⟨x2, hx2⟩
  refine ⟨A.deg2.add x1 x2, ?_⟩
  rw [A.d2.map_add, ← hx1, ← hx2, ab_sub_add_sub]

private def picZeroCycle (A : PicardBrauerSpectrum) : PicCycle A :=
  ⟨A.deg1.zero, A.d1.map_zero⟩

private def picAddCycle (A : PicardBrauerSpectrum) (u v : PicCycle A) : PicCycle A :=
  ⟨A.deg1.add u.1 v.1, by rw [A.d1.map_add, u.2, v.2, A.deg0.zero_add]⟩

private def picNegCycle (A : PicardBrauerSpectrum) (u : PicCycle A) : PicCycle A :=
  ⟨A.deg1.neg u.1, by rw [A.d1.map_neg, u.2, ab_neg_zero]⟩

private def picGrp (A : PicardBrauerSpectrum) : AbGrp :=
  mkQuotAbGrp (PicRel A) (picZeroCycle A) (picAddCycle A) (picNegCycle A)
    (fun u₁ u₂ v ⟨x, hx⟩ => ⟨x, by
      show A.deg1.add (A.deg1.add u₁.1 v.1) (A.deg1.neg (A.deg1.add u₂.1 v.1)) = A.d2.toFun x
      rw [ab_add_sub_add, ab_add_right_neg, A.deg1.add_zero, hx]⟩)
    (fun u v₁ v₂ ⟨x, hx⟩ => ⟨x, by
      show A.deg1.add (A.deg1.add u.1 v₁.1) (A.deg1.neg (A.deg1.add u.1 v₂.1)) = A.d2.toFun x
      rw [ab_add_sub_add, ab_add_right_neg, A.deg1.zero_add, hx]⟩)
    (fun u₁ u₂ ⟨x, hx⟩ => ⟨A.deg2.neg x, by
      show A.deg1.add (A.deg1.neg u₁.1) (A.deg1.neg (A.deg1.neg u₂.1)) = A.d2.toFun (A.deg2.neg x)
      rw [A.d2.map_neg, ← hx, ab_neg_add]⟩)
    (fun x y z => Subtype.ext (A.deg1.add_assoc x.1 y.1 z.1))
    (fun x => Subtype.ext (A.deg1.zero_add x.1))
    (fun x => Subtype.ext (A.deg1.add_zero x.1))
    (fun x => Subtype.ext (A.deg1.add_left_neg x.1))
    (fun x y => Subtype.ext (A.deg1.add_comm x.1 y.1))

private theorem brRel_refl (A : PicardBrauerSpectrum) (u : A.deg0.carrier) : BrRel A u u :=
  ⟨A.deg1.zero, by rw [ab_add_right_neg, A.d1.map_zero]⟩

private theorem brRel_symm (A : PicardBrauerSpectrum) {u v : A.deg0.carrier}
    (h : BrRel A u v) : BrRel A v u := by
  rcases h with ⟨y, hy⟩
  refine ⟨A.deg1.neg y, ?_⟩
  rw [A.d1.map_neg, ← hy, ab_neg_sub]

private theorem brRel_trans (A : PicardBrauerSpectrum) {u v w : A.deg0.carrier}
    (h1 : BrRel A u v) (h2 : BrRel A v w) : BrRel A u w := by
  rcases h1 with ⟨y1, hy1⟩
  rcases h2 with ⟨y2, hy2⟩
  refine ⟨A.deg1.add y1 y2, ?_⟩
  rw [A.d1.map_add, ← hy1, ← hy2, ab_sub_add_sub]

private def brGrp (A : PicardBrauerSpectrum) : AbGrp :=
  mkQuotAbGrp (BrRel A) A.deg0.zero A.deg0.add A.deg0.neg
    (fun _ _ _ ⟨y, hy⟩ => ⟨y, by rw [ab_add_sub_add, ab_add_right_neg, A.deg0.add_zero, hy]⟩)
    (fun _ _ _ ⟨y, hy⟩ => ⟨y, by rw [ab_add_sub_add, ab_add_right_neg, A.deg0.zero_add, hy]⟩)
    (fun _ _ ⟨y, hy⟩ => ⟨A.deg1.neg y, by rw [A.d1.map_neg, ← hy, ab_neg_add]⟩)
    A.deg0.add_assoc A.deg0.zero_add A.deg0.add_zero A.deg0.add_left_neg A.deg0.add_comm

private theorem relPicRel_refl {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    (p : RelPicCycle f) : RelPicRel f p p :=
  ⟨A.deg2.zero,
    by rw [ab_add_right_neg, A.d2.map_zero],
    by rw [ab_add_right_neg, f.f2.map_zero, ab_neg_zero]⟩

private theorem relPicRel_symm {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    {p q : RelPicCycle f} (h : RelPicRel f p q) : RelPicRel f q p := by
  rcases h with ⟨a2, h1, h2⟩
  refine ⟨A.deg2.neg a2, ?_, ?_⟩
  · rw [A.d2.map_neg, ← h1, ab_neg_sub]
  · rw [f.f2.map_neg, ab_neg_neg, ← ab_neg_neg B.deg2 (B.deg2.add q.1.2 (B.deg2.neg p.1.2)),
      ab_neg_sub, h2, ab_neg_neg]

private theorem relPicRel_trans {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    {p q r : RelPicCycle f} (h1 : RelPicRel f p q) (h2 : RelPicRel f q r) :
    RelPicRel f p r := by
  rcases h1 with ⟨a2, ha1, ha2⟩
  rcases h2 with ⟨a2', hb1, hb2⟩
  refine ⟨A.deg2.add a2 a2', ?_, ?_⟩
  · rw [A.d2.map_add, ← ha1, ← hb1, ab_sub_add_sub]
  · rw [f.f2.map_add, ab_neg_add, ← ha2, ← hb2, ab_sub_add_sub]

private def relPicZeroCycle {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    RelPicCycle f :=
  ⟨(A.deg1.zero, B.deg2.zero),
    ⟨A.d1.map_zero, by rw [f.f1.map_zero, B.d2.map_zero, B.deg1.zero_add]⟩⟩

private def relPicAddCycle {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    (p q : RelPicCycle f) : RelPicCycle f :=
  ⟨(A.deg1.add p.1.1 q.1.1, B.deg2.add p.1.2 q.1.2),
    ⟨by rw [A.d1.map_add, p.2.1, q.2.1, A.deg0.zero_add],
     by rw [f.f1.map_add, B.d2.map_add, B.deg1.add_assoc,
          ← B.deg1.add_assoc (f.f1.toFun q.1.1) (B.d2.toFun p.1.2) (B.d2.toFun q.1.2),
          B.deg1.add_comm (f.f1.toFun q.1.1) (B.d2.toFun p.1.2),
          B.deg1.add_assoc (B.d2.toFun p.1.2) (f.f1.toFun q.1.1) (B.d2.toFun q.1.2),
          ← B.deg1.add_assoc, p.2.2, q.2.2, B.deg1.zero_add]⟩⟩

private def relPicNegCycle {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    (p : RelPicCycle f) : RelPicCycle f :=
  ⟨(A.deg1.neg p.1.1, B.deg2.neg p.1.2),
    ⟨by rw [A.d1.map_neg, p.2.1, ab_neg_zero],
     by rw [f.f1.map_neg, B.d2.map_neg, ← ab_neg_add, p.2.2, ab_neg_zero]⟩⟩

private def relPicGrp {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) : AbGrp :=
  mkQuotAbGrp (RelPicRel f) (relPicZeroCycle f) (relPicAddCycle f) (relPicNegCycle f)
    (fun p₁ p₂ q ⟨a2, h1, h2⟩ => ⟨a2,
      by show A.deg1.add (A.deg1.add p₁.1.1 q.1.1) (A.deg1.neg (A.deg1.add p₂.1.1 q.1.1)) = A.d2.toFun a2
         rw [ab_add_sub_add, ab_add_right_neg, A.deg1.add_zero, h1],
      by show B.deg2.add (B.deg2.add p₁.1.2 q.1.2) (B.deg2.neg (B.deg2.add p₂.1.2 q.1.2)) = B.deg2.neg (f.f2.toFun a2)
         rw [ab_add_sub_add, ab_add_right_neg, B.deg2.add_zero, h2]⟩)
    (fun p q₁ q₂ ⟨a2, h1, h2⟩ => ⟨a2,
      by show A.deg1.add (A.deg1.add p.1.1 q₁.1.1) (A.deg1.neg (A.deg1.add p.1.1 q₂.1.1)) = A.d2.toFun a2
         rw [ab_add_sub_add, ab_add_right_neg, A.deg1.zero_add, h1],
      by show B.deg2.add (B.deg2.add p.1.2 q₁.1.2) (B.deg2.neg (B.deg2.add p.1.2 q₂.1.2)) = B.deg2.neg (f.f2.toFun a2)
         rw [ab_add_sub_add, ab_add_right_neg, B.deg2.zero_add, h2]⟩)
    (fun p₁ p₂ ⟨a2, h1, h2⟩ => ⟨A.deg2.neg a2,
      by show A.deg1.add (A.deg1.neg p₁.1.1) (A.deg1.neg (A.deg1.neg p₂.1.1)) = A.d2.toFun (A.deg2.neg a2)
         rw [A.d2.map_neg, ← h1, ab_neg_add],
      by show B.deg2.add (B.deg2.neg p₁.1.2) (B.deg2.neg (B.deg2.neg p₂.1.2)) = B.deg2.neg (f.f2.toFun (A.deg2.neg a2))
         rw [f.f2.map_neg, ← ab_neg_add, h2]⟩)
    (fun x y z => Subtype.ext (Prod.ext (A.deg1.add_assoc x.1.1 y.1.1 z.1.1) (B.deg2.add_assoc x.1.2 y.1.2 z.1.2)))
    (fun x => Subtype.ext (Prod.ext (A.deg1.zero_add x.1.1) (B.deg2.zero_add x.1.2)))
    (fun x => Subtype.ext (Prod.ext (A.deg1.add_zero x.1.1) (B.deg2.add_zero x.1.2)))
    (fun x => Subtype.ext (Prod.ext (A.deg1.add_left_neg x.1.1) (B.deg2.add_left_neg x.1.2)))
    (fun x y => Subtype.ext (Prod.ext (A.deg1.add_comm x.1.1 y.1.1) (B.deg2.add_comm x.1.2 y.1.2)))

private theorem relBrRel_refl {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    (p : RelBrCycle f) : RelBrRel f p p :=
  ⟨A.deg1.zero, B.deg2.zero,
    by rw [ab_add_right_neg, A.d1.map_zero],
    by rw [ab_add_right_neg, f.f1.map_zero, B.d2.map_zero, B.deg1.zero_add]⟩

private theorem relBrRel_symm {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    {p q : RelBrCycle f} (h : RelBrRel f p q) : RelBrRel f q p := by
  rcases h with ⟨a1, b2, h1, h2⟩
  refine ⟨A.deg1.neg a1, B.deg2.neg b2, ?_, ?_⟩
  · rw [A.d1.map_neg, ← h1, ab_neg_sub]
  · rw [f.f1.map_neg, B.d2.map_neg, ← ab_neg_add, ← h2, ab_neg_sub]

private theorem relBrRel_trans {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    {p q r : RelBrCycle f} (h1 : RelBrRel f p q) (h2 : RelBrRel f q r) :
    RelBrRel f p r := by
  rcases h1 with ⟨a1, b2, ha1, ha2⟩
  rcases h2 with ⟨a1', b2', hb1, hb2⟩
  refine ⟨A.deg1.add a1 a1', B.deg2.add b2 b2', ?_, ?_⟩
  · rw [A.d1.map_add, ← ha1, ← hb1, ab_sub_add_sub]
  · rw [f.f1.map_add, B.d2.map_add, B.deg1.add_assoc,
      ← B.deg1.add_assoc (f.f1.toFun a1') (B.d2.toFun b2) (B.d2.toFun b2'),
      B.deg1.add_comm (f.f1.toFun a1') (B.d2.toFun b2),
      B.deg1.add_assoc (B.d2.toFun b2) (f.f1.toFun a1') (B.d2.toFun b2'),
      ← B.deg1.add_assoc, ← ha2, ← hb2, ab_sub_add_sub]

private def relBrZeroCycle {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    RelBrCycle f :=
  ⟨(A.deg0.zero, B.deg1.zero),
    by rw [f.f0.map_zero, B.d1.map_zero, ab_neg_zero, B.deg0.zero_add]⟩

private def relBrAddCycle {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    (p q : RelBrCycle f) : RelBrCycle f :=
  ⟨(A.deg0.add p.1.1 q.1.1, B.deg1.add p.1.2 q.1.2),
    by rw [f.f0.map_add, B.d1.map_add, ab_add_sub_add, p.2, q.2, B.deg0.zero_add]⟩

private def relBrNegCycle {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)
    (p : RelBrCycle f) : RelBrCycle f :=
  ⟨(A.deg0.neg p.1.1, B.deg1.neg p.1.2),
    by rw [f.f0.map_neg, B.d1.map_neg, ← ab_neg_add, p.2, ab_neg_zero]⟩

private def relBrGrp {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) : AbGrp :=
  mkQuotAbGrp (RelBrRel f) (relBrZeroCycle f) (relBrAddCycle f) (relBrNegCycle f)
    (fun p₁ p₂ q ⟨a1, b2, h1, h2⟩ => ⟨a1, b2,
      by show A.deg0.add (A.deg0.add p₁.1.1 q.1.1) (A.deg0.neg (A.deg0.add p₂.1.1 q.1.1)) = A.d1.toFun a1
         rw [ab_add_sub_add, ab_add_right_neg, A.deg0.add_zero, h1],
      by show B.deg1.add (B.deg1.add p₁.1.2 q.1.2) (B.deg1.neg (B.deg1.add p₂.1.2 q.1.2)) =
              B.deg1.add (f.f1.toFun a1) (B.d2.toFun b2)
         rw [ab_add_sub_add, ab_add_right_neg, B.deg1.add_zero, h2]⟩)
    (fun p q₁ q₂ ⟨a1, b2, h1, h2⟩ => ⟨a1, b2,
      by show A.deg0.add (A.deg0.add p.1.1 q₁.1.1) (A.deg0.neg (A.deg0.add p.1.1 q₂.1.1)) = A.d1.toFun a1
         rw [ab_add_sub_add, ab_add_right_neg, A.deg0.zero_add, h1],
      by show B.deg1.add (B.deg1.add p.1.2 q₁.1.2) (B.deg1.neg (B.deg1.add p.1.2 q₂.1.2)) =
              B.deg1.add (f.f1.toFun a1) (B.d2.toFun b2)
         rw [ab_add_sub_add, ab_add_right_neg, B.deg1.zero_add, h2]⟩)
    (fun p₁ p₂ ⟨a1, b2, h1, h2⟩ => ⟨A.deg1.neg a1, B.deg2.neg b2,
      by show A.deg0.add (A.deg0.neg p₁.1.1) (A.deg0.neg (A.deg0.neg p₂.1.1)) = A.d1.toFun (A.deg1.neg a1)
         rw [A.d1.map_neg, ← h1, ab_neg_add],
      by show B.deg1.add (B.deg1.neg p₁.1.2) (B.deg1.neg (B.deg1.neg p₂.1.2)) =
              B.deg1.add (f.f1.toFun (A.deg1.neg a1)) (B.d2.toFun (B.deg2.neg b2))
         rw [f.f1.map_neg, B.d2.map_neg, ← ab_neg_add, ← ab_neg_add, h2]⟩)
    (fun x y z => Subtype.ext (Prod.ext (A.deg0.add_assoc x.1.1 y.1.1 z.1.1) (B.deg1.add_assoc x.1.2 y.1.2 z.1.2)))
    (fun x => Subtype.ext (Prod.ext (A.deg0.zero_add x.1.1) (B.deg1.zero_add x.1.2)))
    (fun x => Subtype.ext (Prod.ext (A.deg0.add_zero x.1.1) (B.deg1.add_zero x.1.2)))
    (fun x => Subtype.ext (Prod.ext (A.deg0.add_left_neg x.1.1) (B.deg1.add_left_neg x.1.2)))
    (fun x y => Subtype.ext (Prod.ext (A.deg0.add_comm x.1.1 y.1.1) (B.deg1.add_comm x.1.2 y.1.2)))

/-! ### Section 3: Constructing the eight canonical homomorphisms -/

private def iRelUHom {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    AbHom (relUnitGrp f) (unitGrp A) where
  toFun := fun x => ⟨x.1, x.2.1⟩
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

private def mapUHom {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    AbHom (unitGrp A) (unitGrp B) where
  toFun := fun x => ⟨f.f2.toFun x.1, by rw [← f.comm2, x.2, f.f1.map_zero]⟩
  map_zero := Subtype.ext f.f2.map_zero
  map_add := fun a b => Subtype.ext (f.f2.map_add a.1 b.1)
  map_neg := fun a => Subtype.ext (f.f2.map_neg a.1)

private def connUPicHom {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    AbHom (unitGrp B) (relPicGrp f) where
  toFun := fun y => Quot.mk (RelPicRel f) (connUPicCycle f y)
  map_zero := congrArg (Quot.mk (RelPicRel f)) (Subtype.ext rfl)
  map_add := fun _ _ => by
    apply congrArg (Quot.mk (RelPicRel f))
    apply Subtype.ext
    apply Prod.ext
    · exact (A.deg1.zero_add A.deg1.zero).symm
    · rfl
  map_neg := fun _ => by
    apply congrArg (Quot.mk (RelPicRel f))
    apply Subtype.ext
    apply Prod.ext
    · exact (ab_neg_zero A.deg1).symm
    · rfl

private def forgetPicHom {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    AbHom (relPicGrp f) (picGrp A) where
  toFun := Quot.lift (fun p => Quot.mk (PicRel A) ⟨p.1.1, p.2.1⟩)
    (fun _ _ ⟨a2, h1, _⟩ => Quot.sound ⟨a2, h1⟩)
  map_zero := rfl
  map_add := by
    intro a b
    refine quotInd2 (P := fun x y =>
      Quot.lift (fun p => Quot.mk (PicRel A) ⟨p.1.1, p.2.1⟩) (fun _ _ ⟨a2, h1, _⟩ => Quot.sound ⟨a2, h1⟩)
        ((relPicGrp f).add x y) =
      (picGrp A).add
        (Quot.lift (fun p => Quot.mk (PicRel A) ⟨p.1.1, p.2.1⟩) (fun _ _ ⟨a2, h1, _⟩ => Quot.sound ⟨a2, h1⟩) x)
        (Quot.lift (fun p => Quot.mk (PicRel A) ⟨p.1.1, p.2.1⟩) (fun _ _ ⟨a2, h1, _⟩ => Quot.sound ⟨a2, h1⟩) y))
      (fun _ _ => rfl) a b
  map_neg := by
    intro a
    refine @Quot.ind _ _ (fun x =>
      Quot.lift (fun p => Quot.mk (PicRel A) ⟨p.1.1, p.2.1⟩) (fun _ _ ⟨a2, h1, _⟩ => Quot.sound ⟨a2, h1⟩)
        ((relPicGrp f).neg x) =
      (picGrp A).neg
        (Quot.lift (fun p => Quot.mk (PicRel A) ⟨p.1.1, p.2.1⟩) (fun _ _ ⟨a2, h1, _⟩ => Quot.sound ⟨a2, h1⟩) x))
      (fun _ => rfl) a

private def mapPicHom {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    AbHom (picGrp A) (picGrp B) where
  toFun := Quot.lift (fun p => Quot.mk (PicRel B) (pushPicCycle f p))
    (fun _ _ ⟨a2, h⟩ => Quot.sound ⟨f.f2.toFun a2, by
      show B.deg1.add (f.f1.toFun _) (B.deg1.neg (f.f1.toFun _)) = B.d2.toFun (f.f2.toFun a2)
      rw [← f.f1.map_neg, ← f.f1.map_add, h, f.comm2]⟩)
  map_zero := congrArg (Quot.mk (PicRel B)) (Subtype.ext f.f1.map_zero)
  map_add := by
    intro a b
    refine quotInd2 (P := fun x y =>
      Quot.lift (fun p => Quot.mk (PicRel B) (pushPicCycle f p)) _ ((picGrp A).add x y) =
      (picGrp B).add (Quot.lift (fun p => Quot.mk (PicRel B) (pushPicCycle f p)) _ x)
        (Quot.lift (fun p => Quot.mk (PicRel B) (pushPicCycle f p)) _ y))
      (fun x y => congrArg (Quot.mk (PicRel B)) (Subtype.ext (f.f1.map_add x.1 y.1))) a b
  map_neg := by
    intro a
    refine @Quot.ind _ _ (fun x =>
      Quot.lift (fun p => Quot.mk (PicRel B) (pushPicCycle f p)) _ ((picGrp A).neg x) =
      (picGrp B).neg (Quot.lift (fun p => Quot.mk (PicRel B) (pushPicCycle f p)) _ x))
      (fun x => congrArg (Quot.mk (PicRel B)) (Subtype.ext (f.f1.map_neg x.1))) a

private def connPicBrHom {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    AbHom (picGrp B) (relBrGrp f) where
  toFun := Quot.lift (fun q => Quot.mk (RelBrRel f) (connPicBrCycle f q))
    (fun q₁ q₂ ⟨b2, h⟩ => Quot.sound ⟨A.deg1.zero, b2,
      by show A.deg0.add A.deg0.zero (A.deg0.neg A.deg0.zero) = A.d1.toFun A.deg1.zero
         rw [ab_add_right_neg, A.d1.map_zero],
      by show B.deg1.add q₁.1 (B.deg1.neg q₂.1) = B.deg1.add (f.f1.toFun A.deg1.zero) (B.d2.toFun b2)
         rw [f.f1.map_zero, B.deg1.zero_add, h]⟩)
  map_zero := congrArg (Quot.mk (RelBrRel f)) (Subtype.ext rfl)
  map_add := by
    intro a b
    refine quotInd2 (P := fun x y =>
      Quot.lift (fun q => Quot.mk (RelBrRel f) (connPicBrCycle f q)) _ ((picGrp B).add x y) =
      (relBrGrp f).add (Quot.lift (fun q => Quot.mk (RelBrRel f) (connPicBrCycle f q)) _ x)
        (Quot.lift (fun q => Quot.mk (RelBrRel f) (connPicBrCycle f q)) _ y))
      (fun _ _ => by
        apply congrArg (Quot.mk (RelBrRel f))
        apply Subtype.ext
        apply Prod.ext
        · exact (A.deg0.zero_add A.deg0.zero).symm
        · rfl) a b
  map_neg := by
    intro a
    refine @Quot.ind _ _ (fun x =>
      Quot.lift (fun q => Quot.mk (RelBrRel f) (connPicBrCycle f q)) _ ((picGrp B).neg x) =
      (relBrGrp f).neg (Quot.lift (fun q => Quot.mk (RelBrRel f) (connPicBrCycle f q)) _ x))
      (fun _ => by
        apply congrArg (Quot.mk (RelBrRel f))
        apply Subtype.ext
        apply Prod.ext
        · exact (ab_neg_zero A.deg0).symm
        · rfl) a

private def forgetBrHom {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    AbHom (relBrGrp f) (brGrp A) where
  toFun := Quot.lift (fun p => Quot.mk (BrRel A) p.1.1)
    (fun _ _ ⟨a1, _, h1, _⟩ => Quot.sound ⟨a1, h1⟩)
  map_zero := rfl
  map_add := by
    intro a b
    refine quotInd2 (P := fun x y =>
      Quot.lift (fun p => Quot.mk (BrRel A) p.1.1) _ ((relBrGrp f).add x y) =
      (brGrp A).add (Quot.lift (fun p => Quot.mk (BrRel A) p.1.1) _ x)
        (Quot.lift (fun p => Quot.mk (BrRel A) p.1.1) _ y))
      (fun _ _ => rfl) a b
  map_neg := by
    intro a
    refine @Quot.ind _ _ (fun x =>
      Quot.lift (fun p => Quot.mk (BrRel A) p.1.1) _ ((relBrGrp f).neg x) =
      (brGrp A).neg (Quot.lift (fun p => Quot.mk (BrRel A) p.1.1) _ x))
      (fun _ => rfl) a

private def mapBrHom {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    AbHom (brGrp A) (brGrp B) where
  toFun := Quot.lift (fun a => Quot.mk (BrRel B) (f.f0.toFun a))
    (fun _ _ ⟨a1, h⟩ => Quot.sound ⟨f.f1.toFun a1, by
      rw [← f.f0.map_neg, ← f.f0.map_add, h, f.comm1]⟩)
  map_zero := congrArg (Quot.mk (BrRel B)) f.f0.map_zero
  map_add := by
    intro a b
    refine quotInd2 (P := fun x y =>
      Quot.lift (fun u => Quot.mk (BrRel B) (f.f0.toFun u)) _ ((brGrp A).add x y) =
      (brGrp B).add (Quot.lift (fun u => Quot.mk (BrRel B) (f.f0.toFun u)) _ x)
        (Quot.lift (fun u => Quot.mk (BrRel B) (f.f0.toFun u)) _ y))
      (fun x y => congrArg (Quot.mk (BrRel B)) (f.f0.map_add x y)) a b
  map_neg := by
    intro a
    refine @Quot.ind _ _ (fun x =>
      Quot.lift (fun u => Quot.mk (BrRel B) (f.f0.toFun u)) _ ((brGrp A).neg x) =
      (brGrp B).neg (Quot.lift (fun u => Quot.mk (BrRel B) (f.f0.toFun u)) _ x))
      (fun x => congrArg (Quot.mk (BrRel B)) (f.f0.map_neg x)) a

/-! ### Section 4: Exactness at all eight positions (Part 1) -/

private theorem exact_RelU_pf {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    IsInjective (iRelUHom f) := by
  intro x hx
  have hval : x.1 = A.deg2.zero := congrArg Subtype.val hx
  exact Subtype.ext hval

private theorem exact_UA_pf {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    IsExactAt (iRelUHom f) (mapUHom f) := by
  intro x
  constructor
  · intro hx
    have hval : f.f2.toFun x.1 = B.deg2.zero := congrArg Subtype.val hx
    exact ⟨⟨x.1, ⟨x.2, hval⟩⟩, Subtype.ext rfl⟩
  · rintro ⟨r, hr⟩
    have hval : r.1 = x.1 := congrArg Subtype.val hr
    exact Subtype.ext (by show f.f2.toFun x.1 = B.deg2.zero; rw [← hval]; exact r.2.2)

private theorem exact_UB_pf {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    IsExactAt (mapUHom f) (connUPicHom f) := by
  intro y
  constructor
  · intro hy
    have hrel : RelPicRel f (connUPicCycle f y) (relPicZeroCycle f) :=
      quotExact (relPicRel_refl f) (relPicRel_symm f) (relPicRel_trans f) hy
    rcases hrel with ⟨a2, h1, h2⟩
    have hd2 : A.d2.toFun (A.deg2.neg a2) = A.deg1.zero := by
      rw [A.d2.map_neg, ← h1]
      show A.deg1.neg (A.deg1.add A.deg1.zero (A.deg1.neg A.deg1.zero)) = A.deg1.zero
      rw [ab_add_right_neg, ab_neg_zero]
    have hf2 : f.f2.toFun (A.deg2.neg a2) = y.1 := by
      rw [f.f2.map_neg, ← h2]
      show B.deg2.add y.1 (B.deg2.neg B.deg2.zero) = y.1
      rw [ab_neg_zero, B.deg2.add_zero]
    exact ⟨⟨A.deg2.neg a2, hd2⟩, Subtype.ext hf2⟩
  · rintro ⟨x, hx⟩
    have hval : f.f2.toFun x.1 = y.1 := congrArg Subtype.val hx
    refine Quot.sound ⟨A.deg2.neg x.1, ?_, ?_⟩
    · show A.deg1.add A.deg1.zero (A.deg1.neg A.deg1.zero) = A.d2.toFun (A.deg2.neg x.1)
      rw [ab_add_right_neg, A.d2.map_neg, x.2, ab_neg_zero]
    · show B.deg2.add y.1 (B.deg2.neg B.deg2.zero) = B.deg2.neg (f.f2.toFun (A.deg2.neg x.1))
      rw [ab_neg_zero, B.deg2.add_zero, f.f2.map_neg, ab_neg_neg, hval]

private theorem exact_RelPic_pf {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    IsExactAt (connUPicHom f) (forgetPicHom f) := by
  intro q
  refine @Quot.ind _ _ (fun q => (forgetPicHom f).toFun q = (picGrp A).zero ↔ ∃ x, (connUPicHom f).toFun x = q) (fun p => ?_) q
  constructor
  · intro hp
    have hrel : PicRel A ⟨p.1.1, p.2.1⟩ (picZeroCycle A) :=
      quotExact (picRel_refl A) (picRel_symm A) (picRel_trans A) hp
    rcases hrel with ⟨a2, ha2⟩
    have hp1 : p.1.1 = A.d2.toFun a2 := by
      have h' : A.deg1.add p.1.1 (A.deg1.neg A.deg1.zero) = A.d2.toFun a2 := ha2
      rw [ab_neg_zero, A.deg1.add_zero] at h'
      exact h'
    let y : UnitCarrier B := ⟨B.deg2.add p.1.2 (f.f2.toFun a2), by
      rw [B.d2.map_add, ← f.comm2, ← hp1, B.deg1.add_comm]
      exact p.2.2⟩
    refine ⟨y, ?_⟩
    refine Quot.sound ⟨A.deg2.neg a2, ?_, ?_⟩
    · show A.deg1.add A.deg1.zero (A.deg1.neg p.1.1) = A.d2.toFun (A.deg2.neg a2)
      rw [A.deg1.zero_add, A.d2.map_neg, hp1]
    · show B.deg2.add (B.deg2.add p.1.2 (f.f2.toFun a2)) (B.deg2.neg p.1.2) =
           B.deg2.neg (f.f2.toFun (A.deg2.neg a2))
      rw [f.f2.map_neg, ab_neg_neg, B.deg2.add_comm p.1.2 (f.f2.toFun a2),
        B.deg2.add_assoc, ab_add_right_neg, B.deg2.add_zero]
  · rintro ⟨y, hy⟩
    rw [← hy]
    rfl

private theorem exact_PicA_pf {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    IsExactAt (forgetPicHom f) (mapPicHom f) := by
  intro q
  refine @Quot.ind _ _ (fun q => (mapPicHom f).toFun q = (picGrp B).zero ↔ ∃ x, (forgetPicHom f).toFun x = q) (fun p => ?_) q
  constructor
  · intro hp
    have hrel : PicRel B (pushPicCycle f p) (picZeroCycle B) :=
      quotExact (picRel_refl B) (picRel_symm B) (picRel_trans B) hp
    rcases hrel with ⟨b2, hb2⟩
    have hf1 : f.f1.toFun p.1 = B.d2.toFun b2 := by
      have h' : B.deg1.add (f.f1.toFun p.1) (B.deg1.neg B.deg1.zero) = B.d2.toFun b2 := hb2
      rw [ab_neg_zero, B.deg1.add_zero] at h'
      exact h'
    let r : RelPicCycle f := ⟨(p.1, B.deg2.neg b2),
      ⟨p.2, by rw [hf1, B.d2.map_neg, ab_add_right_neg]⟩⟩
    exact ⟨Quot.mk (RelPicRel f) r, rfl⟩
  · rintro ⟨r, hr⟩
    refine @Quot.ind _ _ (fun r => (forgetPicHom f).toFun r = Quot.mk (PicRel A) p → (mapPicHom f).toFun (Quot.mk (PicRel A) p) = (picGrp B).zero) (fun rc hrc => ?_) r hr
    have hrel : PicRel A ⟨rc.1.1, rc.2.1⟩ p :=
      quotExact (picRel_refl A) (picRel_symm A) (picRel_trans A) hrc
    rcases hrel with ⟨a2, ha2⟩
    have hp_eq : p.1 = A.deg1.add rc.1.1 (A.deg1.neg (A.d2.toFun a2)) := by
      have h1 : A.deg1.add (A.deg1.add rc.1.1 (A.deg1.neg p.1)) (A.deg1.add p.1 (A.deg1.neg (A.d2.toFun a2))) =
          A.deg1.add (A.d2.toFun a2) (A.deg1.add p.1 (A.deg1.neg (A.d2.toFun a2))) :=
        congrArg (fun z => A.deg1.add z (A.deg1.add p.1 (A.deg1.neg (A.d2.toFun a2)))) ha2
      rw [ab_sub_add_sub, A.deg1.add_comm (A.d2.toFun a2),
        A.deg1.add_assoc, A.deg1.add_left_neg, A.deg1.add_zero] at h1
      exact h1.symm
    refine Quot.sound ⟨B.deg2.add (B.deg2.neg rc.1.2) (B.deg2.neg (f.f2.toFun a2)), ?_⟩
    show B.deg1.add (f.f1.toFun p.1) (B.deg1.neg B.deg1.zero) =
      B.d2.toFun (B.deg2.add (B.deg2.neg rc.1.2) (B.deg2.neg (f.f2.toFun a2)))
    rw [ab_neg_zero, B.deg1.add_zero, hp_eq, f.f1.map_add, f.f1.map_neg, f.comm2,
      B.d2.map_add, B.d2.map_neg, B.d2.map_neg]
    have hrc2 : f.f1.toFun rc.1.1 = B.deg1.neg (B.d2.toFun rc.1.2) :=
      (ab_add_eq_zero_iff B.deg1 _ _).mp rc.2.2
    rw [hrc2]

private theorem exact_PicB_pf {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    IsExactAt (mapPicHom f) (connPicBrHom f) := by
  intro q
  refine @Quot.ind _ _ (fun q => (connPicBrHom f).toFun q = (relBrGrp f).zero ↔ ∃ x, (mapPicHom f).toFun x = q) (fun p => ?_) q
  constructor
  · intro hp
    have hrel : RelBrRel f (connPicBrCycle f p) (relBrZeroCycle f) :=
      quotExact (relBrRel_refl f) (relBrRel_symm f) (relBrRel_trans f) hp
    rcases hrel with ⟨a1, b2, h1, h2⟩
    have hd1 : A.d1.toFun a1 = A.deg0.zero := by
      have h' : A.deg0.add A.deg0.zero (A.deg0.neg A.deg0.zero) = A.d1.toFun a1 := h1
      rw [ab_add_right_neg] at h'
      exact h'.symm
    have hb1 : p.1 = B.deg1.add (f.f1.toFun a1) (B.d2.toFun b2) := by
      have h' : B.deg1.add p.1 (B.deg1.neg B.deg1.zero) = B.deg1.add (f.f1.toFun a1) (B.d2.toFun b2) := h2
      rw [ab_neg_zero, B.deg1.add_zero] at h'
      exact h'
    refine ⟨Quot.mk (PicRel A) ⟨a1, hd1⟩, ?_⟩
    refine Quot.sound ⟨B.deg2.neg b2, ?_⟩
    show B.deg1.add (f.f1.toFun a1) (B.deg1.neg p.1) = B.d2.toFun (B.deg2.neg b2)
    rw [hb1, ab_neg_add, ← B.deg1.add_assoc, ab_add_right_neg, B.deg1.zero_add, B.d2.map_neg]
  · rintro ⟨a, ha⟩
    refine @Quot.ind _ _ (fun a => (mapPicHom f).toFun a = Quot.mk (PicRel B) p → (connPicBrHom f).toFun (Quot.mk (PicRel B) p) = (relBrGrp f).zero) (fun ac hac => ?_) a ha
    have hrel : PicRel B (pushPicCycle f ac) p :=
      quotExact (picRel_refl B) (picRel_symm B) (picRel_trans B) hac
    rcases hrel with ⟨b2, hb2⟩
    refine Quot.sound ⟨ac.1, B.deg2.neg b2, ?_, ?_⟩
    · show A.deg0.add A.deg0.zero (A.deg0.neg A.deg0.zero) = A.d1.toFun ac.1
      rw [ab_add_right_neg, ac.2]
    · show B.deg1.add p.1 (B.deg1.neg B.deg1.zero) =
           B.deg1.add (f.f1.toFun ac.1) (B.d2.toFun (B.deg2.neg b2))
      rw [ab_neg_zero, B.deg1.add_zero, B.d2.map_neg]
      have h1 : B.deg1.add (f.f1.toFun ac.1) (B.deg1.neg p.1) = B.d2.toFun b2 := hb2
      have h2 : B.deg1.add (B.deg1.add (f.f1.toFun ac.1) (B.deg1.neg p.1))
          (B.deg1.add p.1 (B.deg1.neg (B.d2.toFun b2))) =
          B.deg1.add (B.d2.toFun b2) (B.deg1.add p.1 (B.deg1.neg (B.d2.toFun b2))) :=
        congrArg (fun z => B.deg1.add z (B.deg1.add p.1 (B.deg1.neg (B.d2.toFun b2)))) h1
      rw [ab_sub_add_sub, B.deg1.add_comm (B.d2.toFun b2),
        B.deg1.add_assoc, B.deg1.add_left_neg, B.deg1.add_zero] at h2
      exact h2.symm

private theorem exact_RelBr_pf {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    IsExactAt (connPicBrHom f) (forgetBrHom f) := by
  intro q
  refine @Quot.ind _ _ (fun q => (forgetBrHom f).toFun q = (brGrp A).zero ↔ ∃ x, (connPicBrHom f).toFun x = q) (fun p => ?_) q
  constructor
  · intro hp
    have hrel : BrRel A p.1.1 A.deg0.zero :=
      quotExact (brRel_refl A) (brRel_symm A) (brRel_trans A) hp
    rcases hrel with ⟨a1, ha1⟩
    have hp1 : p.1.1 = A.d1.toFun a1 := by
      rw [ab_neg_zero, A.deg0.add_zero] at ha1
      exact ha1
    have hd1q : B.d1.toFun (B.deg1.add p.1.2 (B.deg1.neg (f.f1.toFun a1))) = B.deg0.zero := by
      rw [B.d1.map_add, B.d1.map_neg, ← f.comm1, ← hp1, B.deg0.add_comm]
      have hneg := congrArg B.deg0.neg p.2
      rw [ab_neg_zero, ab_neg_sub] at hneg
      rw [B.deg0.add_comm]
      exact hneg
    let qc : PicCycle B := ⟨B.deg1.add p.1.2 (B.deg1.neg (f.f1.toFun a1)), hd1q⟩
    refine ⟨Quot.mk (PicRel B) qc, ?_⟩
    refine Quot.sound ⟨A.deg1.neg a1, B.deg2.zero, ?_, ?_⟩
    · show A.deg0.add A.deg0.zero (A.deg0.neg p.1.1) = A.d1.toFun (A.deg1.neg a1)
      rw [A.deg0.zero_add, A.d1.map_neg, hp1]
    · show B.deg1.add (B.deg1.add p.1.2 (B.deg1.neg (f.f1.toFun a1))) (B.deg1.neg p.1.2) =
           B.deg1.add (f.f1.toFun (A.deg1.neg a1)) (B.d2.toFun B.deg2.zero)
      rw [B.d2.map_zero, B.deg1.add_zero, f.f1.map_neg, B.deg1.add_comm p.1.2,
        B.deg1.add_assoc, ab_add_right_neg, B.deg1.add_zero]
  · rintro ⟨b, hb⟩
    refine @Quot.ind _ _ (fun b => (connPicBrHom f).toFun b = Quot.mk (RelBrRel f) p → (forgetBrHom f).toFun (Quot.mk (RelBrRel f) p) = (brGrp A).zero) (fun _ hbc => ?_) b hb
    rw [← hbc]
    rfl

private theorem exact_BrA_pf {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    IsExactAt (forgetBrHom f) (mapBrHom f) := by
  intro q
  refine @Quot.ind _ _ (fun q => (mapBrHom f).toFun q = (brGrp B).zero ↔ ∃ x, (forgetBrHom f).toFun x = q) (fun a0 => ?_) q
  constructor
  · intro ha0
    have hrel : BrRel B (f.f0.toFun a0) B.deg0.zero :=
      quotExact (brRel_refl B) (brRel_symm B) (brRel_trans B) ha0
    rcases hrel with ⟨b1, hb1⟩
    have hf0 : f.f0.toFun a0 = B.d1.toFun b1 := by
      rw [ab_neg_zero, B.deg0.add_zero] at hb1
      exact hb1
    let r : RelBrCycle f := ⟨(a0, b1), by rw [hf0, ab_add_right_neg]⟩
    exact ⟨Quot.mk (RelBrRel f) r, rfl⟩
  · rintro ⟨r, hr⟩
    refine @Quot.ind _ _ (fun r => (forgetBrHom f).toFun r = Quot.mk (BrRel A) a0 → (mapBrHom f).toFun (Quot.mk (BrRel A) a0) = (brGrp B).zero) (fun rc hrc => ?_) r hr
    have hrel : BrRel A rc.1.1 a0 :=
      quotExact (brRel_refl A) (brRel_symm A) (brRel_trans A) hrc
    rcases hrel with ⟨a1, ha1⟩
    have ha0_eq : a0 = A.deg0.add rc.1.1 (A.deg0.neg (A.d1.toFun a1)) := by
      have h1 : A.deg0.add (A.deg0.add rc.1.1 (A.deg0.neg a0)) (A.deg0.add a0 (A.deg0.neg (A.d1.toFun a1))) =
          A.deg0.add (A.d1.toFun a1) (A.deg0.add a0 (A.deg0.neg (A.d1.toFun a1))) :=
        congrArg (fun z => A.deg0.add z (A.deg0.add a0 (A.deg0.neg (A.d1.toFun a1)))) ha1
      rw [ab_sub_add_sub, A.deg0.add_comm (A.d1.toFun a1),
        A.deg0.add_assoc, A.deg0.add_left_neg, A.deg0.add_zero] at h1
      exact h1.symm
    have hrc0 : f.f0.toFun rc.1.1 = B.d1.toFun rc.1.2 :=
      (ab_sub_eq_zero_iff B.deg0 _ _).mp rc.2
    refine Quot.sound ⟨B.deg1.add rc.1.2 (B.deg1.neg (f.f1.toFun a1)), ?_⟩
    rw [ab_neg_zero, B.deg0.add_zero, ha0_eq, f.f0.map_add, f.f0.map_neg, f.comm1,
      hrc0, B.d1.map_add, B.d1.map_neg]

private def mkPicardBrauerSequence {A B : PicardBrauerSpectrum} (f : SpectrumMor A B) :
    PicardBrauerSequence f where
  gRelU := relUnitGrp f
  gUA := unitGrp A
  gUB := unitGrp B
  gRelPic := relPicGrp f
  gPicA := picGrp A
  gPicB := picGrp B
  gRelBr := relBrGrp f
  gBrA := brGrp A
  gBrB := brGrp B
  hcRelU := rfl
  hcUA := rfl
  hcUB := rfl
  hcRelPic := rfl
  hcPicA := rfl
  hcPicB := rfl
  hcRelBr := rfl
  hcBrA := rfl
  hcBrB := rfl
  iRelU := iRelUHom f
  mapU := mapUHom f
  connUPic := connUPicHom f
  forgetPic := forgetPicHom f
  mapPic := mapPicHom f
  connPicBr := connPicBrHom f
  forgetBr := forgetBrHom f
  mapBr := mapBrHom f
  add_UB_val := fun _ _ => rfl
  zero_RelPic := rfl
  zero_RelBr := rfl
  zero_BrA := rfl
  iRelU_val := fun _ => rfl
  mapU_val := fun _ => rfl
  connUPic_val := fun _ => rfl
  forgetPic_val := fun _ => rfl
  mapPic_val := fun _ => rfl
  connPicBr_val := fun _ => rfl
  forgetBr_val := fun _ => rfl
  mapBr_val := fun _ => rfl
  exact_RelU := exact_RelU_pf f
  exact_UA := exact_UA_pf f
  exact_UB := exact_UB_pf f
  exact_RelPic := exact_RelPic_pf f
  exact_PicA := exact_PicA_pf f
  exact_PicB := exact_PicB_pf f
  exact_RelBr := exact_RelBr_pf f
  exact_BrA := exact_BrA_pf f

/-! ### Section 5: Naturality of connecting homomorphisms (Part 2) -/

private def sqRelPicMap {A B A' B' : PicardBrauerSpectrum}
    {f : SpectrumMor A B} {f' : SpectrumMor A' B'}
    (sq : SpectrumSquare f f') : RelPicCarrier f → RelPicCarrier f' :=
  Quot.lift (fun p => Quot.mk (RelPicRel f') (sqRelPicCycle sq p))
    (fun _ _ ⟨a2, h1, h2⟩ => Quot.sound ⟨sq.alpha.f2.toFun a2,
      by show A'.deg1.add (sq.alpha.f1.toFun _) (A'.deg1.neg (sq.alpha.f1.toFun _)) =
              A'.d2.toFun (sq.alpha.f2.toFun a2)
         rw [← sq.alpha.f1.map_neg, ← sq.alpha.f1.map_add, h1, sq.alpha.comm2],
      by show B'.deg2.add (sq.beta.f2.toFun _) (B'.deg2.neg (sq.beta.f2.toFun _)) =
              B'.deg2.neg (f'.f2.toFun (sq.alpha.f2.toFun a2))
         rw [← sq.beta.f2.map_neg, ← sq.beta.f2.map_add, h2, sq.beta.f2.map_neg, sq.sq2]⟩)

private def sqRelBrMap {A B A' B' : PicardBrauerSpectrum}
    {f : SpectrumMor A B} {f' : SpectrumMor A' B'}
    (sq : SpectrumSquare f f') : RelBrCarrier f → RelBrCarrier f' :=
  Quot.lift (fun p => Quot.mk (RelBrRel f') (sqRelBrCycle sq p))
    (fun _ _ ⟨a1, b2, h1, h2⟩ => Quot.sound ⟨sq.alpha.f1.toFun a1, sq.beta.f2.toFun b2,
      by show A'.deg0.add (sq.alpha.f0.toFun _) (A'.deg0.neg (sq.alpha.f0.toFun _)) =
              A'.d1.toFun (sq.alpha.f1.toFun a1)
         rw [← sq.alpha.f0.map_neg, ← sq.alpha.f0.map_add, h1, sq.alpha.comm1],
      by show B'.deg1.add (sq.beta.f1.toFun _) (B'.deg1.neg (sq.beta.f1.toFun _)) =
              B'.deg1.add (f'.f1.toFun (sq.alpha.f1.toFun a1)) (B'.d2.toFun (sq.beta.f2.toFun b2))
         rw [← sq.beta.f1.map_neg, ← sq.beta.f1.map_add, h2, sq.beta.f1.map_add,
           sq.sq1, sq.beta.comm2]⟩)

private theorem naturality_pf {A B A' B' : PicardBrauerSpectrum}
    {f : SpectrumMor A B} {f' : SpectrumMor A' B'}
    (sq : SpectrumSquare f f')
    (s : PicardBrauerSequence f) (s' : PicardBrauerSequence f') :
    ∃ (relPicMap : RelPicCarrier f → RelPicCarrier f')
      (relBrMap : RelBrCarrier f → RelBrCarrier f'),
      (∀ p : RelPicCycle f, relPicMap (Quot.mk (RelPicRel f) p) =
        Quot.mk (RelPicRel f') (sqRelPicCycle sq p)) ∧
      (∀ p : RelBrCycle f, relBrMap (Quot.mk (RelBrRel f) p) =
        Quot.mk (RelBrRel f') (sqRelBrCycle sq p)) ∧
      (∀ y : UnitCarrier B,
        relPicMap (Eq.rec (motive := fun T _ => T)
          (s.connUPic.toFun (Eq.rec (motive := fun T _ => T) y s.hcUB.symm)) s.hcRelPic) =
        Eq.rec (motive := fun T _ => T)
          (s'.connUPic.toFun (Eq.rec (motive := fun T _ => T)
            ⟨sq.beta.f2.toFun y.1, by rw [← sq.beta.comm2, y.2, sq.beta.f1.map_zero]⟩
            s'.hcUB.symm)) s'.hcRelPic) ∧
      (∀ q : PicCycle B,
        relBrMap (Eq.rec (motive := fun T _ => T)
          (s.connPicBr.toFun (Eq.rec (motive := fun T _ => T) (Quot.mk (PicRel B) q) s.hcPicB.symm)) s.hcRelBr) =
        Eq.rec (motive := fun T _ => T)
          (s'.connPicBr.toFun (Eq.rec (motive := fun T _ => T)
            (Quot.mk (PicRel B') (pushPicCycle sq.beta q)) s'.hcPicB.symm)) s'.hcRelBr) := by
  refine ⟨sqRelPicMap sq, sqRelBrMap sq, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro y
    have h1 := s.connUPic_val y
    have h2 := s'.connUPic_val ⟨sq.beta.f2.toFun y.1, by rw [← sq.beta.comm2, y.2, sq.beta.f1.map_zero]⟩
    have h3 : sqRelPicMap sq (Quot.mk (RelPicRel f) (connUPicCycle f y)) =
        Quot.mk (RelPicRel f') (connUPicCycle f'
          ⟨sq.beta.f2.toFun y.1, by rw [← sq.beta.comm2, y.2, sq.beta.f1.map_zero]⟩) :=
      congrArg (Quot.mk (RelPicRel f')) (Subtype.ext (Prod.ext sq.alpha.f1.map_zero rfl))
    exact (congrArg (sqRelPicMap sq) h1).trans (h3.trans h2.symm)
  · intro q
    have h1 := s.connPicBr_val q
    have h2 := s'.connPicBr_val (pushPicCycle sq.beta q)
    have h3 : sqRelBrMap sq (Quot.mk (RelBrRel f) (connPicBrCycle f q)) =
        Quot.mk (RelBrRel f') (connPicBrCycle f' (pushPicCycle sq.beta q)) :=
      congrArg (Quot.mk (RelBrRel f')) (Subtype.ext (Prod.ext sq.alpha.f0.map_zero rfl))
    exact (congrArg (sqRelBrMap sq) h1).trans (h3.trans h2.symm)

/-! ### Section 6: Concrete non-degeneracy witness (Part 3) -/

private theorem cast_cancel_symm {α β : Type} (h : α = β) (x : α) :
    Eq.rec (motive := fun T _ => T) (Eq.rec (motive := fun T _ => T) x h) h.symm = x := by
  cases h; rfl

private def toInt (x : Int) : Int := x

private def relPicParity : RelPicCarrier witnessMor → Int :=
  Quot.lift (fun p => toInt p.1.2 % 2)
    (fun p q ⟨a2, _, h2⟩ => by
      let x : Int := p.1.2
      let y : Int := q.1.2
      let z : Int := a2
      have h : x + (-y) = -(z + z) := h2
      show x % 2 = y % 2
      omega)

private def relBrParity : RelBrCarrier witnessMor → Int :=
  Quot.lift (fun p => toInt p.1.2 % 2)
    (fun p q ⟨a1, _, _, h2⟩ => by
      let x : Int := p.1.2
      let y : Int := q.1.2
      let z : Int := a1
      have h : x + (-y) = (z + z) + 0 := h2
      show x % 2 = y % 2
      omega)

private def brAParity : BrCarrier witnessA → Int :=
  Quot.lift (fun a => toInt a % 2)
    (fun u v ⟨a1, h⟩ => by
      let x : Int := u
      let y : Int := v
      let z : Int := a1
      have h' : x + (-y) = z + z := h
      show x % 2 = y % 2
      omega)

private theorem witness_nondegenerate (s : PicardBrauerSequence witnessMor) :
    let u1 : s.gUB.carrier := Eq.rec (motive := fun T _ => T) (⟨(1 : Int), rfl⟩ : UnitCarrier witnessB) s.hcUB.symm
    let p1 : s.gPicB.carrier := Eq.rec (motive := fun T _ => T) (Quot.mk (PicRel witnessB) ⟨(1 : Int), rfl⟩) s.hcPicB.symm
    s.connUPic.toFun u1 ≠ s.gRelPic.zero ∧
    s.gRelPic.add (s.connUPic.toFun u1) (s.connUPic.toFun u1) = s.gRelPic.zero ∧
    s.connPicBr.toFun p1 ≠ s.gRelBr.zero ∧
    ∃ r : s.gRelBr.carrier,
      Eq.rec (motive := fun T _ => T) (s.forgetBr.toFun r) s.hcBrA = Quot.mk (BrRel witnessA) (1 : Int) ∧
      Quot.mk (BrRel witnessA) (1 : Int) ≠ Eq.rec (motive := fun T _ => T) s.gBrA.zero s.hcBrA := by
  intro u1 p1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hcast : Eq.rec (motive := fun T _ => T) (s.connUPic.toFun u1) s.hcRelPic =
        Eq.rec (motive := fun T _ => T) s.gRelPic.zero s.hcRelPic :=
      congrArg (fun z => Eq.rec (motive := fun T _ => T) z s.hcRelPic) heq
    have h1 := s.connUPic_val (⟨(1 : Int), rfl⟩ : UnitCarrier witnessB)
    have h0 := s.zero_RelPic
    have hq : Quot.mk (RelPicRel witnessMor) (connUPicCycle witnessMor ⟨(1 : Int), rfl⟩) =
        Quot.mk (RelPicRel witnessMor) ⟨(witnessA.deg1.zero, witnessB.deg2.zero),
          ⟨witnessA.d1.map_zero, by rw [witnessMor.f1.map_zero, witnessB.d2.map_zero, witnessB.deg1.zero_add]⟩⟩ :=
      h1.symm.trans (hcast.trans h0)
    have hpar := congrArg relPicParity hq
    have hval : ((1 : Int) % 2) = ((0 : Int) % 2) := hpar
    omega
  · rw [← s.connUPic.map_add]
    refine (s.exact_UB (s.gUB.add u1 u1)).mpr ?_
    let a1 : s.gUA.carrier := Eq.rec (motive := fun T _ => T) (⟨(1 : Int), rfl⟩ : UnitCarrier witnessA) s.hcUA.symm
    refine ⟨a1, ?_⟩
    have hval_eq :
        (Eq.rec (motive := fun T _ => T) (s.mapU.toFun a1) s.hcUB : UnitCarrier witnessB) =
        (Eq.rec (motive := fun T _ => T) (s.gUB.add u1 u1) s.hcUB : UnitCarrier witnessB) := by
      apply Subtype.ext
      have h1 := s.mapU_val (⟨(1 : Int), rfl⟩ : UnitCarrier witnessA)
      have h2 := s.add_UB_val (⟨(1 : Int), rfl⟩ : UnitCarrier witnessB) (⟨(1 : Int), rfl⟩ : UnitCarrier witnessB)
      exact h1.trans h2.symm
    have hback := congrArg (fun z => Eq.rec (motive := fun T _ => T) z s.hcUB.symm) hval_eq
    rw [cast_cancel_symm, cast_cancel_symm] at hback
    exact hback
  · intro heq
    have hcast : Eq.rec (motive := fun T _ => T) (s.connPicBr.toFun p1) s.hcRelBr =
        Eq.rec (motive := fun T _ => T) s.gRelBr.zero s.hcRelBr :=
      congrArg (fun z => Eq.rec (motive := fun T _ => T) z s.hcRelBr) heq
    have h1 := s.connPicBr_val (⟨(1 : Int), rfl⟩ : PicCycle witnessB)
    have h0 := s.zero_RelBr
    have hq : Quot.mk (RelBrRel witnessMor) (connPicBrCycle witnessMor ⟨(1 : Int), rfl⟩) =
        Quot.mk (RelBrRel witnessMor) ⟨(witnessA.deg0.zero, witnessB.deg1.zero), by
          have hneg : witnessB.deg0.neg witnessB.deg0.zero = witnessB.deg0.zero := by
            have h := witnessB.deg0.add_left_neg witnessB.deg0.zero
            rw [witnessB.deg0.add_zero] at h
            exact h
          rw [witnessMor.f0.map_zero, witnessB.d1.map_zero, hneg, witnessB.deg0.zero_add]⟩ :=
      h1.symm.trans (hcast.trans h0)
    have hpar := congrArg relBrParity hq
    have hval : ((1 : Int) % 2) = ((0 : Int) % 2) := hpar
    omega
  · let rc : RelBrCycle witnessMor := ⟨((1 : Int), (0 : Int)), rfl⟩
    let r : s.gRelBr.carrier := Eq.rec (motive := fun T _ => T) (Quot.mk (RelBrRel witnessMor) rc) s.hcRelBr.symm
    refine ⟨r, s.forgetBr_val rc, ?_⟩
    intro heq
    have hq : Quot.mk (BrRel witnessA) (1 : Int) = Quot.mk (BrRel witnessA) witnessA.deg0.zero :=
      heq.trans s.zero_BrA
    have hpar := congrArg brAParity hq
    have hval : ((1 : Int) % 2) = ((0 : Int) % 2) := hpar
    omega

/-! ### Section 7: Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_171757.main := by
  exact ⟨fun _ _ f => ⟨mkPicardBrauerSequence f⟩,
    fun _ _ _ _ _ _ sq s s' => naturality_pf sq s s',
    fun s => witness_nondegenerate s⟩
