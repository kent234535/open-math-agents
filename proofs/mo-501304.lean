import OMAStatements.S_mo_501304

open OMA.S_mo_501304

namespace OMA.S_mo_501304_Proof

/-! ## Section 1: Abelian Group & Homomorphism Algebra -/

private theorem ab_add_right_neg (A : AbGroup) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGroup) (x : A.Carrier) : A.neg (A.neg x) = x := by
  have h1 : A.add (A.neg (A.neg x)) (A.neg x) = A.zero := A.add_left_neg (A.neg x)
  have h2 : A.add (A.neg (A.neg x)) (A.add (A.neg x) x) = A.neg (A.neg x) := by
    rw [A.add_left_neg, A.add_zero]
  rw [← A.add_assoc, h1, A.zero_add] at h2
  exact h2.symm

private theorem ab_neg_add (A : AbGroup) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h1 : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_comm (A.neg y) x,
        A.add_assoc x, A.add_left_neg, A.add_zero, A.add_left_neg]
  have h2 : A.add (A.neg (A.add x y)) (A.add x y) = A.zero := A.add_left_neg _
  have h3 : A.add (A.add (A.neg x) (A.neg y)) (A.add (A.add x y) (A.neg (A.add x y))) =
            A.add (A.neg x) (A.neg y) := by
    rw [A.add_comm (A.add x y), h2, A.add_zero]
  rw [← A.add_assoc, h1, A.zero_add] at h3
  exact h3

private theorem ab_add_add_add_comm (A : AbGroup) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem ab_add_eq_zero_iff (A : AbGroup) (x y : A.Carrier) :
    A.add x y = A.zero ↔ A.neg x = y := by
  constructor
  · intro h
    have h1 : A.add (A.neg x) (A.add x y) = A.add (A.neg x) A.zero :=
      congrArg (fun z => A.add (A.neg x) z) h
    rw [← A.add_assoc, A.add_left_neg, A.zero_add, A.add_zero] at h1
    exact h1.symm
  · intro h
    rw [← h, ab_add_right_neg]

private theorem abHom_ext {A B : AbGroup} {f g : AbHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr 1
  funext x
  exact h x

private theorem hom1_ext {A B : GradedAb} {f g : Hom1 A B}
    (h : ∀ p x, (f p).toFun x = (g p).toFun x) : f = g := by
  funext p; exact abHom_ext (h p)

private theorem hom2_ext {A B : GradedAb} {f g : Hom2 A B}
    (h : ∀ p x, (f p).toFun x = (g p).toFun x) : f = g := by
  funext p; exact abHom_ext (h p)

private theorem hom3_ext {A B : GradedAb} {f g : Hom3 A B}
    (h : ∀ p x, (f p).toFun x = (g p).toFun x) : f = g := by
  funext p; exact abHom_ext (h p)

private theorem subHom1_self {A B : GradedAb} (f : Hom1 A B) :
    subHom1 f f = zeroHom1 A B :=
  hom1_ext fun p _ => ab_add_right_neg (B.deg (p + 1)) _

private theorem negHom1_sub {A B : GradedAb} (f g : Hom1 A B) :
    negHom1 (subHom1 f g) = subHom1 g f :=
  hom1_ext fun p _ => by
    dsimp [negHom1, subHom1, addHom1, abNeg, abAdd]
    rw [ab_neg_add, ab_neg_neg, (B.deg (p + 1)).add_comm]

private theorem addHom1_sub_sub {A B : GradedAb} (a b c : Hom1 A B) :
    addHom1 (subHom1 a b) (subHom1 b c) = subHom1 a c :=
  hom1_ext fun p _ => by
    dsimp [addHom1, subHom1, negHom1, abAdd, abNeg]
    rw [(B.deg (p + 1)).add_assoc, ← (B.deg (p + 1)).add_assoc ((B.deg (p + 1)).neg _),
        (B.deg (p + 1)).add_left_neg, (B.deg (p + 1)).zero_add]

private theorem addHom2_zero {A B : GradedAb} (f : Hom2 A B) :
    addHom2 f (zeroHom2 A B) = f :=
  hom2_ext fun p _ => (B.deg (p + 1 + 1)).add_zero _

private theorem zero_addHom2 {A B : GradedAb} (f : Hom2 A B) :
    addHom2 (zeroHom2 A B) f = f :=
  hom2_ext fun p _ => (B.deg (p + 1 + 1)).zero_add _

private theorem addHom2_comm {A B : GradedAb} (f g : Hom2 A B) :
    addHom2 f g = addHom2 g f :=
  hom2_ext fun p _ => (B.deg (p + 1 + 1)).add_comm _ _

private theorem addHom2_assoc {A B : GradedAb} (f g h : Hom2 A B) :
    addHom2 (addHom2 f g) h = addHom2 f (addHom2 g h) :=
  hom2_ext fun p _ => (B.deg (p + 1 + 1)).add_assoc _ _ _

private theorem negHom2_neg {A B : GradedAb} (f : Hom2 A B) :
    negHom2 (negHom2 f) = f :=
  hom2_ext fun p _ => ab_neg_neg (B.deg (p + 1 + 1)) _

private theorem subHom2_self {A B : GradedAb} (f : Hom2 A B) :
    subHom2 f f = zeroHom2 A B :=
  hom2_ext fun p _ => ab_add_right_neg (B.deg (p + 1 + 1)) _

private theorem negHom2_sub {A B : GradedAb} (f g : Hom2 A B) :
    negHom2 (subHom2 f g) = subHom2 g f :=
  hom2_ext fun p _ => by
    dsimp [negHom2, subHom2, addHom2, abNeg, abAdd]
    rw [ab_neg_add, ab_neg_neg, (B.deg (p + 1 + 1)).add_comm]

private theorem addHom2_sub_sub {A B : GradedAb} (a b c : Hom2 A B) :
    addHom2 (subHom2 a b) (subHom2 b c) = subHom2 a c :=
  hom2_ext fun p _ => by
    dsimp [addHom2, subHom2, negHom2, abAdd, abNeg]
    rw [(B.deg (p + 1 + 1)).add_assoc, ← (B.deg (p + 1 + 1)).add_assoc ((B.deg (p + 1 + 1)).neg _),
        (B.deg (p + 1 + 1)).add_left_neg, (B.deg (p + 1 + 1)).zero_add]

private theorem addHom2_eq_zero_iff {A B : GradedAb} (f g : Hom2 A B) :
    addHom2 f g = zeroHom2 A B ↔ negHom2 f = g := by
  constructor
  · intro h
    refine hom2_ext fun p x => ?_
    have hpx := congrArg (fun u => (u p).toFun x) h
    exact (ab_add_eq_zero_iff (B.deg (p + 1 + 1)) _ _).mp hpx
  · intro h
    rw [← h]
    exact hom2_ext fun p _ => ab_add_right_neg (B.deg (p + 1 + 1)) _

private theorem addHom3_zero {A B : GradedAb} (f : Hom3 A B) :
    addHom3 f (zeroHom3 A B) = f :=
  hom3_ext fun p _ => (B.deg (p + 1 + 1 + 1)).add_zero _

private theorem zero_addHom3 {A B : GradedAb} (f : Hom3 A B) :
    addHom3 (zeroHom3 A B) f = f :=
  hom3_ext fun p _ => (B.deg (p + 1 + 1 + 1)).zero_add _

private theorem addHom3_comm {A B : GradedAb} (f g : Hom3 A B) :
    addHom3 f g = addHom3 g f :=
  hom3_ext fun p _ => (B.deg (p + 1 + 1 + 1)).add_comm _ _

private theorem addHom3_assoc {A B : GradedAb} (f g h : Hom3 A B) :
    addHom3 (addHom3 f g) h = addHom3 f (addHom3 g h) :=
  hom3_ext fun p _ => (B.deg (p + 1 + 1 + 1)).add_assoc _ _ _

private theorem subHom3_self {A B : GradedAb} (f : Hom3 A B) :
    subHom3 f f = zeroHom3 A B :=
  hom3_ext fun p _ => ab_add_right_neg (B.deg (p + 1 + 1 + 1)) _

private theorem comp11_zero_left {A B C : GradedAb} (g : Hom1 A B) :
    comp11 (zeroHom1 B C) g = zeroHom2 A C := rfl

private theorem comp11_zero_right {A B C : GradedAb} (f : Hom1 B C) :
    comp11 f (zeroHom1 A B) = zeroHom2 A C :=
  hom2_ext fun p _ => (f (p + 1)).map_zero

private theorem comp11_neg_left {A B C : GradedAb} (f : Hom1 B C) (g : Hom1 A B) :
    comp11 (negHom1 f) g = negHom2 (comp11 f g) := rfl

private theorem comp11_neg_right {A B C : GradedAb} (f : Hom1 B C) (g : Hom1 A B) :
    comp11 f (negHom1 g) = negHom2 (comp11 f g) :=
  hom2_ext fun p _ => (f (p + 1)).map_neg _

private theorem comp12_zero_right {A B C : GradedAb} (f : Hom1 B C) :
    comp12 f (zeroHom2 A B) = zeroHom3 A C :=
  hom3_ext fun p _ => (f (p + 1 + 1)).map_zero

private theorem comp21_zero_left {A B C : GradedAb} (g : Hom1 A B) :
    comp21 (zeroHom2 B C) g = zeroHom3 A C := rfl

private theorem comp12_add_right {A B C : GradedAb} (f : Hom1 B C) (g1 g2 : Hom2 A B) :
    comp12 f (addHom2 g1 g2) = addHom3 (comp12 f g1) (comp12 f g2) :=
  hom3_ext fun p _ => (f (p + 1 + 1)).map_add _ _

private theorem comp21_add_left {A B C : GradedAb} (f1 f2 : Hom2 B C) (g : Hom1 A B) :
    comp21 (addHom2 f1 f2) g = addHom3 (comp21 f1 g) (comp21 f2 g) := rfl

private theorem diff0_zero (Q E : CochainComplex) :
    diff0 Q E (fun p => abZero (Q.gr.deg p) (E.gr.deg p)) = zeroHom1 Q.gr E.gr :=
  hom1_ext fun p _ => by
    dsimp [diff0, subHom1, addHom1, negHom1, comp10, comp01, zeroHom1, abAdd, abNeg, abComp, abZero]
    rw [(E.d p).map_zero, ab_neg_zero, (E.gr.deg (p + 1)).add_zero]

private theorem diff0_neg (Q E : CochainComplex) (h : Hom0 Q.gr E.gr) :
    diff0 Q E (fun p => abNeg (h p)) = negHom1 (diff0 Q E h) :=
  hom1_ext fun p _ => by
    dsimp [diff0, subHom1, addHom1, negHom1, comp10, comp01, abAdd, abNeg, abComp]
    rw [(E.d p).map_neg, ab_neg_add]

private theorem diff0_add (Q E : CochainComplex) (h1 h2 : Hom0 Q.gr E.gr) :
    diff0 Q E (fun p => abAdd (h1 p) (h2 p)) = addHom1 (diff0 Q E h1) (diff0 Q E h2) :=
  hom1_ext fun p _ => by
    dsimp [diff0, subHom1, addHom1, negHom1, comp10, comp01, abAdd, abNeg, abComp]
    rw [(E.d p).map_add, ab_neg_add]
    exact ab_add_add_add_comm (E.gr.deg (p + 1)) _ _ _ _

private theorem diff1_zero (Q E : CochainComplex) :
    diff1 Q E (zeroHom1 Q.gr E.gr) = zeroHom2 Q.gr E.gr := by
  dsimp [diff1]
  rw [comp11_zero_right, comp11_zero_left, addHom2_zero]

private theorem diff1_neg (Q E : CochainComplex) (a : Hom1 Q.gr E.gr) :
    diff1 Q E (negHom1 a) = negHom2 (diff1 Q E a) :=
  hom2_ext fun p _ => by
    dsimp [diff1, addHom2, negHom2, negHom1, comp11, abAdd, abNeg, abComp]
    rw [(E.d (p + 1)).map_neg, ab_neg_add]

private theorem diff1_add (Q E : CochainComplex) (a b : Hom1 Q.gr E.gr) :
    diff1 Q E (addHom1 a b) = addHom2 (diff1 Q E a) (diff1 Q E b) :=
  hom2_ext fun p _ => by
    dsimp [diff1, addHom2, addHom1, comp11, abAdd, abComp]
    rw [(E.d (p + 1)).map_add]
    exact ab_add_add_add_comm (E.gr.deg (p + 1 + 1)) _ _ _ _

private theorem diff2_add (Q E : CochainComplex) (w u : Hom2 Q.gr E.gr) :
    diff2 Q E (addHom2 w u) = addHom3 (diff2 Q E w) (diff2 Q E u) :=
  hom3_ext fun p _ => by
    dsimp [diff2, subHom3, addHom3, negHom3, addHom2, comp12, comp21, abAdd, abNeg, abComp]
    rw [(E.d (p + 1 + 1)).map_add, ab_neg_add]
    exact ab_add_add_add_comm (E.gr.deg (p + 1 + 1 + 1)) _ _ _ _

/-! ## Section 2: Part 1 — RHom Complex, Ext^1/Ext^2 Equivalence, and Yoneda Product -/

private theorem diff1_diff0 (Q E : CochainComplex) (h : Hom0 Q.gr E.gr) :
    diff1 Q E (diff0 Q E h) = zeroHom2 Q.gr E.gr := by
  refine hom2_ext fun p x => ?_
  have hE := congrArg (fun f => (f p).toFun ((h p).toFun x)) E.d_sq
  have hQ := congrArg (fun f => (h (p + 1 + 1)).toFun ((f p).toFun x)) Q.d_sq
  dsimp [comp11, zeroHom2, abComp, abZero] at hE hQ
  rw [(h (p + 1 + 1)).map_zero] at hQ
  dsimp [diff1, diff0, addHom2, subHom1, addHom1, negHom1, comp11, comp10, comp01,
         zeroHom2, abAdd, abNeg, abComp, abZero]
  rw [(E.d (p + 1)).map_add, (E.d (p + 1)).map_neg, hE, (E.gr.deg (p + 1 + 1)).zero_add]
  rw [← (E.gr.deg (p + 1 + 1)).add_assoc, (E.gr.deg (p + 1 + 1)).add_left_neg,
      (E.gr.deg (p + 1 + 1)).zero_add, hQ, ab_neg_zero]

private theorem diff2_diff1 (Q E : CochainComplex) (a : Hom1 Q.gr E.gr) :
    diff2 Q E (diff1 Q E a) = zeroHom3 Q.gr E.gr := by
  refine hom3_ext fun p x => ?_
  have hE := congrArg (fun f => (f (p + 1)).toFun ((a p).toFun x)) E.d_sq
  have hQ := congrArg (fun f => (a (p + 1 + 1)).toFun ((f p).toFun x)) Q.d_sq
  dsimp [comp11, zeroHom2, abComp, abZero] at hE hQ
  rw [(a (p + 1 + 1)).map_zero] at hQ
  dsimp [diff2, diff1, subHom3, addHom3, negHom3, addHom2, comp12, comp21, comp11,
         zeroHom3, abAdd, abNeg, abComp, abZero]
  rw [(E.d (p + 1 + 1)).map_add, hE, (E.gr.deg (p + 1 + 1 + 1)).zero_add,
      hQ, (E.gr.deg (p + 1 + 1 + 1)).add_zero, ab_add_right_neg]

private theorem ext1Eq_refl (Q E : CochainComplex) (a : Hom1 Q.gr E.gr) : Ext1Eq Q E a a :=
  ⟨fun p => abZero (Q.gr.deg p) (E.gr.deg p), by rw [subHom1_self, diff0_zero]⟩

private theorem ext1Eq_symm {Q E : CochainComplex} {a b : Hom1 Q.gr E.gr}
    (h : Ext1Eq Q E a b) : Ext1Eq Q E b a := by
  rcases h with ⟨k, hk⟩
  refine ⟨fun p => abNeg (k p), ?_⟩
  rw [diff0_neg, ← hk, negHom1_sub]

private theorem ext1Eq_trans {Q E : CochainComplex} {a b c : Hom1 Q.gr E.gr}
    (h1 : Ext1Eq Q E a b) (h2 : Ext1Eq Q E b c) : Ext1Eq Q E a c := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨fun p => abAdd (k1 p) (k2 p), ?_⟩
  rw [diff0_add, ← hk1, ← hk2, addHom1_sub_sub]

private theorem ext2Eq_refl (Q E : CochainComplex) (w : Hom2 Q.gr E.gr) : Ext2Eq Q E w w :=
  ⟨zeroHom1 Q.gr E.gr, by rw [subHom2_self, diff1_zero]⟩

private theorem ext2Eq_symm {Q E : CochainComplex} {w u : Hom2 Q.gr E.gr}
    (h : Ext2Eq Q E w u) : Ext2Eq Q E u w := by
  rcases h with ⟨b, hb⟩
  refine ⟨negHom1 b, ?_⟩
  rw [diff1_neg, ← hb, negHom2_sub]

private theorem ext2Eq_trans {Q E : CochainComplex} {w u v : Hom2 Q.gr E.gr}
    (h1 : Ext2Eq Q E w u) (h2 : Ext2Eq Q E u v) : Ext2Eq Q E w v := by
  rcases h1 with ⟨b1, hb1⟩
  rcases h2 with ⟨b2, hb2⟩
  refine ⟨addHom1 b1 b2, ?_⟩
  rw [diff1_add, ← hb1, ← hb2, addHom2_sub_sub]

private theorem yoneda11_cocycle {A B C : CochainComplex}
    {f : Hom1 B.gr C.gr} {g : Hom1 A.gr B.gr}
    (hf : IsCocycle1 B C f) (hg : IsCocycle1 A B g) :
    IsCocycle2 A C (yoneda11 f g) := by
  refine hom3_ext fun p x => ?_
  have hf' := congrArg (fun u => (u (p + 1)).toFun ((g p).toFun x)) hf
  have hg' := congrArg (fun u => (f (p + 1 + 1)).toFun ((u p).toFun x)) hg
  dsimp [diff1, addHom2, comp11, zeroHom2, abAdd, abComp, abZero] at hf' hg'
  rw [(f (p + 1 + 1)).map_add, (f (p + 1 + 1)).map_zero] at hg'
  have h1 : (C.d (p + 1 + 1)).toFun ((f (p + 1)).toFun ((g p).toFun x)) =
            (C.gr.deg (p + 1 + 1 + 1)).neg ((f (p + 1 + 1)).toFun ((B.d (p + 1)).toFun ((g p).toFun x))) :=
    (ab_add_eq_zero_iff (C.gr.deg (p + 1 + 1 + 1)) _ _).mp (by rw [(C.gr.deg _).add_comm]; exact hf') |>.symm
  have h2 : (f (p + 1 + 1)).toFun ((g (p + 1)).toFun ((A.d p).toFun x)) =
            (C.gr.deg (p + 1 + 1 + 1)).neg ((f (p + 1 + 1)).toFun ((B.d (p + 1)).toFun ((g p).toFun x))) :=
    (ab_add_eq_zero_iff (C.gr.deg (p + 1 + 1 + 1)) _ _).mp hg' |>.symm
  dsimp [diff2, yoneda11, subHom3, addHom3, negHom3, comp12, comp21, comp11, zeroHom3, abAdd, abNeg, abComp, abZero]
  rw [h1, h2, ab_add_right_neg]

private theorem isCocycle1_of_ext1Eq {Q E : CochainComplex} {a b : Hom1 Q.gr E.gr}
    (ha : IsCocycle1 Q E a) (hab : Ext1Eq Q E a b) : IsCocycle1 Q E b := by
  rcases hab with ⟨h, hh⟩
  have h1 : diff1 Q E (subHom1 a b) = zeroHom2 Q.gr E.gr := by
    rw [hh, diff1_diff0]
  dsimp [subHom1] at h1
  rw [diff1_add, diff1_neg, ha, zero_addHom2] at h1
  have h2 := congrArg negHom2 h1
  rw [negHom2_neg] at h2
  dsimp [IsCocycle1]
  rw [h2]
  exact hom2_ext fun p _ => ab_neg_zero (E.gr.deg (p + 1 + 1))

private theorem yoneda11_congr_left {A B C : CochainComplex}
    {f f' : Hom1 B.gr C.gr} {g : Hom1 A.gr B.gr}
    (hff' : Ext1Eq B C f f') (hg : IsCocycle1 A B g) :
    Ext2Eq A C (yoneda11 f g) (yoneda11 f' g) := by
  rcases hff' with ⟨h, hh⟩
  refine ⟨comp01 h g, ?_⟩
  refine hom2_ext fun p x => ?_
  have hpx := congrArg (fun u => (u (p + 1)).toFun ((g p).toFun x)) hh
  have hg' := congrArg (fun u => (h (p + 1 + 1)).toFun ((u p).toFun x)) hg
  dsimp [subHom1, addHom1, negHom1, diff0, comp10, comp01, abAdd, abNeg, abComp] at hpx
  dsimp [diff1, addHom2, comp11, zeroHom2, abAdd, abComp, abZero] at hg'
  rw [(h (p + 1 + 1)).map_add, (h (p + 1 + 1)).map_zero] at hg'
  have hneg : (C.gr.deg (p + 1 + 1)).neg ((h (p + 1 + 1)).toFun ((B.d (p + 1)).toFun ((g p).toFun x))) =
              (h (p + 1 + 1)).toFun ((g (p + 1)).toFun ((A.d p).toFun x)) :=
    (ab_add_eq_zero_iff (C.gr.deg (p + 1 + 1)) _ _).mp hg'
  dsimp [subHom2, addHom2, negHom2, yoneda11, diff1, comp11, comp01, abAdd, abNeg, abComp]
  rw [hpx, hneg]

private theorem yoneda11_congr_right {A B C : CochainComplex}
    {f : Hom1 B.gr C.gr} {g g' : Hom1 A.gr B.gr}
    (hf : IsCocycle1 B C f) (hgg' : Ext1Eq A B g g') :
    Ext2Eq A C (yoneda11 f g) (yoneda11 f g') := by
  rcases hgg' with ⟨h, hh⟩
  refine ⟨negHom1 (comp10 f h), ?_⟩
  refine hom2_ext fun p x => ?_
  have hpx := congrArg (fun u => (f (p + 1)).toFun ((u p).toFun x)) hh
  have hf' := congrArg (fun u => (u p).toFun ((h p).toFun x)) hf
  dsimp [subHom1, addHom1, negHom1, diff0, comp10, comp01, abAdd, abNeg, abComp] at hpx
  rw [(f (p + 1)).map_add, (f (p + 1)).map_neg, (f (p + 1)).map_add, (f (p + 1)).map_neg] at hpx
  dsimp [diff1, addHom2, comp11, zeroHom2, abAdd, abComp, abZero] at hf'
  have hneg : (C.gr.deg (p + 1 + 1)).neg ((C.d (p + 1)).toFun ((f p).toFun ((h p).toFun x))) =
              (f (p + 1)).toFun ((B.d p).toFun ((h p).toFun x)) :=
    (ab_add_eq_zero_iff (C.gr.deg (p + 1 + 1)) _ _).mp hf'
  dsimp [subHom2, addHom2, negHom2, yoneda11, diff1, negHom1, comp11, comp10, abAdd, abNeg, abComp]
  rw [(C.d (p + 1)).map_neg, hneg, hpx]

private theorem yoneda11_congr {A B C : CochainComplex}
    {f f' : Hom1 B.gr C.gr} {g g' : Hom1 A.gr B.gr}
    (hf : IsCocycle1 B C f) (hg : IsCocycle1 A B g)
    (hff' : Ext1Eq B C f f') (hgg' : Ext1Eq A B g g') :
    Ext2Eq A C (yoneda11 f g) (yoneda11 f' g') := by
  have hf' : IsCocycle1 B C f' := isCocycle1_of_ext1Eq hf hff'
  exact ext2Eq_trans (yoneda11_congr_left hff' hg) (yoneda11_congr_right hf' hgg')

/-! ## Section 3: Finite Sum Algebra & Cauchy-Product Residual Identity -/

private theorem sumHom2_congr {A B : GradedAb} {f g : Nat → Hom2 A B} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumHom2 f n = sumHom2 g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [sumHom2]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem sumHom2_zero {A B : GradedAb} {f : Nat → Hom2 A B} {n : Nat}
    (h : ∀ i, i < n → f i = zeroHom2 A B) : sumHom2 f n = zeroHom2 A B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [sumHom2]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), addHom2_zero]

private theorem sumHom2_add {A B : GradedAb} (f g : Nat → Hom2 A B) (n : Nat) :
    sumHom2 (fun i => addHom2 (f i) (g i)) n = addHom2 (sumHom2 f n) (sumHom2 g n) := by
  induction n with
  | zero => exact (addHom2_zero _).symm
  | succ n ih =>
    dsimp [sumHom2]
    rw [ih]
    rw [addHom2_assoc, ← addHom2_assoc (sumHom2 g n), addHom2_comm (sumHom2 g n) (f n),
        addHom2_assoc (f n), ← addHom2_assoc]

private theorem sumHom2_succ_shift {A B : GradedAb} (f : Nat → Hom2 A B) (n : Nat) :
    sumHom2 f (n + 1) = addHom2 (f 0) (sumHom2 (fun i => f (i + 1)) n) := by
  induction n with
  | zero =>
    dsimp [sumHom2]
    rw [zero_addHom2, addHom2_zero]
  | succ n ih =>
    change addHom2 (sumHom2 f (n + 1)) (f (n + 1)) =
           addHom2 (f 0) (addHom2 (sumHom2 (fun i => f (i + 1)) n) (f (n + 1)))
    rw [ih, addHom2_assoc]

private theorem sumHom3_congr {A B : GradedAb} {f g : Nat → Hom3 A B} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumHom3 f n = sumHom3 g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [sumHom3]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem sumHom3_zero {A B : GradedAb} {f : Nat → Hom3 A B} {n : Nat}
    (h : ∀ i, i < n → f i = zeroHom3 A B) : sumHom3 f n = zeroHom3 A B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [sumHom3]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), addHom3_zero]

private theorem sumHom3_add {A B : GradedAb} (f g : Nat → Hom3 A B) (n : Nat) :
    sumHom3 (fun i => addHom3 (f i) (g i)) n = addHom3 (sumHom3 f n) (sumHom3 g n) := by
  induction n with
  | zero => exact (addHom3_zero _).symm
  | succ n ih =>
    dsimp [sumHom3]
    rw [ih]
    rw [addHom3_assoc, ← addHom3_assoc (sumHom3 g n), addHom3_comm (sumHom3 g n) (f n),
        addHom3_assoc (f n), ← addHom3_assoc]

private theorem sumHom3_neg {A B : GradedAb} (f : Nat → Hom3 A B) (n : Nat) :
    sumHom3 (fun i => negHom3 (f i)) n = negHom3 (sumHom3 f n) := by
  induction n with
  | zero => exact hom3_ext fun p _ => (ab_neg_zero (B.deg (p + 1 + 1 + 1))).symm
  | succ n ih =>
    dsimp [sumHom3]
    rw [ih]
    exact hom3_ext fun p _ => (ab_neg_add (B.deg (p + 1 + 1 + 1)) _ _).symm

private theorem sumHom3_sub {A B : GradedAb} (f g : Nat → Hom3 A B) (n : Nat) :
    sumHom3 (fun i => subHom3 (f i) (g i)) n = subHom3 (sumHom3 f n) (sumHom3 g n) := by
  dsimp [subHom3]
  rw [sumHom3_add, sumHom3_neg]

private theorem sumHom3_succ_shift {A B : GradedAb} (f : Nat → Hom3 A B) (n : Nat) :
    sumHom3 f (n + 1) = addHom3 (f 0) (sumHom3 (fun i => f (i + 1)) n) := by
  induction n with
  | zero =>
    dsimp [sumHom3]
    rw [zero_addHom3, addHom3_zero]
  | succ n ih =>
    change addHom3 (sumHom3 f (n + 1)) (f (n + 1)) =
           addHom3 (f 0) (addHom3 (sumHom3 (fun i => f (i + 1)) n) (f (n + 1)))
    rw [ih, addHom3_assoc]

private theorem comp12_sumHom2 {A B C : GradedAb} (f : Hom1 B C) (g : Nat → Hom2 A B) (n : Nat) :
    comp12 f (sumHom2 g n) = sumHom3 (fun i => comp12 f (g i)) n := by
  induction n with
  | zero => exact comp12_zero_right f
  | succ n ih =>
    dsimp [sumHom2, sumHom3]
    rw [comp12_add_right, ih]

private theorem comp21_sumHom2 {A B C : GradedAb} (f : Nat → Hom2 B C) (g : Hom1 A B) (n : Nat) :
    comp21 (sumHom2 f n) g = sumHom3 (fun i => comp21 (f i) g) n := by
  induction n with
  | zero => exact comp21_zero_left g
  | succ n ih =>
    dsimp [sumHom2, sumHom3]
    rw [comp21_add_left, ih]

/-- Reverse index inside a `sumHom3` of length `N + 1`. -/
private theorem sumHom3_rev {A B : GradedAb} (g : Nat → Hom3 A B) (N : Nat) :
    sumHom3 (fun k => g (N - k)) (N + 1) = sumHom3 g (N + 1) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [sumHom3_succ_shift (fun k => g (N + 1 - k)) (N + 1)]
    have htail : sumHom3 (fun i => g (N + 1 - (i + 1))) (N + 1) = sumHom3 g (N + 1) := by
      have heq : sumHom3 (fun i => g (N + 1 - (i + 1))) (N + 1) =
                 sumHom3 (fun i => g (N - i)) (N + 1) :=
        sumHom3_congr fun i _ => by congr 1; omega
      rw [heq]
      exact ih
    rw [htail, addHom3_comm]
    rfl

/-- Swap of triangular double sum: `sum_{k=0}^m sum_{i=0}^{m-k} f k i = sum_{i=0}^m sum_{k=0}^{m-i} f k i`. -/
private theorem sumHom3_double_swap {A B : GradedAb} (f : Nat → Nat → Hom3 A B) (m : Nat) :
    sumHom3 (fun k => sumHom3 (fun i => f k i) (m + 1 - k)) (m + 1) =
    sumHom3 (fun i => sumHom3 (fun k => f k i) (m + 1 - i)) (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hL : sumHom3 (fun k => sumHom3 (fun i => f k i) (m + 2 - k)) (m + 2) =
              addHom3
                (sumHom3 (fun k => sumHom3 (fun i => f k i) (m + 1 - k)) (m + 1))
                (sumHom3 (fun k => f k (m + 1 - k)) (m + 2)) := by
      change addHom3
               (sumHom3 (fun k => sumHom3 (fun i => f k i) (m + 2 - k)) (m + 1))
               (sumHom3 (fun i => f (m + 1) i) (m + 2 - (m + 1))) =
             addHom3
               (sumHom3 (fun k => sumHom3 (fun i => f k i) (m + 1 - k)) (m + 1))
               (addHom3 (sumHom3 (fun k => f k (m + 1 - k)) (m + 1)) (f (m + 1) (m + 1 - (m + 1))))
      have h1 : sumHom3 (fun k => sumHom3 (fun i => f k i) (m + 2 - k)) (m + 1) =
                addHom3
                  (sumHom3 (fun k => sumHom3 (fun i => f k i) (m + 1 - k)) (m + 1))
                  (sumHom3 (fun k => f k (m + 1 - k)) (m + 1)) := by
        rw [← sumHom3_add]
        refine sumHom3_congr fun k hk => ?_
        have hsub : m + 2 - k = (m + 1 - k) + 1 := by omega
        rw [hsub]
        rfl
      rw [h1, addHom3_assoc]
      have hlast : sumHom3 (fun i => f (m + 1) i) (m + 2 - (m + 1)) = f (m + 1) (m + 1 - (m + 1)) := by
        have h1' : m + 2 - (m + 1) = 1 := by omega
        have h2' : m + 1 - (m + 1) = 0 := by omega
        rw [h1', h2']
        dsimp [sumHom3]
        exact zero_addHom3 _
      rw [hlast]
    have hR : sumHom3 (fun i => sumHom3 (fun k => f k i) (m + 2 - i)) (m + 2) =
              addHom3
                (sumHom3 (fun i => sumHom3 (fun k => f k i) (m + 1 - i)) (m + 1))
                (sumHom3 (fun i => f (m + 1 - i) i) (m + 2)) := by
      change addHom3
               (sumHom3 (fun i => sumHom3 (fun k => f k i) (m + 2 - i)) (m + 1))
               (sumHom3 (fun k => f k (m + 1)) (m + 2 - (m + 1))) =
             addHom3
               (sumHom3 (fun i => sumHom3 (fun k => f k i) (m + 1 - i)) (m + 1))
               (addHom3 (sumHom3 (fun i => f (m + 1 - i) i) (m + 1)) (f (m + 1 - (m + 1)) (m + 1)))
      have h1 : sumHom3 (fun i => sumHom3 (fun k => f k i) (m + 2 - i)) (m + 1) =
                addHom3
                  (sumHom3 (fun i => sumHom3 (fun k => f k i) (m + 1 - i)) (m + 1))
                  (sumHom3 (fun i => f (m + 1 - i) i) (m + 1)) := by
        rw [← sumHom3_add]
        refine sumHom3_congr fun i hi => ?_
        have hsub : m + 2 - i = (m + 1 - i) + 1 := by omega
        rw [hsub]
        rfl
      rw [h1, addHom3_assoc]
      have hlast : sumHom3 (fun k => f k (m + 1)) (m + 2 - (m + 1)) = f (m + 1 - (m + 1)) (m + 1) := by
        have h1' : m + 2 - (m + 1) = 1 := by omega
        have h2' : m + 1 - (m + 1) = 0 := by omega
        rw [h1', h2']
        dsimp [sumHom3]
        exact zero_addHom3 _
      rw [hlast]
    have hdiagEq : sumHom3 (fun k => f k (m + 1 - k)) (m + 2) =
                   sumHom3 (fun i => f (m + 1 - i) i) (m + 2) := by
      have h1 := sumHom3_rev (fun i => f (m + 1 - i) i) (m + 1)
      rw [← h1]
      exact sumHom3_congr fun k hk => by
        have hsub : m + 1 - (m + 1 - k) = k := by omega
        rw [hsub]
    rw [hL, hR, ih, hdiagEq]

/-- Reparametrize `sum_{k=0}^m sum_{i=0}^{m-k} f k i (m-k-i)` as `sum_{j=0}^m sum_{k=0}^{m-j} f k (m-j-k) j`. -/
private theorem sumHom3_triangle_reparam {A B : GradedAb} (f : Nat → Nat → Nat → Hom3 A B) (m : Nat) :
    sumHom3 (fun k => sumHom3 (fun i => f k i (m - k - i)) (m + 1 - k)) (m + 1) =
    sumHom3 (fun j => sumHom3 (fun k => f k (m - j - k) j) (m + 1 - j)) (m + 1) := by
  have h1 : sumHom3 (fun k => sumHom3 (fun i => f k i (m - k - i)) (m + 1 - k)) (m + 1) =
            sumHom3 (fun k => sumHom3 (fun j => f k (m - k - j) j) (m + 1 - k)) (m + 1) := by
    refine sumHom3_congr fun k hk => ?_
    have hlen : m + 1 - k = (m - k) + 1 := by omega
    rw [hlen, ← sumHom3_rev (fun j => f k (m - k - j) j) (m - k)]
    refine sumHom3_congr fun i hi => ?_
    have hsub : m - k - (m - k - i) = i := by omega
    rw [hsub]
  rw [h1, sumHom3_double_swap (fun k j => f k (m - k - j) j) m]
  refine sumHom3_congr fun j _ => ?_
  refine sumHom3_congr fun k _ => ?_
  have hsub : m - k - j = m - j - k := by omega
  rw [hsub]

/-- Master Cauchy-product residual identity:
    `sum_{k=0}^m (d_{E,k} o R(m-k) - R(m-k) o d_{Q,k}) = 0` for any formal deformations `DE, DQ` and any `a`. -/
private theorem cauchy_residual_zero {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) (a : Nat → Hom1 Q.gr E.gr) (m : Nat) :
    sumHom3 (fun k => subHom3 (comp12 (DE.d k) (liftResidual DE DQ a (m - k)))
                              (comp21 (liftResidual DE DQ a (m - k)) (DQ.d k))) (m + 1) =
    zeroHom3 Q.gr E.gr := by
  have hexp : ∀ k, k < m + 1 →
      subHom3 (comp12 (DE.d k) (liftResidual DE DQ a (m - k)))
              (comp21 (liftResidual DE DQ a (m - k)) (DQ.d k)) =
      addHom3
        (addHom3
          (sumHom3 (fun i => comp12 (DE.d k) (comp11 (DE.d i) (a (m - k - i)))) (m + 1 - k))
          (negHom3 (sumHom3 (fun i => comp21 (comp11 (a (m - k - i)) (DQ.d i)) (DQ.d k)) (m + 1 - k))))
        (subHom3
          (sumHom3 (fun i => comp12 (DE.d k) (comp11 (a (m - k - i)) (DQ.d i))) (m + 1 - k))
          (sumHom3 (fun i => comp21 (comp11 (DE.d i) (a (m - k - i))) (DQ.d k)) (m + 1 - k))) := by
    intro k hk
    have hlen : m - k + 1 = m + 1 - k := by omega
    dsimp [liftResidual]
    rw [hlen, comp12_sumHom2, comp21_sumHom2]
    have hA : sumHom3 (fun i => comp12 (DE.d k)
                (addHom2 (comp11 (DE.d i) (a (m - k - i))) (comp11 (a (m - k - i)) (DQ.d i)))) (m + 1 - k) =
              addHom3
                (sumHom3 (fun i => comp12 (DE.d k) (comp11 (DE.d i) (a (m - k - i)))) (m + 1 - k))
                (sumHom3 (fun i => comp12 (DE.d k) (comp11 (a (m - k - i)) (DQ.d i))) (m + 1 - k)) := by
      rw [← sumHom3_add]
      exact sumHom3_congr fun i _ => comp12_add_right _ _ _
    have hB : sumHom3 (fun i => comp21
                (addHom2 (comp11 (DE.d i) (a (m - k - i))) (comp11 (a (m - k - i)) (DQ.d i))) (DQ.d k)) (m + 1 - k) =
              addHom3
                (sumHom3 (fun i => comp21 (comp11 (DE.d i) (a (m - k - i))) (DQ.d k)) (m + 1 - k))
                (sumHom3 (fun i => comp21 (comp11 (a (m - k - i)) (DQ.d i)) (DQ.d k)) (m + 1 - k)) := by
      rw [← sumHom3_add]
      exact sumHom3_congr fun i _ => comp21_add_left _ _ _
    rw [hA, hB]
    refine hom3_ext fun p x => ?_
    dsimp [subHom3, addHom3, negHom3, abAdd, abNeg]
    rw [ab_neg_add]
    let G := E.gr.deg (p + 1 + 1 + 1)
    let x1 := (sumHom3 (fun i => comp12 (DE.d k) (comp11 (DE.d i) (a (m - k - i)))) (m + 1 - k) p).toFun x
    let x2 := (sumHom3 (fun i => comp12 (DE.d k) (comp11 (a (m - k - i)) (DQ.d i))) (m + 1 - k) p).toFun x
    let y1 := G.neg ((sumHom3 (fun i => comp21 (comp11 (DE.d i) (a (m - k - i))) (DQ.d k)) (m + 1 - k) p).toFun x)
    let y2 := G.neg ((sumHom3 (fun i => comp21 (comp11 (a (m - k - i)) (DQ.d i)) (DQ.d k)) (m + 1 - k) p).toFun x)
    change G.add (G.add x1 x2) (G.add y1 y2) = G.add (G.add x1 y2) (G.add x2 y1)
    rw [G.add_comm y1 y2]
    exact ab_add_add_add_comm G x1 x2 y2 y1
  rw [sumHom3_congr hexp, sumHom3_add, sumHom3_add, sumHom3_neg, sumHom3_sub]
  have hT1 : sumHom3 (fun k => sumHom3 (fun i => comp12 (DE.d k) (comp11 (DE.d i) (a (m - k - i)))) (m + 1 - k)) (m + 1) =
             zeroHom3 Q.gr E.gr := by
    rw [sumHom3_triangle_reparam (fun k i j => comp12 (DE.d k) (comp11 (DE.d i) (a j))) m]
    refine sumHom3_zero fun j hj => ?_
    have hlen : m + 1 - j = (m - j) + 1 := by omega
    rw [hlen]
    have hcomp : sumHom3 (fun k => comp12 (DE.d k) (comp11 (DE.d (m - j - k)) (a j))) (m - j + 1) =
                 comp21 (sumHom2 (fun k => comp11 (DE.d k) (DE.d (m - j - k))) (m - j + 1)) (a j) := by
      rw [comp21_sumHom2]; rfl
    rw [hcomp, DE.mc (m - j), comp21_zero_left]
  have hT2 : sumHom3 (fun k => sumHom3 (fun i => comp21 (comp11 (a (m - k - i)) (DQ.d i)) (DQ.d k)) (m + 1 - k)) (m + 1) =
             zeroHom3 Q.gr E.gr := by
    rw [sumHom3_triangle_reparam (fun k i j => comp21 (comp11 (a j) (DQ.d i)) (DQ.d k)) m]
    refine sumHom3_zero fun j hj => ?_
    have hlen : m + 1 - j = (m - j) + 1 := by omega
    rw [hlen]
    have hcomp : sumHom3 (fun k => comp21 (comp11 (a j) (DQ.d (m - j - k))) (DQ.d k)) (m - j + 1) =
                 comp12 (a j) (sumHom2 (fun k => comp11 (DQ.d (m - j - k)) (DQ.d k)) (m - j + 1)) := by
      rw [comp12_sumHom2]; rfl
    rw [hcomp]
    have hrev : sumHom2 (fun k => comp11 (DQ.d (m - j - k)) (DQ.d k)) (m - j + 1) =
                sumHom2 (fun k => comp11 (DQ.d k) (DQ.d (m - j - k))) (m - j + 1) := by
      have hrev2 : ∀ N (g : Nat → Hom2 Q.gr Q.gr),
          sumHom2 (fun k => g (N - k)) (N + 1) = sumHom2 g (N + 1) := by
        intro N
        induction N with
        | zero => intro _; rfl
        | succ N ihN =>
          intro g
          rw [sumHom2_succ_shift (fun k => g (N + 1 - k)) (N + 1)]
          have htail : sumHom2 (fun i => g (N + 1 - (i + 1))) (N + 1) = sumHom2 g (N + 1) := by
            have heq : sumHom2 (fun i => g (N + 1 - (i + 1))) (N + 1) =
                       sumHom2 (fun i => g (N - i)) (N + 1) :=
              sumHom2_congr fun i _ => by congr 1; omega
            rw [heq]; exact ihN g
          rw [htail, addHom2_comm]; rfl
      have h := hrev2 (m - j) (fun k => comp11 (DQ.d k) (DQ.d (m - j - k)))
      rw [← h]
      refine sumHom2_congr fun k hk => ?_
      have hsub : m - j - (m - j - k) = k := by omega
      rw [hsub]
    rw [hrev, DQ.mc (m - j), comp12_zero_right]
  have hT3 : sumHom3 (fun k => sumHom3 (fun i => comp12 (DE.d k) (comp11 (a (m - k - i)) (DQ.d i))) (m + 1 - k)) (m + 1) =
             sumHom3 (fun k => sumHom3 (fun i => comp21 (comp11 (DE.d i) (a (m - k - i))) (DQ.d k)) (m + 1 - k)) (m + 1) := by
    rw [sumHom3_double_swap (fun k i => comp12 (DE.d k) (comp11 (a (m - k - i)) (DQ.d i))) m]
    refine sumHom3_congr fun k _ => ?_
    refine sumHom3_congr fun i _ => ?_
    have hsub : m - i - k = m - k - i := by omega
    rw [hsub]; rfl
  rw [hT1, hT2, hT3, subHom3_self, addHom3_zero, zero_addHom3]
  exact hom3_ext fun p _ => ab_neg_zero (E.gr.deg (p + 1 + 1 + 1))

/-! ## Section 4: Part 2 — Infinitesimal Obstruction Theory in Ext^2(Q_0, E_0) -/

private theorem ksClass_cocycle {C : CochainComplex} (D : FormalDef C) :
    IsCocycle1 C C (ksClass D) := by
  have h := D.mc 1
  dsimp [sumHom2] at h
  rw [zero_addHom2, D.d_zero] at h
  exact h

private theorem liftResidual_zero_eq {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) (a : Nat → Hom1 Q.gr E.gr) :
    liftResidual DE DQ a 0 = diff1 Q E (a 0) := by
  dsimp [liftResidual, sumHom2, diff1]
  rw [zero_addHom2, DE.d_zero, DQ.d_zero]

private theorem liftResidual_succ_eq {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) (a : Nat → Hom1 Q.gr E.gr) (n : Nat) :
    liftResidual DE DQ a (n + 1) = addHom2 (diff1 Q E (a (n + 1))) (obNext DE DQ a n) := by
  dsimp [liftResidual, obNext]
  rw [sumHom2_succ_shift _ (n + 1)]
  congr 1
  · dsimp [diff1]
    rw [DE.d_zero, DQ.d_zero]
  · refine sumHom2_congr fun i _ => ?_
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub]

private theorem obNext_updateAt_eq {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) (a : Nat → Hom1 Q.gr E.gr) (n : Nat) (v : Hom1 Q.gr E.gr) :
    obNext DE DQ (updateAt a (n + 1) v) n = obNext DE DQ a n := by
  dsimp [obNext]
  refine sumHom2_congr fun i _ => ?_
  have hne : n - i ≠ n + 1 := by omega
  dsimp [updateAt]
  simp only [hne, ↓reduceIte]

private theorem liftResidual_updateAt_le {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) (a : Nat → Hom1 Q.gr E.gr)
    (n : Nat) (v : Hom1 Q.gr E.gr) (m : Nat) (hm : m ≤ n) :
    liftResidual DE DQ (updateAt a (n + 1) v) m = liftResidual DE DQ a m := by
  dsimp [liftResidual]
  refine sumHom2_congr fun i _ => ?_
  have hne : m - i ≠ n + 1 := by omega
  dsimp [updateAt]
  simp only [hne, ↓reduceIte]

private theorem obNext_cocycle {E Q : CochainComplex}
    {DE : FormalDef E} {DQ : FormalDef Q} {a : Nat → Hom1 Q.gr E.gr} {n : Nat}
    (hlift : ExtLiftUpTo DE DQ n a) :
    IsCocycle2 Q E (obNext DE DQ a n) := by
  let a' := updateAt a (n + 1) (zeroHom1 Q.gr E.gr)
  have hC := cauchy_residual_zero DE DQ a' (n + 1)
  rw [sumHom3_succ_shift _ (n + 1)] at hC
  have htail : sumHom3 (fun i =>
      subHom3 (comp12 (DE.d (i + 1)) (liftResidual DE DQ a' (n + 1 - (i + 1))))
              (comp21 (liftResidual DE DQ a' (n + 1 - (i + 1))) (DQ.d (i + 1)))) (n + 1) =
      zeroHom3 Q.gr E.gr := by
    refine sumHom3_zero fun i _ => ?_
    have hle : n + 1 - (i + 1) ≤ n := by omega
    rw [liftResidual_updateAt_le DE DQ a n (zeroHom1 Q.gr E.gr) (n + 1 - (i + 1)) hle,
        hlift (n + 1 - (i + 1)) hle, comp12_zero_right, comp21_zero_left, subHom3_self]
  rw [htail, addHom3_zero, DE.d_zero, DQ.d_zero] at hC
  have hsub0 : n + 1 - 0 = n + 1 := rfl
  rw [hsub0] at hC
  have hres : liftResidual DE DQ a' (n + 1) = obNext DE DQ a n := by
    rw [liftResidual_succ_eq]
    have h0 : a' (n + 1) = zeroHom1 Q.gr E.gr := by dsimp [a', updateAt]; simp only [↓reduceIte]
    rw [h0, diff1_zero, zero_addHom2, obNext_updateAt_eq]
  rw [hres] at hC
  exact hC

private theorem obNext_extend_iff {E Q : CochainComplex}
    {DE : FormalDef E} {DQ : FormalDef Q} {a : Nat → Hom1 Q.gr E.gr} {n : Nat}
    (hlift : ExtLiftUpTo DE DQ n a) :
    (∃ an1 : Hom1 Q.gr E.gr, ExtLiftUpTo DE DQ (n + 1) (updateAt a (n + 1) an1)) ↔
    IsCoboundary2 Q E (obNext DE DQ a n) := by
  constructor
  · rintro ⟨an1, h1⟩
    have htop := h1 (n + 1) (Nat.le_refl _)
    rw [liftResidual_succ_eq, obNext_updateAt_eq] at htop
    have han1 : updateAt a (n + 1) an1 (n + 1) = an1 := by dsimp [updateAt]; simp only [↓reduceIte]
    rw [han1] at htop
    refine ⟨negHom1 an1, ?_⟩
    rw [diff1_neg]
    exact (addHom2_eq_zero_iff _ _).mp htop
  · rintro ⟨b, hb⟩
    refine ⟨negHom1 b, ?_⟩
    intro m hm
    by_cases hle : m ≤ n
    · rw [liftResidual_updateAt_le DE DQ a n (negHom1 b) m hle]
      exact hlift m hle
    · have hmEq : m = n + 1 := by omega
      subst hmEq
      rw [liftResidual_succ_eq, obNext_updateAt_eq]
      have han1 : updateAt a (n + 1) (negHom1 b) (n + 1) = negHom1 b := by
        dsimp [updateAt]; simp only [↓reduceIte]
      rw [han1, diff1_neg, hb]
      exact (addHom2_eq_zero_iff _ _).mpr (negHom2_neg _)

private theorem ob1_eq_obNext_zero {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) (a : Nat → Hom1 Q.gr E.gr) :
    obNext DE DQ a 0 = ob1 DE DQ (a 0) := by
  dsimp [obNext, ob1, yoneda11, ksClass, sumHom2]
  rw [zero_addHom2]

private theorem ob1_cocycle {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) {a0 : Hom1 Q.gr E.gr} (ha0 : IsCocycle1 Q E a0) :
    IsCocycle2 Q E (ob1 DE DQ a0) := by
  dsimp [ob1, IsCocycle2]
  rw [diff2_add, yoneda11_cocycle (ksClass_cocycle DE) ha0,
      yoneda11_cocycle ha0 (ksClass_cocycle DQ), addHom3_zero]

private theorem ob1_congr {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) {a0 a0' : Hom1 Q.gr E.gr}
    (ha0 : IsCocycle1 Q E a0) (heq : Ext1Eq Q E a0 a0') :
    Ext2Eq Q E (ob1 DE DQ a0) (ob1 DE DQ a0') := by
  have h1 := yoneda11_congr (ksClass_cocycle DE) ha0 (ext1Eq_refl E E (ksClass DE)) heq
  have h2 := yoneda11_congr ha0 (ksClass_cocycle DQ) heq (ext1Eq_refl Q Q (ksClass DQ))
  rcases h1 with ⟨b1, hb1⟩
  rcases h2 with ⟨b2, hb2⟩
  refine ⟨addHom1 b1 b2, ?_⟩
  rw [diff1_add, ← hb1, ← hb2]
  refine hom2_ext fun p x => ?_
  dsimp [ob1, subHom2, addHom2, negHom2, abAdd, abNeg]
  rw [ab_neg_add]
  exact ab_add_add_add_comm (E.gr.deg (p + 1 + 1)) _ _ _ _

private theorem ob1_lift_iff {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) {a0 : Hom1 Q.gr E.gr} (ha0 : IsCocycle1 Q E a0) :
    (∃ a1 : Hom1 Q.gr E.gr,
      ExtLiftUpTo DE DQ 1 (fun n => if n = 0 then a0 else if n = 1 then a1 else zeroHom1 Q.gr E.gr)) ↔
    IsCoboundary2 Q E (ob1 DE DQ a0) := by
  have hlift0 : ExtLiftUpTo DE DQ 0 (constPoly1 a0) := by
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    rw [liftResidual_zero_eq]
    exact ha0
  have hiff := obNext_extend_iff hlift0
  rw [ob1_eq_obNext_zero] at hiff
  have h0 : constPoly1 a0 0 = a0 := rfl
  rw [h0] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨a1, h1⟩
    refine ⟨a1, ?_⟩
    have hfun : updateAt (constPoly1 a0) 1 a1 =
                (fun n => if n = 0 then a0 else if n = 1 then a1 else zeroHom1 Q.gr E.gr) := by
      funext n
      cases n with
      | zero => rfl
      | succ n1 =>
        cases n1 with
        | zero => rfl
        | succ _ => rfl
    rw [hfun]
    exact h1
  · rintro ⟨a1, h1⟩
    refine ⟨a1, ?_⟩
    have hfun : (fun n => if n = 0 then a0 else if n = 1 then a1 else zeroHom1 Q.gr E.gr) =
                updateAt (constPoly1 a0) 1 a1 := by
      funext n
      cases n with
      | zero => rfl
      | succ n1 =>
        cases n1 with
        | zero => rfl
        | succ _ => rfl
    rw [hfun]
    exact h1

private theorem formal_lift_finite {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) {a0 : Hom1 Q.gr E.gr} (ha0 : IsCocycle1 Q E a0)
    (hvan : ∀ w : Hom2 Q.gr E.gr, IsCocycle2 Q E w → IsCoboundary2 Q E w) (N : Nat) :
    ∃ a : Nat → Hom1 Q.gr E.gr, a 0 = a0 ∧ ExtLiftUpTo DE DQ N a := by
  induction N with
  | zero =>
    refine ⟨constPoly1 a0, rfl, ?_⟩
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    rw [liftResidual_zero_eq]
    exact ha0
  | succ N ih =>
    rcases ih with ⟨a, ha0', hlift⟩
    have hcob := hvan (obNext DE DQ a N) (obNext_cocycle hlift)
    rcases (obNext_extend_iff hlift).mpr hcob with ⟨an1, hlift'⟩
    refine ⟨updateAt a (N + 1) an1, ?_, hlift'⟩
    dsimp [updateAt]
    exact ha0'

/-- Constructive inductive sequence of finite-order lifts given a coboundary section. -/
private def buildLiftSeq {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) (a0 : Hom1 Q.gr E.gr) (ha0 : IsCocycle1 Q E a0)
    (sec : ∀ w : Hom2 Q.gr E.gr, IsCocycle2 Q E w → { b : Hom1 Q.gr E.gr // diff1 Q E b = w }) :
    (n : Nat) → { a : Nat → Hom1 Q.gr E.gr // a 0 = a0 ∧ ExtLiftUpTo DE DQ n a }
  | 0 =>
    ⟨constPoly1 a0, rfl, fun m hm => by
      have hm0 : m = 0 := by omega
      subst hm0
      rw [liftResidual_zero_eq]
      exact ha0⟩
  | n + 1 =>
    let prev := buildLiftSeq DE DQ a0 ha0 sec n
    let step := sec (obNext DE DQ prev.1 n) (obNext_cocycle prev.2.2)
    ⟨updateAt prev.1 (n + 1) (negHom1 step.1),
     prev.2.1,
     fun m hm => by
       by_cases hle : m ≤ n
       · rw [liftResidual_updateAt_le DE DQ prev.1 n (negHom1 step.1) m hle]
         exact prev.2.2 m hle
       · have hmEq : m = n + 1 := by omega
         subst hmEq
         rw [liftResidual_succ_eq, obNext_updateAt_eq]
         have han1 : updateAt prev.1 (n + 1) (negHom1 step.1) (n + 1) = negHom1 step.1 := by
           dsimp [updateAt]; simp only [↓reduceIte]
         rw [han1, diff1_neg, step.2]
         exact (addHom2_eq_zero_iff _ _).mpr (negHom2_neg _)⟩

private theorem buildLiftSeq_stable {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) (a0 : Hom1 Q.gr E.gr) (ha0 : IsCocycle1 Q E a0)
    (sec : ∀ w : Hom2 Q.gr E.gr, IsCocycle2 Q E w → { b : Hom1 Q.gr E.gr // diff1 Q E b = w })
    (m n : Nat) (hmn : m ≤ n) :
    (buildLiftSeq DE DQ a0 ha0 sec n).1 m = (buildLiftSeq DE DQ a0 ha0 sec m).1 m := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst heq; rfl
    · have hle : m ≤ n := by omega
      dsimp [buildLiftSeq, updateAt]
      simp only [heq, ↓reduceIte]
      exact ih hle

private theorem formal_lift_all_orders {E Q : CochainComplex}
    (DE : FormalDef E) (DQ : FormalDef Q) {a0 : Hom1 Q.gr E.gr} (ha0 : IsCocycle1 Q E a0)
    (sec : ∀ w : Hom2 Q.gr E.gr, IsCocycle2 Q E w → { b : Hom1 Q.gr E.gr // diff1 Q E b = w }) :
    ∃ a : Nat → Hom1 Q.gr E.gr, a 0 = a0 ∧ ∀ n : Nat, ExtLiftUpTo DE DQ n a := by
  let aInf : Nat → Hom1 Q.gr E.gr := fun k => (buildLiftSeq DE DQ a0 ha0 sec k).1 k
  refine ⟨aInf, rfl, ?_⟩
  intro n m hm
  have hagree : liftResidual DE DQ aInf m = liftResidual DE DQ (buildLiftSeq DE DQ a0 ha0 sec n).1 m := by
    dsimp [liftResidual]
    refine sumHom2_congr fun i _ => ?_
    have hle : m - i ≤ n := by omega
    have hst := buildLiftSeq_stable DE DQ a0 ha0 sec (m - i) n hle
    dsimp [aInf]
    rw [hst]
  rw [hagree]
  exact (buildLiftSeq DE DQ a0 ha0 sec n).2.2 m hm

/-! ## Section 5: Part 3 — Global Polynomial Criterion & Total Flat Extension Complex -/

private theorem liftResidual_constPoly_succ {E Q : CochainComplex}
    (DE : PolyDef E) (DQ : PolyDef Q) (a0 : Hom1 Q.gr E.gr) (k : Nat) :
    liftResidual DE.toFormalDef DQ.toFormalDef (constPoly1 a0) (k + 1) = deltaPoly DE DQ a0 k := by
  change addHom2
    (sumHom2 (fun i =>
      addHom2 (comp11 (DE.d i) (constPoly1 a0 (k + 1 - i)))
              (comp11 (constPoly1 a0 (k + 1 - i)) (DQ.d i))) (k + 1))
    (addHom2 (comp11 (DE.d (k + 1)) (constPoly1 a0 (k + 1 - (k + 1))))
             (comp11 (constPoly1 a0 (k + 1 - (k + 1))) (DQ.d (k + 1)))) =
    deltaPoly DE DQ a0 k
  have hpref : sumHom2 (fun i =>
      addHom2 (comp11 (DE.d i) (constPoly1 a0 (k + 1 - i)))
              (comp11 (constPoly1 a0 (k + 1 - i)) (DQ.d i))) (k + 1) =
      zeroHom2 Q.gr E.gr := by
    refine sumHom2_zero fun i hi => ?_
    have hne : k + 1 - i ≠ 0 := by omega
    dsimp [constPoly1]
    simp only [hne, ↓reduceIte]
    rw [comp11_zero_right, comp11_zero_left, addHom2_zero]
  rw [hpref, zero_addHom2]
  have hsub : k + 1 - (k + 1) = 0 := by omega
  rw [hsub]
  rfl

private theorem deltaPoly_cocycle {E Q : CochainComplex}
    (DE : PolyDef E) (DQ : PolyDef Q) {a0 : Hom1 Q.gr E.gr} (ha0 : IsCocycle1 Q E a0) :
    IsPolyCocycle2 DE DQ (deltaPoly DE DQ a0) := by
  constructor
  · refine ⟨DE.degBound + DQ.degBound, fun m hm => ?_⟩
    dsimp [deltaPoly]
    rw [DE.vanish (m + 1) (by omega), DQ.vanish (m + 1) (by omega),
        comp11_zero_left, comp11_zero_right, addHom2_zero]
  · intro k
    have hC := cauchy_residual_zero DE.toFormalDef DQ.toFormalDef (constPoly1 a0) (k + 1)
    change addHom3
      (sumHom3 (fun i => subHom3 (comp12 (DE.d i) (liftResidual DE.toFormalDef DQ.toFormalDef (constPoly1 a0) (k + 1 - i)))
                                 (comp21 (liftResidual DE.toFormalDef DQ.toFormalDef (constPoly1 a0) (k + 1 - i)) (DQ.d i))) (k + 1))
      (subHom3 (comp12 (DE.d (k + 1)) (liftResidual DE.toFormalDef DQ.toFormalDef (constPoly1 a0) (k + 1 - (k + 1))))
               (comp21 (liftResidual DE.toFormalDef DQ.toFormalDef (constPoly1 a0) (k + 1 - (k + 1))) (DQ.d (k + 1)))) =
      zeroHom3 Q.gr E.gr at hC
    have hlast : k + 1 - (k + 1) = 0 := by omega
    rw [hlast, liftResidual_zero_eq] at hC
    have h0 : constPoly1 a0 0 = a0 := rfl
    rw [h0, ha0, comp12_zero_right, comp21_zero_left, subHom3_self, addHom3_zero] at hC
    rw [← hC]
    dsimp [polyDiff2]
    refine sumHom3_congr fun i hi => ?_
    have hsub : k + 1 - i = (k - i) + 1 := by omega
    rw [hsub, liftResidual_constPoly_succ]

private theorem deltaPoly_zero_eq_ob1 {E Q : CochainComplex}
    (DE : PolyDef E) (DQ : PolyDef Q) (a0 : Hom1 Q.gr E.gr) :
    deltaPoly DE DQ a0 0 = ob1 DE.toFormalDef DQ.toFormalDef a0 := rfl

private theorem poly_lift_iff_deltaPoly_coboundary {E Q : CochainComplex}
    (DE : PolyDef E) (DQ : PolyDef Q) {a0 : Hom1 Q.gr E.gr} (ha0 : IsCocycle1 Q E a0) :
    (∃ a : Nat → Hom1 Q.gr E.gr, a 0 = a0 ∧ IsPolyExtLift DE DQ a) ↔
    IsPolyCoboundary2 DE DQ (deltaPoly DE DQ a0) := by
  constructor
  · rintro ⟨a, ha0', ⟨⟨Bnd, hBnd⟩, hlift⟩⟩
    let b : Nat → Hom1 Q.gr E.gr := fun k => negHom1 (a (k + 1))
    refine ⟨b, ⟨Bnd, fun m hm => ?_⟩, ?_⟩
    · dsimp [b]
      rw [hBnd (m + 1) (by omega)]
      exact hom1_ext fun p _ => ab_neg_zero (E.gr.deg (p + 1))
    · intro k
      have hres := hlift (k + 1) (k + 1) (Nat.le_refl _)
      change addHom2
        (sumHom2 (fun i => addHom2 (comp11 (DE.d i) (a (k + 1 - i))) (comp11 (a (k + 1 - i)) (DQ.d i))) (k + 1))
        (addHom2 (comp11 (DE.d (k + 1)) (a (k + 1 - (k + 1)))) (comp11 (a (k + 1 - (k + 1))) (DQ.d (k + 1)))) =
        zeroHom2 Q.gr E.gr at hres
      have hlast : k + 1 - (k + 1) = 0 := by omega
      rw [hlast, ha0'] at hres
      have hpref : sumHom2 (fun i =>
          addHom2 (comp11 (DE.d i) (a (k + 1 - i))) (comp11 (a (k + 1 - i)) (DQ.d i))) (k + 1) =
          negHom2 (polyDiff1 DE DQ b k) := by
        dsimp [polyDiff1, liftResidual]
        have hneg : ∀ n (f : Nat → Hom2 Q.gr E.gr),
            sumHom2 (fun i => negHom2 (f i)) n = negHom2 (sumHom2 f n) := by
          intro n f
          induction n with
          | zero => exact hom2_ext fun p _ => (ab_neg_zero (E.gr.deg (p + 1 + 1))).symm
          | succ n ih =>
            dsimp [sumHom2]; rw [ih]
            exact hom2_ext fun p _ => (ab_neg_add (E.gr.deg (p + 1 + 1)) _ _).symm
        rw [← hneg]
        refine sumHom2_congr fun i hi => ?_
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub]
        dsimp [b]
        rw [comp11_neg_right, comp11_neg_left]
        exact hom2_ext fun p _ => by
          dsimp [addHom2, negHom2, abAdd, abNeg]
          rw [ab_neg_add, ab_neg_neg, ab_neg_neg]
      rw [hpref] at hres
      have heq := (addHom2_eq_zero_iff _ _).mp hres
      rw [negHom2_neg] at heq
      exact heq
  · rintro ⟨b, ⟨Bnd, hBnd⟩, hdiff⟩
    let a : Nat → Hom1 Q.gr E.gr := fun n =>
      match n with
      | 0 => a0
      | k + 1 => negHom1 (b k)
    refine ⟨a, rfl, ⟨Bnd + 1, fun m hm => ?_⟩, ?_⟩
    · cases m with
      | zero => omega
      | succ k =>
        dsimp [a]
        rw [hBnd k (by omega)]
        exact hom1_ext fun p _ => ab_neg_zero (E.gr.deg (p + 1))
    · intro _ m _
      cases m with
      | zero =>
        rw [liftResidual_zero_eq]
        exact ha0
      | succ k =>
        change addHom2
          (sumHom2 (fun i => addHom2 (comp11 (DE.d i) (a (k + 1 - i))) (comp11 (a (k + 1 - i)) (DQ.d i))) (k + 1))
          (addHom2 (comp11 (DE.d (k + 1)) (a (k + 1 - (k + 1)))) (comp11 (a (k + 1 - (k + 1))) (DQ.d (k + 1)))) =
          zeroHom2 Q.gr E.gr
        have hlast : k + 1 - (k + 1) = 0 := by omega
        rw [hlast]
        have hpref : sumHom2 (fun i =>
            addHom2 (comp11 (DE.d i) (a (k + 1 - i))) (comp11 (a (k + 1 - i)) (DQ.d i))) (k + 1) =
            negHom2 (polyDiff1 DE DQ b k) := by
          dsimp [polyDiff1, liftResidual]
          have hneg : ∀ t (f : Nat → Hom2 Q.gr E.gr),
              sumHom2 (fun i => negHom2 (f i)) t = negHom2 (sumHom2 f t) := by
            intro t f
            induction t with
            | zero => exact hom2_ext fun p _ => (ab_neg_zero (E.gr.deg (p + 1 + 1))).symm
            | succ t ih =>
              dsimp [sumHom2]; rw [ih]
              exact hom2_ext fun p _ => (ab_neg_add (E.gr.deg (p + 1 + 1)) _ _).symm
          rw [← hneg]
          refine sumHom2_congr fun i hi => ?_
          have hsub : k + 1 - i = (k - i) + 1 := by omega
          rw [hsub]
          dsimp [a]
          rw [comp11_neg_right, comp11_neg_left]
          exact hom2_ext fun p _ => by
            dsimp [addHom2, negHom2, abAdd, abNeg]
            rw [ab_neg_add]
        rw [hpref, hdiff k]
        exact (addHom2_eq_zero_iff _ _).mpr (negHom2_neg _)

private theorem upperTri_zero {E Q : GradedAb} :
    upperTriHom1 (zeroHom1 E E) (zeroHom1 Q E) (zeroHom1 Q Q) =
    zeroHom1 (gradedDirectSum E Q) (gradedDirectSum E Q) := by
  refine hom1_ext fun p _ => ?_
  dsimp [upperTriHom1, zeroHom1, abZero, gradedDirectSum, abDirectSum]
  rw [(E.deg (p + 1)).add_zero]

private theorem totalPolyDef_exists {E Q : CochainComplex}
    (DE : PolyDef E) (DQ : PolyDef Q) {a : Nat → Hom1 Q.gr E.gr}
    (hlift : IsPolyExtLift DE DQ a) (ha0 : IsCocycle1 Q E (a 0)) :
    ∃ DF : PolyDef (extComplex E Q (a 0) ha0),
      ∀ n : Nat, DF.d n = upperTriHom1 (DE.d n) (a n) (DQ.d n) := by
  rcases hlift with ⟨⟨Ba, hBa⟩, hall⟩
  refine ⟨{
    d := fun n => upperTriHom1 (DE.d n) (a n) (DQ.d n)
    d_zero := by
      dsimp [extComplex]
      rw [DE.d_zero, DQ.d_zero]
    mc := fun n => by
      have hmcE := DE.mc n
      have hmcQ := DQ.mc n
      have hres := hall n n (Nat.le_refl n)
      refine hom2_ext fun p x => ?_
      have hsumPair : ∀ k : Nat,
          (sumHom2 (fun i => comp11 (upperTriHom1 (DE.d i) (a i) (DQ.d i))
                                    (upperTriHom1 (DE.d (n - i)) (a (n - i)) (DQ.d (n - i)))) k p).toFun x =
          ((E.gr.deg (p + 1 + 1)).add
             ((sumHom2 (fun i => comp11 (DE.d i) (DE.d (n - i))) k p).toFun x.1)
             ((sumHom2 (fun i => addHom2 (comp11 (DE.d i) (a (n - i))) (comp11 (a i) (DQ.d (n - i)))) k p).toFun x.2),
           (sumHom2 (fun i => comp11 (DQ.d i) (DQ.d (n - i))) k p).toFun x.2) := by
        intro k
        induction k with
        | zero =>
          dsimp [sumHom2, zeroHom2, abZero, gradedDirectSum, abDirectSum]
          rw [(E.gr.deg (p + 1 + 1)).add_zero]
        | succ k ih =>
          change (abDirectSum (E.gr.deg (p + 1 + 1)) (Q.gr.deg (p + 1 + 1))).add
            ((sumHom2 (fun i => comp11 (upperTriHom1 (DE.d i) (a i) (DQ.d i))
                                       (upperTriHom1 (DE.d (n - i)) (a (n - i)) (DQ.d (n - i)))) k p).toFun x)
            ((comp11 (upperTriHom1 (DE.d k) (a k) (DQ.d k))
                     (upperTriHom1 (DE.d (n - k)) (a (n - k)) (DQ.d (n - k))) p).toFun x) = _
          rw [ih]
          dsimp [abDirectSum, sumHom2, addHom2, abAdd]
          congr 1
          dsimp [comp11, upperTriHom1, abComp]
          rw [(DE.d k (p + 1)).map_add]
          let G := E.gr.deg (p + 1 + 1)
          let sE := (sumHom2 (fun i => comp11 (DE.d i) (DE.d (n - i))) k p).toFun x.1
          let sA := (sumHom2 (fun i => addHom2 (comp11 (DE.d i) (a (n - i))) (comp11 (a i) (DQ.d (n - i)))) k p).toFun x.2
          let tE := (DE.d k (p + 1)).toFun ((DE.d (n - k) p).toFun x.1)
          let tA1 := (DE.d k (p + 1)).toFun ((a (n - k) p).toFun x.2)
          let tA2 := (a k (p + 1)).toFun ((DQ.d (n - k) p).toFun x.2)
          change G.add (G.add sE sA) (G.add (G.add tE tA1) tA2) =
                 G.add (G.add sE tE) (G.add sA (G.add tA1 tA2))
          rw [G.add_assoc tE tA1 tA2]
          exact ab_add_add_add_comm G sE sA tE (G.add tA1 tA2)
      change (sumHom2 (fun i => comp11 (upperTriHom1 (DE.d i) (a i) (DQ.d i))
                                       (upperTriHom1 (DE.d (n - i)) (a (n - i)) (DQ.d (n - i)))) (n + 1) p).toFun x =
             (zeroHom2 (gradedDirectSum E.gr Q.gr) (gradedDirectSum E.gr Q.gr) p).toFun x
      rw [hsumPair (n + 1)]
      have hE := congrArg (fun f => (f p).toFun x.1) hmcE
      have hQ := congrArg (fun f => (f p).toFun x.2) hmcQ
      have hAeq : sumHom2 (fun i => addHom2 (comp11 (DE.d i) (a (n - i))) (comp11 (a i) (DQ.d (n - i)))) (n + 1) =
                  liftResidual DE.toFormalDef DQ.toFormalDef a n := by
        dsimp [liftResidual]
        rw [sumHom2_add, sumHom2_add]
        congr 1
        have hrev2 : ∀ N (g : Nat → Hom2 Q.gr E.gr),
            sumHom2 (fun k => g (N - k)) (N + 1) = sumHom2 g (N + 1) := by
          intro N
          induction N with
          | zero => intro _; rfl
          | succ N ihN =>
            intro g
            rw [sumHom2_succ_shift (fun k => g (N + 1 - k)) (N + 1)]
            have htail : sumHom2 (fun i => g (N + 1 - (i + 1))) (N + 1) = sumHom2 g (N + 1) := by
              have heq : sumHom2 (fun i => g (N + 1 - (i + 1))) (N + 1) =
                         sumHom2 (fun i => g (N - i)) (N + 1) :=
                sumHom2_congr fun i _ => by congr 1; omega
              rw [heq]; exact ihN g
            rw [htail, addHom2_comm]; rfl
        have h := hrev2 n (fun i => comp11 (a (n - i)) (DQ.d i))
        rw [← h]
        refine sumHom2_congr fun i hi => ?_
        have hsub : n - (n - i) = i := by omega
        rw [hsub]
      rw [hAeq]
      have hA := congrArg (fun f => (f p).toFun x.2) hres
      dsimp [zeroHom2, abZero, gradedDirectSum, abDirectSum] at hE hQ hA ⊢
      rw [hE, hA, hQ, (E.gr.deg (p + 1 + 1)).add_zero]
    degBound := DE.degBound + DQ.degBound + Ba
    vanish := fun m hm => by
      change upperTriHom1 (DE.d m) (a m) (DQ.d m) =
             zeroHom1 (gradedDirectSum E.gr Q.gr) (gradedDirectSum E.gr Q.gr)
      rw [DE.vanish m (by omega), DQ.vanish m (by omega), hBa m (by omega), upperTri_zero]
  }, fun _ => rfl⟩

/-! ## Section 6: Part 4 — Concrete Witnesses -/

private theorem witness_diff1_zero (b : Hom1 witnessComplex.gr witnessComplex.gr) :
    diff1 witnessComplex witnessComplex b = zeroHom2 witnessComplex.gr witnessComplex.gr := by
  refine hom2_ext fun p _ => ?_
  dsimp [diff1, witnessComplex, addHom2, comp11, zeroHom1, zeroHom2, abAdd, abComp, abZero]
  have hz : (b (p + 1)).toFun (witnessGraded.deg (p + 1)).zero =
            (witnessGraded.deg (p + 1 + 1)).zero := (b (p + 1)).map_zero
  rw [hz, (witnessGraded.deg (p + 1 + 1)).add_zero]

private theorem witness_alpha_cocycle :
    IsCocycle1 witnessComplex witnessComplex witnessAlpha :=
  witness_diff1_zero witnessAlpha

private theorem witness_ob1_obstructed :
    ¬ IsCoboundary2 witnessComplex witnessComplex
        (ob1 witnessDefE.toFormalDef witnessDefQ0.toFormalDef witnessAlpha) := by
  rintro ⟨b, hb⟩
  rw [witness_diff1_zero b] at hb
  have h0 := congrArg (fun f => (f 0).toFun (1 : Int)) hb
  change (0 : Int) = 1 * (1 * 1) + 0 at h0
  omega

private theorem witness_no_poly_lift :
    ¬ ∃ a : Nat → Hom1 witnessGraded witnessGraded,
        a 0 = witnessAlpha ∧ IsPolyExtLift witnessDefE witnessDefQ0 a := by
  rintro ⟨a, ha0, hlift⟩
  have hcob := (poly_lift_iff_deltaPoly_coboundary witnessDefE witnessDefQ0 witness_alpha_cocycle).mp
    ⟨a, ha0, hlift⟩
  rcases hcob with ⟨b, _, hdiff⟩
  have h0 := hdiff 0
  have hdel : deltaPoly witnessDefE witnessDefQ0 witnessAlpha 0 =
              ob1 witnessDefE.toFormalDef witnessDefQ0.toFormalDef witnessAlpha := rfl
  rw [hdel] at h0
  dsimp [polyDiff1] at h0
  rw [liftResidual_zero_eq] at h0
  exact witness_ob1_obstructed ⟨b 0, h0⟩

private theorem witness_yoneda_left_nonzero :
    ¬ IsCoboundary2 witnessComplex witnessComplex
        (yoneda11 (ksClass witnessDefE.toFormalDef) witnessAlpha) := by
  rintro ⟨b, hb⟩
  rw [witness_diff1_zero b] at hb
  have h0 := congrArg (fun f => (f 0).toFun (1 : Int)) hb
  change (0 : Int) = 1 * (1 * 1) at h0
  omega

private theorem witness_yoneda_right_nonzero :
    ¬ IsCoboundary2 witnessComplex witnessComplex
        (yoneda11 witnessAlpha (ksClass witnessDefQCancel.toFormalDef)) := by
  rintro ⟨b, hb⟩
  rw [witness_diff1_zero b] at hb
  have h0 := congrArg (fun f => (f 0).toFun (1 : Int)) hb
  change (0 : Int) = 1 * ((-1) * 1) at h0
  omega

private theorem witness_ob1_cancel :
    ob1 witnessDefE.toFormalDef witnessDefQCancel.toFormalDef witnessAlpha =
    zeroHom2 witnessGraded witnessGraded := by
  refine hom2_ext fun p x => ?_
  cases p with
  | ofNat k =>
    cases k with
    | zero =>
      let y : Int := x
      change (1 : Int) * ((1 : Int) * y) + (1 : Int) * ((-1 : Int) * y) = 0
      omega
    | succ k1 =>
      cases k1 with
      | zero => rfl
      | succ k2 => rfl
  | negSucc k =>
    cases k with
    | zero => rfl
    | succ k1 =>
      cases k1 with
      | zero => rfl
      | succ k2 => rfl

private theorem witness_cancel_poly_lift :
    IsPolyExtLift witnessDefE witnessDefQCancel (constPoly1 witnessAlpha) := by
  constructor
  · exact ⟨0, fun m hm => by
      have hne : m ≠ 0 := by omega
      dsimp [constPoly1]; simp only [hne, ↓reduceIte]⟩
  · intro _ m _
    cases m with
    | zero =>
      rw [liftResidual_zero_eq]
      exact witness_alpha_cocycle
    | succ k =>
      have hsucc := liftResidual_constPoly_succ witnessDefE witnessDefQCancel witnessAlpha k
      rw [hsucc]
      cases k with
      | zero => exact witness_ob1_cancel
      | succ _ =>
        exact witness_diff1_zero witnessAlpha

private theorem curve_hom2_eq_zero (w : Hom2 curveComplex.gr curveComplex.gr) :
    w = zeroHom2 curveComplex.gr curveComplex.gr := by
  refine hom2_ext fun p x => ?_
  cases p with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k1 => rfl
  | negSucc k =>
    cases k with
    | zero =>
      have h0 : x = PUnit.unit := rfl
      have h1 : (w (Int.negSucc 0)).toFun x = (w (Int.negSucc 0)).toFun (curveComplex.gr.deg (Int.negSucc 0)).zero := by
        rw [h0]; rfl
      rw [h1, (w (Int.negSucc 0)).map_zero]
      rfl
    | succ k1 =>
      cases k1 with
      | zero =>
        have h0 : x = PUnit.unit := rfl
        have h1 : (w (Int.negSucc 1)).toFun x = (w (Int.negSucc 1)).toFun (curveComplex.gr.deg (Int.negSucc 1)).zero := by
          rw [h0]; rfl
        rw [h1, (w (Int.negSucc 1)).map_zero]
        rfl
      | succ k2 => rfl

private theorem curve_formal_lift_all (DE DQ : FormalDef curveComplex)
    (a0 : Hom1 curveGraded curveGraded) (ha0 : IsCocycle1 curveComplex curveComplex a0) :
    ∃ a : Nat → Hom1 curveGraded curveGraded, a 0 = a0 ∧ ∀ n : Nat, ExtLiftUpTo DE DQ n a := by
  refine formal_lift_all_orders DE DQ ha0 (fun w _ => ?_)
  refine ⟨zeroHom1 curveComplex.gr curveComplex.gr, ?_⟩
  rw [diff1_zero, curve_hom2_eq_zero w]

end OMA.S_mo_501304_Proof

open OMA.S_mo_501304_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_501304.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    refine ⟨diff1_diff0, diff2_diff1,
            fun Q E a b c => ⟨ext1Eq_refl Q E a, ext1Eq_symm, ext1Eq_trans⟩,
            fun Q E w u v => ⟨ext2Eq_refl Q E w, ext2Eq_symm, ext2Eq_trans⟩,
            fun A B C f f' g g' hf hg => ⟨yoneda11_cocycle hf hg, yoneda11_congr hf hg⟩⟩
  · -- Part 2
    refine ⟨fun E Q DE DQ a0 ha0 =>
              ⟨ksClass_cocycle DE, ksClass_cocycle DQ, ob1_cocycle DE DQ ha0,
               fun _ heq => ob1_congr DE DQ ha0 heq, ob1_lift_iff DE DQ ha0⟩,
            fun E Q DE DQ a n hlift => ⟨obNext_cocycle hlift, obNext_extend_iff hlift⟩,
            fun E Q DE DQ a0 ha0 hvan N => formal_lift_finite DE DQ ha0 hvan N,
            fun E Q DE DQ a0 ha0 sec => formal_lift_all_orders DE DQ ha0 sec⟩
  · -- Part 3
    refine ⟨fun E Q DE DQ a0 ha0 =>
              ⟨deltaPoly_cocycle DE DQ ha0, deltaPoly_zero_eq_ob1 DE DQ a0,
               poly_lift_iff_deltaPoly_coboundary DE DQ ha0⟩,
            fun E Q DE DQ a hlift ha0 => totalPolyDef_exists DE DQ hlift ha0⟩
  · -- Part 4
    exact ⟨⟨witness_alpha_cocycle, witness_ob1_obstructed, witness_no_poly_lift⟩,
           ⟨witness_yoneda_left_nonzero, witness_yoneda_right_nonzero,
            witness_ob1_cancel, witness_cancel_poly_lift⟩,
           curve_formal_lift_all⟩
