import OMAStatements.S_mo_132710
import Mathlib.Init

open OMA.S_mo_132710

/-! ### Private Algebraic & Cohomological Infrastructure -/

private theorem ab_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_right_neg (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_add_left_cancel (G : AbGrp) (a b c : G.Carrier)
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (G : AbGrp) (a : G.Carrier) : G.neg (G.neg a) = a := by
  apply ab_add_left_cancel G (G.neg a)
  rw [ab_add_right_neg, G.add_left_neg]

private theorem ab_neg_add (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel G (G.add a b)
  rw [ab_add_right_neg]
  calc
    G.zero = G.add G.zero G.zero := (G.zero_add G.zero).symm
    _ = G.add (G.add a (G.neg a)) (G.add b (G.neg b)) := by rw [ab_add_right_neg, ab_add_right_neg]
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.add (G.neg a) b) (G.neg b)) :=
          congrArg (G.add a) (G.add_assoc (G.neg a) b (G.neg b)).symm
    _ = G.add a (G.add (G.add b (G.neg a)) (G.neg b)) := by rw [G.add_comm (G.neg a) b]
    _ = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := by rw [G.add_assoc]
    _ = G.add (G.add a b) (G.add (G.neg a) (G.neg b)) := (G.add_assoc _ _ _).symm

private theorem ab_sub_self (G : AbGrp) (a : G.Carrier) : abSub G a a = G.zero :=
  ab_add_right_neg G a

private theorem ab_sub_zero (G : AbGrp) (a : G.Carrier) : abSub G a G.zero = a := by
  unfold abSub; rw [ab_neg_zero, ab_add_zero]

private theorem ab_zero_sub (G : AbGrp) (a : G.Carrier) : abSub G G.zero a = G.neg a :=
  G.zero_add (G.neg a)

private theorem ab_sub_eq_zero (G : AbGrp) (a b : G.Carrier) (h : abSub G a b = G.zero) : a = b := by
  have h1 := congrArg (fun z => G.add z b) h
  unfold abSub at h1
  rw [G.add_assoc, G.add_left_neg, ab_add_zero, G.zero_add] at h1
  exact h1

private theorem ab_neg_sub (G : AbGrp) (a b : G.Carrier) :
    G.neg (abSub G a b) = abSub G b a := by
  unfold abSub
  rw [ab_neg_add, ab_neg_neg, G.add_comm]

private theorem ab_sub_trans (G : AbGrp) (a b c : G.Carrier) :
    G.add (abSub G a b) (abSub G b c) = abSub G a c := by
  unfold abSub
  calc
    G.add (G.add a (G.neg b)) (G.add b (G.neg c))
        = G.add a (G.add (G.neg b) (G.add b (G.neg c))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.add (G.neg b) b) (G.neg c)) :=
          congrArg (G.add a) (G.add_assoc (G.neg b) b (G.neg c)).symm
    _ = G.add a (G.neg c) := by rw [G.add_left_neg, G.zero_add]

private theorem ab_sub_add_eq (G : AbGrp) (a b c d : G.Carrier) :
    abSub G (G.add a b) (G.add c d) = G.add (abSub G a c) (abSub G b d) := by
  unfold abSub
  rw [ab_neg_add]
  calc
    G.add (G.add a b) (G.add (G.neg c) (G.neg d))
        = G.add a (G.add b (G.add (G.neg c) (G.neg d))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.add b (G.neg c)) (G.neg d)) :=
          congrArg (G.add a) (G.add_assoc _ _ _).symm
    _ = G.add a (G.add (G.add (G.neg c) b) (G.neg d)) := by rw [G.add_comm b (G.neg c)]
    _ = G.add a (G.add (G.neg c) (G.add b (G.neg d))) := by rw [G.add_assoc]
    _ = G.add (G.add a (G.neg c)) (G.add b (G.neg d)) := (G.add_assoc _ _ _).symm

private theorem ab_hom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ab_add_zero]

private theorem ab_hom_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_add_left_cancel B (f.toFun a)
  rw [← f.map_add, ab_add_right_neg, ab_hom_map_zero, ab_add_right_neg]

private theorem ab_hom_map_sub {A B : AbGrp} (f : AbHom A B) (a b : A.Carrier) :
    f.toFun (abSub A a b) = abSub B (f.toFun a) (f.toFun b) := by
  unfold abSub; rw [f.map_add, ab_hom_map_neg]

private theorem ab_cast_zero {A B : AbGrp} (h : A = B) : abCast h A.zero = B.zero := by
  cases h; rfl

private theorem ab_cast_add {A B : AbGrp} (h : A = B) (x y : A.Carrier) :
    abCast h (A.add x y) = B.add (abCast h x) (abCast h y) := by
  cases h; rfl

private theorem ab_cast_neg {A B : AbGrp} (h : A = B) (x : A.Carrier) :
    abCast h (A.neg x) = B.neg (abCast h x) := by
  cases h; rfl

private theorem ab_cast_sub {A B : AbGrp} (h : A = B) (x y : A.Carrier) :
    abCast h (abSub A x y) = abSub B (abCast h x) (abCast h y) := by
  cases h; rfl

private theorem ab_cast_comp {A B C : AbGrp} (h1 : A = B) (h2 : B = C) (x : A.Carrier) :
    abCast h2 (abCast h1 x) = abCast (h1.trans h2) x := by
  cases h1; cases h2; rfl

private theorem ab_cast_refl {A : AbGrp} (h : A = A) (x : A.Carrier) : abCast h x = x := rfl

private theorem ab_cast_eq_zero {A B : AbGrp} (h : A = B) (x : A.Carrier)
    (hx : abCast h x = B.zero) : x = A.zero := by
  cases h; exact hx

private theorem ab_cast_inj {A B : AbGrp} (h : A = B) (x y : A.Carrier)
    (hxy : abCast h x = abCast h y) : x = y := by
  cases h; exact hxy

private theorem ab_cast_d (C : CochainCpx) (q1 q2 : Int) (hq : q1 = q2) (v : (C.obj q1).Carrier) :
    (C.d q2).toFun (abCast (congrArg C.obj hq) v) =
    abCast (congrArg C.obj (by omega : q1 + 1 = q2 + 1)) ((C.d q1).toFun v) := by
  subst hq; rfl

private theorem ab_cast_f {C D : CochainCpx} (φ : CochainMap C D)
    (q1 q2 : Int) (hq : q1 = q2) (v : (C.obj q1).Carrier) :
    (φ.f q2).toFun (abCast (congrArg C.obj hq) v) =
    abCast (congrArg D.obj hq) ((φ.f q1).toFun v) := by
  subst hq; rfl

private theorem ab_cast_d_sq (C : CochainCpx) (q1 q2 : Int) (hq : q1 + 1 = q2)
    (v : (C.obj q1).Carrier) :
    (C.d q2).toFun (abCast (congrArg C.obj hq) ((C.d q1).toFun v)) = (C.obj (q2 + 1)).zero := by
  subst hq; exact C.d_sq q1 v

private theorem ab_cast_rel_prod {CX CD : CochainCpx} (r : CochainMap CX CD)
    (q1 q2 : Int) (hq : q1 = q2) (v : ((relCpx r).obj q1).Carrier) :
    abCast (congrArg (relCpx r).obj hq) v =
    (abCast (congrArg CX.obj hq) v.1, abCast (congrArg (fun m => CD.obj (m - 1)) hq) v.2) := by
  subst hq; rfl

private theorem cohomRel_refl (C : CochainCpx) (p : Int) (x : Cocycle C p) :
    CohomRel C p x x :=
  ⟨(C.obj (p - 1)).zero, by rw [ab_sub_self, ab_hom_map_zero, ab_cast_zero]⟩

private theorem cohomRel_symm (C : CochainCpx) (p : Int) {x y : Cocycle C p}
    (h : CohomRel C p x y) : CohomRel C p y x := by
  rcases h with ⟨u, hu⟩
  refine ⟨(C.obj (p - 1)).neg u, ?_⟩
  rw [ab_hom_map_neg, ab_cast_neg, ← hu, ab_neg_sub]

private theorem cohomRel_trans (C : CochainCpx) (p : Int) {x y z : Cocycle C p}
    (h1 : CohomRel C p x y) (h2 : CohomRel C p y z) : CohomRel C p x z := by
  rcases h1 with ⟨u1, hu1⟩
  rcases h2 with ⟨u2, hu2⟩
  refine ⟨(C.obj (p - 1)).add u1 u2, ?_⟩
  rw [(C.d (p - 1)).map_add, ab_cast_add, ← hu1, ← hu2, ab_sub_trans]

private theorem cohom_mk_eq_iff (C : CochainCpx) (p : Int) (x y : Cocycle C p) :
    Quot.mk (CohomRel C p) x = Quot.mk (CohomRel C p) y ↔ CohomRel C p x y := by
  constructor
  · intro heq
    let P : Cohom C p → Prop :=
      Quot.lift (fun z => CohomRel C p x z) (fun z1 z2 hz =>
        propext ⟨fun h => cohomRel_trans C p h hz, fun h => cohomRel_trans C p h (cohomRel_symm C p hz)⟩)
    have hx : P (Quot.mk (CohomRel C p) x) := cohomRel_refl C p x
    rw [heq] at hx
    exact hx
  · exact Quot.sound

private theorem ab_sub_swap (G : AbGrp) (a b c d : G.Carrier) :
    abSub G (abSub G a b) (abSub G c d) = abSub G (abSub G a c) (abSub G b d) := by
  change abSub G (G.add a (G.neg b)) (G.add c (G.neg d)) = _
  rw [ab_sub_add_eq G a (G.neg b) c (G.neg d)]
  have h : abSub G (G.neg b) (G.neg d) = G.neg (abSub G b d) := by
    unfold abSub
    rw [ab_neg_add, ab_neg_neg]
  rw [h]; rfl

private theorem cohom_mk_eq_zero_iff (C : CochainCpx) (p : Int) (v : (C.obj p).Carrier)
    (hv : (C.d p).toFun v = (C.obj (p + 1)).zero) :
    cohomMk C p v hv = cohomZero C p ↔
    ∃ u : (C.obj (p - 1)).Carrier,
      v = abCast (congrArg C.obj (by omega : p - 1 + 1 = p)) ((C.d (p - 1)).toFun u) := by
  have hiff := cohom_mk_eq_iff C p ⟨v, hv⟩ ⟨(C.obj p).zero, ab_hom_map_zero (C.d p)⟩
  constructor
  · intro h
    rcases hiff.1 h with ⟨u, hu⟩
    dsimp only at hu
    rw [ab_sub_zero] at hu
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact hiff.2 ⟨u, by dsimp only; rw [ab_sub_zero]; exact hu⟩

/-! ### Part 1(a): Relative Long Exact Sequence of `relCpx r` -/

private theorem rel_exact_proj_res {CX CD : CochainCpx} (r : CochainMap CX CD) (p : Int) :
    IsExactAt (cohomMap (relProjMap r) p) (cohomMap r p) := by
  constructor
  · intro c
    induction c using Quot.ind with | _ xy =>
    apply (cohom_mk_eq_zero_iff CD p ((r.f p).toFun xy.val.1) _).2
    refine ⟨xy.val.2, ?_⟩
    have hclosed2 := congrArg Prod.snd xy.closed
    dsimp only [relCpx, prodAbGrp] at hclosed2
    have hsub := ab_cast_eq_zero (congrArg CD.obj (by omega : p = p + 1 - 1)) _ hclosed2
    exact ab_sub_eq_zero (CD.obj p) _ _ hsub
  · intro cx hcx
    induction cx using Quot.ind with | _ x =>
    have h0 : cohomMk CD p ((r.f p).toFun x.val) _ = cohomZero CD p := hcx
    rw [cohom_mk_eq_zero_iff] at h0
    rcases h0 with ⟨y, hy⟩
    refine ⟨cohomMk (relCpx r) p (x.val, y) (by
      apply Prod.ext
      · exact x.closed
      · dsimp only [relCpx, prodAbGrp]
        rw [hy, ab_sub_self, ab_cast_zero]), ?_⟩
    apply Quot.sound
    exact cohomRel_refl CX p x

private theorem rel_exact_res_connect {CX CD : CochainCpx} (r : CochainMap CX CD) (p : Int) :
    IsExactAt (cohomMap r p) (relConnect r p) := by
  constructor
  · intro cx
    induction cx using Quot.ind with | _ x =>
    apply (cohom_mk_eq_zero_iff (relCpx r) (p + 1)
      ((CX.obj (p + 1)).zero, abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) ((r.f p).toFun x.val)) _).2
    refine ⟨(abCast (congrArg CX.obj (by omega : p = p + 1 - 1)) x.val, (CD.obj (p + 1 - 1 - 1)).zero), ?_⟩
    rw [ab_cast_rel_prod r (p + 1 - 1 + 1) (p + 1) (by omega)]
    apply Prod.ext
    · dsimp only [relCpx, prodAbGrp]
      rw [ab_cast_d CX p (p + 1 - 1) (by omega), x.closed, ab_cast_zero, ab_cast_zero]
    · dsimp only [relCpx, prodAbGrp]
      rw [ab_cast_comp, ab_cast_refl, ab_hom_map_zero, ab_cast_zero, ab_sub_zero,
          ab_cast_f r p (p + 1 - 1) (by omega)]
  · intro cy hcy
    induction cy using Quot.ind with | _ y =>
    have h0 := (cohom_mk_eq_zero_iff (relCpx r) (p + 1)
        ((CX.obj (p + 1)).zero, abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) y.val) _).1 hcy
    rcases h0 with ⟨uv, huv⟩
    rw [ab_cast_rel_prod r (p + 1 - 1 + 1) (p + 1) (by omega)] at huv
    have h1 := congrArg Prod.fst huv
    have h2 := congrArg Prod.snd huv
    dsimp only [relCpx, prodAbGrp] at h1 h2
    let u : (CX.obj p).Carrier := abCast (congrArg CX.obj (by omega : p + 1 - 1 = p)) uv.1
    have hu_closed : (CX.d p).toFun u = (CX.obj (p + 1)).zero := by
      have h1' : (CX.obj (p + 1)).zero =
          abCast (congrArg CX.obj (by omega : p + 1 - 1 + 1 = p + 1)) ((CX.d (p + 1 - 1)).toFun uv.1) := h1
      rw [ab_cast_d CX (p + 1 - 1) p (by omega)]
      exact h1'.symm
    refine ⟨cohomMk CX p u hu_closed, ?_⟩
    apply Quot.sound
    let v : (CD.obj (p - 1)).Carrier := abCast (congrArg CD.obj (by omega : p + 1 - 1 - 1 = p - 1)) uv.2
    refine ⟨v, ?_⟩
    rw [ab_cast_comp, ab_cast_refl] at h2
    have h2' : abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) y.val =
        abCast (congrArg CD.obj (by omega : p = p + 1 - 1))
          (abSub (CD.obj p) ((r.f p).toFun u)
            (abCast (congrArg CD.obj (by omega : p - 1 + 1 = p)) ((CD.d (p - 1)).toFun v))) := by
      rw [h2, ab_cast_sub, ab_cast_f r (p + 1 - 1) p (by omega), ab_cast_comp, ab_cast_refl,
          ab_cast_d CD (p + 1 - 1 - 1) (p - 1) (by omega), ab_cast_comp, ab_cast_comp]
    have h2'' := ab_cast_inj (congrArg CD.obj (by omega : p = p + 1 - 1)) _ _ h2'
    have hru : abSub (CD.obj p) ((r.f p).toFun u) y.val =
        abCast (congrArg CD.obj (by omega : p - 1 + 1 = p)) ((CD.d (p - 1)).toFun v) := by
      rw [h2'']
      unfold abSub
      rw [ab_neg_add, ab_neg_neg, (CD.obj p).add_comm ((CD.obj p).neg ((r.f p).toFun u)),
          ← (CD.obj p).add_assoc, (CD.obj p).add_comm ((r.f p).toFun u), (CD.obj p).add_assoc,
          ab_add_right_neg, ab_add_zero]
    exact hru

private theorem rel_exact_connect_proj {CX CD : CochainCpx} (r : CochainMap CX CD) (p : Int) :
    IsExactAt (relConnect r p) (cohomMap (relProjMap r) (p + 1)) := by
  constructor
  · intro cy
    induction cy using Quot.ind with | _ y =>
    exact Quot.sound (cohomRel_refl CX (p + 1) ⟨(CX.obj (p + 1)).zero, ab_hom_map_zero (CX.d (p + 1))⟩)
  · intro cxy hcxy
    induction cxy using Quot.ind with | _ xy =>
    have h0 := (cohom_mk_eq_zero_iff CX (p + 1) xy.val.1 _).1 hcxy
    rcases h0 with ⟨u, hu⟩
    let u' : (CX.obj p).Carrier := abCast (congrArg CX.obj (by omega : p + 1 - 1 = p)) u
    let y0 : (CD.obj p).Carrier := abCast (congrArg CD.obj (by omega : p + 1 - 1 = p)) xy.val.2
    let z : (CD.obj p).Carrier := abSub (CD.obj p) y0 ((r.f p).toFun u')
    have hz_closed : (CD.d p).toFun z = (CD.obj (p + 1)).zero := by
      have hcl2 := congrArg Prod.snd xy.closed
      dsimp only [relCpx, prodAbGrp] at hcl2
      have hsub := ab_cast_eq_zero (congrArg CD.obj (by omega : p + 1 = p + 1 + 1 - 1)) _ hcl2
      have hreq : (r.f (p + 1)).toFun xy.val.1 =
          abCast (congrArg CD.obj (by omega : p + 1 - 1 + 1 = p + 1)) ((CD.d (p + 1 - 1)).toFun xy.val.2) :=
        ab_sub_eq_zero (CD.obj (p + 1)) _ _ hsub
      have hdy0 : (CD.d p).toFun y0 = (r.f (p + 1)).toFun xy.val.1 := by
        rw [ab_cast_d CD (p + 1 - 1) p (by omega)]
        exact hreq.symm
      have hdru : (CD.d p).toFun ((r.f p).toFun u') = (r.f (p + 1)).toFun xy.val.1 := by
        rw [r.comm p u', hu, ab_cast_d CX (p + 1 - 1) p (by omega),
            ab_cast_f r (p + 1 - 1 + 1) (p + 1) (by omega)]
      rw [ab_hom_map_sub, hdy0, hdru, ab_sub_self]
    refine ⟨cohomMk CD p z hz_closed, ?_⟩
    apply Quot.sound
    refine ⟨((CX.obj (p + 1 - 1)).neg u, (CD.obj (p + 1 - 1 - 1)).zero), ?_⟩
    rw [ab_cast_rel_prod r (p + 1 - 1 + 1) (p + 1) (by omega)]
    apply Prod.ext
    · let x1 : (CX.obj (p + 1)).Carrier := xy.val.1
      change abSub (CX.obj (p + 1)) (CX.obj (p + 1)).zero x1 =
        abCast (congrArg CX.obj (by omega : p + 1 - 1 + 1 = p + 1))
          ((CX.d (p + 1 - 1)).toFun ((CX.obj (p + 1 - 1)).neg u))
      rw [ab_zero_sub, ab_hom_map_neg, ab_cast_neg, ← hu]
    · dsimp only [relCpx, prodAbGrp]
      rw [ab_cast_comp, ab_cast_refl, ab_hom_map_zero, ab_cast_zero, ab_sub_zero,
          ab_hom_map_neg]
      have hru : (r.f (p + 1 - 1)).toFun u =
          abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) ((r.f p).toFun u') := by
        rw [ab_cast_f r (p + 1 - 1) p (by omega), ab_cast_comp, ab_cast_refl]
      rw [hru, ← ab_cast_neg]
      have hsubz : abSub (CD.obj (p + 1 - 1))
          (abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) z) xy.val.2 =
          abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) ((CD.obj p).neg ((r.f p).toFun u')) := by
        have hxy2 : xy.val.2 = abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) y0 := by
          rw [ab_cast_comp, ab_cast_refl]
        rw [hxy2, ← ab_cast_sub]
        apply congrArg (abCast (congrArg CD.obj (by omega : p = p + 1 - 1)))
        unfold z abSub
        rw [(CD.obj p).add_comm y0, (CD.obj p).add_assoc, ab_add_right_neg, ab_add_zero]
      exact hsubz

/-! ### Part 1(b): Logarithmic / Gysin Long Exact Sequence of `LogSES` -/

private noncomputable def logLiftB (S : LogSES) (p : Int) (y : (S.CD.obj (p - 2)).Carrier) :
    (S.CLog.obj (p - 1)).Carrier :=
  Classical.choose (S.res_surj (p - 1) (abCast (congrArg S.CD.obj (by omega : p - 2 = p - 1 - 1)) y))

private theorem logLiftB_spec (S : LogSES) (p : Int) (y : (S.CD.obj (p - 2)).Carrier) :
    (S.res.f (p - 1)).toFun (logLiftB S p y) =
      abCast (congrArg S.CD.obj (by omega : p - 2 = p - 1 - 1)) y :=
  Classical.choose_spec (S.res_surj (p - 1) (abCast (congrArg S.CD.obj (by omega : p - 2 = p - 1 - 1)) y))

private theorem logLift_d_in_ker_res (S : LogSES) (p : Int) (y : Cocycle S.CD (p - 2))
    (b : (S.CLog.obj (p - 1)).Carrier)
    (hb : (S.res.f (p - 1)).toFun b = abCast (congrArg S.CD.obj (by omega : p - 2 = p - 1 - 1)) y.val) :
    (S.res.f p).toFun (abCast (congrArg S.CLog.obj (by omega : p - 1 + 1 = p)) ((S.CLog.d (p - 1)).toFun b)) =
      ((shiftNeg1 S.CD).obj p).zero := by
  rw [ab_cast_f S.res (p - 1 + 1) p (by omega), ← S.res.comm (p - 1) b, hb]
  dsimp only [shiftNeg1]
  rw [ab_cast_d S.CD (p - 2) (p - 1 - 1) (by omega), y.closed,
      ab_cast_zero, ab_neg_zero, ab_cast_zero]
  exact ab_cast_zero (congrArg S.CD.obj (by omega : p - 1 + 1 - 1 = p - 1))

private noncomputable def logGysinCocycle (S : LogSES) (p : Int) (y : Cocycle S.CD (p - 2)) :
    Cocycle S.CX p := by
  have hex := (S.exact_mid p).2 _ (logLift_d_in_ker_res S p y (logLiftB S p y.val) (logLiftB_spec S p y.val))
  refine ⟨Classical.choose hex, ?_⟩
  apply S.iota_inj (p + 1)
  rw [← S.iota.comm p, Classical.choose_spec hex, ab_cast_d_sq S.CLog (p - 1) p (by omega), ab_hom_map_zero]

private theorem logGysinCocycle_spec (S : LogSES) (p : Int) (y : Cocycle S.CD (p - 2)) :
    (S.iota.f p).toFun (logGysinCocycle S p y).val =
      abCast (congrArg S.CLog.obj (by omega : p - 1 + 1 = p)) ((S.CLog.d (p - 1)).toFun (logLiftB S p y.val)) :=
  Classical.choose_spec
    ((S.exact_mid p).2 _ (logLift_d_in_ker_res S p y (logLiftB S p y.val) (logLiftB_spec S p y.val)))

private theorem logGysin_any_lift (S : LogSES) (p : Int) (y : Cocycle S.CD (p - 2))
    (b : (S.CLog.obj (p - 1)).Carrier)
    (hb : (S.res.f (p - 1)).toFun b = abCast (congrArg S.CD.obj (by omega : p - 2 = p - 1 - 1)) y.val)
    (a : Cocycle S.CX p)
    (ha : (S.iota.f p).toFun a.val =
      abCast (congrArg S.CLog.obj (by omega : p - 1 + 1 = p)) ((S.CLog.d (p - 1)).toFun b)) :
    CohomRel S.CX p a (logGysinCocycle S p y) := by
  have hres0 : (S.res.f (p - 1)).toFun (abSub (S.CLog.obj (p - 1)) b (logLiftB S p y.val)) =
      ((shiftNeg1 S.CD).obj (p - 1)).zero := by
    rw [ab_hom_map_sub, hb, logLiftB_spec]
    exact ab_sub_self (S.CD.obj (p - 1 - 1)) _
  rcases (S.exact_mid (p - 1)).2 _ hres0 with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  apply S.iota_inj p
  rw [ab_hom_map_sub, ha, logGysinCocycle_spec, ← ab_cast_sub, ← ab_hom_map_sub, ← hu,
      ab_cast_f S.iota (p - 1 + 1) p (by omega), ← S.iota.comm (p - 1) u]

private noncomputable def logGysinMap (S : LogSES) (p : Int) :
    AbHom (cohomAbGrp S.CD (p - 2)) (cohomAbGrp S.CX p) where
  toFun := Quot.lift
    (fun y => cohomMk S.CX p (logGysinCocycle S p y).val (logGysinCocycle S p y).closed)
    (fun y1 y2 hy => by
      apply Quot.sound
      rcases hy with ⟨u, hu⟩
      rcases S.res_surj (p - 2) (abCast (congrArg S.CD.obj (by omega : p - 2 - 1 = p - 2 - 1)) u) with ⟨w, hw⟩
      let dw : (S.CLog.obj (p - 1)).Carrier :=
        abCast (congrArg S.CLog.obj (by omega : p - 2 + 1 = p - 1)) ((S.CLog.d (p - 2)).toFun w)
      let diff : (S.CLog.obj (p - 1)).Carrier :=
        (S.CLog.obj (p - 1)).add (abSub (S.CLog.obj (p - 1)) (logLiftB S p y1.val) (logLiftB S p y2.val)) dw
      have hres_diff : (S.res.f (p - 1)).toFun diff = ((shiftNeg1 S.CD).obj (p - 1)).zero := by
        rw [(S.res.f (p - 1)).map_add, ab_hom_map_sub, logLiftB_spec, logLiftB_spec]
        dsimp only [shiftNeg1]
        rw [← ab_cast_sub, hu]
        have hdw : (S.res.f (p - 1)).toFun dw =
            (S.CD.obj (p - 1 - 1)).neg
              (abCast (congrArg S.CD.obj (by omega : p - 2 = p - 1 - 1))
                (abCast (congrArg S.CD.obj (by omega : p - 2 - 1 + 1 = p - 2)) ((S.CD.d (p - 2 - 1)).toFun u))) := by
          unfold dw
          rw [ab_cast_f S.res (p - 2 + 1) (p - 1) (by omega), ← S.res.comm (p - 2) w, hw]
          dsimp only [shiftNeg1]
          have hc1 : abCast (congrArg S.CD.obj (by omega : p - 2 + 1 - 1 = p - 1 - 1))
              (abCast (congrArg S.CD.obj (by omega : p - 2 - 1 + 1 = p - 2 + 1 - 1))
                ((S.CD.obj (p - 2 - 1 + 1)).neg
                  ((S.CD.d (p - 2 - 1)).toFun (abCast (congrArg S.CD.obj (by omega : p - 2 - 1 = p - 2 - 1)) u)))) =
              (S.CD.obj (p - 1 - 1)).neg
                (abCast (congrArg S.CD.obj (by omega : p - 2 = p - 1 - 1))
                  (abCast (congrArg S.CD.obj (by omega : p - 2 - 1 + 1 = p - 2)) ((S.CD.d (p - 2 - 1)).toFun u))) := by
            rw [ab_cast_refl, ab_cast_comp, ab_cast_neg, ab_cast_comp]
          exact hc1
        rw [hdw, ab_add_right_neg]
      rcases (S.exact_mid (p - 1)).2 _ hres_diff with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      apply S.iota_inj p
      rw [ab_hom_map_sub, logGysinCocycle_spec, logGysinCocycle_spec,
          ab_cast_f S.iota (p - 1 + 1) p (by omega), ← S.iota.comm (p - 1) v, hv]
      unfold diff dw
      rw [(S.CLog.d (p - 1)).map_add, ab_cast_d_sq S.CLog (p - 2) (p - 1) (by omega),
          ab_add_zero, ab_hom_map_sub, ab_cast_sub])
  map_add := fun cy1 cy2 => by
    induction cy1 using Quot.ind with | _ y1 =>
    induction cy2 using Quot.ind with | _ y2 =>
    apply Quot.sound
    apply cohomRel_symm S.CX p
    let bsum := (S.CLog.obj (p - 1)).add (logLiftB S p y1.val) (logLiftB S p y2.val)
    let asum : Cocycle S.CX p :=
      ⟨(S.CX.obj p).add (logGysinCocycle S p y1).val (logGysinCocycle S p y2).val,
       by rw [(S.CX.d p).map_add, (logGysinCocycle S p y1).closed, (logGysinCocycle S p y2).closed,
              (S.CX.obj (p + 1)).zero_add]⟩
    exact logGysin_any_lift S p
      ⟨(S.CD.obj (p - 2)).add y1.val y2.val,
       by rw [(S.CD.d (p - 2)).map_add, y1.closed, y2.closed, (S.CD.obj (p - 2 + 1)).zero_add]⟩
      bsum
      (by rw [(S.res.f (p - 1)).map_add, logLiftB_spec, logLiftB_spec]; dsimp only [shiftNeg1]; rw [← ab_cast_add])
      asum
      (by rw [(S.iota.f p).map_add, logGysinCocycle_spec, logGysinCocycle_spec,
              (S.CLog.d (p - 1)).map_add, ab_cast_add])

private theorem log_exact_gysin_iota (S : LogSES) (p : Int) :
    IsExactAt (logGysinMap S p) (cohomMap S.iota p) := by
  constructor
  · intro cy
    induction cy using Quot.ind with | _ y =>
    change cohomMk S.CLog p ((S.iota.f p).toFun (logGysinCocycle S p y).val) _ = cohomZero S.CLog p
    rw [cohom_mk_eq_zero_iff]
    exact ⟨logLiftB S p y.val, logGysinCocycle_spec S p y⟩
  · intro cx hcx
    induction cx using Quot.ind with | _ x =>
    have h0 : cohomMk S.CLog p ((S.iota.f p).toFun x.val) _ = cohomZero S.CLog p := hcx
    rw [cohom_mk_eq_zero_iff] at h0
    rcases h0 with ⟨b, hb⟩
    let rb : (S.CD.obj (p - 1 - 1)).Carrier := (S.res.f (p - 1)).toFun b
    let yval : (S.CD.obj (p - 2)).Carrier :=
      abCast (congrArg S.CD.obj (by omega : p - 1 - 1 = p - 2)) rb
    have hy_closed : (S.CD.d (p - 2)).toFun yval = (S.CD.obj (p - 2 + 1)).zero := by
      have hres_db : ((shiftNeg1 S.CD).d (p - 1)).toFun ((S.res.f (p - 1)).toFun b) =
          ((shiftNeg1 S.CD).obj (p - 1 + 1)).zero := by
        rw [S.res.comm (p - 1) b]
        have hdb : (S.CLog.d (p - 1)).toFun b =
            abCast (congrArg S.CLog.obj (by omega : p = p - 1 + 1)) ((S.iota.f p).toFun x.val) := by
          rw [hb, ab_cast_comp, ab_cast_refl]
        rw [hdb, ab_cast_f S.res p (p - 1 + 1) (by omega), (S.exact_mid p).1 x.val, ab_cast_zero]
      dsimp only [shiftNeg1] at hres_db
      have hneg0 := ab_cast_eq_zero (congrArg S.CD.obj (by omega : p - 1 - 1 + 1 = p - 1 + 1 - 1)) _ hres_db
      have hd0 : (S.CD.d (p - 1 - 1)).toFun rb = (S.CD.obj (p - 1 - 1 + 1)).zero := by
        have h := (S.CD.obj (p - 1 - 1 + 1)).add_left_neg ((S.CD.d (p - 1 - 1)).toFun rb)
        rw [hneg0, (S.CD.obj (p - 1 - 1 + 1)).zero_add] at h
        exact h
      unfold yval
      rw [ab_cast_d S.CD (p - 1 - 1) (p - 2) (by omega), hd0, ab_cast_zero]
    refine ⟨cohomMk S.CD (p - 2) yval hy_closed, ?_⟩
    apply Quot.sound
    apply cohomRel_symm S.CX p
    exact logGysin_any_lift S p ⟨yval, hy_closed⟩ b
      (by change rb = abCast (congrArg S.CD.obj (by omega : p - 2 = p - 1 - 1))
            (abCast (congrArg S.CD.obj (by omega : p - 1 - 1 = p - 2)) rb)
          rw [ab_cast_comp, ab_cast_refl]) x hb

private theorem log_exact_iota_res (S : LogSES) (p : Int) :
    IsExactAt (cohomMap S.iota p) (cohomMap S.res p) := by
  constructor
  · intro cx
    induction cx using Quot.ind with | _ x =>
    change cohomMk (shiftNeg1 S.CD) p ((S.res.f p).toFun ((S.iota.f p).toFun x.val)) _ =
      cohomZero (shiftNeg1 S.CD) p
    rw [cohom_mk_eq_zero_iff]
    exact ⟨((shiftNeg1 S.CD).obj (p - 1)).zero, by
      rw [(S.exact_mid p).1 x.val, ab_hom_map_zero, ab_cast_zero]⟩
  · intro cz hcz
    induction cz using Quot.ind with | _ z =>
    have h0 : cohomMk (shiftNeg1 S.CD) p ((S.res.f p).toFun z.val) _ =
        cohomZero (shiftNeg1 S.CD) p := hcz
    rw [cohom_mk_eq_zero_iff] at h0
    rcases h0 with ⟨u, hu⟩
    rcases S.res_surj (p - 1) u with ⟨w, hw⟩
    let dw : (S.CLog.obj p).Carrier :=
      abCast (congrArg S.CLog.obj (by omega : p - 1 + 1 = p)) ((S.CLog.d (p - 1)).toFun w)
    let z' : (S.CLog.obj p).Carrier := abSub (S.CLog.obj p) z.val dw
    have hres_z' : (S.res.f p).toFun z' = ((shiftNeg1 S.CD).obj p).zero := by
      unfold z' dw
      rw [ab_hom_map_sub, hu, ab_cast_f S.res (p - 1 + 1) p (by omega),
          ← S.res.comm (p - 1) w, hw, ab_sub_self]
    rcases (S.exact_mid p).2 _ hres_z' with ⟨x, hx⟩
    have hx_closed : (S.CX.d p).toFun x = (S.CX.obj (p + 1)).zero := by
      apply S.iota_inj (p + 1)
      rw [← S.iota.comm p, hx, ab_hom_map_zero]
      unfold z' dw
      rw [ab_hom_map_sub, z.closed, ab_cast_d_sq S.CLog (p - 1) p (by omega), ab_sub_self]
    refine ⟨cohomMk S.CX p x hx_closed, ?_⟩
    apply Quot.sound
    refine ⟨(S.CLog.obj (p - 1)).neg w, ?_⟩
    dsimp only
    rw [hx, ab_hom_map_neg, ab_cast_neg]
    unfold z' dw abSub
    rw [(S.CLog.obj p).add_comm z.val, (S.CLog.obj p).add_assoc, ab_add_right_neg, ab_add_zero]

private theorem log_exact_res_gysin (S : LogSES) (p : Int) (c : Cohom (shiftNeg1 S.CD) p) :
    (logGysinMap S (p + 1)).toFun ((shiftCohomOut S.CD p).toFun c) = (cohomAbGrp S.CX (p + 1)).zero ↔
    ∃ z : Cohom S.CLog p, (cohomMap S.res p).toFun z = c := by
  induction c using Quot.ind with | _ y =>
  let y' : Cocycle S.CD (p + 1 - 2) :=
    ⟨abCast (congrArg S.CD.obj (by omega : p - 1 = p + 1 - 2)) y.val, by
      have hcast_eq0 : ∀ {A B : AbGrp} (h : A = B) (v : A.Carrier), abCast h v = B.zero → v = A.zero :=
        fun h v hv => ab_cast_eq_zero h v hv
      have hx : ((S.CD.obj (p - 1 + 1)).neg ((S.CD.d (p - 1)).toFun y.val)) = (S.CD.obj (p - 1 + 1)).zero :=
        hcast_eq0 (congrArg S.CD.obj (by omega : p - 1 + 1 = p + 1 - 1)) _ y.closed
      have hd0 : (S.CD.d (p - 1)).toFun y.val = (S.CD.obj (p - 1 + 1)).zero := by
        have h := (S.CD.obj (p - 1 + 1)).add_left_neg ((S.CD.d (p - 1)).toFun y.val)
        rw [hx, (S.CD.obj (p - 1 + 1)).zero_add] at h
        exact h
      let yv : (S.CD.obj (p - 1)).Carrier := y.val
      change (S.CD.d (p + 1 - 2)).toFun (abCast (congrArg S.CD.obj (by omega : p - 1 = p + 1 - 2)) yv) = _
      rw [ab_cast_d S.CD (p - 1) (p + 1 - 2) (by omega), hd0, ab_cast_zero]⟩
  constructor
  · intro hg0
    have h0 : cohomMk S.CX (p + 1) (logGysinCocycle S (p + 1) y').val (logGysinCocycle S (p + 1) y').closed =
        cohomZero S.CX (p + 1) := hg0
    rw [cohom_mk_eq_zero_iff] at h0
    rcases h0 with ⟨u, hu⟩
    let b0 : (S.CLog.obj p).Carrier :=
      abCast (congrArg S.CLog.obj (by omega : p + 1 - 1 = p)) (logLiftB S (p + 1) y'.val)
    let u0 : (S.CX.obj p).Carrier := abCast (congrArg S.CX.obj (by omega : p + 1 - 1 = p)) u
    let z0 : (S.CLog.obj p).Carrier := abSub (S.CLog.obj p) b0 ((S.iota.f p).toFun u0)
    have hz0_closed : (S.CLog.d p).toFun z0 = (S.CLog.obj (p + 1)).zero := by
      unfold z0
      rw [ab_hom_map_sub]
      have hdb0 : (S.CLog.d p).toFun b0 = (S.iota.f (p + 1)).toFun (logGysinCocycle S (p + 1) y').val := by
        unfold b0
        rw [ab_cast_d S.CLog (p + 1 - 1) p (by omega), logGysinCocycle_spec]
      have hdiu : (S.CLog.d p).toFun ((S.iota.f p).toFun u0) =
          (S.iota.f (p + 1)).toFun (logGysinCocycle S (p + 1) y').val := by
        rw [S.iota.comm p u0, hu]
        unfold u0
        rw [ab_cast_d S.CX (p + 1 - 1) p (by omega), ab_cast_f S.iota (p + 1 - 1 + 1) (p + 1) (by omega)]
      rw [hdb0, hdiu, ab_sub_self]
    refine ⟨cohomMk S.CLog p z0 hz0_closed, ?_⟩
    apply Quot.sound
    have hres_z0 : (S.res.f p).toFun z0 = y.val := by
      unfold z0 b0
      rw [ab_hom_map_sub, (S.exact_mid p).1 u0, ab_sub_zero,
          ab_cast_f S.res (p + 1 - 1) p (by omega), logLiftB_spec]
      dsimp only [shiftNeg1, y']
      let yv : (S.CD.obj (p - 1)).Carrier := y.val
      have h1 : abCast (congrArg S.CD.obj (by omega : p + 1 - 1 - 1 = p - 1))
          (abCast (congrArg S.CD.obj (by omega : p + 1 - 2 = p + 1 - 1 - 1))
            (abCast (congrArg S.CD.obj (by omega : p - 1 = p + 1 - 2)) yv)) = yv := by
        rw [ab_cast_comp, ab_cast_comp, ab_cast_refl]
      exact h1
    refine ⟨((shiftNeg1 S.CD).obj (p - 1)).zero, ?_⟩
    dsimp only
    rw [hres_z0, ab_sub_self, ab_hom_map_zero, ab_cast_zero]
  · rintro ⟨cz, hcz⟩
    induction cz using Quot.ind with | _ z =>
    have hrel : CohomRel (shiftNeg1 S.CD) p ⟨(S.res.f p).toFun z.val, _⟩ y :=
      (cohom_mk_eq_iff (shiftNeg1 S.CD) p _ y).1 hcz
    rcases hrel with ⟨u, hu⟩
    rcases S.res_surj (p - 1) u with ⟨w, hw⟩
    let dw : (S.CLog.obj p).Carrier :=
      abCast (congrArg S.CLog.obj (by omega : p - 1 + 1 = p)) ((S.CLog.d (p - 1)).toFun w)
    let b1 : (S.CLog.obj (p + 1 - 1)).Carrier :=
      abCast (congrArg S.CLog.obj (by omega : p = p + 1 - 1)) (abSub (S.CLog.obj p) z.val dw)
    have hb1 : (S.res.f (p + 1 - 1)).toFun b1 =
        abCast (congrArg S.CD.obj (by omega : p + 1 - 2 = p + 1 - 1 - 1)) y'.val := by
      unfold b1
      rw [ab_cast_f S.res p (p + 1 - 1) (by omega), ab_hom_map_sub]
      have hres_dw : (S.res.f p).toFun dw = abSub ((shiftNeg1 S.CD).obj p) ((S.res.f p).toFun z.val) y.val := by
        unfold dw
        rw [ab_cast_f S.res (p - 1 + 1) p (by omega), ← S.res.comm (p - 1) w, hw, ← hu]
      rw [hres_dw]
      have hsub_eq : abSub ((shiftNeg1 S.CD).obj p) ((S.res.f p).toFun z.val)
          (abSub ((shiftNeg1 S.CD).obj p) ((S.res.f p).toFun z.val) y.val) = y.val := by
        unfold abSub
        rw [ab_neg_add, ab_neg_neg,
            ((shiftNeg1 S.CD).obj p).add_comm (((shiftNeg1 S.CD).obj p).neg _),
            ← ((shiftNeg1 S.CD).obj p).add_assoc,
            ((shiftNeg1 S.CD).obj p).add_comm ((S.res.f p).toFun z.val),
            ((shiftNeg1 S.CD).obj p).add_assoc, ab_add_right_neg, ab_add_zero]
      rw [hsub_eq]
      dsimp only [shiftNeg1, y']
      rw [ab_cast_comp]
    have hdb1 : abCast (congrArg S.CLog.obj (by omega : p + 1 - 1 + 1 = p + 1)) ((S.CLog.d (p + 1 - 1)).toFun b1) =
        (S.CLog.obj (p + 1)).zero := by
      unfold b1
      rw [ab_cast_d S.CLog p (p + 1 - 1) (by omega), ab_cast_comp, ab_cast_refl, ab_hom_map_sub, z.closed]
      unfold dw
      rw [ab_cast_d_sq S.CLog (p - 1) p (by omega), ab_sub_self]
    let hzero_coc : Cocycle S.CX (p + 1) := ⟨(S.CX.obj (p + 1)).zero, ab_hom_map_zero (S.CX.d (p + 1))⟩
    have hrel0 := logGysin_any_lift S (p + 1) y' b1 hb1 hzero_coc (by dsimp only [hzero_coc]; rw [ab_hom_map_zero, hdb1])
    exact Quot.sound (cohomRel_symm S.CX (p + 1) hrel0)

/-! ### Part 2: Poincaré–Lefschetz Duality & Five-Lemma -/

private theorem cokerRel_refl {A B : AbGrp} (f : AbHom A B) (y : B.Carrier) : CokerRel f y y :=
  ⟨A.zero, by rw [ab_sub_self, ab_hom_map_zero]⟩

private theorem cokerRel_symm {A B : AbGrp} (f : AbHom A B) {y1 y2 : B.Carrier}
    (h : CokerRel f y1 y2) : CokerRel f y2 y1 := by
  rcases h with ⟨x, hx⟩
  exact ⟨A.neg x, by rw [ab_hom_map_neg, ← hx, ab_neg_sub]⟩

private theorem cokerRel_trans {A B : AbGrp} (f : AbHom A B) {y1 y2 y3 : B.Carrier}
    (h1 : CokerRel f y1 y2) (h2 : CokerRel f y2 y3) : CokerRel f y1 y3 := by
  rcases h1 with ⟨x1, hx1⟩
  rcases h2 with ⟨x2, hx2⟩
  exact ⟨A.add x1 x2, by rw [f.map_add, ← hx1, ← hx2, ab_sub_trans]⟩

private theorem coker_mk_eq_iff {A B : AbGrp} (f : AbHom A B) (y1 y2 : B.Carrier) :
    Quot.mk (CokerRel f) y1 = Quot.mk (CokerRel f) y2 ↔ CokerRel f y1 y2 := by
  constructor
  · intro heq
    let P : CokerQuot f → Prop :=
      Quot.lift (fun z => CokerRel f y1 z) (fun z1 z2 hz =>
        propext ⟨fun h => cokerRel_trans f h hz, fun h => cokerRel_trans f h (cokerRel_symm f hz)⟩)
    have h1 : P (Quot.mk (CokerRel f) y1) := cokerRel_refl f y1
    rw [heq] at h1
    exact h1
  · exact Quot.sound

private theorem poincare_lefschetz_pieces (F : CharZeroField) (D : PoincareLefschetzData F) :
    ∃ (kMap : KerSub D.r_cur.hom → KerSub (kDualMap D.g_prev).hom)
      (cMap : CokerQuot D.r_prev.hom → CokerQuot (kDualMap D.g_cur).hom),
      (∀ x y, kMap x = kMap y → x = y) ∧ (∀ y, ∃ x, kMap x = y) ∧
      (∀ x y, cMap x = cMap y → x = y) ∧ (∀ y, ∃ x, cMap x = y) := by
  let kMap : KerSub D.r_cur.hom → KerSub (kDualMap D.g_prev).hom := fun x =>
    ⟨D.pdX_cur.hom.toFun x.1, by
      rw [← D.adj_cur x.1, x.2, ab_hom_map_zero]⟩
  let cMap : CokerQuot D.r_prev.hom → CokerQuot (kDualMap D.g_cur).hom :=
    Quot.lift (fun y => Quot.mk (CokerRel (kDualMap D.g_cur).hom) (D.pdD_prev.hom.toFun y))
      (fun y1 y2 hy => by
        apply Quot.sound
        rcases hy with ⟨x, hx⟩
        refine ⟨D.pdX_prev.hom.toFun x, ?_⟩
        rw [← D.adj_prev x, ← hx, ab_hom_map_sub])
  refine ⟨kMap, cMap, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    exact D.pdX_cur_bij.1 x.1 y.1 (congrArg Subtype.val hxy)
  · intro ⟨lam, hlam⟩
    rcases D.pdX_cur_bij.2 lam with ⟨x, hx⟩
    have hrx : D.r_cur.hom.toFun x = D.HD_cur.ab.zero := by
      apply D.pdD_cur_bij.1
      rw [D.adj_cur x, hx, hlam, ab_hom_map_zero]
    exact ⟨⟨x, hrx⟩, Subtype.ext hx⟩
  · intro c1 c2 hc
    induction c1 using Quot.ind with | _ y1 =>
    induction c2 using Quot.ind with | _ y2 =>
    have hrel := (coker_mk_eq_iff (kDualMap D.g_cur).hom _ _).1 hc
    rcases hrel with ⟨lam, hlam⟩
    rcases D.pdX_prev_bij.2 lam with ⟨x, hx⟩
    apply Quot.sound
    refine ⟨x, ?_⟩
    apply D.pdD_prev_bij.1
    rw [ab_hom_map_sub, hlam, ← hx, D.adj_prev x]
  · intro cy
    induction cy using Quot.ind with | _ lam =>
    rcases D.pdD_prev_bij.2 lam with ⟨y, hy⟩
    exact ⟨Quot.mk (CokerRel D.r_prev.hom) y, by change Quot.mk _ (D.pdD_prev.hom.toFun y) = _; rw [hy]⟩

private theorem poincare_lefschetz_five_lemma (F : CharZeroField) (D : PoincareLefschetzData F)
    (L : KLin D.HRel (kDual D.HOpen))
    (hsq1 : ∀ y, L.hom.toFun (D.d_rel.hom.toFun y) =
      (kDualMap D.res_open).hom.toFun (D.pdD_prev.hom.toFun y))
    (hsq2 : ∀ x, (kDualMap D.i_open).hom.toFun (L.hom.toFun x) =
      D.pdX_cur.hom.toFun (D.j_rel.hom.toFun x)) :
    IsBij L.hom := by
  constructor
  · intro x1 x2 hL
    let x := abSub D.HRel.ab x1 x2
    have hLx : L.hom.toFun x = (kDual D.HOpen).ab.zero := by
      unfold x; rw [ab_hom_map_sub, hL, ab_sub_self]
    have hjx : D.j_rel.hom.toFun x = D.HX_cur.ab.zero := by
      apply D.pdX_cur_bij.1
      rw [← hsq2 x, hLx, ab_hom_map_zero, ab_hom_map_zero]
    rcases D.rel_ex2.2 x hjx with ⟨y, hy⟩
    have hres_y : (kDualMap D.res_open).hom.toFun (D.pdD_prev.hom.toFun y) = (kDual D.HOpen).ab.zero := by
      rw [← hsq1 y, hy, hLx]
    rcases D.dual_gys_ex1.2 _ hres_y with ⟨lam, hlam⟩
    rcases D.pdX_prev_bij.2 lam with ⟨w, hw⟩
    have hyw : y = D.r_prev.hom.toFun w := by
      apply D.pdD_prev_bij.1
      rw [D.adj_prev w, hw, hlam]
    have hx0 : x = D.HRel.ab.zero := by
      rw [← hy, hyw, D.rel_ex1.1 w]
    exact ab_sub_eq_zero D.HRel.ab x1 x2 hx0
  · intro φ
    have hgi : (kDualMap D.g_prev).hom.toFun ((kDualMap D.i_open).hom.toFun φ) =
        (kDual D.HD_dual_prev).ab.zero :=
      D.dual_gys_ex3.1 φ
    rcases D.pdX_cur_bij.2 ((kDualMap D.i_open).hom.toFun φ) with ⟨u, hu⟩
    have hru : D.r_cur.hom.toFun u = D.HD_cur.ab.zero := by
      apply D.pdD_cur_bij.1
      rw [D.adj_cur u, hu, hgi, ab_hom_map_zero]
    rcases D.rel_ex3.2 u hru with ⟨x1, hx1⟩
    let ψ := abSub (kDual D.HOpen).ab φ (L.hom.toFun x1)
    have hiψ : (kDualMap D.i_open).hom.toFun ψ = (kDual D.HX_dual_cur).ab.zero := by
      unfold ψ
      rw [ab_hom_map_sub, hsq2 x1, hx1, hu, ab_sub_self]
    rcases D.dual_gys_ex2.2 ψ hiψ with ⟨μ, hμ⟩
    rcases D.pdD_prev_bij.2 μ with ⟨y, hy⟩
    refine ⟨D.HRel.ab.add x1 (D.d_rel.hom.toFun y), ?_⟩
    rw [L.hom.map_add, hsq1 y, hy, hμ]
    unfold ψ abSub
    rw [(kDual D.HOpen).ab.add_comm (L.hom.toFun x1), (kDual D.HOpen).ab.add_assoc,
        (kDual D.HOpen).ab.add_left_neg, ab_add_zero]

/-! ### Part 3: Concrete Algebraic de Rham Computation of $\mathbb{A}^1_K$ and $\mathbb{G}_{m,K}$ -/

private theorem field_add_zero (F : CharZeroField) (a : F.K) : F.add a F.zero = a :=
  ab_add_zero (fieldAbGrp F) a

private theorem field_add_right_neg (F : CharZeroField) (a : F.K) : F.add a (F.neg a) = F.zero :=
  ab_add_right_neg (fieldAbGrp F) a

private theorem field_neg_zero (F : CharZeroField) : F.neg F.zero = F.zero :=
  ab_neg_zero (fieldAbGrp F)

private theorem field_neg_neg (F : CharZeroField) (a : F.K) : F.neg (F.neg a) = a :=
  ab_neg_neg (fieldAbGrp F) a

private theorem field_mul_zero (F : CharZeroField) (a : F.K) : F.mul a F.zero = F.zero := by
  have h := F.mul_add a F.zero F.zero
  rw [F.zero_add] at h
  exact (ab_add_left_cancel (fieldAbGrp F) (F.mul a F.zero) _ _ (by
    change F.add (F.mul a F.zero) F.zero = F.add (F.mul a F.zero) (F.mul a F.zero)
    rw [field_add_zero]; exact h)).symm

private theorem field_natCast_eq_rec (F : CharZeroField) (n : Nat) :
    fieldNatCast F n = Nat.rec F.zero (fun _ acc => F.add acc F.one) n := by
  induction n with
  | zero => rfl
  | succ k ih => unfold fieldNatCast; rw [ih]

private theorem field_natCast_ne_zero (F : CharZeroField) (n : Nat) (hn : n ≠ 0) :
    fieldNatCast F n ≠ F.zero := by
  rw [field_natCast_eq_rec]
  exact F.char_zero n hn

private theorem field_mul_eq_zero_right (F : CharZeroField) (a b : F.K)
    (ha : a ≠ F.zero) (hab : F.mul a b = F.zero) : b = F.zero := by
  have h1 := congrArg (F.mul (F.inv a)) hab
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, field_mul_zero] at h1
  exact h1

private theorem field_mul_inv_cancel_left (F : CharZeroField) (a b : F.K) (ha : a ≠ F.zero) :
    F.mul a (F.mul (F.inv a) b) = b := by
  rw [← F.mul_assoc, F.mul_inv_cancel a ha, F.one_mul]

private theorem polyDerivAux_coeff (F : CharZeroField) (p : List F.K) (k n : Nat) :
    listCoeff F (polyDerivAux F k p) n = F.mul (fieldNatCast F (k + n)) (listCoeff F p n) := by
  induction p generalizing k n with
  | nil =>
    dsimp only [polyDerivAux, listCoeff]
    exact (field_mul_zero F _).symm
  | cons a rest ih =>
    cases n with
    | zero =>
      dsimp only [polyDerivAux, listCoeff]
      rfl
    | succ m =>
      dsimp only [polyDerivAux, listCoeff]
      rw [ih (k + 1) m, show k + 1 + m = k + (m + 1) by omega]

private theorem a1_h0_const (F : CharZeroField) (p : List F.K)
    (hp : PolyEq F (polyDeriv F p) []) (n : Nat) :
    listCoeff F p (n + 1) = F.zero := by
  cases p with
  | nil => rfl
  | cons a rest =>
    have h0 : listCoeff F (polyDerivAux F 1 rest) n = F.zero := hp n
    rw [polyDerivAux_coeff] at h0
    exact field_mul_eq_zero_right F (fieldNatCast F (1 + n)) (listCoeff F rest n)
      (field_natCast_ne_zero F (1 + n) (by omega)) h0

private def polyIntegAux (F : CharZeroField) : Nat → List F.K → List F.K
  | _, [] => []
  | k, a :: rest => F.mul (F.inv (fieldNatCast F k)) a :: polyIntegAux F (k + 1) rest

private theorem polyDerivAux_polyIntegAux (F : CharZeroField) (ω : List F.K) (k : Nat) (hk : k ≠ 0) :
    polyDerivAux F k (polyIntegAux F k ω) = ω := by
  induction ω generalizing k with
  | nil => rfl
  | cons a rest ih =>
    dsimp only [polyIntegAux, polyDerivAux]
    rw [field_mul_inv_cancel_left F _ a (field_natCast_ne_zero F k hk), ih (k + 1) (by omega)]

private theorem a1_h1_zero (F : CharZeroField) (ω : List F.K) :
    ∃ p : List F.K, PolyEq F (polyDeriv F p) ω := by
  refine ⟨F.zero :: polyIntegAux F 1 ω, ?_⟩
  intro n
  dsimp only [polyDeriv]
  rw [polyDerivAux_polyIntegAux F ω 1 (by omega)]

private def laurentNegIntegAux (F : CharZeroField) : Nat → List F.K → List F.K
  | _, [] => []
  | m, b :: rest => F.neg (F.mul (F.inv (fieldNatCast F m)) b) :: laurentNegIntegAux F (m + 1) rest

private theorem field_mul_neg (F : CharZeroField) (a b : F.K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply ab_add_left_cancel (fieldAbGrp F) (F.mul a b)
  change F.add (F.mul a b) (F.mul a (F.neg b)) = F.add (F.mul a b) (F.neg (F.mul a b))
  rw [← F.mul_add]
  have h1 : F.add b (F.neg b) = F.zero := ab_add_right_neg (fieldAbGrp F) b
  have h2 : F.add (F.mul a b) (F.neg (F.mul a b)) = F.zero := ab_add_right_neg (fieldAbGrp F) (F.mul a b)
  rw [h1, h2, field_mul_zero]

private theorem laurentNegDerivAux_integ (F : CharZeroField) (bs : List F.K) (m : Nat) (hm : m ≠ 0) :
    laurentNegDerivAux F m (laurentNegIntegAux F m bs) = bs := by
  induction bs generalizing m with
  | nil => rfl
  | cons b rest ih =>
    dsimp only [laurentNegIntegAux, laurentNegDerivAux]
    rw [field_mul_neg, field_neg_neg F,
        field_mul_inv_cancel_left F _ b (field_natCast_ne_zero F m hm), ih (m + 1) (by omega)]

private theorem gm_exact_of_res_zero (F : CharZeroField) (ω : Laurent F)
    (hres : laurentRes0 F ω = F.zero) :
    ∃ f : Laurent F, LaurentEq F (laurentDeriv F f) ω := by
  cases hneg : ω.neg with
  | nil =>
    refine ⟨⟨F.zero :: polyIntegAux F 1 ω.pos, []⟩, ?_, ?_⟩
    · intro n
      dsimp only [laurentDeriv, polyDeriv]
      rw [polyDerivAux_polyIntegAux F ω.pos 1 (by omega)]
    · intro n
      dsimp only [laurentDeriv, laurentNegDerivAux]
      rw [hneg]
      cases n with
      | zero => rfl
      | succ m => rfl
  | cons b0 bs =>
    have hb0 : b0 = F.zero := by
      unfold laurentRes0 at hres
      rw [hneg] at hres
      exact hres
    refine ⟨⟨F.zero :: polyIntegAux F 1 ω.pos, laurentNegIntegAux F 1 bs⟩, ?_, ?_⟩
    · intro n
      dsimp only [laurentDeriv, polyDeriv]
      rw [polyDerivAux_polyIntegAux F ω.pos 1 (by omega)]
    · intro n
      dsimp only [laurentDeriv]
      rw [laurentNegDerivAux_integ F bs 1 (by omega), hneg, hb0]

private theorem gm_h1_nontrivial (F : CharZeroField) :
    ∃ ω : Laurent F, laurentRes0 F ω ≠ F.zero ∧ ¬ ∃ f : Laurent F, LaurentEq F (laurentDeriv F f) ω := by
  refine ⟨⟨[], [F.one]⟩, F.zero_ne_one.symm, ?_⟩
  rintro ⟨f, _, hneg⟩
  have h0 : listCoeff F (laurentDeriv F f).neg 0 = listCoeff F [F.one] 0 := hneg 0
  exact F.zero_ne_one h0

/-! ### Part 4: Concrete $(\mathbb{P}^1_K, \{0, \infty\}, \mathbb{G}_{m,K})$ Witness -/

private theorem p1_rel_h0_triv (F : CharZeroField) (c : Cohom (relCpx (p1ResMap F)) 0) :
    c = cohomZero (relCpx (p1ResMap F)) 0 := by
  induction c using Quot.ind with | _ x =>
  have hcl := congrArg Prod.snd x.closed
  dsimp only [relCpx, p1ResMap, p1Cpx, div2PtsCpx, prodAbGrp, fieldAbGrp, trivAbGrp,
    abCast, abSub, zeroAbHom] at hcl
  let x0 : F.K := x.val.1
  have h1 : F.add x0 (F.neg F.zero) = F.zero := congrArg Prod.fst hcl
  rw [field_neg_zero F, field_add_zero F] at h1
  have hx : x.val = ((relCpx (p1ResMap F)).obj 0).zero := by
    cases x with | mk xv xcl =>
    cases xv with | mk a u =>
    cases u
    exact Prod.ext h1 rfl
  apply Quot.sound
  refine ⟨((relCpx (p1ResMap F)).obj (0 - 1)).zero, ?_⟩
  rw [hx, ab_sub_self, ab_hom_map_zero, ab_cast_zero]

private def p1_log_h0_iso (F : CharZeroField) :
    AbHom (fieldAbGrp F) (cohomAbGrp (p1LogSES F).CLog 0) where
  toFun := fun c => cohomMk (p1LogSES F).CLog 0 c rfl
  map_add := fun _ _ => Quot.sound (cohomRel_refl (p1LogSES F).CLog 0 _)

private theorem p1_log_h0_iso_bij (F : CharZeroField) : IsBij (p1_log_h0_iso F) := by
  constructor
  · intro x y hxy
    have hrel := (cohom_mk_eq_iff (p1LogSES F).CLog 0 _ _).1 hxy
    rcases hrel with ⟨u, hu⟩
    cases u
    have h0 : abSub (fieldAbGrp F) x y = F.zero := hu
    exact ab_sub_eq_zero (fieldAbGrp F) x y h0
  · intro c
    induction c using Quot.ind with | _ x =>
    exact ⟨x.val, Quot.sound (cohomRel_refl (p1LogSES F).CLog 0 x)⟩

private theorem p1_no_surj_h0 (F : CharZeroField) :
    ¬ ∃ f : Cohom (relCpx (p1ResMap F)) 0 → Cohom (p1LogSES F).CLog 0,
        (∀ y, ∃ x, f x = y) := by
  rintro ⟨f, hsurj⟩
  rcases hsurj ((p1_log_h0_iso F).toFun F.zero) with ⟨x0, hx0⟩
  rcases hsurj ((p1_log_h0_iso F).toFun F.one) with ⟨x1, hx1⟩
  have heq : (p1_log_h0_iso F).toFun F.zero = (p1_log_h0_iso F).toFun F.one := by
    rw [← hx0, ← hx1, p1_rel_h0_triv F x0, p1_rel_h0_triv F x1]
  exact F.zero_ne_one ((p1_log_h0_iso_bij F).1 F.zero F.one heq)

private def p1_rel_h2_iso (F : CharZeroField) :
    AbHom (fieldAbGrp F) (cohomAbGrp (relCpx (p1ResMap F)) 2) where
  toFun := fun c => cohomMk (relCpx (p1ResMap F)) 2 (c, ()) rfl
  map_add := fun _ _ => Quot.sound (cohomRel_refl (relCpx (p1ResMap F)) 2 _)

private theorem p1_rel_h2_iso_bij (F : CharZeroField) : IsBij (p1_rel_h2_iso F) := by
  constructor
  · intro x y hxy
    have hrel := (cohom_mk_eq_iff (relCpx (p1ResMap F)) 2 _ _).1 hxy
    rcases hrel with ⟨u, hu⟩
    have h1 := congrArg Prod.fst hu
    have h0 : abSub (fieldAbGrp F) x y = F.zero := h1
    exact ab_sub_eq_zero (fieldAbGrp F) x y h0
  · intro c
    induction c using Quot.ind with | _ x =>
    cases x with | mk xv xcl =>
    cases xv with | mk a u =>
    cases u
    exact ⟨a, Quot.sound (cohomRel_refl (relCpx (p1ResMap F)) 2 _)⟩

private theorem p1_log_h2_triv (F : CharZeroField) (c : Cohom (p1LogSES F).CLog 2) :
    c = cohomZero (p1LogSES F).CLog 2 := by
  induction c using Quot.ind with | _ x =>
  change cohomMk (p1LogSES F).CLog 2 x.val x.closed = cohomZero (p1LogSES F).CLog 2
  rw [cohom_mk_eq_zero_iff]
  refine ⟨(x.val, F.zero), ?_⟩
  exact (ab_add_zero (fieldAbGrp F) x.val).symm

private theorem p1_no_inj_h2 (F : CharZeroField) :
    ¬ ∃ f : Cohom (relCpx (p1ResMap F)) 2 → Cohom (p1LogSES F).CLog 2,
        (∀ x y, f x = f y → x = y) := by
  rintro ⟨f, hinj⟩
  have hfx : f ((p1_rel_h2_iso F).toFun F.zero) = f ((p1_rel_h2_iso F).toFun F.one) := by
    rw [p1_log_h2_triv F (f ((p1_rel_h2_iso F).toFun F.zero)),
        p1_log_h2_triv F (f ((p1_rel_h2_iso F).toFun F.one))]
  exact F.zero_ne_one ((p1_rel_h2_iso_bij F).1 F.zero F.one (hinj _ _ hfx))

private def p1_duality_e0 (F : CharZeroField) :
    AbHom (cohomAbGrp (relCpx (p1ResMap F)) 0) (cohomAbGrp (p1LogSES F).CLog 2) :=
  zeroAbHom _ _

private theorem p1_duality_e0_bij (F : CharZeroField) : IsBij (p1_duality_e0 F) := by
  constructor
  · intro x y _
    rw [p1_rel_h0_triv F x, p1_rel_h0_triv F y]
  · intro y
    exact ⟨cohomZero _ 0, (p1_log_h2_triv F y).symm⟩

private def p1_duality_e2 (F : CharZeroField) :
    AbHom (cohomAbGrp (relCpx (p1ResMap F)) 2) (cohomAbGrp (p1LogSES F).CLog 0) where
  toFun := Quot.lift (fun x => cohomMk (p1LogSES F).CLog 0 x.val.1 rfl)
    (fun x1 x2 hx => by
      rcases hx with ⟨u, hu⟩
      have h1 := congrArg Prod.fst hu
      have heq : x1.val.1 = x2.val.1 := ab_sub_eq_zero (fieldAbGrp F) _ _ h1
      rw [heq])
  map_add := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact Quot.sound (cohomRel_refl (p1LogSES F).CLog 0 _)

private theorem p1_duality_e2_bij (F : CharZeroField) : IsBij (p1_duality_e2 F) := by
  constructor
  · intro c1 c2 h
    induction c1 using Quot.ind with | _ x1 =>
    induction c2 using Quot.ind with | _ x2 =>
    have hrel := (cohom_mk_eq_iff (p1LogSES F).CLog 0 _ _).1 h
    rcases hrel with ⟨u, hu⟩
    cases u
    have heq : x1.val.1 = x2.val.1 := ab_sub_eq_zero (fieldAbGrp F) _ _ hu
    cases x1 with | mk v1 cl1 =>
    cases x2 with | mk v2 cl2 =>
    cases v1 with | mk a1 u1 =>
    cases v2 with | mk a2 u2 =>
    cases u1; cases u2
    dsimp only at heq
    subst heq
    rfl
  · intro c
    induction c using Quot.ind with | _ x =>
    exact ⟨cohomMk (relCpx (p1ResMap F)) 2 (x.val, ()) rfl,
           Quot.sound (cohomRel_refl (p1LogSES F).CLog 0 x)⟩

private def p1_duality_e1 (F : CharZeroField) :
    AbHom (cohomAbGrp (relCpx (p1ResMap F)) 1) (cohomAbGrp (p1LogSES F).CLog 1) where
  toFun := Quot.lift
    (fun x => cohomMk (p1LogSES F).CLog 1
      (abSub (fieldAbGrp F) x.val.2.1 x.val.2.2, abSub (fieldAbGrp F) x.val.2.2 x.val.2.1) (by
      show F.add (abSub (fieldAbGrp F) x.val.2.1 x.val.2.2) (abSub (fieldAbGrp F) x.val.2.2 x.val.2.1) = F.zero
      have h := ab_sub_trans (fieldAbGrp F) x.val.2.1 x.val.2.2 x.val.2.1
      rw [ab_sub_self] at h
      exact h))
    (fun x1 x2 hx => by
      rcases hx with ⟨u, hu⟩
      have h2 := congrArg Prod.snd hu
      dsimp only [relCpx, p1ResMap, p1Cpx, div2PtsCpx, prodAbGrp, fieldAbGrp, trivAbGrp,
        abCast, abSub, zeroAbHom] at h2
      let u0 : F.K := u.1
      have ha : abSub (fieldAbGrp F) x1.val.2.1 x2.val.2.1 = F.add u0 (F.neg F.zero) := congrArg Prod.fst h2
      have hb : abSub (fieldAbGrp F) x1.val.2.2 x2.val.2.2 = F.add u0 (F.neg F.zero) := congrArg Prod.snd h2
      rw [field_neg_zero F, field_add_zero F] at ha hb
      have hdiff : abSub (fieldAbGrp F) x1.val.2.1 x1.val.2.2 = abSub (fieldAbGrp F) x2.val.2.1 x2.val.2.2 := by
        apply ab_sub_eq_zero (fieldAbGrp F)
        rw [ab_sub_swap (fieldAbGrp F), ha, hb]
        exact ab_sub_self (fieldAbGrp F) u0
      have hdiff2 : abSub (fieldAbGrp F) x1.val.2.2 x1.val.2.1 = abSub (fieldAbGrp F) x2.val.2.2 x2.val.2.1 := by
        rw [← ab_neg_sub (fieldAbGrp F) x1.val.2.1 x1.val.2.2, hdiff, ab_neg_sub]
      apply Quot.sound
      refine ⟨F.zero, ?_⟩
      change (abSub (fieldAbGrp F) (abSub (fieldAbGrp F) x1.val.2.1 x1.val.2.2)
                (abSub (fieldAbGrp F) x2.val.2.1 x2.val.2.2),
              abSub (fieldAbGrp F) (abSub (fieldAbGrp F) x1.val.2.2 x1.val.2.1)
                (abSub (fieldAbGrp F) x2.val.2.2 x2.val.2.1)) = (F.zero, F.zero)
      rw [hdiff, hdiff2, ab_sub_self, ab_sub_self]; rfl)
  map_add := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound
    refine ⟨F.zero, ?_⟩
    let a1 : F.K := x.val.2.1; let b1 : F.K := x.val.2.2
    let a2 : F.K := y.val.2.1; let b2 : F.K := y.val.2.2
    have h1 : abSub (fieldAbGrp F) (F.add a1 a2) (F.add b1 b2) =
        F.add (abSub (fieldAbGrp F) a1 b1) (abSub (fieldAbGrp F) a2 b2) :=
      ab_sub_add_eq (fieldAbGrp F) a1 a2 b1 b2
    have h2 : abSub (fieldAbGrp F) (F.add b1 b2) (F.add a1 a2) =
        F.add (abSub (fieldAbGrp F) b1 a1) (abSub (fieldAbGrp F) b2 a2) :=
      ab_sub_add_eq (fieldAbGrp F) b1 b2 a1 a2
    change (abSub (fieldAbGrp F) (abSub (fieldAbGrp F) (F.add a1 a2) (F.add b1 b2))
              (F.add (abSub (fieldAbGrp F) a1 b1) (abSub (fieldAbGrp F) a2 b2)),
            abSub (fieldAbGrp F) (abSub (fieldAbGrp F) (F.add b1 b2) (F.add a1 a2))
              (F.add (abSub (fieldAbGrp F) b1 a1) (abSub (fieldAbGrp F) b2 a2))) = (F.zero, F.zero)
    rw [h1, h2]
    exact Prod.ext (ab_sub_self (fieldAbGrp F) _) (ab_sub_self (fieldAbGrp F) _)

private theorem p1_duality_e1_bij (F : CharZeroField) : IsBij (p1_duality_e1 F) := by
  constructor
  · intro c1 c2 h
    induction c1 using Quot.ind with | _ x1 =>
    induction c2 using Quot.ind with | _ x2 =>
    have hrel := (cohom_mk_eq_iff (p1LogSES F).CLog 1 _ _).1 h
    rcases hrel with ⟨u, hu⟩
    have h1 := congrArg Prod.fst hu
    have hdiff : abSub (fieldAbGrp F) x1.val.2.1 x1.val.2.2 = abSub (fieldAbGrp F) x2.val.2.1 x2.val.2.2 :=
      ab_sub_eq_zero (fieldAbGrp F) _ _ h1
    have hab : abSub (fieldAbGrp F) x1.val.2.1 x2.val.2.1 = abSub (fieldAbGrp F) x1.val.2.2 x2.val.2.2 := by
      apply ab_sub_eq_zero (fieldAbGrp F)
      rw [ab_sub_swap (fieldAbGrp F), hdiff, ab_sub_self]
    apply Quot.sound
    refine ⟨(abSub (fieldAbGrp F) x1.val.2.1 x2.val.2.1, ()), ?_⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · let d1 : F.K := abSub (fieldAbGrp F) x1.val.2.1 x2.val.2.1
        change d1 = F.add d1 (F.neg F.zero)
        rw [field_neg_zero F, field_add_zero F]
      · let d1 : F.K := abSub (fieldAbGrp F) x1.val.2.1 x2.val.2.1
        let d2 : F.K := abSub (fieldAbGrp F) x1.val.2.2 x2.val.2.2
        change d2 = F.add d1 (F.neg F.zero)
        rw [field_neg_zero F, field_add_zero F]
        exact hab.symm
  · intro c
    induction c using Quot.ind with | _ y =>
    let y1 : F.K := y.val.1
    let y2 : F.K := y.val.2
    have hy_sum : F.add y1 y2 = F.zero := y.closed
    have hy2 : y2 = F.neg y1 := by
      apply ab_add_left_cancel (fieldAbGrp F) y1
      change F.add y1 y2 = F.add y1 (F.neg y1)
      rw [hy_sum, field_add_right_neg F]
    refine ⟨cohomMk (relCpx (p1ResMap F)) 1 ((), (y1, F.zero)) rfl, ?_⟩
    apply Quot.sound
    refine ⟨F.zero, ?_⟩
    change (abSub (fieldAbGrp F) (abSub (fieldAbGrp F) y1 (fieldAbGrp F).zero) y1,
            abSub (fieldAbGrp F) (abSub (fieldAbGrp F) (fieldAbGrp F).zero y1) y2) = (F.zero, F.zero)
    rw [ab_sub_zero (fieldAbGrp F), ab_zero_sub (fieldAbGrp F), hy2]
    exact Prod.ext (ab_sub_self (fieldAbGrp F) _) (ab_sub_self (fieldAbGrp F) _)

/-! ### Final Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_132710.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro CX CD r p
    exact ⟨rel_exact_proj_res r p, rel_exact_res_connect r p, rel_exact_connect_proj r p⟩
  · intro S
    refine ⟨logGysinMap S, fun p => ⟨log_exact_gysin_iota S p, log_exact_iota_res S p, log_exact_res_gysin S p⟩⟩
  · intro F D
    exact ⟨poincare_lefschetz_pieces F D, poincare_lefschetz_five_lemma F D⟩
  · intro F
    exact ⟨a1_h0_const F, a1_h1_zero F, fun _ => rfl, gm_exact_of_res_zero F, gm_h1_nontrivial F⟩
  · intro F
    exact ⟨p1_rel_h0_triv F,
           ⟨p1_log_h0_iso F, p1_log_h0_iso_bij F⟩,
           p1_no_surj_h0 F,
           ⟨p1_rel_h2_iso F, p1_rel_h2_iso_bij F⟩,
           p1_log_h2_triv F,
           p1_no_inj_h2 F,
           ⟨p1_duality_e0 F, p1_duality_e1 F, p1_duality_e2 F,
            p1_duality_e0_bij F, p1_duality_e1_bij F, p1_duality_e2_bij F⟩⟩
