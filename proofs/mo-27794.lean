/-
  Proof of MathOverflow 27794: Relative canonical sheaf
  Pure Mathlib.Init, zero Classical.choice (axioms: [propext, Quot.sound]).
-/

import OMAStatements.S_mo_27794
import Mathlib.Init

open OMA.S_mo_27794

/-! ## Section 1: Elementary Module Arithmetic and Quotient Exactness -/

private theorem rmod_add_zero {R : CRing} (M : RMod R) (a : M.Carrier) :
    M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

private theorem rmod_neg_add {R : CRing} (M : RMod R) (a : M.Carrier) :
    M.add (M.neg a) a = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem rmod_neg_zero {R : CRing} (M : RMod R) :
    M.neg M.zero = M.zero := by
  have h := M.add_neg M.zero
  rw [M.zero_add] at h
  exact h

private theorem rmod_smul_zero {R : CRing} (M : RMod R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  have h1 := M.smul_add r M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (fun u => M.add u (M.neg (M.smul r M.zero))) h1
  rw [M.add_neg, M.add_assoc, M.add_neg, rmod_add_zero] at h2
  exact h2.symm

private theorem rmod_neg_add_distrib {R : CRing} (M : RMod R) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  have h : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
    rw [M.add_assoc, M.add_comm b, ← M.add_assoc, ← M.add_assoc a (M.neg a),
        M.add_neg, M.zero_add, M.add_comm (M.neg b), M.add_neg]
  have h2 := congrArg (fun u => M.add (M.neg (M.add a b)) u) h
  rw [← M.add_assoc, rmod_neg_add, M.zero_add, rmod_add_zero] at h2
  exact h2.symm

private theorem rmod_smul_neg {R : CRing} (M : RMod R) (r : R.Carrier) (a : M.Carrier) :
    M.smul r (M.neg a) = M.neg (M.smul r a) := by
  have h : M.add (M.smul r a) (M.smul r (M.neg a)) = M.zero := by
    rw [← M.smul_add, M.add_neg, rmod_smul_zero]
  have h2 := congrArg (fun u => M.add (M.neg (M.smul r a)) u) h
  rw [← M.add_assoc, rmod_neg_add, M.zero_add, rmod_add_zero] at h2
  exact h2

private theorem rmod_neg_neg {R : CRing} (M : RMod R) (a : M.Carrier) :
    M.neg (M.neg a) = a := by
  have h := congrArg (fun u => M.add a u) (rmod_neg_add M (M.neg a))
  rw [← M.add_assoc, M.add_comm a (M.neg (M.neg a)), M.add_assoc, M.add_neg,
      rmod_add_zero, rmod_add_zero] at h
  exact h

private theorem rmod_sub_eq_zero_iff {R : CRing} (M : RMod R) (a b : M.Carrier) :
    M.add a (M.neg b) = M.zero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun u => M.add u b) h
    rw [M.add_assoc, rmod_neg_add, rmod_add_zero, M.zero_add] at h2
    exact h2
  · intro h
    subst h
    exact M.add_neg a

private theorem modHom_map_zero {R : CRing} {M N : RMod R} (f : ModHom M N) :
    f.toFun M.zero = N.zero := by
  have h1 := f.map_add M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (fun u => N.add u (N.neg (f.toFun M.zero))) h1
  rw [N.add_neg, N.add_assoc, N.add_neg, rmod_add_zero] at h2
  exact h2.symm

private theorem modHom_map_neg {R : CRing} {M N : RMod R} (f : ModHom M N) (a : M.Carrier) :
    f.toFun (M.neg a) = N.neg (f.toFun a) := by
  have h1 : N.add (f.toFun a) (f.toFun (M.neg a)) = N.zero := by
    rw [← f.map_add, M.add_neg, modHom_map_zero]
  have h2 := congrArg (fun u => N.add (N.neg (f.toFun a)) u) h1
  rw [← N.add_assoc, rmod_neg_add, N.zero_add, rmod_add_zero] at h2
  exact h2

private theorem modTRel_refl {R : CRing} (M : RMod R) (t : R.Carrier) (x : M.Carrier) :
    modTRel M t x x :=
  ⟨M.zero, by rw [M.add_neg, rmod_smul_zero]⟩

private theorem modTRel_symm {R : CRing} (M : RMod R) (t : R.Carrier) {x y : M.Carrier}
    (h : modTRel M t x y) : modTRel M t y x := by
  rcases h with ⟨z, hz⟩
  refine ⟨M.neg z, ?_⟩
  rw [rmod_smul_neg, ← hz, rmod_neg_add_distrib, rmod_neg_neg, M.add_comm]

private theorem modTRel_trans {R : CRing} (M : RMod R) (t : R.Carrier) {x y z : M.Carrier}
    (h1 : modTRel M t x y) (h2 : modTRel M t y z) : modTRel M t x z := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  refine ⟨M.add u v, ?_⟩
  rw [M.smul_add, ← hu, ← hv, M.add_assoc, ← M.add_assoc (M.neg y) y,
      rmod_neg_add, M.zero_add]

private theorem modTMk_exact {R : CRing} (M : RMod R) (t : R.Carrier) {x y : M.Carrier}
    (h : modTMk M t x = modTMk M t y) : modTRel M t x y := by
  let P : ModModTCarrier M t → Prop :=
    Quot.lift (fun u => modTRel M t x u) (fun u v huv =>
      propext ⟨fun hxu => modTRel_trans M t hxu huv,
               fun hxv => modTRel_trans M t hxv (modTRel_symm M t huv)⟩)
  have hx : P (modTMk M t x) := modTRel_refl M t x
  rw [h] at hx
  exact hx

private theorem cast_sub_add_zero {R : CRing} (K : CoComplex R) (k : Int) :
    cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1))
      (K.obj ((k - 1) + 1)).zero = (K.obj k).zero := by
  have hgen : ∀ (j : Int) (hj : j = k),
      cast (congrArg (fun i => (K.obj i).Carrier) hj) (K.obj j).zero = (K.obj k).zero := by
    intro j hj; subst hj; rfl
  exact hgen _ (Int.sub_add_cancel k 1)

private theorem cast_sub_add_add {R : CRing} (K : CoComplex R) (k : Int)
    (u v : (K.obj ((k - 1) + 1)).Carrier) :
    cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1))
      ((K.obj ((k - 1) + 1)).add u v) =
    (K.obj k).add
      (cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1)) u)
      (cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1)) v) := by
  have hgen : ∀ (j : Int) (hj : j = k) (u v : (K.obj j).Carrier),
      cast (congrArg (fun i => (K.obj i).Carrier) hj) ((K.obj j).add u v) =
      (K.obj k).add
        (cast (congrArg (fun i => (K.obj i).Carrier) hj) u)
        (cast (congrArg (fun i => (K.obj i).Carrier) hj) v) := by
    intro j hj; subst hj; intro u v; rfl
  exact hgen _ (Int.sub_add_cancel k 1) u v

private theorem cast_sub_add_neg {R : CRing} (K : CoComplex R) (k : Int)
    (u : (K.obj ((k - 1) + 1)).Carrier) :
    cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1))
      ((K.obj ((k - 1) + 1)).neg u) =
    (K.obj k).neg
      (cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel k 1)) u) := by
  have hgen : ∀ (j : Int) (hj : j = k) (u : (K.obj j).Carrier),
      cast (congrArg (fun i => (K.obj i).Carrier) hj) ((K.obj j).neg u) =
      (K.obj k).neg (cast (congrArg (fun i => (K.obj i).Carrier) hj) u) := by
    intro j hj; subst hj; intro u; rfl
  exact hgen _ (Int.sub_add_cancel k 1) u

private theorem cohomRel_refl {R : CRing} (K : CoComplex R) (k : Int) (x : Cocycle K k) :
    cohomRel K k x x :=
  ⟨(K.obj (k - 1)).zero, by
    rw [(K.obj k).add_neg, modHom_map_zero, cast_sub_add_zero]⟩

private theorem cohomRel_symm {R : CRing} (K : CoComplex R) (k : Int) {x y : Cocycle K k}
    (h : cohomRel K k x y) : cohomRel K k y x := by
  rcases h with ⟨b, hb⟩
  refine ⟨(K.obj (k - 1)).neg b, ?_⟩
  rw [modHom_map_neg, cast_sub_add_neg, ← hb, rmod_neg_add_distrib, rmod_neg_neg, (K.obj k).add_comm]

private theorem cohomRel_trans {R : CRing} (K : CoComplex R) (k : Int) {x y z : Cocycle K k}
    (h1 : cohomRel K k x y) (h2 : cohomRel K k y z) : cohomRel K k x z := by
  rcases h1 with ⟨b1, hb1⟩
  rcases h2 with ⟨b2, hb2⟩
  refine ⟨(K.obj (k - 1)).add b1 b2, ?_⟩
  rw [(K.d (k - 1)).map_add, cast_sub_add_add, ← hb1, ← hb2,
      (K.obj k).add_assoc, ← (K.obj k).add_assoc ((K.obj k).neg y.1) y.1,
      rmod_neg_add, (K.obj k).zero_add]

private theorem cohomMk_exact {R : CRing} (K : CoComplex R) (k : Int) {x y : Cocycle K k}
    (h : Quot.mk (cohomRel K k) x = Quot.mk (cohomRel K k) y) : cohomRel K k x y := by
  let P : CohomCarrier K k → Prop :=
    Quot.lift (fun u => cohomRel K k x u) (fun u v huv =>
      propext ⟨fun hxu => cohomRel_trans K k hxu huv,
               fun hxv => cohomRel_trans K k hxv (cohomRel_symm K k huv)⟩)
  have hx : P (Quot.mk (cohomRel K k) x) := cohomRel_refl K k x
  rw [h] at hx
  exact hx

private def modIso_symm {R : CRing} {M N : RMod R} (e : ModIso M N) : ModIso N M where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def modIso_trans {R : CRing} {L M N : RMod R}
    (e1 : ModIso L M) (e2 : ModIso M N) : ModIso L N where
  toHom :=
    { toFun := fun x => e2.toHom.toFun (e1.toHom.toFun x)
      map_add := fun x y => by rw [e1.toHom.map_add, e2.toHom.map_add]
      map_smul := fun r x => by rw [e1.toHom.map_smul, e2.toHom.map_smul] }
  invHom :=
    { toFun := fun z => e1.invHom.toFun (e2.invHom.toFun z)
      map_add := fun x y => by rw [e2.invHom.map_add, e1.invHom.map_add]
      map_smul := fun r x => by rw [e2.invHom.map_smul, e1.invHom.map_smul] }
  left_inv x := by dsimp only; rw [e2.left_inv, e1.left_inv]
  right_inv z := by dsimp only; rw [e1.right_inv, e2.right_inv]

/-! ## Section 2: Part 1 — Fundamental Base-Change Short Exact Sequence -/

private theorem part1_alpha_injective {R : CRing} (t : R.Carrier) (K : CoComplex R) (k : Int)
    (htf : ComplexTTorsionFree K t) (hprev : IsZeroMod (K.obj (k - 1)))
    (u1 u2 : (modTMod (cohomMod K k) t).Carrier)
    (h : (baseChangeAlpha K t k).toFun u1 = (baseChangeAlpha K t k).toFun u2) :
    u1 = u2 := by
  refine Quot.inductionOn u1 (fun v1 h => ?_) h
  refine Quot.inductionOn u2 (fun v2 h => ?_) h
  refine Quot.inductionOn v1 (fun x1 h => ?_) h
  refine Quot.inductionOn v2 (fun x2 h => ?_) h
  have hrel := cohomMk_exact (complexModT K t) k h
  rcases hrel with ⟨bbar, hbbar⟩
  have hbbar0 : bbar = ((complexModT K t).obj (k - 1)).zero := by
    refine Quot.inductionOn bbar fun b => ?_
    exact congrArg (modTMk (K.obj (k - 1)) t) (hprev b)
  rw [hbbar0, modHom_map_zero, cast_sub_add_zero] at hbbar
  have hpi_eq : modTMk (K.obj k) t x1.1 = modTMk (K.obj k) t x2.1 :=
    (rmod_sub_eq_zero_iff (modTMod (K.obj k) t) _ _).mp hbbar
  rcases modTMk_exact (K.obj k) t hpi_eq with ⟨z, hz⟩
  have hdz : (K.d k).toFun z = (K.obj (k + 1)).zero := by
    apply htf (k + 1)
    rw [← (K.d k).map_smul, ← hz, (K.d k).map_add, modHom_map_neg, x1.2, x2.2,
        rmod_neg_zero, (K.obj (k + 1)).zero_add]
  apply Quot.sound
  refine ⟨cohomMk K k z hdz, ?_⟩
  change cohomMk K k ((K.obj k).add x1.1 ((K.obj k).neg x2.1)) _ =
         cohomMk K k ((K.obj k).smul t z) _
  apply congrArg (Quot.mk (cohomRel K k))
  exact Subtype.ext hz

private theorem cast_add_sub_cancel_hom {R : CRing} (K : CoComplex R) (k : Int)
    (x : (K.obj k).Carrier) :
    cast (congrArg (fun j => (K.obj j).Carrier) (Int.sub_add_cancel (k + 1) 1))
      ((K.d ((k + 1) - 1)).toFun
        (cast (congrArg (fun j => (K.obj j).Carrier) (Int.add_sub_cancel k 1).symm) x)) =
    (K.d k).toFun x := by
  have hgen : ∀ (j : Int) (hj : j = k) (x : (K.obj k).Carrier),
      cast (congrArg (fun i => (K.obj i).Carrier) (congrArg (· + 1) hj))
        ((K.d j).toFun (cast (congrArg (fun i => (K.obj i).Carrier) hj.symm) x)) =
      (K.d k).toFun x := by
    intro j hj; subst hj; intro x; rfl
  exact hgen ((k + 1) - 1) (Int.add_sub_cancel k 1) x

private theorem part1_delta_total_unique {R : CRing} (t : R.Carrier) (K : CoComplex R) (k : Int)
    (htf : ComplexTTorsionFree K t) (hprev : IsZeroMod (K.obj (k - 1)))
    (c : (cohomMod (complexModT K t) k).Carrier) :
    ∃ w, deltaRel K t k c w ∧ IsTTorsion (cohomMod K (k + 1)) t w ∧
      ∀ w', deltaRel K t k c w' → w' = w := by
  refine Quot.inductionOn c fun xc => ?_
  rcases xc with ⟨xbar, hxbar⟩
  refine Quot.inductionOn xbar (fun x hxbar => ?_) hxbar
  have hdx_mod : modTMk (K.obj (k + 1)) t ((K.d k).toFun x) =
                 modTMk (K.obj (k + 1)) t (K.obj (k + 1)).zero := hxbar
  rcases modTMk_exact (K.obj (k + 1)) t hdx_mod with ⟨y, hy0⟩
  rw [rmod_neg_zero, rmod_add_zero] at hy0
  have hdy : (K.d (k + 1)).toFun y = (K.obj (k + 1 + 1)).zero := by
    apply htf (k + 1 + 1)
    rw [← (K.d (k + 1)).map_smul, ← hy0, K.d_comp_d]
  refine ⟨cohomMk K (k + 1) y hdy, ?_, ?_, ?_⟩
  · exact ⟨x, y, hxbar, hdy, hy0, rfl, rfl⟩
  · change cohomMk K (k + 1) ((K.obj (k + 1)).smul t y) _ = (cohomMod K (k + 1)).zero
    apply Quot.sound
    refine ⟨cast (congrArg (fun j => (K.obj j).Carrier) (Int.add_sub_cancel k 1).symm) x, ?_⟩
    dsimp only
    rw [rmod_neg_zero, rmod_add_zero, cast_add_sub_cancel_hom, hy0]
  · intro w' hw'
    rcases hw' with ⟨x', y', hx', hy', hdx', hc', hw'eq⟩
    have hrel := cohomMk_exact (complexModT K t) k hc'
    rcases hrel with ⟨bbar, hbbar⟩
    have hbbar0 : bbar = ((complexModT K t).obj (k - 1)).zero := by
      refine Quot.inductionOn bbar fun b => ?_
      exact congrArg (modTMk (K.obj (k - 1)) t) (hprev b)
    rw [hbbar0, modHom_map_zero, cast_sub_add_zero] at hbbar
    have hpi_eq : modTMk (K.obj k) t x' = modTMk (K.obj k) t x :=
      (rmod_sub_eq_zero_iff (modTMod (K.obj k) t) _ _).mp hbbar
    rcases modTMk_exact (K.obj k) t hpi_eq with ⟨z, hz⟩
    have hty_diff : (K.obj (k + 1)).smul t
        ((K.obj (k + 1)).add ((K.obj (k + 1)).add y' ((K.obj (k + 1)).neg y))
          ((K.obj (k + 1)).neg ((K.d k).toFun z))) = (K.obj (k + 1)).zero := by
      rw [(K.obj (k + 1)).smul_add, (K.obj (k + 1)).smul_add, rmod_smul_neg, rmod_smul_neg,
          ← hdx', ← hy0, ← (K.d k).map_smul, ← hz, (K.d k).map_add, modHom_map_neg,
          (K.obj (k + 1)).add_neg]
    have hy_diff0 := htf (k + 1) _ hty_diff
    have hy_eq : (K.obj (k + 1)).add y' ((K.obj (k + 1)).neg y) = (K.d k).toFun z :=
      (rmod_sub_eq_zero_iff (K.obj (k + 1)) _ _).mp hy_diff0
    rw [← hw'eq]
    apply Quot.sound
    refine ⟨cast (congrArg (fun j => (K.obj j).Carrier) (Int.add_sub_cancel k 1).symm) z, ?_⟩
    dsimp only
    rw [cast_add_sub_cancel_hom, hy_eq]

private theorem part1_exact_middle {R : CRing} (t : R.Carrier) (K : CoComplex R) (k : Int)
    (c : (cohomMod (complexModT K t) k).Carrier) :
    deltaRel K t k c (cohomMod K (k + 1)).zero ↔
    ∃ u, (baseChangeAlpha K t k).toFun u = c := by
  constructor
  · intro hdel
    rcases hdel with ⟨x, y, hx, hy, hdx, hc, hy0⟩
    have hrel := cohomMk_exact K (k + 1) hy0
    rcases hrel with ⟨b, hb⟩
    dsimp only at hb
    rw [rmod_neg_zero, rmod_add_zero] at hb
    let z : (K.obj k).Carrier :=
      cast (congrArg (fun j => (K.obj j).Carrier) (Int.add_sub_cancel k 1)) b
    have hdz : (K.d k).toFun z = y := by
      have hcast_eq :
          cast (congrArg (fun j => (K.obj j).Carrier) (Int.add_sub_cancel k 1).symm) z = b := by
        dsimp only [z]
        have hgen : ∀ (j : Int) (hj : j = k) (u : (K.obj j).Carrier),
            cast (congrArg (fun i => (K.obj i).Carrier) hj.symm)
              (cast (congrArg (fun i => (K.obj i).Carrier) hj) u) = u := by
          intro j hj; subst hj; intro u; rfl
        exact hgen _ (Int.add_sub_cancel k 1) b
      have h1 := cast_add_sub_cancel_hom K k z
      rw [hcast_eq] at h1
      exact h1.symm.trans hb.symm
    let x' := (K.obj k).add x ((K.obj k).neg ((K.obj k).smul t z))
    have hdx' : (K.d k).toFun x' = (K.obj (k + 1)).zero := by
      dsimp only [x']
      rw [(K.d k).map_add, modHom_map_neg, (K.d k).map_smul, hdz, hdx, (K.obj (k + 1)).add_neg]
    refine ⟨modTMk (cohomMod K k) t (cohomMk K k x' hdx'), ?_⟩
    rw [← hc]
    change cohomMk (complexModT K t) k (modTMk (K.obj k) t x') _ =
           cohomMk (complexModT K t) k (modTMk (K.obj k) t x) hx
    apply congrArg (Quot.mk (cohomRel (complexModT K t) k))
    apply Subtype.ext
    apply Quot.sound
    refine ⟨(K.obj k).neg z, ?_⟩
    dsimp only [x']
    rw [rmod_smul_neg, (K.obj k).add_comm x, (K.obj k).add_assoc, (K.obj k).add_neg,
        rmod_add_zero]
  · rintro ⟨u, hu⟩
    refine Quot.inductionOn u (fun v hu => ?_) hu
    refine Quot.inductionOn v (fun x hu => ?_) hu
    have h0 : (K.d (k + 1)).toFun (K.obj (k + 1)).zero = (K.obj (k + 1 + 1)).zero :=
      modHom_map_zero (K.d (k + 1))
    refine ⟨x.1, (K.obj (k + 1)).zero, congrArg (modTMk (K.obj (k + 1)) t) x.2, h0, ?_, hu, rfl⟩
    rw [x.2, rmod_smul_zero]

private theorem part1_delta_surjective {R : CRing} (t : R.Carrier) (K : CoComplex R) (k : Int)
    (w : (cohomMod K (k + 1)).Carrier)
    (htor : IsTTorsion (cohomMod K (k + 1)) t w) :
    ∃ c, deltaRel K t k c w := by
  refine Quot.inductionOn w (fun y htor => ?_) htor
  have hrel := cohomMk_exact K (k + 1) htor
  rcases hrel with ⟨b, hb⟩
  dsimp only at hb
  rw [rmod_neg_zero, rmod_add_zero] at hb
  let x : (K.obj k).Carrier :=
    cast (congrArg (fun j => (K.obj j).Carrier) (Int.add_sub_cancel k 1)) b
  have hdx : (K.d k).toFun x = (K.obj (k + 1)).smul t y.1 := by
    have hcast_eq :
        cast (congrArg (fun j => (K.obj j).Carrier) (Int.add_sub_cancel k 1).symm) x = b := by
      dsimp only [x]
      have hgen : ∀ (j : Int) (hj : j = k) (u : (K.obj j).Carrier),
          cast (congrArg (fun i => (K.obj i).Carrier) hj.symm)
            (cast (congrArg (fun i => (K.obj i).Carrier) hj) u) = u := by
        intro j hj; subst hj; intro u; rfl
      exact hgen _ (Int.add_sub_cancel k 1) b
    have h1 := cast_add_sub_cancel_hom K k x
    rw [hcast_eq] at h1
    exact h1.symm.trans hb.symm
  have hxbar : (modTMap (K.d k) t).toFun (modTMk (K.obj k) t x) =
               (modTMod (K.obj (k + 1)) t).zero := by
    change modTMk (K.obj (k + 1)) t ((K.d k).toFun x) =
           modTMk (K.obj (k + 1)) t (K.obj (k + 1)).zero
    apply Quot.sound
    refine ⟨y.1, ?_⟩
    rw [rmod_neg_zero, rmod_add_zero, hdx]
  exact ⟨cohomMk (complexModT K t) k (modTMk (K.obj k) t x) hxbar,
         ⟨x, y.1, hxbar, y.2, hdx, rfl, rfl⟩⟩

private theorem part1_all {R : CRing} (t : R.Carrier) (K : CoComplex R) (k : Int)
    (htf : ComplexTTorsionFree K t) (hprev : IsZeroMod (K.obj (k - 1))) :
    (∀ u1 u2, (baseChangeAlpha K t k).toFun u1 = (baseChangeAlpha K t k).toFun u2 → u1 = u2) ∧
    (∀ c, ∃ w, deltaRel K t k c w ∧ IsTTorsion (cohomMod K (k + 1)) t w ∧
      ∀ w', deltaRel K t k c w' → w' = w) ∧
    (∀ c, deltaRel K t k c (cohomMod K (k + 1)).zero ↔
      ∃ u, (baseChangeAlpha K t k).toFun u = c) ∧
    (∀ w, IsTTorsion (cohomMod K (k + 1)) t w → ∃ c, deltaRel K t k c w) ∧
    ((∀ c, ∃ u, (baseChangeAlpha K t k).toFun u = c) ↔
      (∀ w, IsTTorsion (cohomMod K (k + 1)) t w → w = (cohomMod K (k + 1)).zero)) := by
  have hinj := part1_alpha_injective t K k htf hprev
  have htot := part1_delta_total_unique t K k htf hprev
  have hmid := part1_exact_middle t K k
  have hsurj := part1_delta_surjective t K k
  refine ⟨hinj, htot, hmid, hsurj, ?_⟩
  constructor
  · intro halpha w htor
    rcases hsurj w htor with ⟨c, hcw⟩
    rcases htot c with ⟨w0, hcw0, _, huniq⟩
    have h0 : deltaRel K t k c (cohomMod K (k + 1)).zero := (hmid c).mpr (halpha c)
    exact (huniq w hcw).trans (huniq _ h0).symm
  · intro hnotor c
    rcases htot c with ⟨w, hcw, htor, _⟩
    have hw0 := hnotor w htor
    rw [hw0] at hcw
    exact (hmid c).mp hcw

/-! ## Section 3: Part 2 — Affirmative Regimes (CM Fibers, Finite-Free G, Trivial-Product Non-CM) -/

private theorem cast_powMod_eval {R : CRing} (K : CoComplex R) (r : Nat) (k : Int)
    (u : ((complexPow K r).obj ((k - 1) + 1)).Carrier) (i : Fin r) :
    (cast (congrArg (fun p => ((complexPow K r).obj p).Carrier) (Int.sub_add_cancel k 1)) u) i =
    cast (congrArg (fun p => (K.obj p).Carrier) (Int.sub_add_cancel k 1)) (u i) := by
  have hgen : ∀ (m : Int) (hm : m = k) (u : ((complexPow K r).obj m).Carrier),
      (cast (congrArg (fun p => ((complexPow K r).obj p).Carrier) hm) u) i =
      cast (congrArg (fun p => (K.obj p).Carrier) hm) (u i) := by
    intro m hm; subst hm; intro u; rfl
  exact hgen _ (Int.sub_add_cancel k 1) u

private def powCohomInvFun {R : CRing} (K : CoComplex R) (k : Int) :
    ∀ (r : Nat), (Fin r → CohomCarrier K k) → CohomCarrier (complexPow K r) k
  | 0, _ =>
    cohomMk (complexPow K 0) k Fin.elim0 (funext fun i => Fin.elim0 i)
  | r + 1, f =>
    Quot.lift
      (fun x0 =>
        Quot.lift
          (fun xt =>
            cohomMk (complexPow K (r + 1)) k (Fin.cases x0.1 xt.1)
              (funext fun i => Fin.cases x0.2 (fun j => congrFun xt.2 j) i))
          (fun xt1 xt2 hxt => by
            rcases hxt with ⟨bt, hbt⟩
            apply Quot.sound
            refine ⟨Fin.cases (K.obj (k - 1)).zero bt, funext fun i => ?_⟩
            refine Eq.trans ?_ (cast_powMod_eval K (r + 1) k _ i).symm
            refine Fin.cases ?_ ?_ i
            · change (K.obj k).add x0.1 ((K.obj k).neg x0.1) =
                     cast _ ((K.d (k - 1)).toFun (K.obj (k - 1)).zero)
              rw [(K.obj k).add_neg, modHom_map_zero, cast_sub_add_zero]
            · intro j
              exact (congrFun hbt j).trans (cast_powMod_eval K r k _ j))
          (powCohomInvFun K k r (fun j => f j.succ)))
      (fun x1 x2 hx => by
        rcases hx with ⟨b0, hb0⟩
        refine Quot.inductionOn (powCohomInvFun K k r (fun j => f j.succ)) fun xt => ?_
        apply Quot.sound
        refine ⟨Fin.cases b0 (fun _ => (K.obj (k - 1)).zero), funext fun i => ?_⟩
        refine Eq.trans ?_ (cast_powMod_eval K (r + 1) k _ i).symm
        refine Fin.cases ?_ ?_ i
        · exact hb0
        · intro j
          change (K.obj k).add (xt.1 j) ((K.obj k).neg (xt.1 j)) =
                 cast _ ((K.d (k - 1)).toFun (K.obj (k - 1)).zero)
          rw [(K.obj k).add_neg, modHom_map_zero, cast_sub_add_zero])
      (f 0)

private def powCohomToFun {R : CRing} (K : CoComplex R) (k : Int) (r : Nat) :
    CohomCarrier (complexPow K r) k → (Fin r → CohomCarrier K k) :=
  Quot.lift
    (fun x i => cohomMk K k (x.1 i) (congrFun x.2 i))
    (fun x1 x2 hx => funext fun i => by
      rcases hx with ⟨b, hb⟩
      apply Quot.sound
      exact ⟨b i, (congrFun hb i).trans (cast_powMod_eval K r k _ i)⟩)

private theorem powCohom_left_inv {R : CRing} (K : CoComplex R) (k : Int) :
    ∀ (r : Nat) (x : CohomCarrier (complexPow K r) k),
      powCohomInvFun K k r (powCohomToFun K k r x) = x
  | 0, x => Quot.inductionOn x fun c => by
      apply congrArg (Quot.mk (cohomRel (complexPow K 0) k))
      apply Subtype.ext
      exact funext fun i => Fin.elim0 i
  | r + 1, x => Quot.inductionOn x fun c => by
      let ctail : Cocycle (complexPow K r) k :=
        ⟨fun j => c.1 j.succ, funext fun j => congrFun c.2 j.succ⟩
      have iht := powCohom_left_inv K k r (Quot.mk (cohomRel (complexPow K r) k) ctail)
      dsimp only [powCohomInvFun, powCohomToFun]
      change Quot.lift _ _ (powCohomInvFun K k r (powCohomToFun K k r (Quot.mk (cohomRel (complexPow K r) k) ctail))) = _
      rw [iht]
      apply congrArg (Quot.mk (cohomRel (complexPow K (r + 1)) k))
      apply Subtype.ext
      funext i
      refine Fin.cases rfl (fun _ => rfl) i

private theorem powCohom_right_inv {R : CRing} (K : CoComplex R) (k : Int) :
    ∀ (r : Nat) (f : Fin r → CohomCarrier K k),
      powCohomToFun K k r (powCohomInvFun K k r f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | r + 1, f => by
      have iht := powCohom_right_inv K k r (fun j => f j.succ)
      dsimp only [powCohomInvFun]
      generalize h0 : f 0 = q0
      refine Quot.inductionOn q0 (fun x0 h0 => ?_) h0
      dsimp only
      generalize hq : powCohomInvFun K k r (fun j => f j.succ) = q at iht ⊢
      refine Quot.inductionOn q (fun xt iht => ?_) iht
      funext i
      refine Fin.cases ?_ ?_ i
      · exact h0.symm
      · intro j
        exact congrFun iht j

private def part2_pow_iso {R : CRing} (K : CoComplex R) (r : Nat) (k : Int) :
    ModIso (cohomMod (complexPow K r) k) (powMod (cohomMod K k) r) :=
  let toH : ModHom (cohomMod (complexPow K r) k) (powMod (cohomMod K k) r) :=
    { toFun := powCohomToFun K k r
      map_add := fun a b => Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
        funext fun _ => rfl
      map_smul := fun s a => Quot.inductionOn a fun x => funext fun _ => rfl }
  have hleft := powCohom_left_inv K k r
  have hright := powCohom_right_inv K k r
  { toHom := toH
    invHom :=
      { toFun := powCohomInvFun K k r
        map_add := fun f g => by
          have hm := toH.map_add (powCohomInvFun K k r f) (powCohomInvFun K k r g)
          change powCohomToFun K k r ((cohomMod (complexPow K r) k).add
                   (powCohomInvFun K k r f) (powCohomInvFun K k r g)) =
                 (powMod (cohomMod K k) r).add
                   (powCohomToFun K k r (powCohomInvFun K k r f))
                   (powCohomToFun K k r (powCohomInvFun K k r g)) at hm
          rw [hright f, hright g] at hm
          exact (congrArg (powCohomInvFun K k r) hm).symm.trans (hleft _)
        map_smul := fun s f => by
          have hm := toH.map_smul s (powCohomInvFun K k r f)
          change powCohomToFun K k r ((cohomMod (complexPow K r) k).smul s (powCohomInvFun K k r f)) =
                 (powMod (cohomMod K k) r).smul s (powCohomToFun K k r (powCohomInvFun K k r f)) at hm
          rw [hright f] at hm
          exact (congrArg (powCohomInvFun K k r) hm).symm.trans (hleft _) }
    left_inv := hleft
    right_inv := hright }

/-! ## Section 4: Polynomial Arithmetic on Z[t] (Reducedness, t-Shift, Mod-t Quotient) -/

private theorem zpoly_mul_var_coeff (p : zpolyRing.Carrier) (k : Nat) :
    (zpolyRing.mul zpolyVar p).1 k = if k == 0 then 0 else p.1 (k - 1) := by
  change zpolyMulFn (fun i => if i == 1 then (1 : Int) else 0) p.1 k = _
  dsimp only [zpolyMulFn]
  have hsum : ∀ m : Nat,
      sumNatInt (fun i => (if (i == 1) = true then (1 : Int) else 0) * p.1 (k - i)) m =
      if 1 ≤ m then p.1 (k - 1) else 0 := by
    intro m
    induction m with
    | zero =>
      dsimp only [sumNatInt]
      have h0 : (0 == 1) = false := rfl
      have hle : ¬ (1 ≤ 0) := by omega
      simp only [h0, hle, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
    | succ m' ih =>
      dsimp only [sumNatInt]
      rw [ih]
      cases m' with
      | zero =>
        have h1 : (1 == 1) = true := rfl
        have h01 : ¬ (1 ≤ 0) := by omega
        have h11 : 1 ≤ 0 + 1 := by omega
        simp only [h1, h01, h11, ↓reduceIte, Int.one_mul, Int.zero_add]
      | succ m'' =>
        have hne : (m'' + 2 == 1) = false := beq_false_of_ne (by omega)
        have h1 : 1 ≤ m'' + 1 := by omega
        have h2 : 1 ≤ m'' + 2 := by omega
        simp only [hne, h1, h2, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.add_zero]
  rw [hsum k]
  cases k with
  | zero => rfl
  | succ k' =>
    have h1 : 1 ≤ k' + 1 := by omega
    have h0 : (k' + 1 == 0) = false := rfl
    simp only [h1, h0, Bool.false_eq_true, ↓reduceIte]

private theorem zpoly_t_torsion_free : IsTTorsionFree (selfMod zpolyRing) zpolyVar := by
  intro p hp
  apply Subtype.ext
  funext k
  have hk : (zpolyRing.mul zpolyVar p).1 (k + 1) = 0 := congrArg (fun f : ZPoly => f.1 (k + 1)) hp
  rw [zpoly_mul_var_coeff p (k + 1)] at hk
  have h0 : (k + 1 == 0) = false := rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hk
  exact hk

private theorem zpoly_is_reduced : IsReduced zpolyRing := by
  intro p hp
  have hcoeff : ∀ k : Nat, p.1 k = 0 := by
    intro k
    suffices hstrong : ∀ m : Nat, m ≤ k → p.1 m = 0 from hstrong k (Nat.le_refl k)
    induction k with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      have h0 := congrArg (fun f : ZPoly => f.1 0) hp
      change p.1 0 * p.1 0 = 0 at h0
      rcases Int.mul_eq_zero.mp h0 with h | h <;> exact h
    | succ k' ih =>
      intro m hm
      by_cases hmk : m ≤ k'
      · exact ih m hmk
      · have hmeq : m = k' + 1 := by omega
        subst hmeq
        have h2 := congrArg (fun f : ZPoly => f.1 (2 * (k' + 1))) hp
        change zpolyMulFn p.1 p.1 (2 * (k' + 1)) = 0 at h2
        dsimp only [zpolyMulFn] at h2
        have heval : ∀ t : Nat, t ≤ 2 * (k' + 1) →
            sumNatInt (fun i => p.1 i * p.1 (2 * (k' + 1) - i)) t =
            if k' + 1 ≤ t then p.1 (k' + 1) * p.1 (k' + 1) else 0 := by
          intro t ht
          induction t with
          | zero =>
            dsimp only [sumNatInt]
            have hlt : ¬ (k' + 1 ≤ 0) := by omega
            rw [if_neg hlt, ih 0 (Nat.zero_le k'), Int.zero_mul]
          | succ t' iht =>
            dsimp only [sumNatInt]
            rw [iht (Nat.le_of_succ_le ht)]
            by_cases hlt1 : t' + 1 ≤ k'
            · have hn1 : ¬ (k' + 1 ≤ t') := by omega
              have hn2 : ¬ (k' + 1 ≤ t' + 1) := by omega
              rw [if_neg hn1, if_neg hn2, ih (t' + 1) hlt1, Int.zero_mul, Int.add_zero]
            · by_cases heq1 : t' + 1 = k' + 1
              · have hn1 : ¬ (k' + 1 ≤ t') := by omega
                have hy2 : k' + 1 ≤ t' + 1 := by omega
                rw [if_neg hn1, if_pos hy2, Int.zero_add, heq1]
                have hsub : 2 * (k' + 1) - (k' + 1) = k' + 1 := by omega
                rw [hsub]
              · have hy1 : k' + 1 ≤ t' := by omega
                have hy2 : k' + 1 ≤ t' + 1 := by omega
                have hrem : 2 * (k' + 1) - (t' + 1) ≤ k' := by omega
                rw [if_pos hy1, if_pos hy2, ih _ hrem, Int.mul_zero, Int.add_zero]
        rw [heval (2 * (k' + 1)) (Nat.le_refl _)] at h2
        have hy : k' + 1 ≤ 2 * (k' + 1) := by omega
        rw [if_pos hy] at h2
        rcases Int.mul_eq_zero.mp h2 with h | h <;> exact h
  exact Subtype.ext (funext hcoeff)

private def zpolyConst (a : Int) : zpolyRing.Carrier :=
  ⟨fun k => if k == 0 then a else 0, ⟨1, fun k hk => by
    have hne : (k == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]⟩⟩

private def zpolyShiftDown (p : zpolyRing.Carrier) : zpolyRing.Carrier :=
  ⟨fun k => p.1 (k + 1), by
    rcases p.2 with ⟨N, hN⟩
    exact ⟨N, fun k hk => hN (k + 1) (Nat.le_succ_of_le hk)⟩⟩

private theorem zpoly_sub_const_eq_var_mul (p : zpolyRing.Carrier) :
    zpolyRing.add p (zpolyRing.neg (zpolyConst (p.1 0))) =
    zpolyRing.mul zpolyVar (zpolyShiftDown p) := by
  apply Subtype.ext
  funext k
  rw [zpoly_mul_var_coeff]
  cases k with
  | zero =>
    change p.1 0 + -(if (0 == 0) = true then p.1 0 else 0) = _
    have h0 : (0 == 0) = true := rfl
    simp only [h0, ↓reduceIte, Int.add_right_neg]
  | succ k' =>
    change p.1 (k' + 1) + -(if (k' + 1 == 0) = true then p.1 0 else 0) = _
    have h0 : (k' + 1 == 0) = false := rfl
    simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    change p.1 (k' + 1) + 0 = p.1 (k' + 1)
    exact Int.add_zero _

private theorem zpoly_const_sub_self (p : zpolyRing.Carrier) :
    zpolyRing.add (zpolyConst (p.1 0)) (zpolyRing.neg p) =
    (selfMod zpolyRing).smul zpolyVar ((selfMod zpolyRing).neg (zpolyShiftDown p)) := by
  have h1 : (selfMod zpolyRing).smul zpolyVar ((selfMod zpolyRing).neg (zpolyShiftDown p)) =
      zpolyRing.neg (zpolyRing.mul zpolyVar (zpolyShiftDown p)) :=
    rmod_smul_neg (selfMod zpolyRing) zpolyVar (zpolyShiftDown p)
  have h2 : zpolyRing.neg (zpolyRing.mul zpolyVar (zpolyShiftDown p)) =
      zpolyRing.neg (zpolyRing.add p (zpolyRing.neg (zpolyConst (p.1 0)))) :=
    congrArg zpolyRing.neg (zpoly_sub_const_eq_var_mul p).symm
  have h3 : zpolyRing.neg (zpolyRing.add p (zpolyRing.neg (zpolyConst (p.1 0)))) =
      zpolyRing.add (zpolyRing.neg p) (zpolyRing.neg (zpolyRing.neg (zpolyConst (p.1 0)))) :=
    rmod_neg_add_distrib (selfMod zpolyRing) p (zpolyRing.neg (zpolyConst (p.1 0)))
  have h4 : zpolyRing.add (zpolyRing.neg p) (zpolyRing.neg (zpolyRing.neg (zpolyConst (p.1 0)))) =
      zpolyRing.add (zpolyRing.neg p) (zpolyConst (p.1 0)) :=
    congrArg (zpolyRing.add (zpolyRing.neg p)) (rmod_neg_neg (selfMod zpolyRing) (zpolyConst (p.1 0)))
  have h5 : zpolyRing.add (zpolyRing.neg p) (zpolyConst (p.1 0)) =
      zpolyRing.add (zpolyConst (p.1 0)) (zpolyRing.neg p) :=
    zpolyRing.add_comm (zpolyRing.neg p) (zpolyConst (p.1 0))
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).symm

private def zpolyModTEvalIsoClean : ModIso (modTMod (selfMod zpolyRing) zpolyVar) zEval0Mod where
  toHom :=
    { toFun := Quot.lift (fun p => p.1 0) (fun p1 p2 hp => by
        rcases hp with ⟨q, hq⟩
        have h0 : p1.1 0 + -p2.1 0 = (zpolyRing.mul zpolyVar q).1 0 :=
          congrArg (fun f : ZPoly => f.1 0) hq
        rw [zpoly_mul_var_coeff q 0] at h0
        change p1.1 0 + -p2.1 0 = 0 at h0
        let a : Int := p1.1 0
        let b : Int := p2.1 0
        change a + -b = 0 at h0
        change a = b
        omega)
      map_add := fun a b => Quot.inductionOn a fun p => Quot.inductionOn b fun q => rfl
      map_smul := fun r a => Quot.inductionOn a fun p => rfl }
  invHom :=
    { toFun := fun (a : Int) => modTMk (selfMod zpolyRing) zpolyVar (zpolyConst a)
      map_add := fun (a b : Int) => by
        apply congrArg (modTMk (selfMod zpolyRing) zpolyVar)
        apply Subtype.ext; funext k
        cases k with
        | zero => rfl
        | succ k' =>
          change (if (k' + 1 == 0) = true then a + b else 0) =
                 (if (k' + 1 == 0) = true then a else 0) + (if (k' + 1 == 0) = true then b else 0)
          have h0 : (k' + 1 == 0) = false := rfl
          simp only [h0, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      map_smul := fun r (a : Int) => by
        apply Quot.sound
        exact ⟨(selfMod zpolyRing).neg (zpolyShiftDown (zpolyRing.mul r (zpolyConst a))),
               zpoly_const_sub_self (zpolyRing.mul r (zpolyConst a))⟩ }
  left_inv a := Quot.inductionOn a fun p => by
    apply Quot.sound
    exact ⟨(selfMod zpolyRing).neg (zpolyShiftDown p), zpoly_const_sub_self p⟩
  right_inv _ := rfl

private theorem z_not_iso_z_prod_z :
    ¬ Nonempty (ModIso zEval0Mod (prodMod zEval0Mod zEval0Mod)) := by
  rintro ⟨e⟩
  let f : Int × Int → Int := e.invHom.toFun
  let g : Int → Int × Int := e.toHom.toFun
  let a : Int := f (1, 0)
  let b : Int := f (0, 1)
  have hadd : ∀ x y : Int × Int, f (x.1 + y.1, x.2 + y.2) = f x + f y := e.invHom.map_add
  have h0 : f (0, 0) = 0 := modHom_map_zero e.invHom
  have hsmul_const : ∀ (m : Int) (p : Int × Int), f (m * p.1, m * p.2) = m * f p := by
    intro m p
    exact e.invHom.map_smul (zpolyConst m) p
  have hlin : ∀ (m k : Int), f (m, k) = m * a + k * b := by
    intro m k
    have hsplit : (m, k) = (m * 1 + k * 0, m * 0 + k * 1) := by
      apply Prod.ext <;> omega
    rw [hsplit, hadd (m * 1, m * 0) (k * 0, k * 1),
        hsmul_const m (1, 0), hsmul_const k (0, 1)]
  have hker : f (b, -a) = f (0, 0) := by
    rw [hlin b (-a), h0]
    have hmul : b * a + (-a) * b = 0 := by
      rw [Int.neg_mul, Int.mul_comm a b, Int.add_right_neg]
    exact hmul
  have hinj : (b, -a) = (0, 0) := by
    have h1 : g (f (b, -a)) = g (f (0, 0)) := congrArg g hker
    have hr1 : g (f (b, -a)) = (b, -a) := e.right_inv (b, -a)
    have hr0 : g (f ((0 : Int), (0 : Int))) = ((0 : Int), (0 : Int)) := e.right_inv ((0 : Int), (0 : Int))
    rw [hr1, hr0] at h1
    exact h1
  have hb0 : b = 0 := congrArg Prod.fst hinj
  have ha0 : a = 0 := by
    have h := congrArg Prod.snd hinj
    dsimp only at h
    omega
  have h1 : f (g 1) = 1 := e.left_inv (1 : Int)
  have hpair : g 1 = ((g 1).1, (g 1).2) := rfl
  have hfmk : f (g 1) = 0 := by
    rw [hpair, hlin (g 1).1 (g 1).2, ha0, hb0, Int.mul_zero, Int.mul_zero, Int.add_zero]
  rw [hfmk] at h1
  omega

/-! ## Section 5: Concrete Computations for prodNonCmComplex, nonCmComplex, and cmComplex -/

private theorem prodNonCm_tf (n : Nat) :
    ComplexTTorsionFree (prodNonCmComplex n) zpolyVar := by
  intro k
  dsimp only [prodNonCmComplex, prodNonCmObj]
  by_cases h1 : k = -(Int.ofNat n)
  · rw [if_pos h1]; exact zpoly_t_torsion_free
  · rw [if_neg h1]
    by_cases h2 : k = -(Int.ofNat n) + 1
    · rw [if_pos h2]; exact zpoly_t_torsion_free
    · rw [if_neg h2]; intro x _; rfl

private theorem prodNonCm_prev_zero (n : Nat) :
    IsZeroMod ((prodNonCmComplex n).obj (-(Int.ofNat n) - 1)) := by
  dsimp only [prodNonCmComplex, prodNonCmObj]
  have h1 : ¬ (-(Int.ofNat n) - 1 = -(Int.ofNat n)) := by omega
  have h2 : ¬ (-(Int.ofNat n) - 1 = -(Int.ofNat n) + 1) := by omega
  rw [if_neg h1, if_neg h2]
  intro x; rfl

private theorem prodNonCm_h1_nonzero (n : Nat) :
    ¬ IsZeroMod (cohomMod (prodNonCmComplex n) (-(Int.ofNat n) + 1)) := by
  intro hzero
  have h1 : ¬ (-(Int.ofNat n) + 1 = -(Int.ofNat n)) := by omega
  have hobj : (prodNonCmComplex n).obj (-(Int.ofNat n) + 1) = selfMod zpolyRing := by
    dsimp only [prodNonCmComplex, prodNonCmObj]
    rw [if_neg h1, if_pos rfl]
  let oneElt : ((prodNonCmComplex n).obj (-(Int.ofNat n) + 1)).Carrier :=
    hobj.symm ▸ zpolyRing.one
  have hc : cohomMk (prodNonCmComplex n) (-(Int.ofNat n) + 1) oneElt rfl =
            (cohomMod (prodNonCmComplex n) (-(Int.ofNat n) + 1)).zero :=
    hzero _
  rcases cohomMk_exact (prodNonCmComplex n) (-(Int.ofNat n) + 1) hc with ⟨b, hb⟩
  dsimp only at hb
  have hdb0 : ((prodNonCmComplex n).d (-(Int.ofNat n) + 1 - 1)).toFun b =
              ((prodNonCmComplex n).obj (-(Int.ofNat n) + 1 - 1 + 1)).zero := rfl
  rw [hdb0, cast_sub_add_zero, rmod_neg_zero, rmod_add_zero] at hb
  have h10 : zpolyRing.one = zpolyRing.zero := by
    have hgen : ∀ (M : RMod zpolyRing) (hM : M = selfMod zpolyRing),
        (hM.symm ▸ zpolyRing.one : M.Carrier) = M.zero → zpolyRing.one = zpolyRing.zero := by
      intro M hM; subst hM; intro h; exact h
    exact hgen _ hobj hb
  have h00 := congrArg (fun f : ZPoly => f.1 0) h10
  change (1 : Int) = 0 at h00
  omega

private theorem prodNonCm_h1_torsion_free (n : Nat) :
    ∀ w : (cohomMod (prodNonCmComplex n) (-(Int.ofNat n) + 1)).Carrier,
      IsTTorsion (cohomMod (prodNonCmComplex n) (-(Int.ofNat n) + 1)) zpolyVar w →
      w = (cohomMod (prodNonCmComplex n) (-(Int.ofNat n) + 1)).zero := by
  intro w htor
  refine Quot.inductionOn w (fun x htor => ?_) htor
  rcases cohomMk_exact (prodNonCmComplex n) (-(Int.ofNat n) + 1) htor with ⟨b, hb⟩
  dsimp only at hb
  have hdb0 : ((prodNonCmComplex n).d (-(Int.ofNat n) + 1 - 1)).toFun b =
              ((prodNonCmComplex n).obj (-(Int.ofNat n) + 1 - 1 + 1)).zero := rfl
  rw [hdb0, cast_sub_add_zero, rmod_neg_zero, rmod_add_zero] at hb
  have hx0 : x.1 = ((prodNonCmComplex n).obj (-(Int.ofNat n) + 1)).zero :=
    prodNonCm_tf n (-(Int.ofNat n) + 1) x.1 hb
  apply congrArg (Quot.mk (cohomRel (prodNonCmComplex n) (-(Int.ofNat n) + 1)))
  exact Subtype.ext hx0

private theorem nonCm_tf (n : Nat) :
    ComplexTTorsionFree (nonCmComplex n) zpolyVar := by
  intro k
  dsimp only [nonCmComplex, nonCmObj]
  by_cases h1 : k = -(Int.ofNat n)
  · rw [if_pos h1]
    intro p hp
    exact Prod.ext (zpoly_t_torsion_free p.1 (congrArg Prod.fst hp))
                   (zpoly_t_torsion_free p.2 (congrArg Prod.snd hp))
  · rw [if_neg h1]
    by_cases h2 : k = -(Int.ofNat n) + 1
    · rw [if_pos h2]; exact zpoly_t_torsion_free
    · rw [if_neg h2]; intro x _; rfl

private theorem nonCm_prev_zero (n : Nat) :
    IsZeroMod ((nonCmComplex n).obj (-(Int.ofNat n) - 1)) := by
  dsimp only [nonCmComplex, nonCmObj]
  have h1 : ¬ (-(Int.ofNat n) - 1 = -(Int.ofNat n)) := by omega
  have h2 : ¬ (-(Int.ofNat n) - 1 = -(Int.ofNat n) + 1) := by omega
  rw [if_neg h1, if_neg h2]
  intro x; rfl

private theorem nonCmObj_at_neg (n : Nat) :
    (nonCmComplex n).obj (-(Int.ofNat n)) = prodMod (selfMod zpolyRing) (selfMod zpolyRing) := by
  dsimp only [nonCmComplex, nonCmObj]; rw [if_pos rfl]

private theorem nonCmObj_at_succ (n : Nat) :
    (nonCmComplex n).obj (-(Int.ofNat n) + 1) = selfMod zpolyRing := by
  dsimp only [nonCmComplex, nonCmObj]
  have h1 : ¬ (-(Int.ofNat n) + 1 = -(Int.ofNat n)) := by omega
  rw [if_neg h1, if_pos rfl]

private theorem nonCmDiff_eval (n : Nat) (x : ((nonCmComplex n).obj (-(Int.ofNat n))).Carrier) :
    cast (congrArg RMod.Carrier (nonCmObj_at_succ n))
      (((nonCmComplex n).d (-(Int.ofNat n))).toFun x) =
    zpolyRing.mul zpolyVar
      (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) x).2 := by
  dsimp only [nonCmComplex, nonCmDiff, nonCmDiffAt]
  rw [dif_pos rfl]
  have hgen : ∀ (M N : RMod zpolyRing)
      (hM : M = prodMod (selfMod zpolyRing) (selfMod zpolyRing))
      (hN : N = selfMod zpolyRing)
      (f : ModHom (prodMod (selfMod zpolyRing) (selfMod zpolyRing)) (selfMod zpolyRing))
      (x : M.Carrier),
      cast (congrArg RMod.Carrier hN) ((hM.symm ▸ hN.symm ▸ f : ModHom M N).toFun x) =
      f.toFun (cast (congrArg RMod.Carrier hM) x) := by
    intro M N hM hN; subst hM; subst hN; intro f x; rfl
  exact hgen _ _ (nonCmObj_at_neg n) (nonCmObj_at_succ n) _ x

private theorem cast_rmod_add {R : CRing} {M N : RMod R} (h : M = N) (x y : M.Carrier) :
    cast (congrArg RMod.Carrier h) (M.add x y) =
    N.add (cast (congrArg RMod.Carrier h) x) (cast (congrArg RMod.Carrier h) y) := by
  subst h; rfl

private theorem cast_rmod_smul {R : CRing} {M N : RMod R} (h : M = N) (r : R.Carrier) (x : M.Carrier) :
    cast (congrArg RMod.Carrier h) (M.smul r x) =
    N.smul r (cast (congrArg RMod.Carrier h) x) := by
  subst h; rfl

private theorem cast_rmod_zero {R : CRing} {M N : RMod R} (h : M = N) :
    cast (congrArg RMod.Carrier h) M.zero = N.zero := by
  subst h; rfl

private theorem cast_rmod_neg {R : CRing} {M N : RMod R} (h : M = N) (x : M.Carrier) :
    cast (congrArg RMod.Carrier h) (M.neg x) = N.neg (cast (congrArg RMod.Carrier h) x) := by
  subst h; rfl

private theorem cast_rmod_cancel {R : CRing} {M N : RMod R} (h : M = N) (u : N.Carrier) :
    cast (congrArg RMod.Carrier h) (cast (congrArg RMod.Carrier h.symm) u) = u := by
  subst h; rfl

private theorem cast_rmod_cancel_symm {R : CRing} {M N : RMod R} (h : M = N) (u : M.Carrier) :
    cast (congrArg RMod.Carrier h.symm) (cast (congrArg RMod.Carrier h) u) = u := by
  subst h; rfl

private theorem cast_rmod_inj {R : CRing} {M N : RMod R} (h : M = N) {u v : M.Carrier}
    (huv : cast (congrArg RMod.Carrier h) u = cast (congrArg RMod.Carrier h) v) : u = v := by
  subst h; exact huv

private def nonCmH0Iso (n : Nat) :
    ModIso (cohomMod (nonCmComplex n) (-(Int.ofNat n))) (selfMod zpolyRing) where
  toHom :=
    { toFun := Quot.lift
        (fun x => (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) x.1).1)
        (fun x1 x2 hx => by
          rcases hx with ⟨b, hb⟩
          have hb0 : b = ((nonCmComplex n).obj (-(Int.ofNat n) - 1)).zero :=
            nonCm_prev_zero n b
          rw [hb0, modHom_map_zero, cast_sub_add_zero] at hb
          have heq := (rmod_sub_eq_zero_iff ((nonCmComplex n).obj (-(Int.ofNat n))) _ _).mp hb
          exact congrArg (fun u => (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u).1) heq)
      map_add := fun a b => Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
        congrArg Prod.fst (cast_rmod_add (nonCmObj_at_neg n) x.1 y.1)
      map_smul := fun r a => Quot.inductionOn a fun x =>
        congrArg Prod.fst (cast_rmod_smul (nonCmObj_at_neg n) r x.1) }
  invHom :=
    { toFun := fun p =>
        cohomMk (nonCmComplex n) (-(Int.ofNat n))
          (cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm) (p, zpolyRing.zero))
          (by
            apply cast_rmod_inj (nonCmObj_at_succ n)
            refine (nonCmDiff_eval n _).trans ?_
            refine (congrArg (fun u => zpolyRing.mul zpolyVar u.2)
                      (cast_rmod_cancel (nonCmObj_at_neg n) (p, zpolyRing.zero))).trans ?_
            exact (rmod_smul_zero (selfMod zpolyRing) zpolyVar).trans
                  (cast_rmod_zero (nonCmObj_at_succ n)).symm)
      map_add := fun p q => by
        apply congrArg (Quot.mk (cohomRel (nonCmComplex n) (-(Int.ofNat n))))
        apply Subtype.ext
        have hpair : (zpolyRing.add p q, zpolyRing.zero) =
            (prodMod (selfMod zpolyRing) (selfMod zpolyRing)).add (p, zpolyRing.zero) (q, zpolyRing.zero) :=
          Prod.ext rfl (zpolyRing.zero_add zpolyRing.zero).symm
        exact (congrArg (cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm)) hpair).trans
              (cast_rmod_add (nonCmObj_at_neg n).symm (p, zpolyRing.zero) (q, zpolyRing.zero))
      map_smul := fun r p => by
        apply congrArg (Quot.mk (cohomRel (nonCmComplex n) (-(Int.ofNat n))))
        apply Subtype.ext
        have hpair : (zpolyRing.mul r p, zpolyRing.zero) =
            (prodMod (selfMod zpolyRing) (selfMod zpolyRing)).smul r (p, zpolyRing.zero) :=
          Prod.ext rfl (rmod_smul_zero (selfMod zpolyRing) r).symm
        exact (congrArg (cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm)) hpair).trans
              (cast_rmod_smul (nonCmObj_at_neg n).symm r (p, zpolyRing.zero)) }
  left_inv a := Quot.inductionOn a fun x => by
    apply congrArg (Quot.mk (cohomRel (nonCmComplex n) (-(Int.ofNat n))))
    apply Subtype.ext
    have hdiff : zpolyRing.mul zpolyVar (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) x.1).2 =
        zpolyRing.zero :=
      (nonCmDiff_eval n x.1).symm.trans
        ((congrArg (cast (congrArg RMod.Carrier (nonCmObj_at_succ n))) x.2).trans
          (cast_rmod_zero (nonCmObj_at_succ n)))
    have hsnd0 : (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) x.1).2 = zpolyRing.zero :=
      zpoly_t_torsion_free _ hdiff
    have hpair : ((cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) x.1).1, zpolyRing.zero) =
                 cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) x.1 :=
      Prod.ext rfl hsnd0.symm
    exact (congrArg (cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm)) hpair).trans
          (cast_rmod_cancel_symm (nonCmObj_at_neg n) x.1)
  right_inv p :=
    congrArg Prod.fst (cast_rmod_cancel (nonCmObj_at_neg n) (p, zpolyRing.zero))

private def nonCmH1Iso (n : Nat) :
    ModIso (cohomMod (nonCmComplex n) (-(Int.ofNat n) + 1)) zEval0Mod where
  toHom :=
    { toFun := Quot.lift
        (fun y => (cast (congrArg RMod.Carrier (nonCmObj_at_succ n)) y.1).1 0)
        (fun y1 y2 hy => by
          rcases hy with ⟨b, hb⟩
          let b' : ((nonCmComplex n).obj (-(Int.ofNat n))).Carrier :=
            cast (congrArg (fun j => ((nonCmComplex n).obj j).Carrier) (Int.add_sub_cancel (-(Int.ofNat n)) 1)) b
          have hcast_b :
              cast (congrArg (fun j => ((nonCmComplex n).obj j).Carrier) (Int.add_sub_cancel (-(Int.ofNat n)) 1).symm) b' = b := by
            dsimp only [b']
            have hgen : ∀ (j : Int) (hj : j = -(Int.ofNat n)) (u : ((nonCmComplex n).obj j).Carrier),
                cast (congrArg (fun i => ((nonCmComplex n).obj i).Carrier) hj.symm)
                  (cast (congrArg (fun i => ((nonCmComplex n).obj i).Carrier) hj) u) = u := by
              intro j hj; subst hj; intro u; rfl
            exact hgen _ (Int.add_sub_cancel (-(Int.ofNat n)) 1) b
          have hdb := cast_add_sub_cancel_hom (nonCmComplex n) (-(Int.ofNat n)) b'
          rw [hcast_b] at hdb
          rw [hdb] at hb
          have hlhs : cast (congrArg RMod.Carrier (nonCmObj_at_succ n))
                (((nonCmComplex n).obj (-(Int.ofNat n) + 1)).add y1.1
                  (((nonCmComplex n).obj (-(Int.ofNat n) + 1)).neg y2.1)) =
              zpolyRing.add (cast (congrArg RMod.Carrier (nonCmObj_at_succ n)) y1.1)
                (zpolyRing.neg (cast (congrArg RMod.Carrier (nonCmObj_at_succ n)) y2.1)) :=
            (cast_rmod_add (nonCmObj_at_succ n) y1.1 _).trans
              (congrArg (zpolyRing.add _) (cast_rmod_neg (nonCmObj_at_succ n) y2.1))
          have hdiff : zpolyRing.add (cast (congrArg RMod.Carrier (nonCmObj_at_succ n)) y1.1)
                (zpolyRing.neg (cast (congrArg RMod.Carrier (nonCmObj_at_succ n)) y2.1)) =
              zpolyRing.mul zpolyVar (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) b').2 :=
            hlhs.symm.trans ((congrArg (cast (congrArg RMod.Carrier (nonCmObj_at_succ n))) hb).trans
              (nonCmDiff_eval n b'))
          have h0 : (cast (congrArg RMod.Carrier (nonCmObj_at_succ n)) y1.1).1 0 +
                    -(cast (congrArg RMod.Carrier (nonCmObj_at_succ n)) y2.1).1 0 =
                    (zpolyRing.mul zpolyVar (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) b').2).1 0 :=
            congrArg (fun f : ZPoly => f.1 0) hdiff
          have h0' := h0.trans (zpoly_mul_var_coeff _ 0)
          let c1 : Int := (cast (congrArg RMod.Carrier (nonCmObj_at_succ n)) y1.1).1 0
          let c2 : Int := (cast (congrArg RMod.Carrier (nonCmObj_at_succ n)) y2.1).1 0
          change c1 + -c2 = 0 at h0'
          change c1 = c2
          omega)
      map_add := fun a b => Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
        congrArg (fun f : ZPoly => f.1 0) (cast_rmod_add (nonCmObj_at_succ n) x.1 y.1)
      map_smul := fun r a => Quot.inductionOn a fun x =>
        congrArg (fun f : ZPoly => f.1 0) (cast_rmod_smul (nonCmObj_at_succ n) r x.1) }
  invHom :=
    { toFun := fun (a : Int) =>
        cohomMk (nonCmComplex n) (-(Int.ofNat n) + 1)
          (cast (congrArg RMod.Carrier (nonCmObj_at_succ n).symm) (zpolyConst a))
          (by
            dsimp only [nonCmComplex, nonCmDiff]
            have hne : ¬ (-(Int.ofNat n) + 1 = -(Int.ofNat n)) := by omega
            rw [dif_neg hne]
            rfl)
      map_add := fun (a b : Int) => by
        apply congrArg (Quot.mk (cohomRel (nonCmComplex n) (-(Int.ofNat n) + 1)))
        apply Subtype.ext
        have hadd : zpolyConst (a + b) = zpolyRing.add (zpolyConst a) (zpolyConst b) := by
          apply Subtype.ext; funext k
          cases k with
          | zero => rfl
          | succ k' =>
            change (if (k' + 1 == 0) = true then a + b else 0) =
                   (if (k' + 1 == 0) = true then a else 0) + (if (k' + 1 == 0) = true then b else 0)
            have h0 : (k' + 1 == 0) = false := rfl
            simp only [h0, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        exact (congrArg (cast (congrArg RMod.Carrier (nonCmObj_at_succ n).symm)) hadd).trans
              (cast_rmod_add (nonCmObj_at_succ n).symm (zpolyConst a) (zpolyConst b))
      map_smul := fun r (a : Int) => by
        apply Quot.sound
        let q := (selfMod zpolyRing).neg (zpolyShiftDown (zpolyRing.mul r (zpolyConst a)))
        let b' : ((nonCmComplex n).obj (-(Int.ofNat n))).Carrier :=
          cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm) (zpolyRing.zero, q)
        refine ⟨cast (congrArg (fun j => ((nonCmComplex n).obj j).Carrier)
                  (Int.add_sub_cancel (-(Int.ofNat n)) 1).symm) b', ?_⟩
        refine Eq.trans ?_ (cast_add_sub_cancel_hom (nonCmComplex n) (-(Int.ofNat n)) b').symm
        apply cast_rmod_inj (nonCmObj_at_succ n)
        have hlhs : cast (congrArg RMod.Carrier (nonCmObj_at_succ n))
              (((nonCmComplex n).obj (-(Int.ofNat n) + 1)).add
                (cast (congrArg RMod.Carrier (nonCmObj_at_succ n).symm) (zpolyConst (r.1 0 * a)))
                (((nonCmComplex n).obj (-(Int.ofNat n) + 1)).neg
                  (((nonCmComplex n).obj (-(Int.ofNat n) + 1)).smul r
                    (cast (congrArg RMod.Carrier (nonCmObj_at_succ n).symm) (zpolyConst a))))) =
            zpolyRing.add (zpolyConst (r.1 0 * a))
              (zpolyRing.neg (zpolyRing.mul r (zpolyConst a))) := by
          refine (cast_rmod_add (nonCmObj_at_succ n) _ _).trans ?_
          have h1 := cast_rmod_cancel (nonCmObj_at_succ n) (zpolyConst (r.1 0 * a))
          have h2 := (cast_rmod_neg (nonCmObj_at_succ n) _).trans
            (congrArg zpolyRing.neg ((cast_rmod_smul (nonCmObj_at_succ n) r _).trans
              (congrArg (zpolyRing.mul r) (cast_rmod_cancel (nonCmObj_at_succ n) (zpolyConst a)))))
          exact (congrArg (fun u => zpolyRing.add u _) h1).trans (congrArg (zpolyRing.add _) h2)
        have hrhs : cast (congrArg RMod.Carrier (nonCmObj_at_succ n))
              (((nonCmComplex n).d (-(Int.ofNat n))).toFun b') =
            (selfMod zpolyRing).smul zpolyVar q :=
          (nonCmDiff_eval n b').trans
            (congrArg (fun u => zpolyRing.mul zpolyVar u.2)
              (cast_rmod_cancel (nonCmObj_at_neg n) (zpolyRing.zero, q)))
        exact hlhs.trans ((zpoly_const_sub_self (zpolyRing.mul r (zpolyConst a))).trans hrhs.symm) }
  left_inv a := Quot.inductionOn a fun y => by
    apply Quot.sound
    let p : ZPoly := cast (congrArg RMod.Carrier (nonCmObj_at_succ n)) y.1
    let q := (selfMod zpolyRing).neg (zpolyShiftDown p)
    let b' : ((nonCmComplex n).obj (-(Int.ofNat n))).Carrier :=
      cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm) (zpolyRing.zero, q)
    refine ⟨cast (congrArg (fun j => ((nonCmComplex n).obj j).Carrier)
              (Int.add_sub_cancel (-(Int.ofNat n)) 1).symm) b', ?_⟩
    refine Eq.trans ?_ (cast_add_sub_cancel_hom (nonCmComplex n) (-(Int.ofNat n)) b').symm
    apply cast_rmod_inj (nonCmObj_at_succ n)
    have hlhs : cast (congrArg RMod.Carrier (nonCmObj_at_succ n))
          (((nonCmComplex n).obj (-(Int.ofNat n) + 1)).add
            (cast (congrArg RMod.Carrier (nonCmObj_at_succ n).symm) (zpolyConst (p.1 0)))
            (((nonCmComplex n).obj (-(Int.ofNat n) + 1)).neg y.1)) =
        zpolyRing.add (zpolyConst (p.1 0)) (zpolyRing.neg p) := by
      refine (cast_rmod_add (nonCmObj_at_succ n) _ _).trans ?_
      have h1 := cast_rmod_cancel (nonCmObj_at_succ n) (zpolyConst (p.1 0))
      have h2 := cast_rmod_neg (nonCmObj_at_succ n) y.1
      exact (congrArg (fun u => zpolyRing.add u _) h1).trans (congrArg (zpolyRing.add _) h2)
    have hrhs : cast (congrArg RMod.Carrier (nonCmObj_at_succ n))
          (((nonCmComplex n).d (-(Int.ofNat n))).toFun b') =
        (selfMod zpolyRing).smul zpolyVar q :=
      (nonCmDiff_eval n b').trans
        (congrArg (fun u => zpolyRing.mul zpolyVar u.2)
          (cast_rmod_cancel (nonCmObj_at_neg n) (zpolyRing.zero, q)))
    exact hlhs.trans ((zpoly_const_sub_self p).trans hrhs.symm)
  right_inv a := congrArg (fun f : ZPoly => f.1 0) (cast_rmod_cancel (nonCmObj_at_succ n) (zpolyConst a))

private def modTIsoOfIso {R : CRing} {M N : RMod R} (e : ModIso M N) (t : R.Carrier) :
    ModIso (modTMod M t) (modTMod N t) where
  toHom := modTMap e.toHom t
  invHom := modTMap e.invHom t
  left_inv a := Quot.inductionOn a fun x => congrArg (modTMk M t) (e.left_inv x)
  right_inv b := Quot.inductionOn b fun y => congrArg (modTMk N t) (e.right_inv y)

private def nonCmModTH0Iso (n : Nat) :
    ModIso (cohomMod (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n)))
           (prodMod zEval0Mod zEval0Mod) where
  toHom :=
    { toFun := Quot.lift
        (fun x => Quot.lift
          (fun u =>
            let p := cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u
            (p.1.1 0, p.2.1 0))
          (fun u1 u2 hu => by
            rcases hu with ⟨z, hz⟩
            have hlhs : cast (congrArg RMod.Carrier (nonCmObj_at_neg n))
                  (((nonCmComplex n).obj (-(Int.ofNat n))).add u1
                    (((nonCmComplex n).obj (-(Int.ofNat n))).neg u2)) =
                (prodMod (selfMod zpolyRing) (selfMod zpolyRing)).add
                  (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u1)
                  ((prodMod (selfMod zpolyRing) (selfMod zpolyRing)).neg
                    (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u2)) :=
              (cast_rmod_add (nonCmObj_at_neg n) u1 _).trans
                (congrArg ((prodMod (selfMod zpolyRing) (selfMod zpolyRing)).add _)
                  (cast_rmod_neg (nonCmObj_at_neg n) u2))
            have hz' := hlhs.symm.trans
              ((congrArg (cast (congrArg RMod.Carrier (nonCmObj_at_neg n))) hz).trans
                (cast_rmod_smul (nonCmObj_at_neg n) zpolyVar z))
            have h1 : (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u1).1.1 0 +
                      -(cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u2).1.1 0 =
                      (zpolyRing.mul zpolyVar (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) z).1).1 0 :=
              congrArg (fun p => p.1.1 0) hz'
            have h2 : (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u1).2.1 0 +
                      -(cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u2).2.1 0 =
                      (zpolyRing.mul zpolyVar (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) z).2).1 0 :=
              congrArg (fun p => p.2.1 0) hz'
            have h1' := h1.trans (zpoly_mul_var_coeff _ 0)
            have h2' := h2.trans (zpoly_mul_var_coeff _ 0)
            let a1 : Int := (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u1).1.1 0
            let a2 : Int := (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u2).1.1 0
            let b1 : Int := (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u1).2.1 0
            let b2 : Int := (cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u2).2.1 0
            change a1 + -a2 = 0 at h1'
            change b1 + -b2 = 0 at h2'
            change (a1, b1) = (a2, b2)
            exact Prod.ext (by omega) (by omega))
          x.1)
        (fun x1 x2 hx => by
          rcases hx with ⟨bbar, hbbar⟩
          have hbbar0 : bbar = ((complexModT (nonCmComplex n) zpolyVar).obj (-(Int.ofNat n) - 1)).zero := by
            refine Quot.inductionOn bbar fun b => ?_
            exact congrArg (modTMk _ zpolyVar) (nonCm_prev_zero n b)
          rw [hbbar0, modHom_map_zero, cast_sub_add_zero] at hbbar
          have heq := (rmod_sub_eq_zero_iff (modTMod _ zpolyVar) _ _).mp hbbar
          exact congrArg (Quot.lift _ _) heq)
      map_add := fun a b => Quot.inductionOn a fun x => Quot.inductionOn b fun y => by
        rcases x with ⟨xbar, hxbar⟩
        rcases y with ⟨ybar, hybar⟩
        refine Quot.inductionOn xbar (fun u _ => Quot.inductionOn ybar (fun v _ =>
          congrArg (fun p : ZPoly × ZPoly => (p.1.1 0, p.2.1 0))
            (cast_rmod_add (nonCmObj_at_neg n) u v)) hybar) hxbar
      map_smul := fun r a => Quot.inductionOn a fun x => by
        rcases x with ⟨xbar, hxbar⟩
        refine Quot.inductionOn xbar (fun u _ =>
          congrArg (fun p : ZPoly × ZPoly => (p.1.1 0, p.2.1 0))
            (cast_rmod_smul (nonCmObj_at_neg n) r u)) hxbar }
  invHom :=
    { toFun := fun (ab : Int × Int) =>
        cohomMk (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n))
          (modTMk ((nonCmComplex n).obj (-(Int.ofNat n))) zpolyVar
            (cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm)
              (zpolyConst ab.1, zpolyConst ab.2)))
          (by
            apply Quot.sound
            refine ⟨cast (congrArg RMod.Carrier (nonCmObj_at_succ n).symm) (zpolyConst ab.2), ?_⟩
            rw [rmod_neg_zero ((nonCmComplex n).obj (-(Int.ofNat n) + 1)), rmod_add_zero]
            apply cast_rmod_inj (nonCmObj_at_succ n)
            have hlhs := (nonCmDiff_eval n _).trans
              (congrArg (fun u => zpolyRing.mul zpolyVar u.2)
                (cast_rmod_cancel (nonCmObj_at_neg n) (zpolyConst ab.1, zpolyConst ab.2)))
            have hrhs := (cast_rmod_smul (nonCmObj_at_succ n) zpolyVar _).trans
              (congrArg (zpolyRing.mul zpolyVar)
                (cast_rmod_cancel (nonCmObj_at_succ n) (zpolyConst ab.2)))
            exact hlhs.trans hrhs.symm)
      map_add := fun (ab cd : Int × Int) => by
        apply congrArg (Quot.mk (cohomRel (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n))))
        apply Subtype.ext
        apply congrArg (modTMk ((nonCmComplex n).obj (-(Int.ofNat n))) zpolyVar)
        have hconst_add : ∀ a c : Int, zpolyConst (a + c) = zpolyRing.add (zpolyConst a) (zpolyConst c) := by
          intro a c; apply Subtype.ext; funext k
          cases k with
          | zero => rfl
          | succ k' =>
            change (if (k' + 1 == 0) = true then a + c else 0) =
                   (if (k' + 1 == 0) = true then a else 0) + (if (k' + 1 == 0) = true then c else 0)
            have h0 : (k' + 1 == 0) = false := rfl
            simp only [h0, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        have hpair : (zpolyConst (ab.1 + cd.1), zpolyConst (ab.2 + cd.2)) =
            (prodMod (selfMod zpolyRing) (selfMod zpolyRing)).add
              (zpolyConst ab.1, zpolyConst ab.2) (zpolyConst cd.1, zpolyConst cd.2) :=
          Prod.ext (hconst_add ab.1 cd.1) (hconst_add ab.2 cd.2)
        exact (congrArg (cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm)) hpair).trans
              (cast_rmod_add (nonCmObj_at_neg n).symm
                (zpolyConst ab.1, zpolyConst ab.2) (zpolyConst cd.1, zpolyConst cd.2))
      map_smul := fun r (ab : Int × Int) => by
        apply congrArg (Quot.mk (cohomRel (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n))))
        apply Subtype.ext
        apply Quot.sound
        let q1 := (selfMod zpolyRing).neg (zpolyShiftDown (zpolyRing.mul r (zpolyConst ab.1)))
        let q2 := (selfMod zpolyRing).neg (zpolyShiftDown (zpolyRing.mul r (zpolyConst ab.2)))
        refine ⟨cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm) (q1, q2), ?_⟩
        apply cast_rmod_inj (nonCmObj_at_neg n)
        have hlhs : cast (congrArg RMod.Carrier (nonCmObj_at_neg n))
              (((nonCmComplex n).obj (-(Int.ofNat n))).add
                (cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm)
                  (zpolyConst (r.1 0 * ab.1), zpolyConst (r.1 0 * ab.2)))
                (((nonCmComplex n).obj (-(Int.ofNat n))).neg
                  (((nonCmComplex n).obj (-(Int.ofNat n))).smul r
                    (cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm)
                      (zpolyConst ab.1, zpolyConst ab.2))))) =
            (zpolyRing.add (zpolyConst (r.1 0 * ab.1)) (zpolyRing.neg (zpolyRing.mul r (zpolyConst ab.1))),
             zpolyRing.add (zpolyConst (r.1 0 * ab.2)) (zpolyRing.neg (zpolyRing.mul r (zpolyConst ab.2)))) := by
          refine (cast_rmod_add (nonCmObj_at_neg n) _ _).trans ?_
          have h1 := cast_rmod_cancel (nonCmObj_at_neg n)
            (zpolyConst (r.1 0 * ab.1), zpolyConst (r.1 0 * ab.2))
          have h2 := (cast_rmod_neg (nonCmObj_at_neg n) _).trans
            (congrArg (prodMod (selfMod zpolyRing) (selfMod zpolyRing)).neg
              ((cast_rmod_smul (nonCmObj_at_neg n) r _).trans
                (congrArg ((prodMod (selfMod zpolyRing) (selfMod zpolyRing)).smul r)
                  (cast_rmod_cancel (nonCmObj_at_neg n) (zpolyConst ab.1, zpolyConst ab.2)))))
          exact (congrArg (fun u => (prodMod (selfMod zpolyRing) (selfMod zpolyRing)).add u _) h1).trans
                (congrArg ((prodMod (selfMod zpolyRing) (selfMod zpolyRing)).add _) h2)
        have hrhs : cast (congrArg RMod.Carrier (nonCmObj_at_neg n))
              (((nonCmComplex n).obj (-(Int.ofNat n))).smul zpolyVar
                (cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm) (q1, q2))) =
            ((selfMod zpolyRing).smul zpolyVar q1, (selfMod zpolyRing).smul zpolyVar q2) :=
          (cast_rmod_smul (nonCmObj_at_neg n) zpolyVar _).trans
            (congrArg ((prodMod (selfMod zpolyRing) (selfMod zpolyRing)).smul zpolyVar)
              (cast_rmod_cancel (nonCmObj_at_neg n) (q1, q2)))
        have hmid :
            (zpolyRing.add (zpolyConst (r.1 0 * ab.1)) (zpolyRing.neg (zpolyRing.mul r (zpolyConst ab.1))),
             zpolyRing.add (zpolyConst (r.1 0 * ab.2)) (zpolyRing.neg (zpolyRing.mul r (zpolyConst ab.2)))) =
            ((selfMod zpolyRing).smul zpolyVar q1, (selfMod zpolyRing).smul zpolyVar q2) :=
          Prod.ext (zpoly_const_sub_self (zpolyRing.mul r (zpolyConst ab.1)))
                   (zpoly_const_sub_self (zpolyRing.mul r (zpolyConst ab.2)))
        exact hlhs.trans (hmid.trans hrhs.symm) }
  left_inv a := Quot.inductionOn a fun x => by
    rcases x with ⟨xbar, hxbar⟩
    refine Quot.inductionOn xbar (fun u hxbar => ?_) hxbar
    apply congrArg (Quot.mk (cohomRel (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n))))
    apply Subtype.ext
    apply Quot.sound
    let p := cast (congrArg RMod.Carrier (nonCmObj_at_neg n)) u
    let q1 := (selfMod zpolyRing).neg (zpolyShiftDown p.1)
    let q2 := (selfMod zpolyRing).neg (zpolyShiftDown p.2)
    refine ⟨cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm) (q1, q2), ?_⟩
    apply cast_rmod_inj (nonCmObj_at_neg n)
    have hlhs : cast (congrArg RMod.Carrier (nonCmObj_at_neg n))
          (((nonCmComplex n).obj (-(Int.ofNat n))).add
            (cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm)
              (zpolyConst (p.1.1 0), zpolyConst (p.2.1 0)))
            (((nonCmComplex n).obj (-(Int.ofNat n))).neg u)) =
        (zpolyRing.add (zpolyConst (p.1.1 0)) (zpolyRing.neg p.1),
         zpolyRing.add (zpolyConst (p.2.1 0)) (zpolyRing.neg p.2)) := by
      refine (cast_rmod_add (nonCmObj_at_neg n) _ _).trans ?_
      have h1 := cast_rmod_cancel (nonCmObj_at_neg n) (zpolyConst (p.1.1 0), zpolyConst (p.2.1 0))
      have h2 := cast_rmod_neg (nonCmObj_at_neg n) u
      exact (congrArg (fun u => (prodMod (selfMod zpolyRing) (selfMod zpolyRing)).add u _) h1).trans
            (congrArg ((prodMod (selfMod zpolyRing) (selfMod zpolyRing)).add _) h2)
    have hrhs : cast (congrArg RMod.Carrier (nonCmObj_at_neg n))
          (((nonCmComplex n).obj (-(Int.ofNat n))).smul zpolyVar
            (cast (congrArg RMod.Carrier (nonCmObj_at_neg n).symm) (q1, q2))) =
        ((selfMod zpolyRing).smul zpolyVar q1, (selfMod zpolyRing).smul zpolyVar q2) :=
      (cast_rmod_smul (nonCmObj_at_neg n) zpolyVar _).trans
        (congrArg ((prodMod (selfMod zpolyRing) (selfMod zpolyRing)).smul zpolyVar)
          (cast_rmod_cancel (nonCmObj_at_neg n) (q1, q2)))
    have hmid :
        (zpolyRing.add (zpolyConst (p.1.1 0)) (zpolyRing.neg p.1),
         zpolyRing.add (zpolyConst (p.2.1 0)) (zpolyRing.neg p.2)) =
        ((selfMod zpolyRing).smul zpolyVar q1, (selfMod zpolyRing).smul zpolyVar q2) :=
      Prod.ext (zpoly_const_sub_self p.1) (zpoly_const_sub_self p.2)
    exact hlhs.trans (hmid.trans hrhs.symm)
  right_inv ab :=
    congrArg (fun p : ZPoly × ZPoly => (p.1.1 0, p.2.1 0))
      (cast_rmod_cancel (nonCmObj_at_neg n) (zpolyConst ab.1, zpolyConst ab.2))

private theorem cm_tf (n : Nat) :
    ComplexTTorsionFree (cmComplex n) zpolyVar := by
  intro k
  dsimp only [cmComplex, cmObj]
  by_cases h1 : k = -(Int.ofNat n)
  · rw [if_pos h1]; exact zpoly_t_torsion_free
  · rw [if_neg h1]; intro x _; rfl

private theorem cm_prev_zero (n : Nat) :
    IsZeroMod ((cmComplex n).obj (-(Int.ofNat n) - 1)) := by
  dsimp only [cmComplex, cmObj]
  have h1 : ¬ (-(Int.ofNat n) - 1 = -(Int.ofNat n)) := by omega
  rw [if_neg h1]; intro x; rfl

private theorem cm_h1_zero (n : Nat) :
    IsZeroMod (cohomMod (cmComplex n) (-(Int.ofNat n) + 1)) := by
  intro a
  refine Quot.inductionOn a fun x => ?_
  apply congrArg (Quot.mk (cohomRel (cmComplex n) (-(Int.ofNat n) + 1)))
  apply Subtype.ext
  have h1 : ¬ (-(Int.ofNat n) + 1 = -(Int.ofNat n)) := by omega
  have hobj : (cmComplex n).obj (-(Int.ofNat n) + 1) = zeroMod zpolyRing := by
    dsimp only [cmComplex, cmObj]; rw [if_neg h1]
  have hgen : ∀ (M : RMod zpolyRing) (hM : M = zeroMod zpolyRing) (u : M.Carrier),
      u = M.zero := by
    intro M hM; subst hM; intro u; rfl
  exact hgen _ hobj x.1

/-! ## Section 6: Final Assembly of OMA.solution -/

theorem OMA.solution : type_of% @OMA.S_mo_27794.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1
    intro R t K k htf hprev
    exact part1_all t K k htf hprev
  · -- Part 2
    refine ⟨?_, ?_, ?_⟩
    · intro R t K k htf hprev hcm
      have h1 := part1_all t K k htf hprev
      refine ⟨h1.1, h1.2.2.2.2.mpr fun w _ => hcm w⟩
    · intro R K r k
      exact ⟨part2_pow_iso K r k⟩
    · intro n
      have h1 := part1_all zpolyVar (prodNonCmComplex n) (-(Int.ofNat n))
        (prodNonCm_tf n) (prodNonCm_prev_zero n)
      exact ⟨prodNonCm_h1_nonzero n, h1.1, h1.2.2.2.2.mpr (prodNonCm_h1_torsion_free n)⟩
  · -- Part 3
    refine ⟨zpoly_is_reduced, fun n => ?_⟩
    have hH0 : ModIso (cohomMod (nonCmComplex n) (-(Int.ofNat n))) (selfMod zpolyRing) :=
      nonCmH0Iso n
    have hH1 : ModIso (cohomMod (nonCmComplex n) (-(Int.ofNat n) + 1)) zEval0Mod :=
      nonCmH1Iso n
    have hH1_nz : ¬ IsZeroMod (cohomMod (nonCmComplex n) (-(Int.ofNat n) + 1)) := by
      intro hz
      have h1 : hH1.toHom.toFun (hH1.invHom.toFun (1 : Int)) = (1 : Int) := hH1.right_inv (1 : Int)
      rw [hz (hH1.invHom.toFun (1 : Int)), modHom_map_zero] at h1
      change (0 : Int) = 1 at h1
      omega
    have hModTH0 : ModIso
        (modTMod (cohomMod (nonCmComplex n) (-(Int.ofNat n))) zpolyVar)
        zEval0Mod :=
      modIso_trans (modTIsoOfIso hH0 zpolyVar) zpolyModTEvalIsoClean
    have hCohModT : ModIso
        (cohomMod (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n)))
        (prodMod zEval0Mod zEval0Mod) :=
      nonCmModTH0Iso n
    have hnot_iso : ¬ Nonempty (ModIso
        (modTMod (cohomMod (nonCmComplex n) (-(Int.ofNat n))) zpolyVar)
        (cohomMod (complexModT (nonCmComplex n) zpolyVar) (-(Int.ofNat n)))) := by
      rintro ⟨e⟩
      exact z_not_iso_z_prod_z ⟨modIso_trans (modIso_symm hModTH0) (modIso_trans e hCohModT)⟩
    have hcm1 := part1_all zpolyVar (cmComplex n) (-(Int.ofNat n))
      (cm_tf n) (cm_prev_zero n)
    exact ⟨nonCm_tf n, nonCm_prev_zero n, ⟨hH0⟩, ⟨hH1⟩, hH1_nz,
           ⟨hModTH0⟩, ⟨hCohModT⟩, hnot_iso,
           ⟨cm_h1_zero n, hcm1.1, hcm1.2.2.2.2.mpr fun w _ => cm_h1_zero n w⟩⟩
