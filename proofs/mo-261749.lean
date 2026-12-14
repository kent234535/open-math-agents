import OMAStatements.S_mo_261749

/-!
# Proof of Algebras Where All Indecomposable Modules Are Rigid (MathOverflow 261749)

Purely constructive first-principles proof (`[propext, Quot.sound]`,
zero `Classical.choice`, zero extra imports beyond `OMAStatements.S_mo_261749`).
-/

namespace OMA.P_mo_261749

open OMA.S_mo_261749

private theorem alg_add_zero {k : Type} [CommRing k] (A : AssocAlg k) (x : A.Carrier) :
    A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem alg_zero_smul {k : Type} [CommRing k] (A : AssocAlg k) (x : A.Carrier) :
    A.smul 0 x = A.zero := by
  have h : A.smul 0 x = A.add (A.smul 0 x) (A.smul 0 x) := by
    rw [← A.add_smul, zero_add]
  have h1 := congrArg (A.add (A.neg (A.smul 0 x))) h
  rw [A.neg_add_cancel, ← A.add_assoc, A.neg_add_cancel, A.zero_add] at h1
  exact h1.symm

private theorem dual_map_zero {k : Type} [CommRing k] {A : AssocAlg k} (f : DualElem A) :
    f.toFun A.zero = 0 := by
  have h : f.toFun A.zero = f.toFun (A.smul 0 A.zero) := by rw [alg_zero_smul]
  rw [h, f.map_smul, zero_mul]

private theorem mod_add_zero {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M : LeftMod Λ) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_zero_act {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M : LeftMod Λ) (x : M.Carrier) : M.act Λ.zero x = M.zero := by
  have h : M.act Λ.zero x = M.add (M.act Λ.zero x) (M.act Λ.zero x) := by
    rw [← M.add_act, Λ.zero_add]
  have h1 := congrArg (M.add (M.neg (M.act Λ.zero x))) h
  rw [M.neg_add_cancel, ← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
  exact h1.symm

private theorem mod_act_zero {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M : LeftMod Λ) (r : Λ.Carrier) : M.act r M.zero = M.zero := by
  have h : M.act r M.zero = M.add (M.act r M.zero) (M.act r M.zero) := by
    rw [← M.act_add, M.zero_add]
  have h1 := congrArg (M.add (M.neg (M.act r M.zero))) h
  rw [M.neg_add_cancel, ← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
  exact h1.symm

private theorem modHom_map_zero {k : Type} [CommRing k] {Λ : AssocAlg k}
    {M N : LeftMod Λ} (f : ModHom M N) : f.toFun M.zero = N.zero := by
  have h : f.toFun M.zero = N.add (f.toFun M.zero) (f.toFun M.zero) := by
    rw [← f.map_add, M.zero_add]
  have h1 := congrArg (N.add (N.neg (f.toFun M.zero))) h
  rw [N.neg_add_cancel, ← N.add_assoc, N.neg_add_cancel, N.zero_add] at h1
  exact h1.symm

private def kAct {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M : LeftMod Λ) (c : k) (x : M.Carrier) : M.Carrier :=
  M.act (Λ.smul c Λ.one) x

private theorem kAct_add_left {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M : LeftMod Λ) (c d : k) (x : M.Carrier) :
    kAct M (c + d) x = M.add (kAct M c x) (kAct M d x) := by
  dsimp [kAct]; rw [Λ.add_smul, M.add_act]

private theorem kAct_zero {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M : LeftMod Λ) (x : M.Carrier) : kAct M 0 x = M.zero := by
  dsimp [kAct]; rw [alg_zero_smul, mod_zero_act]

private theorem kAct_zero_right {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M : LeftMod Λ) (c : k) : kAct M c M.zero = M.zero :=
  mod_act_zero M _

private theorem modHom_kAct {k : Type} [CommRing k] {Λ : AssocAlg k}
    {M N : LeftMod Λ} (f : ModHom M N) (c : k) (x : M.Carrier) :
    f.toFun (kAct M c x) = kAct N c (f.toFun x) :=
  f.map_act _ _

private theorem kAct_one {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M : LeftMod Λ) (x : M.Carrier) : kAct M 1 x = x := by
  dsimp [kAct]; rw [Λ.one_smul, M.one_act]

private theorem kAct_mul {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M : LeftMod Λ) (c d : k) (x : M.Carrier) :
    kAct M (c * d) x = kAct M c (kAct M d x) := by
  dsimp [kAct]
  rw [← M.mul_act, Λ.smul_mul_left, Λ.smul_mul_right, Λ.one_mul, Λ.mul_smul]

private theorem act_smul_eq_kAct {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M : LeftMod Λ) (c : k) (r : Λ.Carrier) (x : M.Carrier) :
    M.act (Λ.smul c r) x = kAct M c (M.act r x) := by
  dsimp [kAct]
  rw [← M.mul_act, Λ.smul_mul_left, Λ.one_mul]

private theorem act_kAct {k : Type} [CommRing k] {Λ : AssocAlg k}
    (M : LeftMod Λ) (r : Λ.Carrier) (c : k) (x : M.Carrier) :
    M.act r (kAct M c x) = kAct M c (M.act r x) := by
  dsimp [kAct]
  rw [← M.mul_act, ← M.mul_act, Λ.smul_mul_right, Λ.mul_one, Λ.smul_mul_left, Λ.one_mul]

private theorem frobForm_eval {k : Type} [CommRing k] (A : AssocAlg k)
    (a b : A.Carrier) (f g : DualElem A) :
    frobForm A (a, f) (b, g) = g.toFun a + f.toFun b := by
  dsimp [frobForm, frobTrace, trivMul, dualAdd, dualLeftAct, dualRightAct]
  rw [A.one_mul, A.mul_one]

private theorem part1 (k : Type) [CommRing k] (A : AssocAlg k) :
    (∀ x y, frobForm A x y = frobForm A y x) ∧
    (∀ x y z, frobForm A (trivMul A x y) z = frobForm A x (trivMul A y z)) ∧
    (∀ c x y, frobForm A ((trivialExt A).smul c x) y = c * frobForm A x y) ∧
    (∀ x y z, frobForm A ((trivialExt A).add x y) z = frobForm A x z + frobForm A y z) ∧
    (DualSeparates A →
      ∀ x, (∀ y, frobForm A x y = 0) → x = (trivialExt A).zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a, f⟩ ⟨b, g⟩
    rw [frobForm_eval, frobForm_eval, add_comm]
  · intro ⟨a, f⟩ ⟨b, g⟩ ⟨c, h⟩
    dsimp [trivMul]
    rw [frobForm_eval, frobForm_eval]
    dsimp [dualAdd, dualLeftAct, dualRightAct]
    rw [add_assoc]
  · intro c ⟨a, f⟩ ⟨b, g⟩
    change frobForm A (A.smul c a, dualSmul A c f) (b, g) = c * frobForm A (a, f) (b, g)
    rw [frobForm_eval, frobForm_eval, g.map_smul]
    dsimp [dualSmul]
    rw [mul_add]
  · intro ⟨a, f⟩ ⟨b, g⟩ ⟨c, h⟩
    change frobForm A (A.add a b, dualAdd A f g) (c, h) =
      frobForm A (a, f) (c, h) + frobForm A (b, g) (c, h)
    rw [frobForm_eval, frobForm_eval, frobForm_eval, h.map_add]
    dsimp [dualAdd]
    rw [add_assoc, ← add_assoc (h.toFun b), add_comm (h.toFun b) (f.toFun c),
        add_assoc, ← add_assoc]
  · intro hsep ⟨a, f⟩ hzero
    have ha : a = A.zero := by
      apply hsep
      intro g
      have h1 := hzero (A.zero, g)
      rw [frobForm_eval, dual_map_zero, add_zero] at h1
      exact h1
    have hf : f = dualZero A := by
      cases f with
      | mk ff fa fs =>
        simp only [dualZero, DualElem.mk.injEq]
        funext b
        have h1 := hzero (b, dualZero A)
        rw [frobForm_eval] at h1
        dsimp [dualZero] at h1
        rw [zero_add] at h1
        exact h1
    exact Prod.ext ha hf

private theorem part2 (k : Type) [CommRing k] (Λ : AssocAlg k) (e : Λ.Carrier)
    (he : Λ.mul e e = e) (M E : LeftMod Λ) (ses : ShortExactSeq M E (projMod Λ e)) :
    IsSplit ses := by
  rcases ses.proj_surjective ⟨e, he⟩ with ⟨u, hu⟩
  let u' : E.Carrier := E.act e u
  refine ⟨⟨fun x => E.act x.1 u', fun x y => E.add_act x.1 y.1 u',
           fun r x => E.mul_act r x.1 u'⟩, ?_⟩
  intro ⟨x, hx⟩
  apply Subtype.ext
  have hp : ses.proj.toFun (E.act x u') =
      (projMod Λ e).act x ((projMod Λ e).act e (ses.proj.toFun u)) := by
    dsimp [u']
    rw [ses.proj.map_act, ses.proj.map_act]
  rw [hp, hu]
  change Λ.mul x (Λ.mul e e) = x
  rw [he, hx]

private def idDualA1 (k : Type) [CommRing k] : DualElem (pathAlgA1 k) where
  toFun a := a
  map_add _ _ := rfl
  map_smul _ _ := rfl

private theorem part3 (k : Type) [CommRing k] (h10 : (1 : k) ≠ 0) :
    DualSeparates (pathAlgA1 k) ∧ ¬ IsRigid (simpleA1 k) := by
  constructor
  · intro a h
    exact h (idDualA1 k)
  · intro hrigid
    let Λ₁ := trivialExt (pathAlgA1 k)
    let E : LeftMod Λ₁ :=
      { Carrier := Λ₁.Carrier
        zero := Λ₁.zero
        add := Λ₁.add
        neg := Λ₁.neg
        act := Λ₁.mul
        add_assoc := Λ₁.add_assoc
        add_comm := Λ₁.add_comm
        zero_add := Λ₁.zero_add
        neg_add_cancel := Λ₁.neg_add_cancel
        act_add := Λ₁.left_distrib
        add_act := Λ₁.right_distrib
        mul_act := Λ₁.mul_assoc
        one_act := Λ₁.one_mul }
    let injHom : ModHom (simpleA1 k) E :=
      { toFun := fun c => ((0 : k), dualSmul (pathAlgA1 k) c (idDualA1 k))
        map_add := fun c d => by
          apply Prod.ext (add_zero (0 : k)).symm
          simp only [E, Λ₁, trivialExt, dualAdd, dualSmul, DualElem.mk.injEq]
          funext w; exact add_mul (show k from c) (show k from d) (show k from w)
        map_act := fun r c => by
          rcases r with ⟨ra, rf⟩
          apply Prod.ext (mul_zero (show k from ra)).symm
          simp only [E, Λ₁, trivialExt, trivMul, dualAdd, dualLeftAct, dualRightAct,
            dualSmul, idDualA1, DualElem.mk.injEq]
          funext w
          let rk : k := ra
          let ck : k := c
          let wk : k := w
          have h0 : rf.toFun ((pathAlgA1 k).mul (0 : k) w) = 0 := by
            have hz : (pathAlgA1 k).mul (0 : k) w = (pathAlgA1 k).zero := zero_mul wk
            rw [hz, dual_map_zero]
          change rk * ck * wk = ck * (wk * rk) + rf.toFun ((pathAlgA1 k).mul (0 : k) w)
          rw [h0, add_zero, mul_comm rk ck, mul_assoc, mul_comm rk wk] }
    let projHom : ModHom E (simpleA1 k) :=
      { toFun := fun x => x.1
        map_add := fun _ _ => rfl
        map_act := fun _ _ => rfl }
    let ses : ShortExactSeq (simpleA1 k) E (simpleA1 k) :=
      { inj := injHom
        proj := projHom
        inj_injective := fun c d h => by
          have h2 := congrArg (fun p : Λ₁.Carrier => p.2.toFun (1 : k)) h
          change (show k from c) * 1 = (show k from d) * 1 at h2
          rw [mul_one, mul_one] at h2
          exact h2
        proj_surjective := fun c => ⟨(c, dualZero (pathAlgA1 k)), rfl⟩
        exact := fun ⟨a, f⟩ => by
          constructor
          · intro ha
            change a = (pathAlgA1 k).zero at ha
            refine ⟨f.toFun (1 : k), ?_⟩
            apply Prod.ext ha.symm
            cases f with
            | mk ff fa fs =>
              simp only [injHom, dualSmul, idDualA1, DualElem.mk.injEq]
              funext w
              have hw : (pathAlgA1 k).smul (show k from w) (1 : k) = w := mul_one (show k from w)
              have hfw := fs (show k from w) (1 : k)
              rw [hw] at hfw
              rw [hfw, mul_comm]
          · rintro ⟨c, hc⟩
            have h1 := congrArg Prod.fst hc
            exact h1.symm }
    rcases hrigid E ses with ⟨s, hs⟩
    let xElem : Λ₁.Carrier := ((0 : k), idDualA1 k)
    let oneS : (simpleA1 k).Carrier := (1 : k)
    have hact0 : (simpleA1 k).act xElem oneS = (simpleA1 k).zero := zero_mul (1 : k)
    have hleft : s.toFun ((simpleA1 k).act xElem oneS) = E.zero := by
      rw [hact0]; exact modHom_map_zero s
    have hright : E.act xElem (s.toFun oneS) = E.zero := by
      rw [← s.map_act xElem oneS, hleft]
    have hs1 : (show k from (s.toFun oneS).1) = (1 : k) := hs oneS
    have heval := congrArg (fun p : Λ₁.Carrier => p.2.toFun (1 : k)) hright
    have hzero : (s.toFun oneS).2.toFun ((pathAlgA1 k).mul (1 : k) (0 : k)) = 0 := by
      have hz : (pathAlgA1 k).mul (1 : k) (0 : k) = (pathAlgA1 k).zero := mul_zero (1 : k)
      rw [hz, dual_map_zero]
    change (s.toFun oneS).2.toFun ((pathAlgA1 k).mul (1 : k) (0 : k)) +
      (show k from (s.toFun oneS).1) * (1 : k) = 0 at heval
    rw [hzero, zero_add, hs1, mul_one] at heval
    exact h10 heval

private def dualA2_0 (k : Type) [CommRing k] : DualElem (pathAlgA2 k) where
  toFun x := x.a0
  map_add _ _ := rfl
  map_smul _ _ := rfl

private def dualA2_1 (k : Type) [CommRing k] : DualElem (pathAlgA2 k) where
  toFun x := x.a1
  map_add _ _ := rfl
  map_smul _ _ := rfl

private def dualA2_2 (k : Type) [CommRing k] : DualElem (pathAlgA2 k) where
  toFun x := x.a2
  map_add _ _ := rfl
  map_smul _ _ := rfl

private def alphaA2 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  (⟨0, 0, 1⟩, dualZero (pathAlgA2 k))

private def betaA2 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  (⟨0, 0, 0⟩, dualA2_2 k)

private theorem dualA2_ext {k : Type} [CommRing k] (f g : DualElem (pathAlgA2 k))
    (h0 : f.toFun (show (pathAlgA2 k).Carrier from ⟨1, 0, 0⟩) =
          g.toFun (show (pathAlgA2 k).Carrier from ⟨1, 0, 0⟩))
    (h1 : f.toFun (show (pathAlgA2 k).Carrier from ⟨0, 1, 0⟩) =
          g.toFun (show (pathAlgA2 k).Carrier from ⟨0, 1, 0⟩))
    (h2 : f.toFun (show (pathAlgA2 k).Carrier from ⟨0, 0, 1⟩) =
          g.toFun (show (pathAlgA2 k).Carrier from ⟨0, 0, 1⟩)) :
    f = g := by
  cases f with
  | mk ff fa fs =>
    cases g with
    | mk gf ga gs =>
      simp only [DualElem.mk.injEq]
      funext x
      let b0 : (pathAlgA2 k).Carrier := (⟨1, 0, 0⟩ : ElemA2 k)
      let b1 : (pathAlgA2 k).Carrier := (⟨0, 1, 0⟩ : ElemA2 k)
      let b2 : (pathAlgA2 k).Carrier := (⟨0, 0, 1⟩ : ElemA2 k)
      have hx : x =
          (pathAlgA2 k).add ((pathAlgA2 k).add ((pathAlgA2 k).smul (show ElemA2 k from x).a0 b0)
            ((pathAlgA2 k).smul (show ElemA2 k from x).a1 b1))
            ((pathAlgA2 k).smul (show ElemA2 k from x).a2 b2) := by
        rcases x with ⟨x0, x1, x2⟩
        change (⟨x0, x1, x2⟩ : ElemA2 k) =
          ⟨x0 * 1 + x1 * 0 + x2 * 0, x0 * 0 + x1 * 1 + x2 * 0, x0 * 0 + x1 * 0 + x2 * 1⟩
        simp only [mul_one, mul_zero, add_zero, zero_add]
      rw [hx, fa, fa, fs, fs, fs, ga, ga, gs, gs, gs]
      have hb0 : ff b0 = gf b0 := h0
      have hb1 : ff b1 = gf b1 := h1
      have hb2 : ff b2 = gf b2 := h2
      rw [hb0, hb1, hb2]

private theorem decomp_A2 {k : Type} [CommRing k] (r : (trivialExt (pathAlgA2 k)).Carrier) :
    let Λ := trivialExt (pathAlgA2 k)
    let e1 := idemA2_1 k
    let e2 := idemA2_2 k
    let al := alphaA2 k
    let be := betaA2 k
    let c0 := r.2.toFun (show (pathAlgA2 k).Carrier from ⟨1, 0, 0⟩)
    let c1 := r.2.toFun (show (pathAlgA2 k).Carrier from ⟨0, 1, 0⟩)
    let c2 := r.2.toFun (show (pathAlgA2 k).Carrier from ⟨0, 0, 1⟩)
    r = Λ.add (Λ.add (Λ.add (Λ.smul r.1.a0 e1) (Λ.smul r.1.a1 e2)) (Λ.smul r.1.a2 al))
              (Λ.add (Λ.add (Λ.smul c0 (Λ.mul be al)) (Λ.smul c1 (Λ.mul al be))) (Λ.smul c2 be)) := by
  rcases r with ⟨⟨a0, a1, a2⟩, rf⟩
  apply Prod.ext
  · change (⟨a0, a1, a2⟩ : ElemA2 k) =
      ⟨a0 * 1 + a1 * 0 + a2 * 0 + (rf.toFun _ * (0 * 0) + rf.toFun _ * (0 * 0) + rf.toFun _ * 0),
       a0 * 0 + a1 * 1 + a2 * 0 + (rf.toFun _ * (0 * 0) + rf.toFun _ * (0 * 0) + rf.toFun _ * 0),
       a0 * 0 + a1 * 0 + a2 * 1 + (rf.toFun _ * (0 * 0 + 0 * 1) + rf.toFun _ * (1 * 0 + 0 * 0) + rf.toFun _ * 0)⟩
    simp only [mul_one, mul_zero, add_zero, zero_add]
  · apply dualA2_ext
    · dsimp [trivialExt, trivMul, idemA2_1, idemA2_2, alphaA2, betaA2,
        dualAdd, dualSmul, dualZero, dualLeftAct, dualRightAct, dualA2_2, pathAlgA2]
      simp only [mul_zero, mul_one, add_zero, zero_add]
    · dsimp [trivialExt, trivMul, idemA2_1, idemA2_2, alphaA2, betaA2,
        dualAdd, dualSmul, dualZero, dualLeftAct, dualRightAct, dualA2_2, pathAlgA2]
      simp only [mul_zero, mul_one, add_zero, zero_add]
    · dsimp [trivialExt, trivMul, idemA2_1, idemA2_2, alphaA2, betaA2,
        dualAdd, dualSmul, dualZero, dualLeftAct, dualRightAct, dualA2_2, pathAlgA2]
      simp only [mul_zero, mul_one, add_zero, zero_add]

private theorem rel_e1_sq (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_1 k) (idemA2_1 k) = idemA2_1 k := by
  apply Prod.ext
  · change (⟨1 * 1, 0 * 0, 0 * 1 + 0 * 0⟩ : ElemA2 k) = ⟨1, 0, 0⟩
    simp only [mul_one, mul_zero, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, idemA2_1, dualAdd, dualLeftAct, dualRightAct, dualZero]
     exact add_zero (0 : k))

private theorem rel_e2_sq (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_2 k) (idemA2_2 k) = idemA2_2 k := by
  apply Prod.ext
  · change (⟨0 * 0, 1 * 1, 0 * 0 + 1 * 0⟩ : ElemA2 k) = ⟨0, 1, 0⟩
    simp only [mul_one, mul_zero, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, idemA2_2, dualAdd, dualLeftAct, dualRightAct, dualZero]
     exact add_zero (0 : k))

private theorem rel_e1_e2 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_1 k) (idemA2_2 k) = (trivialExt (pathAlgA2 k)).zero := by
  apply Prod.ext
  · change (⟨1 * 0, 0 * 1, 0 * 0 + 0 * 0⟩ : ElemA2 k) = ⟨0, 0, 0⟩
    simp only [mul_zero, zero_mul, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, idemA2_1, idemA2_2, dualAdd, dualLeftAct, dualRightAct, dualZero]
     exact add_zero 0)

private theorem rel_e2_e1 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_2 k) (idemA2_1 k) = (trivialExt (pathAlgA2 k)).zero := by
  apply Prod.ext
  · change (⟨0 * 1, 1 * 0, 0 * 1 + 1 * 0⟩ : ElemA2 k) = ⟨0, 0, 0⟩
    simp only [mul_zero, zero_mul, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, idemA2_1, idemA2_2, dualAdd, dualLeftAct, dualRightAct, dualZero]
     exact add_zero 0)

private theorem rel_e2_al (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_2 k) (alphaA2 k) = alphaA2 k := by
  apply Prod.ext
  · change (⟨0 * 0, 1 * 0, 0 * 0 + 1 * 1⟩ : ElemA2 k) = ⟨0, 0, 1⟩
    simp only [mul_zero, mul_one, zero_add]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, idemA2_2, alphaA2, dualAdd, dualLeftAct, dualRightAct, dualZero]
     exact add_zero 0)

private theorem rel_e1_al (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_1 k) (alphaA2 k) = (trivialExt (pathAlgA2 k)).zero := by
  apply Prod.ext
  · change (⟨1 * 0, 0 * 0, 0 * 0 + 0 * 1⟩ : ElemA2 k) = ⟨0, 0, 0⟩
    simp only [mul_zero, zero_mul, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, idemA2_1, alphaA2, dualAdd, dualLeftAct, dualRightAct, dualZero]
     exact add_zero 0)

private theorem rel_al_e2 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (alphaA2 k) (idemA2_2 k) = (trivialExt (pathAlgA2 k)).zero := by
  apply Prod.ext
  · change (⟨0 * 0, 0 * 1, 1 * 0 + 0 * 0⟩ : ElemA2 k) = ⟨0, 0, 0⟩
    simp only [mul_zero, zero_mul, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, idemA2_2, alphaA2, dualAdd, dualLeftAct, dualRightAct, dualZero]
     exact add_zero 0)

private theorem rel_al_sq (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (alphaA2 k) (alphaA2 k) = (trivialExt (pathAlgA2 k)).zero := by
  apply Prod.ext
  · change (⟨0 * 0, 0 * 0, 1 * 0 + 0 * 1⟩ : ElemA2 k) = ⟨0, 0, 0⟩
    simp only [mul_zero, zero_mul, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, alphaA2, dualAdd, dualLeftAct, dualRightAct, dualZero]
     exact add_zero 0)

private theorem rel_e1_be (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_1 k) (betaA2 k) = betaA2 k := by
  apply Prod.ext
  · change (⟨1 * 0, 0 * 0, 0 * 0 + 0 * 0⟩ : ElemA2 k) = ⟨0, 0, 0⟩
    simp only [mul_zero, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, idemA2_1, betaA2, dualAdd, dualLeftAct, dualRightAct,
      dualZero, dualA2_2, pathAlgA2]
     simp only [mul_zero, mul_one, add_zero])

private theorem rel_e2_be (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (idemA2_2 k) (betaA2 k) = (trivialExt (pathAlgA2 k)).zero := by
  apply Prod.ext
  · change (⟨0 * 0, 1 * 0, 0 * 0 + 1 * 0⟩ : ElemA2 k) = ⟨0, 0, 0⟩
    simp only [mul_zero, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, idemA2_2, betaA2, dualAdd, dualLeftAct, dualRightAct,
      dualZero, dualA2_2, pathAlgA2]
     simp only [mul_zero, add_zero])

private theorem rel_be_e1 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (betaA2 k) (idemA2_1 k) = (trivialExt (pathAlgA2 k)).zero := by
  apply Prod.ext
  · change (⟨0 * 1, 0 * 0, 0 * 1 + 0 * 0⟩ : ElemA2 k) = ⟨0, 0, 0⟩
    simp only [zero_mul, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, idemA2_1, betaA2, dualAdd, dualLeftAct, dualRightAct,
      dualZero, dualA2_2, pathAlgA2]
     simp only [mul_zero, mul_one, add_zero])

private theorem rel_be_sq (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (betaA2 k) (betaA2 k) = (trivialExt (pathAlgA2 k)).zero := by
  apply Prod.ext
  · change (⟨0 * 0, 0 * 0, 0 * 0 + 0 * 0⟩ : ElemA2 k) = ⟨0, 0, 0⟩
    simp only [mul_zero, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, betaA2, dualAdd, dualLeftAct, dualRightAct,
      dualZero, dualA2_2, pathAlgA2]
     simp only [mul_zero, zero_mul, add_zero])

private theorem rel_al_be_al (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (alphaA2 k)
      ((trivialExt (pathAlgA2 k)).mul (betaA2 k) (alphaA2 k)) =
    (trivialExt (pathAlgA2 k)).zero := by
  apply Prod.ext
  · change (⟨0 * (0 * 0), 0 * (0 * 0), 1 * (0 * 0) + 0 * (0 * 0 + 0 * 1)⟩ : ElemA2 k) = ⟨0, 0, 0⟩
    simp only [mul_zero, zero_mul, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, alphaA2, betaA2, dualAdd, dualLeftAct, dualRightAct,
      dualZero, dualA2_2, pathAlgA2]
     simp only [mul_zero, mul_one, add_zero, zero_add])

private theorem rel_be_al_be (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (betaA2 k)
      ((trivialExt (pathAlgA2 k)).mul (alphaA2 k) (betaA2 k)) =
    (trivialExt (pathAlgA2 k)).zero := by
  apply Prod.ext
  · change (⟨0 * (0 * 0), 0 * (0 * 0), 0 * (0 * 0) + 0 * (1 * 0 + 0 * 0)⟩ : ElemA2 k) = ⟨0, 0, 0⟩
    simp only [mul_zero, add_zero]
  · apply dualA2_ext <;>
    (dsimp [trivialExt, trivMul, alphaA2, betaA2, dualAdd, dualLeftAct, dualRightAct,
      dualZero, dualA2_2, pathAlgA2]
     simp only [mul_zero, zero_mul, add_zero])

private theorem rigid_S1 (k : Type) [CommRing k] : IsRigid (simpleA2_1 k) := by
  intro E ses
  let Λ := trivialExt (pathAlgA2 k)
  rcases ses.proj_surjective (1 : k) with ⟨u, hu⟩
  let u' := E.act (idemA2_1 k) u
  have hpu' : ses.proj.toFun u' = (1 : k) := by
    dsimp [u']; rw [ses.proj.map_act, hu]; change (1 : k) * 1 = 1; exact one_mul 1
  have he1 : E.act (idemA2_1 k) u' = u' := by
    dsimp [u']; rw [← E.mul_act, rel_e1_sq]
  have he2 : E.act (idemA2_2 k) u' = E.zero := by
    dsimp [u']; rw [← E.mul_act, rel_e2_e1, mod_zero_act]
  have hal : E.act (alphaA2 k) u' = E.zero := by
    have hp : ses.proj.toFun (E.act (alphaA2 k) u') = (simpleA2_1 k).zero := by
      rw [ses.proj.map_act, hpu']; change (0 : k) * 1 = 0; exact zero_mul 1
    rcases (ses.exact _).mp hp with ⟨c, hc⟩
    calc
      E.act (alphaA2 k) u'
        = E.act (Λ.mul (idemA2_2 k) (alphaA2 k)) u' := by rw [rel_e2_al]
      _ = E.act (idemA2_2 k) (E.act (alphaA2 k) u') := E.mul_act _ _ _
      _ = E.act (idemA2_2 k) (ses.inj.toFun c) := by rw [← hc]
      _ = ses.inj.toFun ((simpleA2_1 k).act (idemA2_2 k) c) := (ses.inj.map_act _ _).symm
      _ = ses.inj.toFun (simpleA2_1 k).zero := by
            have hz : (simpleA2_1 k).act (idemA2_2 k) c = (simpleA2_1 k).zero := zero_mul (show k from c)
            rw [hz]
      _ = E.zero := modHom_map_zero ses.inj
  have hbe : E.act (betaA2 k) u' = E.zero := by
    dsimp [u']; rw [← E.mul_act, rel_be_e1, mod_zero_act]
  have hbeal : E.act (Λ.mul (betaA2 k) (alphaA2 k)) u' = E.zero := by
    rw [E.mul_act, hal, mod_act_zero]
  have halbe : E.act (Λ.mul (alphaA2 k) (betaA2 k)) u' = E.zero := by
    rw [E.mul_act, hbe, mod_act_zero]
  refine ⟨⟨fun c => kAct E c u', fun c d => kAct_add_left E c d u', fun r c => ?_⟩, ?_⟩
  · symm
    let ck : k := c
    calc
      E.act r (kAct E ck u')
        = E.act _ (kAct E ck u') := congrArg (fun t => E.act t (kAct E ck u')) (decomp_A2 r)
      _ = kAct E (r.1.a0 * ck) u' := by
          rw [E.add_act, E.add_act, E.add_act, E.add_act, E.add_act,
              act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
              act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
              act_kAct, act_kAct, act_kAct, act_kAct, act_kAct, act_kAct,
              he1, he2, hal, hbeal, halbe, hbe]
          simp only [kAct_zero_right, mod_add_zero, ← kAct_mul]
  · intro c
    let ck : k := c
    change ses.proj.toFun (kAct E ck u') = ck
    rw [modHom_kAct, hpu']
    change ck * 1 * 1 = ck
    rw [mul_one, mul_one]

private theorem rigid_S2 (k : Type) [CommRing k] : IsRigid (simpleA2_2 k) := by
  intro E ses
  let Λ := trivialExt (pathAlgA2 k)
  rcases ses.proj_surjective (1 : k) with ⟨u, hu⟩
  let u' := E.act (idemA2_2 k) u
  have hpu' : ses.proj.toFun u' = (1 : k) := by
    dsimp [u']; rw [ses.proj.map_act, hu]; change (1 : k) * 1 = 1; exact one_mul 1
  have he2 : E.act (idemA2_2 k) u' = u' := by
    dsimp [u']; rw [← E.mul_act, rel_e2_sq]
  have he1 : E.act (idemA2_1 k) u' = E.zero := by
    dsimp [u']; rw [← E.mul_act, rel_e1_e2, mod_zero_act]
  have hal : E.act (alphaA2 k) u' = E.zero := by
    dsimp [u']; rw [← E.mul_act, rel_al_e2, mod_zero_act]
  have hbe : E.act (betaA2 k) u' = E.zero := by
    have hp : ses.proj.toFun (E.act (betaA2 k) u') = (simpleA2_2 k).zero := by
      rw [ses.proj.map_act, hpu']; change (0 : k) * 1 = 0; exact zero_mul 1
    rcases (ses.exact _).mp hp with ⟨c, hc⟩
    calc
      E.act (betaA2 k) u'
        = E.act (Λ.mul (idemA2_1 k) (betaA2 k)) u' := by rw [rel_e1_be]
      _ = E.act (idemA2_1 k) (E.act (betaA2 k) u') := E.mul_act _ _ _
      _ = E.act (idemA2_1 k) (ses.inj.toFun c) := by rw [← hc]
      _ = ses.inj.toFun ((simpleA2_2 k).act (idemA2_1 k) c) := (ses.inj.map_act _ _).symm
      _ = ses.inj.toFun (simpleA2_2 k).zero := by
            have hz : (simpleA2_2 k).act (idemA2_1 k) c = (simpleA2_2 k).zero := zero_mul (show k from c)
            rw [hz]
      _ = E.zero := modHom_map_zero ses.inj
  have hbeal : E.act (Λ.mul (betaA2 k) (alphaA2 k)) u' = E.zero := by
    rw [E.mul_act, hal, mod_act_zero]
  have halbe : E.act (Λ.mul (alphaA2 k) (betaA2 k)) u' = E.zero := by
    rw [E.mul_act, hbe, mod_act_zero]
  refine ⟨⟨fun c => kAct E c u', fun c d => kAct_add_left E c d u', fun r c => ?_⟩, ?_⟩
  · symm
    let ck : k := c
    calc
      E.act r (kAct E ck u')
        = E.act _ (kAct E ck u') := congrArg (fun t => E.act t (kAct E ck u')) (decomp_A2 r)
      _ = kAct E (r.1.a1 * ck) u' := by
          rw [E.add_act, E.add_act, E.add_act, E.add_act, E.add_act,
              act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
              act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
              act_kAct, act_kAct, act_kAct, act_kAct, act_kAct, act_kAct,
              he1, he2, hal, hbeal, halbe, hbe]
          simp only [kAct_zero_right, E.zero_add, mod_add_zero, ← kAct_mul]
  · intro c
    let ck : k := c
    change ses.proj.toFun (kAct E ck u') = ck
    rw [modHom_kAct, hpu']
    change ck * 1 * 1 = ck
    rw [mul_one, mul_one]

private theorem rigid_M12 (k : Type) [CommRing k] : IsRigid (uniserial12 k) := by
  intro E ses
  let Λ := trivialExt (pathAlgA2 k)
  rcases ses.proj_surjective ((1 : k), (0 : k)) with ⟨u, hu⟩
  let u' := E.act (idemA2_1 k) u
  let v' := E.act (alphaA2 k) u'
  have hpu' : ses.proj.toFun u' = ((1 : k), (0 : k)) := by
    dsimp [u']; rw [ses.proj.map_act, hu]
    apply Prod.ext (one_mul 1)
    change 0 * 1 + 0 * 0 = 0; simp only [zero_mul, add_zero]
  have hpv' : ses.proj.toFun v' = ((0 : k), (1 : k)) := by
    dsimp [v']; rw [ses.proj.map_act, hpu']
    apply Prod.ext (zero_mul 1)
    change 1 * 1 + 0 * 0 = 1; simp only [one_mul, zero_mul, add_zero]
  have he1u : E.act (idemA2_1 k) u' = u' := by dsimp [u']; rw [← E.mul_act, rel_e1_sq]
  have he2u : E.act (idemA2_2 k) u' = E.zero := by dsimp [u']; rw [← E.mul_act, rel_e2_e1, mod_zero_act]
  have halu : E.act (alphaA2 k) u' = v' := rfl
  have hbeu : E.act (betaA2 k) u' = E.zero := by dsimp [u']; rw [← E.mul_act, rel_be_e1, mod_zero_act]
  have he1v : E.act (idemA2_1 k) v' = E.zero := by dsimp [v']; rw [← E.mul_act, rel_e1_al, mod_zero_act]
  have he2v : E.act (idemA2_2 k) v' = v' := by dsimp [v']; rw [← E.mul_act, rel_e2_al]
  have halv : E.act (alphaA2 k) v' = E.zero := by dsimp [v']; rw [← E.mul_act, rel_al_sq, mod_zero_act]
  have hbev : E.act (betaA2 k) v' = E.zero := by
    have hp : ses.proj.toFun (E.act (betaA2 k) v') = (uniserial12 k).zero := by
      rw [ses.proj.map_act, hpv']
      apply Prod.ext (zero_mul 0)
      change 0 * 0 + 0 * 1 = 0; simp only [zero_mul, add_zero]
    rcases (ses.exact _).mp hp with ⟨m, hc⟩
    have hy0 : m.2 = 0 := by
      have h1 : E.act (idemA2_1 k) (E.act (betaA2 k) v') = E.act (betaA2 k) v' := by
        rw [← E.mul_act, rel_e1_be]
      rw [← hc, ← ses.inj.map_act] at h1
      have h2 := ses.inj_injective _ _ h1
      have h3 := congrArg Prod.snd h2
      change 0 * m.1 + 0 * m.2 = m.2 at h3
      simp only [zero_mul, add_zero] at h3
      exact h3.symm
    have hx0 : m.1 = 0 := by
      have h1 : E.act (alphaA2 k) (E.act (betaA2 k) v') = E.zero := by
        dsimp [v']
        rw [← E.mul_act, ← E.mul_act, Λ.mul_assoc, rel_al_be_al, mod_zero_act]
      rw [← hc, ← ses.inj.map_act, ← modHom_map_zero ses.inj] at h1
      have h2 := ses.inj_injective _ _ h1
      have h3 := congrArg Prod.snd h2
      change 1 * m.1 + 0 * m.2 = 0 at h3
      simp only [one_mul, zero_mul, add_zero] at h3
      exact h3
    have hm0 : m = (uniserial12 k).zero := Prod.ext hx0 hy0
    rw [← hc, hm0]; exact modHom_map_zero ses.inj
  have hbealu : E.act (Λ.mul (betaA2 k) (alphaA2 k)) u' = E.zero := by
    rw [E.mul_act]; exact hbev
  have halbeu : E.act (Λ.mul (alphaA2 k) (betaA2 k)) u' = E.zero := by
    rw [E.mul_act, hbeu, mod_act_zero]
  have hbealv : E.act (Λ.mul (betaA2 k) (alphaA2 k)) v' = E.zero := by
    rw [E.mul_act, halv, mod_act_zero]
  have halbev : E.act (Λ.mul (alphaA2 k) (betaA2 k)) v' = E.zero := by
    rw [E.mul_act, hbev, mod_act_zero]
  refine ⟨⟨fun p => E.add (kAct E p.1 u') (kAct E p.2 v'), fun p q => ?_, fun r p => ?_⟩, ?_⟩
  · change E.add (kAct E (p.1 + q.1) u') (kAct E (p.2 + q.2) v') = _
    rw [kAct_add_left, kAct_add_left, E.add_assoc, ← E.add_assoc (kAct E q.1 u'),
        E.add_comm (kAct E q.1 u') (kAct E p.2 v'), E.add_assoc, ← E.add_assoc]
  · rw [E.act_add]
    have hact_u : E.act r (kAct E p.1 u') =
        E.add (kAct E (r.1.a0 * p.1) u') (kAct E (r.1.a2 * p.1) v') := by
      calc
        E.act r (kAct E p.1 u')
          = E.act _ (kAct E p.1 u') := congrArg (fun t => E.act t (kAct E p.1 u')) (decomp_A2 r)
        _ = E.add (kAct E (r.1.a0 * p.1) u') (kAct E (r.1.a2 * p.1) v') := by
            rw [E.add_act, E.add_act, E.add_act, E.add_act, E.add_act,
                act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
                act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
                act_kAct, act_kAct, act_kAct, act_kAct, act_kAct, act_kAct,
                he1u, he2u, halu, hbealu, halbeu, hbeu]
            simp only [kAct_zero_right, mod_add_zero, ← kAct_mul]
    have hact_v : E.act r (kAct E p.2 v') = kAct E (r.1.a1 * p.2) v' := by
      calc
        E.act r (kAct E p.2 v')
          = E.act _ (kAct E p.2 v') := congrArg (fun t => E.act t (kAct E p.2 v')) (decomp_A2 r)
        _ = kAct E (r.1.a1 * p.2) v' := by
            rw [E.add_act, E.add_act, E.add_act, E.add_act, E.add_act,
                act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
                act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
                act_kAct, act_kAct, act_kAct, act_kAct, act_kAct, act_kAct,
                he1v, he2v, halv, hbealv, halbev, hbev]
            simp only [kAct_zero_right, E.zero_add, mod_add_zero, ← kAct_mul]
    rw [hact_u, hact_v, E.add_assoc, ← kAct_add_left]
    rfl
  · intro ⟨x, y⟩
    rw [ses.proj.map_add]
    rw [modHom_kAct, modHom_kAct, hpu', hpv']
    apply Prod.ext
    · change x * 1 * 1 + y * 1 * 0 = x; simp only [mul_one, mul_zero, add_zero]
    · change (x * 0 * 1 + x * 1 * 0) + (y * 0 * 0 + y * 1 * 1) = y
      simp only [mul_zero, mul_one, add_zero, zero_add]

private theorem rigid_M21 (k : Type) [CommRing k] : IsRigid (uniserial21 k) := by
  intro E ses
  let Λ := trivialExt (pathAlgA2 k)
  rcases ses.proj_surjective ((1 : k), (0 : k)) with ⟨u, hu⟩
  let u' := E.act (idemA2_2 k) u
  let v' := E.act (betaA2 k) u'
  have hpu' : ses.proj.toFun u' = ((1 : k), (0 : k)) := by
    dsimp [u']; rw [ses.proj.map_act, hu]
    apply Prod.ext (one_mul 1)
    change 0 * 1 + 0 * 0 = 0; simp only [zero_mul, add_zero]
  have hpv' : ses.proj.toFun v' = ((0 : k), (1 : k)) := by
    dsimp [v']; rw [ses.proj.map_act, hpu']
    apply Prod.ext (zero_mul 1)
    change 1 * 1 + 0 * 0 = 1; simp only [one_mul, zero_mul, add_zero]
  have he2u : E.act (idemA2_2 k) u' = u' := by dsimp [u']; rw [← E.mul_act, rel_e2_sq]
  have he1u : E.act (idemA2_1 k) u' = E.zero := by dsimp [u']; rw [← E.mul_act, rel_e1_e2, mod_zero_act]
  have halu : E.act (alphaA2 k) u' = E.zero := by dsimp [u']; rw [← E.mul_act, rel_al_e2, mod_zero_act]
  have hbeu : E.act (betaA2 k) u' = v' := rfl
  have he1v : E.act (idemA2_1 k) v' = v' := by dsimp [v']; rw [← E.mul_act, rel_e1_be]
  have he2v : E.act (idemA2_2 k) v' = E.zero := by dsimp [v']; rw [← E.mul_act, rel_e2_be, mod_zero_act]
  have hbev : E.act (betaA2 k) v' = E.zero := by dsimp [v']; rw [← E.mul_act, rel_be_sq, mod_zero_act]
  have halv : E.act (alphaA2 k) v' = E.zero := by
    have hp : ses.proj.toFun (E.act (alphaA2 k) v') = (uniserial21 k).zero := by
      rw [ses.proj.map_act, hpv']
      apply Prod.ext (zero_mul 0)
      change 0 * 0 + 0 * 1 = 0; simp only [zero_mul, add_zero]
    rcases (ses.exact _).mp hp with ⟨m, hc⟩
    have hy0 : m.2 = 0 := by
      have h1 : E.act (idemA2_2 k) (E.act (alphaA2 k) v') = E.act (alphaA2 k) v' := by
        rw [← E.mul_act, rel_e2_al]
      rw [← hc, ← ses.inj.map_act] at h1
      have h2 := ses.inj_injective _ _ h1
      have h3 := congrArg Prod.snd h2
      change 0 * m.1 + 0 * m.2 = m.2 at h3
      simp only [zero_mul, add_zero] at h3
      exact h3.symm
    have hx0 : m.1 = 0 := by
      have h1 : E.act (betaA2 k) (E.act (alphaA2 k) v') = E.zero := by
        dsimp [v']
        rw [← E.mul_act, ← E.mul_act, Λ.mul_assoc, rel_be_al_be, mod_zero_act]
      rw [← hc, ← ses.inj.map_act, ← modHom_map_zero ses.inj] at h1
      have h2 := ses.inj_injective _ _ h1
      have h3 := congrArg Prod.snd h2
      change 1 * m.1 + 0 * m.2 = 0 at h3
      simp only [one_mul, zero_mul, add_zero] at h3
      exact h3
    have hm0 : m = (uniserial21 k).zero := Prod.ext hx0 hy0
    rw [← hc, hm0]; exact modHom_map_zero ses.inj
  have hbealu : E.act (Λ.mul (betaA2 k) (alphaA2 k)) u' = E.zero := by
    rw [E.mul_act, halu, mod_act_zero]
  have halbeu : E.act (Λ.mul (alphaA2 k) (betaA2 k)) u' = E.zero := by
    rw [E.mul_act]; exact halv
  have hbealv : E.act (Λ.mul (betaA2 k) (alphaA2 k)) v' = E.zero := by
    rw [E.mul_act, halv, mod_act_zero]
  have halbev : E.act (Λ.mul (alphaA2 k) (betaA2 k)) v' = E.zero := by
    rw [E.mul_act, hbev, mod_act_zero]
  refine ⟨⟨fun p => E.add (kAct E p.1 u') (kAct E p.2 v'), fun p q => ?_, fun r p => ?_⟩, ?_⟩
  · change E.add (kAct E (p.1 + q.1) u') (kAct E (p.2 + q.2) v') = _
    rw [kAct_add_left, kAct_add_left, E.add_assoc, ← E.add_assoc (kAct E q.1 u'),
        E.add_comm (kAct E q.1 u') (kAct E p.2 v'), E.add_assoc, ← E.add_assoc]
  · rw [E.act_add]
    have hact_u : E.act r (kAct E p.1 u') =
        E.add (kAct E (r.1.a1 * p.1) u')
              (kAct E (r.2.toFun (show (pathAlgA2 k).Carrier from ⟨0, 0, 1⟩) * p.1) v') := by
      calc
        E.act r (kAct E p.1 u')
          = E.act _ (kAct E p.1 u') := congrArg (fun t => E.act t (kAct E p.1 u')) (decomp_A2 r)
        _ = E.add (kAct E (r.1.a1 * p.1) u')
              (kAct E (r.2.toFun (show (pathAlgA2 k).Carrier from ⟨0, 0, 1⟩) * p.1) v') := by
            rw [E.add_act, E.add_act, E.add_act, E.add_act, E.add_act,
                act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
                act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
                act_kAct, act_kAct, act_kAct, act_kAct, act_kAct, act_kAct,
                he1u, he2u, halu, hbealu, halbeu, hbeu]
            simp only [kAct_zero_right, E.zero_add, mod_add_zero, ← kAct_mul]
    have hact_v : E.act r (kAct E p.2 v') = kAct E (r.1.a0 * p.2) v' := by
      calc
        E.act r (kAct E p.2 v')
          = E.act _ (kAct E p.2 v') := congrArg (fun t => E.act t (kAct E p.2 v')) (decomp_A2 r)
        _ = kAct E (r.1.a0 * p.2) v' := by
            rw [E.add_act, E.add_act, E.add_act, E.add_act, E.add_act,
                act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
                act_smul_eq_kAct, act_smul_eq_kAct, act_smul_eq_kAct,
                act_kAct, act_kAct, act_kAct, act_kAct, act_kAct, act_kAct,
                he1v, he2v, halv, hbealv, halbev, hbev]
            simp only [kAct_zero_right, mod_add_zero, ← kAct_mul]
    rw [hact_u, hact_v, E.add_assoc, ← kAct_add_left]
    rfl
  · intro ⟨x, y⟩
    rw [ses.proj.map_add]
    rw [modHom_kAct, modHom_kAct, hpu', hpv']
    apply Prod.ext
    · change x * 1 * 1 + y * 1 * 0 = x; simp only [mul_one, mul_zero, add_zero]
    · change (x * 0 * 1 + x * 1 * 0) + (y * 0 * 0 + y * 1 * 1) = y
      simp only [mul_zero, mul_one, add_zero, zero_add]

private theorem part4 (k : Type) [CommRing k] :
    DualSeparates (pathAlgA2 k) ∧
    IsRigid (simpleA2_1 k) ∧
    IsRigid (simpleA2_2 k) ∧
    IsRigid (uniserial12 k) ∧
    IsRigid (uniserial21 k) ∧
    IsRigid (projMod (trivialExt (pathAlgA2 k)) (idemA2_1 k)) ∧
    IsRigid (projMod (trivialExt (pathAlgA2 k)) (idemA2_2 k)) := by
  refine ⟨?_, rigid_S1 k, rigid_S2 k, rigid_M12 k, rigid_M21 k, ?_, ?_⟩
  · intro ⟨a0, a1, a2⟩ h
    have h0 : a0 = 0 := h (dualA2_0 k)
    have h1 : a1 = 0 := h (dualA2_1 k)
    have h2 : a2 = 0 := h (dualA2_2 k)
    subst h0; subst h1; subst h2; rfl
  · intro E ses
    exact part2 k (trivialExt (pathAlgA2 k)) (idemA2_1 k) (rel_e1_sq k) _ E ses
  · intro E ses
    exact part2 k (trivialExt (pathAlgA2 k)) (idemA2_2 k) (rel_e2_sq k) _ E ses

end OMA.P_mo_261749

/-- Complete proof of `OMA.S_mo_261749.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_261749.main :=
  ⟨OMA.P_mo_261749.part1,
   OMA.P_mo_261749.part2,
   OMA.P_mo_261749.part3,
   OMA.P_mo_261749.part4⟩
