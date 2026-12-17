/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import OMAStatements.S_mo_207744

/-!
# Proof of `mo-207744`: Smoothability of Torsion-Free Sheaves on an Irreducible Nodal Curve

We prove `OMA.S_mo_207744.main` in two parts:
1. **Local nodal smoothing**: We show `nodeMaximalIdeal k` is not cyclic over `nodalSubring k`,
   and construct the explicit `k[t]`-free (hence `k[t]`-flat) family `NodalFamily k` with
   `nodalSubring k`-action `(p, q) • (f, g) = (p f, q g - t q.divX f(0))`. Its specialization
   at `t = 0` is isomorphic to `nodeMaximalIdeal k`, while for every `c ≠ 0` its specialization
   at `t = c` is isomorphic to `nodalSubring k`.
2. **Global generalized parabolic smoothing**: For any infinite field `k`, rank `r`, and glueing
   `(A₁, A₂)`, we deform via `P₁ = (-A₁).charmatrix` and `P₂ = (-A₂).charmatrix`. Their product
   of determinants `(-A₁).charpoly * (-A₂).charpoly` is monic of degree `2 r`, so outside a
   finite root set `S` (`S.card ≤ 2 r`) every fiber `(P₁(t), P₂(t))` is a locally free glueing.
-/

namespace OMA.S_mo_207744.Proof

private theorem nodal_coeff_zero {k : Type} [Field k] (r : nodalSubring k) :
    r.1.1.coeff 0 = r.1.2.coeff 0 := by
  have h : r.1.1.eval 0 = r.1.2.eval 0 := r.2
  simpa [Polynomial.coeff_zero_eq_eval_zero] using h

private theorem ideal_coeff_zero {k : Type} [Field k] (u : nodeMaximalIdeal k) :
    u.1.1.1.coeff 0 = 0 ∧ u.1.1.2.coeff 0 = 0 := by
  have h1 : u.1.1.1.eval 0 = 0 := u.2
  have h1c : u.1.1.1.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using h1
  exact ⟨h1c, (nodal_coeff_zero u.1).symm.trans h1c⟩

private theorem nodeMaximalIdeal_not_cyclic (k : Type) [Field k] :
    ¬ ∃ m : nodeMaximalIdeal k,
      ∀ u : nodeMaximalIdeal k, ∃ r : nodalSubring k, r • m = u := by
  rintro ⟨m, hm⟩
  let xElem : nodeMaximalIdeal k :=
    ⟨⟨(Polynomial.X, 0), by simp [nodalSubring]⟩, by simp [nodeMaximalIdeal]⟩
  let yElem : nodeMaximalIdeal k :=
    ⟨⟨(0, Polynomial.X), by simp [nodalSubring]⟩, by simp [nodeMaximalIdeal]⟩
  rcases hm xElem with ⟨r1, hr1⟩
  rcases hm yElem with ⟨r2, hr2⟩
  have hr1_fst : r1.1.1 * m.1.1.1 = Polynomial.X := by
    have h := congrArg (fun u : nodeMaximalIdeal k => u.1.1.1) hr1
    simpa [xElem] using h
  have hr2_fst : r2.1.1 * m.1.1.1 = 0 := by
    have h := congrArg (fun u : nodeMaximalIdeal k => u.1.1.1) hr2
    simpa [yElem] using h
  have hr2_snd : r2.1.2 * m.1.1.2 = Polynomial.X := by
    have h := congrArg (fun u : nodeMaximalIdeal k => u.1.1.2) hr2
    simpa [yElem] using h
  have hm1_ne : m.1.1.1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr1_fst
    exact Polynomial.X_ne_zero hr1_fst.symm
  have hr2_1_zero : r2.1.1 = 0 := (mul_eq_zero.mp hr2_fst).resolve_right hm1_ne
  have hr2_2_c0 : r2.1.2.coeff 0 = 0 := by
    rw [← nodal_coeff_zero r2, hr2_1_zero, Polynomial.coeff_zero]
  have hm2_c0 : m.1.1.2.coeff 0 = 0 := (ideal_coeff_zero m).2
  have hc : (r2.1.2 * m.1.1.2).coeff 1 = 0 := by
    simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hr2_2_c0, hm2_c0]
  rw [hr2_snd, Polynomial.coeff_X_one] at hc
  exact one_ne_zero hc

private theorem divX_X_mul {k : Type} [Field k] (p : Polynomial k) :
    (Polynomial.X * p).divX = p := by
  ext n
  simp [Polynomial.coeff_divX]

private theorem divX_sub_eq {k : Type} [Field k] (p q : Polynomial k) :
    (p - q).divX = p.divX - q.divX := by
  ext n
  simp [Polynomial.coeff_divX]

private theorem divX_mul_eq {k : Type} [Field k] (q q' : Polynomial k) :
    (q * q').divX = q * q'.divX + Polynomial.C (q'.coeff 0) * q.divX := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := k))
  have h1 := Polynomial.X_mul_divX_add (q * q')
  have h2 := Polynomial.X_mul_divX_add q
  have h3 := Polynomial.X_mul_divX_add q'
  have h0 : (q * q').coeff 0 = q.coeff 0 * q'.coeff 0 := by
    rw [Polynomial.mul_coeff_zero]
  have hsum : Polynomial.X * (q * q').divX + Polynomial.C ((q * q').coeff 0) =
      Polynomial.X * (q * q'.divX + Polynomial.C (q'.coeff 0) * q.divX) +
        Polynomial.C ((q * q').coeff 0) := by
    rw [h1, h0, map_mul]
    calc
      q * q' = q * (Polynomial.X * q'.divX + Polynomial.C (q'.coeff 0)) := by rw [h3]
      _ = Polynomial.X * (q * q'.divX) + Polynomial.C (q'.coeff 0) * q := by ring
      _ = Polynomial.X * (q * q'.divX) +
            Polynomial.C (q'.coeff 0) * (Polynomial.X * q.divX + Polynomial.C (q.coeff 0)) := by
          rw [h2]
      _ = Polynomial.X * (q * q'.divX + Polynomial.C (q'.coeff 0) * q.divX) +
            Polynomial.C (q.coeff 0) * Polynomial.C (q'.coeff 0) := by ring
  exact add_right_cancel hsum

private structure NodalFamily (k : Type) [Field k] where
  fst : Polynomial (Polynomial k)
  snd : Polynomial (Polynomial k)

private structure NodalFiber (k : Type) [Field k] (c : k) where
  fst : Polynomial k
  snd : Polynomial k

private theorem NodalFamily.ext {k : Type} [Field k] {a b : NodalFamily k}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; congr

private theorem NodalFiber.ext {k : Type} [Field k] {c : k} {a b : NodalFiber k c}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; congr

private noncomputable instance instAddCommGroupNodalFamily (k : Type) [Field k] :
    AddCommGroup (NodalFamily k) where
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul n a := ⟨n • a.fst, n • a.snd⟩
  add_assoc _ _ _ := NodalFamily.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := NodalFamily.ext (zero_add _) (zero_add _)
  add_zero _ := NodalFamily.ext (add_zero _) (add_zero _)
  add_comm _ _ := NodalFamily.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := NodalFamily.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := NodalFamily.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := NodalFamily.ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ _ _ := NodalFamily.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := NodalFamily.ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n a := NodalFamily.ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := NodalFamily.ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)

private noncomputable instance instAddCommGroupNodalFiber (k : Type) [Field k] (c : k) :
    AddCommGroup (NodalFiber k c) where
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul n a := ⟨n • a.fst, n • a.snd⟩
  add_assoc _ _ _ := NodalFiber.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := NodalFiber.ext (zero_add _) (zero_add _)
  add_zero _ := NodalFiber.ext (add_zero _) (add_zero _)
  add_comm _ _ := NodalFiber.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := NodalFiber.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := NodalFiber.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := NodalFiber.ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ _ _ := NodalFiber.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := NodalFiber.ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n a := NodalFiber.ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := NodalFiber.ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)

private noncomputable instance instModulePolyNodalFamily (k : Type) [Field k] :
    Module (Polynomial k) (NodalFamily k) where
  smul p a := ⟨p • a.fst, p • a.snd⟩
  one_smul _ := NodalFamily.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := NodalFamily.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := NodalFamily.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := NodalFamily.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := NodalFamily.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := NodalFamily.ext (zero_smul _ _) (zero_smul _ _)

private noncomputable def familyEquivProd (k : Type) [Field k] :
    NodalFamily k ≃ₗ[Polynomial k] (Polynomial (Polynomial k) × Polynomial (Polynomial k)) where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by cases p; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem nodalFamily_flat (k : Type) [Field k] :
    Module.Flat (Polynomial k) (NodalFamily k) := by
  have _ : Module.Free (Polynomial k) (NodalFamily k) :=
    Module.Free.of_equiv (familyEquivProd k).symm
  exact Module.Flat.of_free

private theorem family_mul_smul_snd {k : Type} [Field k]
    (r s : nodalSubring k) (f g : Polynomial (Polynomial k)) :
    (r.1.2 * s.1.2).map Polynomial.C * g -
      Polynomial.C (Polynomial.X : Polynomial k) *
        ((r.1.2 * s.1.2).divX.map Polynomial.C * Polynomial.C (f.coeff 0)) =
    r.1.2.map Polynomial.C *
      (s.1.2.map Polynomial.C * g -
        Polynomial.C (Polynomial.X : Polynomial k) *
          (s.1.2.divX.map Polynomial.C * Polynomial.C (f.coeff 0))) -
      Polynomial.C (Polynomial.X : Polynomial k) *
        (r.1.2.divX.map Polynomial.C *
          Polynomial.C ((s.1.1.map Polynomial.C * f).coeff 0)) := by
  have hsc : s.1.1.coeff 0 = s.1.2.coeff 0 := nodal_coeff_zero s
  have hf0 : (s.1.1.map Polynomial.C * f).coeff 0 =
      Polynomial.C (s.1.2.coeff 0) * f.coeff 0 := by
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_map, hsc]
  have hdiv : (r.1.2 * s.1.2).divX.map Polynomial.C =
      r.1.2.map Polynomial.C * s.1.2.divX.map Polynomial.C +
        Polynomial.C (Polynomial.C (s.1.2.coeff 0)) * r.1.2.divX.map Polynomial.C := by
    rw [divX_mul_eq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
  have hid : ∀ {A : Type} [CommRing A] (R2 S2 Rd Sd T F0 C0 g0 : A),
      (R2 * S2) * g0 - T * ((R2 * Sd + C0 * Rd) * F0) =
        R2 * (S2 * g0 - T * (Sd * F0)) - T * (Rd * (C0 * F0)) := by
    intro A _ R2 S2 Rd Sd T F0 C0 g0
    ring
  rw [Polynomial.map_mul, hdiv, hf0, map_mul]
  exact hid _ _ _ _ _ _ _ _

private noncomputable instance instModuleNodalFamily (k : Type) [Field k] :
    Module (nodalSubring k) (NodalFamily k) where
  smul r a :=
    ⟨r.1.1.map Polynomial.C * a.fst,
     r.1.2.map Polynomial.C * a.snd -
       Polynomial.C (Polynomial.X : Polynomial k) *
         (r.1.2.divX.map Polynomial.C * Polynomial.C (a.fst.coeff 0))⟩
  one_smul a := by
    apply NodalFamily.ext
    · change (1 : Polynomial k).map Polynomial.C * a.fst = a.fst
      simp
    · change (1 : Polynomial k).map Polynomial.C * a.snd -
        Polynomial.C (Polynomial.X : Polynomial k) *
          ((1 : Polynomial k).divX.map Polynomial.C * Polynomial.C (a.fst.coeff 0)) = a.snd
      simp
  mul_smul r s a := by
    apply NodalFamily.ext
    · change (r.1.1 * s.1.1).map Polynomial.C * a.fst =
        r.1.1.map Polynomial.C * (s.1.1.map Polynomial.C * a.fst)
      rw [Polynomial.map_mul, mul_assoc]
    · exact family_mul_smul_snd r s a.fst a.snd
  smul_zero r := by
    apply NodalFamily.ext
    · change r.1.1.map Polynomial.C * 0 = 0
      simp
    · change r.1.2.map Polynomial.C * 0 -
        Polynomial.C (Polynomial.X : Polynomial k) *
          (r.1.2.divX.map Polynomial.C * Polynomial.C ((0 : Polynomial (Polynomial k)).coeff 0)) = 0
      simp
  smul_add r a b := by
    apply NodalFamily.ext
    · change r.1.1.map Polynomial.C * (a.fst + b.fst) =
        r.1.1.map Polynomial.C * a.fst + r.1.1.map Polynomial.C * b.fst
      exact mul_add _ _ _
    · change r.1.2.map Polynomial.C * (a.snd + b.snd) -
        Polynomial.C (Polynomial.X : Polynomial k) *
          (r.1.2.divX.map Polynomial.C * Polynomial.C ((a.fst + b.fst).coeff 0)) =
        (r.1.2.map Polynomial.C * a.snd -
          Polynomial.C (Polynomial.X : Polynomial k) *
            (r.1.2.divX.map Polynomial.C * Polynomial.C (a.fst.coeff 0))) +
        (r.1.2.map Polynomial.C * b.snd -
          Polynomial.C (Polynomial.X : Polynomial k) *
            (r.1.2.divX.map Polynomial.C * Polynomial.C (b.fst.coeff 0)))
      rw [Polynomial.coeff_add, map_add, mul_add, mul_add, mul_add, sub_add_sub_comm]
  add_smul r s a := by
    apply NodalFamily.ext
    · change (r.1.1 + s.1.1).map Polynomial.C * a.fst =
        r.1.1.map Polynomial.C * a.fst + s.1.1.map Polynomial.C * a.fst
      rw [Polynomial.map_add, add_mul]
    · change (r.1.2 + s.1.2).map Polynomial.C * a.snd -
        Polynomial.C (Polynomial.X : Polynomial k) *
          ((r.1.2 + s.1.2).divX.map Polynomial.C * Polynomial.C (a.fst.coeff 0)) =
        (r.1.2.map Polynomial.C * a.snd -
          Polynomial.C (Polynomial.X : Polynomial k) *
            (r.1.2.divX.map Polynomial.C * Polynomial.C (a.fst.coeff 0))) +
        (s.1.2.map Polynomial.C * a.snd -
          Polynomial.C (Polynomial.X : Polynomial k) *
            (s.1.2.divX.map Polynomial.C * Polynomial.C (a.fst.coeff 0)))
      rw [Polynomial.map_add, Polynomial.divX_add, Polynomial.map_add, add_mul, add_mul, mul_add,
        sub_add_sub_comm]
  zero_smul a := by
    apply NodalFamily.ext
    · change (0 : Polynomial k).map Polynomial.C * a.fst = 0
      simp
    · change (0 : Polynomial k).map Polynomial.C * a.snd -
        Polynomial.C (Polynomial.X : Polynomial k) *
          ((0 : Polynomial k).divX.map Polynomial.C * Polynomial.C (a.fst.coeff 0)) = 0
      simp

private instance instSMulCommClassNodalFamily (k : Type) [Field k] :
    SMulCommClass (Polynomial k) (nodalSubring k) (NodalFamily k) where
  smul_comm p r a := by
    apply NodalFamily.ext
    · change p • (r.1.1.map Polynomial.C * a.fst) = r.1.1.map Polynomial.C * (p • a.fst)
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, mul_left_comm]
    · change p • (r.1.2.map Polynomial.C * a.snd -
        Polynomial.C (Polynomial.X : Polynomial k) *
          (r.1.2.divX.map Polynomial.C * Polynomial.C (a.fst.coeff 0))) =
        r.1.2.map Polynomial.C * (p • a.snd) -
          Polynomial.C (Polynomial.X : Polynomial k) *
            (r.1.2.divX.map Polynomial.C * Polynomial.C ((p • a.fst).coeff 0))
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.coeff_smul,
        smul_eq_mul, map_mul, mul_sub, mul_left_comm (Polynomial.C p) (r.1.2.map Polynomial.C),
        mul_left_comm (Polynomial.C p) (Polynomial.C (Polynomial.X : Polynomial k)),
        mul_left_comm (Polynomial.C p) (r.1.2.divX.map Polynomial.C)]

private noncomputable instance instModuleNodalFiber (k : Type) [Field k] (c : k) :
    Module (nodalSubring k) (NodalFiber k c) where
  smul r v :=
    ⟨r.1.1 * v.fst,
     r.1.2 * v.snd - Polynomial.C c * (r.1.2.divX * Polynomial.C (v.fst.coeff 0))⟩
  one_smul v := by
    apply NodalFiber.ext
    · change (1 : Polynomial k) * v.fst = v.fst
      simp
    · change (1 : Polynomial k) * v.snd -
        Polynomial.C c * ((1 : Polynomial k).divX * Polynomial.C (v.fst.coeff 0)) = v.snd
      simp
  mul_smul r s v := by
    apply NodalFiber.ext
    · change (r.1.1 * s.1.1) * v.fst = r.1.1 * (s.1.1 * v.fst)
      exact mul_assoc _ _ _
    · have hsc : s.1.1.coeff 0 = s.1.2.coeff 0 := nodal_coeff_zero s
      have hf0 : (s.1.1 * v.fst).coeff 0 = s.1.2.coeff 0 * v.fst.coeff 0 := by
        rw [Polynomial.mul_coeff_zero, hsc]
      change (r.1.2 * s.1.2) * v.snd -
        Polynomial.C c * ((r.1.2 * s.1.2).divX * Polynomial.C (v.fst.coeff 0)) =
        r.1.2 * (s.1.2 * v.snd - Polynomial.C c * (s.1.2.divX * Polynomial.C (v.fst.coeff 0))) -
          Polynomial.C c * (r.1.2.divX * Polynomial.C ((s.1.1 * v.fst).coeff 0))
      rw [divX_mul_eq, hf0, map_mul]
      ring
  smul_zero r := by
    apply NodalFiber.ext
    · change r.1.1 * 0 = 0
      simp
    · change r.1.2 * 0 - Polynomial.C c * (r.1.2.divX * Polynomial.C ((0 : Polynomial k).coeff 0)) = 0
      simp
  smul_add r v1 v2 := by
    apply NodalFiber.ext
    · change r.1.1 * (v1.fst + v2.fst) = r.1.1 * v1.fst + r.1.1 * v2.fst
      exact mul_add _ _ _
    · change r.1.2 * (v1.snd + v2.snd) -
        Polynomial.C c * (r.1.2.divX * Polynomial.C ((v1.fst + v2.fst).coeff 0)) =
        (r.1.2 * v1.snd - Polynomial.C c * (r.1.2.divX * Polynomial.C (v1.fst.coeff 0))) +
        (r.1.2 * v2.snd - Polynomial.C c * (r.1.2.divX * Polynomial.C (v2.fst.coeff 0)))
      rw [Polynomial.coeff_add, map_add]
      ring
  add_smul r s v := by
    apply NodalFiber.ext
    · change (r.1.1 + s.1.1) * v.fst = r.1.1 * v.fst + s.1.1 * v.fst
      exact add_mul _ _ _
    · change (r.1.2 + s.1.2) * v.snd -
        Polynomial.C c * ((r.1.2 + s.1.2).divX * Polynomial.C (v.fst.coeff 0)) =
        (r.1.2 * v.snd - Polynomial.C c * (r.1.2.divX * Polynomial.C (v.fst.coeff 0))) +
        (s.1.2 * v.snd - Polynomial.C c * (s.1.2.divX * Polynomial.C (v.fst.coeff 0)))
      rw [Polynomial.divX_add]
      ring
  zero_smul v := by
    apply NodalFiber.ext
    · change (0 : Polynomial k) * v.fst = 0
      simp
    · change (0 : Polynomial k) * v.snd -
        Polynomial.C c * ((0 : Polynomial k).divX * Polynomial.C (v.fst.coeff 0)) = 0
      simp

private theorem map_eval_map_C {k : Type} [Field k] (c : k) (p : Polynomial k) :
    (p.map Polynomial.C).map (Polynomial.evalRingHom c) = p := by
  rw [Polynomial.map_map]
  have hcomp : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id k := by
    ext x
    simp
  rw [hcomp, Polynomial.map_id]

private noncomputable def specMap (k : Type) [Field k] (c : k) :
    NodalFamily k →ₗ[nodalSubring k] NodalFiber k c where
  toFun m := ⟨m.fst.map (Polynomial.evalRingHom c), m.snd.map (Polynomial.evalRingHom c)⟩
  map_add' a b := NodalFiber.ext (Polynomial.map_add _) (Polynomial.map_add _)
  map_smul' r a := by
    apply NodalFiber.ext
    · change (r.1.1.map Polynomial.C * a.fst).map (Polynomial.evalRingHom c) =
        r.1.1 * a.fst.map (Polynomial.evalRingHom c)
      rw [Polynomial.map_mul, map_eval_map_C]
    · change (r.1.2.map Polynomial.C * a.snd -
        Polynomial.C (Polynomial.X : Polynomial k) *
          (r.1.2.divX.map Polynomial.C * Polynomial.C (a.fst.coeff 0))).map
        (Polynomial.evalRingHom c) =
        r.1.2 * a.snd.map (Polynomial.evalRingHom c) -
          Polynomial.C c * (r.1.2.divX * Polynomial.C ((a.fst.map (Polynomial.evalRingHom c)).coeff 0))
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        map_eval_map_C, map_eval_map_C, Polynomial.map_C, Polynomial.map_C,
        Polynomial.coeff_map]
      simp

private theorem specMap_surjective (k : Type) [Field k] (c : k) :
    Function.Surjective (specMap k c) := by
  intro v
  refine ⟨⟨v.fst.map Polynomial.C, v.snd.map Polynomial.C⟩, ?_⟩
  exact NodalFiber.ext (map_eval_map_C c v.fst) (map_eval_map_C c v.snd)

private theorem poly_map_eval_eq_zero_iff {k : Type} [Field k] (c : k)
    (f : Polynomial (Polynomial k)) :
    f.map (Polynomial.evalRingHom c) = 0 ↔
      ∃ g : Polynomial (Polynomial k), (Polynomial.X - Polynomial.C c) • g = f := by
  constructor
  · intro hf
    let d : Polynomial k := Polynomial.X - Polynomial.C c
    have hd : d.Monic := Polynomial.monic_X_sub_C c
    let g : Polynomial (Polynomial k) :=
      f.sum (fun i a => Polynomial.monomial i (a /ₘ d))
    refine ⟨g, ?_⟩
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_smul, smul_eq_mul]
    have hg_coeff : g.coeff i = f.coeff i /ₘ d := by
      simp only [g, Polynomial.sum, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      by_cases hi : i ∈ f.support
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        have hf0 : f.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        rw [hf0, Polynomial.zero_divByMonic]
    rw [hg_coeff]
    have hev : (f.coeff i).eval c = 0 := by
      have hc := congrArg (fun p : Polynomial k => p.coeff i) hf
      simpa [Polynomial.coeff_map] using hc
    have hdvd : d ∣ f.coeff i := Polynomial.dvd_iff_isRoot.mpr hev
    have hrem : f.coeff i %ₘ d = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hd).mpr hdvd
    have hdiv := Polynomial.modByMonic_add_div (f.coeff i) d
    rw [hrem, zero_add] at hdiv
    exact hdiv
  · rintro ⟨g, rfl⟩
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_smul, smul_eq_mul]
    simp

private theorem specMap_ker_iff (k : Type) [Field k] (c : k) (m : NodalFamily k) :
    specMap k c m = 0 ↔ ∃ n : NodalFamily k, (Polynomial.X - Polynomial.C c) • n = m := by
  constructor
  · intro h
    have hf : m.fst.map (Polynomial.evalRingHom c) = 0 := congrArg NodalFiber.fst h
    have hg : m.snd.map (Polynomial.evalRingHom c) = 0 := congrArg NodalFiber.snd h
    rcases (poly_map_eval_eq_zero_iff c m.fst).mp hf with ⟨f', hf'⟩
    rcases (poly_map_eval_eq_zero_iff c m.snd).mp hg with ⟨g', hg'⟩
    exact ⟨⟨f', g'⟩, NodalFamily.ext hf' hg'⟩
  · rintro ⟨n, h⟩
    have hf : (Polynomial.X - Polynomial.C c) • n.fst = m.fst := congrArg NodalFamily.fst h
    have hg : (Polynomial.X - Polynomial.C c) • n.snd = m.snd := congrArg NodalFamily.snd h
    have hf0 : m.fst.map (Polynomial.evalRingHom c) = 0 :=
      (poly_map_eval_eq_zero_iff c m.fst).mpr ⟨n.fst, hf⟩
    have hg0 : m.snd.map (Polynomial.evalRingHom c) = 0 :=
      (poly_map_eval_eq_zero_iff c m.snd).mpr ⟨n.snd, hg⟩
    exact NodalFiber.ext hf0 hg0

private noncomputable def fiberZeroEquivIdeal (k : Type) [Field k] :
    NodalFiber k 0 ≃ₗ[nodalSubring k] nodeMaximalIdeal k where
  toFun v :=
    ⟨⟨(Polynomial.X * v.fst, Polynomial.X * v.snd), by simp [nodalSubring]⟩,
      by simp [nodeMaximalIdeal]⟩
  invFun u := ⟨u.1.1.1.divX, u.1.1.2.divX⟩
  left_inv v := NodalFiber.ext (divX_X_mul v.fst) (divX_X_mul v.snd)
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    rcases ideal_coeff_zero u with ⟨h1, h2⟩
    have hx1 : Polynomial.X * u.1.1.1.divX = u.1.1.1 := by
      have := Polynomial.X_mul_divX_add u.1.1.1
      rw [h1, map_zero, add_zero] at this
      exact this
    have hx2 : Polynomial.X * u.1.1.2.divX = u.1.1.2 := by
      have := Polynomial.X_mul_divX_add u.1.1.2
      rw [h2, map_zero, add_zero] at this
      exact this
    exact Prod.ext hx1 hx2
  map_add' v1 v2 := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  map_smul' r v := by
    apply Subtype.ext
    apply Subtype.ext
    change (Polynomial.X * (r.1.1 * v.fst),
      Polynomial.X * (r.1.2 * v.snd - Polynomial.C (0 : k) * (r.1.2.divX * Polynomial.C (v.fst.coeff 0)))) =
      (r.1.1 * (Polynomial.X * v.fst), r.1.2 * (Polynomial.X * v.snd))
    simp only [map_zero, zero_mul, sub_zero]
    exact Prod.ext (by ring) (by ring)

private theorem ringEquivFiber_right_inv {k : Type} [Field k] (c : k) (hc : c ≠ 0)
    (f g : Polynomial k) :
    -(Polynomial.C c *
      (Polynomial.C (f.coeff 0) - Polynomial.C c⁻¹ * (Polynomial.X * g)).divX) = g := by
  have hdiv : (Polynomial.C (f.coeff 0) - Polynomial.C c⁻¹ * (Polynomial.X * g)).divX =
      -(Polynomial.C c⁻¹ * g) := by
    rw [divX_sub_eq, Polynomial.divX_C, zero_sub, mul_left_comm, divX_X_mul]
  rw [hdiv, mul_neg, neg_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

private noncomputable def ringEquivFiberNeZero (k : Type) [Field k] (c : k) (hc : c ≠ 0) :
    nodalSubring k ≃ₗ[nodalSubring k] NodalFiber k c where
  toFun r := ⟨r.1.1, -(Polynomial.C c * r.1.2.divX)⟩
  invFun v :=
    ⟨(v.fst, Polynomial.C (v.fst.coeff 0) - Polynomial.C c⁻¹ * (Polynomial.X * v.snd)), by
      change v.fst.eval 0 =
        (Polynomial.C (v.fst.coeff 0) - Polynomial.C c⁻¹ * (Polynomial.X * v.snd)).eval 0
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, mul_zero,
        sub_zero]⟩
  left_inv r := by
    apply Subtype.ext
    have hr0 : r.1.1.coeff 0 = r.1.2.coeff 0 := nodal_coeff_zero r
    apply Prod.ext
    · rfl
    · change Polynomial.C (r.1.1.coeff 0) -
          Polynomial.C c⁻¹ * (Polynomial.X * -(Polynomial.C c * r.1.2.divX)) = r.1.2
      have hinv : Polynomial.C c⁻¹ * Polynomial.C c = (1 : Polynomial k) := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      calc
        Polynomial.C (r.1.1.coeff 0) -
            Polynomial.C c⁻¹ * (Polynomial.X * -(Polynomial.C c * r.1.2.divX))
            = Polynomial.X * ((Polynomial.C c⁻¹ * Polynomial.C c) * r.1.2.divX) +
                Polynomial.C (r.1.2.coeff 0) := by
              rw [hr0]
              ring
        _ = Polynomial.X * r.1.2.divX + Polynomial.C (r.1.2.coeff 0) := by
              rw [hinv, one_mul]
        _ = r.1.2 := Polynomial.X_mul_divX_add r.1.2
  right_inv v := NodalFiber.ext rfl (ringEquivFiber_right_inv c hc v.fst v.snd)
  map_add' r s := by
    apply NodalFiber.ext
    · rfl
    · change -(Polynomial.C c * (r.1.2 + s.1.2).divX) =
        -(Polynomial.C c * r.1.2.divX) + -(Polynomial.C c * s.1.2.divX)
      rw [Polynomial.divX_add]
      ring
  map_smul' r s := by
    apply NodalFiber.ext
    · rfl
    · have hs0 : s.1.1.coeff 0 = s.1.2.coeff 0 := nodal_coeff_zero s
      change -(Polynomial.C c * (r.1.2 * s.1.2).divX) =
        r.1.2 * -(Polynomial.C c * s.1.2.divX) -
          Polynomial.C c * (r.1.2.divX * Polynomial.C (s.1.1.coeff 0))
      rw [divX_mul_eq, hs0]
      ring

private theorem local_nodal_smoothing (k : Type) [Field k] :
    (¬ ∃ m : nodeMaximalIdeal k, ∀ u : nodeMaximalIdeal k, ∃ r : nodalSubring k, r • m = u) ∧
    (∃ (M : Type) (_ : AddCommGroup M) (_ : Module (Polynomial k) M)
      (_ : Module (nodalSubring k) M) (_ : SMulCommClass (Polynomial k) (nodalSubring k) M)
      (fiber : k → Type) (_ : ∀ c, AddCommGroup (fiber c))
      (_ : ∀ c, Module (nodalSubring k) (fiber c))
      (spec : ∀ c, M →ₗ[nodalSubring k] fiber c),
      Module.Flat (Polynomial k) M ∧
      (∀ c, Function.Surjective (spec c)) ∧
      (∀ c m, spec c m = 0 ↔ ∃ n : M, (Polynomial.X - Polynomial.C c) • n = m) ∧
      Nonempty (fiber 0 ≃ₗ[nodalSubring k] nodeMaximalIdeal k) ∧
      (∀ c : k, c ≠ 0 → Nonempty (nodalSubring k ≃ₗ[nodalSubring k] fiber c))) := by
  refine ⟨nodeMaximalIdeal_not_cyclic k, ?_⟩
  refine ⟨NodalFamily k, inferInstance, inferInstance, inferInstance, inferInstance,
    NodalFiber k, fun _ => inferInstance, fun _ => inferInstance, specMap k,
    nodalFamily_flat k, specMap_surjective k, specMap_ker_iff k,
    ⟨fiberZeroEquivIdeal k⟩, fun c hc => ⟨ringEquivFiberNeZero k c hc⟩⟩

private theorem exists_finset_roots_le {k : Type} [Field k] :
    ∀ (n : Nat) (q : Polynomial k), q ≠ 0 → q.natDegree ≤ n →
      ∃ S : Finset k, S.card ≤ n ∧ ∀ t : k, q.eval t = 0 → t ∈ S
  | 0, q, hq, hdeg => by
    refine ⟨∅, by simp, fun t ht => ?_⟩
    have hqC : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [hqC, Polynomial.eval_C] at ht
    exact absurd (by rw [hqC, ht, map_zero]) hq
  | n + 1, q, hq, hdeg => by
    classical
    by_cases hroot : ∃ r : k, q.eval r = 0
    · rcases hroot with ⟨r, hr⟩
      have hdvd : Polynomial.X - Polynomial.C r ∣ q := Polynomial.dvd_iff_isRoot.mpr hr
      rcases hdvd with ⟨q', hq'⟩
      have hq'_ne : q' ≠ 0 := fun h0 => hq (by rw [hq', h0, mul_zero])
      have hdeg' : q'.natDegree ≤ n := by
        have h := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq'_ne
        rw [← hq', Polynomial.natDegree_X_sub_C] at h
        omega
      rcases exists_finset_roots_le n q' hq'_ne hdeg' with ⟨S', hcard', hS'⟩
      refine ⟨insert r S', (Finset.card_insert_le r S').trans (Nat.succ_le_succ hcard'), ?_⟩
      intro t ht
      rw [hq', Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht
      rcases mul_eq_zero.mp ht with htr | hq't
      · rw [sub_eq_zero.mp htr]
        exact Finset.mem_insert_self r S'
      · exact Finset.mem_insert_of_mem (hS' t hq't)
    · refine ⟨∅, Nat.zero_le _, fun t ht => absurd ⟨t, ht⟩ hroot⟩

private theorem charmatrix_neg_eval_zero {k : Type} [Field k] {r : Nat}
    (A : Matrix (Fin r) (Fin r) k) :
    (-A).charmatrix.map (Polynomial.eval 0) = A := by
  ext i j
  simp only [Matrix.map_apply, Matrix.charmatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private theorem global_parabolic_smoothing (k : Type) [Field k] [Infinite k] (r : Nat)
    (A₁ A₂ : Matrix (Fin r) (Fin r) k) :
    ∃ (P₁ P₂ : Matrix (Fin r) (Fin r) (Polynomial k)) (S : Finset k),
      P₁.map (Polynomial.eval 0) = A₁ ∧
      P₂.map (Polynomial.eval 0) = A₂ ∧
      S.card ≤ 2 * r ∧
      (∀ t : k, t ∉ S →
        IsLocallyFreeGlueing (P₁.map (Polynomial.eval t)) (P₂.map (Polynomial.eval t))) ∧
      (∃ t : k,
        IsLocallyFreeGlueing (P₁.map (Polynomial.eval t)) (P₂.map (Polynomial.eval t))) := by
  let P₁ : Matrix (Fin r) (Fin r) (Polynomial k) := (-A₁).charmatrix
  let P₂ : Matrix (Fin r) (Fin r) (Polynomial k) := (-A₂).charmatrix
  let q : Polynomial k := (-A₁).charpoly * (-A₂).charpoly
  have hmon1 : (-A₁).charpoly.Monic := Matrix.charpoly_monic (-A₁)
  have hmon2 : (-A₂).charpoly.Monic := Matrix.charpoly_monic (-A₂)
  have hmon : q.Monic := hmon1.mul hmon2
  have hq_ne : q ≠ 0 := hmon.ne_zero
  have hdeg : q.natDegree ≤ 2 * r := by
    rw [Polynomial.natDegree_mul hmon1.ne_zero hmon2.ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  rcases exists_finset_roots_le (2 * r) q hq_ne hdeg with ⟨S, hcard, hS⟩
  have hgood : ∀ t : k, t ∉ S →
      IsLocallyFreeGlueing (P₁.map (Polynomial.eval t)) (P₂.map (Polynomial.eval t)) := by
    intro t ht
    have hqt : q.eval t ≠ 0 := fun h0 => ht (hS t h0)
    have hdet1 : (P₁.map (Polynomial.eval t)).det = (-A₁).charpoly.eval t := by
      change (P₁.map (Polynomial.evalRingHom t)).det = (Polynomial.evalRingHom t) P₁.det
      exact (RingHom.map_det (Polynomial.evalRingHom t) P₁).symm
    have hdet2 : (P₂.map (Polynomial.eval t)).det = (-A₂).charpoly.eval t := by
      change (P₂.map (Polynomial.evalRingHom t)).det = (Polynomial.evalRingHom t) P₂.det
      exact (RingHom.map_det (Polynomial.evalRingHom t) P₂).symm
    have hmul_ne : (-A₁).charpoly.eval t * (-A₂).charpoly.eval t ≠ 0 := by
      simpa [q, Polynomial.eval_mul] using hqt
    refine ⟨?_, ?_⟩
    · rw [hdet1]
      exact (left_ne_zero_of_mul hmul_ne).isUnit
    · rw [hdet2]
      exact (right_ne_zero_of_mul hmul_ne).isUnit
  rcases Infinite.exists_notMem_finset S with ⟨t0, ht0⟩
  exact ⟨P₁, P₂, S, charmatrix_neg_eval_zero A₁, charmatrix_neg_eval_zero A₂,
    hcard, hgood, ⟨t0, hgood t0 ht0⟩⟩

end OMA.S_mo_207744.Proof

/-- Proof of `OMA.S_mo_207744.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_207744.main :=
  ⟨OMA.S_mo_207744.Proof.local_nodal_smoothing,
   OMA.S_mo_207744.Proof.global_parabolic_smoothing⟩
