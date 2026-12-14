import OMAStatements.S_mo_388798
import Mathlib.Algebra.Ring.Defs

/-!
# Proof of MathOverflow 388798:
# What's the relationship between spherical twist functors and tilting?

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`)
of all five parts of `OMA.S_mo_388798.main`:

1. Explicit cochain isomorphisms `ψ_F : Hom_A(S, F) ⊗_k S ≃ Hom_A(S, F)`,
   `α_F : Hom_A(A, F) ≃ F`, and `γ_F : Φ_S(F) ≃ Cone(ε*)` with
   `α_F ∘ ε* ∘ ψ_F = ev_F` and `γ_F ∘ in₂ = in₂ ∘ α_F⁻¹`.
2. Canonical cochain map `θ_F : Φ_S(F) → Hom_A(I, F)` defined by
   `θ_F(q, b) = ι*(α_F⁻¹(b))`, shown to be a quasi-isomorphism whenever `F`
   consists of injective right `A`-modules via the degreewise short exact
   sequence `0 → Hom_A(S, M) → Hom_A(A, M) → Hom_A(I, M) → 0` and a
   general constructive mapping-cone quasi-isomorphism theorem.
3. Strict naturality `θ_G ∘ Φ_S(g) = Hom_A(I, g) ∘ θ_F`.
4. Exactness of the spherical twist triangle in cohomology at `H^n(F)` and
   `H^n(Φ_S(F))` for every `n : Int`.
5. Canonical vertex augmentation `ε_i : Π_G → k` on the preprojective algebra
   `Π_G` of any finite graph `G` at any vertex `i : Fin G.V`.
-/

namespace OMA.P_mo_388798

open OMA.S_mo_388798

/-! ## Section 1: Basic Constructive Module & Homomorphism Algebra -/

private lemma rm_add_left_cancel {k : Type} [CommRing k] {A : KAlg k}
    (M : RightMod k A) {x y z : M.carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg x) x, M.add_neg_cancel,
      M.zero_add, M.zero_add] at h1
  exact h1

private lemma rm_neg_unique {k : Type} [CommRing k] {A : KAlg k}
    (M : RightMod k A) {x y : M.carrier}
    (h : M.add x y = M.zero) : y = M.neg x :=
  rm_add_left_cancel M (h.trans (M.add_neg_cancel x).symm)

private lemma rm_neg_neg {k : Type} [CommRing k] {A : KAlg k}
    (M : RightMod k A) (x : M.carrier) : M.neg (M.neg x) = x :=
  (rm_neg_unique M ((M.add_comm (M.neg x) x).trans (M.add_neg_cancel x))).symm

private lemma rm_neg_zero {k : Type} [CommRing k] {A : KAlg k}
    (M : RightMod k A) : M.neg M.zero = M.zero :=
  (rm_neg_unique M (M.add_zero M.zero)).symm

private lemma rm_neg_add {k : Type} [CommRing k] {A : KAlg k}
    (M : RightMod k A) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply rm_neg_unique M
  rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
      M.add_neg_cancel, M.add_zero, M.add_neg_cancel]

private lemma rm_add_sub_cancel {k : Type} [CommRing k] {A : KAlg k}
    (M : RightMod k A) (x y : M.carrier) :
    M.add (M.add x y) (M.neg y) = x := by
  rw [M.add_assoc, M.add_neg_cancel, M.add_zero]

private lemma rm_sub_add_cancel {k : Type} [CommRing k] {A : KAlg k}
    (M : RightMod k A) (x y : M.carrier) :
    M.add (M.add x (M.neg y)) y = x := by
  rw [M.add_assoc, M.add_comm (M.neg y) y, M.add_neg_cancel, M.add_zero]

private lemma rm_smul_zero {k : Type} [CommRing k] {A : KAlg k}
    (M : RightMod k A) (c : k) : M.smul c M.zero = M.zero := by
  have h1 := M.smul_add c M.zero M.zero
  rw [M.add_zero] at h1
  exact rm_add_left_cancel M (h1.symm.trans (M.add_zero _).symm)

private lemma rm_act_zero {k : Type} [CommRing k] {A : KAlg k}
    (M : RightMod k A) (r : A.carrier) : M.act M.zero r = M.zero := by
  have h1 := M.act_add M.zero M.zero r
  rw [M.add_zero] at h1
  exact rm_add_left_cancel M (h1.symm.trans (M.add_zero _).symm)

private lemma rm_hom_zero {k : Type} [CommRing k] {A : KAlg k}
    {M N : RightMod k A} (f : RightModHom M N) : f.toFun M.zero = N.zero := by
  have h1 := f.map_add M.zero M.zero
  rw [M.add_zero] at h1
  exact rm_add_left_cancel N (h1.symm.trans (N.add_zero _).symm)

private lemma rm_hom_neg {k : Type} [CommRing k] {A : KAlg k}
    {M N : RightMod k A} (f : RightModHom M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply rm_neg_unique N
  rw [← f.map_add, M.add_neg_cancel, rm_hom_zero]

private lemma rm_hom_ext {k : Type} [CommRing k] {A : KAlg k}
    {M N : RightMod k A} {f g : RightModHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; funext x; exact h x

private lemma rm_sub_eq_zero_iff {k : Type} [CommRing k] {A : KAlg k}
    (M : RightMod k A) (x y : M.carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => M.add z y) h
    rw [rm_sub_add_cancel, M.zero_add] at h1
    exact h1
  · intro h; rw [h, M.add_neg_cancel]

private lemma kalg_neg_eps {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (r : A.carrier) :
    aug.eps (A.neg r) = -(aug.eps r) := by
  have h : aug.eps r + aug.eps (A.neg r) = 0 := by
    rw [← aug.map_add, A.add_neg_cancel, aug.map_zero]
  have h1 := congrArg (fun z => -(aug.eps r) + z) h
  rw [← _root_.add_assoc, _root_.add_comm (-(aug.eps r)) (aug.eps r),
      _root_.add_neg_cancel, _root_.zero_add, _root_.add_zero] at h1
  exact h1

private lemma kalg_sub_ker {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (r : A.carrier) :
    aug.eps (A.add r (A.neg (A.smul (aug.eps r) A.one))) = 0 := by
  rw [aug.map_add, kalg_neg_eps, aug.map_smul, aug.map_one, _root_.mul_one, _root_.add_neg_cancel]

private lemma homSimple_act_eq_smul {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A)
    (v : (homFromSimple aug M).carrier) (r : A.carrier) :
    (homFromSimple aug M).act v r = (homFromSimple aug M).smul (aug.eps r) v := by
  apply rm_hom_ext
  intro (x : k)
  exact v.map_smul (aug.eps r) x

/-! ## Section 2: Part 1 — Canonical Isomorphisms `ψ_F`, `α_F`, `γ_F` -/

private def prePsi {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    PreTensor k (homFromSimple aug M).carrier → (homFromSimple aug M).carrier
  | .zero => (homFromSimple aug M).zero
  | .pure v c => (homFromSimple aug M).smul c v
  | .add x y => (homFromSimple aug M).add (prePsi aug M x) (prePsi aug M y)
  | .neg x => (homFromSimple aug M).neg (prePsi aug M x)

private lemma prePsi_respect {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A)
    {x y : PreTensor k (homFromSimple aug M).carrier}
    (h : TensorRel aug M x y) :
    prePsi aug M x = prePsi aug M y := by
  let H := homFromSimple aug M
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => exact congrArg₂ H.add ih1 ih2
  | neg_congr _ ih => exact congrArg H.neg ih
  | add_assoc _ _ _ => exact H.add_assoc _ _ _
  | zero_add _ => exact H.zero_add _
  | add_zero _ => exact H.add_zero _
  | add_comm _ _ => exact H.add_comm _ _
  | add_neg_cancel _ => exact H.add_neg_cancel _
  | pure_add_left v1 v2 c => exact H.smul_add c v1 v2
  | pure_add_right v c1 c2 => exact H.add_smul c1 c2 v
  | pure_smul c v d =>
    change H.smul d (H.smul c v) = H.smul (c * d) v
    rw [← H.mul_smul, _root_.mul_comm d c]

private def psiModHom {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    RightModHom (tensorSimpleMod aug M) (homFromSimple aug M) where
  toFun := Quot.lift (prePsi aug M) (fun _ _ h => prePsi_respect aug M h)
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b => rfl
  map_smul := fun c x => by
    let H := homFromSimple aug M
    induction x using Quot.ind with
    | _ a =>
      induction a with
      | zero => exact (rm_smul_zero H c).symm
      | pure v d => exact H.mul_smul c d v
      | add u w ihu ihw => exact (congrArg₂ H.add ihu ihw).trans (H.smul_add c _ _).symm
      | neg u ihu =>
        refine (congrArg H.neg ihu).trans ?_
        apply (rm_neg_unique H ?_).symm
        change H.add (H.smul c (prePsi aug M u)) (H.smul c (H.neg (prePsi aug M u))) = H.zero
        rw [← H.smul_add, H.add_neg_cancel, rm_smul_zero]
  map_act := fun x r => by
    let H := homFromSimple aug M
    induction x using Quot.ind with
    | _ a =>
      induction a with
      | zero => exact (rm_act_zero H r).symm
      | pure v d =>
        change H.smul (d * aug.eps r) v = H.act (H.smul d v) r
        rw [homSimple_act_eq_smul, ← H.mul_smul, _root_.mul_comm d (aug.eps r)]
      | add u w ihu ihw => exact (congrArg₂ H.add ihu ihw).trans (H.act_add _ _ r).symm
      | neg u ihu =>
        refine (congrArg H.neg ihu).trans ?_
        apply (rm_neg_unique H ?_).symm
        change H.add (H.act (prePsi aug M u) r) (H.act (H.neg (prePsi aug M u)) r) = H.zero
        rw [← H.act_add, H.add_neg_cancel, rm_act_zero]

private def psiModInv {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    RightModHom (homFromSimple aug M) (tensorSimpleMod aug M) where
  toFun := fun v => Quot.mk _ (PreTensor.pure v 1)
  map_add := fun v1 v2 => Quot.sound (.pure_add_left v1 v2 1)
  map_smul := fun c v => by
    change Quot.mk (TensorRel aug M) (PreTensor.pure ((homFromSimple aug M).smul c v) 1) =
      Quot.mk (TensorRel aug M) (PreTensor.pure v (c * 1))
    exact Quot.sound (.pure_smul c v 1)
  map_act := fun v r => by
    rw [homSimple_act_eq_smul]
    change Quot.mk (TensorRel aug M) (PreTensor.pure ((homFromSimple aug M).smul (aug.eps r) v) 1) =
      Quot.mk (TensorRel aug M) (PreTensor.pure v (1 * aug.eps r))
    rw [_root_.one_mul]
    have h := Quot.sound (TensorRel.pure_smul (aug := aug) (M := M) (aug.eps r) v 1)
    rw [_root_.mul_one] at h
    exact h

private lemma psiMod_left_inv {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) (q : (tensorSimpleMod aug M).carrier) :
    (psiModInv aug M).toFun ((psiModHom aug M).toFun q) = q := by
  let T := tensorSimpleMod aug M
  induction q using Quot.ind with
  | _ a =>
    induction a with
    | zero => exact rm_hom_zero (psiModInv aug M)
    | pure v c =>
      change Quot.mk (TensorRel aug M) (PreTensor.pure ((homFromSimple aug M).smul c v) 1) =
        Quot.mk (TensorRel aug M) (PreTensor.pure v c)
      have h := Quot.sound (TensorRel.pure_smul (aug := aug) (M := M) c v 1)
      rw [_root_.mul_one] at h
      exact h
    | add u w ihu ihw =>
      exact ((psiModInv aug M).map_add _ _).trans (congrArg₂ T.add ihu ihw)
    | neg u ihu =>
      exact (rm_hom_neg (psiModInv aug M) _).trans (congrArg T.neg ihu)

private lemma psiMod_right_inv {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) (v : (homFromSimple aug M).carrier) :
    (psiModHom aug M).toFun ((psiModInv aug M).toFun v) = v :=
  (homFromSimple aug M).one_smul v

private def psiIso {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) :
    CochainIso (tensorSimpleComplex aug F) (homSimpleComplex aug F) where
  toMap :=
    { f := fun n => psiModHom aug (F.obj n)
      comm := fun n q => by
        let H := homFromSimple aug (F.obj (n + 1))
        induction q using Quot.ind with
        | _ a =>
          induction a with
          | zero => exact (rm_hom_zero (homFromSimpleMap aug (F.d n))).symm
          | pure v c => exact ((homFromSimpleMap aug (F.d n)).map_smul c v).symm
          | add u w ihu ihw =>
            exact (congrArg₂ H.add ihu ihw).trans ((homFromSimpleMap aug (F.d n)).map_add _ _).symm
          | neg u ihu =>
            exact (congrArg H.neg ihu).trans (rm_hom_neg (homFromSimpleMap aug (F.d n)) _).symm }
  invMap :=
    { f := fun n => psiModInv aug (F.obj n)
      comm := fun _ _ => rfl }
  left_inv := fun n q => psiMod_left_inv aug (F.obj n) q
  right_inv := fun n v => psiMod_right_inv aug (F.obj n) v

private def alphaModHom {k : Type} [CommRing k] (A : KAlg k) (M : RightMod k A) :
    RightModHom (homFromReg A M) M where
  toFun := fun φ => φ.toFun A.one
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_act := fun φ r => by
    change φ.toFun (A.mul r A.one) = M.act (φ.toFun A.one) r
    have h1 : A.mul r A.one = A.mul A.one r := (A.mul_one r).trans (A.one_mul r).symm
    rw [h1]
    exact φ.map_act A.one r

private def alphaModInv {k : Type} [CommRing k] (A : KAlg k) (M : RightMod k A) :
    RightModHom M (homFromReg A M) where
  toFun := fun m =>
    { toFun := fun (r : A.carrier) => M.act m r
      map_add := fun (r s : A.carrier) => M.add_act m r s
      map_smul := fun c (r : A.carrier) => M.act_smul_right c m r
      map_act := fun (r : A.carrier) s => M.act_mul m r s }
  map_add := fun m1 m2 => rm_hom_ext (fun r => M.act_add m1 m2 r)
  map_smul := fun c m => rm_hom_ext (fun r => M.act_smul_left c m r)
  map_act := fun m r => rm_hom_ext (fun s => (M.act_mul m r s).symm)

private def alphaIso {k : Type} [CommRing k] (A : KAlg k) (F : CochainComplex k A) :
    CochainIso (homRegComplex A F) F where
  toMap :=
    { f := fun n => alphaModHom A (F.obj n)
      comm := fun _ _ => rfl }
  invMap :=
    { f := fun n => alphaModInv A (F.obj n)
      comm := fun n m => rm_hom_ext (fun r => ((F.d n).map_act m r).symm) }
  left_inv := fun n φ => by
    apply rm_hom_ext
    intro (r : A.carrier)
    change (F.obj n).act (φ.toFun A.one) r = φ.toFun r
    rw [← φ.map_act A.one r]
    exact congrArg φ.toFun (A.one_mul r)
  right_inv := fun n m => (F.obj n).act_one m

private lemma alpha_eps_psi_mod {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) (q : (tensorSimpleMod aug M).carrier) :
    (alphaModHom A M).toFun ((epsPullHom aug M).toFun ((psiModHom aug M).toFun q)) =
      (evalHom aug M).toFun q := by
  induction q using Quot.ind with
  | _ a =>
    induction a with
    | zero => rfl
    | pure v c =>
      change M.smul c (v.toFun (aug.eps A.one)) = v.toFun c
      rw [aug.map_one, ← v.map_smul c (1 : k)]
      exact congrArg v.toFun (_root_.mul_one c)
    | add u w ihu ihw => exact congrArg₂ M.add ihu ihw
    | neg u ihu => exact congrArg M.neg ihu

private def gammaIso {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) :
    CochainIso (sphericalTwist aug F) (mappingCone (epsPullComplexMap aug F)) where
  toMap :=
    { f := fun n =>
        { toFun := fun p =>
            (((psiIso aug F).toMap.f (n + 1)).toFun p.1, ((alphaIso A F).invMap.f n).toFun p.2)
          map_add := fun p q => Prod.ext
            (((psiIso aug F).toMap.f (n + 1)).map_add p.1 q.1)
            (((alphaIso A F).invMap.f n).map_add p.2 q.2)
          map_smul := fun c p => Prod.ext
            (((psiIso aug F).toMap.f (n + 1)).map_smul c p.1)
            (((alphaIso A F).invMap.f n).map_smul c p.2)
          map_act := fun p r => Prod.ext
            (((psiIso aug F).toMap.f (n + 1)).map_act p.1 r)
            (((alphaIso A F).invMap.f n).map_act p.2 r) }
      comm := fun n p => by
        apply Prod.ext
        · exact (rm_hom_neg ((psiIso aug F).toMap.f (n + 1 + 1)) _).trans
            (congrArg (homFromSimple aug (F.obj (n + 1 + 1))).neg ((psiIso aug F).toMap.comm (n + 1) p.1))
        · have hev : ((alphaIso A F).invMap.f (n + 1)).toFun ((evalHom aug (F.obj (n + 1))).toFun p.1) =
              ((epsPullComplexMap aug F).f (n + 1)).toFun (((psiIso aug F).toMap.f (n + 1)).toFun p.1) := by
            rw [← alpha_eps_psi_mod aug (F.obj (n + 1)) p.1]
            exact (alphaIso A F).left_inv (n + 1) _
          exact (((alphaIso A F).invMap.f (n + 1)).map_add _ _).trans
            (congrArg₂ (homFromReg A (F.obj (n + 1))).add hev ((alphaIso A F).invMap.comm n p.2)) }
  invMap :=
    { f := fun n =>
        { toFun := fun p =>
            (((psiIso aug F).invMap.f (n + 1)).toFun p.1, ((alphaIso A F).toMap.f n).toFun p.2)
          map_add := fun p q => Prod.ext
            (((psiIso aug F).invMap.f (n + 1)).map_add p.1 q.1)
            (((alphaIso A F).toMap.f n).map_add p.2 q.2)
          map_smul := fun c p => Prod.ext
            (((psiIso aug F).invMap.f (n + 1)).map_smul c p.1)
            (((alphaIso A F).toMap.f n).map_smul c p.2)
          map_act := fun p r => Prod.ext
            (((psiIso aug F).invMap.f (n + 1)).map_act p.1 r)
            (((alphaIso A F).toMap.f n).map_act p.2 r) }
      comm := fun n p => by
        apply Prod.ext
        · exact (rm_hom_neg ((psiIso aug F).invMap.f (n + 1 + 1)) _).trans
            (congrArg (tensorSimpleMod aug (F.obj (n + 1 + 1))).neg ((psiIso aug F).invMap.comm (n + 1) p.1))
        · have hev : ((alphaIso A F).toMap.f (n + 1)).toFun (((epsPullComplexMap aug F).f (n + 1)).toFun p.1) =
              ((evalComplexMap aug F).f (n + 1)).toFun (((psiIso aug F).invMap.f (n + 1)).toFun p.1) := by
            have h := alpha_eps_psi_mod aug (F.obj (n + 1)) ((psiModInv aug (F.obj (n + 1))).toFun p.1)
            rw [psiMod_right_inv aug (F.obj (n + 1)) p.1] at h
            exact h
          exact (((alphaIso A F).toMap.f (n + 1)).map_add _ _).trans
            (congrArg₂ (F.obj (n + 1)).add hev ((alphaIso A F).toMap.comm n p.2)) }
  left_inv := fun n p => Prod.ext ((psiIso aug F).left_inv (n + 1) p.1) ((alphaIso A F).right_inv n p.2)
  right_inv := fun n p => Prod.ext ((psiIso aug F).right_inv (n + 1) p.1) ((alphaIso A F).left_inv n p.2)

/-! ## Section 3: Cohomology Equivalence Relation & General Mapping Cone Algebra -/

private def dPrev {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) (z : (C.obj (n - 1)).carrier) : (C.obj n).carrier :=
  cast (congrArg (fun m => (C.obj m).carrier) (Int.sub_add_cancel n 1)) ((C.d (n - 1)).toFun z)

private lemma dPrev_zero {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) :
    dPrev C n (C.obj (n - 1)).zero = (C.obj n).zero := by
  unfold dPrev
  rw [rm_hom_zero]
  have hgen : ∀ (m : Int) (heq : m = n),
      cast (congrArg (fun j => (C.obj j).carrier) heq) (C.obj m).zero = (C.obj n).zero := by
    intro m heq; cases heq; rfl
  exact hgen (n - 1 + 1) (Int.sub_add_cancel n 1)

private lemma dPrev_add {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) (z1 z2 : (C.obj (n - 1)).carrier) :
    dPrev C n ((C.obj (n - 1)).add z1 z2) = (C.obj n).add (dPrev C n z1) (dPrev C n z2) := by
  unfold dPrev
  rw [(C.d (n - 1)).map_add]
  have hgen : ∀ (m : Int) (heq : m = n) (u v : (C.obj m).carrier),
      cast (congrArg (fun j => (C.obj j).carrier) heq) ((C.obj m).add u v) =
        (C.obj n).add (cast (congrArg (fun j => (C.obj j).carrier) heq) u)
          (cast (congrArg (fun j => (C.obj j).carrier) heq) v) := by
    intro m heq u v; cases heq; rfl
  exact hgen (n - 1 + 1) (Int.sub_add_cancel n 1) _ _

private lemma dPrev_neg {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) (z : (C.obj (n - 1)).carrier) :
    dPrev C n ((C.obj (n - 1)).neg z) = (C.obj n).neg (dPrev C n z) := by
  unfold dPrev
  rw [rm_hom_neg]
  have hgen : ∀ (m : Int) (heq : m = n) (u : (C.obj m).carrier),
      cast (congrArg (fun j => (C.obj j).carrier) heq) ((C.obj m).neg u) =
        (C.obj n).neg (cast (congrArg (fun j => (C.obj j).carrier) heq) u) := by
    intro m heq u; cases heq; rfl
  exact hgen (n - 1 + 1) (Int.sub_add_cancel n 1) _

private lemma d_dPrev {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) (z : (C.obj (n - 1)).carrier) :
    (C.d n).toFun (dPrev C n z) = (C.obj (n + 1)).zero := by
  unfold dPrev
  have hgen : ∀ (m : Int) (heq : m = n) (u : (C.obj m).carrier),
      (C.d n).toFun (cast (congrArg (fun j => (C.obj j).carrier) heq) u) =
        cast (congrArg (fun j => (C.obj (j + 1)).carrier) heq) ((C.d m).toFun u) := by
    intro m heq u; cases heq; rfl
  rw [hgen (n - 1 + 1) (Int.sub_add_cancel n 1), C.d_sq]
  have hgen0 : ∀ (m : Int) (heq : m = n),
      cast (congrArg (fun j => (C.obj (j + 1)).carrier) heq) (C.obj (m + 1)).zero =
        (C.obj (n + 1)).zero := by
    intro m heq; cases heq; rfl
  exact hgen0 (n - 1 + 1) (Int.sub_add_cancel n 1)

private lemma map_dPrev {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D) (n : Int) (z : (C.obj (n - 1)).carrier) :
    (f.f n).toFun (dPrev C n z) = dPrev D n ((f.f (n - 1)).toFun z) := by
  unfold dPrev
  have hgen : ∀ (m : Int) (heq : m = n) (u : (C.obj m).carrier),
      (f.f n).toFun (cast (congrArg (fun j => (C.obj j).carrier) heq) u) =
        cast (congrArg (fun j => (D.obj j).carrier) heq) ((f.f m).toFun u) := by
    intro m heq u; cases heq; rfl
  rw [hgen (n - 1 + 1) (Int.sub_add_cancel n 1), f.comm]

private lemma cohomRel_refl {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) (x : Cocycle C n) : CohomRel C n x x :=
  ⟨(C.obj (n - 1)).zero, by
    change (C.obj n).add x.val ((C.obj n).neg x.val) = dPrev C n (C.obj (n - 1)).zero
    rw [(C.obj n).add_neg_cancel, dPrev_zero C n]⟩

private lemma cohomRel_symm {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) {x y : Cocycle C n}
    (h : CohomRel C n x y) : CohomRel C n y x := by
  rcases h with ⟨z, hz⟩
  have hz' : (C.obj n).add x.val ((C.obj n).neg y.val) = dPrev C n z := hz
  refine ⟨(C.obj (n - 1)).neg z, ?_⟩
  let M := C.obj n
  change M.add y.val (M.neg x.val) = dPrev C n ((C.obj (n - 1)).neg z)
  rw [dPrev_neg C n z, ← hz', rm_neg_add, rm_neg_neg, M.add_comm]

private lemma cohomRel_trans {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) {x y z : Cocycle C n}
    (h1 : CohomRel C n x y) (h2 : CohomRel C n y z) : CohomRel C n x z := by
  rcases h1 with ⟨w1, hw1⟩
  rcases h2 with ⟨w2, hw2⟩
  have hw1' : (C.obj n).add x.val ((C.obj n).neg y.val) = dPrev C n w1 := hw1
  have hw2' : (C.obj n).add y.val ((C.obj n).neg z.val) = dPrev C n w2 := hw2
  refine ⟨(C.obj (n - 1)).add w1 w2, ?_⟩
  let M := C.obj n
  change M.add x.val (M.neg z.val) = dPrev C n ((C.obj (n - 1)).add w1 w2)
  rw [dPrev_add C n w1 w2, ← hw1', ← hw2']
  rw [M.add_assoc, ← M.add_assoc (M.neg y.val) y.val, M.add_comm (M.neg y.val) y.val,
      M.add_neg_cancel, M.zero_add]

private lemma cohom_eq_iff {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) (x y : Cocycle C n) :
    (Quot.mk (CohomRel C n) x = Quot.mk (CohomRel C n) y) ↔ CohomRel C n x y := by
  constructor
  · intro h
    let P : Quot (CohomRel C n) → Prop :=
      Quot.lift (fun z => CohomRel C n x z)
        (fun _ _ hrel => propext ⟨fun hx => cohomRel_trans C n hx hrel,
                                  fun hx => cohomRel_trans C n hx (cohomRel_symm C n hrel)⟩)
    have hp : P (Quot.mk _ x) = P (Quot.mk _ y) := congrArg P h
    exact hp.mp (cohomRel_refl C n x)
  · exact Quot.sound

private lemma cohom_eq_zero_iff {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) (x : Cocycle C n) :
    Quot.mk (CohomRel C n) x = cohomZero C n ↔
      ∃ z : (C.obj (n - 1)).carrier, x.val = dPrev C n z := by
  constructor
  · intro h
    rcases (cohom_eq_iff C n x ⟨(C.obj n).zero, rm_hom_zero (C.d n)⟩).mp h with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [rm_neg_zero, (C.obj n).add_zero] at hz
    exact hz
  · rintro ⟨z, hz⟩
    apply Quot.sound
    refine ⟨z, ?_⟩
    change (C.obj n).add x.val ((C.obj n).neg (C.obj n).zero) = dPrev C n z
    rw [rm_neg_zero, (C.obj n).add_zero]
    exact hz

private lemma cast_cone_dPrev {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D) (n : Int)
    (w : ((mappingCone f).obj (n - 1)).carrier) :
    dPrev (mappingCone f) n w =
      ((C.obj (n + 1)).neg ((C.d n).toFun
          (cast (congrArg (fun m => (C.obj m).carrier) (Int.sub_add_cancel n 1)) w.1)),
       (D.obj n).add
          ((f.f n).toFun (cast (congrArg (fun m => (C.obj m).carrier) (Int.sub_add_cancel n 1)) w.1))
          (dPrev D n w.2)) := by
  unfold dPrev
  have hgen : ∀ (m : Int) (heq : m = n) (u : (C.obj m).carrier) (v : (D.obj m).carrier),
      cast (congrArg (fun j => ((mappingCone f).obj j).carrier) heq)
        (((C.obj (m + 1)).neg ((C.d m).toFun u),
          (D.obj m).add ((f.f m).toFun u) v) :
          ((mappingCone f).obj m).carrier) =
      (((C.obj (n + 1)).neg ((C.d n).toFun (cast (congrArg (fun j => (C.obj j).carrier) heq) u)),
        (D.obj n).add ((f.f n).toFun (cast (congrArg (fun j => (C.obj j).carrier) heq) u))
          (cast (congrArg (fun j => (D.obj j).carrier) heq) v)) :
        ((mappingCone f).obj n).carrier) := by
    intro m heq u v; cases heq; rfl
  exact hgen (n - 1 + 1) (Int.sub_add_cancel n 1) w.1 ((D.d (n - 1)).toFun w.2)

private lemma cast_shift_dPrev {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) (a : ((shiftComplex C).obj (n - 1)).carrier) :
    dPrev (shiftComplex C) n a =
      (C.obj (n + 1)).neg ((C.d n).toFun
        (cast (congrArg (fun m => (C.obj m).carrier) (Int.sub_add_cancel n 1)) a)) := by
  unfold dPrev
  have hgen : ∀ (m : Int) (heq : m = n) (u : (C.obj m).carrier),
      cast (congrArg (fun j => (C.obj (j + 1)).carrier) heq) ((C.obj (m + 1)).neg ((C.d m).toFun u)) =
        (C.obj (n + 1)).neg ((C.d n).toFun (cast (congrArg (fun j => (C.obj j).carrier) heq) u)) := by
    intro m heq u; cases heq; rfl
  exact hgen (n - 1 + 1) (Int.sub_add_cancel n 1) a

private def castToPrev {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) (x : (C.obj n).carrier) : (C.obj (n - 1 + 1)).carrier :=
  cast (congrArg (fun m => (C.obj m).carrier) (Int.sub_add_cancel n 1).symm) x

private lemma cast_castToPrev {k : Type} [CommRing k] {A : KAlg k}
    (C : CochainComplex k A) (n : Int) (x : (C.obj n).carrier) :
    cast (congrArg (fun m => (C.obj m).carrier) (Int.sub_add_cancel n 1)) (castToPrev C n x) = x := by
  unfold castToPrev
  have hgen : ∀ (m : Int) (heq : m = n) (u : (C.obj n).carrier),
      cast (congrArg (fun j => (C.obj j).carrier) heq)
        (cast (congrArg (fun j => (C.obj j).carrier) heq.symm) u) = u := by
    intro m heq u; cases heq; rfl
  exact hgen (n - 1 + 1) (Int.sub_add_cancel n 1) x

/-! ## Section 4: Part 2 & Part 3 — `θ_F`, Short Exact Sequence, and Quasi-Isomorphism -/

private lemma eval_annihilated_by_ideal {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A)
    (q : (tensorSimpleMod aug M).carrier) (x : (idealRightMod aug).carrier) :
    M.act ((evalHom aug M).toFun q) x.val = M.zero := by
  induction q using Quot.ind with
  | _ a =>
    induction a with
    | zero => exact rm_act_zero M x.val
    | pure v c =>
      change M.act (v.toFun c) x.val = M.zero
      rw [← v.map_act c x.val]
      change v.toFun (c * aug.eps x.val) = M.zero
      rw [x.property, MulZeroClass.mul_zero]
      exact rm_hom_zero v
    | add u w ihu ihw =>
      exact (M.act_add _ _ x.val).trans ((congrArg₂ M.add ihu ihw).trans (M.add_zero M.zero))
    | neg u ihu =>
      have hneg : M.act (M.neg (preTensorEval aug M u)) x.val = M.neg (M.act (preTensorEval aug M u) x.val) := by
        apply rm_neg_unique M
        rw [← M.act_add, M.add_neg_cancel, rm_act_zero]
      exact hneg.trans ((congrArg M.neg ihu).trans (rm_neg_zero M))

private def thetaMap {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A) :
    CochainMap (sphericalTwist aug F) (homIdealComplex aug F) where
  f := fun n =>
    { toFun := fun p => (iotaPullHom aug (F.obj n)).toFun ((alphaModInv A (F.obj n)).toFun p.2)
      map_add := fun p q =>
        (congrArg (iotaPullHom aug (F.obj n)).toFun ((alphaModInv A (F.obj n)).map_add p.2 q.2)).trans
          ((iotaPullHom aug (F.obj n)).map_add _ _)
      map_smul := fun c p =>
        (congrArg (iotaPullHom aug (F.obj n)).toFun ((alphaModInv A (F.obj n)).map_smul c p.2)).trans
          ((iotaPullHom aug (F.obj n)).map_smul c _)
      map_act := fun p r =>
        (congrArg (iotaPullHom aug (F.obj n)).toFun ((alphaModInv A (F.obj n)).map_act p.2 r)).trans
          ((iotaPullHom aug (F.obj n)).map_act _ r) }
  comm := fun n p => by
    apply rm_hom_ext
    intro x
    change (F.obj (n + 1)).act
        ((F.obj (n + 1)).add ((evalHom aug (F.obj (n + 1))).toFun p.1) ((F.d n).toFun p.2)) x.val =
      (F.d n).toFun ((F.obj n).act p.2 x.val)
    rw [(F.obj (n + 1)).act_add, eval_annihilated_by_ideal aug (F.obj (n + 1)) p.1 x,
        (F.obj (n + 1)).zero_add, (F.d n).map_act]

private lemma epsPull_inj {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) :
    Function.Injective (epsPullHom aug M).toFun := by
  intro φ1 φ2 h
  apply rm_hom_ext
  intro (c : k)
  have h1 := congrArg (fun (η : RightModHom (regRightMod A) M) => η.toFun (A.smul c A.one)) h
  change φ1.toFun (aug.eps (A.smul c A.one)) = φ2.toFun (aug.eps (A.smul c A.one)) at h1
  rw [aug.map_smul, aug.map_one, _root_.mul_one] at h1
  exact h1

private lemma iotaPull_surj {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) (hM : IsInjectiveMod M) :
    Function.Surjective (iotaPullHom aug M).toFun := by
  intro ψ
  let incl : RightModHom (idealRightMod aug) (regRightMod A) :=
    { toFun := Subtype.val
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_act := fun _ _ => rfl }
  have hinj : Function.Injective incl.toFun := fun _ _ h => Subtype.ext h
  rcases hM (idealRightMod aug) (regRightMod A) incl hinj ψ with ⟨η, hη⟩
  exact ⟨η, rm_hom_ext hη⟩

private lemma ker_iotaPull_iff_im_epsPull {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (M : RightMod k A) (η : RightModHom (regRightMod A) M) :
    (iotaPullHom aug M).toFun η = (homFromIdeal aug M).zero ↔
      ∃ φ : (homFromSimple aug M).carrier, (epsPullHom aug M).toFun φ = η := by
  constructor
  · intro hzero
    let φ : RightModHom (augSimpleMod aug) M :=
      { toFun := fun (c : k) => η.toFun (A.smul c A.one)
        map_add := fun (c d : k) => by
          change η.toFun (A.smul (c + d) A.one) = _
          rw [A.add_smul]; exact η.map_add _ _
        map_smul := fun c (d : k) => by
          change η.toFun (A.smul (c * d) A.one) = _
          rw [A.mul_smul]; exact η.map_smul c _
        map_act := fun (c : k) r => by
          change η.toFun (A.smul (c * aug.eps r) A.one) = M.act (η.toFun (A.smul c A.one)) r
          rw [← η.map_act (A.smul c A.one) r]
          change η.toFun (A.smul (c * aug.eps r) A.one) = η.toFun (A.mul (A.smul c A.one) r)
          have hker : aug.eps (A.add (A.mul (A.smul c A.one) r) (A.neg (A.smul (c * aug.eps r) A.one))) = 0 := by
            rw [aug.map_add, kalg_neg_eps, aug.map_mul, aug.map_smul, aug.map_smul,
                aug.map_one, _root_.mul_one, _root_.mul_one, _root_.add_neg_cancel]
          have hval : η.toFun ((regRightMod A).add (A.mul (A.smul c A.one) r)
              ((regRightMod A).neg (A.smul (c * aug.eps r) A.one))) = M.zero :=
            congrArg (fun (f : RightModHom (idealRightMod aug) M) => f.toFun ⟨_, hker⟩) hzero
          have hval2 : M.add (η.toFun (A.mul (A.smul c A.one) r))
              (M.neg (η.toFun (A.smul (c * aug.eps r) A.one))) = M.zero := by
            have h1 := (η.map_add (A.mul (A.smul c A.one) r)
              ((regRightMod A).neg (A.smul (c * aug.eps r) A.one))).symm.trans hval
            exact (congrArg (M.add _) (rm_hom_neg η (A.smul (c * aug.eps r) A.one)).symm).trans h1
          exact ((rm_sub_eq_zero_iff M _ _).mp hval2).symm }
    refine ⟨φ, rm_hom_ext (fun (r : A.carrier) => ?_)⟩
    change η.toFun (A.smul (aug.eps r) A.one) = η.toFun r
    have hval : η.toFun ((regRightMod A).add r ((regRightMod A).neg (A.smul (aug.eps r) A.one))) = M.zero :=
      congrArg (fun (f : RightModHom (idealRightMod aug) M) => f.toFun ⟨_, kalg_sub_ker aug r⟩) hzero
    have hval2 : M.add (η.toFun r) (M.neg (η.toFun (A.smul (aug.eps r) A.one))) = M.zero := by
      have h1 := (η.map_add r ((regRightMod A).neg (A.smul (aug.eps r) A.one))).symm.trans hval
      exact (congrArg (M.add _) (rm_hom_neg η (A.smul (aug.eps r) A.one)).symm).trans h1
    exact ((rm_sub_eq_zero_iff M _ _).mp hval2).symm
  · rintro ⟨φ, rfl⟩
    apply rm_hom_ext
    intro x
    change φ.toFun (aug.eps x.val) = M.zero
    rw [x.property]
    exact rm_hom_zero φ

private def coneProjOfSES {k : Type} [CommRing k] {A : KAlg k}
    {C D E : CochainComplex k A} (u : CochainMap C D) (p : CochainMap D E)
    (hp_u : ∀ (n : Int) (x : (C.obj n).carrier), (p.f n).toFun ((u.f n).toFun x) = (E.obj n).zero) :
    CochainMap (mappingCone u) E where
  f := fun n =>
    { toFun := fun q => (p.f n).toFun q.2
      map_add := fun q1 q2 => (p.f n).map_add q1.2 q2.2
      map_smul := fun c q => (p.f n).map_smul c q.2
      map_act := fun q r => (p.f n).map_act q.2 r }
  comm := fun n q => by
    change (p.f (n + 1)).toFun ((D.obj (n + 1)).add ((u.f (n + 1)).toFun q.1) ((D.d n).toFun q.2)) =
      (E.d n).toFun ((p.f n).toFun q.2)
    rw [(p.f (n + 1)).map_add, hp_u (n + 1) q.1, (E.obj (n + 1)).zero_add, p.comm]

private lemma cone_proj_qiso {k : Type} [CommRing k] {A : KAlg k}
    {C D E : CochainComplex k A} (u : CochainMap C D) (p : CochainMap D E)
    (hu_inj : ∀ n : Int, Function.Injective (u.f n).toFun)
    (hp_surj : ∀ n : Int, Function.Surjective (p.f n).toFun)
    (hexact : ∀ (n : Int) (y : (D.obj n).carrier),
      (p.f n).toFun y = (E.obj n).zero ↔ ∃ x : (C.obj n).carrier, (u.f n).toFun x = y) :
    IsQuasiIso (coneProjOfSES u p (fun n x => (hexact n ((u.f n).toFun x)).mpr ⟨x, rfl⟩)) := by
  let π := coneProjOfSES u p (fun n x => (hexact n ((u.f n).toFun x)).mpr ⟨x, rfl⟩)
  intro n
  constructor
  · -- Injectivity on H^n
    intro z1 z2 h
    induction z1 using Quot.ind with | _ c1 =>
    induction z2 using Quot.ind with | _ c2 =>
    have hrel : CohomRel E n
        ⟨(p.f n).toFun c1.val.2, by rw [← p.comm]; have := congrArg Prod.snd c1.property; exact (by
          change (p.f (n + 1)).toFun ((D.d n).toFun c1.val.2) = (E.obj (n + 1)).zero
          have hpu := (hexact (n + 1) ((u.f (n + 1)).toFun c1.val.1)).mpr ⟨c1.val.1, rfl⟩
          have hc1 : (D.obj (n + 1)).add ((u.f (n + 1)).toFun c1.val.1) ((D.d n).toFun c1.val.2) = (D.obj (n + 1)).zero :=
            congrArg Prod.snd c1.property
          have h1 := congrArg (p.f (n + 1)).toFun hc1
          rw [(p.f (n + 1)).map_add, hpu, (E.obj (n + 1)).zero_add, rm_hom_zero] at h1
          exact h1)⟩
        ⟨(p.f n).toFun c2.val.2, by rw [← p.comm]; exact (by
          have hpu := (hexact (n + 1) ((u.f (n + 1)).toFun c2.val.1)).mpr ⟨c2.val.1, rfl⟩
          have hc2 : (D.obj (n + 1)).add ((u.f (n + 1)).toFun c2.val.1) ((D.d n).toFun c2.val.2) = (D.obj (n + 1)).zero :=
            congrArg Prod.snd c2.property
          have h1 := congrArg (p.f (n + 1)).toFun hc2
          rw [(p.f (n + 1)).map_add, hpu, (E.obj (n + 1)).zero_add, rm_hom_zero] at h1
          exact h1)⟩ :=
      (cohom_eq_iff E n _ _).mp h
    rcases hrel with ⟨w, hw⟩
    rcases hp_surj (n - 1) w with ⟨b', hb'⟩
    let a : (C.obj (n + 1)).carrier := (C.obj (n + 1)).add c1.val.1 ((C.obj (n + 1)).neg c2.val.1)
    let b : (D.obj n).carrier := (D.obj n).add c1.val.2 ((D.obj n).neg c2.val.2)
    have hpb : (p.f n).toFun ((D.obj n).add b ((D.obj n).neg (dPrev D n b'))) = (E.obj n).zero := by
      rw [(p.f n).map_add, rm_hom_neg, map_dPrev p n b', hb', (p.f n).map_add, rm_hom_neg]
      have hw' : (E.obj n).add ((p.f n).toFun c1.val.2) ((E.obj n).neg ((p.f n).toFun c2.val.2)) = dPrev E n w := hw
      change (E.obj n).add ((E.obj n).add ((p.f n).toFun c1.val.2) ((E.obj n).neg ((p.f n).toFun c2.val.2)))
        ((E.obj n).neg (dPrev E n w)) = (E.obj n).zero
      rw [hw', (E.obj n).add_neg_cancel]
    rcases (hexact n _).mp hpb with ⟨a', ha'⟩
    have hb_eq : b = (D.obj n).add ((u.f n).toFun a') (dPrev D n b') := by
      rw [ha', rm_sub_add_cancel]
    have hab_cocycle : (D.obj (n + 1)).add ((u.f (n + 1)).toFun a) ((D.d n).toFun b) = (D.obj (n + 1)).zero := by
      have hc1 : (D.obj (n + 1)).add ((u.f (n + 1)).toFun c1.val.1) ((D.d n).toFun c1.val.2) = (D.obj (n + 1)).zero :=
        congrArg Prod.snd c1.property
      have hc2 : (D.obj (n + 1)).add ((u.f (n + 1)).toFun c2.val.1) ((D.d n).toFun c2.val.2) = (D.obj (n + 1)).zero :=
        congrArg Prod.snd c2.property
      let M := D.obj (n + 1)
      change M.add ((u.f (n + 1)).toFun ((C.obj (n + 1)).add c1.val.1 ((C.obj (n + 1)).neg c2.val.1)))
          ((D.d n).toFun ((D.obj n).add c1.val.2 ((D.obj n).neg c2.val.2))) = M.zero
      rw [(u.f (n + 1)).map_add, rm_hom_neg, (D.d n).map_add, rm_hom_neg]
      have hrearr : M.add (M.add ((u.f (n + 1)).toFun c1.val.1) (M.neg ((u.f (n + 1)).toFun c2.val.1)))
            (M.add ((D.d n).toFun c1.val.2) (M.neg ((D.d n).toFun c2.val.2))) =
          M.add (M.add ((u.f (n + 1)).toFun c1.val.1) ((D.d n).toFun c1.val.2))
            (M.neg (M.add ((u.f (n + 1)).toFun c2.val.1) ((D.d n).toFun c2.val.2))) := by
        rw [rm_neg_add, M.add_assoc, ← M.add_assoc (M.neg ((u.f (n + 1)).toFun c2.val.1)),
            M.add_comm (M.neg ((u.f (n + 1)).toFun c2.val.1)) ((D.d n).toFun c1.val.2),
            M.add_assoc ((D.d n).toFun c1.val.2), ← M.add_assoc]
      rw [hrearr, hc1, hc2, rm_neg_zero, M.add_zero]
    have ha_eq : (C.obj (n + 1)).neg ((C.d n).toFun a') = a := by
      apply hu_inj (n + 1)
      rw [rm_hom_neg, u.comm]
      have hd_b : (D.d n).toFun b = (D.d n).toFun ((u.f n).toFun a') := by
        rw [hb_eq, (D.d n).map_add, d_dPrev D n b', (D.obj (n + 1)).add_zero]
      rw [← hd_b]
      exact (rm_neg_unique (D.obj (n + 1)) ((D.obj (n + 1)).add_comm _ _ |>.trans hab_cocycle)).symm
    apply Quot.sound
    refine ⟨(castToPrev C n a', b'), ?_⟩
    change (a, b) = dPrev (mappingCone u) n (castToPrev C n a', b')
    rw [cast_cone_dPrev u n (castToPrev C n a', b'), cast_castToPrev C n a']
    exact Prod.ext ha_eq.symm hb_eq
  · -- Surjectivity on H^n
    intro eClass
    induction eClass using Quot.ind with | _ e =>
    rcases hp_surj n e.val with ⟨b, hb⟩
    have hdb : (p.f (n + 1)).toFun ((D.d n).toFun b) = (E.obj (n + 1)).zero := by
      rw [p.comm, hb, e.property]
    rcases (hexact (n + 1) _).mp hdb with ⟨a0, ha0⟩
    let a : (C.obj (n + 1)).carrier := (C.obj (n + 1)).neg a0
    have hda : (C.d (n + 1)).toFun a = (C.obj (n + 1 + 1)).zero := by
      apply hu_inj (n + 1 + 1)
      rw [u.comm, rm_hom_zero]
      change (D.d (n + 1)).toFun ((u.f (n + 1)).toFun ((C.obj (n + 1)).neg a0)) = (D.obj (n + 1 + 1)).zero
      rw [rm_hom_neg, ha0, rm_hom_neg, D.d_sq, rm_neg_zero]
    have hcocycle : ((mappingCone u).d n).toFun (a, b) = ((mappingCone u).obj (n + 1)).zero := by
      apply Prod.ext
      · change (C.obj (n + 1 + 1)).neg ((C.d (n + 1)).toFun a) = (C.obj (n + 1 + 1)).zero
        rw [hda, rm_neg_zero]
      · change (D.obj (n + 1)).add ((u.f (n + 1)).toFun a) ((D.d n).toFun b) = (D.obj (n + 1)).zero
        change (D.obj (n + 1)).add ((u.f (n + 1)).toFun ((C.obj (n + 1)).neg a0)) ((D.d n).toFun b) = _
        rw [rm_hom_neg, ha0, (D.obj (n + 1)).add_comm, (D.obj (n + 1)).add_neg_cancel]
    refine ⟨Quot.mk _ ⟨(a, b), hcocycle⟩, ?_⟩
    apply congrArg (Quot.mk (CohomRel E n))
    exact Subtype.ext hb

private lemma cohomologyMap_comp {k : Type} [CommRing k] {A : KAlg k}
    {C D E : CochainComplex k A} (g : CochainMap D E) (f : CochainMap C D) (n : Int)
    (x : Cohomology C n) :
    cohomologyMap g n (cohomologyMap f n x) =
      cohomologyMap
        { f := fun m =>
            { toFun := fun a => (g.f m).toFun ((f.f m).toFun a)
              map_add := fun a b => by rw [(f.f m).map_add, (g.f m).map_add]
              map_smul := fun c a => by rw [(f.f m).map_smul, (g.f m).map_smul]
              map_act := fun a r => by rw [(f.f m).map_act, (g.f m).map_act] }
          comm := fun m a => by dsimp only; rw [f.comm, g.comm] } n x := by
  induction x using Quot.ind with | _ c => rfl

private lemma cohomologyMap_iso_bijective {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (e : CochainIso C D) (n : Int) :
    Function.Injective (cohomologyMap e.toMap n) ∧ Function.Surjective (cohomologyMap e.toMap n) := by
  have hleft : ∀ x : Cohomology C n, cohomologyMap e.invMap n (cohomologyMap e.toMap n x) = x := by
    intro x
    induction x using Quot.ind with | _ c =>
    apply congrArg (Quot.mk (CohomRel C n))
    exact Subtype.ext (e.left_inv n c.val)
  have hright : ∀ y : Cohomology D n, cohomologyMap e.toMap n (cohomologyMap e.invMap n y) = y := by
    intro y
    induction y using Quot.ind with | _ c =>
    apply congrArg (Quot.mk (CohomRel D n))
    exact Subtype.ext (e.right_inv n c.val)
  exact ⟨fun x1 x2 h => by rw [← hleft x1, ← hleft x2, h], fun y => ⟨cohomologyMap e.invMap n y, hright y⟩⟩

private lemma theta_isQuasiIso {k : Type} [CommRing k] {A : KAlg k}
    (aug : Augmentation k A) (F : CochainComplex k A)
    (hF : ∀ n : Int, IsInjectiveMod (F.obj n)) :
    IsQuasiIso (thetaMap aug F) := by
  let u := epsPullComplexMap aug F
  let p := iotaPullComplexMap aug F
  have hqiso := cone_proj_qiso u p
    (fun n => epsPull_inj aug (F.obj n))
    (fun n => iotaPull_surj aug (F.obj n) (hF n))
    (fun n η => ker_iotaPull_iff_im_epsPull aug (F.obj n) η)
  let π := coneProjOfSES u p (fun n x => (ker_iotaPull_iff_im_epsPull aug (F.obj n) _).mpr ⟨x, rfl⟩)
  intro n
  have hcomp : ∀ x : Cohomology (sphericalTwist aug F) n,
      cohomologyMap (thetaMap aug F) n x = cohomologyMap π n (cohomologyMap (gammaIso aug F).toMap n x) := by
    intro x
    rw [cohomologyMap_comp]
    induction x using Quot.ind with | _ c => rfl
  rcases hqiso n with ⟨hπ_inj, hπ_surj⟩
  rcases cohomologyMap_iso_bijective (gammaIso aug F) n with ⟨hγ_inj, hγ_surj⟩
  constructor
  · intro x1 x2 h
    rw [hcomp x1, hcomp x2] at h
    exact hγ_inj (hπ_inj h)
  · intro y
    rcases hπ_surj y with ⟨w, hw⟩
    rcases hγ_surj w with ⟨x, hx⟩
    exact ⟨x, by rw [hcomp x, hx, hw]⟩

/-! ## Section 5: Part 4 — Exactness of the Mapping Cone Triangle in Cohomology -/

private lemma cone_exact_at_target {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D) (n : Int) (x : Cohomology D n) :
    cohomologyMap (coneIn2 f) n x = cohomZero (mappingCone f) n ↔
      ∃ y : Cohomology C n, cohomologyMap f n y = x := by
  induction x using Quot.ind with | _ b =>
  constructor
  · intro h
    rcases (cohom_eq_zero_iff (mappingCone f) n _).mp h with ⟨w, hw⟩
    rw [cast_cone_dPrev f n w] at hw
    let a : (C.obj n).carrier := cast (congrArg (fun m => (C.obj m).carrier) (Int.sub_add_cancel n 1)) w.1
    have ha_neg : (C.obj (n + 1)).neg ((C.d n).toFun a) = (C.obj (n + 1)).zero :=
      (congrArg Prod.fst hw).symm
    have ha_cocycle : (C.d n).toFun a = (C.obj (n + 1)).zero := by
      have h1 := congrArg (C.obj (n + 1)).neg ha_neg
      rw [rm_neg_neg, rm_neg_zero] at h1
      exact h1
    have hb_eq : b.val = (D.obj n).add ((f.f n).toFun a) (dPrev D n w.2) := congrArg Prod.snd hw
    refine ⟨Quot.mk _ ⟨a, ha_cocycle⟩, ?_⟩
    apply Quot.sound
    refine ⟨(D.obj (n - 1)).neg w.2, ?_⟩
    change (D.obj n).add ((f.f n).toFun a) ((D.obj n).neg b.val) = dPrev D n ((D.obj (n - 1)).neg w.2)
    rw [hb_eq, rm_neg_add, dPrev_neg, ← (D.obj n).add_assoc, (D.obj n).add_neg_cancel, (D.obj n).zero_add]
  · rintro ⟨y, hy⟩
    induction y using Quot.ind with | _ c =>
    rcases (cohom_eq_iff D n _ _).mp hy with ⟨w2, hw2⟩
    apply (cohom_eq_zero_iff (mappingCone f) n _).mpr
    refine ⟨(castToPrev C n c.val, (D.obj (n - 1)).neg w2), ?_⟩
    change ((C.obj (n + 1)).zero, b.val) = dPrev (mappingCone f) n (castToPrev C n c.val, (D.obj (n - 1)).neg w2)
    rw [cast_cone_dPrev f n (castToPrev C n c.val, (D.obj (n - 1)).neg w2), cast_castToPrev C n c.val,
        c.property, rm_neg_zero, dPrev_neg]
    apply Prod.ext
    · rfl
    · have hw2' : (D.obj n).add ((f.f n).toFun c.val) ((D.obj n).neg b.val) = dPrev D n w2 := hw2
      change b.val = (D.obj n).add ((f.f n).toFun c.val) ((D.obj n).neg (dPrev D n w2))
      rw [← hw2', rm_neg_add, rm_neg_neg, (D.obj n).add_comm ((D.obj n).neg ((f.f n).toFun c.val)),
          ← (D.obj n).add_assoc, (D.obj n).add_comm ((f.f n).toFun c.val) b.val,
          (D.obj n).add_assoc, (D.obj n).add_neg_cancel, (D.obj n).add_zero]

private lemma cone_exact_at_cone {k : Type} [CommRing k] {A : KAlg k}
    {C D : CochainComplex k A} (f : CochainMap C D) (n : Int) (z : Cohomology (mappingCone f) n) :
    cohomologyMap (conePr1 f) n z = cohomZero (shiftComplex C) n ↔
      ∃ x : Cohomology D n, cohomologyMap (coneIn2 f) n x = z := by
  induction z using Quot.ind with | _ p =>
  constructor
  · intro h
    rcases (cohom_eq_zero_iff (shiftComplex C) n _).mp h with ⟨w1, hw1⟩
    rw [cast_shift_dPrev C n w1] at hw1
    let a' : (C.obj n).carrier := cast (congrArg (fun m => (C.obj m).carrier) (Int.sub_add_cancel n 1)) w1
    have ha_eq : p.val.1 = (C.obj (n + 1)).neg ((C.d n).toFun a') := hw1
    let b0 : (D.obj n).carrier := (D.obj n).add p.val.2 ((D.obj n).neg ((f.f n).toFun a'))
    have hb0_cocycle : (D.d n).toFun b0 = (D.obj (n + 1)).zero := by
      have hp2 : (D.obj (n + 1)).add ((f.f (n + 1)).toFun p.val.1) ((D.d n).toFun p.val.2) = (D.obj (n + 1)).zero :=
        congrArg Prod.snd p.property
      change (D.d n).toFun ((D.obj n).add p.val.2 ((D.obj n).neg ((f.f n).toFun a'))) = (D.obj (n + 1)).zero
      rw [(D.d n).map_add, rm_hom_neg, ← f.comm, ← rm_hom_neg (f.f (n + 1)), ← ha_eq, (D.obj (n + 1)).add_comm]
      exact hp2
    refine ⟨Quot.mk _ ⟨b0, hb0_cocycle⟩, ?_⟩
    apply Quot.sound
    refine ⟨((C.obj (n - 1 + 1)).neg w1, (D.obj (n - 1)).zero), ?_⟩
    change ((C.obj (n + 1)).add (C.obj (n + 1)).zero ((C.obj (n + 1)).neg p.val.1),
            (D.obj n).add b0 ((D.obj n).neg p.val.2)) =
      dPrev (mappingCone f) n ((C.obj (n - 1 + 1)).neg w1, (D.obj (n - 1)).zero)
    rw [cast_cone_dPrev f n ((C.obj (n - 1 + 1)).neg w1, (D.obj (n - 1)).zero),
        dPrev_zero D n, (D.obj n).add_zero]
    have hcast_neg : cast (congrArg (fun m => (C.obj m).carrier) (Int.sub_add_cancel n 1))
        ((C.obj (n - 1 + 1)).neg w1) = (C.obj n).neg a' := by
      have hgen : ∀ (m : Int) (heq : m = n) (u : (C.obj m).carrier),
          cast (congrArg (fun j => (C.obj j).carrier) heq) ((C.obj m).neg u) =
            (C.obj n).neg (cast (congrArg (fun j => (C.obj j).carrier) heq) u) := by
        intro m heq u; cases heq; rfl
      exact hgen (n - 1 + 1) (Int.sub_add_cancel n 1) w1
    rw [hcast_neg, rm_hom_neg (C.d n), rm_neg_neg, rm_hom_neg (f.f n)]
    apply Prod.ext
    · rw [(C.obj (n + 1)).zero_add, ha_eq, rm_neg_neg]
    · change (D.obj n).add ((D.obj n).add p.val.2 ((D.obj n).neg ((f.f n).toFun a'))) ((D.obj n).neg p.val.2) =
        (D.obj n).neg ((f.f n).toFun a')
      rw [(D.obj n).add_comm p.val.2, rm_add_sub_cancel]
  · rintro ⟨x, hx⟩
    rw [← hx]
    induction x using Quot.ind with | _ b => rfl

/-! ## Section 6: Part 5 — Canonical Vertex Augmentation on the Preprojective Algebra `Π_G` -/

private def finSumK {k : Type} [CommRing k] : ∀ (n : Nat), (Fin n → k) → k
  | 0, _ => 0
  | n + 1, f => finSumK n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

private lemma finSumK_zero {k : Type} [CommRing k] :
    ∀ (n : Nat) (f : Fin n → k), (∀ j, f j = 0) → finSumK n f = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    change finSumK n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ = 0
    rw [finSumK_zero n _ (fun i => hf _), hf _, _root_.add_zero]

private lemma finSumK_delta {k : Type} [CommRing k] :
    ∀ (n : Nat) (i : Fin n), finSumK n (fun j => if j = i then (1 : k) else 0) = 1
  | 0, i => absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, ⟨iv, hlt⟩ => by
    change finSumK n (fun j => if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = ⟨iv, hlt⟩ then (1 : k) else 0) +
      (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ⟨iv, hlt⟩ then (1 : k) else 0) = 1
    by_cases h : iv = n
    · subst h
      have hleft : finSumK iv (fun j => if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (iv + 1)) = ⟨iv, hlt⟩ then (1 : k) else 0) = 0 := by
        apply finSumK_zero
        intro j
        have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (iv + 1)) ≠ ⟨iv, hlt⟩ := by
          intro heq
          have hv : j.val = iv := congrArg Fin.val heq
          exact Nat.ne_of_lt j.isLt hv
        rw [if_neg hne]
      rw [hleft, if_pos rfl, _root_.zero_add]
    · have hlt' : iv < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) h
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨iv, hlt⟩ := by
        intro heq; exact h (congrArg Fin.val heq).symm
      rw [if_neg hne, _root_.add_zero]
      have hfun : (fun j : Fin n => if (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = ⟨iv, hlt⟩ then (1 : k) else 0) =
          (fun j : Fin n => if j = ⟨iv, hlt'⟩ then (1 : k) else 0) := by
        funext j
        by_cases hj : j.val = iv
        · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = ⟨iv, hlt⟩ := Fin.ext hj
          have h2 : j = ⟨iv, hlt'⟩ := Fin.ext hj
          rw [if_pos h1, if_pos h2]
        · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ ⟨iv, hlt⟩ :=
            fun heq => hj (congrArg Fin.val heq)
          have h2 : j ≠ ⟨iv, hlt'⟩ := fun heq => hj (congrArg Fin.val heq)
          rw [if_neg h1, if_neg h2]
      rw [hfun]
      exact finSumK_delta n ⟨iv, hlt'⟩

private def evalAug (k : Type) [CommRing k] (G : FinGraph) (i : Fin G.V) : PrePathExpr k G → k
  | .zero => 0
  | .one => 1
  | .basis (.nil v) => if v = i then 1 else 0
  | .basis (.cons _ _) => 0
  | .add x y => evalAug k G i x + evalAug k G i y
  | .neg x => -(evalAug k G i x)
  | .mul x y => evalAug k G i x * evalAug k G i y
  | .smul c x => c * evalAug k G i x

private lemma evalAug_finSum {k : Type} [CommRing k] (G : FinGraph) (i : Fin G.V) :
    ∀ (n : Nat) (f : Fin n → PrePathExpr k G),
      evalAug k G i (finSumExpr n f) = finSumK n (fun j => evalAug k G i (f j))
  | 0, _ => rfl
  | n + 1, f => by
    change evalAug k G i (finSumExpr n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) +
        evalAug k G i (f ⟨n, Nat.lt_succ_self n⟩) = _
    rw [evalAug_finSum G i n _]
    rfl

private lemma evalAug_respect {k : Type} [CommRing k] (G : FinGraph) (i : Fin G.V)
    {x y : PrePathExpr k G} (h : PreprojRel k G x y) :
    evalAug k G i x = evalAug k G i y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | neg_congr _ ih => exact congrArg (- ·) ih
  | mul_congr _ _ ih1 ih2 => exact congrArg₂ (· * ·) ih1 ih2
  | smul_congr c _ ih => exact congrArg (c * ·) ih
  | add_assoc _ _ _ => exact _root_.add_assoc _ _ _
  | zero_add _ => exact _root_.zero_add _
  | add_zero _ => exact _root_.add_zero _
  | add_comm _ _ => exact _root_.add_comm _ _
  | add_neg_cancel _ => exact _root_.add_neg_cancel _
  | mul_assoc _ _ _ => exact _root_.mul_assoc _ _ _
  | one_mul _ => exact _root_.one_mul _
  | mul_one _ => exact _root_.mul_one _
  | zero_mul _ => exact MulZeroClass.zero_mul _
  | mul_zero _ => exact MulZeroClass.mul_zero _
  | left_distrib _ _ _ => exact _root_.mul_add _ _ _
  | right_distrib _ _ _ => exact _root_.add_mul _ _ _
  | smul_add _ _ _ => exact _root_.mul_add _ _ _
  | add_smul _ _ _ => exact _root_.add_mul _ _ _
  | mul_smul _ _ _ => exact _root_.mul_assoc _ _ _
  | one_smul _ => exact _root_.one_mul _
  | smul_mul_left _ _ _ => exact (_root_.mul_assoc _ _ _).symm
  | smul_mul_right c x y =>
    change c * (evalAug k G i x * evalAug k G i y) = evalAug k G i x * (c * evalAug k G i y)
    rw [← _root_.mul_assoc, _root_.mul_comm c (evalAug k G i x), _root_.mul_assoc]
  | invalid_path p hp =>
    cases p with
    | nil v => exact absurd trivial hp
    | cons _ _ => rfl
  | mul_path_match p q _ _ hmatch =>
    cases p with
    | nil v =>
      cases q with
      | nil w =>
        have hvw : v = w := hmatch
        subst hvw
        change (if v = i then (1 : k) else 0) * (if v = i then 1 else 0) = if v = i then 1 else 0
        by_cases hv : v = i
        · rw [if_pos hv, _root_.mul_one]
        · rw [if_neg hv, MulZeroClass.mul_zero]
      | cons a q' =>
        change (if v = i then (1 : k) else 0) * 0 = 0
        exact MulZeroClass.mul_zero _
    | cons a p' =>
      change (0 : k) * evalAug k G i (.basis q) = 0
      exact MulZeroClass.zero_mul _
  | mul_path_mismatch p q hmis =>
    cases p with
    | nil v =>
      cases q with
      | nil w =>
        have hvw : v ≠ w := hmis
        change (if v = i then (1 : k) else 0) * (if w = i then 1 else 0) = 0
        by_cases hv : v = i
        · have hw : w ≠ i := fun h => hvw (hv.trans h.symm)
          rw [if_pos hv, if_neg hw, MulZeroClass.mul_zero]
        · rw [if_neg hv, MulZeroClass.zero_mul]
      | cons _ _ =>
        change (if v = i then (1 : k) else 0) * 0 = 0
        exact MulZeroClass.mul_zero _
    | cons _ _ =>
      change (0 : k) * evalAug k G i (.basis q) = 0
      exact MulZeroClass.zero_mul _
  | one_eq_sum =>
    change (1 : k) = evalAug k G i (finSumExpr G.V (fun v => .basis (.nil v)))
    rw [evalAug_finSum]
    exact (finSumK_delta G.V i).symm
  | preproj_rel v =>
    change evalAug k G i (preprojRelExpr k G v) = 0
    unfold preprojRelExpr
    rw [evalAug_finSum]
    apply finSumK_zero
    intro e
    change evalAug k G i (if G.tgt e = v then _ else .zero) +
        -(evalAug k G i (if G.src e = v then _ else .zero)) = 0
    have ht : evalAug k G i (if G.tgt e = v then .basis (.cons (e, false) (.cons (e, true) (.nil (G.tgt e)))) else .zero) = 0 := by
      by_cases h1 : G.tgt e = v
      · rw [if_pos h1]; rfl
      · rw [if_neg h1]; rfl
    have hs : evalAug k G i (if G.src e = v then .basis (.cons (e, true) (.cons (e, false) (.nil (G.src e)))) else .zero) = 0 := by
      by_cases h2 : G.src e = v
      · rw [if_pos h2]; rfl
      · rw [if_neg h2]; rfl
    rw [ht, hs]
    have hneg0 : -(0 : k) = 0 := by
      have h := _root_.zero_add (-(0 : k))
      rw [_root_.add_neg_cancel] at h
      exact h.symm
    rw [hneg0, _root_.add_zero]

private def preprojVertexAug (k : Type) [CommRing k] (G : FinGraph) (i : Fin G.V) :
    Augmentation k (preprojAlg k G) where
  eps := Quot.lift (evalAug k G i) (fun _ _ h => evalAug_respect G i h)
  map_zero := rfl
  map_one := rfl
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b => rfl
  map_mul := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b => rfl
  map_smul := fun c x => by
    induction x using Quot.ind with | _ a => rfl

/-! ## Section 7: Assembly of Main Proof -/

theorem main_proof : ∀ (k : Type) [CommRing k],
    (∀ (A : KAlg k) (aug : Augmentation k A),
      ∃ (ψ : ∀ F : CochainComplex k A, CochainIso (tensorSimpleComplex aug F) (homSimpleComplex aug F))
        (α : ∀ F : CochainComplex k A, CochainIso (homRegComplex A F) F)
        (γ : ∀ F : CochainComplex k A, CochainIso (sphericalTwist aug F) (mappingCone (epsPullComplexMap aug F)))
        (θ : ∀ F : CochainComplex k A, CochainMap (sphericalTwist aug F) (homIdealComplex aug F)),
        (∀ (F : CochainComplex k A) (n : Int) (q : (tensorSimpleMod aug (F.obj n)).carrier),
          ((α F).toMap.f n).toFun
            (((epsPullComplexMap aug F).f n).toFun (((ψ F).toMap.f n).toFun q)) =
          ((evalComplexMap aug F).f n).toFun q) ∧
        (∀ (F : CochainComplex k A) (n : Int) (b : (F.obj n).carrier),
          ((γ F).toMap.f n).toFun (((coneIn2 (evalComplexMap aug F)).f n).toFun b) =
          ((coneIn2 (epsPullComplexMap aug F)).f n).toFun (((α F).invMap.f n).toFun b)) ∧
        (∀ (F : CochainComplex k A),
          (∀ n : Int, IsInjectiveMod (F.obj n)) →
          IsQuasiIso (θ F) ∧
          ∀ (n : Int) (b : (F.obj n).carrier),
            ((θ F).f n).toFun (((coneIn2 (evalComplexMap aug F)).f n).toFun b) =
            ((iotaPullComplexMap aug F).f n).toFun (((α F).invMap.f n).toFun b)) ∧
        (∀ (F G : CochainComplex k A) (g : CochainMap F G) (n : Int)
          (p : ((sphericalTwist aug F).obj n).carrier),
          ((θ G).f n).toFun (((sphericalTwistMap aug g).f n).toFun p) =
          ((homIdealComplexMap aug g).f n).toFun (((θ F).f n).toFun p)) ∧
        (∀ (F : CochainComplex k A) (n : Int),
          (∀ x : Cohomology F n,
            cohomologyMap (coneIn2 (evalComplexMap aug F)) n x = cohomZero (sphericalTwist aug F) n ↔
            ∃ y : Cohomology (tensorSimpleComplex aug F) n,
              cohomologyMap (evalComplexMap aug F) n y = x) ∧
          (∀ z : Cohomology (sphericalTwist aug F) n,
            cohomologyMap (conePr1 (evalComplexMap aug F)) n z =
              cohomZero (shiftComplex (tensorSimpleComplex aug F)) n ↔
            ∃ x : Cohomology F n,
              cohomologyMap (coneIn2 (evalComplexMap aug F)) n x = z))) ∧
    (∀ (G : FinGraph) (i : Fin G.V),
      ∃ aug : Augmentation k (preprojAlg k G),
        aug.eps (preprojPath k G (.nil i)) = 1 ∧
        (∀ j : Fin G.V, j ≠ i → aug.eps (preprojPath k G (.nil j)) = 0) ∧
        (∀ (a : DoubleArrow G) (p : QuiverPath G), aug.eps (preprojPath k G (.cons a p)) = 0)) := by
  intro k _
  constructor
  · intro A aug
    refine ⟨psiIso aug, alphaIso A, gammaIso aug, thetaMap aug, ?_, ?_, ?_, ?_, ?_⟩
    · intro F n q
      exact alpha_eps_psi_mod aug (F.obj n) q
    · intro F n b
      exact Prod.ext (rm_hom_zero ((psiIso aug F).toMap.f (n + 1))) rfl
    · intro F hF
      exact ⟨theta_isQuasiIso aug F hF, fun _ _ => rfl⟩
    · intro F G g n p
      apply rm_hom_ext
      intro x
      exact ((g.f n).map_act p.2 x.val).symm
    · intro F n
      exact ⟨cone_exact_at_target (evalComplexMap aug F) n,
             cone_exact_at_cone (evalComplexMap aug F) n⟩
  · intro G i
    refine ⟨preprojVertexAug k G i, ?_, ?_, ?_⟩
    · change (if i = i then (1 : k) else 0) = 1
      exact if_pos rfl
    · intro j hne
      change (if j = i then (1 : k) else 0) = 0
      exact if_neg hne
    · intro _ _
      rfl

end OMA.P_mo_388798

theorem OMA.solution : type_of% @OMA.S_mo_388798.main :=
  OMA.P_mo_388798.main_proof
