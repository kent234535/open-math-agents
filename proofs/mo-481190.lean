import OMAStatements.S_mo_481190
import Mathlib.Init

/-!
# Proof of MathOverflow 481190: Model structure in diagram categories

Complete proof of `OMA.S_mo_481190.main` establishing Toën's projective cofibrantly generated
model structure on `C-Mod = Fun_{C(k)}(C, C(k))` for any small dg-category `C` over a commutative
ring `k`:
- Section 1: Elementary `KMod`, `KLinMap`, `reidx`, `signAct`, and `DgMod` algebra.
- Section 2: Projective model structure on `C(k)` (RLP characterizations for `0 ↪ D^{n+1}` and
  `S^{n+1} ↪ D^{n+1}`, 2-out-of-3 for quasi-isomorphisms, retract closure).
- Section 3: Enriched free-forgetful adjunction `F_a ⊣ ev_a` for `S^{n+1}` and `D^{n+1}` and
  Hirschhorn [Hi, 11.3.2] transfer of lifting properties to `C-Mod`.
- Section 4: Kan's transfer condition [Hi, 11.3.2(2)] (contractibility of `C(a, -) ⊗_k D^{n+1}`,
  homotopy equivalence and quasi-isomorphism of pushouts `M ↪ M ⊕ (C(a, -) ⊗_k D^{n+1})`),
  2-out-of-3, retract closure, `C(k)`-enrichment compatibility [Ho1, 4.2.18], and concrete
  `ℤ[ε]/(ε²)` witness.
-/

namespace OMA.P_mo_481190

open OMA.S_mo_481190

/-! ## Section 1: Elementary `KMod`, `reidx`, `signAct`, and `DgMod` Algebra -/

private theorem kmod_add_zero {k : CommRing} (M : KMod k) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem kmod_add_right_neg {k : CommRing} (M : KMod k) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem kmod_add_left_cancel {k : CommRing} (M : KMod k) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem kmod_neg_eq_of_add_eq_zero {k : CommRing} (M : KMod k) {x y : M.Carrier}
    (h : M.add x y = M.zero) : x = M.neg y := by
  have h1 : M.add x y = M.add (M.neg y) y := h.trans (M.add_left_neg y).symm
  have h2 := congrArg (fun t => M.add t (M.neg y)) h1
  rw [M.add_assoc, M.add_assoc, kmod_add_right_neg, kmod_add_zero, kmod_add_zero] at h2
  exact h2

private theorem kmod_neg_zero {k : CommRing} (M : KMod k) : M.neg M.zero = M.zero :=
  (kmod_neg_eq_of_add_eq_zero M (M.zero_add M.zero)).symm

private theorem kmod_neg_neg {k : CommRing} (M : KMod k) (x : M.Carrier) :
    M.neg (M.neg x) = x :=
  (kmod_neg_eq_of_add_eq_zero M (kmod_add_right_neg M x)).symm

private theorem kmod_neg_add {k : CommRing} (M : KMod k) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply kmod_neg_eq_of_add_eq_zero M
  rw [M.add_assoc, ← M.add_assoc (M.neg y) x y, M.add_comm (M.neg y) x,
      M.add_assoc x (M.neg y) y, M.add_left_neg, kmod_add_zero, M.add_left_neg]

private theorem kmod_sub_eq_zero {k : CommRing} (M : KMod k) {x y : M.Carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := kmod_neg_eq_of_add_eq_zero M h
  rw [kmod_neg_neg] at h1
  exact h1

private theorem kmod_smul_zero {k : CommRing} (M : KMod k) (r : k.Carrier) :
    M.smul r M.zero = M.zero := by
  apply kmod_add_left_cancel M (x := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, kmod_add_zero]

private theorem kmod_smul_neg {k : CommRing} (M : KMod k) (r : k.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply kmod_neg_eq_of_add_eq_zero M
  rw [← M.smul_add, M.add_left_neg, kmod_smul_zero]

private theorem klin_map_zero {k : CommRing} {M N : KMod k} (f : KLinMap M N) :
    f.toFun M.zero = N.zero := by
  apply kmod_add_left_cancel N (x := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, kmod_add_zero]

private theorem klin_map_neg {k : CommRing} {M N : KMod k} (f : KLinMap M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply kmod_neg_eq_of_add_eq_zero N
  rw [← f.map_add, M.add_left_neg, klin_map_zero]

private theorem reidx_refl {k : CommRing} {ι : Type} (F : ι → KMod k) {a : ι}
    (x : (F a).Carrier) : reidx F rfl x = x := rfl

private theorem reidx_trans {k : CommRing} {ι : Type} (F : ι → KMod k) {a b c : ι}
    (h₁ : a = b) (h₂ : b = c) (x : (F a).Carrier) :
    reidx F h₂ (reidx F h₁ x) = reidx F (h₁.trans h₂) x := by
  cases h₁; cases h₂; rfl

private theorem reidx_add {k : CommRing} {ι : Type} (F : ι → KMod k) {a b : ι}
    (h : a = b) (x y : (F a).Carrier) :
    reidx F h ((F a).add x y) = (F b).add (reidx F h x) (reidx F h y) := by
  cases h; rfl

private theorem reidx_smul {k : CommRing} {ι : Type} (F : ι → KMod k) {a b : ι}
    (h : a = b) (r : k.Carrier) (x : (F a).Carrier) :
    reidx F h ((F a).smul r x) = (F b).smul r (reidx F h x) := by
  cases h; rfl

private theorem reidx_zero {k : CommRing} {ι : Type} (F : ι → KMod k) {a b : ι}
    (h : a = b) : reidx F h (F a).zero = (F b).zero := by
  cases h; rfl

private theorem reidx_d {k : CommRing} (X : CochainComplex k) {a b : Int}
    (h : a = b) (x : (X.obj a).Carrier) :
    (X.d b).toFun (reidx X.obj h x) = reidx X.obj (congrArg (· + 1) h) ((X.d a).toFun x) := by
  cases h; rfl

private theorem reidx_chainMap {k : CommRing} {X Y : CochainComplex k} (f : ChainMap X Y)
    {a b : Int} (h : a = b) (x : (X.obj a).Carrier) :
    (f.f b).toFun (reidx X.obj h x) = reidx Y.obj h ((f.f a).toFun x) := by
  cases h; rfl

private theorem reidx_signAct {k : CommRing} {ι : Type} (F : ι → KMod k) {a b : ι}
    (h : a = b) (s : Int) (x : (F a).Carrier) :
    signAct (F b) s (reidx F h x) = reidx F h (signAct (F a) s x) := by
  cases h; rfl

private theorem signAct_zero {k : CommRing} (M : KMod k) (s : Int) :
    signAct M s M.zero = M.zero := by
  dsimp [signAct]
  if h : s % 2 = 0 then
    rw [if_pos h]
  else
    rw [if_neg h]; exact kmod_neg_zero M

private theorem signAct_add {k : CommRing} (M : KMod k) (s : Int) (x y : M.Carrier) :
    signAct M s (M.add x y) = M.add (signAct M s x) (signAct M s y) := by
  dsimp [signAct]
  if h : s % 2 = 0 then
    rw [if_pos h, if_pos h, if_pos h]
  else
    rw [if_neg h, if_neg h, if_neg h]; exact kmod_neg_add M x y

private theorem signAct_smul {k : CommRing} (M : KMod k) (s : Int) (r : k.Carrier) (x : M.Carrier) :
    signAct M s (M.smul r x) = M.smul r (signAct M s x) := by
  dsimp [signAct]
  if h : s % 2 = 0 then
    rw [if_pos h, if_pos h]
  else
    rw [if_neg h, if_neg h]; exact (kmod_smul_neg M r x).symm

private theorem signAct_d {k : CommRing} (X : CochainComplex k) (m s : Int)
    (x : (X.obj m).Carrier) :
    (X.d m).toFun (signAct (X.obj m) s x) = signAct (X.obj (m + 1)) s ((X.d m).toFun x) := by
  dsimp [signAct]
  if h : s % 2 = 0 then
    rw [if_pos h, if_pos h]
  else
    rw [if_neg h, if_neg h]; exact klin_map_neg (X.d m) x

private theorem signAct_same {k : CommRing} (M : KMod k) (s : Int) (x : M.Carrier) :
    signAct M s (signAct M s x) = x := by
  dsimp [signAct]
  if h : s % 2 = 0 then
    rw [if_pos h, if_pos h]
  else
    rw [if_neg h, if_neg h]; exact kmod_neg_neg M x

private theorem signAct_succ_add {k : CommRing} (M : KMod k) (s : Int) (x : M.Carrier) :
    M.add (signAct M s x) (signAct M (s + 1) x) = M.zero := by
  dsimp [signAct]
  if h : s % 2 = 0 then
    have h1 : ¬ (s + 1) % 2 = 0 := by omega
    rw [if_pos h, if_neg h1]
    exact kmod_add_right_neg M x
  else
    have h1 : (s + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    exact M.add_left_neg x

private theorem act_zero_left {k : CommRing} {C : DgCat k} (M : DgMod C)
    {a b : C.Ob} (p q : Int) (x : ((M.eval a).obj q).Carrier) :
    M.act p q ((C.hom a b).obj p).zero x = ((M.eval b).obj (p + q)).zero := by
  apply kmod_add_left_cancel ((M.eval b).obj (p + q))
    (x := M.act p q ((C.hom a b).obj p).zero x)
  rw [← M.act_add_left, ((C.hom a b).obj p).zero_add, kmod_add_zero]

private theorem act_zero_right {k : CommRing} {C : DgCat k} (M : DgMod C)
    {a b : C.Ob} (p q : Int) (f : ((C.hom a b).obj p).Carrier) :
    M.act p q f ((M.eval a).obj q).zero = ((M.eval b).obj (p + q)).zero := by
  apply kmod_add_left_cancel ((M.eval b).obj (p + q))
    (x := M.act p q f ((M.eval a).obj q).zero)
  rw [← M.act_add_right, ((M.eval a).obj q).zero_add, kmod_add_zero]

private theorem act_reidx_left {k : CommRing} {C : DgCat k} (M : DgMod C)
    {a b : C.Ob} {p₁ p₂ : Int} (hp : p₁ = p₂) (q : Int)
    (f : ((C.hom a b).obj p₁).Carrier) (x : ((M.eval a).obj q).Carrier) :
    M.act p₂ q (reidx (C.hom a b).obj hp f) x =
    reidx (M.eval b).obj (congrArg (· + q) hp) (M.act p₁ q f x) := by
  cases hp; rfl

private theorem act_reidx_right {k : CommRing} {C : DgCat k} (M : DgMod C)
    {a b : C.Ob} (p : Int) {q₁ q₂ : Int} (hq : q₁ = q₂)
    (f : ((C.hom a b).obj p).Carrier) (x : ((M.eval a).obj q₁).Carrier) :
    M.act p q₂ f (reidx (M.eval a).obj hq x) =
    reidx (M.eval b).obj (congrArg (p + ·) hq) (M.act p q₁ f x) := by
  cases hq; rfl

private theorem act_signAct_left {k : CommRing} {C : DgCat k} (M : DgMod C)
    {a b : C.Ob} (p q s : Int) (f : ((C.hom a b).obj p).Carrier)
    (x : ((M.eval a).obj q).Carrier) :
    M.act p q (signAct ((C.hom a b).obj p) s f) x =
    signAct ((M.eval b).obj (p + q)) s (M.act p q f x) := by
  dsimp [signAct]
  if h : s % 2 = 0 then
    rw [if_pos h, if_pos h]
  else
    rw [if_neg h, if_neg h]
    apply kmod_neg_eq_of_add_eq_zero ((M.eval b).obj (p + q))
    rw [← M.act_add_left, ((C.hom a b).obj p).add_left_neg, act_zero_left]

private theorem optKMod_false_eq {k : CommRing} {b : Bool} (hb : b = false)
    (x y : (optKMod k b).Carrier) : x = y := by
  cases hb; cases x; cases y; rfl

/-! ## Section 2: Projective Model Structure on `C(k)` (Conjuncts 1–4) -/

private def sphereGen (k : CommRing) (n : Int) : ((sphereComplex k n).obj (n + 1)).Carrier :=
  have hb : decide (n + 1 = n + 1) = true := decide_eq_true rfl
  reidx (optKMod k) hb.symm (k.one : (optKMod k true).Carrier)

private def diskGen0 (k : CommRing) (n : Int) : ((diskComplex k n).obj n).Carrier :=
  have hb : (decide (n = n) || decide (n = n + 1)) = true := by
    rw [decide_eq_true rfl]; rfl
  reidx (optKMod k) hb.symm (k.one : (optKMod k true).Carrier)

private def diskGen1 (k : CommRing) (n : Int) : ((diskComplex k n).obj (n + 1)).Carrier :=
  have hb : (decide (n + 1 = n) || decide (n + 1 = n + 1)) = true := by
    rw [decide_eq_true rfl]; cases decide (n + 1 = n) <;> rfl
  reidx (optKMod k) hb.symm (k.one : (optKMod k true).Carrier)

private theorem disk_d_gen0 (k : CommRing) (n : Int) :
    ((diskComplex k n).d n).toFun (diskGen0 k n) = diskGen1 k n := by
  dsimp only [diskComplex, diskGen0, diskGen1]
  rw [dif_pos rfl]
  dsimp only
  erw [reidx_trans (optKMod k), reidx_trans (optKMod k)]

private theorem sphereInclDisk_gen (k : CommRing) (n : Int) :
    ((sphereInclDisk k n).f (n + 1)).toFun (sphereGen k n) = diskGen1 k n := by
  dsimp only [sphereInclDisk, sphereGen, diskGen1]
  rw [dif_pos rfl]
  dsimp only
  erw [reidx_trans (optKMod k), reidx_trans (optKMod k)]

/-- Universal chain map out of `S^{n+1}` determined by a cocycle `x ∈ X^{n+1}`. -/
private def mkSphereMap {k : CommRing} (X : CochainComplex k) (n : Int)
    (x : (X.obj (n + 1)).Carrier) (hx : IsCocycle X (n + 1) x) :
    ChainMap (sphereComplex k n) X where
  f := fun m =>
    if h : m = n + 1 then
      have hb : decide (m = n + 1) = true := decide_eq_true h
      { toFun := fun r =>
          reidx X.obj h.symm ((X.obj (n + 1)).smul (reidx (optKMod k) hb r) x)
        map_add := fun r₁ r₂ => by
          dsimp only [sphereComplex] at r₁ r₂ ⊢
          rw [reidx_add (optKMod k)]
          exact (congrArg (reidx X.obj h.symm) ((X.obj (n + 1)).add_smul _ _ x)).trans
            (reidx_add X.obj h.symm _ _)
        map_smul := fun c r => by
          dsimp only [sphereComplex] at r ⊢
          rw [reidx_smul (optKMod k)]
          exact (congrArg (reidx X.obj h.symm) ((X.obj (n + 1)).mul_smul c _ x)).trans
            (reidx_smul X.obj h.symm c _) }
    else
      KLinMap.zero _ _
  comm := fun m r => by
    dsimp only [sphereComplex] at r ⊢
    if h : m = n + 1 then
      have h1 : m + 1 ≠ n + 1 := by omega
      rw [dif_pos h, dif_neg h1]
      dsimp only [KLinMap.zero]
      erw [reidx_d, (X.d (n + 1)).map_smul, hx, kmod_smul_zero, reidx_zero]
    else
      rw [dif_neg h]
      dsimp only [KLinMap.zero]
      rw [klin_map_zero]
      if h1 : m + 1 = n + 1 then
        rw [dif_pos h1]
        dsimp only
        rw [reidx_zero (optKMod k)]
        have hz : (X.obj (n + 1)).smul k.zero x = (X.obj (n + 1)).zero := by
          apply kmod_add_left_cancel (X.obj (n + 1))
            (x := (X.obj (n + 1)).smul k.zero x)
          rw [← (X.obj (n + 1)).add_smul, k.zero_add, kmod_add_zero]
        exact ((congrArg (reidx X.obj h1.symm) hz).trans (reidx_zero X.obj _)).symm
      else
        rw [dif_neg h1]

private theorem mkSphereMap_gen {k : CommRing} (X : CochainComplex k) (n : Int)
    (x : (X.obj (n + 1)).Carrier) (hx : IsCocycle X (n + 1) x) :
    ((mkSphereMap X n x hx).f (n + 1)).toFun (sphereGen k n) = x := by
  dsimp only [mkSphereMap, sphereGen]
  rw [dif_pos rfl]
  dsimp only
  erw [reidx_trans (optKMod k), reidx_refl, reidx_refl]
  exact (X.obj (n + 1)).one_smul x

private theorem chainMap_sphere_eq {k : CommRing} {X : CochainComplex k} {n : Int}
    (u v : ChainMap (sphereComplex k n) X)
    (hgen : (u.f (n + 1)).toFun (sphereGen k n) = (v.f (n + 1)).toFun (sphereGen k n)) :
    ChainMap.Eqv u v := by
  intro m r
  if h : m = n + 1 then
    subst h
    have hb : decide (n + 1 = n + 1) = true := decide_eq_true rfl
    let c : k.Carrier := reidx (optKMod k) hb (r : (optKMod k (decide (n + 1 = n + 1))).Carrier)
    have hr : r = ((sphereComplex k n).obj (n + 1)).smul c (sphereGen k n) := by
      dsimp only [sphereComplex, sphereGen] at r ⊢
      have h1 : (optKMod k true).smul c (k.one : (optKMod k true).Carrier) = c := by
        dsimp only [optKMod, KMod.self]
        rw [k.mul_comm, k.one_mul]
      have h2 : (optKMod k (decide (n + 1 = n + 1))).smul c
          (reidx (optKMod k) hb.symm (k.one : (optKMod k true).Carrier)) =
          reidx (optKMod k) hb.symm ((optKMod k true).smul c (k.one : (optKMod k true).Carrier)) :=
        (reidx_smul (optKMod k) hb.symm _ _).symm
      rw [h2, h1, reidx_trans (optKMod k), reidx_refl]
    rw [hr, (u.f (n + 1)).map_smul, (v.f (n + 1)).map_smul, hgen]
  else
    have hf : decide (m = n + 1) = false := decide_eq_false h
    have hr : r = ((sphereComplex k n).obj m).zero := optKMod_false_eq hf r _
    rw [hr, klin_map_zero, klin_map_zero]

/-- Universal chain map out of `D^{n+1}` determined by an arbitrary element `x ∈ X^n`. -/
private def mkDiskMap {k : CommRing} (X : CochainComplex k) (n : Int)
    (x : (X.obj n).Carrier) : ChainMap (diskComplex k n) X where
  f := fun m =>
    if h0 : m = n then
      have hb : (decide (m = n) || decide (m = n + 1)) = true := by
        rw [decide_eq_true h0]; rfl
      { toFun := fun r =>
          reidx X.obj h0.symm ((X.obj n).smul (reidx (optKMod k) hb r) x)
        map_add := fun r₁ r₂ => by
          dsimp only [diskComplex] at r₁ r₂ ⊢
          rw [reidx_add (optKMod k)]
          exact (congrArg (reidx X.obj h0.symm) ((X.obj n).add_smul _ _ x)).trans
            (reidx_add X.obj h0.symm _ _)
        map_smul := fun c r => by
          dsimp only [diskComplex] at r ⊢
          rw [reidx_smul (optKMod k)]
          exact (congrArg (reidx X.obj h0.symm) ((X.obj n).mul_smul c _ x)).trans
            (reidx_smul X.obj h0.symm c _) }
    else if h1 : m = n + 1 then
      have hb : (decide (m = n) || decide (m = n + 1)) = true := by
        rw [decide_eq_true h1]; cases decide (m = n) <;> rfl
      { toFun := fun r =>
          reidx X.obj h1.symm ((X.obj (n + 1)).smul (reidx (optKMod k) hb r) ((X.d n).toFun x))
        map_add := fun r₁ r₂ => by
          dsimp only [diskComplex] at r₁ r₂ ⊢
          rw [reidx_add (optKMod k)]
          exact (congrArg (reidx X.obj h1.symm) ((X.obj (n + 1)).add_smul _ _ _)).trans
            (reidx_add X.obj h1.symm _ _)
        map_smul := fun c r => by
          dsimp only [diskComplex] at r ⊢
          rw [reidx_smul (optKMod k)]
          exact (congrArg (reidx X.obj h1.symm) ((X.obj (n + 1)).mul_smul c _ _)).trans
            (reidx_smul X.obj h1.symm c _) }
    else
      KLinMap.zero _ _
  comm := fun m r => by
    dsimp only [diskComplex] at r ⊢
    if h0 : m = n then
      have h10 : m + 1 ≠ n := by omega
      have h11 : m + 1 = n + 1 := by omega
      rw [dif_pos h0, dif_neg h10, dif_pos h11, dif_pos h0]
      dsimp only
      erw [reidx_d, (X.d n).map_smul, reidx_trans (optKMod k), reidx_trans (optKMod k)]
    else if h1 : m = n + 1 then
      have h20 : m + 1 ≠ n := by omega
      have h21 : m + 1 ≠ n + 1 := by omega
      rw [dif_neg h0, dif_pos h1, dif_neg h20, dif_neg h21]
      dsimp only [KLinMap.zero]
      erw [reidx_d, (X.d (n + 1)).map_smul, X.d_sq, kmod_smul_zero, reidx_zero]
    else
      rw [dif_neg h0, dif_neg h1]
      dsimp only [KLinMap.zero]
      rw [klin_map_zero]
      if hm1 : m + 1 = n then
        rw [dif_pos hm1, dif_neg h0]
        dsimp only
        erw [reidx_zero (optKMod k)]
        have hz : (X.obj n).smul k.zero x = (X.obj n).zero := by
          apply kmod_add_left_cancel (X.obj n) (x := (X.obj n).smul k.zero x)
          rw [← (X.obj n).add_smul, k.zero_add, kmod_add_zero]
        exact (congrArg (reidx X.obj hm1.symm) hz).trans (reidx_zero X.obj _) |>.symm
      else if hm2 : m + 1 = n + 1 then
        omega
      else
        rw [dif_neg hm1, dif_neg hm2]

private theorem mkDiskMap_gen0 {k : CommRing} (X : CochainComplex k) (n : Int)
    (x : (X.obj n).Carrier) :
    ((mkDiskMap X n x).f n).toFun (diskGen0 k n) = x := by
  dsimp only [mkDiskMap, diskGen0]
  rw [dif_pos rfl]
  dsimp only
  erw [reidx_trans (optKMod k), reidx_refl, reidx_refl]
  exact (X.obj n).one_smul x

private theorem mkDiskMap_gen1 {k : CommRing} (X : CochainComplex k) (n : Int)
    (x : (X.obj n).Carrier) :
    ((mkDiskMap X n x).f (n + 1)).toFun (diskGen1 k n) = (X.d n).toFun x := by
  have hne : n + 1 ≠ n := by omega
  dsimp only [mkDiskMap, diskGen1]
  rw [dif_neg hne, dif_pos rfl]
  dsimp only
  erw [reidx_trans (optKMod k), reidx_refl, reidx_refl]
  exact (X.obj (n + 1)).one_smul _

private theorem chainMap_disk_eq {k : CommRing} {X : CochainComplex k} {n : Int}
    (u v : ChainMap (diskComplex k n) X)
    (hgen : (u.f n).toFun (diskGen0 k n) = (v.f n).toFun (diskGen0 k n)) :
    ChainMap.Eqv u v := by
  have hgen1 : (u.f (n + 1)).toFun (diskGen1 k n) = (v.f (n + 1)).toFun (diskGen1 k n) := by
    rw [← disk_d_gen0 k n, ← u.comm n, ← v.comm n, hgen]
  intro m r
  if h0 : m = n then
    subst m
    have hb : (decide (n = n) || decide (n = n + 1)) = true := by
      rw [decide_eq_true rfl]; rfl
    let c : k.Carrier := reidx (optKMod k) hb
      (r : (optKMod k (decide (n = n) || decide (n = n + 1))).Carrier)
    have hr : r = ((diskComplex k n).obj n).smul c (diskGen0 k n) := by
      dsimp only [diskComplex, diskGen0] at r ⊢
      have h1 : (optKMod k true).smul c (k.one : (optKMod k true).Carrier) = c := by
        dsimp only [optKMod, KMod.self]
        rw [k.mul_comm, k.one_mul]
      have h2 : (optKMod k (decide (n = n) || decide (n = n + 1))).smul c
          (reidx (optKMod k) hb.symm (k.one : (optKMod k true).Carrier)) =
          reidx (optKMod k) hb.symm ((optKMod k true).smul c (k.one : (optKMod k true).Carrier)) :=
        (reidx_smul (optKMod k) hb.symm _ _).symm
      rw [h2, h1, reidx_trans (optKMod k), reidx_refl]
    rw [hr, (u.f n).map_smul, (v.f n).map_smul, hgen]
  else if h1 : m = n + 1 then
    subst h1
    have hb : (decide (n + 1 = n) || decide (n + 1 = n + 1)) = true := by
      rw [decide_eq_true rfl]; cases decide (n + 1 = n) <;> rfl
    let c : k.Carrier := reidx (optKMod k) hb
      (r : (optKMod k (decide (n + 1 = n) || decide (n + 1 = n + 1))).Carrier)
    have hr : r = ((diskComplex k n).obj (n + 1)).smul c (diskGen1 k n) := by
      dsimp only [diskComplex, diskGen1] at r ⊢
      have h2 : (optKMod k true).smul c (k.one : (optKMod k true).Carrier) = c := by
        dsimp only [optKMod, KMod.self]
        rw [k.mul_comm, k.one_mul]
      have h3 : (optKMod k (decide (n + 1 = n) || decide (n + 1 = n + 1))).smul c
          (reidx (optKMod k) hb.symm (k.one : (optKMod k true).Carrier)) =
          reidx (optKMod k) hb.symm ((optKMod k true).smul c (k.one : (optKMod k true).Carrier)) :=
        (reidx_smul (optKMod k) hb.symm _ _).symm
      rw [h3, h2, reidx_trans (optKMod k), reidx_refl]
    rw [hr, (u.f (n + 1)).map_smul, (v.f (n + 1)).map_smul, hgen1]
  else
    have hf : (decide (m = n) || decide (m = n + 1)) = false := by
      rw [decide_eq_false h0, decide_eq_false h1]; rfl
    have hr : r = ((diskComplex k n).obj m).zero := optKMod_false_eq hf r _
    rw [hr, klin_map_zero, klin_map_zero]

/-- Conjunct 1: `RLP(0 ↪ D^{n+1}) ↔ IsDegSurj` in `C(k)`. -/
private theorem rlp_zeroInclDisk_iff {k : CommRing} {X Y : CochainComplex k} (p : ChainMap X Y) :
    (∀ n : Int, HasRLPChain (zeroInclDisk k n) p) ↔ IsDegSurj p := by
  constructor
  · intro hrlp n y
    have hsq : ChainMap.Eqv (ChainMap.comp p (ChainMap.zero (zeroComplex k) X))
        (ChainMap.comp (mkDiskMap Y n y) (zeroInclDisk k n)) := fun m _ => by
      dsimp [ChainMap.comp, KLinMap.comp, ChainMap.zero, zeroInclDisk, KLinMap.zero]
      rw [klin_map_zero, klin_map_zero]
    rcases hrlp n (ChainMap.zero (zeroComplex k) X) (mkDiskMap Y n y) hsq with ⟨l, _, hpl⟩
    refine ⟨(l.f n).toFun (diskGen0 k n), ?_⟩
    have h1 := hpl n (diskGen0 k n)
    dsimp [ChainMap.comp, KLinMap.comp] at h1
    rw [mkDiskMap_gen0] at h1
    exact h1
  · intro hsurj n u v _
    rcases hsurj n ((v.f n).toFun (diskGen0 k n)) with ⟨x, hx⟩
    refine ⟨mkDiskMap X n x, fun m z => ?_, ?_⟩
    · dsimp [ChainMap.comp, KLinMap.comp, zeroInclDisk, ChainMap.zero, KLinMap.zero]
      cases z
      have hu : (u.f m).toFun PUnit.unit = (X.obj m).zero := klin_map_zero (u.f m)
      rw [klin_map_zero, hu]
    · apply chainMap_disk_eq
      dsimp [ChainMap.comp, KLinMap.comp]
      rw [mkDiskMap_gen0, hx]

/-- Conjunct 2: `RLP(S^{n+1} ↪ D^{n+1}) ↔ IsDegSurj ∧ IsQuasiIso` in `C(k)`. -/
private theorem rlp_sphereInclDisk_iff {k : CommRing} {X Y : CochainComplex k} (p : ChainMap X Y) :
    (∀ n : Int, HasRLPChain (sphereInclDisk k n) p) ↔ (IsDegSurj p ∧ IsQuasiIso p) := by
  constructor
  · intro hrlp
    have hlift_cocycle : ∀ (m : Int) (y : (Y.obj m).Carrier), IsCocycle Y m y →
        ∃ x : (X.obj m).Carrier, IsCocycle X m x ∧ (p.f m).toFun x = y := by
      intro m y hy
      have hsq : ChainMap.Eqv (ChainMap.comp p (ChainMap.zero (sphereComplex k m) X))
          (ChainMap.comp (mkDiskMap Y m y) (sphereInclDisk k m)) := by
        apply chainMap_sphere_eq
        dsimp [ChainMap.comp, KLinMap.comp, ChainMap.zero, KLinMap.zero]
        rw [klin_map_zero, sphereInclDisk_gen, mkDiskMap_gen1, hy]
      rcases hrlp m (ChainMap.zero (sphereComplex k m) X) (mkDiskMap Y m y) hsq with ⟨l, hli, hpl⟩
      refine ⟨(l.f m).toFun (diskGen0 k m), ?_, ?_⟩
      · dsimp [IsCocycle]
        rw [l.comm m, disk_d_gen0, ← sphereInclDisk_gen]
        exact hli (m + 1) (sphereGen k m)
      · have h1 := hpl m (diskGen0 k m)
        dsimp [ChainMap.comp, KLinMap.comp] at h1
        rw [mkDiskMap_gen0] at h1
        exact h1
    refine ⟨?_, ?_, ?_⟩
    · intro n y
      have hdy : IsCocycle Y (n + 1) ((Y.d n).toFun y) := Y.d_sq n y
      rcases hlift_cocycle (n + 1) ((Y.d n).toFun y) hdy with ⟨z, hz, hpz⟩
      have hsq : ChainMap.Eqv (ChainMap.comp p (mkSphereMap X n z hz))
          (ChainMap.comp (mkDiskMap Y n y) (sphereInclDisk k n)) := by
        apply chainMap_sphere_eq
        dsimp [ChainMap.comp, KLinMap.comp]
        rw [mkSphereMap_gen, sphereInclDisk_gen, mkDiskMap_gen1, hpz]
      rcases hrlp n (mkSphereMap X n z hz) (mkDiskMap Y n y) hsq with ⟨l, _, hpl⟩
      refine ⟨(l.f n).toFun (diskGen0 k n), ?_⟩
      have h1 := hpl n (diskGen0 k n)
      dsimp [ChainMap.comp, KLinMap.comp] at h1
      rw [mkDiskMap_gen0] at h1
      exact h1
    · intro n y hy
      rcases hlift_cocycle (n + 1) y hy with ⟨x, hx, hpx⟩
      refine ⟨x, hx, (Y.obj n).zero, ?_⟩
      rw [hpx, klin_map_zero, kmod_add_zero]
    · intro n x hx ⟨b, hb⟩
      have hsq : ChainMap.Eqv (ChainMap.comp p (mkSphereMap X n x hx))
          (ChainMap.comp (mkDiskMap Y n b) (sphereInclDisk k n)) := by
        apply chainMap_sphere_eq
        dsimp [ChainMap.comp, KLinMap.comp]
        rw [mkSphereMap_gen, sphereInclDisk_gen, mkDiskMap_gen1, hb]
      rcases hrlp n (mkSphereMap X n x hx) (mkDiskMap Y n b) hsq with ⟨l, hli, _⟩
      refine ⟨(l.f n).toFun (diskGen0 k n), ?_⟩
      rw [l.comm n, disk_d_gen0, ← sphereInclDisk_gen]
      have h1 := hli (n + 1) (sphereGen k n)
      dsimp [ChainMap.comp, KLinMap.comp] at h1
      rw [mkSphereMap_gen] at h1
      exact h1
  · rintro ⟨hsurj, hqi_surj, hqi_inj⟩ n u v hsq
    let x₁ : (X.obj (n + 1)).Carrier := (u.f (n + 1)).toFun (sphereGen k n)
    have hx₁ : IsCocycle X (n + 1) x₁ := by
      dsimp [IsCocycle, x₁]
      rw [u.comm (n + 1)]
      exact klin_map_zero (u.f (n + 1 + 1))
    let b : (Y.obj n).Carrier := (v.f n).toFun (diskGen0 k n)
    have hdb : (Y.d n).toFun b = (p.f (n + 1)).toFun x₁ := by
      dsimp [b, x₁]
      rw [v.comm n, disk_d_gen0, ← sphereInclDisk_gen]
      exact (hsq (n + 1) (sphereGen k n)).symm
    rcases hqi_inj n x₁ hx₁ ⟨b, hdb⟩ with ⟨a₀, ha₀⟩
    let y' : (Y.obj n).Carrier := (Y.obj n).add b ((Y.obj n).neg ((p.f n).toFun a₀))
    have hy' : IsCocycle Y n y' := by
      dsimp [IsCocycle, y']
      rw [(Y.d n).map_add, klin_map_neg, p.comm n, ha₀, hdb]
      exact kmod_add_right_neg (Y.obj (n + 1)) _
    have hn : n - 1 + 1 = n := by omega
    have hy'_reidx : IsCocycle Y (n - 1 + 1) (reidx Y.obj hn.symm y') := by
      dsimp [IsCocycle]
      rw [reidx_d, hy', reidx_zero]
    rcases hqi_surj (n - 1) (reidx Y.obj hn.symm y') hy'_reidx with ⟨c₀, hc₀, w, hw⟩
    let c : (X.obj n).Carrier := reidx X.obj hn c₀
    have hc : IsCocycle X n c := by
      dsimp [IsCocycle, c]
      rw [reidx_d, hc₀, reidx_zero]
    rcases hsurj (n - 1) w with ⟨t, ht⟩
    let dt : (X.obj n).Carrier := reidx X.obj hn ((X.d (n - 1)).toFun t)
    have hdt_d : (X.d n).toFun dt = (X.obj (n + 1)).zero := by
      dsimp [dt]
      rw [reidx_d, X.d_sq, reidx_zero]
    let a : (X.obj n).Carrier := (X.obj n).add a₀ ((X.obj n).add c dt)
    have hda : (X.d n).toFun a = x₁ := by
      dsimp [a]
      rw [(X.d n).map_add, (X.d n).map_add, ha₀, hc, hdt_d, kmod_add_zero, kmod_add_zero]
    have hpa : (p.f n).toFun a = b := by
      dsimp [a, c, dt]
      rw [(p.f n).map_add, (p.f n).map_add, reidx_chainMap, reidx_chainMap, ← p.comm (n - 1), ht]
      rw [← reidx_add Y.obj hn, hw, reidx_trans Y.obj, reidx_refl]
      dsimp [y']
      rw [(Y.obj n).add_comm b, ← (Y.obj n).add_assoc, kmod_add_right_neg, (Y.obj n).zero_add]
    refine ⟨mkDiskMap X n a, ?_, ?_⟩
    · apply chainMap_sphere_eq
      dsimp [ChainMap.comp, KLinMap.comp]
      rw [sphereInclDisk_gen, mkDiskMap_gen1, hda]
    · apply chainMap_disk_eq
      dsimp [ChainMap.comp, KLinMap.comp]
      rw [mkDiskMap_gen0, hpa]

/-- Conjunct 3: 2-out-of-3 for `IsQuasiIso` in `C(k)`. -/
private theorem quasiIso_two_of_three {k : CommRing} {X Y Z : CochainComplex k}
    (f : ChainMap X Y) (g : ChainMap Y Z) :
    (IsQuasiIso f → IsQuasiIso g → IsQuasiIso (ChainMap.comp g f)) ∧
    (IsQuasiIso f → IsQuasiIso (ChainMap.comp g f) → IsQuasiIso g) ∧
    (IsQuasiIso g → IsQuasiIso (ChainMap.comp g f) → IsQuasiIso f) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hf_s, hf_i⟩ ⟨hg_s, hg_i⟩
    refine ⟨?_, ?_⟩
    · intro n z hz
      rcases hg_s n z hz with ⟨y, hy, c, hc⟩
      rcases hf_s n y hy with ⟨x, hx, b, hb⟩
      refine ⟨x, hx, (Z.obj n).add ((g.f n).toFun b) c, ?_⟩
      dsimp [ChainMap.comp, KLinMap.comp]
      rw [(Z.d n).map_add, ← (Z.obj (n + 1)).add_assoc, g.comm n, ← (g.f (n + 1)).map_add, hb, hc]
    · intro n x hx ⟨c, hc⟩
      have hfx : IsCocycle Y (n + 1) ((f.f (n + 1)).toFun x) := by
        dsimp [IsCocycle]; rw [f.comm (n + 1), hx, klin_map_zero]
      rcases hg_i n ((f.f (n + 1)).toFun x) hfx ⟨c, hc⟩ with ⟨b, hb⟩
      exact hf_i n x hx ⟨b, hb⟩
  · rintro ⟨hf_s, _⟩ ⟨hgf_s, hgf_i⟩
    refine ⟨?_, ?_⟩
    · intro n z hz
      rcases hgf_s n z hz with ⟨x, hx, c, hc⟩
      refine ⟨(f.f (n + 1)).toFun x, ?_, c, hc⟩
      dsimp [IsCocycle]; rw [f.comm (n + 1), hx, klin_map_zero]
    · intro n y hy ⟨c, hc⟩
      rcases hf_s n y hy with ⟨x, hx, b, hb⟩
      have hgfx : (Z.d n).toFun ((Z.obj n).add c ((Z.obj n).neg ((g.f n).toFun b))) =
          ((ChainMap.comp g f).f (n + 1)).toFun x := by
        dsimp [ChainMap.comp, KLinMap.comp]
        rw [(Z.d n).map_add, klin_map_neg, hc, g.comm n]
        have h1 := congrArg (g.f (n + 1)).toFun hb
        rw [(g.f (n + 1)).map_add] at h1
        rw [← h1, (Z.obj (n + 1)).add_assoc, kmod_add_right_neg, kmod_add_zero]
      rcases hgf_i n x hx ⟨_, hgfx⟩ with ⟨a, ha⟩
      refine ⟨(Y.obj n).add ((f.f n).toFun a) b, ?_⟩
      rw [(Y.d n).map_add, f.comm n, ha, hb]
  · rintro ⟨_, hg_i⟩ ⟨hgf_s, hgf_i⟩
    refine ⟨?_, ?_⟩
    · intro n y hy
      have hgy : IsCocycle Z (n + 1) ((g.f (n + 1)).toFun y) := by
        dsimp [IsCocycle]; rw [g.comm (n + 1), hy, klin_map_zero]
      rcases hgf_s n ((g.f (n + 1)).toFun y) hgy with ⟨x, hx, c, hc⟩
      let diff : (Y.obj (n + 1)).Carrier :=
        (Y.obj (n + 1)).add y ((Y.obj (n + 1)).neg ((f.f (n + 1)).toFun x))
      have hdiff : IsCocycle Y (n + 1) diff := by
        dsimp [IsCocycle, diff]
        rw [(Y.d (n + 1)).map_add, klin_map_neg, hy, f.comm (n + 1), hx, klin_map_zero,
            kmod_neg_zero, (Y.obj (n + 1 + 1)).zero_add]
      have hgdiff : (Z.d n).toFun c = (g.f (n + 1)).toFun diff := by
        dsimp [diff]
        rw [(g.f (n + 1)).map_add, klin_map_neg]
        dsimp [ChainMap.comp, KLinMap.comp] at hc
        rw [← hc, (Z.obj (n + 1)).add_comm ((g.f (n + 1)).toFun ((f.f (n + 1)).toFun x)),
            (Z.obj (n + 1)).add_assoc, kmod_add_right_neg, kmod_add_zero]
      rcases hg_i n diff hdiff ⟨c, hgdiff⟩ with ⟨b, hb⟩
      refine ⟨x, hx, b, ?_⟩
      rw [hb]
      dsimp [diff]
      rw [(Y.obj (n + 1)).add_comm y, ← (Y.obj (n + 1)).add_assoc,
          kmod_add_right_neg, (Y.obj (n + 1)).zero_add]
    · intro n x hx ⟨b, hb⟩
      refine hgf_i n x hx ⟨(g.f n).toFun b, ?_⟩
      dsimp [ChainMap.comp, KLinMap.comp]
      rw [g.comm n, hb]

/-- Conjunct 4: Retract closure for `IsDegSurj` and `IsQuasiIso` in `C(k)`. -/
private theorem chainRetract_closure {k : CommRing} {X Y X' Y' : CochainComplex k}
    (f : ChainMap X Y) (g : ChainMap X' Y') (hret : IsChainRetract f g) :
    (IsDegSurj g → IsDegSurj f) ∧ (IsQuasiIso g → IsQuasiIso f) := by
  rcases hret with ⟨i₁, r₁, i₂, r₂, hri₁, hri₂, hgi₁, hfr₁⟩
  refine ⟨?_, ?_⟩
  · intro hg n y
    rcases hg n ((i₂.f n).toFun y) with ⟨x', hx'⟩
    refine ⟨(r₁.f n).toFun x', ?_⟩
    have h1 := hfr₁ n x'
    dsimp [ChainMap.comp, KLinMap.comp] at h1
    rw [h1, hx']
    exact hri₂ n y
  · rintro ⟨hg_s, hg_i⟩
    refine ⟨?_, ?_⟩
    · intro n y hy
      have hi2y : IsCocycle Y' (n + 1) ((i₂.f (n + 1)).toFun y) := by
        dsimp [IsCocycle]; rw [i₂.comm (n + 1), hy, klin_map_zero]
      rcases hg_s n ((i₂.f (n + 1)).toFun y) hi2y with ⟨x', hx', b', hb'⟩
      refine ⟨(r₁.f (n + 1)).toFun x', ?_, (r₂.f n).toFun b', ?_⟩
      · dsimp [IsCocycle]; rw [r₁.comm (n + 1), hx', klin_map_zero]
      · have h1 := hfr₁ (n + 1) x'
        dsimp [ChainMap.comp, KLinMap.comp] at h1
        rw [h1, r₂.comm n, ← (r₂.f (n + 1)).map_add, hb']
        exact hri₂ (n + 1) y
    · intro n x hx ⟨b, hb⟩
      have hi1x : IsCocycle X' (n + 1) ((i₁.f (n + 1)).toFun x) := by
        dsimp [IsCocycle]; rw [i₁.comm (n + 1), hx, klin_map_zero]
      have hgi1x : (Y'.d n).toFun ((i₂.f n).toFun b) = (g.f (n + 1)).toFun ((i₁.f (n + 1)).toFun x) := by
        have h1 := hgi₁ (n + 1) x
        dsimp [ChainMap.comp, KLinMap.comp] at h1
        rw [i₂.comm n, hb, ← h1]
      rcases hg_i n ((i₁.f (n + 1)).toFun x) hi1x ⟨(i₂.f n).toFun b, hgi1x⟩ with ⟨a', ha'⟩
      refine ⟨(r₁.f n).toFun a', ?_⟩
      rw [r₁.comm n, ha']
      exact hri₁ (n + 1) x

/-! ## Section 3: Enriched Adjunction `F_a ⊣ ev_a` and Hirschhorn Transfer (Conjuncts 5–6) -/

private def freeSphereGen {k : CommRing} (C : DgCat k) (a : C.Ob) (n : Int) :
    (((freeSphereDgMod C a n).eval a).obj (n + 1)).Carrier :=
  reidx (C.hom a a).obj (by omega : 0 = n + 1 - (n + 1)) (C.idMor a)

private theorem freeSphereGen_cocycle {k : CommRing} (C : DgCat k) (a : C.Ob) (n : Int) :
    IsCocycle ((freeSphereDgMod C a n).eval a) (n + 1) (freeSphereGen C a n) := by
  dsimp only [IsCocycle, freeSphereDgMod, tensorSphereComplex, freeSphereGen]
  rw [reidx_d, C.id_closed a, reidx_trans (C.hom a a).obj]
  exact reidx_zero (C.hom a a).obj _

private def toAdjSphere {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int} {M : DgMod C}
    (φ : DgModMor (freeSphereDgMod C a n) M) : ChainMap (sphereComplex k n) (M.eval a) :=
  mkSphereMap (M.eval a) n (((φ.atObj a).f (n + 1)).toFun (freeSphereGen C a n)) (by
    dsimp [IsCocycle]
    rw [(φ.atObj a).comm (n + 1), freeSphereGen_cocycle, klin_map_zero])

private def fromAdjSphere {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int} {M : DgMod C}
    (u : ChainMap (sphereComplex k n) (M.eval a)) : DgModMor (freeSphereDgMod C a n) M where
  atObj := fun b =>
    let x : ((M.eval a).obj (n + 1)).Carrier := (u.f (n + 1)).toFun (sphereGen k n)
    { f := fun m =>
        { toFun := fun f =>
            reidx (M.eval b).obj (by omega : m - (n + 1) + (n + 1) = m)
              (M.act (m - (n + 1)) (n + 1) f x)
          map_add := fun f₁ f₂ => by
            dsimp only [freeSphereDgMod, tensorSphereComplex] at f₁ f₂ ⊢
            rw [M.act_add_left, reidx_add]
          map_smul := fun r f => by
            dsimp only [freeSphereDgMod, tensorSphereComplex] at f ⊢
            rw [M.act_smul_left, reidx_smul] }
      comm := fun m f => by
        dsimp only [freeSphereDgMod, tensorSphereComplex] at f ⊢
        have hx : ((M.eval a).d (n + 1)).toFun x = ((M.eval a).obj (n + 1 + 1)).zero := by
          dsimp [x]
          rw [u.comm (n + 1)]
          exact klin_map_zero (u.f (n + 1 + 1))
        rw [reidx_d, M.act_leibniz, hx, act_zero_right, signAct_zero, reidx_zero, kmod_add_zero]
        rw [reidx_trans (M.eval b).obj, act_reidx_left, reidx_trans (M.eval b).obj] }
  map_act := fun {b c} p q f y => by
    dsimp only [freeSphereDgMod, tensorSphereComplex] at y ⊢
    rw [act_reidx_left, M.comp_act, reidx_trans (M.eval c).obj,
        act_reidx_right, reidx_trans (M.eval c).obj]

private theorem fromAdjSphere_toAdjSphere {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int}
    {M : DgMod C} (φ : DgModMor (freeSphereDgMod C a n) M) :
    DgModMor.Eqv (fromAdjSphere (toAdjSphere φ)) φ := by
  intro b m f
  dsimp only [fromAdjSphere, toAdjSphere]
  rw [mkSphereMap_gen]
  have hact := φ.map_act (a := a) (b := b) (m - (n + 1)) (n + 1) f (freeSphereGen C a n)
  rw [← hact, ← reidx_chainMap]
  apply congrArg ((φ.atObj b).f m).toFun
  dsimp only [freeSphereDgMod, tensorSphereComplex, freeSphereGen] at f ⊢
  have hcomp_reidx : ∀ {u v : Int} (e : u = v) (g : ((C.hom a a).obj u).Carrier),
      C.comp (m - (n + 1)) v f (reidx (C.hom a a).obj e g) =
      reidx (C.hom a b).obj (congrArg (m - (n + 1) + ·) e) (C.comp (m - (n + 1)) u f g) :=
    fun e _ => by cases e; rfl
  have hshift : ∀ {u v : Int} (e : u = v) (g : ((C.hom a b).obj (u - (n + 1))).Carrier),
      reidx (fun q => (C.hom a b).obj (q - (n + 1))) e g =
      reidx (C.hom a b).obj (congrArg (· - (n + 1)) e) g := fun e _ => by cases e; rfl
  rw [hshift, hcomp_reidx, C.comp_id, reidx_trans (C.hom a b).obj, reidx_trans (C.hom a b).obj,
      reidx_trans (C.hom a b).obj, reidx_refl]

private theorem toAdjSphere_fromAdjSphere {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int}
    {M : DgMod C} (u : ChainMap (sphereComplex k n) (M.eval a)) :
    ChainMap.Eqv (toAdjSphere (fromAdjSphere u)) u := by
  apply chainMap_sphere_eq
  dsimp only [toAdjSphere]
  rw [mkSphereMap_gen]
  dsimp only [fromAdjSphere, freeSphereGen]
  rw [act_reidx_left, M.id_act, reidx_trans (M.eval a).obj,
      reidx_trans (M.eval a).obj, reidx_refl]

private def freeDiskGen0 {k : CommRing} (C : DgCat k) (a : C.Ob) (n : Int) :
    (((freeDiskDgMod C a n).eval a).obj n).Carrier :=
  (reidx (C.hom a a).obj (by omega : 0 = n - n) (C.idMor a),
   ((C.hom a a).obj (n - (n + 1))).zero)

private def freeDiskGen1 {k : CommRing} (C : DgCat k) (a : C.Ob) (n : Int) :
    (((freeDiskDgMod C a n).eval a).obj (n + 1)).Carrier :=
  (((C.hom a a).obj (n + 1 - n)).zero,
   reidx (C.hom a a).obj (by omega : 0 = n + 1 - (n + 1)) (C.idMor a))

private theorem freeDisk_d_gen0 {k : CommRing} (C : DgCat k) (a : C.Ob) (n : Int) :
    (((freeDiskDgMod C a n).eval a).d n).toFun (freeDiskGen0 C a n) = freeDiskGen1 C a n := by
  dsimp only [freeDiskDgMod, tensorDiskComplex, freeDiskGen0, freeDiskGen1]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [reidx_d, C.id_closed a, reidx_trans (C.hom a a).obj]
    exact reidx_zero (C.hom a a).obj _
  · rw [klin_map_zero, reidx_zero, ((C.hom a a).obj (n + 1 - (n + 1))).zero_add]
    have he : (n - n) % 2 = 0 := by omega
    dsimp [signAct]
    rw [if_pos he, reidx_trans (C.hom a a).obj]

private def toAdjDisk {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int} {M : DgMod C}
    (ψ : DgModMor (freeDiskDgMod C a n) M) : ChainMap (diskComplex k n) (M.eval a) :=
  mkDiskMap (M.eval a) n (((ψ.atObj a).f n).toFun (freeDiskGen0 C a n))

private def fromAdjDisk {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int} {M : DgMod C}
    (v : ChainMap (diskComplex k n) (M.eval a)) : DgModMor (freeDiskDgMod C a n) M where
  atObj := fun b =>
    let x : ((M.eval a).obj n).Carrier := (v.f n).toFun (diskGen0 k n)
    let dx : ((M.eval a).obj (n + 1)).Carrier := ((M.eval a).d n).toFun x
    { f := fun m =>
        { toFun := fun fg =>
            ((M.eval b).obj m).add
              (reidx (M.eval b).obj (by omega : m - n + n = m) (M.act (m - n) n fg.1 x))
              (reidx (M.eval b).obj (by omega : m - (n + 1) + (n + 1) = m)
                (M.act (m - (n + 1)) (n + 1) fg.2 dx))
          map_add := fun fg₁ fg₂ => by
            dsimp only [freeDiskDgMod, tensorDiskComplex, KMod.prod] at fg₁ fg₂ ⊢
            rw [M.act_add_left, M.act_add_left, reidx_add, reidx_add]
            let Q := (M.eval b).obj m
            rw [Q.add_assoc, Q.add_assoc]
            apply congrArg (Q.add _)
            rw [← Q.add_assoc (reidx (M.eval b).obj _ (M.act (m - n) n fg₂.1 x)),
                Q.add_comm (reidx (M.eval b).obj _ (M.act (m - n) n fg₂.1 x)), Q.add_assoc]
          map_smul := fun r fg => by
            dsimp only [freeDiskDgMod, tensorDiskComplex, KMod.prod] at fg ⊢
            rw [M.act_smul_left, M.act_smul_left, reidx_smul, reidx_smul,
                ((M.eval b).obj m).smul_add] }
      comm := fun m fg => by
        dsimp only [freeDiskDgMod, tensorDiskComplex, KMod.prod] at fg ⊢
        rw [((M.eval b).d m).map_add, reidx_d, reidx_d, M.act_leibniz, M.act_leibniz]
        have hddx : ((M.eval a).d (n + 1)).toFun dx = ((M.eval a).obj (n + 1 + 1)).zero :=
          (M.eval a).d_sq n x
        rw [hddx, act_zero_right, signAct_zero, reidx_zero, kmod_add_zero]
        rw [reidx_add, reidx_trans (M.eval b).obj, reidx_trans (M.eval b).obj,
            reidx_trans (M.eval b).obj]
        rw [M.act_add_left, reidx_add, act_reidx_left, act_reidx_left, act_reidx_left,
            reidx_trans (M.eval b).obj, reidx_trans (M.eval b).obj, reidx_trans (M.eval b).obj,
            act_signAct_left]
        let Q := (M.eval b).obj (m + 1)
        rw [Q.add_assoc, Q.add_comm (reidx (M.eval b).obj _ (signAct _ _ _))] }
  map_act := fun {b c} p q f xy => by
    dsimp only [freeDiskDgMod, tensorDiskComplex, KMod.prod] at xy ⊢
    rw [M.act_add_right, act_reidx_right, act_reidx_right,
        act_reidx_left, act_reidx_left, M.comp_act, M.comp_act,
        reidx_trans (M.eval c).obj, reidx_trans (M.eval c).obj,
        reidx_trans (M.eval c).obj, reidx_trans (M.eval c).obj]

private theorem fromAdjDisk_toAdjDisk {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int}
    {M : DgMod C} (ψ : DgModMor (freeDiskDgMod C a n) M) :
    DgModMor.Eqv (fromAdjDisk (toAdjDisk ψ)) ψ := by
  intro b m xy
  dsimp only [fromAdjDisk, toAdjDisk]
  rw [mkDiskMap_gen0, (ψ.atObj a).comm n, freeDisk_d_gen0]
  have h1 := ψ.map_act (a := a) (b := b) (m - n) n xy.1 (freeDiskGen0 C a n)
  have h2 := ψ.map_act (a := a) (b := b) (m - (n + 1)) (n + 1) xy.2 (freeDiskGen1 C a n)
  rw [← h1, ← h2, ← reidx_chainMap, ← reidx_chainMap, ← ((ψ.atObj b).f m).map_add]
  apply congrArg ((ψ.atObj b).f m).toFun
  dsimp only [freeDiskDgMod, freeDiskGen0, freeDiskGen1] at xy ⊢
  have hcomp_reidx : ∀ (p : Int) {u v : Int} (e : u = v)
      (f : ((C.hom a b).obj p).Carrier) (g : ((C.hom a a).obj u).Carrier),
      C.comp p v f (reidx (C.hom a a).obj e g) =
      reidx (C.hom a b).obj (congrArg (p + ·) e) (C.comp p u f g) := by
    intro p u v e f g; cases e; rfl
  have hcomp_zero : ∀ (p q : Int) (f : ((C.hom a b).obj p).Carrier),
      C.comp p q f ((C.hom a a).obj q).zero = ((C.hom a b).obj (p + q)).zero := by
    intro p q f
    apply kmod_add_left_cancel ((C.hom a b).obj (p + q))
      (x := C.comp p q f ((C.hom a a).obj q).zero)
    rw [← C.comp_add_right, ((C.hom a a).obj q).zero_add, kmod_add_zero]
  have hshift : ∀ {u v : Int} (e : u = v)
      (z : ((tensorDiskComplex (C.hom a b) n).obj u).Carrier),
      reidx (tensorDiskComplex (C.hom a b) n).obj e z =
      (reidx (C.hom a b).obj (congrArg (· - n) e) z.1,
       reidx (C.hom a b).obj (congrArg (· - (n + 1)) e) z.2) := by
    intro u v e z; cases e; rfl
  erw [hshift, hshift]
  dsimp only [tensorDiskComplex, KMod.prod] at xy ⊢
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [hcomp_reidx, C.comp_id, hcomp_zero, reidx_zero, reidx_zero, kmod_add_zero,
        reidx_trans (C.hom a b).obj, reidx_trans (C.hom a b).obj, reidx_trans (C.hom a b).obj,
        reidx_refl]
  · dsimp only
    rw [hcomp_zero, reidx_zero, reidx_zero, ((C.hom a b).obj (m - (n + 1))).zero_add,
        hcomp_reidx, C.comp_id, reidx_trans (C.hom a b).obj, reidx_trans (C.hom a b).obj,
        reidx_trans (C.hom a b).obj, reidx_refl]

private theorem toAdjDisk_fromAdjDisk {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int}
    {M : DgMod C} (v : ChainMap (diskComplex k n) (M.eval a)) :
    ChainMap.Eqv (toAdjDisk (fromAdjDisk v)) v := by
  apply chainMap_disk_eq
  dsimp only [toAdjDisk, fromAdjDisk, freeDiskGen0]
  rw [mkDiskMap_gen0, act_reidx_left, M.id_act, act_zero_left, reidx_zero, kmod_add_zero,
      reidx_trans (M.eval a).obj, reidx_trans (M.eval a).obj, reidx_refl]

/-- Naturality of `toAdjSphere` and `toAdjDisk` with respect to post-composition and
the generating cofibration `S^{n+1} ↪ D^{n+1}`. -/
private theorem toAdjSphere_comp {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int}
    {M N : DgMod C} (p : DgModMor M N) (φ : DgModMor (freeSphereDgMod C a n) M) :
    ChainMap.Eqv (toAdjSphere (DgModMor.comp p φ)) (ChainMap.comp (p.atObj a) (toAdjSphere φ)) := by
  apply chainMap_sphere_eq
  dsimp only [ChainMap.comp, KLinMap.comp]
  unfold toAdjSphere
  rw [mkSphereMap_gen, mkSphereMap_gen]
  rfl

private theorem toAdjDisk_comp {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int}
    {M N : DgMod C} (p : DgModMor M N) (ψ : DgModMor (freeDiskDgMod C a n) M) :
    ChainMap.Eqv (toAdjDisk (DgModMor.comp p ψ)) (ChainMap.comp (p.atObj a) (toAdjDisk ψ)) := by
  apply chainMap_disk_eq
  dsimp only [toAdjDisk, DgModMor.comp, ChainMap.comp, KLinMap.comp]
  rw [mkDiskMap_gen0, mkDiskMap_gen0]

private theorem toAdjSphere_precomp_incl {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int}
    {M : DgMod C} (ψ : DgModMor (freeDiskDgMod C a n) M) :
    ChainMap.Eqv (toAdjSphere (DgModMor.comp ψ (freeSphereInclDisk C a n)))
      (ChainMap.comp (toAdjDisk ψ) (sphereInclDisk k n)) := by
  apply chainMap_sphere_eq
  dsimp only [ChainMap.comp, KLinMap.comp]
  unfold toAdjSphere toAdjDisk
  rw [mkSphereMap_gen, sphereInclDisk_gen, mkDiskMap_gen1]
  rw [(ψ.atObj a).comm n, freeDisk_d_gen0]
  rfl

private theorem fromAdjDisk_comp {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int}
    {M N : DgMod C} (p : DgModMor M N) (v : ChainMap (diskComplex k n) (M.eval a)) :
    DgModMor.Eqv (fromAdjDisk (ChainMap.comp (p.atObj a) v)) (DgModMor.comp p (fromAdjDisk v)) := by
  intro b m xy
  dsimp only [fromAdjDisk, DgModMor.comp, ChainMap.comp, KLinMap.comp]
  rw [((p.atObj b).f m).map_add, reidx_chainMap, reidx_chainMap, p.map_act, p.map_act,
      (p.atObj a).comm n]

private theorem fromAdjDisk_precomp_incl {k : CommRing} {C : DgCat k} {a : C.Ob} {n : Int}
    {M : DgMod C} (v : ChainMap (diskComplex k n) (M.eval a)) :
    DgModMor.Eqv (DgModMor.comp (fromAdjDisk v) (freeSphereInclDisk C a n))
      (fromAdjSphere (ChainMap.comp v (sphereInclDisk k n))) := by
  intro b m y
  dsimp only [DgModMor.comp, ChainMap.comp, KLinMap.comp, fromAdjDisk, fromAdjSphere,
              freeSphereInclDisk]
  rw [act_zero_left, reidx_zero, ((M.eval b).obj m).zero_add,
      sphereInclDisk_gen, ← disk_d_gen0 k n, ← v.comm n]

/-- Conjunct 6: Hirschhorn [Hi, 11.3.2] transfer of lifting properties to `C-Mod`. -/
private theorem hirschhorn_transfer {k : CommRing} {C : DgCat k} {M N : DgMod C}
    (p : DgModMor M N) :
    ((∀ (a : C.Ob) (n : Int), HasRLPDgMod (freeZeroInclDisk C a n) p) ↔ IsDgFib p) ∧
    ((∀ (a : C.Ob) (n : Int), HasRLPDgMod (freeSphereInclDisk C a n) p) ↔
      (IsDgFib p ∧ IsDgQuasiIso p)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hrlp a
      rw [← rlp_zeroInclDisk_iff]
      intro n u v _
      have hsq : DgModMor.Eqv (DgModMor.comp p (DgModMor.zero (zeroDgMod C) M))
          (DgModMor.comp (fromAdjDisk v) (freeZeroInclDisk C a n)) := fun b m _ => by
        dsimp only [DgModMor.comp, ChainMap.comp, KLinMap.comp, DgModMor.zero, freeZeroInclDisk,
                    ChainMap.zero, KLinMap.zero]
        rw [klin_map_zero, klin_map_zero]
      rcases hrlp a n (DgModMor.zero (zeroDgMod C) M) (fromAdjDisk v) hsq with ⟨l, _, hpl⟩
      refine ⟨toAdjDisk l, fun m z => ?_, ?_⟩
      · have hz : z = ((zeroComplex k).obj m).zero := rfl
        dsimp only [ChainMap.comp, KLinMap.comp, zeroInclDisk, ChainMap.zero, KLinMap.zero]
        rw [hz, klin_map_zero, klin_map_zero (u.f m)]
      · apply chainMap_disk_eq
        have h1 := toAdjDisk_comp p l n (diskGen0 k n)
        have h2 : ((toAdjDisk (DgModMor.comp p l)).f n).toFun (diskGen0 k n) =
            ((toAdjDisk (fromAdjDisk v)).f n).toFun (diskGen0 k n) := by
          dsimp only [toAdjDisk]
          rw [mkDiskMap_gen0, mkDiskMap_gen0]
          exact hpl a n (freeDiskGen0 C a n)
        exact h1.symm.trans (h2.trans (toAdjDisk_fromAdjDisk v n (diskGen0 k n)))
    · intro hfib a n u v _
      have hrlp_a : HasRLPChain (zeroInclDisk k n) (p.atObj a) :=
        (rlp_zeroInclDisk_iff (p.atObj a)).mpr (hfib a) n
      have hsq : ChainMap.Eqv (ChainMap.comp (p.atObj a) (ChainMap.zero (zeroComplex k) (M.eval a)))
          (ChainMap.comp (toAdjDisk v) (zeroInclDisk k n)) := fun m _ => by
        dsimp only [ChainMap.comp, KLinMap.comp, ChainMap.zero, zeroInclDisk, KLinMap.zero]
        rw [klin_map_zero, klin_map_zero]
      rcases hrlp_a (ChainMap.zero (zeroComplex k) (M.eval a)) (toAdjDisk v) hsq with ⟨l, _, hpl⟩
      refine ⟨fromAdjDisk l, fun b m z => ?_, ?_⟩
      · have hz : z = (((zeroDgMod C).eval b).obj m).zero := rfl
        dsimp only [DgModMor.comp, ChainMap.comp, KLinMap.comp, freeZeroInclDisk, DgModMor.zero,
                    ChainMap.zero, KLinMap.zero]
        rw [hz, klin_map_zero, klin_map_zero ((u.atObj b).f m)]
      · intro b m xy
        have h1 := (fromAdjDisk_comp p l b m xy).symm
        have h2 : (((fromAdjDisk (ChainMap.comp (p.atObj a) l)).atObj b).f m).toFun xy =
            (((fromAdjDisk (toAdjDisk v)).atObj b).f m).toFun xy := by
          dsimp only [fromAdjDisk]
          rw [hpl n (diskGen0 k n)]
        exact h1.trans (h2.trans (fromAdjDisk_toAdjDisk v b m xy))
  · constructor
    · intro hrlp
      have hboth : ∀ a, IsDegSurj (p.atObj a) ∧ IsQuasiIso (p.atObj a) := by
        intro a
        rw [← rlp_sphereInclDisk_iff]
        intro n u v hsq
        have hsq' : DgModMor.Eqv (DgModMor.comp p (fromAdjSphere u))
            (DgModMor.comp (fromAdjDisk v) (freeSphereInclDisk C a n)) := by
          intro b m y
          have h1 := fromAdjDisk_precomp_incl v b m y
          rw [h1]
          dsimp only [DgModMor.comp, ChainMap.comp, KLinMap.comp, fromAdjSphere,
                      freeSphereDgMod, tensorSphereComplex] at y ⊢
          rw [reidx_chainMap, p.map_act]
          have h2 := hsq (n + 1) (sphereGen k n)
          dsimp only [ChainMap.comp, KLinMap.comp] at h2
          rw [h2]
        rcases hrlp a n (fromAdjSphere u) (fromAdjDisk v) hsq' with ⟨l, hli, hpl⟩
        refine ⟨toAdjDisk l, ?_, ?_⟩
        · apply chainMap_sphere_eq
          have h1 := (toAdjSphere_precomp_incl l (n + 1) (sphereGen k n)).symm
          have h2 : ((toAdjSphere (DgModMor.comp l (freeSphereInclDisk C a n))).f (n + 1)).toFun
              (sphereGen k n) =
              ((toAdjSphere (fromAdjSphere u)).f (n + 1)).toFun (sphereGen k n) := by
            dsimp only [toAdjSphere]
            rw [mkSphereMap_gen, mkSphereMap_gen]
            exact hli a (n + 1) (freeSphereGen C a n)
          exact h1.trans (h2.trans (toAdjSphere_fromAdjSphere u (n + 1) (sphereGen k n)))
        · apply chainMap_disk_eq
          have h1 := (toAdjDisk_comp p l n (diskGen0 k n)).symm
          have h2 : ((toAdjDisk (DgModMor.comp p l)).f n).toFun (diskGen0 k n) =
              ((toAdjDisk (fromAdjDisk v)).f n).toFun (diskGen0 k n) := by
            dsimp only [toAdjDisk]
            rw [mkDiskMap_gen0, mkDiskMap_gen0]
            exact hpl a n (freeDiskGen0 C a n)
          exact h1.trans (h2.trans (toAdjDisk_fromAdjDisk v n (diskGen0 k n)))
      exact ⟨fun a => (hboth a).1, fun a => (hboth a).2⟩
    · rintro ⟨hfib, hqi⟩ a n u v hsq
      have hrlp_a : HasRLPChain (sphereInclDisk k n) (p.atObj a) :=
        (rlp_sphereInclDisk_iff (p.atObj a)).mpr ⟨hfib a, hqi a⟩ n
      have hsq' : ChainMap.Eqv (ChainMap.comp (p.atObj a) (toAdjSphere u))
          (ChainMap.comp (toAdjDisk v) (sphereInclDisk k n)) := by
        apply chainMap_sphere_eq
        have h1 := (toAdjSphere_comp p u (n + 1) (sphereGen k n)).symm
        have h2 := toAdjSphere_precomp_incl v (n + 1) (sphereGen k n)
        have h3 : ((toAdjSphere (DgModMor.comp p u)).f (n + 1)).toFun (sphereGen k n) =
            ((toAdjSphere (DgModMor.comp v (freeSphereInclDisk C a n))).f (n + 1)).toFun
              (sphereGen k n) := by
          dsimp only [toAdjSphere]
          rw [mkSphereMap_gen, mkSphereMap_gen]
          exact hsq a (n + 1) (freeSphereGen C a n)
        exact h1.trans (h3.trans h2)
      rcases hrlp_a (toAdjSphere u) (toAdjDisk v) hsq' with ⟨l, hli, hpl⟩
      refine ⟨fromAdjDisk l, ?_, ?_⟩
      · intro b m y
        have h1 := fromAdjDisk_precomp_incl l b m y
        have h2 : (((fromAdjSphere (ChainMap.comp l (sphereInclDisk k n))).atObj b).f m).toFun y =
            (((fromAdjSphere (toAdjSphere u)).atObj b).f m).toFun y := by
          dsimp only [fromAdjSphere]
          rw [hli (n + 1) (sphereGen k n)]
        exact h1.trans (h2.trans (fromAdjSphere_toAdjSphere u b m y))
      · intro b m xy
        have h1 := (fromAdjDisk_comp p l b m xy).symm
        have h2 : (((fromAdjDisk (ChainMap.comp (p.atObj a) l)).atObj b).f m).toFun xy =
            (((fromAdjDisk (toAdjDisk v)).atObj b).f m).toFun xy := by
          dsimp only [fromAdjDisk]
          rw [hpl n (diskGen0 k n)]
        exact h1.trans (h2.trans (fromAdjDisk_toAdjDisk v b m xy))

/-! ## Section 4: Kan's Transfer Condition, Enrichment, and `ℤ[ε]/(ε²)` Witness (Conjuncts 7–11) -/

/-- Every disk-tensored complex `H ⊗_k D^{n+1}` is contractible. -/
private theorem tensorDiskComplex_contractible {k : CommRing} (H : CochainComplex k) (n : Int) :
    IsContractible (tensorDiskComplex H n) := by
  refine ⟨{
    h := fun m =>
      { toFun := fun xy =>
          (reidx H.obj (by omega : m + 1 - (n + 1) = m - n)
             (signAct (H.obj (m + 1 - (n + 1))) (m - n) xy.2),
           (H.obj (m - (n + 1))).zero)
        map_add := fun xy₁ xy₂ => by
          dsimp only [tensorDiskComplex, KMod.prod] at xy₁ xy₂ ⊢
          refine Prod.ext ?_ ((H.obj (m - (n + 1))).zero_add _).symm
          rw [signAct_add, reidx_add]
        map_smul := fun r xy => by
          dsimp only [tensorDiskComplex, KMod.prod] at xy ⊢
          refine Prod.ext ?_ (kmod_smul_zero _ r).symm
          rw [signAct_smul, reidx_smul] },
    homotopy_eq := fun m xy => by
      dsimp only [tensorDiskComplex, ChainMap.id, ChainMap.zero, KLinMap.id, KLinMap.zero,
                  KMod.prod] at xy ⊢
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [kmod_neg_zero, kmod_add_zero]
        rw [reidx_d, signAct_d, reidx_trans H.obj]
        rw [signAct_add, reidx_add, reidx_signAct, reidx_trans H.obj,
            reidx_signAct, reidx_trans H.obj]
        rw [signAct_same, reidx_refl]
        let Q := H.obj (m + 1 - n)
        rw [← Q.add_assoc, ← reidx_signAct H.obj, ← reidx_signAct H.obj]
        have hsign : signAct Q (m + 1 - n) = signAct Q (m - n + 1) :=
          congrArg (signAct Q) (by omega)
        rw [hsign, signAct_succ_add, Q.zero_add]
      · dsimp only
        rw [kmod_neg_zero, kmod_add_zero]
        rw [klin_map_zero, reidx_zero, (H.obj (m + 1 - (n + 1))).zero_add, kmod_add_zero]
        rw [reidx_signAct, reidx_trans H.obj, signAct_same, reidx_refl] }⟩

/-- Every chain homotopy equivalence is a quasi-isomorphism. -/
private theorem chainHomotopyEquiv_isQuasiIso {k : CommRing} {X Y : CochainComplex k}
    (f : ChainMap X Y) (heq : IsChainHomotopyEquiv f) : IsQuasiIso f := by
  rcases heq with ⟨g, ⟨hgf⟩, ⟨hfg⟩⟩
  refine ⟨?_, ?_⟩
  · intro n y hy
    refine ⟨(g.f (n + 1)).toFun y, ?_, (Y.obj n).neg ((hfg.h n).toFun y), ?_⟩
    · dsimp [IsCocycle]; rw [g.comm (n + 1), hy, klin_map_zero]
    · have h1 := hfg.homotopy_eq n y
      dsimp only [ChainMap.comp, ChainMap.id, KLinMap.comp, KLinMap.id] at h1
      rw [hy, klin_map_zero, kmod_add_zero] at h1
      rw [klin_map_neg]
      have h2 := congrArg (fun t => (Y.obj (n + 1)).add t ((Y.obj (n + 1)).neg
        ((Y.d n).toFun ((hfg.h n).toFun y)))) h1
      rw [kmod_add_right_neg] at h2
      have h3 : (Y.obj (n + 1)).add ((Y.obj (n + 1)).add ((f.f (n + 1)).toFun ((g.f (n + 1)).toFun y))
          ((Y.obj (n + 1)).neg ((Y.d n).toFun ((hfg.h n).toFun y)))) ((Y.obj (n + 1)).neg y) =
          (Y.obj (n + 1)).zero := by
        rw [(Y.obj (n + 1)).add_assoc,
            (Y.obj (n + 1)).add_comm ((Y.obj (n + 1)).neg ((Y.d n).toFun ((hfg.h n).toFun y))),
            ← (Y.obj (n + 1)).add_assoc]
        exact h2
      exact kmod_sub_eq_zero (Y.obj (n + 1)) h3
  · intro n x hx ⟨b, hb⟩
    refine ⟨(X.obj n).add ((g.f n).toFun b) ((X.obj n).neg ((hgf.h n).toFun x)), ?_⟩
    have h1 := hgf.homotopy_eq n x
    dsimp only [ChainMap.comp, ChainMap.id, KLinMap.comp, KLinMap.id] at h1
    rw [hx, klin_map_zero, kmod_add_zero] at h1
    rw [(X.d n).map_add, klin_map_neg, g.comm n, hb]
    have h2 := congrArg (fun t => (X.obj (n + 1)).add t ((X.obj (n + 1)).neg
      ((X.d n).toFun ((hgf.h n).toFun x)))) h1
    rw [kmod_add_right_neg] at h2
    have h3 : (X.obj (n + 1)).add ((X.obj (n + 1)).add ((g.f (n + 1)).toFun ((f.f (n + 1)).toFun x))
        ((X.obj (n + 1)).neg ((X.d n).toFun ((hgf.h n).toFun x)))) ((X.obj (n + 1)).neg x) =
        (X.obj (n + 1)).zero := by
      rw [(X.obj (n + 1)).add_assoc,
          (X.obj (n + 1)).add_comm ((X.obj (n + 1)).neg ((X.d n).toFun ((hgf.h n).toFun x))),
          ← (X.obj (n + 1)).add_assoc]
      exact h2
    exact kmod_sub_eq_zero (X.obj (n + 1)) h3

/-- Direct-sum inclusion into a contractible summand is a chain homotopy equivalence. -/
private theorem inlDgMod_contractible_homotopyEquiv {k : CommRing} {C : DgCat k}
    (M N : DgMod C) (b : C.Ob) (hN : IsContractible (N.eval b)) :
    IsChainHomotopyEquiv ((inlDgMod M N).atObj b) := by
  rcases hN with ⟨hC⟩
  let fst : ChainMap ((directSumDgMod M N).eval b) (M.eval b) :=
    { f := fun m =>
        { toFun := fun xy => xy.1
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      comm := fun _ _ => rfl }
  refine ⟨fst, ?_, ?_⟩
  · refine ⟨{ h := fun m => KLinMap.zero _ _
              homotopy_eq := fun m x => by
                dsimp only [ChainMap.comp, ChainMap.id, KLinMap.comp, KLinMap.id, KLinMap.zero,
                            inlDgMod, fst]
                rw [klin_map_zero, kmod_add_zero, kmod_add_right_neg] }⟩
  · refine ⟨{
      h := fun m =>
        { toFun := fun xy => (((M.eval b).obj m).zero, ((N.eval b).obj m).neg ((hC.h m).toFun xy.2))
          map_add := fun xy₁ xy₂ => by
            dsimp only [directSumDgMod, KMod.prod] at xy₁ xy₂ ⊢
            refine Prod.ext (((M.eval b).obj m).zero_add _).symm ?_
            rw [(hC.h m).map_add, kmod_neg_add]
          map_smul := fun r xy => by
            dsimp only [directSumDgMod, KMod.prod] at xy ⊢
            refine Prod.ext (kmod_smul_zero _ r).symm ?_
            rw [(hC.h m).map_smul, kmod_smul_neg] },
      homotopy_eq := fun m xy => by
        dsimp only [ChainMap.comp, ChainMap.id, KLinMap.comp, KLinMap.id, directSumDgMod,
                    inlDgMod, fst, KMod.prod] at xy ⊢
        refine Prod.ext ?_ ?_
        · rw [kmod_add_right_neg, klin_map_zero, ((M.eval b).obj (m + 1)).zero_add]
        · rw [((N.eval b).obj (m + 1)).zero_add, klin_map_neg, ← kmod_neg_add]
          have h1 := hC.homotopy_eq m xy.2
          dsimp only [ChainMap.id, ChainMap.zero, KLinMap.id, KLinMap.zero] at h1
          rw [kmod_neg_zero, kmod_add_zero] at h1
          exact congrArg ((N.eval b).obj (m + 1)).neg h1 }⟩

/-- Conjunct 7: Kan's transfer condition [Hi, 11.3.2(2)] in `C-Mod`. -/
private theorem kan_transfer_condition {k : CommRing} (C : DgCat k) (a : C.Ob) (n : Int)
    (M : DgMod C) :
    (∀ b : C.Ob, IsContractible ((freeDiskDgMod C a n).eval b)) ∧
    (∀ b : C.Ob, IsChainHomotopyEquiv ((inlDgMod M (freeDiskDgMod C a n)).atObj b)) ∧
    IsDgQuasiIso (inlDgMod M (freeDiskDgMod C a n)) := by
  have hc : ∀ b, IsContractible ((freeDiskDgMod C a n).eval b) :=
    fun b => tensorDiskComplex_contractible (C.hom a b) n
  have hhe : ∀ b, IsChainHomotopyEquiv ((inlDgMod M (freeDiskDgMod C a n)).atObj b) :=
    fun b => inlDgMod_contractible_homotopyEquiv M (freeDiskDgMod C a n) b (hc b)
  exact ⟨hc, hhe, fun b => chainHomotopyEquiv_isQuasiIso _ (hhe b)⟩

/-- Conjunct 8: 2-out-of-3 for `IsDgQuasiIso` in `C-Mod`. -/
private theorem dgQuasiIso_two_of_three {k : CommRing} {C : DgCat k} {L M N : DgMod C}
    (φ : DgModMor L M) (ψ : DgModMor M N) :
    (IsDgQuasiIso φ → IsDgQuasiIso ψ → IsDgQuasiIso (DgModMor.comp ψ φ)) ∧
    (IsDgQuasiIso φ → IsDgQuasiIso (DgModMor.comp ψ φ) → IsDgQuasiIso ψ) ∧
    (IsDgQuasiIso ψ → IsDgQuasiIso (DgModMor.comp ψ φ) → IsDgQuasiIso φ) :=
  ⟨fun hφ hψ a => (quasiIso_two_of_three (φ.atObj a) (ψ.atObj a)).1 (hφ a) (hψ a),
   fun hφ hψφ a => (quasiIso_two_of_three (φ.atObj a) (ψ.atObj a)).2.1 (hφ a) (hψφ a),
   fun hψ hψφ a => (quasiIso_two_of_three (φ.atObj a) (ψ.atObj a)).2.2 (hψ a) (hψφ a)⟩

/-- Conjunct 9: Retract closure for `IsDgFib` and `IsDgQuasiIso` in `C-Mod`. -/
private theorem dgRetract_closure {k : CommRing} {C : DgCat k} {M N M' N' : DgMod C}
    (φ : DgModMor M N) (ψ : DgModMor M' N') (hret : IsDgRetract φ ψ) :
    (IsDgFib ψ → IsDgFib φ) ∧ (IsDgQuasiIso ψ → IsDgQuasiIso φ) := by
  rcases hret with ⟨i₁, r₁, i₂, r₂, hri₁, hri₂, hψi₁, hφr₁⟩
  have hret_a : ∀ a, IsChainRetract (φ.atObj a) (ψ.atObj a) := fun a =>
    ⟨i₁.atObj a, r₁.atObj a, i₂.atObj a, r₂.atObj a, hri₁ a, hri₂ a, hψi₁ a, hφr₁ a⟩
  exact ⟨fun h a => (chainRetract_closure (φ.atObj a) (ψ.atObj a) (hret_a a)).1 (h a),
         fun h a => (chainRetract_closure (φ.atObj a) (ψ.atObj a) (hret_a a)).2 (h a)⟩

/-- Conjunct 10: `C(k)`-enrichment compatibility [Ho1, 4.2.18]. -/
private theorem enrichment_compat {k : CommRing} (C : DgCat k) (a b : C.Ob) (m n : Int) :
    IsContractible (tensorDiskComplex ((freeDiskDgMod C a n).eval b) m) ∧
    (∃ (e : ChainMap (tensorSphereComplex ((freeSphereDgMod C a n).eval b) m)
          ((freeSphereDgMod C a (m + n + 1)).eval b))
       (eInv : ChainMap ((freeSphereDgMod C a (m + n + 1)).eval b)
          (tensorSphereComplex ((freeSphereDgMod C a n).eval b) m)),
      ChainMap.Eqv (ChainMap.comp eInv e)
        (ChainMap.id (tensorSphereComplex ((freeSphereDgMod C a n).eval b) m)) ∧
      ChainMap.Eqv (ChainMap.comp e eInv)
        (ChainMap.id ((freeSphereDgMod C a (m + n + 1)).eval b))) := by
  refine ⟨tensorDiskComplex_contractible _ m, ?_⟩
  let e : ChainMap (tensorSphereComplex ((freeSphereDgMod C a n).eval b) m)
      ((freeSphereDgMod C a (m + n + 1)).eval b) :=
    { f := fun q =>
        { toFun := fun x =>
            reidx (C.hom a b).obj (by omega : q - (m + 1) - (n + 1) = q - (m + n + 1 + 1)) x
          map_add := fun x y => by
            dsimp only [freeSphereDgMod, tensorSphereComplex] at x y ⊢
            exact reidx_add (C.hom a b).obj _ x y
          map_smul := fun r x => by
            dsimp only [freeSphereDgMod, tensorSphereComplex] at x ⊢
            exact reidx_smul (C.hom a b).obj _ r x }
      comm := fun q x => by
        dsimp only [freeSphereDgMod, tensorSphereComplex] at x ⊢
        rw [reidx_d, reidx_trans (C.hom a b).obj]
        have hshift : ∀ {u v : Int} (h : u = v) (z : ((C.hom a b).obj (u - (n + 1))).Carrier),
            reidx (fun r => (C.hom a b).obj (r - (n + 1))) h z =
            reidx (C.hom a b).obj (congrArg (· - (n + 1)) h) z := fun h _ => by cases h; rfl
        rw [hshift, reidx_trans (C.hom a b).obj, reidx_trans (C.hom a b).obj] }
  let eInv : ChainMap ((freeSphereDgMod C a (m + n + 1)).eval b)
      (tensorSphereComplex ((freeSphereDgMod C a n).eval b) m) :=
    { f := fun q =>
        { toFun := fun x =>
            reidx (C.hom a b).obj (by omega : q - (m + n + 1 + 1) = q - (m + 1) - (n + 1)) x
          map_add := fun x y => by
            dsimp only [freeSphereDgMod, tensorSphereComplex] at x y ⊢
            exact reidx_add (C.hom a b).obj _ x y
          map_smul := fun r x => by
            dsimp only [freeSphereDgMod, tensorSphereComplex] at x ⊢
            exact reidx_smul (C.hom a b).obj _ r x }
      comm := fun q x => by
        dsimp only [freeSphereDgMod, tensorSphereComplex] at x ⊢
        have hshift : ∀ {u v : Int} (h : u = v) (z : ((C.hom a b).obj (u - (n + 1))).Carrier),
            reidx (fun r => (C.hom a b).obj (r - (n + 1))) h z =
            reidx (C.hom a b).obj (congrArg (· - (n + 1)) h) z := fun h _ => by cases h; rfl
        rw [hshift, reidx_d, reidx_trans (C.hom a b).obj, reidx_trans (C.hom a b).obj,
            reidx_trans (C.hom a b).obj] }
  refine ⟨e, eInv, ?_, ?_⟩
  · intro q x
    dsimp only [ChainMap.comp, ChainMap.id, KLinMap.comp, KLinMap.id, e, eInv,
                freeSphereDgMod, tensorSphereComplex] at x ⊢
    rw [reidx_trans (C.hom a b).obj, reidx_refl]
  · intro q x
    dsimp only [ChainMap.comp, ChainMap.id, KLinMap.comp, KLinMap.id, e, eInv,
                freeSphereDgMod, tensorSphereComplex] at x ⊢
    rw [reidx_trans (C.hom a b).obj, reidx_refl]

/-- Conjunct 11: Concrete `ℤ[ε]/(ε²)` witness verifying non-degeneracy of generating cofibrations. -/
private theorem dualNumDga_witness (n : Int) :
    let C := dgaToDgCat dualNumDga
    IsContractible ((freeDiskDgMod C PUnit.unit n).eval PUnit.unit) ∧
    ¬ IsDgQuasiIso (freeSphereInclDisk C PUnit.unit n) := by
  let C := dgaToDgCat dualNumDga
  refine ⟨tensorDiskComplex_contractible (C.hom PUnit.unit PUnit.unit) n, ?_⟩
  intro hqi
  have hqi_inj := (hqi PUnit.unit).2 n
  have hx_cocycle : IsCocycle ((freeSphereDgMod C PUnit.unit n).eval PUnit.unit) (n + 1)
      (freeSphereGen C PUnit.unit n) :=
    freeSphereGen_cocycle C PUnit.unit n
  have hcoboundary : ∃ b : (((freeDiskDgMod C PUnit.unit n).eval PUnit.unit).obj n).Carrier,
      (((freeDiskDgMod C PUnit.unit n).eval PUnit.unit).d n).toFun b =
      (((freeSphereInclDisk C PUnit.unit n).atObj PUnit.unit).f (n + 1)).toFun
        (freeSphereGen C PUnit.unit n) :=
    ⟨freeDiskGen0 C PUnit.unit n, freeDisk_d_gen0 C PUnit.unit n⟩
  rcases hqi_inj (freeSphereGen C PUnit.unit n) hx_cocycle hcoboundary with ⟨a, ha⟩
  have hda_zero : (((freeSphereDgMod C PUnit.unit n).eval PUnit.unit).d n).toFun a =
      (((freeSphereDgMod C PUnit.unit n).eval PUnit.unit).obj (n + 1)).zero := by
    dsimp only [freeSphereDgMod, tensorSphereComplex, C, dgaToDgCat, dualNumDga, KLinMap.zero]
    exact reidx_zero (fun m => optKMod intCommRing (decide (m = 0) || decide (m = 1))) _
  have h01 : (((freeSphereDgMod C PUnit.unit n).eval PUnit.unit).obj (n + 1)).zero =
      freeSphereGen C PUnit.unit n := hda_zero.symm.trans ha
  dsimp only [freeSphereDgMod, tensorSphereComplex, freeSphereGen, C, dgaToDgCat, dualNumDga] at h01
  have htrans := congrArg
    (reidx (fun m => optKMod intCommRing (decide (m = 0) || decide (m = 1)))
      (by omega : n + 1 - (n + 1) = 0)) h01
  erw [reidx_zero, reidx_trans, reidx_refl] at htrans
  exact Int.zero_ne_one htrans

end OMA.P_mo_481190

theorem OMA.solution : type_of% @OMA.S_mo_481190.main :=
  ⟨fun _ _ _ p => OMA.P_mo_481190.rlp_zeroInclDisk_iff p,
   fun _ _ _ p => OMA.P_mo_481190.rlp_sphereInclDisk_iff p,
   fun _ _ _ _ f g => OMA.P_mo_481190.quasiIso_two_of_three f g,
   fun _ _ _ _ _ f g h => OMA.P_mo_481190.chainRetract_closure f g h,
   fun _ _ _ _ _ =>
     ⟨⟨OMA.P_mo_481190.toAdjSphere, OMA.P_mo_481190.fromAdjSphere,
       OMA.P_mo_481190.fromAdjSphere_toAdjSphere, OMA.P_mo_481190.toAdjSphere_fromAdjSphere⟩,
      ⟨OMA.P_mo_481190.toAdjDisk, OMA.P_mo_481190.fromAdjDisk,
       OMA.P_mo_481190.fromAdjDisk_toAdjDisk, OMA.P_mo_481190.toAdjDisk_fromAdjDisk⟩⟩,
   fun _ _ _ _ p => OMA.P_mo_481190.hirschhorn_transfer p,
   fun _ C a n M => OMA.P_mo_481190.kan_transfer_condition C a n M,
   fun _ _ _ _ _ φ ψ => OMA.P_mo_481190.dgQuasiIso_two_of_three φ ψ,
   fun _ _ _ _ _ _ φ ψ h => OMA.P_mo_481190.dgRetract_closure φ ψ h,
   fun _ C a b m n => OMA.P_mo_481190.enrichment_compat C a b m n,
   fun n => OMA.P_mo_481190.dualNumDga_witness n⟩
