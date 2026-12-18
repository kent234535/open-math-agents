import OMAStatements.S_mo_299838

open OMA.S_mo_299838

/-!
# Proof of MathOverflow 299838

We prove all four parts of the theorem from first principles:
1. 1-cocycle bijection `LParam A ≃ Cocycle1 A` and split-torus Local Langlands
   bijection `LParamClass (splitTorusAction W T_hat) ≃ GrpHom W T_hat.toGrp`.
2. Conjugacy invariance of pullbacks: `LParamConj A φ1 φ2 → RepIso (pullbackRep r φ1) (pullbackRep r φ2)`.
3. Descent of any Weil-group `LocalFactorSystem` to canonical, direct-sum-multiplicative
   local `L`-functions and `ε`-factors on `LParamClass A`.
4. Exact formal power series identities in `R[[X]]` for Tate and unramified Euler factors.
-/

/-! ## Section 1: Part 1 — 1-Cocycle & Split-Torus LLC Bijections -/

private theorem grp_cancel_left (G : Grp) {a b c : G.carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem cocycle_map_one {W : Grp} {A : TorusDualAction W} (c : Cocycle1 A) :
    c.toFun W.one = A.T_hat.one := by
  have h := c.cocycle_law W.one W.one
  rw [W.one_mul, A.act_one_grp] at h
  have h2 : A.T_hat.mul (c.toFun W.one) A.T_hat.one =
      A.T_hat.mul (c.toFun W.one) (c.toFun W.one) := by
    rw [A.T_hat.mul_one]
    exact h
  exact (grp_cancel_left A.T_hat.toGrp h2).symm

private theorem lParam_ext {W : Grp} {A : TorusDualAction W} {φ1 φ2 : LParam A}
    (h : ∀ w, (φ1.hom.toFun w).1 = (φ2.hom.toFun w).1) : φ1 = φ2 := by
  cases φ1 with
  | mk hom1 p1 =>
    cases φ2 with
    | mk hom2 p2 =>
      have hhom : hom1 = hom2 := by
        cases hom1 with
        | mk f1 mo1 mm1 =>
          cases hom2 with
          | mk f2 mo2 mm2 =>
            have hf : f1 = f2 := by
              funext w
              exact Prod.ext (h w) ((p1 w).trans (p2 w).symm)
            subst hf
            rfl
      subst hhom
      rfl

private theorem cocycle_ext {W : Grp} {A : TorusDualAction W} {c1 c2 : Cocycle1 A}
    (h : ∀ w, c1.toFun w = c2.toFun w) : c1 = c2 := by
  cases c1 with
  | mk f1 law1 =>
    cases c2 with
    | mk f2 law2 =>
      have hf : f1 = f2 := funext h
      subst hf
      rfl

private theorem grpHom_ext {G H : Grp} {f g : GrpHom G H}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f1 mo1 mm1 =>
    cases g with
    | mk f2 mo2 mm2 =>
      have hf : f1 = f2 := funext h
      subst hf
      rfl

private theorem lParam_cocycle_bij (W : Grp) (A : TorusDualAction W) :
    ∃ e : LParam A → Cocycle1 A, IsBijective e := by
  let e : LParam A → Cocycle1 A := fun φ =>
    { toFun := fun w => (φ.hom.toFun w).1
      cocycle_law := fun w1 w2 => by
        have h := congrArg Prod.fst (φ.hom.map_mul w1 w2)
        change (φ.hom.toFun (W.mul w1 w2)).1 =
          A.T_hat.mul (φ.hom.toFun w1).1 (A.act (φ.hom.toFun w1).2 (φ.hom.toFun w2).1) at h
        rw [φ.proj_eq_id w1] at h
        exact h }
  refine ⟨e, ?_, ?_⟩
  · intro φ1 φ2 h
    apply lParam_ext
    intro w
    exact congrArg (fun c => c.toFun w) h
  · intro c
    let φ : LParam A :=
      { hom :=
          { toFun := fun w => (c.toFun w, w)
            map_one := Prod.ext (cocycle_map_one c) rfl
            map_mul := fun w1 w2 => Prod.ext (c.cocycle_law w1 w2) rfl }
        proj_eq_id := fun _ => rfl }
    exact ⟨φ, cocycle_ext (fun _ => rfl)⟩

private theorem splitTorus_conj_eq (W : Grp) (T_hat : CommGrp)
    (φ1 φ2 : LParam (splitTorusAction W T_hat))
    (h : LParamConj (splitTorusAction W T_hat) φ1 φ2) :
    ∀ w : W.carrier, (φ1.hom.toFun w).1 = (φ2.hom.toFun w).1 := by
  rcases h with ⟨t, ht⟩
  intro w
  let a1 : T_hat.carrier := (φ1.hom.toFun w).1
  let a2 : T_hat.carrier := (φ2.hom.toFun w).1
  let t' : T_hat.carrier := t
  have hw : a2 = T_hat.mul (T_hat.mul t' a1) (T_hat.inv t') := congrArg Prod.fst (ht w)
  rw [T_hat.mul_comm t' a1, T_hat.mul_assoc, T_hat.mul_inv, T_hat.mul_one] at hw
  exact hw.symm

private theorem splitTorus_llc_bij (W : Grp) (T_hat : CommGrp) :
    ∃ e : LParamClass (splitTorusAction W T_hat) → GrpHom W T_hat.toGrp, IsBijective e := by
  let toHom : LParam (splitTorusAction W T_hat) → GrpHom W T_hat.toGrp := fun φ =>
    { toFun := fun w => (φ.hom.toFun w).1
      map_one := congrArg Prod.fst φ.hom.map_one
      map_mul := fun w1 w2 => congrArg Prod.fst (φ.hom.map_mul w1 w2) }
  let e : LParamClass (splitTorusAction W T_hat) → GrpHom W T_hat.toGrp :=
    Quot.lift toHom (fun φ1 φ2 h => grpHom_ext (splitTorus_conj_eq W T_hat φ1 φ2 h))
  refine ⟨e, ?_, ?_⟩
  · intro c1 c2 h
    induction c1 using Quot.ind with
    | _ φ1 =>
      induction c2 using Quot.ind with
      | _ φ2 =>
        have hφ : φ1 = φ2 := lParam_ext (fun w => congrArg (fun f => f.toFun w) h)
        rw [hφ]
  · intro f
    let φ : LParam (splitTorusAction W T_hat) :=
      { hom :=
          { toFun := fun w => (f.toFun w, w)
            map_one := Prod.ext f.map_one rfl
            map_mul := fun w1 w2 => Prod.ext (f.map_mul w1 w2) rfl }
        proj_eq_id := fun _ => rfl }
    exact ⟨Quot.mk (LParamConj (splitTorusAction W T_hat)) φ, grpHom_ext (fun _ => rfl)⟩

/-! ## Section 2: Parts 2 & 3 — Conjugacy Invariance and Well-Defined Torus Local Factors -/

private theorem conj_pullback_iso (W : Grp) (A : TorusDualAction W) (R : CommRing)
    (r : Rep (lGroup A) R) (φ1 φ2 : LParam A) (h : LParamConj A φ1 φ2) :
    RepIso (pullbackRep r φ1) (pullbackRep r φ2) := by
  rcases h with ⟨t, ht⟩
  let gt : (lGroup A).carrier := (t, W.one)
  let gtInv : (lGroup A).carrier := (lGroup A).inv gt
  refine ⟨r.mat gt, r.mat gtInv, ?_, ?_, ?_⟩
  · change rectMatMul R (r.mat gt) (r.mat gtInv) = matId R r.dim
    rw [← r.mat_mul, (lGroup A).mul_inv, r.mat_one]
  · change rectMatMul R (r.mat gtInv) (r.mat gt) = matId R r.dim
    rw [← r.mat_mul, (lGroup A).inv_mul, r.mat_one]
  · intro w
    have htw : φ2.hom.toFun w =
        (lGroup A).mul ((lGroup A).mul gt (φ1.hom.toFun w)) ((lGroup A).inv gt) := ht w
    have hmul : (lGroup A).mul (φ2.hom.toFun w) gt =
        (lGroup A).mul gt (φ1.hom.toFun w) := by
      rw [htw, (lGroup A).mul_assoc, (lGroup A).inv_mul, (lGroup A).mul_one]
    change rectMatMul R (r.mat gt) (r.mat (φ1.hom.toFun w)) =
      rectMatMul R (r.mat (φ2.hom.toFun w)) (r.mat gt)
    rw [← r.mat_mul, ← r.mat_mul, hmul]

private theorem torus_local_factors_exist (W : WeilData) (R : CommRing)
    (A : TorusDualAction W.W) (F : LocalFactorSystem W R) :
    ∃ (torusL : LParamClass A → Rep (lGroup A) R → FPS R)
      (torusEps : LParamClass A → Rep (lGroup A) R → FPS R),
      (∀ (φ : LParam A) (r : Rep (lGroup A) R),
        torusL (Quot.mk (LParamConj A) φ) r = F.L_factor (pullbackRep r φ) ∧
        torusEps (Quot.mk (LParamConj A) φ) r = F.eps_factor (pullbackRep r φ)) ∧
      (∀ (c : LParamClass A) (r1 r2 : Rep (lGroup A) R),
        torusL c (repDirectSum r1 r2) = fpsMul R (torusL c r1) (torusL c r2) ∧
        torusEps c (repDirectSum r1 r2) = fpsMul R (torusEps c r1) (torusEps c r2)) := by
  let torusL : LParamClass A → Rep (lGroup A) R → FPS R := fun c r =>
    Quot.lift (fun φ => F.L_factor (pullbackRep r φ))
      (fun φ1 φ2 h => F.L_iso_inv _ _ (conj_pullback_iso W.W A R r φ1 φ2 h)) c
  let torusEps : LParamClass A → Rep (lGroup A) R → FPS R := fun c r =>
    Quot.lift (fun φ => F.eps_factor (pullbackRep r φ))
      (fun φ1 φ2 h => F.eps_iso_inv _ _ (conj_pullback_iso W.W A R r φ1 φ2 h)) c
  refine ⟨torusL, torusEps, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro c r1 r2
  induction c using Quot.ind with
  | _ φ =>
    exact ⟨F.L_direct_sum (pullbackRep r1 φ) (pullbackRep r2 φ),
      F.eps_direct_sum (pullbackRep r1 φ) (pullbackRep r2 φ)⟩

/-! ## Section 3: Part 4 — Formal Power Series Identities for Tate & Unramified Euler Factors -/

private theorem ring_add_right_neg (R : CommRing) (a : R.carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_mul_zero (R : CommRing) (a : R.carrier) :
    R.mul a R.zero = R.zero := by
  have h1 : R.mul a (R.add R.zero R.zero) = R.add (R.mul a R.zero) (R.mul a R.zero) :=
    R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h1
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

private theorem ring_zero_mul (R : CommRing) (a : R.carrier) :
    R.mul R.zero a = R.zero := by
  rw [R.mul_comm]
  exact ring_mul_zero R a

private theorem ring_neg_mul (R : CommRing) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  have hsum : R.add (R.mul (R.neg a) b) (R.mul a b) = R.zero := by
    rw [← R.right_distrib, R.add_left_neg, ring_zero_mul]
  have h1 := congrArg (fun z => R.add z (R.neg (R.mul a b))) hsum
  rw [R.add_assoc, ring_add_right_neg, R.add_zero, R.zero_add] at h1
  exact h1

private def fpsShift {R : CommRing} (f : FPS R) : FPS R :=
  fun n => f (n + 1)

private def fpsAdd (R : CommRing) (f g : FPS R) : FPS R :=
  fun n => R.add (f n) (g n)

private def fpsScale (R : CommRing) (c : R.carrier) (f : FPS R) : FPS R :=
  fun n => R.mul c (f n)

private theorem cauchySum_add_left (R : CommRing) (f1 f2 g : FPS R) (n k : Nat) :
    cauchySum R (fpsAdd R f1 f2) g n k =
      R.add (cauchySum R f1 g n k) (cauchySum R f2 g n k) := by
  induction k with
  | zero => exact R.right_distrib (f1 0) (f2 0) (g n)
  | succ k ih =>
    change R.add (cauchySum R (fpsAdd R f1 f2) g n k)
        (R.mul (R.add (f1 (k + 1)) (f2 (k + 1))) (g (n - (k + 1)))) =
      R.add (R.add (cauchySum R f1 g n k) (R.mul (f1 (k + 1)) (g (n - (k + 1)))))
        (R.add (cauchySum R f2 g n k) (R.mul (f2 (k + 1)) (g (n - (k + 1)))))
    rw [ih, R.right_distrib]
    rw [R.add_assoc, ← R.add_assoc (cauchySum R f2 g n k),
        R.add_comm (cauchySum R f2 g n k), R.add_assoc (R.mul (f1 (k + 1)) (g (n - (k + 1)))),
        ← R.add_assoc]

private theorem cauchySum_scale_left (R : CommRing) (c : R.carrier) (f g : FPS R) (n k : Nat) :
    cauchySum R (fpsScale R c f) g n k = R.mul c (cauchySum R f g n k) := by
  induction k with
  | zero => exact R.mul_assoc c (f 0) (g n)
  | succ k ih =>
    change R.add (cauchySum R (fpsScale R c f) g n k)
        (R.mul (R.mul c (f (k + 1))) (g (n - (k + 1)))) =
      R.mul c (R.add (cauchySum R f g n k) (R.mul (f (k + 1)) (g (n - (k + 1)))))
    rw [ih, R.mul_assoc, ← R.left_distrib]

private theorem cauchySum_succ_shift (R : CommRing) (f g : FPS R) (n k : Nat) :
    cauchySum R f g (n + 1) (k + 1) =
      R.add (R.mul (f 0) (g (n + 1))) (cauchySum R (fpsShift f) g n k) := by
  induction k with
  | zero =>
    change R.add (R.mul (f 0) (g (n + 1))) (R.mul (f 1) (g (n + 1 - 1))) =
      R.add (R.mul (f 0) (g (n + 1))) (R.mul (f 1) (g n))
    rw [Nat.add_sub_cancel]
  | succ k ih =>
    change R.add (cauchySum R f g (n + 1) (k + 1))
        (R.mul (f (k + 2)) (g (n + 1 - (k + 2)))) =
      R.add (R.mul (f 0) (g (n + 1)))
        (R.add (cauchySum R (fpsShift f) g n k)
          (R.mul (f (k + 2)) (g (n - (k + 1)))))
    rw [ih, R.add_assoc, Nat.succ_sub_succ]

private theorem fpsMul_succ_left (R : CommRing) (f g : FPS R) (n : Nat) :
    fpsMul R f g (n + 1) =
      R.add (R.mul (f 0) (g (n + 1))) (fpsMul R (fpsShift f) g n) :=
  cauchySum_succ_shift R f g n n

private theorem fpsMul_succ_right (R : CommRing) (f g : FPS R) (n : Nat) :
    fpsMul R f g (n + 1) =
      R.add (fpsMul R f (fpsShift g) n) (R.mul (f (n + 1)) (g 0)) := by
  have haux : ∀ k : Nat, k ≤ n →
      cauchySum R f g (n + 1) k = cauchySum R f (fpsShift g) n k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      change R.add (cauchySum R f g (n + 1) k) (R.mul (f (k + 1)) (g (n + 1 - (k + 1)))) =
        R.add (cauchySum R f (fpsShift g) n k) (R.mul (f (k + 1)) (g (n - (k + 1) + 1)))
      have hle : k + 1 ≤ n := hk
      have hsub : n + 1 - (k + 1) = n - (k + 1) + 1 := by
        rw [Nat.succ_sub hle]
      rw [ih (Nat.le_of_succ_le hk), hsub]
  change R.add (cauchySum R f g (n + 1) n) (R.mul (f (n + 1)) (g (n + 1 - (n + 1)))) =
    R.add (cauchySum R f (fpsShift g) n n) (R.mul (f (n + 1)) (g 0))
  rw [haux n (Nat.le_refl n), Nat.sub_self]

private theorem fpsMul_comm (R : CommRing) (f g : FPS R) :
    fpsMul R f g = fpsMul R g f := by
  funext n
  revert f g
  induction n with
  | zero =>
    intro f g
    exact R.mul_comm (f 0) (g 0)
  | succ n ih =>
    intro f g
    rw [fpsMul_succ_left, fpsMul_succ_right, ih (fpsShift f) g, R.mul_comm (f 0) (g (n + 1)),
        R.add_comm]

private theorem fpsMul_assoc (R : CommRing) (f g h : FPS R) :
    fpsMul R (fpsMul R f g) h = fpsMul R f (fpsMul R g h) := by
  funext n
  revert f g h
  induction n with
  | zero =>
    intro f g h
    exact R.mul_assoc (f 0) (g 0) (h 0)
  | succ n ih =>
    intro f g h
    have hshift : fpsShift (fpsMul R f g) =
        fpsAdd R (fpsScale R (f 0) (fpsShift g)) (fpsMul R (fpsShift f) g) := by
      funext m
      exact fpsMul_succ_left R f g m
    rw [fpsMul_succ_left R (fpsMul R f g) h n, hshift]
    change R.add (R.mul (R.mul (f 0) (g 0)) (h (n + 1)))
        (cauchySum R (fpsAdd R (fpsScale R (f 0) (fpsShift g)) (fpsMul R (fpsShift f) g)) h n n) =
      fpsMul R f (fpsMul R g h) (n + 1)
    rw [cauchySum_add_left, cauchySum_scale_left]
    change R.add (R.mul (R.mul (f 0) (g 0)) (h (n + 1)))
        (R.add (R.mul (f 0) (fpsMul R (fpsShift g) h n))
          (fpsMul R (fpsMul R (fpsShift f) g) h n)) =
      fpsMul R f (fpsMul R g h) (n + 1)
    rw [ih (fpsShift f) g h, R.mul_assoc (f 0) (g 0) (h (n + 1)),
        ← R.add_assoc, ← R.left_distrib, ← fpsMul_succ_left R g h n,
        ← fpsMul_succ_left R f (fpsMul R g h) n]

private theorem fpsMul_one_left (R : CommRing) (f : FPS R) :
    fpsMul R (fpsOne R) f = f := by
  funext n
  cases n with
  | zero => exact R.one_mul (f 0)
  | succ n =>
    have hzero : ∀ k : Nat, cauchySum R (fpsShift (fpsOne R)) f n k = R.zero := by
      intro k
      induction k with
      | zero => exact ring_zero_mul R (f n)
      | succ k ih =>
        change R.add (cauchySum R (fpsShift (fpsOne R)) f n k)
            (R.mul R.zero (f (n - (k + 1)))) = R.zero
        rw [ih, ring_zero_mul, R.zero_add]
    rw [fpsMul_succ_left]
    change R.add (R.mul R.one (f (n + 1))) (cauchySum R (fpsShift (fpsOne R)) f n n) = f (n + 1)
    rw [R.one_mul, hzero n, R.add_zero]

private theorem fpsMul_linear_geom (R : CommRing) (a : R.carrier) :
    fpsMul R (fpsLinear R a) (tateL1 R true a) = fpsOne R := by
  funext n
  cases n with
  | zero => exact R.one_mul R.one
  | succ m =>
    cases m with
    | zero =>
      rw [fpsMul_succ_left]
      change R.add (R.mul R.one (R.mul R.one a)) (R.mul (R.neg a) R.one) = R.zero
      rw [R.one_mul, R.one_mul, R.mul_one, ring_add_right_neg]
    | succ k =>
      have hzero : ∀ j : Nat, cauchySum R (fpsShift (fpsShift (fpsLinear R a))) (fpsGeom R a) k j = R.zero := by
        intro j
        induction j with
        | zero => exact ring_zero_mul R (ringPow R a k)
        | succ j ih =>
          change R.add (cauchySum R (fpsShift (fpsShift (fpsLinear R a))) (fpsGeom R a) k j)
              (R.mul R.zero (ringPow R a (k - (j + 1)))) = R.zero
          rw [ih, ring_zero_mul, R.zero_add]
      rw [fpsMul_succ_left, fpsMul_succ_left]
      change R.add (R.mul R.one (R.mul (ringPow R a (k + 1)) a))
          (R.add (R.mul (R.neg a) (ringPow R a (k + 1)))
            (cauchySum R (fpsShift (fpsShift (fpsLinear R a))) (fpsGeom R a) k k)) = R.zero
      rw [hzero k, R.add_zero, R.one_mul, ring_neg_mul, R.mul_comm a (ringPow R a (k + 1)),
          ring_add_right_neg]

private theorem splitTorusL_append (R : CommRing) (l1 l2 : List (Bool × R.carrier)) :
    splitTorusL R (l1 ++ l2) = fpsMul R (splitTorusL R l1) (splitTorusL R l2) := by
  induction l1 with
  | nil => exact (fpsMul_one_left R (splitTorusL R l2)).symm
  | cons hd tl ih =>
    cases hd with
    | mk b a =>
      change fpsMul R (tateL1 R b a) (splitTorusL R (tl ++ l2)) =
        fpsMul R (fpsMul R (tateL1 R b a) (splitTorusL R tl)) (splitTorusL R l2)
      rw [ih, fpsMul_assoc]

private theorem eulerPoly_mul_unram (R : CommRing) (l : List R.carrier) :
    fpsMul R (eulerPoly R l) (splitTorusL R (l.map (fun a => (true, a)))) = fpsOne R := by
  induction l with
  | nil => exact fpsMul_one_left R (fpsOne R)
  | cons a rest ih =>
    change fpsMul R (fpsMul R (fpsLinear R a) (eulerPoly R rest))
        (fpsMul R (tateL1 R true a) (splitTorusL R (rest.map (fun x => (true, x))))) =
      fpsOne R
    rw [fpsMul_assoc R, ← fpsMul_assoc R (eulerPoly R rest),
        fpsMul_comm R (eulerPoly R rest) (tateL1 R true a),
        fpsMul_assoc R (tateL1 R true a), ← fpsMul_assoc R (fpsLinear R a),
        fpsMul_linear_geom R a, fpsMul_one_left R, ih]

/-! ## Section 4: Final Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_299838.main := by
  refine ⟨lParam_cocycle_bij, splitTorus_llc_bij, conj_pullback_iso, torus_local_factors_exist, ?_⟩
  intro R
  exact ⟨fun a => ⟨fpsMul_linear_geom R a, rfl⟩,
    splitTorusL_append R, eulerPoly_mul_unram R⟩
