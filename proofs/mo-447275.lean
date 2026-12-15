import OMAStatements.S_mo_447275

namespace OMA.P_mo_447275

open OMA.S_mo_447275

/-! ## Section 1: Elementary Field, `LinSpace`, and `tensorSpace` Lemmas -/

private lemma one_ne_zero_K {K : Type} [Field K] : (1 : K) ≠ 0 := by
  intro h
  rcases @Nontrivial.exists_pair_ne K _ with ⟨x, y, hxy⟩
  apply hxy
  rw [← one_mul x, ← one_mul y, h, zero_mul, zero_mul]

private lemma inv_mul_cancel_K {K : Type} [Field K] {a : K} (ha : a ≠ 0) :
    a⁻¹ * a = 1 := by
  rw [mul_comm]
  exact Field.mul_inv_cancel a ha

private lemma mul_inv_cancel_K {K : Type} [Field K] {a : K} (ha : a ≠ 0) :
    a * a⁻¹ = 1 :=
  Field.mul_inv_cancel a ha

private lemma two_eq_one_add_one {K : Type} [Field K] : ((2 : Nat) : K) = 1 + 1 := by
  rw [Nat.cast_succ, Nat.cast_one]

private lemma four_eq_two_mul_two {K : Type} [Field K] :
    ((4 : Nat) : K) = ((2 : Nat) : K) * ((2 : Nat) : K) := by
  rw [show (4 : Nat) = 3 + 1 from rfl, Nat.cast_succ,
      show (3 : Nat) = 2 + 1 from rfl, Nat.cast_succ,
      two_eq_one_add_one, mul_add, add_mul, one_mul, add_assoc]

private lemma v_add_zero {K : Type} [Field K] (V : LinSpace K) (x : V.carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private lemma v_add_right_neg {K : Type} [Field K] (V : LinSpace K) (x : V.carrier) :
    V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private lemma v_add_four {K : Type} [Field K] (V : LinSpace K) (a b c d : V.carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private lemma v_neg_unique {K : Type} [Field K] (V : LinSpace K) {x y : V.carrier}
    (h : V.add x y = V.zero) : x = V.neg y := by
  have h1 := congrArg (fun z => V.add z (V.neg y)) h
  rw [V.add_assoc, v_add_right_neg, v_add_zero, V.zero_add] at h1
  exact h1

private lemma v_neg_zero {K : Type} [Field K] (V : LinSpace K) : V.neg V.zero = V.zero :=
  (v_neg_unique V (V.zero_add V.zero)).symm

private lemma v_neg_neg {K : Type} [Field K] (V : LinSpace K) (x : V.carrier) :
    V.neg (V.neg x) = x :=
  (v_neg_unique V (v_add_right_neg V x)).symm

private lemma v_neg_add {K : Type} [Field K] (V : LinSpace K) (x y : V.carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) :=
  (LinMap.negMap (LinMap.id V)).map_add x y

private lemma v_smul_zero {K : Type} [Field K] (V : LinSpace K) (c : K) :
    V.smul c V.zero = V.zero :=
  ((LinMap.zeroMap V V).map_smul c V.zero).symm

private lemma v_zero_smul {K : Type} [Field K] (V : LinSpace K) (x : V.carrier) :
    V.smul 0 x = V.zero := by
  have h1 : V.add (V.smul 0 x) (V.smul 0 x) = V.smul 0 x := by
    rw [← V.add_smul, zero_add]
  have h2 := congrArg (V.add (V.neg (V.smul 0 x))) h1
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2
  exact h2

private lemma v_smul_neg {K : Type} [Field K] (V : LinSpace K) (c : K) (x : V.carrier) :
    V.smul c (V.neg x) = V.neg (V.smul c x) :=
  ((LinMap.negMap (LinMap.id V)).map_smul c x).symm

private lemma v_neg_smul {K : Type} [Field K] (V : LinSpace K) (c : K) (x : V.carrier) :
    V.smul (-c) x = V.neg (V.smul c x) := by
  apply v_neg_unique V
  rw [← V.add_smul, neg_add_cancel, v_zero_smul]

private lemma v_sub_self {K : Type} [Field K] (V : LinSpace K) (x : V.carrier) :
    V.sub x x = V.zero :=
  v_add_right_neg V x

private lemma v_sub_eq_zero_iff {K : Type} [Field K] (V : LinSpace K) (x y : V.carrier) :
    V.sub x y = V.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => V.add z y) h
    simp only [LinSpace.sub] at h1
    rw [V.add_assoc, V.add_left_neg, v_add_zero, V.zero_add] at h1
    exact h1
  · intro h; rw [h]; exact v_sub_self V y

private lemma linMap_map_zero {K : Type} [Field K] {V W : LinSpace K} (f : LinMap V W) :
    f.toFun V.zero = W.zero := by
  have h1 : W.add (f.toFun V.zero) (f.toFun V.zero) = f.toFun V.zero := by
    rw [← f.map_add, V.zero_add]
  have h2 := congrArg (W.add (W.neg (f.toFun V.zero))) h1
  rw [← W.add_assoc, W.add_left_neg, W.zero_add] at h2
  exact h2

private lemma linMap_map_neg {K : Type} [Field K] {V W : LinSpace K} (f : LinMap V W) (x : V.carrier) :
    f.toFun (V.neg x) = W.neg (f.toFun x) := by
  apply v_neg_unique W
  rw [← f.map_add, V.add_left_neg, linMap_map_zero]

private lemma linMap_map_sub {K : Type} [Field K] {V W : LinSpace K} (f : LinMap V W) (x y : V.carrier) :
    f.toFun (V.sub x y) = W.sub (f.toFun x) (f.toFun y) := by
  simp only [LinSpace.sub, f.map_add, linMap_map_neg]

private lemma bilin_zero_left {K : Type} [Field K] {V W U : LinSpace K}
    (f : BilinMap V W U) (y : W.carrier) : f.toFun V.zero y = U.zero := by
  have h1 : U.add (f.toFun V.zero y) (f.toFun V.zero y) = f.toFun V.zero y := by
    rw [← f.map_add_left, V.zero_add]
  have h2 := congrArg (U.add (U.neg (f.toFun V.zero y))) h1
  rw [← U.add_assoc, U.add_left_neg, U.zero_add] at h2
  exact h2

private lemma bilin_zero_right {K : Type} [Field K] {V W U : LinSpace K}
    (f : BilinMap V W U) (x : V.carrier) : f.toFun x W.zero = U.zero := by
  have h1 : U.add (f.toFun x W.zero) (f.toFun x W.zero) = f.toFun x W.zero := by
    rw [← f.map_add_right, W.zero_add]
  have h2 := congrArg (U.add (U.neg (f.toFun x W.zero))) h1
  rw [← U.add_assoc, U.add_left_neg, U.zero_add] at h2
  exact h2

private lemma bilin_neg_left {K : Type} [Field K] {V W U : LinSpace K}
    (f : BilinMap V W U) (x : V.carrier) (y : W.carrier) :
    f.toFun (V.neg x) y = U.neg (f.toFun x y) := by
  apply v_neg_unique U
  rw [← f.map_add_left, V.add_left_neg, bilin_zero_left]

private lemma bilin_neg_right {K : Type} [Field K] {V W U : LinSpace K}
    (f : BilinMap V W U) (x : V.carrier) (y : W.carrier) :
    f.toFun x (W.neg y) = U.neg (f.toFun x y) := by
  apply v_neg_unique U
  rw [← f.map_add_right, W.add_left_neg, bilin_zero_right]

private lemma bilin_sub_left {K : Type} [Field K] {V W U : LinSpace K}
    (f : BilinMap V W U) (x₁ x₂ : V.carrier) (y : W.carrier) :
    f.toFun (V.sub x₁ x₂) y = U.sub (f.toFun x₁ y) (f.toFun x₂ y) := by
  simp only [LinSpace.sub, f.map_add_left, bilin_neg_left]

private lemma bilin_sub_right {K : Type} [Field K] {V W U : LinSpace K}
    (f : BilinMap V W U) (x : V.carrier) (y₁ y₂ : W.carrier) :
    f.toFun x (W.sub y₁ y₂) = U.sub (f.toFun x y₁) (f.toFun x y₂) := by
  simp only [LinSpace.sub, f.map_add_right, bilin_neg_right]

/-! ### Tensor Product Evaluation & Induction Lemmas -/

private lemma linMap_tensor_ext {K : Type} [Field K] {V W U : LinSpace K}
    (f g : LinMap (tensorSpace V W) U)
    (h : ∀ v w, f.toFun (tPure v w) = g.toFun (tPure v w)) :
    ∀ x, f.toFun x = g.toFun x := by
  let q : TensorExpr K V W → (tensorSpace V W).carrier := Quot.mk (TensorRel V W)
  have haux : ∀ e : TensorExpr K V W, f.toFun (q e) = g.toFun (q e) := by
    intro e
    induction e with
    | zero => exact (linMap_map_zero f).trans (linMap_map_zero g).symm
    | pure v w => exact h v w
    | add a b iha ihb =>
        change f.toFun ((tensorSpace V W).add (q a) (q b)) =
          g.toFun ((tensorSpace V W).add (q a) (q b))
        rw [f.map_add, g.map_add, iha, ihb]
    | neg a iha =>
        change f.toFun ((tensorSpace V W).neg (q a)) =
          g.toFun ((tensorSpace V W).neg (q a))
        rw [linMap_map_neg f, linMap_map_neg g, iha]
    | smul c a iha =>
        change f.toFun ((tensorSpace V W).smul c (q a)) =
          g.toFun ((tensorSpace V W).smul c (q a))
        rw [f.map_smul, g.map_smul, iha]
  exact fun x => Quot.inductionOn x haux

private lemma tPure_add_left {K : Type} [Field K] {V W : LinSpace K}
    (x₁ x₂ : V.carrier) (y : W.carrier) :
    tPure (V.add x₁ x₂) y = (tensorSpace V W).add (tPure x₁ y) (tPure x₂ y) :=
  Quot.sound (TensorRel.pure_add_left x₁ x₂ y)

private lemma tPure_smul_left {K : Type} [Field K] {V W : LinSpace K}
    (c : K) (x : V.carrier) (y : W.carrier) :
    tPure (V.smul c x) y = (tensorSpace V W).smul c (tPure x y) :=
  Quot.sound (TensorRel.pure_smul_left c x y)

private lemma tPure_add_right {K : Type} [Field K] {V W : LinSpace K}
    (x : V.carrier) (y₁ y₂ : W.carrier) :
    tPure x (W.add y₁ y₂) = (tensorSpace V W).add (tPure x y₁) (tPure x y₂) :=
  Quot.sound (TensorRel.pure_add_right x y₁ y₂)

private lemma tPure_smul_right {K : Type} [Field K] {V W : LinSpace K}
    (c : K) (x : V.carrier) (y : W.carrier) :
    tPure x (W.smul c y) = (tensorSpace V W).smul c (tPure x y) :=
  Quot.sound (TensorRel.pure_smul_right c x y)

private lemma tPure_zero_left {K : Type} [Field K] {V W : LinSpace K} (y : W.carrier) :
    tPure V.zero y = (tensorSpace V W).zero := by
  have h : tPure (V.smul 0 V.zero) y = (tensorSpace V W).smul 0 (tPure V.zero y) :=
    tPure_smul_left 0 V.zero y
  rw [v_smul_zero, v_zero_smul] at h
  exact h

private lemma tPure_zero_right {K : Type} [Field K] {V W : LinSpace K} (x : V.carrier) :
    tPure x W.zero = (tensorSpace V W).zero := by
  have h : tPure x (W.smul 0 W.zero) = (tensorSpace V W).smul 0 (tPure x W.zero) :=
    tPure_smul_right 0 x W.zero
  rw [v_smul_zero, v_zero_smul] at h
  exact h

private lemma tPure_neg_left {K : Type} [Field K] {V W : LinSpace K} (x : V.carrier) (y : W.carrier) :
    tPure (V.neg x) y = (tensorSpace V W).neg (tPure x y) := by
  apply v_neg_unique (tensorSpace V W)
  rw [← tPure_add_left, V.add_left_neg, tPure_zero_left]

private lemma tPure_neg_right {K : Type} [Field K] {V W : LinSpace K} (x : V.carrier) (y : W.carrier) :
    tPure x (W.neg y) = (tensorSpace V W).neg (tPure x y) := by
  apply v_neg_unique (tensorSpace V W)
  rw [← tPure_add_right, W.add_left_neg, tPure_zero_right]

private lemma tPure_sub_left {K : Type} [Field K] {V W : LinSpace K}
    (x₁ x₂ : V.carrier) (y : W.carrier) :
    tPure (V.sub x₁ x₂) y = (tensorSpace V W).sub (tPure x₁ y) (tPure x₂ y) := by
  simp only [LinSpace.sub, tPure_add_left, tPure_neg_left]

private lemma tPure_sub_right {K : Type} [Field K] {V W : LinSpace K}
    (x : V.carrier) (y₁ y₂ : W.carrier) :
    tPure x (W.sub y₁ y₂) = (tensorSpace V W).sub (tPure x y₁) (tPure x y₂) := by
  simp only [LinSpace.sub, tPure_add_right, tPure_neg_right]

private lemma tensorLift_pure {K : Type} [Field K] {V W U : LinSpace K}
    (f : BilinMap V W U) (v : V.carrier) (w : W.carrier) :
    (tensorLift f).toFun (tPure v w) = f.toFun v w := rfl

private lemma tensorMap_pure {K : Type} [Field K] {V₁ V₂ W₁ W₂ : LinSpace K}
    (f : LinMap V₁ V₂) (g : LinMap W₁ W₂) (v : V₁.carrier) (w : W₁.carrier) :
    (tensorMap f g).toFun (tPure v w) = tPure (f.toFun v) (g.toFun w) := rfl

private lemma tensorSwap_pure {K : Type} [Field K] (V W : LinSpace K) (v : V.carrier) (w : W.carrier) :
    (tensorSwap V W).toFun (tPure v w) = tPure w v := rfl

private lemma tensorAssoc_pure {K : Type} [Field K] (U V W : LinSpace K)
    (u : U.carrier) (v : V.carrier) (w : W.carrier) :
    (tensorAssoc U V W).toFun (tPure (tPure u v) w) = tPure u (tPure v w) := rfl

private lemma tensorMul_pure {K : Type} [Field K] {V : LinSpace K} (mul : BilinMap V V V)
    (a₁ a₂ b₁ b₂ : V.carrier) :
    (tensorMul mul).toFun (tPure a₁ a₂) (tPure b₁ b₂) = tPure (mul.toFun a₁ b₁) (mul.toFun a₂ b₂) := rfl

private lemma tensorMap_comp {K : Type} [Field K] {V₁ V₂ V₃ W₁ W₂ W₃ : LinSpace K}
    (f₂ : LinMap V₂ V₃) (f₁ : LinMap V₁ V₂) (g₂ : LinMap W₂ W₃) (g₁ : LinMap W₁ W₂)
    (x : (tensorSpace V₁ W₁).carrier) :
    (tensorMap f₂ g₂).toFun ((tensorMap f₁ g₁).toFun x) =
      (tensorMap (LinMap.comp f₂ f₁) (LinMap.comp g₂ g₁)).toFun x :=
  linMap_tensor_ext
    (LinMap.comp (tensorMap f₂ g₂) (tensorMap f₁ g₁))
    (tensorMap (LinMap.comp f₂ f₁) (LinMap.comp g₂ g₁))
    (fun _ _ => rfl) x

private lemma tensorMap_add_left {K : Type} [Field K] {V₁ V₂ W₁ W₂ : LinSpace K}
    (f₁ f₂ : LinMap V₁ V₂) (g : LinMap W₁ W₂) (x : (tensorSpace V₁ W₁).carrier) :
    (tensorMap (LinMap.addMap f₁ f₂) g).toFun x =
      (tensorSpace V₂ W₂).add ((tensorMap f₁ g).toFun x) ((tensorMap f₂ g).toFun x) :=
  linMap_tensor_ext
    (tensorMap (LinMap.addMap f₁ f₂) g)
    (LinMap.addMap (tensorMap f₁ g) (tensorMap f₂ g))
    (fun v w => tPure_add_left (f₁.toFun v) (f₂.toFun v) (g.toFun w)) x

private lemma tensorMap_add_right {K : Type} [Field K] {V₁ V₂ W₁ W₂ : LinSpace K}
    (f : LinMap V₁ V₂) (g₁ g₂ : LinMap W₁ W₂) (x : (tensorSpace V₁ W₁).carrier) :
    (tensorMap f (LinMap.addMap g₁ g₂)).toFun x =
      (tensorSpace V₂ W₂).add ((tensorMap f g₁).toFun x) ((tensorMap f g₂).toFun x) :=
  linMap_tensor_ext
    (tensorMap f (LinMap.addMap g₁ g₂))
    (LinMap.addMap (tensorMap f g₁) (tensorMap f g₂))
    (fun v w => tPure_add_right (f.toFun v) (g₁.toFun w) (g₂.toFun w)) x

private lemma tensorMap_neg_left {K : Type} [Field K] {V₁ V₂ W₁ W₂ : LinSpace K}
    (f : LinMap V₁ V₂) (g : LinMap W₁ W₂) (x : (tensorSpace V₁ W₁).carrier) :
    (tensorMap (LinMap.negMap f) g).toFun x =
      (tensorSpace V₂ W₂).neg ((tensorMap f g).toFun x) :=
  linMap_tensor_ext
    (tensorMap (LinMap.negMap f) g)
    (LinMap.negMap (tensorMap f g))
    (fun v w => tPure_neg_left (f.toFun v) (g.toFun w)) x

private lemma tensorMap_neg_right {K : Type} [Field K] {V₁ V₂ W₁ W₂ : LinSpace K}
    (f : LinMap V₁ V₂) (g : LinMap W₁ W₂) (x : (tensorSpace V₁ W₁).carrier) :
    (tensorMap f (LinMap.negMap g)).toFun x =
      (tensorSpace V₂ W₂).neg ((tensorMap f g).toFun x) :=
  linMap_tensor_ext
    (tensorMap f (LinMap.negMap g))
    (LinMap.negMap (tensorMap f g))
    (fun v w => tPure_neg_right (f.toFun v) (g.toFun w)) x

private lemma tensorMap_zero_left {K : Type} [Field K] {V₁ V₂ W₁ W₂ : LinSpace K}
    (g : LinMap W₁ W₂) (x : (tensorSpace V₁ W₁).carrier) :
    (tensorMap (LinMap.zeroMap V₁ V₂) g).toFun x = (tensorSpace V₂ W₂).zero :=
  linMap_tensor_ext
    (tensorMap (LinMap.zeroMap V₁ V₂) g)
    (LinMap.zeroMap (tensorSpace V₁ W₁) (tensorSpace V₂ W₂))
    (fun _ w => tPure_zero_left (g.toFun w)) x

private lemma tensorMap_zero_right {K : Type} [Field K] {V₁ V₂ W₁ W₂ : LinSpace K}
    (f : LinMap V₁ V₂) (x : (tensorSpace V₁ W₁).carrier) :
    (tensorMap f (LinMap.zeroMap W₁ W₂)).toFun x = (tensorSpace V₂ W₂).zero :=
  linMap_tensor_ext
    (tensorMap f (LinMap.zeroMap W₁ W₂))
    (LinMap.zeroMap (tensorSpace V₁ W₁) (tensorSpace V₂ W₂))
    (fun v _ => tPure_zero_right (f.toFun v)) x

private lemma tensorAssoc_natural {K : Type} [Field K] {U₁ U₂ V₁ V₂ W₁ W₂ : LinSpace K}
    (f : LinMap U₁ U₂) (g : LinMap V₁ V₂) (h : LinMap W₁ W₂)
    (x : (tensorSpace (tensorSpace U₁ V₁) W₁).carrier) :
    (tensorAssoc U₂ V₂ W₂).toFun ((tensorMap (tensorMap f g) h).toFun x) =
      (tensorMap f (tensorMap g h)).toFun ((tensorAssoc U₁ V₁ W₁).toFun x) := by
  refine linMap_tensor_ext
    (LinMap.comp (tensorAssoc U₂ V₂ W₂) (tensorMap (tensorMap f g) h))
    (LinMap.comp (tensorMap f (tensorMap g h)) (tensorAssoc U₁ V₁ W₁)) ?_ x
  intro uv w
  have h1 : ∀ z : (tensorSpace U₁ V₁).carrier,
      (tensorAssoc U₂ V₂ W₂).toFun ((tensorMap (tensorMap f g) h).toFun (tPure z w)) =
      (tensorMap f (tensorMap g h)).toFun ((tensorAssoc U₁ V₁ W₁).toFun (tPure z w)) := by
    let lhs : LinMap (tensorSpace U₁ V₁) (tensorSpace U₂ (tensorSpace V₂ W₂)) :=
      { toFun := fun z => (tensorAssoc U₂ V₂ W₂).toFun ((tensorMap (tensorMap f g) h).toFun (tPure z w))
        map_add := fun a b => by
          rw [tPure_add_left, (tensorMap _ _).map_add, (tensorAssoc _ _ _).map_add]
        map_smul := fun c a => by
          rw [tPure_smul_left, (tensorMap _ _).map_smul, (tensorAssoc _ _ _).map_smul] }
    let rhs : LinMap (tensorSpace U₁ V₁) (tensorSpace U₂ (tensorSpace V₂ W₂)) :=
      { toFun := fun z => (tensorMap f (tensorMap g h)).toFun ((tensorAssoc U₁ V₁ W₁).toFun (tPure z w))
        map_add := fun a b => by
          rw [tPure_add_left, (tensorAssoc _ _ _).map_add, (tensorMap _ _).map_add]
        map_smul := fun c a => by
          rw [tPure_smul_left, (tensorAssoc _ _ _).map_smul, (tensorMap _ _).map_smul] }
    exact linMap_tensor_ext lhs rhs (fun _ _ => rfl)
  exact h1 uv

private lemma tensorMul_assoc {K : Type} [Field K] (A : AssocAlg K)
    (x y z : (tensorSpace A.V A.V).carrier) :
    (tensorMul A.mul).toFun ((tensorMul A.mul).toFun x y) z =
      (tensorMul A.mul).toFun x ((tensorMul A.mul).toFun y z) := by
  let S := tensorSpace A.V A.V
  let m2 := tensorMul A.mul
  -- Fix y, z; induct on x
  let L1 (y z : S.carrier) : LinMap S S :=
    { toFun := fun x => m2.toFun (m2.toFun x y) z
      map_add := fun a b => by rw [m2.map_add_left, m2.map_add_left]
      map_smul := fun c a => by rw [m2.map_smul_left, m2.map_smul_left] }
  let R1 (y z : S.carrier) : LinMap S S :=
    { toFun := fun x => m2.toFun x (m2.toFun y z)
      map_add := fun a b => m2.map_add_left a b _
      map_smul := fun c a => m2.map_smul_left c a _ }
  refine linMap_tensor_ext (L1 y z) (R1 y z) ?_ x
  intro a₁ a₂
  let L2 (z : S.carrier) : LinMap S S :=
    { toFun := fun y => m2.toFun (m2.toFun (tPure a₁ a₂) y) z
      map_add := fun b c => by rw [m2.map_add_right, m2.map_add_left]
      map_smul := fun c b => by rw [m2.map_smul_right, m2.map_smul_left] }
  let R2 (z : S.carrier) : LinMap S S :=
    { toFun := fun y => m2.toFun (tPure a₁ a₂) (m2.toFun y z)
      map_add := fun b c => by rw [m2.map_add_left, m2.map_add_right]
      map_smul := fun c b => by rw [m2.map_smul_left, m2.map_smul_right] }
  refine linMap_tensor_ext (L2 z) (R2 z) ?_ y
  intro b₁ b₂
  let L3 : LinMap S S :=
    { toFun := fun z => m2.toFun (m2.toFun (tPure a₁ a₂) (tPure b₁ b₂)) z
      map_add := fun c d => m2.map_add_right _ c d
      map_smul := fun c d => m2.map_smul_right c _ d }
  let R3 : LinMap S S :=
    { toFun := fun z => m2.toFun (tPure a₁ a₂) (m2.toFun (tPure b₁ b₂) z)
      map_add := fun c d => by rw [m2.map_add_right, m2.map_add_right]
      map_smul := fun c d => by rw [m2.map_smul_right, m2.map_smul_right] }
  refine linMap_tensor_ext L3 R3 ?_ z
  intro c₁ c₂
  show tPure (A.mul.toFun (A.mul.toFun a₁ b₁) c₁) (A.mul.toFun (A.mul.toFun a₂ b₂) c₂) =
       tPure (A.mul.toFun a₁ (A.mul.toFun b₁ c₁)) (A.mul.toFun a₂ (A.mul.toFun b₂ c₂))
  rw [A.mul_assoc, A.mul_assoc]

/-! ## Section 2: Part 1 — Gerstenhaber-Schack Bicomplex & First-Order Deformations -/

private lemma v_cancel12 {K : Type} [Field K] (V : LinSpace K)
    (x1 x2 x3 x4 x5 x6 : V.carrier) :
    V.add (V.add (V.add (V.add (V.add x1 (V.neg x2)) x3)
                        (V.add (V.add (V.neg x1) x4) (V.neg x5)))
                 (V.add (V.add x2 (V.neg x4)) x6))
          (V.add (V.add (V.neg x3) x5) (V.neg x6)) = V.zero := by
  have h1 : V.add (V.add (V.add x1 (V.neg x2)) x3)
      (V.add (V.add (V.neg x1) x4) (V.neg x5)) =
      V.add (V.add (V.neg x2) x4) (V.add x3 (V.neg x5)) := by
    rw [v_add_four V (V.add x1 (V.neg x2)) x3 (V.add (V.neg x1) x4) (V.neg x5),
        v_add_four V x1 (V.neg x2) (V.neg x1) x4, v_add_right_neg, V.zero_add]
  have h2 : V.add (V.add (V.add x2 (V.neg x4)) x6)
      (V.add (V.add (V.neg x3) x5) (V.neg x6)) =
      V.add (V.add x2 (V.neg x4)) (V.add (V.neg x3) x5) := by
    rw [v_add_four V (V.add x2 (V.neg x4)) x6 (V.add (V.neg x3) x5) (V.neg x6),
        v_add_right_neg, v_add_zero]
  rw [V.add_assoc (V.add (V.add (V.add x1 (V.neg x2)) x3) (V.add (V.add (V.neg x1) x4) (V.neg x5))),
      h2, h1,
      v_add_four V (V.add (V.neg x2) x4) (V.add x3 (V.neg x5)) (V.add x2 (V.neg x4)) (V.add (V.neg x3) x5),
      v_add_four V (V.neg x2) x4 x2 (V.neg x4), V.add_left_neg, v_add_right_neg, V.zero_add,
      v_add_four V x3 (V.neg x5) (V.neg x3) x5, v_add_right_neg, V.add_left_neg, V.zero_add, V.zero_add]

private lemma gsDh21_gsDh11 {K : Type} [Field K] (A : Bialgebra K)
    (f : LinMap A.V A.V) (a b c : A.V.carrier) :
    gsDh21 A (gsDh11 A f) a b c = A.V.zero := by
  simp only [gsDh21, gsDh11, tensorLift_pure, LinSpace.sub]
  rw [A.mul.map_add_right, A.mul.map_add_right, bilin_neg_right,
      A.mul.map_add_left, A.mul.map_add_left, bilin_neg_left,
      v_neg_add, v_neg_add, v_neg_neg, v_neg_add, v_neg_add, v_neg_neg]
  repeat rw [A.mul_assoc]
  exact v_cancel12 A.V _ _ _ _ _ _

private lemma gsDv12_gsDv11 {K : Type} [Field K] (A : Bialgebra K)
    (f : LinMap A.V A.V) (a : A.V.carrier) :
    gsDv12 A (gsDv11 A f) a = (tensorSpace A.V (tensorSpace A.V A.V)).zero := by
  let α := tensorAssoc A.V A.V A.V
  let Δ := A.comul
  let idV := LinMap.id A.V
  have hid2 : ∀ z : (tensorSpace A.V A.V).carrier, (tensorMap idV idV).toFun z = z :=
    linMap_tensor_ext (tensorMap idV idV) (LinMap.id (tensorSpace A.V A.V)) (fun _ _ => rfl)
  simp only [gsDv12, gsDv11, LinSpace.sub]
  rw [tensorMap_add_right, tensorMap_add_right, tensorMap_neg_right,
      tensorMap_add_left, tensorMap_add_left, tensorMap_neg_left]
  simp only [LinMap.addMap, LinMap.negMap]
  rw [(tensorMap Δ idV).map_add, (tensorMap Δ idV).map_add, linMap_map_neg (tensorMap Δ idV),
      α.map_add, α.map_add, linMap_map_neg α,
      (tensorMap idV Δ).map_add, (tensorMap idV Δ).map_add, linMap_map_neg (tensorMap idV Δ),
      α.map_add, α.map_add, linMap_map_neg α]
  have c1 : (tensorMap idV (LinMap.comp (tensorMap idV f) Δ)).toFun (Δ.toFun a) =
      (tensorMap idV (tensorMap idV f)).toFun ((tensorMap idV Δ).toFun (Δ.toFun a)) := by
    rw [tensorMap_comp]; rfl
  have c2 : α.toFun ((tensorMap Δ idV).toFun ((LinMap.comp (tensorMap idV f) Δ).toFun a)) =
      (tensorMap idV (tensorMap idV f)).toFun ((tensorMap idV Δ).toFun (Δ.toFun a)) := by
    change α.toFun ((tensorMap Δ idV).toFun ((tensorMap idV f).toFun (Δ.toFun a))) = _
    rw [tensorMap_comp]
    have h1 : (tensorMap (LinMap.comp Δ idV) (LinMap.comp idV f)).toFun (Δ.toFun a) =
        (tensorMap (tensorMap idV idV) f).toFun ((tensorMap Δ idV).toFun (Δ.toFun a)) := by
      rw [tensorMap_comp]
      refine linMap_tensor_ext _ _ (fun u v => ?_) (Δ.toFun a)
      simp only [tensorMap_pure, LinMap.comp]
      rw [hid2]; rfl
    rw [h1, tensorAssoc_natural, A.coassoc]
  have c3 : (tensorMap idV (LinMap.comp Δ f)).toFun (Δ.toFun a) =
      (tensorMap idV Δ).toFun ((LinMap.comp (tensorMap idV f) Δ).toFun a) := by
    change (tensorMap idV (LinMap.comp Δ f)).toFun (Δ.toFun a) =
      (tensorMap idV Δ).toFun ((tensorMap idV f).toFun (Δ.toFun a))
    rw [tensorMap_comp]; rfl
  have c4 : (tensorMap idV (LinMap.comp (tensorMap f idV) Δ)).toFun (Δ.toFun a) =
      (tensorMap idV (tensorMap f idV)).toFun ((tensorMap idV Δ).toFun (Δ.toFun a)) := by
    rw [tensorMap_comp]; rfl
  have c5 : α.toFun ((tensorMap (LinMap.comp (tensorMap idV f) Δ) idV).toFun (Δ.toFun a)) =
      (tensorMap idV (tensorMap f idV)).toFun ((tensorMap idV Δ).toFun (Δ.toFun a)) := by
    have h1 : (tensorMap (LinMap.comp (tensorMap idV f) Δ) idV).toFun (Δ.toFun a) =
        (tensorMap (tensorMap idV f) idV).toFun ((tensorMap Δ idV).toFun (Δ.toFun a)) := by
      rw [tensorMap_comp]; rfl
    rw [h1, tensorAssoc_natural, A.coassoc]
  have c6 : α.toFun ((tensorMap Δ idV).toFun ((LinMap.comp Δ f).toFun a)) =
      (tensorMap idV Δ).toFun ((LinMap.comp Δ f).toFun a) := A.coassoc (f.toFun a)
  have c7 : α.toFun ((tensorMap Δ idV).toFun ((LinMap.comp (tensorMap f idV) Δ).toFun a)) =
      α.toFun ((tensorMap (LinMap.comp Δ f) idV).toFun (Δ.toFun a)) := by
    change α.toFun ((tensorMap Δ idV).toFun ((tensorMap f idV).toFun (Δ.toFun a))) = _
    rw [tensorMap_comp]; rfl
  have c8 : α.toFun ((tensorMap (LinMap.comp (tensorMap f idV) Δ) idV).toFun (Δ.toFun a)) =
      (tensorMap idV Δ).toFun ((LinMap.comp (tensorMap f idV) Δ).toFun a) := by
    have h1 : (tensorMap (LinMap.comp (tensorMap f idV) Δ) idV).toFun (Δ.toFun a) =
        (tensorMap (tensorMap f idV) idV).toFun ((tensorMap Δ idV).toFun (Δ.toFun a)) := by
      rw [tensorMap_comp]; rfl
    rw [h1, tensorAssoc_natural, A.coassoc]
    change (tensorMap f (tensorMap idV idV)).toFun ((tensorMap idV Δ).toFun (Δ.toFun a)) =
      (tensorMap idV Δ).toFun ((tensorMap f idV).toFun (Δ.toFun a))
    rw [tensorMap_comp, tensorMap_comp]
    refine linMap_tensor_ext _ _ (fun u v => ?_) (Δ.toFun a)
    simp only [tensorMap_pure, LinMap.comp]
    rw [hid2]; rfl
  rw [c1, c2, c3, c4, c5, c6, c7, c8]
  rw [v_neg_add, v_neg_add, v_neg_neg, v_neg_add, v_neg_add, v_neg_neg]
  exact v_cancel12 (tensorSpace A.V (tensorSpace A.V A.V)) _ _ _ _ _ _

private lemma gsDv21_gsDh11_eq_gsDh12_gsDv11 {K : Type} [Field K] (A : Bialgebra K)
    (f : LinMap A.V A.V) (a b : A.V.carrier) :
    gsDv21 A (gsDh11 A f) a b = gsDh12 A (gsDv11 A f) a b := by
  let S := tensorSpace A.V A.V
  let m2 := tensorMul A.mul
  let mLin := tensorLift A.mul
  let Δ := A.comul
  let idV := LinMap.id A.V
  -- Decompose gsDh11 A f = g1 - g2 + g3 as linear maps A⊗A → A
  let g1 : LinMap S A.V := LinMap.comp mLin (tensorMap idV f)
  let g2 : LinMap S A.V := LinMap.comp f mLin
  let g3 : LinMap S A.V := LinMap.comp mLin (tensorMap f idV)
  have hdh : ∀ z : S.carrier,
      (gsDh11 A f).toFun z =
        A.V.add (A.V.add (g1.toFun z) (A.V.neg (g2.toFun z))) (g3.toFun z) :=
    linMap_tensor_ext (gsDh11 A f)
      (LinMap.addMap (LinMap.addMap g1 (LinMap.negMap g2)) g3) (fun _ _ => rfl)
  -- Helper: (tensorMap mLin g1) ∘ tensorMiddleSwap = m2 ∘ (id ⊗ (id ⊗ f))
  have hm_g1 : ∀ u v : S.carrier,
      (tensorMap mLin g1).toFun ((tensorMiddleSwap A.V).toFun (tPure u v)) =
        m2.toFun u ((tensorMap idV f).toFun v) := by
    intro u v
    let L1 : LinMap S S :=
      { toFun := fun u => (tensorMap mLin g1).toFun ((tensorMiddleSwap A.V).toFun (tPure u v))
        map_add := fun x y => by
          rw [tPure_add_left, (tensorMiddleSwap A.V).map_add, (tensorMap mLin g1).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_left, (tensorMiddleSwap A.V).map_smul, (tensorMap mLin g1).map_smul] }
    let R1 : LinMap S S :=
      { toFun := fun u => m2.toFun u ((tensorMap idV f).toFun v)
        map_add := fun x y => m2.map_add_left x y _
        map_smul := fun c x => m2.map_smul_left c x _ }
    refine linMap_tensor_ext L1 R1 ?_ u
    intro a₁ a₂
    let L2 : LinMap S S :=
      { toFun := fun v => (tensorMap mLin g1).toFun ((tensorMiddleSwap A.V).toFun (tPure (tPure a₁ a₂) v))
        map_add := fun x y => by
          rw [tPure_add_right, (tensorMiddleSwap A.V).map_add, (tensorMap mLin g1).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_right, (tensorMiddleSwap A.V).map_smul, (tensorMap mLin g1).map_smul] }
    let R2 : LinMap S S :=
      { toFun := fun v => m2.toFun (tPure a₁ a₂) ((tensorMap idV f).toFun v)
        map_add := fun x y => by rw [(tensorMap idV f).map_add, m2.map_add_right]
        map_smul := fun c x => by rw [(tensorMap idV f).map_smul, m2.map_smul_right] }
    exact linMap_tensor_ext L2 R2 (fun _ _ => rfl) v
  have hm_g2 : ∀ u v : S.carrier,
      (tensorMap mLin g2).toFun ((tensorMiddleSwap A.V).toFun (tPure u v)) =
        (tensorMap idV f).toFun (m2.toFun u v) := by
    intro u v
    let L1 : LinMap S S :=
      { toFun := fun u => (tensorMap mLin g2).toFun ((tensorMiddleSwap A.V).toFun (tPure u v))
        map_add := fun x y => by
          rw [tPure_add_left, (tensorMiddleSwap A.V).map_add, (tensorMap mLin g2).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_left, (tensorMiddleSwap A.V).map_smul, (tensorMap mLin g2).map_smul] }
    let R1 : LinMap S S :=
      { toFun := fun u => (tensorMap idV f).toFun (m2.toFun u v)
        map_add := fun x y => by rw [m2.map_add_left, (tensorMap idV f).map_add]
        map_smul := fun c x => by rw [m2.map_smul_left, (tensorMap idV f).map_smul] }
    refine linMap_tensor_ext L1 R1 ?_ u
    intro a₁ a₂
    let L2 : LinMap S S :=
      { toFun := fun v => (tensorMap mLin g2).toFun ((tensorMiddleSwap A.V).toFun (tPure (tPure a₁ a₂) v))
        map_add := fun x y => by
          rw [tPure_add_right, (tensorMiddleSwap A.V).map_add, (tensorMap mLin g2).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_right, (tensorMiddleSwap A.V).map_smul, (tensorMap mLin g2).map_smul] }
    let R2 : LinMap S S :=
      { toFun := fun v => (tensorMap idV f).toFun (m2.toFun (tPure a₁ a₂) v)
        map_add := fun x y => by rw [m2.map_add_right, (tensorMap idV f).map_add]
        map_smul := fun c x => by rw [m2.map_smul_right, (tensorMap idV f).map_smul] }
    exact linMap_tensor_ext L2 R2 (fun _ _ => rfl) v
  have hm_g3 : ∀ u v : S.carrier,
      (tensorMap mLin g3).toFun ((tensorMiddleSwap A.V).toFun (tPure u v)) =
        m2.toFun ((tensorMap idV f).toFun u) v := by
    intro u v
    let L1 : LinMap S S :=
      { toFun := fun u => (tensorMap mLin g3).toFun ((tensorMiddleSwap A.V).toFun (tPure u v))
        map_add := fun x y => by
          rw [tPure_add_left, (tensorMiddleSwap A.V).map_add, (tensorMap mLin g3).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_left, (tensorMiddleSwap A.V).map_smul, (tensorMap mLin g3).map_smul] }
    let R1 : LinMap S S :=
      { toFun := fun u => m2.toFun ((tensorMap idV f).toFun u) v
        map_add := fun x y => by rw [(tensorMap idV f).map_add, m2.map_add_left]
        map_smul := fun c x => by rw [(tensorMap idV f).map_smul, m2.map_smul_left] }
    refine linMap_tensor_ext L1 R1 ?_ u
    intro a₁ a₂
    let L2 : LinMap S S :=
      { toFun := fun v => (tensorMap mLin g3).toFun ((tensorMiddleSwap A.V).toFun (tPure (tPure a₁ a₂) v))
        map_add := fun x y => by
          rw [tPure_add_right, (tensorMiddleSwap A.V).map_add, (tensorMap mLin g3).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_right, (tensorMiddleSwap A.V).map_smul, (tensorMap mLin g3).map_smul] }
    let R2 : LinMap S S :=
      { toFun := fun v => m2.toFun ((tensorMap idV f).toFun (tPure a₁ a₂)) v
        map_add := fun x y => m2.map_add_right _ x y
        map_smul := fun c x => m2.map_smul_right c _ x }
    exact linMap_tensor_ext L2 R2 (fun _ _ => rfl) v
  have hg1_m : ∀ u v : S.carrier,
      (tensorMap g1 mLin).toFun ((tensorMiddleSwap A.V).toFun (tPure u v)) =
        m2.toFun u ((tensorMap f idV).toFun v) := by
    intro u v
    let L1 : LinMap S S :=
      { toFun := fun u => (tensorMap g1 mLin).toFun ((tensorMiddleSwap A.V).toFun (tPure u v))
        map_add := fun x y => by
          rw [tPure_add_left, (tensorMiddleSwap A.V).map_add, (tensorMap g1 mLin).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_left, (tensorMiddleSwap A.V).map_smul, (tensorMap g1 mLin).map_smul] }
    let R1 : LinMap S S :=
      { toFun := fun u => m2.toFun u ((tensorMap f idV).toFun v)
        map_add := fun x y => m2.map_add_left x y _
        map_smul := fun c x => m2.map_smul_left c x _ }
    refine linMap_tensor_ext L1 R1 ?_ u
    intro a₁ a₂
    let L2 : LinMap S S :=
      { toFun := fun v => (tensorMap g1 mLin).toFun ((tensorMiddleSwap A.V).toFun (tPure (tPure a₁ a₂) v))
        map_add := fun x y => by
          rw [tPure_add_right, (tensorMiddleSwap A.V).map_add, (tensorMap g1 mLin).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_right, (tensorMiddleSwap A.V).map_smul, (tensorMap g1 mLin).map_smul] }
    let R2 : LinMap S S :=
      { toFun := fun v => m2.toFun (tPure a₁ a₂) ((tensorMap f idV).toFun v)
        map_add := fun x y => by rw [(tensorMap f idV).map_add, m2.map_add_right]
        map_smul := fun c x => by rw [(tensorMap f idV).map_smul, m2.map_smul_right] }
    exact linMap_tensor_ext L2 R2 (fun _ _ => rfl) v
  have hg2_m : ∀ u v : S.carrier,
      (tensorMap g2 mLin).toFun ((tensorMiddleSwap A.V).toFun (tPure u v)) =
        (tensorMap f idV).toFun (m2.toFun u v) := by
    intro u v
    let L1 : LinMap S S :=
      { toFun := fun u => (tensorMap g2 mLin).toFun ((tensorMiddleSwap A.V).toFun (tPure u v))
        map_add := fun x y => by
          rw [tPure_add_left, (tensorMiddleSwap A.V).map_add, (tensorMap g2 mLin).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_left, (tensorMiddleSwap A.V).map_smul, (tensorMap g2 mLin).map_smul] }
    let R1 : LinMap S S :=
      { toFun := fun u => (tensorMap f idV).toFun (m2.toFun u v)
        map_add := fun x y => by rw [m2.map_add_left, (tensorMap f idV).map_add]
        map_smul := fun c x => by rw [m2.map_smul_left, (tensorMap f idV).map_smul] }
    refine linMap_tensor_ext L1 R1 ?_ u
    intro a₁ a₂
    let L2 : LinMap S S :=
      { toFun := fun v => (tensorMap g2 mLin).toFun ((tensorMiddleSwap A.V).toFun (tPure (tPure a₁ a₂) v))
        map_add := fun x y => by
          rw [tPure_add_right, (tensorMiddleSwap A.V).map_add, (tensorMap g2 mLin).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_right, (tensorMiddleSwap A.V).map_smul, (tensorMap g2 mLin).map_smul] }
    let R2 : LinMap S S :=
      { toFun := fun v => (tensorMap f idV).toFun (m2.toFun (tPure a₁ a₂) v)
        map_add := fun x y => by rw [m2.map_add_right, (tensorMap f idV).map_add]
        map_smul := fun c x => by rw [m2.map_smul_right, (tensorMap f idV).map_smul] }
    exact linMap_tensor_ext L2 R2 (fun _ _ => rfl) v
  have hg3_m : ∀ u v : S.carrier,
      (tensorMap g3 mLin).toFun ((tensorMiddleSwap A.V).toFun (tPure u v)) =
        m2.toFun ((tensorMap f idV).toFun u) v := by
    intro u v
    let L1 : LinMap S S :=
      { toFun := fun u => (tensorMap g3 mLin).toFun ((tensorMiddleSwap A.V).toFun (tPure u v))
        map_add := fun x y => by
          rw [tPure_add_left, (tensorMiddleSwap A.V).map_add, (tensorMap g3 mLin).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_left, (tensorMiddleSwap A.V).map_smul, (tensorMap g3 mLin).map_smul] }
    let R1 : LinMap S S :=
      { toFun := fun u => m2.toFun ((tensorMap f idV).toFun u) v
        map_add := fun x y => by rw [(tensorMap f idV).map_add, m2.map_add_left]
        map_smul := fun c x => by rw [(tensorMap f idV).map_smul, m2.map_smul_left] }
    refine linMap_tensor_ext L1 R1 ?_ u
    intro a₁ a₂
    let L2 : LinMap S S :=
      { toFun := fun v => (tensorMap g3 mLin).toFun ((tensorMiddleSwap A.V).toFun (tPure (tPure a₁ a₂) v))
        map_add := fun x y => by
          rw [tPure_add_right, (tensorMiddleSwap A.V).map_add, (tensorMap g3 mLin).map_add]
        map_smul := fun c x => by
          rw [tPure_smul_right, (tensorMiddleSwap A.V).map_smul, (tensorMap g3 mLin).map_smul] }
    let R2 : LinMap S S :=
      { toFun := fun v => m2.toFun ((tensorMap f idV).toFun (tPure a₁ a₂)) v
        map_add := fun x y => m2.map_add_right _ x y
        map_smul := fun c x => m2.map_smul_right c _ x }
    exact linMap_tensor_ext L2 R2 (fun _ _ => rfl) v
  -- Now compare LHS and RHS
  have hdh_eq : gsDh11 A f = LinMap.addMap (LinMap.addMap g1 (LinMap.negMap g2)) g3 := by
    cases h : gsDh11 A f
    simp only [LinMap.addMap, LinMap.negMap]
    congr 1; funext z
    have := hdh z; rw [h] at this; exact this
  simp only [gsDv21, gsDh12, gsDv11, comul2, LinSpace.sub]
  rw [hdh_eq]
  rw [tensorMap_add_right, tensorMap_add_right, tensorMap_neg_right,
      tensorMap_add_left, tensorMap_add_left, tensorMap_neg_left]
  simp only [LinMap.comp, LinMap.addMap, LinMap.negMap, tensorMap_pure]
  rw [hm_g1, hm_g2, hm_g3, hg1_m, hg2_m, hg3_m]
  rw [Δ.map_add, Δ.map_add, linMap_map_neg Δ]
  have hg1_ab : g1.toFun (tPure a b) = A.mul.toFun a (f.toFun b) := rfl
  have hg2_ab : g2.toFun (tPure a b) = f.toFun (A.mul.toFun a b) := rfl
  have hg3_ab : g3.toFun (tPure a b) = A.mul.toFun (f.toFun a) b := rfl
  rw [hg1_ab, hg2_ab, hg3_ab, A.comul_mul, A.comul_mul, ← A.comul_mul a b]
  rw [m2.map_add_right, m2.map_add_right, bilin_neg_right,
      m2.map_add_left, m2.map_add_left, bilin_neg_left,
      v_neg_add, v_neg_add, v_neg_neg, v_neg_add, v_neg_add, v_neg_neg]
  -- Now both sides are sums of the exact same 9 terms!
  generalize m2.toFun (Δ.toFun a) ((tensorMap idV f).toFun (Δ.toFun b)) = t1
  generalize (tensorMap idV f).toFun (Δ.toFun (A.mul.toFun a b)) = t2
  generalize m2.toFun ((tensorMap idV f).toFun (Δ.toFun a)) (Δ.toFun b) = t3
  generalize m2.toFun (Δ.toFun a) (Δ.toFun (f.toFun b)) = t4
  generalize Δ.toFun (f.toFun (A.mul.toFun a b)) = t5
  generalize m2.toFun (Δ.toFun (f.toFun a)) (Δ.toFun b) = t6
  generalize m2.toFun (Δ.toFun a) ((tensorMap f idV).toFun (Δ.toFun b)) = t7
  generalize (tensorMap f idV).toFun (Δ.toFun (A.mul.toFun a b)) = t8
  generalize m2.toFun ((tensorMap f idV).toFun (Δ.toFun a)) (Δ.toFun b) = t9
  -- Rearrange 3×3 sum of (t1, -t2, t3), (-t4, t5, -t6), (t7, -t8, t9)
  have h3x3 : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : S.carrier,
      S.add (S.add (S.add (S.add a1 a2) a3) (S.add (S.add b1 b2) b3)) (S.add (S.add c1 c2) c3) =
      S.add (S.add (S.add (S.add a1 b1) c1) (S.add (S.add a2 b2) c2)) (S.add (S.add a3 b3) c3) := by
    intro a1 a2 a3 b1 b2 b3 c1 c2 c3
    rw [v_add_four S (S.add a1 a2) a3 (S.add b1 b2) b3]
    rw [v_add_four S a1 a2 b1 b2]
    rw [v_add_four S (S.add (S.add a1 b1) (S.add a2 b2)) (S.add a3 b3) (S.add c1 c2) c3]
    rw [v_add_four S (S.add a1 b1) (S.add a2 b2) c1 c2]
  exact h3x3 t1 (S.neg t2) t3 (S.neg t4) t5 (S.neg t6) t7 (S.neg t8) t9

private lemma gs2Cocycle_coboundary {K : Type} [Field K] (A : Bialgebra K)
    (f : LinMap A.V A.V) :
    IsGS2Cocycle A (gsDh11 A f) (LinMap.negMap (gsDv11 A f)) := by
  refine ⟨gsDh21_gsDh11 A f, ?_, ?_⟩
  · intro a
    let T := tensorSpace A.V (tensorSpace A.V A.V)
    have hneg : gsDv12 A (LinMap.negMap (gsDv11 A f)) a = T.neg (gsDv12 A (gsDv11 A f) a) := by
      simp only [gsDv12, LinSpace.sub]
      rw [tensorMap_neg_right, tensorMap_neg_left]
      simp only [LinMap.negMap]
      rw [linMap_map_neg (tensorMap A.comul (LinMap.id A.V)),
          linMap_map_neg (tensorAssoc A.V A.V A.V),
          linMap_map_neg (tensorMap (LinMap.id A.V) A.comul),
          linMap_map_neg (tensorAssoc A.V A.V A.V),
          v_neg_add, v_neg_add, v_neg_add, v_neg_neg, v_neg_neg]
    rw [hneg, gsDv12_gsDv11, v_neg_zero]
  · intro a b
    let S := tensorSpace A.V A.V
    have hneg : gsDh12 A (LinMap.negMap (gsDv11 A f)) a b = S.neg (gsDh12 A (gsDv11 A f) a b) := by
      simp only [gsDh12, LinMap.negMap, LinSpace.sub]
      rw [bilin_neg_right, bilin_neg_left, v_neg_add, v_neg_add, v_neg_neg]
    rw [hneg, ← gsDv21_gsDh11_eq_gsDh12_gsDv11, v_add_right_neg]

private lemma gs2Cocycle_iff_firstOrderDeform {K : Type} [Field K] (A : Bialgebra K)
    (m₁ : LinMap (tensorSpace A.V A.V) A.V)
    (Δ₁ : LinMap A.V (tensorSpace A.V A.V)) :
    IsGS2Cocycle A m₁ Δ₁ ↔ IsFirstOrderDeform A m₁ Δ₁ := by
  have heq4 : ∀ (V : LinSpace K) (a b c d : V.carrier),
      V.sub (V.add (V.sub a b) c) d = V.zero ↔ V.add b d = V.add c a := by
    intro V a b c d
    simp only [LinSpace.sub]
    have h1 : V.add (V.add (V.add a (V.neg b)) c) (V.neg d) =
        V.sub (V.add c a) (V.add b d) := by
      simp only [LinSpace.sub, v_neg_add]
      rw [V.add_comm (V.add a (V.neg b)) c, ← V.add_assoc c a (V.neg b), V.add_assoc]
    rw [h1, v_sub_eq_zero_iff, eq_comm]
  have heq6 : ∀ (V : LinSpace K) (p1 p2 p3 q1 q2 q3 : V.carrier),
      V.add (V.add (V.sub p1 p2) p3) (V.add (V.sub q1 q2) q3) = V.zero ↔
      V.add p2 q2 = V.add (V.add p1 p3) (V.add q1 q3) := by
    intro V p1 p2 p3 q1 q2 q3
    have h1 : V.add (V.add (V.sub p1 p2) p3) (V.add (V.sub q1 q2) q3) =
        V.sub (V.add (V.add p1 p3) (V.add q1 q3)) (V.add p2 q2) := by
      simp only [LinSpace.sub, v_neg_add]
      rw [V.add_assoc p1 (V.neg p2) p3, V.add_comm (V.neg p2) p3, ← V.add_assoc p1 p3 (V.neg p2),
          V.add_assoc q1 (V.neg q2) q3, V.add_comm (V.neg q2) q3, ← V.add_assoc q1 q3 (V.neg q2),
          v_add_four]
    rw [h1, v_sub_eq_zero_iff, eq_comm]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b c
      exact (heq4 A.V _ _ _ _).mp (h1 a b c)
    · intro a
      have := (heq4 (tensorSpace A.V (tensorSpace A.V A.V)) _ _ _ _).mp (h2 a)
      rw [ (tensorSpace A.V (tensorSpace A.V A.V)).add_comm
             ((tensorAssoc A.V A.V A.V).toFun ((tensorMap A.comul (LinMap.id A.V)).toFun (Δ₁.toFun a))),
           (tensorSpace A.V (tensorSpace A.V A.V)).add_comm
             ((tensorMap (LinMap.id A.V) A.comul).toFun (Δ₁.toFun a)) ] at this
      exact this
    · intro a b
      exact (heq6 (tensorSpace A.V A.V) _ _ _ _ _ _).mp (h3 a b)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b c
      exact (heq4 A.V _ _ _ _).mpr (h1 a b c)
    · intro a
      have ha := h2 a
      dsimp only at ha
      rw [ (tensorSpace A.V (tensorSpace A.V A.V)).add_comm
             ((tensorAssoc A.V A.V A.V).toFun ((tensorMap Δ₁ (LinMap.id A.V)).toFun (A.comul.toFun a))),
           (tensorSpace A.V (tensorSpace A.V A.V)).add_comm
             ((tensorMap (LinMap.id A.V) Δ₁).toFun (A.comul.toFun a)) ] at ha
      exact (heq4 (tensorSpace A.V (tensorSpace A.V A.V)) _ _ _ _).mpr ha
    · intro a b
      exact (heq6 (tensorSpace A.V A.V) _ _ _ _ _ _).mpr (h3 a b)

/-! ## Section 3: Part 2 — Gauge Invariance on Primitives & Universal `r`-Matrix Cocycles -/

private lemma skewSymm_coboundary_primitive {K : Type} [Field K] (A : Bialgebra K)
    (hcocomm : IsCocommutative A) (f : LinMap A.V A.V) (x : A.V.carrier) (hx : IsPrimitive A x) :
    skewSymm A.V ((LinMap.negMap (gsDv11 A f)).toFun x) = (tensorSpace A.V A.V).zero := by
  let S := tensorSpace A.V A.V
  let τ := tensorSwap A.V A.V
  have hsym : τ.toFun ((gsDv11 A f).toFun x) = (gsDv11 A f).toFun x := by
    simp only [gsDv11, LinMap.addMap, LinMap.negMap, LinMap.comp]
    rw [hx, (tensorMap (LinMap.id A.V) f).map_add, (tensorMap f (LinMap.id A.V)).map_add]
    simp only [tensorMap_pure, LinMap.id]
    rw [τ.map_add, τ.map_add, τ.map_add, linMap_map_neg τ, τ.map_add]
    dsimp only [τ]
    simp only [tensorSwap_pure]
    rw [hcocomm (f.toFun x)]
    -- (f 1 ⊗ x + f x ⊗ 1) - Δ(f x) + (1 ⊗ f x + x ⊗ f 1) = (x ⊗ f 1 + 1 ⊗ f x) - Δ(f x) + (f x ⊗ 1 + f 1 ⊗ x)
    generalize tPure x (f.toFun A.one) = u1
    generalize tPure A.one (f.toFun x) = u2
    generalize A.comul.toFun (f.toFun x) = u3
    generalize tPure (f.toFun x) A.one = u4
    generalize tPure (f.toFun A.one) x = u5
    rw [S.add_comm u5 u4, S.add_comm u2 u1, S.add_assoc (S.add u4 u5),
      S.add_comm (S.neg u3) (S.add u1 u2), ← S.add_assoc (S.add u4 u5),
      S.add_comm (S.add u4 u5) (S.add u1 u2), S.add_assoc (S.add u1 u2),
      S.add_comm (S.add u4 u5) (S.neg u3), ← S.add_assoc]
  simp only [skewSymm, LinMap.negMap]
  rw [linMap_map_neg τ, hsym, v_sub_self]

/-- Triple tensor product multiplication on `V ⊗ (V ⊗ V)`. -/
private def tensorMul3 {K : Type} [Field K] {V : LinSpace K} (mul : BilinMap V V V) :
    BilinMap (tensorSpace V (tensorSpace V V))
             (tensorSpace V (tensorSpace V V))
             (tensorSpace V (tensorSpace V V)) :=
  let S := tensorSpace V V
  let T := tensorSpace V S
  let m2 := tensorMul mul
  let step (a₁ : V.carrier) (a₂ : S.carrier) : LinMap T T :=
    tensorLift
      { toFun := fun b₁ b₂ => tPure (mul.toFun a₁ b₁) (m2.toFun a₂ b₂)
        map_add_left := fun x₁ x₂ y => by rw [mul.map_add_right]; exact tPure_add_left _ _ _
        map_smul_left := fun c x y => by rw [mul.map_smul_right]; exact tPure_smul_left _ _ _
        map_add_right := fun x y₁ y₂ => by rw [m2.map_add_right]; exact tPure_add_right _ _ _
        map_smul_right := fun c x y => by rw [m2.map_smul_right]; exact tPure_smul_right _ _ _ }
  let curry : LinMap T (homSpace T T) :=
    tensorLift
      { toFun := step
        map_add_left := fun x₁ x₂ a₂ => by
          cases h : step (V.add x₁ x₂) a₂
          simp only [homSpace, LinMap.addMap]
          congr 1; funext y
          have := linMap_tensor_ext (step (V.add x₁ x₂) a₂)
            (LinMap.addMap (step x₁ a₂) (step x₂ a₂))
            (fun b₁ b₂ => by
              change tPure (mul.toFun (V.add x₁ x₂) b₁) (m2.toFun a₂ b₂) = _
              rw [mul.map_add_left]; exact tPure_add_left _ _ _) y
          rw [h] at this; exact this
        map_smul_left := fun c a₁ a₂ => by
          cases h : step (V.smul c a₁) a₂
          simp only [homSpace, LinMap.smulMap]
          congr 1; funext y
          have := linMap_tensor_ext (step (V.smul c a₁) a₂)
            (LinMap.smulMap c (step a₁ a₂))
            (fun b₁ b₂ => by
              change tPure (mul.toFun (V.smul c a₁) b₁) (m2.toFun a₂ b₂) = _
              rw [mul.map_smul_left]; exact tPure_smul_left _ _ _) y
          rw [h] at this; exact this
        map_add_right := fun a₁ x₁ x₂ => by
          cases h : step a₁ (S.add x₁ x₂)
          simp only [homSpace, LinMap.addMap]
          congr 1; funext y
          have := linMap_tensor_ext (step a₁ (S.add x₁ x₂))
            (LinMap.addMap (step a₁ x₁) (step a₁ x₂))
            (fun b₁ b₂ => by
              change tPure (mul.toFun a₁ b₁) (m2.toFun (S.add x₁ x₂) b₂) = _
              rw [m2.map_add_left]; exact tPure_add_right _ _ _) y
          rw [h] at this; exact this
        map_smul_right := fun c a₁ a₂ => by
          cases h : step a₁ (S.smul c a₂)
          simp only [homSpace, LinMap.smulMap]
          congr 1; funext y
          have := linMap_tensor_ext (step a₁ (S.smul c a₂))
            (LinMap.smulMap c (step a₁ a₂))
            (fun b₁ b₂ => by
              change tPure (mul.toFun a₁ b₁) (m2.toFun (S.smul c a₂) b₂) = _
              rw [m2.map_smul_left]; exact tPure_smul_right _ _ _) y
          rw [h] at this; exact this }
  uncurryLin curry

/-- Cobar differential `d_v^{0,2}(r) = 1⊗r - α((Δ⊗id)(r)) + (id⊗Δ)(r) - α(r⊗1) ∈ A⊗(A⊗A)`. -/
private def cobar02 {K : Type} [Field K] (A : Bialgebra K) (r : (tensorSpace A.V A.V).carrier) :
    (tensorSpace A.V (tensorSpace A.V A.V)).carrier :=
  let T := tensorSpace A.V (tensorSpace A.V A.V)
  let α := tensorAssoc A.V A.V A.V
  T.sub
    (T.add
      (T.sub (tPure A.one r)
             (α.toFun ((tensorMap A.comul (LinMap.id A.V)).toFun r)))
      ((tensorMap (LinMap.id A.V) A.comul).toFun r))
    (α.toFun (tPure r A.one))

private lemma cobar02_pure_primitive {K : Type} [Field K] (A : Bialgebra K)
    {x y : A.V.carrier} (hx : IsPrimitive A x) (hy : IsPrimitive A y) :
    cobar02 A (tPure x y) = (tensorSpace A.V (tensorSpace A.V A.V)).zero := by
  let T := tensorSpace A.V (tensorSpace A.V A.V)
  simp only [cobar02, tensorMap_pure, LinMap.id, tensorAssoc_pure, LinSpace.sub]
  rw [hx, hy, tPure_add_left, tPure_add_right, (tensorAssoc A.V A.V A.V).map_add]
  simp only [tensorAssoc_pure]
  rw [v_neg_add]
  generalize tPure A.one (tPure x y) = t1
  generalize tPure x (tPure A.one y) = t2
  generalize tPure x (tPure y A.one) = t3
  rw [T.add_comm (T.neg t2) (T.neg t1), ← T.add_assoc t1 (T.neg t1) (T.neg t2),
      v_add_right_neg, T.zero_add, T.add_comm t3 t2,
      ← T.add_assoc (T.neg t2) t2 t3, T.add_left_neg, T.zero_add, v_add_right_neg]

private lemma gsDv12_rMatrixDelta {K : Type} [Field K] (A : Bialgebra K)
    (r : (tensorSpace A.V A.V).carrier) (a : A.V.carrier) :
    gsDv12 A (rMatrixDelta A r) a =
      (tensorSpace A.V (tensorSpace A.V A.V)).sub
        ((tensorMul3 A.mul).toFun ((tensorMap (LinMap.id A.V) A.comul).toFun (A.comul.toFun a)) (cobar02 A r))
        ((tensorMul3 A.mul).toFun (cobar02 A r) ((tensorMap (LinMap.id A.V) A.comul).toFun (A.comul.toFun a))) := by
  let S := tensorSpace A.V A.V
  let T := tensorSpace A.V S
  let m2 := tensorMul A.mul
  let m3 := tensorMul3 A.mul
  let Δ := A.comul
  let idV := LinMap.id A.V
  let α := tensorAssoc A.V A.V A.V
  -- Four factorization identities on S (then evaluated at Δ a)
  have hterm1 : ∀ z : S.carrier,
      (tensorMap idV (rMatrixDelta A r)).toFun z =
        T.sub (m3.toFun ((tensorMap idV Δ).toFun z) (tPure A.one r))
              (m3.toFun (tPure A.one r) ((tensorMap idV Δ).toFun z)) := by
    let L : LinMap S T := tensorMap idV (rMatrixDelta A r)
    let R : LinMap S T :=
      { toFun := fun z => T.sub (m3.toFun ((tensorMap idV Δ).toFun z) (tPure A.one r))
                                (m3.toFun (tPure A.one r) ((tensorMap idV Δ).toFun z))
        map_add := fun u v => by
          rw [(tensorMap idV Δ).map_add, m3.map_add_left, m3.map_add_right]
          dsimp only [T, S]; simp only [LinSpace.sub]; rw [v_neg_add]; exact v_add_four _ _ _ _ _
        map_smul := fun c u => by
          rw [(tensorMap idV Δ).map_smul, m3.map_smul_left, m3.map_smul_right]
          dsimp only [T, S]; simp only [LinSpace.sub]; rw [← v_smul_neg, ← (tensorSpace A.V (tensorSpace A.V A.V)).smul_add] }
    refine linMap_tensor_ext L R ?_
    intro u v
    show tPure u (S.sub (m2.toFun (Δ.toFun v) r) (m2.toFun r (Δ.toFun v))) =
         T.sub (m3.toFun (tPure u (Δ.toFun v)) (tPure A.one r))
               (m3.toFun (tPure A.one r) (tPure u (Δ.toFun v)))
    rw [tPure_sub_right]
    change T.sub (tPure u (m2.toFun (Δ.toFun v) r)) (tPure u (m2.toFun r (Δ.toFun v))) =
           T.sub (tPure (A.mul.toFun u A.one) (m2.toFun (Δ.toFun v) r))
                 (tPure (A.mul.toFun A.one u) (m2.toFun r (Δ.toFun v)))
    rw [A.mul_one, A.one_mul]
  have hterm2_aux : ∀ z w : S.carrier,
      α.toFun ((tensorMap Δ idV).toFun (m2.toFun z w)) =
        m3.toFun (α.toFun ((tensorMap Δ idV).toFun z)) (α.toFun ((tensorMap Δ idV).toFun w)) := by
    intro z w
    let L1 : LinMap S T :=
      { toFun := fun z => α.toFun ((tensorMap Δ idV).toFun (m2.toFun z w))
        map_add := fun u v => by rw [m2.map_add_left, (tensorMap Δ idV).map_add, α.map_add]
        map_smul := fun c u => by rw [m2.map_smul_left, (tensorMap Δ idV).map_smul, α.map_smul] }
    let R1 : LinMap S T :=
      { toFun := fun z => m3.toFun (α.toFun ((tensorMap Δ idV).toFun z)) (α.toFun ((tensorMap Δ idV).toFun w))
        map_add := fun u v => by rw [(tensorMap Δ idV).map_add, α.map_add, m3.map_add_left]
        map_smul := fun c u => by rw [(tensorMap Δ idV).map_smul, α.map_smul, m3.map_smul_left] }
    refine linMap_tensor_ext L1 R1 ?_ z
    intro a₁ a₂
    let L2 : LinMap S T :=
      { toFun := fun w => α.toFun ((tensorMap Δ idV).toFun (m2.toFun (tPure a₁ a₂) w))
        map_add := fun u v => by rw [m2.map_add_right, (tensorMap Δ idV).map_add, α.map_add]
        map_smul := fun c u => by rw [m2.map_smul_right, (tensorMap Δ idV).map_smul, α.map_smul] }
    let R2 : LinMap S T :=
      { toFun := fun w => m3.toFun (α.toFun ((tensorMap Δ idV).toFun (tPure a₁ a₂))) (α.toFun ((tensorMap Δ idV).toFun w))
        map_add := fun u v => by rw [(tensorMap Δ idV).map_add, α.map_add, m3.map_add_right]
        map_smul := fun c u => by rw [(tensorMap Δ idV).map_smul, α.map_smul, m3.map_smul_right] }
    refine linMap_tensor_ext L2 R2 ?_ w
    intro b₁ b₂
    show α.toFun (tPure (Δ.toFun (A.mul.toFun a₁ b₁)) (A.mul.toFun a₂ b₂)) =
         m3.toFun (α.toFun (tPure (Δ.toFun a₁) a₂)) (α.toFun (tPure (Δ.toFun b₁) b₂))
    rw [A.comul_mul]
    -- Show α(m2(p, q) ⊗ (a₂ b₂)) = m3(α(p ⊗ a₂), α(q ⊗ b₂)) for all p, q ∈ S
    have hαm : ∀ p q : S.carrier,
        α.toFun (tPure (m2.toFun p q) (A.mul.toFun a₂ b₂)) =
          m3.toFun (α.toFun (tPure p a₂)) (α.toFun (tPure q b₂)) := by
      intro p q
      let Lp : LinMap S T :=
        { toFun := fun p => α.toFun (tPure (m2.toFun p q) (A.mul.toFun a₂ b₂))
          map_add := fun u v => by rw [m2.map_add_left, tPure_add_left, α.map_add]
          map_smul := fun c u => by rw [m2.map_smul_left, tPure_smul_left, α.map_smul] }
      let Rp : LinMap S T :=
        { toFun := fun p => m3.toFun (α.toFun (tPure p a₂)) (α.toFun (tPure q b₂))
          map_add := fun u v => by rw [tPure_add_left, α.map_add, m3.map_add_left]
          map_smul := fun c u => by rw [tPure_smul_left, α.map_smul, m3.map_smul_left] }
      refine linMap_tensor_ext Lp Rp ?_ p
      intro p₁ p₂
      let Lq : LinMap S T :=
        { toFun := fun q => α.toFun (tPure (m2.toFun (tPure p₁ p₂) q) (A.mul.toFun a₂ b₂))
          map_add := fun u v => by rw [m2.map_add_right, tPure_add_left, α.map_add]
          map_smul := fun c u => by rw [m2.map_smul_right, tPure_smul_left, α.map_smul] }
      let Rq : LinMap S T :=
        { toFun := fun q => m3.toFun (α.toFun (tPure (tPure p₁ p₂) a₂)) (α.toFun (tPure q b₂))
          map_add := fun u v => by rw [tPure_add_left, α.map_add, m3.map_add_right]
          map_smul := fun c u => by rw [tPure_smul_left, α.map_smul, m3.map_smul_right] }
      exact linMap_tensor_ext Lq Rq (fun _ _ => rfl) q
    exact hαm (Δ.toFun a₁) (Δ.toFun b₁)
  have hterm3_aux : ∀ z w : S.carrier,
      (tensorMap idV Δ).toFun (m2.toFun z w) =
        m3.toFun ((tensorMap idV Δ).toFun z) ((tensorMap idV Δ).toFun w) := by
    intro z w
    let L1 : LinMap S T :=
      { toFun := fun z => (tensorMap idV Δ).toFun (m2.toFun z w)
        map_add := fun u v => by rw [m2.map_add_left, (tensorMap idV Δ).map_add]
        map_smul := fun c u => by rw [m2.map_smul_left, (tensorMap idV Δ).map_smul] }
    let R1 : LinMap S T :=
      { toFun := fun z => m3.toFun ((tensorMap idV Δ).toFun z) ((tensorMap idV Δ).toFun w)
        map_add := fun u v => by rw [(tensorMap idV Δ).map_add, m3.map_add_left]
        map_smul := fun c u => by rw [(tensorMap idV Δ).map_smul, m3.map_smul_left] }
    refine linMap_tensor_ext L1 R1 ?_ z
    intro a₁ a₂
    let L2 : LinMap S T :=
      { toFun := fun w => (tensorMap idV Δ).toFun (m2.toFun (tPure a₁ a₂) w)
        map_add := fun u v => by rw [m2.map_add_right, (tensorMap idV Δ).map_add]
        map_smul := fun c u => by rw [m2.map_smul_right, (tensorMap idV Δ).map_smul] }
    let R2 : LinMap S T :=
      { toFun := fun w => m3.toFun ((tensorMap idV Δ).toFun (tPure a₁ a₂)) ((tensorMap idV Δ).toFun w)
        map_add := fun u v => by rw [(tensorMap idV Δ).map_add, m3.map_add_right]
        map_smul := fun c u => by rw [(tensorMap idV Δ).map_smul, m3.map_smul_right] }
    refine linMap_tensor_ext L2 R2 ?_ w
    intro b₁ b₂
    show tPure (A.mul.toFun a₁ b₁) (Δ.toFun (A.mul.toFun a₂ b₂)) =
         tPure (A.mul.toFun a₁ b₁) (m2.toFun (Δ.toFun a₂) (Δ.toFun b₂))
    rw [A.comul_mul]
  have hterm4 : ∀ z : S.carrier,
      α.toFun ((tensorMap (rMatrixDelta A r) idV).toFun z) =
        T.sub (m3.toFun (α.toFun ((tensorMap Δ idV).toFun z)) (α.toFun (tPure r A.one)))
              (m3.toFun (α.toFun (tPure r A.one)) (α.toFun ((tensorMap Δ idV).toFun z))) := by
    let L : LinMap S T := LinMap.comp α (tensorMap (rMatrixDelta A r) idV)
    let R : LinMap S T :=
      { toFun := fun z =>
          T.sub (m3.toFun (α.toFun ((tensorMap Δ idV).toFun z)) (α.toFun (tPure r A.one)))
                (m3.toFun (α.toFun (tPure r A.one)) (α.toFun ((tensorMap Δ idV).toFun z)))
        map_add := fun u v => by
          rw [(tensorMap Δ idV).map_add, α.map_add, m3.map_add_left, m3.map_add_right]
          dsimp only [T, S]; simp only [LinSpace.sub]; rw [v_neg_add]; exact v_add_four _ _ _ _ _
        map_smul := fun c u => by
          rw [(tensorMap Δ idV).map_smul, α.map_smul, m3.map_smul_left, m3.map_smul_right]
          dsimp only [T, S]; simp only [LinSpace.sub]; rw [← v_smul_neg, ← (tensorSpace A.V (tensorSpace A.V A.V)).smul_add] }
    refine linMap_tensor_ext L R ?_
    intro u v
    show α.toFun (tPure (S.sub (m2.toFun (Δ.toFun u) r) (m2.toFun r (Δ.toFun u))) v) =
         T.sub (m3.toFun (α.toFun (tPure (Δ.toFun u) v)) (α.toFun (tPure r A.one)))
               (m3.toFun (α.toFun (tPure r A.one)) (α.toFun (tPure (Δ.toFun u) v)))
    rw [tPure_sub_left, linMap_map_sub α]
    have hαm1 : ∀ p q : S.carrier,
        α.toFun (tPure (m2.toFun p q) v) =
          m3.toFun (α.toFun (tPure p v)) (α.toFun (tPure q A.one)) := by
      intro p q
      let Lp : LinMap S T :=
        { toFun := fun p => α.toFun (tPure (m2.toFun p q) v)
          map_add := fun x y => by rw [m2.map_add_left, tPure_add_left, α.map_add]
          map_smul := fun c x => by rw [m2.map_smul_left, tPure_smul_left, α.map_smul] }
      let Rp : LinMap S T :=
        { toFun := fun p => m3.toFun (α.toFun (tPure p v)) (α.toFun (tPure q A.one))
          map_add := fun x y => by rw [tPure_add_left, α.map_add, m3.map_add_left]
          map_smul := fun c x => by rw [tPure_smul_left, α.map_smul, m3.map_smul_left] }
      refine linMap_tensor_ext Lp Rp ?_ p
      intro p₁ p₂
      let Lq : LinMap S T :=
        { toFun := fun q => α.toFun (tPure (m2.toFun (tPure p₁ p₂) q) v)
          map_add := fun x y => by rw [m2.map_add_right, tPure_add_left, α.map_add]
          map_smul := fun c x => by rw [m2.map_smul_right, tPure_smul_left, α.map_smul] }
      let Rq : LinMap S T :=
        { toFun := fun q => m3.toFun (α.toFun (tPure (tPure p₁ p₂) v)) (α.toFun (tPure q A.one))
          map_add := fun x y => by rw [tPure_add_left, α.map_add, m3.map_add_right]
          map_smul := fun c x => by rw [tPure_smul_left, α.map_smul, m3.map_smul_right] }
      refine linMap_tensor_ext Lq Rq ?_ q
      intro q₁ q₂
      show tPure (A.mul.toFun p₁ q₁) (tPure (A.mul.toFun p₂ q₂) v) =
           tPure (A.mul.toFun p₁ q₁) (tPure (A.mul.toFun p₂ q₂) (A.mul.toFun v A.one))
      rw [A.mul_one]
    have hαm2 : ∀ p q : S.carrier,
        α.toFun (tPure (m2.toFun p q) v) =
          m3.toFun (α.toFun (tPure p A.one)) (α.toFun (tPure q v)) := by
      intro p q
      let Lp : LinMap S T :=
        { toFun := fun p => α.toFun (tPure (m2.toFun p q) v)
          map_add := fun x y => by rw [m2.map_add_left, tPure_add_left, α.map_add]
          map_smul := fun c x => by rw [m2.map_smul_left, tPure_smul_left, α.map_smul] }
      let Rp : LinMap S T :=
        { toFun := fun p => m3.toFun (α.toFun (tPure p A.one)) (α.toFun (tPure q v))
          map_add := fun x y => by rw [tPure_add_left, α.map_add, m3.map_add_left]
          map_smul := fun c x => by rw [tPure_smul_left, α.map_smul, m3.map_smul_left] }
      refine linMap_tensor_ext Lp Rp ?_ p
      intro p₁ p₂
      let Lq : LinMap S T :=
        { toFun := fun q => α.toFun (tPure (m2.toFun (tPure p₁ p₂) q) v)
          map_add := fun x y => by rw [m2.map_add_right, tPure_add_left, α.map_add]
          map_smul := fun c x => by rw [m2.map_smul_right, tPure_smul_left, α.map_smul] }
      let Rq : LinMap S T :=
        { toFun := fun q => m3.toFun (α.toFun (tPure (tPure p₁ p₂) A.one)) (α.toFun (tPure q v))
          map_add := fun x y => by rw [tPure_add_left, α.map_add, m3.map_add_right]
          map_smul := fun c x => by rw [tPure_smul_left, α.map_smul, m3.map_smul_right] }
      refine linMap_tensor_ext Lq Rq ?_ q
      intro q₁ q₂
      show tPure (A.mul.toFun p₁ q₁) (tPure (A.mul.toFun p₂ q₂) v) =
           tPure (A.mul.toFun p₁ q₁) (tPure (A.mul.toFun p₂ q₂) (A.mul.toFun A.one v))
      rw [A.one_mul]
    rw [hαm1 (Δ.toFun u) r, hαm2 r (Δ.toFun u)]
  -- Put all 4 terms together
  simp only [gsDv12, cobar02]
  rw [hterm1, hterm4]
  change T.sub
      (T.add
        (T.sub _ (α.toFun ((tensorMap Δ idV).toFun (S.sub (m2.toFun (Δ.toFun a) r) (m2.toFun r (Δ.toFun a))))))
        ((tensorMap idV Δ).toFun (S.sub (m2.toFun (Δ.toFun a) r) (m2.toFun r (Δ.toFun a))))) _ = _
  rw [linMap_map_sub (tensorMap Δ idV), linMap_map_sub α,
      linMap_map_sub (tensorMap idV Δ),
      hterm2_aux, hterm2_aux, hterm3_aux, hterm3_aux, A.coassoc a]
  rw [bilin_sub_right m3, m3.map_add_right, bilin_sub_right m3,
      bilin_sub_left m3, m3.map_add_left, bilin_sub_left m3]
  simp only [LinSpace.sub, v_neg_add, v_neg_neg]
  generalize m3.toFun ((tensorMap idV Δ).toFun (Δ.toFun a)) (tPure A.one r) = a1
  generalize m3.toFun (tPure A.one r) ((tensorMap idV Δ).toFun (Δ.toFun a)) = b1
  generalize m3.toFun ((tensorMap idV Δ).toFun (Δ.toFun a)) (α.toFun ((tensorMap Δ idV).toFun r)) = a2
  generalize m3.toFun (α.toFun ((tensorMap Δ idV).toFun r)) ((tensorMap idV Δ).toFun (Δ.toFun a)) = b2
  generalize m3.toFun ((tensorMap idV Δ).toFun (Δ.toFun a)) ((tensorMap idV Δ).toFun r) = a3
  generalize m3.toFun ((tensorMap idV Δ).toFun r) ((tensorMap idV Δ).toFun (Δ.toFun a)) = b3
  generalize m3.toFun ((tensorMap idV Δ).toFun (Δ.toFun a)) (α.toFun (tPure r A.one)) = a4
  generalize m3.toFun (α.toFun (tPure r A.one)) ((tensorMap idV Δ).toFun (Δ.toFun a)) = b4
  dsimp only [T, S]
  rw [v_neg_add, v_neg_neg]
  rw [v_add_four (tensorSpace A.V (tensorSpace A.V A.V)) a1 _ _ b2,
      v_add_four (tensorSpace A.V (tensorSpace A.V A.V)) _ _ a3 _,
      v_add_four (tensorSpace A.V (tensorSpace A.V A.V)) _ _ _ b4]

private lemma rMatrixDelta_isGS2Cocycle {K : Type} [Field K] (A : Bialgebra K)
    {x y : A.V.carrier} (hx : IsPrimitive A x) (hy : IsPrimitive A y) :
    let r := (tensorSpace A.V A.V).sub (tPure x y) (tPure y x)
    IsGS2Cocycle A (LinMap.zeroMap (tensorSpace A.V A.V) A.V) (rMatrixDelta A r) := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    simp only [gsDh21, LinMap.zeroMap, LinSpace.sub, bilin_zero_right, bilin_zero_left,
      v_neg_zero, A.V.zero_add]
  · intro a
    rw [gsDv12_rMatrixDelta]
    have hc : cobar02 A r = (tensorSpace A.V (tensorSpace A.V A.V)).zero := by
      let T := tensorSpace A.V (tensorSpace A.V A.V)
      have hlin : cobar02 A r = T.sub (cobar02 A (tPure x y)) (cobar02 A (tPure y x)) := by
        simp only [cobar02, r]
        rw [tPure_sub_right, linMap_map_sub (tensorMap A.comul (LinMap.id A.V)),
            linMap_map_sub (tensorAssoc A.V A.V A.V),
            linMap_map_sub (tensorMap (LinMap.id A.V) A.comul),
            tPure_sub_left, linMap_map_sub (tensorAssoc A.V A.V A.V)]
        dsimp only [T]
        simp only [LinSpace.sub]
        repeat rw [v_neg_add]
        repeat rw [v_neg_neg]
        generalize tPure A.one (tPure x y) = a1
        generalize tPure A.one (tPure y x) = b1
        generalize (tensorAssoc A.V A.V A.V).toFun ((tensorMap A.comul (LinMap.id A.V)).toFun (tPure x y)) = a2
        generalize (tensorAssoc A.V A.V A.V).toFun ((tensorMap A.comul (LinMap.id A.V)).toFun (tPure y x)) = b2
        generalize (tensorMap (LinMap.id A.V) A.comul).toFun (tPure x y) = a3
        generalize (tensorMap (LinMap.id A.V) A.comul).toFun (tPure y x) = b3
        generalize (tensorAssoc A.V A.V A.V).toFun (tPure (tPure x y) A.one) = a4
        generalize (tensorAssoc A.V A.V A.V).toFun (tPure (tPure y x) A.one) = b4
        let U := tensorSpace A.V (tensorSpace A.V A.V)
        rw [v_add_four U a1 (U.neg b1) (U.neg a2) b2,
            v_add_four U (U.add a1 (U.neg a2)) (U.add (U.neg b1) b2) a3 (U.neg b3),
            v_add_four U (U.add (U.add a1 (U.neg a2)) a3) (U.add (U.add (U.neg b1) b2) (U.neg b3)) (U.neg a4) b4]
      rw [hlin, cobar02_pure_primitive A hx hy, cobar02_pure_primitive A hy hx, v_sub_self]
    rw [hc, bilin_zero_right, bilin_zero_left, v_sub_self]
  · intro a b
    let S := tensorSpace A.V A.V
    let m2 := tensorMul A.mul
    have hdv0 : gsDv21 A (LinMap.zeroMap S A.V) a b = S.zero := by
      simp only [gsDv21, LinSpace.sub]
      rw [tensorMap_zero_right, tensorMap_zero_left]
      simp only [LinMap.zeroMap]
      rw [linMap_map_zero A.comul, v_neg_zero, S.zero_add, S.zero_add]
    rw [hdv0, S.zero_add]
    have hdh_r : ∀ z : S.carrier, gsDh12 A (rMatrixDelta A z) a b = S.zero := by
      intro z
      simp only [gsDh12, rMatrixDelta]
      rw [A.comul_mul, bilin_sub_right m2, bilin_sub_left m2]
      dsimp only [S, m2]; simp only [LinSpace.sub]
      rw [tensorMul_assoc A.toAssocAlg, tensorMul_assoc A.toAssocAlg,
          tensorMul_assoc A.toAssocAlg, v_neg_add, v_neg_neg]
      generalize (tensorMul A.mul).toFun (A.comul.toFun a) ((tensorMul A.mul).toFun (A.comul.toFun b) z) = u1
      generalize (tensorMul A.mul).toFun (A.comul.toFun a) ((tensorMul A.mul).toFun z (A.comul.toFun b)) = u2
      generalize (tensorMul A.mul).toFun z ((tensorMul A.mul).toFun (A.comul.toFun a) (A.comul.toFun b)) = u3
      rw [v_add_four S u1 (S.neg u2) (S.neg u1) u3, v_add_right_neg, S.zero_add,
          v_add_four S (S.neg u2) u3 u2 (S.neg u3), S.add_left_neg, v_add_right_neg, S.zero_add]
    exact hdh_r r


/-! ## Section 4: Part 3 — Exact Cohomology of `sl_2(K)` and Cartan 3-Tensor CYB -/

private lemma k_two_ne_zero {K : Type} [Field K] (hc : CharZeroK K) : ((2 : Nat) : K) ≠ 0 :=
  hc 1

private lemma k_four_ne_zero {K : Type} [Field K] (hc : CharZeroK K) : ((4 : Nat) : K) ≠ 0 :=
  hc 3

private lemma k_sub_zero {K : Type} [Field K] (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private lemma k_zero_sub {K : Type} [Field K] (a : K) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private lemma k_sub_self {K : Type} [Field K] (a : K) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private lemma k_sub_neg {K : Type} [Field K] (a b : K) : a - -b = a + b := by
  rw [sub_eq_add_neg, neg_neg]

private lemma k_neg_add {K : Type} [Field K] (a b : K) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc a b (-a + -b), ← add_assoc b (-a) (-b), add_comm b (-a),
        add_assoc (-a) b (-b), add_neg_cancel, add_zero, add_neg_cancel]
  have h2 := congrArg (fun z => -(a + b) + z) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

private lemma k_neg_sub {K : Type} [Field K] (a b : K) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, k_neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

private lemma k_mul_sub {K : Type} [Field K] (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

private lemma k_eq_zero_of_mul_eq_zero {K : Type} [Field K] {a x : K} (ha : a ≠ 0) (h : a * x = 0) :
    x = 0 := by
  have h1 := congrArg (fun z => a⁻¹ * z) h
  rw [← mul_assoc, inv_mul_cancel_K ha, one_mul, mul_zero] at h1
  exact h1

private lemma k_mul_eq_of_eq_mul_inv {K : Type} [Field K] {a x y : K} (ha : a ≠ 0)
    (h : a * x = y) : x = a⁻¹ * y := by
  rw [← h, ← mul_assoc, inv_mul_cancel_K ha, one_mul]

private lemma k_two_mul_inv_mul {K : Type} [Field K] (hc : CharZeroK K) (x : K) :
    ((2 : Nat) : K) * (((2 : Nat) : K)⁻¹ * x) = x := by
  rw [← mul_assoc, mul_inv_cancel_K (k_two_ne_zero hc), one_mul]

private lemma k_four_mul_inv_mul {K : Type} [Field K] (hc : CharZeroK K) (x : K) :
    ((4 : Nat) : K) * (((4 : Nat) : K)⁻¹ * x) = x := by
  rw [← mul_assoc, mul_inv_cancel_K (k_four_ne_zero hc), one_mul]

private lemma k_two_mul_eq_add {K : Type} [Field K] (x : K) :
    ((2 : Nat) : K) * x = x + x := by
  rw [two_eq_one_add_one, add_mul, one_mul]

private lemma k_four_mul_eq_two_add_two {K : Type} [Field K] (x : K) :
    ((4 : Nat) : K) * x = ((2 : Nat) : K) * x + ((2 : Nat) : K) * x := by
  rw [four_eq_two_mul_two, mul_assoc, k_two_mul_eq_add]

private lemma k_eq_zero_of_eq_neg {K : Type} [Field K] (hc : CharZeroK K) {x : K}
    (h : x = -x) : x = 0 := by
  apply k_eq_zero_of_mul_eq_zero (k_two_ne_zero hc)
  rw [k_two_mul_eq_add]
  have h1 := congrArg (fun z => x + z) h
  rw [add_neg_cancel] at h1
  exact h1

private lemma fin3_all {P : Fin 3 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private lemma sl2Bracket_0 {K : Type} [Field K] (x y : Fin 3 → K) :
    sl2Bracket x y 0 = ((2 : Nat) : K) * (x 1 * y 0 - x 0 * y 1) := rfl

private lemma sl2Bracket_1 {K : Type} [Field K] (x y : Fin 3 → K) :
    sl2Bracket x y 1 = x 0 * y 2 - x 2 * y 0 := rfl

private lemma sl2Bracket_2 {K : Type} [Field K] (x y : Fin 3 → K) :
    sl2Bracket x y 2 = ((2 : Nat) : K) * (x 2 * y 1 - x 1 * y 2) := rfl

private lemma adLambda2_0 {K : Type} [Field K] (x r : Fin 3 → K) :
    adLambda2 x r 0 = ((2 : Nat) : K) * x 1 * r 0 + x 0 * r 1 := rfl

private lemma adLambda2_1 {K : Type} [Field K] (x r : Fin 3 → K) :
    adLambda2 x r 1 = ((2 : Nat) : K) * x 2 * r 0 - ((2 : Nat) : K) * x 0 * r 2 := rfl

private lemma adLambda2_2 {K : Type} [Field K] (x r : Fin 3 → K) :
    adLambda2 x r 2 = -x 2 * r 1 - ((2 : Nat) : K) * x 1 * r 2 := rfl

private lemma fin3_decomp {K : Type} [Field K] (x : Fin 3 → K) :
    x = fun i => x 0 * sl2E K i + x 1 * sl2H K i + x 2 * sl2F K i := by
  funext i; revert i; refine fin3_all ?_ ?_ ?_ <;> simp [sl2E, sl2H, sl2F]

private lemma sl2Bracket_HE {K : Type} [Field K] :
    sl2Bracket (sl2H K) (sl2E K) = fun i => ((2 : Nat) : K) * sl2E K i := by
  funext i; revert i; refine fin3_all ?_ ?_ ?_ <;> simp [sl2Bracket, sl2H, sl2E, k_sub_zero]

private lemma sl2Bracket_HF {K : Type} [Field K] :
    sl2Bracket (sl2H K) (sl2F K) = fun i => (-((2 : Nat) : K)) * sl2F K i := by
  funext i; revert i; refine fin3_all ?_ ?_ ?_ <;> simp [sl2Bracket, sl2H, sl2F, mul_neg]

private lemma sl2Bracket_EF {K : Type} [Field K] :
    sl2Bracket (sl2E K) (sl2F K) = sl2H K := by
  funext i; revert i; refine fin3_all ?_ ?_ ?_ <;> simp [sl2Bracket, sl2E, sl2F, sl2H, k_sub_zero]

private lemma sl2Bracket_EH {K : Type} [Field K] :
    sl2Bracket (sl2E K) (sl2H K) = fun i => (-((2 : Nat) : K)) * sl2E K i := by
  funext i; revert i; refine fin3_all ?_ ?_ ?_ <;> simp [sl2Bracket, sl2E, sl2H, mul_neg]

private lemma adLambda2_E {K : Type} [Field K] (r : Fin 3 → K) :
    adLambda2 (sl2E K) r 0 = r 1 ∧
    adLambda2 (sl2E K) r 1 = -(((2 : Nat) : K) * r 2) ∧
    adLambda2 (sl2E K) r 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [adLambda2, sl2E]

private lemma adLambda2_H {K : Type} [Field K] (r : Fin 3 → K) :
    adLambda2 (sl2H K) r 0 = ((2 : Nat) : K) * r 0 ∧
    adLambda2 (sl2H K) r 1 = 0 ∧
    adLambda2 (sl2H K) r 2 = -(((2 : Nat) : K) * r 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [adLambda2, sl2H]

private lemma adLambda2_F {K : Type} [Field K] (r : Fin 3 → K) :
    adLambda2 (sl2F K) r 0 = 0 ∧
    adLambda2 (sl2F K) r 1 = ((2 : Nat) : K) * r 0 ∧
    adLambda2 (sl2F K) r 2 = -r 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [adLambda2, sl2F]
  · simp [adLambda2, sl2F, k_sub_zero]
  · simp [adLambda2, sl2F, k_sub_zero]

private lemma sl2_whitehead1 {K : Type} [Field K] (hc : CharZeroK K)
    (δ : (Fin 3 → K) → (Fin 3 → K)) (hδ : IsSl2BialgCocycle δ) :
    ∃ r : Fin 3 → K, (∀ x, δ x = adLambda2 x r) ∧
      (∀ r', (∀ x, δ x = adLambda2 x r') → r' = r) := by
  rcases hδ with ⟨hadd, hsmul, hcoc⟩
  let E := sl2E K
  let H := sl2H K
  let F := sl2F K
  have hHE := hcoc H E
  rw [sl2Bracket_HE, hsmul] at hHE
  have hHF := hcoc H F
  rw [sl2Bracket_HF, hsmul] at hHF
  have hEF := hcoc E F
  rw [sl2Bracket_EF] at hEF
  have hHE0 := congrFun hHE 0
  have hHE1 := congrFun hHE 1
  have hHE2 := congrFun hHE 2
  have hHF0 := congrFun hHF 0
  have hHF1 := congrFun hHF 1
  have hEF1 := congrFun hEF 1
  rw [(adLambda2_H _).1, (adLambda2_E _).1] at hHE0
  rw [(adLambda2_H _).2.1, (adLambda2_E _).2.1] at hHE1
  rw [(adLambda2_H _).2.2, (adLambda2_E _).2.2] at hHE2
  rw [(adLambda2_H _).1, (adLambda2_F _).1] at hHF0
  rw [(adLambda2_H _).2.1, (adLambda2_F _).2.1] at hHF1
  rw [(adLambda2_E _).2.1, (adLambda2_F _).2.1] at hEF1
  have hH1 : δ H 1 = 0 := by
    have h1 := congrArg (fun z => z - ((2 : Nat) : K) * δ E 0) hHE0
    rw [k_sub_self, sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-δ H 1),
        ← add_assoc, add_neg_cancel, zero_add] at h1
    have h2 := congrArg Neg.neg h1
    rw [neg_zero, neg_neg] at h2
    exact h2.symm
  have hE1 : δ E 1 = δ H 2 := by
    rw [k_zero_sub, neg_neg] at hHE1
    have h1 := congrArg (fun z => ((2 : Nat) : K)⁻¹ * z) hHE1
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_K (k_two_ne_zero hc), one_mul, one_mul] at h1
    exact h1
  have hE2 : δ E 2 = 0 := by
    rw [k_sub_zero] at hHE2
    apply k_eq_zero_of_mul_eq_zero (k_four_ne_zero hc)
    rw [k_four_mul_eq_two_add_two]
    have h1 := congrArg (fun z => z + ((2 : Nat) : K) * δ E 2) hHE2
    rw [neg_add_cancel] at h1
    exact h1
  have hF0 : δ F 0 = 0 := by
    rw [k_sub_zero, neg_mul] at hHF0
    apply k_eq_zero_of_mul_eq_zero (k_four_ne_zero hc)
    rw [k_four_mul_eq_two_add_two]
    have h1 := congrArg (fun z => ((2 : Nat) : K) * δ F 0 + z) hHF0.symm
    rw [add_neg_cancel] at h1
    exact h1
  have hF1 : δ F 1 = δ H 0 := by
    rw [neg_mul, k_zero_sub] at hHF1
    have h1 := congrArg Neg.neg hHF1
    rw [neg_neg, neg_neg] at h1
    have h2 := congrArg (fun z => ((2 : Nat) : K)⁻¹ * z) h1
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_K (k_two_ne_zero hc), one_mul, one_mul] at h2
    exact h2
  have hF2 : δ F 2 = -δ E 0 := by
    rw [hH1] at hEF1
    have h1 := congrArg (fun z => z + ((2 : Nat) : K) * δ F 2) hEF1
    rw [zero_add, sub_eq_add_neg, add_assoc, add_comm (-(((2 : Nat) : K) * δ E 0)),
        ← add_assoc, neg_add_cancel, zero_add] at h1
    have h2 := congrArg (fun z => ((2 : Nat) : K)⁻¹ * z) h1
    rw [← mul_assoc, inv_mul_cancel_K (k_two_ne_zero hc), one_mul,
        mul_neg, ← mul_assoc, inv_mul_cancel_K (k_two_ne_zero hc), one_mul] at h2
    exact h2
  let r : Fin 3 → K := fun i =>
    match i.1 with
    | 0 => ((2 : Nat) : K)⁻¹ * δ H 0
    | 1 => δ E 0
    | _ => -(((2 : Nat) : K)⁻¹ * δ H 2)
  have hδE : δ E = adLambda2 E r := by
    funext i; revert i; refine fin3_all ?_ ?_ ?_
    · rw [(adLambda2_E r).1]; rfl
    · rw [(adLambda2_E r).2.1, hE1]
      change δ H 2 = -(((2 : Nat) : K) * -(((2 : Nat) : K)⁻¹ * δ H 2))
      rw [mul_neg, neg_neg, k_two_mul_inv_mul hc]
    · rw [(adLambda2_E r).2.2, hE2]
  have hδH : δ H = adLambda2 H r := by
    funext i; revert i; refine fin3_all ?_ ?_ ?_
    · rw [(adLambda2_H r).1]
      change δ H 0 = ((2 : Nat) : K) * (((2 : Nat) : K)⁻¹ * δ H 0)
      rw [k_two_mul_inv_mul hc]
    · rw [(adLambda2_H r).2.1, hH1]
    · rw [(adLambda2_H r).2.2]
      change δ H 2 = -(((2 : Nat) : K) * -(((2 : Nat) : K)⁻¹ * δ H 2))
      rw [mul_neg, neg_neg, k_two_mul_inv_mul hc]
  have hδF : δ F = adLambda2 F r := by
    funext i; revert i; refine fin3_all ?_ ?_ ?_
    · rw [(adLambda2_F r).1, hF0]
    · rw [(adLambda2_F r).2.1, hF1]
      change δ H 0 = ((2 : Nat) : K) * (((2 : Nat) : K)⁻¹ * δ H 0)
      rw [k_two_mul_inv_mul hc]
    · rw [(adLambda2_F r).2.2, hF2]; rfl
  have hlin_ad : ∀ x : Fin 3 → K,
      adLambda2 x r = fun i => x 0 * adLambda2 E r i + x 1 * adLambda2 H r i + x 2 * adLambda2 F r i := by
    intro x; funext i; revert i; refine fin3_all ?_ ?_ ?_
    · rw [adLambda2_0, (adLambda2_E r).1, (adLambda2_H r).1, (adLambda2_F r).1,
          mul_zero, add_zero, add_comm, ← mul_assoc, mul_comm (x 1) ((2 : Nat) : K)]
    · rw [adLambda2_1, (adLambda2_E r).2.1, (adLambda2_H r).2.1, (adLambda2_F r).2.1,
          mul_zero, add_zero, add_comm, sub_eq_add_neg, mul_neg,
          ← mul_assoc, ← mul_assoc, mul_comm (x 0) ((2 : Nat) : K),
          mul_comm (x 2) ((2 : Nat) : K)]
    · rw [adLambda2_2, (adLambda2_E r).2.2, (adLambda2_H r).2.2, (adLambda2_F r).2.2,
          mul_zero, zero_add, add_comm, sub_eq_add_neg, mul_neg, mul_neg, neg_mul,
          ← mul_assoc, mul_comm (x 1) ((2 : Nat) : K)]
  refine ⟨r, ?_, ?_⟩
  · intro x
    have hx := fin3_decomp x
    have hdx : δ x = δ (fun i => x 0 * E i + x 1 * H i + x 2 * F i) := congrArg δ hx
    rw [hdx, hadd, hadd, hsmul, hsmul, hsmul, hδE, hδH, hδF, hlin_ad x]
  · intro r' hr'
    funext i; revert i; refine fin3_all ?_ ?_ ?_
    · have h0 := congrFun (hr' H) 0
      rw [(adLambda2_H r').1] at h0
      exact k_mul_eq_of_eq_mul_inv (k_two_ne_zero hc) h0.symm
    · have h1 := congrFun (hr' E) 0
      rw [(adLambda2_E r').1] at h1
      exact h1.symm
    · have h2 := congrFun (hr' H) 2
      rw [(adLambda2_H r').2.2] at h2
      have h2' := congrArg Neg.neg h2.symm
      rw [neg_neg] at h2'
      have h3 := k_mul_eq_of_eq_mul_inv (k_two_ne_zero hc) h2'
      rw [mul_neg] at h3
      exact h3

private lemma sl2_whitehead2 {K : Type} [Field K] (hc : CharZeroK K)
    (μ : (Fin 3 → K) → (Fin 3 → K) → (Fin 3 → K)) (hμ : IsSl2CE2Cocycle μ) :
    ∃ f : (Fin 3 → K) → (Fin 3 → K),
      (∀ x y, f (fun i => x i + y i) = fun i => f x i + f y i) ∧
      (∀ c x, f (fun i => c * x i) = fun i => c * f x i) ∧
      (∀ x y i, μ x y i =
        sl2Bracket x (f y) i - sl2Bracket y (f x) i - f (sl2Bracket x y) i) := by
  rcases hμ with ⟨hskew, haddL, hsmulL, hcoc⟩
  have hdiag : ∀ x i, μ x x i = 0 := fun x i =>
    k_eq_zero_of_eq_neg hc (congrFun (hskew x x) i)
  have haddR : ∀ x y₁ y₂, μ x (fun i => y₁ i + y₂ i) = fun i => μ x y₁ i + μ x y₂ i := by
    intro x y₁ y₂; funext i
    rw [congrFun (hskew x _) i, congrFun (haddL y₁ y₂ x) i, k_neg_add,
        ← congrFun (hskew x y₁) i, ← congrFun (hskew x y₂) i]
  have hsmulR : ∀ c x y, μ x (fun i => c * y i) = fun i => c * μ x y i := by
    intro c x y; funext i
    rw [congrFun (hskew x _) i, congrFun (hsmulL c y x) i, ← mul_neg, ← congrFun (hskew x y) i]
  let E := sl2E K
  let H := sl2H K
  let F := sl2F K
  let u := μ H E
  let v := μ H F
  let w := μ E F
  have hEHF : ∀ i, sl2Bracket E v i - sl2Bracket H w i - sl2Bracket F u i = 0 := by
    intro i
    have h0 := hcoc E H F i
    rw [sl2Bracket_EH, sl2Bracket_EF, sl2Bracket_HF] at h0
    have hEH : μ E H = fun j => -u j := hskew E H
    have hFE : μ F E = fun j => -w j := hskew F E
    have hsm1 : μ (fun j => (-((2 : Nat) : K)) * E j) F i = (-((2 : Nat) : K)) * w i :=
      congrFun (hsmulL _ E F) i
    have hsm2 : μ (fun j => (-((2 : Nat) : K)) * F j) E i = (-((2 : Nat) : K)) * (-w i) := by
      rw [congrFun (hsmulL _ F E) i, congrFun hFE i]
    have hbrF : sl2Bracket F (μ E H) i = -sl2Bracket F u i := by
      rw [hEH]
      revert i; refine fin3_all ?_ ?_ ?_ <;>
        simp [sl2Bracket, F, sl2F, k_sub_zero, mul_neg]
    rw [hsm1, hsm2, hdiag H i, hbrF] at h0
    rw [neg_mul, neg_mul, mul_neg, neg_neg] at h0
    have hcancel : ∀ a b : K, a - -b + 0 - b = a := by
      intro a b; rw [k_sub_neg, add_zero, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    have h0' : sl2Bracket E v i - sl2Bracket H w i - sl2Bracket F u i =
        sl2Bracket E v i - sl2Bracket H w i + -sl2Bracket F u i - -(((2 : Nat) : K) * w i) + 0 -
          ((2 : Nat) : K) * w i := by
      rw [hcancel, ← sub_eq_add_neg]
    rw [h0']; exact h0
  have hw0 : w 0 = -v 1 := by
    have h := hEHF 0
    rw [sl2Bracket_0, sl2Bracket_0, sl2Bracket_0] at h
    simp [-Nat.cast_ofNat, E, H, F, sl2E, sl2H, sl2F, k_sub_zero, mul_neg] at h
    have h1 := congrArg (fun z => z + ((2 : Nat) : K) * w 0) h
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    have h2 := congrArg (fun z => ((2 : Nat) : K)⁻¹ * z) h1.symm
    rw [← mul_assoc, inv_mul_cancel_K (k_two_ne_zero hc), one_mul,
        mul_neg, ← mul_assoc, inv_mul_cancel_K (k_two_ne_zero hc), one_mul] at h2
    exact h2
  have hv2 : v 2 = -u 0 := by
    have h := hEHF 1
    rw [sl2Bracket_1, sl2Bracket_1, sl2Bracket_1] at h
    simp [-Nat.cast_ofNat, E, H, F, sl2E, sl2H, sl2F, k_sub_zero, k_sub_neg] at h
    have h1 := congrArg (fun z => z - u 0) h
    rw [k_zero_sub, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero] at h1
    exact h1
  have hw2 : w 2 = u 1 := by
    have h := hEHF 2
    rw [sl2Bracket_2, sl2Bracket_2, sl2Bracket_2] at h
    simp [-Nat.cast_ofNat, E, H, F, sl2E, sl2H, sl2F, k_sub_zero, mul_neg, k_sub_neg] at h
    have h1 := congrArg (fun z => z + ((2 : Nat) : K) * u 1) h
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    have h2 := congrArg (fun z => ((2 : Nat) : K)⁻¹ * z) h1
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_K (k_two_ne_zero hc), one_mul, one_mul] at h2
    exact h2
  let fE : Fin 3 → K := fun i =>
    match i.1 with
    | 0 => w 1 + ((2 : Nat) : K)⁻¹ * u 0
    | 1 => 0
    | _ => -(((4 : Nat) : K)⁻¹ * u 2)
  let fH : Fin 3 → K := fun i =>
    match i.1 with
    | 0 => v 1
    | 1 => ((2 : Nat) : K)⁻¹ * u 0
    | _ => -u 1
  let fF : Fin 3 → K := fun i =>
    match i.1 with
    | 0 => ((4 : Nat) : K)⁻¹ * v 0
    | 1 => 0
    | _ => 0
  let f : (Fin 3 → K) → (Fin 3 → K) := fun x i =>
    x 0 * fE i + x 1 * fH i + x 2 * fF i
  have hf_add : ∀ x y, f (fun i => x i + y i) = fun i => f x i + f y i := by
    intro x y; funext i
    simp only [f, add_mul]
    rw [add_assoc (x 0 * fE i) (y 0 * fE i),
        ← add_assoc (y 0 * fE i) (x 1 * fH i) (y 1 * fH i),
        add_comm (y 0 * fE i) (x 1 * fH i),
        add_assoc (x 1 * fH i) (y 0 * fE i),
        ← add_assoc (x 0 * fE i) (x 1 * fH i),
        add_assoc (x 0 * fE i + x 1 * fH i),
        ← add_assoc (y 0 * fE i + y 1 * fH i) (x 2 * fF i) (y 2 * fF i),
        add_comm (y 0 * fE i + y 1 * fH i) (x 2 * fF i),
        add_assoc (x 2 * fF i) (y 0 * fE i + y 1 * fH i),
        ← add_assoc (x 0 * fE i + x 1 * fH i) (x 2 * fF i)]
  have hf_smul : ∀ c x, f (fun i => c * x i) = fun i => c * f x i := by
    intro c x; funext i
    simp only [f, mul_add, mul_assoc]
  have hfE : f E = fE := by funext i; simp [f, E, sl2E]
  have hfH : f H = fH := by funext i; simp [f, H, sl2H]
  have hfF : f F = fF := by funext i; simp [f, F, sl2F]
  let df : (Fin 3 → K) → (Fin 3 → K) → (Fin 3 → K) := fun x y i =>
    sl2Bracket x (f y) i - sl2Bracket y (f x) i - f (sl2Bracket x y) i
  have h_HE : ∀ i, u i = df H E i := by
    intro i; dsimp only [df]
    rw [sl2Bracket_HE, hf_smul, hfE, hfH]
    revert i; refine fin3_all ?_ ?_ ?_
    · rw [sl2Bracket_0, sl2Bracket_0]
      simp [-Nat.cast_ofNat, H, E, sl2H, sl2E, fE, fH, k_sub_zero, mul_neg, k_sub_neg]
      rw [k_two_mul_inv_mul hc, sub_eq_add_neg, add_comm (((2 : Nat) : K) * (w 1 + ((2 : Nat) : K)⁻¹ * u 0)),
          add_assoc, add_neg_cancel, add_zero]
    · rw [sl2Bracket_1, sl2Bracket_1]
      simp [-Nat.cast_ofNat, H, E, sl2H, sl2E, fE, fH, k_sub_zero, k_sub_neg]
    · rw [sl2Bracket_2, sl2Bracket_2]
      simp [-Nat.cast_ofNat, H, E, sl2H, sl2E, fE, fH, k_sub_zero, mul_neg, k_sub_neg]
      rw [← k_four_mul_eq_two_add_two, k_four_mul_inv_mul hc]
  have h_HF : ∀ i, v i = df H F i := by
    intro i; dsimp only [df]
    rw [sl2Bracket_HF, hf_smul, hfH, hfF]
    revert i; refine fin3_all ?_ ?_ ?_
    · rw [sl2Bracket_0, sl2Bracket_0]
      simp [-Nat.cast_ofNat, H, F, sl2H, sl2F, fH, fF, k_sub_zero, neg_mul, k_sub_neg]
      rw [← k_four_mul_eq_two_add_two, k_four_mul_inv_mul hc]
    · rw [sl2Bracket_1, sl2Bracket_1]
      simp [-Nat.cast_ofNat, H, F, sl2H, sl2F, fH, fF, k_sub_zero, k_sub_neg]
    · rw [sl2Bracket_2, sl2Bracket_2]
      simp [-Nat.cast_ofNat, H, F, sl2H, sl2F, fH, fF, k_sub_zero, k_two_mul_inv_mul hc, hv2]
  have h_EF : ∀ i, w i = df E F i := by
    intro i; dsimp only [df]
    rw [sl2Bracket_EF, hfE, hfH, hfF]
    revert i; refine fin3_all ?_ ?_ ?_
    · rw [sl2Bracket_0, sl2Bracket_0]
      simp [-Nat.cast_ofNat, E, F, sl2E, sl2F, fE, fH, fF, hw0]
    · rw [sl2Bracket_1, sl2Bracket_1]
      simp [-Nat.cast_ofNat, E, F, sl2E, sl2F, fE, fH, fF]
    · rw [sl2Bracket_2, sl2Bracket_2]
      simp [-Nat.cast_ofNat, E, F, sl2E, sl2F, fE, fH, fF, hw2]
  have hbr_skew : ∀ (x y : Fin 3 → K) (i : Fin 3), sl2Bracket x y i = -sl2Bracket y x i := by
    intro x y i; revert i; refine fin3_all ?_ ?_ ?_
    · rw [sl2Bracket_0, sl2Bracket_0, ← mul_neg, k_neg_sub, mul_comm (y 0), mul_comm (y 1)]
    · rw [sl2Bracket_1, sl2Bracket_1, k_neg_sub, mul_comm (y 2), mul_comm (y 0)]
    · rw [sl2Bracket_2, sl2Bracket_2, ← mul_neg, k_neg_sub, mul_comm (y 1), mul_comm (y 2)]
  have hbr_addL : ∀ (x₁ x₂ y : Fin 3 → K) (i : Fin 3), sl2Bracket (fun j => x₁ j + x₂ j) y i =
      sl2Bracket x₁ y i + sl2Bracket x₂ y i := by
    intro x₁ x₂ y i; revert i; refine fin3_all ?_ ?_ ?_
    · rw [sl2Bracket_0, sl2Bracket_0, sl2Bracket_0, add_mul, add_mul,
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, k_neg_add,
          mul_add, mul_add, mul_add, mul_add, mul_add,
          add_assoc (((2 : Nat) : K) * (x₁ 1 * y 0)) (((2 : Nat) : K) * (x₂ 1 * y 0)),
          ← add_assoc (((2 : Nat) : K) * (x₂ 1 * y 0)) (((2 : Nat) : K) * -(x₁ 0 * y 1)),
          add_comm (((2 : Nat) : K) * (x₂ 1 * y 0)) (((2 : Nat) : K) * -(x₁ 0 * y 1)),
          add_assoc (((2 : Nat) : K) * -(x₁ 0 * y 1)), ← add_assoc (((2 : Nat) : K) * (x₁ 1 * y 0))]
    · rw [sl2Bracket_1, sl2Bracket_1, sl2Bracket_1, add_mul, add_mul,
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, k_neg_add,
          add_assoc (x₁ 0 * y 2) (x₂ 0 * y 2),
          ← add_assoc (x₂ 0 * y 2) (-(x₁ 2 * y 0)), add_comm (x₂ 0 * y 2) (-(x₁ 2 * y 0)),
          add_assoc (-(x₁ 2 * y 0)), ← add_assoc (x₁ 0 * y 2)]
    · rw [sl2Bracket_2, sl2Bracket_2, sl2Bracket_2, add_mul, add_mul,
          sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, k_neg_add,
          mul_add, mul_add, mul_add, mul_add, mul_add,
          add_assoc (((2 : Nat) : K) * (x₁ 2 * y 1)) (((2 : Nat) : K) * (x₂ 2 * y 1)),
          ← add_assoc (((2 : Nat) : K) * (x₂ 2 * y 1)) (((2 : Nat) : K) * -(x₁ 1 * y 2)),
          add_comm (((2 : Nat) : K) * (x₂ 2 * y 1)) (((2 : Nat) : K) * -(x₁ 1 * y 2)),
          add_assoc (((2 : Nat) : K) * -(x₁ 1 * y 2)), ← add_assoc (((2 : Nat) : K) * (x₁ 2 * y 1))]
  have hbr_smulL : ∀ (c : K) (x y : Fin 3 → K) (i : Fin 3), sl2Bracket (fun j => c * x j) y i = c * sl2Bracket x y i := by
    intro c x y i; revert i; refine fin3_all ?_ ?_ ?_
    · rw [sl2Bracket_0, sl2Bracket_0, mul_assoc c, mul_assoc c, ← k_mul_sub c,
          ← mul_assoc, mul_comm ((2 : Nat) : K) c, mul_assoc]
    · rw [sl2Bracket_1, sl2Bracket_1, mul_assoc c, mul_assoc c, ← k_mul_sub c]
    · rw [sl2Bracket_2, sl2Bracket_2, mul_assoc c, mul_assoc c, ← k_mul_sub c,
          ← mul_assoc, mul_comm ((2 : Nat) : K) c, mul_assoc]
  have hbr_addR : ∀ (x y₁ y₂ : Fin 3 → K) (i : Fin 3), sl2Bracket x (fun j => y₁ j + y₂ j) i =
      sl2Bracket x y₁ i + sl2Bracket x y₂ i := by
    intro x y₁ y₂ i
    rw [hbr_skew x _, hbr_addL, k_neg_add, ← hbr_skew x y₁, ← hbr_skew x y₂]
  have hbr_smulR : ∀ (c : K) (x y : Fin 3 → K) (i : Fin 3), sl2Bracket x (fun j => c * y j) i = c * sl2Bracket x y i := by
    intro c x y i
    rw [hbr_skew x _, hbr_smulL, ← mul_neg, ← hbr_skew x y]
  have hdf_skew : ∀ (x y : Fin 3 → K) (i : Fin 3), df x y i = -df y x i := by
    intro x y i
    have hf_neg : ∀ z, f (fun j => -z j) = fun j => -f z j := by
      intro z
      have h := hf_smul (-1) z
      funext j
      have hj := congrFun h j
      simp only [neg_mul, one_mul] at hj
      exact hj
    dsimp only [df]
    have hbr_xy : sl2Bracket x y = fun j => -sl2Bracket y x j := funext (hbr_skew x y)
    rw [hbr_xy, congrFun (hf_neg _) i]
    generalize sl2Bracket x (f y) i = a
    generalize sl2Bracket y (f x) i = b
    generalize f (sl2Bracket y x) i = c
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        k_neg_add, k_neg_add, neg_neg, neg_neg, add_comm a (-b)]
  have hdf_diag : ∀ (x : Fin 3 → K) (i : Fin 3), df x x i = 0 := fun x i =>
    k_eq_zero_of_eq_neg hc (hdf_skew x x i)
  have hdf_addL : ∀ (x₁ x₂ y : Fin 3 → K) (i : Fin 3), df (fun j => x₁ j + x₂ j) y i = df x₁ y i + df x₂ y i := by
    intro x₁ x₂ y i
    dsimp only [df]
    have hbr : sl2Bracket (fun j => x₁ j + x₂ j) y = fun j => sl2Bracket x₁ y j + sl2Bracket x₂ y j :=
      funext (hbr_addL x₁ x₂ y)
    rw [hbr_addL x₁ x₂ (f y) i, hf_add x₁ x₂, hbr_addR y (f x₁) (f x₂) i, hbr,
        hf_add (sl2Bracket x₁ y) (sl2Bracket x₂ y)]
    simp only [sub_eq_add_neg, k_neg_add]
    generalize sl2Bracket x₁ (f y) i = a1
    generalize sl2Bracket x₂ (f y) i = a2
    generalize sl2Bracket y (f x₁) i = b1
    generalize sl2Bracket y (f x₂) i = b2
    generalize f (sl2Bracket x₁ y) i = c1
    generalize f (sl2Bracket x₂ y) i = c2
    rw [add_assoc a1 a2 (-b1 + -b2), ← add_assoc a2 (-b1) (-b2), add_comm a2 (-b1),
        add_assoc (-b1) a2 (-b2), ← add_assoc a1 (-b1) (a2 + -b2),
        add_assoc (a1 + -b1) (a2 + -b2) (-c1 + -c2), ← add_assoc (a2 + -b2) (-c1) (-c2),
        add_comm (a2 + -b2) (-c1), add_assoc (-c1) (a2 + -b2) (-c2),
        ← add_assoc (a1 + -b1) (-c1)]
  have hdf_smulL : ∀ (c : K) (x y : Fin 3 → K) (i : Fin 3), df (fun j => c * x j) y i = c * df x y i := by
    intro c x y i
    dsimp only [df]
    have hbr : sl2Bracket (fun j => c * x j) y = fun j => c * sl2Bracket x y j :=
      funext (hbr_smulL c x y)
    rw [hbr_smulL c x (f y) i, hf_smul c x, hbr_smulR c y (f x) i, hbr, hf_smul, k_mul_sub, k_mul_sub]
  have hdf_addR : ∀ (x y₁ y₂ : Fin 3 → K) (i : Fin 3), df x (fun j => y₁ j + y₂ j) i = df x y₁ i + df x y₂ i := by
    intro x y₁ y₂ i
    rw [hdf_skew x (fun j => y₁ j + y₂ j) i, hdf_addL, k_neg_add, ← hdf_skew x y₁ i, ← hdf_skew x y₂ i]
  have hdf_smulR : ∀ (c : K) (x y : Fin 3 → K) (i : Fin 3), df x (fun j => c * y j) i = c * df x y i := by
    intro c x y i
    rw [hdf_skew x (fun j => c * y j) i, hdf_smulL, ← mul_neg, ← hdf_skew x y i]
  have hbasis : ∀ (a b : Fin 3) (i : Fin 3),
      μ (match a.1 with | 0 => E | 1 => H | _ => F)
        (match b.1 with | 0 => E | 1 => H | _ => F) i =
      df (match a.1 with | 0 => E | 1 => H | _ => F)
         (match b.1 with | 0 => E | 1 => H | _ => F) i := by
    intro a b i; revert a b; refine fin3_all ?_ ?_ ?_
    · refine fin3_all ?_ ?_ ?_
      · change μ E E i = df E E i; rw [hdiag E i, hdf_diag E i]
      · change μ E H i = df E H i; rw [congrFun (hskew E H) i, hdf_skew E H i]; exact congrArg Neg.neg (h_HE i)
      · exact h_EF i
    · refine fin3_all ?_ ?_ ?_
      · exact h_HE i
      · change μ H H i = df H H i; rw [hdiag H i, hdf_diag H i]
      · exact h_HF i
    · refine fin3_all ?_ ?_ ?_
      · change μ F E i = df F E i; rw [congrFun (hskew F E) i, hdf_skew F E i]; exact congrArg Neg.neg (h_EF i)
      · change μ F H i = df F H i; rw [congrFun (hskew F H) i, hdf_skew F H i]; exact congrArg Neg.neg (h_HF i)
      · change μ F F i = df F F i; rw [hdiag F i, hdf_diag F i]
  refine ⟨f, hf_add, hf_smul, ?_⟩
  intro x y i
  change μ x y i = df x y i
  have hmatch_y : ∀ a : Fin 3,
      let ea := match a.1 with | 0 => E | 1 => H | _ => F
      μ ea y i = df ea y i := by
    intro a
    dsimp only
    rw [fin3_decomp y]
    have hb0 : μ (match a.1 with | 0 => E | 1 => H | _ => F) (sl2E K) i =
        df (match a.1 with | 0 => E | 1 => H | _ => F) (sl2E K) i := hbasis a 0 i
    have hb1 : μ (match a.1 with | 0 => E | 1 => H | _ => F) (sl2H K) i =
        df (match a.1 with | 0 => E | 1 => H | _ => F) (sl2H K) i := hbasis a 1 i
    have hb2 : μ (match a.1 with | 0 => E | 1 => H | _ => F) (sl2F K) i =
        df (match a.1 with | 0 => E | 1 => H | _ => F) (sl2F K) i := hbasis a 2 i
    rw [congrFun (haddR _ (fun j => y 0 * sl2E K j + y 1 * sl2H K j) (fun j => y 2 * sl2F K j)) i,
        congrFun (haddR _ (fun j => y 0 * sl2E K j) (fun j => y 1 * sl2H K j)) i,
        congrFun (hsmulR (y 0) _ (sl2E K)) i, congrFun (hsmulR (y 1) _ (sl2H K)) i,
        congrFun (hsmulR (y 2) _ (sl2F K)) i,
        hdf_addR _ (fun j => y 0 * sl2E K j + y 1 * sl2H K j) (fun j => y 2 * sl2F K j) i,
        hdf_addR _ (fun j => y 0 * sl2E K j) (fun j => y 1 * sl2H K j) i,
        hdf_smulR (y 0) _ (sl2E K) i, hdf_smulR (y 1) _ (sl2H K) i, hdf_smulR (y 2) _ (sl2F K) i,
        hb0, hb1, hb2]
  have hm0 : μ (sl2E K) y i = df (sl2E K) y i := hmatch_y 0
  have hm1 : μ (sl2H K) y i = df (sl2H K) y i := hmatch_y 1
  have hm2 : μ (sl2F K) y i = df (sl2F K) y i := hmatch_y 2
  rw [fin3_decomp x]
  rw [congrFun (haddL (fun j => x 0 * sl2E K j + x 1 * sl2H K j) (fun j => x 2 * sl2F K j) y) i,
      congrFun (haddL (fun j => x 0 * sl2E K j) (fun j => x 1 * sl2H K j) y) i,
      congrFun (hsmulL (x 0) (sl2E K) y) i, congrFun (hsmulL (x 1) (sl2H K) y) i,
      congrFun (hsmulL (x 2) (sl2F K) y) i,
      hdf_addL (fun j => x 0 * sl2E K j + x 1 * sl2H K j) (fun j => x 2 * sl2F K j) y i,
      hdf_addL (fun j => x 0 * sl2E K j) (fun j => x 1 * sl2H K j) y i,
      hdf_smulL (x 0) (sl2E K) y i, hdf_smulL (x 1) (sl2H K) y i, hdf_smulL (x 2) (sl2F K) y i,
      hm0, hm1, hm2]

private lemma cartan3_props {K : Type} [Field K] (hc : CharZeroK K) :
    IsAlternating3 (cartan3Tensor K) ∧
    (∀ x i j k, adTensor3 x (cartan3Tensor K) i j k = 0) ∧
    (∀ T : Fin 3 → Fin 3 → Fin 3 → K,
      IsAlternating3 T → (∀ x i j k, adTensor3 x T i j k = 0) →
      ∃ c : K, ∀ i j k, T i j k = c * cartan3Tensor K i j k) ∧
    (∀ i j k, cybTensor (rStdTensor K) i j k = -cartan3Tensor K i j k) ∧
    cartan3Tensor K 0 1 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i j k; revert i j k
      refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_ <;>
        simp [cartan3Tensor]
    · intro i j k; revert i j k
      refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_ <;>
        simp [cartan3Tensor]
  · intro x i j k; revert i j k
    refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_ <;>
      (simp [adTensor3, cartan3Tensor, sl2Bracket, k_sub_zero, mul_neg];
       try rw [neg_add_cancel])
  · intro T hT _hinv
    refine ⟨T 0 1 2, ?_⟩
    rcases hT with ⟨h12, h23⟩
    have hdiag12 : ∀ a b : Fin 3, T a a b = 0 := fun a b =>
      k_eq_zero_of_eq_neg hc (h12 a a b)
    have hdiag23 : ∀ a b : Fin 3, T a b b = 0 := fun a b =>
      k_eq_zero_of_eq_neg hc (h23 a b b)
    have hdiag13 : ∀ a b : Fin 3, T a b a = 0 := by
      intro a b
      have h3 := h12 b a a
      rw [hdiag23 b a, neg_zero] at h3
      exact h3
    intro i j k; revert i j k
    refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_
    · rw [hdiag12 0 0]; simp [cartan3Tensor]
    · rw [hdiag12 0 1]; simp [cartan3Tensor]
    · rw [hdiag12 0 2]; simp [cartan3Tensor]
    · rw [hdiag13 0 1]; simp [cartan3Tensor]
    · rw [hdiag23 0 1]; simp [cartan3Tensor]
    · simp [cartan3Tensor]
    · rw [hdiag13 0 2]; simp [cartan3Tensor]
    · rw [h23 0 1 2]; simp [cartan3Tensor]
    · rw [hdiag23 0 2]; simp [cartan3Tensor]
    · rw [hdiag23 1 0]; simp [cartan3Tensor]
    · rw [hdiag13 1 0]; simp [cartan3Tensor]
    · rw [h12 0 1 2]; simp [cartan3Tensor]
    · rw [hdiag12 1 0]; simp [cartan3Tensor]
    · rw [hdiag12 1 1]; simp [cartan3Tensor]
    · rw [hdiag12 1 2]; simp [cartan3Tensor]
    · rw [h23 1 0 2, h12 0 1 2, neg_neg]; simp [cartan3Tensor]
    · rw [hdiag13 1 2]; simp [cartan3Tensor]
    · rw [hdiag23 1 2]; simp [cartan3Tensor]
    · rw [hdiag23 2 0]; simp [cartan3Tensor]
    · rw [h12 0 2 1, h23 0 1 2, neg_neg]; simp [cartan3Tensor]
    · rw [hdiag13 2 0]; simp [cartan3Tensor]
    · rw [h23 2 0 1, h12 0 2 1, h23 0 1 2, neg_neg]; simp [cartan3Tensor]
    · rw [hdiag23 2 1]; simp [cartan3Tensor]
    · rw [hdiag13 2 1]; simp [cartan3Tensor]
    · rw [hdiag12 2 0]; simp [cartan3Tensor]
    · rw [hdiag12 2 1]; simp [cartan3Tensor]
    · rw [hdiag12 2 2]; simp [cartan3Tensor]
  · intro i j k; revert i j k
    refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_ <;>
      (dsimp only [cybTensor, rStdTensor, cartan3Tensor, sl2Bracket];
       simp [k_sub_zero])
  · exact one_ne_zero_K


/-! ## Section 5: Part 4 — Construction of `U(sl_2)` and Nontriviality of `[U_q(sl_2)]` -/

private lemma v_smul_sub {K : Type} [Field K] (V : LinSpace K) (c : K) (x y : V.carrier) :
    V.smul c (V.sub x y) = V.sub (V.smul c x) (V.smul c y) := by
  simp only [LinSpace.sub, V.smul_add, v_smul_neg]

private lemma tensor_ind {K : Type} [Field K] {V W : LinSpace K}
    {P : (tensorSpace V W).carrier → Prop}
    (hpure : ∀ v w, P (tPure v w))
    (hzero : P (tensorSpace V W).zero)
    (hadd : ∀ p q, P p → P q → P ((tensorSpace V W).add p q))
    (hneg : ∀ p, P p → P ((tensorSpace V W).neg p))
    (hsmul : ∀ c p, P p → P ((tensorSpace V W).smul c p)) :
    ∀ x, P x := by
  let q : TensorExpr K V W → (tensorSpace V W).carrier := Quot.mk (TensorRel V W)
  have haux : ∀ e : TensorExpr K V W, P (q e) := by
    intro e
    induction e with
    | zero => exact hzero
    | pure v w => exact hpure v w
    | add a b iha ihb => exact hadd (q a) (q b) iha ihb
    | neg a iha => exact hneg (q a) iha
    | smul c a iha => exact hsmul c (q a) iha
  exact fun x => Quot.inductionOn x haux

private inductive UExpr (K : Type) : Type where
  | zero : UExpr K
  | one : UExpr K
  | gen : Fin 3 → UExpr K
  | add : UExpr K → UExpr K → UExpr K
  | neg : UExpr K → UExpr K
  | smul : K → UExpr K → UExpr K
  | mul : UExpr K → UExpr K → UExpr K

private def sl2BracketExpr {K : Type} [Field K] (i j : Fin 3) : UExpr K :=
  match i.1, j.1 with
  | 0, 1 => .smul (-((2 : Nat) : K)) (.gen 0)
  | 1, 0 => .smul ((2 : Nat) : K) (.gen 0)
  | 0, 2 => .gen 1
  | 2, 0 => .neg (.gen 1)
  | 1, 2 => .smul (-((2 : Nat) : K)) (.gen 2)
  | 2, 1 => .smul ((2 : Nat) : K) (.gen 2)
  | _, _ => .zero

private inductive URel {K : Type} [Field K] : UExpr K → UExpr K → Prop where
  | add_assoc (a b c : UExpr K) : URel (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b : UExpr K) : URel (.add a b) (.add b a)
  | zero_add (a : UExpr K) : URel (.add .zero a) a
  | add_left_neg (a : UExpr K) : URel (.add (.neg a) a) .zero
  | smul_add (c : K) (a b : UExpr K) : URel (.smul c (.add a b)) (.add (.smul c a) (.smul c b))
  | add_smul (c d : K) (a : UExpr K) : URel (.smul (c + d) a) (.add (.smul c a) (.smul d a))
  | mul_smul (c d : K) (a : UExpr K) : URel (.smul (c * d) a) (.smul c (.smul d a))
  | one_smul (a : UExpr K) : URel (.smul 1 a) a
  | mul_assoc (a b c : UExpr K) : URel (.mul (.mul a b) c) (.mul a (.mul b c))
  | one_mul (a : UExpr K) : URel (.mul .one a) a
  | mul_one (a : UExpr K) : URel (.mul a .one) a
  | mul_add (a b c : UExpr K) : URel (.mul a (.add b c)) (.add (.mul a b) (.mul a c))
  | add_mul (a b c : UExpr K) : URel (.mul (.add a b) c) (.add (.mul a c) (.mul b c))
  | mul_smul_left (c : K) (a b : UExpr K) : URel (.mul (.smul c a) b) (.smul c (.mul a b))
  | mul_smul_right (c : K) (a b : UExpr K) : URel (.mul a (.smul c b)) (.smul c (.mul a b))
  | lie (i j : Fin 3) :
      URel (.add (.mul (.gen i) (.gen j)) (.neg (.mul (.gen j) (.gen i)))) (sl2BracketExpr i j)
  | add_congr_l {a₁ a₂ b : UExpr K} : URel a₁ a₂ → URel (.add a₁ b) (.add a₂ b)
  | add_congr_r {a b₁ b₂ : UExpr K} : URel b₁ b₂ → URel (.add a b₁) (.add a b₂)
  | neg_congr {a₁ a₂ : UExpr K} : URel a₁ a₂ → URel (.neg a₁) (.neg a₂)
  | smul_congr (c : K) {a₁ a₂ : UExpr K} : URel a₁ a₂ → URel (.smul c a₁) (.smul c a₂)
  | mul_congr_l {a₁ a₂ b : UExpr K} : URel a₁ a₂ → URel (.mul a₁ b) (.mul a₂ b)
  | mul_congr_r {a b₁ b₂ : UExpr K} : URel b₁ b₂ → URel (.mul a b₁) (.mul a b₂)

private def usl2Space (K : Type) [Field K] : LinSpace K where
  carrier := Quot (URel (K := K))
  zero := Quot.mk _ .zero
  add := fun a b =>
    Quot.lift (fun a' => Quot.lift (fun b' => Quot.mk _ (.add a' b'))
      (fun _ _ h => Quot.sound (.add_congr_r h)) b)
      (fun _ _ h => Quot.inductionOn b fun _ => Quot.sound (.add_congr_l h)) a
  neg := Quot.lift (fun a => Quot.mk _ (.neg a)) (fun _ _ h => Quot.sound (.neg_congr h))
  smul := fun c => Quot.lift (fun a => Quot.mk _ (.smul c a)) (fun _ _ h => Quot.sound (.smul_congr c h))
  add_assoc := fun a b c => Quot.inductionOn a fun a' => Quot.inductionOn b fun b' =>
    Quot.inductionOn c fun c' => Quot.sound (.add_assoc a' b' c')
  add_comm := fun a b => Quot.inductionOn a fun a' => Quot.inductionOn b fun b' =>
    Quot.sound (.add_comm a' b')
  zero_add := fun a => Quot.inductionOn a fun a' => Quot.sound (.zero_add a')
  add_left_neg := fun a => Quot.inductionOn a fun a' => Quot.sound (.add_left_neg a')
  smul_add := fun c a b => Quot.inductionOn a fun a' => Quot.inductionOn b fun b' =>
    Quot.sound (.smul_add c a' b')
  add_smul := fun c d a => Quot.inductionOn a fun a' => Quot.sound (.add_smul c d a')
  mul_smul := fun c d a => Quot.inductionOn a fun a' => Quot.sound (.mul_smul c d a')
  one_smul := fun a => Quot.inductionOn a fun a' => Quot.sound (.one_smul a')

private def usl2Mul (K : Type) [Field K] : BilinMap (usl2Space K) (usl2Space K) (usl2Space K) where
  toFun := fun a b =>
    Quot.lift (fun a' => Quot.lift (fun b' => Quot.mk _ (.mul a' b'))
      (fun _ _ h => Quot.sound (.mul_congr_r h)) b)
      (fun _ _ h => Quot.inductionOn b fun _ => Quot.sound (.mul_congr_l h)) a
  map_add_left := fun a b c => Quot.inductionOn a fun a' => Quot.inductionOn b fun b' =>
    Quot.inductionOn c fun c' => Quot.sound (.add_mul a' b' c')
  map_smul_left := fun c a b => Quot.inductionOn a fun a' => Quot.inductionOn b fun b' =>
    Quot.sound (.mul_smul_left c a' b')
  map_add_right := fun a b c => Quot.inductionOn a fun a' => Quot.inductionOn b fun b' =>
    Quot.inductionOn c fun c' => Quot.sound (.mul_add a' b' c')
  map_smul_right := fun c a b => Quot.inductionOn a fun a' => Quot.inductionOn b fun b' =>
    Quot.sound (.mul_smul_right c a' b')

private def usl2Alg (K : Type) [Field K] : AssocAlg K where
  V := usl2Space K
  one := Quot.mk _ .one
  mul := usl2Mul K
  mul_assoc := fun a b c => Quot.inductionOn a fun a' => Quot.inductionOn b fun b' =>
    Quot.inductionOn c fun c' => Quot.sound (.mul_assoc a' b' c')
  one_mul := fun a => Quot.inductionOn a fun a' => Quot.sound (.one_mul a')
  mul_one := fun a => Quot.inductionOn a fun a' => Quot.sound (.mul_one a')

private def sl2BasisExpr (i : Fin 3) (K : Type) [Field K] : Fin 3 → K :=
  match i.1 with
  | 0 => sl2E K
  | 1 => sl2H K
  | _ => sl2F K

private def usl2Incl (K : Type) [Field K] : LinMap (sl2Space K) (usl2Space K) where
  toFun := fun x =>
    let V := usl2Space K
    V.add (V.add (V.smul (x 0) (Quot.mk (URel (K := K)) (.gen 0)))
                 (V.smul (x 1) (Quot.mk (URel (K := K)) (.gen 1))))
          (V.smul (x 2) (Quot.mk (URel (K := K)) (.gen 2)))
  map_add := fun x y => by
    let V := usl2Space K
    let g0 : V.carrier := Quot.mk (URel (K := K)) (.gen 0)
    let g1 : V.carrier := Quot.mk (URel (K := K)) (.gen 1)
    let g2 : V.carrier := Quot.mk (URel (K := K)) (.gen 2)
    change V.add (V.add (V.smul (x 0 + y 0) g0) (V.smul (x 1 + y 1) g1)) (V.smul (x 2 + y 2) g2) =
      V.add (V.add (V.add (V.smul (x 0) g0) (V.smul (x 1) g1)) (V.smul (x 2) g2))
            (V.add (V.add (V.smul (y 0) g0) (V.smul (y 1) g1)) (V.smul (y 2) g2))
    rw [V.add_smul, V.add_smul, V.add_smul]
    rw [v_add_four V (V.smul (x 0) g0) (V.smul (y 0) g0) (V.smul (x 1) g1) (V.smul (y 1) g1),
        v_add_four V]
  map_smul := fun c x => by
    let V := usl2Space K
    let g0 : V.carrier := Quot.mk (URel (K := K)) (.gen 0)
    let g1 : V.carrier := Quot.mk (URel (K := K)) (.gen 1)
    let g2 : V.carrier := Quot.mk (URel (K := K)) (.gen 2)
    change V.add (V.add (V.smul (c * x 0) g0) (V.smul (c * x 1) g1)) (V.smul (c * x 2) g2) =
      V.smul c (V.add (V.add (V.smul (x 0) g0) (V.smul (x 1) g1)) (V.smul (x 2) g2))
    rw [V.mul_smul, V.mul_smul, V.mul_smul, ← V.smul_add, ← V.smul_add]

private lemma usl2Incl_E {K : Type} [Field K] :
    (usl2Incl K).toFun (sl2E K) = Quot.mk (URel (K := K)) (.gen 0) := by
  let V := usl2Space K
  let g0 : V.carrier := Quot.mk (URel (K := K)) (.gen 0)
  let g1 : V.carrier := Quot.mk (URel (K := K)) (.gen 1)
  let g2 : V.carrier := Quot.mk (URel (K := K)) (.gen 2)
  change V.add (V.add (V.smul 1 g0) (V.smul 0 g1)) (V.smul 0 g2) = g0
  rw [V.one_smul, v_zero_smul, v_zero_smul, v_add_zero, v_add_zero]

private lemma usl2Incl_H {K : Type} [Field K] :
    (usl2Incl K).toFun (sl2H K) = Quot.mk (URel (K := K)) (.gen 1) := by
  let V := usl2Space K
  let g0 : V.carrier := Quot.mk (URel (K := K)) (.gen 0)
  let g1 : V.carrier := Quot.mk (URel (K := K)) (.gen 1)
  let g2 : V.carrier := Quot.mk (URel (K := K)) (.gen 2)
  change V.add (V.add (V.smul 0 g0) (V.smul 1 g1)) (V.smul 0 g2) = g1
  rw [V.one_smul, v_zero_smul, v_zero_smul, V.zero_add, v_add_zero]

private lemma usl2Incl_F {K : Type} [Field K] :
    (usl2Incl K).toFun (sl2F K) = Quot.mk (URel (K := K)) (.gen 2) := by
  let V := usl2Space K
  let g0 : V.carrier := Quot.mk (URel (K := K)) (.gen 0)
  let g1 : V.carrier := Quot.mk (URel (K := K)) (.gen 1)
  let g2 : V.carrier := Quot.mk (URel (K := K)) (.gen 2)
  change V.add (V.add (V.smul 0 g0) (V.smul 0 g1)) (V.smul 1 g2) = g2
  rw [V.one_smul, v_zero_smul, v_zero_smul, V.zero_add, V.zero_add]

private lemma usl2Incl_basis {K : Type} [Field K] (i : Fin 3) :
    (usl2Incl K).toFun (sl2BasisExpr i K) = Quot.mk (URel (K := K)) (.gen i) := by
  revert i; refine fin3_all ?_ ?_ ?_
  · exact usl2Incl_E
  · exact usl2Incl_H
  · exact usl2Incl_F

private lemma usl2_lie_gen {K : Type} [Field K] (i j : Fin 3) :
    (usl2Space K).sub ((usl2Mul K).toFun (Quot.mk (URel (K := K)) (.gen i)) (Quot.mk (URel (K := K)) (.gen j)))
                      ((usl2Mul K).toFun (Quot.mk (URel (K := K)) (.gen j)) (Quot.mk (URel (K := K)) (.gen i))) =
      (usl2Incl K).toFun (sl2Bracket (sl2BasisExpr i K) (sl2BasisExpr j K)) := by
  have hq : (usl2Space K).sub
      ((usl2Mul K).toFun (Quot.mk (URel (K := K)) (.gen i)) (Quot.mk (URel (K := K)) (.gen j)))
      ((usl2Mul K).toFun (Quot.mk (URel (K := K)) (.gen j)) (Quot.mk (URel (K := K)) (.gen i))) =
      Quot.mk (URel (K := K)) (sl2BracketExpr i j) := Quot.sound (.lie i j)
  rw [hq]; clear hq
  have hdiag : ∀ x : Fin 3 → K, sl2Bracket x x = (sl2Space K).zero := by
    intro x; funext m; revert m; refine fin3_all ?_ ?_ ?_
    · rw [sl2Bracket_0, mul_comm (x 0) (x 1), k_sub_self, mul_zero]; rfl
    · rw [sl2Bracket_1, mul_comm (x 2) (x 0), k_sub_self]; rfl
    · rw [sl2Bracket_2, mul_comm (x 1) (x 2), k_sub_self, mul_zero]; rfl
  have hFE : sl2Bracket (sl2F K) (sl2E K) = (sl2Space K).neg (sl2H K) := by
    funext m; revert m; refine fin3_all ?_ ?_ ?_ <;> simp [sl2Bracket, sl2F, sl2E, sl2H, sl2Space]
  have hFH : sl2Bracket (sl2F K) (sl2H K) = (sl2Space K).smul ((2 : Nat) : K) (sl2F K) := by
    funext m; revert m; refine fin3_all ?_ ?_ ?_ <;> simp [sl2Bracket, sl2F, sl2H, sl2Space, k_sub_zero]
  let q : UExpr K → (usl2Space K).carrier := Quot.mk URel
  let e0 : (sl2Space K).carrier := sl2E K
  let h0 : (sl2Space K).carrier := sl2H K
  let f0 : (sl2Space K).carrier := sl2F K
  revert i j; refine fin3_all ?_ ?_ ?_
  · refine fin3_all ?_ ?_ ?_
    · change q .zero = (usl2Incl K).toFun (sl2Bracket e0 e0)
      rw [hdiag, linMap_map_zero]; rfl
    · change q (.smul (-((2 : Nat) : K)) (.gen 0)) = (usl2Incl K).toFun (sl2Bracket e0 h0)
      rw [sl2Bracket_EH]
      change (usl2Space K).smul (-((2 : Nat) : K)) (q (.gen 0)) =
        (usl2Incl K).toFun ((sl2Space K).smul (-((2 : Nat) : K)) e0)
      rw [(usl2Incl K).map_smul, usl2Incl_E]
    · change q (.gen 1) = (usl2Incl K).toFun (sl2Bracket e0 f0)
      rw [sl2Bracket_EF, usl2Incl_H]
  · refine fin3_all ?_ ?_ ?_
    · change q (.smul ((2 : Nat) : K) (.gen 0)) = (usl2Incl K).toFun (sl2Bracket h0 e0)
      rw [sl2Bracket_HE]
      change (usl2Space K).smul ((2 : Nat) : K) (q (.gen 0)) =
        (usl2Incl K).toFun ((sl2Space K).smul ((2 : Nat) : K) e0)
      rw [(usl2Incl K).map_smul, usl2Incl_E]
    · change q .zero = (usl2Incl K).toFun (sl2Bracket h0 h0)
      rw [hdiag, linMap_map_zero]; rfl
    · change q (.smul (-((2 : Nat) : K)) (.gen 2)) = (usl2Incl K).toFun (sl2Bracket h0 f0)
      rw [sl2Bracket_HF]
      change (usl2Space K).smul (-((2 : Nat) : K)) (q (.gen 2)) =
        (usl2Incl K).toFun ((sl2Space K).smul (-((2 : Nat) : K)) f0)
      rw [(usl2Incl K).map_smul, usl2Incl_F]
  · refine fin3_all ?_ ?_ ?_
    · change q (.neg (.gen 1)) = (usl2Incl K).toFun (sl2Bracket f0 e0)
      rw [hFE]
      change (usl2Space K).neg (q (.gen 1)) = (usl2Incl K).toFun ((sl2Space K).neg h0)
      rw [linMap_map_neg, usl2Incl_H]
    · change q (.smul ((2 : Nat) : K) (.gen 2)) = (usl2Incl K).toFun (sl2Bracket f0 h0)
      rw [hFH]
      change (usl2Space K).smul ((2 : Nat) : K) (q (.gen 2)) =
        (usl2Incl K).toFun ((sl2Space K).smul ((2 : Nat) : K) f0)
      rw [(usl2Incl K).map_smul, usl2Incl_F]
    · change q .zero = (usl2Incl K).toFun (sl2Bracket f0 f0)
      rw [hdiag, linMap_map_zero]; rfl

private lemma usl2_lie {K : Type} [Field K] (x y : (sl2Space K).carrier) :
    (usl2Space K).sub ((usl2Mul K).toFun ((usl2Incl K).toFun x) ((usl2Incl K).toFun y))
                      ((usl2Mul K).toFun ((usl2Incl K).toFun y) ((usl2Incl K).toFun x)) =
      (usl2Incl K).toFun (sl2Bracket x y) := by
  let V := usl2Space K
  let M := usl2Mul K
  let comm (a b : (sl2Space K).carrier) : V.carrier :=
    V.sub (M.toFun ((usl2Incl K).toFun a) ((usl2Incl K).toFun b))
          (M.toFun ((usl2Incl K).toFun b) ((usl2Incl K).toFun a))
  have hcomm_addL : ∀ a₁ a₂ b, comm ((sl2Space K).add a₁ a₂) b = V.add (comm a₁ b) (comm a₂ b) := by
    intro a₁ a₂ b
    dsimp only [comm]
    rw [(usl2Incl K).map_add, M.map_add_left, M.map_add_right]
    change V.add (V.add _ _) (V.neg (V.add _ _)) = V.add (V.add _ (V.neg _)) (V.add _ (V.neg _))
    rw [v_neg_add V, v_add_four V]
  have hcomm_smulL : ∀ c a b, comm ((sl2Space K).smul c a) b = V.smul c (comm a b) := by
    intro c a b
    dsimp only [comm]
    rw [(usl2Incl K).map_smul, M.map_smul_left, M.map_smul_right, v_smul_sub V]
  have hcomm_addR : ∀ a b₁ b₂, comm a ((sl2Space K).add b₁ b₂) = V.add (comm a b₁) (comm a b₂) := by
    intro a b₁ b₂
    dsimp only [comm]
    rw [(usl2Incl K).map_add, M.map_add_right, M.map_add_left]
    change V.add (V.add _ _) (V.neg (V.add _ _)) = V.add (V.add _ (V.neg _)) (V.add _ (V.neg _))
    rw [v_neg_add V, v_add_four V]
  have hcomm_smulR : ∀ c a b, comm a ((sl2Space K).smul c b) = V.smul c (comm a b) := by
    intro c a b
    dsimp only [comm]
    rw [(usl2Incl K).map_smul, M.map_smul_right, M.map_smul_left, v_smul_sub V]
  have hbr_addL : ∀ a₁ a₂ b : (sl2Space K).carrier,
      sl2Bracket ((sl2Space K).add a₁ a₂) b = (sl2Space K).add (sl2Bracket a₁ b) (sl2Bracket a₂ b) := by
    intro a₁ a₂ b; funext i; revert i; refine fin3_all ?_ ?_ ?_
    · change ((2 : Nat) : K) * ((a₁ 1 + a₂ 1) * b 0 - (a₁ 0 + a₂ 0) * b 1) =
          ((2 : Nat) : K) * (a₁ 1 * b 0 - a₁ 0 * b 1) + ((2 : Nat) : K) * (a₂ 1 * b 0 - a₂ 0 * b 1)
      rw [add_mul, add_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, k_neg_add,
          mul_add, mul_add, mul_add, mul_add, mul_add,
          add_assoc (((2 : Nat) : K) * (a₁ 1 * b 0)) (((2 : Nat) : K) * (a₂ 1 * b 0)),
          ← add_assoc (((2 : Nat) : K) * (a₂ 1 * b 0)) (((2 : Nat) : K) * -(a₁ 0 * b 1)),
          add_comm (((2 : Nat) : K) * (a₂ 1 * b 0)) (((2 : Nat) : K) * -(a₁ 0 * b 1)),
          add_assoc (((2 : Nat) : K) * -(a₁ 0 * b 1)), ← add_assoc (((2 : Nat) : K) * (a₁ 1 * b 0))]
    · change (a₁ 0 + a₂ 0) * b 2 - (a₁ 2 + a₂ 2) * b 0 =
          (a₁ 0 * b 2 - a₁ 2 * b 0) + (a₂ 0 * b 2 - a₂ 2 * b 0)
      rw [add_mul, add_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, k_neg_add,
          add_assoc (a₁ 0 * b 2) (a₂ 0 * b 2),
          ← add_assoc (a₂ 0 * b 2) (-(a₁ 2 * b 0)), add_comm (a₂ 0 * b 2) (-(a₁ 2 * b 0)),
          add_assoc (-(a₁ 2 * b 0)), ← add_assoc (a₁ 0 * b 2)]
    · change ((2 : Nat) : K) * ((a₁ 2 + a₂ 2) * b 1 - (a₁ 1 + a₂ 1) * b 2) =
          ((2 : Nat) : K) * (a₁ 2 * b 1 - a₁ 1 * b 2) + ((2 : Nat) : K) * (a₂ 2 * b 1 - a₂ 1 * b 2)
      rw [add_mul, add_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, k_neg_add,
          mul_add, mul_add, mul_add, mul_add, mul_add,
          add_assoc (((2 : Nat) : K) * (a₁ 2 * b 1)) (((2 : Nat) : K) * (a₂ 2 * b 1)),
          ← add_assoc (((2 : Nat) : K) * (a₂ 2 * b 1)) (((2 : Nat) : K) * -(a₁ 1 * b 2)),
          add_comm (((2 : Nat) : K) * (a₂ 2 * b 1)) (((2 : Nat) : K) * -(a₁ 1 * b 2)),
          add_assoc (((2 : Nat) : K) * -(a₁ 1 * b 2)), ← add_assoc (((2 : Nat) : K) * (a₁ 2 * b 1))]
  have hbr_smulL : ∀ (c : K) (a b : (sl2Space K).carrier),
      sl2Bracket ((sl2Space K).smul c a) b = (sl2Space K).smul c (sl2Bracket a b) := by
    intro c a b; funext i; revert i; refine fin3_all ?_ ?_ ?_
    · change ((2 : Nat) : K) * (c * a 1 * b 0 - c * a 0 * b 1) =
          c * (((2 : Nat) : K) * (a 1 * b 0 - a 0 * b 1))
      rw [mul_assoc c, mul_assoc c, ← k_mul_sub c, ← mul_assoc, mul_comm ((2 : Nat) : K) c, mul_assoc]
    · change c * a 0 * b 2 - c * a 2 * b 0 = c * (a 0 * b 2 - a 2 * b 0)
      rw [mul_assoc c, mul_assoc c, ← k_mul_sub c]
    · change ((2 : Nat) : K) * (c * a 2 * b 1 - c * a 1 * b 2) =
          c * (((2 : Nat) : K) * (a 2 * b 1 - a 1 * b 2))
      rw [mul_assoc c, mul_assoc c, ← k_mul_sub c, ← mul_assoc, mul_comm ((2 : Nat) : K) c, mul_assoc]
  have hbr_skew : ∀ a b : (sl2Space K).carrier,
      sl2Bracket a b = (sl2Space K).neg (sl2Bracket b a) := by
    intro a b; funext i; revert i; refine fin3_all ?_ ?_ ?_
    · change ((2 : Nat) : K) * (a 1 * b 0 - a 0 * b 1) = -(((2 : Nat) : K) * (b 1 * a 0 - b 0 * a 1))
      rw [← mul_neg, k_neg_sub, mul_comm (b 0), mul_comm (b 1)]
    · change a 0 * b 2 - a 2 * b 0 = -(b 0 * a 2 - b 2 * a 0)
      rw [k_neg_sub, mul_comm (b 2), mul_comm (b 0)]
    · change ((2 : Nat) : K) * (a 2 * b 1 - a 1 * b 2) = -(((2 : Nat) : K) * (b 2 * a 1 - b 1 * a 2))
      rw [← mul_neg, k_neg_sub, mul_comm (b 1), mul_comm (b 2)]
  have hbr_addR : ∀ a b₁ b₂ : (sl2Space K).carrier,
      sl2Bracket a ((sl2Space K).add b₁ b₂) = (sl2Space K).add (sl2Bracket a b₁) (sl2Bracket a b₂) := by
    intro a b₁ b₂
    have h1 : sl2Bracket a ((sl2Space K).add b₁ b₂) = (sl2Space K).neg (sl2Bracket ((sl2Space K).add b₁ b₂) a) :=
      hbr_skew a ((sl2Space K).add b₁ b₂)
    have h2 : sl2Bracket ((sl2Space K).add b₁ b₂) a = (sl2Space K).add (sl2Bracket b₁ a) (sl2Bracket b₂ a) :=
      hbr_addL b₁ b₂ a
    have h3 : (sl2Space K).neg ((sl2Space K).add (sl2Bracket b₁ a) (sl2Bracket b₂ a)) =
        (sl2Space K).add ((sl2Space K).neg (sl2Bracket b₁ a)) ((sl2Space K).neg (sl2Bracket b₂ a)) :=
      v_neg_add (sl2Space K) (sl2Bracket b₁ a) (sl2Bracket b₂ a)
    rw [h1, h2, h3, ← hbr_skew a b₁, ← hbr_skew a b₂]
  have hbr_smulR : ∀ (c : K) (a b : (sl2Space K).carrier),
      sl2Bracket a ((sl2Space K).smul c b) = (sl2Space K).smul c (sl2Bracket a b) := by
    intro c a b
    have h1 : sl2Bracket a ((sl2Space K).smul c b) = (sl2Space K).neg (sl2Bracket ((sl2Space K).smul c b) a) :=
      hbr_skew a ((sl2Space K).smul c b)
    have h2 : sl2Bracket ((sl2Space K).smul c b) a = (sl2Space K).smul c (sl2Bracket b a) :=
      hbr_smulL c b a
    have h3 : (sl2Space K).neg ((sl2Space K).smul c (sl2Bracket b a)) =
        (sl2Space K).smul c ((sl2Space K).neg (sl2Bracket b a)) :=
      (v_smul_neg (sl2Space K) c (sl2Bracket b a)).symm
    rw [h1, h2, h3, ← hbr_skew a b]
  have hbas : ∀ i j : Fin 3,
      comm (sl2BasisExpr i K) (sl2BasisExpr j K) =
        (usl2Incl K).toFun (sl2Bracket (sl2BasisExpr i K) (sl2BasisExpr j K)) := by
    intro i j
    dsimp only [comm]
    rw [usl2Incl_basis i, usl2Incl_basis j]
    exact usl2_lie_gen i j
  let e0 : (sl2Space K).carrier := sl2E K
  let h0 : (sl2Space K).carrier := sl2H K
  let f0 : (sl2Space K).carrier := sl2F K
  have hde : ∀ z : (sl2Space K).carrier,
      z = (sl2Space K).add
            ((sl2Space K).add ((sl2Space K).smul (z 0) e0) ((sl2Space K).smul (z 1) h0))
            ((sl2Space K).smul (z 2) f0) := fun z => fin3_decomp z
  have hy_gen : ∀ i : Fin 3,
      let ei : (sl2Space K).carrier := sl2BasisExpr i K
      comm ei y = (usl2Incl K).toFun (sl2Bracket ei y) := by
    intro i
    dsimp only
    let ei : (sl2Space K).carrier := sl2BasisExpr i K
    have hy' : y = (sl2Space K).add
        ((sl2Space K).add ((sl2Space K).smul (y 0) e0) ((sl2Space K).smul (y 1) h0))
        ((sl2Space K).smul (y 2) f0) := hde y
    have hL : comm ei y = V.add (V.add (V.smul (y 0) (comm ei e0)) (V.smul (y 1) (comm ei h0)))
        (V.smul (y 2) (comm ei f0)) := by
      have h1 := congrArg (comm ei) hy'
      rw [hcomm_addR, hcomm_addR, hcomm_smulR, hcomm_smulR, hcomm_smulR] at h1
      exact h1
    have hR : (usl2Incl K).toFun (sl2Bracket ei y) =
        V.add (V.add (V.smul (y 0) ((usl2Incl K).toFun (sl2Bracket ei e0)))
                     (V.smul (y 1) ((usl2Incl K).toFun (sl2Bracket ei h0))))
              (V.smul (y 2) ((usl2Incl K).toFun (sl2Bracket ei f0))) := by
      let b0 : (sl2Space K).carrier := sl2Bracket ei e0
      let b1 : (sl2Space K).carrier := sl2Bracket ei h0
      let b2 : (sl2Space K).carrier := sl2Bracket ei f0
      have hbr : (sl2Bracket ei y : (sl2Space K).carrier) =
          (sl2Space K).add ((sl2Space K).add ((sl2Space K).smul (y 0) b0) ((sl2Space K).smul (y 1) b1))
                           ((sl2Space K).smul (y 2) b2) := by
        have h1 := congrArg (fun z => sl2Bracket ei z) hy'
        rw [hbr_addR, hbr_addR, hbr_smulR, hbr_smulR, hbr_smulR] at h1
        exact h1
      have h1 := congrArg (usl2Incl K).toFun hbr
      rw [(usl2Incl K).map_add, (usl2Incl K).map_add,
          (usl2Incl K).map_smul, (usl2Incl K).map_smul, (usl2Incl K).map_smul] at h1
      exact h1
    rw [hL, hR]
    have hb0 : comm ei e0 = (usl2Incl K).toFun (sl2Bracket ei e0) := hbas i 0
    have hb1 : comm ei h0 = (usl2Incl K).toFun (sl2Bracket ei h0) := hbas i 1
    have hb2 : comm ei f0 = (usl2Incl K).toFun (sl2Bracket ei f0) := hbas i 2
    rw [hb0, hb1, hb2]
  change comm x y = (usl2Incl K).toFun (sl2Bracket x y)
  have hx' : x = (sl2Space K).add
      ((sl2Space K).add ((sl2Space K).smul (x 0) e0) ((sl2Space K).smul (x 1) h0))
      ((sl2Space K).smul (x 2) f0) := hde x
  have hL : comm x y = V.add (V.add (V.smul (x 0) (comm e0 y)) (V.smul (x 1) (comm h0 y)))
      (V.smul (x 2) (comm f0 y)) := by
    have h1 := congrArg (fun z => comm z y) hx'
    rw [hcomm_addL, hcomm_addL, hcomm_smulL, hcomm_smulL, hcomm_smulL] at h1
    exact h1
  have hR : (usl2Incl K).toFun (sl2Bracket x y) =
      V.add (V.add (V.smul (x 0) ((usl2Incl K).toFun (sl2Bracket e0 y)))
                   (V.smul (x 1) ((usl2Incl K).toFun (sl2Bracket h0 y))))
            (V.smul (x 2) ((usl2Incl K).toFun (sl2Bracket f0 y))) := by
    let b0 : (sl2Space K).carrier := sl2Bracket e0 y
    let b1 : (sl2Space K).carrier := sl2Bracket h0 y
    let b2 : (sl2Space K).carrier := sl2Bracket f0 y
    have hbr : (sl2Bracket x y : (sl2Space K).carrier) =
        (sl2Space K).add ((sl2Space K).add ((sl2Space K).smul (x 0) b0) ((sl2Space K).smul (x 1) b1))
                         ((sl2Space K).smul (x 2) b2) := by
      have h1 := congrArg (fun z => sl2Bracket z y) hx'
      rw [hbr_addL, hbr_addL, hbr_smulL, hbr_smulL, hbr_smulL] at h1
      exact h1
    have h1 := congrArg (usl2Incl K).toFun hbr
    rw [(usl2Incl K).map_add, (usl2Incl K).map_add,
        (usl2Incl K).map_smul, (usl2Incl K).map_smul, (usl2Incl K).map_smul] at h1
    exact h1
  rw [hL, hR]
  have hx0 : comm e0 y = (usl2Incl K).toFun (sl2Bracket e0 y) := hy_gen 0
  have hx1 : comm h0 y = (usl2Incl K).toFun (sl2Bracket h0 y) := hy_gen 1
  have hx2 : comm f0 y = (usl2Incl K).toFun (sl2Bracket f0 y) := hy_gen 2
  rw [hx0, hx1, hx2]

private def evalUExpr {K : Type} [Field K] (B : AssocAlg K) (φ : LinMap (sl2Space K) B.V) :
    UExpr K → B.V.carrier
  | .zero => B.V.zero
  | .one => B.one
  | .gen i => φ.toFun (sl2BasisExpr i K)
  | .add a b => B.V.add (evalUExpr B φ a) (evalUExpr B φ b)
  | .neg a => B.V.neg (evalUExpr B φ a)
  | .smul c a => B.V.smul c (evalUExpr B φ a)
  | .mul a b => B.mul.toFun (evalUExpr B φ a) (evalUExpr B φ b)

private lemma evalUExpr_rel {K : Type} [Field K] (B : AssocAlg K) (φ : LinMap (sl2Space K) B.V)
    (hφ : ∀ x y, B.V.sub (B.mul.toFun (φ.toFun x) (φ.toFun y))
                         (B.mul.toFun (φ.toFun y) (φ.toFun x)) = φ.toFun (sl2Bracket x y)) :
    ∀ {a b : UExpr K}, URel a b → evalUExpr B φ a = evalUExpr B φ b := by
  intro a b h
  induction h with
  | add_assoc a b c => exact B.V.add_assoc _ _ _
  | add_comm a b => exact B.V.add_comm _ _
  | zero_add a => exact B.V.zero_add _
  | add_left_neg a => exact B.V.add_left_neg _
  | smul_add c a b => exact B.V.smul_add _ _ _
  | add_smul c d a => exact B.V.add_smul _ _ _
  | mul_smul c d a => exact B.V.mul_smul _ _ _
  | one_smul a => exact B.V.one_smul _
  | mul_assoc a b c => exact B.mul_assoc _ _ _
  | one_mul a => exact B.one_mul _
  | mul_one a => exact B.mul_one _
  | mul_add a b c => exact B.mul.map_add_right _ _ _
  | add_mul a b c => exact B.mul.map_add_left _ _ _
  | mul_smul_left c a b => exact B.mul.map_smul_left _ _ _
  | mul_smul_right c a b => exact B.mul.map_smul_right _ _ _
  | lie i j =>
    have hdiag : ∀ x : Fin 3 → K, sl2Bracket x x = (sl2Space K).zero := by
      intro x; funext m; revert m; refine fin3_all ?_ ?_ ?_
      · rw [sl2Bracket_0, mul_comm (x 0) (x 1), k_sub_self, mul_zero]; rfl
      · rw [sl2Bracket_1, mul_comm (x 2) (x 0), k_sub_self]; rfl
      · rw [sl2Bracket_2, mul_comm (x 1) (x 2), k_sub_self, mul_zero]; rfl
    have hFE : sl2Bracket (sl2F K) (sl2E K) = (sl2Space K).neg (sl2H K) := by
      funext m; revert m; refine fin3_all ?_ ?_ ?_ <;> simp [sl2Bracket, sl2F, sl2E, sl2H, sl2Space]
    have hFH : sl2Bracket (sl2F K) (sl2H K) = (sl2Space K).smul ((2 : Nat) : K) (sl2F K) := by
      funext m; revert m; refine fin3_all ?_ ?_ ?_ <;> simp [sl2Bracket, sl2F, sl2H, sl2Space, k_sub_zero]
    change B.V.sub (B.mul.toFun (φ.toFun (sl2BasisExpr i K)) (φ.toFun (sl2BasisExpr j K)))
                   (B.mul.toFun (φ.toFun (sl2BasisExpr j K)) (φ.toFun (sl2BasisExpr i K))) =
      evalUExpr B φ (sl2BracketExpr i j)
    rw [hφ (sl2BasisExpr i K) (sl2BasisExpr j K)]
    revert i j; refine fin3_all ?_ ?_ ?_
    · refine fin3_all ?_ ?_ ?_
      · change φ.toFun (sl2Bracket (sl2E K) (sl2E K)) = B.V.zero
        rw [hdiag, linMap_map_zero]
      · change φ.toFun (sl2Bracket (sl2E K) (sl2H K)) = B.V.smul (-((2 : Nat) : K)) (φ.toFun (sl2E K))
        rw [sl2Bracket_EH]; exact φ.map_smul _ _
      · change φ.toFun (sl2Bracket (sl2E K) (sl2F K)) = φ.toFun (sl2H K)
        rw [sl2Bracket_EF]
    · refine fin3_all ?_ ?_ ?_
      · change φ.toFun (sl2Bracket (sl2H K) (sl2E K)) = B.V.smul ((2 : Nat) : K) (φ.toFun (sl2E K))
        rw [sl2Bracket_HE]; exact φ.map_smul _ _
      · change φ.toFun (sl2Bracket (sl2H K) (sl2H K)) = B.V.zero
        rw [hdiag, linMap_map_zero]
      · change φ.toFun (sl2Bracket (sl2H K) (sl2F K)) = B.V.smul (-((2 : Nat) : K)) (φ.toFun (sl2F K))
        rw [sl2Bracket_HF]; exact φ.map_smul _ _
    · refine fin3_all ?_ ?_ ?_
      · change φ.toFun (sl2Bracket (sl2F K) (sl2E K)) = B.V.neg (φ.toFun (sl2H K))
        rw [hFE]; exact linMap_map_neg φ (sl2H K)
      · change φ.toFun (sl2Bracket (sl2F K) (sl2H K)) = B.V.smul ((2 : Nat) : K) (φ.toFun (sl2F K))
        rw [hFH]; exact φ.map_smul _ _
      · change φ.toFun (sl2Bracket (sl2F K) (sl2F K)) = B.V.zero
        rw [hdiag, linMap_map_zero]
  | add_congr_l _ ih => dsimp only [evalUExpr]; rw [ih]
  | add_congr_r _ ih => dsimp only [evalUExpr]; rw [ih]
  | neg_congr _ ih => dsimp only [evalUExpr]; rw [ih]
  | smul_congr _ _ ih => dsimp only [evalUExpr]; rw [ih]
  | mul_congr_l _ ih => dsimp only [evalUExpr]; rw [ih]
  | mul_congr_r _ ih => dsimp only [evalUExpr]; rw [ih]

private def usl2Lift {K : Type} [Field K] (B : AssocAlg K) (φ : LinMap (sl2Space K) B.V)
    (hφ : ∀ x y, B.V.sub (B.mul.toFun (φ.toFun x) (φ.toFun y))
                         (B.mul.toFun (φ.toFun y) (φ.toFun x)) = φ.toFun (sl2Bracket x y)) :
    LinMap (usl2Space K) B.V where
  toFun := Quot.lift (evalUExpr B φ) (fun _ _ h => evalUExpr_rel B φ hφ h)
  map_add := fun a b => Quot.inductionOn a fun _ => Quot.inductionOn b fun _ => rfl
  map_smul := fun _ a => Quot.inductionOn a fun _ => rfl

private lemma usl2Lift_one {K : Type} [Field K] (B : AssocAlg K) (φ : LinMap (sl2Space K) B.V)
    (hφ : ∀ x y, B.V.sub (B.mul.toFun (φ.toFun x) (φ.toFun y))
                         (B.mul.toFun (φ.toFun y) (φ.toFun x)) = φ.toFun (sl2Bracket x y)) :
    (usl2Lift B φ hφ).toFun (Quot.mk (URel (K := K)) .one) = B.one := rfl

private lemma usl2Lift_mul {K : Type} [Field K] (B : AssocAlg K) (φ : LinMap (sl2Space K) B.V)
    (hφ : ∀ x y, B.V.sub (B.mul.toFun (φ.toFun x) (φ.toFun y))
                         (B.mul.toFun (φ.toFun y) (φ.toFun x)) = φ.toFun (sl2Bracket x y))
    (a b : (usl2Space K).carrier) :
    (usl2Lift B φ hφ).toFun ((usl2Mul K).toFun a b) =
      B.mul.toFun ((usl2Lift B φ hφ).toFun a) ((usl2Lift B φ hφ).toFun b) :=
  Quot.inductionOn a fun _ => Quot.inductionOn b fun _ => rfl

private lemma usl2Lift_incl {K : Type} [Field K] (B : AssocAlg K) (φ : LinMap (sl2Space K) B.V)
    (hφ : ∀ x y, B.V.sub (B.mul.toFun (φ.toFun x) (φ.toFun y))
                         (B.mul.toFun (φ.toFun y) (φ.toFun x)) = φ.toFun (sl2Bracket x y))
    (x : (sl2Space K).carrier) :
    (usl2Lift B φ hφ).toFun ((usl2Incl K).toFun x) = φ.toFun x := by
  let e0 : (sl2Space K).carrier := sl2E K
  let h0 : (sl2Space K).carrier := sl2H K
  let f0 : (sl2Space K).carrier := sl2F K
  have hde : x = (sl2Space K).add
      ((sl2Space K).add ((sl2Space K).smul (x 0) e0) ((sl2Space K).smul (x 1) h0))
      ((sl2Space K).smul (x 2) f0) := fin3_decomp x
  have hφx := congrArg φ.toFun hde
  rw [φ.map_add, φ.map_add, φ.map_smul, φ.map_smul, φ.map_smul] at hφx
  rw [hφx]
  let V := usl2Space K
  let g0 : V.carrier := Quot.mk (URel (K := K)) (.gen 0)
  let g1 : V.carrier := Quot.mk (URel (K := K)) (.gen 1)
  let g2 : V.carrier := Quot.mk (URel (K := K)) (.gen 2)
  change (usl2Lift B φ hφ).toFun (V.add (V.add (V.smul (x 0) g0) (V.smul (x 1) g1)) (V.smul (x 2) g2)) = _
  rw [(usl2Lift B φ hφ).map_add, (usl2Lift B φ hφ).map_add,
      (usl2Lift B φ hφ).map_smul, (usl2Lift B φ hφ).map_smul, (usl2Lift B φ hφ).map_smul]
  rfl

private def tensorSquareAlg {K : Type} [Field K] (A : AssocAlg K) : AssocAlg K where
  V := tensorSpace A.V A.V
  one := tPure A.one A.one
  mul := tensorMul A.mul
  mul_assoc := fun x y z => by
    let M := tensorMul A.mul
    have hstep : ∀ a b, M.toFun (M.toFun a b) z = M.toFun a (M.toFun b z) := by
      intro a
      refine tensor_ind (P := fun a => ∀ b, M.toFun (M.toFun a b) z = M.toFun a (M.toFun b z))
        ?_ ?_ ?_ ?_ ?_ a
      · intro a₁ a₂ b
        refine tensor_ind (P := fun b => M.toFun (M.toFun (tPure a₁ a₂) b) z = M.toFun (tPure a₁ a₂) (M.toFun b z))
          ?_ ?_ ?_ ?_ ?_ b
        · intro b₁ b₂
          refine tensor_ind (P := fun z => M.toFun (M.toFun (tPure a₁ a₂) (tPure b₁ b₂)) z =
              M.toFun (tPure a₁ a₂) (M.toFun (tPure b₁ b₂) z))
            ?_ ?_ ?_ ?_ ?_ z
          · intro c₁ c₂
            simp only [M, tensorMul_pure, A.mul_assoc]
          · simp only [bilin_zero_right]
          · intro p q ihp ihq; simp only [BilinMap.map_add_right, ihp, ihq]
          · intro p ih; simp only [bilin_neg_right, ih]
          · intro c p ih; simp only [BilinMap.map_smul_right, ih]
        · simp only [bilin_zero_right, bilin_zero_left]
        · intro p q ihp ihq; simp only [BilinMap.map_add_right, BilinMap.map_add_left, ihp, ihq]
        · intro p ih; simp only [bilin_neg_right, bilin_neg_left, ih]
        · intro c p ih; simp only [BilinMap.map_smul_right, BilinMap.map_smul_left, ih]
      · intro b; simp only [bilin_zero_left]
      · intro p q ihp ihq b; simp only [BilinMap.map_add_left, ihp, ihq]
      · intro p ih b; simp only [bilin_neg_left, ih]
      · intro c p ih b; simp only [BilinMap.map_smul_left, ih]
    exact hstep x y
  one_mul := fun x => by
    refine tensor_ind (P := fun x => (tensorMul A.mul).toFun (tPure A.one A.one) x = x)
      ?_ ?_ ?_ ?_ ?_ x
    · intro a b; rw [tensorMul_pure, A.one_mul, A.one_mul]
    · exact bilin_zero_right _ _
    · intro p q ihp ihq; rw [(tensorMul A.mul).map_add_right, ihp, ihq]
    · intro p ih; rw [bilin_neg_right, ih]
    · intro c p ih; rw [(tensorMul A.mul).map_smul_right, ih]
  mul_one := fun x => by
    refine tensor_ind (P := fun x => (tensorMul A.mul).toFun x (tPure A.one A.one) = x)
      ?_ ?_ ?_ ?_ ?_ x
    · intro a b; rw [tensorMul_pure, A.mul_one, A.mul_one]
    · exact bilin_zero_left _ _
    · intro p q ihp ihq; rw [(tensorMul A.mul).map_add_left, ihp, ihq]
    · intro p ih; rw [bilin_neg_left, ih]
    · intro c p ih; rw [(tensorMul A.mul).map_smul_left, ih]

private def usl2PrimIncl (K : Type) [Field K] :
    LinMap (sl2Space K) (tensorSpace (usl2Space K) (usl2Space K)) where
  toFun := fun x =>
    let oneU : (usl2Space K).carrier := Quot.mk (URel (K := K)) .one
    (tensorSpace (usl2Space K) (usl2Space K)).add
      (tPure ((usl2Incl K).toFun x) oneU)
      (tPure oneU ((usl2Incl K).toFun x))
  map_add := fun x y => by
    let S := tensorSpace (usl2Space K) (usl2Space K)
    let oneU : (usl2Space K).carrier := Quot.mk (URel (K := K)) .one
    change S.add (tPure ((usl2Incl K).toFun ((sl2Space K).add x y)) oneU)
                 (tPure oneU ((usl2Incl K).toFun ((sl2Space K).add x y))) = _
    rw [(usl2Incl K).map_add, tPure_add_left, tPure_add_right, v_add_four S]
  map_smul := fun c x => by
    let S := tensorSpace (usl2Space K) (usl2Space K)
    let oneU : (usl2Space K).carrier := Quot.mk (URel (K := K)) .one
    change S.add (tPure ((usl2Incl K).toFun ((sl2Space K).smul c x)) oneU)
                 (tPure oneU ((usl2Incl K).toFun ((sl2Space K).smul c x))) = _
    rw [(usl2Incl K).map_smul, tPure_smul_left, tPure_smul_right, S.smul_add]

private lemma usl2PrimIncl_lie {K : Type} [Field K] (x y : (sl2Space K).carrier) :
    (tensorSpace (usl2Space K) (usl2Space K)).sub
      ((tensorMul (usl2Mul K)).toFun ((usl2PrimIncl K).toFun x) ((usl2PrimIncl K).toFun y))
      ((tensorMul (usl2Mul K)).toFun ((usl2PrimIncl K).toFun y) ((usl2PrimIncl K).toFun x)) =
      (usl2PrimIncl K).toFun (sl2Bracket x y) := by
  let U := usl2Alg K
  let S := tensorSpace U.V U.V
  let M := tensorMul U.mul
  let ix : U.V.carrier := (usl2Incl K).toFun x
  let iy : U.V.carrier := (usl2Incl K).toFun y
  have h1 : M.toFun ((usl2PrimIncl K).toFun x) ((usl2PrimIncl K).toFun y) =
      S.add (S.add (tPure (U.mul.toFun ix iy) U.one) (tPure ix iy))
            (S.add (tPure iy ix) (tPure U.one (U.mul.toFun ix iy))) := by
    change M.toFun (S.add (tPure ix U.one) (tPure U.one ix))
                   (S.add (tPure iy U.one) (tPure U.one iy)) = _
    rw [M.map_add_left, M.map_add_right, M.map_add_right,
        tensorMul_pure, tensorMul_pure, tensorMul_pure, tensorMul_pure,
        U.one_mul, U.one_mul, U.mul_one]
  have h2 : M.toFun ((usl2PrimIncl K).toFun y) ((usl2PrimIncl K).toFun x) =
      S.add (S.add (tPure (U.mul.toFun iy ix) U.one) (tPure iy ix))
            (S.add (tPure ix iy) (tPure U.one (U.mul.toFun iy ix))) := by
    change M.toFun (S.add (tPure iy U.one) (tPure U.one iy))
                   (S.add (tPure ix U.one) (tPure U.one ix)) = _
    rw [M.map_add_left, M.map_add_right, M.map_add_right,
        tensorMul_pure, tensorMul_pure, tensorMul_pure, tensorMul_pure,
        U.one_mul, U.one_mul, U.mul_one]
  change S.sub (M.toFun ((usl2PrimIncl K).toFun x) ((usl2PrimIncl K).toFun y))
               (M.toFun ((usl2PrimIncl K).toFun y) ((usl2PrimIncl K).toFun x)) =
      S.add (tPure ((usl2Incl K).toFun (sl2Bracket x y)) U.one)
            (tPure U.one ((usl2Incl K).toFun (sl2Bracket x y)))
  rw [h1, h2, ← usl2_lie x y]
  change S.sub _ _ = S.add (tPure (U.V.sub (U.mul.toFun ix iy) (U.mul.toFun iy ix)) U.one)
                           (tPure U.one (U.V.sub (U.mul.toFun ix iy) (U.mul.toFun iy ix)))
  change S.add (S.add (S.add (tPure (U.mul.toFun ix iy) U.one) (tPure ix iy))
                      (S.add (tPure iy ix) (tPure U.one (U.mul.toFun ix iy))))
               (S.neg (S.add (S.add (tPure (U.mul.toFun iy ix) U.one) (tPure iy ix))
                             (S.add (tPure ix iy) (tPure U.one (U.mul.toFun iy ix))))) =
    S.add (tPure (U.V.add (U.mul.toFun ix iy) (U.V.neg (U.mul.toFun iy ix))) U.one)
          (tPure U.one (U.V.add (U.mul.toFun ix iy) (U.V.neg (U.mul.toFun iy ix))))
  rw [tPure_add_left, tPure_add_right, tPure_neg_left, tPure_neg_right,
      v_neg_add S, v_neg_add S, v_neg_add S]
  generalize tPure (U.mul.toFun ix iy) U.one = a1
  generalize tPure (U.mul.toFun iy ix) U.one = b1
  generalize tPure ix iy = c1
  generalize tPure iy ix = c2
  generalize tPure U.one (U.mul.toFun ix iy) = a2
  generalize tPure U.one (U.mul.toFun iy ix) = b2
  rw [v_add_four S (S.add a1 c1) (S.add c2 a2) (S.add (S.neg b1) (S.neg c2)) (S.add (S.neg c1) (S.neg b2)),
      v_add_four S a1 c1 (S.neg b1) (S.neg c2),
      v_add_four S c2 a2 (S.neg c1) (S.neg b2),
      S.add_comm (S.add c2 (S.neg c1)) (S.add a2 (S.neg b2)),
      v_add_four S (S.add a1 (S.neg b1)) (S.add c1 (S.neg c2)) (S.add a2 (S.neg b2)) (S.add c2 (S.neg c1)),
      v_add_four S c1 (S.neg c2) c2 (S.neg c1),
      S.add_comm (S.neg c2) (S.neg c1),
      v_add_four S c1 c2 (S.neg c1) (S.neg c2),
      v_add_right_neg, v_add_right_neg, S.zero_add, v_add_zero]

private def usl2Comul (K : Type) [Field K] :
    LinMap (usl2Space K) (tensorSpace (usl2Space K) (usl2Space K)) :=
  usl2Lift (tensorSquareAlg (usl2Alg K)) (usl2PrimIncl K) usl2PrimIncl_lie

private def usl2Bialgebra (K : Type) [Field K] : Bialgebra K where
  V := usl2Space K
  one := Quot.mk (URel (K := K)) .one
  mul := usl2Mul K
  comul := usl2Comul K
  mul_assoc := (usl2Alg K).mul_assoc
  one_mul := (usl2Alg K).one_mul
  mul_one := (usl2Alg K).mul_one
  coassoc := fun a => by
    let V := usl2Space K
    let mU := usl2Mul K
    let Δ := usl2Comul K
    let T3 := tensorSpace V (tensorSpace V V)
    let M3 := tensorMul3 mU
    have hΔ_mul : ∀ x y, Δ.toFun (mU.toFun x y) =
        (tensorMul mU).toFun (Δ.toFun x) (Δ.toFun y) :=
      fun x y => usl2Lift_mul (tensorSquareAlg (usl2Alg K)) (usl2PrimIncl K) usl2PrimIncl_lie x y
    have hL_mul : ∀ x y,
        (tensorMap (LinMap.id V) Δ).toFun (Δ.toFun (mU.toFun x y)) =
          M3.toFun ((tensorMap (LinMap.id V) Δ).toFun (Δ.toFun x))
                   ((tensorMap (LinMap.id V) Δ).toFun (Δ.toFun y)) := by
      intro x y
      rw [hΔ_mul]
      have htm : ∀ p q,
          (tensorMap (LinMap.id V) Δ).toFun ((tensorMul mU).toFun p q) =
            M3.toFun ((tensorMap (LinMap.id V) Δ).toFun p)
                     ((tensorMap (LinMap.id V) Δ).toFun q) := by
        intro p
        refine tensor_ind (P := fun p => ∀ q,
            (tensorMap (LinMap.id V) Δ).toFun ((tensorMul mU).toFun p q) =
              M3.toFun ((tensorMap (LinMap.id V) Δ).toFun p)
                       ((tensorMap (LinMap.id V) Δ).toFun q))
          ?_ ?_ ?_ ?_ ?_ p
        · intro a₁ a₂ q
          refine tensor_ind (P := fun q =>
              (tensorMap (LinMap.id V) Δ).toFun ((tensorMul mU).toFun (tPure a₁ a₂) q) =
                M3.toFun ((tensorMap (LinMap.id V) Δ).toFun (tPure a₁ a₂))
                         ((tensorMap (LinMap.id V) Δ).toFun q))
            ?_ ?_ ?_ ?_ ?_ q
          · intro b₁ b₂
            rw [tensorMul_pure, tensorMap_pure, tensorMap_pure, tensorMap_pure]
            simp only [LinMap.id]
            rw [hΔ_mul]
            rfl
          · rw [bilin_zero_right, linMap_map_zero, bilin_zero_right]
          · intro u v ihu ihv; rw [(tensorMul mU).map_add_right, (tensorMap _ _).map_add,
              (tensorMap _ _).map_add, M3.map_add_right, ihu, ihv]
          · intro u ih; rw [bilin_neg_right, linMap_map_neg, linMap_map_neg, bilin_neg_right, ih]
          · intro c u ih; rw [(tensorMul mU).map_smul_right, (tensorMap _ _).map_smul,
              (tensorMap _ _).map_smul, M3.map_smul_right, ih]
        · intro q; rw [bilin_zero_left, linMap_map_zero, bilin_zero_left]
        · intro u v ihu ihv q; rw [(tensorMul mU).map_add_left, (tensorMap _ _).map_add,
            (tensorMap _ _).map_add, M3.map_add_left, ihu, ihv]
        · intro u ih q; rw [bilin_neg_left, linMap_map_neg, linMap_map_neg, bilin_neg_left, ih]
        · intro c u ih q; rw [(tensorMul mU).map_smul_left, (tensorMap _ _).map_smul,
            (tensorMap _ _).map_smul, M3.map_smul_left, ih]
      exact htm (Δ.toFun x) (Δ.toFun y)
    have hR_mul : ∀ x y,
        (tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun (Δ.toFun (mU.toFun x y))) =
          M3.toFun ((tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun (Δ.toFun x)))
                   ((tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun (Δ.toFun y))) := by
      intro x y
      rw [hΔ_mul]
      have htm : ∀ p q,
          (tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun ((tensorMul mU).toFun p q)) =
            M3.toFun ((tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun p))
                     ((tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun q)) := by
        intro p
        refine tensor_ind (P := fun p => ∀ q,
            (tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun ((tensorMul mU).toFun p q)) =
              M3.toFun ((tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun p))
                       ((tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun q)))
          ?_ ?_ ?_ ?_ ?_ p
        · intro a₁ a₂ q
          refine tensor_ind (P := fun q =>
              (tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun ((tensorMul mU).toFun (tPure a₁ a₂) q)) =
                M3.toFun ((tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun (tPure a₁ a₂)))
                         ((tensorAssoc V V V).toFun ((tensorMap Δ (LinMap.id V)).toFun q)))
            ?_ ?_ ?_ ?_ ?_ q
          · intro b₁ b₂
            rw [tensorMul_pure, tensorMap_pure, tensorMap_pure, tensorMap_pure]
            simp only [LinMap.id]
            rw [hΔ_mul]
            have hass : ∀ r s,
                (tensorAssoc V V V).toFun (tPure ((tensorMul mU).toFun r s) (mU.toFun a₂ b₂)) =
                  M3.toFun ((tensorAssoc V V V).toFun (tPure r a₂))
                           ((tensorAssoc V V V).toFun (tPure s b₂)) := by
              intro r
              refine tensor_ind (P := fun r => ∀ s,
                  (tensorAssoc V V V).toFun (tPure ((tensorMul mU).toFun r s) (mU.toFun a₂ b₂)) =
                    M3.toFun ((tensorAssoc V V V).toFun (tPure r a₂))
                             ((tensorAssoc V V V).toFun (tPure s b₂)))
                ?_ ?_ ?_ ?_ ?_ r
              · intro r₁ r₂ s
                refine tensor_ind (P := fun s =>
                    (tensorAssoc V V V).toFun (tPure ((tensorMul mU).toFun (tPure r₁ r₂) s) (mU.toFun a₂ b₂)) =
                      M3.toFun ((tensorAssoc V V V).toFun (tPure (tPure r₁ r₂) a₂))
                               ((tensorAssoc V V V).toFun (tPure s b₂)))
                  ?_ ?_ ?_ ?_ ?_ s
                · intro s₁ s₂
                  rw [tensorMul_pure, tensorAssoc_pure, tensorAssoc_pure, tensorAssoc_pure]
                  change tPure (mU.toFun r₁ s₁) (tPure (mU.toFun r₂ s₂) (mU.toFun a₂ b₂)) =
                    tPure (mU.toFun r₁ s₁) ((tensorMul mU).toFun (tPure r₂ a₂) (tPure s₂ b₂))
                  rw [tensorMul_pure]
                · rw [bilin_zero_right, tPure_zero_left, tPure_zero_left, linMap_map_zero, bilin_zero_right]
                · intro u v ihu ihv; rw [(tensorMul mU).map_add_right, tPure_add_left, tPure_add_left,
                    (tensorAssoc _ _ _).map_add, (tensorAssoc _ _ _).map_add, M3.map_add_right, ihu, ihv]
                · intro u ih; rw [bilin_neg_right, tPure_neg_left, tPure_neg_left,
                    linMap_map_neg, linMap_map_neg, bilin_neg_right, ih]
                · intro c u ih; rw [(tensorMul mU).map_smul_right, tPure_smul_left, tPure_smul_left,
                    (tensorAssoc _ _ _).map_smul, (tensorAssoc _ _ _).map_smul, M3.map_smul_right, ih]
              · intro s; rw [bilin_zero_left, tPure_zero_left, tPure_zero_left, linMap_map_zero, bilin_zero_left]
              · intro u v ihu ihv s; rw [(tensorMul mU).map_add_left, tPure_add_left, tPure_add_left,
                  (tensorAssoc _ _ _).map_add, (tensorAssoc _ _ _).map_add, M3.map_add_left, ihu, ihv]
              · intro u ih s; rw [bilin_neg_left, tPure_neg_left, tPure_neg_left,
                  linMap_map_neg, linMap_map_neg, bilin_neg_left, ih]
              · intro c u ih s; rw [(tensorMul mU).map_smul_left, tPure_smul_left, tPure_smul_left,
                  (tensorAssoc _ _ _).map_smul, (tensorAssoc _ _ _).map_smul, M3.map_smul_left, ih]
            exact hass (Δ.toFun a₁) (Δ.toFun b₁)
          · rw [bilin_zero_right, linMap_map_zero, linMap_map_zero, bilin_zero_right]
          · intro u v ihu ihv; rw [(tensorMul mU).map_add_right, (tensorMap _ _).map_add,
              (tensorAssoc _ _ _).map_add, (tensorMap _ _).map_add, (tensorAssoc _ _ _).map_add,
              M3.map_add_right, ihu, ihv]
          · intro u ih; rw [bilin_neg_right, linMap_map_neg, linMap_map_neg, linMap_map_neg, linMap_map_neg, bilin_neg_right, ih]
          · intro c u ih; rw [(tensorMul mU).map_smul_right, (tensorMap _ _).map_smul,
              (tensorAssoc _ _ _).map_smul, (tensorMap _ _).map_smul, (tensorAssoc _ _ _).map_smul,
              M3.map_smul_right, ih]
        · intro q; rw [bilin_zero_left, linMap_map_zero, linMap_map_zero, bilin_zero_left]
        · intro u v ihu ihv q; rw [(tensorMul mU).map_add_left, (tensorMap _ _).map_add,
            (tensorAssoc _ _ _).map_add, (tensorMap _ _).map_add, (tensorAssoc _ _ _).map_add,
            M3.map_add_left, ihu, ihv]
        · intro u ih q; rw [bilin_neg_left, linMap_map_neg, linMap_map_neg, linMap_map_neg, linMap_map_neg, bilin_neg_left, ih]
        · intro c u ih q; rw [(tensorMul mU).map_smul_left, (tensorMap _ _).map_smul,
            (tensorAssoc _ _ _).map_smul, (tensorMap _ _).map_smul, (tensorAssoc _ _ _).map_smul,
            M3.map_smul_left, ih]
      exact htm (Δ.toFun x) (Δ.toFun y)
    let q : UExpr K → (usl2Space K).carrier := Quot.mk URel
    let oneU : (usl2Space K).carrier := q .one
    refine Quot.inductionOn a fun e => ?_
    change (tensorAssoc (usl2Space K) (usl2Space K) (usl2Space K)).toFun
        ((tensorMap Δ (LinMap.id (usl2Space K))).toFun (Δ.toFun (q e))) =
      (tensorMap (LinMap.id (usl2Space K)) Δ).toFun (Δ.toFun (q e))
    induction e with
    | zero =>
      change (tensorAssoc (usl2Space K) (usl2Space K) (usl2Space K)).toFun
          ((tensorMap Δ (LinMap.id (usl2Space K))).toFun (Δ.toFun (usl2Space K).zero)) =
        (tensorMap (LinMap.id (usl2Space K)) Δ).toFun (Δ.toFun (usl2Space K).zero)
      simp only [linMap_map_zero]
    | one =>
      change (tensorAssoc (usl2Space K) (usl2Space K) (usl2Space K)).toFun
          ((tensorMap Δ (LinMap.id (usl2Space K))).toFun (tPure oneU oneU)) =
        (tensorMap (LinMap.id (usl2Space K)) Δ).toFun (tPure oneU oneU)
      rw [tensorMap_pure, tensorMap_pure]
      change (tensorAssoc (usl2Space K) (usl2Space K) (usl2Space K)).toFun (tPure (tPure oneU oneU) oneU) =
        tPure oneU (tPure oneU oneU)
      rw [tensorAssoc_pure]
    | gen i =>
      have hgen : Δ.toFun (q (.gen i)) =
          (tensorSpace (usl2Space K) (usl2Space K)).add (tPure (q (.gen i)) oneU)
                                                       (tPure oneU (q (.gen i))) := by
        change (usl2PrimIncl K).toFun (sl2BasisExpr i K) = _
        dsimp only [usl2PrimIncl]
        rw [usl2Incl_basis i]
      rw [hgen, (tensorMap (LinMap.id (usl2Space K)) Δ).map_add,
          (tensorMap Δ (LinMap.id (usl2Space K))).map_add,
          (tensorAssoc (usl2Space K) (usl2Space K) (usl2Space K)).map_add,
          tensorMap_pure, tensorMap_pure, tensorMap_pure, tensorMap_pure]
      simp only [LinMap.id]
      have h1 : Δ.toFun oneU = tPure oneU oneU := rfl
      rw [h1, hgen, tPure_add_right, tPure_add_left,
          (tensorAssoc (usl2Space K) (usl2Space K) (usl2Space K)).map_add,
          tensorAssoc_pure, tensorAssoc_pure, tensorAssoc_pure, T3.add_assoc]
    | add x y ihx ihy =>
      change (tensorAssoc (usl2Space K) (usl2Space K) (usl2Space K)).toFun
          ((tensorMap Δ (LinMap.id (usl2Space K))).toFun (Δ.toFun ((usl2Space K).add (q x) (q y)))) =
        (tensorMap (LinMap.id (usl2Space K)) Δ).toFun (Δ.toFun ((usl2Space K).add (q x) (q y)))
      rw [Δ.map_add, (tensorMap _ _).map_add, (tensorMap _ _).map_add, (tensorAssoc _ _ _).map_add, ihx, ihy]
    | neg x ihx =>
      change (tensorAssoc (usl2Space K) (usl2Space K) (usl2Space K)).toFun
          ((tensorMap Δ (LinMap.id (usl2Space K))).toFun (Δ.toFun ((usl2Space K).neg (q x)))) =
        (tensorMap (LinMap.id (usl2Space K)) Δ).toFun (Δ.toFun ((usl2Space K).neg (q x)))
      rw [linMap_map_neg, linMap_map_neg, linMap_map_neg, linMap_map_neg, ihx]
    | smul c x ihx =>
      change (tensorAssoc (usl2Space K) (usl2Space K) (usl2Space K)).toFun
          ((tensorMap Δ (LinMap.id (usl2Space K))).toFun (Δ.toFun ((usl2Space K).smul c (q x)))) =
        (tensorMap (LinMap.id (usl2Space K)) Δ).toFun (Δ.toFun ((usl2Space K).smul c (q x)))
      rw [Δ.map_smul, (tensorMap _ _).map_smul, (tensorMap _ _).map_smul, (tensorAssoc _ _ _).map_smul, ihx]
    | mul x y ihx ihy =>
      change (tensorAssoc (usl2Space K) (usl2Space K) (usl2Space K)).toFun
          ((tensorMap Δ (LinMap.id (usl2Space K))).toFun (Δ.toFun ((usl2Mul K).toFun (q x) (q y)))) =
        (tensorMap (LinMap.id (usl2Space K)) Δ).toFun (Δ.toFun ((usl2Mul K).toFun (q x) (q y)))
      rw [hR_mul, hL_mul, ihx, ihy]
  comul_one := rfl
  comul_mul := fun a b => usl2Lift_mul _ _ _ a b

private lemma usl2Bialgebra_universal (K : Type) [Field K] :
    IsUniversalEnvelopingSl2 (usl2Bialgebra K) (usl2Incl K) := by
  let U := usl2Bialgebra K
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    have hsw_mul : ∀ p q,
        (tensorSwap U.V U.V).toFun ((tensorMul U.mul).toFun p q) =
          (tensorMul U.mul).toFun ((tensorSwap U.V U.V).toFun p) ((tensorSwap U.V U.V).toFun q) := by
      intro p
      refine tensor_ind (P := fun p => ∀ q,
          (tensorSwap U.V U.V).toFun ((tensorMul U.mul).toFun p q) =
            (tensorMul U.mul).toFun ((tensorSwap U.V U.V).toFun p) ((tensorSwap U.V U.V).toFun q))
        ?_ ?_ ?_ ?_ ?_ p
      · intro a₁ a₂ q
        refine tensor_ind (P := fun q =>
            (tensorSwap U.V U.V).toFun ((tensorMul U.mul).toFun (tPure a₁ a₂) q) =
              (tensorMul U.mul).toFun ((tensorSwap U.V U.V).toFun (tPure a₁ a₂)) ((tensorSwap U.V U.V).toFun q))
          ?_ ?_ ?_ ?_ ?_ q
        · intro b₁ b₂
          rw [tensorMul_pure, tensorSwap_pure, tensorSwap_pure, tensorSwap_pure, tensorMul_pure]
        · rw [bilin_zero_right, linMap_map_zero, bilin_zero_right]
        · intro u v ihu ihv; rw [(tensorMul U.mul).map_add_right, (tensorSwap _ _).map_add,
            (tensorSwap _ _).map_add, (tensorMul U.mul).map_add_right, ihu, ihv]
        · intro u ih; rw [bilin_neg_right, linMap_map_neg, linMap_map_neg, bilin_neg_right, ih]
        · intro c u ih; rw [(tensorMul U.mul).map_smul_right, (tensorSwap _ _).map_smul,
            (tensorSwap _ _).map_smul, (tensorMul U.mul).map_smul_right, ih]
      · intro q; rw [bilin_zero_left, linMap_map_zero, bilin_zero_left]
      · intro u v ihu ihv q; rw [(tensorMul U.mul).map_add_left, (tensorSwap _ _).map_add,
          (tensorSwap _ _).map_add, (tensorMul U.mul).map_add_left, ihu, ihv]
      · intro u ih q; rw [bilin_neg_left, linMap_map_neg, linMap_map_neg, bilin_neg_left, ih]
      · intro c u ih q; rw [(tensorMul U.mul).map_smul_left, (tensorSwap _ _).map_smul,
          (tensorSwap _ _).map_smul, (tensorMul U.mul).map_smul_left, ih]
    let q : UExpr K → U.V.carrier := Quot.mk URel
    refine Quot.inductionOn a fun e => ?_
    change (tensorSwap U.V U.V).toFun (U.comul.toFun (q e)) = U.comul.toFun (q e)
    induction e with
    | zero =>
      change (tensorSwap U.V U.V).toFun (U.comul.toFun U.V.zero) = U.comul.toFun U.V.zero
      simp only [linMap_map_zero]
    | one =>
      change (tensorSwap U.V U.V).toFun (tPure U.one U.one) = tPure U.one U.one
      exact tensorSwap_pure U.V U.V U.one U.one
    | gen i =>
      have hgen : U.comul.toFun (q (.gen i)) =
          (tensorSpace U.V U.V).add (tPure (q (.gen i)) U.one)
                                    (tPure U.one (q (.gen i))) := by
        change (usl2PrimIncl K).toFun (sl2BasisExpr i K) = _
        dsimp only [usl2PrimIncl]; rw [usl2Incl_basis i]; rfl
      rw [hgen, (tensorSwap U.V U.V).map_add, tensorSwap_pure, tensorSwap_pure,
          (tensorSpace U.V U.V).add_comm]
    | add x y ihx ihy =>
      change (tensorSwap U.V U.V).toFun (U.comul.toFun (U.V.add (q x) (q y))) =
        U.comul.toFun (U.V.add (q x) (q y))
      rw [U.comul.map_add, (tensorSwap U.V U.V).map_add, ihx, ihy]
    | neg x ihx =>
      change (tensorSwap U.V U.V).toFun (U.comul.toFun (U.V.neg (q x))) =
        U.comul.toFun (U.V.neg (q x))
      rw [linMap_map_neg, linMap_map_neg, ihx]
    | smul c x ihx =>
      change (tensorSwap U.V U.V).toFun (U.comul.toFun (U.V.smul c (q x))) =
        U.comul.toFun (U.V.smul c (q x))
      rw [U.comul.map_smul, (tensorSwap U.V U.V).map_smul, ihx]
    | mul x y ihx ihy =>
      change (tensorSwap U.V U.V).toFun (U.comul.toFun (U.mul.toFun (q x) (q y))) =
        U.comul.toFun (U.mul.toFun (q x) (q y))
      rw [U.comul_mul, hsw_mul, ihx, ihy]
  · intro x
    exact usl2Lift_incl (tensorSquareAlg (usl2Alg K)) (usl2PrimIncl K) usl2PrimIncl_lie x
  · exact usl2_lie
  · intro B φ hφ
    exact ⟨usl2Lift B φ hφ, usl2Lift_one B φ hφ, usl2Lift_mul B φ hφ, usl2Lift_incl B φ hφ⟩

/-! ### Faithful 2×2 Matrix Representation of `sl_2(K)` and Nontriviality of `[U_q(sl_2)]` -/

private def baseSpace (K : Type) [Field K] : LinSpace K where
  carrier := K
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  smul_add := mul_add
  add_smul := add_mul
  mul_smul := mul_assoc
  one_smul := one_mul

private def mat2Space (K : Type) [Field K] : LinSpace K where
  carrier := Fin 2 → Fin 2 → K
  zero := fun _ _ => 0
  add := fun A B i j => A i j + B i j
  neg := fun A i j => -A i j
  smul := fun c A i j => c * A i j
  add_assoc := fun _ _ _ => funext fun _ => funext fun _ => add_assoc _ _ _
  add_comm := fun _ _ => funext fun _ => funext fun _ => add_comm _ _
  zero_add := fun _ => funext fun _ => funext fun _ => zero_add _
  add_left_neg := fun _ => funext fun _ => funext fun _ => neg_add_cancel _
  smul_add := fun _ _ _ => funext fun _ => funext fun _ => mul_add _ _ _
  add_smul := fun _ _ _ => funext fun _ => funext fun _ => add_mul _ _ _
  mul_smul := fun _ _ _ => funext fun _ => funext fun _ => mul_assoc _ _ _
  one_smul := fun _ => funext fun _ => funext fun _ => one_mul _

private lemma fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1

private def mat2Alg (K : Type) [Field K] : AssocAlg K where
  V := mat2Space K
  one := fun i j => if i = j then 1 else 0
  mul := {
    toFun := fun A B i j => A i 0 * B 0 j + A i 1 * B 1 j
    map_add_left := fun A B C => funext fun i => funext fun j => by
      change (A i 0 + B i 0) * C 0 j + (A i 1 + B i 1) * C 1 j =
        (A i 0 * C 0 j + A i 1 * C 1 j) + (B i 0 * C 0 j + B i 1 * C 1 j)
      rw [add_mul, add_mul, add_assoc (A i 0 * C 0 j) (B i 0 * C 0 j),
          ← add_assoc (B i 0 * C 0 j) (A i 1 * C 1 j), add_comm (B i 0 * C 0 j) (A i 1 * C 1 j),
          add_assoc (A i 1 * C 1 j), ← add_assoc (A i 0 * C 0 j)]
    map_smul_left := fun c A B => funext fun i => funext fun j => by
      change c * A i 0 * B 0 j + c * A i 1 * B 1 j = c * (A i 0 * B 0 j + A i 1 * B 1 j)
      rw [mul_add, mul_assoc, mul_assoc]
    map_add_right := fun A B C => funext fun i => funext fun j => by
      change A i 0 * (B 0 j + C 0 j) + A i 1 * (B 1 j + C 1 j) =
        (A i 0 * B 0 j + A i 1 * B 1 j) + (A i 0 * C 0 j + A i 1 * C 1 j)
      rw [mul_add, mul_add, add_assoc (A i 0 * B 0 j) (A i 0 * C 0 j),
          ← add_assoc (A i 0 * C 0 j) (A i 1 * B 1 j), add_comm (A i 0 * C 0 j) (A i 1 * B 1 j),
          add_assoc (A i 1 * B 1 j), ← add_assoc (A i 0 * B 0 j)]
    map_smul_right := fun c A B => funext fun i => funext fun j => by
      let a0 : K := A i 0; let a1 : K := A i 1
      let b0 : K := B 0 j; let b1 : K := B 1 j
      change a0 * (c * b0) + a1 * (c * b1) = c * (a0 * b0 + a1 * b1)
      rw [mul_add, ← mul_assoc a0, mul_comm a0 c, mul_assoc c, ← mul_assoc a1, mul_comm a1 c, mul_assoc c]
  }
  mul_assoc := fun A B C => funext fun i => funext fun j => by
    change (A i 0 * B 0 0 + A i 1 * B 1 0) * C 0 j + (A i 0 * B 0 1 + A i 1 * B 1 1) * C 1 j =
      A i 0 * (B 0 0 * C 0 j + B 0 1 * C 1 j) + A i 1 * (B 1 0 * C 0 j + B 1 1 * C 1 j)
    rw [add_mul, add_mul, mul_add, mul_add, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
        add_assoc (A i 0 * (B 0 0 * C 0 j)) (A i 1 * (B 1 0 * C 0 j)),
        ← add_assoc (A i 1 * (B 1 0 * C 0 j)) (A i 0 * (B 0 1 * C 1 j)),
        add_comm (A i 1 * (B 1 0 * C 0 j)) (A i 0 * (B 0 1 * C 1 j)),
        add_assoc (A i 0 * (B 0 1 * C 1 j)), ← add_assoc (A i 0 * (B 0 0 * C 0 j))]
  one_mul := fun A => funext fun i => funext fun j => by
    revert i; refine fin2_all ?_ ?_ <;> simp
  mul_one := fun A => funext fun i => funext fun j => by
    revert j; refine fin2_all ?_ ?_ <;> simp

private def sl2Mat2 (K : Type) [Field K] : LinMap (sl2Space K) (mat2Space K) where
  toFun := fun x i j =>
    match i.1, j.1 with
    | 0, 0 => x 1
    | 0, 1 => x 0
    | 1, 0 => x 2
    | _, _ => -x 1
  map_add := fun x y => funext fun i => funext fun j => by
    revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_
    · rfl
    · rfl
    · rfl
    · exact k_neg_add (x 1) (y 1)
  map_smul := fun c x => funext fun i => funext fun j => by
    revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_
    · rfl
    · rfl
    · rfl
    · exact (mul_neg c (x 1)).symm

private lemma sl2Mat2_lie (K : Type) [Field K] (x y : (sl2Space K).carrier) :
    (mat2Space K).sub
      ((mat2Alg K).mul.toFun ((sl2Mat2 K).toFun x) ((sl2Mat2 K).toFun y))
      ((mat2Alg K).mul.toFun ((sl2Mat2 K).toFun y) ((sl2Mat2 K).toFun x)) =
      (sl2Mat2 K).toFun (sl2Bracket x y) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_
  · change (x 1 * y 1 + x 0 * y 2) + -(y 1 * x 1 + y 0 * x 2) = x 0 * y 2 - x 2 * y 0
    rw [k_neg_add, mul_comm (y 1) (x 1), mul_comm (y 0) (x 2),
        add_assoc (x 1 * y 1) (x 0 * y 2), ← add_assoc (x 0 * y 2) (-(x 1 * y 1)),
        add_comm (x 0 * y 2) (-(x 1 * y 1)), add_assoc (-(x 1 * y 1)),
        ← add_assoc (x 1 * y 1), add_neg_cancel, zero_add, ← sub_eq_add_neg]
  · change (x 1 * y 0 + x 0 * -y 1) + -(y 1 * x 0 + y 0 * -x 1) =
        ((2 : Nat) : K) * (x 1 * y 0 - x 0 * y 1)
    rw [mul_neg, mul_neg, k_neg_add, neg_neg, mul_comm (y 1) (x 0), mul_comm (y 0) (x 1),
        k_two_mul_eq_add, sub_eq_add_neg,
        add_assoc (x 1 * y 0) (-(x 0 * y 1)), ← add_assoc (-(x 0 * y 1)) (-(x 0 * y 1)),
        add_comm (-(x 0 * y 1)) (-(x 0 * y 1)),
        add_assoc (-(x 0 * y 1)) (-(x 0 * y 1)) (x 1 * y 0),
        add_comm (-(x 0 * y 1)) (x 1 * y 0), ← add_assoc (x 1 * y 0)]
  · change (x 2 * y 1 + -x 1 * y 2) + -(y 2 * x 1 + -y 1 * x 2) =
        ((2 : Nat) : K) * (x 2 * y 1 - x 1 * y 2)
    rw [neg_mul, neg_mul, k_neg_add, neg_neg, mul_comm (y 2) (x 1), mul_comm (y 1) (x 2),
        k_two_mul_eq_add, sub_eq_add_neg,
        add_assoc (x 2 * y 1) (-(x 1 * y 2)),
        add_comm (-(x 1 * y 2)) (x 2 * y 1),
        ← add_assoc (x 2 * y 1) (-(x 1 * y 2))]
  · change (x 2 * y 0 + -x 1 * -y 1) + -(y 2 * x 0 + -y 1 * -x 1) = -(x 0 * y 2 - x 2 * y 0)
    rw [neg_mul, mul_neg, neg_neg, neg_mul, mul_neg, neg_neg, k_neg_add,
        mul_comm (y 1) (x 1), mul_comm (y 2) (x 0), k_neg_sub, sub_eq_add_neg,
        add_assoc (x 2 * y 0) (x 1 * y 1),
        add_comm (-(x 0 * y 2)) (-(x 1 * y 1)),
        ← add_assoc (x 1 * y 1) (-(x 1 * y 1)), add_neg_cancel, zero_add]

private lemma isGS2Cocycle_zero_smul {K : Type} [Field K] (A : Bialgebra K)
    (c : K) (Δ₁ : LinMap A.V (tensorSpace A.V A.V))
    (hcoc : IsGS2Cocycle A (LinMap.zeroMap (tensorSpace A.V A.V) A.V) Δ₁) :
    IsGS2Cocycle A (LinMap.zeroMap (tensorSpace A.V A.V) A.V) (LinMap.smulMap c Δ₁) := by
  rcases hcoc with ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, ?_⟩
  · intro a
    have hdv : gsDv12 A (LinMap.smulMap c Δ₁) a =
        (tensorSpace A.V (tensorSpace A.V A.V)).smul c (gsDv12 A Δ₁ a) := by
      let T3 := tensorSpace A.V (tensorSpace A.V A.V)
      dsimp only [gsDv12]
      have h1' : (tensorMap (LinMap.id A.V) (LinMap.smulMap c Δ₁)).toFun (A.comul.toFun a) =
          T3.smul c ((tensorMap (LinMap.id A.V) Δ₁).toFun (A.comul.toFun a)) := by
        refine tensor_ind (P := fun p =>
            (tensorMap (LinMap.id A.V) (LinMap.smulMap c Δ₁)).toFun p =
              T3.smul c ((tensorMap (LinMap.id A.V) Δ₁).toFun p))
          ?_ ?_ ?_ ?_ ?_ (A.comul.toFun a)
        · intro x y; rw [tensorMap_pure, tensorMap_pure]; exact tPure_smul_right _ _ _
        · rw [linMap_map_zero, linMap_map_zero, v_smul_zero]
        · intro p q ihp ihq; rw [(tensorMap _ _).map_add, (tensorMap _ _).map_add, T3.smul_add, ihp, ihq]
        · intro p ih; rw [linMap_map_neg, linMap_map_neg, v_smul_neg, ih]
        · intro d p ih; rw [(tensorMap _ _).map_smul, (tensorMap _ _).map_smul, ih,
            ← T3.mul_smul, mul_comm d c, T3.mul_smul]
      have h2' : (tensorAssoc A.V A.V A.V).toFun
          ((tensorMap (LinMap.smulMap c Δ₁) (LinMap.id A.V)).toFun (A.comul.toFun a)) =
          T3.smul c ((tensorAssoc A.V A.V A.V).toFun
            ((tensorMap Δ₁ (LinMap.id A.V)).toFun (A.comul.toFun a))) := by
        refine tensor_ind (P := fun p =>
            (tensorAssoc A.V A.V A.V).toFun ((tensorMap (LinMap.smulMap c Δ₁) (LinMap.id A.V)).toFun p) =
              T3.smul c ((tensorAssoc A.V A.V A.V).toFun ((tensorMap Δ₁ (LinMap.id A.V)).toFun p)))
          ?_ ?_ ?_ ?_ ?_ (A.comul.toFun a)
        · intro x y
          rw [tensorMap_pure, tensorMap_pure]
          dsimp only [LinMap.smulMap, LinMap.id]
          rw [tPure_smul_left, (tensorAssoc _ _ _).map_smul]
        · rw [linMap_map_zero, linMap_map_zero, linMap_map_zero, linMap_map_zero, v_smul_zero]
        · intro p q ihp ihq; rw [(tensorMap _ _).map_add, (tensorAssoc _ _ _).map_add,
            (tensorMap _ _).map_add, (tensorAssoc _ _ _).map_add, T3.smul_add, ihp, ihq]
        · intro p ih; rw [linMap_map_neg, linMap_map_neg, linMap_map_neg, linMap_map_neg, v_smul_neg, ih]
        · intro d p ih; rw [(tensorMap _ _).map_smul, (tensorAssoc _ _ _).map_smul,
            (tensorMap _ _).map_smul, (tensorAssoc _ _ _).map_smul, ih,
            ← T3.mul_smul, mul_comm d c, T3.mul_smul]
      rw [h1', h2']
      dsimp only [LinMap.smulMap]
      rw [(tensorMap (LinMap.id A.V) A.comul).map_smul,
          (tensorMap A.comul (LinMap.id A.V)).map_smul, (tensorAssoc A.V A.V A.V).map_smul,
          ← v_smul_sub, ← T3.smul_add, ← v_smul_sub]
    rw [hdv, h2 a, v_smul_zero]
  · intro a b
    have hdh : gsDh12 A (LinMap.smulMap c Δ₁) a b =
        (tensorSpace A.V A.V).smul c (gsDh12 A Δ₁ a b) := by
      let S := tensorSpace A.V A.V
      dsimp only [gsDh12, LinMap.smulMap]
      rw [(tensorMul A.mul).map_smul_right, (tensorMul A.mul).map_smul_left,
          ← v_smul_sub, ← S.smul_add]
    have hzero : gsDv21 A (LinMap.zeroMap (tensorSpace A.V A.V) A.V) a b =
        (tensorSpace A.V A.V).zero := by
      let S := tensorSpace A.V A.V
      dsimp only [gsDv21]
      have hz1 : (tensorMap (LinMap.zeroMap (tensorSpace A.V A.V) A.V) (tensorLift A.mul)).toFun
          ((comul2 A).toFun (tPure a b)) = S.zero := by
        refine tensor_ind (P := fun p =>
            (tensorMap (LinMap.zeroMap (tensorSpace A.V A.V) A.V) (tensorLift A.mul)).toFun p = S.zero)
          ?_ ?_ ?_ ?_ ?_ _
        · intro x y; rw [tensorMap_pure]; exact tPure_zero_left _
        · exact linMap_map_zero _
        · intro p q ihp ihq; rw [(tensorMap _ _).map_add, ihp, ihq, S.zero_add]
        · intro p ih; rw [linMap_map_neg, ih, v_neg_zero]
        · intro d p ih; rw [(tensorMap _ _).map_smul, ih, v_smul_zero]
      have hz2 : (tensorMap (tensorLift A.mul) (LinMap.zeroMap (tensorSpace A.V A.V) A.V)).toFun
          ((comul2 A).toFun (tPure a b)) = S.zero := by
        refine tensor_ind (P := fun p =>
            (tensorMap (tensorLift A.mul) (LinMap.zeroMap (tensorSpace A.V A.V) A.V)).toFun p = S.zero)
          ?_ ?_ ?_ ?_ ?_ _
        · intro x y; rw [tensorMap_pure]; exact tPure_zero_right _
        · exact linMap_map_zero _
        · intro p q ihp ihq; rw [(tensorMap _ _).map_add, ihp, ihq, S.zero_add]
        · intro p ih; rw [linMap_map_neg, ih, v_neg_zero]
        · intro d p ih; rw [(tensorMap _ _).map_smul, ih, v_smul_zero]
      rw [hz1, hz2]
      dsimp only [LinMap.zeroMap]
      rw [linMap_map_zero, v_sub_self, S.zero_add]
    have h3' := h3 a b
    rw [hzero, (tensorSpace A.V A.V).zero_add] at h3'
    rw [hzero, hdh, h3', v_smul_zero, (tensorSpace A.V A.V).zero_add]

private lemma rMatrixDelta_pure_primitive {K : Type} [Field K] (A : Bialgebra K)
    (a b x : A.V.carrier) (hx : IsPrimitive A x) :
    (rMatrixDelta A (tPure a b)).toFun x =
      (tensorSpace A.V A.V).add
        (tPure (A.V.sub (A.mul.toFun x a) (A.mul.toFun a x)) b)
        (tPure a (A.V.sub (A.mul.toFun x b) (A.mul.toFun b x))) := by
  let S := tensorSpace A.V A.V
  let M := tensorMul A.mul
  change S.sub (M.toFun (A.comul.toFun x) (tPure a b))
               (M.toFun (tPure a b) (A.comul.toFun x)) = _
  rw [hx, M.map_add_left, M.map_add_right,
      tensorMul_pure, tensorMul_pure, tensorMul_pure, tensorMul_pure,
      A.one_mul, A.one_mul, A.mul_one, A.mul_one]
  dsimp only [LinSpace.sub]
  rw [tPure_add_left, tPure_add_right, tPure_neg_left, tPure_neg_right, v_neg_add S, v_add_four S]

private lemma skewSymm_antisymm {K : Type} [Field K] (V : LinSpace K) (a b : V.carrier) :
    skewSymm V ((tensorSpace V V).sub (tPure a b) (tPure b a)) =
      (tensorSpace V V).smul ((2 : Nat) : K) ((tensorSpace V V).sub (tPure a b) (tPure b a)) := by
  let S := tensorSpace V V
  change S.sub (S.sub (tPure a b) (tPure b a))
               ((tensorSwap V V).toFun (S.sub (tPure a b) (tPure b a))) = _
  rw [linMap_map_sub, tensorSwap_pure, tensorSwap_pure, two_eq_one_add_one, S.add_smul, S.one_smul]
  dsimp only [LinSpace.sub]
  rw [v_neg_add S, v_neg_neg S, S.add_comm (S.neg (tPure b a)) (tPure a b)]

private lemma quantum_group_sl2_class {K : Type} [Field K] (hc : CharZeroK K)
    (U : Bialgebra K) (ι : LinMap (sl2Space K) U.V) (hU : IsUniversalEnvelopingSl2 U ι) :
    let eU := ι.toFun (sl2E K)
    let hU_el := ι.toFun (sl2H K)
    let fU := ι.toFun (sl2F K)
    let rU := (tensorSpace U.V U.V).sub (tPure eU fU) (tPure fU eU)
    let Δ_std := LinMap.smulMap (-(((2 : Nat) : K)⁻¹)) (rMatrixDelta U rU)
    let m₀ := LinMap.zeroMap (tensorSpace U.V U.V) U.V
    IsGS2Cocycle U m₀ Δ_std ∧
    ¬ IsGS2Coboundary U m₀ Δ_std ∧
    skewSymm U.V (Δ_std.toFun eU) = (tensorSpace U.V U.V).sub (tPure hU_el eU) (tPure eU hU_el) ∧
    skewSymm U.V (Δ_std.toFun fU) = (tensorSpace U.V U.V).sub (tPure hU_el fU) (tPure fU hU_el) ∧
    skewSymm U.V (Δ_std.toFun hU_el) = (tensorSpace U.V U.V).zero := by
  rcases hU with ⟨hcc, hprim, hlie, huniv⟩
  let S := tensorSpace U.V U.V
  let eU := ι.toFun (sl2E K)
  let hU_el := ι.toFun (sl2H K)
  let fU := ι.toFun (sl2F K)
  let rU := S.sub (tPure eU fU) (tPure fU eU)
  let Δ_std := LinMap.smulMap (-(((2 : Nat) : K)⁻¹)) (rMatrixDelta U rU)
  let m₀ := LinMap.zeroMap S U.V
  have hcoc : IsGS2Cocycle U m₀ Δ_std :=
    isGS2Cocycle_zero_smul U _ _ (rMatrixDelta_isGS2Cocycle U (hprim _) (hprim _))
  have hr_sub : ∀ x, (rMatrixDelta U rU).toFun x =
      S.sub ((rMatrixDelta U (tPure eU fU)).toFun x) ((rMatrixDelta U (tPure fU eU)).toFun x) := by
    intro x
    change S.sub ((tensorMul U.mul).toFun (U.comul.toFun x) (S.sub (tPure eU fU) (tPure fU eU)))
                 ((tensorMul U.mul).toFun (S.sub (tPure eU fU) (tPure fU eU)) (U.comul.toFun x)) =
      S.sub (S.sub ((tensorMul U.mul).toFun (U.comul.toFun x) (tPure eU fU))
                   ((tensorMul U.mul).toFun (tPure eU fU) (U.comul.toFun x)))
            (S.sub ((tensorMul U.mul).toFun (U.comul.toFun x) (tPure fU eU))
                   ((tensorMul U.mul).toFun (tPure fU eU) (U.comul.toFun x)))
    rw [bilin_sub_right, bilin_sub_left]
    dsimp only [LinSpace.sub]
    rw [v_neg_add S, v_neg_add S, v_neg_neg S, v_add_four S]
  have hEF : U.V.sub (U.mul.toFun eU fU) (U.mul.toFun fU eU) = hU_el := by
    have h := hlie (sl2E K) (sl2F K); rw [sl2Bracket_EF] at h; exact h
  have hFE : U.V.sub (U.mul.toFun fU eU) (U.mul.toFun eU fU) = U.V.neg hU_el := by
    rw [← hEF]; simp only [LinSpace.sub, v_neg_add, v_neg_neg, U.V.add_comm]
  have hHE : U.V.sub (U.mul.toFun hU_el eU) (U.mul.toFun eU hU_el) = U.V.smul ((2 : Nat) : K) eU := by
    have h := hlie (sl2H K) (sl2E K); rw [sl2Bracket_HE] at h; rw [h]; exact ι.map_smul _ _
  have hHF : U.V.sub (U.mul.toFun hU_el fU) (U.mul.toFun fU hU_el) = U.V.smul (-((2 : Nat) : K)) fU := by
    have h := hlie (sl2H K) (sl2F K); rw [sl2Bracket_HF] at h; rw [h]; exact ι.map_smul _ _
  have hskew_e : skewSymm U.V (Δ_std.toFun eU) = S.sub (tPure hU_el eU) (tPure eU hU_el) := by
    have hre : (rMatrixDelta U rU).toFun eU = S.sub (tPure eU hU_el) (tPure hU_el eU) := by
      rw [hr_sub, rMatrixDelta_pure_primitive U eU fU eU (hprim _),
          rMatrixDelta_pure_primitive U fU eU eU (hprim _),
          v_sub_self, hEF, tPure_zero_left, tPure_zero_right, S.zero_add, v_add_zero]
    change skewSymm U.V (S.smul (-(((2 : Nat) : K)⁻¹)) ((rMatrixDelta U rU).toFun eU)) = _
    rw [hre, show S.sub (tPure eU hU_el) (tPure hU_el eU) = S.neg (S.sub (tPure hU_el eU) (tPure eU hU_el)) by
          simp only [LinSpace.sub, v_neg_add, v_neg_neg, S.add_comm],
        v_smul_neg, v_neg_smul, v_neg_neg]
    have hsk_smul : ∀ c p, skewSymm U.V (S.smul c p) = S.smul c (skewSymm U.V p) := by
      intro c p; dsimp only [skewSymm]; rw [(tensorSwap U.V U.V).map_smul, v_smul_sub]
    rw [hsk_smul, skewSymm_antisymm, ← S.mul_smul, inv_mul_cancel_K (k_two_ne_zero hc), S.one_smul]
  have hskew_f : skewSymm U.V (Δ_std.toFun fU) = S.sub (tPure hU_el fU) (tPure fU hU_el) := by
    have hrf : (rMatrixDelta U rU).toFun fU = S.sub (tPure fU hU_el) (tPure hU_el fU) := by
      rw [hr_sub, rMatrixDelta_pure_primitive U eU fU fU (hprim _),
          rMatrixDelta_pure_primitive U fU eU fU (hprim _),
          v_sub_self, hFE, tPure_zero_right, tPure_zero_left, v_add_zero, S.zero_add,
          tPure_neg_left, tPure_neg_right]
      dsimp only [LinSpace.sub]
      rw [v_neg_neg S, S.add_comm]
    change skewSymm U.V (S.smul (-(((2 : Nat) : K)⁻¹)) ((rMatrixDelta U rU).toFun fU)) = _
    rw [hrf, show S.sub (tPure fU hU_el) (tPure hU_el fU) = S.neg (S.sub (tPure hU_el fU) (tPure fU hU_el)) by
          simp only [LinSpace.sub, v_neg_add, v_neg_neg, S.add_comm],
        v_smul_neg, v_neg_smul, v_neg_neg]
    have hsk_smul : ∀ c p, skewSymm U.V (S.smul c p) = S.smul c (skewSymm U.V p) := by
      intro c p; dsimp only [skewSymm]; rw [(tensorSwap U.V U.V).map_smul, v_smul_sub]
    rw [hsk_smul, skewSymm_antisymm, ← S.mul_smul, inv_mul_cancel_K (k_two_ne_zero hc), S.one_smul]
  have hskew_h : skewSymm U.V (Δ_std.toFun hU_el) = S.zero := by
    have hrh : (rMatrixDelta U rU).toFun hU_el = S.zero := by
      rw [hr_sub, rMatrixDelta_pure_primitive U eU fU hU_el (hprim _),
          rMatrixDelta_pure_primitive U fU eU hU_el (hprim _),
          hHE, hHF, tPure_smul_left, tPure_smul_right, tPure_smul_left, tPure_smul_right,
          v_neg_smul, v_neg_smul, v_add_right_neg, S.add_left_neg, v_sub_self]
    change skewSymm U.V (S.smul (-(((2 : Nat) : K)⁻¹)) ((rMatrixDelta U rU).toFun hU_el)) = S.zero
    rw [hrh, v_smul_zero]; dsimp only [skewSymm]; rw [linMap_map_zero, v_sub_self]
  have hnotcob : ¬ IsGS2Coboundary U m₀ Δ_std := by
    rintro ⟨f, _, hΔ⟩
    have h0 := skewSymm_coboundary_primitive U hcc f eU (hprim _)
    have he : Δ_std.toFun eU = (LinMap.negMap (gsDv11 U f)).toFun eU := hΔ eU
    rw [← he, hskew_e] at h0
    rcases huniv (mat2Alg K) (sl2Mat2 K) (sl2Mat2_lie K) with ⟨ψ, _, _, hψι⟩
    let B : BilinMap U.V U.V (baseSpace K) := {
      toFun := fun a b => ψ.toFun a 0 0 * ψ.toFun b 0 1
      map_add_left := fun a₁ a₂ b => by
        rw [ψ.map_add]; change (ψ.toFun a₁ 0 0 + ψ.toFun a₂ 0 0) * ψ.toFun b 0 1 = _
        exact add_mul _ _ _
      map_smul_left := fun c a b => by
        rw [ψ.map_smul]; change (c * ψ.toFun a 0 0) * ψ.toFun b 0 1 = _
        exact mul_assoc _ _ _
      map_add_right := fun a b₁ b₂ => by
        rw [ψ.map_add]; change ψ.toFun a 0 0 * (ψ.toFun b₁ 0 1 + ψ.toFun b₂ 0 1) = _
        exact mul_add _ _ _
      map_smul_right := fun c a b => by
        rw [ψ.map_smul]; change ψ.toFun a 0 0 * (c * ψ.toFun b 0 1) = c * (ψ.toFun a 0 0 * ψ.toFun b 0 1)
        rw [← mul_assoc, mul_comm _ c, mul_assoc]
    }
    let L := tensorLift B
    have hL0 : L.toFun (S.sub (tPure hU_el eU) (tPure eU hU_el)) = (baseSpace K).zero := by
      rw [h0]; exact linMap_map_zero L
    rw [linMap_map_sub, tensorLift_pure, tensorLift_pure] at hL0
    change ψ.toFun hU_el 0 0 * ψ.toFun eU 0 1 + -(ψ.toFun eU 0 0 * ψ.toFun hU_el 0 1) = 0 at hL0
    rw [hψι (sl2H K), hψι (sl2E K)] at hL0
    have h1 : (1 : K) * 1 + -((0 : K) * 0) = 0 := hL0
    rw [one_mul, mul_zero, neg_zero, add_zero] at h1
    exact one_ne_zero_K h1
  exact ⟨hcoc, hnotcob, hskew_e, hskew_f, hskew_h⟩

end OMA.P_mo_447275

theorem OMA.solution : type_of% @OMA.S_mo_447275.main := by
  intro K _ hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    refine ⟨?_, ?_⟩
    · intro f
      exact ⟨OMA.P_mo_447275.gsDh21_gsDh11 A f,
             OMA.P_mo_447275.gsDv12_gsDv11 A f,
             OMA.P_mo_447275.gsDv21_gsDh11_eq_gsDh12_gsDv11 A f,
             OMA.P_mo_447275.gs2Cocycle_coboundary A f⟩
    · intro m₁ Δ₁
      exact OMA.P_mo_447275.gs2Cocycle_iff_firstOrderDeform A m₁ Δ₁
  · intro A hcc
    refine ⟨?_, ?_⟩
    · intro f x hx
      exact OMA.P_mo_447275.skewSymm_coboundary_primitive A hcc f x hx
    · intro x y hx hy
      exact OMA.P_mo_447275.rMatrixDelta_isGS2Cocycle A hx hy
  · exact ⟨OMA.P_mo_447275.sl2_whitehead1 hc,
           OMA.P_mo_447275.sl2_whitehead2 hc,
           OMA.P_mo_447275.cartan3_props hc⟩
  · exact ⟨⟨OMA.P_mo_447275.usl2Bialgebra K, OMA.P_mo_447275.usl2Incl K,
            OMA.P_mo_447275.usl2Bialgebra_universal K⟩,
           fun U ι hU => OMA.P_mo_447275.quantum_group_sl2_class hc U ι hU⟩
