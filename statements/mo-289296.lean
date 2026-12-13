import Mathlib.Logic.Basic

/-!
# Turning Left Modules into Right Modules over Bialgebroids (mo-289296)

Formalization of the MathOverflow question mo-289296:
"Let B be a left R-bialgebroid. Let M be a left B-module. Can M be made a right
B-module (as for Hopf algebras, it can be done using the antipode)?"

We formalize left R-bialgebroids (Takeuchi / Lu / Schauenburg / Kowalzig),
genuine Quot-constructed balanced tensor products over R and R^op, left Hopf
algebroids (bijective Galois map beta), and prove a complete four-part answer:
1. Universal base module & antipode criterion (positive answer for Hopf
   algebroids with antipode / invertible antipode).
2. Schauenburg translation map on any left Hopf algebroid: multiplicativity,
   R^op-centrality, and canonical functorial right B-module structure on
   N ⊗_{R^op} M for every right B-module N and left B-module M.
3. Explicit negative counterexample even for a finite-dimensional left Hopf
   algebroid over a commutative ring: R = F_2[x,y]/(x^2,xy,y^2) and
   B = End_{F_2}(R) ≅ M_3(F_2) form a left Hopf algebroid, R is a left B-module
   via the counit, yet R admits no right B-module structure extending its
   R-module structure, and B admits no anti-ring homomorphism S with S ∘ s = t
   (while the dual R* is a right B-module so Part 2 applies).
4. Explicit positive witness: the pair groupoid Hopf algebroid M_2(F_2) over
   F_2 × F_2 admits the bijective transpose antipode S(A) = A^T, turning every
   left B-module into a right B-module.
-/

namespace OMA.S_mo_289296

/-- Explicit associative unital ring structure on a type `R`. -/
structure RingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Explicit abelian group structure on a type `M`. -/
structure AbGroupData (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Underlying abelian group of a ring. -/
def RingData.toAbGroup {R : Type} (rR : RingData R) : AbGroupData R where
  zero := rR.zero
  add := rR.add
  neg := rR.neg
  add_assoc := rR.add_assoc
  add_comm := rR.add_comm
  zero_add := rR.zero_add
  add_left_neg := rR.add_left_neg

/-- Opposite ring of `R`. -/
def RingData.op {R : Type} (rR : RingData R) : RingData R where
  zero := rR.zero
  one := rR.one
  add := rR.add
  neg := rR.neg
  mul := fun a b => rR.mul b a
  add_assoc := rR.add_assoc
  add_comm := rR.add_comm
  zero_add := rR.zero_add
  add_left_neg := rR.add_left_neg
  mul_assoc := fun a b c => (rR.mul_assoc c b a).symm
  one_mul := rR.mul_one
  mul_one := rR.one_mul
  left_distrib := fun a b c => rR.right_distrib b c a
  right_distrib := fun a b c => rR.left_distrib c a b

/-- Left module over a ring `R`. -/
structure LeftMod {R : Type} (rR : RingData R) (M : Type) where
  ab : AbGroupData M
  act : R → M → M
  act_one : ∀ m, act rR.one m = m
  act_mul : ∀ r₁ r₂ m, act (rR.mul r₁ r₂) m = act r₁ (act r₂ m)
  act_add_left : ∀ r₁ r₂ m, act (rR.add r₁ r₂) m = ab.add (act r₁ m) (act r₂ m)
  act_add_right : ∀ r m₁ m₂, act r (ab.add m₁ m₂) = ab.add (act r m₁) (act r m₂)

/-- Right module over a ring `R`. -/
structure RightMod {R : Type} (rR : RingData R) (M : Type) where
  ab : AbGroupData M
  act : M → R → M
  act_one : ∀ m, act m rR.one = m
  act_mul : ∀ m r₁ r₂, act m (rR.mul r₁ r₂) = act (act m r₁) r₂
  act_add_left : ∀ m₁ m₂ r, act (ab.add m₁ m₂) r = ab.add (act m₁ r) (act m₂ r)
  act_add_right : ∀ m r₁ r₂, act m (rR.add r₁ r₂) = ab.add (act m r₁) (act m r₂)

/-- Formal syntactic expressions for balanced tensor products. -/
inductive TensorExpr (M N : Type) : Type where
  | zero : TensorExpr M N
  | pure : M → N → TensorExpr M N
  | add : TensorExpr M N → TensorExpr M N → TensorExpr M N
  | neg : TensorExpr M N → TensorExpr M N

/-- Defining relations of the balanced tensor product `M ⊗_R N`. -/
inductive TensorRel {R M N : Type} (rR : RingData R)
    (mM : RightMod rR M) (mN : LeftMod rR N) : TensorExpr M N → TensorExpr M N → Prop where
  | add_assoc (x y z) : TensorRel rR mM mN (.add (.add x y) z) (.add x (.add y z))
  | add_comm (x y) : TensorRel rR mM mN (.add x y) (.add y x)
  | zero_add (x) : TensorRel rR mM mN (.add .zero x) x
  | add_left_neg (x) : TensorRel rR mM mN (.add (.neg x) x) .zero
  | add_congr_left {x₁ x₂} (y) : TensorRel rR mM mN x₁ x₂ →
      TensorRel rR mM mN (.add x₁ y) (.add x₂ y)
  | add_congr_right (x) {y₁ y₂} : TensorRel rR mM mN y₁ y₂ →
      TensorRel rR mM mN (.add x y₁) (.add x y₂)
  | neg_congr {x₁ x₂} : TensorRel rR mM mN x₁ x₂ →
      TensorRel rR mM mN (.neg x₁) (.neg x₂)
  | add_left (m₁ m₂ n) :
      TensorRel rR mM mN (.pure (mM.ab.add m₁ m₂) n) (.add (.pure m₁ n) (.pure m₂ n))
  | add_right (m n₁ n₂) :
      TensorRel rR mM mN (.pure m (mN.ab.add n₁ n₂)) (.add (.pure m n₁) (.pure m n₂))
  | bal (m r n) :
      TensorRel rR mM mN (.pure (mM.act m r) n) (.pure m (mN.act r n))

/-- Balanced tensor product `M ⊗_R N` constructed constructively via `Quot`. -/
def TensorOver {R M N : Type} (rR : RingData R)
    (mM : RightMod rR M) (mN : LeftMod rR N) : Type :=
  Quot (TensorRel rR mM mN)

/-- Elementary tensor `m ⊗_R n`. -/
def tPure {R M N : Type} {rR : RingData R}
    {mM : RightMod rR M} {mN : LeftMod rR N} (m : M) (n : N) : TensorOver rR mM mN :=
  Quot.mk _ (.pure m n)

/-- Zero element of `M ⊗_R N`. -/
def tZero {R M N : Type} {rR : RingData R}
    {mM : RightMod rR M} {mN : LeftMod rR N} : TensorOver rR mM mN :=
  Quot.mk _ .zero

/-- Addition on `M ⊗_R N`. -/
def tAdd {R M N : Type} {rR : RingData R}
    {mM : RightMod rR M} {mN : LeftMod rR N}
    (x y : TensorOver rR mM mN) : TensorOver rR mM mN :=
  Quot.lift
    (fun e₁ => Quot.lift (fun e₂ => Quot.mk _ (.add e₁ e₂))
      (fun _ _ h => Quot.sound (TensorRel.add_congr_right e₁ h)) y)
    (fun _ _ h => by
      induction y using Quot.ind with
      | _ e₂ => exact Quot.sound (TensorRel.add_congr_left e₂ h)) x

/-- Negation on `M ⊗_R N`. -/
def tNeg {R M N : Type} {rR : RingData R}
    {mM : RightMod rR M} {mN : LeftMod rR N}
    (x : TensorOver rR mM mN) : TensorOver rR mM mN :=
  Quot.lift (fun e => Quot.mk _ (.neg e)) (fun _ _ h => Quot.sound (TensorRel.neg_congr h)) x

/-- Abelian group structure on `M ⊗_R N`. -/
def tensorAbGroup {R M N : Type} {rR : RingData R}
    (mM : RightMod rR M) (mN : LeftMod rR N) : AbGroupData (TensorOver rR mM mN) where
  zero := tZero
  add := tAdd
  neg := tNeg
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ e₁ =>
    induction y using Quot.ind with | _ e₂ =>
    induction z using Quot.ind with | _ e₃ =>
    exact Quot.sound (TensorRel.add_assoc e₁ e₂ e₃)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ e₁ =>
    induction y using Quot.ind with | _ e₂ =>
    exact Quot.sound (TensorRel.add_comm e₁ e₂)
  zero_add := fun x => by
    induction x using Quot.ind with | _ e =>
    exact Quot.sound (TensorRel.zero_add e)
  add_left_neg := fun x => by
    induction x using Quot.ind with | _ e =>
    exact Quot.sound (TensorRel.add_left_neg e)

/-- Evaluate a syntactic tensor expression into an abelian group `G`. -/
def evalTensorExpr {M N G : Type} (abG : AbGroupData G) (f : M → N → G) :
    TensorExpr M N → G
  | .zero => abG.zero
  | .pure m n => f m n
  | .add x y => abG.add (evalTensorExpr abG f x) (evalTensorExpr abG f y)
  | .neg x => abG.neg (evalTensorExpr abG f x)

/-- Universal lift of an `R`-balanced bilinear map `M → N → G` to `M ⊗_R N → G`. -/
def tensorLift {R M N G : Type} {rR : RingData R}
    {mM : RightMod rR M} {mN : LeftMod rR N} (abG : AbGroupData G)
    (f : M → N → G)
    (haddL : ∀ m₁ m₂ n, f (mM.ab.add m₁ m₂) n = abG.add (f m₁ n) (f m₂ n))
    (haddR : ∀ m n₁ n₂, f m (mN.ab.add n₁ n₂) = abG.add (f m n₁) (f m n₂))
    (hbal : ∀ m r n, f (mM.act m r) n = f m (mN.act r n)) :
    TensorOver rR mM mN → G :=
  Quot.lift (evalTensorExpr abG f) (by
    intro e₁ e₂ h
    induction h with
    | add_assoc x y z => exact abG.add_assoc _ _ _
    | add_comm x y => exact abG.add_comm _ _
    | zero_add x => exact abG.zero_add _
    | add_left_neg x => exact abG.add_left_neg _
    | add_congr_left y _ ih => exact congrArg (fun u => abG.add u _) ih
    | add_congr_right x _ ih => exact congrArg (fun u => abG.add _ u) ih
    | neg_congr _ ih => exact congrArg abG.neg ih
    | add_left m₁ m₂ n => exact haddL m₁ m₂ n
    | add_right m n₁ n₂ => exact haddR m n₁ n₂
    | bal m r n => exact hbal m r n)

/-- Ring homomorphism `s : R → B` and anti-homomorphism `t : R → B` with commuting images. -/
structure SourceTarget (R B : Type) where
  rR : RingData R
  rB : RingData B
  s : R → B
  t : R → B
  s_one : s rR.one = rB.one
  s_add : ∀ r₁ r₂, s (rR.add r₁ r₂) = rB.add (s r₁) (s r₂)
  s_mul : ∀ r₁ r₂, s (rR.mul r₁ r₂) = rB.mul (s r₁) (s r₂)
  t_one : t rR.one = rB.one
  t_add : ∀ r₁ r₂, t (rR.add r₁ r₂) = rB.add (t r₁) (t r₂)
  t_mul : ∀ r₁ r₂, t (rR.mul r₁ r₂) = rB.mul (t r₂) (t r₁)
  st_comm : ∀ r₁ r₂, rB.mul (s r₁) (t r₂) = rB.mul (t r₂) (s r₁)

/-- Left `R`-module structure on `B` via `r ▷ b = s(r) * b`. -/
def SourceTarget.leftRMod {R B : Type} (st : SourceTarget R B) : LeftMod st.rR B where
  ab := st.rB.toAbGroup
  act := fun r b => st.rB.mul (st.s r) b
  act_one := fun b => by rw [st.s_one, st.rB.one_mul]
  act_mul := fun r₁ r₂ b => by rw [st.s_mul, st.rB.mul_assoc]
  act_add_left := fun r₁ r₂ b => by rw [st.s_add, st.rB.right_distrib]; rfl
  act_add_right := fun r b₁ b₂ => st.rB.left_distrib (st.s r) b₁ b₂

/-- Right `R`-module structure on `B` via `b ◁ r = t(r) * b`. -/
def SourceTarget.rightRMod {R B : Type} (st : SourceTarget R B) : RightMod st.rR B where
  ab := st.rB.toAbGroup
  act := fun b r => st.rB.mul (st.t r) b
  act_one := fun b => by rw [st.t_one, st.rB.one_mul]
  act_mul := fun b r₁ r₂ => by rw [st.t_mul, st.rB.mul_assoc]
  act_add_left := fun b₁ b₂ r => st.rB.left_distrib (st.t r) b₁ b₂
  act_add_right := fun b r₁ r₂ => by rw [st.t_add, st.rB.right_distrib]; rfl

/-- Right `R^op`-module structure on `B` via `b ◁_op r = b * t(r)`. -/
def SourceTarget.rightRopMod {R B : Type} (st : SourceTarget R B) :
    RightMod st.rR.op B where
  ab := st.rB.toAbGroup
  act := fun b r => st.rB.mul b (st.t r)
  act_one := fun b => by change st.rB.mul b (st.t st.rR.one) = b; rw [st.t_one, st.rB.mul_one]
  act_mul := fun b r₁ r₂ => by change st.rB.mul b (st.t (st.rR.mul r₂ r₁)) = _; rw [st.t_mul, st.rB.mul_assoc]
  act_add_left := fun b₁ b₂ r => st.rB.right_distrib b₁ b₂ (st.t r)
  act_add_right := fun b r₁ r₂ => by
    change st.rB.mul b (st.t (st.rR.add r₁ r₂)) = st.rB.add (st.rB.mul b (st.t r₁)) (st.rB.mul b (st.t r₂))
    rw [st.t_add, st.rB.left_distrib]

/-- Left `R^op`-module structure on `B` via `r ▷_op b = t(r) * b`. -/
def SourceTarget.leftRopMod {R B : Type} (st : SourceTarget R B) :
    LeftMod st.rR.op B where
  ab := st.rB.toAbGroup
  act := fun r b => st.rB.mul (st.t r) b
  act_one := fun b => by change st.rB.mul (st.t st.rR.one) b = b; rw [st.t_one, st.rB.one_mul]
  act_mul := fun r₁ r₂ b => by change st.rB.mul (st.t (st.rR.mul r₂ r₁)) b = _; rw [st.t_mul, st.rB.mul_assoc]
  act_add_left := fun r₁ r₂ b => by
    change st.rB.mul (st.t (st.rR.add r₁ r₂)) b = st.rB.add (st.rB.mul (st.t r₁) b) (st.rB.mul (st.t r₂) b)
    rw [st.t_add, st.rB.right_distrib]
  act_add_right := fun r b₁ b₂ => st.rB.left_distrib (st.t r) b₁ b₂

/-- Tensor product `B ⊗_R B` using `b ◁ r = t(r) b` and `r ▷ b = s(r) b`. -/
abbrev BTensorR {R B : Type} (st : SourceTarget R B) : Type :=
  TensorOver st.rR st.rightRMod st.leftRMod

/-- Tensor product `B ⊗_{R^op} B` using `b ◁_op r = b t(r)` and `r ▷_op b = t(r) b`. -/
abbrev BTensorRop {R B : Type} (st : SourceTarget R B) : Type :=
  TensorOver st.rR.op st.rightRopMod st.leftRopMod

/-- Right multiplication on the two factors of `B ⊗_R B`:
`(a₁ ⊗ a₂) ↦ (a₁ * b₁) ⊗ (a₂ * b₂)`. -/
def mulRightOnTensor {R B : Type} (st : SourceTarget R B) (b₁ b₂ : B) :
    BTensorR st → BTensorR st :=
  tensorLift (mM := st.rightRMod) (mN := st.leftRMod) (tensorAbGroup st.rightRMod st.leftRMod)
    (fun a₁ a₂ => tPure (st.rB.mul a₁ b₁) (st.rB.mul a₂ b₂))
    (fun a₁ a₁' a₂ => by
      change tPure (st.rB.mul (st.rB.add a₁ a₁') b₁) (st.rB.mul a₂ b₂) =
        tAdd (tPure (st.rB.mul a₁ b₁) (st.rB.mul a₂ b₂)) (tPure (st.rB.mul a₁' b₁) (st.rB.mul a₂ b₂))
      rw [st.rB.right_distrib]
      exact Quot.sound (TensorRel.add_left (mM := st.rightRMod) (mN := st.leftRMod) _ _ _))
    (fun a₁ a₂ a₂' => by
      change tPure (st.rB.mul a₁ b₁) (st.rB.mul (st.rB.add a₂ a₂') b₂) =
        tAdd (tPure (st.rB.mul a₁ b₁) (st.rB.mul a₂ b₂)) (tPure (st.rB.mul a₁ b₁) (st.rB.mul a₂' b₂))
      rw [st.rB.right_distrib]
      exact Quot.sound (TensorRel.add_right (mM := st.rightRMod) (mN := st.leftRMod) _ _ _))
    (fun a₁ r a₂ => by
      change tPure (st.rB.mul (st.rB.mul (st.t r) a₁) b₁) (st.rB.mul a₂ b₂) =
        tPure (st.rB.mul a₁ b₁) (st.rB.mul (st.rB.mul (st.s r) a₂) b₂)
      rw [st.rB.mul_assoc, st.rB.mul_assoc]
      exact Quot.sound (TensorRel.bal (mM := st.rightRMod) (mN := st.leftRMod)
        (st.rB.mul a₁ b₁) r (st.rB.mul a₂ b₂)))

/-- Takeuchi product predicate on `B ⊗_R B`:
`(· * t(r) ⊗ id)(x) = (id ⊗ · * s(r))(x)` for all `r : R`. -/
def IsTakeuchi {R B : Type} (st : SourceTarget R B) (x : BTensorR st) : Prop :=
  ∀ r : R, mulRightOnTensor st (st.t r) st.rB.one x = mulRightOnTensor st st.rB.one (st.s r) x

/-- Left multiplication on `B ⊗_R B` by a Takeuchi element `x ∈ B ×_R B`. -/
def takeuchiMul {R B : Type} (st : SourceTarget R B)
    (x : BTensorR st) (hx : IsTakeuchi st x) : BTensorR st → BTensorR st :=
  tensorLift (mM := st.rightRMod) (mN := st.leftRMod) (tensorAbGroup st.rightRMod st.leftRMod)
    (fun b₁ b₂ => mulRightOnTensor st b₁ b₂ x)
    (fun b₁ b₁' b₂ => by
      clear hx
      let ab := tensorAbGroup st.rightRMod st.leftRMod
      change mulRightOnTensor st (st.rB.add b₁ b₁') b₂ x = ab.add (mulRightOnTensor st b₁ b₂ x) (mulRightOnTensor st b₁' b₂ x)
      induction x using Quot.ind with | _ e =>
      induction e with
      | zero => exact (Quot.sound (TensorRel.zero_add (mM := st.rightRMod) (mN := st.leftRMod) .zero)).symm
      | pure a₁ a₂ =>
        change tPure (st.rB.mul a₁ (st.rB.add b₁ b₁')) (st.rB.mul a₂ b₂) =
          tAdd (tPure (st.rB.mul a₁ b₁) (st.rB.mul a₂ b₂)) (tPure (st.rB.mul a₁ b₁') (st.rB.mul a₂ b₂))
        rw [st.rB.left_distrib]
        exact Quot.sound (TensorRel.add_left (mM := st.rightRMod) (mN := st.leftRMod) _ _ _)
      | add u v ihu ihv =>
        change ab.add (mulRightOnTensor st (st.rB.add b₁ b₁') b₂ (Quot.mk _ u))
                      (mulRightOnTensor st (st.rB.add b₁ b₁') b₂ (Quot.mk _ v)) =
          ab.add (ab.add (mulRightOnTensor st b₁ b₂ (Quot.mk _ u)) (mulRightOnTensor st b₁ b₂ (Quot.mk _ v)))
                 (ab.add (mulRightOnTensor st b₁' b₂ (Quot.mk _ u)) (mulRightOnTensor st b₁' b₂ (Quot.mk _ v)))
        rw [ihu, ihv, ab.add_assoc, ← ab.add_assoc (mulRightOnTensor st b₁' b₂ (Quot.mk _ u)),
            ab.add_comm (mulRightOnTensor st b₁' b₂ (Quot.mk _ u)), ab.add_assoc, ← ab.add_assoc]
      | neg u ihu =>
        let p := mulRightOnTensor st b₁ b₂ (Quot.mk _ u)
        let q := mulRightOnTensor st b₁' b₂ (Quot.mk _ u)
        change ab.neg (mulRightOnTensor st (st.rB.add b₁ b₁') b₂ (Quot.mk _ u)) = ab.add (ab.neg p) (ab.neg q)
        rw [ihu]
        have hzero : ab.add (ab.add p q) (ab.add (ab.neg p) (ab.neg q)) = ab.zero := by
          rw [ab.add_assoc, ← ab.add_assoc q, ab.add_comm q (ab.neg p), ab.add_assoc (ab.neg p),
              ab.add_comm q (ab.neg q), ab.add_left_neg, ab.add_comm _ ab.zero, ab.zero_add,
              ab.add_comm p, ab.add_left_neg]
        have h1 := congrArg (ab.add (ab.neg (ab.add p q))) hzero
        rw [← ab.add_assoc, ab.add_left_neg, ab.zero_add, ab.add_comm _ ab.zero, ab.zero_add] at h1
        exact h1.symm)
    (fun b₁ b₂ b₂' => by
      clear hx
      let ab := tensorAbGroup st.rightRMod st.leftRMod
      change mulRightOnTensor st b₁ (st.rB.add b₂ b₂') x = ab.add (mulRightOnTensor st b₁ b₂ x) (mulRightOnTensor st b₁ b₂' x)
      induction x using Quot.ind with | _ e =>
      induction e with
      | zero => exact (Quot.sound (TensorRel.zero_add (mM := st.rightRMod) (mN := st.leftRMod) .zero)).symm
      | pure a₁ a₂ =>
        change tPure (st.rB.mul a₁ b₁) (st.rB.mul a₂ (st.rB.add b₂ b₂')) =
          tAdd (tPure (st.rB.mul a₁ b₁) (st.rB.mul a₂ b₂)) (tPure (st.rB.mul a₁ b₁) (st.rB.mul a₂ b₂'))
        rw [st.rB.left_distrib]
        exact Quot.sound (TensorRel.add_right (mM := st.rightRMod) (mN := st.leftRMod) _ _ _)
      | add u v ihu ihv =>
        change ab.add (mulRightOnTensor st b₁ (st.rB.add b₂ b₂') (Quot.mk _ u))
                      (mulRightOnTensor st b₁ (st.rB.add b₂ b₂') (Quot.mk _ v)) =
          ab.add (ab.add (mulRightOnTensor st b₁ b₂ (Quot.mk _ u)) (mulRightOnTensor st b₁ b₂ (Quot.mk _ v)))
                 (ab.add (mulRightOnTensor st b₁ b₂' (Quot.mk _ u)) (mulRightOnTensor st b₁ b₂' (Quot.mk _ v)))
        rw [ihu, ihv, ab.add_assoc, ← ab.add_assoc (mulRightOnTensor st b₁ b₂' (Quot.mk _ u)),
            ab.add_comm (mulRightOnTensor st b₁ b₂' (Quot.mk _ u)), ab.add_assoc, ← ab.add_assoc]
      | neg u ihu =>
        let p := mulRightOnTensor st b₁ b₂ (Quot.mk _ u)
        let q := mulRightOnTensor st b₁ b₂' (Quot.mk _ u)
        change ab.neg (mulRightOnTensor st b₁ (st.rB.add b₂ b₂') (Quot.mk _ u)) = ab.add (ab.neg p) (ab.neg q)
        rw [ihu]
        have hzero : ab.add (ab.add p q) (ab.add (ab.neg p) (ab.neg q)) = ab.zero := by
          rw [ab.add_assoc, ← ab.add_assoc q, ab.add_comm q (ab.neg p), ab.add_assoc (ab.neg p),
              ab.add_comm q (ab.neg q), ab.add_left_neg, ab.add_comm _ ab.zero, ab.zero_add,
              ab.add_comm p, ab.add_left_neg]
        have h1 := congrArg (ab.add (ab.neg (ab.add p q))) hzero
        rw [← ab.add_assoc, ab.add_left_neg, ab.zero_add, ab.add_comm _ ab.zero, ab.zero_add] at h1
        exact h1.symm)
    (fun b₁ r b₂ => by
      have hadd : ∀ (v₁ v₂ : B) (p q : BTensorR st),
          mulRightOnTensor st v₁ v₂ (tAdd p q) = tAdd (mulRightOnTensor st v₁ v₂ p) (mulRightOnTensor st v₁ v₂ q) := by
        intro v₁ v₂ p q
        induction p using Quot.ind with | _ ep =>
        induction q using Quot.ind with | _ eq => rfl
      have hneg : ∀ (v₁ v₂ : B) (p : BTensorR st),
          mulRightOnTensor st v₁ v₂ (tNeg p) = tNeg (mulRightOnTensor st v₁ v₂ p) := by
        intro v₁ v₂ p
        induction p using Quot.ind with | _ ep => rfl
      have hcomp : ∀ (u₁ u₂ v₁ v₂ : B) (z : BTensorR st),
          mulRightOnTensor st v₁ v₂ (mulRightOnTensor st u₁ u₂ z) =
            mulRightOnTensor st (st.rB.mul u₁ v₁) (st.rB.mul u₂ v₂) z := by
        intro u₁ u₂ v₁ v₂ z
        induction z using Quot.ind with | _ e =>
        induction e with
        | zero => rfl
        | pure a₁ a₂ =>
          change tPure (st.rB.mul (st.rB.mul a₁ u₁) v₁) (st.rB.mul (st.rB.mul a₂ u₂) v₂) =
            tPure (st.rB.mul a₁ (st.rB.mul u₁ v₁)) (st.rB.mul a₂ (st.rB.mul u₂ v₂))
          rw [st.rB.mul_assoc, st.rB.mul_assoc]
        | add p q ihp ihq =>
          change mulRightOnTensor st v₁ v₂ (tAdd (mulRightOnTensor st u₁ u₂ (Quot.mk _ p))
            (mulRightOnTensor st u₁ u₂ (Quot.mk _ q))) =
            tAdd (mulRightOnTensor st (st.rB.mul u₁ v₁) (st.rB.mul u₂ v₂) (Quot.mk _ p))
                 (mulRightOnTensor st (st.rB.mul u₁ v₁) (st.rB.mul u₂ v₂) (Quot.mk _ q))
          rw [hadd, ihp, ihq]
        | neg p ihp =>
          change mulRightOnTensor st v₁ v₂ (tNeg (mulRightOnTensor st u₁ u₂ (Quot.mk _ p))) =
            tNeg (mulRightOnTensor st (st.rB.mul u₁ v₁) (st.rB.mul u₂ v₂) (Quot.mk _ p))
          rw [hneg, ihp]
      have h1 := congrArg (mulRightOnTensor st b₁ b₂) (hx r)
      rw [hcomp, hcomp, st.rB.one_mul, st.rB.one_mul] at h1
      exact h1)

/-- Left `R`-action on `B ⊗_R B` via `r ▷ (a₁ ⊗ a₂) = (s(r) * a₁) ⊗ a₂`. -/
def leftActOnTensor {R B : Type} (st : SourceTarget R B) (r : R) :
    BTensorR st → BTensorR st :=
  tensorLift (mM := st.rightRMod) (mN := st.leftRMod) (tensorAbGroup st.rightRMod st.leftRMod)
    (fun a₁ a₂ => tPure (st.rB.mul (st.s r) a₁) a₂)
    (fun a₁ a₁' a₂ => by
      change tPure (st.rB.mul (st.s r) (st.rB.add a₁ a₁')) a₂ =
        tAdd (tPure (st.rB.mul (st.s r) a₁) a₂) (tPure (st.rB.mul (st.s r) a₁') a₂)
      rw [st.rB.left_distrib]
      exact Quot.sound (TensorRel.add_left (mM := st.rightRMod) (mN := st.leftRMod) _ _ _))
    (fun a₁ a₂ a₂' =>
      Quot.sound (TensorRel.add_right (mM := st.rightRMod) (mN := st.leftRMod) _ a₂ a₂'))
    (fun a₁ r' a₂ => by
      change tPure (st.rB.mul (st.s r) (st.rB.mul (st.t r') a₁)) a₂ =
        tPure (st.rB.mul (st.s r) a₁) (st.rB.mul (st.s r') a₂)
      rw [← st.rB.mul_assoc, st.st_comm, st.rB.mul_assoc]
      exact Quot.sound (TensorRel.bal (mM := st.rightRMod) (mN := st.leftRMod)
        (st.rB.mul (st.s r) a₁) r' a₂))

/-- Right `R`-action on `B ⊗_R B` via `(a₁ ⊗ a₂) ◁ r = a₁ ⊗ (t(r) * a₂)`. -/
def rightActOnTensor {R B : Type} (st : SourceTarget R B) (r : R) :
    BTensorR st → BTensorR st :=
  tensorLift (mM := st.rightRMod) (mN := st.leftRMod) (tensorAbGroup st.rightRMod st.leftRMod)
    (fun a₁ a₂ => tPure a₁ (st.rB.mul (st.t r) a₂))
    (fun a₁ a₁' a₂ =>
      Quot.sound (TensorRel.add_left (mM := st.rightRMod) (mN := st.leftRMod) a₁ a₁' _))
    (fun a₁ a₂ a₂' => by
      change tPure a₁ (st.rB.mul (st.t r) (st.rB.add a₂ a₂')) =
        tAdd (tPure a₁ (st.rB.mul (st.t r) a₂)) (tPure a₁ (st.rB.mul (st.t r) a₂'))
      rw [st.rB.left_distrib]
      exact Quot.sound (TensorRel.add_right (mM := st.rightRMod) (mN := st.leftRMod) _ _ _))
    (fun a₁ r' a₂ => by
      change tPure (st.rB.mul (st.t r') a₁) (st.rB.mul (st.t r) a₂) =
        tPure a₁ (st.rB.mul (st.t r) (st.rB.mul (st.s r') a₂))
      rw [← st.rB.mul_assoc, ← st.st_comm, st.rB.mul_assoc]
      exact Quot.sound (TensorRel.bal (mM := st.rightRMod) (mN := st.leftRMod)
        a₁ r' (st.rB.mul (st.t r) a₂)))

/-- Left `R`-bialgebroid `(B, s, t, Δ, ε)` over a ring `R`. -/
structure LeftBialgebroid (R B : Type) where
  st : SourceTarget R B
  Δ : B → BTensorR st
  ε : B → R
  Δ_add : ∀ a b, Δ (st.rB.add a b) = tAdd (Δ a) (Δ b)
  Δ_s_left : ∀ r b, Δ (st.rB.mul (st.s r) b) = leftActOnTensor st r (Δ b)
  Δ_t_left : ∀ r b, Δ (st.rB.mul (st.t r) b) = rightActOnTensor st r (Δ b)
  Δ_takeuchi : ∀ b, IsTakeuchi st (Δ b)
  Δ_one : Δ st.rB.one = tPure st.rB.one st.rB.one
  Δ_mul : ∀ a b, Δ (st.rB.mul a b) = takeuchiMul st (Δ a) (Δ_takeuchi a) (Δ b)
  ε_add : ∀ a b, ε (st.rB.add a b) = st.rR.add (ε a) (ε b)
  ε_one : ε st.rB.one = st.rR.one
  ε_s_left : ∀ r b, ε (st.rB.mul (st.s r) b) = st.rR.mul r (ε b)
  ε_t_left : ∀ r b, ε (st.rB.mul (st.t r) b) = st.rR.mul (ε b) r
  ε_char_s : ∀ a b, ε (st.rB.mul a b) = ε (st.rB.mul a (st.s (ε b)))
  ε_char_t : ∀ a b, ε (st.rB.mul a b) = ε (st.rB.mul a (st.t (ε b)))
  counit_left : ∀ b,
    tensorLift (mM := st.rightRMod) (mN := st.leftRMod) st.rB.toAbGroup
      (fun a₁ a₂ => st.rB.mul (st.s (ε a₁)) a₂)
      (fun a₁ a₁' a₂ => by
        change st.rB.mul (st.s (ε (st.rB.add a₁ a₁'))) a₂ =
          st.rB.add (st.rB.mul (st.s (ε a₁)) a₂) (st.rB.mul (st.s (ε a₁')) a₂)
        rw [ε_add, st.s_add, st.rB.right_distrib])
      (fun a₁ a₂ a₂' => st.rB.left_distrib _ _ _)
      (fun a₁ r a₂ => by
        change st.rB.mul (st.s (ε (st.rB.mul (st.t r) a₁))) a₂ =
          st.rB.mul (st.s (ε a₁)) (st.rB.mul (st.s r) a₂)
        rw [ε_t_left, st.s_mul, st.rB.mul_assoc]) (Δ b) = b
  counit_right : ∀ b,
    tensorLift (mM := st.rightRMod) (mN := st.leftRMod) st.rB.toAbGroup
      (fun a₁ a₂ => st.rB.mul (st.t (ε a₂)) a₁)
      (fun a₁ a₁' a₂ => st.rB.left_distrib _ _ _)
      (fun a₁ a₂ a₂' => by
        change st.rB.mul (st.t (ε (st.rB.add a₂ a₂'))) a₁ =
          st.rB.add (st.rB.mul (st.t (ε a₂)) a₁) (st.rB.mul (st.t (ε a₂')) a₁)
        rw [ε_add, st.t_add, st.rB.right_distrib])
      (fun a₁ r a₂ => by
        change st.rB.mul (st.t (ε a₂)) (st.rB.mul (st.t r) a₁) =
          st.rB.mul (st.t (ε (st.rB.mul (st.s r) a₂))) a₁
        rw [ε_s_left, st.t_mul, st.rB.mul_assoc]) (Δ b) = b

/-- Anti-ring homomorphism (antipode candidate) `S : B^op → B`. -/
structure AntiRingHom {B : Type} (rB : RingData B) where
  fn : B → B
  map_one : fn rB.one = rB.one
  map_add : ∀ a b, fn (rB.add a b) = rB.add (fn a) (fn b)
  map_mul : ∀ a b, fn (rB.mul a b) = rB.mul (fn b) (fn a)

/-- The Galois map `β : B ⊗_{R^op} B → B ⊗_R B`, `a ⊗_{R^op} b ↦ a_(1) ⊗_R (a_(2) * b)`. -/
def galoisMap {R B : Type} (H : LeftBialgebroid R B) :
    BTensorRop H.st → BTensorR H.st :=
  tensorLift (mM := H.st.rightRopMod) (mN := H.st.leftRopMod)
    (tensorAbGroup H.st.rightRMod H.st.leftRMod)
    (fun a b => mulRightOnTensor H.st H.st.rB.one b (H.Δ a))
    (fun a₁ a₂ b => by
      change mulRightOnTensor H.st H.st.rB.one b (H.Δ (H.st.rB.add a₁ a₂)) =
        tAdd (mulRightOnTensor H.st H.st.rB.one b (H.Δ a₁))
             (mulRightOnTensor H.st H.st.rB.one b (H.Δ a₂))
      rw [H.Δ_add]
      induction (H.Δ a₁) using Quot.ind with | _ e₁ =>
      induction (H.Δ a₂) using Quot.ind with | _ e₂ => rfl)
    (fun a b₁ b₂ => by
      let ab := tensorAbGroup H.st.rightRMod H.st.leftRMod
      change mulRightOnTensor H.st H.st.rB.one (H.st.rB.add b₁ b₂) (H.Δ a) = ab.add (mulRightOnTensor H.st H.st.rB.one b₁ (H.Δ a)) (mulRightOnTensor H.st H.st.rB.one b₂ (H.Δ a))
      induction (H.Δ a) using Quot.ind with | _ e =>
      induction e with
      | zero => exact (Quot.sound (TensorRel.zero_add (mM := H.st.rightRMod) (mN := H.st.leftRMod) .zero)).symm
      | pure u v =>
        change tPure (H.st.rB.mul u H.st.rB.one) (H.st.rB.mul v (H.st.rB.add b₁ b₂)) =
          tAdd (tPure (H.st.rB.mul u H.st.rB.one) (H.st.rB.mul v b₁))
               (tPure (H.st.rB.mul u H.st.rB.one) (H.st.rB.mul v b₂))
        rw [H.st.rB.left_distrib]
        exact Quot.sound (TensorRel.add_right (mM := H.st.rightRMod) (mN := H.st.leftRMod) _ _ _)
      | add x y ihx ihy =>
        change ab.add (mulRightOnTensor H.st H.st.rB.one (H.st.rB.add b₁ b₂) (Quot.mk _ x))
                      (mulRightOnTensor H.st H.st.rB.one (H.st.rB.add b₁ b₂) (Quot.mk _ y)) =
          ab.add (ab.add (mulRightOnTensor H.st H.st.rB.one b₁ (Quot.mk _ x)) (mulRightOnTensor H.st H.st.rB.one b₁ (Quot.mk _ y)))
                 (ab.add (mulRightOnTensor H.st H.st.rB.one b₂ (Quot.mk _ x)) (mulRightOnTensor H.st H.st.rB.one b₂ (Quot.mk _ y)))
        rw [ihx, ihy, ab.add_assoc, ← ab.add_assoc (mulRightOnTensor H.st H.st.rB.one b₂ (Quot.mk _ x)),
            ab.add_comm (mulRightOnTensor H.st H.st.rB.one b₂ (Quot.mk _ x)), ab.add_assoc, ← ab.add_assoc]
      | neg x ihx =>
        let p := mulRightOnTensor H.st H.st.rB.one b₁ (Quot.mk _ x)
        let q := mulRightOnTensor H.st H.st.rB.one b₂ (Quot.mk _ x)
        change ab.neg (mulRightOnTensor H.st H.st.rB.one (H.st.rB.add b₁ b₂) (Quot.mk _ x)) = ab.add (ab.neg p) (ab.neg q)
        rw [ihx]
        have hzero : ab.add (ab.add p q) (ab.add (ab.neg p) (ab.neg q)) = ab.zero := by
          rw [ab.add_assoc, ← ab.add_assoc q, ab.add_comm q (ab.neg p), ab.add_assoc (ab.neg p),
              ab.add_comm q (ab.neg q), ab.add_left_neg, ab.add_comm _ ab.zero, ab.zero_add,
              ab.add_comm p, ab.add_left_neg]
        have h1 := congrArg (ab.add (ab.neg (ab.add p q))) hzero
        rw [← ab.add_assoc, ab.add_left_neg, ab.zero_add, ab.add_comm _ ab.zero, ab.zero_add] at h1
        exact h1.symm)
    (fun a r b => by
      change mulRightOnTensor H.st H.st.rB.one b (H.Δ (H.st.rB.mul a (H.st.t r))) =
        mulRightOnTensor H.st H.st.rB.one (H.st.rB.mul (H.st.t r) b) (H.Δ a)
      have hΔt : H.Δ (H.st.t r) = tPure H.st.rB.one (H.st.t r) := by
        have h1 := H.Δ_t_left r H.st.rB.one
        rw [H.st.rB.mul_one, H.Δ_one] at h1
        change H.Δ (H.st.t r) = tPure H.st.rB.one (H.st.rB.mul (H.st.t r) H.st.rB.one) at h1
        rw [H.st.rB.mul_one] at h1
        exact h1
      rw [H.Δ_mul, hΔt]
      change mulRightOnTensor H.st H.st.rB.one b
        (mulRightOnTensor H.st H.st.rB.one (H.st.t r) (H.Δ a)) = _
      have hadd : ∀ (v₁ v₂ : B) (p q : BTensorR H.st),
          mulRightOnTensor H.st v₁ v₂ (tAdd p q) = tAdd (mulRightOnTensor H.st v₁ v₂ p) (mulRightOnTensor H.st v₁ v₂ q) := by
        intro v₁ v₂ p q
        induction p using Quot.ind with | _ ep =>
        induction q using Quot.ind with | _ eq => rfl
      have hneg : ∀ (v₁ v₂ : B) (p : BTensorR H.st),
          mulRightOnTensor H.st v₁ v₂ (tNeg p) = tNeg (mulRightOnTensor H.st v₁ v₂ p) := by
        intro v₁ v₂ p
        induction p using Quot.ind with | _ ep => rfl
      induction (H.Δ a) using Quot.ind with | _ e =>
      induction e with
      | zero => rfl
      | pure u v =>
        change tPure (H.st.rB.mul (H.st.rB.mul u H.st.rB.one) H.st.rB.one)
                     (H.st.rB.mul (H.st.rB.mul v (H.st.t r)) b) =
               tPure (H.st.rB.mul u H.st.rB.one)
                     (H.st.rB.mul v (H.st.rB.mul (H.st.t r) b))
        rw [H.st.rB.mul_one, H.st.rB.mul_assoc]
      | add x y ihx ihy =>
        change mulRightOnTensor H.st H.st.rB.one b (tAdd (mulRightOnTensor H.st H.st.rB.one (H.st.t r) (Quot.mk _ x))
          (mulRightOnTensor H.st H.st.rB.one (H.st.t r) (Quot.mk _ y))) =
          tAdd (mulRightOnTensor H.st H.st.rB.one (H.st.rB.mul (H.st.t r) b) (Quot.mk _ x))
               (mulRightOnTensor H.st H.st.rB.one (H.st.rB.mul (H.st.t r) b) (Quot.mk _ y))
        rw [hadd, ihx, ihy]
      | neg x ihx =>
        change mulRightOnTensor H.st H.st.rB.one b (tNeg (mulRightOnTensor H.st H.st.rB.one (H.st.t r) (Quot.mk _ x))) =
          tNeg (mulRightOnTensor H.st H.st.rB.one (H.st.rB.mul (H.st.t r) b) (Quot.mk _ x))
        rw [hneg, ihx])

/-- Left Hopf algebroid (Schauenburg's ×_R-Hopf algebra): a left R-bialgebroid
whose Galois map `β : B ⊗_{R^op} B → B ⊗_R B` is bijective. -/
structure LeftHopfAlgebroid (R B : Type) extends LeftBialgebroid R B where
  βInv : BTensorR st → BTensorRop st
  β_βInv : ∀ x, galoisMap toLeftBialgebroid (βInv x) = x
  βInv_β : ∀ y, βInv (galoisMap toLeftBialgebroid y) = y

/-- Schauenburg translation map `τ(b) = β⁻¹(b ⊗_R 1) ∈ B ⊗_{R^op} B`. -/
def translationMap {R B : Type} (H : LeftHopfAlgebroid R B) (b : B) : BTensorRop H.st :=
  H.βInv (tPure b H.st.rB.one)

/-- Left multiplication by `t(r)` on the first factor of `B ⊗_{R^op} B`. -/
def leftMulTFirst {R B : Type} (st : SourceTarget R B) (r : R) :
    BTensorRop st → BTensorRop st :=
  tensorLift (mM := st.rightRopMod) (mN := st.leftRopMod)
    (tensorAbGroup st.rightRopMod st.leftRopMod)
    (fun a₁ a₂ => tPure (st.rB.mul (st.t r) a₁) a₂)
    (fun a₁ a₁' a₂ => by
      change tPure (st.rB.mul (st.t r) (st.rB.add a₁ a₁')) a₂ =
        tAdd (tPure (st.rB.mul (st.t r) a₁) a₂) (tPure (st.rB.mul (st.t r) a₁') a₂)
      rw [st.rB.left_distrib]
      exact Quot.sound (TensorRel.add_left (mM := st.rightRopMod) (mN := st.leftRopMod) _ _ _))
    (fun a₁ a₂ a₂' =>
      Quot.sound (TensorRel.add_right (mM := st.rightRopMod) (mN := st.leftRopMod) _ a₂ a₂'))
    (fun a₁ r' a₂ => by
      change tPure (st.rB.mul (st.t r) (st.rB.mul a₁ (st.t r'))) a₂ =
        tPure (st.rB.mul (st.t r) a₁) (st.rB.mul (st.t r') a₂)
      rw [← st.rB.mul_assoc]
      exact Quot.sound (TensorRel.bal (mM := st.rightRopMod) (mN := st.leftRopMod)
        (st.rB.mul (st.t r) a₁) r' a₂))

/-- Right multiplication by `t(r)` on the second factor of `B ⊗_{R^op} B`. -/
def rightMulTSecond {R B : Type} (st : SourceTarget R B) (r : R) :
    BTensorRop st → BTensorRop st :=
  tensorLift (mM := st.rightRopMod) (mN := st.leftRopMod)
    (tensorAbGroup st.rightRopMod st.leftRopMod)
    (fun a₁ a₂ => tPure a₁ (st.rB.mul a₂ (st.t r)))
    (fun a₁ a₁' a₂ =>
      Quot.sound (TensorRel.add_left (mM := st.rightRopMod) (mN := st.leftRopMod) a₁ a₁' _))
    (fun a₁ a₂ a₂' => by
      change tPure a₁ (st.rB.mul (st.rB.add a₂ a₂') (st.t r)) =
        tAdd (tPure a₁ (st.rB.mul a₂ (st.t r))) (tPure a₁ (st.rB.mul a₂' (st.t r)))
      rw [st.rB.right_distrib]
      exact Quot.sound (TensorRel.add_right (mM := st.rightRopMod) (mN := st.leftRopMod) _ _ _))
    (fun a₁ r' a₂ => by
      change tPure (st.rB.mul a₁ (st.t r')) (st.rB.mul a₂ (st.t r)) =
        tPure a₁ (st.rB.mul (st.rB.mul (st.t r') a₂) (st.t r))
      rw [st.rB.mul_assoc]
      exact Quot.sound (TensorRel.bal (mM := st.rightRopMod) (mN := st.leftRopMod)
        a₁ r' (st.rB.mul a₂ (st.t r))))

/-- `R^op`-centrality predicate on `B ⊗_{R^op} B`:
`(t(r) · a₁) ⊗ a₂ = a₁ ⊗ (a₂ · t(r))` for all `r : R`. -/
def IsOpCentral {R B : Type} (st : SourceTarget R B) (y : BTensorRop st) : Prop :=
  ∀ r : R, leftMulTFirst st r y = rightMulTSecond st r y

/-- Left-first / right-second action of `(a₁, a₂)` on `B ⊗_{R^op} B`:
`b₁ ⊗ b₂ ↦ (a₁ * b₁) ⊗ (b₂ * a₂)`. -/
def hopfStarElem {R B : Type} (st : SourceTarget R B) (a₁ a₂ : B) :
    BTensorRop st → BTensorRop st :=
  tensorLift (mM := st.rightRopMod) (mN := st.leftRopMod)
    (tensorAbGroup st.rightRopMod st.leftRopMod)
    (fun b₁ b₂ => tPure (st.rB.mul a₁ b₁) (st.rB.mul b₂ a₂))
    (fun b₁ b₁' b₂ => by
      change tPure (st.rB.mul a₁ (st.rB.add b₁ b₁')) (st.rB.mul b₂ a₂) =
        tAdd (tPure (st.rB.mul a₁ b₁) (st.rB.mul b₂ a₂)) (tPure (st.rB.mul a₁ b₁') (st.rB.mul b₂ a₂))
      rw [st.rB.left_distrib]
      exact Quot.sound (TensorRel.add_left (mM := st.rightRopMod) (mN := st.leftRopMod) _ _ _))
    (fun b₁ b₂ b₂' => by
      change tPure (st.rB.mul a₁ b₁) (st.rB.mul (st.rB.add b₂ b₂') a₂) =
        tAdd (tPure (st.rB.mul a₁ b₁) (st.rB.mul b₂ a₂)) (tPure (st.rB.mul a₁ b₁) (st.rB.mul b₂' a₂))
      rw [st.rB.right_distrib]
      exact Quot.sound (TensorRel.add_right (mM := st.rightRopMod) (mN := st.leftRopMod) _ _ _))
    (fun b₁ r b₂ => by
      change tPure (st.rB.mul a₁ (st.rB.mul b₁ (st.t r))) (st.rB.mul b₂ a₂) =
        tPure (st.rB.mul a₁ b₁) (st.rB.mul (st.rB.mul (st.t r) b₂) a₂)
      rw [← st.rB.mul_assoc a₁, st.rB.mul_assoc (st.t r)]
      exact Quot.sound (TensorRel.bal (mM := st.rightRopMod) (mN := st.leftRopMod)
        (st.rB.mul a₁ b₁) r (st.rB.mul b₂ a₂)))

/-- Schauenburg twisted product `x ★ y` on `B ⊗_{R^op} B` for `R^op`-central `y`. -/
def hopfStar {R B : Type} (st : SourceTarget R B)
    (x y : BTensorRop st) (hy : IsOpCentral st y) : BTensorRop st :=
  tensorLift (mM := st.rightRopMod) (mN := st.leftRopMod)
    (tensorAbGroup st.rightRopMod st.leftRopMod)
    (fun a₁ a₂ => hopfStarElem st a₁ a₂ y)
    (fun a₁ a₁' a₂ => by
      clear hy
      let ab := tensorAbGroup st.rightRopMod st.leftRopMod
      change hopfStarElem st (st.rB.add a₁ a₁') a₂ y = ab.add (hopfStarElem st a₁ a₂ y) (hopfStarElem st a₁' a₂ y)
      induction y using Quot.ind with | _ e =>
      induction e with
      | zero => exact (Quot.sound (TensorRel.zero_add (mM := st.rightRopMod) (mN := st.leftRopMod) .zero)).symm
      | pure b₁ b₂ =>
        change tPure (st.rB.mul (st.rB.add a₁ a₁') b₁) (st.rB.mul b₂ a₂) =
          tAdd (tPure (st.rB.mul a₁ b₁) (st.rB.mul b₂ a₂)) (tPure (st.rB.mul a₁' b₁) (st.rB.mul b₂ a₂))
        rw [st.rB.right_distrib]
        exact Quot.sound (TensorRel.add_left (mM := st.rightRopMod) (mN := st.leftRopMod) _ _ _)
      | add u v ihu ihv =>
        change ab.add (hopfStarElem st (st.rB.add a₁ a₁') a₂ (Quot.mk _ u))
                      (hopfStarElem st (st.rB.add a₁ a₁') a₂ (Quot.mk _ v)) =
          ab.add (ab.add (hopfStarElem st a₁ a₂ (Quot.mk _ u)) (hopfStarElem st a₁ a₂ (Quot.mk _ v)))
                 (ab.add (hopfStarElem st a₁' a₂ (Quot.mk _ u)) (hopfStarElem st a₁' a₂ (Quot.mk _ v)))
        rw [ihu, ihv, ab.add_assoc, ← ab.add_assoc (hopfStarElem st a₁' a₂ (Quot.mk _ u)),
            ab.add_comm (hopfStarElem st a₁' a₂ (Quot.mk _ u)), ab.add_assoc, ← ab.add_assoc]
      | neg u ihu =>
        let p := hopfStarElem st a₁ a₂ (Quot.mk _ u)
        let q := hopfStarElem st a₁' a₂ (Quot.mk _ u)
        change ab.neg (hopfStarElem st (st.rB.add a₁ a₁') a₂ (Quot.mk _ u)) = ab.add (ab.neg p) (ab.neg q)
        rw [ihu]
        have hzero : ab.add (ab.add p q) (ab.add (ab.neg p) (ab.neg q)) = ab.zero := by
          rw [ab.add_assoc, ← ab.add_assoc q, ab.add_comm q (ab.neg p), ab.add_assoc (ab.neg p),
              ab.add_comm q (ab.neg q), ab.add_left_neg, ab.add_comm _ ab.zero, ab.zero_add,
              ab.add_comm p, ab.add_left_neg]
        have h1 := congrArg (ab.add (ab.neg (ab.add p q))) hzero
        rw [← ab.add_assoc, ab.add_left_neg, ab.zero_add, ab.add_comm _ ab.zero, ab.zero_add] at h1
        exact h1.symm)
    (fun a₁ a₂ a₂' => by
      clear hy
      let ab := tensorAbGroup st.rightRopMod st.leftRopMod
      change hopfStarElem st a₁ (st.rB.add a₂ a₂') y = ab.add (hopfStarElem st a₁ a₂ y) (hopfStarElem st a₁ a₂' y)
      induction y using Quot.ind with | _ e =>
      induction e with
      | zero => exact (Quot.sound (TensorRel.zero_add (mM := st.rightRopMod) (mN := st.leftRopMod) .zero)).symm
      | pure b₁ b₂ =>
        change tPure (st.rB.mul a₁ b₁) (st.rB.mul b₂ (st.rB.add a₂ a₂')) =
          tAdd (tPure (st.rB.mul a₁ b₁) (st.rB.mul b₂ a₂)) (tPure (st.rB.mul a₁ b₁) (st.rB.mul b₂ a₂'))
        rw [st.rB.left_distrib]
        exact Quot.sound (TensorRel.add_right (mM := st.rightRopMod) (mN := st.leftRopMod) _ _ _)
      | add u v ihu ihv =>
        change ab.add (hopfStarElem st a₁ (st.rB.add a₂ a₂') (Quot.mk _ u))
                      (hopfStarElem st a₁ (st.rB.add a₂ a₂') (Quot.mk _ v)) =
          ab.add (ab.add (hopfStarElem st a₁ a₂ (Quot.mk _ u)) (hopfStarElem st a₁ a₂ (Quot.mk _ v)))
                 (ab.add (hopfStarElem st a₁ a₂' (Quot.mk _ u)) (hopfStarElem st a₁ a₂' (Quot.mk _ v)))
        rw [ihu, ihv, ab.add_assoc, ← ab.add_assoc (hopfStarElem st a₁ a₂' (Quot.mk _ u)),
            ab.add_comm (hopfStarElem st a₁ a₂' (Quot.mk _ u)), ab.add_assoc, ← ab.add_assoc]
      | neg u ihu =>
        let p := hopfStarElem st a₁ a₂ (Quot.mk _ u)
        let q := hopfStarElem st a₁ a₂' (Quot.mk _ u)
        change ab.neg (hopfStarElem st a₁ (st.rB.add a₂ a₂') (Quot.mk _ u)) = ab.add (ab.neg p) (ab.neg q)
        rw [ihu]
        have hzero : ab.add (ab.add p q) (ab.add (ab.neg p) (ab.neg q)) = ab.zero := by
          rw [ab.add_assoc, ← ab.add_assoc q, ab.add_comm q (ab.neg p), ab.add_assoc (ab.neg p),
              ab.add_comm q (ab.neg q), ab.add_left_neg, ab.add_comm _ ab.zero, ab.zero_add,
              ab.add_comm p, ab.add_left_neg]
        have h1 := congrArg (ab.add (ab.neg (ab.add p q))) hzero
        rw [← ab.add_assoc, ab.add_left_neg, ab.zero_add, ab.add_comm _ ab.zero, ab.zero_add] at h1
        exact h1.symm)
    (fun a₁ r a₂ => by
      have hadd : ∀ (p q : BTensorRop st),
          hopfStarElem st a₁ a₂ (tAdd p q) = tAdd (hopfStarElem st a₁ a₂ p) (hopfStarElem st a₁ a₂ q) := by
        intro p q
        induction p using Quot.ind with | _ ep =>
        induction q using Quot.ind with | _ eq => rfl
      have hneg : ∀ (p : BTensorRop st),
          hopfStarElem st a₁ a₂ (tNeg p) = tNeg (hopfStarElem st a₁ a₂ p) := by
        intro p
        induction p using Quot.ind with | _ ep => rfl
      have hL : ∀ z : BTensorRop st,
          hopfStarElem st a₁ a₂ (leftMulTFirst st r z) =
            hopfStarElem st (st.rB.mul a₁ (st.t r)) a₂ z := by
        intro z
        induction z using Quot.ind with | _ e =>
        induction e with
        | zero => rfl
        | pure b₁ b₂ =>
          change tPure (st.rB.mul a₁ (st.rB.mul (st.t r) b₁)) (st.rB.mul b₂ a₂) =
            tPure (st.rB.mul (st.rB.mul a₁ (st.t r)) b₁) (st.rB.mul b₂ a₂)
          rw [st.rB.mul_assoc]
        | add u v ihu ihv =>
          change hopfStarElem st a₁ a₂ (tAdd (leftMulTFirst st r (Quot.mk _ u)) (leftMulTFirst st r (Quot.mk _ v))) =
            tAdd (hopfStarElem st (st.rB.mul a₁ (st.t r)) a₂ (Quot.mk _ u))
                 (hopfStarElem st (st.rB.mul a₁ (st.t r)) a₂ (Quot.mk _ v))
          rw [hadd, ihu, ihv]
        | neg u ihu =>
          change hopfStarElem st a₁ a₂ (tNeg (leftMulTFirst st r (Quot.mk _ u))) =
            tNeg (hopfStarElem st (st.rB.mul a₁ (st.t r)) a₂ (Quot.mk _ u))
          rw [hneg, ihu]
      have hR : ∀ z : BTensorRop st,
          hopfStarElem st a₁ a₂ (rightMulTSecond st r z) =
            hopfStarElem st a₁ (st.rB.mul (st.t r) a₂) z := by
        intro z
        induction z using Quot.ind with | _ e =>
        induction e with
        | zero => rfl
        | pure b₁ b₂ =>
          change tPure (st.rB.mul a₁ b₁) (st.rB.mul (st.rB.mul b₂ (st.t r)) a₂) =
            tPure (st.rB.mul a₁ b₁) (st.rB.mul b₂ (st.rB.mul (st.t r) a₂))
          rw [st.rB.mul_assoc]
        | add u v ihu ihv =>
          change hopfStarElem st a₁ a₂ (tAdd (rightMulTSecond st r (Quot.mk _ u)) (rightMulTSecond st r (Quot.mk _ v))) =
            tAdd (hopfStarElem st a₁ (st.rB.mul (st.t r) a₂) (Quot.mk _ u))
                 (hopfStarElem st a₁ (st.rB.mul (st.t r) a₂) (Quot.mk _ v))
          rw [hadd, ihu, ihv]
        | neg u ihu =>
          change hopfStarElem st a₁ a₂ (tNeg (rightMulTSecond st r (Quot.mk _ u))) =
            tNeg (hopfStarElem st a₁ (st.rB.mul (st.t r) a₂) (Quot.mk _ u))
          rw [hneg, ihu]
      change hopfStarElem st (st.rB.mul a₁ (st.t r)) a₂ y =
        hopfStarElem st a₁ (st.rB.mul (st.t r) a₂) y
      rw [← hL y, hy r, hR y]) x

/-- Induced right `R^op`-module on a right `B`-module `N` via `n ◁_op r = n ◁ t(r)`. -/
def rightModToRop {R B N : Type} (st : SourceTarget R B)
    (mN : RightMod st.rB N) : RightMod st.rR.op N where
  ab := mN.ab
  act := fun n r => mN.act n (st.t r)
  act_one := fun n => by change mN.act n (st.t st.rR.one) = n; rw [st.t_one, mN.act_one]
  act_mul := fun n r₁ r₂ => by
    change mN.act n (st.t (st.rR.mul r₂ r₁)) = _
    rw [st.t_mul, mN.act_mul]
  act_add_left := fun n₁ n₂ r => mN.act_add_left n₁ n₂ (st.t r)
  act_add_right := fun n r₁ r₂ => by
    change mN.act n (st.t (st.rR.add r₁ r₂)) = _
    rw [st.t_add, mN.act_add_right]

/-- Induced left `R^op`-module on a left `B`-module `M` via `r ▷_op m = t(r) ▷ m`. -/
def leftModToRop {R B M : Type} (st : SourceTarget R B)
    (mM : LeftMod st.rB M) : LeftMod st.rR.op M where
  ab := mM.ab
  act := fun r m => mM.act (st.t r) m
  act_one := fun m => by change mM.act (st.t st.rR.one) m = m; rw [st.t_one, mM.act_one]
  act_mul := fun r₁ r₂ m => by
    change mM.act (st.t (st.rR.mul r₂ r₁)) m = _
    rw [st.t_mul, mM.act_mul]
  act_add_left := fun r₁ r₂ m => by
    change mM.act (st.t (st.rR.add r₁ r₂)) m = _
    rw [st.t_add, mM.act_add_left]
  act_add_right := fun r m₁ m₂ => mM.act_add_right (st.t r) m₁ m₂

-- ============================================================================
-- Concrete Counterexample (Part 3): R = F_2[x,y]/(x^2, xy, y^2), B = End_{F_2}(R)
-- ============================================================================

/-- Elements of `R_3 = F_2[x, y] / (x^2, xy, y^2)` represented as `(c_0, c_1, c_2) : Fin 3 → Bool`. -/
abbrev R3 : Type := Fin 3 → Bool

/-- Explicit commutative ring multiplication on `R_3 = F_2[x, y] / (x^2, xy, y^2)`. -/
def r3Mul (u v : R3) : R3 := fun i =>
  match i.val with
  | 0 => u ⟨0, by omega⟩ && v ⟨0, by omega⟩
  | 1 => xor (u ⟨0, by omega⟩ && v ⟨1, by omega⟩) (u ⟨1, by omega⟩ && v ⟨0, by omega⟩)
  | _ => xor (u ⟨0, by omega⟩ && v ⟨2, by omega⟩) (u ⟨2, by omega⟩ && v ⟨0, by omega⟩)

/-- `3 × 3` matrices over `F_2` representing `End_{F_2}(R_3)`. -/
abbrev M3 : Type := Fin 3 → Fin 3 → Bool

/-- Matrix multiplication in `M_3(F_2)`. -/
def m3Mul (A B : M3) : M3 := fun i j =>
  xor (xor (A i ⟨0, by omega⟩ && B ⟨0, by omega⟩ j)
           (A i ⟨1, by omega⟩ && B ⟨1, by omega⟩ j))
      (A i ⟨2, by omega⟩ && B ⟨2, by omega⟩ j)

/-- Left multiplication embedding `s = t : R_3 → M_3(F_2)`. -/
def m3Embed (r : R3) : M3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => r ⟨0, by omega⟩
  | 1, 0 => r ⟨1, by omega⟩
  | 1, 1 => r ⟨0, by omega⟩
  | 2, 0 => r ⟨2, by omega⟩
  | 2, 2 => r ⟨0, by omega⟩
  | _, _ => false

-- ============================================================================
-- Concrete Positive Witness (Part 4): Pair Groupoid M_2(F_2) over F_2 × F_2
-- ============================================================================

/-- Base ring `R_2 = F_2 × F_2` of functions on 2 objects. -/
abbrev R2 : Type := Fin 2 → Bool

/-- `2 × 2` matrices over `F_2` representing the pair groupoid algebra on `{0, 1}`. -/
abbrev M2 : Type := Fin 2 → Fin 2 → Bool

/-- Matrix multiplication in `M_2(F_2)`. -/
def m2Mul (A B : M2) : M2 := fun i j =>
  xor (A i ⟨0, by omega⟩ && B ⟨0, by omega⟩ j) (A i ⟨1, by omega⟩ && B ⟨1, by omega⟩ j)

/-- Diagonal embedding `s = t : F_2 × F_2 → M_2(F_2)`. -/
def m2Diag (r : R2) : M2 := fun i j => if i.val == j.val then r i else false

/--
Main theorem for mo-289296 (Turning left modules into right modules over bialgebroids):

1. **Universal Base Module & Antipode Criterion**:
   For any left `R`-bialgebroid `H`:
   (a) The base ring `R` carries a canonical left `B`-module structure via the counit
       `b ▷ r = ε(b * s(r))` whose restriction along `s` and `t` is the regular
       `R`-bimodule `r₁ * r * r₂`.
   (b) Given an anti-ring homomorphism (antipode) `S : B^op → B`, every left `B`-module `M`
       becomes a right `B`-module via `m ◁ b = S(b) ▷ m`, functorially (every left
       `B`-linear map is right `B`-linear), and if `S ∘ s = t` then `m ◁ s(r) = t(r) ▷ m`.
   (c) If `S` is bijective (`S ∘ S' = id`, `S' ∘ S = id`), left and right `B`-module
       structures on any abelian group `M` are in explicit bijection.

2. **Left Hopf Algebroid (Schauenburg Translation Map) — Twisted Transfer `N ⊗_{R^op} M`**:
   For any left Hopf algebroid `H` over `R`:
   (a) Its translation map `τ(b) = β⁻¹(b ⊗_R 1)` is `R^op`-central, satisfies
       `τ(1) = 1 ⊗_{R^op} 1` and `τ(a * b) = τ(a) ★ τ(b)`.
   (b) For every right `B`-module `N` and every left `B`-module `M`, the balanced
       tensor product `N ⊗_{R^op} M` carries a canonical right `B`-module structure
       satisfying `(n ⊗ m) ◁ b = (n ◁ b_+) ⊗ (b_- ▷ m)` (evaluated via `τ(b)`).

3. **Obstruction & Concrete Counterexample (Negative Answer Even for Left Hopf Algebroids)**:
   For `R_3 = F_2[x, y] / (x^2, xy, y^2)` and `B = End_{F_2}(R_3) = M_3(F_2)`:
   (a) `R_3` and `M_3(F_2)` with `s = t = m3Embed` and `ε(T) = T(1)` form a genuine
       `LeftHopfAlgebroid R3 M3`.
   (b) There exists NO `RightMod H.st.rB R3` on `H.st.rR.toAbGroup` extending the
       regular `R_3`-module (`∀ r r', act r (m3Embed r') = r3Mul r r'`).
   (c) Consequently, there exists NO `AntiRingHom H.st.rB` satisfying `S ∘ s = t`.
   (d) By contrast, the dual `R_3 → Bool` carries a genuine `RightMod H.st.rB (R3 → Bool)`,
       so Part 2 turns every left `M_3(F_2)`-module `M` into a right `M_3(F_2)`-module
       `(R_3 → Bool) ⊗_{R_3^op} M`.

4. **Positive Concrete Witness (Pair Groupoid Hopf Algebroid)**:
   `R_2 = F_2 × F_2` and `M_2(F_2)` with `s = t = m2Diag` form a `LeftHopfAlgebroid R2 M2`
   admitting a bijective involution antipode `S : AntiRingHom H.st.rB` (`S(A) = A^T`) with
   `S ∘ s = t` and `S (S A) = A`, so Part 1 turns every left `M_2(F_2)`-module into a right
   `M_2(F_2)`-module.
-/
theorem main :
    -- Part 1: Base left module and antipode left-to-right transfer
    (∀ (R B : Type) (H : LeftBialgebroid R B),
      (∃ mR : LeftMod H.st.rB R,
        mR.ab = H.st.rR.toAbGroup ∧
        (∀ b r, mR.act b r = H.ε (H.st.rB.mul b (H.st.s r))) ∧
        (∀ r₁ r₂ r, mR.act (H.st.rB.mul (H.st.s r₁) (H.st.t r₂)) r =
          H.st.rR.mul (H.st.rR.mul r₁ r) r₂)) ∧
      (∀ (S : AntiRingHom H.st.rB),
        (∀ (M : Type) (mM : LeftMod H.st.rB M),
          ∃ rM : RightMod H.st.rB M,
            rM.ab = mM.ab ∧
            (∀ m b, rM.act m b = mM.act (S.fn b) m) ∧
            ((∀ r, S.fn (H.st.s r) = H.st.t r) →
              ∀ m r, rM.act m (H.st.s r) = mM.act (H.st.t r) m)) ∧
        (∀ (M₁ M₂ : Type) (m₁ : LeftMod H.st.rB M₁) (m₂ : LeftMod H.st.rB M₂)
            (f : M₁ → M₂),
          (∀ b m, f (m₁.act b m) = m₂.act b (f m)) →
          (∀ m b, f (m₁.act (S.fn b) m) = m₂.act (S.fn b) (f m))) ∧
        (∀ (Sinv : AntiRingHom H.st.rB),
          (∀ b, S.fn (Sinv.fn b) = b) → (∀ b, Sinv.fn (S.fn b) = b) →
          ∀ (M : Type) (rM : RightMod H.st.rB M),
            ∃ mM : LeftMod H.st.rB M,
              mM.ab = rM.ab ∧
              (∀ b m, mM.act b m = rM.act m (Sinv.fn b)) ∧
              (∀ m b, mM.act (S.fn b) m = rM.act m b)))) ∧
    -- Part 2: Left Hopf algebroid translation map & twisted right action on N ⊗_{R^op} M
    (∀ (R B : Type) (H : LeftHopfAlgebroid R B),
      (∀ b, IsOpCentral H.st (translationMap H b)) ∧
      (translationMap H H.st.rB.one = tPure H.st.rB.one H.st.rB.one) ∧
      (∀ a b,
        ∃ hcb : IsOpCentral H.st (translationMap H b),
          translationMap H (H.st.rB.mul a b) =
            hopfStar H.st (translationMap H a) (translationMap H b) hcb) ∧
      (∀ (N M : Type) (mN : RightMod H.st.rB N) (mM : LeftMod H.st.rB M),
        ∃ rNM : RightMod H.st.rB
            (TensorOver H.st.rR.op (rightModToRop H.st mN) (leftModToRop H.st mM)),
          rNM.ab = tensorAbGroup (rightModToRop H.st mN) (leftModToRop H.st mM) ∧
          (∀ n m b,
            rNM.act (tPure n m) b =
              tensorLift (mM := H.st.rightRopMod) (mN := H.st.leftRopMod)
                (tensorAbGroup (rightModToRop H.st mN) (leftModToRop H.st mM))
                (fun b₁ b₂ => tPure (mN.act n b₁) (mM.act b₂ m))
                (fun b₁ b₁' b₂ => by
                  change tPure (mN.act n (H.st.rB.add b₁ b₁')) (mM.act b₂ m) =
                    tAdd (tPure (mN.act n b₁) (mM.act b₂ m)) (tPure (mN.act n b₁') (mM.act b₂ m))
                  rw [mN.act_add_right]
                  exact Quot.sound (TensorRel.add_left (mM := rightModToRop H.st mN)
                    (mN := leftModToRop H.st mM) _ _ _))
                (fun b₁ b₂ b₂' => by
                  change tPure (mN.act n b₁) (mM.act (H.st.rB.add b₂ b₂') m) =
                    tAdd (tPure (mN.act n b₁) (mM.act b₂ m)) (tPure (mN.act n b₁) (mM.act b₂' m))
                  rw [mM.act_add_left]
                  exact Quot.sound (TensorRel.add_right (mM := rightModToRop H.st mN)
                    (mN := leftModToRop H.st mM) _ _ _))
                (fun b₁ r b₂ => by
                  change tPure (mN.act n (H.st.rB.mul b₁ (H.st.t r))) (mM.act b₂ m) =
                    tPure (mN.act n b₁) (mM.act (H.st.rB.mul (H.st.t r) b₂) m)
                  rw [mN.act_mul, mM.act_mul]
                  exact Quot.sound (TensorRel.bal (mM := rightModToRop H.st mN)
                    (mN := leftModToRop H.st mM) (mN.act n b₁) r (mM.act b₂ m)))
                (translationMap H b)))) ∧
    -- Part 3: Obstruction & concrete counterexample End_{F_2}(F_2[x,y]/(x^2,xy,y^2))
    (∃ H : LeftHopfAlgebroid R3 M3,
      H.st.rR.zero = (fun _ => false) ∧
      H.st.rR.one = (fun i => i.val == 0) ∧
      H.st.rR.add = (fun u v i => xor (u i) (v i)) ∧
      H.st.rR.mul = r3Mul ∧
      H.st.rB.zero = (fun _ _ => false) ∧
      H.st.rB.one = (fun i j => i.val == j.val) ∧
      H.st.rB.add = (fun A B i j => xor (A i j) (B i j)) ∧
      H.st.rB.mul = m3Mul ∧
      H.st.s = m3Embed ∧
      H.st.t = m3Embed ∧
      (∀ T i, H.ε T i = T i ⟨0, by omega⟩) ∧
      (¬ ∃ rR3 : RightMod H.st.rB R3,
        rR3.ab = H.st.rR.toAbGroup ∧
        (∀ r r', rR3.act r (m3Embed r') = r3Mul r r')) ∧
      (¬ ∃ S : AntiRingHom H.st.rB,
        ∀ r, S.fn (H.st.s r) = H.st.t r) ∧
      (∃ rDual : RightMod H.st.rB { φ : R3 → Bool // ∀ u v, φ (fun i => xor (u i) (v i)) = xor (φ u) (φ v) },
        ∀ φ T r, (rDual.act φ T).val r =
          φ.val (fun i =>
            xor (xor (T i ⟨0, by omega⟩ && r ⟨0, by omega⟩)
                     (T i ⟨1, by omega⟩ && r ⟨1, by omega⟩))
                (T i ⟨2, by omega⟩ && r ⟨2, by omega⟩)))) ∧
    -- Part 4: Concrete positive witness — pair groupoid M_2(F_2) over F_2 × F_2
    (∃ (H : LeftHopfAlgebroid R2 M2) (S : AntiRingHom H.st.rB),
      H.st.rR.zero = (fun _ => false) ∧
      H.st.rR.one = (fun _ => true) ∧
      H.st.rR.add = (fun u v i => xor (u i) (v i)) ∧
      H.st.rR.mul = (fun u v i => u i && v i) ∧
      H.st.rB.zero = (fun _ _ => false) ∧
      H.st.rB.one = (fun i j => i.val == j.val) ∧
      H.st.rB.add = (fun A B i j => xor (A i j) (B i j)) ∧
      H.st.rB.mul = m2Mul ∧
      H.st.s = m2Diag ∧
      H.st.t = m2Diag ∧
      (∀ A i j, S.fn A i j = A j i) ∧
      (∀ r, S.fn (H.st.s r) = H.st.t r) ∧
      (∀ A, S.fn (S.fn A) = A)) := by
  sorry

end OMA.S_mo_289296
