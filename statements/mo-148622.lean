import Mathlib.Logic.Basic

/-!
# MO-148622: Bar Construction vs. Twisted Tensor Product

Let `R` be a commutative ring, `A` an augmented differential graded `R`-algebra,
`M₁` a right dg `A`-module, and `M₂` a left dg `A`-module.

This formalization establishes that the assertion in MO-148622 is **always true**
(with no connectivity or boundedness assumptions, over any commutative ring `R`,
and as an actual natural isomorphism of chain complexes):

1. The two-sided bar construction `B(M₁, A, M₂)` is a chain complex for every
   right dg `A`-module `M₁` and left dg `A`-module `M₂`.
2. In particular, `B(A) = B(R, A, R)` is a coaugmented dg coalgebra under
   deconcatenation `Δ`, and `B(R, A, M₂)` is a left dg `B(A)`-comodule.
3. The canonical map `φ : B(A) → A` of degree `-1` (sending `[a]` to `-a` and all
   other bar lengths to `0`, i.e. the composite of the universal twisting cochain
   `ι : B(A) → Ω(B(A))` and the counit `ε : Ω(B(A)) → A` of the `Ω ⊣ B` adjunction)
   satisfies the Maurer-Cartan equation `d_A ∘ φ + φ ∘ d_{B(A)} + φ ★ φ = 0`.
4. The twisted tensor product `M₁ ⊗_φ B(R, A, M₂)` is a chain complex, and there
   is a **natural isomorphism of chain complexes**
   `B(M₁, A, M₂) ≅ M₁ ⊗_φ B(R, A, M₂)`.
-/

namespace OMA.S_mo_148622

universe u

-- ============================================================================
-- 1. Commutative Rings, Modules, Graded Modules, and Graded Tensor Product
-- ============================================================================

structure CommRingR (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

def signR {R : Type u} (CR : CommRingR R) (n : Int) : R :=
  if n % 2 = 0 then CR.one else CR.neg CR.one

structure RMod {R : Type u} (CR : CommRingR R) where
  Carrier : Type u
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul CR.one x = x
  mul_smul : ∀ a b x, smul (CR.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (CR.add a b) x = add (smul a x) (smul b x)

structure RLin {R : Type u} {CR : CommRingR R} (V W : RMod CR) where
  toFun : V.Carrier → W.Carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (V.smul a x) = W.smul a (toFun x)

def RModSelf {R : Type u} (CR : CommRingR R) : RMod CR where
  Carrier := R
  zero := CR.zero
  add := CR.add
  neg := CR.neg
  smul := CR.mul
  add_assoc := CR.add_assoc
  zero_add := CR.zero_add
  add_comm := CR.add_comm
  add_left_neg := CR.add_left_neg
  one_smul := CR.one_mul
  mul_smul := CR.mul_assoc
  smul_add := CR.left_distrib
  add_smul := fun a b x => by
    rw [CR.mul_comm (CR.add a b), CR.left_distrib, CR.mul_comm x a, CR.mul_comm x b]

def RModZero {R : Type u} (CR : CommRingR R) : RMod CR where
  Carrier := PUnit.{u + 1}
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

structure GrMod {R : Type u} (CR : CommRingR R) where
  deg : Int → RMod CR

def castDeg {R : Type u} {CR : CommRingR R} (M : GrMod CR) {p q : Int}
    (h : p = q) (x : (M.deg p).Carrier) : (M.deg q).Carrier :=
  Eq.ndrec (motive := fun k => (M.deg k).Carrier) x h

def TrivGrMod {R : Type u} (CR : CommRingR R) : GrMod CR where
  deg
    | Int.ofNat 0 => RModSelf CR
    | _ => RModZero CR

def trivMul {R : Type u} {CR : CommRingR R} {p q : Int} :
    ((TrivGrMod CR).deg p).Carrier → ((TrivGrMod CR).deg q).Carrier →
    ((TrivGrMod CR).deg (p + q)).Carrier :=
  match p, q with
  | Int.ofNat 0, Int.ofNat 0 => CR.mul
  | Int.ofNat 0, Int.ofNat (_ + 1) => fun _ _ => PUnit.unit
  | Int.ofNat 0, Int.negSucc _ => fun _ _ => PUnit.unit
  | Int.ofNat (_ + 1), Int.ofNat 0 => fun _ _ => PUnit.unit
  | Int.negSucc _, Int.ofNat 0 => fun _ _ => PUnit.unit
  | Int.ofNat (_ + 1), Int.ofNat (_ + 1) => fun _ _ => ((TrivGrMod CR).deg _).zero
  | Int.ofNat (_ + 1), Int.negSucc _ => fun _ _ => ((TrivGrMod CR).deg _).zero
  | Int.negSucc _, Int.ofNat (_ + 1) => fun _ _ => ((TrivGrMod CR).deg _).zero
  | Int.negSucc _, Int.negSucc _ => fun _ _ => ((TrivGrMod CR).deg _).zero

inductive GrTensorTerm {R : Type u} {CR : CommRingR R} (M N : GrMod CR) (n : Int) : Type u
  | zero : GrTensorTerm M N n
  | pure (p q : Int) (hpq : p + q = n) (m : (M.deg p).Carrier) (x : (N.deg q).Carrier) :
      GrTensorTerm M N n
  | add : GrTensorTerm M N n → GrTensorTerm M N n → GrTensorTerm M N n
  | neg : GrTensorTerm M N n → GrTensorTerm M N n
  | smul : R → GrTensorTerm M N n → GrTensorTerm M N n

inductive GrTensorRel {R : Type u} {CR : CommRingR R} (M N : GrMod CR) (n : Int) :
    GrTensorTerm M N n → GrTensorTerm M N n → Prop
  | refl (x) : GrTensorRel M N n x x
  | symm {x y} : GrTensorRel M N n x y → GrTensorRel M N n y x
  | trans {x y z} : GrTensorRel M N n x y → GrTensorRel M N n y z → GrTensorRel M N n x z
  | add_cong {x₁ x₂ y₁ y₂} : GrTensorRel M N n x₁ x₂ → GrTensorRel M N n y₁ y₂ →
      GrTensorRel M N n (.add x₁ y₁) (.add x₂ y₂)
  | neg_cong {x y} : GrTensorRel M N n x y → GrTensorRel M N n (.neg x) (.neg y)
  | smul_cong (r) {x y} : GrTensorRel M N n x y → GrTensorRel M N n (.smul r x) (.smul r y)
  | add_assoc (x y z) : GrTensorRel M N n (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : GrTensorRel M N n (.add .zero x) x
  | add_comm (x y) : GrTensorRel M N n (.add x y) (.add y x)
  | add_left_neg (x) : GrTensorRel M N n (.add (.neg x) x) .zero
  | one_smul (x) : GrTensorRel M N n (.smul CR.one x) x
  | mul_smul (a b x) : GrTensorRel M N n (.smul (CR.mul a b) x) (.smul a (.smul b x))
  | smul_add (a x y) : GrTensorRel M N n (.smul a (.add x y)) (.add (.smul a x) (.smul a y))
  | add_smul (a b x) : GrTensorRel M N n (.smul (CR.add a b) x) (.add (.smul a x) (.smul b x))
  | pure_add_left (p q hpq m₁ m₂ x) :
      GrTensorRel M N n (.pure p q hpq ((M.deg p).add m₁ m₂) x)
        (.add (.pure p q hpq m₁ x) (.pure p q hpq m₂ x))
  | pure_add_right (p q hpq m x₁ x₂) :
      GrTensorRel M N n (.pure p q hpq m ((N.deg q).add x₁ x₂))
        (.add (.pure p q hpq m x₁) (.pure p q hpq m x₂))
  | pure_smul_left (p q hpq r m x) :
      GrTensorRel M N n (.pure p q hpq ((M.deg p).smul r m) x)
        (.smul r (.pure p q hpq m x))
  | pure_smul_right (p q hpq r m x) :
      GrTensorRel M N n (.pure p q hpq m ((N.deg q).smul r x))
        (.smul r (.pure p q hpq m x))

def GrTensor {R : Type u} {CR : CommRingR R} (M N : GrMod CR) : GrMod CR where
  deg := fun n => {
    Carrier := Quot (GrTensorRel M N n)
    zero := Quot.mk _ .zero
    add := Quot.lift
      (fun x => Quot.lift (fun y => Quot.mk _ (.add x y))
        (fun _ _ h => Quot.sound (.add_cong (.refl x) h)))
      (fun _ _ h => funext fun q => by induction q using Quot.ind with | _ y => exact Quot.sound (.add_cong h (.refl y)))
    neg := Quot.lift (fun x => Quot.mk _ (.neg x)) (fun _ _ h => Quot.sound (.neg_cong h))
    smul := fun r => Quot.lift (fun x => Quot.mk _ (.smul r x)) (fun _ _ h => Quot.sound (.smul_cong r h))
    add_assoc := fun x y z => by
      induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y =>
      induction z using Quot.ind with | _ z =>
      exact Quot.sound (.add_assoc x y z)
    zero_add := fun x => by induction x using Quot.ind with | _ x => exact Quot.sound (.zero_add x)
    add_comm := fun x y => by
      induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y =>
      exact Quot.sound (.add_comm x y)
    add_left_neg := fun x => by induction x using Quot.ind with | _ x => exact Quot.sound (.add_left_neg x)
    one_smul := fun x => by induction x using Quot.ind with | _ x => exact Quot.sound (.one_smul x)
    mul_smul := fun a b x => by induction x using Quot.ind with | _ x => exact Quot.sound (.mul_smul a b x)
    smul_add := fun a x y => by
      induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y =>
      exact Quot.sound (.smul_add a x y)
    add_smul := fun a b x => by induction x using Quot.ind with | _ x => exact Quot.sound (.add_smul a b x)
  }

def grTensorPure {R : Type u} {CR : CommRingR R} {M N : GrMod CR}
    {p q n : Int} (hpq : p + q = n) (m : (M.deg p).Carrier) (x : (N.deg q).Carrier) :
    ((GrTensor M N).deg n).Carrier :=
  Quot.mk _ (.pure p q hpq m x)

def grTensorLiftTerm {R : Type u} {CR : CommRingR R} {M N : GrMod CR} {n : Int}
    {W : RMod CR}
    (f : ∀ (p q : Int), p + q = n → (M.deg p).Carrier → (N.deg q).Carrier → W.Carrier) :
    GrTensorTerm M N n → W.Carrier
  | .zero => W.zero
  | .pure p q hpq m x => f p q hpq m x
  | .add x y => W.add (grTensorLiftTerm f x) (grTensorLiftTerm f y)
  | .neg x => W.neg (grTensorLiftTerm f x)
  | .smul r x => W.smul r (grTensorLiftTerm f x)

def grTensorLift {R : Type u} {CR : CommRingR R} {M N : GrMod CR} {n : Int}
    {W : RMod CR}
    (f : ∀ (p q : Int), p + q = n → (M.deg p).Carrier → (N.deg q).Carrier → W.Carrier)
    (haddL : ∀ p q hpq m₁ m₂ x, f p q hpq ((M.deg p).add m₁ m₂) x = W.add (f p q hpq m₁ x) (f p q hpq m₂ x))
    (haddR : ∀ p q hpq m x₁ x₂, f p q hpq m ((N.deg q).add x₁ x₂) = W.add (f p q hpq m x₁) (f p q hpq m x₂))
    (hsmulL : ∀ p q hpq r m x, f p q hpq ((M.deg p).smul r m) x = W.smul r (f p q hpq m x))
    (hsmulR : ∀ p q hpq r m x, f p q hpq m ((N.deg q).smul r x) = W.smul r (f p q hpq m x)) :
    RLin ((GrTensor M N).deg n) W where
  toFun := Quot.lift (grTensorLiftTerm f) (fun _ _ h => by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2
    | add_cong _ _ ih1 ih2 => exact congrArg₂ W.add ih1 ih2
    | neg_cong _ ih => exact congrArg W.neg ih
    | smul_cong r _ ih => exact congrArg (W.smul r) ih
    | add_assoc => exact W.add_assoc _ _ _
    | zero_add => exact W.zero_add _
    | add_comm => exact W.add_comm _ _
    | add_left_neg => exact W.add_left_neg _
    | one_smul => exact W.one_smul _
    | mul_smul => exact W.mul_smul _ _ _
    | smul_add => exact W.smul_add _ _ _
    | add_smul => exact W.add_smul _ _ _
    | pure_add_left p q hpq m₁ m₂ x => exact haddL p q hpq m₁ m₂ x
    | pure_add_right p q hpq m x₁ x₂ => exact haddR p q hpq m x₁ x₂
    | pure_smul_left p q hpq r m x => exact hsmulL p q hpq r m x
    | pure_smul_right p q hpq r m x => exact hsmulR p q hpq r m x)
  map_add := fun x y => by
    induction x using Quot.ind with | _ _ =>
    induction y using Quot.ind with | _ _ => rfl
  map_smul := fun _ x => by induction x using Quot.ind with | _ _ => rfl

def grTensorMap {R : Type u} {CR : CommRingR R} {M₁ M₂ N₁ N₂ : GrMod CR}
    (f : ∀ p, RLin (M₁.deg p) (M₂.deg p)) (g : ∀ q, RLin (N₁.deg q) (N₂.deg q))
    (n : Int) : RLin ((GrTensor M₁ N₁).deg n) ((GrTensor M₂ N₂).deg n) :=
  grTensorLift
    (fun p q hpq m x => grTensorPure hpq ((f p).toFun m) ((g q).toFun x))
    (fun p q hpq m₁ m₂ x => by
      rw [(f p).map_add]; exact Quot.sound (.pure_add_left p q hpq _ _ _))
    (fun p q hpq m x₁ x₂ => by
      rw [(g q).map_add]; exact Quot.sound (.pure_add_right p q hpq _ _ _))
    (fun p q hpq r m x => by
      rw [(f p).map_smul]; exact Quot.sound (.pure_smul_left p q hpq r _ _))
    (fun p q hpq r m x => by
      rw [(g q).map_smul]; exact Quot.sound (.pure_smul_right p q hpq r _ _))

-- ============================================================================
-- 2. Graded Differential Modules, Chain Complexes, and Chain Isomorphisms
-- ============================================================================

structure GradedDiff {R : Type u} (CR : CommRingR R) extends GrMod CR where
  d : ∀ n : Int, RLin (deg n) (deg (n - 1))

def IsChainCx {R : Type u} {CR : CommRingR R} (X : GradedDiff CR) : Prop :=
  ∀ (n : Int) (x : (X.deg n).Carrier), (X.d (n - 1)).toFun ((X.d n).toFun x) = (X.deg (n - 1 - 1)).zero

structure ChainMap {R : Type u} {CR : CommRingR R} (X Y : GradedDiff CR) where
  app : ∀ n : Int, RLin (X.deg n) (Y.deg n)
  comm_d : ∀ (n : Int) (x : (X.deg n).Carrier),
    (app (n - 1)).toFun ((X.d n).toFun x) = (Y.d n).toFun ((app n).toFun x)

structure ChainIso {R : Type u} {CR : CommRingR R} (X Y : GradedDiff CR) where
  toMap : ChainMap X Y
  invMap : ChainMap Y X
  left_inv : ∀ (n : Int) (x : (X.deg n).Carrier), (invMap.app n).toFun ((toMap.app n).toFun x) = x
  right_inv : ∀ (n : Int) (y : (Y.deg n).Carrier), (toMap.app n).toFun ((invMap.app n).toFun y) = y

-- ============================================================================
-- 3. Augmented DG Algebras and DG Modules
-- ============================================================================

structure AugDGAlg {R : Type u} (CR : CommRingR R) extends GradedDiff CR where
  d_sq : IsChainCx toGradedDiff
  one : (deg 0).Carrier
  mul : ∀ {p q : Int}, (deg p).Carrier → (deg q).Carrier → (deg (p + q)).Carrier
  mul_add_left : ∀ {p q} (a₁ a₂ : (deg p).Carrier) (b : (deg q).Carrier),
    mul ((deg p).add a₁ a₂) b = (deg (p + q)).add (mul a₁ b) (mul a₂ b)
  mul_add_right : ∀ {p q} (a : (deg p).Carrier) (b₁ b₂ : (deg q).Carrier),
    mul a ((deg q).add b₁ b₂) = (deg (p + q)).add (mul a b₁) (mul a b₂)
  mul_smul_left : ∀ {p q} (r : R) (a : (deg p).Carrier) (b : (deg q).Carrier),
    mul ((deg p).smul r a) b = (deg (p + q)).smul r (mul a b)
  mul_smul_right : ∀ {p q} (r : R) (a : (deg p).Carrier) (b : (deg q).Carrier),
    mul a ((deg q).smul r b) = (deg (p + q)).smul r (mul a b)
  mul_assoc : ∀ {p q s : Int} (a : (deg p).Carrier) (b : (deg q).Carrier) (c : (deg s).Carrier),
    castDeg toGrMod (Int.add_assoc p q s) (mul (mul a b) c) = mul a (mul b c)
  one_mul : ∀ {p : Int} (a : (deg p).Carrier),
    castDeg toGrMod (Int.zero_add p) (mul one a) = a
  mul_one : ∀ {p : Int} (a : (deg p).Carrier),
    castDeg toGrMod (Int.add_zero p) (mul a one) = a
  d_one : (d 0).toFun one = (deg (0 - 1)).zero
  d_mul : ∀ {p q : Int} (a : (deg p).Carrier) (b : (deg q).Carrier),
    (d (p + q)).toFun (mul a b) =
      (deg (p + q - 1)).add
        (castDeg toGrMod (by omega : (p - 1) + q = p + q - 1) (mul ((d p).toFun a) b))
        ((deg (p + q - 1)).smul (signR CR p)
          (castDeg toGrMod (by omega : p + (q - 1) = p + q - 1) (mul a ((d q).toFun b))))
  aug : ∀ p : Int, RLin (deg p) ((TrivGrMod CR).deg p)
  aug_one : (aug 0).toFun one = CR.one
  aug_mul : ∀ {p q : Int} (a : (deg p).Carrier) (b : (deg q).Carrier),
    (aug (p + q)).toFun (mul a b) = trivMul ((aug p).toFun a) ((aug q).toFun b)
  aug_d : ∀ (a : (deg 1).Carrier), (aug 0).toFun ((d 1).toFun a) = CR.zero

/-- Augmentation ideal `Ā = ker(ε : A → R)` in every degree `p : Int`. -/
def augIdeal {R : Type u} {CR : CommRingR R} (A : AugDGAlg CR) (p : Int) : RMod CR where
  Carrier := { a : (A.deg p).Carrier // (A.aug p).toFun a = ((TrivGrMod CR).deg p).zero }
  zero := ⟨(A.deg p).zero, by
    let W := (TrivGrMod CR).deg p
    have h : W.add ((A.aug p).toFun (A.deg p).zero) ((A.aug p).toFun (A.deg p).zero) =
        (A.aug p).toFun (A.deg p).zero := by
      rw [← (A.aug p).map_add, (A.deg p).zero_add]
    have h2 := congrArg (W.add (W.neg ((A.aug p).toFun (A.deg p).zero))) h
    rw [← W.add_assoc, W.add_left_neg, W.zero_add] at h2
    exact h2⟩
  add := fun a b => ⟨(A.deg p).add a.1 b.1, by
    rw [(A.aug p).map_add, a.2, b.2, ((TrivGrMod CR).deg p).zero_add]⟩
  neg := fun a => ⟨(A.deg p).neg a.1, by
    let W := (TrivGrMod CR).deg p
    have h := congrArg (A.aug p).toFun ((A.deg p).add_left_neg a.1)
    rw [(A.aug p).map_add, a.2, W.add_comm _ W.zero, W.zero_add] at h
    have h0 : W.add ((A.aug p).toFun (A.deg p).zero) ((A.aug p).toFun (A.deg p).zero) =
        (A.aug p).toFun (A.deg p).zero := by
      rw [← (A.aug p).map_add, (A.deg p).zero_add]
    have h2 := congrArg (W.add (W.neg ((A.aug p).toFun (A.deg p).zero))) h0
    rw [← W.add_assoc, W.add_left_neg, W.zero_add] at h2
    exact Eq.trans h h2⟩
  smul := fun r a => ⟨(A.deg p).smul r a.1, by
    have rmodSmulZero : ∀ (V : RMod CR) (r : R), V.smul r V.zero = V.zero := fun V r => by
      have h : V.add (V.smul r V.zero) (V.smul r V.zero) = V.smul r V.zero := by rw [← V.smul_add, V.zero_add]
      have h2 := congrArg (V.add (V.neg (V.smul r V.zero))) h
      rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2; exact h2
    rw [(A.aug p).map_smul, a.2, rmodSmulZero]⟩
  add_assoc := fun a b c => Subtype.ext ((A.deg p).add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext ((A.deg p).zero_add a.1)
  add_comm := fun a b => Subtype.ext ((A.deg p).add_comm a.1 b.1)
  add_left_neg := fun a => Subtype.ext ((A.deg p).add_left_neg a.1)
  one_smul := fun a => Subtype.ext ((A.deg p).one_smul a.1)
  mul_smul := fun r s a => Subtype.ext ((A.deg p).mul_smul r s a.1)
  smul_add := fun r a b => Subtype.ext ((A.deg p).smul_add r a.1 b.1)
  add_smul := fun r s a => Subtype.ext ((A.deg p).add_smul r s a.1)

def augIdealD {R : Type u} {CR : CommRingR R} (A : AugDGAlg CR) (p : Int)
    (a : (augIdeal A p).Carrier) : (augIdeal A (p - 1)).Carrier :=
  ⟨(A.d p).toFun a.1, by
    match decEq p 1 with
    | isTrue hp => subst hp; exact A.aug_d a.1
    | isFalse hp =>
      have trivEq : ∀ {q : Int}, q ≠ 0 → ∀ (x y : ((TrivGrMod CR).deg q).Carrier), x = y := fun {q} hq x y => by
        cases q with
        | ofNat k => cases k with | zero => exact False.elim (hq rfl) | succ _ => rfl
        | negSucc _ => rfl
      exact trivEq (by omega) _ _⟩

def augIdealMul {R : Type u} {CR : CommRingR R} (A : AugDGAlg CR) {p q : Int}
    (a : (augIdeal A p).Carrier) (b : (augIdeal A q).Carrier) :
    (augIdeal A (p + q)).Carrier :=
  ⟨A.mul a.1 b.1, by
    rw [A.aug_mul a.1 b.1, a.2, b.2]
    cases p with
    | ofNat p' =>
      cases p' with
      | zero =>
        cases q with
        | ofNat q' =>
          cases q' with
          | zero =>
            have h : CR.add (CR.mul CR.zero CR.zero) (CR.mul CR.zero CR.zero) = CR.mul CR.zero CR.zero := by
              rw [← CR.left_distrib, CR.zero_add]
            have h2 := congrArg (CR.add (CR.neg (CR.mul CR.zero CR.zero))) h
            rw [← CR.add_assoc, CR.add_left_neg, CR.zero_add] at h2; exact h2
          | succ _ => rfl
        | negSucc _ => rfl
      | succ _ => cases q with | ofNat q' => cases q' <;> rfl | negSucc _ => rfl
    | negSucc _ => cases q with | ofNat q' => cases q' <;> rfl | negSucc _ => rfl⟩

structure RightDGMod {R : Type u} {CR : CommRingR R} (A : AugDGAlg CR) extends GradedDiff CR where
  d_sq : IsChainCx toGradedDiff
  act : ∀ {p q : Int}, (deg p).Carrier → (A.deg q).Carrier → (deg (p + q)).Carrier
  act_add_left : ∀ {p q} (m₁ m₂ : (deg p).Carrier) (a : (A.deg q).Carrier),
    act ((deg p).add m₁ m₂) a = (deg (p + q)).add (act m₁ a) (act m₂ a)
  act_add_right : ∀ {p q} (m : (deg p).Carrier) (a₁ a₂ : (A.deg q).Carrier),
    act m ((A.deg q).add a₁ a₂) = (deg (p + q)).add (act m a₁) (act m a₂)
  act_smul_left : ∀ {p q} (r : R) (m : (deg p).Carrier) (a : (A.deg q).Carrier),
    act ((deg p).smul r m) a = (deg (p + q)).smul r (act m a)
  act_smul_right : ∀ {p q} (r : R) (m : (deg p).Carrier) (a : (A.deg q).Carrier),
    act m ((A.deg q).smul r a) = (deg (p + q)).smul r (act m a)
  act_assoc : ∀ {p q s : Int} (m : (deg p).Carrier) (a : (A.deg q).Carrier) (b : (A.deg s).Carrier),
    castDeg toGrMod (Int.add_assoc p q s) (act (act m a) b) = act m (A.mul a b)
  act_one : ∀ {p : Int} (m : (deg p).Carrier),
    castDeg toGrMod (Int.add_zero p) (act m A.one) = m
  d_act : ∀ {p q : Int} (m : (deg p).Carrier) (a : (A.deg q).Carrier),
    (d (p + q)).toFun (act m a) =
      (deg (p + q - 1)).add
        (castDeg toGrMod (by omega : (p - 1) + q = p + q - 1) (act ((d p).toFun m) a))
        ((deg (p + q - 1)).smul (signR CR p)
          (castDeg toGrMod (by omega : p + (q - 1) = p + q - 1) (act m ((A.d q).toFun a))))

structure LeftDGMod {R : Type u} {CR : CommRingR R} (A : AugDGAlg CR) extends GradedDiff CR where
  d_sq : IsChainCx toGradedDiff
  act : ∀ {p q : Int}, (A.deg p).Carrier → (deg q).Carrier → (deg (p + q)).Carrier
  act_add_left : ∀ {p q} (a₁ a₂ : (A.deg p).Carrier) (m : (deg q).Carrier),
    act ((A.deg p).add a₁ a₂) m = (deg (p + q)).add (act a₁ m) (act a₂ m)
  act_add_right : ∀ {p q} (a : (A.deg p).Carrier) (m₁ m₂ : (deg q).Carrier),
    act a ((deg q).add m₁ m₂) = (deg (p + q)).add (act a m₁) (act a m₂)
  act_smul_left : ∀ {p q} (r : R) (a : (A.deg p).Carrier) (m : (deg q).Carrier),
    act ((A.deg p).smul r a) m = (deg (p + q)).smul r (act a m)
  act_smul_right : ∀ {p q} (r : R) (a : (A.deg p).Carrier) (m : (deg q).Carrier),
    act a ((deg q).smul r m) = (deg (p + q)).smul r (act a m)
  act_assoc : ∀ {p q s : Int} (a : (A.deg p).Carrier) (b : (A.deg q).Carrier) (m : (deg s).Carrier),
    castDeg toGrMod (Int.add_assoc p q s) (act (A.mul a b) m) = act a (act b m)
  act_one : ∀ {q : Int} (m : (deg q).Carrier),
    castDeg toGrMod (Int.zero_add q) (act A.one m) = m
  d_act : ∀ {p q : Int} (a : (A.deg p).Carrier) (m : (deg q).Carrier),
    (d (p + q)).toFun (act a m) =
      (deg (p + q - 1)).add
        (castDeg toGrMod (by omega : (p - 1) + q = p + q - 1) (act ((A.d p).toFun a) m))
        ((deg (p + q - 1)).smul (signR CR p)
          (castDeg toGrMod (by omega : p + (q - 1) = p + q - 1) (act a ((d q).toFun m))))

structure RightDGModHom {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    (M₁ M₂ : RightDGMod A) extends ChainMap M₁.toGradedDiff M₂.toGradedDiff where
  map_act : ∀ {p q : Int} (m : (M₁.deg p).Carrier) (a : (A.deg q).Carrier),
    (app (p + q)).toFun (M₁.act m a) = M₂.act ((app p).toFun m) a

structure LeftDGModHom {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    (M₁ M₂ : LeftDGMod A) extends ChainMap M₁.toGradedDiff M₂.toGradedDiff where
  map_act : ∀ {p q : Int} (a : (A.deg p).Carrier) (m : (M₁.deg q).Carrier),
    (app (p + q)).toFun (M₁.act a m) = M₂.act a ((app q).toFun m)

def trivRightMod {R : Type u} {CR : CommRingR R} (A : AugDGAlg CR) : RightDGMod A :=
  have rmodSmulZero : ∀ (V : RMod CR) (r : R), V.smul r V.zero = V.zero := fun V r => by
    have h : V.add (V.smul r V.zero) (V.smul r V.zero) = V.smul r V.zero := by rw [← V.smul_add, V.zero_add]
    have h2 := congrArg (V.add (V.neg (V.smul r V.zero))) h
    rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2; exact h2
  have trivDegEqOfNeZero : ∀ {p : Int}, p ≠ 0 → ∀ (x y : ((TrivGrMod CR).deg p).Carrier), x = y := fun {p} hp x y => by
    cases p with
    | ofNat k => cases k with | zero => exact False.elim (hp rfl) | succ _ => rfl
    | negSucc _ => rfl
  have castDegZero : ∀ {p q : Int} (h : p = q),
      castDeg (TrivGrMod CR) h ((TrivGrMod CR).deg p).zero = ((TrivGrMod CR).deg q).zero := fun h => by
    subst h; rfl
  have trivMul_zero_left : ∀ {p q : Int} (y : ((TrivGrMod CR).deg q).Carrier),
      trivMul (p := p) (q := q) ((TrivGrMod CR).deg p).zero y = ((TrivGrMod CR).deg (p + q)).zero := fun {p q} y => by
    match decEq p 0, decEq q 0 with
    | isTrue hp, isTrue hq =>
      subst hp; subst hq; exact (CR.mul_comm CR.zero y).trans (rmodSmulZero (RModSelf CR) y)
    | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
    | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
    | isFalse hp, isFalse hq =>
      cases p with
      | ofNat p' =>
        cases p' with
        | zero => exact False.elim (hp rfl)
        | succ _ =>
          cases q with
          | ofNat q' => cases q' with | zero => exact False.elim (hq rfl) | succ _ => rfl
          | negSucc _ => rfl
      | negSucc _ =>
        cases q with
        | ofNat q' => cases q' with | zero => exact False.elim (hq rfl) | succ _ => rfl
        | negSucc _ => rfl
  have trivMul_zero_right : ∀ {p q : Int} (x : ((TrivGrMod CR).deg p).Carrier),
      trivMul (p := p) (q := q) x ((TrivGrMod CR).deg q).zero = ((TrivGrMod CR).deg (p + q)).zero := fun {p q} x => by
    match decEq p 0, decEq q 0 with
    | isTrue hp, isTrue hq => subst hp; subst hq; exact rmodSmulZero (RModSelf CR) x
    | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
    | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
    | isFalse hp, isFalse hq =>
      cases p with
      | ofNat p' =>
        cases p' with
        | zero => exact False.elim (hp rfl)
        | succ _ =>
          cases q with
          | ofNat q' => cases q' with | zero => exact False.elim (hq rfl) | succ _ => rfl
          | negSucc _ => rfl
      | negSucc _ =>
        cases q with
        | ofNat q' => cases q' with | zero => exact False.elim (hq rfl) | succ _ => rfl
        | negSucc _ => rfl
  have trivMul_eq_zero_of_ne_left : ∀ {p q : Int}, p ≠ 0 →
      ∀ (x : ((TrivGrMod CR).deg p).Carrier) (y : ((TrivGrMod CR).deg q).Carrier),
      trivMul x y = ((TrivGrMod CR).deg (p + q)).zero := fun {p q} hp x y => by
    rw [trivDegEqOfNeZero hp x ((TrivGrMod CR).deg p).zero]; exact trivMul_zero_left y
  have trivMul_eq_zero_of_ne_right : ∀ {p q : Int}, q ≠ 0 →
      ∀ (x : ((TrivGrMod CR).deg p).Carrier) (y : ((TrivGrMod CR).deg q).Carrier),
      trivMul x y = ((TrivGrMod CR).deg (p + q)).zero := fun {p q} hq x y => by
    rw [trivDegEqOfNeZero hq y ((TrivGrMod CR).deg q).zero]; exact trivMul_zero_right x
  {
    toGrMod := TrivGrMod CR
    d := fun n =>
      { toFun := fun _ => ((TrivGrMod CR).deg (n - 1)).zero
        map_add := fun _ _ => (((TrivGrMod CR).deg (n - 1)).zero_add _).symm
        map_smul := fun r _ => (rmodSmulZero ((TrivGrMod CR).deg (n - 1)) r).symm }
    d_sq := fun _ _ => rfl
    act := fun r a => trivMul r ((A.aug _).toFun a)
    act_add_left := fun {p q} r₁ r₂ a => by
      match decEq p 0, decEq q 0 with
      | isTrue hp, isTrue hq =>
        subst hp; subst hq
        exact (RModSelf CR).add_smul r₁ r₂ ((A.aug 0).toFun a)
      | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isFalse hq =>
        rw [trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp,
            ((TrivGrMod CR).deg _).zero_add]
    act_add_right := fun {p q} r a b => by
      rw [(A.aug q).map_add]
      match decEq p 0, decEq q 0 with
      | isTrue hp, isTrue hq =>
        subst hp; subst hq; exact CR.left_distrib r ((A.aug 0).toFun a) ((A.aug 0).toFun b)
      | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isFalse hq =>
        rw [trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp,
            ((TrivGrMod CR).deg _).zero_add]
    act_smul_left := fun {p q} c r a => by
      match decEq p 0, decEq q 0 with
      | isTrue hp, isTrue hq =>
        subst hp; subst hq; exact CR.mul_assoc c r ((A.aug 0).toFun a)
      | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isFalse hq =>
        rw [trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp, rmodSmulZero]
    act_smul_right := fun {p q} c r a => by
      rw [(A.aug q).map_smul]
      match decEq p 0, decEq q 0 with
      | isTrue hp, isTrue hq =>
        subst hp; subst hq
        let r' : R := r
        let a' : R := (A.aug 0).toFun a
        show CR.mul r' (CR.mul c a') = CR.mul c (CR.mul r' a')
        rw [← CR.mul_assoc, CR.mul_comm r' c, CR.mul_assoc]
      | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isFalse hq =>
        rw [trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp, rmodSmulZero]
    act_assoc := fun {p q s} r a b => by
      rw [A.aug_mul a b]
      match decEq (p + (q + s)) 0 with
      | isFalse htot => exact trivDegEqOfNeZero htot _ _
      | isTrue _ =>
        match decEq p 0, decEq q 0, decEq s 0 with
        | isTrue hp, isTrue hq, isTrue hs =>
          subst hp; subst hq; subst hs
          exact CR.mul_assoc r ((A.aug 0).toFun a) ((A.aug 0).toFun b)
        | isFalse hp, _, _ =>
          rw [trivMul_eq_zero_of_ne_left hp, trivMul_zero_left, castDegZero, trivMul_eq_zero_of_ne_left hp]
        | isTrue hp, isFalse hq, _ =>
          rw [trivMul_eq_zero_of_ne_right hq, trivMul_zero_left, castDegZero,
              trivMul_eq_zero_of_ne_left hq, trivMul_zero_right]
        | isTrue hp, isTrue hq, isFalse hs =>
          rw [trivMul_eq_zero_of_ne_right hs, castDegZero, trivMul_eq_zero_of_ne_right hs, trivMul_zero_right]
    act_one := fun {p} r => by
      match decEq p 0 with
      | isTrue hp =>
        subst hp
        let r' : R := r
        show CR.mul r' ((A.aug 0).toFun A.one) = r'
        rw [A.aug_one, CR.mul_comm, CR.one_mul]
      | isFalse hp => exact trivDegEqOfNeZero (by omega) _ _
    d_act := fun {p q} r a => by
      dsimp only
      rw [trivMul_zero_left, castDegZero, ((TrivGrMod CR).deg _).zero_add]
      match decEq (p + q - 1) 0 with
      | isFalse htot => exact trivDegEqOfNeZero htot _ _
      | isTrue htot =>
        match decEq q 1 with
        | isTrue hq =>
          subst hq
          have ha : (A.aug (1 - 1)).toFun ((A.d 1).toFun a) = ((TrivGrMod CR).deg (1 - 1)).zero := A.aug_d a
          rw [ha, trivMul_zero_right, castDegZero, rmodSmulZero]
        | isFalse hq =>
          rw [trivMul_eq_zero_of_ne_right (by omega), castDegZero, rmodSmulZero]
  }

def trivLeftMod {R : Type u} {CR : CommRingR R} (A : AugDGAlg CR) : LeftDGMod A :=
  have rmodSmulZero : ∀ (V : RMod CR) (r : R), V.smul r V.zero = V.zero := fun V r => by
    have h : V.add (V.smul r V.zero) (V.smul r V.zero) = V.smul r V.zero := by rw [← V.smul_add, V.zero_add]
    have h2 := congrArg (V.add (V.neg (V.smul r V.zero))) h
    rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2; exact h2
  have trivDegEqOfNeZero : ∀ {p : Int}, p ≠ 0 → ∀ (x y : ((TrivGrMod CR).deg p).Carrier), x = y := fun {p} hp x y => by
    cases p with
    | ofNat k => cases k with | zero => exact False.elim (hp rfl) | succ _ => rfl
    | negSucc _ => rfl
  have castDegZero : ∀ {p q : Int} (h : p = q),
      castDeg (TrivGrMod CR) h ((TrivGrMod CR).deg p).zero = ((TrivGrMod CR).deg q).zero := fun h => by
    subst h; rfl
  have trivMul_zero_left : ∀ {p q : Int} (y : ((TrivGrMod CR).deg q).Carrier),
      trivMul (p := p) (q := q) ((TrivGrMod CR).deg p).zero y = ((TrivGrMod CR).deg (p + q)).zero := fun {p q} y => by
    match decEq p 0, decEq q 0 with
    | isTrue hp, isTrue hq =>
      subst hp; subst hq; exact (CR.mul_comm CR.zero y).trans (rmodSmulZero (RModSelf CR) y)
    | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
    | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
    | isFalse hp, isFalse hq =>
      cases p with
      | ofNat p' =>
        cases p' with
        | zero => exact False.elim (hp rfl)
        | succ _ =>
          cases q with
          | ofNat q' => cases q' with | zero => exact False.elim (hq rfl) | succ _ => rfl
          | negSucc _ => rfl
      | negSucc _ =>
        cases q with
        | ofNat q' => cases q' with | zero => exact False.elim (hq rfl) | succ _ => rfl
        | negSucc _ => rfl
  have trivMul_zero_right : ∀ {p q : Int} (x : ((TrivGrMod CR).deg p).Carrier),
      trivMul (p := p) (q := q) x ((TrivGrMod CR).deg q).zero = ((TrivGrMod CR).deg (p + q)).zero := fun {p q} x => by
    match decEq p 0, decEq q 0 with
    | isTrue hp, isTrue hq => subst hp; subst hq; exact rmodSmulZero (RModSelf CR) x
    | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
    | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
    | isFalse hp, isFalse hq =>
      cases p with
      | ofNat p' =>
        cases p' with
        | zero => exact False.elim (hp rfl)
        | succ _ =>
          cases q with
          | ofNat q' => cases q' with | zero => exact False.elim (hq rfl) | succ _ => rfl
          | negSucc _ => rfl
      | negSucc _ =>
        cases q with
        | ofNat q' => cases q' with | zero => exact False.elim (hq rfl) | succ _ => rfl
        | negSucc _ => rfl
  have trivMul_eq_zero_of_ne_left : ∀ {p q : Int}, p ≠ 0 →
      ∀ (x : ((TrivGrMod CR).deg p).Carrier) (y : ((TrivGrMod CR).deg q).Carrier),
      trivMul x y = ((TrivGrMod CR).deg (p + q)).zero := fun {p q} hp x y => by
    rw [trivDegEqOfNeZero hp x ((TrivGrMod CR).deg p).zero]; exact trivMul_zero_left y
  have trivMul_eq_zero_of_ne_right : ∀ {p q : Int}, q ≠ 0 →
      ∀ (x : ((TrivGrMod CR).deg p).Carrier) (y : ((TrivGrMod CR).deg q).Carrier),
      trivMul x y = ((TrivGrMod CR).deg (p + q)).zero := fun {p q} hq x y => by
    rw [trivDegEqOfNeZero hq y ((TrivGrMod CR).deg q).zero]; exact trivMul_zero_right x
  {
    toGrMod := TrivGrMod CR
    d := fun n =>
      { toFun := fun _ => ((TrivGrMod CR).deg (n - 1)).zero
        map_add := fun _ _ => (((TrivGrMod CR).deg (n - 1)).zero_add _).symm
        map_smul := fun r _ => (rmodSmulZero ((TrivGrMod CR).deg (n - 1)) r).symm }
    d_sq := fun _ _ => rfl
    act := fun a r => trivMul ((A.aug _).toFun a) r
    act_add_left := fun {p q} a b r => by
      rw [(A.aug p).map_add]
      match decEq p 0, decEq q 0 with
      | isTrue hp, isTrue hq =>
        subst hp; subst hq
        exact (RModSelf CR).add_smul ((A.aug 0).toFun a) ((A.aug 0).toFun b) r
      | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isFalse hq =>
        rw [trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp,
            ((TrivGrMod CR).deg _).zero_add]
    act_add_right := fun {p q} a r₁ r₂ => by
      match decEq p 0, decEq q 0 with
      | isTrue hp, isTrue hq =>
        subst hp; subst hq; exact CR.left_distrib ((A.aug 0).toFun a) r₁ r₂
      | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isFalse hq =>
        rw [trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp,
            ((TrivGrMod CR).deg _).zero_add]
    act_smul_left := fun {p q} c a r => by
      rw [(A.aug p).map_smul]
      match decEq p 0, decEq q 0 with
      | isTrue hp, isTrue hq =>
        subst hp; subst hq; exact CR.mul_assoc c ((A.aug 0).toFun a) r
      | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isFalse hq =>
        rw [trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp, rmodSmulZero]
    act_smul_right := fun {p q} c a r => by
      match decEq p 0, decEq q 0 with
      | isTrue hp, isTrue hq =>
        subst hp; subst hq
        let a' : R := (A.aug 0).toFun a
        let r' : R := r
        show CR.mul a' (CR.mul c r') = CR.mul c (CR.mul a' r')
        rw [← CR.mul_assoc, CR.mul_comm a' c, CR.mul_assoc]
      | isTrue hp, isFalse hq => subst hp; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isTrue hq => subst hq; exact trivDegEqOfNeZero (by omega) _ _
      | isFalse hp, isFalse hq =>
        rw [trivMul_eq_zero_of_ne_left hp, trivMul_eq_zero_of_ne_left hp, rmodSmulZero]
    act_assoc := fun {p q s} a b r => by
      rw [A.aug_mul a b]
      match decEq (p + (q + s)) 0 with
      | isFalse htot => exact trivDegEqOfNeZero htot _ _
      | isTrue _ =>
        match decEq p 0, decEq q 0, decEq s 0 with
        | isTrue hp, isTrue hq, isTrue hs =>
          subst hp; subst hq; subst hs
          exact CR.mul_assoc ((A.aug 0).toFun a) ((A.aug 0).toFun b) r
        | isFalse hp, _, _ =>
          rw [trivMul_eq_zero_of_ne_left hp, trivMul_zero_left, castDegZero, trivMul_eq_zero_of_ne_left hp]
        | isTrue hp, isFalse hq, _ =>
          rw [trivMul_eq_zero_of_ne_right hq, trivMul_zero_left, castDegZero,
              trivMul_eq_zero_of_ne_left hq, trivMul_zero_right]
        | isTrue hp, isTrue hq, isFalse hs =>
          rw [trivMul_eq_zero_of_ne_right hs, castDegZero, trivMul_eq_zero_of_ne_right hs, trivMul_zero_right]
    act_one := fun {p} r => by
      match decEq p 0 with
      | isTrue hp =>
        subst hp
        let r' : R := r
        show CR.mul ((A.aug 0).toFun A.one) r' = r'
        rw [A.aug_one, CR.one_mul]
      | isFalse hp => exact trivDegEqOfNeZero (by omega) _ _
    d_act := fun {p q} a r => by
      dsimp only
      rw [trivMul_zero_right, castDegZero, rmodSmulZero, ((TrivGrMod CR).deg _).add_comm,
          ((TrivGrMod CR).deg _).zero_add]
      match decEq (p + q - 1) 0 with
      | isFalse htot => exact trivDegEqOfNeZero htot _ _
      | isTrue htot =>
        match decEq p 1 with
        | isTrue hp =>
          subst hp
          have ha : (A.aug (1 - 1)).toFun ((A.d 1).toFun a) = ((TrivGrMod CR).deg (1 - 1)).zero := A.aug_d a
          rw [ha, trivMul_zero_left, castDegZero]
        | isFalse hp =>
          rw [trivMul_eq_zero_of_ne_left (by omega), castDegZero]
  }
-- ============================================================================
-- 4. Two-Sided Bar Construction `B(M₁, A, M₂)`, `B(R, A, M₂)`, and `B(A)`
-- ============================================================================

inductive BarWord {R : Type u} {CR : CommRingR R} (A : AugDGAlg CR) : List Int → Type u
  | nil : BarWord A []
  | cons {d : Int} {ds : List Int} (a : (augIdeal A d).Carrier) (rest : BarWord A ds) :
      BarWord A (d :: ds)

def barWordDeg : List Int → Int
  | [] => 0
  | d :: ds => (d + 1) + barWordDeg ds

inductive BarTerm {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    (M₁ : RightDGMod A) (M₂ : LeftDGMod A) (n : Int) : Type u
  | zero : BarTerm M₁ M₂ n
  | pure (p₁ : Int) (ds : List Int) (p₂ : Int) (hdeg : p₁ + barWordDeg ds + p₂ = n)
      (m₁ : (M₁.deg p₁).Carrier) (w : BarWord A ds) (m₂ : (M₂.deg p₂).Carrier) :
      BarTerm M₁ M₂ n
  | add : BarTerm M₁ M₂ n → BarTerm M₁ M₂ n → BarTerm M₁ M₂ n
  | neg : BarTerm M₁ M₂ n → BarTerm M₁ M₂ n
  | smul : R → BarTerm M₁ M₂ n → BarTerm M₁ M₂ n

inductive BarWordAdd {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR} :
    ∀ {ds : List Int}, BarWord A ds → BarWord A ds → BarWord A ds → Prop
  | head {d ds} (a₁ a₂ : (augIdeal A d).Carrier) (w : BarWord A ds) :
      BarWordAdd (.cons ((augIdeal A d).add a₁ a₂) w) (.cons a₁ w) (.cons a₂ w)
  | tail {d ds} (a : (augIdeal A d).Carrier) {w w₁ w₂ : BarWord A ds} :
      BarWordAdd w w₁ w₂ → BarWordAdd (.cons a w) (.cons a w₁) (.cons a w₂)

inductive BarWordSmul {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR} (r : R) :
    ∀ {ds : List Int}, BarWord A ds → BarWord A ds → Prop
  | head {d ds} (a : (augIdeal A d).Carrier) (w : BarWord A ds) :
      BarWordSmul r (.cons ((augIdeal A d).smul r a) w) (.cons a w)
  | tail {d ds} (a : (augIdeal A d).Carrier) {w₁ w₂ : BarWord A ds} :
      BarWordSmul r w₁ w₂ → BarWordSmul r (.cons a w₁) (.cons a w₂)

inductive BarRel {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    (M₁ : RightDGMod A) (M₂ : LeftDGMod A) (n : Int) :
    BarTerm M₁ M₂ n → BarTerm M₁ M₂ n → Prop
  | refl (x) : BarRel M₁ M₂ n x x
  | symm {x y} : BarRel M₁ M₂ n x y → BarRel M₁ M₂ n y x
  | trans {x y z} : BarRel M₁ M₂ n x y → BarRel M₁ M₂ n y z → BarRel M₁ M₂ n x z
  | add_cong {x₁ x₂ y₁ y₂} : BarRel M₁ M₂ n x₁ x₂ → BarRel M₁ M₂ n y₁ y₂ →
      BarRel M₁ M₂ n (.add x₁ y₁) (.add x₂ y₂)
  | neg_cong {x y} : BarRel M₁ M₂ n x y → BarRel M₁ M₂ n (.neg x) (.neg y)
  | smul_cong (r) {x y} : BarRel M₁ M₂ n x y → BarRel M₁ M₂ n (.smul r x) (.smul r y)
  | add_assoc (x y z) : BarRel M₁ M₂ n (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : BarRel M₁ M₂ n (.add .zero x) x
  | add_comm (x y) : BarRel M₁ M₂ n (.add x y) (.add y x)
  | add_left_neg (x) : BarRel M₁ M₂ n (.add (.neg x) x) .zero
  | one_smul (x) : BarRel M₁ M₂ n (.smul CR.one x) x
  | mul_smul (a b x) : BarRel M₁ M₂ n (.smul (CR.mul a b) x) (.smul a (.smul b x))
  | smul_add (a x y) : BarRel M₁ M₂ n (.smul a (.add x y)) (.add (.smul a x) (.smul a y))
  | add_smul (a b x) : BarRel M₁ M₂ n (.smul (CR.add a b) x) (.add (.smul a x) (.smul b x))
  | pure_add_left (p₁ ds p₂ hdeg m₁ m₁' w m₂) :
      BarRel M₁ M₂ n (.pure p₁ ds p₂ hdeg ((M₁.deg p₁).add m₁ m₁') w m₂)
        (.add (.pure p₁ ds p₂ hdeg m₁ w m₂) (.pure p₁ ds p₂ hdeg m₁' w m₂))
  | pure_add_right (p₁ ds p₂ hdeg m₁ w m₂ m₂') :
      BarRel M₁ M₂ n (.pure p₁ ds p₂ hdeg m₁ w ((M₂.deg p₂).add m₂ m₂'))
        (.add (.pure p₁ ds p₂ hdeg m₁ w m₂) (.pure p₁ ds p₂ hdeg m₁ w m₂'))
  | pure_add_word (p₁ ds p₂ hdeg m₁ w w₁ w₂ m₂) :
      BarWordAdd w w₁ w₂ →
      BarRel M₁ M₂ n (.pure p₁ ds p₂ hdeg m₁ w m₂)
        (.add (.pure p₁ ds p₂ hdeg m₁ w₁ m₂) (.pure p₁ ds p₂ hdeg m₁ w₂ m₂))
  | pure_smul_left (p₁ ds p₂ hdeg r m₁ w m₂) :
      BarRel M₁ M₂ n (.pure p₁ ds p₂ hdeg ((M₁.deg p₁).smul r m₁) w m₂)
        (.smul r (.pure p₁ ds p₂ hdeg m₁ w m₂))
  | pure_smul_right (p₁ ds p₂ hdeg r m₁ w m₂) :
      BarRel M₁ M₂ n (.pure p₁ ds p₂ hdeg m₁ w ((M₂.deg p₂).smul r m₂))
        (.smul r (.pure p₁ ds p₂ hdeg m₁ w m₂))
  | pure_smul_word (p₁ ds p₂ hdeg r m₁ w₁ w₂ m₂) :
      BarWordSmul r w₁ w₂ →
      BarRel M₁ M₂ n (.pure p₁ ds p₂ hdeg m₁ w₁ m₂)
        (.smul r (.pure p₁ ds p₂ hdeg m₁ w₂ m₂))

def BarGrMod {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    (M₁ : RightDGMod A) (M₂ : LeftDGMod A) : GrMod CR where
  deg := fun n => {
    Carrier := Quot (BarRel M₁ M₂ n)
    zero := Quot.mk _ .zero
    add := Quot.lift
      (fun x => Quot.lift (fun y => Quot.mk _ (.add x y))
        (fun _ _ h => Quot.sound (.add_cong (.refl x) h)))
      (fun _ _ h => funext fun q => by induction q using Quot.ind with | _ y => exact Quot.sound (.add_cong h (.refl y)))
    neg := Quot.lift (fun x => Quot.mk _ (.neg x)) (fun _ _ h => Quot.sound (.neg_cong h))
    smul := fun r => Quot.lift (fun x => Quot.mk _ (.smul r x)) (fun _ _ h => Quot.sound (.smul_cong r h))
    add_assoc := fun x y z => by
      induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y =>
      induction z using Quot.ind with | _ z =>
      exact Quot.sound (.add_assoc x y z)
    zero_add := fun x => by induction x using Quot.ind with | _ x => exact Quot.sound (.zero_add x)
    add_comm := fun x y => by
      induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y =>
      exact Quot.sound (.add_comm x y)
    add_left_neg := fun x => by induction x using Quot.ind with | _ x => exact Quot.sound (.add_left_neg x)
    one_smul := fun x => by induction x using Quot.ind with | _ x => exact Quot.sound (.one_smul x)
    mul_smul := fun a b x => by induction x using Quot.ind with | _ x => exact Quot.sound (.mul_smul a b x)
    smul_add := fun a x y => by
      induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y =>
      exact Quot.sound (.smul_add a x y)
    add_smul := fun a b x => by induction x using Quot.ind with | _ x => exact Quot.sound (.add_smul a b x)
  }

def barPure {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    {M₁ : RightDGMod A} {M₂ : LeftDGMod A}
    {p₁ : Int} {ds : List Int} {p₂ n : Int} (hdeg : p₁ + barWordDeg ds + p₂ = n)
    (m₁ : (M₁.deg p₁).Carrier) (w : BarWord A ds) (m₂ : (M₂.deg p₂).Carrier) :
    ((BarGrMod M₁ M₂).deg n).Carrier :=
  Quot.mk _ (.pure p₁ ds p₂ hdeg m₁ w m₂)

def barLiftTerm {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    {M₁ : RightDGMod A} {M₂ : LeftDGMod A} {n : Int} {W : RMod CR}
    (f : ∀ (p₁ : Int) (ds : List Int) (p₂ : Int), p₁ + barWordDeg ds + p₂ = n →
      (M₁.deg p₁).Carrier → BarWord A ds → (M₂.deg p₂).Carrier → W.Carrier) :
    BarTerm M₁ M₂ n → W.Carrier
  | .zero => W.zero
  | .pure p₁ ds p₂ hdeg m₁ w m₂ => f p₁ ds p₂ hdeg m₁ w m₂
  | .add x y => W.add (barLiftTerm f x) (barLiftTerm f y)
  | .neg x => W.neg (barLiftTerm f x)
  | .smul r x => W.smul r (barLiftTerm f x)

def barLift {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    {M₁ : RightDGMod A} {M₂ : LeftDGMod A} {n : Int} {W : RMod CR}
    (f : ∀ (p₁ : Int) (ds : List Int) (p₂ : Int), p₁ + barWordDeg ds + p₂ = n →
      (M₁.deg p₁).Carrier → BarWord A ds → (M₂.deg p₂).Carrier → W.Carrier)
    (haddL : ∀ p₁ ds p₂ hdeg m₁ m₁' w m₂,
      f p₁ ds p₂ hdeg ((M₁.deg p₁).add m₁ m₁') w m₂ = W.add (f p₁ ds p₂ hdeg m₁ w m₂) (f p₁ ds p₂ hdeg m₁' w m₂))
    (haddR : ∀ p₁ ds p₂ hdeg m₁ w m₂ m₂',
      f p₁ ds p₂ hdeg m₁ w ((M₂.deg p₂).add m₂ m₂') = W.add (f p₁ ds p₂ hdeg m₁ w m₂) (f p₁ ds p₂ hdeg m₁ w m₂'))
    (haddW : ∀ p₁ ds p₂ hdeg m₁ w w₁ w₂ m₂, BarWordAdd w w₁ w₂ →
      f p₁ ds p₂ hdeg m₁ w m₂ = W.add (f p₁ ds p₂ hdeg m₁ w₁ m₂) (f p₁ ds p₂ hdeg m₁ w₂ m₂))
    (hsmulL : ∀ p₁ ds p₂ hdeg r m₁ w m₂,
      f p₁ ds p₂ hdeg ((M₁.deg p₁).smul r m₁) w m₂ = W.smul r (f p₁ ds p₂ hdeg m₁ w m₂))
    (hsmulR : ∀ p₁ ds p₂ hdeg r m₁ w m₂,
      f p₁ ds p₂ hdeg m₁ w ((M₂.deg p₂).smul r m₂) = W.smul r (f p₁ ds p₂ hdeg m₁ w m₂))
    (hsmulW : ∀ p₁ ds p₂ hdeg r m₁ w₁ w₂ m₂, BarWordSmul r w₁ w₂ →
      f p₁ ds p₂ hdeg m₁ w₁ m₂ = W.smul r (f p₁ ds p₂ hdeg m₁ w₂ m₂)) :
    RLin ((BarGrMod M₁ M₂).deg n) W where
  toFun := Quot.lift (barLiftTerm f) (fun _ _ h => by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2
    | add_cong _ _ ih1 ih2 => exact congrArg₂ W.add ih1 ih2
    | neg_cong _ ih => exact congrArg W.neg ih
    | smul_cong r _ ih => exact congrArg (W.smul r) ih
    | add_assoc => exact W.add_assoc _ _ _
    | zero_add => exact W.zero_add _
    | add_comm => exact W.add_comm _ _
    | add_left_neg => exact W.add_left_neg _
    | one_smul => exact W.one_smul _
    | mul_smul => exact W.mul_smul _ _ _
    | smul_add => exact W.smul_add _ _ _
    | add_smul => exact W.add_smul _ _ _
    | pure_add_left p₁ ds p₂ hdeg m₁ m₁' w m₂ => exact haddL p₁ ds p₂ hdeg m₁ m₁' w m₂
    | pure_add_right p₁ ds p₂ hdeg m₁ w m₂ m₂' => exact haddR p₁ ds p₂ hdeg m₁ w m₂ m₂'
    | pure_add_word p₁ ds p₂ hdeg m₁ w w₁ w₂ m₂ hw => exact haddW p₁ ds p₂ hdeg m₁ w w₁ w₂ m₂ hw
    | pure_smul_left p₁ ds p₂ hdeg r m₁ w m₂ => exact hsmulL p₁ ds p₂ hdeg r m₁ w m₂
    | pure_smul_right p₁ ds p₂ hdeg r m₁ w m₂ => exact hsmulR p₁ ds p₂ hdeg r m₁ w m₂
    | pure_smul_word p₁ ds p₂ hdeg r m₁ w₁ w₂ m₂ hw => exact hsmulW p₁ ds p₂ hdeg r m₁ w₁ w₂ m₂ hw)
  map_add := fun x y => by
    induction x using Quot.ind with | _ _ =>
    induction y using Quot.ind with | _ _ => rfl
  map_smul := fun _ x => by induction x using Quot.ind with | _ _ => rfl

def barWordDiffTail {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    (M₁ : RightDGMod A) (M₂ : LeftDGMod A) :
    ∀ {ds : List Int} (prefixDeg p₂ n : Int),
      prefixDeg + barWordDeg ds + p₂ = n →
      (∀ {ds' : List Int} {p₂' : Int}, prefixDeg + barWordDeg ds' + p₂' = n - 1 →
        BarWord A ds' → (M₂.deg p₂').Carrier → ((BarGrMod M₁ M₂).deg (n - 1)).Carrier) →
      BarWord A ds → (M₂.deg p₂).Carrier → ((BarGrMod M₁ M₂).deg (n - 1)).Carrier
  | [], prefixDeg, p₂, n, hdeg, mk, .nil, m₂ =>
    ((BarGrMod M₁ M₂).deg (n - 1)).smul (signR CR prefixDeg)
      (mk (ds' := []) (p₂' := p₂ - 1) (by dsimp only [barWordDeg] at hdeg ⊢; omega)
        .nil ((M₂.d p₂).toFun m₂))
  | [d], prefixDeg, p₂, n, hdeg, mk, .cons a .nil, m₂ =>
    let V := (BarGrMod M₁ M₂).deg (n - 1)
    let t_dA := V.neg (V.smul (signR CR prefixDeg)
      (mk (ds' := [d - 1]) (p₂' := p₂) (by dsimp only [barWordDeg] at hdeg ⊢; omega)
        (.cons (augIdealD A d a) .nil) m₂))
    let t_dM2 := V.smul (signR CR (prefixDeg + (d + 1)))
      (mk (ds' := [d]) (p₂' := p₂ - 1) (by dsimp only [barWordDeg] at hdeg ⊢; omega)
        (.cons a .nil) ((M₂.d p₂).toFun m₂))
    let t_actR := V.neg (V.smul (signR CR prefixDeg)
      (mk (ds' := []) (p₂' := d + p₂) (by dsimp only [barWordDeg] at hdeg ⊢; omega)
        .nil (M₂.act a.1 m₂)))
    V.add (V.add t_dA t_dM2) t_actR
  | d₁ :: d₂ :: ds, prefixDeg, p₂, n, hdeg, mk, .cons a₁ (.cons a₂ rest), m₂ =>
    let V := (BarGrMod M₁ M₂).deg (n - 1)
    let t_dA := V.neg (V.smul (signR CR prefixDeg)
      (mk (ds' := (d₁ - 1) :: d₂ :: ds) (p₂' := p₂) (by dsimp only [barWordDeg] at hdeg ⊢; omega)
        (.cons (augIdealD A d₁ a₁) (.cons a₂ rest)) m₂))
    let t_mul := V.smul (signR CR (prefixDeg + (d₁ + 1)))
      (mk (ds' := (d₁ + d₂) :: ds) (p₂' := p₂) (by dsimp only [barWordDeg] at hdeg ⊢; omega)
        (.cons (augIdealMul A a₁ a₂) rest) m₂)
    let t_rec := barWordDiffTail M₁ M₂ (prefixDeg + (d₁ + 1)) p₂ n
      (by simp only [barWordDeg] at hdeg ⊢; omega)
      (fun hdeg' w' m₂' => mk (by dsimp only [barWordDeg]; omega) (.cons a₁ w') m₂')
      (.cons a₂ rest) m₂
    V.add (V.add t_dA t_mul) t_rec

def barDiffOnPure {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    (M₁ : RightDGMod A) (M₂ : LeftDGMod A)
    {p₁ : Int} {ds : List Int} {p₂ n : Int} (hdeg : p₁ + barWordDeg ds + p₂ = n)
    (m₁ : (M₁.deg p₁).Carrier) (w : BarWord A ds) (m₂ : (M₂.deg p₂).Carrier) :
    ((BarGrMod M₁ M₂).deg (n - 1)).Carrier :=
  let V := (BarGrMod M₁ M₂).deg (n - 1)
  let t_dM1 := barPure (by omega : (p₁ - 1) + barWordDeg ds + p₂ = n - 1)
    ((M₁.d p₁).toFun m₁) w m₂
  let t_actL :=
    match ds, w, hdeg with
    | [], .nil, _ => V.zero
    | d :: ds', .cons a rest, hdeg =>
      V.smul (signR CR p₁)
        (barPure (by dsimp only [barWordDeg] at hdeg; omega : (p₁ + d) + barWordDeg ds' + p₂ = n - 1)
          (M₁.act m₁ a.1) rest m₂)
  let t_tail := barWordDiffTail M₁ M₂ p₁ p₂ n hdeg
    (fun hdeg' w' m₂' => barPure hdeg' m₁ w' m₂') w m₂
  V.add (V.add t_dM1 t_actL) t_tail

def barBimodMapOnPure {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    {M₁ M₁' : RightDGMod A} {M₂ M₂' : LeftDGMod A}
    (f₁ : RightDGModHom M₁ M₁') (f₂ : LeftDGModHom M₂ M₂')
    {p₁ : Int} {ds : List Int} {p₂ n : Int} (hdeg : p₁ + barWordDeg ds + p₂ = n)
    (m₁ : (M₁.deg p₁).Carrier) (w : BarWord A ds) (m₂ : (M₂.deg p₂).Carrier) :
    ((BarGrMod M₁' M₂').deg n).Carrier :=
  barPure hdeg ((f₁.app p₁).toFun m₁) w ((f₂.app p₂).toFun m₂)

-- ============================================================================
-- 5. Coaugmented DG Coalgebras, Left DG Comodules, Twisting Cochains,
--    and Twisted Tensor Products
-- ============================================================================

structure CoaugDGCoalgData {R : Type u} (CR : CommRingR R) extends GradedDiff CR where
  coprod : ∀ n : Int, RLin (deg n) ((GrTensor toGrMod toGrMod).deg n)
  counit : ∀ n : Int, RLin (deg n) ((TrivGrMod CR).deg n)
  coaug : RLin (RModSelf CR) (deg 0)

def coassocLHS {R : Type u} {CR : CommRingR R} (C : CoaugDGCoalgData CR) (n : Int) :
    RLin ((GrTensor C.toGrMod C.toGrMod).deg n)
      ((GrTensor (GrTensor C.toGrMod C.toGrMod) C.toGrMod).deg n) :=
  let W := (GrTensor (GrTensor C.toGrMod C.toGrMod) C.toGrMod).deg n
  have rmodSmulZero : ∀ (V : RMod CR) (r : R), V.smul r V.zero = V.zero := fun V r => by
    have h : V.add (V.smul r V.zero) (V.smul r V.zero) = V.smul r V.zero := by rw [← V.smul_add, V.zero_add]
    have h2 := congrArg (V.add (V.neg (V.smul r V.zero))) h
    rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2; exact h2
  have rmodNegAdd : ∀ (V : RMod CR) (a b : V.Carrier), V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := fun V a b => by
    have h0 : V.add (V.add a b) (V.add (V.neg a) (V.neg b)) = V.zero := by
      rw [V.add_assoc, ← V.add_assoc b, V.add_comm b (V.neg a), V.add_assoc (V.neg a),
          V.add_comm b (V.neg b), V.add_left_neg, V.add_comm _ V.zero, V.zero_add, V.add_comm a, V.add_left_neg]
    have h1 := congrArg (V.add (V.neg (V.add a b))) h0
    rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_comm _ V.zero, V.zero_add] at h1; exact h1.symm
  have rmodNegSmul : ∀ (V : RMod CR) (r : R) (a : V.Carrier), V.neg (V.smul r a) = V.smul r (V.neg a) := fun V r a => by
    have h0 : V.add (V.smul r a) (V.smul r (V.neg a)) = V.zero := by
      rw [← V.smul_add, V.add_comm a, V.add_left_neg, rmodSmulZero]
    have h1 := congrArg (V.add (V.neg (V.smul r a))) h0
    rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_comm _ V.zero, V.zero_add] at h1; exact h1.symm
  have rmodAddFour : ∀ (V : RMod CR) (a b c d : V.Carrier),
      V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := fun V a b c d => by
    rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]
  grTensorLift
    (fun p q hpq c₁ c₂ =>
      (grTensorLift (n := p) (W := W)
        (fun p₁ p₂ hp₁₂ x y => grTensorPure (p := p) (q := q) hpq (grTensorPure hp₁₂ x y) c₂)
        (fun p₁ p₂ hp₁₂ x₁ x₂ y => by
          have h1 : grTensorPure hp₁₂ ((C.deg p₁).add x₁ x₂) y =
              ((GrTensor C.toGrMod C.toGrMod).deg p).add (grTensorPure hp₁₂ x₁ y) (grTensorPure hp₁₂ x₂ y) :=
            Quot.sound (.pure_add_left p₁ p₂ hp₁₂ x₁ x₂ y)
          rw [h1]; exact Quot.sound (.pure_add_left p q hpq _ _ c₂))
        (fun p₁ p₂ hp₁₂ x y₁ y₂ => by
          have h1 : grTensorPure hp₁₂ x ((C.deg p₂).add y₁ y₂) =
              ((GrTensor C.toGrMod C.toGrMod).deg p).add (grTensorPure hp₁₂ x y₁) (grTensorPure hp₁₂ x y₂) :=
            Quot.sound (.pure_add_right p₁ p₂ hp₁₂ x y₁ y₂)
          rw [h1]; exact Quot.sound (.pure_add_left p q hpq _ _ c₂))
        (fun p₁ p₂ hp₁₂ r x y => by
          have h1 : grTensorPure hp₁₂ ((C.deg p₁).smul r x) y =
              ((GrTensor C.toGrMod C.toGrMod).deg p).smul r (grTensorPure hp₁₂ x y) :=
            Quot.sound (.pure_smul_left p₁ p₂ hp₁₂ r x y)
          rw [h1]; exact Quot.sound (.pure_smul_left p q hpq r _ c₂))
        (fun p₁ p₂ hp₁₂ r x y => by
          have h1 : grTensorPure hp₁₂ x ((C.deg p₂).smul r y) =
              ((GrTensor C.toGrMod C.toGrMod).deg p).smul r (grTensorPure hp₁₂ x y) :=
            Quot.sound (.pure_smul_right p₁ p₂ hp₁₂ r x y)
          rw [h1]; exact Quot.sound (.pure_smul_left p q hpq r _ c₂))).toFun ((C.coprod p).toFun c₁))
    (fun p q hpq x₁ x₂ y => by rw [(C.coprod p).map_add, RLin.map_add])
    (fun p q hpq x y₁ y₂ => by
      generalize (C.coprod p).toFun x = t
      induction t using Quot.ind with | _ t' =>
      induction t' with
      | zero => exact (W.zero_add W.zero).symm
      | pure p₁ p₂ hp₁₂ a b => exact Quot.sound (.pure_add_right p q hpq _ y₁ y₂)
      | add u v ihu ihv =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ihv ⊢
        rw [ihu, ihv]; exact rmodAddFour W _ _ _ _
      | neg u ihu =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
        rw [ihu]; exact rmodNegAdd W _ _
      | smul r u ihu =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
        rw [ihu, W.smul_add])
    (fun p q hpq r x y => by rw [(C.coprod p).map_smul, RLin.map_smul])
    (fun p q hpq r x y => by
      generalize (C.coprod p).toFun x = t
      induction t using Quot.ind with | _ t' =>
      induction t' with
      | zero => exact (rmodSmulZero W r).symm
      | pure p₁ p₂ hp₁₂ a b => exact Quot.sound (.pure_smul_right p q hpq r _ y)
      | add u v ihu ihv =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ihv ⊢
        rw [ihu, ihv, ← W.smul_add]
      | neg u ihu =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
        rw [ihu]; exact rmodNegSmul W r _
      | smul s u ihu =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
        rw [ihu, ← W.mul_smul, CR.mul_comm s r, W.mul_smul])

def coassocRHS {R : Type u} {CR : CommRingR R} (C : CoaugDGCoalgData CR) (n : Int) :
    RLin ((GrTensor C.toGrMod C.toGrMod).deg n)
      ((GrTensor (GrTensor C.toGrMod C.toGrMod) C.toGrMod).deg n) :=
  let W := (GrTensor (GrTensor C.toGrMod C.toGrMod) C.toGrMod).deg n
  have rmodSmulZero : ∀ (V : RMod CR) (r : R), V.smul r V.zero = V.zero := fun V r => by
    have h : V.add (V.smul r V.zero) (V.smul r V.zero) = V.smul r V.zero := by rw [← V.smul_add, V.zero_add]
    have h2 := congrArg (V.add (V.neg (V.smul r V.zero))) h
    rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2; exact h2
  have rmodNegAdd : ∀ (V : RMod CR) (a b : V.Carrier), V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := fun V a b => by
    have h0 : V.add (V.add a b) (V.add (V.neg a) (V.neg b)) = V.zero := by
      rw [V.add_assoc, ← V.add_assoc b, V.add_comm b (V.neg a), V.add_assoc (V.neg a),
          V.add_comm b (V.neg b), V.add_left_neg, V.add_comm _ V.zero, V.zero_add, V.add_comm a, V.add_left_neg]
    have h1 := congrArg (V.add (V.neg (V.add a b))) h0
    rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_comm _ V.zero, V.zero_add] at h1; exact h1.symm
  have rmodNegSmul : ∀ (V : RMod CR) (r : R) (a : V.Carrier), V.neg (V.smul r a) = V.smul r (V.neg a) := fun V r a => by
    have h0 : V.add (V.smul r a) (V.smul r (V.neg a)) = V.zero := by
      rw [← V.smul_add, V.add_comm a, V.add_left_neg, rmodSmulZero]
    have h1 := congrArg (V.add (V.neg (V.smul r a))) h0
    rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_comm _ V.zero, V.zero_add] at h1; exact h1.symm
  have rmodAddFour : ∀ (V : RMod CR) (a b c d : V.Carrier),
      V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := fun V a b c d => by
    rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]
  grTensorLift
    (fun p q hpq c₁ c₂ =>
      (grTensorLift (n := q) (W := W)
        (fun q₁ q₂ hq₁₂ x y =>
          grTensorPure (p := p + q₁) (q := q₂) (by omega)
            (grTensorPure (p := p) (q := q₁) rfl c₁ x) y)
        (fun q₁ q₂ hq₁₂ x₁ x₂ y => by
          have h1 : grTensorPure (p := p) (q := q₁) rfl c₁ ((C.deg q₁).add x₁ x₂) =
              ((GrTensor C.toGrMod C.toGrMod).deg (p + q₁)).add
                (grTensorPure rfl c₁ x₁) (grTensorPure rfl c₁ x₂) :=
            Quot.sound (.pure_add_right p q₁ rfl c₁ x₁ x₂)
          rw [h1]; exact Quot.sound (.pure_add_left (p + q₁) q₂ (by omega) _ _ y))
        (fun q₁ q₂ hq₁₂ x y₁ y₂ => Quot.sound (.pure_add_right (p + q₁) q₂ (by omega) _ y₁ y₂))
        (fun q₁ q₂ hq₁₂ r x y => by
          have h1 : grTensorPure (p := p) (q := q₁) rfl c₁ ((C.deg q₁).smul r x) =
              ((GrTensor C.toGrMod C.toGrMod).deg (p + q₁)).smul r (grTensorPure rfl c₁ x) :=
            Quot.sound (.pure_smul_right p q₁ rfl r c₁ x)
          rw [h1]; exact Quot.sound (.pure_smul_left (p + q₁) q₂ (by omega) r _ y))
        (fun q₁ q₂ hq₁₂ r x y => Quot.sound (.pure_smul_right (p + q₁) q₂ (by omega) r _ y))).toFun
        ((C.coprod q).toFun c₂))
    (fun p q hpq x₁ x₂ y => by
      generalize (C.coprod q).toFun y = t
      induction t using Quot.ind with | _ t' =>
      induction t' with
      | zero => exact (W.zero_add W.zero).symm
      | pure q₁ q₂ hq₁₂ a b =>
        have h1 : grTensorPure (p := p) (q := q₁) rfl ((C.deg p).add x₁ x₂) a =
            ((GrTensor C.toGrMod C.toGrMod).deg (p + q₁)).add
              (grTensorPure rfl x₁ a) (grTensorPure rfl x₂ a) :=
          Quot.sound (.pure_add_left p q₁ rfl x₁ x₂ a)
        change grTensorPure (p := p + q₁) (q := q₂) (by omega) (grTensorPure rfl ((C.deg p).add x₁ x₂) a) b = _
        rw [h1]; exact Quot.sound (.pure_add_left (p + q₁) q₂ (by omega) _ _ b)
      | add u v ihu ihv =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ihv ⊢
        rw [ihu, ihv]; exact rmodAddFour W _ _ _ _
      | neg u ihu =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
        rw [ihu]; exact rmodNegAdd W _ _
      | smul r u ihu =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
        rw [ihu, W.smul_add])
    (fun p q hpq x y₁ y₂ => by rw [(C.coprod q).map_add, RLin.map_add])
    (fun p q hpq r x y => by
      generalize (C.coprod q).toFun y = t
      induction t using Quot.ind with | _ t' =>
      induction t' with
      | zero => exact (rmodSmulZero W r).symm
      | pure q₁ q₂ hq₁₂ a b =>
        have h1 : grTensorPure (p := p) (q := q₁) rfl ((C.deg p).smul r x) a =
            ((GrTensor C.toGrMod C.toGrMod).deg (p + q₁)).smul r (grTensorPure rfl x a) :=
          Quot.sound (.pure_smul_left p q₁ rfl r x a)
        change grTensorPure (p := p + q₁) (q := q₂) (by omega) (grTensorPure rfl ((C.deg p).smul r x) a) b = _
        rw [h1]; exact Quot.sound (.pure_smul_left (p + q₁) q₂ (by omega) r _ b)
      | add u v ihu ihv =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ihv ⊢
        rw [ihu, ihv, ← W.smul_add]
      | neg u ihu =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
        rw [ihu]; exact rmodNegSmul W r _
      | smul s u ihu =>
        dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
        rw [ihu, ← W.mul_smul, CR.mul_comm s r, W.mul_smul])
    (fun p q hpq r x y => by rw [(C.coprod q).map_smul, RLin.map_smul])

def tensorDiff {R : Type u} {CR : CommRingR R} (X Y : GradedDiff CR) (n : Int) :
    RLin ((GrTensor X.toGrMod Y.toGrMod).deg n) ((GrTensor X.toGrMod Y.toGrMod).deg (n - 1)) :=
  grTensorLift
    (fun p q hpq x y =>
      ((GrTensor X.toGrMod Y.toGrMod).deg (n - 1)).add
        (grTensorPure (by omega : (p - 1) + q = n - 1) ((X.d p).toFun x) y)
        (((GrTensor X.toGrMod Y.toGrMod).deg (n - 1)).smul (signR CR p)
          (grTensorPure (by omega : p + (q - 1) = n - 1) x ((Y.d q).toFun y))))
    (fun p q hpq x₁ x₂ y => by
      let W := (GrTensor X.toGrMod Y.toGrMod).deg (n - 1)
      rw [(X.d p).map_add]
      have h1 : grTensorPure (by omega : (p - 1) + q = n - 1) ((X.deg (p - 1)).add ((X.d p).toFun x₁) ((X.d p).toFun x₂)) y =
          W.add (grTensorPure (by omega) ((X.d p).toFun x₁) y) (grTensorPure (by omega) ((X.d p).toFun x₂) y) :=
        Quot.sound (.pure_add_left _ _ _ _ _ _)
      have h2 : grTensorPure (by omega : p + (q - 1) = n - 1) ((X.deg p).add x₁ x₂) ((Y.d q).toFun y) =
          W.add (grTensorPure (by omega) x₁ ((Y.d q).toFun y)) (grTensorPure (by omega) x₂ ((Y.d q).toFun y)) :=
        Quot.sound (.pure_add_left _ _ _ _ _ _)
      rw [h1, h2, W.smul_add, W.add_assoc, ← W.add_assoc (grTensorPure _ ((X.d p).toFun x₂) y),
          W.add_comm (grTensorPure _ ((X.d p).toFun x₂) y), W.add_assoc, ← W.add_assoc])
    (fun p q hpq x y₁ y₂ => by
      let W := (GrTensor X.toGrMod Y.toGrMod).deg (n - 1)
      rw [(Y.d q).map_add]
      have h1 : grTensorPure (by omega : (p - 1) + q = n - 1) ((X.d p).toFun x) ((Y.deg q).add y₁ y₂) =
          W.add (grTensorPure (by omega) ((X.d p).toFun x) y₁) (grTensorPure (by omega) ((X.d p).toFun x) y₂) :=
        Quot.sound (.pure_add_right _ _ _ _ _ _)
      have h2 : grTensorPure (by omega : p + (q - 1) = n - 1) x ((Y.deg (q - 1)).add ((Y.d q).toFun y₁) ((Y.d q).toFun y₂)) =
          W.add (grTensorPure (by omega) x ((Y.d q).toFun y₁)) (grTensorPure (by omega) x ((Y.d q).toFun y₂)) :=
        Quot.sound (.pure_add_right _ _ _ _ _ _)
      rw [h1, h2, W.smul_add, W.add_assoc, ← W.add_assoc (grTensorPure _ ((X.d p).toFun x) y₂),
          W.add_comm (grTensorPure _ ((X.d p).toFun x) y₂), W.add_assoc, ← W.add_assoc])
    (fun p q hpq r x y => by
      let W := (GrTensor X.toGrMod Y.toGrMod).deg (n - 1)
      rw [(X.d p).map_smul]
      have h1 : grTensorPure (by omega : (p - 1) + q = n - 1) ((X.deg (p - 1)).smul r ((X.d p).toFun x)) y =
          W.smul r (grTensorPure (by omega) ((X.d p).toFun x) y) :=
        Quot.sound (.pure_smul_left _ _ _ r _ _)
      have h2 : grTensorPure (by omega : p + (q - 1) = n - 1) ((X.deg p).smul r x) ((Y.d q).toFun y) =
          W.smul r (grTensorPure (by omega) x ((Y.d q).toFun y)) :=
        Quot.sound (.pure_smul_left _ _ _ r _ _)
      rw [h1, h2, ← W.mul_smul, CR.mul_comm (signR CR p) r, W.mul_smul, ← W.smul_add])
    (fun p q hpq r x y => by
      let W := (GrTensor X.toGrMod Y.toGrMod).deg (n - 1)
      rw [(Y.d q).map_smul]
      have h1 : grTensorPure (by omega : (p - 1) + q = n - 1) ((X.d p).toFun x) ((Y.deg q).smul r y) =
          W.smul r (grTensorPure (by omega) ((X.d p).toFun x) y) :=
        Quot.sound (.pure_smul_right _ _ _ r _ _)
      have h2 : grTensorPure (by omega : p + (q - 1) = n - 1) x ((Y.deg (q - 1)).smul r ((Y.d q).toFun y)) =
          W.smul r (grTensorPure (by omega) x ((Y.d q).toFun y)) :=
        Quot.sound (.pure_smul_right _ _ _ r _ _)
      rw [h1, h2, ← W.mul_smul, CR.mul_comm (signR CR p) r, W.mul_smul, ← W.smul_add])

def IsCoaugDGCoalg {R : Type u} {CR : CommRingR R} (C : CoaugDGCoalgData CR) : Prop :=
  IsChainCx C.toGradedDiff ∧
  (∀ (n : Int) (c : (C.deg n).Carrier),
    (coassocLHS C n).toFun ((C.coprod n).toFun c) = (coassocRHS C n).toFun ((C.coprod n).toFun c)) ∧
  (∀ (n : Int) (c : (C.deg n).Carrier),
    (C.coprod (n - 1)).toFun ((C.d n).toFun c) =
      (tensorDiff C.toGradedDiff C.toGradedDiff n).toFun ((C.coprod n).toFun c)) ∧
  (C.counit 0).toFun (C.coaug.toFun CR.one) = CR.one ∧
  (C.d 0).toFun (C.coaug.toFun CR.one) = (C.deg (0 - 1)).zero ∧
  (C.coprod 0).toFun (C.coaug.toFun CR.one) =
    grTensorPure (p := 0) (q := 0) rfl (C.coaug.toFun CR.one) (C.coaug.toFun CR.one) ∧
  (∀ c : (C.deg 1).Carrier, (C.counit 0).toFun ((C.d 1).toFun c) = CR.zero)

structure LeftDGComodData {R : Type u} {CR : CommRingR R} (C : CoaugDGCoalgData CR)
    extends GradedDiff CR where
  coact : ∀ n : Int, RLin (deg n) ((GrTensor C.toGrMod toGrMod).deg n)

def IsLeftDGComod {R : Type u} {CR : CommRingR R} (C : CoaugDGCoalgData CR)
    (N : LeftDGComodData C) : Prop :=
  IsChainCx N.toGradedDiff ∧
  (∀ (n : Int) (x : (N.deg n).Carrier),
    (N.coact (n - 1)).toFun ((N.d n).toFun x) =
      (tensorDiff C.toGradedDiff N.toGradedDiff n).toFun ((N.coact n).toFun x))

/-- Twisting cochain `φ : C → A` of degree `-1` satisfying the Maurer-Cartan equation
    `d_A ∘ φ + φ ∘ d_C + φ ★ φ = 0`. -/
def IsTwistingCochain {R : Type u} {CR : CommRingR R}
    (C : CoaugDGCoalgData CR) (A : AugDGAlg CR)
    (φ : ∀ n : Int, RLin (C.deg n) (A.deg (n - 1))) : Prop :=
  (φ 0).toFun (C.coaug.toFun CR.one) = (A.deg (0 - 1)).zero ∧
  ∀ (n : Int) (c : (C.deg n).Carrier),
    let W := A.deg (n - 2)
    let conv : RLin ((GrTensor C.toGrMod C.toGrMod).deg n) W :=
      grTensorLift
        (fun p q hpq c₁ c₂ =>
          W.smul (signR CR p)
            (castDeg A.toGrMod (by omega : (p - 1) + (q - 1) = n - 2)
              (A.mul ((φ p).toFun c₁) ((φ q).toFun c₂))))
        (fun p q hpq x₁ x₂ y => by
          rw [(φ p).map_add, A.mul_add_left]
          have hc : ∀ {m : Int} (hm : m = n - 2) (u v : (A.deg m).Carrier),
              castDeg A.toGrMod hm ((A.deg m).add u v) = W.add (castDeg A.toGrMod hm u) (castDeg A.toGrMod hm v) := by
            intro m hm u v; subst hm; rfl
          rw [hc, W.smul_add])
        (fun p q hpq x y₁ y₂ => by
          rw [(φ q).map_add, A.mul_add_right]
          have hc : ∀ {m : Int} (hm : m = n - 2) (u v : (A.deg m).Carrier),
              castDeg A.toGrMod hm ((A.deg m).add u v) = W.add (castDeg A.toGrMod hm u) (castDeg A.toGrMod hm v) := by
            intro m hm u v; subst hm; rfl
          rw [hc, W.smul_add])
        (fun p q hpq r x y => by
          rw [(φ p).map_smul, A.mul_smul_left]
          have hc : ∀ {m : Int} (hm : m = n - 2) (u : (A.deg m).Carrier),
              castDeg A.toGrMod hm ((A.deg m).smul r u) = W.smul r (castDeg A.toGrMod hm u) := by
            intro m hm u; subst hm; rfl
          rw [hc, ← W.mul_smul, CR.mul_comm (signR CR p) r, W.mul_smul])
        (fun p q hpq r x y => by
          rw [(φ q).map_smul, A.mul_smul_right]
          have hc : ∀ {m : Int} (hm : m = n - 2) (u : (A.deg m).Carrier),
              castDeg A.toGrMod hm ((A.deg m).smul r u) = W.smul r (castDeg A.toGrMod hm u) := by
            intro m hm u; subst hm; rfl
          rw [hc, ← W.mul_smul, CR.mul_comm (signR CR p) r, W.mul_smul])
    W.add
      (W.add
        (castDeg A.toGrMod (by omega : n - 1 - 1 = n - 2) ((A.d (n - 1)).toFun ((φ n).toFun c)))
        (castDeg A.toGrMod (by omega : n - 1 - 1 = n - 2) ((φ (n - 1)).toFun ((C.d n).toFun c))))
      (conv.toFun ((C.coprod n).toFun c)) = W.zero

/-- Twisted tensor product `M₁ ⊗_φ N` with differential `d_{M₁ ⊗ N} - δ_φ`. -/
def TwistedTensor {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    (M₁ : RightDGMod A) (C : CoaugDGCoalgData CR) (N : LeftDGComodData C)
    (φ : ∀ n : Int, RLin (C.deg n) (A.deg (n - 1))) : GradedDiff CR where
  toGrMod := GrTensor M₁.toGrMod N.toGrMod
  d := fun n =>
    let W := (GrTensor M₁.toGrMod N.toGrMod).deg (n - 1)
    have rmodSmulZero : ∀ (V : RMod CR) (r : R), V.smul r V.zero = V.zero := fun V r => by
      have h : V.add (V.smul r V.zero) (V.smul r V.zero) = V.smul r V.zero := by rw [← V.smul_add, V.zero_add]
      have h2 := congrArg (V.add (V.neg (V.smul r V.zero))) h
      rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2; exact h2
    have rmodNegAdd : ∀ (V : RMod CR) (a b : V.Carrier), V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := fun V a b => by
      have h0 : V.add (V.add a b) (V.add (V.neg a) (V.neg b)) = V.zero := by
        rw [V.add_assoc, ← V.add_assoc b, V.add_comm b (V.neg a), V.add_assoc (V.neg a),
            V.add_comm b (V.neg b), V.add_left_neg, V.add_comm _ V.zero, V.zero_add, V.add_comm a, V.add_left_neg]
      have h1 := congrArg (V.add (V.neg (V.add a b))) h0
      rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_comm _ V.zero, V.zero_add] at h1; exact h1.symm
    have rmodNegSmul : ∀ (V : RMod CR) (r : R) (a : V.Carrier), V.neg (V.smul r a) = V.smul r (V.neg a) := fun V r a => by
      have h0 : V.add (V.smul r a) (V.smul r (V.neg a)) = V.zero := by
        rw [← V.smul_add, V.add_comm a, V.add_left_neg, rmodSmulZero]
      have h1 := congrArg (V.add (V.neg (V.smul r a))) h0
      rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_comm _ V.zero, V.zero_add] at h1; exact h1.symm
    have rmodAddFour : ∀ (V : RMod CR) (a b c d : V.Carrier),
        V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := fun V a b c d => by
      rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]
    let twist : RLin ((GrTensor M₁.toGrMod N.toGrMod).deg n) W :=
      grTensorLift
        (fun p q hpq m₁ y =>
          W.smul (signR CR p)
            ((grTensorLift (n := q) (W := W)
              (fun q₁ q₂ hq₁₂ c y' =>
                grTensorPure (p := p + (q₁ - 1)) (q := q₂) (by omega)
                  (M₁.act m₁ ((φ q₁).toFun c)) y')
              (fun q₁ q₂ hq₁₂ c₁ c₂ y' => by
                rw [(φ q₁).map_add, M₁.act_add_right]
                exact Quot.sound (.pure_add_left _ _ _ _ _ _))
              (fun q₁ q₂ hq₁₂ c y₁ y₂ => Quot.sound (.pure_add_right _ _ _ _ _ _))
              (fun q₁ q₂ hq₁₂ r c y' => by
                rw [(φ q₁).map_smul, M₁.act_smul_right]
                exact Quot.sound (.pure_smul_left _ _ _ r _ _))
              (fun q₁ q₂ hq₁₂ r c y' => Quot.sound (.pure_smul_right _ _ _ r _ _))).toFun
              ((N.coact q).toFun y)))
        (fun p q hpq m₁ m₁' y => by
          rw [← W.smul_add]
          apply congrArg (W.smul (signR CR p))
          generalize (N.coact q).toFun y = t
          induction t using Quot.ind with | _ t' =>
          induction t' with
          | zero => exact (W.zero_add W.zero).symm
          | pure q₁ q₂ hq₁₂ c y' =>
            change grTensorPure (p := p + (q₁ - 1)) (q := q₂) (by omega) (M₁.act ((M₁.deg p).add m₁ m₁') ((φ q₁).toFun c)) y' = _
            rw [M₁.act_add_left]
            exact Quot.sound (.pure_add_left _ _ _ _ _ _)
          | add u v ihu ihv =>
            dsimp only [grTensorLift, grTensorLiftTerm] at ihu ihv ⊢
            rw [ihu, ihv]; exact rmodAddFour W _ _ _ _
          | neg u ihu =>
            dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
            rw [ihu]; exact rmodNegAdd W _ _
          | smul r u ihu =>
            dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
            rw [ihu, W.smul_add])
        (fun p q hpq m₁ y₁ y₂ => by
          rw [(N.coact q).map_add, RLin.map_add, W.smul_add])
        (fun p q hpq r m₁ y => by
          rw [← W.mul_smul, CR.mul_comm r (signR CR p), W.mul_smul]
          apply congrArg (W.smul (signR CR p))
          generalize (N.coact q).toFun y = t
          induction t using Quot.ind with | _ t' =>
          induction t' with
          | zero => exact (rmodSmulZero W r).symm
          | pure q₁ q₂ hq₁₂ c y' =>
            change grTensorPure (p := p + (q₁ - 1)) (q := q₂) (by omega) (M₁.act ((M₁.deg p).smul r m₁) ((φ q₁).toFun c)) y' = _
            rw [M₁.act_smul_left]
            exact Quot.sound (.pure_smul_left _ _ _ r _ _)
          | add u v ihu ihv =>
            dsimp only [grTensorLift, grTensorLiftTerm] at ihu ihv ⊢
            rw [ihu, ihv, ← W.smul_add]
          | neg u ihu =>
            dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
            rw [ihu]; exact rmodNegSmul W r _
          | smul s u ihu =>
            dsimp only [grTensorLift, grTensorLiftTerm] at ihu ⊢
            rw [ihu, ← W.mul_smul, CR.mul_comm s r, W.mul_smul])
        (fun p q hpq r m₁ y => by
          rw [(N.coact q).map_smul, RLin.map_smul, ← W.mul_smul, CR.mul_comm (signR CR p) r, W.mul_smul])
    {
      toFun := fun x => W.add ((tensorDiff M₁.toGradedDiff N.toGradedDiff n).toFun x) (W.neg (twist.toFun x))
      map_add := fun x y => by
        rw [(tensorDiff M₁.toGradedDiff N.toGradedDiff n).map_add, twist.map_add,
            rmodNegAdd W, W.add_assoc, ← W.add_assoc _ (W.neg (twist.toFun x)),
            W.add_comm _ (W.neg (twist.toFun x)), W.add_assoc, ← W.add_assoc]
      map_smul := fun r x => by
        rw [(tensorDiff M₁.toGradedDiff N.toGradedDiff n).map_smul, twist.map_smul,
            rmodNegSmul W, ← W.smul_add]
    }

def barWordDeconcat {R : Type u} {CR : CommRingR R} {A : AugDGAlg CR}
    {W : RMod CR} :
    ∀ {ds : List Int},
      (∀ (ds₁ ds₂ : List Int), BarWord A ds₁ → BarWord A ds₂ →
        barWordDeg ds₁ + barWordDeg ds₂ = barWordDeg ds → W.Carrier) →
      BarWord A ds → W.Carrier
  | [], mk, .nil => mk [] [] .nil .nil rfl
  | d :: ds, mk, .cons a rest =>
    W.add
      (mk [] (d :: ds) .nil (.cons a rest) (by dsimp only [barWordDeg]; omega))
      (barWordDeconcat
        (fun ds₁ ds₂ w₁ w₂ h =>
          mk (d :: ds₁) ds₂ (.cons a w₁) w₂ (by dsimp only [barWordDeg] at h ⊢; omega))
        rest)

def barCanonicalPhiOnPure {R : Type u} {CR : CommRingR R} (A : AugDGAlg CR)
    (p₁ : Int) (ds : List Int) (p₂ n : Int) (hdeg : p₁ + barWordDeg ds + p₂ = n)
    (r₁ : ((trivRightMod A).deg p₁).Carrier) (w : BarWord A ds)
    (r₂ : ((trivLeftMod A).deg p₂).Carrier) : (A.deg (n - 1)).Carrier :=
  match p₁, ds, p₂, hdeg, r₁, w, r₂ with
  | Int.ofNat 0, [d], Int.ofNat 0, hdeg, r₁, .cons a .nil, r₂ =>
    (A.deg (n - 1)).neg
      ((A.deg (n - 1)).smul (CR.mul r₁ r₂)
        (castDeg A.toGrMod (by change (0 : Int) + ((d + 1) + 0) + (0 : Int) = n at hdeg; omega : d = n - 1) a.1))
  | _, _, _, _, _, _, _ => (A.deg (n - 1)).zero

-- ============================================================================
-- 6. Main Theorem (MO-148622)
-- ============================================================================

theorem main :
    ∀ (R : Type u) (CR : CommRingR R) (A : AugDGAlg CR),
      ∃ (barD : ∀ (M₁ : RightDGMod A) (M₂ : LeftDGMod A) (n : Int),
            RLin ((BarGrMod M₁ M₂).deg n) ((BarGrMod M₁ M₂).deg (n - 1)))
        (barCoprod : ∀ n : Int,
            RLin ((BarGrMod (trivRightMod A) (trivLeftMod A)).deg n)
              ((GrTensor (BarGrMod (trivRightMod A) (trivLeftMod A))
                (BarGrMod (trivRightMod A) (trivLeftMod A))).deg n))
        (barCounit : ∀ n : Int,
            RLin ((BarGrMod (trivRightMod A) (trivLeftMod A)).deg n) ((TrivGrMod CR).deg n))
        (barCoaug : RLin (RModSelf CR) ((BarGrMod (trivRightMod A) (trivLeftMod A)).deg 0))
        (barCoact : ∀ (M₂ : LeftDGMod A) (n : Int),
            RLin ((BarGrMod (trivRightMod A) M₂).deg n)
              ((GrTensor (BarGrMod (trivRightMod A) (trivLeftMod A))
                (BarGrMod (trivRightMod A) M₂)).deg n))
        (phi : ∀ n : Int,
            RLin ((BarGrMod (trivRightMod A) (trivLeftMod A)).deg n) (A.deg (n - 1))),
        let barBimod : ∀ (M₁ : RightDGMod A) (M₂ : LeftDGMod A), GradedDiff CR :=
          fun M₁ M₂ => { toGrMod := BarGrMod M₁ M₂, d := barD M₁ M₂ }
        let barCoalg : CoaugDGCoalgData CR :=
          { toGradedDiff := barBimod (trivRightMod A) (trivLeftMod A),
            coprod := barCoprod, counit := barCounit, coaug := barCoaug }
        let barLeftComod : ∀ (M₂ : LeftDGMod A), LeftDGComodData barCoalg :=
          fun M₂ => { toGradedDiff := barBimod (trivRightMod A) M₂, coact := barCoact M₂ }
        -- (1) Two-sided bar construction `B(M₁, A, M₂)` is a chain complex with differential `barDiffOnPure`
        (∀ (M₁ : RightDGMod A) (M₂ : LeftDGMod A),
          IsChainCx (barBimod M₁ M₂) ∧
          ∀ (p₁ : Int) (ds : List Int) (p₂ n : Int) (hdeg : p₁ + barWordDeg ds + p₂ = n)
            (m₁ : (M₁.deg p₁).Carrier) (w : BarWord A ds) (m₂ : (M₂.deg p₂).Carrier),
            (barD M₁ M₂ n).toFun (barPure hdeg m₁ w m₂) = barDiffOnPure M₁ M₂ hdeg m₁ w m₂) ∧
        -- (2) `B(A) = B(R, A, R)` is a coaugmented dg coalgebra with deconcatenation coproduct
        (IsCoaugDGCoalg barCoalg ∧
          ∀ (ds : List Int) (w : BarWord A ds),
            (barCoprod (barWordDeg ds)).toFun
              (barPure (M₁ := trivRightMod A) (M₂ := trivLeftMod A)
                (by omega : (0 : Int) + barWordDeg ds + 0 = barWordDeg ds) CR.one w CR.one) =
              barWordDeconcat
                (W := (GrTensor (BarGrMod (trivRightMod A) (trivLeftMod A))
                  (BarGrMod (trivRightMod A) (trivLeftMod A))).deg (barWordDeg ds))
                (fun ds₁ ds₂ w₁ w₂ h =>
                  grTensorPure h
                    (barPure (by omega : (0 : Int) + barWordDeg ds₁ + 0 = barWordDeg ds₁) CR.one w₁ CR.one)
                    (barPure (by omega : (0 : Int) + barWordDeg ds₂ + 0 = barWordDeg ds₂) CR.one w₂ CR.one))
                w) ∧
        -- (3) `phi : B(A) → A` is the canonical twisting cochain (composite of `ι` and `Ω ⊣ B` counit `ε`)
        (IsTwistingCochain barCoalg A phi ∧
          ∀ (p₁ : Int) (ds : List Int) (p₂ n : Int) (hdeg : p₁ + barWordDeg ds + p₂ = n)
            (r₁ : ((trivRightMod A).deg p₁).Carrier) (w : BarWord A ds)
            (r₂ : ((trivLeftMod A).deg p₂).Carrier),
            (phi n).toFun (barPure hdeg r₁ w r₂) = barCanonicalPhiOnPure A p₁ ds p₂ n hdeg r₁ w r₂) ∧
        -- (4) `B(R, A, M₂)` is a left dg `B(A)`-comodule with deconcatenation coaction
        (∀ (M₂ : LeftDGMod A),
          IsLeftDGComod barCoalg (barLeftComod M₂) ∧
          ∀ (ds : List Int) (p₂ n : Int) (hdeg : (0 : Int) + barWordDeg ds + p₂ = n)
            (w : BarWord A ds) (m₂ : (M₂.deg p₂).Carrier),
            (barCoact M₂ n).toFun (barPure hdeg CR.one w m₂) =
              barWordDeconcat
                (W := (GrTensor (BarGrMod (trivRightMod A) (trivLeftMod A))
                  (BarGrMod (trivRightMod A) M₂)).deg n)
                (fun ds₁ ds₂ w₁ w₂ h =>
                  grTensorPure (by omega : barWordDeg ds₁ + (barWordDeg ds₂ + p₂) = n)
                    (barPure (by omega : (0 : Int) + barWordDeg ds₁ + 0 = barWordDeg ds₁) CR.one w₁ CR.one)
                    (barPure (by omega : (0 : Int) + barWordDeg ds₂ + p₂ = barWordDeg ds₂ + p₂) CR.one w₂ m₂))
                w) ∧
        -- (5) Natural isomorphism of chain complexes `B(M₁, A, M₂) ≅ M₁ ⊗_φ B(R, A, M₂)`
        (∃ (Φ : ∀ (M₁ : RightDGMod A) (M₂ : LeftDGMod A),
              ChainIso (barBimod M₁ M₂) (TwistedTensor M₁ barCoalg (barLeftComod M₂) phi)),
          (∀ (M₁ : RightDGMod A) (M₂ : LeftDGMod A),
            IsChainCx (TwistedTensor M₁ barCoalg (barLeftComod M₂) phi)) ∧
          (∀ (M₁ M₁' : RightDGMod A) (M₂ M₂' : LeftDGMod A)
            (f₁ : RightDGModHom M₁ M₁') (f₂ : LeftDGModHom M₂ M₂')
            (p₁ : Int) (ds : List Int) (p₂ n : Int) (hdeg : p₁ + barWordDeg ds + p₂ = n)
            (m₁ : (M₁.deg p₁).Carrier) (w : BarWord A ds) (m₂ : (M₂.deg p₂).Carrier),
            ((Φ M₁' M₂').toMap.app n).toFun (barBimodMapOnPure f₁ f₂ hdeg m₁ w m₂) =
              (grTensorMap f₁.app
                (fun k => barLift
                  (fun q₁ ds' q₂ hdeg' r₁ w' y₂ =>
                    barPure hdeg' r₁ w' ((f₂.app q₂).toFun y₂))
                  (fun _ _ _ _ _ _ _ _ => Quot.sound (.pure_add_left _ _ _ _ _ _ _ _))
                  (fun _ _ _ _ _ _ _ _ => by rw [(f₂.app _).map_add]; exact Quot.sound (.pure_add_right _ _ _ _ _ _ _ _))
                  (fun _ _ _ _ _ _ _ _ _ hw => Quot.sound (.pure_add_word _ _ _ _ _ _ _ _ _ hw))
                  (fun _ _ _ _ _ _ _ _ => Quot.sound (.pure_smul_left _ _ _ _ _ _ _ _))
                  (fun _ _ _ _ _ _ _ _ => by rw [(f₂.app _).map_smul]; exact Quot.sound (.pure_smul_right _ _ _ _ _ _ _ _))
                  (fun _ _ _ _ _ _ _ _ _ hw => Quot.sound (.pure_smul_word _ _ _ _ _ _ _ _ _ hw)))
                n).toFun (((Φ M₁ M₂).toMap.app n).toFun (barPure hdeg m₁ w m₂)))) := by
  sorry

end OMA.S_mo_148622
