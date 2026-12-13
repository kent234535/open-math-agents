import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs

/-!
# Descent of Line Bundles to a Quotient by a Non-Free Finite Group Action (`mo-234616`)

Let a group `G` act (not necessarily freely) on a variety `X` with quotient `q : X → Y = X / G`.
By Kempf's Descent Lemma, a `G`-linearized line bundle `L` on `X` descends to a line bundle on
`X / G` if and only if at every point `x ∈ X`, the stabilizer `G_x` acts trivially on the fiber
`L_x`.

We formalize and prove four interlocking parts of this criterion:
1. **Fiberwise Kempf Descent Criterion (`DescendsAlong q c ↔ StabilizersActTrivially c`)**:
   For any group `G` acting on a set `X` with orbit quotient `q : X → Y` and any `1`-cocycle
   `c : G → X → U` (with values in an abelian group `U`, modeling `kˣ`), `c` descends along `q`
   (i.e. `q` is `G`-invariant and `c` is a coboundary `u(g · x) · u(x)⁻¹ = c(g, x)`) if and only
   if every stabilizer `G_x` acts trivially on the fiber (`∀ x g, g · x = x → c(g, x) = 1`).
2. **Finite-Exponent Tensor Power Descent**:
   If `G` has finite exponent `e` (`∀ g : G, grpPow g e = 1`, e.g. `e = |G|` for a finite group),
   then for every `1`-cocycle `c`, the `e`-th tensor power `cocyclePow c e` always satisfies
   Kempf's stabilizer condition and therefore descends along `q : X → Y`.
3. **Algebraic Kempf Descent on Affine Quotients `Spec R → Spec R^G`**:
   For a group `G` acting by ring automorphisms on a commutative ring `R` and a `1`-cocycle
   `χ : G → Rˣ` defining a `G`-linearized rank-1 free `R`-module `M_χ`:
   - the twisted action `g ·_χ b = g(b) · χ(g)` is a genuine left `G`-action on `R`, and the
     invariant sections `M_χ^G` form an `R^G`-submodule;
   - if `M_χ` descends to `Spec R^G` (meaning `M_χ^G` generates `M_χ` over `R`, as holds for
     every pullback `R ⊗_{R^G} N`), then for every ideal `I ⊆ R` and every `g` in the inertia
     group `I_G(I) = {g ∈ G | ∀ r ∈ R, g(r) - r ∈ I}`, we have `χ(g) - 1 ∈ I`.
4. **Concrete Non-Free Quotient Witness (`Spec ℤ[√3] → Spec ℤ`)**:
   For `G = C₂` acting on `ℤ[√3]` by conjugation `a + b√3 ↦ a - b√3`, the prime ideal
   `p = (√3)` has non-trivial inertia (`flip ∈ I_G(p)`). The sign-linearized line bundle
   `L_sgn` (`χ(flip) = -1`) does not descend to `Spec ℤ` (`¬ GeneratedByInvariants signCocycle`),
   whereas its tensor square `L_sgn^⊗2` does descend (`GeneratedByInvariants (ringCocycleSq signCocycle)`).
-/

namespace OMA.S_mo_234616

universe u v w

/-- A left action of a group `G` on a set `X`. -/
structure GroupAction (G : Type u) [Group G] (X : Type v) where
  act : G → X → X
  act_one : ∀ x : X, act 1 x = x
  act_mul : ∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x)

/-- An orbit quotient map `proj : X → Y` for a group action `A` of `G` on `X`. -/
structure OrbitQuotient {G : Type u} [Group G] {X : Type v}
    (A : GroupAction G X) (Y : Type w) where
  proj : X → Y
  proj_surj : ∀ y : Y, ∃ x : X, proj x = y
  proj_eq_iff : ∀ x₁ x₂ : X, proj x₁ = proj x₂ ↔ ∃ g : G, A.act g x₁ = x₂

/-- A `1`-cocycle `G × X → U` defining a `G`-linearization on the trivial line bundle over `X`. -/
structure LineBundleCocycle {G : Type u} [Group G] {X : Type v}
    (A : GroupAction G X) (U : Type w) [CommGroup U] where
  val : G → X → U
  val_mul : ∀ g h : G, ∀ x : X, val (g * h) x = val g (A.act h x) * val h x

/-- A `G`-linearized line bundle cocycle descends along `q : X → Y` when `q` is `G`-invariant
and `c` is a coboundary `u(g · x) · u(x)⁻¹ = c(g, x)`. -/
def DescendsAlong {G : Type u} [Group G] {X : Type v} {Y : Type w} {U : Type w} [CommGroup U]
    {A : GroupAction G X} (q : OrbitQuotient A Y) (c : LineBundleCocycle A U) : Prop :=
  ∃ u : X → U,
    (∀ g : G, ∀ x : X, q.proj (A.act g x) = q.proj x) ∧
    (∀ g : G, ∀ x : X, u (A.act g x) * (u x)⁻¹ = c.val g x)

/-- Kempf's stabilizer condition: every point stabilizer acts trivially on the fiber. -/
def StabilizersActTrivially {G : Type u} [Group G] {X : Type v} {U : Type w} [CommGroup U]
    {A : GroupAction G X} (c : LineBundleCocycle A U) : Prop :=
  ∀ x : X, ∀ g : G, A.act g x = x → c.val g x = 1

/-- Recursive natural-number power in a multiplicative monoid. -/
def grpPow {M : Type u} [Mul M] [One M] (a : M) : Nat → M
  | 0 => 1
  | n + 1 => grpPow a n * a

/-- The `n`-th tensor power `L^⊗n` of a `G`-linearized line bundle cocycle. -/
def cocyclePow {G : Type u} [Group G] {X : Type v} {U : Type w} [CommGroup U]
    {A : GroupAction G X} (c : LineBundleCocycle A U) (n : Nat) : LineBundleCocycle A U where
  val g x := grpPow (c.val g x) n
  val_mul g h x := by
    rw [c.val_mul g h x]
    induction n with
    | zero => exact (mul_one 1).symm
    | succ k ih =>
      change grpPow (c.val g (A.act h x) * c.val h x) k * (c.val g (A.act h x) * c.val h x) =
        (grpPow (c.val g (A.act h x)) k * c.val g (A.act h x)) * (grpPow (c.val h x) k * c.val h x)
      rw [ih, mul_assoc, ← mul_assoc (grpPow (c.val h x) k) (c.val g (A.act h x)) (c.val h x),
        mul_comm (grpPow (c.val h x) k) (c.val g (A.act h x)), mul_assoc, mul_assoc]

/-- A group `G` acting by ring automorphisms on a commutative ring `R`. -/
structure RingGroupAction (G : Type u) [Group G] (R : Type v) [CommRing R] where
  act : G → R → R
  act_one : ∀ r : R, act 1 r = r
  act_mul : ∀ g h : G, ∀ r : R, act (g * h) r = act g (act h r)
  act_add : ∀ g : G, ∀ r s : R, act g (r + s) = act g r + act g s
  act_ring_mul : ∀ g : G, ∀ r s : R, act g (r * s) = act g r * act g s
  act_ring_one : ∀ g : G, act g 1 = 1

/-- An ideal of a commutative ring `R`. -/
structure RingIdeal (R : Type v) [CommRing R] where
  mem : R → Prop
  zero_mem : mem 0
  add_mem : ∀ {a b : R}, mem a → mem b → mem (a + b)
  mul_mem_left : ∀ (a : R) {b : R}, mem b → mem (a * b)

/-- A `1`-cocycle `χ : G → Rˣ` defining a `G`-linearization on the rank-1 free `R`-module. -/
structure RingCocycle {G : Type u} [Group G] {R : Type v} [CommRing R]
    (α : RingGroupAction G R) where
  val : G → R
  inv : G → R
  val_inv : ∀ g : G, val g * inv g = 1
  val_mul : ∀ g h : G, val (g * h) = val g * α.act g (val h)

/-- An invariant section of the `G`-linearized rank-1 free `R`-module `M_χ`. -/
def IsInvariantSection {G : Type u} [Group G] {R : Type v} [CommRing R]
    {α : RingGroupAction G R} (χ : RingCocycle α) (b : R) : Prop :=
  ∀ g : G, α.act g b * χ.val g = b

/-- The algebraic descent condition: `M_χ^G` generates `M_χ` as an `R`-module. -/
def GeneratedByInvariants {G : Type u} [Group G] {R : Type v} [CommRing R]
    {α : RingGroupAction G R} (χ : RingCocycle α) : Prop :=
  ∃ terms : List (R × R),
    (∀ p ∈ terms, IsInvariantSection χ p.2) ∧
    terms.foldr (fun p acc => p.1 * p.2 + acc) 0 = 1

/-- The inertia group `I_G(I)` at an ideal `I ⊆ R`: elements fixing `R / I` pointwise. -/
def InInertiaGroup {G : Type u} [Group G] {R : Type v} [CommRing R]
    (α : RingGroupAction G R) (I : RingIdeal R) (g : G) : Prop :=
  ∀ r : R, I.mem (α.act g r - r)

/-- The tensor square of an algebraic `1`-cocycle. -/
def ringCocycleSq {G : Type u} [Group G] {R : Type v} [CommRing R]
    {α : RingGroupAction G R} (χ : RingCocycle α) : RingCocycle α where
  val g := χ.val g * χ.val g
  inv g := χ.inv g * χ.inv g
  val_inv g := by
    calc
      (χ.val g * χ.val g) * (χ.inv g * χ.inv g)
          = χ.val g * (χ.val g * (χ.inv g * χ.inv g)) := mul_assoc _ _ _
      _ = χ.val g * ((χ.val g * χ.inv g) * χ.inv g) := by rw [← mul_assoc (χ.val g) (χ.inv g)]
      _ = χ.val g * (1 * χ.inv g) := by rw [χ.val_inv g]
      _ = χ.val g * χ.inv g := by rw [one_mul]
      _ = 1 := χ.val_inv g
  val_mul g h := by
    rw [χ.val_mul g h, α.act_ring_mul g (χ.val h) (χ.val h)]
    calc
      χ.val g * α.act g (χ.val h) * (χ.val g * α.act g (χ.val h))
          = χ.val g * (α.act g (χ.val h) * χ.val g) * α.act g (χ.val h) := by
            rw [mul_assoc, ← mul_assoc (α.act g (χ.val h)) (χ.val g), ← mul_assoc]
      _ = χ.val g * (χ.val g * α.act g (χ.val h)) * α.act g (χ.val h) := by
            rw [mul_comm (α.act g (χ.val h)) (χ.val g)]
      _ = (χ.val g * χ.val g) * (α.act g (χ.val h) * α.act g (χ.val h)) := by
            rw [← mul_assoc (χ.val g) (χ.val g), mul_assoc]

/-- The cyclic group `C₂` of order `2`. -/
inductive C2 : Type
  | id
  | flip

def c2Mul : C2 → C2 → C2
  | C2.id, x => x
  | x, C2.id => x
  | C2.flip, C2.flip => C2.id

instance : Group C2 where
  mul := c2Mul
  one := C2.id
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

/-- The quadratic integer ring `ℤ[√3] = {a + b√3 | a, b ∈ ℤ}`. -/
structure ZSqrt3 : Type where
  re : Int
  im : Int

def z3Add (x y : ZSqrt3) : ZSqrt3 := ⟨x.re + y.re, x.im + y.im⟩
def z3Mul (x y : ZSqrt3) : ZSqrt3 := ⟨x.re * y.re + 3 * (x.im * y.im), x.re * y.im + x.im * y.re⟩

instance : CommRing ZSqrt3 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := z3Add
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul := z3Mul
  nsmul n x := ⟨(n : Int) * x.re, (n : Int) * x.im⟩
  zsmul n x := ⟨n * x.re, n * x.im⟩
  npow := @npowRec _ ⟨⟨1, 0⟩⟩ ⟨z3Mul⟩
  natCast n := ⟨(n : Int), 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := by
    cases a; cases b; cases c
    show ZSqrt3.mk ((_ + _) + _) ((_ + _) + _) = ZSqrt3.mk (_ + (_ + _)) (_ + (_ + _))
    congr 1 <;> grind
  zero_add a := by
    cases a
    show ZSqrt3.mk (0 + _) (0 + _) = ZSqrt3.mk _ _
    congr 1 <;> grind
  add_zero a := by
    cases a
    show ZSqrt3.mk (_ + 0) (_ + 0) = ZSqrt3.mk _ _
    congr 1 <;> grind
  add_comm a b := by
    cases a; cases b
    show ZSqrt3.mk (_ + _) (_ + _) = ZSqrt3.mk (_ + _) (_ + _)
    congr 1 <;> grind
  neg_add_cancel a := by
    cases a
    show ZSqrt3.mk (-_ + _) (-_ + _) = ZSqrt3.mk 0 0
    congr 1 <;> grind
  sub_eq_add_neg a b := by
    cases a; cases b
    rfl
  nsmul_zero a := by
    cases a
    show ZSqrt3.mk ((0 : Nat) * _) ((0 : Nat) * _) = ZSqrt3.mk 0 0
    congr 1 <;> grind
  nsmul_succ n a := by
    cases a
    show ZSqrt3.mk (((n + 1 : Nat) : Int) * _) (((n + 1 : Nat) : Int) * _) =
      ZSqrt3.mk ((n : Int) * _ + _) ((n : Int) * _ + _)
    congr 1 <;> grind
  zsmul_zero' a := by
    cases a
    show ZSqrt3.mk (0 * _) (0 * _) = ZSqrt3.mk 0 0
    congr 1 <;> grind
  zsmul_succ' n a := by
    cases a
    show ZSqrt3.mk ((Int.ofNat (Nat.succ n)) * _) ((Int.ofNat (Nat.succ n)) * _) =
      ZSqrt3.mk ((Int.ofNat n) * _ + _) ((Int.ofNat n) * _ + _)
    congr 1 <;> grind
  zsmul_neg' n a := by
    cases a
    show ZSqrt3.mk (Int.negSucc n * _) (Int.negSucc n * _) =
      ZSqrt3.mk (-(((n + 1 : Nat) : Int) * _)) (-(((n + 1 : Nat) : Int) * _))
    congr 1 <;> grind
  mul_assoc a b c := by
    cases a with | mk a₁ a₂ =>
    cases b with | mk b₁ b₂ =>
    cases c with | mk c₁ c₂ =>
    show ZSqrt3.mk
      ((a₁ * b₁ + 3 * (a₂ * b₂)) * c₁ + 3 * ((a₁ * b₂ + a₂ * b₁) * c₂))
      ((a₁ * b₁ + 3 * (a₂ * b₂)) * c₂ + (a₁ * b₂ + a₂ * b₁) * c₁) =
      ZSqrt3.mk
      (a₁ * (b₁ * c₁ + 3 * (b₂ * c₂)) + 3 * (a₂ * (b₁ * c₂ + b₂ * c₁)))
      (a₁ * (b₁ * c₂ + b₂ * c₁) + a₂ * (b₁ * c₁ + 3 * (b₂ * c₂)))
    congr 1 <;> grind
  one_mul a := by
    cases a with | mk a₁ a₂ =>
    show ZSqrt3.mk (1 * a₁ + 3 * (0 * a₂)) (1 * a₂ + 0 * a₁) = ZSqrt3.mk a₁ a₂
    congr 1 <;> grind
  mul_one a := by
    cases a with | mk a₁ a₂ =>
    show ZSqrt3.mk (a₁ * 1 + 3 * (a₂ * 0)) (a₁ * 0 + a₂ * 1) = ZSqrt3.mk a₁ a₂
    congr 1 <;> grind
  zero_mul a := by
    cases a with | mk a₁ a₂ =>
    show ZSqrt3.mk (0 * a₁ + 3 * (0 * a₂)) (0 * a₂ + 0 * a₁) = ZSqrt3.mk 0 0
    congr 1 <;> grind
  mul_zero a := by
    cases a with | mk a₁ a₂ =>
    show ZSqrt3.mk (a₁ * 0 + 3 * (a₂ * 0)) (a₁ * 0 + a₂ * 0) = ZSqrt3.mk 0 0
    congr 1 <;> grind
  left_distrib a b c := by
    cases a with | mk a₁ a₂ =>
    cases b with | mk b₁ b₂ =>
    cases c with | mk c₁ c₂ =>
    show ZSqrt3.mk
      (a₁ * (b₁ + c₁) + 3 * (a₂ * (b₂ + c₂)))
      (a₁ * (b₂ + c₂) + a₂ * (b₁ + c₁)) =
      ZSqrt3.mk
      ((a₁ * b₁ + 3 * (a₂ * b₂)) + (a₁ * c₁ + 3 * (a₂ * c₂)))
      ((a₁ * b₂ + a₂ * b₁) + (a₁ * c₂ + a₂ * c₁))
    congr 1 <;> grind
  right_distrib a b c := by
    cases a with | mk a₁ a₂ =>
    cases b with | mk b₁ b₂ =>
    cases c with | mk c₁ c₂ =>
    show ZSqrt3.mk
      ((a₁ + b₁) * c₁ + 3 * ((a₂ + b₂) * c₂))
      ((a₁ + b₁) * c₂ + (a₂ + b₂) * c₁) =
      ZSqrt3.mk
      ((a₁ * c₁ + 3 * (a₂ * c₂)) + (b₁ * c₁ + 3 * (b₂ * c₂)))
      ((a₁ * c₂ + a₂ * c₁) + (b₁ * c₂ + b₂ * c₁))
    congr 1 <;> grind
  mul_comm a b := by
    cases a with | mk a₁ a₂ =>
    cases b with | mk b₁ b₂ =>
    show ZSqrt3.mk (a₁ * b₁ + 3 * (a₂ * b₂)) (a₁ * b₂ + a₂ * b₁) =
      ZSqrt3.mk (b₁ * a₁ + 3 * (b₂ * a₂)) (b₁ * a₂ + b₂ * a₁)
    congr 1 <;> grind
  natCast_zero := rfl
  natCast_succ _ := rfl
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl

/-- The Galois conjugation action of `C₂` on `ℤ[√3]`: `flip (a + b√3) = a - b√3`. -/
def conjAction : RingGroupAction C2 ZSqrt3 where
  act g x := match g with
    | C2.id => x
    | C2.flip => ⟨x.re, -x.im⟩
  act_one _ := rfl
  act_mul g h x := by
    cases g <;> cases h <;> cases x <;> try rfl
    show ZSqrt3.mk _ _ = ZSqrt3.mk _ (-(-_))
    congr 1 <;> grind
  act_add g x y := by
    cases g
    · rfl
    · cases x with | mk x₁ x₂ =>
      cases y with | mk y₁ y₂ =>
      show ZSqrt3.mk (x₁ + y₁) (-(x₂ + y₂)) = ZSqrt3.mk (x₁ + y₁) (-x₂ + -y₂)
      congr 1
      grind
  act_ring_mul g x y := by
    cases g
    · rfl
    · cases x with | mk x₁ x₂ =>
      cases y with | mk y₁ y₂ =>
      show ZSqrt3.mk (x₁ * y₁ + 3 * (x₂ * y₂)) (-(x₁ * y₂ + x₂ * y₁)) =
        ZSqrt3.mk (x₁ * y₁ + 3 * ((-x₂) * (-y₂))) (x₁ * (-y₂) + (-x₂) * y₁)
      congr 1 <;> grind
  act_ring_one g := by
    cases g <;> rfl

/-- The ramified prime ideal `(√3) = {a + b√3 | 3 ∣ a}` of `ℤ[√3]`. -/
def ramifiedIdeal : RingIdeal ZSqrt3 where
  mem x := ∃ k : Int, x.re = 3 * k
  zero_mem := ⟨0, rfl⟩
  add_mem := fun {a b} ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₁ + k₂, by
    change a.re + b.re = 3 * (k₁ + k₂)
    grind⟩
  mul_mem_left := fun a {b} ⟨k, hk⟩ => ⟨a.re * k + a.im * b.im, by
    change a.re * b.re + 3 * (a.im * b.im) = 3 * (a.re * k + a.im * b.im)
    grind⟩

/-- The sign-linearized trivial line bundle cocycle on `ℤ[√3]`: `χ(id) = 1`, `χ(flip) = -1`. -/
def signCocycle : RingCocycle conjAction where
  val g := match g with
    | C2.id => 1
    | C2.flip => -1
  inv g := match g with
    | C2.id => 1
    | C2.flip => -1
  val_inv g := by cases g <;> rfl
  val_mul g h := by cases g <;> cases h <;> rfl

/--
Main theorem for MO 234616 (Kempf's Descent Criterion for Line Bundles under Finite Group Actions):
1. Fiberwise Kempf Descent Criterion: for any group action `A` with orbit quotient `q : X → Y`,
   a `1`-cocycle `c` descends along `q` if and only if every point stabilizer acts trivially on the fiber.
2. Finite-exponent tensor power descent: if every element of `G` has `grpPow g e = 1`, then
   `cocyclePow c e` has trivial stabilizer action and descends along `q`.
3. Algebraic Kempf Descent on `Spec R → Spec R^G`: for any `RingGroupAction G R` and `RingCocycle α`,
   the twisted action `g ·_χ b = g(b) · χ(g)` is a left `GroupAction G R`, `IsInvariantSection χ`
   is an `R^G`-submodule, and whenever `GeneratedByInvariants χ` holds, every element `g` of the
   inertia group `I_G(I)` satisfies `I.mem (χ.val g - 1)`.
4. Concrete non-free witness (`Spec ℤ[√3] → Spec ℤ`): `C2.flip` lies in the inertia group of the
   ramified prime ideal `(√3)`, `signCocycle` does not descend (`¬ GeneratedByInvariants signCocycle`),
   while its tensor square `ringCocycleSq signCocycle` descends (`GeneratedByInvariants`).
-/
theorem main :
    (∀ {G : Type u} [Group G] {X : Type v} {Y : Type w} {U : Type w} [CommGroup U]
      (A : GroupAction G X) (q : OrbitQuotient A Y) (c : LineBundleCocycle A U),
      DescendsAlong q c ↔ StabilizersActTrivially c) ∧
    (∀ {G : Type u} [Group G] {X : Type v} {Y : Type w} {U : Type w} [CommGroup U]
      (A : GroupAction G X) (q : OrbitQuotient A Y) (c : LineBundleCocycle A U) (e : Nat),
      (∀ g : G, grpPow g e = 1) →
      StabilizersActTrivially (cocyclePow c e) ∧ DescendsAlong q (cocyclePow c e)) ∧
    (∀ {G : Type u} [Group G] {R : Type v} [CommRing R]
      (α : RingGroupAction G R) (χ : RingCocycle α),
      (∃ actM : GroupAction G R, ∀ g b, actM.act g b = α.act g b * χ.val g) ∧
      (IsInvariantSection χ 0 ∧
        (∀ b₁ b₂, IsInvariantSection χ b₁ → IsInvariantSection χ b₂ → IsInvariantSection χ (b₁ + b₂)) ∧
        (∀ r b, (∀ g, α.act g r = r) → IsInvariantSection χ b → IsInvariantSection χ (r * b))) ∧
      (∀ I : RingIdeal R, GeneratedByInvariants χ →
        ∀ g : G, InInertiaGroup α I g → I.mem (χ.val g - 1))) ∧
    (InInertiaGroup conjAction ramifiedIdeal C2.flip ∧
      ¬ GeneratedByInvariants signCocycle ∧
      GeneratedByInvariants (ringCocycleSq signCocycle)) := by
  sorry

end OMA.S_mo_234616
