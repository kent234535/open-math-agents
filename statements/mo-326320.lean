import Mathlib.Tactic.Ring

/-!
# Left-Handed and Right-Handed Generalizations of Categorical Products (mo-326320)

Given two objects `x` and `y` in a category `C`, a span `(p, p1, p2)` with `p1 : p -> x`
and `p2 : p -> y` is a categorical product when for every test object `z` and pair
`(f : z -> x, g : z -> y)` there exists a unique mediating morphism `h : z -> p` with
`p1 o h = f` and `p2 o h = g`.

Splitting existence and uniqueness yields:
1. **Weak products** (existence of mediating arrows without uniqueness).
2. **Jointly monic spans / right-handed products** (uniqueness of mediating arrows
   without existence).
3. **Maximal weak products / left-handed products** with respect to the split-epimorphic
   (surjective-Hom) preorder `q <= p` induced by span morphisms `u : q -> p` for which
   `u_* : Hom(z, q) -> Hom(z, p)` is surjective for all `z`.

We formalize from first principles:
- Part 1: A span is a categorical product iff it is both a weak product and jointly monic.
- Part 2: Yoneda characterization of the surjective-Hom preorder (`u_*` surjective for all
  `z` iff `u` is a split epimorphism) and preorder laws (reflexivity and transitivity).
- Part 3: Collapse and uniqueness theorem: every categorical product is a top (hence
  maximal) weak product; conversely, whenever a categorical product of `(x, y)` exists,
  every maximal weak product is a categorical product, and every span morphism between two
  maximal weak products is an isomorphism.
- Part 4: Explicit separation in the finite-set category `finCat` at `(2, 2)`:
  - `finProdSpan 2 2` (on `Fin 4`) is a categorical product;
  - `finDoubledSpan` (on `Fin 8`) is a weak product that is not jointly monic and sits
    strictly below `finProdSpan 2 2` (hence is not a maximal weak product);
  - `finEmptySpan` (on `Fin 0`) is jointly monic (right-handed product) but not a weak
    product;
  - `finDiagSpan` (on `Fin 2`) has componentwise surjective Hom-maps `Hom(z, p) -> Hom(z, x)`
    and `Hom(z, p) -> Hom(z, y)` for all `z`, yet fails to be a weak product.
-/

namespace OMA.S_mo_326320

/-- First-principles category structure (small/universe-0 objects and hom-types). -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- A span (cone) over two objects `x` and `y` in `C`. -/
structure Span (C : Cat) (x y : C.Obj) where
  obj : C.Obj
  p1 : C.Hom obj x
  p2 : C.Hom obj y

/-- A morphism of spans over `(x, y)`. -/
structure SpanHom {C : Cat} {x y : C.Obj} (S T : Span C x y) where
  f : C.Hom S.obj T.obj
  comm1 : C.comp T.p1 f = S.p1
  comm2 : C.comp T.p2 f = S.p2

/-- A morphism in `C` is an isomorphism if it admits a two-sided inverse. -/
def IsIso (C : Cat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- Categorical product: existence and uniqueness of mediating morphisms. -/
def IsProduct {C : Cat} {x y : C.Obj} (S : Span C x y) : Prop :=
  ∀ (z : C.Obj) (f : C.Hom z x) (g : C.Hom z y),
    ∃ h : C.Hom z S.obj,
      C.comp S.p1 h = f ∧ C.comp S.p2 h = g ∧
      ∀ h' : C.Hom z S.obj, C.comp S.p1 h' = f → C.comp S.p2 h' = g → h' = h

/-- Weak product (existence-only half of a categorical product). -/
def IsWeakProduct {C : Cat} {x y : C.Obj} (S : Span C x y) : Prop :=
  ∀ (z : C.Obj) (f : C.Hom z x) (g : C.Hom z y),
    ∃ h : C.Hom z S.obj, C.comp S.p1 h = f ∧ C.comp S.p2 h = g

/-- Jointly monic span (uniqueness-only / right-handed product). -/
def IsJointlyMonic {C : Cat} {x y : C.Obj} (S : Span C x y) : Prop :=
  ∀ (z : C.Obj) (h1 h2 : C.Hom z S.obj),
    C.comp S.p1 h1 = C.comp S.p1 h2 →
    C.comp S.p2 h1 = C.comp S.p2 h2 →
    h1 = h2

/-- Componentwise Hom-surjectivity on both projections. -/
def HasSurjProjections {C : Cat} {x y : C.Obj} (S : Span C x y) : Prop :=
  (∀ (z : C.Obj) (f : C.Hom z x), ∃ h : C.Hom z S.obj, C.comp S.p1 h = f) ∧
  (∀ (z : C.Obj) (g : C.Hom z y), ∃ h : C.Hom z S.obj, C.comp S.p2 h = g)

/-- Surjective-Hom preorder on spans: `Q <= P` iff there is a span morphism `u : Q -> P`
    inducing a surjection `Hom(z, Q) -> Hom(z, P)` for every `z`. -/
def SpanLe {C : Cat} {x y : C.Obj} (Q P : Span C x y) : Prop :=
  ∃ u : SpanHom Q P, ∀ (z : C.Obj) (g : C.Hom z P.obj),
    ∃ f : C.Hom z Q.obj, C.comp u.f f = g

/-- Maximal weak product (left-handed product in the surjective-Hom preorder). -/
def IsMaximalWeakProduct {C : Cat} {x y : C.Obj} (P : Span C x y) : Prop :=
  IsWeakProduct P ∧ ∀ Q : Span C x y, IsWeakProduct Q → SpanLe P Q → SpanLe Q P

/-- The skeleton category of finite sets `Fin m` and functions `Fin m -> Fin n`. -/
def finCat : Cat where
  Obj := Nat
  Hom := fun m n => Fin m → Fin n
  id := fun _ x => x
  comp := fun g f x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Standard product span `Fin (m * n) -> Fin m, Fin n` in `finCat`. -/
def finProdSpan (m n : Nat) (hn : 0 < n) : Span finCat m n where
  obj := m * n
  p1 := fun k => ⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m n))⟩
  p2 := fun k => ⟨k.val % n, Nat.mod_lt k.val hn⟩

/-- Doubled weak-product span `Fin 8 -> Fin 2, Fin 2` in `finCat` (forgetting the extra bit). -/
def finDoubledSpan : Span finCat (2 : Nat) (2 : Nat) where
  obj := (8 : Nat)
  p1 := fun k => ⟨(k.val % 4) / 2, by omega⟩
  p2 := fun k => ⟨k.val % 2, by omega⟩

/-- Empty jointly-monic span `Fin 0 -> Fin 2, Fin 2` in `finCat`. -/
def finEmptySpan : Span finCat (2 : Nat) (2 : Nat) where
  obj := (0 : Nat)
  p1 := fun k => Fin.elim0 k
  p2 := fun k => Fin.elim0 k

/-- Diagonal span `Fin 2 -> Fin 2, Fin 2` in `finCat` (componentwise split epi, not weak product). -/
def finDiagSpan : Span finCat (2 : Nat) (2 : Nat) where
  obj := (2 : Nat)
  p1 := fun k => k
  p2 := fun k => k

theorem main :
    -- Part 1: Product iff weak product and jointly monic
    (∀ (C : Cat) (x y : C.Obj) (S : Span C x y),
      IsProduct S ↔ IsWeakProduct S ∧ IsJointlyMonic S) ∧
    -- Part 2: Yoneda split-epimorphism characterization and preorder laws for `SpanLe`
    (∀ (C : Cat) (x y : C.Obj) (Q P : Span C x y) (u : SpanHom Q P),
      (∀ (z : C.Obj) (g : C.Hom z P.obj), ∃ f : C.Hom z Q.obj, C.comp u.f f = g) ↔
      (∃ s : C.Hom P.obj Q.obj, C.comp u.f s = C.id P.obj)) ∧
    (∀ (C : Cat) (x y : C.Obj) (P : Span C x y), SpanLe P P) ∧
    (∀ (C : Cat) (x y : C.Obj) (R Q P : Span C x y),
      SpanLe R Q → SpanLe Q P → SpanLe R P) ∧
    -- Part 3: Collapse and uniqueness of maximal weak products when a product exists
    (∀ (C : Cat) (x y : C.Obj) (P : Span C x y),
      IsProduct P →
        (∀ Q : Span C x y, IsWeakProduct Q → SpanLe Q P) ∧
        IsMaximalWeakProduct P ∧
        (∀ Q : Span C x y, IsMaximalWeakProduct Q → IsProduct Q) ∧
        (∀ Q1 Q2 : Span C x y, IsMaximalWeakProduct Q1 → IsMaximalWeakProduct Q2 →
          ∀ u : SpanHom Q1 Q2, IsIso C u.f)) ∧
    -- Part 4: Concrete strict separation in `finCat` at `(2, 2)`
    (IsProduct (finProdSpan 2 2 (by decide)) ∧
     IsWeakProduct finDoubledSpan ∧
     ¬ IsJointlyMonic finDoubledSpan ∧
     SpanLe finDoubledSpan (finProdSpan 2 2 (by decide)) ∧
     ¬ SpanLe (finProdSpan 2 2 (by decide)) finDoubledSpan ∧
     ¬ IsMaximalWeakProduct finDoubledSpan ∧
     IsJointlyMonic finEmptySpan ∧
     ¬ IsWeakProduct finEmptySpan ∧
     HasSurjProjections finDiagSpan ∧
     ¬ IsWeakProduct finDiagSpan) := by
  sorry

end OMA.S_mo_326320
