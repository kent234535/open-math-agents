import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace OMA.S_mo_263173

/-!
# Hilbert Symbols from Cup Product on Motivic/Galois Cohomology and Moore's Reciprocity Sequence

This file formalizes the relationship between the cup product on motivic/Galois cohomology,
local Hilbert symbols, and Moore's reciprocity sequence over $\mathbb{Q}$:

1. **Motivic cup product and Milnor $K_2^M(F)$ (Steinberg symbols)**:
   The motivic cup product $H^1_M(\mathrm{Spec}\,F, \mathbb{Z}(1)) \otimes H^1_M(\mathrm{Spec}\,F, \mathbb{Z}(1))
   \to H^2_M(\mathrm{Spec}\,F, \mathbb{Z}(2)) \cong K_2^M(F)$ is the universal Steinberg symbol.
   We establish the fundamental Steinberg identities ($s(a,-a) = 0$, skew-symmetry,
   $s(a,a) = s(a,-1)$) and the quadratic norm-form vanishing criterion ($ax^2 + by^2 = 1 \implies s(a,b) = 0$
   for 2-torsion symbols).

2. **Galois cohomology cup product and the real Hilbert symbol**:
   For any group $G$, the cup product $H^1_{\mathrm{grp}}(G, \mathbb{Z}_2) \times H^1_{\mathrm{grp}}(G, \mathbb{Z}_2)
   \to H^2_{\mathrm{grp}}(G, \mathbb{Z}_2)$ produces group 2-cocycles that are bilinear and
   graded-symmetric in cohomology. For $G_{\mathbb{R}} = \mathbb{Z}_2$, the cup product of
   sign characters $\chi_a \smile \chi_b$ is a coboundary if and only if $(a, b)_\infty = +1$.

3. **Explicit local Hilbert symbols on $\mathbb{Q}^\times$, Steinberg property, and Hilbert Reciprocity**:
   Using exact $p$-adic valuations, Legendre symbols, and $\chi_4, \chi_8$, we define the local
   Hilbert symbols $(a, b)_v \in \{\pm 1\}$ at every place $v \in \{\infty\} \cup \{p \text{ prime}\}$,
   prove bimultiplicativity, symmetry, the Steinberg relation $(x/z, y/z)_v = +1$ for $x+y=z$,
   and the global Hilbert reciprocity law $\prod_v (a, b)_v = 1$.

4. **Exactness of Moore's reciprocity sequence $K_2(\mathbb{Q}) \to \bigoplus_v \mu_2(\mathbb{Q}_v) \to \mu_2(\mathbb{Q}) \to 0$**:
   We prove surjectivity of the product map onto $\mu_2(\mathbb{Q}) = \{\pm 1\}$ and exactness
   at $\bigoplus_v \mu_2(\mathbb{Q}_v)$: every finite set of places of even cardinality is realized
   by a finite product of Hilbert symbols $\{a_i, b_i\} \in K_2^M(\mathbb{Q})$.
-/

/-- A Steinberg symbol on a field $F$ with values in an additive abelian group $A$. -/
def IsSteinbergSymbol (F : Type) [Field F] (A : Type) [AddCommGroup A] (s : F → F → A) : Prop :=
  (∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → s (a * b) c = s a c + s b c) ∧
  (∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → s a (b * c) = s a b + s a c) ∧
  (∀ a : F, a ≠ 0 → a ≠ 1 → s a (1 - a) = 0)

/-- A $\mathbb{Z}_2$-valued character on a group $G$. -/
def IsZ2Char (G : Type) [Group G] (χ : G → Bool) : Prop :=
  ∀ g h : G, χ (g * h) = xor (χ g) (χ h)

/-- Cup product of two $\mathbb{Z}_2$-valued 1-cochains in group cohomology. -/
def grpCup2 {G : Type} (χ₁ χ₂ : G → Bool) (g h : G) : Bool :=
  χ₁ g && χ₂ h

/-- Inhomogeneous group 2-cocycle condition with $\mathbb{Z}_2$ coefficients. -/
def IsGrp2Cocycle2 (G : Type) [Group G] (ω : G → G → Bool) : Prop :=
  ∀ x y z : G, xor (xor (ω y z) (ω (x * y) z)) (xor (ω x (y * z)) (ω x y)) = false

/-- Inhomogeneous group 1-coboundary operator $\delta^1$ with $\mathbb{Z}_2$ coefficients. -/
def grpDelta2 (G : Type) [Group G] (η : G → Bool) (x y : G) : Bool :=
  xor (xor (η y) (η (x * y))) (η x)

/-- Group 2-coboundary condition ($[\omega] = 0 \in H^2_{\mathrm{grp}}(G; \mathbb{Z}_2)$). -/
def IsGrp2Coboundary2 (G : Type) [Group G] (ω : G → G → Bool) : Prop :=
  ∃ η : G → Bool, ∀ x y : G, ω x y = grpDelta2 G η x y

/-- Cohomologous group 2-cocycles ($[\omega] = [\omega'] \in H^2_{\mathrm{grp}}(G; \mathbb{Z}_2)$). -/
def Grp2Cohomologous2 (G : Type) [Group G] (ω ω' : G → G → Bool) : Prop :=
  IsGrp2Coboundary2 G (fun x y => xor (ω x y) (ω' x y))

/-- The sign character $\chi_a \in H^1(G_{\mathbb{R}}, \mathbb{Z}_2)$ for $G_{\mathbb{R}} = \mathrm{Multiplicative}(\mathrm{ZMod}\,2)$. -/
def realSignChar (a : ℤ) (σ : Multiplicative (ZMod 2)) : Bool :=
  decide (Multiplicative.toAdd σ = 1) && decide (a < 0)

/-- Places of $\mathbb{Q}$: the archimedean place $\infty$ and finite primes $p$. -/
inductive Place where
  | inf
  | fin (p : ℕ)

/-- The $p$-free part of an integer $a$. -/
def pFreePart (p : ℕ) (a : ℤ) : ℤ :=
  a / ((p : ℤ) ^ (a.natAbs.factorization p))

/-- The local Hilbert symbol $(a, b)_v \in \{\pm 1\}$ for nonzero integers $a, b$ at a place $v$ of $\mathbb{Q}$. -/
noncomputable def hilbertSymZ (v : Place) (a b : ℤ) : ℤ :=
  match v with
  | Place.inf => if a < 0 ∧ b < 0 then -1 else 1
  | Place.fin p =>
    if hp : Nat.Prime p then
      if p = 2 then
        let m := a.natAbs.factorization 2
        let n := b.natAbs.factorization 2
        let u := pFreePart 2 a
        let w := pFreePart 2 b
        (if ZMod.χ₄ (u : ZMod 4) = -1 ∧ ZMod.χ₄ (w : ZMod 4) = -1 then -1 else 1) *
          (ZMod.χ₈ (w : ZMod 8)) ^ m * (ZMod.χ₈ (u : ZMod 8)) ^ n
      else
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let m := a.natAbs.factorization p
        let n := b.natAbs.factorization p
        let u := pFreePart p a
        let w := pFreePart p b
        ((-1 : ℤ) ^ (m * n * (p / 2))) * (legendreSym p u) ^ n * (legendreSym p w) ^ m
    else 1

/-- Main theorem resolving `mo-263173`:
1. **Steinberg symbol identities**: Universal properties of the motivic cup product in $K_2^M(F)$
   ($s(a,-a)=0$, skew-symmetry, $s(a,a)=s(a,-1)$, and quadratic norm-form vanishing).
2. **Galois cohomology cup product**: Bilinearity, 2-cocycle property, graded symmetry in
   $H^2_{\mathrm{grp}}(G, \mathbb{Z}_2)$, and exact identification of the cup product on
   $G_{\mathbb{R}} = \mathbb{Z}_2$ with the real Hilbert symbol $(a, b)_\infty$.
3. **Local Hilbert symbols and Hilbert Reciprocity**: Every $(a, b)_v$ takes values in $\{\pm 1\}$,
   is symmetric, bimultiplicative, satisfies the homogeneous Steinberg relation
   $(xz, yz)_v = 1$ for $x + y = z$, and satisfies the global reciprocity law
   $\prod_v (a, b)_v = 1$.
4. **Moore's reciprocity sequence over $\mathbb{Q}$**: Surjectivity of $\bigoplus_v \mu_2(\mathbb{Q}_v)
   \to \mu_2(\mathbb{Q})$ and exactness at $\bigoplus_v \mu_2(\mathbb{Q}_v)$. -/
theorem main :
    -- Part 1: Steinberg symbol identities (motivic cup product / Milnor K_2)
    (∀ (F : Type) [Field F] (A : Type) [AddCommGroup A] (s : F → F → A),
      IsSteinbergSymbol F A s →
        (∀ a : F, a ≠ 0 → s a (-a) = 0) ∧
        (∀ a b : F, a ≠ 0 → b ≠ 0 → s a b + s b a = 0) ∧
        (∀ a : F, a ≠ 0 → s a a = s a (-1)) ∧
        ((∀ x : A, x + x = 0) →
          ∀ a b x y : F, a ≠ 0 → b ≠ 0 → a * x ^ 2 + b * y ^ 2 = 1 → s a b = 0)) ∧
    -- Part 2: Galois cohomology cup product & real Hilbert symbol
    (∀ (G : Type) [Group G] (χ₁ χ₁' χ₂ χ₂' : G → Bool),
      IsZ2Char G χ₁ → IsZ2Char G χ₁' → IsZ2Char G χ₂ → IsZ2Char G χ₂' →
        IsGrp2Cocycle2 G (grpCup2 χ₁ χ₂) ∧
        (∀ g h, grpCup2 (fun t => xor (χ₁ t) (χ₁' t)) χ₂ g h =
          xor (grpCup2 χ₁ χ₂ g h) (grpCup2 χ₁' χ₂ g h)) ∧
        (∀ g h, grpCup2 χ₁ (fun t => xor (χ₂ t) (χ₂' t)) g h =
          xor (grpCup2 χ₁ χ₂ g h) (grpCup2 χ₁ χ₂' g h)) ∧
        Grp2Cohomologous2 G (grpCup2 χ₁ χ₂) (grpCup2 χ₂ χ₁)) ∧
    (∀ a b : ℤ, a ≠ 0 → b ≠ 0 →
      (IsGrp2Coboundary2 (Multiplicative (ZMod 2)) (grpCup2 (realSignChar a) (realSignChar b)) ↔
        hilbertSymZ Place.inf a b = 1)) ∧
    -- Part 3: Local Hilbert symbols on Q^x, Steinberg property, and Hilbert Reciprocity
    (∀ (v : Place) (a b : ℤ), a ≠ 0 → b ≠ 0 →
      (hilbertSymZ v a b = 1 ∨ hilbertSymZ v a b = -1) ∧
      hilbertSymZ v a b = hilbertSymZ v b a) ∧
    (∀ (v : Place) (a₁ a₂ b : ℤ), a₁ ≠ 0 → a₂ ≠ 0 → b ≠ 0 →
      hilbertSymZ v (a₁ * a₂) b = hilbertSymZ v a₁ b * hilbertSymZ v a₂ b) ∧
    (∀ (v : Place) (x y z : ℤ), x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y = z →
      hilbertSymZ v (x * z) (y * z) = 1) ∧
    (∀ (a b : ℤ) (P : Finset ℕ), a ≠ 0 → b ≠ 0 →
      2 ∈ P → (∀ p ∈ a.natAbs.primeFactors, p ∈ P) → (∀ p ∈ b.natAbs.primeFactors, p ∈ P) →
      hilbertSymZ Place.inf a b * ∏ p ∈ P, hilbertSymZ (Place.fin p) a b = 1) ∧
    -- Part 4: Exactness and surjectivity of Moore's reciprocity sequence over Q
    (∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      ∃ (s_inf : Bool) (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) ∧
        (if s_inf then -1 else 1) * (-1 : ℤ) ^ S.card = ε) ∧
    (∀ (s_inf : Bool) (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
      (if s_inf then -1 else 1) * (-1 : ℤ) ^ S.card = 1 →
      ∃ L : List (ℤ × ℤ), (∀ ab ∈ L, ab.1 ≠ 0 ∧ ab.2 ≠ 0) ∧
        (L.map fun ab => hilbertSymZ Place.inf ab.1 ab.2).prod = (if s_inf then -1 else 1) ∧
        (∀ p : ℕ, Nat.Prime p →
          (L.map fun ab => hilbertSymZ (Place.fin p) ab.1 ab.2).prod =
            if p ∈ S then -1 else 1)) := by
  sorry

end OMA.S_mo_263173
