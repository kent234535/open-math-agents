import Mathlib.Data.Int.Basic

/-!
# Rank 1 Elliptic Curves with Prime Conductor and Trivial Torsion (`mo-426338`)

We formalize the arithmetic root-number mechanism behind the empirical phenomenon
that rank 1 elliptic curves over `ℚ` of prime conductor `p` have trivial torsion:

1. **Setzer–Neumann 2-torsion family**: For every integer `u ≡ 1 (mod 4)` such
   that `p = u^2 + 64` is prime, the integral Weierstrass model
   `E_u : y^2 + xy = x^3 + ((u - 1) / 4) x^2 - x` has rational 2-torsion point
   `(0, 0)`, minimal discriminant `Δ(E_u) = p`, and **split** multiplicative
   reduction at `p` (`-c_4 c_6` is a quadratic residue mod `p`), hence global
   root number `w(E_u) = w_∞ · w_p = (-1)(-1) = +1`.
2. **General 3-torsion prime-conductor family**: For every prime `p ≥ 5` and
   every integral Tate normal form `E : y^2 + a_1 xy + a_3 y = x^3` with rational
   3-torsion point `(0, 0)`, multiplicative reduction at `p`, and `|Δ(E)| = p^k`
   (`k ≥ 1`), `E` has **split** multiplicative reduction at `p`, hence global
   root number `w(E) = +1`.
3. **Exceptional 4-torsion and 5-torsion prime-conductor curves**: The minimal
   Weierstrass models `17a1` (`p = 17`, `Δ = -17^4`, 4-torsion) and `11a1`
   (`p = 11`, `Δ = -11^5`, 5-torsion) both have **split** multiplicative
   reduction at `p`, hence global root number `w = +1`.
4. **Parity obstruction vs. non-split contrast**: Under the parity relation
   `w(E) = (-1)^(rank E)`, split multiplicative reduction (`w = +1`) forces
   `rank E` to be even (ruling out `rank E = 1`). In contrast, the rank 1
   trivial-torsion curve `37a1 : y^2 + y = x^3 - x` (`Δ = 37`) has **non-split**
   multiplicative reduction at `p = 37` (`w = -1`), compatible with `rank = 1`.
-/

namespace OMA.S_mo_426338

/-- Standard primality predicate on natural numbers. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- An integral Weierstrass model `y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6`. -/
structure WeierstrassCurve where
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a6 : Int

/-- Standard Tate invariant `b_2 = a_1^2 + 4 a_2`. -/
def WeierstrassCurve.b2 (E : WeierstrassCurve) : Int :=
  E.a1 * E.a1 + 4 * E.a2

/-- Standard Tate invariant `b_4 = 2 a_4 + a_1 a_3`. -/
def WeierstrassCurve.b4 (E : WeierstrassCurve) : Int :=
  2 * E.a4 + E.a1 * E.a3

/-- Standard Tate invariant `b_6 = a_3^2 + 4 a_6`. -/
def WeierstrassCurve.b6 (E : WeierstrassCurve) : Int :=
  E.a3 * E.a3 + 4 * E.a6

/-- Standard Tate invariant `b_8 = a_1^2 a_6 + 4 a_2 a_6 - a_1 a_3 a_4 + a_2 a_3^2 - a_4^2`. -/
def WeierstrassCurve.b8 (E : WeierstrassCurve) : Int :=
  E.a1 * E.a1 * E.a6 + 4 * E.a2 * E.a6 - E.a1 * E.a3 * E.a4 +
  E.a2 * E.a3 * E.a3 - E.a4 * E.a4

/-- Standard Tate invariant `c_4 = b_2^2 - 24 b_4`. -/
def WeierstrassCurve.c4 (E : WeierstrassCurve) : Int :=
  E.b2 * E.b2 - 24 * E.b4

/-- Standard Tate invariant `c_6 = -b_2^3 + 36 b_2 b_4 - 216 b_6`. -/
def WeierstrassCurve.c6 (E : WeierstrassCurve) : Int :=
  -(E.b2 * E.b2 * E.b2) + 36 * E.b2 * E.b4 - 216 * E.b6

/-- Standard discriminant `Δ = -b_2^2 b_8 - 8 b_4^3 - 27 b_6^2 + 9 b_2 b_4 b_6`. -/
def WeierstrassCurve.discriminant (E : WeierstrassCurve) : Int :=
  -(E.b2 * E.b2 * E.b8) - 8 * (E.b4 * E.b4 * E.b4) - 27 * (E.b6 * E.b6) +
  9 * E.b2 * E.b4 * E.b6

/-- Multiplicative reduction at a prime `p ≥ 5`: `p ∣ Δ(E)` and `p ∤ c_4(E)`. -/
def HasMultReductionAt (E : WeierstrassCurve) (p : Nat) : Prop :=
  (p : Int) ∣ E.discriminant ∧ ¬ ((p : Int) ∣ E.c4)

/-- Split multiplicative reduction at `p`: multiplicative reduction and `-c_4 c_6` is a square mod `p`. -/
def HasSplitMultReductionAt (E : WeierstrassCurve) (p : Nat) : Prop :=
  HasMultReductionAt E p ∧ ∃ r : Int, (p : Int) ∣ (r * r + E.c4 * E.c6)

/-- Non-split multiplicative reduction at `p`: multiplicative reduction and `-c_4 c_6` is a non-square mod `p`. -/
def HasNonSplitMultReductionAt (E : WeierstrassCurve) (p : Nat) : Prop :=
  HasMultReductionAt E p ∧ ∀ r : Int, ¬ ((p : Int) ∣ (r * r + E.c4 * E.c6))

/-- Global root number parity relation `w = (-1)^rank`. -/
def SatisfiesParity (w : Int) (rank : Nat) : Prop :=
  w = if rank % 2 = 0 then 1 else -1

/-- Global root number `w = w_∞ · w_p = (-1) · (-1) = +1` for split multiplicative reduction
at the unique bad prime `p`, and `w = (-1) · (+1) = -1` for non-split multiplicative reduction. -/
def primeConductorRootNumber (isSplit : Bool) : Int :=
  (-1) * (if isSplit then -1 else 1)

/-- Setzer–Neumann curve `E_u : y^2 + xy = x^3 + ((u - 1) / 4) x^2 - x` with rational 2-torsion
point `(0, 0)` and discriminant `u^2 + 64` (for `u ≡ 1 (mod 4)`). -/
def setzerNeumann (u : Int) : WeierstrassCurve :=
  ⟨1, (u - 1) / 4, 0, -1, 0⟩

/-- General Tate normal form `E_{a_1, a_3} : y^2 + a_1 xy + a_3 y = x^3` with rational 3-torsion
point `(0, 0)` and discriminant `a_3^3 (a_1^3 - 27 a_3)`. -/
def tateThreeTorsion (a1 a3 : Int) : WeierstrassCurve :=
  ⟨a1, 0, a3, 0, 0⟩

/-- Minimal Weierstrass model of `17a1` (conductor `17`, 4-torsion). -/
def curve17a1 : WeierstrassCurve :=
  ⟨1, -1, 1, -1, -14⟩

/-- Minimal Weierstrass model of `11a1` (conductor `11`, 5-torsion). -/
def curve11a1 : WeierstrassCurve :=
  ⟨0, -1, 1, -10, -20⟩

/-- Minimal Weierstrass model of `37a1` (conductor `37`, rank 1, trivial torsion). -/
def curve37a1 : WeierstrassCurve :=
  ⟨0, 0, 1, -1, 0⟩

/-- **Main Theorem (`mo-426338`)**:
Prime-conductor elliptic curves over `ℚ` with nontrivial rational torsion (the Setzer–Neumann
2-torsion family, the general 3-torsion prime-conductor family, and the exceptional 4- and
5-torsion curves `17a1` and `11a1`) all have **split** multiplicative reduction at `p`, hence
global root number `w = +1`, which under the parity relation `w = (-1)^rank` forces the
Mordell–Weil rank to be even (and in particular never `1`). By contrast, the rank 1
trivial-torsion curve `37a1` has **non-split** multiplicative reduction at `p = 37`, giving
global root number `w = -1`. -/
theorem main :
    (∀ (u : Int) (p : Nat),
      u % 4 = 1 →
      IsPrimeNat p →
      (p : Int) = u * u + 64 →
      (setzerNeumann u).discriminant = (p : Int) ∧
      HasSplitMultReductionAt (setzerNeumann u) p ∧
      (∀ rank : Nat, SatisfiesParity (primeConductorRootNumber true) rank → rank % 2 = 0 ∧ rank ≠ 1)) ∧
    (∀ (p : Nat) (a1 a3 : Int) (k : Nat),
      IsPrimeNat p →
      5 ≤ p →
      1 ≤ k →
      HasMultReductionAt (tateThreeTorsion a1 a3) p →
      ((tateThreeTorsion a1 a3).discriminant = (p : Int) ^ k ∨
       (tateThreeTorsion a1 a3).discriminant = -((p : Int) ^ k)) →
      HasSplitMultReductionAt (tateThreeTorsion a1 a3) p ∧
      (∀ rank : Nat, SatisfiesParity (primeConductorRootNumber true) rank → rank % 2 = 0 ∧ rank ≠ 1)) ∧
    (curve17a1.discriminant = -(17 : Int) ^ 4 ∧
      HasSplitMultReductionAt curve17a1 17 ∧
      curve11a1.discriminant = -(11 : Int) ^ 5 ∧
      HasSplitMultReductionAt curve11a1 11) ∧
    (curve37a1.discriminant = 37 ∧
      HasNonSplitMultReductionAt curve37a1 37 ∧
      SatisfiesParity (primeConductorRootNumber false) 1) := by
  sorry

end OMA.S_mo_426338
