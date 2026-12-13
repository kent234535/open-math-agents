import Mathlib.Logic.Basic

/-!
# Problem mo-283000: Dirichlet Character, Galois Representation and Motives

Given a real (quadratic) Dirichlet character `chi : (Z/NZ)* -> {+1, -1}` of modulus `N >= 1`,
inducing the 1-dimensional Artin representation `rho` and its `l`-adic realization `rho_l`,
this formalization establishes:

1. **Primitive conductor reduction**: Every real Dirichlet character `chi` of modulus `N >= 1`
   is induced by a unique primitive real Dirichlet character `chi0` of conductor `f | N`.
2. **Frobenius characteristic polynomial on inertia invariants**: For every prime `p`, the
   reversed characteristic polynomial `det(1 - Frob_p T | V^{I_p})` of the geometric Frobenius
   acting on inertia invariants equals `1 - chi0(p) T` (degree `1` when `p` does not divide `f`,
   and the constant polynomial `1` of degree `0` when `p | f`, since primitivity forces
   nontrivial inertia action and `V^{I_p} = 0`). It equals `1 - chi(p) T` for all primes `p`
   if and only if every prime dividing `N` also divides the conductor `f`.
3. **Pure effective Artin motive and realization**: Over the 0-dimensional smooth projective
   variety `X = Spec(Q(zeta_f))` with correspondence ring `Corr^0(X, X)_Q = Q[(Z/fZ)*]`, the
   explicit rational projector `e_{chi0} = (1 / |G_f|) sum_{g in G_f} chi0(g) Gamma_g` is an
   idempotent correspondence (orthogonal to the trivial motive projector when `chi0` is
   nontrivial) cutting out a pure effective Artin motive `M(chi0) = (X, e_{chi0}, 0)` whose
   cohomological realization `e_{chi0} H^0` is 1-dimensional with Galois action given by
   `chi0` (yielding `rho_l` upon base change along `Q -> Q_l`).
4. **Concrete non-degenerate witnesses**: Explicit verification for the primitive character
   `chi4` of modulus `4` (at `p = 2, 3, 5`) and the imprimitive character `chi12` of modulus
   `12` induced by `chi4` (exhibiting the discrepancy `1 != 1 + T` at `p = 3`).
-/

namespace OMA.S_mo_283000

/-! ## Section 1: Concrete Rational Numbers -/

/-- Raw rational pair `(num, denPred)` representing `num / (denPred + 1)`. -/
abbrev QRat := Int × Nat

/-- Equivalence relation on raw rational pairs. -/
def qRel (a b : QRat) : Prop :=
  a.1 * ((b.2 + 1 : Nat) : Int) = b.1 * ((a.2 + 1 : Nat) : Int)

/-- Setoid structure on `QRat`. -/
def qSetoid : Setoid QRat where
  r := qRel
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {a b c} hab hbc => by
      unfold qRel at *
      have hb : ((b.2 + 1 : Nat) : Int) ≠ 0 := by omega
      have h1 : a.1 * ((c.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int) =
                c.1 * ((a.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int) := by
        calc a.1 * ((c.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)
            = (a.1 * ((b.2 + 1 : Nat) : Int)) * ((c.2 + 1 : Nat) : Int) := by
                rw [Int.mul_right_comm]
          _ = (b.1 * ((a.2 + 1 : Nat) : Int)) * ((c.2 + 1 : Nat) : Int) := by rw [hab]
          _ = (b.1 * ((c.2 + 1 : Nat) : Int)) * ((a.2 + 1 : Nat) : Int) := by
                rw [Int.mul_right_comm]
          _ = (c.1 * ((b.2 + 1 : Nat) : Int)) * ((a.2 + 1 : Nat) : Int) := by rw [hbc]
          _ = c.1 * ((a.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int) := by
                rw [Int.mul_right_comm]
      exact Int.eq_of_mul_eq_mul_right hb h1
  }

/-- Exact rational numbers constructed as a quotient of `QRat`. -/
def Q : Type := Quotient qSetoid

/-- Embed an integer into `Q`. -/
def Q.ofInt (z : Int) : Q := Quotient.mk qSetoid (z, 0)

/-- Zero in `Q`. -/
def Q.zero : Q := Q.ofInt 0

/-- One in `Q`. -/
def Q.one : Q := Q.ofInt 1

/-- Addition on `Q`. -/
def Q.add : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => Quotient.mk qSetoid
      (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int),
       (a.2 + 1) * (b.2 + 1) - 1))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change qRel _ _
      unfold qRel at *
      have hpos1 : (a₁.2 + 1) * (b₁.2 + 1) - 1 + 1 = (a₁.2 + 1) * (b₁.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a₁.2) (Nat.succ_pos b₁.2))
      have hpos2 : (a₂.2 + 1) * (b₂.2 + 1) - 1 + 1 = (a₂.2 + 1) * (b₂.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a₂.2) (Nat.succ_pos b₂.2))
      rw [hpos1, hpos2]
      simp only [Int.natCast_mul]
      rw [Int.add_mul, Int.add_mul]
      have t1 : a₁.1 * ↑(b₁.2 + 1) * (↑(a₂.2 + 1) * ↑(b₂.2 + 1)) =
                a₂.1 * ↑(b₂.2 + 1) * (↑(a₁.2 + 1) * ↑(b₁.2 + 1)) := by
        calc a₁.1 * ↑(b₁.2 + 1) * (↑(a₂.2 + 1) * ↑(b₂.2 + 1))
            = (a₁.1 * ↑(a₂.2 + 1)) * (↑(b₁.2 + 1) * ↑(b₂.2 + 1)) := by
                simp only [Int.mul_assoc]; rw [Int.mul_left_comm (↑(b₁.2 + 1)) (↑(a₂.2 + 1))]
          _ = (a₂.1 * ↑(a₁.2 + 1)) * (↑(b₁.2 + 1) * ↑(b₂.2 + 1)) := by rw [ha]
          _ = a₂.1 * ↑(b₂.2 + 1) * (↑(a₁.2 + 1) * ↑(b₁.2 + 1)) := by
                simp only [Int.mul_assoc]
                rw [Int.mul_comm (↑(b₁.2 + 1)) (↑(b₂.2 + 1))]
                rw [Int.mul_left_comm (↑(a₁.2 + 1)) (↑(b₂.2 + 1))]
      have t2 : b₁.1 * ↑(a₁.2 + 1) * (↑(a₂.2 + 1) * ↑(b₂.2 + 1)) =
                b₂.1 * ↑(a₂.2 + 1) * (↑(a₁.2 + 1) * ↑(b₁.2 + 1)) := by
        calc b₁.1 * ↑(a₁.2 + 1) * (↑(a₂.2 + 1) * ↑(b₂.2 + 1))
            = (b₁.1 * ↑(b₂.2 + 1)) * (↑(a₁.2 + 1) * ↑(a₂.2 + 1)) := by
                simp only [Int.mul_assoc]
                rw [Int.mul_comm (↑(a₂.2 + 1)) (↑(b₂.2 + 1))]
                rw [Int.mul_left_comm (↑(a₁.2 + 1)) (↑(b₂.2 + 1))]
          _ = (b₂.1 * ↑(b₁.2 + 1)) * (↑(a₁.2 + 1) * ↑(a₂.2 + 1)) := by rw [hb]
          _ = b₂.1 * ↑(a₂.2 + 1) * (↑(a₁.2 + 1) * ↑(b₁.2 + 1)) := by
                simp only [Int.mul_assoc]
                rw [Int.mul_comm (↑(a₁.2 + 1)) (↑(a₂.2 + 1))]
                rw [Int.mul_left_comm (↑(b₁.2 + 1)) (↑(a₂.2 + 1))]
                rw [Int.mul_comm (↑(b₁.2 + 1)) (↑(a₁.2 + 1))]
      rw [t1, t2])

/-- Negation on `Q`. -/
def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (-a.1, a.2)) (fun a₁ a₂ ha => by
    apply Quotient.sound
    change qRel _ _
    unfold qRel at *
    simp only [Int.neg_mul]
    rw [ha])

/-- Multiplication on `Q`. -/
def Q.mul : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => Quotient.mk qSetoid (a.1 * b.1, (a.2 + 1) * (b.2 + 1) - 1))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      change qRel _ _
      unfold qRel at *
      have hpos1 : (a₁.2 + 1) * (b₁.2 + 1) - 1 + 1 = (a₁.2 + 1) * (b₁.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a₁.2) (Nat.succ_pos b₁.2))
      have hpos2 : (a₂.2 + 1) * (b₂.2 + 1) - 1 + 1 = (a₂.2 + 1) * (b₂.2 + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a₂.2) (Nat.succ_pos b₂.2))
      rw [hpos1, hpos2]
      simp only [Int.natCast_mul]
      calc a₁.1 * b₁.1 * (↑(a₂.2 + 1) * ↑(b₂.2 + 1))
          = (a₁.1 * ↑(a₂.2 + 1)) * (b₁.1 * ↑(b₂.2 + 1)) := by
              simp only [Int.mul_assoc]; rw [Int.mul_left_comm b₁.1 (↑(a₂.2 + 1))]
        _ = (a₂.1 * ↑(a₁.2 + 1)) * (b₂.1 * ↑(b₁.2 + 1)) := by rw [ha, hb]
        _ = a₂.1 * b₂.1 * (↑(a₁.2 + 1) * ↑(b₁.2 + 1)) := by
              simp only [Int.mul_assoc]; rw [Int.mul_left_comm (↑(a₁.2 + 1)) b₂.1])

/-- Division of a rational number by a natural number `n` (returning `0` if `n = 0`). -/
def Q.divNat (q : Q) (n : Nat) : Q :=
  match n with
  | 0 => Q.zero
  | k + 1 => Q.mul q (Quotient.mk qSetoid (1, k))

/-- Sum of a list of rational numbers. -/
def sumQ : List Q → Q
  | [] => Q.zero
  | x :: xs => Q.add x (sumQ xs)

/-! ## Section 2: Univariate Polynomials over `Q` and Euler Factors -/

/-- Reversed local Euler factor `1 - a * T` represented as a trimmed coefficient list in `Q[T]`. -/
def polyEulerFactor (a : Int) : List Q :=
  if a = 0 then [Q.one] else [Q.one, Q.ofInt (-a)]

/-- Degree of a trimmed polynomial coefficient list in `Q[T]`. -/
def polyDeg (p : List Q) : Nat :=
  match p with
  | [] => 0
  | _ :: xs => xs.length

/-! ## Section 3: Real Dirichlet Characters, Conductor, and Primitivity -/

/-- Primality predicate on natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- A real (quadratic) Dirichlet character of modulus `N`, extended by `0` on non-units. -/
structure RealDirichletChar (N : Nat) where
  val : Nat → Int
  val_coprime : ∀ a, Nat.gcd a N = 1 → val a = 1 ∨ val a = -1
  val_not_coprime : ∀ a, Nat.gcd a N ≠ 1 → val a = 0
  val_periodic : ∀ a b, a % N = b % N → val a = val b
  val_mul : ∀ a b, val (a * b) = val a * val b

/-- Predicate asserting that `chi` is the trivial character modulo `N`. -/
def IsTrivial (N : Nat) (χ : RealDirichletChar N) : Prop :=
  ∀ a, Nat.gcd a N = 1 → χ.val a = 1

/-- Predicate asserting that `chi0` of modulus `f` induces `chi` of modulus `N`. -/
def Induces (N f : Nat) (χ0 : RealDirichletChar f) (χ : RealDirichletChar N) : Prop :=
  1 ≤ f ∧ f ∣ N ∧ ∀ a, Nat.gcd a N = 1 → χ.val a = χ0.val a

/-- Predicate asserting that `chi` of modulus `N` is primitive (not induced by any proper divisor). -/
def IsPrimitive (N : Nat) (χ : RealDirichletChar N) : Prop :=
  ∀ f, 1 ≤ f → f < N → f ∣ N → ¬ ∃ χ0 : RealDirichletChar f, Induces N f χ0 χ

/-! ## Section 4: Cyclotomic Galois Group, Inertia Subgroup, and Frobenius Factor -/

/-- The list of canonical representatives of `(Z/fZ)*` in `{0, ..., f - 1}`. -/
def unitsList (f : Nat) : List Nat :=
  (List.range f).filter (fun a => decide (Nat.gcd a f = 1))

/-- The `p`-free part of `f` (obtained by dividing out all factors of `p` when `p >= 2`). -/
def primeFreePart (f p : Nat) : Nat :=
  if _h : 2 ≤ p ∧ 1 ≤ f ∧ p ∣ f then
    primeFreePart (f / p) p
  else
    f
termination_by f
decreasing_by
  exact Nat.div_lt_self _h.2.1 _h.1

/-- Membership in the inertia subgroup `I_p(f) = ker((Z/fZ)* -> (Z/mZ)*)` where `m = primeFreePart f p`. -/
def InInertia (f p a : Nat) : Prop :=
  a < f ∧ Nat.gcd a f = 1 ∧ a % primeFreePart f p = 1 % primeFreePart f p

/-- Inertia-invariant elements `V^{I_p}` of the 1-dimensional representation `rho_{chi0}` over `Q`. -/
def IsInertiaInvariant (f p : Nat) (χ0 : RealDirichletChar f) (v : Q) : Prop :=
  ∀ a, InInertia f p a → Q.mul (Q.ofInt (χ0.val a)) v = v

/-- Reversed characteristic polynomial `det(1 - Frob_p T | V^{I_p})` of geometric Frobenius at `p`. -/
def IsFrobCharPoly (f p : Nat) (χ0 : RealDirichletChar f) (P : List Q) : Prop :=
  ((∀ v : Q, IsInertiaInvariant f p χ0 v → v = Q.zero) ∧ P = [Q.one]) ∨
  ((∀ v : Q, IsInertiaInvariant f p χ0 v) ∧
    (χ0.val p = 1 ∨ χ0.val p = -1) ∧ P = [Q.one, Q.ofInt (-(χ0.val p))])

/-! ## Section 5: Pure Effective Artin Motive `M(chi0)` and Galois Realization -/

/-- Extended Euclidean algorithm returning Bezout coefficients `(u, v)` with `gcd(a, b) = a*u + b*v`. -/
def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let uv := extGcd (b % (a + 1)) (a + 1)
    (uv.2 - ((b / (a + 1) : Nat) : Int) * uv.1, uv.1)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

/-- Modular inverse of `a` modulo `f` (valid when `f >= 1` and `gcd(a, f) = 1`). -/
def modInv (f a : Nat) : Nat :=
  if f = 0 then 0
  else (((extGcd a f).1 % (f : Int) + (f : Int)) % (f : Int)).toNat

/-- Composition (convolution) in `Corr^0(Spec(Q(zeta_f)), Spec(Q(zeta_f)))_Q = Q[(Z/fZ)*]`. -/
def corrMul (f : Nat) (α β : Nat → Q) (g : Nat) : Q :=
  sumQ ((unitsList f).map (fun h => Q.mul (α h) (β ((modInv f h * g) % f))))

/-- Equality of elements in `Q[(Z/fZ)*]` (compared on all canonical group elements). -/
def corrEq (f : Nat) (α β : Nat → Q) : Prop :=
  ∀ g, g ∈ unitsList f → α g = β g

/-- The rational Artin motive projector `e_{chi0} = (1 / |G_f|) sum_{g in G_f} chi0(g) Gamma_g`. -/
def artinProjector (f : Nat) (χ0 : RealDirichletChar f) (g : Nat) : Q :=
  Q.divNat (Q.ofInt (χ0.val g)) (unitsList f).length

/-- The trivial motive projector `e_1 = (1 / |G_f|) sum_{g in G_f} Gamma_g`. -/
def trivialProjector (f : Nat) (_g : Nat) : Q :=
  Q.divNat Q.one (unitsList f).length

/-- Left translation action of `h in G_f = Gal(Q(zeta_f)/Q)` on `H^0(Spec(Q(zeta_f))_{Qbar}, Q)`. -/
def galoisAct (f h : Nat) (v : Nat → Q) (g : Nat) : Q :=
  v ((modInv f h * g) % f)

/-- Membership in the cohomological realization `e_{chi0} H^0` of the pure Artin motive `M(chi0)`. -/
def InRealization (f : Nat) (χ0 : RealDirichletChar f) (v : Nat → Q) : Prop :=
  corrEq f (corrMul f (artinProjector f χ0) v) v

/-! ## Section 6: Concrete Non-Degenerate Witnesses `chi4` and `chi12` -/

/-- The primitive real Dirichlet character of modulus `4` (`chi4(1) = 1`, `chi4(3) = -1`). -/
def chi4 : RealDirichletChar 4 where
  val := fun n => if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
  val_coprime := fun a h => by
    have hmod : a % 4 = 1 ∨ a % 4 = 3 := by
      have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
      have hgcd : Nat.gcd (a % 4) 4 = 1 := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact h
      match hm : a % 4, hlt with
      | 0, _ => rw [hm] at hgcd; simp at hgcd
      | 1, _ => left; rfl
      | 2, _ => rw [hm] at hgcd; simp at hgcd
      | 3, _ => right; rfl
    rcases hmod with h1 | h3
    · left; simp [h1]
    · right; simp [h3]
  val_not_coprime := fun a h => by
    have hmod : a % 4 = 0 ∨ a % 4 = 2 := by
      have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
      have hgcd : Nat.gcd (a % 4) 4 ≠ 1 := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact h
      match hm : a % 4, hlt with
      | 0, _ => left; rfl
      | 1, _ => rw [hm] at hgcd; simp at hgcd
      | 2, _ => right; rfl
      | 3, _ => rw [hm] at hgcd; simp at hgcd
    rcases hmod with h0 | h2
    · simp [h0]
    · simp [h2]
  val_periodic := fun a b h => by simp [h]
  val_mul := fun a b => by
    have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
    have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
    have hmul : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
    rw [hmul]
    match h1 : a % 4, ha, h2 : b % 4, hb with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl

/-- The imprimitive real Dirichlet character of modulus `12` induced by `chi4`. -/
def chi12 : RealDirichletChar 12 where
  val := fun n => if Nat.gcd n 12 = 1 then chi4.val n else 0
  val_coprime := fun a h => by
    simp only [h, ↓reduceIte]
    apply chi4.val_coprime
    have hdiv : Nat.gcd a 4 ∣ Nat.gcd a 12 :=
      Nat.dvd_gcd (Nat.gcd_dvd_left a 4) (Nat.dvd_trans (Nat.gcd_dvd_right a 4) (by decide))
    rw [h] at hdiv
    exact Nat.eq_one_of_dvd_one hdiv
  val_not_coprime := fun a h => by simp [h]
  val_periodic := fun a b h => by
    have hgcd : Nat.gcd a 12 = Nat.gcd b 12 := by
      have ha : Nat.gcd a 12 = Nat.gcd (a % 12) 12 := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hb : Nat.gcd b 12 = Nat.gcd (b % 12) 12 := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [ha, hb, h]
    have hmod4 : a % 4 = b % 4 := by
      have h1 : a % 4 = (a % 12) % 4 := (Nat.mod_mod_of_dvd a (by decide)).symm
      have h2 : b % 4 = (b % 12) % 4 := (Nat.mod_mod_of_dvd b (by decide)).symm
      rw [h1, h2, h]
    simp only [hgcd, chi4.val_periodic a b hmod4]
  val_mul := fun a b => by
    have ha : a % 12 < 12 := Nat.mod_lt a (by decide)
    have hb : b % 12 < 12 := Nat.mod_lt b (by decide)
    have hga : Nat.gcd a 12 = Nat.gcd (a % 12) 12 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    have hgb : Nat.gcd b 12 = Nat.gcd (b % 12) 12 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    have hgab : Nat.gcd (a * b) 12 = Nat.gcd (((a % 12) * (b % 12)) % 12) 12 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mul_mod, Nat.gcd_comm]
    have hc4 : chi4.val (a * b) = chi4.val a * chi4.val b := chi4.val_mul a b
    rw [hc4]
    by_cases h1 : Nat.gcd a 12 = 1
    · by_cases h2 : Nat.gcd b 12 = 1
      · have h12 : Nat.gcd (a * b) 12 = 1 := by
          rw [hgab]; rw [hga] at h1; rw [hgb] at h2
          revert h1 h2
          generalize a % 12 = x at ha
          generalize b % 12 = y at hb
          match x, ha, y, hb with
          | 0, _, _, _ | 2, _, _, _ | 3, _, _, _ | 4, _, _, _ | 6, _, _, _
          | 8, _, _, _ | 9, _, _, _ | 10, _, _, _ => intro h1; simp at h1
          | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 6, _
          | 1, _, 8, _ | 1, _, 9, _ | 1, _, 10, _
          | 5, _, 0, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 6, _
          | 5, _, 8, _ | 5, _, 9, _ | 5, _, 10, _
          | 7, _, 0, _ | 7, _, 2, _ | 7, _, 3, _ | 7, _, 4, _ | 7, _, 6, _
          | 7, _, 8, _ | 7, _, 9, _ | 7, _, 10, _
          | 11, _, 0, _ | 11, _, 2, _ | 11, _, 3, _ | 11, _, 4, _ | 11, _, 6, _
          | 11, _, 8, _ | 11, _, 9, _ | 11, _, 10, _ => intro _ h2; simp at h2
          | 1, _, 1, _ | 1, _, 5, _ | 1, _, 7, _ | 1, _, 11, _
          | 5, _, 1, _ | 5, _, 5, _ | 5, _, 7, _ | 5, _, 11, _
          | 7, _, 1, _ | 7, _, 5, _ | 7, _, 7, _ | 7, _, 11, _
          | 11, _, 1, _ | 11, _, 5, _ | 11, _, 7, _ | 11, _, 11, _ => intro _ _; rfl
        simp [h1, h2, h12]
      · have h12 : Nat.gcd (a * b) 12 ≠ 1 := by
          intro heq
          have hd : Nat.gcd b 12 ∣ Nat.gcd (a * b) 12 :=
            Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left b 12) (Nat.dvd_mul_left b a))
              (Nat.gcd_dvd_right b 12)
          rw [heq] at hd
          exact h2 (Nat.eq_one_of_dvd_one hd)
        simp [h1, h2, h12]
    · have h12 : Nat.gcd (a * b) 12 ≠ 1 := by
        intro heq
        have hd : Nat.gcd a 12 ∣ Nat.gcd (a * b) 12 :=
          Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left a 12) (Nat.dvd_mul_right a b))
            (Nat.gcd_dvd_right a 12)
        rw [heq] at hd
        exact h1 (Nat.eq_one_of_dvd_one hd)
      simp [h1, h12]

/-! ## Section 7: Main Theorem -/

/-- Complete answer to MathOverflow 283000:
(1) Primitive conductor reduction for every real Dirichlet character `chi` of modulus `N >= 1`;
(2) Exact Frobenius characteristic polynomial `1 - chi0(p) T` on inertia invariants `V^{I_p}`
    for every prime `p` (degree `0` when `p | f`, degree `1` when `p` does not divide `f`),
    plus the exact criterion for agreement with `1 - chi(p) T` at all primes;
(3) Explicit pure effective Artin motive `M(chi0)` cut out by the rational idempotent projector
    `artinProjector f chi0` in `Corr^0(Spec(Q(zeta_f)), Spec(Q(zeta_f)))_Q`, orthogonal to
    `trivialProjector f` when `chi0` is nontrivial, with 1-dimensional realization carrying the
    exact Galois action `chi0`;
(4) Concrete non-degenerate verification for `chi4` (mod `4`) and imprimitive `chi12` (mod `12`). -/
theorem main :
    (∀ (N : Nat) (_hN : 1 ≤ N) (χ : RealDirichletChar N),
      ∃ f : Nat, ∃ χ0 : RealDirichletChar f,
        Induces N f χ0 χ ∧ IsPrimitive f χ0 ∧
        ∀ f' (χ0' : RealDirichletChar f'), Induces N f' χ0' χ → IsPrimitive f' χ0' →
          f' = f ∧ ∀ a, χ0'.val a = χ0.val a) ∧
    (∀ (f : Nat) (_hf : 1 ≤ f) (χ0 : RealDirichletChar f),
      IsPrimitive f χ0 →
      ∀ (p : Nat), IsPrime p →
        IsFrobCharPoly f p χ0 (polyEulerFactor (χ0.val p)) ∧
        (p ∣ f → (∀ v : Q, IsInertiaInvariant f p χ0 v → v = Q.zero) ∧
          polyEulerFactor (χ0.val p) = [Q.one] ∧ polyDeg (polyEulerFactor (χ0.val p)) = 0) ∧
        (¬ (p ∣ f) → (∀ v : Q, IsInertiaInvariant f p χ0 v) ∧
          polyDeg (polyEulerFactor (χ0.val p)) = 1)) ∧
    (∀ (N f : Nat) (_hN : 1 ≤ N) (χ : RealDirichletChar N) (χ0 : RealDirichletChar f),
      Induces N f χ0 χ →
      ((∀ p, IsPrime p → polyEulerFactor (χ.val p) = polyEulerFactor (χ0.val p)) ↔
        (∀ p, IsPrime p → p ∣ N → p ∣ f))) ∧
    (∀ (f : Nat) (_hf : 1 ≤ f) (χ0 : RealDirichletChar f),
      corrEq f (corrMul f (artinProjector f χ0) (artinProjector f χ0)) (artinProjector f χ0) ∧
      (¬ IsTrivial f χ0 →
        corrEq f (corrMul f (trivialProjector f) (artinProjector f χ0)) (fun _ => Q.zero) ∧
        corrEq f (corrMul f (artinProjector f χ0) (trivialProjector f)) (fun _ => Q.zero)) ∧
      ∃ v0 : Nat → Q,
        InRealization f χ0 v0 ∧
        (∃ g, g ∈ unitsList f ∧ v0 g ≠ Q.zero) ∧
        (∀ v, InRealization f χ0 v →
          ∃ c : Q, corrEq f v (fun g => Q.mul c (v0 g)) ∧
            ∀ c' : Q, corrEq f v (fun g => Q.mul c' (v0 g)) → c' = c) ∧
        (∀ h, h ∈ unitsList f → ∀ v, InRealization f χ0 v →
          corrEq f (galoisAct f h v) (fun g => Q.mul (Q.ofInt (χ0.val h)) (v g)))) ∧
    (IsPrimitive 4 chi4 ∧
      Induces 12 4 chi4 chi12 ∧
      ¬ IsPrimitive 12 chi12 ∧
      polyEulerFactor (chi4.val 2) = [Q.one] ∧
      polyDeg (polyEulerFactor (chi4.val 2)) = 0 ∧
      polyEulerFactor (chi4.val 3) = [Q.one, Q.one] ∧
      polyDeg (polyEulerFactor (chi4.val 3)) = 1 ∧
      polyEulerFactor (chi4.val 5) = [Q.one, Q.neg Q.one] ∧
      polyDeg (polyEulerFactor (chi4.val 5)) = 1 ∧
      polyEulerFactor (chi12.val 3) ≠ polyEulerFactor (chi4.val 3)) := by
  sorry

end OMA.S_mo_283000
