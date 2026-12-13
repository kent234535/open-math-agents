import Mathlib.Logic.Basic

/-!
# Groups of Hodge Type, Cartan Involutions, and Hodge Structures on Lie Algebras

Formalization of `mo-40634`: equivalence between Cartan involutions and commuting
compact real forms, equivalence between algebraic `U(1)` / `C^*`-actions of Hodge type
and polarized weight-0 Hodge structures on complex Lie algebras, explicit verification
for Simpson's classical families `su(p, q)` (level 1) and `so(p, 2q)` (level 2, with
nontrivial `(2, -2)`-component for `q ≥ 2`, including compact `so(2q)` at `p = 0`), and
a sharpness counterexample showing that the Cartan involution of `sl_3(R)` cannot be
realized as an inner automorphism.
-/

namespace OMA.S_mo_40634

/-- An ordered field `R` (characteristic 0, with strict positivity predicate `pos`). -/
structure OrdField where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  pos : Carrier → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  inv_mul_cancel : ∀ a, a ≠ zero → mul (inv a) a = one
  pos_one : pos one
  pos_add : ∀ a b, pos a → pos b → pos (add a b)
  pos_mul : ∀ a b, pos a → pos b → pos (mul a b)
  pos_sq : ∀ a, a ≠ zero → pos (mul a a)
  not_pos_zero : ¬ pos zero

/-- Complexification `C = R[i]` of an ordered field `R`. -/
abbrev Cpx (R : OrdField) : Type := R.Carrier × R.Carrier

/-- Zero in `Cpx R`. -/
def cZero (R : OrdField) : Cpx R := (R.zero, R.zero)

/-- One in `Cpx R`. -/
def cOne (R : OrdField) : Cpx R := (R.one, R.zero)

/-- Addition in `Cpx R`. -/
def cAdd (R : OrdField) (z w : Cpx R) : Cpx R :=
  (R.add z.1 w.1, R.add z.2 w.2)

/-- Negation in `Cpx R`. -/
def cNeg (R : OrdField) (z : Cpx R) : Cpx R :=
  (R.neg z.1, R.neg z.2)

/-- Multiplication in `Cpx R`. -/
def cMul (R : OrdField) (z w : Cpx R) : Cpx R :=
  (R.add (R.mul z.1 w.1) (R.neg (R.mul z.2 w.2)),
   R.add (R.mul z.1 w.2) (R.mul z.2 w.1))

/-- Complex conjugation in `Cpx R`. -/
def cConj (R : OrdField) (z : Cpx R) : Cpx R :=
  (z.1, R.neg z.2)

/-- Squared modulus `|z|^2 = Re(z)^2 + Im(z)^2`. -/
def cNormSq (R : OrdField) (z : Cpx R) : R.Carrier :=
  R.add (R.mul z.1 z.1) (R.mul z.2 z.2)

/-- Multiplicative inverse in `Cpx R`. -/
def cInv (R : OrdField) (z : Cpx R) : Cpx R :=
  let d := R.inv (cNormSq R z)
  (R.mul d z.1, R.mul d (R.neg z.2))

/-- Natural-number power in `Cpx R`. -/
def cPowNat (R : OrdField) (z : Cpx R) : Nat → Cpx R
  | 0 => cOne R
  | k + 1 => cMul R z (cPowNat R z k)

/-- Integer power in `Cpx R`. -/
def cPow (R : OrdField) (z : Cpx R) : Int → Cpx R
  | Int.ofNat n => cPowNat R z n
  | Int.negSucc n => cPowNat R (cInv R z) (n + 1)

/-- The unit circle `U(1) = { z ∈ C | |z|^2 = 1 }`. -/
def IsU1 (R : OrdField) (z : Cpx R) : Prop :=
  cNormSq R z = R.one

/-- A complex Lie algebra over `Cpx R`. -/
structure CLieAlg (R : OrdField) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Cpx R → Carrier → Carrier
  bracket : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (cAdd R c d) x = add (smul c x) (smul d x)
  one_smul : ∀ x, smul (cOne R) x = x
  mul_smul : ∀ c d x, smul (cMul R c d) x = smul c (smul d x)
  bracket_add_left : ∀ x y z, bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_smul_left : ∀ c x y, bracket (smul c x) y = smul c (bracket x y)
  bracket_anticomm : ∀ x y, bracket y x = neg (bracket x y)
  bracket_self : ∀ x, bracket x x = zero
  jacobi : ∀ x y z,
    add (add (bracket x (bracket y z)) (bracket y (bracket z x))) (bracket z (bracket x y)) = zero

/-- Finite sum in a complex Lie algebra `g`. -/
def lieSum (R : OrdField) (g : CLieAlg R) : {m : Nat} → (Fin m → g.Carrier) → g.Carrier
  | 0, _ => g.zero
  | _ + 1, f => g.add (lieSum R g (fun i => f i.castSucc)) (f (Fin.last _))

/-- A real form of `g`, specified by its conjugate-linear Lie algebra involution `σ`. -/
structure RealForm (R : OrdField) (g : CLieAlg R) where
  toFun : g.Carrier → g.Carrier
  map_add : ∀ x y, toFun (g.add x y) = g.add (toFun x) (toFun y)
  map_smul_conj : ∀ c x, toFun (g.smul c x) = g.smul (cConj R c) (toFun x)
  map_bracket : ∀ x y, toFun (g.bracket x y) = g.bracket (toFun x) (toFun y)
  invol : ∀ x, toFun (toFun x) = x

/-- A `C`-linear Lie algebra involution `θ` on `g`. -/
structure CInvol (R : OrdField) (g : CLieAlg R) where
  toFun : g.Carrier → g.Carrier
  map_add : ∀ x y, toFun (g.add x y) = g.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (g.smul c x) = g.smul c (toFun x)
  map_bracket : ∀ x y, toFun (g.bracket x y) = g.bracket (toFun x) (toFun y)
  invol : ∀ x, toFun (toFun x) = x

/-- A symmetric invariant `C`-bilinear form `B` on `g`. -/
structure InvForm (R : OrdField) (g : CLieAlg R) where
  eval : g.Carrier → g.Carrier → Cpx R
  symm : ∀ x y, eval x y = eval y x
  map_add_left : ∀ x y z, eval (g.add x y) z = cAdd R (eval x z) (eval y z)
  map_smul_left : ∀ c x y, eval (g.smul c x) y = cMul R c (eval x y)
  inv_bracket : ∀ x y z, eval (g.bracket x y) z = eval x (g.bracket y z)

/-- Compatibility of `B` with a real form `σ`: `B(σ X, σ Y) = conj(B(X, Y))`. -/
def FormRealCompat (R : OrdField) (g : CLieAlg R) (σ : RealForm R g) (B : InvForm R g) : Prop :=
  ∀ x y, B.eval (σ.toFun x) (σ.toFun y) = cConj R (B.eval x y)

/-- `θ` is a Cartan involution of `(g, σ, B)`: it commutes with `σ`, preserves `B`,
    and `-B(X, θ X) > 0` for every nonzero `X` in the real form `g_0 = g^σ`. -/
def IsCartanInvol (R : OrdField) (g : CLieAlg R) (σ : RealForm R g)
    (B : InvForm R g) (θ : CInvol R g) : Prop :=
  (∀ x, θ.toFun (σ.toFun x) = σ.toFun (θ.toFun x)) ∧
  (∀ x y, B.eval (θ.toFun x) (θ.toFun y) = B.eval x y) ∧
  (∀ x, σ.toFun x = x → x ≠ g.zero →
    (B.eval x (θ.toFun x)).2 = R.zero ∧ R.pos (R.neg (B.eval x (θ.toFun x)).1))

/-- `τ` is a compact real form of `(g, B)`: `B` is compatible with `τ` and
    `B(U, U) < 0` for every nonzero `U ∈ g^τ`. -/
def IsCompactRealForm (R : OrdField) (g : CLieAlg R) (B : InvForm R g) (τ : RealForm R g) : Prop :=
  FormRealCompat R g τ B ∧
  (∀ u, τ.toFun u = u → u ≠ g.zero →
    (B.eval u u).2 = R.zero ∧ R.pos (R.neg (B.eval u u).1))

/-- Weight index `k ∈ Fin (2*N + 1)` mapped to integer weight `k - N ∈ [-N, N]`. -/
def wtOf (N : Nat) (k : Fin (2 * N + 1)) : Int :=
  (k.val : Int) - (N : Int)

/-- Opposite weight index `2*N - k` in `Fin (2*N + 1)`, with `wtOf N (revIdx N k) = - wtOf N k`. -/
def revIdx (N : Nat) (k : Fin (2 * N + 1)) : Fin (2 * N + 1) :=
  ⟨2 * N - k.val, by omega⟩

/-- A finite-support `Z`-grading `g = ⨁_{p = -N}^{N} g_p` via `C`-linear projections. -/
structure ZGrading (R : OrdField) (g : CLieAlg R) where
  bound : Nat
  proj : Fin (2 * bound + 1) → g.Carrier → g.Carrier
  proj_add : ∀ k x y, proj k (g.add x y) = g.add (proj k x) (proj k y)
  proj_smul : ∀ k c x, proj k (g.smul c x) = g.smul c (proj k x)
  proj_idem : ∀ k x, proj k (proj k x) = proj k x
  proj_orth : ∀ k l x, k ≠ l → proj k (proj l x) = g.zero
  sum_proj : ∀ x, lieSum R g (fun k => proj k x) = x

/-- The algebraic `C^*`-action associated to a `Z`-grading: `φ(z)(X) = ∑_p z^p proj_p(X)`. -/
def gradingAct (R : OrdField) (g : CLieAlg R) (gr : ZGrading R g)
    (z : Cpx R) (x : g.Carrier) : g.Carrier :=
  lieSum R g (fun k => g.smul (cPow R z (wtOf gr.bound k)) (gr.proj k x))

/-- The Weil operator `W(X) = ∑_p (-1)^p proj_p(X) = φ(-1)(X)` of a `Z`-grading. -/
def weilOp (R : OrdField) (g : CLieAlg R) (gr : ZGrading R g) (x : g.Carrier) : g.Carrier :=
  gradingAct R g gr (cNeg R (cOne R)) x

/-- The `C^*`-action `gradingAct gr` is of Hodge type for `(g, σ, B)`:
    it acts by Lie algebra automorphisms for all `z ≠ 0`, `U(1)` preserves the real form `g^σ`,
    and `φ(-1)` is a Cartan involution. -/
def IsHodgeTypeAction (R : OrdField) (g : CLieAlg R) (σ : RealForm R g)
    (B : InvForm R g) (gr : ZGrading R g) : Prop :=
  (∀ z, z ≠ cZero R → ∀ x y,
    gradingAct R g gr z (g.bracket x y) =
      g.bracket (gradingAct R g gr z x) (gradingAct R g gr z y)) ∧
  (∀ z, IsU1 R z → ∀ x, σ.toFun x = x → σ.toFun (gradingAct R g gr z x) = gradingAct R g gr z x) ∧
  (∃ θ : CInvol R g, (∀ x, θ.toFun x = weilOp R g gr x) ∧ IsCartanInvol R g σ B θ)

/-- `gr` defines a polarized weight-0 Lie-algebra Hodge structure `g = ⨁_p g^{p, -p}`
    on `(g, σ, B)`: bracket compatibility `[g^{p,-p}, g^{q,-q}] ⊆ g^{p+q, -(p+q)}`,
    Hodge symmetry `σ(g^{p,-p}) = g^{-p, p}`, and polarization via the Weil operator. -/
def IsPolarizedHodgeStruct (R : OrdField) (g : CLieAlg R) (σ : RealForm R g)
    (B : InvForm R g) (gr : ZGrading R g) : Prop :=
  (∀ k l m x y, wtOf gr.bound m ≠ wtOf gr.bound k + wtOf gr.bound l →
    gr.proj m (g.bracket (gr.proj k x) (gr.proj l y)) = g.zero) ∧
  (∀ k l x y, (∀ m, wtOf gr.bound m ≠ wtOf gr.bound k + wtOf gr.bound l) →
    g.bracket (gr.proj k x) (gr.proj l y) = g.zero) ∧
  (∀ k x, σ.toFun (gr.proj k x) = gr.proj (revIdx gr.bound k) (σ.toFun x)) ∧
  (∃ θ : CInvol R g, (∀ x, θ.toFun x = weilOp R g gr x) ∧ IsCartanInvol R g σ B θ)

/-! ### Classical matrix Lie algebras: `sl_{p+q}(C)` with `su(p, q)` and `so_{p+2q}(C)` with `so(p, 2q)` -/

/-- `n × n` matrices over `Cpx R`. -/
abbrev CMat (R : OrdField) (n : Nat) : Type := Fin n → Fin n → Cpx R

/-- Finite sum in `Cpx R`. -/
def cSum (R : OrdField) : {m : Nat} → (Fin m → Cpx R) → Cpx R
  | 0, _ => cZero R
  | _ + 1, f => cAdd R (cSum R (fun i => f i.castSucc)) (f (Fin.last _))

/-- Zero matrix. -/
def matZero (R : OrdField) (n : Nat) : CMat R n := fun _ _ => cZero R

/-- Identity matrix. -/
def matOne (R : OrdField) (n : Nat) : CMat R n :=
  fun i j => if i = j then cOne R else cZero R

/-- Matrix addition. -/
def matAdd (R : OrdField) {n : Nat} (A B : CMat R n) : CMat R n :=
  fun i j => cAdd R (A i j) (B i j)

/-- Matrix negation. -/
def matNeg (R : OrdField) {n : Nat} (A : CMat R n) : CMat R n :=
  fun i j => cNeg R (A i j)

/-- Scalar multiplication on matrices. -/
def matSmul (R : OrdField) {n : Nat} (c : Cpx R) (A : CMat R n) : CMat R n :=
  fun i j => cMul R c (A i j)

/-- Matrix multiplication. -/
def matMul (R : OrdField) {n : Nat} (A B : CMat R n) : CMat R n :=
  fun i j => cSum R (fun k : Fin n => cMul R (A i k) (B k j))

/-- Matrix commutator `[A, B] = AB - BA`. -/
def matBracket (R : OrdField) {n : Nat} (A B : CMat R n) : CMat R n :=
  matAdd R (matMul R A B) (matNeg R (matMul R B A))

/-- Matrix trace. -/
def matTr (R : OrdField) (n : Nat) (A : CMat R n) : Cpx R :=
  cSum R (fun i : Fin n => A i i)

/-- Matrix transpose. -/
def matTrans {R : OrdField} {n : Nat} (A : CMat R n) : CMat R n :=
  fun i j => A j i

/-- Matrix entrywise complex conjugate. -/
def matConj (R : OrdField) {n : Nat} (A : CMat R n) : CMat R n :=
  fun i j => cConj R (A i j)

/-- Matrix conjugate-transpose `A^*`. -/
def matAdj (R : OrdField) {n : Nat} (A : CMat R n) : CMat R n :=
  fun i j => cConj R (A j i)

/-- Diagonal signature matrix `I_{p, m}` with `+1` on indices `< p` and `-1` on indices `≥ p`. -/
def sigMat (R : OrdField) (p m : Nat) : CMat R (p + m) :=
  fun i j =>
    if i = j then (if i.val < p then cOne R else cNeg R (cOne R))
    else cZero R

/-- Predicate for `sl_n(C)`: traceless `n × n` matrices. -/
def IsSl (R : OrdField) (n : Nat) (A : CMat R n) : Prop :=
  matTr R n A = cZero R

/-- Predicate for `so_n(C)`: skew-symmetric `n × n` matrices. -/
def IsSo (R : OrdField) (n : Nat) (A : CMat R n) : Prop :=
  matTrans A = matNeg R A

/-- `toMat` identifies `g` with the matrix Lie subalgebra `{ A : CMat R n | P A }`. -/
def IsMatLieSubalg (R : OrdField) (n : Nat) (P : CMat R n → Prop)
    (g : CLieAlg R) (toMat : g.Carrier → CMat R n) : Prop :=
  (∀ x, P (toMat x)) ∧
  (∀ x y, toMat x = toMat y → x = y) ∧
  (∀ A, P A → ∃ x, toMat x = A) ∧
  (toMat g.zero = matZero R n) ∧
  (∀ x y, toMat (g.add x y) = matAdd R (toMat x) (toMat y)) ∧
  (∀ x, toMat (g.neg x) = matNeg R (toMat x)) ∧
  (∀ c x, toMat (g.smul c x) = matSmul R c (toMat x)) ∧
  (∀ x y, toMat (g.bracket x y) = matBracket R (toMat x) (toMat y))

/-- Main theorem (`mo-40634`):
    1. Exact bijection between Cartan involutions of `(g, σ, B)` and compact real forms
       `τ` commuting with `σ`.
    2. Exact equivalence between algebraic `C^*`-actions of Hodge type and polarized
       weight-0 Lie-algebra Hodge structures `g = ⨁_p g^{p,-p}`.
    3. Explicit verification for Simpson's classical families `su(p, q) ⊂ sl_{p+q}(C)`
       (level 1, all `p, q`) and `so(p, 2q) ⊂ so_{p+2q}(C)` (level 2, all `p, q`, with
       nonzero `(2, -2)`-space whenever `q ≥ 2`, and compact `so(2q)` at `p = 0`).
    4. Sharpness witness: the Cartan involution `θ(X) = -X^T` of `sl_3(R)` is a valid
       Cartan involution of `sl_3(C)` that is not inner (`∄ G, G^{-1}` with `G X G^{-1} = -X^T`). -/
theorem main :
    -- Part 1: Cartan involution ↔ commuting compact real form
    (∀ (R : OrdField) (g : CLieAlg R) (σ : RealForm R g) (B : InvForm R g),
      FormRealCompat R g σ B →
      (∀ θ : CInvol R g, IsCartanInvol R g σ B θ →
        ∃ τ : RealForm R g,
          (∀ x, τ.toFun x = σ.toFun (θ.toFun x)) ∧
          (∀ x, τ.toFun (σ.toFun x) = σ.toFun (τ.toFun x)) ∧
          IsCompactRealForm R g B τ) ∧
      (∀ τ : RealForm R g,
        (∀ x, τ.toFun (σ.toFun x) = σ.toFun (τ.toFun x)) →
        IsCompactRealForm R g B τ →
        ∃ θ : CInvol R g,
          (∀ x, θ.toFun x = σ.toFun (τ.toFun x)) ∧
          IsCartanInvol R g σ B θ)) ∧
    -- Part 2: Hodge-type C^*-action ↔ polarized weight-0 Hodge structure on g
    (∀ (R : OrdField) (g : CLieAlg R) (σ : RealForm R g) (B : InvForm R g) (gr : ZGrading R g),
      IsHodgeTypeAction R g σ B gr ↔ IsPolarizedHodgeStruct R g σ B gr) ∧
    -- Part 3a: Simpson's family su(p, q) ⊂ sl_{p+q}(C) is of Hodge type (level 1)
    (∀ (R : OrdField) (p q : Nat),
      ∃ (g : CLieAlg R) (toMat : g.Carrier → CMat R (p + q))
        (σ : RealForm R g) (B : InvForm R g) (gr : ZGrading R g),
        IsMatLieSubalg R (p + q) (IsSl R (p + q)) g toMat ∧
        (∀ x, toMat (σ.toFun x) =
          matNeg R (matMul R (matMul R (sigMat R p q) (matAdj R (toMat x))) (sigMat R p q))) ∧
        (∀ x y, B.eval x y = matTr R (p + q) (matMul R (toMat x) (toMat y))) ∧
        (∀ x, toMat (weilOp R g gr x) =
          matMul R (matMul R (sigMat R p q) (toMat x)) (sigMat R p q)) ∧
        gr.bound = 1 ∧
        FormRealCompat R g σ B ∧
        IsHodgeTypeAction R g σ B gr ∧
        IsPolarizedHodgeStruct R g σ B gr) ∧
    -- Part 3b: Simpson's family so(p, 2q) ⊂ so_{p+2q}(C) is of Hodge type (level 2, nonzero g^{2,-2} for q ≥ 2)
    (∀ (R : OrdField) (p q : Nat),
      ∃ (g : CLieAlg R) (toMat : g.Carrier → CMat R (p + 2 * q))
        (σ : RealForm R g) (B : InvForm R g) (gr : ZGrading R g) (hb : gr.bound = 2),
        IsMatLieSubalg R (p + 2 * q) (IsSo R (p + 2 * q)) g toMat ∧
        (∀ x, toMat (σ.toFun x) =
          matMul R (matMul R (sigMat R p (2 * q)) (matConj R (toMat x))) (sigMat R p (2 * q))) ∧
        (∀ x y, B.eval x y = matTr R (p + 2 * q) (matMul R (toMat x) (toMat y))) ∧
        (∀ x, toMat (weilOp R g gr x) =
          matMul R (matMul R (sigMat R p (2 * q)) (toMat x)) (sigMat R p (2 * q))) ∧
        FormRealCompat R g σ B ∧
        IsHodgeTypeAction R g σ B gr ∧
        IsPolarizedHodgeStruct R g σ B gr ∧
        (q ≥ 2 → ∃ x : g.Carrier,
          x ≠ g.zero ∧
          gr.proj ⟨4, by omega⟩ x = x)) ∧
    -- Part 4: Sharpness witness — Cartan involution θ(X) = -X^T of sl_3(R) is NOT inner
    (∀ (R : OrdField),
      (∀ X : CMat R 3, IsSl R 3 X → IsSl R 3 (matNeg R (matTrans X))) ∧
      (∀ X : CMat R 3, IsSl R 3 X → matConj R X = X → X ≠ matZero R 3 →
        (matTr R 3 (matMul R X (matNeg R (matTrans X)))).2 = R.zero ∧
        R.pos (R.neg (matTr R 3 (matMul R X (matNeg R (matTrans X)))).1)) ∧
      ¬ ∃ (G Ginv : CMat R 3),
        matMul R G Ginv = matOne R 3 ∧
        matMul R Ginv G = matOne R 3 ∧
        ∀ X : CMat R 3, IsSl R 3 X →
          matMul R (matMul R G X) Ginv = matNeg R (matTrans X)) := by
  sorry

end OMA.S_mo_40634
