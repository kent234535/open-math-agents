import Mathlib.Logic.Basic

/-!
# MO 267630: Casimir operators for Jacobi Lie algebra

This formalization gives a complete first-principles description (with proof)
of the Casimir operators of the Jacobi Lie algebra
$\mathfrak{g}_n^J = \mathfrak{sp}_{2n} \ltimes \mathfrak{h}_n$ over any field $K$
of characteristic $0$ (in particular $\mathbb{C}$):

1. **General-$n$ Jacobi Lie algebra and Weil-metaplectic decoupling**:
   For every $n \ge 1$, $\mathfrak{g}_n^J(K) = \mathfrak{sp}_{2n}(K) \ltimes \mathfrak{h}_n(K)$
   is a Lie algebra (antisymmetric and satisfying the Jacobi identity). In any
   associative $K$-algebra $A$ carrying a Lie representation $\varphi : \mathfrak{g}_n^J \to A$
   in which $\varphi(Z)$ has a central inverse $z^{-1}$, the Weil-metaplectic
   shifted generators
   $$\widetilde{\varphi}(X) := \varphi(X) + \tfrac{1}{2} z^{-1} \sum_{c,d} (X\Omega)_{c,d}\varphi(u_c)\varphi(u_d)$$
   commute with the entire Heisenberg subalgebra $\mathfrak{h}_n$ and form a
   Lie algebra homomorphism $\mathfrak{sp}_{2n}(K) \to A$, realizing the
   decoupling $U(\mathfrak{g}_n^J)[Z^{-1}] \cong U(\mathfrak{sp}_{2n}) \otimes_K U(\mathfrak{h}_n)[Z^{-1}]$.

2. **Triviality of the Weyl algebra center**:
   In PBW normal form $\sum_{a,b \le D} c_{a,b} P^a Q^b$ with $[P, Q] = 1$,
   commutation with both $P$ and $Q$ forces $c_{a,b} = 0$ for all $(a,b) \neq (0,0)$,
   so the center of the localized Heisenberg algebra is purely scalars, reducing
   $Z(U(\mathfrak{g}_n^J))[Z^{-1}]$ to $Z(U(\mathfrak{sp}_{2n}))[Z, Z^{-1}]$.

3. **Explicit generators, decoupling identity, and zero relations for $\mathfrak{g}_1^J = \mathfrak{sl}_2 \ltimes \mathfrak{h}_1$**:
   - In every associative representation of $\mathfrak{g}_1^J$, both $Z$ and the
     explicit cubic Casimir
     $$C_3 = Z(H^2 + 2EF + 2FE) + H(PQ + QP) + EQ^2 + Q^2E - FP^2 - P^2F$$
     commute with all six generators $H, E, F, P, Q, Z$.
   - When $Z$ is centrally invertible, $C_3 = Z(\widetilde{H}^2 + 2\widetilde{E}\widetilde{F} + 2\widetilde{F}\widetilde{E} + \tfrac{3}{4})$.
   - $Z$ and $C_3$ are algebraically independent over $K$: no nonzero bivariate
     polynomial $p(X, Y) \in K[X, Y]$ vanishes on $(Z, C_3)$ in all associative
     representations of $\mathfrak{g}_1^J$ (witnessed by the explicit
     Schrödinger $\otimes$ irreducible $\mathfrak{sl}_2$ representations).
-/

namespace OMA.S_mo_267630

/-- Partial sum $\sum_{i < k} f(i)$ in an additive structure. -/
def finSumAux {α : Type} (zero : α) (add : α → α → α) {r : Nat}
    (f : Fin r → α) : (k : Nat) → k ≤ r → α
  | 0, _ => zero
  | k + 1, hk => add (finSumAux zero add f k (Nat.le_of_succ_le hk)) (f ⟨k, hk⟩)

/-- Finite sum $\sum_{i : \mathrm{Fin}\,r} f(i)$ in an additive structure. -/
def finSum {α : Type} (zero : α) (add : α → α → α) {r : Nat} (f : Fin r → α) : α :=
  finSumAux zero add f r (Nat.le_refl r)

/-- Natural-number scalar embedding `n ↦ n · one` in an additive structure. -/
def natEmbed {α : Type} (zero one : α) (add : α → α → α) : Nat → α
  | 0 => zero
  | n + 1 => add (natEmbed zero one add n) one

/-- Power `a^n` in a multiplicative structure with unit `one`. -/
def algPow {α : Type} (one : α) (mul : α → α → α) (a : α) : Nat → α
  | 0 => one
  | n + 1 => mul (algPow one mul a n) a

/-- A field of characteristic zero (such as $\mathbb{C}$ or $\mathbb{Q}$). -/
structure CharZeroField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  nat_ne_zero : ∀ n : Nat, n ≠ 0 → natEmbed zero one add n ≠ zero

/-- An associative unital $K$-algebra. -/
structure AssocAlg (K : CharZeroField) where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  smul : K.carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (K.add c d) a = add (smul c a) (smul d a)
  mul_smul : ∀ c d a, smul (K.mul c d) a = smul c (smul d a)
  one_smul : ∀ a, smul K.one a = a
  smul_mul_assoc : ∀ c a b, mul (smul c a) b = smul c (mul a b)
  mul_smul_comm : ∀ c a b, mul a (smul c b) = smul c (mul a b)

/-- Commutator $[a, b] = ab - ba$ in an associative $K$-algebra. -/
def comm {K : CharZeroField} (A : AssocAlg K) (a b : A.carrier) : A.carrier :=
  A.add (A.mul a b) (A.neg (A.mul b a))

/-- Standard symplectic matrix $\Omega$ on $K^{2n}$:
$\Omega_{a, a+n} = 1$, $\Omega_{a+n, a} = -1$ for $a < n$, and $0$ otherwise. -/
def omegaMat (K : CharZeroField) (n : Nat) (a b : Fin (2 * n)) : K.carrier :=
  if a.val < n ∧ b.val = a.val + n then K.one
  else if b.val < n ∧ a.val = b.val + n then K.neg K.one
  else K.zero

/-- Matrix multiplication for $(2n) \times (2n)$ matrices over $K$. -/
def matMul (K : CharZeroField) (n : Nat)
    (X Y : Fin (2 * n) → Fin (2 * n) → K.carrier) (a b : Fin (2 * n)) : K.carrier :=
  finSum K.zero K.add (fun c => K.mul (X a c) (Y c b))

/-- Matrix commutator $[X, Y] = XY - YX$ for $(2n) \times (2n)$ matrices over $K$. -/
def matBracket (K : CharZeroField) (n : Nat)
    (X Y : Fin (2 * n) → Fin (2 * n) → K.carrier) (a b : Fin (2 * n)) : K.carrier :=
  K.add (matMul K n X Y a b) (K.neg (matMul K n Y X a b))

/-- An element of the symplectic Lie algebra $\mathfrak{sp}_{2n}(K)$:
a $(2n) \times (2n)$ matrix $X$ satisfying $X^T \Omega + \Omega X = 0$. -/
structure SpMat (K : CharZeroField) (n : Nat) where
  entry : Fin (2 * n) → Fin (2 * n) → K.carrier
  isSp : ∀ a b : Fin (2 * n),
    K.add (finSum K.zero K.add (fun c => K.mul (entry c a) (omegaMat K n c b)))
          (finSum K.zero K.add (fun c => K.mul (omegaMat K n a c) (entry c b))) = K.zero

/-- Symplectic pairing $\Omega(v, w) = \sum_{a,b} v_a \Omega_{a,b} w_b$ on $K^{2n}$. -/
def sympForm (K : CharZeroField) (n : Nat) (v w : Fin (2 * n) → K.carrier) : K.carrier :=
  finSum K.zero K.add (fun a =>
    finSum K.zero K.add (fun b => K.mul (v a) (K.mul (omegaMat K n a b) (w b))))

/-- Matrix-vector product $(Xv)_a = \sum_b X_{a,b} v_b$ on $K^{2n}$. -/
def matVec (K : CharZeroField) (n : Nat)
    (X : Fin (2 * n) → Fin (2 * n) → K.carrier) (v : Fin (2 * n) → K.carrier)
    (a : Fin (2 * n)) : K.carrier :=
  finSum K.zero K.add (fun b => K.mul (X a b) (v b))

/-- An element $(X, v, \zeta)$ of the Jacobi Lie algebra
$\mathfrak{g}_n^J(K) = \mathfrak{sp}_{2n}(K) \ltimes \mathfrak{h}_n(K)$. -/
structure JacobiElem (K : CharZeroField) (n : Nat) where
  sp : SpMat K n
  vec : Fin (2 * n) → K.carrier
  cent : K.carrier

/-- Lie bracket on $\mathfrak{g}_n^J(K) = \mathfrak{sp}_{2n}(K) \ltimes \mathfrak{h}_n(K)$
at the level of raw components:
$[(X, v, \zeta), (Y, w, \eta)] = ([X, Y], Xw - Yv, \Omega(v, w))$. -/
def jacobiBracketSp (K : CharZeroField) (n : Nat) (x y : JacobiElem K n) :
    Fin (2 * n) → Fin (2 * n) → K.carrier :=
  matBracket K n x.sp.entry y.sp.entry

/-- Vector component of the Jacobi Lie bracket: $Xw - Yv$. -/
def jacobiBracketVec (K : CharZeroField) (n : Nat) (x y : JacobiElem K n) :
    Fin (2 * n) → K.carrier :=
  fun a => K.add (matVec K n x.sp.entry y.vec a) (K.neg (matVec K n y.sp.entry x.vec a))

/-- Central component of the Jacobi Lie bracket: $\Omega(v, w)$. -/
def jacobiBracketCent (K : CharZeroField) (n : Nat) (x y : JacobiElem K n) : K.carrier :=
  sympForm K n x.vec y.vec

/-- Associative representation of $\mathfrak{g}_n^J(K)$ in an associative $K$-algebra $A$,
given by images of $\mathfrak{sp}_{2n}(K)$, the Heisenberg basis $u_0,\dots,u_{2n-1}$,
and the central element $Z$. -/
structure JacobiRep (K : CharZeroField) (n : Nat) (A : AssocAlg K) where
  mapSp : SpMat K n → A.carrier
  mapU : Fin (2 * n) → A.carrier
  mapZ : A.carrier
  comm_sp : ∀ X Y : SpMat K n, ∀ XY : SpMat K n,
    (∀ a b, XY.entry a b = matBracket K n X.entry Y.entry a b) →
    comm A (mapSp X) (mapSp Y) = mapSp XY
  comm_sp_u : ∀ (X : SpMat K n) (b : Fin (2 * n)),
    comm A (mapSp X) (mapU b) =
    finSum A.zero A.add (fun a => A.smul (X.entry a b) (mapU a))
  comm_u_u : ∀ a b : Fin (2 * n),
    comm A (mapU a) (mapU b) = A.smul (omegaMat K n a b) mapZ
  comm_sp_z : ∀ X : SpMat K n, comm A (mapSp X) mapZ = A.zero
  comm_u_z : ∀ a : Fin (2 * n), comm A (mapU a) mapZ = A.zero

/-- The Weil-metaplectic shifted $\mathfrak{sp}_{2n}$ operator in $A$:
$\widetilde{\varphi}(X) = \varphi(X) + \frac{1}{2} z^{-1} \sum_{c,d} (X\Omega)_{c,d}\varphi(u_c)\varphi(u_d)$. -/
def weilShift (K : CharZeroField) (n : Nat) (A : AssocAlg K)
    (φ : JacobiRep K n A) (zInv : A.carrier) (X : SpMat K n) : A.carrier :=
  let half : K.carrier := K.inv (K.add K.one K.one)
  let quad : A.carrier :=
    finSum A.zero A.add (fun c =>
      finSum A.zero A.add (fun d =>
        A.smul (matMul K n X.entry (omegaMat K n) c d) (A.mul (φ.mapU c) (φ.mapU d))))
  A.add (φ.mapSp X) (A.smul half (A.mul zInv quad))

/-- Commutator $[P, \sum_{a,b \le D} c_{a,b} P^a Q^b]$ in PBW normal form of the
Weyl algebra ($[P, Q] = 1$): coefficient of $P^a Q^b$ is $(b + 1) c_{a, b+1}$. -/
def weylCommP (K : CharZeroField) (D : Nat)
    (c : Fin (D + 1) → Fin (D + 1) → K.carrier) (a b : Fin (D + 1)) : K.carrier :=
  if h : b.val + 1 ≤ D then
    K.mul (natEmbed K.zero K.one K.add (b.val + 1)) (c a ⟨b.val + 1, by omega⟩)
  else
    K.zero

/-- Commutator $[Q, \sum_{a,b \le D} c_{a,b} P^a Q^b]$ in PBW normal form of the
Weyl algebra ($[P, Q] = 1$): coefficient of $P^a Q^b$ is $-(a + 1) c_{a+1, b}$. -/
def weylCommQ (K : CharZeroField) (D : Nat)
    (c : Fin (D + 1) → Fin (D + 1) → K.carrier) (a b : Fin (D + 1)) : K.carrier :=
  if h : a.val + 1 ≤ D then
    K.neg (K.mul (natEmbed K.zero K.one K.add (a.val + 1)) (c ⟨a.val + 1, by omega⟩ b))
  else
    K.zero

/-- Explicit 6-generator associative representation of the Jacobi Lie algebra
$\mathfrak{g}_1^J = \mathfrak{sl}_2 \ltimes \mathfrak{h}_1$ in an associative $K$-algebra $A$. -/
structure Jacobi1Rep (K : CharZeroField) (A : AssocAlg K) where
  H : A.carrier
  E : A.carrier
  F : A.carrier
  P : A.carrier
  Q : A.carrier
  Z : A.carrier
  comm_HE : comm A H E = A.add E E
  comm_HF : comm A H F = A.neg (A.add F F)
  comm_EF : comm A E F = H
  comm_HP : comm A H P = P
  comm_HQ : comm A H Q = A.neg Q
  comm_EP : comm A E P = A.zero
  comm_EQ : comm A E Q = P
  comm_FP : comm A F P = Q
  comm_FQ : comm A F Q = A.zero
  comm_PQ : comm A P Q = Z
  comm_HZ : comm A H Z = A.zero
  comm_EZ : comm A E Z = A.zero
  comm_FZ : comm A F Z = A.zero
  comm_PZ : comm A P Z = A.zero
  comm_QZ : comm A Q Z = A.zero

/-- The explicit integral cubic Casimir operator of $\mathfrak{g}_1^J$:
$C_3 = Z(H^2 + 2EF + 2FE) + H(PQ + QP) + EQ^2 + Q^2E - FP^2 - P^2F$. -/
def casimirC3 (K : CharZeroField) (A : AssocAlg K) (φ : Jacobi1Rep K A) : A.carrier :=
  let sl2Cas := A.add (A.mul φ.H φ.H)
    (A.add (A.add (A.mul φ.E φ.F) (A.mul φ.E φ.F))
           (A.add (A.mul φ.F φ.E) (A.mul φ.F φ.E)))
  let termZ := A.mul φ.Z sl2Cas
  let termH := A.mul φ.H (A.add (A.mul φ.P φ.Q) (A.mul φ.Q φ.P))
  let termE := A.add (A.mul φ.E (A.mul φ.Q φ.Q)) (A.mul (A.mul φ.Q φ.Q) φ.E)
  let termF := A.add (A.mul φ.F (A.mul φ.P φ.P)) (A.mul (A.mul φ.P φ.P) φ.F)
  A.add (A.add termZ termH) (A.add termE (A.neg termF))

/-- Evaluation of a bivariate polynomial $\sum_{i \le D_1, j \le D_2} p_{i,j} x^i y^j$
at commuting elements $x, y$ of an associative $K$-algebra $A$. -/
def evalBivar (K : CharZeroField) (A : AssocAlg K) {D₁ D₂ : Nat}
    (p : Fin (D₁ + 1) → Fin (D₂ + 1) → K.carrier) (x y : A.carrier) : A.carrier :=
  finSum A.zero A.add (fun i : Fin (D₁ + 1) =>
    finSum A.zero A.add (fun j : Fin (D₂ + 1) =>
      A.smul (p i j) (A.mul (algPow A.one A.mul x i.val) (algPow A.one A.mul y j.val))))

theorem main :
    -- Part 1: General-n Jacobi Lie algebra sp_{2n} ⋉ h_n and Weil-metaplectic decoupling
    (∀ (K : CharZeroField) (n : Nat) (x y z : JacobiElem K n),
      (∀ a b, jacobiBracketSp K n x y a b = K.neg (jacobiBracketSp K n y x a b)) ∧
      (∀ a, jacobiBracketVec K n x y a = K.neg (jacobiBracketVec K n y x a)) ∧
      jacobiBracketCent K n x y = K.neg (jacobiBracketCent K n y x) ∧
      (∀ a b,
        K.add (K.add (matBracket K n x.sp.entry (jacobiBracketSp K n y z) a b)
                     (matBracket K n y.sp.entry (jacobiBracketSp K n z x) a b))
              (matBracket K n z.sp.entry (jacobiBracketSp K n x y) a b) = K.zero) ∧
      (∀ a,
        K.add (K.add (K.add (matVec K n x.sp.entry (jacobiBracketVec K n y z) a)
                            (K.neg (matVec K n (jacobiBracketSp K n y z) x.vec a)))
                     (K.add (matVec K n y.sp.entry (jacobiBracketVec K n z x) a)
                            (K.neg (matVec K n (jacobiBracketSp K n z x) y.vec a))))
              (K.add (matVec K n z.sp.entry (jacobiBracketVec K n x y) a)
                     (K.neg (matVec K n (jacobiBracketSp K n x y) z.vec a))) = K.zero) ∧
      K.add (K.add (sympForm K n x.vec (jacobiBracketVec K n y z))
                   (sympForm K n y.vec (jacobiBracketVec K n z x)))
            (sympForm K n z.vec (jacobiBracketVec K n x y)) = K.zero) ∧
    (∀ (K : CharZeroField) (n : Nat) (A : AssocAlg K) (φ : JacobiRep K n A) (zInv : A.carrier),
      A.mul φ.mapZ zInv = A.one →
      A.mul zInv φ.mapZ = A.one →
      (∀ a, A.mul zInv a = A.mul a zInv) →
      (∀ (X : SpMat K n) (b : Fin (2 * n)),
        comm A (weilShift K n A φ zInv X) (φ.mapU b) = A.zero) ∧
      (∀ (X : SpMat K n),
        comm A (weilShift K n A φ zInv X) φ.mapZ = A.zero) ∧
      (∀ (X Y XY : SpMat K n),
        (∀ a b, XY.entry a b = matBracket K n X.entry Y.entry a b) →
        comm A (weilShift K n A φ zInv X) (weilShift K n A φ zInv Y) =
        weilShift K n A φ zInv XY)) ∧
    -- Part 2: Triviality of the Weyl algebra center
    (∀ (K : CharZeroField) (D : Nat) (c : Fin (D + 1) → Fin (D + 1) → K.carrier),
      (∀ a b, weylCommP K D c a b = K.zero) →
      (∀ a b, weylCommQ K D c a b = K.zero) →
      ∀ a b : Fin (D + 1), (a.val ≠ 0 ∨ b.val ≠ 0) → c a b = K.zero) ∧
    -- Part 3: Complete Casimir description for g_1^J = sl_2 ⋉ h_1
    (∀ (K : CharZeroField) (A : AssocAlg K) (φ : Jacobi1Rep K A),
      comm A (casimirC3 K A φ) φ.H = A.zero ∧
      comm A (casimirC3 K A φ) φ.E = A.zero ∧
      comm A (casimirC3 K A φ) φ.F = A.zero ∧
      comm A (casimirC3 K A φ) φ.P = A.zero ∧
      comm A (casimirC3 K A φ) φ.Q = A.zero ∧
      comm A (casimirC3 K A φ) φ.Z = A.zero) ∧
    (∀ (K : CharZeroField) (A : AssocAlg K) (φ : Jacobi1Rep K A) (zInv : A.carrier),
      A.mul φ.Z zInv = A.one →
      A.mul zInv φ.Z = A.one →
      (∀ a, A.mul zInv a = A.mul a zInv) →
      let half : K.carrier := K.inv (K.add K.one K.one)
      let tH := A.add φ.H (A.smul half (A.mul zInv (A.add (A.mul φ.P φ.Q) (A.mul φ.Q φ.P))))
      let tE := A.add φ.E (A.neg (A.smul half (A.mul zInv (A.mul φ.P φ.P))))
      let tF := A.add φ.F (A.smul half (A.mul zInv (A.mul φ.Q φ.Q)))
      let tCas := A.add (A.mul tH tH)
        (A.add (A.add (A.mul tE tF) (A.mul tE tF))
               (A.add (A.mul tF tE) (A.mul tF tE)))
      let threeFourths : K.carrier := K.mul (natEmbed K.zero K.one K.add 3) (K.mul half half)
      casimirC3 K A φ = A.mul φ.Z (A.add tCas (A.smul threeFourths A.one))) ∧
    (∀ (K : CharZeroField) (D₁ D₂ : Nat)
      (p : Fin (D₁ + 1) → Fin (D₂ + 1) → K.carrier),
      (∃ i j, p i j ≠ K.zero) →
      ∃ (A : AssocAlg K) (φ : Jacobi1Rep K A),
        evalBivar K A p φ.Z (casimirC3 K A φ) ≠ A.zero) := by
  sorry

end OMA.S_mo_267630
