import Mathlib.Init

/-!
MO 492716 asks in particular what the composite (*) does in elementary terms.
At ([x],W) the dual universal quotient includes W in the degree m0 forms.
Trivializing the negative twist on x_i ≠ 0 evaluates such a form at x / x_i.
Here are the pairing formula, the local expression of the composite, its
transition law and the incidence relation on field-valued points. We use
arbitrary bases for W and homogeneous representatives for [x], proving
independence of both choices. This concerns the explicit coordinate question,
without asserting that field-valued points determine scheme structure.
-/

namespace OMA.S_mo_492716

/-- A commutative field with explicit operations and axioms. -/
structure CommField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Power `a^n` in a commutative field. -/
def fpow {F : Type} (K : CommField F) (a : F) : Nat → F
  | 0 => K.one
  | n + 1 => K.mul (fpow K a n) a

/-- Sum of a `Fin n`-indexed family in a commutative field. -/
def sumFin {F : Type} (K : CommField F) : {n : Nat} → (Fin n → F) → F
  | 0, _ => K.zero
  | _ + 1, f => K.add (sumFin K (fun i => f i.castSucc)) (f (Fin.last _))

/-- Product of a `Fin n`-indexed family in a commutative field. -/
def prodFin {F : Type} (K : CommField F) : {n : Nat} → (Fin n → F) → F
  | 0, _ => K.one
  | _ + 1, f => K.mul (prodFin K (fun i => f i.castSucc)) (f (Fin.last _))

/-- Sum of a `List F` in a commutative field. -/
def sumList {F : Type} (K : CommField F) : List F → F
  | [] => K.zero
  | a :: l => K.add a (sumList K l)

/-- Sum of a `Fin n`-indexed family of natural numbers. -/
def sumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, e => sumNat (fun i => e i.castSucc) + e (Fin.last _)

/-- A monomial of total degree `d` in `r + 1` homogeneous variables `x_0, ..., x_r`. -/
structure Monomial (r d : Nat) where
  exp : Fin (r + 1) → Nat
  deg_eq : sumNat exp = d

/-- Prepend a leading exponent `k` to a `Fin n → Nat` exponent vector. -/
def consExp {n : Nat} (k : Nat) (e : Fin n → Nat) : Fin (n + 1) → Nat :=
  Fin.cases k e

/-- Exhaustive list of exponent vectors of length `n` summing to `d`. -/
def allExps : (n d : Nat) → List { e : Fin n → Nat // sumNat e = d }
  | 0, 0 => [⟨Fin.elim0, rfl⟩]
  | 0, _ + 1 => []
  | n + 1, d =>
    let rec go : (k : Nat) → k ≤ d → List { e : Fin (n + 1) → Nat // sumNat e = d }
      | k, hk =>
        let cur := (allExps n (d - k)).map fun ⟨e, he⟩ =>
          ⟨consExp k e, by
            have hcons : ∀ (m : Nat) (v : Fin m → Nat), sumNat (consExp k v) = k + sumNat v := by
              intro m
              induction m with
              | zero => intro v; simp [sumNat, consExp]
              | succ m' ih =>
                intro v
                have hstep : (fun i : Fin (m' + 1) => consExp k v i.castSucc) =
                    consExp k (fun j : Fin m' => v j.castSucc) := by
                  funext i
                  cases i using Fin.cases with
                  | zero => rfl
                  | succ j => rfl
                have hlast : consExp k v (Fin.last (m' + 1)) = v (Fin.last m') := rfl
                change sumNat (fun i : Fin (m' + 1) => consExp k v i.castSucc) +
                    consExp k v (Fin.last (m' + 1)) =
                  k + (sumNat (fun j : Fin m' => v j.castSucc) + v (Fin.last m'))
                rw [hstep, hlast, ih (fun j => v j.castSucc), Nat.add_assoc]
            rw [hcons n e, he]
            omega⟩
        match k, hk with
        | 0, _ => cur
        | k' + 1, hk' => go k' (by omega) ++ cur
    go d (Nat.le_refl d)

/-- Canonical finite enumeration of all monomials of degree `d` in `r + 1` variables. -/
def allMonomials (r d : Nat) : List (Monomial r d) :=
  (allExps (r + 1) d).map fun e => ⟨e.1, e.2⟩

/-- Evaluation of a monomial at a coordinate tuple `x : Fin (r + 1) → F`. -/
def evalMonomial {F : Type} (K : CommField F) {r d : Nat}
    (m : Monomial r d) (x : Fin (r + 1) → F) : F :=
  prodFin K (fun i => fpow K (x i) (m.exp i))

/-- The space `S_d = H^0(P^r_F, O(d))` of homogeneous polynomials of degree `d`. -/
abbrev HomogPoly (F : Type) (r d : Nat) := Monomial r d → F

/-- Zero homogeneous polynomial. -/
def polyZero {F : Type} (K : CommField F) {r d : Nat} : HomogPoly F r d :=
  fun _ => K.zero

/-- Addition of homogeneous polynomials. -/
def polyAdd {F : Type} (K : CommField F) {r d : Nat}
    (f g : HomogPoly F r d) : HomogPoly F r d :=
  fun m => K.add (f m) (g m)

/-- Scalar multiplication of a homogeneous polynomial. -/
def polySmul {F : Type} (K : CommField F) {r d : Nat}
    (a : F) (f : HomogPoly F r d) : HomogPoly F r d :=
  fun m => K.mul a (f m)

/-- Linear combination `∑_p c_p · B_p` of an `N`-tuple of homogeneous polynomials. -/
def polyLinComb {F : Type} (K : CommField F) {r d N : Nat}
    (B : Fin N → HomogPoly F r d) (c : Fin N → F) : HomogPoly F r d :=
  fun m => sumFin K (fun p => K.mul (c p) (B p m))

/-- Evaluation `f(x)` of a homogeneous polynomial of degree `d`. -/
def evalHomog {F : Type} (K : CommField F) {r d : Nat}
    (f : HomogPoly F r d) (x : Fin (r + 1) → F) : F :=
  sumList K ((allMonomials r d).map (fun m => K.mul (f m) (evalMonomial K m x)))

/-- A homogeneous coordinate representative of a point `[x] ∈ P^r(F)`. -/
structure ProjPoint {F : Type} (K : CommField F) (r : Nat) where
  coords : Fin (r + 1) → F
  nonzero : ∃ i, coords i ≠ K.zero

/-- Projective equivalence `[x] = [y]` in `P^r(F)`. -/
def SameProjPoint {F : Type} (K : CommField F) {r : Nat}
    (x y : ProjPoint K r) : Prop :=
  ∃ lam : F, lam ≠ K.zero ∧ ∀ i, y.coords i = K.mul lam (x.coords i)

/-- Dehomogenization / evaluation map `β_i : V ⊗ O(-m0)|_{U_i} -> O|_{U_i}` on the
    standard affine chart `U_i = {x_i ≠ 0}`: sends `f ∈ V` to `f(x_0/x_i, ..., x_r/x_i)`. -/
def dehomogEval {F : Type} (K : CommField F) {r m0 : Nat}
    (i : Fin (r + 1)) (f : HomogPoly F r m0) (x : Fin (r + 1) → F) : F :=
  evalHomog K f (fun j => K.mul (K.inv (x i)) (x j))

/-- Membership of `f` in the linear span of an `N`-tuple `B` in `V = H^0(P^r, O(m0))`. -/
def InSpan {F : Type} (K : CommField F) {r m0 N : Nat}
    (B : Fin N → HomogPoly F r m0) (f : HomogPoly F r m0) : Prop :=
  ∃ c : Fin N → F, f = polyLinComb K B c

/-- Linear independence of an `N`-tuple `B` in `V`. -/
def LinIndep {F : Type} (K : CommField F) {r m0 N : Nat}
    (B : Fin N → HomogPoly F r m0) : Prop :=
  ∀ c : Fin N → F, polyLinComb K B c = polyZero K → ∀ p, c p = K.zero

/-- A point `[W] ∈ G_N(V)` represented by an `N`-dimensional basis of `W ⊂ V`. -/
structure GrassmannPoint {F : Type} (K : CommField F) (r m0 N : Nat) where
  basis : Fin N → HomogPoly F r m0
  indep : LinIndep K basis

/-- Equivalence of two Grassmannian representatives spanning the same subspace `W ⊂ V`. -/
def SameSubspace {F : Type} (K : CommField F) {r m0 N : Nat}
    (W₁ W₂ : GrassmannPoint K r m0 N) : Prop :=
  ∀ f, InSpan K W₁.basis f ↔ InSpan K W₂.basis f

/-- An `F`-linear functional `φ ∈ V^v`. -/
structure LinearFunctional {F : Type} (K : CommField F) (r m0 : Nat) where
  fn : HomogPoly F r m0 → F
  map_zero : fn (polyZero K) = K.zero
  map_add : ∀ f g, fn (polyAdd K f g) = K.add (fn f) (fn g)
  map_smul : ∀ a f, fn (polySmul K a f) = K.mul a (fn f)

/-- Universal quotient map `V^v ↠ Q_{[W]} = W^v` restricting a functional to `W`. -/
def univQuotientMap {F : Type} {K : CommField F} {r m0 N : Nat}
    (W : GrassmannPoint K r m0 N) (φ : LinearFunctional K r m0) : Fin N → F :=
  fun p => φ.fn (W.basis p)

/-- Tautological inclusion `α_W : Q_{[W]}^v = W ↪ V` dual to `univQuotientMap`. -/
def tautInclusion {F : Type} (K : CommField F) {r m0 N : Nat}
    (W : GrassmannPoint K r m0 N) (c : Fin N → F) : HomogPoly F r m0 :=
  polyLinComb K W.basis c

/-- Sernesi's composite map `(*) : p^* Q^v(-m0) -> V ⊗ O(-m0) -> O` on chart `U_i` at `([x], [W])`. -/
def starMap {F : Type} (K : CommField F) {r m0 N : Nat}
    (i : Fin (r + 1)) (W : GrassmannPoint K r m0 N)
    (x : Fin (r + 1) → F) (c : Fin N → F) : F :=
  dehomogEval K i (tautInclusion K W c) x

/-- Pointwise vanishing of `J = im(*)` on chart `U_i`: defines `Z = V(J) ⊂ P^r × G_N(V)`. -/
def InUniversalSubschemeOnChart {F : Type} (K : CommField F) {r m0 N : Nat}
    (i : Fin (r + 1)) (x : ProjPoint K r) (W : GrassmannPoint K r m0 N) : Prop :=
  ∀ c : Fin N → F, starMap K i W x.coords c = K.zero

/-- Projective zero-locus `V(W) = { [x] ∈ P^r | ∀ f ∈ W, f(x) = 0 }`. -/
def InZeroLocus {F : Type} (K : CommField F) {r m0 N : Nat}
    (W : GrassmannPoint K r m0 N) (x : ProjPoint K r) : Prop :=
  ∀ f, InSpan K W.basis f → evalHomog K f x.coords = K.zero

/-- Pillar 1: Homogeneity, `O(-m0)` transition cocycle, tautological duality, and `(*)` factorization. -/
def Pillar1_StarMapAndCocycle : Prop :=
  ∀ (F : Type) (K : CommField F) (r m0 N : Nat),
    (∀ (f : HomogPoly F r m0) (x : Fin (r + 1) → F) (lam : F),
      evalHomog K f (fun j => K.mul lam (x j)) = K.mul (fpow K lam m0) (evalHomog K f x)) ∧
    (∀ (f : HomogPoly F r m0) (x : Fin (r + 1) → F) (i : Fin (r + 1)),
      x i ≠ K.zero →
      dehomogEval K i f x = K.mul (fpow K (K.inv (x i)) m0) (evalHomog K f x)) ∧
    (∀ (f : HomogPoly F r m0) (x : Fin (r + 1) → F) (i j : Fin (r + 1)),
      x i ≠ K.zero → x j ≠ K.zero →
      dehomogEval K j f x =
        K.mul (fpow K (K.mul (x i) (K.inv (x j))) m0) (dehomogEval K i f x) ∧
      fpow K (K.mul (x i) (K.inv (x j))) m0 ≠ K.zero) ∧
    (∀ (W : GrassmannPoint K r m0 N),
      (∀ c₁ c₂, tautInclusion K W c₁ = tautInclusion K W c₂ → c₁ = c₂) ∧
      (∀ (φ : LinearFunctional K r m0) (c : Fin N → F),
        φ.fn (tautInclusion K W c) =
          sumFin K (fun p => K.mul (c p) (univQuotientMap W φ p)))) ∧
    (∀ (W : GrassmannPoint K r m0 N) (i : Fin (r + 1)) (x : Fin (r + 1) → F) (c : Fin N → F),
      starMap K i W x c = sumFin K (fun p => K.mul (c p) (dehomogEval K i (W.basis p) x)))

/-- Pillar 2: Chart independence, projective/Grassmannian invariance, and `Z_{[W]} = V(W)`. -/
def Pillar2_IncidenceAndFibers : Prop :=
  ∀ (F : Type) (K : CommField F) (r m0 N : Nat),
    (∀ (x : ProjPoint K r) (W : GrassmannPoint K r m0 N) (i j : Fin (r + 1)),
      x.coords i ≠ K.zero → x.coords j ≠ K.zero →
      (InUniversalSubschemeOnChart K i x W ↔ InUniversalSubschemeOnChart K j x W)) ∧
    (∀ (x y : ProjPoint K r) (W₁ W₂ : GrassmannPoint K r m0 N) (i j : Fin (r + 1)),
      SameProjPoint K x y → SameSubspace K W₁ W₂ →
      x.coords i ≠ K.zero → y.coords j ≠ K.zero →
      (InUniversalSubschemeOnChart K i x W₁ ↔ InUniversalSubschemeOnChart K j y W₂)) ∧
    (∀ (x : ProjPoint K r) (W : GrassmannPoint K r m0 N) (i : Fin (r + 1)),
      x.coords i ≠ K.zero →
      (InUniversalSubschemeOnChart K i x W ↔ InZeroLocus K W x) ∧
      (InZeroLocus K W x ↔ ∀ p : Fin N, evalHomog K (W.basis p) x.coords = K.zero))


theorem main : Pillar1_StarMapAndCocycle ∧ Pillar2_IncidenceAndFibers := by
  sorry

end OMA.S_mo_492716
