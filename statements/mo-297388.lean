import Mathlib.Algebra.Field.Defs

/-!
# Noncompact Dual of `Spin(2n)` Corresponding to `𝔰𝔬*(2n)` (`mo-297388`)

Let `U = Spin(2n)` with Lie algebra `𝔲_0 = 𝔰𝔬(2n)` and complexification `𝔤 = 𝔰𝔬(2n, ℂ)`.
The Cartan involution `θ(X) = J X J⁻¹ = -J X J` (where `J² = -I_{2n}`, `Jᵀ = -J`) splits
`𝔰𝔬(2n) = 𝔲_0^θ ⊕ 𝔲_0^{-θ}` with maximal compact subalgebra `𝔲_0^θ ≅ 𝔲(n)`, and yields the
noncompact dual real form `𝔤_0 = 𝔲_0^θ + i 𝔲_0^{-θ} = 𝔰𝔬*(2n) ⊂ 𝔰𝔬(2n, ℂ)`.

The connected closed subgroup `G ⊂ Spin(2n, ℂ)` with Lie algebra `𝔰𝔬*(2n)` is **`Spin*(2n)`**,
the unique connected double cover of `SO*(2n)` inside `Spin(2n, ℂ)`, explicitly realized as the
fixed-point subgroup of the lifted antilinear involution `σ̃(x) = j_n x̄ j_n⁻¹` on the even
complex Clifford algebra `Cl_{2n}^0(ℂ)`.

We formalize and prove over any field `K` with `2 ≠ 0` (instantiating directly to `ℝ` with
complexification `K[i]`):
1. **General rank `n ≥ 1` Cartan involution & noncompact dual `𝔰𝔬*(2n)`**:
   - `θ_n(X) = -J_n X J_n` is a Lie algebra involution on `𝔰𝔬(2n, K)`;
   - Exact Cartan decomposition `𝔰𝔬(2n, K) = 𝔲_0^{θ_n} ⊕ 𝔲_0^{-θ_n}` with graded brackets;
   - Equivalence of the three descriptions of `𝔰𝔬*(2n)`:
     `𝔲_0^{θ_n} + i 𝔲_0^{-θ_n}` = `{Z ∈ 𝔰𝔬(2n, K[i]) | -J_n Z̄ J_n = Z}` =
     `{Z ∈ 𝔰𝔬(2n, K[i]) | Z* J_n + J_n Z = 0}`;
   - Explicit Lie algebra isomorphism `𝔲(n) ≅ 𝔲_0^{θ_n}`.
2. **Clifford algebra `Cl_{2n}(K[i])`, Spin lift `σ̃_n`, and `Spin*(2n)` for all `n ≥ 1`**:
   - Associative Clifford algebra `Cl_{2n}(K[i])` (`e_r² = -1`, `e_r e_s + e_s e_r = 0` for `r ≠ s`);
   - Explicit spin lift `j_n = ∏_{k=0}^{n-1} (1 + e_k e_{n+k})` implementing `J_n` on vectors;
   - Antilinear involution `σ̃_n(x) = j_n x̄ j_n⁻¹` on `Cl_{2n}^0(K[i])` (`σ̃_n² = id` on even elements);
   - Infinitesimal spin embedding `ι_n : 𝔰𝔬(2n, K[i]) → Cl_{2n}^0(K[i])` satisfying
     `[ι_n(Z), e_q] = ∑_r Z_{rq} e_r` and exact equivariance `σ̃_n(ι_n(Z)) = ι_n(σ_n(Z))`;
   - Explicit connected double-cover family `u_k(c, s) = c + s e_k e_{n+k}` (`c² + s² = 1`) in
     `Spin*(2n)` projecting to `U(n) ⊂ SO*(2n)` rotations and hitting `-1 ∈ ker(π)` at `(-1, 0)`.
3. **Low-rank identifications**:
   - `n = 1`: `𝔰𝔬*(2)` is 1-dimensional abelian (`Span_K {J_1}`), matching `Spin*(2) ≅ U(1)`;
   - `n = 2`: explicit Lie algebra isomorphism `𝔰𝔲(2) ⊕ 𝔰𝔩(2, K) ≅ 𝔰𝔬*(4)`, matching
     `Spin*(4) ≅ SU(2) × SL(2, ℝ)`.
-/

namespace OMA.S_mo_297388

/-! ### 1. Complexification `K[i]` and Matrix Lie Algebras -/

/-- Complexification `K[i]` represented as pairs `(re, im) : K × K`. -/
abbrev ComplexK (K : Type) := K × K

def cZero {K : Type} [Field K] : ComplexK K := (0, 0)
def cOne {K : Type} [Field K] : ComplexK K := (1, 0)
def cAdd {K : Type} [Field K] (z w : ComplexK K) : ComplexK K := (z.1 + w.1, z.2 + w.2)
def cSub {K : Type} [Field K] (z w : ComplexK K) : ComplexK K := (z.1 - w.1, z.2 - w.2)
def cNeg {K : Type} [Field K] (z : ComplexK K) : ComplexK K := (-z.1, -z.2)
def cMul {K : Type} [Field K] (z w : ComplexK K) : ComplexK K :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def cConj {K : Type} [Field K] (z : ComplexK K) : ComplexK K := (z.1, -z.2)
def cReal {K : Type} [Field K] (a : K) : ComplexK K := (a, 0)
def cImag {K : Type} [Field K] (b : K) : ComplexK K := (0, b)
def cScale {K : Type} [Field K] (a : K) (z : ComplexK K) : ComplexK K := (a * z.1, a * z.2)

/-- Sum of a function `Fin m → K`. -/
def finSumK {K : Type} [Field K] : {m : Nat} → (Fin m → K) → K
  | 0, _ => 0
  | m + 1, f => finSumK (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨m, Nat.lt_succ_self m⟩

/-- Sum of a function `Fin m → ComplexK K`. -/
def finSumC {K : Type} [Field K] : {m : Nat} → (Fin m → ComplexK K) → ComplexK K
  | 0, _ => cZero
  | m + 1, f => cAdd (finSumC (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩)

/-- Square matrices of size `m × m` over `R`. -/
abbrev Mat (m : Nat) (R : Type) := Fin m → Fin m → R

def matIdK {K : Type} [Field K] (m : Nat) : Mat m K :=
  fun i j => if i = j then 1 else 0

def matAddK {K : Type} [Field K] {m : Nat} (A B : Mat m K) : Mat m K :=
  fun i j => A i j + B i j

def matSubK {K : Type} [Field K] {m : Nat} (A B : Mat m K) : Mat m K :=
  fun i j => A i j - B i j

def matNegK {K : Type} [Field K] {m : Nat} (A : Mat m K) : Mat m K :=
  fun i j => -A i j

def matTransK {K : Type} [Field K] {m : Nat} (A : Mat m K) : Mat m K :=
  fun i j => A j i

def matMulK {K : Type} [Field K] {m : Nat} (A B : Mat m K) : Mat m K :=
  fun i j => finSumK (fun k : Fin m => A i k * B k j)

def matBracketK {K : Type} [Field K] {m : Nat} (A B : Mat m K) : Mat m K :=
  matSubK (matMulK A B) (matMulK B A)

def matZeroC {K : Type} [Field K] (m : Nat) : Mat m (ComplexK K) :=
  fun _ _ => cZero

def matAddC {K : Type} [Field K] {m : Nat} (A B : Mat m (ComplexK K)) : Mat m (ComplexK K) :=
  fun i j => cAdd (A i j) (B i j)

def matSubC {K : Type} [Field K] {m : Nat} (A B : Mat m (ComplexK K)) : Mat m (ComplexK K) :=
  fun i j => cSub (A i j) (B i j)

def matNegC {K : Type} [Field K] {m : Nat} (A : Mat m (ComplexK K)) : Mat m (ComplexK K) :=
  fun i j => cNeg (A i j)

def matScaleKC {K : Type} [Field K] {m : Nat} (a : K) (A : Mat m (ComplexK K)) : Mat m (ComplexK K) :=
  fun i j => cScale a (A i j)

def matTransC {K : Type} [Field K] {m : Nat} (A : Mat m (ComplexK K)) : Mat m (ComplexK K) :=
  fun i j => A j i

def matConjC {K : Type} [Field K] {m : Nat} (A : Mat m (ComplexK K)) : Mat m (ComplexK K) :=
  fun i j => cConj (A i j)

def matAdjC {K : Type} [Field K] {m : Nat} (A : Mat m (ComplexK K)) : Mat m (ComplexK K) :=
  fun i j => cConj (A j i)

def matMulC {K : Type} [Field K] {m : Nat} (A B : Mat m (ComplexK K)) : Mat m (ComplexK K) :=
  fun i j => finSumC (fun k : Fin m => cMul (A i k) (B k j))

def matBracketC {K : Type} [Field K] {m : Nat} (A B : Mat m (ComplexK K)) : Mat m (ComplexK K) :=
  matSubC (matMulC A B) (matMulC B A)

def matRealToC {K : Type} [Field K] {m : Nat} (A : Mat m K) : Mat m (ComplexK K) :=
  fun i j => cReal (A i j)

def matImagToC {K : Type} [Field K] {m : Nat} (A : Mat m K) : Mat m (ComplexK K) :=
  fun i j => cImag (A i j)

/-- Standard complex structure `J_n` on `K^{2n}`: `J_n(e_k) = e_{n+k}`, `J_n(e_{n+k}) = -e_k`. -/
def matJ {K : Type} [Field K] (n : Nat) : Mat (2 * n) K :=
  fun i j =>
    if i.val = j.val + n then 1
    else if j.val = i.val + n then -1
    else 0

/-- Complexified `J_n` in `Mat (2*n) (ComplexK K)`. -/
def matJC {K : Type} [Field K] (n : Nat) : Mat (2 * n) (ComplexK K) :=
  matRealToC (matJ n)

/-- Compact real Lie algebra `𝔰𝔬(2n, K) = {X | Xᵀ = -X}`. -/
def IsSO {K : Type} [Field K] (n : Nat) (X : Mat (2 * n) K) : Prop :=
  matTransK X = matNegK X

/-- Complex Lie algebra `𝔰𝔬(2n, K[i]) = {Z | Zᵀ = -Z}`. -/
def IsSOC {K : Type} [Field K] (n : Nat) (Z : Mat (2 * n) (ComplexK K)) : Prop :=
  matTransC Z = matNegC Z

/-- Unitary Lie algebra `𝔲(n) = {Z ∈ Mat_n(K[i]) | Z* = -Z}`. -/
def IsU {K : Type} [Field K] (n : Nat) (Z : Mat n (ComplexK K)) : Prop :=
  matAdjC Z = matNegC Z

/-- Special unitary Lie algebra `𝔰𝔲(2) = {Z ∈ 𝔲(2) | tr(Z) = 0}`. -/
def IsSU2 {K : Type} [Field K] (Z : Mat 2 (ComplexK K)) : Prop :=
  IsU 2 Z ∧ cAdd (Z ⟨0, by decide⟩ ⟨0, by decide⟩) (Z ⟨1, by decide⟩ ⟨1, by decide⟩) = cZero

/-- Special linear Lie algebra `𝔰𝔩(2, K) = {X ∈ Mat_2(K) | tr(X) = 0}`. -/
def IsSL2 {K : Type} [Field K] (X : Mat 2 K) : Prop :=
  X ⟨0, by decide⟩ ⟨0, by decide⟩ + X ⟨1, by decide⟩ ⟨1, by decide⟩ = 0

/-- Cartan involution `θ_n(X) = -J_n X J_n` on `𝔰𝔬(2n, K)`. -/
def cartanTheta {K : Type} [Field K] (n : Nat) (X : Mat (2 * n) K) : Mat (2 * n) K :=
  matNegK (matMulK (matMulK (matJ n) X) (matJ n))

/-- Antilinear involution `σ_n(Z) = -J_n Z̄ J_n` on `𝔰𝔬(2n, K[i])`. -/
def sigmaMat {K : Type} [Field K] (n : Nat) (Z : Mat (2 * n) (ComplexK K)) : Mat (2 * n) (ComplexK K) :=
  matNegC (matMulC (matMulC (matJC n) (matConjC Z)) (matJC n))

/-- Noncompact dual Lie algebra `𝔰𝔬*(2n) = {Z ∈ 𝔰𝔬(2n, K[i]) | σ_n(Z) = Z}`. -/
def IsSOStar {K : Type} [Field K] (n : Nat) (Z : Mat (2 * n) (ComplexK K)) : Prop :=
  IsSOC n Z ∧ sigmaMat n Z = Z

/-- Explicit embedding `𝔲(n) → 𝔰𝔬(2n, K)` sending `A + iB` to `[[A, -B], [B, A]]`. -/
def embedU {K : Type} [Field K] (n : Nat) (Z : Mat n (ComplexK K)) : Mat (2 * n) K :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then (Z ⟨i.val, hi⟩ ⟨j.val, hj⟩).1
      else -(Z ⟨i.val, hi⟩ ⟨j.val - n, by omega⟩).2
    else
      if hj : j.val < n then (Z ⟨i.val - n, by omega⟩ ⟨j.val, hj⟩).2
      else (Z ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩).1

/-! ### 2. Complex Clifford Algebra `Cl_{2n}(K[i])` and Spin Lift of `σ_n` -/

/-- Append a Boolean bit to a function `Fin m → Bool`. -/
def snocBool {m : Nat} (S : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  fun j => if h : j.val < m then S ⟨j.val, h⟩ else b

/-- Sum over all `2^m` basis blades `Fin m → Bool` in `ComplexK K`. -/
def boolFunSumC {K : Type} [Field K] : {m : Nat} → ((Fin m → Bool) → ComplexK K) → ComplexK K
  | 0, f => f (fun i => Fin.elim0 i)
  | _ + 1, f => cAdd (boolFunSumC (fun S => f (snocBool S false)))
      (boolFunSumC (fun S => f (snocBool S true)))

/-- Symmetric difference (XOR) of two blades. -/
def xorBool {m : Nat} (S T : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (S i) (T i)

/-- Parity of a Boolean predicate summed over `Fin m`. -/
def finXor : {m : Nat} → (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => xor (finXor (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩)

/-- Bilinear `𝔽_2`-form `B(S, T) = ∑_{i ≥ j} S_i T_j (mod 2)` governing `Cl_m` with `e_r² = -1`. -/
def bladeSign {m : Nat} (S T : Fin m → Bool) : Bool :=
  finXor (fun i : Fin m =>
    finXor (fun j : Fin m => decide (j.val ≤ i.val) && S i && T j))

/-- Parity (weight mod 2) of a basis blade `S`. -/
def bladeParity {m : Nat} (S : Fin m → Bool) : Bool :=
  finXor S

/-- Elements of the complex Clifford algebra `Cl_m(K[i])`. -/
abbrev Cl (m : Nat) (K : Type) := (Fin m → Bool) → ComplexK K

/-- Predicate that a Clifford element lies in the even subalgebra `Cl_m^0(K[i])`. -/
def IsEvenCl {K : Type} [Field K] {m : Nat} (x : Cl m K) : Prop :=
  ∀ S : Fin m → Bool, bladeParity S = true → x S = cZero

def clZero {K : Type} [Field K] {m : Nat} : Cl m K := fun _ => cZero

def clOne {K : Type} [Field K] {m : Nat} : Cl m K :=
  fun S => if ∀ i : Fin m, S i = false then cOne else cZero

def clGen {K : Type} [Field K] {m : Nat} (r : Fin m) : Cl m K :=
  fun S => if ∀ i : Fin m, S i = decide (i = r) then cOne else cZero

def clAdd {K : Type} [Field K] {m : Nat} (x y : Cl m K) : Cl m K :=
  fun S => cAdd (x S) (y S)

def clSub {K : Type} [Field K] {m : Nat} (x y : Cl m K) : Cl m K :=
  fun S => cSub (x S) (y S)

def clNeg {K : Type} [Field K] {m : Nat} (x : Cl m K) : Cl m K :=
  fun S => cNeg (x S)

def clScaleC {K : Type} [Field K] {m : Nat} (z : ComplexK K) (x : Cl m K) : Cl m K :=
  fun S => cMul z (x S)

def clConj {K : Type} [Field K] {m : Nat} (x : Cl m K) : Cl m K :=
  fun S => cConj (x S)

/-- Clifford product `x * y` in `Cl_m(K[i])` with `e_r² = -1` and `e_r e_s = -e_s e_r`. -/
def clMul {K : Type} [Field K] {m : Nat} (x y : Cl m K) : Cl m K :=
  fun U => boolFunSumC (fun S =>
    let T := xorBool S U
    let prod := cMul (x S) (y T)
    if bladeSign S T then cNeg prod else prod)

/-- Commutator `[x, y] = xy - yx` in `Cl_m(K[i])`. -/
def clBracket {K : Type} [Field K] {m : Nat} (x y : Cl m K) : Cl m K :=
  clSub (clMul x y) (clMul y x)

/-- Sum of a family `Fin m → Cl d K`. -/
def finSumCl {K : Type} [Field K] {d : Nat} : {m : Nat} → (Fin m → Cl d K) → Cl d K
  | 0, _ => clZero
  | m + 1, f => clAdd (finSumCl (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩)

/-- Unnormalized spin lift `j_n = ∏_{k=0}^{n-1} (1 + e_k e_{n+k}) ∈ Cl_{2n}^0(K[i])` of `J_n`. -/
def jLiftAux {K : Type} [Field K] (n : Nat) : (k : Nat) → k ≤ n → Cl (2 * n) K
  | 0, _ => clOne
  | k + 1, hk =>
      clMul (jLiftAux n k (Nat.le_of_succ_le hk))
        (clAdd clOne (clMul (clGen ⟨k, by omega⟩) (clGen ⟨n + k, by omega⟩)))

def jLift {K : Type} [Field K] (n : Nat) : Cl (2 * n) K :=
  jLiftAux n n (Nat.le_refl n)

/-- Exact inverse `j_n⁻¹ = 2^{-n} ∏_{k=0}^{n-1} (1 - e_k e_{n+k}) ∈ Cl_{2n}^0(K[i])`. -/
def jLiftInvAux {K : Type} [Field K] (n : Nat) : (k : Nat) → k ≤ n → Cl (2 * n) K
  | 0, _ => clOne
  | k + 1, hk =>
      clMul (jLiftInvAux n k (Nat.le_of_succ_le hk))
        (clScaleC (cReal (2 : K)⁻¹)
          (clSub clOne (clMul (clGen ⟨k, by omega⟩) (clGen ⟨n + k, by omega⟩))))

def jLiftInv {K : Type} [Field K] (n : Nat) : Cl (2 * n) K :=
  jLiftInvAux n n (Nat.le_refl n)

/-- Lifted antilinear involution `σ̃_n(x) = j_n x̄ j_n⁻¹` on `Cl_{2n}(K[i])`, whose fixed points
in `Spin(2n, K[i])` form the noncompact dual `Spin*(2n)`. -/
def tildeSigma {K : Type} [Field K] (n : Nat) (x : Cl (2 * n) K) : Cl (2 * n) K :=
  clMul (clMul (jLift n) (clConj x)) (jLiftInv n)

/-- Infinitesimal spin embedding `ι_n : 𝔰𝔬(2n, K[i]) → Cl_{2n}^0(K[i])`,
`ι_n(Z) = -(1/4) ∑_{r,s} Z_{rs} e_r e_s`. -/
def spinEmbed {K : Type} [Field K] (n : Nat) (Z : Mat (2 * n) (ComplexK K)) : Cl (2 * n) K :=
  clScaleC (cReal (-(4 : K)⁻¹))
    (finSumCl (fun r : Fin (2 * n) =>
      finSumCl (fun s : Fin (2 * n) =>
        clScaleC (Z r s) (clMul (clGen r) (clGen s)))))

/-- One-parameter spin element `u_k(c, s) = c + s e_k e_{n+k} ∈ Spin*(2n)` (`c² + s² = 1`)
lifting the `U(n) ⊂ SO*(2n)` rotation in the `(e_k, e_{n+k})`-plane. -/
def spinRot {K : Type} [Field K] (n : Nat) (k : Fin n) (c s : K) : Cl (2 * n) K :=
  clAdd (clScaleC (cReal c) clOne)
    (clScaleC (cReal s) (clMul (clGen ⟨k.val, by omega⟩) (clGen ⟨n + k.val, by omega⟩)))

/-! ### 3. Low-Rank Explicit Isomorphism `𝔰𝔲(2) ⊕ 𝔰𝔩(2, K) ≅ 𝔰𝔬*(4)` -/

/-- Explicit Lie algebra isomorphism `𝔰𝔲(2) ⊕ 𝔰𝔩(2, K) → 𝔰𝔬*(4)`. -/
def isoSOStar4 {K : Type} [Field K] (S : Mat 2 (ComplexK K)) (T : Mat 2 K) :
    Mat 4 (ComplexK K) :=
  let x := (S ⟨0, by decide⟩ ⟨0, by decide⟩).2
  let y := (S ⟨0, by decide⟩ ⟨1, by decide⟩).1
  let z := (S ⟨0, by decide⟩ ⟨1, by decide⟩).2
  let u := T ⟨0, by decide⟩ ⟨0, by decide⟩
  let v := (2 : K)⁻¹ * (T ⟨0, by decide⟩ ⟨1, by decide⟩ + T ⟨1, by decide⟩ ⟨0, by decide⟩)
  let w := (2 : K)⁻¹ * (T ⟨0, by decide⟩ ⟨1, by decide⟩ - T ⟨1, by decide⟩ ⟨0, by decide⟩)
  fun i j =>
    match i.val, j.val with
    | 0, 1 => (y, u)
    | 0, 2 => (w - x, 0)
    | 0, 3 => (-z, v)
    | 1, 0 => (-y, -u)
    | 1, 2 => (-z, -v)
    | 1, 3 => (w + x, 0)
    | 2, 0 => (x - w, 0)
    | 2, 1 => (z, v)
    | 2, 3 => (y, -u)
    | 3, 0 => (z, -v)
    | 3, 1 => (-x - w, 0)
    | 3, 2 => (-y, u)
    | _, _ => cZero

/-- Main Theorem: Noncompact Dual `Spin*(2n)` of `Spin(2n)` for `𝔰𝔬*(2n)` (`mo-297388`). -/
theorem main :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
    -- (1) General rank `n ≥ 1` Cartan involution, Cartan decomposition, and `𝔰𝔬*(2n)`
    (∀ n : Nat, 1 ≤ n →
      -- (1a) `J_nᵀ = -J_n`, `J_n² = -I_{2n}`, and `θ_n` is a Lie algebra involution on `𝔰𝔬(2n, K)`
      (matTransK (matJ (K := K) n) = matNegK (matJ n) ∧
       matMulK (matJ (K := K) n) (matJ n) = matNegK (matIdK (2 * n)) ∧
       (∀ X : Mat (2 * n) K, IsSO n X →
          IsSO n (cartanTheta n X) ∧ cartanTheta n (cartanTheta n X) = X) ∧
       (∀ X Y : Mat (2 * n) K,
          cartanTheta n (matBracketK X Y) = matBracketK (cartanTheta n X) (cartanTheta n Y))) ∧
      -- (1b) Exact Cartan decomposition `𝔰𝔬(2n, K) = 𝔲_0^{θ_n} ⊕ 𝔲_0^{-θ_n}` and graded brackets
      ((∀ X : Mat (2 * n) K, IsSO n X →
          ∃ Xplus Xminus : Mat (2 * n) K,
            IsSO n Xplus ∧ cartanTheta n Xplus = Xplus ∧
            IsSO n Xminus ∧ cartanTheta n Xminus = matNegK Xminus ∧
            X = matAddK Xplus Xminus) ∧
       (∀ X Y : Mat (2 * n) K,
          (cartanTheta n X = X → cartanTheta n Y = Y →
            cartanTheta n (matBracketK X Y) = matBracketK X Y) ∧
          (cartanTheta n X = X → cartanTheta n Y = matNegK Y →
            cartanTheta n (matBracketK X Y) = matNegK (matBracketK X Y)) ∧
          (cartanTheta n X = matNegK X → cartanTheta n Y = matNegK Y →
            cartanTheta n (matBracketK X Y) = matBracketK X Y))) ∧
      -- (1c) Equivalence of the three characterizations of `𝔰𝔬*(2n)`
      (∀ Z : Mat (2 * n) (ComplexK K), IsSOC n Z →
        (IsSOStar n Z ↔
          ∃ Xplus Xminus : Mat (2 * n) K,
            IsSO n Xplus ∧ cartanTheta n Xplus = Xplus ∧
            IsSO n Xminus ∧ cartanTheta n Xminus = matNegK Xminus ∧
            Z = matAddC (matRealToC Xplus) (matImagToC Xminus)) ∧
        (IsSOStar n Z ↔
          matAddC (matMulC (matAdjC Z) (matJC n)) (matMulC (matJC n) Z) = matZeroC (2 * n))) ∧
      -- (1d) Explicit Lie algebra isomorphism `𝔲(n) ≅ 𝔲_0^{θ_n}`
      ((∀ A : Mat n (ComplexK K), IsU n A →
          IsSO n (embedU n A) ∧ cartanTheta n (embedU n A) = embedU n A) ∧
       (∀ A B : Mat n (ComplexK K),
          embedU n (matBracketC A B) = matBracketK (embedU n A) (embedU n B)) ∧
       (∀ A B : Mat n (ComplexK K), embedU n A = embedU n B → A = B) ∧
       (∀ X : Mat (2 * n) K, IsSO n X → cartanTheta n X = X →
          ∃ A : Mat n (ComplexK K), IsU n A ∧ embedU n A = X))) ∧
    -- (2) Clifford algebra `Cl_{2n}(K[i])`, Spin lift `σ̃_n`, and `Spin*(2n)` for all `n ≥ 1`
    (∀ n : Nat, 1 ≤ n →
      -- (2a) Clifford algebra associativity, unit, and defining relations `e_r² = -1`, `e_r e_s + e_s e_r = 0`
      ((∀ x y z : Cl (2 * n) K, clMul (clMul x y) z = clMul x (clMul y z)) ∧
       (∀ x : Cl (2 * n) K, clMul clOne x = x ∧ clMul x clOne = x) ∧
       (∀ r : Fin (2 * n), clMul (clGen (K := K) r) (clGen r) = clNeg clOne) ∧
       (∀ r s : Fin (2 * n), r ≠ s →
          clAdd (clMul (clGen (K := K) r) (clGen s)) (clMul (clGen s) (clGen r)) = clZero)) ∧
      -- (2b) Spin lift `j_n` of `J_n` implements `J_n` on all basis vectors
      (clMul (jLift (K := K) n) (jLiftInv n) = clOne ∧
       clMul (jLiftInv (K := K) n) (jLift n) = clOne ∧
       (∀ k : Fin n,
          clMul (clMul (jLift (K := K) n) (clGen ⟨k.val, by omega⟩)) (jLiftInv n) =
            clGen ⟨n + k.val, by omega⟩ ∧
          clMul (clMul (jLift (K := K) n) (clGen ⟨n + k.val, by omega⟩)) (jLiftInv n) =
            clNeg (clGen ⟨k.val, by omega⟩))) ∧
      -- (2c) `σ̃_n` is an ℝ-algebra involution on `Cl_{2n}^0(K[i])`
      ((∀ x y : Cl (2 * n) K, tildeSigma n (clMul x y) = clMul (tildeSigma n x) (tildeSigma n y)) ∧
       (∀ x : Cl (2 * n) K, IsEvenCl x → tildeSigma n (tildeSigma n x) = x)) ∧
      -- (2d) Spin embedding `ι_n` reproduces the vector action and intertwines `σ_n` with `σ̃_n`
      (∀ Z : Mat (2 * n) (ComplexK K), IsSOC n Z →
        IsEvenCl (spinEmbed n Z) ∧
        (∀ q : Fin (2 * n),
          clBracket (spinEmbed n Z) (clGen q) =
            finSumCl (fun r : Fin (2 * n) => clScaleC (Z r q) (clGen r))) ∧
        tildeSigma n (spinEmbed n Z) = spinEmbed n (sigmaMat n Z)) ∧
      -- (2e) Connected double-cover family `u_k(c, s) ∈ Spin*(2n)` projecting to `U(n) ⊂ SO*(2n)`
      --      and connecting `1` to `-1 ∈ ker(π)`
      (∀ (k : Fin n) (c s : K), c * c + s * s = 1 →
        IsEvenCl (spinRot n k c s) ∧
        clMul (spinRot n k c s) (spinRot n k c (-s)) = clOne ∧
        tildeSigma n (spinRot n k c s) = spinRot n k c s ∧
        clMul (clMul (spinRot n k c s) (clGen ⟨k.val, by omega⟩)) (spinRot n k c (-s)) =
          clAdd (clScaleC (cReal (c * c - s * s)) (clGen ⟨k.val, by omega⟩))
            (clScaleC (cReal (2 * c * s)) (clGen ⟨n + k.val, by omega⟩)) ∧
        clMul (clMul (spinRot n k c s) (clGen ⟨n + k.val, by omega⟩)) (spinRot n k c (-s)) =
          clAdd (clScaleC (cReal (-(2 * c * s))) (clGen ⟨k.val, by omega⟩))
            (clScaleC (cReal (c * c - s * s)) (clGen ⟨n + k.val, by omega⟩)) ∧
        (∀ r : Fin (2 * n), r.val ≠ k.val → r.val ≠ n + k.val →
          clMul (clMul (spinRot n k c s) (clGen r)) (spinRot n k c (-s)) = clGen r) ∧
        spinRot (K := K) n k (-1) 0 = clNeg clOne)) ∧
    -- (3) Low-rank identifications: `𝔰𝔬*(2) ≅ 𝔲(1)` and `𝔰𝔬*(4) ≅ 𝔰𝔲(2) ⊕ 𝔰𝔩(2, K)`
    (((∀ X : Mat 2 (ComplexK K), IsSOStar 1 X → ∃ t : K, X = matScaleKC t (matJC 1)) ∧
      (∀ X Y : Mat 2 (ComplexK K), IsSOStar 1 X → IsSOStar 1 Y → matBracketC X Y = matZeroC 2)) ∧
     ((∀ S : Mat 2 (ComplexK K), ∀ T : Mat 2 K,
        IsSU2 S → IsSL2 T → IsSOStar 2 (isoSOStar4 S T)) ∧
      (∀ S1 S2 : Mat 2 (ComplexK K), ∀ T1 T2 : Mat 2 K,
        IsSU2 S1 → IsSU2 S2 → IsSL2 T1 → IsSL2 T2 →
        isoSOStar4 (matBracketC S1 S2) (matBracketK T1 T2) =
          matBracketC (isoSOStar4 S1 T1) (isoSOStar4 S2 T2)) ∧
      (∀ S1 S2 : Mat 2 (ComplexK K), ∀ T1 T2 : Mat 2 K,
        IsSU2 S1 → IsSU2 S2 → IsSL2 T1 → IsSL2 T2 →
        isoSOStar4 S1 T1 = isoSOStar4 S2 T2 → S1 = S2 ∧ T1 = T2) ∧
      (∀ Z : Mat 4 (ComplexK K), IsSOStar 2 Z →
        ∃ S : Mat 2 (ComplexK K), ∃ T : Mat 2 K,
          IsSU2 S ∧ IsSL2 T ∧ isoSOStar4 S T = Z))) := by
  sorry

end OMA.S_mo_297388
