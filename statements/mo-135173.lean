import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_135173

/-- Finite sum over `Fin n` defined from first principles without heavy imports. -/
def finSum {K : Type*} [AddCommMonoid K] : {n : ℕ} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Skew-symmetry (alternating condition) for structure constants `c : Fin n → Fin n → Fin n → K`. -/
def IsAlt {K : Type*} [CommRing K] {n : ℕ} (c : Fin n → Fin n → Fin n → K) : Prop :=
  (∀ i k, c i i k = 0) ∧ (∀ i j k, c i j k + c j i k = 0)

/-- Jacobiator tensor `J(c)(e_i, e_j, e_l)` in coordinates `m`. -/
def jacobi {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → Fin n → Fin n → K) (i j l m : Fin n) : K :=
  finSum fun r => c i j r * c r l m + c j l r * c r i m + c l i r * c r j m

/-- A Lie algebra law on `K^n`: alternating structure constants satisfying the Jacobi identity. -/
def IsLieLaw {K : Type*} [CommRing K] {n : ℕ} (c : Fin n → Fin n → Fin n → K) : Prop :=
  IsAlt c ∧ ∀ i j l m, jacobi c i j l m = 0

/-- Matrix multiplication on `Fin n → Fin n → K`. -/
def matMul {K : Type*} [CommRing K] {n : ℕ} (A B : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i k => finSum fun j => A i j * B j k

/-- Identity matrix on `Fin n → Fin n → K`. -/
def matId {K : Type*} [CommRing K] {n : ℕ} : Fin n → Fin n → K :=
  fun i j => if i = j then 1 else 0

/--
Change-of-basis action of `GL_n(K)` on Lie algebra laws:
`(g · c)_{ij}^k = ∑_{p,q,r} g_{ip} g_{jq} c_{pq}^r (g⁻¹)_{rk}`.
-/
def glAct {K : Type*} [CommRing K] {n : ℕ}
    (g ginv : Fin n → Fin n → K) (c : Fin n → Fin n → Fin n → K) :
    Fin n → Fin n → Fin n → K :=
  fun i j k => finSum fun p => finSum fun q => finSum fun r =>
    g i p * g j q * c p q r * ginv r k

/--
Chevalley-Eilenberg 1-coboundary `δ¹_c(φ)(e_i, e_j) = [φ(e_i), e_j] + [e_i, φ(e_j)] - φ([e_i, e_j])`,
the infinitesimal tangent map of the `GL_n` action at the identity.
-/
def ceCoboundary {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → Fin n → Fin n → K) (φ : Fin n → Fin n → K) :
    Fin n → Fin n → Fin n → K :=
  fun i j k =>
    finSum fun r => φ i r * c r j k + φ j r * c i r k - c i j r * φ r k

/--
Chevalley-Eilenberg 2-coboundary `δ²_c(ω)` (linearization of the Jacobi identity for first-order
deformations `c + ε ω` over `K[ε]/(ε²)`).
-/
def ceTwoCoboundary {K : Type*} [CommRing K] {n : ℕ}
    (c ω : Fin n → Fin n → Fin n → K) (i j l m : Fin n) : K :=
  finSum fun r =>
    (ω i j r * c r l m + c i j r * ω r l m) +
    (ω j l r * c r i m + c j l r * ω r i m) +
    (ω l i r * c r j m + c l i r * ω r j m)

/-- Infinitesimal first-order deformations (2-cocycles in `Z²(g, g)`). -/
def IsTwoCocycle {K : Type*} [CommRing K] {n : ℕ}
    (c ω : Fin n → Fin n → Fin n → K) : Prop :=
  IsAlt ω ∧ ∀ i j l m, ceTwoCoboundary c ω i j l m = 0

/-- Infinitesimal rigidity: `H²(g, g) = 0`, every 2-cocycle is a 1-coboundary. -/
def IsInfinitesimallyRigid {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → Fin n → Fin n → K) : Prop :=
  ∀ ω, IsTwoCocycle c ω → ∃ φ, ceCoboundary c φ = ω

/-- Killing form `B_c(e_i, e_j) = tr(ad(e_i) ∘ ad(e_j)) = ∑_{p,q} c_{ip}^q c_{jq}^p`. -/
def killingForm {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → Fin n → Fin n → K) (i j : Fin n) : K :=
  finSum fun p => finSum fun q => c i p q * c j q p

/-- Standard structure constants of the compact Lie algebra `so(3) ≅ su(2)` via cross product. -/
def so3Law {K : Type*} [CommRing K] : Fin 3 → Fin 3 → Fin 3 → K
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 1, 0, 2 => -1
  | 2, 1, 0 => -1
  | 0, 2, 1 => -1
  | _, _, _ => 0

/--
Classification-free countability of compact Lie groups (MO-135173):
(1) For every field `K` (`2 ≠ 0`) and dimension `n`, `GL_n(K)` preserves the variety of Lie algebra
    laws, and its infinitesimal tangent map `δ¹_c` lands in 2-cocycles (`δ²_c ∘ δ¹_c = 0`).
(2) The compact simple Lie algebra `so(3)` satisfies `IsLieLaw`, has strictly negative-definite
    Killing form `B(e_i, e_j) = -2 δ_{ij}`, and is infinitesimally rigid (`H²(so(3), so(3)) = 0`)
    via an explicit classification-free linear homotopy.
(3) Classification-free algebraic-variety finiteness and countability: if a space `X` is covered by
    finitely many irreducible components `C_0, ..., C_{m-1}` (any two open sets meeting `C_k` meet
    inside `C_k`), then any pairwise disjoint family of nonempty open isomorphism orbits has size at
    most `m`; taking the union over all dimensions `n : ℕ` yields an injection into `ℕ`.
(4) Local-to-global countability: given countably many simply connected compact semisimple factors,
    the global parameter space of compact Lie groups—combining torus rank `r : ℕ`, finite central
    quotient kernels `D ⊆ (ℚ/ℤ)^r × Z` (encoded by finite lists of rational torsion coordinates and
    finite center indices), finite component groups `π₀(G)` of order `d` (multiplication tables on
    `Fin d`), outer automorphism actions `Fin d → ℕ`, and 2-cocycle classes `Fin d → Fin d → ℕ`—
    admits an injection into `ℕ`.
-/
theorem main :
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ (n : ℕ) (c : Fin n → Fin n → Fin n → K), IsLieLaw c →
        (∀ g ginv, matMul g ginv = matId → matMul ginv g = matId →
          IsLieLaw (glAct g ginv c)) ∧
        (∀ φ, IsTwoCocycle c (ceCoboundary c φ))) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      IsLieLaw (so3Law (K := K)) ∧
      (∀ i j : Fin 3, killingForm (so3Law (K := K)) i j = if i = j then (-2 : K) else 0) ∧
      IsInfinitesimallyRigid (so3Law (K := K))) ∧
    ((∀ (X I : Type) (IsOpen : (X → Prop) → Prop) (m : ℕ) (C : Fin m → X → Prop)
        (O : I → X → Prop),
        (∀ x, ∃ k, C k x) →
        (∀ k U V, IsOpen U → IsOpen V →
          (∃ x, C k x ∧ U x) → (∃ x, C k x ∧ V x) → ∃ x, C k x ∧ U x ∧ V x) →
        (∀ a, (∃ x, O a x) ∧ IsOpen (O a)) →
        (∀ a b x, O a x → O b x → a = b) →
        ∃ f : I → Fin m, Function.Injective f) ∧
     (∀ (I : ℕ → Type) (m : ℕ → ℕ),
        (∀ n, ∃ f : I n → Fin (m n), Function.Injective f) →
        ∃ g : (n : ℕ) × I n → ℕ, Function.Injective g)) ∧
    (∃ enc :
        (ssIdx : ℕ) × (r : ℕ) × (centerKernel : List (List (ℕ × ℕ) × ℕ)) ×
        (d : ℕ) × (Fin d → Fin d → Fin d) × (Fin d → ℕ) × (Fin d → Fin d → ℕ) → ℕ,
      Function.Injective enc) := by
  sorry

end OMA.S_mo_135173
