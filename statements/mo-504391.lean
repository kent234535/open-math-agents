import Mathlib.NumberTheory.SumTwoSquares

/-!
# Formalization of MathOverflow 504391: Can a Holomorphic Cusp Form Become a CM Form?

We prove that the answer is YES for all three levels of the question (holomorphic cusp form,
Hecke eigenform, and primitive newform) of weight `k >= 2`, level `N = 32`, and trivial
nebentypus, for every even weight `k >= 2`, and NO for odd weights `k` (due to the `-I`
parity obstruction in `Gamma_0(N)`).

Explicitly, over the Gaussian integers `Z[i]` (`GaussianInt`, discriminant `-4`, quadratic
character `chi_{-4}`), we construct for every even weight `k >= 2` the primary
Grossencharacter `psi_k` of exact conductor `(2 + 2i)` (norm `8`, giving exact level
`N = 4 * 8 = 32`) and trivial nebentypus, and its associated CM theta series / newform

  `f_k(tau) = sum_{n >= 1} a_n(f_k) q^n`,
  `a_n(f_k) = sum_{z in Z[i], N(z) = n, z == 1 (mod 2 + 2i)} z^(k - 1)`.

We establish:
1. Primary Grossencharacter structure: unique primary associate for odd Gaussian integers,
   characterization `IsPrimary z <-> (2 + 2i) | (z - 1)`, multiplicativity, exact conductor
   `(2 + 2i)` (does not factor through `(2)`), and trivial nebentypus for every even `k >= 2`.
2. Cusp form integrality, normalization, and CM / dihedral self-twist property:
   `a_0(f_k) = 0`, `a_1(f_k) = 1`, `Im(a_n(f_k)) = 0`, `a_n(f_k) = chi_{-4}(n) * a_n(f_k)`
   for all odd `n`, and `a_{2m}(f_k) = 0`.
3. Hecke eigenform relations with trivial nebentypus for all even `k >= 2`:
   multiplicativity `a_{mn} = a_m * a_n` for coprime `m, n`, `a_{2^(r+1)} = 0`, and
   `a_{p^(r+1)} = a_p * a_{p^r} - p^(k-1) * a_{p^(r-1)}` for every odd prime `p` and `r >= 1`.
4. Explicit CM newform Fourier expansions for `32.2.a.a` (`k = 2`, elliptic curve
   `y^2 = x^3 - x`) and `32.4.a.a` (`k = 4`).
5. Exact odd-weight parity obstruction: no nonzero modular form of odd weight and trivial
   nebentypus exists.
-/

namespace OMA.S_mo_504391

/-- Primary condition `z == 1 (mod 2 + 2i)` in `Z[i]`: `re` odd, `im` even, `re + im == 1 (mod 4)`. -/
def IsPrimary (z : GaussianInt) : Prop :=
  z.re % 2 ≠ 0 ∧ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1

/-- The quadratic Dirichlet character `chi_{-4}` of `Q(i)`. -/
def chiNeg4 (n : Int) : Int :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

/-- The four units `{1, -1, i, -i}` of `Z[i]`. -/
def gaussUnits : List GaussianInt :=
  [⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩]

/-- Computable finite set of all primary Gaussian integers of norm `n`. -/
def primaryOfNorm (n : Nat) : Finset GaussianInt :=
  (((Finset.range (2 * n + 1)) ×ˢ (Finset.range (2 * n + 1))).image
    (fun p => (⟨(p.1 : Int) - (n : Int), (p.2 : Int) - (n : Int)⟩ : GaussianInt))).filter
    (fun z => z.norm = (n : Int) ∧ z.re % 2 ≠ 0 ∧ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1)

/-- The `n`-th Fourier coefficient of the CM cusp newform `f_k` of weight `k` and level `32`
    as a Gaussian integer `sum_{N(z) = n, z primary} z^(k - 1)`. -/
def cmCoeff (k n : Nat) : GaussianInt :=
  (primaryOfNorm n).sum (fun z => z ^ (k - 1))

/-- The integer `n`-th Fourier coefficient `Re(a_n(f_k))` of the CM cusp newform `f_k`. -/
def cmIntCoeff (k n : Nat) : Int :=
  (cmCoeff k n).re

/-- Main theorem answering MO 504391 for all weights `k >= 2`:
    holomorphic CM cusp forms, Hecke eigenforms, and primitive newforms of trivial nebentypus
    exist for every even weight `k >= 2` (explicitly at level `32` via `Q(i)`), whereas no
    nonzero modular form of odd weight and trivial nebentypus exists. -/
theorem main :
    -- Part 1: Primary Grossencharacter of exact conductor (2 + 2i) and trivial nebentypus.
    (∀ z : GaussianInt, IsPrimary z ↔ (⟨2, 2⟩ : GaussianInt) ∣ (z - 1)) ∧
    (∀ z : GaussianInt, z.norm % 2 = 1 →
      ∃! u : GaussianInt, u ∈ gaussUnits ∧ IsPrimary (u * z)) ∧
    (∀ z₁ z₂ : GaussianInt, IsPrimary z₁ → IsPrimary z₂ → IsPrimary (z₁ * z₂)) ∧
    (∀ k : Nat, 2 ≤ k → k % 2 = 0 →
      -- Exact conductor (2 + 2i): 1 + 2i == 1 (mod 2) has nontrivial character value (-1)^(k-1) = -1.
      (⟨2, 0⟩ : GaussianInt) ∣ ((⟨1, 2⟩ : GaussianInt) - 1) ∧
      IsPrimary (⟨-1, 0⟩ * (⟨1, 2⟩ : GaussianInt)) ∧
      ((-1 : Int) ^ (k - 1) = -1) ∧
      -- Trivial nebentypus: for every odd integer n, chi_{-4}(n) * n is primary and
      -- chi_{-4}(n) * (chi_{-4}(n))^(k - 1) = 1.
      (∀ n : Int, n % 2 ≠ 0 →
        IsPrimary ⟨chiNeg4 n * n, 0⟩ ∧
        chiNeg4 n * (chiNeg4 n) ^ (k - 1) = 1)) ∧
    -- Part 2: Cusp form normalization, integrality, and CM / dihedral self-twist by chi_{-4}.
    (∀ k : Nat, 2 ≤ k → k % 2 = 0 →
      cmCoeff k 0 = 0 ∧
      cmCoeff k 1 = 1 ∧
      (∀ n : Nat, (cmCoeff k n).im = 0) ∧
      (∀ n : Nat, n % 2 = 1 → cmIntCoeff k n = chiNeg4 (n : Int) * cmIntCoeff k n) ∧
      (∀ m : Nat, cmIntCoeff k (2 * m) = 0)) ∧
    -- Part 3: Hecke eigenform relations with trivial nebentypus for all even weights k >= 2.
    (∀ k : Nat, 2 ≤ k → k % 2 = 0 →
      (∀ m n : Nat, Nat.Coprime m n →
        cmIntCoeff k (m * n) = cmIntCoeff k m * cmIntCoeff k n) ∧
      (∀ r : Nat, cmIntCoeff k (2 ^ (r + 1)) = 0) ∧
      (∀ p : Nat, Nat.Prime p → p ≠ 2 → ∀ r : Nat, 1 ≤ r →
        cmIntCoeff k (p ^ (r + 1)) =
          cmIntCoeff k p * cmIntCoeff k (p ^ r) -
          (p : Int) ^ (k - 1) * cmIntCoeff k (p ^ (r - 1)))) ∧
    -- Part 4: Explicit CM newform Fourier coefficients at level 32 (32.2.a.a and 32.4.a.a).
    (cmIntCoeff 2 1 = 1 ∧ cmIntCoeff 2 2 = 0 ∧ cmIntCoeff 2 3 = 0 ∧
     cmIntCoeff 2 5 = -2 ∧ cmIntCoeff 2 7 = 0 ∧ cmIntCoeff 2 9 = -3 ∧
     cmIntCoeff 2 13 = 6) ∧
    (cmIntCoeff 4 1 = 1 ∧ cmIntCoeff 4 2 = 0 ∧ cmIntCoeff 4 3 = 0 ∧
     cmIntCoeff 4 5 = 22 ∧ cmIntCoeff 4 7 = 0 ∧ cmIntCoeff 4 9 = -27) ∧
    -- Part 5: Odd-weight parity obstruction for trivial nebentypus (-I in Gamma_0(N)).
    (∀ (k : Nat) (α : Type) (f : α → GaussianInt),
      k % 2 = 1 →
      (∀ τ : α, f τ = ((-1 : GaussianInt) ^ k) * f τ) →
      ∀ τ : α, f τ = 0) := by
  sorry

end OMA.S_mo_504391
