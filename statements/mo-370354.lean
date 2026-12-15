import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_370354

/-!
# Classical and virtually classical classes in $H^4(BG; \mathbb{Z})$ for exceptional Lie groups (`mo-370354`)

Let $G$ be a compact simple simply connected Lie group ($G \in \{F_4, E_6, E_7, E_8\}$), with
$H^4(BG; \mathbb{Z}) \cong \mathbb{Z}$ normalized by $\langle \theta, \theta \rangle = 2$ for the
highest root $\theta$. A class $c \in H^4(BG; \mathbb{Z})$ is *classical* if it lies in the image
of $f^* : H^4(BJ; \mathbb{Z}) \to H^4(BG; \mathbb{Z})$ for a homomorphism $f : G \to J$ into a
classical Lie group ($\mathrm{SU}(N)$, $\mathrm{Sp}(N)$, or $\mathrm{Spin}(N)$), and *virtually
classical* if it is a $\mathbb{Z}$-linear combination of classical classes.

We answer both questions from first principles using the explicit Euclidean root systems
$\Phi^+(F_4), \Phi^+(E_6), \Phi^+(E_7), \Phi^+(E_8)$, the exact Weyl dimension and Dynkin index
formula $I_{\mathrm{SU}}(V_\lambda) = \frac{\dim(V_\lambda)}{\dim(\mathfrak{g})}\langle \lambda, \lambda + 2\rho\rangle$,
and the representation ring $R(G) = \mathbb{Z}[V_{\omega_1}, \dots, V_{\omega_r}]$:

1. **Fundamental indices & root systems**: Exact verification of $|\Phi^+| = 24, 36, 63, 120$,
   $\langle \omega_i, \alpha_j^\vee \rangle = \delta_{ij}$, and the exact fundamental Dynkin indices
   for $F_4$ ($\gcd = 6$), $E_6$ ($\gcd = 6$), $E_7$ ($\gcd = 12$), and $E_8$ ($\gcd = 60$).
2. **Representation-ring divisibility**: Any $\dim$-derivation $I : R(G) \to \mathbb{Z}$ satisfies
   $\gcd_i I(V_{\omega_i}) \mid I(p)$ for all $p \in R(G)$ (giving $I_{\mathrm{Spin}} \in 3\mathbb{Z}$
   for $F_4$, $I_{\mathrm{SU}} \in 6\mathbb{Z}$ for $E_6$, $I_{\mathrm{SU}} \in 12\mathbb{Z}$ for
   $E_7$, $I_{\mathrm{Spin}} \in 30\mathbb{Z}$ for $E_8$); moreover, every self-dual element of
   $R(E_6)$ satisfies $12 \mid I_{\mathrm{SU}}(p)$, so $I_{\mathrm{Spin}} \in 6\mathbb{Z}$ on $E_6$.
3. **Weyl-dimension & Casimir monotonicity on $E_7$**: Every nonzero dominant weight $\lambda$ of
   $E_7$ satisfies $I_{\mathrm{SU}}(V_\lambda) \ge 12$, and every nonzero orthogonal dominant weight
   ($\lambda_2 + \lambda_5 + \lambda_7$ even) satisfies $I_{\mathrm{SU}}(V_\lambda) \ge 36$
   ($I_{\mathrm{Spin}}(V_\lambda) \ge 18$).
4. **Answer to Question 0 (NO) and Question 1**:
   - $F_4$: classical = virtually classical = $3\mathbb{Z}$.
   - $E_6$: classical = virtually classical = $6\mathbb{Z}$.
   - $E_7$: virtually classical = $6\mathbb{Z}$, while classical = $6\mathbb{Z} \setminus \{\pm 6\}$
     (in particular, $6 = I_{\mathrm{Spin}}(\mathbf{133}) - I_{\mathrm{Sp}}(\mathbf{56}) = 18 - 12$
     is virtually classical but **not** classical, disproving Question 0 for simple $G = E_7$).
   - $E_8$: classical = virtually classical = $30\mathbb{Z}$.
-/

/-- Standard Euclidean inner product on `ℚᵐ`. -/
def dotVec {m : ℕ} (u v : Fin m → ℚ) : ℚ :=
  ((List.finRange m).map fun t => u t * v t).sum

/-- Simple roots of `F₄` in `ℚ⁴` (long roots have norm squared `2`, short roots `1`). -/
def f4Simple : Fin 4 → Fin 4 → ℚ :=
  ![![0, 1, -1, 0],
    ![0, 0, 1, -1],
    ![0, 0, 0, 1],
    ![1 / 2, -1 / 2, -1 / 2, -1 / 2]]

/-- Fundamental weights of `F₄` in `ℚ⁴`. -/
def f4Omegas : Fin 4 → Fin 4 → ℚ :=
  ![![1, 1, 0, 0],
    ![2, 1, 1, 0],
    ![3 / 2, 1 / 2, 1 / 2, 1 / 2],
    ![1, 0, 0, 0]]

/-- The 24 positive roots of `F₄` in `ℚ⁴`. -/
def f4PosRoots : List (Fin 4 → ℚ) :=
  (List.finRange 4).map (fun i => fun t => if t = i then 1 else 0) ++
  ((List.finRange 4).flatMap fun i =>
    ((List.finRange 4).filter (fun j => i < j)).flatMap fun j =>
      [fun t => (if t = i then 1 else 0) + (if t = j then 1 else 0),
       fun t => (if t = i then 1 else 0) - (if t = j then 1 else 0)]) ++
  ([-1 / 2, 1 / 2] : List ℚ).flatMap fun s1 =>
    ([-1 / 2, 1 / 2] : List ℚ).flatMap fun s2 =>
      ([-1 / 2, 1 / 2] : List ℚ).map fun s3 =>
        ![1 / 2, s1, s2, s3]

/-- Simple roots of `E₈` in `ℚ⁸` (all roots have norm squared `2`). -/
def e8Simple : Fin 8 → Fin 8 → ℚ :=
  ![![1 / 2, -1 / 2, -1 / 2, -1 / 2, -1 / 2, -1 / 2, -1 / 2, 1 / 2],
    ![1, 1, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 0],
    ![0, 0, -1, 1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 1, 0, 0, 0],
    ![0, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 1, 0]]

/-- Fundamental weights of `E₈` in `ℚ⁸`. -/
def e8Omegas : Fin 8 → Fin 8 → ℚ :=
  ![![0, 0, 0, 0, 0, 0, 0, 2],
    ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 5 / 2],
    ![-1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 7 / 2],
    ![0, 0, 1, 1, 1, 1, 1, 5],
    ![0, 0, 0, 1, 1, 1, 1, 4],
    ![0, 0, 0, 0, 1, 1, 1, 3],
    ![0, 0, 0, 0, 0, 1, 1, 2],
    ![0, 0, 0, 0, 0, 0, 1, 1]]

/-- The 120 positive roots of `E₈` in `ℚ⁸`. -/
def e8PosRoots : List (Fin 8 → ℚ) :=
  ((List.finRange 8).flatMap fun i =>
    ((List.finRange 8).filter (fun j => i < j)).flatMap fun j =>
      [fun t => (if t = j then 1 else 0) + (if t = i then 1 else 0),
       fun t => (if t = j then 1 else 0) - (if t = i then 1 else 0)]) ++
  ((List.range 128).filter (fun mask =>
    ((List.range 7).countP (fun k => (mask >>> k) &&& 1 == 1)) % 2 == 0)).map fun mask =>
    fun t : Fin 8 =>
      if t.val = 7 then (1 / 2 : ℚ)
      else if (mask >>> t.val) &&& 1 == 1 then (-1 / 2 : ℚ)
      else (1 / 2 : ℚ)

/-- Simple roots of `E₇` (first 7 simple roots of `E₈`). -/
def e7Simple : Fin 7 → Fin 8 → ℚ := fun i => e8Simple i.castSucc

/-- Fundamental weights of `E₇` in `ℚ⁸` (orthogonal to `e₇ + e₈`). -/
def e7Omegas : Fin 7 → Fin 8 → ℚ :=
  ![![0, 0, 0, 0, 0, 0, -1, 1],
    ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, -1, 1],
    ![-1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, -3 / 2, 3 / 2],
    ![0, 0, 1, 1, 1, 1, -2, 2],
    ![0, 0, 0, 1, 1, 1, -3 / 2, 3 / 2],
    ![0, 0, 0, 0, 1, 1, -1, 1],
    ![0, 0, 0, 0, 0, 1, -1 / 2, 1 / 2]]

/-- The 63 positive roots of `E₇` inside `Φ⁺(E₈)`. -/
def e7PosRoots : List (Fin 8 → ℚ) :=
  e8PosRoots.filter (fun v => decide (v 6 + v 7 = 0))

/-- Simple roots of `E₆` (first 6 simple roots of `E₈`). -/
def e6Simple : Fin 6 → Fin 8 → ℚ := fun i => e8Simple ⟨i.val, by omega⟩

/-- Fundamental weights of `E₆` in `ℚ⁸` (orthogonal to `e₆ - e₇` and `e₇ + e₈`). -/
def e6Omegas : Fin 6 → Fin 8 → ℚ :=
  ![![0, 0, 0, 0, 0, -2 / 3, -2 / 3, 2 / 3],
    ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2, 1 / 2],
    ![-1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, -5 / 6, -5 / 6, 5 / 6],
    ![0, 0, 1, 1, 1, -1, -1, 1],
    ![0, 0, 0, 1, 1, -2 / 3, -2 / 3, 2 / 3],
    ![0, 0, 0, 0, 1, -1 / 3, -1 / 3, 1 / 3]]

/-- The 36 positive roots of `E₆` inside `Φ⁺(E₈)`. -/
def e6PosRoots : List (Fin 8 → ℚ) :=
  e8PosRoots.filter (fun v => decide (v 5 = v 6 ∧ v 6 = -v 7))

/-- Weyl dimension formula `∏_{α ∈ Φ⁺} ⟨λ + ρ, α⟩ / ⟨ρ, α⟩` for dominant weight `λ = ∑ nᵢ ωᵢ`. -/
def weylDim {r m : ℕ} (posRoots : List (Fin m → ℚ)) (omegas : Fin r → Fin m → ℚ)
    (n : Fin r → ℕ) : ℚ :=
  let ρ : Fin m → ℚ := fun t => ((List.finRange r).map fun i => omegas i t).sum
  let lam : Fin m → ℚ := fun t => ((List.finRange r).map fun i => (n i : ℚ) * omegas i t).sum
  (posRoots.map fun α => dotVec (fun t => lam t + ρ t) α / dotVec ρ α).prod

/-- Exact `SU`-Dynkin index `I_SU(V_λ) = (dim V_λ / dim g) · ⟨λ, λ + 2ρ⟩`. -/
def dynkinIdxSU {r m : ℕ} (posRoots : List (Fin m → ℚ)) (omegas : Fin r → Fin m → ℚ)
    (dimG : ℚ) (n : Fin r → ℕ) : ℚ :=
  let ρ : Fin m → ℚ := fun t => ((List.finRange r).map fun i => omegas i t).sum
  let lam : Fin m → ℚ := fun t => ((List.finRange r).map fun i => (n i : ℚ) * omegas i t).sum
  (weylDim posRoots omegas n / dimG) * dotVec lam (fun t => lam t + 2 * ρ t)

/-- Fundamental weight indicator vector `eᵢ : Fin r → ℕ`. -/
def fundWt {r : ℕ} (i : Fin r) : Fin r → ℕ := fun j => if j = i then 1 else 0

/-- A map `I : R(G) → ℤ` on `R(G) = ℤ[V_{ω₁}, …, V_{ωᵣ}]` is a Dynkin-index derivation for
fundamental dimensions `d` and fundamental indices `idx` if it is additive, satisfies the
tensor-product Leibniz rule `I(x·y) = dim(y)·I(x) + dim(x)·I(y)`, and takes value `idx i` on
`V_{ωᵢ}`. -/
def isDynkinDerivation {r : ℕ} (d idx : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ) : Prop :=
  (∀ x y, I (x + y) = I x + I y) ∧
  (∀ x y, I (x * y) = MvPolynomial.eval d y * I x + MvPolynomial.eval d x * I y) ∧
  (∀ i : Fin r, I (MvPolynomial.X i) = idx i)

/-- The diagram-automorphism duality involution on `R(E₆) = ℤ[X₀, …, X₅]` swapping
`ω₁ ↔ ω₆` (`0 ↔ 5`) and `ω₃ ↔ ω₅` (`2 ↔ 4`). -/
noncomputable def dualE6 : MvPolynomial (Fin 6) ℤ →+* MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.rename (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6)).toRingHom

/-- Classical classes in `H⁴(BE₇; ℤ) ≅ ℤ` arising from a single homomorphism `E₇ → J` into
`SU(N)`, `Sp(N)`, or `Spin(N)`: either an integer multiple of `I_SU(V)` for a finite sum of
irreducibles `V`, or an integer multiple of `I_Spin(W)` for an orthogonal representation `W`
decomposed into orthogonal irreducibles (`(λ₁ + λ₄ + λ₆)` even, contributing `I_SU / 2`) and
symplectic pairs `H ⊕ H` (contributing `I_SU`). -/
def isClassicalE7 (c : ℤ) : Prop :=
  (∃ (k : ℤ) (L : List (Fin 7 → ℕ)),
      (c : ℚ) = (k : ℚ) * (L.map (dynkinIdxSU e7PosRoots e7Omegas 133)).sum) ∨
  (∃ (k : ℤ) (L_orth L_symp : List (Fin 7 → ℕ)),
      (∀ n ∈ L_orth, (n 1 + n 4 + n 6) % 2 = 0) ∧
      (c : ℚ) = (k : ℚ) *
        ((L_orth.map (fun n => dynkinIdxSU e7PosRoots e7Omegas 133 n / 2)).sum +
         (L_symp.map (dynkinIdxSU e7PosRoots e7Omegas 133)).sum))

/-- Virtually classical classes in `H⁴(BE₇; ℤ) ≅ ℤ`: `ℤ`-linear combinations of classical classes. -/
def isVirtuallyClassicalE7 (c : ℤ) : Prop :=
  c ∈ AddSubgroup.closure {x : ℤ | isClassicalE7 x}

/-- Main theorem for `mo-370354`:
1. Exact root-system counts (`24, 36, 63, 120`), dual pairing `⟨ωᵢ, αⱼ∨⟩ = δᵢⱼ`, and exact
   fundamental `I_SU` values for `F₄, E₆, E₇, E₈` (plus `I_SU(2ω₇) = 660` for `E₇`).
2. Universal representation-ring divisibility: any Dynkin-index derivation on `R(G)` is divisible
   by `gcd` of its fundamental values (`6` for `F₄, E₆`, `12` for `E₇`, `60` for `E₈`), and every
   self-dual element of `R(E₆)` satisfies `12 ∣ I(p)` (so `6 ∣ I_Spin`).
3. Monotonicity on `E₇`: every nonzero dominant weight `n` satisfies `12 ≤ I_SU(n)`, and every
   nonzero orthogonal dominant weight satisfies `36 ≤ I_SU(n)` (`18 ≤ I_Spin(n)`).
4. Complete classification of classical vs. virtually classical classes:
   - `F₄` (`3ℤ`), `E₆` (`6ℤ`), `E₈` (`30ℤ`) have classical = virtually classical;
   - `E₇` has `isVirtuallyClassicalE7 c ↔ 6 ∣ c`, while `¬ isClassicalE7 6` and
     `∀ m : ℤ, 2 ≤ |m| → isClassicalE7 (6 * m)` (disproving Question 0 for simple `E₇`). -/
theorem main :
    ((f4PosRoots.length = 24 ∧ e6PosRoots.length = 36 ∧
        e7PosRoots.length = 63 ∧ e8PosRoots.length = 120) ∧
      (∀ i j : Fin 4, dotVec (f4Omegas i) (fun t => 2 * f4Simple j t / dotVec (f4Simple j) (f4Simple j)) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 6, dotVec (e6Omegas i) (e6Simple j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 7, dotVec (e7Omegas i) (e7Simple j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 8, dotVec (e8Omegas i) (e8Simple j) = if i = j then 1 else 0) ∧
      (∀ i : Fin 4, dynkinIdxSU f4PosRoots f4Omegas 52 (fundWt i) = (![18, 882, 126, 6] : Fin 4 → ℚ) i) ∧
      (∀ i : Fin 6, dynkinIdxSU e6PosRoots e6Omegas 78 (fundWt i) = (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℚ) i) ∧
      (∀ i : Fin 7, dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt i) = (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i) ∧
      dynkinIdxSU e7PosRoots e7Omegas 133 (fun j => if j = 6 then 2 else 0) = 660 ∧
      (∀ i : Fin 8, dynkinIdxSU e8PosRoots e8Omegas 248 (fundWt i) =
        (![1500, 85500, 5292000, 8345660400, 141605100, 1778400, 14700, 60] : Fin 8 → ℚ) i)) ∧
    ((∀ {r : ℕ} (d idx : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ) (g : ℤ),
        isDynkinDerivation d idx I → (∀ i : Fin r, g ∣ idx i) →
        ∀ p : MvPolynomial (Fin r) ℤ, g ∣ I p) ∧
      (∀ (I : MvPolynomial (Fin 6) ℤ → ℤ),
        isDynkinDerivation ![27, 78, 351, 2925, 351, 27] ![6, 24, 150, 1800, 150, 6] I →
        ∀ p : MvPolynomial (Fin 6) ℤ, dualE6 p = p → (12 : ℤ) ∣ I p)) ∧
    ((∀ n : Fin 7 → ℕ, n ≠ 0 → 12 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n) ∧
      (∀ n : Fin 7 → ℕ, n ≠ 0 → (n 1 + n 4 + n 6) % 2 = 0 →
        36 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n)) ∧
    ((isVirtuallyClassicalE7 6 ∧ ¬ isClassicalE7 6) ∧
      (∀ c : ℤ, (6 : ℤ) ∣ c → isVirtuallyClassicalE7 c) ∧
      (∀ m : ℤ, 2 ≤ |m| → isClassicalE7 (6 * m))) := by
  sorry

end OMA.S_mo_370354
