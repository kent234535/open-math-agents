import Mathlib.Tactic.Ring

/-!
# Explicit Poisson–Lie Group for the Drinfeld Double of `b_+` in `sl₂` (`mo-488827`)

Let `b_+ = span{H, E}` be the Borel subalgebra of `sl₂` with Lie bialgebra structure
`[H, E] = 2E`, `δ(H) = 0`, `δ(E) = E ⊗ H - H ⊗ E`.
Its Drinfeld double `Db_+ = b_+ ⊕ b_+*` (with dual basis `H*, E*`) has unique `ad`-invariant
Manin-triple Lie bracket
- `[H, E] = 2E`, `[H*, E*] = -E*`,
- `[H, H*] = 0`, `[H, E*] = -2E*`, `[E, H*] = -E`, `[E, E*] = H + 2H*`,
and cobracket `δ_D(X) = [X ⊗ 1 + 1 ⊗ X, r]` for the canonical `r`-matrix `r = H ⊗ H* + E ⊗ E*`,
giving `δ_D(H) = 0`, `δ_D(E) = E ⊗ H - H ⊗ E`, `δ_D(H*) = 0`, `δ_D(E*) = 2(E* ⊗ H* - H* ⊗ E*)`.

Under the Lie algebra isomorphism `Φ : Db_+ → gl₂` sending
`h H + e E + h* H* + e* E* ↦ [[2h, 2e], [e*, -h*]]`,
the Drinfeld double integrates to the Poisson–Lie group `DB_+ = GL₂` with matrix multiplication
`g * h` and Sklyanin quadratic Poisson bracket on coordinates `g = [[a, b], [c, d]]`:
- `{a, b} = -2ab`, `{a, c} = 0`, `{a, d} = -2bc`,
- `{b, c} = 2bc`, `{b, d} = 0`, `{c, d} = -2cd`.

This file formalizes from first principles over any commutative ring `k`:
1. The Drinfeld double Lie bialgebra `Db_+` (skew-symmetry, Jacobi, `ad`-invariance of the
   Manin-triple pairing, cobracket matching `δ` on `b_+`, 1-cocycle identity, and Lie algebra
   isomorphism `Φ : Db_+ ≃ gl₂` whenever `2` is invertible in `k`).
2. The explicit group `GL₂(k)` (associativity, identity, explicit inverse) and the Sklyanin
   Poisson bracket on any differential coordinate algebra `CoordDiffAlg k R` (covering
   `k[a, b, c, d]`, `O(GL₂)`, and `C∞(GL₂)`): skew-symmetry, Leibniz rule, and Jacobi identity.
3. Exact Poisson–Lie multiplicativity `(dμ)_{(g,h)}(Π(g) ⊕ Π(h))(dμ)^T = Π(gh)` for all `g, h`.
4. Exact tangent linearization of `Π(I + ε Φ(u))` at `I` reproducing `δ_D(u)` on all 16 pairs.
5. The Poisson–Lie subgroups `B_+ = {[[a, b], [0, 1]]}` and `B_- = {[[1, 0], [c, d]]}`
   (closure under group operations, Poisson ideal closure, and unique Gauss factorization
   `g = b_+ * b_-` on `{d ∈ k×}`).
-/

namespace OMA.S_mo_488827

/-- Explicit 4-term sum over `Fin 4`. -/
def sum4 {α : Type*} [Add α] (F : Fin 4 → α) : α :=
  F 0 + F 1 + F 2 + F 3

/-- `2 × 2` matrices `[[a, b], [c, d]]` over a commutative ring `k`. -/
structure Mat2 (k : Type*) where
  /-- `(1, 1)` entry. -/
  a : k
  /-- `(1, 2)` entry. -/
  b : k
  /-- `(2, 1)` entry. -/
  c : k
  /-- `(2, 2)` entry. -/
  d : k

section Matrices

variable {k : Type*} [CommRing k]

/-- Identity `2 × 2` matrix. -/
def Mat2.one : Mat2 k := ⟨1, 0, 0, 1⟩

/-- Matrix multiplication on `Mat2 k`. -/
def Mat2.mul (g h : Mat2 k) : Mat2 k :=
  ⟨g.a * h.a + g.b * h.c, g.a * h.b + g.b * h.d,
   g.c * h.a + g.d * h.c, g.c * h.b + g.d * h.d⟩

/-- Determinant `a d - b c`. -/
def Mat2.det (g : Mat2 k) : k :=
  g.a * g.d - g.b * g.c

/-- Trace `a + d`. -/
def Mat2.trace (g : Mat2 k) : k :=
  g.a + g.d

/-- Lie bracket `[X, Y] = X Y - Y X` on `gl₂(k)`. -/
def Mat2.bracket (X Y : Mat2 k) : Mat2 k :=
  let XY := X.mul Y
  let YX := Y.mul X
  ⟨XY.a - YX.a, XY.b - YX.b, XY.c - YX.c, XY.d - YX.d⟩

/-- The general linear group `GL₂(k)` with explicit determinant inverse. -/
structure GL2 (k : Type*) [CommRing k] where
  /-- Underlying `2 × 2` matrix. -/
  mat : Mat2 k
  /-- Inverse of `det mat`. -/
  detInv : k
  /-- Witness `det mat * detInv = 1`. -/
  det_mul_inv : mat.det * detInv = 1

/-- Identity element of `GL₂(k)`. -/
def GL2.one : GL2 k where
  mat := Mat2.one
  detInv := 1
  det_mul_inv := by unfold Mat2.one Mat2.det; ring

/-- Group multiplication on `GL₂(k)`. -/
def GL2.mul (g h : GL2 k) : GL2 k where
  mat := g.mat.mul h.mat
  detInv := h.detInv * g.detInv
  det_mul_inv := by
    have hdet : (g.mat.mul h.mat).det = g.mat.det * h.mat.det := by
      unfold Mat2.mul Mat2.det; ring
    rw [hdet]
    calc (g.mat.det * h.mat.det) * (h.detInv * g.detInv)
        = (g.mat.det * g.detInv) * (h.mat.det * h.detInv) := by ring
      _ = 1 * 1 := by rw [g.det_mul_inv, h.det_mul_inv]
      _ = 1 := by ring

/-- Group inverse on `GL₂(k)`. -/
def GL2.inv (g : GL2 k) : GL2 k where
  mat := ⟨g.detInv * g.mat.d, -(g.detInv * g.mat.b),
          -(g.detInv * g.mat.c), g.detInv * g.mat.a⟩
  detInv := g.mat.det
  det_mul_inv := by
    have hdet : (Mat2.mk (g.detInv * g.mat.d) (-(g.detInv * g.mat.b))
        (-(g.detInv * g.mat.c)) (g.detInv * g.mat.a)).det =
        g.detInv * g.detInv * g.mat.det := by
      unfold Mat2.det; ring
    rw [hdet]
    calc g.detInv * g.detInv * g.mat.det * g.mat.det
        = (g.mat.det * g.detInv) * (g.mat.det * g.detInv) := by ring
      _ = 1 * 1 := by rw [g.det_mul_inv]
      _ = 1 := by ring

end Matrices

section DrinfeldDouble

/-- Elements `h H + e E + h* H* + e* E*` of the Drinfeld double `Db_+ = b_+ ⊕ b_+*`. -/
structure DbPlus (k : Type*) where
  /-- Coefficient of `H ∈ b_+`. -/
  h : k
  /-- Coefficient of `E ∈ b_+`. -/
  e : k
  /-- Coefficient of `H* ∈ b_+*`. -/
  hStar : k
  /-- Coefficient of `E* ∈ b_+*`. -/
  eStar : k

variable {k : Type*} [CommRing k]

/-- Addition on `Db_+`. -/
def DbPlus.add (u v : DbPlus k) : DbPlus k :=
  ⟨u.h + v.h, u.e + v.e, u.hStar + v.hStar, u.eStar + v.eStar⟩

/-- Negation on `Db_+`. -/
def DbPlus.neg (u : DbPlus k) : DbPlus k :=
  ⟨-u.h, -u.e, -u.hStar, -u.eStar⟩

/-- Zero element of `Db_+`. -/
def DbPlus.zero : DbPlus k := ⟨0, 0, 0, 0⟩

/-- Lie bracket on the Drinfeld double `Db_+`. -/
def DbPlus.bracket (u v : DbPlus k) : DbPlus k :=
  ⟨u.e * v.eStar - u.eStar * v.e,
   2 * (u.h * v.e - u.e * v.h) + (u.hStar * v.e - u.e * v.hStar),
   2 * (u.e * v.eStar - u.eStar * v.e),
   -2 * (u.h * v.eStar - u.eStar * v.h) - (u.hStar * v.eStar - u.eStar * v.hStar)⟩

/-- Canonical symmetric nondegenerate Manin-triple pairing on `Db_+ = b_+ ⊕ b_+*`. -/
def DbPlus.pairing (u v : DbPlus k) : k :=
  u.h * v.hStar + u.hStar * v.h + u.e * v.eStar + u.eStar * v.e

/-- Basis-component cobracket `δ_D(u) ∈ Db_+ ⊗ Db_+` (indices `0=H, 1=E, 2=H*, 3=E*`). -/
def DbPlus.cobracket (u : DbPlus k) (i j : Fin 4) : k :=
  match i.1, j.1 with
  | 1, 0 => u.e
  | 0, 1 => -u.e
  | 3, 2 => 2 * u.eStar
  | 2, 3 => -(2 * u.eStar)
  | _, _ => 0

/-- Basis-component coordinate `i ∈ {0=H, 1=E, 2=H*, 3=E*}` of `u : DbPlus k`. -/
def DbPlus.coord (u : DbPlus k) (i : Fin 4) : k :=
  match i.1 with
  | 0 => u.h
  | 1 => u.e
  | 2 => u.hStar
  | _ => u.eStar

/-- Basis vector `e_i` of `Db_+` (`0=H, 1=E, 2=H*, 3=E*`). -/
def DbPlus.basis (i : Fin 4) : DbPlus k :=
  match i.1 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

/-- Adjoint action of `u ∈ Db_+` on a 2-tensor `T : Fin 4 → Fin 4 → k` in the basis `(H,E,H*,E*)`. -/
def DbPlus.adTensor (u : DbPlus k) (T : Fin 4 → Fin 4 → k) (i j : Fin 4) : k :=
  sum4 (fun p => T p j * (u.bracket (DbPlus.basis p)).coord i) +
  sum4 (fun q => T i q * (u.bracket (DbPlus.basis q)).coord j)

/-- Lie algebra homomorphism `Φ : Db_+ → gl₂(k)`,
    `h H + e E + h* H* + e* E* ↦ [[2h, 2e], [e*, -h*]]`. -/
def DbPlus.toMat2 (u : DbPlus k) : Mat2 k :=
  ⟨2 * u.h, 2 * u.e, u.eStar, -u.hStar⟩

/-- Inverse map `Φ⁻¹ : gl₂(k) → Db_+` given an inverse `twoInv` of `2` in `k`. -/
def DbPlus.ofMat2 (twoInv : k) (X : Mat2 k) : DbPlus k :=
  ⟨twoInv * X.a, twoInv * X.b, -X.d, X.c⟩

end DrinfeldDouble

section SklyaninPoisson

variable {k : Type*} [CommRing k]

/-- The Sklyanin quadratic Poisson bivector `Π(g)` on `GL₂(k)` in coordinates `(a, b, c, d)`
    corresponding to `r_skew = (e₁₂ ⊗ e₂₁ - e₂₁ ⊗ e₁₂) - (e₁₁ ⊗ e₂₂ - e₂₂ ⊗ e₁₁)`:
    `{a, b} = -2ab`, `{a, d} = -2bc`, `{b, c} = 2bc`, `{c, d} = -2cd`, `{a, c} = {b, d} = 0`. -/
def sklyaninPi (g : Mat2 k) (i j : Fin 4) : k :=
  match i.1, j.1 with
  | 0, 1 => -2 * g.a * g.b
  | 1, 0 => 2 * g.a * g.b
  | 0, 3 => -2 * g.b * g.c
  | 3, 0 => 2 * g.b * g.c
  | 1, 2 => 2 * g.b * g.c
  | 2, 1 => -2 * g.b * g.c
  | 2, 3 => -2 * g.c * g.d
  | 3, 2 => 2 * g.c * g.d
  | _, _ => 0

/-- Left Jacobian `∂(gh)_i / ∂g_p` of matrix multiplication `(g, h) ↦ g h`. -/
def mulJacL (h : Mat2 k) (i p : Fin 4) : k :=
  match i.1, p.1 with
  | 0, 0 => h.a
  | 0, 1 => h.c
  | 1, 0 => h.b
  | 1, 1 => h.d
  | 2, 2 => h.a
  | 2, 3 => h.c
  | 3, 2 => h.b
  | 3, 3 => h.d
  | _, _ => 0

/-- Right Jacobian `∂(gh)_i / ∂h_p` of matrix multiplication `(g, h) ↦ g h`. -/
def mulJacR (g : Mat2 k) (i p : Fin 4) : k :=
  match i.1, p.1 with
  | 0, 0 => g.a
  | 0, 2 => g.b
  | 1, 1 => g.a
  | 1, 3 => g.b
  | 2, 0 => g.c
  | 2, 2 => g.d
  | 3, 1 => g.c
  | 3, 3 => g.d
  | _, _ => 0

/-- A commutative ring `R` equipped with 4 coordinate elements `(x_a, x_b, x_c, x_d)` and
    4 commuting derivations `∂₀, ∂₁, ∂₂, ∂₃` satisfying `∂_i(x_j) = δ_{ij}`.
    This covers `k[a, b, c, d]`, `O(GL₂(k)) = k[a, b, c, d, det⁻¹]`, and `C∞(GL₂(ℝ))`. -/
structure CoordDiffAlg (R : Type*) [CommRing R] where
  /-- Coordinate functions `x_0 = a, x_1 = b, x_2 = c, x_3 = d`. -/
  coord : Fin 4 → R
  /-- Partial derivative operators `∂_i : R → R`. -/
  der : Fin 4 → R → R
  /-- Additivity of `∂_i`. -/
  der_add : ∀ i f g, der i (f + g) = der i f + der i g
  /-- Leibniz rule for `∂_i`. -/
  der_mul : ∀ i f g, der i (f * g) = der i f * g + f * der i g
  /-- Commutativity of mixed partials `∂_i ∂_j = ∂_j ∂_i`. -/
  der_comm : ∀ i j f, der i (der j f) = der j (der i f)
  /-- Action on coordinates: `∂_i(x_j) = δ_{ij}`. -/
  der_coord : ∀ i j, der i (coord j) = if i = j then 1 else 0

/-- The Sklyanin Poisson bracket `{f, h}` on any `CoordDiffAlg R`. -/
def sklyaninBracket {R : Type*} [CommRing R] (A : CoordDiffAlg R) (f h : R) : R :=
  (-2 * A.coord 0 * A.coord 1) * (A.der 0 f * A.der 1 h - A.der 1 f * A.der 0 h) +
  (-2 * A.coord 1 * A.coord 2) * (A.der 0 f * A.der 3 h - A.der 3 f * A.der 0 h) +
  (2 * A.coord 1 * A.coord 2) * (A.der 1 f * A.der 2 h - A.der 2 f * A.der 1 h) +
  (-2 * A.coord 2 * A.coord 3) * (A.der 2 f * A.der 3 h - A.der 3 f * A.der 2 h)

/-- Tangent linearization of `Π(I + ε X)` at `I` in direction `X ∈ gl₂(k)`:
    the coefficient of `ε¹` in `sklyaninPi (I + ε X) i j`. -/
def sklyaninLinAtId (X : Mat2 k) (i j : Fin 4) : k :=
  match i.1, j.1 with
  | 0, 1 => -2 * X.b
  | 1, 0 => 2 * X.b
  | 2, 3 => -2 * X.c
  | 3, 2 => 2 * X.c
  | _, _ => 0

/-- Pushforward of `DbPlus.cobracket u` along the tangent differential of `Φ : Db_+ → gl₂(k)`
    (`da = 2 H∨`, `db = 2 E∨`, `dc = (E*)∨`, `dd = -(H*)∨`). -/
def cobracketOnMat2 (u : DbPlus k) (i j : Fin 4) : k :=
  let scale : Fin 4 → k := fun t =>
    match t.1 with
    | 0 => 2
    | 1 => 2
    | 2 => 1
    | _ => -1
  let mapIdx : Fin 4 → Fin 4 := fun t =>
    match t.1 with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | _ => 2
  scale i * scale j * u.cobracket (mapIdx i) (mapIdx j)

end SklyaninPoisson

/--
**Main Theorem (`mo-488827`)**:
Over any commutative ring `k`:
1. **Drinfeld Double Lie Bialgebra `Db_+` and Isomorphism `Db_+ ≃ gl₂`**:
   - `DbPlus.bracket` is skew-symmetric and satisfies the Jacobi identity.
   - `DbPlus.pairing` is symmetric and `ad`-invariant.
   - `DbPlus.cobracket` satisfies the 1-cocycle identity `δ_D([u, v]) = ad_u(δ_D(v)) - ad_v(δ_D(u))`
     and restricts on `b_+` to `δ(H) = 0`, `δ(E) = E ⊗ H - H ⊗ E`.
   - `Φ = DbPlus.toMat2` is a Lie algebra homomorphism `Db_+ → gl₂(k)` satisfying
     `tr(Φ(u) Φ(v)) - tr(Φ(u)) tr(Φ(v)) = 2 * pairing u v`; whenever `2 * twoInv = 1`, `Φ` and
     `DbPlus.ofMat2 twoInv` are mutual inverses.
2. **Explicit Group Structure on `DB_+ = GL₂(k)`**:
   - `GL2.mul` is associative with two-sided identity `GL2.one` and two-sided inverse `GL2.inv`.
3. **Sklyanin Poisson Algebra on Any `CoordDiffAlg R`**:
   - `sklyaninBracket` is skew-symmetric, satisfies the Leibniz rule, and satisfies the Jacobi
     identity for all `f, g, h : R`.
4. **Poisson–Lie Multiplicativity**:
   - For all `g, h : Mat2 k` and `i, j : Fin 4`,
     `(dμ)_{(g,h)} (Π(g) ⊕ Π(h)) (dμ)^T = Π(g * h)`.
5. **Exact Infinitesimal Matching (`Lie(DB_+) = Db_+` as Lie Bialgebras)**:
   - For all `u : DbPlus k` and `i, j : Fin 4`, `sklyaninLinAtId (u.toMat2) i j = cobracketOnMat2 u i j`.
6. **Poisson–Lie Subgroups `B_+`, `B_-` and Unique Gauss Factorization**:
   - `B_+ = {c = 0, d = 1}` and `B_- = {a = 1, b = 0}` are closed under `GL2.mul` and `GL2.inv`,
     their defining ideals are Poisson ideals (`sklyaninPi` vanishes on `B_+` whenever `i ∈ {2,3}`
     or `j ∈ {2,3}`, and on `B_-` whenever `i ∈ {0,1}` or `j ∈ {0,1}`), and every `g : GL2 k`
     with `d * dInv = 1` admits a unique factorization `g = b_+ * b_-` with `b_+ ∈ B_+`, `b_- ∈ B_-`.
-/
theorem main :
    (∀ (k : Type*) [CommRing k],
      (∀ u v : DbPlus k, u.bracket v = (v.bracket u).neg) ∧
      (∀ u v w : DbPlus k,
        ((u.bracket (v.bracket w)).add (v.bracket (w.bracket u))).add
          (w.bracket (u.bracket v)) = DbPlus.zero) ∧
      (∀ u v w : DbPlus k,
        u.pairing v = v.pairing u ∧
        (u.bracket v).pairing w + v.pairing (u.bracket w) = 0) ∧
      (∀ (u v : DbPlus k) (i j : Fin 4),
        (u.bracket v).cobracket i j =
          DbPlus.adTensor u v.cobracket i j - DbPlus.adTensor v u.cobracket i j) ∧
      (∀ u v : DbPlus k,
        (u.bracket v).toMat2 = u.toMat2.bracket v.toMat2 ∧
        (u.toMat2.mul v.toMat2).trace - u.toMat2.trace * v.toMat2.trace =
          2 * u.pairing v) ∧
      (∀ twoInv : k, 2 * twoInv = 1 →
        (∀ u : DbPlus k, DbPlus.ofMat2 twoInv u.toMat2 = u) ∧
        (∀ X : Mat2 k, (DbPlus.ofMat2 twoInv X).toMat2 = X))) ∧
    (∀ (k : Type*) [CommRing k],
      (∀ g h l : GL2 k, (g.mul h).mul l = g.mul (h.mul l)) ∧
      (∀ g : GL2 k, GL2.one.mul g = g ∧ g.mul GL2.one = g) ∧
      (∀ g : GL2 k, g.inv.mul g = GL2.one ∧ g.mul g.inv = GL2.one)) ∧
    (∀ (R : Type*) [CommRing R] (A : CoordDiffAlg R) (f g h : R),
      sklyaninBracket A f h = -sklyaninBracket A h f ∧
      sklyaninBracket A f (g * h) =
        sklyaninBracket A f g * h + g * sklyaninBracket A f h ∧
      sklyaninBracket A f (sklyaninBracket A g h) +
        sklyaninBracket A g (sklyaninBracket A h f) +
        sklyaninBracket A h (sklyaninBracket A f g) = 0) ∧
    (∀ (k : Type*) [CommRing k] (g h : Mat2 k) (i j : Fin 4),
      sum4 (fun p => sum4 (fun q =>
        mulJacL h i p * mulJacL h j q * sklyaninPi g p q +
        mulJacR g i p * mulJacR g j q * sklyaninPi h p q)) =
      sklyaninPi (g.mul h) i j) ∧
    (∀ (k : Type*) [CommRing k] (u : DbPlus k) (i j : Fin 4),
      sklyaninLinAtId u.toMat2 i j = cobracketOnMat2 u i j) ∧
    (∀ (k : Type*) [CommRing k],
      (∀ g h : GL2 k, g.mat.c = 0 → g.mat.d = 1 → h.mat.c = 0 → h.mat.d = 1 →
        (g.mul h).mat.c = 0 ∧ (g.mul h).mat.d = 1 ∧
        g.inv.mat.c = 0 ∧ g.inv.mat.d = 1) ∧
      (∀ g h : GL2 k, g.mat.a = 1 → g.mat.b = 0 → h.mat.a = 1 → h.mat.b = 0 →
        (g.mul h).mat.a = 1 ∧ (g.mul h).mat.b = 0 ∧
        g.inv.mat.a = 1 ∧ g.inv.mat.b = 0) ∧
      (∀ (g : Mat2 k) (i j : Fin 4),
        (g.c = 0 → g.d = 1 → (i.1 ≥ 2 ∨ j.1 ≥ 2) → sklyaninPi g i j = 0) ∧
        (g.a = 1 → g.b = 0 → (i.1 ≤ 1 ∨ j.1 ≤ 1) → sklyaninPi g i j = 0)) ∧
      (∀ (g : GL2 k) (dInv : k), g.mat.d * dInv = 1 →
        ∃ bPlus bMinus : GL2 k,
          bPlus.mat.c = 0 ∧ bPlus.mat.d = 1 ∧
          bMinus.mat.a = 1 ∧ bMinus.mat.b = 0 ∧
          bPlus.mul bMinus = g ∧
          ∀ bPlus' bMinus' : GL2 k,
            bPlus'.mat.c = 0 → bPlus'.mat.d = 1 →
            bMinus'.mat.a = 1 → bMinus'.mat.b = 0 →
            bPlus'.mul bMinus' = g →
            bPlus' = bPlus ∧ bMinus' = bMinus)) := by
  sorry

end OMA.S_mo_488827
