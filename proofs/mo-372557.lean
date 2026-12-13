import OMAStatements.S_mo_372557
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Proof for MathOverflow #372557: Classification of Color Involutions on Graded Matrix Algebras

We prove all four parts of `OMA.S_mo_372557.main`:
1. Necessity of skew-symmetry of `ε` on all composable degree pairs.
2. Complete classification of color involutions on elementary `G`-graded matrix algebras
   `(M_n(k), gr, ε)` via an explicit grading-preserving twist `Ψ`, an elementary proof of the
   Skolem–Noether theorem for `M_n(k)`, homogeneity of degree `d`, and the `(ε, d, λ)`-symmetry
   equation `Bᵀ = λ • (B * C)` with `λ^2 = 1`.
3. Exact uniqueness of `B ∈ GL_n(k)` up to a nonzero scalar `c ∈ kˣ`.
4. Exact classification up to graded isomorphism via graded congruence up to a nonzero scalar.
-/

namespace OMA.S_mo_372557

open Matrix

section BicharacterLemmas

variable {G k : Type} [AddCommGroup G] [Field k]

private lemma bichar_zero_left (ε : Bicharacter G k) (h : G) : ε.toFun 0 h = 1 := by
  have h1 : ε.toFun (0 + 0) h = ε.toFun 0 h * ε.toFun 0 h := ε.map_add_left 0 0 h
  rw [zero_add] at h1
  exact mul_left_cancel (a := ε.toFun 0 h) (by simpa using h1.symm)

private lemma bichar_zero_right (ε : Bicharacter G k) (g : G) : ε.toFun g 0 = 1 := by
  have h1 : ε.toFun g (0 + 0) = ε.toFun g 0 * ε.toFun g 0 := ε.map_add_right g 0 0
  rw [zero_add] at h1
  exact mul_left_cancel (a := ε.toFun g 0) (by simpa using h1.symm)

private lemma bichar_neg_left (ε : Bicharacter G k) (g h : G) :
    ε.toFun (-g) h = (ε.toFun g h)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ε.map_add_left, neg_add_cancel, bichar_zero_left]

private lemma bichar_neg_right (ε : Bicharacter G k) (g h : G) :
    ε.toFun g (-h) = (ε.toFun g h)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ε.map_add_right, neg_add_cancel, bichar_zero_right]

private lemma bichar_sub_left (ε : Bicharacter G k) (g₁ g₂ h : G) :
    ε.toFun (g₁ - g₂) h = ε.toFun g₁ h * (ε.toFun g₂ h)⁻¹ := by
  rw [sub_eq_add_neg, ε.map_add_left, bichar_neg_left]

private lemma bichar_sub_right (ε : Bicharacter G k) (g h₁ h₂ : G) :
    ε.toFun g (h₁ - h₂) = ε.toFun g h₁ * (ε.toFun g h₂)⁻¹ := by
  rw [sub_eq_add_neg, ε.map_add_right, bichar_neg_right]

private lemma skew_diag_sq (ε : Bicharacter G k) (hskew : ε.IsSkewSymmetric) (g : G) :
    ε.toFun g g * ε.toFun g g = 1 :=
  hskew g g

private lemma skew_diag_inv (ε : Bicharacter G k) (hskew : ε.IsSkewSymmetric) (g : G) :
    (ε.toFun g g)⁻¹ = ε.toFun g g :=
  inv_eq_of_mul_eq_one_right (hskew g g)

private lemma skew_swap (ε : Bicharacter G k) (hskew : ε.IsSkewSymmetric) (g h : G) :
    ε.toFun h g = (ε.toFun g h)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hskew g h)

/-- Key cocycle identity: `σ(i, j) * σ(j, l) = ε(gr i - gr j, gr j - gr l) * σ(i, l)`. -/
private lemma twistCoeff_cocycle {n : ℕ} (gr : Fin n → G) (ε : Bicharacter G k)
    (hskew : ε.IsSkewSymmetric) (i j l : Fin n) :
    twistCoeff gr ε i j * twistCoeff gr ε j l =
      ε.toFun (gr i - gr j) (gr j - gr l) * twistCoeff gr ε i l := by
  simp only [twistCoeff, bichar_sub_left, bichar_sub_right, mul_inv]
  rw [skew_diag_inv ε hskew (gr j)]
  have h1 : (ε.toFun (gr j) (gr l))⁻¹⁻¹ = ε.toFun (gr j) (gr l) := inv_inv _
  rw [h1]
  calc ε.toFun (gr i) (gr j) * ε.toFun (gr j) (gr j) *
        (ε.toFun (gr j) (gr l) * ε.toFun (gr l) (gr l))
      = (ε.toFun (gr i) (gr l) * (ε.toFun (gr i) (gr l))⁻¹) *
        (ε.toFun (gr i) (gr j) * ε.toFun (gr j) (gr j) *
          (ε.toFun (gr j) (gr l) * ε.toFun (gr l) (gr l))) := by
        rw [mul_inv_cancel, one_mul]
    _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Key separation identity: whenever `gr p + gr j = d` and `gr i + gr q = d`,
`σ(i, j) * σ(p, q) = c(i) * c(j)⁻¹` where `c(r) = ε(gr r, d) * ε(gr r, gr r)`. -/
private lemma twistCoeff_sep {n : ℕ} (gr : Fin n → G) (ε : Bicharacter G k)
    (hskew : ε.IsSkewSymmetric) (d : G) (i j p q : Fin n)
    (hpj : gr p + gr j = d) (hiq : gr i + gr q = d) :
    twistCoeff gr ε i j * twistCoeff gr ε p q =
      (ε.toFun (gr i) d * ε.toFun (gr i) (gr i)) *
        (ε.toFun (gr j) d * ε.toFun (gr j) (gr j))⁻¹ := by
  have hp : gr p = d - gr j := eq_sub_of_add_eq hpj
  have hq : gr q = d - gr i := eq_sub_of_add_eq (add_comm (gr q) (gr i) ▸ hiq)
  simp only [twistCoeff, hp, hq, bichar_sub_left, bichar_sub_right, mul_inv]
  have hdd : ε.toFun d d * ε.toFun d d = 1 := hskew d d
  have hdi : ε.toFun d (gr i) = (ε.toFun (gr i) d)⁻¹ := skew_swap ε hskew (gr i) d
  have hjd : ε.toFun (gr j) d = (ε.toFun d (gr j))⁻¹ := skew_swap ε hskew d (gr j)
  have hji : ε.toFun (gr j) (gr i) = (ε.toFun (gr i) (gr j))⁻¹ := skew_swap ε hskew (gr i) (gr j)
  have hjj : (ε.toFun (gr j) (gr j))⁻¹ = ε.toFun (gr j) (gr j) := skew_diag_inv ε hskew (gr j)
  have hii : (ε.toFun (gr i) (gr i))⁻¹ = ε.toFun (gr i) (gr i) := skew_diag_inv ε hskew (gr i)
  have hinv_inv : ∀ u : kˣ, u⁻¹⁻¹ = u := inv_inv
  rw [hdi, hji, hinv_inv, hinv_inv, hinv_inv, hjj]
  calc _ = (ε.toFun d d * ε.toFun d d) *
        (ε.toFun (gr i) (gr j) * (ε.toFun (gr i) (gr j))⁻¹) *
        (ε.toFun (gr i) d * (ε.toFun (gr i) d)⁻¹) *
        (ε.toFun (gr i) d * ε.toFun (gr i) (gr i) *
          ((ε.toFun (gr j) d)⁻¹ * ε.toFun (gr j) (gr j))) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = 1 * 1 * 1 *
        (ε.toFun (gr i) d * ε.toFun (gr i) (gr i) *
          ((ε.toFun (gr j) d)⁻¹ * ε.toFun (gr j) (gr j))) := by
        rw [hdd, mul_inv_cancel, mul_inv_cancel]
    _ = _ := by simp only [one_mul]

/-- Symmetry compatibility: when `gr i + gr j = d`, `c(i) * c(j) = 1`. -/
private lemma diagWeight_mul_eq_one {n : ℕ} (gr : Fin n → G) (ε : Bicharacter G k)
    (hskew : ε.IsSkewSymmetric) (d : G) (i j : Fin n) (hij : gr i + gr j = d) :
    (ε.toFun (gr i) d * ε.toFun (gr i) (gr i)) *
      (ε.toFun (gr j) d * ε.toFun (gr j) (gr j)) = 1 := by
  have h1 : ε.toFun (gr i) d * ε.toFun (gr j) d = ε.toFun d d := by
    rw [← ε.map_add_left, hij]
  have h2 : ε.toFun d d =
      ε.toFun (gr i) (gr i) * ε.toFun (gr i) (gr j) *
        (ε.toFun (gr j) (gr i) * ε.toFun (gr j) (gr j)) := by
    conv_lhs => rw [← hij]
    rw [ε.map_add_left, ε.map_add_right, ε.map_add_right]
  calc (ε.toFun (gr i) d * ε.toFun (gr i) (gr i)) *
        (ε.toFun (gr j) d * ε.toFun (gr j) (gr j))
      = (ε.toFun (gr i) d * ε.toFun (gr j) d) *
          (ε.toFun (gr i) (gr i) * ε.toFun (gr j) (gr j)) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = (ε.toFun (gr i) (gr i) * ε.toFun (gr i) (gr i)) *
          (ε.toFun (gr j) (gr j) * ε.toFun (gr j) (gr j)) *
          (ε.toFun (gr i) (gr j) * ε.toFun (gr j) (gr i)) := by
        rw [h1, h2]
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = 1 := by
        rw [hskew (gr i) (gr i), hskew (gr j) (gr j), hskew (gr i) (gr j), one_mul, one_mul]

end BicharacterLemmas

section MatrixUnitsAndSkolemNoether

variable {k : Type} [Field k] {n : ℕ}

/-- Explicit matrix unit `E_{i, j}` with `1` at `(i, j)` and `0` elsewhere. -/
private def matUnit (i j : Fin n) : Matrix (Fin n) (Fin n) k :=
  fun r s => if r = i ∧ s = j then 1 else 0

@[simp]
private lemma matUnit_apply (i j r s : Fin n) :
    (matUnit (k := k) i j) r s = if r = i ∧ s = j then 1 else 0 := rfl

private lemma matUnit_ne_zero (i j : Fin n) : (matUnit (k := k) i j) ≠ 0 := by
  intro h
  have := congrFun (congrFun h i) j
  simp [matUnit] at this

private lemma matUnit_mul_matUnit (i j r s : Fin n) :
    matUnit (k := k) i j * matUnit (k := k) r s = if j = r then matUnit i s else 0 := by
  ext p q
  rw [Matrix.mul_apply]
  by_cases hjr : j = r
  · subst hjr
    rw [if_pos rfl, Finset.sum_eq_single j]
    · by_cases hp : p = i <;> by_cases hq : q = s <;> simp [matUnit, hp, hq]
    · intro t _ htj
      simp [matUnit, htj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [if_neg hjr]
    simp only [Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases htj : t = j
    · subst htj; simp [matUnit, hjr]
    · simp [matUnit, htj]

private lemma matUnit_transpose (i j : Fin n) :
    (matUnit (k := k) i j)ᵀ = matUnit j i := by
  ext p q
  by_cases hp : p = j <;> by_cases hq : q = i <;> simp [matUnit, hp, hq]

private lemma mul_matUnit_mul (A B : Matrix (Fin n) (Fin n) k) (i j p q : Fin n) :
    (A * matUnit (k := k) i j * B) p q = A p i * B j q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [matUnit]
    · intro t _ hti; simp [matUnit, hti]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro t _ htj
    have h0 : (A * matUnit (k := k) i j) p t = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro r _
      simp [matUnit, htj]
    rw [h0, zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma eq_sum_matUnit (X : Matrix (Fin n) (Fin n) k) :
    X = ∑ i : Fin n, ∑ j : Fin n, X i j • matUnit i j := by
  ext p q
  rw [Matrix.sum_apply, Finset.sum_eq_single p]
  · rw [Matrix.sum_apply, Finset.sum_eq_single q]
    · simp [matUnit]
    · intro j _ hjq; simp [matUnit, hjq.symm]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · intro i _ hip
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    simp [matUnit, hip.symm]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma linearMap_eq_of_matUnit
    (f g : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k)
    (h : ∀ i j : Fin n, f (matUnit i j) = g (matUnit i j)) : f = g := by
  apply LinearMap.ext
  intro X
  conv_lhs => rw [eq_sum_matUnit X]
  conv_rhs => rw [eq_sum_matUnit X]
  simp only [map_sum, map_smul, h]

/-- Center of `M_n(k)`: a matrix commuting with all matrices is a scalar multiple of `1`. -/
private lemma eq_smul_one_of_commute [NeZero n] (M : Matrix (Fin n) (Fin n) k)
    (hcomm : ∀ X : Matrix (Fin n) (Fin n) k, M * X = X * M) :
    ∃ c : k, M = c • (1 : Matrix (Fin n) (Fin n) k) := by
  let i0 : Fin n := 0
  refine ⟨M i0 i0, ?_⟩
  ext p q
  by_cases hpq : p = q
  · subst hpq
    have h := congrFun (congrFun (hcomm (matUnit p i0)) p) i0
    have hlhs : (M * matUnit (k := k) p i0) p i0 = M p p := by
      rw [Matrix.mul_apply, Finset.sum_eq_single p]
      · simp [matUnit]
      · intro t _ htp; simp [matUnit, htp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have hrhs : (matUnit (k := k) p i0 * M) p i0 = M i0 i0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i0]
      · simp [matUnit]
      · intro t _ hti; simp [matUnit, hti]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    rw [hlhs, hrhs] at h
    simpa [Matrix.one_apply] using h
  · have h := congrFun (congrFun (hcomm (matUnit q q)) p) q
    have hlhs : (M * matUnit (k := k) q q) p q = M p q := by
      rw [Matrix.mul_apply, Finset.sum_eq_single q]
      · simp [matUnit]
      · intro t _ htq; simp [matUnit, htq]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    have hrhs : (matUnit (k := k) q q * M) p q = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      simp [matUnit, hpq]
    rw [hlhs, hrhs] at h
    simpa [Matrix.one_apply, hpq] using h

/-- An injective `mulVec` on `Fin n → k` implies the matrix is a unit in `Matrix (Fin n) (Fin n) k`. -/
private lemma isUnit_of_mulVec_injective (B : Matrix (Fin n) (Fin n) k)
    (hinj : Function.Injective B.mulVec) : IsUnit B := by
  let L : (Fin n → k) →ₗ[k] (Fin n → k) :=
    { toFun := B.mulVec
      map_add' := B.mulVec_add
      map_smul' := B.mulVec_smul }
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  let e : (Fin n → k) ≃ₗ[k] (Fin n → k) := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  let Binv : Matrix (Fin n) (Fin n) k := fun i j => e.symm (Pi.single j 1) i
  have hmulR : B * Binv = 1 := by
    ext i j
    have hcol : B.mulVec (fun r => Binv r j) = Pi.single j 1 := by
      change L (e.symm (Pi.single j 1)) = Pi.single j 1
      exact e.apply_symm_apply _
    have hi := congrFun hcol i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
  have hmulL : Binv * B = 1 := by
    ext i j
    have hvec : ∀ v : Fin n → k, Binv.mulVec v = e.symm v := by
      intro v
      have hv : v = ∑ r : Fin n, v r • Pi.single r (1 : k) := by
        funext s
        rw [Finset.sum_apply, Finset.sum_eq_single s]
        · simp [Pi.single_apply]
        · intro r _ hrs; simp [Pi.single_apply, hrs.symm]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      conv_rhs => rw [hv, map_sum]
      funext s
      rw [Finset.sum_apply]
      simp only [Matrix.mulVec, dotProduct, map_smul, Pi.smul_apply, smul_eq_mul, Binv, mul_comm]
    have hcol : Binv.mulVec (B.mulVec (Pi.single j 1)) = Pi.single j 1 := by
      rw [hvec]
      exact e.symm_apply_apply _
    have hcol' : (Binv * B).mulVec (Pi.single j 1) = Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec]
      exact hcol
    have hi := congrFun hcol' i
    have hsingle : (Binv * B).mulVec (Pi.single j 1) i = (Binv * B) i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hsingle] at hi
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hi
  exact ⟨⟨B, Binv, hmulR, hmulL⟩, rfl⟩

/-- Elementary Skolem–Noether theorem for `M_n(k)`: every bijective `k`-linear algebra
anti-automorphism `φ` of `M_n(k)` has the form `φ(X) = B⁻¹ * Xᵀ * B` for some `B ∈ GL_n(k)`. -/
private lemma skolem_noether_anti_aut [NeZero n]
    (φ : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k)
    (hinj : Function.Injective φ)
    (hanti : ∀ X Y, φ (X * Y) = φ Y * φ X) :
    ∃ B : (Matrix (Fin n) (Fin n) k)ˣ, ∀ X, φ X = (B⁻¹).val * Xᵀ * B.val := by
  -- Define the algebra automorphism `α(X) = (φ X)ᵀ`.
  let α : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k :=
    { toFun := fun X => (φ X)ᵀ
      map_add' := fun X Y => by simp [Matrix.transpose_add]
      map_smul' := fun c X => by simp [Matrix.transpose_smul] }
  have hα_mul : ∀ X Y, α (X * Y) = α X * α Y := fun X Y => by
    change (φ (X * Y))ᵀ = (φ X)ᵀ * (φ Y)ᵀ
    rw [hanti, Matrix.transpose_mul]
  have hα_inj : Function.Injective α := fun X Y h =>
    hinj (Matrix.transpose_injective h)
  let i0 : Fin n := 0
  have hE00_ne : α (matUnit i0 i0) ≠ 0 := fun h =>
    matUnit_ne_zero i0 i0 (hα_inj (by simpa using h))
  have hex_col : ∃ j1 : Fin n, α (matUnit i0 i0) *ᵥ Pi.single j1 1 ≠ 0 := by
    by_contra hnone
    apply hE00_ne
    ext p q
    have hq : α (matUnit i0 i0) *ᵥ Pi.single q 1 = 0 := by
      by_contra hne; exact hnone ⟨q, hne⟩
    have hp := congrFun hq p
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hp
  rcases hex_col with ⟨j1, hj1⟩
  let w0 : Fin n → k := (α (matUnit i0 i0)).mulVec (Pi.single j1 1)
  -- Build matrix C with j-th column `α(E_{j, 0}) *ᵥ w0`.
  let C : Matrix (Fin n) (Fin n) k := fun p j => ((α (matUnit j i0)).mulVec w0) p
  have hC_intertwine : ∀ X : Matrix (Fin n) (Fin n) k, α X * C = C * X := by
    intro X
    conv_lhs => rw [eq_sum_matUnit X]
    conv_rhs => rw [eq_sum_matUnit X]
    simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1
    ext p j
    have hlhs : (α (matUnit r s) * C) p j = ((α (matUnit r s) * α (matUnit j i0)).mulVec w0) p := by
      rw [← Matrix.mulVec_mulVec]
      rfl
    rw [hlhs, ← hα_mul, matUnit_mul_matUnit]
    by_cases hsj : s = j
    · subst hsj
      rw [if_pos rfl]
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp [matUnit, C]
      · intro t _ htr; simp [matUnit, htr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · rw [if_neg hsj, map_zero, Matrix.zero_mulVec, Pi.zero_apply]
      rw [Matrix.mul_apply]
      symm
      apply Finset.sum_eq_zero
      intro t _
      simp [matUnit, Ne.symm hsj]
  -- Prove C is invertible by showing C.mulVec is injective.
  have hC_inj : Function.Injective C.mulVec := by
    intro u₁ u₂ hu
    have hdiff : C.mulVec (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
    by_contra hne
    have hu0 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
    have hex_r : ∃ r : Fin n, (u₁ - u₂) r ≠ 0 := by
      by_contra hall
      apply hu0
      funext r
      by_contra hr; exact hall ⟨r, hr⟩
    rcases hex_r with ⟨r, hr⟩
    let Y : Matrix (Fin n) (Fin n) k := fun p q => if q = i0 then (u₁ - u₂) p else 0
    have hCY : C * Y = 0 := by
      ext p q
      by_cases hq : q = i0
      · subst hq
        have hp := congrFun hdiff p
        rw [Matrix.mul_apply]
        simpa [Matrix.mulVec, dotProduct, Y] using hp
      · rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro t _; simp [Y, hq]
    have hE00_eq : matUnit (k := k) i0 i0 =
        ((u₁ - u₂) r)⁻¹ • (matUnit i0 r * Y * matUnit i0 i0) := by
      ext p q
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single i0]
      · have h1 : (matUnit (k := k) i0 r * Y) p i0 = if p = i0 then (u₁ - u₂) r else 0 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single r]
          · by_cases hp : p = i0 <;> simp [matUnit, Y, hp]
          · intro t _ htr; simp [matUnit, htr]
          · intro hr'; exact absurd (Finset.mem_univ r) hr'
        rw [h1]
        by_cases hp : p = i0 <;> by_cases hq : q = i0 <;> simp [matUnit, hp, hq, inv_mul_cancel₀ (show u₁ r - u₂ r ≠ 0 from hr)]
      · intro t _ hti; simp [matUnit, hti]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    have hCE00 : α (matUnit i0 i0) * C = 0 := by
      rw [hE00_eq, map_smul, hα_mul, hα_mul, Matrix.smul_mul]
      have h1 : α Y * C = 0 := by rw [hC_intertwine Y, hCY]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hC_intertwine (matUnit i0 i0),
        ← Matrix.mul_assoc (α Y), h1, Matrix.zero_mul, Matrix.mul_zero, smul_zero]
    have hcol0 : (α (matUnit i0 i0) * C).mulVec (Pi.single i0 1) = w0 := by
      ext p
      have h1 : (α (matUnit i0 i0) * C).mulVec (Pi.single i0 1) p =
          ((α (matUnit i0 i0) * α (matUnit i0 i0)).mulVec w0) p := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hC0 : C.mulVec (Pi.single i0 1) = (α (matUnit i0 i0)).mulVec w0 := by
          funext q
          simp [Matrix.mulVec, dotProduct, Pi.single_apply, C]
        rw [hC0]
      rw [h1, ← hα_mul, matUnit_mul_matUnit, if_pos rfl]
      change ((α (matUnit i0 i0)).mulVec ((α (matUnit i0 i0)).mulVec (Pi.single j1 1))) p = w0 p
      rw [Matrix.mulVec_mulVec, ← hα_mul, matUnit_mul_matUnit, if_pos rfl]
    rw [hCE00, Matrix.zero_mulVec] at hcol0
    exact hj1 hcol0.symm
  rcases isUnit_of_mulVec_injective C hC_inj with ⟨Cu, hCu⟩
  -- Now α(X) = C * X * C⁻¹, so φ(X) = (α X)ᵀ = (C⁻¹)ᵀ * Xᵀ * Cᵀ = B⁻¹ * Xᵀ * B for B = Cᵀ.
  let B : (Matrix (Fin n) (Fin n) k)ˣ :=
    { val := Cu.valᵀ
      inv := (Cu⁻¹).valᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one] }
  refine ⟨B, fun X => ?_⟩
  have hαX : α X = Cu.val * X * (Cu⁻¹).val := by
    calc α X = α X * (Cu.val * (Cu⁻¹).val) := by rw [Units.mul_inv, Matrix.mul_one]
      _ = (α X * Cu.val) * (Cu⁻¹).val := (Matrix.mul_assoc _ _ _).symm
      _ = (Cu.val * X) * (Cu⁻¹).val := by rw [hCu, hC_intertwine X]
      _ = Cu.val * X * (Cu⁻¹).val := rfl
  have hφX : φ X = (α X)ᵀ := (Matrix.transpose_transpose (φ X)).symm
  rw [hφX, hαX, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rfl

end MatrixUnitsAndSkolemNoether

section MainParts

variable {G k : Type} [AddCommGroup G] [Field k] {n : ℕ}

private lemma matUnit_isHomogeneous (gr : Fin n → G) (i j : Fin n) :
    IsHomogeneous gr (gr i - gr j) (matUnit (k := k) i j) := by
  intro p q hpq
  by_cases h : p = i ∧ q = j
  · rcases h with ⟨rfl, rfl⟩; rfl
  · exfalso; exact hpq (by simp [matUnit, h])

/-- Part 1: Necessity of skew-symmetry on all composable degree pairs. -/
private lemma part1_skew_necessary [NeZero n] (gr : Fin n → G) (ε : Bicharacter G k)
    (τ : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k)
    (hτ : IsColorInvolution gr ε τ) (i j l : Fin n) :
    ε.toFun (gr i - gr j) (gr j - gr l) * ε.toFun (gr j - gr l) (gr i - gr j) = 1 := by
  let X : Matrix (Fin n) (Fin n) k := matUnit i j
  let Y : Matrix (Fin n) (Fin n) k := matUnit j l
  have hX : IsHomogeneous gr (gr i - gr j) X := matUnit_isHomogeneous gr i j
  have hY : IsHomogeneous gr (gr j - gr l) Y := matUnit_isHomogeneous gr j l
  have hτX : IsHomogeneous gr (gr i - gr j) (τ X) := hτ.2.1 _ _ hX
  have hτY : IsHomogeneous gr (gr j - gr l) (τ Y) := hτ.2.1 _ _ hY
  have hXY : X * Y = matUnit i l := by simp [X, Y, matUnit_mul_matUnit]
  have h1 : τ (τ (X * Y)) =
      ((ε.toFun (gr i - gr j) (gr j - gr l) * ε.toFun (gr j - gr l) (gr i - gr j) : kˣ) : k) •
        (X * Y) := by
    rw [hτ.2.2 _ _ X Y hX hY, map_smul, hτ.2.2 _ _ (τ Y) (τ X) hτY hτX,
      hτ.1 X, hτ.1 Y, smul_smul]
    rfl
  rw [hτ.1 (X * Y), hXY] at h1
  have hcoef : ((ε.toFun (gr i - gr j) (gr j - gr l) *
      ε.toFun (gr j - gr l) (gr i - gr j) : kˣ) : k) = 1 := by
    have := congrFun (congrFun h1 i) l
    simpa [matUnit] using this.symm
  exact Units.ext hcoef

/-- Forward twist linear map `Ψ(X)_{ij} = σ(i, j) * X_{ij}`. -/
private def fwdTwist (gr : Fin n → G) (ε : Bicharacter G k) :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun X i j := (twistCoeff gr ε i j : k) * X i j
  map_add' X Y := by
    ext i j
    change (twistCoeff gr ε i j : k) * (X i j + Y i j) =
      (twistCoeff gr ε i j : k) * X i j + (twistCoeff gr ε i j : k) * Y i j
    exact mul_add _ _ _
  map_smul' c X := by
    ext i j
    change (twistCoeff gr ε i j : k) * (c * X i j) = c * ((twistCoeff gr ε i j : k) * X i j)
    exact mul_left_comm _ _ _

@[simp]
private lemma fwdTwist_apply (gr : Fin n → G) (ε : Bicharacter G k)
    (X : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    fwdTwist gr ε X i j = (twistCoeff gr ε i j : k) * X i j := rfl

@[simp]
private lemma invTwist_apply (gr : Fin n → G) (ε : Bicharacter G k)
    (X : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    invTwist gr ε X i j = (((twistCoeff gr ε i j)⁻¹ : kˣ) : k) * X i j := rfl

@[simp]
private lemma matrixColorMap_apply (gr : Fin n → G) (ε : Bicharacter G k)
    (B : (Matrix (Fin n) (Fin n) k)ˣ) (X : Matrix (Fin n) (Fin n) k) :
    matrixColorMap gr ε B X = (B⁻¹).val * (invTwist gr ε X)ᵀ * B.val := rfl

private lemma fwdTwist_invTwist (gr : Fin n → G) (ε : Bicharacter G k)
    (X : Matrix (Fin n) (Fin n) k) :
    fwdTwist gr ε (invTwist gr ε X) = X := by
  ext i j
  rw [fwdTwist_apply, invTwist_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private lemma invTwist_fwdTwist (gr : Fin n → G) (ε : Bicharacter G k)
    (X : Matrix (Fin n) (Fin n) k) :
    invTwist gr ε (fwdTwist gr ε X) = X := by
  ext i j
  rw [invTwist_apply, fwdTwist_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private lemma invTwist_matUnit (gr : Fin n → G) (ε : Bicharacter G k) (i j : Fin n) :
    invTwist gr ε (matUnit (k := k) i j) =
      (((twistCoeff gr ε i j)⁻¹ : kˣ) : k) • matUnit i j := by
  ext p q
  rw [invTwist_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : p = i ∧ q = j
  · rcases h with ⟨rfl, rfl⟩; simp [matUnit]
  · simp [matUnit, h]

private lemma fwdTwist_matUnit (gr : Fin n → G) (ε : Bicharacter G k) (i j : Fin n) :
    fwdTwist gr ε (matUnit (k := k) i j) = (twistCoeff gr ε i j : k) • matUnit i j := by
  ext p q
  rw [fwdTwist_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : p = i ∧ q = j
  · rcases h with ⟨rfl, rfl⟩; simp [matUnit]
  · simp [matUnit, h]

private lemma fwdTwist_isHomogeneous (gr : Fin n → G) (ε : Bicharacter G k) (h : G)
    (X : Matrix (Fin n) (Fin n) k) (hX : IsHomogeneous gr h X) :
    IsHomogeneous gr h (fwdTwist gr ε X) := by
  intro i j hij
  exact hX i j fun h0 => hij (by rw [fwdTwist_apply, h0, mul_zero])

/-- Key multiplicative identity for `fwdTwist`:
`fwdTwist (X * Y) = ε(h, g) • (fwdTwist X * fwdTwist Y)` for homogeneous `X, Y`. -/
private lemma fwdTwist_mul_hom (gr : Fin n → G) (ε : Bicharacter G k) (hskew : ε.IsSkewSymmetric)
    (g h : G) (X Y : Matrix (Fin n) (Fin n) k)
    (hX : IsHomogeneous gr g X) (hY : IsHomogeneous gr h Y) :
    fwdTwist gr ε (X * Y) = (ε.toFun h g : k) • (fwdTwist gr ε X * fwdTwist gr ε Y) := by
  ext i l
  simp only [fwdTwist_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hXij : X i j = 0
  · simp [hXij]
  · by_cases hYjl : Y j l = 0
    · simp [hYjl]
    · have hg : gr i - gr j = g := hX i j hXij
      have hh : gr j - gr l = h := hY j l hYjl
      have hcoc := congrArg Units.val (twistCoeff_cocycle gr ε hskew i j l)
      rw [hg, hh] at hcoc
      have hswap : (ε.toFun h g : k) * (ε.toFun g h : k) = 1 := by
        have := congrArg Units.val (hskew h g)
        simpa using this
      calc (twistCoeff gr ε i l : k) * (X i j * Y j l)
          = ((ε.toFun h g : k) * (ε.toFun g h : k)) *
              (twistCoeff gr ε i l : k) * (X i j * Y j l) := by rw [hswap, one_mul]
        _ = (ε.toFun h g : k) * ((ε.toFun g h : k) * (twistCoeff gr ε i l : k)) *
              (X i j * Y j l) := by ring
        _ = (ε.toFun h g : k) * ((twistCoeff gr ε i j : k) * (twistCoeff gr ε j l : k)) *
              (X i j * Y j l) := by rw [← Units.val_mul, ← hcoc, Units.val_mul]
        _ = (ε.toFun h g : k) * (((twistCoeff gr ε i j : k) * X i j) *
              ((twistCoeff gr ε j l : k) * Y j l)) := by ring

/-- Key multiplicative identity for `invTwist`:
`invTwist (X * Y) = ε(g, h) • (invTwist X * invTwist Y)` for homogeneous `X, Y`. -/
private lemma invTwist_mul_hom (gr : Fin n → G) (ε : Bicharacter G k) (hskew : ε.IsSkewSymmetric)
    (g h : G) (X Y : Matrix (Fin n) (Fin n) k)
    (hX : IsHomogeneous gr g X) (hY : IsHomogeneous gr h Y) :
    invTwist gr ε (X * Y) = (ε.toFun g h : k) • (invTwist gr ε X * invTwist gr ε Y) := by
  ext i l
  simp only [invTwist_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hXij : X i j = 0
  · simp [hXij]
  · by_cases hYjl : Y j l = 0
    · simp [hYjl]
    · have hg : gr i - gr j = g := hX i j hXij
      have hh : gr j - gr l = h := hY j l hYjl
      have hcoc := twistCoeff_cocycle gr ε hskew i j l
      rw [hg, hh] at hcoc
      have hcoc_inv : (twistCoeff gr ε i l)⁻¹ =
          ε.toFun g h * ((twistCoeff gr ε i j)⁻¹ * (twistCoeff gr ε j l)⁻¹) := by
        have h1 : (twistCoeff gr ε i l)⁻¹ * (twistCoeff gr ε i j * twistCoeff gr ε j l) =
            ε.toFun g h := by
          rw [hcoc, mul_left_comm, inv_mul_cancel, mul_one]
        calc (twistCoeff gr ε i l)⁻¹
            = ((twistCoeff gr ε i l)⁻¹ * (twistCoeff gr ε i j * twistCoeff gr ε j l)) *
                ((twistCoeff gr ε i j)⁻¹ * (twistCoeff gr ε j l)⁻¹) := by
              rw [mul_assoc, mul_assoc, mul_comm (twistCoeff gr ε i j)⁻¹,
                ← mul_assoc (twistCoeff gr ε j l), mul_inv_cancel, one_mul,
                mul_inv_cancel, mul_one]
          _ = ε.toFun g h * ((twistCoeff gr ε i j)⁻¹ * (twistCoeff gr ε j l)⁻¹) := by rw [h1]
      have hval := congrArg Units.val hcoc_inv
      simp only [Units.val_mul] at hval
      rw [hval]
      ring

/-- If `B ∈ GL_n(k)` is form-homogeneous of degree `d`, then so is `B⁻¹`. -/
private lemma inv_isFormHomogeneous [NeZero n] (gr : Fin n → G) (d : G)
    (B : (Matrix (Fin n) (Fin n) k)ˣ) (hB : IsFormHomogeneous gr d B.val) :
    IsFormHomogeneous gr d (B⁻¹).val := by
  -- For each `g : G`, let `U_g = {v | ∀ j, gr j ≠ g → v j = 0}` and `W_g = {v | ∀ i, gr i ≠ d - g → v i = 0}`.
  -- Actually, use `Fin n → k` directly via subspace dimension or `B.val * (B⁻¹).val = 1`!
  -- Define the linear map `L_B : (Fin n → k) →ₗ[k] (Fin n → k)` given by `B.val.mulVec`.
  -- For any `g : G`, `B.val.mulVec` maps `U_g` into `U_{d - g}`, and similarly for every `g`.
  -- Since `Fin n → k` is finite-dimensional, `L_B` induces an isomorphism `U_g ≃ₗ[k] U_{d - g}`?
  -- Wait: simpler! `B.val` maps `U_g` into `U_{d - g}`, and the sum of `dim U_g` equals `n`!
  -- Even simpler: let `S(g) = {v : Fin n → k | ∀ j, gr j ≠ g → v j = 0}`.
  -- For any `v`, `v = ∑_{g} v_g` where `v_g j = if gr j = g then v j else 0`!
  -- Wait: `B.val.mulVec (v_g)` is supported on `{i | gr i = d - g}`!
  -- Let `w := (B⁻¹).val.mulVec (Pi.single j 1)`. Write `w = w₁ + w₂` where `w₁` is supported on
  -- `{p | gr p = d - gr j}` and `w₂` is supported on `{p | gr p ≠ d - gr j}`!
  -- Then `Pi.single j 1 = B.val.mulVec w = B.val.mulVec w₁ + B.val.mulVec w₂`!
  -- Look at the `j`-th coordinate (and all coordinates with `gr i = gr j`):
  -- For EVERY `p` with `gr p ≠ d - gr j`, if `B.val i p ≠ 0`, then `gr i = d - gr p ≠ gr j`!!
  -- Therefore `(B.val.mulVec w₂) i = 0` for EVERY `i` with `gr i = gr j`!
  -- Meanwhile, for EVERY `p` with `gr p = d - gr j`, if `B.val i p ≠ 0`, then `gr i = d - gr p = gr j`,
  -- so `(B.val.mulVec w₁) i = 0` for EVERY `i` with `gr i ≠ gr j`!
  -- Therefore `B.val.mulVec w₂` vanishes at EVERY `i` (at `gr i = gr j` by above, and at `gr i ≠ gr j`
  -- because `Pi.single j 1 i = 0` AND `(B.val.mulVec w₁) i = 0`!!)!!
  -- Hence `B.val.mulVec w₂ = 0`, so `w₂ = 0` (since `B` is invertible!)!!
  -- OMG! THAT'S 15 LINES AND ZERO FINITE-DIMENSIONALITY NEEDED!
  classical
  intro p j hpj
  let w : Fin n → k := (B⁻¹).val.mulVec (Pi.single j 1)
  let w₁ : Fin n → k := fun r => if gr r = d - gr j then w r else 0
  let w₂ : Fin n → k := fun r => if gr r = d - gr j then 0 else w r
  have hw_eq : w = w₁ + w₂ := by
    funext r; by_cases hr : gr r = d - gr j <;> simp [w₁, w₂, hr, Pi.add_apply]
  have hBw : B.val.mulVec w = Pi.single j 1 := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hBw₂_zero : B.val.mulVec w₂ = 0 := by
    funext i
    by_cases hi : gr i = gr j
    · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro r _
      by_cases hBir : B.val i r = 0
      · simp [hBir]
      · have hgr : gr r = d - gr j := by
          have := hB i r hBir
          rw [hi] at this
          exact eq_sub_of_add_eq (add_comm (gr r) (gr j) ▸ this)
        simp [w₂, hgr]
    · have hBw₁_i : (B.val.mulVec w₁) i = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        apply Finset.sum_eq_zero
        intro r _
        by_cases hBir : B.val i r = 0
        · simp [hBir]
        · have hr : gr r ≠ d - gr j := by
            intro hgr
            have h1 := hB i r hBir
            rw [hgr] at h1
            have h2 : gr i + d - gr j = d := by rw [add_sub_assoc]; exact h1
            have h3 : gr i + d = d + gr j := eq_add_of_sub_eq h2
            exact hi (add_right_cancel (h3.trans (add_comm d (gr j))))
          simp [w₁, hr]
      have hsingle_i : (Pi.single (M := fun _ => k) j (1 : k)) i = 0 := by
        have hij : i ≠ j := fun h => hi (congrArg gr h)
        simp [Pi.single_apply, hij]
      have hsum_i := congrFun hBw i
      rw [hw_eq, Matrix.mulVec_add, Pi.add_apply, hBw₁_i, zero_add, hsingle_i] at hsum_i
      exact hsum_i
  have hw₂_eq : w₂ = 0 := by
    calc w₂ = ((B⁻¹).val * B.val).mulVec w₂ := by rw [Units.inv_mul, Matrix.one_mulVec]
      _ = (B⁻¹).val.mulVec (B.val.mulVec w₂) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hBw₂_zero, Matrix.mulVec_zero]
  have hp_eq : gr p = d - gr j := by
    by_contra hne
    have h1 : w₂ p = 0 := congrFun hw₂_eq p
    simp only [w₂, if_neg hne] at h1
    have hw_p : w p = (B⁻¹).val p j := by
      simp [w, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hw_p] at h1
    exact hpj h1
  rw [hp_eq, sub_add_cancel]

/-- If `P ∈ GL_n(k)` is grading-preserving, then so is `P⁻¹`. -/
private lemma inv_isGradingPreserving (gr : Fin n → G)
    (P : (Matrix (Fin n) (Fin n) k)ˣ) (hP : IsGradingPreserving gr P.val) :
    IsGradingPreserving gr (P⁻¹).val := by
  classical
  intro p j hpj
  let w : Fin n → k := (P⁻¹).val.mulVec (Pi.single j 1)
  let w₁ : Fin n → k := fun r => if gr r = gr j then w r else 0
  let w₂ : Fin n → k := fun r => if gr r = gr j then 0 else w r
  have hw_eq : w = w₁ + w₂ := by
    funext r; by_cases hr : gr r = gr j <;> simp [w₁, w₂, hr, Pi.add_apply]
  have hPw : P.val.mulVec w = Pi.single j 1 := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hPw₂_zero : P.val.mulVec w₂ = 0 := by
    funext i
    by_cases hi : gr i = gr j
    · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro r _
      by_cases hPir : P.val i r = 0
      · simp [hPir]
      · have hgr : gr r = gr j := (hP i r hPir).symm.trans hi
        simp [w₂, hgr]
    · have hPw₁_i : (P.val.mulVec w₁) i = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        apply Finset.sum_eq_zero
        intro r _
        by_cases hPir : P.val i r = 0
        · simp [hPir]
        · have hr : gr r ≠ gr j := fun h => hi ((hP i r hPir).trans h)
          simp [w₁, hr]
      have hsingle_i : (Pi.single (M := fun _ => k) j (1 : k)) i = 0 := by
        have hij : i ≠ j := fun h => hi (congrArg gr h)
        simp [Pi.single_apply, hij]
      have hsum_i := congrFun hPw i
      rw [hw_eq, Matrix.mulVec_add, Pi.add_apply, hPw₁_i, zero_add, hsingle_i] at hsum_i
      exact hsum_i
  have hw₂_eq : w₂ = 0 := by
    calc w₂ = ((P⁻¹).val * P.val).mulVec w₂ := by rw [Units.inv_mul, Matrix.one_mulVec]
      _ = (P⁻¹).val.mulVec (P.val.mulVec w₂) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hPw₂_zero, Matrix.mulVec_zero]
  by_contra hne
  have h1 : w₂ p = 0 := congrFun hw₂_eq p
  simp only [w₂, if_neg hne] at h1
  have hw_p : w p = (P⁻¹).val p j := by
    simp [w, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hw_p] at h1
  exact hpj h1

/-- Part 2 (←): Any invertible, form-homogeneous, `(ε, d, λ)`-symmetric `B` (with `λ^2 = 1`)
defines a color involution `matrixColorMap gr ε B`. -/
private lemma isColorInvolution_of_matrix [NeZero n] (gr : Fin n → G) (ε : Bicharacter G k)
    (hskew : ε.IsSkewSymmetric) (B : (Matrix (Fin n) (Fin n) k)ˣ) (d : G) (lam : k)
    (hlam : lam ^ 2 = 1) (hBhom : IsFormHomogeneous gr d B.val)
    (hBsym : IsColorSymmetric gr ε d lam B.val) :
    IsColorInvolution gr ε (matrixColorMap gr ε B) := by
  have hBinv_hom : IsFormHomogeneous gr d (B⁻¹).val := inv_isFormHomogeneous gr d B hBhom
  let c : Fin n → kˣ := fun r => ε.toFun (gr r) d * ε.toFun (gr r) (gr r)
  let C : Matrix (Fin n) (Fin n) k := Matrix.diagonal (fun r => (c r : k))
  let Cinv : Matrix (Fin n) (Fin n) k := Matrix.diagonal (fun r => ((c r)⁻¹ : k))
  have hBT : B.valᵀ = lam • (B.val * C) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul, C, c,
      Units.val_mul]
    rw [hBsym i j]
    ring
  have hBinv_BT : (B⁻¹).val * B.valᵀ = lam • C := by
    rw [hBT, Matrix.mul_smul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hBinvT_B : (B⁻¹).valᵀ * B.val = lam • Cinv := by
    have h1 : (B⁻¹).valᵀ * B.valᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    have h2 : (B⁻¹).valᵀ * (lam • (B.val * C)) = 1 := by rw [← hBT, h1]
    have hCC : C * Cinv = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [C, Cinv]
      · simp [C, Cinv, hij]
    calc (B⁻¹).valᵀ * B.val
        = (B⁻¹).valᵀ * B.val * (C * Cinv) := by rw [hCC, Matrix.mul_one]
      _ = ((B⁻¹).valᵀ * (B.val * C)) * Cinv := by simp only [Matrix.mul_assoc]
      _ = (lam * lam) • (((B⁻¹).valᵀ * (B.val * C)) * Cinv) := by
          rw [← sq, hlam, one_smul]
      _ = lam • ((B⁻¹).valᵀ * (lam • (B.val * C)) * Cinv) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      _ = lam • Cinv := by rw [h2, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Involution: `τ_B (τ_B X) = X`.
    intro X
    have hmat : ∀ i j : Fin n,
        matrixColorMap gr ε B (matrixColorMap gr ε B (matUnit i j)) = matUnit i j := by
      intro i j
      let M := matrixColorMap gr ε B (matUnit i j)
      have hM_def : M = (((twistCoeff gr ε i j)⁻¹ : kˣ) : k) •
          ((B⁻¹).val * matUnit j i * B.val) := by
        simp [M, matrixColorMap, invTwist_matUnit, Matrix.transpose_smul, matUnit_transpose,
          Matrix.mul_smul, Matrix.smul_mul]
      have hinvM : invTwist gr ε M =
          ((c j : k) * ((c i)⁻¹ : k)) • ((B⁻¹).val * matUnit j i * B.val) := by
        ext p q
        rw [invTwist_apply, hM_def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_matUnit_mul]
        by_cases hBp : (B⁻¹).val p j = 0
        · simp [hBp]
        · by_cases hBq : B.val i q = 0
          · simp [hBq]
          · have hpj : gr p + gr j = d := hBinv_hom p j hBp
            have hiq : gr i + gr q = d := hBhom i q hBq
            have hsep := twistCoeff_sep gr ε hskew d i j p q hpj hiq
            have hsep_inv : (twistCoeff gr ε p q)⁻¹ * (twistCoeff gr ε i j)⁻¹ =
                c j * (c i)⁻¹ := by
              calc (twistCoeff gr ε p q)⁻¹ * (twistCoeff gr ε i j)⁻¹
                  = (twistCoeff gr ε i j * twistCoeff gr ε p q)⁻¹ := by rw [_root_.mul_inv_rev]
                _ = (c i * (c j)⁻¹)⁻¹ := by rw [hsep]
                _ = c j * (c i)⁻¹ := by group
            have hval := congrArg Units.val hsep_inv
            simp only [Units.val_mul] at hval
            calc (((twistCoeff gr ε p q)⁻¹ : kˣ) : k) *
                  ((((twistCoeff gr ε i j)⁻¹ : kˣ) : k) * ((B⁻¹).val p j * B.val i q))
                = ((((twistCoeff gr ε p q)⁻¹ : kˣ) : k) *
                    (((twistCoeff gr ε i j)⁻¹ : kˣ) : k)) * ((B⁻¹).val p j * B.val i q) := by ring
              _ = ((c j : k) * ((c i)⁻¹ : k)) * ((B⁻¹).val p j * B.val i q) := by
                    rw [hval, Units.val_inv_eq_inv_val]
      change (B⁻¹).val * (invTwist gr ε M)ᵀ * B.val = matUnit i j
      rw [hinvM, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        matUnit_transpose, Matrix.mul_smul, Matrix.smul_mul]
      have hassoc : (B⁻¹).val * (B.valᵀ * (matUnit i j * (B⁻¹).valᵀ)) * B.val =
          ((B⁻¹).val * B.valᵀ) * matUnit i j * ((B⁻¹).valᵀ * B.val) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hBinv_BT, hBinvT_B, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, smul_smul]
      ext p q
      simp only [Matrix.smul_apply, smul_eq_mul, mul_matUnit_mul, C, Cinv, Matrix.diagonal_apply]
      by_cases h : p = i ∧ q = j
      · rcases h with ⟨rfl, rfl⟩
        simp only [matUnit, and_self, ↓reduceIte]
        have hlam2 : lam * lam = 1 := by rw [← sq, hlam]
        calc _ = (lam * lam) * ((c q : k) * ((c q)⁻¹ : k)) * (((c p)⁻¹ : k) * (c p : k)) := by ring
          _ = 1 := by rw [hlam2, mul_inv_cancel₀ (Units.ne_zero _), inv_mul_cancel₀ (Units.ne_zero _), one_mul, one_mul]
      · simp only [matUnit, if_neg h]
        by_cases hp : p = i
        · have hq : j ≠ q := fun h' => h ⟨hp, h'.symm⟩
          simp [hp, hq]
        · simp [hp]
    have hcomp : (matrixColorMap gr ε B).comp (matrixColorMap gr ε B) = LinearMap.id :=
      linearMap_eq_of_matUnit _ _ hmat
    exact congrFun (congrArg DFunLike.coe hcomp) X
  · -- (2) Grading preservation.
    intro h X hX p q hpq
    simp only [matrixColorMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply] at hpq
    have hex : ∃ i : Fin n, (∑ j : Fin n, (B⁻¹).val p j * (invTwist gr ε X)ᵀ j i) * B.val i q ≠ 0 := by
      by_contra hall
      apply hpq
      apply Finset.sum_eq_zero
      intro i _
      by_contra hi; exact hall ⟨i, hi⟩
    rcases hex with ⟨i, hi⟩
    have hBiq : B.val i q ≠ 0 := right_ne_zero_of_mul hi
    have hsum_ne : ∑ j : Fin n, (B⁻¹).val p j * (invTwist gr ε X)ᵀ j i ≠ 0 :=
      left_ne_zero_of_mul hi
    have hex_j : ∃ j : Fin n, (B⁻¹).val p j * (invTwist gr ε X)ᵀ j i ≠ 0 := by
      by_contra hall
      apply hsum_ne
      apply Finset.sum_eq_zero
      intro j _
      by_contra hj; exact hall ⟨j, hj⟩
    rcases hex_j with ⟨j, hj⟩
    have hBpj : (B⁻¹).val p j ≠ 0 := left_ne_zero_of_mul hj
    have hXij : X i j ≠ 0 := by
      intro h0
      exact right_ne_zero_of_mul hj (by simp [Matrix.transpose_apply, invTwist_apply, h0])
    have hpj : gr p + gr j = d := hBinv_hom p j hBpj
    have hiq : gr i + gr q = d := hBhom i q hBiq
    have hij : gr i - gr j = h := hX i j hXij
    rw [← hij]
    have h1 : gr p + gr j = gr i + gr q := hpj.trans hiq.symm
    exact sub_eq_sub_iff_add_eq_add.mpr h1
  · -- (3) Color anti-multiplicativity.
    intro g h X Y hX hY
    simp only [matrixColorMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [invTwist_mul_hom gr ε hskew g h X Y hX hY, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc (B⁻¹).val * ((invTwist gr ε Y)ᵀ * (invTwist gr ε X)ᵀ) * B.val
        = (B⁻¹).val * (invTwist gr ε Y)ᵀ * (B.val * (B⁻¹).val) *
            (invTwist gr ε X)ᵀ * B.val := by
          rw [Units.mul_inv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = ((B⁻¹).val * (invTwist gr ε Y)ᵀ * B.val) *
            ((B⁻¹).val * (invTwist gr ε X)ᵀ * B.val) := by
          simp only [Matrix.mul_assoc]

/-- Part 2 (→): Every color involution on `(M_n(k), gr, ε)` arises from an invertible,
form-homogeneous, `(ε, d, λ)`-symmetric matrix `B` with `λ^2 = 1`. -/
private lemma matrix_of_isColorInvolution [NeZero n] (gr : Fin n → G) (ε : Bicharacter G k)
    (hskew : ε.IsSkewSymmetric)
    (τ : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k)
    (hτ : IsColorInvolution gr ε τ) :
    ∃ (B : (Matrix (Fin n) (Fin n) k)ˣ) (d : G) (lam : k),
      lam ^ 2 = 1 ∧
      IsFormHomogeneous gr d B.val ∧
      IsColorSymmetric gr ε d lam B.val ∧
      τ = matrixColorMap gr ε B := by
  let φ : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k := τ.comp (fwdTwist gr ε)
  have hφ_inj : Function.Injective φ := by
    intro X Y hXY
    have h1 : fwdTwist gr ε X = fwdTwist gr ε Y := by
      have := congrArg τ hXY
      simpa [φ, hτ.1] using this
    have := congrArg (invTwist gr ε) h1
    simpa [invTwist_fwdTwist] using this
  have hφ_anti : ∀ X Y, φ (X * Y) = φ Y * φ X := by
    have hmat : ∀ i j r s : Fin n,
        φ (matUnit i j * matUnit r s) = φ (matUnit r s) * φ (matUnit i j) := by
      intro i j r s
      let X : Matrix (Fin n) (Fin n) k := matUnit i j
      let Y : Matrix (Fin n) (Fin n) k := matUnit r s
      have hX := matUnit_isHomogeneous (k := k) gr i j
      have hY := matUnit_isHomogeneous (k := k) gr r s
      change τ (fwdTwist gr ε (X * Y)) = τ (fwdTwist gr ε Y) * τ (fwdTwist gr ε X)
      rw [fwdTwist_mul_hom gr ε hskew _ _ X Y hX hY, map_smul,
        hτ.2.2 _ _ _ _ (fwdTwist_isHomogeneous gr ε _ X hX) (fwdTwist_isHomogeneous gr ε _ Y hY),
        smul_smul]
      have h1 : (ε.toFun (gr r - gr s) (gr i - gr j) : k) *
          (ε.toFun (gr i - gr j) (gr r - gr s) : k) = 1 := by
        have := congrArg Units.val (hskew (gr r - gr s) (gr i - gr j))
        simpa using this
      rw [h1, one_smul]
    have hX_mat : ∀ (i j : Fin n) (Y : Matrix (Fin n) (Fin n) k),
        φ (matUnit i j * Y) = φ Y * φ (matUnit i j) := by
      intro i j Y
      conv_lhs => rw [eq_sum_matUnit Y]
      conv_rhs => rw [eq_sum_matUnit Y]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum,
        map_smul, hmat]
    intro X Y
    conv_lhs => rw [eq_sum_matUnit X]
    conv_rhs => rw [eq_sum_matUnit X]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, map_sum,
      map_smul, hX_mat]
  rcases skolem_noether_anti_aut φ hφ_inj hφ_anti with ⟨B, hB⟩
  have hτ_eq : τ = matrixColorMap gr ε B := by
    apply LinearMap.ext
    intro X
    calc τ X = φ (invTwist gr ε X) := by simp [φ, fwdTwist_invTwist]
      _ = (B⁻¹).val * (invTwist gr ε X)ᵀ * B.val := hB (invTwist gr ε X)
  -- Show B is form-homogeneous of some degree d.
  have hBinv_ne : (B⁻¹).val ≠ 0 := fun h0 => by
    have h1 : (1 : Matrix (Fin n) (Fin n) k) = 0 := by
      rw [← Units.inv_mul B, h0, Matrix.zero_mul]
    have := congrFun (congrFun h1 0) 0
    simp at this
  have hex_Binv : ∃ p0 j0 : Fin n, (B⁻¹).val p0 j0 ≠ 0 := by
    by_contra hall
    apply hBinv_ne
    ext p j
    by_contra hne; exact hall ⟨p, j, hne⟩
  rcases hex_Binv with ⟨p0, j0, hp0j0⟩
  let d : G := gr p0 + gr j0
  have hBhom : IsFormHomogeneous gr d B.val := by
    intro i q hBiq
    have hhom := hτ.2.1 (gr i - gr j0) (matUnit i j0) (matUnit_isHomogeneous gr i j0)
    have hne : τ (matUnit i j0) p0 q ≠ 0 := by
      rw [hτ_eq, matrixColorMap_apply, invTwist_matUnit,
        Matrix.transpose_smul, matUnit_transpose, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply, smul_eq_mul, mul_matUnit_mul]
      exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero hp0j0 hBiq)
    have hdeg := hhom p0 q hne
    exact (sub_eq_sub_iff_add_eq_add.mp hdeg).symm
  have hBinv_hom : IsFormHomogeneous gr d (B⁻¹).val := inv_isFormHomogeneous gr d B hBhom
  -- Extract the symmetry sign λ from τ(τ(X)) = X.
  let c : Fin n → kˣ := fun r => ε.toFun (gr r) d * ε.toFun (gr r) (gr r)
  let C : Matrix (Fin n) (Fin n) k := Matrix.diagonal (fun r => (c r : k))
  let Cinv : Matrix (Fin n) (Fin n) k := Matrix.diagonal (fun r => ((c r)⁻¹ : k))
  let M_sym : Matrix (Fin n) (Fin n) k := (B⁻¹).val * B.valᵀ * Cinv
  have hCC : C * Cinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [C, Cinv]
    · simp [C, Cinv, hij]
  have hCinvC : Cinv * C = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [C, Cinv]
    · simp [C, Cinv, hij]
  have hM_comm : ∀ X : Matrix (Fin n) (Fin n) k, M_sym * X = X * M_sym := by
    have hmat : ∀ i j : Fin n, M_sym * matUnit i j = matUnit i j * M_sym := by
      intro i j
      have hinv2 := hτ.1 (matUnit i j)
      rw [hτ_eq] at hinv2
      let M := matrixColorMap gr ε B (matUnit i j)
      have hM_def : M = (((twistCoeff gr ε i j)⁻¹ : kˣ) : k) •
          ((B⁻¹).val * matUnit j i * B.val) := by
        simp [M, matrixColorMap, invTwist_matUnit, Matrix.transpose_smul, matUnit_transpose,
          Matrix.mul_smul, Matrix.smul_mul]
      have hinvM : invTwist gr ε M =
          ((c j : k) * ((c i)⁻¹ : k)) • ((B⁻¹).val * matUnit j i * B.val) := by
        ext p q
        rw [invTwist_apply, hM_def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_matUnit_mul]
        by_cases hBp : (B⁻¹).val p j = 0
        · simp [hBp]
        · by_cases hBq : B.val i q = 0
          · simp [hBq]
          · have hpj : gr p + gr j = d := hBinv_hom p j hBp
            have hiq : gr i + gr q = d := hBhom i q hBq
            have hsep := twistCoeff_sep gr ε hskew d i j p q hpj hiq
            have hsep_inv : (twistCoeff gr ε p q)⁻¹ * (twistCoeff gr ε i j)⁻¹ =
                c j * (c i)⁻¹ := by
              calc (twistCoeff gr ε p q)⁻¹ * (twistCoeff gr ε i j)⁻¹
                  = (twistCoeff gr ε i j * twistCoeff gr ε p q)⁻¹ := by rw [_root_.mul_inv_rev]
                _ = (c i * (c j)⁻¹)⁻¹ := by rw [hsep]
                _ = c j * (c i)⁻¹ := by group
            have hval := congrArg Units.val hsep_inv
            simp only [Units.val_mul] at hval
            calc (((twistCoeff gr ε p q)⁻¹ : kˣ) : k) *
                  ((((twistCoeff gr ε i j)⁻¹ : kˣ) : k) * ((B⁻¹).val p j * B.val i q))
                = ((((twistCoeff gr ε p q)⁻¹ : kˣ) : k) *
                    (((twistCoeff gr ε i j)⁻¹ : kˣ) : k)) * ((B⁻¹).val p j * B.val i q) := by ring
              _ = ((c j : k) * ((c i)⁻¹ : k)) * ((B⁻¹).val p j * B.val i q) := by
                    rw [hval, Units.val_inv_eq_inv_val]
      have hstep : (B⁻¹).val * (invTwist gr ε M)ᵀ * B.val = matUnit i j := hinv2
      rw [hinvM, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        matUnit_transpose, Matrix.mul_smul, Matrix.smul_mul] at hstep
      have hdiagE : Cinv * matUnit i j * C =
          (((c i)⁻¹ : k) * (c j : k)) • matUnit i j := by
        ext p q
        simp only [mul_matUnit_mul, Matrix.smul_apply, smul_eq_mul, C, Cinv, Matrix.diagonal_apply]
        by_cases hp : p = i <;> by_cases hq : q = j <;> simp [matUnit, hp, hq, Ne.symm]
      have hprod : M_sym * matUnit i j * (C * (B⁻¹).valᵀ * B.val) = matUnit i j := by
        calc M_sym * matUnit i j * (C * (B⁻¹).valᵀ * B.val)
            = ((B⁻¹).val * B.valᵀ) * (Cinv * matUnit i j * C) * ((B⁻¹).valᵀ * B.val) := by
              simp only [M_sym, Matrix.mul_assoc]
          _ = (((c i)⁻¹ : k) * (c j : k)) •
                ((B⁻¹).val * (B.valᵀ * (matUnit i j * (B⁻¹).valᵀ)) * B.val) := by
              rw [hdiagE, Matrix.mul_smul, Matrix.smul_mul]
              simp only [Matrix.mul_assoc]
          _ = ((c j : k) * ((c i)⁻¹ : k)) •
                ((B⁻¹).val * (B.valᵀ * (matUnit i j * (B⁻¹).valᵀ)) * B.val) := by
              rw [mul_comm]
          _ = matUnit i j := hstep
      have hMinv : (C * (B⁻¹).valᵀ * B.val) * M_sym = 1 := by
        calc (C * (B⁻¹).valᵀ * B.val) * ((B⁻¹).val * B.valᵀ * Cinv)
            = C * ((B⁻¹).valᵀ * ((B.val * (B⁻¹).val) * B.valᵀ)) * Cinv := by
              simp only [Matrix.mul_assoc]
          _ = C * ((B⁻¹).valᵀ * B.valᵀ) * Cinv := by rw [Units.mul_inv, Matrix.one_mul]
          _ = C * 1 * Cinv := by
              rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
          _ = 1 := by rw [Matrix.mul_one, hCC]
      calc M_sym * matUnit i j
          = M_sym * matUnit i j * ((C * (B⁻¹).valᵀ * B.val) * M_sym) := by
            rw [hMinv, Matrix.mul_one]
        _ = (M_sym * matUnit i j * (C * (B⁻¹).valᵀ * B.val)) * M_sym := by
            simp only [Matrix.mul_assoc]
        _ = matUnit i j * M_sym := by rw [hprod]
    intro X
    conv_lhs => rw [eq_sum_matUnit X]
    conv_rhs => rw [eq_sum_matUnit X]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hmat i j]
  rcases eq_smul_one_of_commute M_sym hM_comm with ⟨lam, hlam_eq⟩
  have hBT : B.valᵀ = lam • (B.val * C) := by
    calc B.valᵀ = (B.val * (B⁻¹).val) * B.valᵀ * (Cinv * C) := by
          rw [Units.mul_inv, hCinvC, Matrix.one_mul, Matrix.mul_one]
      _ = B.val * M_sym * C := by simp only [M_sym, Matrix.mul_assoc]
      _ = B.val * (lam • 1) * C := by rw [hlam_eq]
      _ = lam • (B.val * C) := by simp [Matrix.mul_smul, Matrix.smul_mul]
  have hBsym : IsColorSymmetric gr ε d lam B.val := by
    intro i j
    have h := congrFun (congrFun hBT i) j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul, C, c,
      Units.val_mul] at h
    rw [h]
    ring
  have hlam2 : lam ^ 2 = 1 := by
    have hB_ne : B.val ≠ 0 := fun h0 => by
      have h1 : (1 : Matrix (Fin n) (Fin n) k) = 0 := by
        rw [← Units.mul_inv B, h0, Matrix.zero_mul]
      have := congrFun (congrFun h1 0) 0
      simp at this
    have hex_B : ∃ i j : Fin n, B.val i j ≠ 0 := by
      by_contra hall
      apply hB_ne
      ext i j
      by_contra hne; exact hall ⟨i, j, hne⟩
    rcases hex_B with ⟨i, j, hBij⟩
    have hij : gr i + gr j = d := hBhom i j hBij
    have hci_cj : (c i : k) * (c j : k) = 1 := by
      have := congrArg Units.val (diagWeight_mul_eq_one gr ε hskew d i j hij)
      simpa [c] using this
    have h1 := hBsym i j
    have h2 := hBsym j i
    rw [h1] at h2
    have h3 : (1 - lam ^ 2) * B.val i j = 0 := by
      calc (1 - lam ^ 2) * B.val i j
          = B.val i j - (lam ^ 2 * ((c i : k) * (c j : k))) * B.val i j := by
              rw [hci_cj, mul_one]; ring
        _ = B.val i j - lam * (ε.toFun (gr i) d : k) * (ε.toFun (gr i) (gr i) : k) *
              (lam * (ε.toFun (gr j) d : k) * (ε.toFun (gr j) (gr j) : k) * B.val i j) := by
              simp only [c, Units.val_mul]; ring
        _ = 0 := sub_eq_zero.mpr h2
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hBij)).symm
  exact ⟨B, d, lam, hlam2, hBhom, hBsym, hτ_eq⟩

/-- Part 3: Uniqueness of `B ∈ GL_n(k)` up to a nonzero scalar. -/
private lemma part3_unique_up_to_scalar [NeZero n] (gr : Fin n → G) (ε : Bicharacter G k)
    (B₁ B₂ : (Matrix (Fin n) (Fin n) k)ˣ) :
    matrixColorMap gr ε B₁ = matrixColorMap gr ε B₂ ↔
      ∃ c : kˣ, B₂.val = (c : k) • B₁.val := by
  constructor
  · intro heq
    let M : Matrix (Fin n) (Fin n) k := B₁.val * (B₂⁻¹).val
    have hcomm : ∀ Y : Matrix (Fin n) (Fin n) k, M * Y = Y * M := by
      intro Y
      let X := fwdTwist gr ε Yᵀ
      have hX := congrFun (congrArg DFunLike.coe heq) X
      simp only [matrixColorMap, LinearMap.coe_mk, AddHom.coe_mk, X, invTwist_fwdTwist,
        Matrix.transpose_transpose] at hX
      calc M * Y = B₁.val * ((B₂⁻¹).val * Y * B₂.val) * (B₂⁻¹).val := by
            simp only [M, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        _ = B₁.val * ((B₁⁻¹).val * Y * B₁.val) * (B₂⁻¹).val := by rw [← hX]
        _ = Y * M := by
            simp only [M, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc B₁.val, Units.mul_inv, Matrix.one_mul]
    rcases eq_smul_one_of_commute M hcomm with ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at ha
      have h1 : (1 : Matrix (Fin n) (Fin n) k) = 0 := by
        calc (1 : Matrix (Fin n) (Fin n) k)
            = (B₁⁻¹).val * (B₁.val * (B₂⁻¹).val) * B₂.val := by
              simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
          _ = 0 := by change (B₁⁻¹).val * M * B₂.val = 0; rw [ha, Matrix.mul_zero, Matrix.zero_mul]
      have := congrFun (congrFun h1 0) 0
      simp at this
    refine ⟨(Units.mk0 a ha0)⁻¹, ?_⟩
    have hB1 : B₁.val = a • B₂.val := by
      calc B₁.val = M * B₂.val := by simp [M, Matrix.mul_assoc, Units.inv_mul]
        _ = (a • 1) * B₂.val := by rw [ha]
        _ = a • B₂.val := by simp [Matrix.smul_mul]
    rw [hB1, smul_smul]
    change B₂.val = (a⁻¹ * a) • B₂.val
    rw [inv_mul_cancel₀ ha0, one_smul]
  · rintro ⟨c, hc⟩
    have hinv : (B₂⁻¹).val = ((c⁻¹ : kˣ) : k) • (B₁⁻¹).val := by
      have h1 : (((c⁻¹ : kˣ) : k) • (B₁⁻¹).val) * B₂.val = 1 := by
        rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      calc (B₂⁻¹).val = 1 * (B₂⁻¹).val := (Matrix.one_mul _).symm
        _ = ((((c⁻¹ : kˣ) : k) • (B₁⁻¹).val) * B₂.val) * (B₂⁻¹).val := by rw [h1]
        _ = ((c⁻¹ : kˣ) : k) • (B₁⁻¹).val := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    apply LinearMap.ext
    intro X
    simp only [matrixColorMap, LinearMap.coe_mk, AddHom.coe_mk, hc, hinv,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- A grading-preserving `P ∈ GL_n(k)` commutes with `invTwist`. -/
private lemma invTwist_conj_gradingPreserving (gr : Fin n → G) (ε : Bicharacter G k)
    (P : (Matrix (Fin n) (Fin n) k)ˣ) (hP : IsGradingPreserving gr P.val)
    (X : Matrix (Fin n) (Fin n) k) :
    invTwist gr ε (P.val * X * (P⁻¹).val) = P.val * invTwist gr ε X * (P⁻¹).val := by
  have hPinv : IsGradingPreserving gr (P⁻¹).val := inv_isGradingPreserving gr P hP
  ext i j
  change ((twistCoeff gr ε i j)⁻¹ : kˣ) * (P.val * X * (P⁻¹).val) i j =
    (P.val * invTwist gr ε X * (P⁻¹).val) i j
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  change ((twistCoeff gr ε i j)⁻¹ : kˣ) * (P.val i p * X p q * (P⁻¹).val q j) =
    P.val i p * (((twistCoeff gr ε p q)⁻¹ : kˣ) * X p q) * (P⁻¹).val q j
  by_cases hPip : P.val i p = 0
  · simp [hPip]
  · by_cases hPqj : (P⁻¹).val q j = 0
    · simp [hPqj]
    · have hip : gr i = gr p := hP i p hPip
      have hqj : gr q = gr j := hPinv q j hPqj
      have hsig : twistCoeff gr ε i j = twistCoeff gr ε p q := by
        simp [twistCoeff, hip, hqj]
      rw [hsig]
      ring

/-- Part 4: Classification up to graded isomorphism via graded congruence up to nonzero scalar. -/
private lemma part4_graded_iso [NeZero n] (gr : Fin n → G) (ε : Bicharacter G k)
    (B₁ B₂ : (Matrix (Fin n) (Fin n) k)ˣ) :
    (∃ P : (Matrix (Fin n) (Fin n) k)ˣ,
      IsGradingPreserving gr P.val ∧
      ∀ X, matrixColorMap gr ε B₂ (P.val * X * (P⁻¹).val) =
        P.val * matrixColorMap gr ε B₁ X * (P⁻¹).val) ↔
    (∃ (P : (Matrix (Fin n) (Fin n) k)ˣ) (c : kˣ),
      IsGradingPreserving gr P.val ∧
      B₂.val = (c : k) • ((P⁻¹).valᵀ * B₁.val * (P⁻¹).val)) := by
  constructor
  · rintro ⟨P, hP, hconj⟩
    let B₁' : (Matrix (Fin n) (Fin n) k)ˣ :=
      { val := (P⁻¹).valᵀ * B₁.val * (P⁻¹).val
        inv := P.val * (B₁⁻¹).val * P.valᵀ
        val_inv := by
          calc (P⁻¹).valᵀ * B₁.val * (P⁻¹).val * (P.val * (B₁⁻¹).val * P.valᵀ)
              = (P⁻¹).valᵀ * B₁.val * ((P⁻¹).val * P.val) * (B₁⁻¹).val * P.valᵀ := by
                simp only [Matrix.mul_assoc]
            _ = (P⁻¹).valᵀ * (B₁.val * (B₁⁻¹).val) * P.valᵀ := by
                rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (P⁻¹).valᵀ * P.valᵀ := by rw [Units.mul_inv, Matrix.mul_one]
            _ = 1 := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
        inv_val := by
          calc P.val * (B₁⁻¹).val * P.valᵀ * ((P⁻¹).valᵀ * B₁.val * (P⁻¹).val)
              = P.val * (B₁⁻¹).val * (P.valᵀ * (P⁻¹).valᵀ) * B₁.val * (P⁻¹).val := by
                simp only [Matrix.mul_assoc]
            _ = P.val * ((B₁⁻¹).val * B₁.val) * (P⁻¹).val := by
                rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, Units.mul_inv] }
    have heq : matrixColorMap gr ε B₁' = matrixColorMap gr ε B₂ := by
      apply LinearMap.ext
      intro X
      have h1 := hconj X
      rw [matrixColorMap, LinearMap.coe_mk, AddHom.coe_mk,
        invTwist_conj_gradingPreserving gr ε P hP X,
        Matrix.transpose_mul, Matrix.transpose_mul] at h1
      have h2 : (B₂⁻¹).val * (invTwist gr ε X)ᵀ * B₂.val =
          (P.val * (B₁⁻¹).val * P.valᵀ) * (invTwist gr ε X)ᵀ *
            ((P⁻¹).valᵀ * B₁.val * (P⁻¹).val) := by
        have hY := hconj ((P⁻¹).val * X * P.val)
        have hPX : P.val * ((P⁻¹).val * X * P.val) * (P⁻¹).val = X := by
          calc P.val * ((P⁻¹).val * X * P.val) * (P⁻¹).val
              = (P.val * (P⁻¹).val) * X * (P.val * (P⁻¹).val) := by simp only [Matrix.mul_assoc]
            _ = X := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
        rw [hPX] at hY
        change matrixColorMap gr ε B₂ X = _
        rw [hY]
        simp only [matrixColorMap, LinearMap.coe_mk, AddHom.coe_mk]
        have hPinv : IsGradingPreserving gr (P⁻¹).val := inv_isGradingPreserving gr P hP
        have hT : invTwist gr ε ((P⁻¹).val * X * P.val) =
            (P⁻¹).val * invTwist gr ε X * P.val := by
          have := invTwist_conj_gradingPreserving gr ε P⁻¹ hPinv X
          simpa using this
        rw [hT, Matrix.transpose_mul, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      exact h2.symm
    rcases (part3_unique_up_to_scalar gr ε B₁' B₂).mp heq with ⟨c, hc⟩
    exact ⟨P, c, hP, hc⟩
  · rintro ⟨P, c, hP, hB₂⟩
    let B₁' : (Matrix (Fin n) (Fin n) k)ˣ :=
      { val := (P⁻¹).valᵀ * B₁.val * (P⁻¹).val
        inv := P.val * (B₁⁻¹).val * P.valᵀ
        val_inv := by
          calc (P⁻¹).valᵀ * B₁.val * (P⁻¹).val * (P.val * (B₁⁻¹).val * P.valᵀ)
              = (P⁻¹).valᵀ * B₁.val * ((P⁻¹).val * P.val) * (B₁⁻¹).val * P.valᵀ := by
                simp only [Matrix.mul_assoc]
            _ = (P⁻¹).valᵀ * (B₁.val * (B₁⁻¹).val) * P.valᵀ := by
                rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (P⁻¹).valᵀ * P.valᵀ := by rw [Units.mul_inv, Matrix.mul_one]
            _ = 1 := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
        inv_val := by
          calc P.val * (B₁⁻¹).val * P.valᵀ * ((P⁻¹).valᵀ * B₁.val * (P⁻¹).val)
              = P.val * (B₁⁻¹).val * (P.valᵀ * (P⁻¹).valᵀ) * B₁.val * (P⁻¹).val := by
                simp only [Matrix.mul_assoc]
            _ = P.val * ((B₁⁻¹).val * B₁.val) * (P⁻¹).val := by
                rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, Units.mul_inv] }
    have hmap : matrixColorMap gr ε B₁' = matrixColorMap gr ε B₂ :=
      (part3_unique_up_to_scalar gr ε B₁' B₂).mpr ⟨c, hB₂⟩
    refine ⟨P, hP, fun X => ?_⟩
    rw [← hmap]
    simp only [matrixColorMap, LinearMap.coe_mk, AddHom.coe_mk, B₁',
      invTwist_conj_gradingPreserving gr ε P hP X, Matrix.transpose_mul]
    calc P.val * (B₁⁻¹).val * P.valᵀ * ((P⁻¹).valᵀ * ((invTwist gr ε X)ᵀ * P.valᵀ)) *
          ((P⁻¹).valᵀ * B₁.val * (P⁻¹).val)
        = P.val * (B₁⁻¹).val * (P.valᵀ * (P⁻¹).valᵀ) * (invTwist gr ε X)ᵀ *
            (P.valᵀ * (P⁻¹).valᵀ) * B₁.val * (P⁻¹).val := by
          simp only [Matrix.mul_assoc]
      _ = P.val * ((B₁⁻¹).val * (invTwist gr ε X)ᵀ * B₁.val) * (P⁻¹).val := by
          rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, Matrix.mul_one,
            Matrix.mul_one]
          simp only [Matrix.mul_assoc]

end MainParts

end OMA.S_mo_372557

theorem OMA.solution : type_of% @OMA.S_mo_372557.main :=
  ⟨fun G k _ _ n _ gr ε τ hτ i j l =>
      OMA.S_mo_372557.part1_skew_necessary gr ε τ hτ i j l,
   fun G k _ _ n _ gr ε hskew τ =>
      ⟨OMA.S_mo_372557.matrix_of_isColorInvolution gr ε hskew τ,
       fun ⟨B, d, lam, hlam, hBhom, hBsym, hτ⟩ =>
         hτ ▸ OMA.S_mo_372557.isColorInvolution_of_matrix gr ε hskew B d lam hlam hBhom hBsym⟩,
   fun G k _ _ n _ gr ε B₁ B₂ =>
      OMA.S_mo_372557.part3_unique_up_to_scalar gr ε B₁ B₂,
   fun G k _ _ n _ gr ε B₁ B₂ =>
      OMA.S_mo_372557.part4_graded_iso gr ε B₁ B₂⟩
