import OMAStatements.S_mo_9697
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Proof of MathOverflow 9697

We prove `OMA.S_mo_9697.main` in five modular steps:
1. `betti_non_split`: elementary quadratic inequality showing the Betti numbers of $\mathrm{Sym}^2(C)$
   never match those of a product of two curves when $g \ge 2$.
2. `finrank_prod_skewSubmodule` and `exists_upperTri_conj` + `sym2H2Frob_charpoly_factor`:
   explicit basis of `skewSubmodule n` indexed by lexicographically ordered pairs $i < j$,
   upper-triangularization of any $F \in M_n(\mathbb{C})$ by induction on $n$, congruence
   invariance of `exteriorSquareFrob`, and exact factorization of `(sym2H2Frob q F).charpoly`
   via `Matrix.det_of_isUpperTriangular`.
3. `rh_sym2H2_iff_rh_curve`: equivalence of $H^2(\mathrm{Sym}^2(C))$-RH and $H^1(C)$-RH for all
   $g \ge 2$ and $q > 0$ via pairwise product norms $\|\alpha_i \alpha_j\| = q$.
4. `genus_one_sharpness` and `rh_sym2H2_via_cover`: explicit counterexample $\mathrm{diag}(q, 1)$
   for $g = 1, q > 1$, and eigenvalue transfer along any Frobenius-equivariant injection into
   $H^1(C')$ with $g' \ge 2$.
5. `rh_sym2H2_implies_trace_bound`: Weil/Lefschetz trace bound $\|\mathrm{tr}(F^m)\| \le 2g (\sqrt{q})^m$
   from upper-triangular powers and the triangle inequality.
-/

namespace OMA.P_mo_9697

open OMA.S_mo_9697

/-- Lexicographically ordered strict pairs `i < j` in `Fin n`. -/
private abbrev LexPairs (n : ℕ) :=
  {p : Fin n ×ₗ Fin n // (ofLex p).1 < (ofLex p).2}

/-- Part 1: Non-splitness of $\mathrm{Sym}^2(C)$ via Betti numbers for every $g \ge 2$. -/
private lemma betti_non_split (g g₁ g₂ : ℕ) (hg : 2 ≤ g) (hsum : g₁ + g₂ = g) :
    2 + 4 * g₁ * g₂ < 1 + g * (2 * g - 1) := by
  have h2g : 1 ≤ 2 * g := by omega
  zify [h2g] at hsum ⊢
  nlinarith [sq_nonneg ((g₁ : ℤ) - (g₂ : ℤ))]

/-- Explicit linear equivalence between skew-symmetric $n \times n$ matrices and functions on
lexicographically ordered strict pairs $i < j$. -/
private def skewEquiv (n : ℕ) : skewSubmodule n ≃ₗ[ℂ] (LexPairs n → ℂ) where
  toFun A p := A.1 (ofLex p.1).1 (ofLex p.1).2
  map_add' A B := by
    ext p
    rfl
  map_smul' c A := by
    ext p
    rfl
  invFun c :=
    ⟨Matrix.of fun i j =>
      if h : i < j then c ⟨toLex (i, j), h⟩
      else if h' : j < i then -c ⟨toLex (j, i), h'⟩
      else 0, by
      change (Matrix.of _).transpose = -(Matrix.of _)
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
      by_cases hij : i < j
      · have hji : ¬ j < i := not_lt.mpr (le_of_lt hij)
        rw [dif_neg hji, dif_pos hij, dif_pos hij]
      · by_cases hji : j < i
        · rw [dif_pos hji, dif_neg hij, dif_pos hji, neg_neg]
        · rw [dif_neg hji, dif_neg hij, dif_neg hij, dif_neg hji, neg_zero]⟩
  left_inv A := by
    ext i j
    change (if h : i < j then A.1 i j
      else if h' : j < i then -A.1 j i
      else 0) = A.1 i j
    by_cases hij : i < j
    · rw [dif_pos hij]
    · by_cases hji : j < i
      · rw [dif_neg hij, dif_pos hji]
        have htr : A.1 j i = -A.1 i j := by
          have := congr_fun (congr_fun A.2 i) j
          simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
        rw [htr, neg_neg]
      · rw [dif_neg hij, dif_neg hji]
        have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        subst heq
        have hdiag : A.1 i i = -A.1 i i := by
          have := congr_fun (congr_fun A.2 i) i
          simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
        have h2 : A.1 i i + A.1 i i = 0 := by
          calc A.1 i i + A.1 i i = -A.1 i i + A.1 i i := by rw [← hdiag]
            _ = 0 := neg_add_cancel _
        have hzero : A.1 i i = 0 := by
          have hmul : (2 : ℂ) * A.1 i i = 0 := by
            rw [two_mul]
            exact h2
          exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
        exact hzero.symm
  right_inv c := by
    ext p
    change (if h : (ofLex p.1).1 < (ofLex p.1).2 then c ⟨toLex ((ofLex p.1).1, (ofLex p.1).2), h⟩
      else if h' : (ofLex p.1).2 < (ofLex p.1).1 then -c ⟨toLex ((ofLex p.1).2, (ofLex p.1).1), h'⟩
      else 0) = c p
    rw [dif_pos p.2]
    congr 1

/-- Standard basis of `skewSubmodule n` indexed by `LexPairs n`. -/
private noncomputable def skewBasis (n : ℕ) : Module.Basis (LexPairs n) ℂ (skewSubmodule n) :=
  (Pi.basisFun ℂ (LexPairs n)).map (skewEquiv n).symm

/-- Cardinality of `LexPairs n` equals $\binom{n}{2}$. -/
private lemma card_lexPairs (n : ℕ) : Fintype.card (LexPairs n) = n.choose 2 := by
  have hbij : Fintype.card (LexPairs n) =
      Fintype.card ↥((Finset.univ : Finset (Fin n)).powersetCard 2) := by
    refine Fintype.card_of_bijective (f := fun p : LexPairs n =>
      (⟨{(ofLex p.1).1, (ofLex p.1).2}, by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩⟩ :
        ((Finset.univ : Finset (Fin n)).powersetCard 2))) ?_
    constructor
    · intro p q hpq
      have hset : ({(ofLex p.1).1, (ofLex p.1).2} : Finset (Fin n)) =
          {(ofLex q.1).1, (ofLex q.1).2} := congrArg Subtype.val hpq
      have hp1 : (ofLex p.1).1 ∈ ({(ofLex q.1).1, (ofLex q.1).2} : Finset (Fin n)) := by
        rw [← hset]; simp
      have hp2 : (ofLex p.1).2 ∈ ({(ofLex q.1).1, (ofLex q.1).2} : Finset (Fin n)) := by
        rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt p.2)
      · exact Subtype.ext (ofLex.injective (Prod.ext h1 h2))
      · exfalso
        have hlt1 : (ofLex q.1).2 < (ofLex q.1).1 := by
          rw [← h1, ← h2]; exact p.2
        exact lt_asymm q.2 hlt1
      · exact absurd (h1.trans h2.symm) (ne_of_lt p.2)
    · rintro ⟨s, hs⟩
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨⟨toLex (a, b), hlt⟩, ?_⟩
        ext x; simp
      · refine ⟨⟨toLex (b, a), hgt⟩, ?_⟩
        ext x; simp [or_comm]
  rw [hbij, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Dimension of $H^2(\mathrm{Sym}^2(C)) \cong \mathbb{C} \times \mathrm{Skew}_n(\mathbb{C})$ is
$1 + \binom{n}{2}$. -/
private lemma finrank_prod_skewSubmodule (n : ℕ) :
    Module.finrank ℂ (ℂ × skewSubmodule n) = 1 + n.choose 2 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_eq_card_basis (skewBasis n),
    card_lexPairs]

/-- Congruence by an invertible matrix $P \in \mathrm{GL}_n(\mathbb{C})$ induces an automorphism
of `skewSubmodule n`. -/
private def congEquiv {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    skewSubmodule n ≃ₗ[ℂ] skewSubmodule n where
  toFun A :=
    ⟨P.1 * A.1 * P.1.transpose, by
      change (P.1 * A.1 * P.1.transpose).transpose = -(P.1 * A.1 * P.1.transpose)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, A.2]
      simp [Matrix.mul_assoc]⟩
  map_add' A B := by
    ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    ext i j; simp
  invFun A :=
    ⟨P⁻¹.1 * A.1 * P⁻¹.1.transpose, by
      change (P⁻¹.1 * A.1 * P⁻¹.1.transpose).transpose = -(P⁻¹.1 * A.1 * P⁻¹.1.transpose)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, A.2]
      simp [Matrix.mul_assoc]⟩
  left_inv A := by
    ext i j
    have hmul : P⁻¹.1 * (P.1 * A.1 * P.1.transpose) * P⁻¹.1.transpose = A.1 := by
      have hL : P⁻¹.1 * P.1 = 1 := by exact_mod_cast P.inv_mul
      have hR : P.1.transpose * P⁻¹.1.transpose = 1 := by
        rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
      calc P⁻¹.1 * (P.1 * A.1 * P.1.transpose) * P⁻¹.1.transpose
          = (P⁻¹.1 * P.1) * A.1 * (P.1.transpose * P⁻¹.1.transpose) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * A.1 * 1 := by rw [hL, hR]
        _ = A.1 := by simp
    exact congr_fun (congr_fun hmul i) j
  right_inv A := by
    ext i j
    have hmul : P.1 * (P⁻¹.1 * A.1 * P⁻¹.1.transpose) * P.1.transpose = A.1 := by
      have hL : P.1 * P⁻¹.1 = 1 := by exact_mod_cast P.mul_inv
      have hR : P⁻¹.1.transpose * P.1.transpose = 1 := by
        rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
      calc P.1 * (P⁻¹.1 * A.1 * P⁻¹.1.transpose) * P.1.transpose
          = (P.1 * P⁻¹.1) * A.1 * (P⁻¹.1.transpose * P.1.transpose) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * A.1 * 1 := by rw [hL, hR]
        _ = A.1 := by simp
    exact congr_fun (congr_fun hmul i) j

/-- `exteriorSquareFrob` is equivariant under conjugation by $P \in \mathrm{GL}_n(\mathbb{C})$. -/
private lemma congEquiv_conj_exteriorSquareFrob {n : ℕ}
    (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (F : Matrix (Fin n) (Fin n) ℂ) :
    (congEquiv P).conj (exteriorSquareFrob F) =
      exteriorSquareFrob (P.1 * F * P⁻¹.1) := by
  ext A i j
  change (P.1 * (F * (P⁻¹.1 * A.1 * P⁻¹.1.transpose) * F.transpose) * P.1.transpose) i j =
    ((P.1 * F * P⁻¹.1) * A.1 * (P.1 * F * P⁻¹.1).transpose) i j
  have h : P.1 * (F * (P⁻¹.1 * A.1 * P⁻¹.1.transpose) * F.transpose) * P.1.transpose =
      (P.1 * F * P⁻¹.1) * A.1 * (P.1 * F * P⁻¹.1).transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  exact congr_fun (congr_fun h i) j

/-- Block-lifting an invertible $n \times n$ matrix $R$ to $\mathrm{diag}(1, R) \in \mathrm{GL}_{n+1}(\mathbb{C})$. -/
private def liftBlockMatrix {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => R i' j') j)
      i

private lemma liftBlockMatrix_one {n : ℕ} :
    liftBlockMatrix (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [liftBlockMatrix]
  · simp [liftBlockMatrix, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
  · simp [liftBlockMatrix, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
  · simp [liftBlockMatrix, Matrix.one_apply]

private lemma liftBlockMatrix_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    liftBlockMatrix A * liftBlockMatrix B = liftBlockMatrix (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [liftBlockMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [liftBlockMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [liftBlockMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [liftBlockMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

private def liftBlockUnit {n : ℕ} (R : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ˣ where
  val := liftBlockMatrix R.1
  inv := liftBlockMatrix R⁻¹.1
  val_inv := by rw [liftBlockMatrix_mul, R.mul_inv, liftBlockMatrix_one]
  inv_val := by rw [liftBlockMatrix_mul, R.inv_mul, liftBlockMatrix_one]

/-- Every $n \times n$ complex matrix is conjugate to an upper-triangular matrix. -/
private lemma exists_upperTri_conj :
    ∀ (n : ℕ) (F : Matrix (Fin n) (Fin n) ℂ),
      ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ, (P.1 * F * P⁻¹.1).IsUpperTriangular := by
  intro n
  induction n with
  | zero =>
    intro F
    refine ⟨1, ?_⟩
    intro i _ _
    exact Fin.elim0 i
  | succ n ih =>
    intro F
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' F)
    obtain ⟨v, hv_mem, hv_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have hv_eig : F.mulVec v = μ • v := by
      have h1 := Module.End.mem_eigenspace_iff.mp hv_mem
      simpa [Matrix.toLin'_apply] using h1
    let L : Submodule ℂ (Fin (n + 1) → ℂ) := Submodule.span ℂ ({v} : Set (Fin (n + 1) → ℂ))
    obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
    have hdimL : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
    have hdimTotal : Module.finrank ℂ L + Module.finrank ℂ W = n + 1 := by
      have h := Submodule.finrank_add_eq_of_isCompl hLW
      simpa [Module.finrank_fin_fun] using h
    have hdimW : Module.finrank ℂ W = n := by omega
    let bW : Module.Basis (Fin n) ℂ W := Module.finBasisOfFinrankEq ℂ W hdimW
    let vecs : Fin (n + 1) → (Fin (n + 1) → ℂ) := Fin.cons v (fun i => (bW i).1)
    have hli : LinearIndependent ℂ vecs := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      have hLmem : c 0 • v ∈ L :=
        Submodule.smul_mem L (c 0) (Submodule.subset_span (Set.mem_singleton v))
      have hWmem : (∑ i : Fin n, c i.succ • (bW i).1) ∈ W := by
        refine Submodule.sum_mem W fun i _ => Submodule.smul_mem W (c i.succ) (bW i).2
      have hneg : -(c 0 • v) = ∑ i : Fin n, c i.succ • (bW i).1 := by
        exact eq_neg_of_add_eq_zero_right hc |>.symm
      have hbot : c 0 • v ∈ L ⊓ W := by
        refine ⟨hLmem, ?_⟩
        have : -(c 0 • v) ∈ W := by rw [hneg]; exact hWmem
        simpa using Submodule.neg_mem W this
      rw [hLW.inf_eq_bot, Submodule.mem_bot] at hbot
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hbot).resolve_right hv_ne
      have hWsum : (∑ i : Fin n, c i.succ • bW i) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        simp only [SetLike.val_smul]
        rw [← hneg, hc0, zero_smul, neg_zero]
      have hci : ∀ i : Fin n, c i.succ = 0 := by
        have hliW := Fintype.linearIndependent_iff.mp bW.linearIndependent
        exact hliW (fun i => c i.succ) hWsum
      intro j
      exact Fin.cases hc0 hci j
    let b : Module.Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ) :=
      Module.Basis.mk hli (by
        have hcard : Module.finrank ℂ (Fin (n + 1) → ℂ) = Fintype.card (Fin (n + 1)) := by
          simp
        exact (hli.span_eq_top_of_card_eq_finrank hcard.symm).ge)
    have hb0 : b 0 = v := by
      simp [b, vecs]
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      (Pi.basisFun ℂ (Fin (n + 1))).toMatrix b
    let Qinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      b.toMatrix (Pi.basisFun ℂ (Fin (n + 1)))
    let Qu : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ˣ :=
      { val := Q
        inv := Qinv
        val_inv := Module.Basis.toMatrix_mul_toMatrix_flip _ _
        inv_val := Module.Basis.toMatrix_mul_toMatrix_flip _ _ }
    let F₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Qu⁻¹.1 * F * Qu.1
    have hF₁_col0 : ∀ i : Fin n, F₁ i.succ 0 = 0 := by
      have hstd : LinearMap.toMatrix (Pi.basisFun ℂ (Fin (n + 1))) (Pi.basisFun ℂ (Fin (n + 1)))
          (Matrix.toLin' F) = F := by
        ext i j
        simp [Matrix.toLin'_apply, Matrix.mulVec_single]
      have hQF₁ : F₁ = LinearMap.toMatrix b b (Matrix.toLin' F) := by
        have hcomp1 : LinearMap.toMatrix b b (Matrix.toLin' F) =
            LinearMap.toMatrix (Pi.basisFun ℂ (Fin (n + 1))) b (LinearMap.id) *
              LinearMap.toMatrix b (Pi.basisFun ℂ (Fin (n + 1))) (Matrix.toLin' F) := by
          rw [← LinearMap.toMatrix_comp b (Pi.basisFun ℂ (Fin (n + 1))) b, LinearMap.id_comp]
        have hcomp2 : LinearMap.toMatrix b (Pi.basisFun ℂ (Fin (n + 1))) (Matrix.toLin' F) =
            LinearMap.toMatrix (Pi.basisFun ℂ (Fin (n + 1))) (Pi.basisFun ℂ (Fin (n + 1)))
                (Matrix.toLin' F) *
              LinearMap.toMatrix b (Pi.basisFun ℂ (Fin (n + 1))) (LinearMap.id) := by
          rw [← LinearMap.toMatrix_comp b (Pi.basisFun ℂ (Fin (n + 1)))
            (Pi.basisFun ℂ (Fin (n + 1))), LinearMap.comp_id]
        rw [hcomp1, hcomp2, hstd, LinearMap.toMatrix_id_eq_basis_toMatrix,
          LinearMap.toMatrix_id_eq_basis_toMatrix, ← Matrix.mul_assoc]
        rfl
      intro i
      rw [hQF₁, LinearMap.toMatrix_apply, hb0, Matrix.toLin'_apply, hv_eig, ← hb0,
        map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        if_neg (Fin.succ_ne_zero i).symm, smul_zero]
    let G : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => F₁ i.succ j.succ
    obtain ⟨R, hR⟩ := ih G
    let P : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ˣ := liftBlockUnit R * Qu⁻¹
    refine ⟨P, ?_⟩
    have hconj : P.1 * F * P⁻¹.1 = liftBlockMatrix R.1 * F₁ * liftBlockMatrix R⁻¹.1 := by
      change (liftBlockMatrix R.1 * Qu⁻¹.1) * F * (Qu.1 * liftBlockMatrix R⁻¹.1) =
        liftBlockMatrix R.1 * (Qu⁻¹.1 * F * Qu.1) * liftBlockMatrix R⁻¹.1
      simp only [Matrix.mul_assoc]
    rw [hconj]
    intro i j hij
    refine Fin.cases (fun hij => absurd hij (Fin.not_lt_zero j)) (fun i' hij => ?_) i hij
    refine Fin.cases (fun _ => ?_) (fun j' hij => ?_) j hij
    · -- row i'.succ, col 0
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftBlockMatrix, Matrix.of_apply,
        Fin.cases_succ, Fin.cases_zero]
      simp only [mul_zero, zero_mul, zero_add, mul_one, Finset.sum_const_zero, add_zero]
      exact Finset.sum_eq_zero fun k _ => by rw [hF₁_col0 k, mul_zero]
    · -- row i'.succ, col j'.succ with j' < i'
      have hij' : j' < i' := Fin.succ_lt_succ_iff.mp hij
      have hval : (liftBlockMatrix R.1 * F₁ * liftBlockMatrix R⁻¹.1) i'.succ j'.succ =
          (R.1 * G * R⁻¹.1) i' j' := by
        simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftBlockMatrix, Matrix.of_apply,
          Fin.cases_succ, Fin.cases_zero, G, zero_mul, mul_zero, zero_add]
      rw [hval]
      exact hR hij'

/-- Formula for the matrix entries of `exteriorSquareFrob T` in `skewBasis n`. -/
private lemma toMatrix_exteriorSquareFrob_apply {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (p q : LexPairs n) :
    LinearMap.toMatrix (skewBasis n) (skewBasis n) (exteriorSquareFrob T) p q =
      T (ofLex p.1).1 (ofLex q.1).1 * T (ofLex p.1).2 (ofLex q.1).2 -
        T (ofLex p.1).1 (ofLex q.1).2 * T (ofLex p.1).2 (ofLex q.1).1 := by
  rw [LinearMap.toMatrix_apply]
  change (T * (skewBasis n q).1 * T.transpose) (ofLex p.1).1 (ofLex p.1).2 = _
  set a := (ofLex p.1).1
  set b := (ofLex p.1).2
  set i := (ofLex q.1).1
  set j := (ofLex q.1).2
  have hbasis_entry : ∀ r s : Fin n,
      (skewBasis n q).1 r s =
        (if r = i ∧ s = j then 1 else 0) - (if r = j ∧ s = i then 1 else 0) := by
    intro r s
    simp only [skewBasis, Module.Basis.map_apply, Pi.basisFun_apply, skewEquiv,
      LinearEquiv.coe_symm_mk, Matrix.of_apply]
    change (if h : r < s then (Pi.single q (1 : ℂ) : LexPairs n → ℂ) ⟨toLex (r, s), h⟩
      else if h' : s < r then -(Pi.single q (1 : ℂ) : LexPairs n → ℂ) ⟨toLex (s, r), h'⟩
      else 0) = _
    by_cases hrs : r < s
    · rw [dif_pos hrs]
      have hne2 : ¬ (r = j ∧ s = i) := by
        rintro ⟨rfl, rfl⟩
        exact lt_asymm hrs q.2
      rw [if_neg hne2, sub_zero]
      by_cases h1 : r = i ∧ s = j
      · rcases h1 with ⟨rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl⟩]
        have heq : (⟨toLex (i, j), hrs⟩ : LexPairs n) = q := by
          exact Subtype.ext (ofLex.injective (Prod.ext rfl rfl))
        rw [heq, Pi.single_eq_same]
      · rw [if_neg h1]
        have hne : (⟨toLex (r, s), hrs⟩ : LexPairs n) ≠ q := by
          intro h
          apply h1
          exact ⟨congrArg (fun x : LexPairs n => (ofLex x.1).1) h,
            congrArg (fun x : LexPairs n => (ofLex x.1).2) h⟩
        rw [Pi.single_eq_of_ne hne]
    · by_cases hsr : s < r
      · rw [dif_neg hrs, dif_pos hsr]
        have hne1 : ¬ (r = i ∧ s = j) := by
          rintro ⟨rfl, rfl⟩
          exact hrs q.2
        rw [if_neg hne1, zero_sub]
        by_cases h2 : r = j ∧ s = i
        · rcases h2 with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩]
          have heq : (⟨toLex (i, j), hsr⟩ : LexPairs n) = q := by
            exact Subtype.ext (ofLex.injective (Prod.ext rfl rfl))
          rw [heq, Pi.single_eq_same]
        · rw [if_neg h2, neg_zero]
          have hne : (⟨toLex (s, r), hsr⟩ : LexPairs n) ≠ q := by
            intro h
            apply h2
            exact ⟨congrArg (fun x : LexPairs n => (ofLex x.1).2) h,
              congrArg (fun x : LexPairs n => (ofLex x.1).1) h⟩
          rw [Pi.single_eq_of_ne hne, neg_zero]
      · rw [dif_neg hrs, dif_neg hsr]
        have hre : r = s := le_antisymm (not_lt.mp hsr) (not_lt.mp hrs)
        subst hre
        have hne1 : ¬ (r = i ∧ r = j) := by
          rintro ⟨rfl, h⟩; exact ne_of_lt q.2 h
        have hne2 : ¬ (r = j ∧ r = i) := by
          rintro ⟨rfl, h⟩; exact ne_of_lt q.2 h.symm
        rw [if_neg hne1, if_neg hne2, sub_self]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hbasis_entry]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hterm1 :
      ∑ x : Fin n, (∑ y : Fin n, T a y * if y = i ∧ x = j then 1 else 0) * T b x =
        T a i * T b j := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro y _ hyi
        simp [hyi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro x _ hxj
      have : ∀ y : Fin n, T a y * (if y = i ∧ x = j then 1 else 0) = 0 := by
        intro y; simp [hxj]
      simp [this]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hterm2 :
      ∑ x : Fin n, (∑ y : Fin n, T a y * if y = j ∧ x = i then 1 else 0) * T b x =
        T a j * T b i := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hyj
        simp [hyj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro x _ hxi
      have : ∀ y : Fin n, T a y * (if y = j ∧ x = i then 1 else 0) = 0 := by
        intro y; simp [hxi]
      simp [this]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hterm1, hterm2]

/-- If $T$ is upper-triangular, the matrix of `exteriorSquareFrob T` in `skewBasis n` is
upper-triangular with respect to the lexicographic order on `LexPairs n`. -/
private lemma toMatrix_exteriorSquareFrob_isUpperTriangular {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) :
    (LinearMap.toMatrix (skewBasis n) (skewBasis n) (exteriorSquareFrob T)).IsUpperTriangular := by
  intro p q hqp
  rw [toMatrix_exteriorSquareFrob_apply]
  have hlex : (ofLex q.1).1 < (ofLex p.1).1 ∨
      ((ofLex q.1).1 = (ofLex p.1).1 ∧ (ofLex q.1).2 < (ofLex p.1).2) :=
    Prod.Lex.lt_iff.mp hqp
  have hterm1 : T (ofLex p.1).1 (ofLex q.1).1 * T (ofLex p.1).2 (ofLex q.1).2 = 0 := by
    rcases hlex with h1 | ⟨_, h2⟩
    · rw [hT h1, zero_mul]
    · rw [hT h2, mul_zero]
  have hterm2 : T (ofLex p.1).1 (ofLex q.1).2 * T (ofLex p.1).2 (ofLex q.1).1 = 0 := by
    have hlt : (ofLex q.1).1 < (ofLex p.1).2 := by
      rcases hlex with h1 | ⟨h1, _⟩
      · exact lt_trans h1 p.2
      · rw [h1]; exact p.2
    rw [hT hlt, mul_zero]
  rw [hterm1, hterm2, sub_self]

/-- Characteristic polynomial of any upper-triangular matrix over a linearly ordered finite type
splits as the product of linear factors from its diagonal. -/
private lemma charpoly_of_isUpperTriangular {ι : Type*} [Fintype ι] [LinearOrder ι]
    {M : Matrix ι ι ℂ} (hM : M.IsUpperTriangular) :
    M.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (M i i)) := by
  rw [Matrix.charpoly]
  have hcm : (Matrix.charmatrix M).IsUpperTriangular := by
    intro i j hji
    have hne : i ≠ j := ne_of_gt hji
    simp only [Matrix.charmatrix_apply_ne M i j hne, hM hji, map_zero, neg_zero]
  rw [Matrix.det_of_isUpperTriangular hcm]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Matrix.charmatrix_apply_eq]

/-- Characteristic polynomial of `sym2H2Frob q T` when `T` is upper-triangular. -/
private lemma sym2H2Frob_charpoly_of_isUpperTriangular {n : ℕ} (q : ℝ)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) :
    (sym2H2Frob q T).charpoly =
      (Polynomial.X - Polynomial.C (q : ℂ)) *
        ∏ p : {p : Fin n × Fin n // p.1 < p.2},
          (Polynomial.X - Polynomial.C (T p.1.1 p.1.1 * T p.1.2 p.1.2)) := by
  rw [sym2H2Frob, LinearMap.charpoly_prodMap]
  have hq_char : ((q : ℂ) • (LinearMap.id : Module.End ℂ ℂ)).charpoly =
      Polynomial.X - Polynomial.C (q : ℂ) := by
    have hmat : LinearMap.toMatrix (Module.Basis.singleton Unit ℂ)
        (Module.Basis.singleton Unit ℂ)
        ((q : ℂ) • (LinearMap.id : Module.End ℂ ℂ)) =
        Matrix.of fun (_ _ : Unit) => (q : ℂ) := by
      ext ⟨⟩ ⟨⟩
      simp [LinearMap.toMatrix_apply]
    rw [← LinearMap.charpoly_toMatrix _ (Module.Basis.singleton Unit ℂ), hmat,
      Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix_apply_eq]
  have hM_char : (exteriorSquareFrob T).charpoly =
      ∏ p : LexPairs n,
        (Polynomial.X - Polynomial.C
          (LinearMap.toMatrix (skewBasis n) (skewBasis n) (exteriorSquareFrob T) p p)) := by
    rw [← LinearMap.charpoly_toMatrix _ (skewBasis n)]
    exact charpoly_of_isUpperTriangular (toMatrix_exteriorSquareFrob_isUpperTriangular hT)
  rw [hq_char, hM_char]
  congr 1
  let e : LexPairs n ≃ {p : Fin n × Fin n // p.1 < p.2} :=
    { toFun := fun p => ⟨ofLex p.1, p.2⟩
      invFun := fun p => ⟨toLex p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.prod_equiv e _ _ fun p => ?_
  rw [toMatrix_exteriorSquareFrob_apply, hT p.2, mul_zero, sub_zero]
  rfl

/-- Part 2: Exact characteristic polynomial factorization for $F$ and `sym2H2Frob q F`. -/
private lemma sym2H2Frob_charpoly_factor (n : ℕ) (q : ℝ) (F : Matrix (Fin n) (Fin n) ℂ) :
    ∃ α : Fin n → ℂ,
      F.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) ∧
      (sym2H2Frob q F).charpoly =
        (Polynomial.X - Polynomial.C (q : ℂ)) *
          ∏ p : {p : Fin n × Fin n // p.1 < p.2},
            (Polynomial.X - Polynomial.C (α p.1.1 * α p.1.2)) := by
  obtain ⟨P, hT⟩ := exists_upperTri_conj n F
  set T := P.1 * F * P⁻¹.1
  refine ⟨fun i => T i i, ?_, ?_⟩
  · have hFchar : F.charpoly = T.charpoly := by
      have h1 : T.charpoly = (P.1 * F * P⁻¹.1).charpoly := rfl
      rw [h1, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        show P⁻¹.1 * P.1 = 1 from P.inv_mul, Matrix.one_mul]
    rw [hFchar, charpoly_of_isUpperTriangular hT]
  · have hext_conj : (exteriorSquareFrob F).charpoly = (exteriorSquareFrob T).charpoly := by
      rw [← LinearEquiv.charpoly_conj (congEquiv P) (exteriorSquareFrob F),
        congEquiv_conj_exteriorSquareFrob]
    have hsym_conj : (sym2H2Frob q F).charpoly = (sym2H2Frob q T).charpoly := by
      rw [sym2H2Frob, sym2H2Frob, LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap,
        hext_conj]
    rw [hsym_conj]
    exact sym2H2Frob_charpoly_of_isUpperTriangular q hT

/-- Characterization of eigenvalues of a matrix via a factored characteristic polynomial. -/
private lemma hasEigenvalue_toLin'_iff_of_charpoly {n : ℕ} {F : Matrix (Fin n) (Fin n) ℂ}
    {α : Fin n → ℂ} (hchar : F.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)))
    (β : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' F) β ↔ ∃ i : Fin n, β = α i := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hchar,
    Polynomial.IsRoot.def, Polynomial.eval_prod]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

/-- Characterization of eigenvalues of `sym2H2Frob q F` via its factored characteristic polynomial. -/
private lemma hasEigenvalue_sym2H2Frob_iff {n : ℕ} {q : ℝ} {F : Matrix (Fin n) (Fin n) ℂ}
    {α : Fin n → ℂ}
    (hchar : (sym2H2Frob q F).charpoly =
      (Polynomial.X - Polynomial.C (q : ℂ)) *
        ∏ p : {p : Fin n × Fin n // p.1 < p.2},
          (Polynomial.X - Polynomial.C (α p.1.1 * α p.1.2)))
    (μ : ℂ) :
    (sym2H2Frob q F).HasEigenvalue μ ↔
      μ = (q : ℂ) ∨ ∃ p : {p : Fin n × Fin n // p.1 < p.2}, μ = α p.1.1 * α p.1.2 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hchar,
    Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, Polynomial.eval_prod]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

/-- Part 3: For $g \ge 2$ and $q > 0$, RH on $H^2(\mathrm{Sym}^2(C))$ is equivalent to RH on $H^1(C)$. -/
private lemma rh_sym2H2_iff_rh_curve (q : ℝ) (hq : 0 < q) (g : ℕ) (hg : 2 ≤ g)
    (F : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ) :
    (∀ μ : ℂ, (sym2H2Frob q F).HasEigenvalue μ → ‖μ‖ = q) ↔
      (∀ β : ℂ, Module.End.HasEigenvalue (Matrix.toLin' F) β → ‖β‖ = Real.sqrt q) := by
  obtain ⟨α, hFchar, hH2char⟩ := sym2H2Frob_charpoly_factor (2 * g) q F
  constructor
  · intro hH2 β hβ
    obtain ⟨i, rfl⟩ := (hasEigenvalue_toLin'_iff_of_charpoly hFchar β).mp hβ
    have hpair : ∀ a b : Fin (2 * g), a ≠ b → ‖α a‖ * ‖α b‖ = q := by
      intro a b hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have heig : (sym2H2Frob q F).HasEigenvalue (α a * α b) :=
          (hasEigenvalue_sym2H2Frob_iff hH2char _).mpr (Or.inr ⟨⟨(a, b), hlt⟩, rfl⟩)
        simpa [norm_mul] using hH2 (α a * α b) heig
      · have heig : (sym2H2Frob q F).HasEigenvalue (α b * α a) :=
          (hasEigenvalue_sym2H2Frob_iff hH2char _).mpr (Or.inr ⟨⟨(b, a), hgt⟩, rfl⟩)
        have h1 : ‖α b‖ * ‖α a‖ = q := by simpa [norm_mul] using hH2 (α b * α a) heig
        linarith
    have h3 : 3 ≤ 2 * g := by omega
    let e0 : Fin (2 * g) := ⟨0, by omega⟩
    let e1 : Fin (2 * g) := ⟨1, by omega⟩
    let e2 : Fin (2 * g) := ⟨2, by omega⟩
    have h01 : e0 ≠ e1 := by simp [e0, e1]
    have h02 : e0 ≠ e2 := by simp [e0, e2]
    have h12 : e1 ≠ e2 := by simp [e1, e2]
    obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin (2 * g), i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      by_cases hi0 : i = e0
      · exact ⟨e1, e2, hi0 ▸ h01, hi0 ▸ h02, h12⟩
      · by_cases hi1 : i = e1
        · exact ⟨e0, e2, hi1 ▸ h01.symm, hi1 ▸ h12, h02⟩
        · exact ⟨e0, e1, hi0, hi1, h01⟩
    have h1 : ‖α i‖ * ‖α j‖ = q := hpair i j hij
    have h2 : ‖α i‖ * ‖α k‖ = q := hpair i k hik
    have h3' : ‖α j‖ * ‖α k‖ = q := hpair j k hjk
    have hsq : ‖α i‖ ^ 2 * q = q * q := by
      calc ‖α i‖ ^ 2 * q = (‖α i‖ * ‖α i‖) * (‖α j‖ * ‖α k‖) := by rw [sq, h3']
        _ = (‖α i‖ * ‖α j‖) * (‖α i‖ * ‖α k‖) := by ring
        _ = q * q := by rw [h1, h2]
    have hnorm_sq : ‖α i‖ ^ 2 = q := mul_right_cancel₀ (ne_of_gt hq) hsq
    have hsqrt : Real.sqrt (‖α i‖ ^ 2) = Real.sqrt q := congrArg Real.sqrt hnorm_sq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  · intro hC μ hμ
    rcases (hasEigenvalue_sym2H2Frob_iff hH2char μ).mp hμ with rfl | ⟨p, rfl⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hq)]
    · have ha : ‖α p.1.1‖ = Real.sqrt q :=
        hC (α p.1.1) ((hasEigenvalue_toLin'_iff_of_charpoly hFchar _).mpr ⟨p.1.1, rfl⟩)
      have hb : ‖α p.1.2‖ = Real.sqrt q :=
        hC (α p.1.2) ((hasEigenvalue_toLin'_iff_of_charpoly hFchar _).mpr ⟨p.1.2, rfl⟩)
      rw [norm_mul, ha, hb, Real.mul_self_sqrt (le_of_lt hq)]

/-- Part 4a: Sharpness at $g = 1$ — for every $q > 1$, $\mathrm{diag}(q, 1)$ satisfies
$H^2(\mathrm{Sym}^2(E))$-RH yet fails $H^1(E)$-RH. -/
private lemma genus_one_sharpness (q : ℝ) (hq : 1 < q) :
    ∃ F : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ μ : ℂ, (sym2H2Frob q F).HasEigenvalue μ → ‖μ‖ = q) ∧
      ∃ α : ℂ, Module.End.HasEigenvalue (Matrix.toLin' F) α ∧ ‖α‖ ≠ Real.sqrt q := by
  let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(q : ℂ), 1]
  have hF_ut : F.IsUpperTriangular := by
    intro i j hji
    have hne : i ≠ j := ne_of_gt hji
    exact Matrix.diagonal_apply_ne _ hne
  let α : Fin 2 → ℂ := fun i => F i i
  have hF_char : F.charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (α i)) :=
    charpoly_of_isUpperTriangular hF_ut
  have hH2_char : (sym2H2Frob q F).charpoly =
      (Polynomial.X - Polynomial.C (q : ℂ)) *
        ∏ p : {p : Fin 2 × Fin 2 // p.1 < p.2},
          (Polynomial.X - Polynomial.C (α p.1.1 * α p.1.2)) :=
    sym2H2Frob_charpoly_of_isUpperTriangular q hF_ut
  refine ⟨F, ?_, (q : ℂ), ?_, ?_⟩
  · intro μ hμ
    rcases (hasEigenvalue_sym2H2Frob_iff (α := α) hH2_char μ).mp hμ with rfl | ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    · fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · simp [α, F, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ q)]
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
  · exact (hasEigenvalue_toLin'_iff_of_charpoly (α := α) hF_char (q : ℂ)).mpr ⟨0, by simp [α, F]⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    intro h
    have hsq : q ^ 2 = (Real.sqrt q) ^ 2 := congrArg (fun x : ℝ => x ^ 2) h
    rw [Real.sq_sqrt (by linarith)] at hsq
    nlinarith

/-- Part 4b: Resolution for arbitrary genus $g$ (including $g = 1$) via a Frobenius-equivariant
injection into $H^1(C')$ with $g' \ge 2$. -/
private lemma rh_sym2H2_via_cover (q : ℝ) (hq : 0 < q) (g g' : ℕ) (hg' : 2 ≤ g')
    (F : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ)
    (F' : Matrix (Fin (2 * g')) (Fin (2 * g')) ℂ)
    (ι : (Fin (2 * g) → ℂ) →ₗ[ℂ] (Fin (2 * g') → ℂ))
    (hι_inj : Function.Injective ι)
    (hι_comm : ι.comp (Matrix.toLin' F) = (Matrix.toLin' F').comp ι)
    (hH2' : ∀ μ : ℂ, (sym2H2Frob q F').HasEigenvalue μ → ‖μ‖ = q)
    (α : ℂ) (hα : Module.End.HasEigenvalue (Matrix.toLin' F) α) :
    ‖α‖ = Real.sqrt q := by
  obtain ⟨v, hv_mem, hv_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hα
  have hv_eig : (Matrix.toLin' F) v = α • v := Module.End.mem_eigenspace_iff.mp hv_mem
  have hιv_ne : ι v ≠ 0 := by
    intro h0
    exact hv_ne (hι_inj (by rw [h0, map_zero]))
  have hιv_eig : (Matrix.toLin' F') (ι v) = α • ι v := by
    calc (Matrix.toLin' F') (ι v) = ((Matrix.toLin' F').comp ι) v := rfl
      _ = (ι.comp (Matrix.toLin' F)) v := by rw [← hι_comm]
      _ = ι (α • v) := by rw [LinearMap.comp_apply, hv_eig]
      _ = α • ι v := map_smul ι α v
  have hα' : Module.End.HasEigenvalue (Matrix.toLin' F') α :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hιv_eig, hιv_ne⟩
  exact ((rh_sym2H2_iff_rh_curve q hq g' hg' F').mp hH2') α hα'

/-- Powers of an upper-triangular matrix remain upper-triangular with diagonal entries raised to
the $m$-th power. -/
private lemma pow_isUpperTriangular_and_diag {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) (m : ℕ) :
    (T ^ m).IsUpperTriangular ∧ ∀ i : Fin n, (T ^ m) i i = (T i i) ^ m := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i j hji
      have hne : i ≠ j := ne_of_gt hji
      exact Matrix.one_apply_ne hne
    · intro i; simp
  | succ m ih =>
    rcases ih with ⟨hTm, hdiag⟩
    rw [pow_succ]
    refine ⟨?_, ?_⟩
    · intro i j hji
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k < i
      · rw [hTm hki, zero_mul]
      · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
        rw [hT hjk, mul_zero]
    · intro i
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hdiag i, pow_succ]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hTm hlt, zero_mul]
        · rw [hT hgt, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Part 5: Weil/Lefschetz trace bound from $H^2(\mathrm{Sym}^2(C))$-RH for $g \ge 2$. -/
private lemma rh_sym2H2_implies_trace_bound (q : ℝ) (hq : 0 < q) (g : ℕ) (hg : 2 ≤ g)
    (F : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ)
    (hH2 : ∀ μ : ℂ, (sym2H2Frob q F).HasEigenvalue μ → ‖μ‖ = q) (m : ℕ) :
    ‖(F ^ m).trace‖ ≤ (2 * g : ℝ) * (Real.sqrt q) ^ m := by
  have hC : ∀ β : ℂ, Module.End.HasEigenvalue (Matrix.toLin' F) β → ‖β‖ = Real.sqrt q :=
    (rh_sym2H2_iff_rh_curve q hq g hg F).mp hH2
  obtain ⟨P, hT⟩ := exists_upperTri_conj (2 * g) F
  set T := P.1 * F * P⁻¹.1
  have hFchar : F.charpoly = ∏ i : Fin (2 * g), (Polynomial.X - Polynomial.C (T i i)) := by
    have h1 : F.charpoly = T.charpoly := by
      have h2 : T.charpoly = (P.1 * F * P⁻¹.1).charpoly := rfl
      rw [h2, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        show P⁻¹.1 * P.1 = 1 from P.inv_mul, Matrix.one_mul]
    rw [h1, charpoly_of_isUpperTriangular hT]
  have hTpow : T ^ m = P.1 * F ^ m * P⁻¹.1 := by
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      calc P.1 * F ^ m * P⁻¹.1 * (P.1 * F * P⁻¹.1)
          = P.1 * F ^ m * (P⁻¹.1 * P.1) * F * P⁻¹.1 := by simp only [Matrix.mul_assoc]
        _ = P.1 * F ^ m * 1 * F * P⁻¹.1 := by rw [show P⁻¹.1 * P.1 = 1 from P.inv_mul]
        _ = P.1 * (F ^ m * F) * P⁻¹.1 := by simp [Matrix.mul_assoc]
  have htr : (F ^ m).trace = (T ^ m).trace := by
    rw [hTpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show P⁻¹.1 * P.1 = 1 from P.inv_mul, Matrix.one_mul]
  rw [htr, Matrix.trace]
  calc ‖∑ i : Fin (2 * g), (T ^ m) i i‖
      ≤ ∑ i : Fin (2 * g), ‖(T ^ m) i i‖ := norm_sum_le _ _
    _ = ∑ _i : Fin (2 * g), (Real.sqrt q) ^ m := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(pow_isUpperTriangular_and_diag hT m).2 i, norm_pow]
      have hi : ‖T i i‖ = Real.sqrt q :=
        hC (T i i) ((hasEigenvalue_toLin'_iff_of_charpoly hFchar _).mpr ⟨i, rfl⟩)
      rw [hi]
    _ = (2 * g : ℝ) * (Real.sqrt q) ^ m := by
      simp [Finset.sum_const, nsmul_eq_mul]

end OMA.P_mo_9697

/-- Complete proof of `OMA.S_mo_9697.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_9697.main :=
  ⟨OMA.P_mo_9697.betti_non_split,
   fun n q F => ⟨OMA.P_mo_9697.finrank_prod_skewSubmodule n,
     OMA.P_mo_9697.sym2H2Frob_charpoly_factor n q F⟩,
   OMA.P_mo_9697.rh_sym2H2_iff_rh_curve,
   ⟨OMA.P_mo_9697.genus_one_sharpness, OMA.P_mo_9697.rh_sym2H2_via_cover⟩,
   OMA.P_mo_9697.rh_sym2H2_implies_trace_bound⟩
