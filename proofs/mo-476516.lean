import OMAStatements.S_mo_476516
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace OMA.S_mo_476516

open scoped Matrix

/-! ### Part 1: Path-connectedness of `LinearSurj n m` for `m < n` -/

private abbrev GLPos (n : ℕ) : Type :=
  { B : Matrix (Fin n) (Fin n) ℝ // 0 < B.det }

private theorem glPos_det_ne_zero {n : ℕ} (B : GLPos n) : B.1.det ≠ 0 :=
  ne_of_gt B.2

private theorem glPos_surjective {n : ℕ} (B : GLPos n) : Function.Surjective B.1.mulVecLin := by
  intro y
  have hunit : IsUnit B.1.det := isUnit_iff_ne_zero.mpr (glPos_det_ne_zero B)
  refine ⟨B.1⁻¹.mulVec y, ?_⟩
  change B.1.mulVec (B.1⁻¹.mulVec y) = y
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B.1 hunit, Matrix.one_mulVec]

private def restrictRows {n m : ℕ} (hm : m ≤ n) (B : GLPos n) : LinearSurj n m :=
  ⟨fun r c => B.1 (Fin.castLE hm r) c, by
    intro y
    let y' : Fin n → ℝ := fun k => if h : k.1 < m then y ⟨k.1, h⟩ else 0
    obtain ⟨x, hx⟩ := glPos_surjective B y'
    refine ⟨x, ?_⟩
    funext r
    have hmul : (B.1.mulVec x) (Fin.castLE hm r) = y' (Fin.castLE hm r) :=
      congrFun hx (Fin.castLE hm r)
    change ∑ c : Fin n, B.1 (Fin.castLE hm r) c * x c = y r
    simpa [Matrix.mulVec, dotProduct, y', r.2] using hmul⟩

private theorem continuous_restrictRows {n m : ℕ} (hm : m ≤ n) :
    Continuous (restrictRows (n := n) (m := m) hm) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun r => continuous_pi fun c => ?_
  exact (continuous_apply c).comp ((continuous_apply (Fin.castLE hm r)).comp continuous_subtype_val)

private theorem rows_linearIndependent {n m : ℕ} (A : LinearSurj n m) :
    LinearIndependent ℝ (fun r : Fin m => fun c : Fin n => A.1 r c) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨x, hx⟩ := A.2 g
  have hsum : ∑ r : Fin m, g r * g r = 0 := by
    have hdot : ∑ r : Fin m, g r * (A.1.mulVec x r) = 0 := by
      calc ∑ r : Fin m, g r * (A.1.mulVec x r)
          = ∑ r : Fin m, g r * (∑ c : Fin n, A.1 r c * x c) := by rfl
        _ = ∑ r : Fin m, ∑ c : Fin n, g r * (A.1 r c * x c) := by
            refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
        _ = ∑ c : Fin n, ∑ r : Fin m, g r * (A.1 r c * x c) := Finset.sum_comm
        _ = ∑ c : Fin n, (∑ r : Fin m, g r * A.1 r c) * x c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ c : Fin n, 0 * x c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have hgc : (∑ r : Fin m, g r • fun k : Fin n => A.1 r k) c = 0 := congrFun hg c
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrArg (· * x c) hgc
        _ = 0 := by simp
    have hmul : A.1.mulVec x = g := hx
    simpa [hmul] using hdot
  intro r
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ g k * g k :=
    fun k _ => mul_self_nonneg (g k)
  have hzero : g r * g r = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum r (Finset.mem_univ r)
  exact mul_self_eq_zero.mp hzero

private theorem extend_linearIndependent_step {n m : ℕ} (hm : m < n)
    (v : Fin m → (Fin n → ℝ)) (hv : LinearIndependent ℝ v) :
    ∃ w : Fin (m + 1) → (Fin n → ℝ),
      LinearIndependent ℝ w ∧ ∀ r : Fin m, w (Fin.castSucc r) = v r := by
  have hlt : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [finrank_span_eq_card hv, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin]
    exact hm
  have hne : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, u ∉ Submodule.span ℝ (Set.range v) := by
    by_contra hall
    push Not at hall
    exact hne (Submodule.eq_top_iff'.mpr hall)
  refine ⟨Fin.snoc v u, ?_, fun r => by simp [Fin.snoc_castSucc]⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hlast : c (Fin.last m) = 0 := by
    by_contra hne0
    have hmem : u ∈ Submodule.span ℝ (Set.range v) := by
      have hcomb : c (Fin.last m) • u = - ∑ r : Fin m, c (Fin.castSucc r) • v r := by
        rw [Fin.sum_univ_castSucc] at hc
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
        exact eq_neg_of_add_eq_zero_right hc
      have hu_eq : u = (c (Fin.last m))⁻¹ • (- ∑ r : Fin m, c (Fin.castSucc r) • v r) := by
        rw [← hcomb, inv_smul_smul₀ hne0]
      rw [hu_eq]
      refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ => ?_))
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    exact hu hmem
  have hrest : ∑ r : Fin m, c (Fin.castSucc r) • v r = 0 := by
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hlast, zero_smul, add_zero] at hc
    exact hc
  have hc_cast : ∀ r : Fin m, c (Fin.castSucc r) = 0 :=
    (Fintype.linearIndependent_iff.mp hv) (fun r => c (Fin.castSucc r)) hrest
  intro k
  refine Fin.lastCases hlast (fun r => hc_cast r) k

private theorem extend_linearIndependent {n : ℕ} :
    ∀ (k m : ℕ) (hkm : m + k = n) (v : Fin m → (Fin n → ℝ)),
      LinearIndependent ℝ v →
      ∃ B : Matrix (Fin n) (Fin n) ℝ,
        LinearIndependent ℝ (fun r : Fin n => fun c : Fin n => B r c) ∧
        ∀ r : Fin m, ∀ c : Fin n, B (Fin.castLE (by omega) r) c = v r c := by
  intro k
  induction k with
  | zero =>
    intro m hkm v hv
    subst hkm
    refine ⟨fun r c => v r c, hv, fun r c => rfl⟩
  | succ k ih =>
    intro m hkm v hv
    obtain ⟨w, hw, hweq⟩ := extend_linearIndependent_step (by omega) v hv
    obtain ⟨B, hBli, hBeq⟩ := ih (m + 1) (by omega) w hw
    refine ⟨B, hBli, fun r c => ?_⟩
    have h1 := hBeq (Fin.castSucc r) c
    have h2 : Fin.castLE (by omega : m + 1 ≤ n) (Fin.castSucc r) = Fin.castLE (by omega : m ≤ n) r := by
      ext; rfl
    rw [h2] at h1
    rw [h1, hweq r]

private theorem lift_to_glPos {n m : ℕ} (hm : m < n) (A : LinearSurj n m) :
    ∃ B : GLPos n, restrictRows hm.le B = A := by
  obtain ⟨B₀, hB₀li, hB₀eq⟩ :=
    extend_linearIndependent (n - m) m (by omega) (fun r c => A.1 r c) (rows_linearIndependent A)
  have hdet0 : B₀.det ≠ 0 := by
    have hinj : Function.Injective B₀ᵀ.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hlin : ∑ r : Fin n, c r • (fun k : Fin n => B₀ r k) = 0 := by
        funext k
        have hk : (B₀ᵀ.mulVec c) k = 0 := congrFun hc k
        have hk' : ∑ r : Fin n, c r * B₀ r k = 0 := by
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hk
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk'
      exact funext ((Fintype.linearIndependent_iff.mp hB₀li) c hlin)
    have hsurj : Function.Surjective B₀ᵀ.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    let E : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective B₀ᵀ.mulVecLin ⟨hinj, hsurj⟩
    let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' E.symm.toLinearMap
    have hmul1 : M * B₀ᵀ = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      simp only [M, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
        Matrix.toLin'_one, LinearMap.id_apply]
      exact E.symm_apply_apply x
    intro hzero
    have hdet1 : (M * B₀ᵀ).det = 1 := by rw [hmul1, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, hzero, mul_zero] at hdet1
    norm_num at hdet1
  rcases lt_or_gt_of_ne hdet0 with hneg | hpos
  · let lastIdx : Fin n := ⟨n - 1, by omega⟩
    let D : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (fun r : Fin n => if r = lastIdx then (-1 : ℝ) else 1)
    have hDdet : D.det = -1 := by
      rw [Matrix.det_diagonal]
      have hprod : (∏ r : Fin n, if r = lastIdx then (-1 : ℝ) else 1) = -1 := by
        rw [Finset.prod_ite_eq']
        simp
      exact hprod
    let B : GLPos n := ⟨D * B₀, by rw [Matrix.det_mul, hDdet]; linarith⟩
    refine ⟨B, Subtype.ext ?_⟩
    funext r c
    change (D * B₀) (Fin.castLE hm.le r) c = A.1 r c
    have hne : Fin.castLE hm.le r ≠ lastIdx := by
      intro heq
      have hval : r.1 = n - 1 := congrArg Fin.val heq
      omega
    simp [D, Matrix.diagonal_mul, hne, hB₀eq r c]
  · refine ⟨⟨B₀, hpos⟩, Subtype.ext ?_⟩
    funext r c
    exact hB₀eq r c

private theorem joined_mul_transvection_left {n : ℕ} (B : GLPos n) (i j : Fin n) (hij : i ≠ j)
    (c : ℝ) :
    JoinedIn (Set.univ : Set (GLPos n)) B
      ⟨Matrix.transvection i j c * B.1, by
        rw [Matrix.det_mul, Matrix.det_transvection_of_ne i j hij c, one_mul]; exact B.2⟩ := by
  refine ⟨{
    toFun := fun t => ⟨Matrix.transvection i j ((t : ℝ) * c) * B.1, by
      rw [Matrix.det_mul, Matrix.det_transvection_of_ne i j hij ((t : ℝ) * c), one_mul]
      exact B.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.matrix_mul ?_ continuous_const
      refine continuous_pi fun r => continuous_pi fun k => ?_
      change Continuous fun t : unitInterval =>
        ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i j ((t : ℝ) * c)) r k
      by_cases h : r = i ∧ k = j
      · rcases h with ⟨rfl, rfl⟩
        simp only [Matrix.add_apply, Matrix.single_apply, and_self, ↓reduceIte]
        exact continuous_const.add (continuous_subtype_val.mul continuous_const)
      · have hne : ¬ (i = r ∧ j = k) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
        simp only [Matrix.add_apply, Matrix.single_apply, hne, ↓reduceIte, add_zero]
        exact continuous_const
    source' := by
      ext r k
      simp [Matrix.transvection]
    target' := by
      ext r k
      simp [Matrix.transvection]
  }, fun _ => Set.mem_univ _⟩

private theorem joined_mul_transvection_right {n : ℕ} (B : GLPos n) (i j : Fin n) (hij : i ≠ j)
    (c : ℝ) :
    JoinedIn (Set.univ : Set (GLPos n)) B
      ⟨B.1 * Matrix.transvection i j c, by
        rw [Matrix.det_mul, Matrix.det_transvection_of_ne i j hij c, mul_one]; exact B.2⟩ := by
  refine ⟨{
    toFun := fun t => ⟨B.1 * Matrix.transvection i j ((t : ℝ) * c), by
      rw [Matrix.det_mul, Matrix.det_transvection_of_ne i j hij ((t : ℝ) * c), mul_one]
      exact B.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.matrix_mul continuous_const ?_
      refine continuous_pi fun r => continuous_pi fun k => ?_
      change Continuous fun t : unitInterval =>
        ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i j ((t : ℝ) * c)) r k
      by_cases h : r = i ∧ k = j
      · rcases h with ⟨rfl, rfl⟩
        simp only [Matrix.add_apply, Matrix.single_apply, and_self, ↓reduceIte]
        exact continuous_const.add (continuous_subtype_val.mul continuous_const)
      · have hne : ¬ (i = r ∧ j = k) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
        simp only [Matrix.add_apply, Matrix.single_apply, hne, ↓reduceIte, add_zero]
        exact continuous_const
    source' := by
      ext r k
      simp [Matrix.transvection]
    target' := by
      ext r k
      simp [Matrix.transvection]
  }, fun _ => Set.mem_univ _⟩

private theorem transvection_mul_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (r k : Fin n) :
    (Matrix.transvection i j c * M) r k = if r = i then M i k + c * M j k else M r k := by
  rw [Matrix.transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  by_cases hr : r = i
  · subst hr
    simp only [↓reduceIte]
    have hsum : ∑ l : Fin n, Matrix.single r j c r l * M l k = c * M j k := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [hlj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum]
  · simp only [hr, ↓reduceIte]
    have hsum : ∑ l : Fin n, Matrix.single i j c r l * M l k = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : i ≠ r := fun h => hr h.symm
      simp [hne]
    rw [hsum, add_zero]

private theorem mul_transvection_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (r k : Fin n) :
    (M * Matrix.transvection i j c) r k = if k = j then M r j + M r i * c else M r k := by
  rw [Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  by_cases hk : k = j
  · subst hk
    simp only [↓reduceIte]
    have hsum : ∑ l : Fin n, M r l * Matrix.single i k c l k = M r i * c := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        simp [hli.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
  · simp only [hk, ↓reduceIte]
    have hsum : ∑ l : Fin n, M r l * Matrix.single i j c l k = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : j ≠ k := fun h => hk h.symm
      simp [hne]
    rw [hsum, add_zero]

private theorem joined_signed_swap_left {n : ℕ} (B : GLPos n) (i j : Fin n) (hij : i ≠ j) :
    ∃ B' : GLPos n, JoinedIn (Set.univ : Set (GLPos n)) B B' ∧
      (∀ k : Fin n, B'.1 i k = B.1 j k) ∧
      (∀ k : Fin n, B'.1 j k = -B.1 i k) ∧
      (∀ r k : Fin n, r ≠ i → r ≠ j → B'.1 r k = B.1 r k) := by
  have hji : j ≠ i := hij.symm
  let B1 : GLPos n := ⟨Matrix.transvection i j 1 * B.1, by
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne i j hij 1, one_mul]; exact B.2⟩
  let B2 : GLPos n := ⟨Matrix.transvection j i (-1) * B1.1, by
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne j i hji (-1), one_mul]; exact B1.2⟩
  let B3 : GLPos n := ⟨Matrix.transvection i j 1 * B2.1, by
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne i j hij 1, one_mul]; exact B2.2⟩
  have h01 : JoinedIn Set.univ B B1 := joined_mul_transvection_left B i j hij 1
  have h12 : JoinedIn Set.univ B1 B2 := joined_mul_transvection_left B1 j i hji (-1)
  have h23 : JoinedIn Set.univ B2 B3 := joined_mul_transvection_left B2 i j hij 1
  refine ⟨B3, h01.trans (h12.trans h23), ?_, ?_, ?_⟩
  · intro k
    simp only [B3, B2, B1, transvection_mul_apply _ _ hij, transvection_mul_apply _ _ hji,
      ↓reduceIte, hij, hji]
    ring
  · intro k
    simp only [B3, B2, B1, transvection_mul_apply _ _ hij, transvection_mul_apply _ _ hji,
      ↓reduceIte, hji]
    ring
  · intro r k hri hrj
    simp only [B3, B2, B1, transvection_mul_apply _ _ hij, transvection_mul_apply _ _ hji,
      hri, hrj, ↓reduceIte]

private theorem joined_neg_two_rows {n : ℕ} (B : GLPos n) (i j : Fin n) (hij : i ≠ j) :
    ∃ B' : GLPos n, JoinedIn (Set.univ : Set (GLPos n)) B B' ∧
      (∀ k : Fin n, B'.1 i k = -B.1 i k) ∧
      (∀ k : Fin n, B'.1 j k = -B.1 j k) ∧
      (∀ r k : Fin n, r ≠ i → r ≠ j → B'.1 r k = B.1 r k) := by
  have hji : j ≠ i := hij.symm
  let B1 : GLPos n := ⟨Matrix.transvection i j 1 * B.1, by
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne i j hij 1, one_mul]; exact B.2⟩
  let B2 : GLPos n := ⟨Matrix.transvection j i (-2) * B1.1, by
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne j i hji (-2), one_mul]; exact B1.2⟩
  let B3 : GLPos n := ⟨Matrix.transvection i j 1 * B2.1, by
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne i j hij 1, one_mul]; exact B2.2⟩
  let B4 : GLPos n := ⟨Matrix.transvection j i (-2) * B3.1, by
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne j i hji (-2), one_mul]; exact B3.2⟩
  have h01 := joined_mul_transvection_left B i j hij 1
  have h12 := joined_mul_transvection_left B1 j i hji (-2)
  have h23 := joined_mul_transvection_left B2 i j hij 1
  have h34 := joined_mul_transvection_left B3 j i hji (-2)
  refine ⟨B4, h01.trans (h12.trans (h23.trans h34)), ?_, ?_, ?_⟩
  · intro k
    simp only [B4, B3, B2, B1, transvection_mul_apply _ _ hij, transvection_mul_apply _ _ hji,
      ↓reduceIte, hij, hji]
    ring
  · intro k
    simp only [B4, B3, B2, B1, transvection_mul_apply _ _ hij, transvection_mul_apply _ _ hji,
      ↓reduceIte, hij, hji]
    ring
  · intro r k hri hrj
    simp only [B4, B3, B2, B1, transvection_mul_apply _ _ hij, transvection_mul_apply _ _ hji,
      hri, hrj, ↓reduceIte]

private theorem clear_col_below {n : ℕ} (k : Fin n) :
    ∀ (l : ℕ) (B : GLPos n),
      B.1 k k ≠ 0 →
      (∀ r c : Fin n, (r.1 < k.1 ∨ c.1 < k.1) → r ≠ c → B.1 r c = 0) →
      (∀ r : Fin n, k.1 < r.1 → r.1 < l → B.1 r k = 0) →
      ∃ B' : GLPos n, JoinedIn (Set.univ : Set (GLPos n)) B B' ∧
        B'.1 k k ≠ 0 ∧
        (∀ r c : Fin n, (r.1 < k.1 ∨ c.1 < k.1) → r ≠ c → B'.1 r c = 0) ∧
        (∀ r : Fin n, k.1 < r.1 → B'.1 r k = 0) := by
  intro l
  have hrec : ∀ d : ℕ, ∀ B : GLPos n,
      B.1 k k ≠ 0 →
      (∀ r c : Fin n, (r.1 < k.1 ∨ c.1 < k.1) → r ≠ c → B.1 r c = 0) →
      (∀ r : Fin n, k.1 < r.1 → r.1 < n - d → B.1 r k = 0) →
      ∃ B' : GLPos n, JoinedIn (Set.univ : Set (GLPos n)) B B' ∧
        B'.1 k k ≠ 0 ∧
        (∀ r c : Fin n, (r.1 < k.1 ∨ c.1 < k.1) → r ≠ c → B'.1 r c = 0) ∧
        (∀ r : Fin n, k.1 < r.1 → B'.1 r k = 0) := by
    intro d
    induction d with
    | zero =>
      intro B hkk hprev hclr
      refine ⟨B, JoinedIn.refl (Set.mem_univ B), hkk, hprev, fun r hr => hclr r hr (by omega)⟩
    | succ d ih =>
      intro B hkk hprev hclr
      by_cases hlt : n - (d + 1) < n
      · let idx : Fin n := ⟨n - (d + 1), hlt⟩
        by_cases hgt : k.1 < idx.1
        · have hne : idx ≠ k := fun h => by subst h; exact lt_irrefl _ hgt
          let cval : ℝ := -(B.1 idx k / B.1 k k)
          let B1 : GLPos n := ⟨Matrix.transvection idx k cval * B.1, by
            rw [Matrix.det_mul, Matrix.det_transvection_of_ne idx k hne cval, one_mul]; exact B.2⟩
          have hj1 := joined_mul_transvection_left B idx k hne cval
          have hkk1 : B1.1 k k ≠ 0 := by
            simpa [B1, transvection_mul_apply idx k hne cval, hne.symm] using hkk
          have hprev1 : ∀ r c : Fin n, (r.1 < k.1 ∨ c.1 < k.1) → r ≠ c → B1.1 r c = 0 := by
            intro r c hrc hne_rc
            rw [show B1.1 r c = (Matrix.transvection idx k cval * B.1) r c from rfl,
                transvection_mul_apply idx k hne cval]
            by_cases hri : r = idx
            · subst hri
              simp only [↓reduceIte]
              have hc_lt : c.1 < k.1 := by
                rcases hrc with hr_lt | hc_lt
                · omega
                · exact hc_lt
              have h1 : B.1 idx c = 0 := hprev idx c (Or.inr hc_lt) hne_rc
              have h2 : B.1 k c = 0 := hprev k c (Or.inr hc_lt) (fun h => by subst h; omega)
              rw [h1, h2, mul_zero, add_zero]
            · simp only [hri, ↓reduceIte]
              exact hprev r c hrc hne_rc
          have hclr1 : ∀ r : Fin n, k.1 < r.1 → r.1 < n - d → B1.1 r k = 0 := by
            intro r hr1 hr2
            rw [show B1.1 r k = (Matrix.transvection idx k cval * B.1) r k from rfl,
                transvection_mul_apply idx k hne cval]
            by_cases hri : r = idx
            · subst hri
              simp only [↓reduceIte, cval]
              field_simp [hkk]
              ring
            · simp only [hri, ↓reduceIte]
              have hr_lt : r.1 < n - (d + 1) := by
                have hne_val : r.1 ≠ n - (d + 1) := fun h => hri (Fin.ext h)
                omega
              exact hclr r hr1 hr_lt
          obtain ⟨B', hj2, hkk', hprev', hclr'⟩ := ih B1 hkk1 hprev1 hclr1
          exact ⟨B', hj1.trans hj2, hkk', hprev', hclr'⟩
        · refine ih B hkk hprev (fun r hr1 hr2 => hclr r hr1 (by dsimp only [idx] at hgt; omega))
      · refine ih B hkk hprev (fun r hr1 hr2 => hclr r hr1 (by omega))
  intro B hkk hprev hclr
  exact hrec (n - l) B hkk hprev (fun r hr1 hr2 => hclr r hr1 (by omega))

private theorem clear_row_right {n : ℕ} (k : Fin n) :
    ∀ (B : GLPos n),
      B.1 k k ≠ 0 →
      (∀ r c : Fin n, (r.1 < k.1 ∨ c.1 < k.1) → r ≠ c → B.1 r c = 0) →
      (∀ r : Fin n, k.1 < r.1 → B.1 r k = 0) →
      ∃ B' : GLPos n, JoinedIn (Set.univ : Set (GLPos n)) B B' ∧
        (∀ r c : Fin n, (r.1 < k.1 + 1 ∨ c.1 < k.1 + 1) → r ≠ c → B'.1 r c = 0) := by
  have hrec : ∀ d : ℕ, ∀ B : GLPos n,
      B.1 k k ≠ 0 →
      (∀ r c : Fin n, (r.1 < k.1 ∨ c.1 < k.1) → r ≠ c → B.1 r c = 0) →
      (∀ r : Fin n, k.1 < r.1 → B.1 r k = 0) →
      (∀ c : Fin n, k.1 < c.1 → c.1 < n - d → B.1 k c = 0) →
      ∃ B' : GLPos n, JoinedIn (Set.univ : Set (GLPos n)) B B' ∧
        (∀ r c : Fin n, (r.1 < k.1 + 1 ∨ c.1 < k.1 + 1) → r ≠ c → B'.1 r c = 0) := by
    intro d
    induction d with
    | zero =>
      intro B _ hprev hcol hrow
      refine ⟨B, JoinedIn.refl (Set.mem_univ B), ?_⟩
      intro r c hrc hne
      by_cases h1 : r.1 < k.1 ∨ c.1 < k.1
      · exact hprev r c h1 hne
      · push Not at h1
        rcases hrc with hr | hc
        · have hrk : r = k := Fin.ext (by omega)
          rw [hrk]
          have hck : k.1 < c.1 := by
            have hne_val : k.1 ≠ c.1 := fun h => hne (hrk.trans (Fin.ext h))
            omega
          exact hrow c hck (by omega)
        · have hck : c = k := Fin.ext (by omega)
          rw [hck]
          have hrk : k.1 < r.1 := by
            have hne_val : r.1 ≠ k.1 := fun h => hne ((Fin.ext h).trans hck.symm)
            omega
          exact hcol r hrk
    | succ d ih =>
      intro B hkk hprev hcol hrow
      by_cases hlt : n - (d + 1) < n
      · let idx : Fin n := ⟨n - (d + 1), hlt⟩
        by_cases hgt : k.1 < idx.1
        · have hne : k ≠ idx := fun h => by subst h; exact lt_irrefl _ hgt
          let cval : ℝ := -(B.1 k idx / B.1 k k)
          let B1 : GLPos n := ⟨B.1 * Matrix.transvection k idx cval, by
            rw [Matrix.det_mul, Matrix.det_transvection_of_ne k idx hne cval, mul_one]; exact B.2⟩
          have hj1 := joined_mul_transvection_right B k idx hne cval
          have hkk1 : B1.1 k k ≠ 0 := by
            simpa [B1, mul_transvection_apply k idx hne cval, hne] using hkk
          have hprev1 : ∀ r c : Fin n, (r.1 < k.1 ∨ c.1 < k.1) → r ≠ c → B1.1 r c = 0 := by
            intro r c hrc hne_rc
            rw [show B1.1 r c = (B.1 * Matrix.transvection k idx cval) r c from rfl,
                mul_transvection_apply k idx hne cval]
            by_cases hci : c = idx
            · subst hci
              simp only [↓reduceIte]
              have hr_lt : r.1 < k.1 := by
                rcases hrc with hr_lt | hc_lt
                · exact hr_lt
                · omega
              have h1 : B.1 r idx = 0 := hprev r idx (Or.inl hr_lt) hne_rc
              have h2 : B.1 r k = 0 := hprev r k (Or.inl hr_lt) (fun h => by subst h; omega)
              rw [h1, h2, zero_mul, add_zero]
            · simp only [hci, ↓reduceIte]
              exact hprev r c hrc hne_rc
          have hcol1 : ∀ r : Fin n, k.1 < r.1 → B1.1 r k = 0 := by
            intro r hr
            rw [show B1.1 r k = (B.1 * Matrix.transvection k idx cval) r k from rfl,
                mul_transvection_apply k idx hne cval]
            simp only [hne, ↓reduceIte]
            exact hcol r hr
          have hrow1 : ∀ c : Fin n, k.1 < c.1 → c.1 < n - d → B1.1 k c = 0 := by
            intro c hc1 hc2
            rw [show B1.1 k c = (B.1 * Matrix.transvection k idx cval) k c from rfl,
                mul_transvection_apply k idx hne cval]
            by_cases hci : c = idx
            · subst hci
              simp only [↓reduceIte, cval]
              field_simp [hkk]
              ring
            · simp only [hci, ↓reduceIte]
              have hc_lt : c.1 < n - (d + 1) := by
                have hne_val : c.1 ≠ n - (d + 1) := fun h => hci (Fin.ext h)
                omega
              exact hrow c hc1 hc_lt
          obtain ⟨B', hj2, hres⟩ := ih B1 hkk1 hprev1 hcol1 hrow1
          exact ⟨B', hj1.trans hj2, hres⟩
        · exact ih B hkk hprev hcol (fun c hc1 hc2 => hrow c hc1 (by dsimp only [idx] at hgt; omega))
      · exact ih B hkk hprev hcol (fun c hc1 hc2 => hrow c hc1 (by omega))
  intro B hkk hprev hcol
  exact hrec n B hkk hprev hcol (fun c hc1 hc2 => by omega)

private theorem joined_to_diagonal {n : ℕ} (B : GLPos n) :
    ∃ d : Fin n → ℝ,
      ∃ D : GLPos n, D.1 = Matrix.diagonal d ∧ JoinedIn (Set.univ : Set (GLPos n)) B D := by
  have hstep : ∀ m : ℕ, m ≤ n →
      ∃ C : GLPos n, JoinedIn (Set.univ : Set (GLPos n)) B C ∧
        ∀ r c : Fin n, (r.1 < m ∨ c.1 < m) → r ≠ c → C.1 r c = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨B, JoinedIn.refl (Set.mem_univ B), fun r c hrc _ => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨C, hjC, hprev⟩ := ih (by omega)
      let k : Fin n := ⟨m, hm⟩
      have hex_pivot : ∃ r : Fin n, m ≤ r.1 ∧ C.1 r k ≠ 0 := by
        by_contra hall
        push Not at hall
        have hcol0 : ∀ r : Fin n, C.1 r k = 0 := by
          intro r
          by_cases hr : r.1 < m
          · exact hprev r k (Or.inl hr) (fun h => by have hv : r.1 = m := congrArg Fin.val h; omega)
          · exact hall r (by omega)
        have hdet0 : C.1.det = 0 := Matrix.det_eq_zero_of_column_eq_zero k hcol0
        exact glPos_det_ne_zero C hdet0
      obtain ⟨r₀, hr₀ge, hr₀ne⟩ := hex_pivot
      have hwith_pivot : ∃ C1 : GLPos n, JoinedIn (Set.univ : Set (GLPos n)) C C1 ∧
          C1.1 k k ≠ 0 ∧
          ∀ r c : Fin n, (r.1 < m ∨ c.1 < m) → r ≠ c → C1.1 r c = 0 := by
        by_cases hreq : r₀ = k
        · subst hreq
          exact ⟨C, JoinedIn.refl (Set.mem_univ C), hr₀ne, hprev⟩
        · obtain ⟨C1, hjsw, hsw_k, hsw_r0, hsw_other⟩ := joined_signed_swap_left C k r₀ (Ne.symm hreq)
          refine ⟨C1, hjsw, ?_, ?_⟩
          · rw [hsw_k k]; exact hr₀ne
          · intro r c hrc hne
            by_cases hr1 : r = k
            · subst hr1
              rw [hsw_k c]
              have hc_lt : c.1 < m := by
                rcases hrc with hr_lt | hc_lt
                · dsimp only [k] at hr_lt; omega
                · exact hc_lt
              exact hprev r₀ c (Or.inr hc_lt) (fun h => by subst h; omega)
            · by_cases hr2 : r = r₀
              · subst hr2
                rw [hsw_r0 c]
                have hc_lt : c.1 < m := by
                  rcases hrc with hr_lt | hc_lt
                  · omega
                  · exact hc_lt
                rw [hprev k c (Or.inr hc_lt) (fun h => by have hv : m = c.1 := congrArg Fin.val h; omega), neg_zero]
              · rw [hsw_other r c hr1 hr2]
                exact hprev r c hrc hne
      obtain ⟨C1, hj1, hkk1, hprev1⟩ := hwith_pivot
      obtain ⟨C2, hj2, hkk2, hprev2, hcol2⟩ :=
        clear_col_below k 0 C1 hkk1 hprev1 (fun _ _ h => by omega)
      obtain ⟨C3, hj3, hprev3⟩ := clear_row_right k C2 hkk2 hprev2 hcol2
      exact ⟨C3, hjC.trans (hj1.trans (hj2.trans hj3)), by simpa [k] using hprev3⟩
  obtain ⟨C, hjC, hdiag⟩ := hstep n (le_refl n)
  refine ⟨fun i => C.1 i i, C, ?_, hjC⟩
  ext r c
  by_cases hrc : r = c
  · subst hrc; simp
  · simp only [Matrix.diagonal_apply, hrc, ↓reduceIte]
    exact hdiag r c (Or.inl r.2) hrc

private theorem joined_diagonal_to_signs {n : ℕ} (d : Fin n → ℝ)
    (D : GLPos n) (hD : D.1 = Matrix.diagonal d) :
    ∃ s : Fin n → ℝ,
      (∀ i : Fin n, s i = 1 ∨ s i = -1) ∧
      ∃ S : GLPos n, S.1 = Matrix.diagonal s ∧ JoinedIn (Set.univ : Set (GLPos n)) D S := by
  let s : Fin n → ℝ := fun i => if 0 < d i then 1 else -1
  have hs_pm : ∀ i : Fin n, s i = 1 ∨ s i = -1 := by
    intro i
    by_cases h : 0 < d i
    · left; simp [s, h]
    · right; simp [s, h]
  have hd_prod : 0 < ∏ i : Fin n, d i := by
    have hdet := D.2
    rw [hD, Matrix.det_diagonal] at hdet
    exact hdet
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := by
    intro i hi
    have h0 : ∏ j : Fin n, d j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    linarith
  have hinterp_pos : ∀ t : unitInterval, 0 < ∏ i : Fin n, ((1 - (t : ℝ)) * d i + (t : ℝ) * s i) := by
    intro t
    have hmul : ∀ i : Fin n, 0 < d i * ((1 - (t : ℝ)) * d i + (t : ℝ) * s i) := by
      intro i
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hds : 0 < d i * s i := by
        by_cases h : 0 < d i
        · simp [s, h]
        · have hneg : d i < 0 := lt_of_le_of_ne (not_lt.mp h) (hd_ne i)
          simp only [s, h, ↓reduceIte, mul_neg, mul_one]
          linarith
      have hdd : 0 < d i * d i := mul_self_pos.mpr (hd_ne i)
      have heq : d i * ((1 - (t : ℝ)) * d i + (t : ℝ) * s i) =
          (1 - (t : ℝ)) * (d i * d i) + (t : ℝ) * (d i * s i) := by ring
      rw [heq]
      by_cases htzero : (t : ℝ) = 0
      · rw [htzero]; linarith
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm htzero)
        have h1 : 0 ≤ (1 - (t : ℝ)) * (d i * d i) := mul_nonneg (by linarith) hdd.le
        have h2 : 0 < (t : ℝ) * (d i * s i) := mul_pos htpos hds
        linarith
    have hprod_mul : 0 < (∏ i : Fin n, d i) *
        (∏ i : Fin n, ((1 - (t : ℝ)) * d i + (t : ℝ) * s i)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_pos fun i _ => hmul i
    nlinarith
  let S : GLPos n := ⟨Matrix.diagonal s, by
    rw [Matrix.det_diagonal]
    have h1 := hinterp_pos 1
    simpa using h1⟩
  refine ⟨s, hs_pm, S, rfl, ?_⟩
  refine ⟨{
    toFun := fun t => ⟨Matrix.diagonal (fun i => (1 - (t : ℝ)) * d i + (t : ℝ) * s i), by
      rw [Matrix.det_diagonal]; exact hinterp_pos t⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun r => continuous_pi fun c => ?_
      by_cases hrc : r = c
      · subst hrc
        simp only [Matrix.diagonal_apply_eq]
        exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      · simp only [Matrix.diagonal_apply_ne _ hrc]
        exact continuous_const
    source' := by
      ext r c
      rw [hD]
      simp [Matrix.diagonal_apply]
    target' := by
      ext r c
      simp [S, Matrix.diagonal_apply]
  }, fun _ => Set.mem_univ _⟩

private theorem joined_signs_to_one {n : ℕ} :
    ∀ (k : ℕ) (s : Fin n → ℝ) (S : GLPos n),
      S.1 = Matrix.diagonal s →
      (∀ i : Fin n, s i = 1 ∨ s i = -1) →
      (Finset.univ.filter (fun i : Fin n => s i = -1)).card ≤ k →
      JoinedIn (Set.univ : Set (GLPos n)) S ⟨1, by simp⟩ := by
  intro k
  induction k with
  | zero =>
    intro s S hS hpm hcard
    have hempty : Finset.univ.filter (fun i : Fin n => s i = -1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hs1 : S = ⟨1, by simp⟩ := by
      apply Subtype.ext
      rw [hS]
      ext r c
      by_cases hrc : r = c
      · subst hrc
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rcases hpm r with h1 | hm1
        · exact h1
        · exfalso
          have hmem : r ∈ Finset.univ.filter (fun i : Fin n => s i = -1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, hm1⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty r hmem
      · simp [Matrix.diagonal_apply_ne _ hrc, Matrix.one_apply_ne hrc]
    rw [hs1]
    exact JoinedIn.refl (Set.mem_univ _)
  | succ k ih =>
    intro s S hS hpm hcard
    let negs : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => s i = -1)
    by_cases h0 : negs.card = 0
    · have hcard0 : (Finset.univ.filter (fun i : Fin n => s i = -1)).card = 0 := h0
      exact ih s S hS hpm (by omega)
    · have hne_empty : negs.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨i, hi⟩ := hne_empty
      have hsi : s i = -1 := (Finset.mem_filter.mp hi).2
      have hex_j : ∃ j ∈ negs, j ≠ i := by
        by_contra hall
        push Not at hall
        have hsingleton : negs = {i} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx => hall x hx, fun hx => by subst hx; exact hi⟩
        have hprod : ∏ x : Fin n, s x = -1 := by
          rw [Finset.prod_eq_single i]
          · exact hsi
          · intro x _ hxi
            rcases hpm x with h1 | hm1
            · exact h1
            · exfalso
              have hxmem : x ∈ negs := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm1⟩
              rw [hsingleton, Finset.mem_singleton] at hxmem
              exact hxi hxmem
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        have hdet := S.2
        rw [hS, Matrix.det_diagonal, hprod] at hdet
        linarith
      obtain ⟨j, hj, hji⟩ := hex_j
      have hsj : s j = -1 := (Finset.mem_filter.mp hj).2
      obtain ⟨S', hjS', hi', hj', hother'⟩ := joined_neg_two_rows S i j (Ne.symm hji)
      let s' : Fin n → ℝ := fun x => if x = i ∨ x = j then 1 else s x
      have hS' : S'.1 = Matrix.diagonal s' := by
        ext r c
        by_cases hri : r = i
        · subst hri
          rw [hi' c, hS]
          by_cases hrc : r = c
          · subst hrc; simp [s', hsi]
          · simp [Matrix.diagonal_apply_ne _ hrc]
        · by_cases hrj : r = j
          · subst hrj
            rw [hj' c, hS]
            by_cases hrc : r = c
            · subst hrc; simp [s', hsj]
            · simp [Matrix.diagonal_apply_ne _ hrc]
          · rw [hother' r c hri hrj, hS]
            by_cases hrc : r = c
            · subst hrc; simp [s', hri, hrj]
            · simp [Matrix.diagonal_apply_ne _ hrc]
      have hpm' : ∀ x : Fin n, s' x = 1 ∨ s' x = -1 := by
        intro x
        by_cases hx : x = i ∨ x = j
        · left; simp [s', hx]
        · simp only [s', hx, ↓reduceIte]; exact hpm x
      have hcard' : (Finset.univ.filter (fun x : Fin n => s' x = -1)).card ≤ k := by
        have hsub : Finset.univ.filter (fun x : Fin n => s' x = -1) ⊆ negs.erase i := by
          intro x hx
          have hx' : s' x = -1 := (Finset.mem_filter.mp hx).2
          have hnotij : ¬ (x = i ∨ x = j) := by
            intro hij'
            simp [s', hij'] at hx'
            linarith
          have hsx : s x = -1 := by simpa [s', hnotij] using hx'
          exact Finset.mem_erase.mpr ⟨fun hxi => hnotij (Or.inl hxi),
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsx⟩⟩
        have hle := Finset.card_le_card hsub
        have herase : (negs.erase i).card = negs.card - 1 := Finset.card_erase_of_mem hi
        change negs.card ≤ k + 1 at hcard
        omega
      exact hjS'.trans (ih s' S' hS' hpm' hcard')

private theorem glPos_isPathConnected (n : ℕ) :
    IsPathConnected (Set.univ : Set (GLPos n)) := by
  refine ⟨⟨1, by simp⟩, Set.mem_univ _, ?_⟩
  intro B _
  obtain ⟨d, D, hD, hj1⟩ := joined_to_diagonal B
  obtain ⟨s, hpm, S, hS, hj2⟩ := joined_diagonal_to_signs d D hD
  have hj3 : JoinedIn Set.univ S ⟨1, by simp⟩ :=
    joined_signs_to_one n s S hS hpm (by
      calc (Finset.univ.filter (fun i : Fin n => s i = -1)).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Fintype.card_fin n)
  exact (hj1.trans (hj2.trans hj3)).symm

private theorem part1_linearSurj_isPathConnected :
    ∀ n m : ℕ, m < n → IsPathConnected (Set.univ : Set (LinearSurj n m)) := by
  intro n m hm
  have himg : Set.range (restrictRows (n := n) (m := m) hm.le) = Set.univ := by
    ext A
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact lift_to_glPos hm A
  have hpc : IsPathConnected (restrictRows (n := n) (m := m) hm.le '' Set.univ) :=
    (glPos_isPathConnected n).image (continuous_restrictRows hm.le)
  simpa [Set.image_univ, himg] using hpc

/-! ### Part 2: Exact normalizer `N_{O(n)}(O(i) × O(n - i)) = O(i) × O(n - i)` for `i ≠ n - i` -/

private theorem orth_inv_val {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Q⁻¹).1 = Q.1ᵀ := by
  have h1 : Q.1ᵀ * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
  have h2 : Q.1 * (Q⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel Q)
  calc (Q⁻¹).1 = 1 * (Q⁻¹).1 := (Matrix.one_mul _).symm
    _ = (Q.1ᵀ * Q.1) * (Q⁻¹).1 := by rw [h1]
    _ = Q.1ᵀ * (Q.1 * (Q⁻¹).1) := Matrix.mul_assoc _ _ _
    _ = Q.1ᵀ * 1 := by rw [h2]
    _ = Q.1ᵀ := Matrix.mul_one _

private def diagSignOrth {n : ℕ} (σ : Fin n → ℝ) (hσ : ∀ k, σ k * σ k = 1) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal σ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp [hσ r]
    · simp [Matrix.diagonal_apply_ne _ hrc, Matrix.one_apply_ne hrc])⟩

private theorem diagSignOrth_mem_block {n i : ℕ} (σ : Fin n → ℝ) (hσ : ∀ k, σ k * σ k = 1) :
    diagSignOrth σ hσ ∈ blockOrthSubgroup n i := by
  intro j k hjk
  have hne : j ≠ k := fun h => by subst h; exact iff_not_self hjk
  exact Matrix.diagonal_apply_ne σ hne

private def swapOrth {n : ℕ} (a b : Fin n) : Matrix.orthogonalGroup (Fin n) ℝ :=
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r c => if Equiv.swap a b r = c then (1 : ℝ) else 0
  ⟨M, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by
    ext r c
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (Equiv.swap a b r)]
    · by_cases hrc : r = c
      · subst hrc; simp [M, Matrix.transpose_apply, Matrix.one_apply_eq]
      · have hne : Equiv.swap a b c ≠ Equiv.swap a b r :=
          fun h => hrc ((Equiv.swap a b).injective h).symm
        simp [M, Matrix.transpose_apply, hne, Matrix.one_apply_ne hrc]
    · intro l _ hlr
      have hne : Equiv.swap a b r ≠ l := fun h => hlr h.symm
      simp [M, hne]
    · intro h; exact absurd (Finset.mem_univ _) h)⟩

private theorem swapOrth_mem_block {n i : ℕ} (a b : Fin n) (hab : a.1 < i ↔ b.1 < i) :
    swapOrth a b ∈ blockOrthSubgroup n i := by
  intro j k hjk
  change (if Equiv.swap a b j = k then (1 : ℝ) else 0) = 0
  have hne : Equiv.swap a b j ≠ k := by
    intro heq
    have hlt : (Equiv.swap a b j).1 < i ↔ j.1 < i := by
      by_cases hja : j = a
      · subst hja; simpa [Equiv.swap_apply_left] using hab.symm
      · by_cases hjb : j = b
        · subst hjb; simpa [Equiv.swap_apply_right] using hab
        · simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
    rw [heq] at hlt
    exact iff_not_self (hlt.trans hjk)
  simp [hne]

private theorem part2_normalizer_eq :
    ∀ (n i : ℕ), 1 ≤ i → i < n → i ≠ n - i →
      Subgroup.normalizer (blockOrthSubgroup n i) = blockOrthSubgroup n i := by
  intro n i hi1 hin hne_half
  refine le_antisymm ?_ Subgroup.le_normalizer
  intro Q hQ
  let H := blockOrthSubgroup n i
  let σJ : Fin n → ℝ := fun k => if k.1 < i then 1 else -1
  have hσJ : ∀ k, σJ k * σJ k = 1 := fun k => by
    by_cases hk : k.1 < i <;> simp [σJ, hk]
  let J : Matrix.orthogonalGroup (Fin n) ℝ := diagSignOrth σJ hσJ
  have hJ_mem : J ∈ H := diagSignOrth_mem_block σJ hσJ
  have hJ_center : ∀ h ∈ H, J * h = h * J := by
    intro h hh
    apply Subtype.ext
    ext r c
    change (Matrix.diagonal σJ * h.1) r c = (h.1 * Matrix.diagonal σJ) r c
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hsame : r.1 < i ↔ c.1 < i
    · have heq : σJ r = σJ c := by
        by_cases hr : r.1 < i
        · simp [σJ, hr, hsame.mp hr]
        · have hnc : ¬ c.1 < i := fun hc => hr (hsame.mpr hc)
          simp [σJ, hr, hnc]
      rw [heq, mul_comm]
    · have hzero : h.1 r c = 0 := hh r c (by tauto)
      simp [hzero]
  let R : Matrix.orthogonalGroup (Fin n) ℝ := Q * J * Q⁻¹
  have hR_mem : R ∈ H := by
    have hnorm := (Subgroup.mem_normalizer_iff.mp hQ) J
    exact hnorm.mp hJ_mem
  have hR_center : ∀ h ∈ H, R * h = h * R := by
    intro h hh
    have hconj : Q⁻¹ * h * Q ∈ H := by
      have hnorm := (Subgroup.mem_normalizer_iff.mp hQ) (Q⁻¹ * h * Q)
      have hback : Q * (Q⁻¹ * h * Q) * Q⁻¹ = h := by group
      rw [hback] at hnorm
      exact hnorm.mpr hh
    have hcomm := hJ_center (Q⁻¹ * h * Q) hconj
    calc R * h = Q * (J * (Q⁻¹ * h * Q)) * Q⁻¹ := by dsimp only [R]; group
      _ = Q * ((Q⁻¹ * h * Q) * J) * Q⁻¹ := by rw [hcomm]
      _ = h * R := by dsimp only [R]; group
  have hR_diag : ∀ r c : Fin n, r ≠ c → R.1 r c = 0 := by
    intro r c hrc
    let σr : Fin n → ℝ := fun k => if k = r then -1 else 1
    have hσr : ∀ k, σr k * σr k = 1 := fun k => by
      by_cases hk : k = r <;> simp [σr, hk]
    let Sr := diagSignOrth σr hσr
    have hcomm := congrArg (fun M : Matrix.orthogonalGroup (Fin n) ℝ => M.1 r c)
      (hR_center Sr (diagSignOrth_mem_block σr hσr))
    change (R.1 * Matrix.diagonal σr) r c = (Matrix.diagonal σr * R.1) r c at hcomm
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hcomm
    simp only [σr, hrc.symm, ↓reduceIte, mul_one, neg_mul, one_mul] at hcomm
    linarith
  have hR_const : ∀ a b : Fin n, (a.1 < i ↔ b.1 < i) → R.1 a a = R.1 b b := by
    intro a b hab
    let P := swapOrth a b
    have hcomm := congrArg (fun M : Matrix.orthogonalGroup (Fin n) ℝ => M.1 a b)
      (hR_center P (swapOrth_mem_block a b hab))
    change (R.1 * P.1) a b = (P.1 * R.1) a b at hcomm
    have hLHS : (R.1 * P.1) a b = R.1 a a := by
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp [P, swapOrth, Equiv.swap_apply_left]
      · intro l _ hla
        have hne : Equiv.swap a b l ≠ b := fun h => hla ((Equiv.swap a b).injective
          (h.trans (Equiv.swap_apply_left a b).symm))
        simp [P, swapOrth, hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hRHS : (P.1 * R.1) a b = R.1 b b := by
      rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · simp [P, swapOrth, Equiv.swap_apply_left]
      · intro l _ hlb
        have hne : b ≠ l := hlb.symm
        simp [P, swapOrth, Equiv.swap_apply_left, hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hLHS, hRHS] at hcomm
    exact hcomm
  have hR_sq : ∀ r : Fin n, R.1 r r * R.1 r r = 1 := by
    intro r
    have horth := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.2) r) r
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at horth
    rw [Finset.sum_eq_single r] at horth
    · simpa [Matrix.transpose_apply] using horth
    · intro l _ hlr
      simp [Matrix.transpose_apply, hR_diag r l hlr.symm]
    · intro h; exact absurd (Finset.mem_univ r) h
  let a0 : Fin n := ⟨0, by omega⟩
  let b0 : Fin n := ⟨i, hin⟩
  let ε1 : ℝ := R.1 a0 a0
  let ε2 : ℝ := R.1 b0 b0
  have hε1 : ε1 = 1 ∨ ε1 = -1 := by
    have hsq := hR_sq a0
    have hfac : (ε1 - 1) * (ε1 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  have hε2 : ε2 = 1 ∨ ε2 = -1 := by
    have hsq := hR_sq b0
    have hfac : (ε2 - 1) * (ε2 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  have htrace_eq : R.1.trace = J.1.trace := by
    have hRval : R.1 = Q.1 * J.1 * Q.1ᵀ := by
      change (Q * J * Q⁻¹).1 = Q.1 * J.1 * Q.1ᵀ
      simp only [Submonoid.coe_mul, orth_inv_val]
    rw [hRval, Matrix.trace_mul_cycle, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2,
        Matrix.one_mul]
  have hcard_lt : (Finset.univ.filter (fun k : Fin n => k.1 < i)).card = i := by
    have hbij : Finset.univ.filter (fun k : Fin n => k.1 < i) =
        Finset.univ.image (Fin.castLE hin.le) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hk; exact ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
      · rintro ⟨x, rfl⟩; exact x.2
    rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hin.le), Finset.card_fin]
  have hcard_ge : (Finset.univ.filter (fun k : Fin n => ¬ k.1 < i)).card = n - i := by
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun k : Fin n => k.1 < i) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin, hcard_lt] at hadd
    omega
  have htrace_J : J.1.trace = (i : ℝ) - ((n - i : ℕ) : ℝ) := by
    change ∑ k : Fin n, J.1 k k = (i : ℝ) - ((n - i : ℕ) : ℝ)
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun k : Fin n => k.1 < i) (fun k => J.1 k k)).symm
    rw [hsplit]
    have hs1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < i), J.1 k k = (i : ℝ) := by
      have : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < i), J.1 k k =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin n => k.1 < i), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k.1 < i := (Finset.mem_filter.mp hk).2
        simp [J, diagSignOrth, σJ, hklt]
      rw [this, Finset.sum_const, hcard_lt, nsmul_eq_mul, mul_one]
    have hs2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < i), J.1 k k =
        -((n - i : ℕ) : ℝ) := by
      have : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < i), J.1 k k =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < i), (-1 : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkge : ¬ k.1 < i := (Finset.mem_filter.mp hk).2
        simp [J, diagSignOrth, σJ, hkge]
      rw [this, Finset.sum_const, hcard_ge, nsmul_eq_mul]
      ring
    rw [hs1, hs2]
    ring
  have htrace_R : R.1.trace = (i : ℝ) * ε1 + ((n - i : ℕ) : ℝ) * ε2 := by
    change ∑ k : Fin n, R.1 k k = (i : ℝ) * ε1 + ((n - i : ℕ) : ℝ) * ε2
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun k : Fin n => k.1 < i) (fun k => R.1 k k)).symm
    rw [hsplit]
    have hs1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < i), R.1 k k = (i : ℝ) * ε1 := by
      have : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < i), R.1 k k =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin n => k.1 < i), ε1 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k.1 < i := (Finset.mem_filter.mp hk).2
        exact hR_const k a0 ⟨fun _ => by change 0 < i; omega, fun _ => hklt⟩
      rw [this, Finset.sum_const, hcard_lt, nsmul_eq_mul]
    have hs2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < i), R.1 k k =
        ((n - i : ℕ) : ℝ) * ε2 := by
      have : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < i), R.1 k k =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < i), ε2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkge : ¬ k.1 < i := (Finset.mem_filter.mp hk).2
        exact hR_const k b0 ⟨fun h => absurd h hkge, fun h => by exfalso; exact Nat.lt_irrefl i h⟩
      rw [this, Finset.sum_const, hcard_ge, nsmul_eq_mul]
    rw [hs1, hs2]
  have hε_eq : ε1 = 1 ∧ ε2 = -1 := by
    rw [htrace_R, htrace_J] at htrace_eq
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - i by omega)
    have hne_real : (i : ℝ) ≠ ((n - i : ℕ) : ℝ) := by exact_mod_cast hne_half
    rcases hε1 with h1 | h1 <;> rcases hε2 with h2 | h2
    · exfalso; rw [h1, h2] at htrace_eq; linarith
    · exact ⟨h1, h2⟩
    · exfalso; rw [h1, h2] at htrace_eq; exact hne_real (by linarith)
    · exfalso; rw [h1, h2] at htrace_eq; linarith
  have hRJ : R = J := by
    apply Subtype.ext
    ext r c
    by_cases hrc : r = c
    · subst hrc
      by_cases hr : r.1 < i
      · have heq := hR_const r a0 ⟨fun _ => by change 0 < i; omega, fun _ => hr⟩
        simp [J, diagSignOrth, σJ, hr, heq, ε1, hε_eq.1]
      · have heq := hR_const r b0 ⟨fun h => absurd h hr, fun h => by exfalso; exact Nat.lt_irrefl i h⟩
        simp [J, diagSignOrth, σJ, hr, heq, ε2, hε_eq.2]
    · rw [hR_diag r c hrc]
      exact (Matrix.diagonal_apply_ne σJ hrc).symm
  have hQJ : Q * J = J * Q := by
    calc Q * J = (Q * J * Q⁻¹) * Q := by group
      _ = R * Q := rfl
      _ = J * Q := by rw [hRJ]
  intro j k hjk
  have hjk_eq := congrArg (fun M : Matrix.orthogonalGroup (Fin n) ℝ => M.1 j k) hQJ
  change (Q.1 * Matrix.diagonal σJ) j k = (Matrix.diagonal σJ * Q.1) j k at hjk_eq
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hjk_eq
  by_cases hj : j.1 < i
  · have hk : ¬ k.1 < i := hjk.mp hj
    simp only [σJ, hj, hk, ↓reduceIte, mul_neg, mul_one, one_mul] at hjk_eq
    linarith
  · have hk : k.1 < i := by by_contra hnk; exact hj (hjk.mpr hnk)
    simp only [σJ, hj, hk, ↓reduceIte, mul_one, neg_mul, one_mul] at hjk_eq
    linarith

/-! ### Part 3: Canonical trivialization of the induced adjoint bundle -/

private theorem part3_adj_trivialization :
    ∀ (n i : ℕ) (Z : Type) (act : blockOrthSubgroup n i → Z → Z),
      ∃ Φ : (Matrix.orthogonalGroup (Fin n) ℝ × Z) × SkewSymm n ≃
            (Matrix.orthogonalGroup (Fin n) ℝ × Z) × SkewSymm n,
        ∀ (h : blockOrthSubgroup n i) (g : Matrix.orthogonalGroup (Fin n) ℝ) (z : Z) (X : SkewSymm n),
          Φ ((g * h.1⁻¹, act h z), adjConjugate n h.1 X) =
            ((g * h.1⁻¹, act h z), (Φ ((g, z), X)).2) := by
  intro n i Z act
  refine ⟨{
    toFun := fun p => (p.1, adjConjugate n p.1.1 p.2)
    invFun := fun p => (p.1, adjConjugate n p.1.1⁻¹ p.2)
    left_inv := by
      intro ⟨⟨g, z⟩, X⟩
      refine Prod.ext rfl (Subtype.ext ?_)
      change (g⁻¹).1 * (g.1 * X.1 * g.1ᵀ) * (g⁻¹).1ᵀ = X.1
      rw [orth_inv_val g, Matrix.transpose_transpose]
      have h1 : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2
      calc g.1ᵀ * (g.1 * X.1 * g.1ᵀ) * g.1
          = (g.1ᵀ * g.1) * X.1 * (g.1ᵀ * g.1) := by simp [Matrix.mul_assoc]
        _ = 1 * X.1 * 1 := by rw [h1]
        _ = X.1 := by simp
    right_inv := by
      intro ⟨⟨g, z⟩, X⟩
      refine Prod.ext rfl (Subtype.ext ?_)
      change g.1 * ((g⁻¹).1 * X.1 * (g⁻¹).1ᵀ) * g.1ᵀ = X.1
      rw [orth_inv_val g, Matrix.transpose_transpose]
      have h1 : g.1 * g.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp g.2
      calc g.1 * (g.1ᵀ * X.1 * g.1) * g.1ᵀ
          = (g.1 * g.1ᵀ) * X.1 * (g.1 * g.1ᵀ) := by simp [Matrix.mul_assoc]
        _ = 1 * X.1 * 1 := by rw [h1]
        _ = X.1 := by simp
  }, ?_⟩
  intro h g z X
  refine Prod.ext rfl (Subtype.ext ?_)
  change (g * h.1⁻¹).1 * (h.1.1 * X.1 * h.1.1ᵀ) * (g * h.1⁻¹).1ᵀ = g.1 * X.1 * g.1ᵀ
  have hmul : (g * h.1⁻¹).1 = g.1 * h.1.1ᵀ := by
    change g.1 * (h.1⁻¹).1 = g.1 * h.1.1ᵀ
    rw [orth_inv_val h.1]
  rw [hmul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h1 : h.1.1ᵀ * h.1.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp h.1.2
  calc (g.1 * h.1.1ᵀ) * (h.1.1 * X.1 * h.1.1ᵀ) * (h.1.1 * g.1ᵀ)
      = g.1 * ((h.1.1ᵀ * h.1.1) * X.1 * (h.1.1ᵀ * h.1.1)) * g.1ᵀ := by simp [Matrix.mul_assoc]
    _ = g.1 * (1 * X.1 * 1) * g.1ᵀ := by rw [h1]
    _ = g.1 * X.1 * g.1ᵀ := by simp

/-! ### Part 4: Equivalence of `SummandRel`, nonemptiness of active summands, and dimension excess -/

private theorem blockUpper_one (n i : ℕ) (hi : i ≤ n) :
    blockUpper n i hi 1 = 1 := by
  ext r c
  change (1 : Matrix (Fin n) (Fin n) ℝ) (Fin.castLE hi r) (Fin.castLE hi c) =
    (1 : Matrix (Fin i) (Fin i) ℝ) r c
  by_cases h : r = c
  · subst h; simp
  · have hne : Fin.castLE hi r ≠ Fin.castLE hi c := fun heq => h (Fin.castLE_injective hi heq)
    simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne h]

private theorem blockLower_one (n i : ℕ) (hi : i ≤ n) :
    blockLower n i hi 1 = 1 := by
  ext r c
  change (1 : Matrix (Fin n) (Fin n) ℝ) ⟨i + r.1, by omega⟩ ⟨i + c.1, by omega⟩ =
    (1 : Matrix (Fin (n - i)) (Fin (n - i)) ℝ) r c
  by_cases h : r = c
  · subst h; simp
  · have hne : (⟨i + r.1, by omega⟩ : Fin n) ≠ ⟨i + c.1, by omega⟩ := fun heq => by
      have hv : i + r.1 = i + c.1 := congrArg Fin.val heq
      exact h (Fin.ext (by omega))
    simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne h]

private theorem blockUpper_mul (n i : ℕ) (hi : i ≤ n)
    (P Q : Matrix.orthogonalGroup (Fin n) ℝ) (hP : P ∈ blockOrthSubgroup n i) :
    blockUpper n i hi (P * Q) = blockUpper n i hi P * blockUpper n i hi Q := by
  ext r c
  change (P.1 * Q.1) (Fin.castLE hi r) (Fin.castLE hi c) =
    ∑ l : Fin i, P.1 (Fin.castLE hi r) (Fin.castLE hi l) * Q.1 (Fin.castLE hi l) (Fin.castLE hi c)
  rw [Matrix.mul_apply]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun l : Fin n => l.1 < i)
    (fun l => P.1 (Fin.castLE hi r) l * Q.1 l (Fin.castLE hi c))).symm
  rw [hsplit]
  have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin n => ¬ l.1 < i),
      P.1 (Fin.castLE hi r) l * Q.1 l (Fin.castLE hi c) = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hnl : ¬ l.1 < i := (Finset.mem_filter.mp hl).2
    rw [hP (Fin.castLE hi r) l ⟨fun _ => hnl, fun _ => r.2⟩, zero_mul]
  rw [hzero, add_zero]
  have hbij : Finset.univ.filter (fun l : Fin n => l.1 < i) =
      Finset.univ.image (Fin.castLE hi) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hl => ⟨⟨l.1, hl⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => by rw [← hx]; exact x.2⟩
  rw [hbij, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective hi h)]

private theorem blockLower_mul (n i : ℕ) (hi : i ≤ n)
    (P Q : Matrix.orthogonalGroup (Fin n) ℝ) (hP : P ∈ blockOrthSubgroup n i) :
    blockLower n i hi (P * Q) = blockLower n i hi P * blockLower n i hi Q := by
  ext r c
  change (P.1 * Q.1) ⟨i + r.1, by omega⟩ ⟨i + c.1, by omega⟩ =
    ∑ l : Fin (n - i), P.1 ⟨i + r.1, by omega⟩ ⟨i + l.1, by omega⟩ *
      Q.1 ⟨i + l.1, by omega⟩ ⟨i + c.1, by omega⟩
  rw [Matrix.mul_apply]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun l : Fin n => l.1 < i)
    (fun l => P.1 ⟨i + r.1, by omega⟩ l * Q.1 l ⟨i + c.1, by omega⟩)).symm
  rw [hsplit]
  have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.1 < i),
      P.1 ⟨i + r.1, by omega⟩ l * Q.1 l ⟨i + c.1, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hlt : l.1 < i := (Finset.mem_filter.mp hl).2
    rw [hP ⟨i + r.1, by omega⟩ l ⟨fun h => by dsimp only at h; omega, fun h => absurd hlt h⟩, zero_mul]
  rw [hzero, zero_add]
  let emb : Fin (n - i) → Fin n := fun l => ⟨i + l.1, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h => by
    have hv : i + a.1 = i + b.1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hbij : Finset.univ.filter (fun l : Fin n => ¬ l.1 < i) = Finset.univ.image emb := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hnl
      refine ⟨⟨l.1 - i, by omega⟩, Fin.ext (by change i + (l.1 - i) = l.1; omega)⟩
    · rintro ⟨x, rfl⟩
      change ¬ (i + x.1 < i)
      omega
  rw [hbij, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]

private theorem summandRel_equivalence (n m₁ m₂ i : ℕ) (hi : i ≤ n) :
    Equivalence (SummandRel n m₁ m₂ i hi) where
  refl x := ⟨1, by simp [blockUpper_one, blockLower_one]⟩
  symm {x y} hxy := by
    obtain ⟨h, h1, h2, h3⟩ := hxy
    refine ⟨h⁻¹, ?_, ?_, ?_⟩
    · rw [h1, mul_assoc]; simp
    · rw [h2, Matrix.mul_assoc, ← blockUpper_mul n i hi h.1 (h⁻¹).1 h.2]
      have hinv : h.1 * (h⁻¹).1 = 1 := mul_inv_cancel h.1
      rw [hinv, blockUpper_one, Matrix.mul_one]
    · rw [h3, Matrix.mul_assoc, ← blockLower_mul n i hi h.1 (h⁻¹).1 h.2]
      have hinv : h.1 * (h⁻¹).1 = 1 := mul_inv_cancel h.1
      rw [hinv, blockLower_one, Matrix.mul_one]
  trans {x y z} hxy hyz := by
    obtain ⟨h₁, h11, h12, h13⟩ := hxy
    obtain ⟨h₂, h21, h22, h23⟩ := hyz
    refine ⟨h₁ * h₂, ?_, ?_, ?_⟩
    · rw [h21, h11, mul_assoc]; rfl
    · rw [h22, h12, Matrix.mul_assoc, ← blockUpper_mul n i hi h₁.1 h₂.1 h₁.2]; rfl
    · rw [h23, h13, Matrix.mul_assoc, ← blockLower_mul n i hi h₁.1 h₂.1 h₁.2]; rfl

private def stdLinearSurj {k m : ℕ} (hm : m ≤ k) : LinearSurj k m :=
  ⟨fun r c => if r.1 = c.1 then 1 else 0, by
    intro y
    refine ⟨fun c => if h : c.1 < m then y ⟨c.1, h⟩ else 0, ?_⟩
    funext r
    change ∑ c : Fin k, (if r.1 = c.1 then (1 : ℝ) else 0) *
      (if h : c.1 < m then y ⟨c.1, h⟩ else 0) = y r
    rw [Finset.sum_eq_single (Fin.castLE hm r)]
    · simp [r.2]
    · intro c _ hne
      have hnv : r.1 ≠ c.1 := fun hv => hne (Fin.ext hv.symm)
      simp [hnv]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private theorem summand_nonempty_obstruction :
    ∀ n m₁ m₂ : ℕ, m₁ + m₂ < n →
      2 ≤ (Finset.Icc m₁ (n - m₂)).card ∧
      ∀ i ∈ Finset.Icc m₁ (n - m₂), ∃ hi : i ≤ n, Nonempty (SummandSpace n m₁ m₂ i hi) := by
  intro n m₁ m₂ hlt
  refine ⟨?_, ?_⟩
  · rw [Nat.card_Icc]
    omega
  · intro i hi
    have hbounds := Finset.mem_Icc.mp hi
    have hin : i ≤ n := by omega
    refine ⟨hin, ⟨Quot.mk _ (1, stdLinearSurj hbounds.1, stdLinearSurj (by omega))⟩⟩

private theorem choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_succ_succ b 1,
        Nat.choose_one_right, Nat.choose_one_right, ih]
    ring

private theorem summandDim_eq_stiefelDim_add :
    ∀ n m₁ m₂ i : ℕ, m₁ ≤ i → i + m₂ ≤ n →
      summandDim n m₁ m₂ i = stiefelDim n (m₁ + m₂) + (i - m₁) * (n - i - m₂) := by
  intro n m₁ m₂ i h1 h2
  unfold summandDim stiefelDim
  have hsum : n - (m₁ + m₂) = (i - m₁) + (n - i - m₂) := by omega
  have hch := choose_two_add (i - m₁) (n - i - m₂)
  rw [← hsum] at hch
  have hle : (n - (m₁ + m₂)).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
  omega

private theorem part4_obstructions :
    (∀ (n m₁ m₂ i : ℕ) (hi : i ≤ n), Equivalence (SummandRel n m₁ m₂ i hi)) ∧
    (∀ n m₁ m₂ : ℕ, m₁ + m₂ < n →
      2 ≤ (Finset.Icc m₁ (n - m₂)).card ∧
      ∀ i ∈ Finset.Icc m₁ (n - m₂), ∃ hi : i ≤ n, Nonempty (SummandSpace n m₁ m₂ i hi)) ∧
    (∀ n m₁ m₂ i : ℕ, m₁ ≤ i → i + m₂ ≤ n →
      summandDim n m₁ m₂ i = stiefelDim n (m₁ + m₂) + (i - m₁) * (n - i - m₂)) :=
  ⟨summandRel_equivalence, summand_nonempty_obstruction, summandDim_eq_stiefelDim_add⟩

/-! ### Part 5: Positive finite-set contrast `FinSurj n (m₁ + m₂) ≃ FinSurjSplit n m₁ m₂` -/

private def finSurjToSplit (n m₁ m₂ : ℕ) (f : FinSurj n (m₁ + m₂)) : FinSurjSplit n m₁ m₂ :=
  let S : Finset (Fin n) := Finset.univ.filter (fun x => (f.1 x).1 < m₁)
  let i : Fin (n + 1) := ⟨S.card, Nat.lt_succ_of_le (by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Fintype.card_fin n)⟩
  ⟨i, ⟨S, rfl⟩,
    ⟨fun x => ⟨(f.1 x.1).1, (Finset.mem_filter.mp x.2).2⟩, by
      intro y
      obtain ⟨x, hx⟩ := f.2 ⟨y.1, by omega⟩
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [hx]; exact y.2⟩
      refine ⟨⟨x, hxS⟩, Fin.ext ?_⟩
      change (f.1 x).1 = y.1
      rw [hx]⟩,
    ⟨fun x => ⟨(f.1 x.1).1 - m₁, by
      have hnot : ¬ (f.1 x.1).1 < m₁ := fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, h⟩)
      have hlt : (f.1 x.1).1 < m₁ + m₂ := (f.1 x.1).2
      omega⟩, by
      intro y
      obtain ⟨x, hx⟩ := f.2 ⟨m₁ + y.1, by omega⟩
      have hxval : (f.1 x).1 = m₁ + y.1 := congrArg Fin.val hx
      have hxnot : x ∉ S := by
        intro hmem
        have hlt := (Finset.mem_filter.mp hmem).2
        omega
      refine ⟨⟨x, hxnot⟩, Fin.ext ?_⟩
      change (f.1 x).1 - m₁ = y.1
      omega⟩⟩

private def finSurjFromSplit (n m₁ m₂ : ℕ) (p : FinSurjSplit n m₁ m₂) : FinSurj n (m₁ + m₂) :=
  let S := p.2.1.1
  let f₁ := p.2.2.1
  let f₂ := p.2.2.2
  ⟨fun x =>
    if hx : x ∈ S then ⟨(f₁.1 ⟨x, hx⟩).1, by omega⟩
    else ⟨m₁ + (f₂.1 ⟨x, hx⟩).1, by omega⟩, by
    intro y
    by_cases hy : y.1 < m₁
    · obtain ⟨⟨x, hx⟩, hfx⟩ := f₁.2 ⟨y.1, hy⟩
      refine ⟨x, ?_⟩
      dsimp only
      rw [dif_pos hx]
      have hv : (f₁.1 ⟨x, hx⟩).1 = y.1 := congrArg Fin.val hfx
      exact Fin.ext hv
    · obtain ⟨⟨x, hx⟩, hfx⟩ := f₂.2 ⟨y.1 - m₁, by omega⟩
      refine ⟨x, ?_⟩
      dsimp only
      rw [dif_neg hx]
      apply Fin.ext
      have hv : (f₂.1 ⟨x, hx⟩).1 = y.1 - m₁ := congrArg Fin.val hfx
      dsimp only
      omega⟩

private theorem finSurjSplit_ext {n m₁ m₂ : ℕ} (p q : FinSurjSplit n m₁ m₂)
    (hS : p.2.1.1 = q.2.1.1)
    (hf₁ : ∀ (x : Fin n) (hp : x ∈ p.2.1.1) (hq : x ∈ q.2.1.1),
      p.2.2.1.1 ⟨x, hp⟩ = q.2.2.1.1 ⟨x, hq⟩)
    (hf₂ : ∀ (x : Fin n) (hp : x ∉ p.2.1.1) (hq : x ∉ q.2.1.1),
      p.2.2.2.1 ⟨x, hp⟩ = q.2.2.2.1 ⟨x, hq⟩) : p = q := by
  rcases p with ⟨⟨i1, hi1⟩, ⟨S1, hS1⟩, ⟨f1, hf1⟩, ⟨g1, hg1⟩⟩
  rcases q with ⟨⟨i2, hi2⟩, ⟨S2, hS2⟩, ⟨f2, hf2⟩, ⟨g2, hg2⟩⟩
  dsimp at hS hS1 hS2 hf₁ hf₂
  subst hS
  have hi_eq : i1 = i2 := hS1.symm.trans hS2
  subst hi_eq
  have hf_eq : f1 = f2 := funext fun ⟨x, hx⟩ => hf₁ x hx hx
  have hg_eq : g1 = g2 := funext fun ⟨x, hx⟩ => hf₂ x hx hx
  subst hf_eq
  subst hg_eq
  rfl

private theorem part5_fin_surj_split :
    ∀ n m₁ m₂ : ℕ, Nonempty (FinSurj n (m₁ + m₂) ≃ FinSurjSplit n m₁ m₂) := by
  intro n m₁ m₂
  refine ⟨{
    toFun := finSurjToSplit n m₁ m₂
    invFun := finSurjFromSplit n m₁ m₂
    left_inv := by
      intro f
      apply Subtype.ext
      funext x
      apply Fin.ext
      dsimp only [finSurjFromSplit, finSurjToSplit]
      by_cases hx : x ∈ Finset.univ.filter (fun y => (f.1 y).1 < m₁)
      · rw [dif_pos hx]
      · rw [dif_neg hx]
        dsimp only
        have hnot : ¬ (f.1 x).1 < m₁ := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        omega
    right_inv := by
      rintro ⟨i, ⟨S, hS⟩, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩
      refine finSurjSplit_ext _ _ ?_ ?_ ?_
      · ext x
        simp only [finSurjToSplit, finSurjFromSplit, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ S
        · rw [dif_pos hx]
          simp [hx, (f₁ ⟨x, hx⟩).2]
        · rw [dif_neg hx]
          dsimp only
          simp only [hx, iff_false, not_lt]
          omega
      · intro x _ hq
        apply Fin.ext
        dsimp only [finSurjToSplit, finSurjFromSplit]
        rw [dif_pos hq]
      · intro x _ hq
        apply Fin.ext
        dsimp only [finSurjToSplit, finSurjFromSplit]
        rw [dif_neg hq]
        dsimp only
        omega
  }⟩

end OMA.S_mo_476516

theorem OMA.solution : type_of% @OMA.S_mo_476516.main :=
  ⟨OMA.S_mo_476516.part1_linearSurj_isPathConnected,
   OMA.S_mo_476516.part2_normalizer_eq,
   OMA.S_mo_476516.part3_adj_trivialization,
   OMA.S_mo_476516.part4_obstructions,
   OMA.S_mo_476516.part5_fin_surj_split⟩
