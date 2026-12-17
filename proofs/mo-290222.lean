import OMAStatements.S_mo_290222
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# Proof of `mo-290222`: Conformal Dimension and Highest Weight States of Coset CFT

We prove all parts of `OMA.S_mo_290222.main`:
1. General Goddard–Kent–Olive (GKO) coset Virasoro theorem and highest-weight state
   characterization for `G_{k₁} / H_{k₂}`.
2. Lie superalgebra `gl(M|N)`: graded antisymmetry, graded Jacobi identity, vanishing of the
   supertrace on homogeneous supercommutators, and invariance of the supertrace bilinear form.
3. Standard block embedding `gl(L) ↪ gl(M|N)` (`L ≤ M`), unit Dynkin index (`k₂ = k₁`),
   exact commutant characterization, and the trivial embedding `M = L` with commutant
   `u(1) ⊕ u(N)`.
4. Explicit quadratic Casimir `C₂`, Sugawara conformal dimensions, orthogonal `sl(M|N) ⊕ u(1)`
   splitting, `U(1)_k` specialization, and `M = L` coset central charge and conformal dimensions.
-/

namespace OMA.P_mo_290222

open OMA.S_mo_290222

/-! ### Section 1: General GKO Coset Virasoro Theorem (Part 1) -/

private theorem part1_gko_coset
    (V : Type) [AddCommGroup V] [Module ℚ V] (ι : Type)
    (LG LH : ℤ → (V →ₗ[ℚ] V)) (cG cH : ℚ) (JH : ι → ℤ → (V →ₗ[ℚ] V))
    (hLG : ∀ m n : ℤ,
      (LG m).comp (LG n) - (LG n).comp (LG m) =
        ((m - n : ℤ) : ℚ) • LG (m + n) +
        (if m + n = 0 then (cG / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id)
    (hLH : ∀ m n : ℤ,
      (LH m).comp (LH n) - (LH n).comp (LH m) =
        ((m - n : ℤ) : ℚ) • LH (m + n) +
        (if m + n = 0 then (cH / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id)
    (hGKO : ∀ m n : ℤ,
      (LG m).comp (LH n) - (LH n).comp (LG m) =
        (LH m).comp (LH n) - (LH n).comp (LH m))
    (hJH : ∀ (a : ι) (m n : ℤ),
      (LG m).comp (JH a n) - (JH a n).comp (LG m) =
        (LH m).comp (JH a n) - (JH a n).comp (LH m)) :
    let Lcoset : ℤ → (V →ₗ[ℚ] V) := fun n => LG n - LH n
    (∀ m n : ℤ, (Lcoset m).comp (LH n) = (LH n).comp (Lcoset m)) ∧
    (∀ (a : ι) (m n : ℤ), (Lcoset m).comp (JH a n) = (JH a n).comp (Lcoset m)) ∧
    (∀ m n : ℤ,
      (Lcoset m).comp (Lcoset n) - (Lcoset n).comp (Lcoset m) =
        ((m - n : ℤ) : ℚ) • Lcoset (m + n) +
        (if m + n = 0 then ((cG - cH) / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id) ∧
    (∀ (hH : ℚ) (v : V),
      (∀ a : ι, ∀ n : ℤ, 0 < n → JH a n v = 0) →
      (∀ n : ℤ, 0 < n → LH n v = 0) →
      LH 0 v = hH • v →
      ∀ m : ℤ,
        (∀ a : ι, ∀ n : ℤ, 0 < n → JH a n (Lcoset m v) = 0) ∧
        (∀ n : ℤ, 0 < n → LH n (Lcoset m v) = 0) ∧
        LH 0 (Lcoset m v) = hH • Lcoset m v) ∧
    (∀ (hG hH : ℚ) (d : ℕ) (v : V),
      (∀ n : ℤ, 0 < n → LH n v = 0) →
      LH 0 v = hH • v →
      LG 0 v = (hG + (d : ℚ)) • v →
      Lcoset 0 v = (hG - hH + (d : ℚ)) • v ∧
      ((∀ n : ℤ, 0 < n → Lcoset n v = 0) ↔ (∀ n : ℤ, 0 < n → LG n v = 0))) := by
  intro Lcoset
  have hcomm_H : ∀ m n : ℤ, (Lcoset m).comp (LH n) = (LH n).comp (Lcoset m) := by
    intro m n
    ext v
    have hv := LinearMap.congr_fun (hGKO m n) v
    simp only [Lcoset, LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at hv ⊢
    have hdiff : (LG m (LH n v) - LH m (LH n v)) - (LH n (LG m v) - LH n (LH m v)) =
        (LG m (LH n v) - LH n (LG m v)) - (LH m (LH n v) - LH n (LH m v)) := by abel
    rw [← sub_eq_zero, hdiff, hv, sub_self]
  have hcomm_J : ∀ (a : ι) (m n : ℤ), (Lcoset m).comp (JH a n) = (JH a n).comp (Lcoset m) := by
    intro a m n
    ext v
    have hv := LinearMap.congr_fun (hJH a m n) v
    simp only [Lcoset, LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at hv ⊢
    have hdiff : (LG m (JH a n v) - LH m (JH a n v)) - (JH a n (LG m v) - JH a n (LH m v)) =
        (LG m (JH a n v) - JH a n (LG m v)) - (LH m (JH a n v) - JH a n (LH m v)) := by abel
    rw [← sub_eq_zero, hdiff, hv, sub_self]
  refine ⟨hcomm_H, hcomm_J, ?_, ?_, ?_⟩
  · intro m n
    have h1 := hLG m n
    have h2 := hLH m n
    have h3 := hGKO m n
    have h4 := hGKO n m
    ext v
    have hv1 := LinearMap.congr_fun h1 v
    have hv2 := LinearMap.congr_fun h2 v
    have hv3 := LinearMap.congr_fun h3 v
    have hv4 := LinearMap.congr_fun h4 v
    simp only [Lcoset, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_sub] at hv1 hv2 hv3 hv4 ⊢
    have hdiff : LG m (LG n v) - LH m (LG n v) - (LG m (LH n v) - LH m (LH n v)) -
        (LG n (LG m v) - LH n (LG m v) - (LG n (LH m v) - LH n (LH m v))) =
        (LG m (LG n v) - LG n (LG m v)) - (LH m (LH n v) - LH n (LH m v)) := by
      have hsum : (LG m (LH n v) - LH n (LG m v)) - (LG n (LH m v) - LH m (LG n v)) =
          2 • (LH m (LH n v) - LH n (LH m v)) := by
        rw [hv3, hv4, two_smul]; abel
      have hsub1 : LG m (LG n v) - LH m (LG n v) - (LG m (LH n v) - LH m (LH n v)) -
          (LG n (LG m v) - LH n (LG m v) - (LG n (LH m v) - LH n (LH m v))) -
          ((LG m (LG n v) - LG n (LG m v)) - (LH m (LH n v) - LH n (LH m v))) =
          2 • (LH m (LH n v) - LH n (LH m v)) -
          ((LG m (LH n v) - LH n (LG m v)) - (LG n (LH m v) - LH m (LG n v))) := by
        rw [two_smul]; abel
      rw [hsum, sub_self] at hsub1
      exact sub_eq_zero.mp hsub1
    rw [hdiff, hv1, hv2]
    split_ifs with hmn
    · rw [smul_sub]
      have hsc : ((cG - cH) / 12) * ((m ^ 3 - m : ℤ) : ℚ) =
          (cG / 12) * ((m ^ 3 - m : ℤ) : ℚ) - (cH / 12) * ((m ^ 3 - m : ℤ) : ℚ) := by ring
      rw [hsc, sub_smul]
      abel
    · rw [zero_smul, add_zero, add_zero, add_zero, smul_sub]
  · intro hH v hvJ hvH hvH0 m
    refine ⟨fun a n hn => ?_, fun n hn => ?_, ?_⟩
    · have h := LinearMap.congr_fun (hcomm_J a m n) v
      simp only [LinearMap.comp_apply] at h
      rw [← h, hvJ a n hn, map_zero]
    · have h := LinearMap.congr_fun (hcomm_H m n) v
      simp only [LinearMap.comp_apply] at h
      rw [← h, hvH n hn, map_zero]
    · have h := LinearMap.congr_fun (hcomm_H m 0) v
      simp only [LinearMap.comp_apply] at h
      rw [← h, hvH0, map_smul]
  · intro hG hH d v hvH hvH0 hvG0
    constructor
    · simp only [Lcoset, LinearMap.sub_apply, hvG0, hvH0]
      rw [← sub_smul]
      congr 1; ring
    · constructor
      · intro hpos n hn
        have h := hpos n hn
        simp only [Lcoset, LinearMap.sub_apply, hvH n hn, sub_zero] at h
        exact h
      · intro hpos n hn
        simp only [Lcoset, LinearMap.sub_apply, hvH n hn, hpos n hn, sub_zero]

/-! ### Section 2: Lie Superalgebra `gl(M|N)` and Supertrace Invariance (Part 2) -/

private lemma isHomog_mul {M N : ℕ} {pX pY : Bool}
    {X Y : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ}
    (hX : isHomog pX X) (hY : isHomog pY Y) :
    isHomog (xor pX pY) (X * Y) := by
  cases pX <;> cases pY
  · simp only [Bool.false_xor, isHomog, Bool.false_eq_true, ↓reduceIte] at hX hY ⊢
    refine ⟨fun i j => ?_, fun j i => ?_⟩
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∀ k : Fin M, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inr j) = 0 :=
        fun k => by rw [hY.1 k j, mul_zero]
      have h2 : ∀ k : Fin N, X (Sum.inl i) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j) = 0 :=
        fun k => by rw [hX.1 i k, zero_mul]
      simp [h1, h2]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∀ k : Fin M, X (Sum.inr j) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i) = 0 :=
        fun k => by rw [hX.2 j k, zero_mul]
      have h2 : ∀ k : Fin N, X (Sum.inr j) (Sum.inr k) * Y (Sum.inr k) (Sum.inl i) = 0 :=
        fun k => by rw [hY.2 k i, mul_zero]
      simp [h1, h2]
  · simp only [Bool.false_xor, isHomog, Bool.false_eq_true, ↓reduceIte] at hX hY ⊢
    refine ⟨fun i₁ i₂ => ?_, fun j₁ j₂ => ?_⟩
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∀ k : Fin M, X (Sum.inl i₁) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i₂) = 0 :=
        fun k => by rw [hY.1 k i₂, mul_zero]
      have h2 : ∀ k : Fin N, X (Sum.inl i₁) (Sum.inr k) * Y (Sum.inr k) (Sum.inl i₂) = 0 :=
        fun k => by rw [hX.1 i₁ k, zero_mul]
      simp [h1, h2]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∀ k : Fin M, X (Sum.inr j₁) (Sum.inl k) * Y (Sum.inl k) (Sum.inr j₂) = 0 :=
        fun k => by rw [hX.2 j₁ k, zero_mul]
      have h2 : ∀ k : Fin N, X (Sum.inr j₁) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j₂) = 0 :=
        fun k => by rw [hY.2 k j₂, mul_zero]
      simp [h1, h2]
  · simp only [Bool.true_xor, Bool.not_false, isHomog, Bool.false_eq_true, ↓reduceIte] at hX hY ⊢
    refine ⟨fun i₁ i₂ => ?_, fun j₁ j₂ => ?_⟩
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∀ k : Fin M, X (Sum.inl i₁) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i₂) = 0 :=
        fun k => by rw [hX.1 i₁ k, zero_mul]
      have h2 : ∀ k : Fin N, X (Sum.inl i₁) (Sum.inr k) * Y (Sum.inr k) (Sum.inl i₂) = 0 :=
        fun k => by rw [hY.2 k i₂, mul_zero]
      simp [h1, h2]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∀ k : Fin M, X (Sum.inr j₁) (Sum.inl k) * Y (Sum.inl k) (Sum.inr j₂) = 0 :=
        fun k => by rw [hY.1 k j₂, mul_zero]
      have h2 : ∀ k : Fin N, X (Sum.inr j₁) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j₂) = 0 :=
        fun k => by rw [hX.2 j₁ k, zero_mul]
      simp [h1, h2]
  · simp only [Bool.true_xor, Bool.not_true, isHomog, Bool.false_eq_true, ↓reduceIte] at hX hY ⊢
    refine ⟨fun i j => ?_, fun j i => ?_⟩
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∀ k : Fin M, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inr j) = 0 :=
        fun k => by rw [hX.1 i k, zero_mul]
      have h2 : ∀ k : Fin N, X (Sum.inl i) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j) = 0 :=
        fun k => by rw [hY.2 k j, mul_zero]
      simp [h1, h2]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∀ k : Fin M, X (Sum.inr j) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i) = 0 :=
        fun k => by rw [hY.1 k i, mul_zero]
      have h2 : ∀ k : Fin N, X (Sum.inr j) (Sum.inr k) * Y (Sum.inr k) (Sum.inl i) = 0 :=
        fun k => by rw [hX.2 j k, zero_mul]
      simp [h1, h2]

private lemma superTrace_sub {M N : ℕ}
    (X Y : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) :
    superTrace (X - Y) = superTrace X - superTrace Y := by
  simp only [superTrace, Matrix.sub_apply, Finset.sum_sub_distrib]
  ring

private lemma superTrace_smul {M N : ℕ} (c : ℚ)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) :
    superTrace (c • X) = c * superTrace X := by
  simp only [superTrace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma superTrace_superBracket_zero {M N : ℕ} {pX pY : Bool}
    {X Y : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ}
    (hX : isHomog pX X) (hY : isHomog pY Y) :
    superTrace (superBracket pX pY X Y) = 0 := by
  unfold superBracket
  rw [superTrace_sub, superTrace_smul]
  cases pX <;> cases pY
  · simp only [isHomog, Bool.false_eq_true, ↓reduceIte] at hX hY
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, superTrace,
      Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : ∀ i : Fin M, ∑ j : Fin N, X (Sum.inl i) (Sum.inr j) * Y (Sum.inr j) (Sum.inl i) = 0 :=
      fun i => Finset.sum_eq_zero fun j _ => by rw [hX.1 i j, zero_mul]
    have h2 : ∀ j : Fin N, ∑ i : Fin M, X (Sum.inr j) (Sum.inl i) * Y (Sum.inl i) (Sum.inr j) = 0 :=
      fun j => Finset.sum_eq_zero fun i _ => by rw [hX.2 j i, zero_mul]
    have h3 : ∀ i : Fin M, ∑ j : Fin N, Y (Sum.inl i) (Sum.inr j) * X (Sum.inr j) (Sum.inl i) = 0 :=
      fun i => Finset.sum_eq_zero fun j _ => by rw [hY.1 i j, zero_mul]
    have h4 : ∀ j : Fin N, ∑ i : Fin M, Y (Sum.inr j) (Sum.inl i) * X (Sum.inl i) (Sum.inr j) = 0 :=
      fun j => Finset.sum_eq_zero fun i _ => by rw [hY.2 j i, zero_mul]
    simp only [h1, h2, h3, h4, add_zero, zero_add]
    have hM : ∑ i : Fin M, ∑ k : Fin M, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i) =
        ∑ i : Fin M, ∑ k : Fin M, Y (Sum.inl i) (Sum.inl k) * X (Sum.inl k) (Sum.inl i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hN : ∑ j : Fin N, ∑ k : Fin N, X (Sum.inr j) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j) =
        ∑ j : Fin N, ∑ k : Fin N, Y (Sum.inr j) (Sum.inr k) * X (Sum.inr k) (Sum.inr j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hM, hN, sub_self]
  · have hXY := isHomog_mul hX hY
    have hYX := isHomog_mul hY hX
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, isHomog, ↓reduceIte] at hXY hYX
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, superTrace]
    have h1 : ∀ i : Fin M, (X * Y) (Sum.inl i) (Sum.inl i) = 0 := fun i => hXY.1 i i
    have h2 : ∀ j : Fin N, (X * Y) (Sum.inr j) (Sum.inr j) = 0 := fun j => hXY.2 j j
    have h3 : ∀ i : Fin M, (Y * X) (Sum.inl i) (Sum.inl i) = 0 := fun i => hYX.1 i i
    have h4 : ∀ j : Fin N, (Y * X) (Sum.inr j) (Sum.inr j) = 0 := fun j => hYX.2 j j
    simp [h1, h2, h3, h4]
  · have hXY := isHomog_mul hX hY
    have hYX := isHomog_mul hY hX
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, isHomog, ↓reduceIte] at hXY hYX
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul, superTrace]
    have h1 : ∀ i : Fin M, (X * Y) (Sum.inl i) (Sum.inl i) = 0 := fun i => hXY.1 i i
    have h2 : ∀ j : Fin N, (X * Y) (Sum.inr j) (Sum.inr j) = 0 := fun j => hXY.2 j j
    have h3 : ∀ i : Fin M, (Y * X) (Sum.inl i) (Sum.inl i) = 0 := fun i => hYX.1 i i
    have h4 : ∀ j : Fin N, (Y * X) (Sum.inr j) (Sum.inr j) = 0 := fun j => hYX.2 j j
    simp [h1, h2, h3, h4]
  · simp only [isHomog, ↓reduceIte] at hX hY
    simp only [Bool.true_and, ↓reduceIte, superTrace, Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : ∀ i : Fin M, ∑ k : Fin M, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i) = 0 :=
      fun i => Finset.sum_eq_zero fun k _ => by rw [hX.1 i k, zero_mul]
    have h2 : ∀ j : Fin N, ∑ k : Fin N, X (Sum.inr j) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j) = 0 :=
      fun j => Finset.sum_eq_zero fun k _ => by rw [hX.2 j k, zero_mul]
    have h3 : ∀ i : Fin M, ∑ k : Fin M, Y (Sum.inl i) (Sum.inl k) * X (Sum.inl k) (Sum.inl i) = 0 :=
      fun i => Finset.sum_eq_zero fun k _ => by rw [hY.1 i k, zero_mul]
    have h4 : ∀ j : Fin N, ∑ k : Fin N, Y (Sum.inr j) (Sum.inr k) * X (Sum.inr k) (Sum.inr j) = 0 :=
      fun j => Finset.sum_eq_zero fun k _ => by rw [hY.2 j k, zero_mul]
    simp only [h1, h2, h3, h4, add_zero, zero_add]
    have hMN1 : ∑ i : Fin M, ∑ j : Fin N, X (Sum.inl i) (Sum.inr j) * Y (Sum.inr j) (Sum.inl i) =
        ∑ j : Fin N, ∑ i : Fin M, Y (Sum.inr j) (Sum.inl i) * X (Sum.inl i) (Sum.inr j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hMN2 : ∑ i : Fin M, ∑ j : Fin N, Y (Sum.inl i) (Sum.inr j) * X (Sum.inr j) (Sum.inl i) =
        ∑ j : Fin N, ∑ i : Fin M, X (Sum.inr j) (Sum.inl i) * Y (Sum.inl i) (Sum.inr j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hMN1, hMN2]
    ring

private lemma superTrace_mul_comm_homog {M N : ℕ} {pA pB : Bool}
    {A B : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ}
    (hA : isHomog pA A) (hB : isHomog pB B) :
    superTrace (A * B) = (if pA && pB then (-1 : ℚ) else 1) * superTrace (B * A) := by
  have h := superTrace_superBracket_zero hA hB
  unfold superBracket at h
  rw [superTrace_sub, superTrace_smul] at h
  exact sub_eq_zero.mp h

private theorem part2_glMN_superalgebra
    (M N : ℕ) (pX pY pZ : Bool)
    (X Y Z : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) :
    superBracket pX pY X Y =
      -(if pX && pY then (-1 : ℚ) else 1) • superBracket pY pX Y X ∧
    superBracket pX (xor pY pZ) X (superBracket pY pZ Y Z) =
      superBracket (xor pX pY) pZ (superBracket pX pY X Y) Z +
      (if pX && pY then (-1 : ℚ) else 1) •
        superBracket pY (xor pX pZ) Y (superBracket pX pZ X Z) ∧
    (isHomog pX X → isHomog pY Y → superTrace (superBracket pX pY X Y) = 0) ∧
    (isHomog pX X → isHomog pY Y → isHomog pZ Z →
      superTrace (superBracket pX pY X Y * Z) =
        superTrace (X * superBracket pY pZ Y Z)) := by
  refine ⟨?_, ?_, superTrace_superBracket_zero, ?_⟩
  · cases pX <;> cases pY <;>
      simp only [superBracket, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, one_smul, neg_smul, sub_neg_eq_add, neg_neg] <;> abel
  · cases pX <;> cases pY <;> cases pZ <;>
      simp only [superBracket, Bool.false_and, Bool.and_false, Bool.true_and, Bool.xor_false,
        Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul, sub_neg_eq_add,
        mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_assoc] <;> abel
  · intro hX hY hZ
    unfold superBracket
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, superTrace_sub, superTrace_sub,
      superTrace_smul, superTrace_smul, Matrix.mul_assoc]
    congr 1
    rw [Matrix.mul_assoc Y X Z, superTrace_mul_comm_homog hY (isHomog_mul hX hZ),
      Matrix.mul_assoc X Z Y, ← mul_assoc]
    congr 1
    cases pX <;> cases pY <;> cases pZ <;> simp

/-! ### Section 3: Block Embedding `gl(L) ↪ gl(M|N)` and Commutant (Part 3) -/

private lemma embedGL_apply_inl_inl {L M N : ℕ} (hLM : L ≤ M)
    (A : Matrix (Fin L) (Fin L) ℚ) (i j : Fin L) :
    embedGL (M := M) (N := N) A (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j)) =
      A i j := by
  simp [embedGL, i.2, j.2]

private lemma embedGL_mul_eq {L M N : ℕ} (hLM : L ≤ M)
    (A B : Matrix (Fin L) (Fin L) ℚ) :
    embedGL (M := M) (N := N) (A * B) =
      embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B := by
  ext r c
  rcases r with i | i <;> rcases c with j | j
  · simp only [embedGL, Matrix.mul_apply, Fintype.sum_sum_type, mul_zero,
      Finset.sum_const_zero, add_zero]
    by_cases hi : i.1 < L
    · by_cases hj : j.1 < L
      · simp only [hi, hj, ↓reduceDIte]
        have hsum : ∑ k : Fin M,
            (if hk : k.1 < L then A ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0) *
            (if hk : k.1 < L then B ⟨k.1, hk⟩ ⟨j.1, hj⟩ else 0) =
            ∑ k : Fin L, A ⟨i.1, hi⟩ k * B k ⟨j.1, hj⟩ := by
          rw [← Finset.sum_filter_of_ne (p := fun k : Fin M => k.1 < L) (fun k _ hk => by
            by_contra h; exact hk (by simp [h]))]
          symm
          refine Finset.sum_nbij (fun k : Fin L => Fin.castLE hLM k) ?_ ?_ ?_ ?_
          · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
          · intro k₁ _ k₂ _ h; exact Fin.castLE_injective hLM h
          · intro k hk; exact ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro k _; simp [k.2]
        exact hsum.symm
      · simp [hi, hj]
    · simp [hi]
  · simp [embedGL, Matrix.mul_apply]
  · simp [embedGL, Matrix.mul_apply]
  · simp [embedGL, Matrix.mul_apply]

private lemma embedGL_superTrace {L M N : ℕ} (hLM : L ≤ M)
    (A B : Matrix (Fin L) (Fin L) ℚ) :
    superTrace (embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B) =
      Matrix.trace (A * B) := by
  rw [← embedGL_mul_eq hLM]
  simp only [superTrace, embedGL, Finset.sum_const_zero, sub_zero, Matrix.trace, Matrix.diag]
  rw [← Finset.sum_filter_of_ne (p := fun i : Fin M => i.1 < L) (fun i _ hi => by
    by_contra h; exact hi (by simp [h]))]
  symm
  refine Finset.sum_nbij (fun i : Fin L => Fin.castLE hLM i) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
  · intro i₁ _ i₂ _ h; exact Fin.castLE_injective hLM h
  · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _; simp [i.2]

private lemma embedGL_single_mul {L M N : ℕ} (hLM : L ≤ M) (a b : Fin L)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (r c : Fin M ⊕ Fin N) :
    (embedGL (M := M) (N := N) (Matrix.single a b (1 : ℚ)) * X) r c =
      if r = Sum.inl (Fin.castLE hLM a) then X (Sum.inl (Fin.castLE hLM b)) c else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hN : ∑ k : Fin N, embedGL (M := M) (N := N) (Matrix.single a b (1 : ℚ)) r (Sum.inr k) *
      X (Sum.inr k) c = 0 :=
    Finset.sum_eq_zero fun k _ => by rcases r with i | i <;> simp [embedGL]
  rw [hN, add_zero]
  rcases r with i | i
  · by_cases hi : i = Fin.castLE hLM a
    · subst hi
      rw [if_pos rfl]
      rw [Finset.sum_eq_single (Fin.castLE hLM b)]
      · simp [embedGL, a.2, b.2]
      · intro k _ hk
        by_cases hkL : k.1 < L
        · have hne : (⟨k.1, hkL⟩ : Fin L) ≠ b := fun h => hk (Fin.ext (congrArg (Fin.val (n := L)) h))
          simp [embedGL, a.2, hkL, Ne.symm hne]
        · simp [embedGL, a.2, hkL]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg (by intro h; exact hi (Sum.inl.inj h))]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hiL : i.1 < L
      · have hne : (⟨i.1, hiL⟩ : Fin L) ≠ a := fun h => hi (Fin.ext (congrArg (Fin.val (n := L)) h))
        by_cases hkL : k.1 < L
        · simp [embedGL, hiL, hkL, Ne.symm hne]
        · simp [embedGL, hiL, hkL]
      · simp [embedGL, hiL]
  · simp [embedGL]

private lemma mul_embedGL_single {L M N : ℕ} (hLM : L ≤ M) (a b : Fin L)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) (r c : Fin M ⊕ Fin N) :
    (X * embedGL (M := M) (N := N) (Matrix.single a b (1 : ℚ))) r c =
      if c = Sum.inl (Fin.castLE hLM b) then X r (Sum.inl (Fin.castLE hLM a)) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hN : ∑ k : Fin N, X r (Sum.inr k) *
      embedGL (M := M) (N := N) (Matrix.single a b (1 : ℚ)) (Sum.inr k) c = 0 :=
    Finset.sum_eq_zero fun k _ => by rcases c with j | j <;> simp [embedGL]
  rw [hN, add_zero]
  rcases c with j | j
  · by_cases hj : j = Fin.castLE hLM b
    · subst hj
      rw [if_pos rfl]
      rw [Finset.sum_eq_single (Fin.castLE hLM a)]
      · simp [embedGL, a.2, b.2]
      · intro k _ hk
        by_cases hkL : k.1 < L
        · have hne : (⟨k.1, hkL⟩ : Fin L) ≠ a := fun h => hk (Fin.ext (congrArg (Fin.val (n := L)) h))
          simp [embedGL, b.2, hkL, Ne.symm hne]
        · simp [embedGL, hkL]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg (by intro h; exact hj (Sum.inl.inj h))]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hjL : j.1 < L
      · have hne : (⟨j.1, hjL⟩ : Fin L) ≠ b := fun h => hj (Fin.ext (congrArg (Fin.val (n := L)) h))
        by_cases hkL : k.1 < L
        · simp [embedGL, hjL, hkL, Ne.symm hne]
        · simp [embedGL, hkL]
      · simp [embedGL, hjL]
  · simp [embedGL]

private theorem part3a_embedding_commutant (L M N : ℕ) (hLM : L ≤ M) :
    Function.Injective (embedGL (L := L) (M := M) (N := N)) ∧
    (∀ A B : Matrix (Fin L) (Fin L) ℚ,
      embedGL (M := M) (N := N) (A * B) =
        embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B ∧
      isHomog false (embedGL (M := M) (N := N) A) ∧
      superTrace (embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B) =
        Matrix.trace (A * B)) ∧
    (∀ X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ,
      (∀ A : Matrix (Fin L) (Fin L) ℚ,
        embedGL (M := M) (N := N) A * X = X * embedGL (M := M) (N := N) A) ↔
      ((∃ c : ℚ, ∀ i j : Fin L,
          X (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j)) = if i = j then c else 0) ∧
       (∀ (i : Fin L) (j : Fin M), L ≤ j.1 →
          X (Sum.inl (Fin.castLE hLM i)) (Sum.inl j) = 0 ∧
          X (Sum.inl j) (Sum.inl (Fin.castLE hLM i)) = 0) ∧
       (∀ (i : Fin L) (j : Fin N),
          X (Sum.inl (Fin.castLE hLM i)) (Sum.inr j) = 0 ∧
          X (Sum.inr j) (Sum.inl (Fin.castLE hLM i)) = 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hAB
    ext i j
    have h := congrFun (congrFun hAB (Sum.inl (Fin.castLE hLM i))) (Sum.inl (Fin.castLE hLM j))
    simpa [embedGL_apply_inl_inl hLM] using h
  · intro A B
    refine ⟨embedGL_mul_eq hLM A B, ?_, embedGL_superTrace hLM A B⟩
    simp [isHomog, embedGL]
  · intro X
    constructor
    · intro hcomm
      have hdiag : ∀ (i j : Fin L), i ≠ j →
          X (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j)) = 0 := by
        intro i j hij
        have h := congrFun (congrFun (hcomm (Matrix.single i i 1))
          (Sum.inl (Fin.castLE hLM i))) (Sum.inl (Fin.castLE hLM j))
        rw [embedGL_single_mul hLM, mul_embedGL_single hLM, if_pos rfl] at h
        have hne : Sum.inl (Fin.castLE hLM j) ≠ (Sum.inl (Fin.castLE hLM i) : Fin M ⊕ Fin N) := by
          intro heq; exact hij (Fin.ext (congrArg Fin.val (Sum.inl.inj heq)).symm)
        rwa [if_neg hne] at h
      have heq_diag : ∀ (i j : Fin L),
          X (Sum.inl (Fin.castLE hLM j)) (Sum.inl (Fin.castLE hLM j)) =
          X (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM i)) := by
        intro i j
        have h := congrFun (congrFun (hcomm (Matrix.single i j 1))
          (Sum.inl (Fin.castLE hLM i))) (Sum.inl (Fin.castLE hLM j))
        rw [embedGL_single_mul hLM, mul_embedGL_single hLM, if_pos rfl, if_pos rfl] at h
        exact h
      refine ⟨?_, ?_, ?_⟩
      · by_cases hL : L = 0
        · subst hL
          exact ⟨0, fun i => Fin.elim0 i⟩
        · have h0 : 0 < L := Nat.pos_of_ne_zero hL
          refine ⟨X (Sum.inl (Fin.castLE hLM ⟨0, h0⟩)) (Sum.inl (Fin.castLE hLM ⟨0, h0⟩)),
            fun i j => ?_⟩
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl]; exact heq_diag ⟨0, h0⟩ i
          · rw [if_neg hij]; exact hdiag i j hij
      · intro i j hjL
        have hne : Sum.inl j ≠ (Sum.inl (Fin.castLE hLM i) : Fin M ⊕ Fin N) := by
          intro h; have := congrArg Fin.val (Sum.inl.inj h); dsimp at this; omega
        constructor
        · have h := congrFun (congrFun (hcomm (Matrix.single i i 1))
            (Sum.inl (Fin.castLE hLM i))) (Sum.inl j)
          rw [embedGL_single_mul hLM, mul_embedGL_single hLM, if_pos rfl, if_neg hne] at h
          exact h
        · have h := congrFun (congrFun (hcomm (Matrix.single i i 1))
            (Sum.inl j)) (Sum.inl (Fin.castLE hLM i))
          rw [embedGL_single_mul hLM, mul_embedGL_single hLM, if_neg hne, if_pos rfl] at h
          exact h.symm
      · intro i j
        constructor
        · have h := congrFun (congrFun (hcomm (Matrix.single i i 1))
            (Sum.inl (Fin.castLE hLM i))) (Sum.inr j)
          rw [embedGL_single_mul hLM, mul_embedGL_single hLM, if_pos rfl] at h
          simpa using h
        · have h := congrFun (congrFun (hcomm (Matrix.single i i 1))
            (Sum.inr j)) (Sum.inl (Fin.castLE hLM i))
          rw [embedGL_single_mul hLM, mul_embedGL_single hLM, if_pos rfl] at h
          simpa using h.symm
    · rintro ⟨⟨c, hc⟩, hM0, hN0⟩ A
      ext r c'
      simp only [Matrix.mul_apply, Fintype.sum_sum_type]
      have hR1 : ∀ k : Fin N, embedGL (M := M) (N := N) A r (Sum.inr k) * X (Sum.inr k) c' = 0 :=
        fun k => by rcases r with i | i <;> simp [embedGL]
      have hR2 : ∀ k : Fin N, X r (Sum.inr k) * embedGL (M := M) (N := N) A (Sum.inr k) c' = 0 :=
        fun k => by rcases c' with j | j <;> simp [embedGL]
      simp only [hR1, hR2, Finset.sum_const_zero, add_zero]
      rcases r with i | i <;> rcases c' with j | j
      · by_cases hi : i.1 < L <;> by_cases hj : j.1 < L
        · have hLHS : ∑ k : Fin M, embedGL (M := M) (N := N) A (Sum.inl i) (Sum.inl k) *
              X (Sum.inl k) (Sum.inl j) = A ⟨i.1, hi⟩ ⟨j.1, hj⟩ * c := by
            rw [Finset.sum_eq_single j]
            · have hXjj := hc ⟨j.1, hj⟩ ⟨j.1, hj⟩
              simp only [↓reduceIte] at hXjj
              have hj_eq : Fin.castLE hLM ⟨j.1, hj⟩ = j := Fin.ext rfl
              rw [hj_eq] at hXjj
              simp [embedGL, hi, hj, hXjj]
            · intro k _ hkj
              by_cases hk : k.1 < L
              · have hne : (⟨k.1, hk⟩ : Fin L) ≠ ⟨j.1, hj⟩ :=
                  fun h => hkj (Fin.ext (congrArg (Fin.val (n := L)) h))
                have hXkj := hc ⟨k.1, hk⟩ ⟨j.1, hj⟩
                rw [if_neg hne] at hXkj
                have hk_eq : Fin.castLE hLM ⟨k.1, hk⟩ = k := Fin.ext rfl
                have hj_eq : Fin.castLE hLM ⟨j.1, hj⟩ = j := Fin.ext rfl
                rw [hk_eq, hj_eq] at hXkj
                rw [hXkj, mul_zero]
              · simp [embedGL, hi, hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hRHS : ∑ k : Fin M, X (Sum.inl i) (Sum.inl k) *
              embedGL (M := M) (N := N) A (Sum.inl k) (Sum.inl j) = c * A ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
            rw [Finset.sum_eq_single i]
            · have hXii := hc ⟨i.1, hi⟩ ⟨i.1, hi⟩
              simp only [↓reduceIte] at hXii
              have hi_eq : Fin.castLE hLM ⟨i.1, hi⟩ = i := Fin.ext rfl
              rw [hi_eq] at hXii
              simp [embedGL, hi, hj, hXii]
            · intro k _ hki
              by_cases hk : k.1 < L
              · have hne : (⟨i.1, hi⟩ : Fin L) ≠ ⟨k.1, hk⟩ :=
                  fun h => hki (Fin.ext (congrArg (Fin.val (n := L)) h.symm))
                have hXik := hc ⟨i.1, hi⟩ ⟨k.1, hk⟩
                rw [if_neg hne] at hXik
                have hi_eq : Fin.castLE hLM ⟨i.1, hi⟩ = i := Fin.ext rfl
                have hk_eq : Fin.castLE hLM ⟨k.1, hk⟩ = k := Fin.ext rfl
                rw [hi_eq, hk_eq] at hXik
                rw [hXik, zero_mul]
              · simp [embedGL, hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hLHS, hRHS, mul_comm]
        · have hL0 : ∑ k : Fin M, embedGL (M := M) (N := N) A (Sum.inl i) (Sum.inl k) *
              X (Sum.inl k) (Sum.inl j) = 0 := Finset.sum_eq_zero fun k _ => by
            by_cases hk : k.1 < L
            · have h0 := (hM0 ⟨k.1, hk⟩ j (by omega)).1
              have hk_eq : Fin.castLE hLM ⟨k.1, hk⟩ = k := Fin.ext rfl
              rw [hk_eq] at h0; rw [h0, mul_zero]
            · simp [embedGL, hi, hk]
          have hR0 : ∑ k : Fin M, X (Sum.inl i) (Sum.inl k) *
              embedGL (M := M) (N := N) A (Sum.inl k) (Sum.inl j) = 0 :=
            Finset.sum_eq_zero fun k _ => by simp [embedGL, hj]
          rw [hL0, hR0]
        · have hL0 : ∑ k : Fin M, embedGL (M := M) (N := N) A (Sum.inl i) (Sum.inl k) *
              X (Sum.inl k) (Sum.inl j) = 0 :=
            Finset.sum_eq_zero fun k _ => by simp [embedGL, hi]
          have hR0 : ∑ k : Fin M, X (Sum.inl i) (Sum.inl k) *
              embedGL (M := M) (N := N) A (Sum.inl k) (Sum.inl j) = 0 := Finset.sum_eq_zero fun k _ => by
            by_cases hk : k.1 < L
            · have h0 := (hM0 ⟨k.1, hk⟩ i (by omega)).2
              have hk_eq : Fin.castLE hLM ⟨k.1, hk⟩ = k := Fin.ext rfl
              rw [hk_eq] at h0; rw [h0, zero_mul]
            · simp [embedGL, hk]
          rw [hL0, hR0]
        · simp [embedGL, hi, hj]
      · have hL0 : ∑ k : Fin M, embedGL (M := M) (N := N) A (Sum.inl i) (Sum.inl k) *
            X (Sum.inl k) (Sum.inr j) = 0 := Finset.sum_eq_zero fun k _ => by
          by_cases hk : k.1 < L
          · have h0 := (hN0 ⟨k.1, hk⟩ j).1
            have hk_eq : Fin.castLE hLM ⟨k.1, hk⟩ = k := Fin.ext rfl
            rw [hk_eq] at h0; rw [h0, mul_zero]
          · simp [embedGL, hk]
        have hR0 : ∑ k : Fin M, X (Sum.inl i) (Sum.inl k) *
            embedGL (M := M) (N := N) A (Sum.inl k) (Sum.inr j) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [embedGL]
        rw [hL0, hR0]
      · have hL0 : ∑ k : Fin M, embedGL (M := M) (N := N) A (Sum.inr i) (Sum.inl k) *
            X (Sum.inl k) (Sum.inl j) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [embedGL]
        have hR0 : ∑ k : Fin M, X (Sum.inr i) (Sum.inl k) *
            embedGL (M := M) (N := N) A (Sum.inl k) (Sum.inl j) = 0 := Finset.sum_eq_zero fun k _ => by
          by_cases hk : k.1 < L
          · have h0 := (hN0 ⟨k.1, hk⟩ i).2
            have hk_eq : Fin.castLE hLM ⟨k.1, hk⟩ = k := Fin.ext rfl
            rw [hk_eq] at h0; rw [h0, zero_mul]
          · simp [embedGL, hk]
        rw [hL0, hR0]
      · simp [embedGL]

private theorem part3b_trivial_embedding (M N : ℕ)
    (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) :
    (∀ A : Matrix (Fin M) (Fin M) ℚ,
      embedGL (M := M) (N := N) A * X = X * embedGL (M := M) (N := N) A) ↔
    ∃ (c : ℚ) (D : Matrix (Fin N) (Fin N) ℚ),
      X = Matrix.fromBlocks (c • (1 : Matrix (Fin M) (Fin M) ℚ)) 0 0 D := by
  rw [(part3a_embedding_commutant M M N (le_refl M)).2.2 X]
  constructor
  · rintro ⟨⟨c, hc⟩, _, hN0⟩
    refine ⟨c, Matrix.of (fun j₁ j₂ => X (Sum.inr j₁) (Sum.inr j₂)), ?_⟩
    ext r c'
    rcases r with i | i <;> rcases c' with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      simpa using hc i j
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      simpa using (hN0 i j).1
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      simpa using (hN0 j i).2
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
  · rintro ⟨c, D, rfl⟩
    refine ⟨⟨c, fun i j => ?_⟩, fun i j hj => by omega, fun i j => ?_⟩
    · simp [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    · simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]

/-! ### Section 4: Quadratic Casimir, Central Charges, and Conformal Dimensions (Part 4) -/

private theorem part4_casimir_and_conformal_dim :
    (∀ M N : ℕ, 1 ≤ M →
      casimirGLMN M N (fun i => if i.1 = 0 then 1 else 0) 0 = (M : ℚ) - (N : ℚ)) ∧
    (∀ M N : ℕ, 1 ≤ N →
      casimirGLMN M N 0 (fun j => if j.1 = N - 1 then -1 else 0) = (M : ℚ) - (N : ℚ)) ∧
    (∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      casimirGLMN M N (fun i => if i.1 = 0 then 1 else 0)
        (fun j => if j.1 = N - 1 then -1 else 0) = 2 * ((M : ℚ) - (N : ℚ)) ∧
      u1Charge M N (fun i => if i.1 = 0 then 1 else 0)
        (fun j => if j.1 = N - 1 then -1 else 0) = 0) ∧
    (∀ (M N : ℕ) (k : ℚ) (lam : Fin M → ℚ) (ν : Fin N → ℚ),
      (M : ℚ) - (N : ℚ) ≠ 0 → k ≠ 0 → k + (M : ℚ) - (N : ℚ) ≠ 0 →
      confDimUMN M N k lam ν =
        (casimirGLMN M N lam ν - (u1Charge M N lam ν) ^ 2 / ((M : ℚ) - (N : ℚ))) /
          (2 * (k + (M : ℚ) - (N : ℚ))) +
        (u1Charge M N lam ν) ^ 2 / (2 * k * ((M : ℚ) - (N : ℚ)))) ∧
    (∀ (k q : ℚ), k ≠ 0 → k + 1 ≠ 0 →
      confDimUMN 1 0 k (fun _ => q) Fin.elim0 = q ^ 2 / (2 * k) ∧
      centralChargeUMN 1 0 k = 1) ∧
    (∀ (M N : ℕ) (k : ℚ) (lam : Fin M → ℚ) (ν : Fin N → ℚ) (n : ℕ),
      centralChargeUMN M N k - centralChargeUMN M 0 k =
        k * (((M : ℚ) - (N : ℚ)) ^ 2 - 1) / (k + (M : ℚ) - (N : ℚ)) -
        k * ((M : ℚ) ^ 2 - 1) / (k + (M : ℚ)) ∧
      cosetConfDim M 0 M k k lam Fin.elim0 lam 0 = 0 ∧
      cosetConfDim M N M k k 0 ν 0 n =
        -(∑ j : Fin N, ν j * (ν j + (M : ℚ) + (N : ℚ) - 1 - 2 * (j.1 : ℚ))) /
          (2 * (k + (M : ℚ) - (N : ℚ))) +
        (∑ j : Fin N, ν j) ^ 2 / (2 * k * (k + (M : ℚ) - (N : ℚ))) + (n : ℚ)) := by
  have hdef : ∀ M N : ℕ, 1 ≤ M →
      ∑ i : Fin M, (if i.1 = 0 then (1 : ℚ) else 0) *
        ((if i.1 = 0 then (1 : ℚ) else 0) + (M : ℚ) - (N : ℚ) - 1 - 2 * (i.1 : ℚ)) =
        (M : ℚ) - (N : ℚ) := by
    intro M N hM
    rw [Finset.sum_eq_single ⟨0, hM⟩]
    · simp; ring
    · intro i _ hi
      have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdual : ∀ M N : ℕ, 1 ≤ N →
      ∑ j : Fin N, (if j.1 = N - 1 then (-1 : ℚ) else 0) *
        ((if j.1 = N - 1 then (-1 : ℚ) else 0) + (M : ℚ) + (N : ℚ) - 1 - 2 * (j.1 : ℚ)) =
        -((M : ℚ) - (N : ℚ)) := by
    intro M N hN
    have hlt : N - 1 < N := by omega
    rw [Finset.sum_eq_single ⟨N - 1, hlt⟩]
    · have hcast : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
      simp only [↓reduceIte, hcast]
      ring
    · intro j _ hj
      have hne : j.1 ≠ N - 1 := fun h => hj (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M N hM
    unfold casimirGLMN
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    exact hdef M N hM
  · intro M N hN
    unfold casimirGLMN
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub]
    rw [hdual M N hN, neg_neg]
  · intro M N hM hN
    constructor
    · unfold casimirGLMN
      rw [hdef M N hM, hdual M N hN]
      ring
    · unfold u1Charge
      have h1 : ∑ i : Fin M, (if i.1 = 0 then (1 : ℚ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨0, hM⟩]
        · simp
        · intro i _ hi; simp [show i.1 ≠ 0 from fun h => hi (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ j : Fin N, (if j.1 = N - 1 then (-1 : ℚ) else 0) = -1 := by
        rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
        · simp
        · intro j _ hj; simp [show j.1 ≠ N - 1 from fun h => hj (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]; ring
  · intro M N k lam ν hMN hk hkMN
    unfold confDimUMN
    field_simp [hMN, hk, hkMN]
    ring
  · intro k q hk hk1
    constructor
    · unfold confDimUMN casimirGLMN u1Charge
      simp only [Fin.sum_univ_one, Fin.val_zero, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.cast_one, Nat.cast_zero, sub_zero, add_zero]
      field_simp [hk, hk1]
      ring
    · unfold centralChargeUMN
      simp only [Nat.cast_one, Nat.cast_zero, sub_zero]
      field_simp [hk1]
      ring
  · intro M N k lam ν n
    refine ⟨?_, ?_, ?_⟩
    · unfold centralChargeUMN
      simp only [Nat.cast_zero, sub_zero]
      ring
    · unfold cosetConfDim
      simp
    · unfold cosetConfDim confDimUMN casimirGLMN u1Charge
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Finset.univ_eq_empty,
        Finset.sum_empty, zero_sub, zero_add, add_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_div, sub_zero]

end OMA.P_mo_290222

theorem OMA.solution : type_of% @OMA.S_mo_290222.main :=
  ⟨OMA.P_mo_290222.part1_gko_coset,
   OMA.P_mo_290222.part2_glMN_superalgebra,
   OMA.P_mo_290222.part3a_embedding_commutant,
   OMA.P_mo_290222.part3b_trivial_embedding,
   OMA.P_mo_290222.part4_casimir_and_conformal_dim⟩
