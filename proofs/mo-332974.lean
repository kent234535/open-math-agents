import OMAStatements.S_mo_332974

/-!
# Proof of MathOverflow 332974: Flag variety over quaternions and its Hecke algebra

Complete proof of `OMA.S_mo_332974.main`:
1. Bruhat decomposition `GL_n(ℍ) = ⊔_{w ∈ S_n} B_n(ℍ) P_w B_n(ℍ)` and canonical Schubert cell
   parametrization `C_w ≅ U_w(ℍ) ≅ ℍ^{ℓ(w)}` via Gaussian elimination over the division ring `ℍ`.
2. Tits `BN`-pair double-coset multiplication rules for every simple reflection `s_i = (i, i+1)`.
3. Infinitude of the `B_n(ℍ)`-cosets in `C_{s_0}` for `n ≥ 2`.
4. Cellular Poincaré polynomial `∑_{w ∈ S_n} X^{4 ℓ(w)} = ∏_{k=0}^{n-1} ∑_{j=0}^{k} X^{4 j}` in `ℤ[X]`.
-/

namespace MO332974Proof

open OMA.S_mo_332974

/-!
## Section 1: Upper-Triangular, Unipotent, and Permutation Matrices over `ℍ`
-/

section MatrixHelpers

private theorem quat_mul_neg_add {a b : Quat} (ha : a ≠ 0) :
    a * -(a⁻¹ * b) + b = 0 := by
  calc a * -(a⁻¹ * b) + b
      = a * -(a⁻¹ * b) + a * (a⁻¹ * b) := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    _ = a * (-(a⁻¹ * b) + a⁻¹ * b) := by rw [← mul_add]
    _ = 0 := by rw [neg_add_cancel, mul_zero]

private theorem quat_neg_mul_add {a b : Quat} (ha : a ≠ 0) :
    b + -(b * a⁻¹) * a = 0 := by
  calc b + -(b * a⁻¹) * a
      = (b * a⁻¹) * a + -(b * a⁻¹) * a := by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
    _ = (b * a⁻¹ + -(b * a⁻¹)) * a := by rw [← add_mul]
    _ = 0 := by rw [add_neg_cancel, zero_mul]

private theorem quat_mul_neg_comm_sub (a b c : Quat) :
    a * -b + c = c - a * b := by
  have h : a * -b = -(a * b) :=
    eq_neg_of_add_eq_zero_left (by rw [← mul_add, neg_add_cancel, mul_zero])
  rw [h, sub_eq_add_neg, add_comm]

private theorem isUpperTri_one {n : ℕ} : IsUpperTri (1 : Matrix (Fin n) (Fin n) Quat) := by
  intro i j hji
  simp [ne_of_gt hji]

private theorem isUpperTri_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) Quat}
    (hA : IsUpperTri A) (hB : IsUpperTri B) : IsUpperTri (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
    rw [hB k j hjk, mul_zero]

private theorem isUpperTri_inv_and_diag {n : ℕ} (b : (Matrix (Fin n) (Fin n) Quat)ˣ)
    (hb : IsUpperTri b.val) :
    IsUpperTri b.inv ∧ ∀ i : Fin n, b.val i i ≠ 0 := by
  have hrec : ∀ m : ℕ, (hm : m < n) →
      (∀ i : Fin n, ⟨m, hm⟩ < i → b.inv i ⟨m, hm⟩ = 0) ∧ b.val ⟨m, hm⟩ ⟨m, hm⟩ ≠ 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      let j : Fin n := ⟨m, hm⟩
      have hprev : ∀ (i k : Fin n), k < j → k < i → b.inv i k = 0 := by
        intro i k hkj hki
        exact (ih k.val hkj k.isLt).1 i hki
      have hdiag : b.val j j ≠ 0 := by
        have h1 : (b.inv * b.val) j j = 1 := by
          rw [b.inv_val, Matrix.one_apply, if_pos rfl]
        rw [Matrix.mul_apply, Finset.sum_eq_single j] at h1
        · intro h0
          rw [h0, mul_zero] at h1
          exact zero_ne_one h1
        · intro k _ hkj
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · rw [hprev j k hlt hlt, zero_mul]
          · rw [hb k j hgt, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨fun i hij => ?_, hdiag⟩
      have h0 : (b.inv * b.val) i j = 0 := by
        rw [b.inv_val, Matrix.one_apply, if_neg (ne_of_gt hij)]
      rw [Matrix.mul_apply, Finset.sum_eq_single j] at h0
      · exact (mul_eq_zero.mp h0).resolve_right hdiag
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · rw [hprev i k hlt (lt_trans hlt hij), zero_mul]
        · rw [hb k j hgt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨fun i j hji => (hrec j.val j.isLt).1 i hji, fun i => (hrec i.val i.isLt).2⟩

private theorem isUpperTri_inv {n : ℕ} {b : (Matrix (Fin n) (Fin n) Quat)ˣ}
    (hb : IsUpperTri b.val) : IsUpperTri b.inv :=
  (isUpperTri_inv_and_diag b hb).1

private theorem isUpperTri_diag_ne_zero {n : ℕ} {b : (Matrix (Fin n) (Fin n) Quat)ˣ}
    (hb : IsUpperTri b.val) (i : Fin n) : b.val i i ≠ 0 :=
  (isUpperTri_inv_and_diag b hb).2 i


private theorem isUnitUpperTri_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) Quat}
    (hA : IsUnitUpperTri A) (hB : IsUnitUpperTri B) : IsUnitUpperTri (A * B) := by
  refine ⟨isUpperTri_mul hA.1 hB.1, fun i => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hA.2 i, hB.2 i, one_mul]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hA.1 i k hlt, zero_mul]
    · rw [hB.1 k i hgt, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Recursive inverse of a unit upper-triangular matrix. -/
private noncomputable def unitUpperInvAux {n : ℕ} (u : Matrix (Fin n) (Fin n) Quat) :
    ℕ → Fin n → Fin n → Quat
  | 0, i, j => if i = j then 1 else 0
  | d + 1, i, j =>
    if j.val - i.val = d + 1 ∧ i < j then
      - ∑ k : Fin n, if i < k ∧ k ≤ j then u i k * unitUpperInvAux u d k j else 0
    else
      unitUpperInvAux u d i j

private theorem unitUpperInvAux_lt {n : ℕ} (u : Matrix (Fin n) (Fin n) Quat) :
    ∀ (d : ℕ) (i j : Fin n), j < i → unitUpperInvAux u d i j = 0 := by
  intro d
  induction d with
  | zero =>
    intro i j hji
    simp [unitUpperInvAux, ne_of_gt hji]
  | succ d ih =>
    intro i j hji
    simp only [unitUpperInvAux]
    have hnot : ¬ (j.val - i.val = d + 1 ∧ i < j) := fun h => not_lt_of_gt hji h.2
    rw [if_neg hnot]
    exact ih i j hji

private theorem unitUpperInvAux_diag {n : ℕ} (u : Matrix (Fin n) (Fin n) Quat) :
    ∀ (d : ℕ) (i : Fin n), unitUpperInvAux u d i i = 1 := by
  intro d
  induction d with
  | zero => intro i; simp [unitUpperInvAux]
  | succ d ih =>
    intro i
    simp only [unitUpperInvAux]
    have hnot : ¬ (i.val - i.val = d + 1 ∧ i < i) := fun h => lt_irrefl i h.2
    rw [if_neg hnot]
    exact ih i

private theorem unitUpperInvAux_stable {n : ℕ} (u : Matrix (Fin n) (Fin n) Quat) :
    ∀ (d₁ d₂ : ℕ) (i j : Fin n), j.val - i.val ≤ d₁ → d₁ ≤ d₂ →
      unitUpperInvAux u d₂ i j = unitUpperInvAux u d₁ i j := by
  intro d₁ d₂ i j hle hd
  induction hd with
  | refl => rfl
  | @step m hm ih =>
    simp only [unitUpperInvAux]
    have hne : ¬ (j.val - i.val = m + 1 ∧ i < j) := fun h => by
      have hle' : j.val - i.val ≤ m := le_trans hle hm
      omega
    rw [if_neg hne]
    exact ih

private theorem unitUpperInvAux_mul {n : ℕ} (u : Matrix (Fin n) (Fin n) Quat)
    (hu : IsUnitUpperTri u) :
    ∀ (d : ℕ) (i j : Fin n), i ≤ j → j.val - i.val ≤ d →
      (∑ k : Fin n, u i k * unitUpperInvAux u d k j) = if i = j then 1 else 0 := by
  intro d
  induction d with
  | zero =>
    intro i j hij hle
    have heq : i = j := Fin.ext (by omega)
    subst heq
    rw [Finset.sum_eq_single i]
    · simp [hu.2 i, unitUpperInvAux]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hu.1 i k hlt, zero_mul]
      · simp [unitUpperInvAux, ne_of_gt hgt]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ d ih =>
    intro i j hij hle
    by_cases hdist : j.val - i.val ≤ d
    · have hst : ∀ k : Fin n, u i k * unitUpperInvAux u (d + 1) k j =
          u i k * unitUpperInvAux u d k j := by
        intro k
        by_cases hki : k < i
        · rw [hu.1 i k hki, zero_mul, zero_mul]
        · have hik : i ≤ k := not_lt.mp hki
          rw [unitUpperInvAux_stable u d (d + 1) k j (by omega) (Nat.le_succ d)]
      simp_rw [hst]
      exact ih i j hij hdist
    · have hdeq : j.val - i.val = d + 1 := by omega
      have hij_lt : i < j := by
        change i.val < j.val; omega
      rw [if_neg (ne_of_lt hij_lt)]
      have hsplit : (∑ k : Fin n, u i k * unitUpperInvAux u (d + 1) k j) =
          u i i * unitUpperInvAux u (d + 1) i j +
          ∑ k : Fin n, if i < k ∧ k ≤ j then u i k * unitUpperInvAux u d k j else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        rw [← Finset.sum_filter]
        have hsub : (Finset.univ.filter (fun k : Fin n => i < k ∧ k ≤ j)) ⊆
            Finset.univ.erase i := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_erase.mpr ⟨ne_of_gt hk.1, Finset.mem_univ k⟩
        rw [← Finset.sum_subset hsub]
        · apply Finset.sum_congr rfl
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [unitUpperInvAux_stable u d (d + 1) k j (by
            have : i.val < k.val := hk.1
            omega) (Nat.le_succ d)]
        · intro k hk hnot
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
          by_cases hki : k < i
          · rw [hu.1 i k hki, zero_mul]
          · have hik : i < k := lt_of_le_of_ne (not_lt.mp hki) (Ne.symm hk)
            have hjk : j < k := not_le.mp (hnot hik)
            rw [unitUpperInvAux_lt u (d + 1) k j hjk, mul_zero]
      rw [hsplit, hu.2 i, one_mul]
      simp only [unitUpperInvAux, hdeq, hij_lt, and_self, ↓reduceIte, neg_add_cancel]

/-- Every unit upper-triangular matrix over `ℍ` is a unit with unit upper-triangular inverse. -/
private noncomputable def unitUpperToUnit {n : ℕ} (u : Matrix (Fin n) (Fin n) Quat)
    (hu : IsUnitUpperTri u) : (Matrix (Fin n) (Fin n) Quat)ˣ := by
  let invM : Matrix (Fin n) (Fin n) Quat := fun i j => unitUpperInvAux u n i j
  have hmul : u * invM = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hji : j < i
    · rw [if_neg (ne_of_gt hji)]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k < i
      · rw [hu.1 i k hki, zero_mul]
      · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
        change u i k * unitUpperInvAux u n k j = 0
        rw [unitUpperInvAux_lt u n k j hjk, mul_zero]
    · exact unitUpperInvAux_mul u hu n i j (not_lt.mp hji) (by omega)
  have hinv_ut : IsUnitUpperTri invM :=
    ⟨fun i j hji => unitUpperInvAux_lt u n i j hji, fun i => unitUpperInvAux_diag u n i⟩
  -- Left inverse follows from right inverse of `invM`!
  let invM2 : Matrix (Fin n) (Fin n) Quat := fun i j => unitUpperInvAux invM n i j
  have hmul2 : invM * invM2 = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hji : j < i
    · rw [if_neg (ne_of_gt hji)]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k < i
      · rw [hinv_ut.1 i k hki, zero_mul]
      · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
        change invM i k * unitUpperInvAux invM n k j = 0
        rw [unitUpperInvAux_lt invM n k j hjk, mul_zero]
    · exact unitUpperInvAux_mul invM hinv_ut n i j (not_lt.mp hji) (by omega)
  have hinv_left : invM * u = 1 := by
    have h1 : u = invM2 := by
      calc u = u * (invM * invM2) := by rw [hmul2, mul_one]
        _ = (u * invM) * invM2 := by rw [Matrix.mul_assoc]
        _ = invM2 := by rw [hmul, one_mul]
    rw [h1, hmul2]
  exact ⟨u, invM, hmul, hinv_left⟩

private theorem unitUpperToUnit_val {n : ℕ} (u : Matrix (Fin n) (Fin n) Quat)
    (hu : IsUnitUpperTri u) : (unitUpperToUnit u hu).val = u := rfl

private theorem unitUpperToUnit_inv_isUnitUpper {n : ℕ} (u : Matrix (Fin n) (Fin n) Quat)
    (hu : IsUnitUpperTri u) : IsUnitUpperTri (unitUpperToUnit u hu).inv :=
  ⟨fun i j hji => unitUpperInvAux_lt u n i j hji, fun i => unitUpperInvAux_diag u n i⟩

/-- Elementary transvection matrix `I + α E_{r, c}` (`r ≠ c`) as a unit in `GL_n(ℍ)`. -/
private noncomputable def transvectionMat {n : ℕ} (r c : Fin n) (α : Quat) :
    Matrix (Fin n) (Fin n) Quat :=
  fun i j => (if i = j then 1 else 0) + (if i = r ∧ j = c then α else 0)

private theorem transvectionMat_mul {n : ℕ} {r c : Fin n} (hrc : r ≠ c) (α β : Quat) :
    transvectionMat r c α * transvectionMat r c β = transvectionMat r c (α + β) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  have hsum : (∑ k : Fin n, transvectionMat r c α i k * transvectionMat r c β k j) =
      transvectionMat r c β i j + (if i = r then α * transvectionMat r c β c j else 0) := by
    simp only [transvectionMat, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hir : i = r
      · subst hir
        rw [if_pos rfl, Finset.sum_eq_single c]
        · simp
        · intro k _ hkc; simp [hkc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hir]
        apply Finset.sum_eq_zero
        intro k _; simp [hir]
  rw [hsum]
  simp only [transvectionMat]
  by_cases hir : i = r
  · subst hir
    by_cases hjc : j = c
    · subst hjc
      simp [hrc, hrc.symm, add_comm]
    · simp [hjc, Ne.symm hjc, hrc.symm]
  · simp [hir]

private noncomputable def transvectionUnit {n : ℕ} (r c : Fin n) (hrc : r ≠ c) (α : Quat) :
    (Matrix (Fin n) (Fin n) Quat)ˣ where
  val := transvectionMat r c α
  inv := transvectionMat r c (-α)
  val_inv := by
    rw [transvectionMat_mul hrc, add_neg_cancel]
    apply Matrix.ext; intro i j; simp [transvectionMat, Matrix.one_apply]
  inv_val := by
    rw [transvectionMat_mul hrc, neg_add_cancel]
    apply Matrix.ext; intro i j; simp [transvectionMat, Matrix.one_apply]

private theorem isUnitUpperTri_transvection {n : ℕ} {r c : Fin n} (hrc : r < c) (α : Quat) :
    IsUnitUpperTri (transvectionMat r c α) := by
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · simp only [transvectionMat, ne_of_gt hji, ↓reduceIte, zero_add]
    have hnot : ¬ (i = r ∧ j = c) := fun ⟨h1, h2⟩ => by subst h1 h2; exact not_lt_of_gt hji hrc
    simp [hnot]
  · simp only [transvectionMat, ↓reduceIte]
    have hnot : ¬ (i = r ∧ i = c) := fun ⟨h1, h2⟩ => ne_of_lt hrc (h1.symm.trans h2)
    simp [hnot]

/-- Diagonal unit matrix `diag(d)` for `d : Fin n → ℍˣ`. -/
private noncomputable def diagMat {n : ℕ} (d : Fin n → Quat) : Matrix (Fin n) (Fin n) Quat :=
  fun i j => if i = j then d i else 0

private noncomputable def diagUnit {n : ℕ} (d : Fin n → Quat) (hd : ∀ i, d i ≠ 0) :
    (Matrix (Fin n) (Fin n) Quat)ˣ where
  val := diagMat d
  inv := diagMat (fun i => (d i)⁻¹)
  val_inv := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h; simp [diagMat, mul_inv_cancel₀ (hd i)]
      · simp [diagMat, h]
    · intro k _ hki; simp [diagMat, Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h; simp [diagMat, inv_mul_cancel₀ (hd i)]
      · simp [diagMat, h]
    · intro k _ hki; simp [diagMat, Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem isUpperTri_diagMat {n : ℕ} (d : Fin n → Quat) : IsUpperTri (diagMat d) := by
  intro i j hji; simp [diagMat, ne_of_gt hji]

private theorem permMat_mul_left {n : ℕ} (w : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) Quat)
    (i j : Fin n) : (permMat w * M) i j = M (w.symm i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (w.symm i)]
  · simp [permMat]
  · intro k _ hk
    have hne : i ≠ w k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
    simp [permMat, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem permMat_mul_right {n : ℕ} (M : Matrix (Fin n) (Fin n) Quat) (w : Equiv.Perm (Fin n))
    (i j : Fin n) : (M * permMat w) i j = M i (w j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (w j)]
  · simp [permMat]
  · intro k _ hk; simp [permMat, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem permUnit_mul {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) :
    permUnit w₁ * permUnit w₂ = permUnit (w₁ * w₂) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change (permMat w₁ * permMat w₂) i j = permMat (w₁ * w₂) i j
  rw [permMat_mul_right]
  rfl

private theorem permMat_conj_transvection {n : ℕ} (w : Equiv.Perm (Fin n))
    (r c : Fin n) (α : Quat) :
    permMat w.symm * transvectionMat r c α * permMat w =
      transvectionMat (w.symm r) (w.symm c) α := by
  apply Matrix.ext
  intro i j
  rw [permMat_mul_right, permMat_mul_left]
  simp only [Equiv.symm_symm, transvectionMat]
  congr 1
  · by_cases h : i = j
    · subst h; simp
    · have hne : w i ≠ w j := fun heq => h (w.injective heq)
      simp [h, hne]
  · have h1 : (w i = r ∧ w j = c) ↔ (i = w.symm r ∧ j = w.symm c) := by
      constructor
      · rintro ⟨hr, hc⟩; exact ⟨by rw [← hr, Equiv.symm_apply_apply], by rw [← hc, Equiv.symm_apply_apply]⟩
      · rintro ⟨hr, hc⟩; exact ⟨by rw [hr, Equiv.apply_symm_apply], by rw [hc, Equiv.apply_symm_apply]⟩
    by_cases hp : i = w.symm r ∧ j = w.symm c
    · rw [if_pos (h1.mpr hp), if_pos hp]
    · rw [if_neg (fun h => hp (h1.mp h)), if_neg hp]

private theorem permMat_conj_diag {n : ℕ} (w : Equiv.Perm (Fin n)) (d : Fin n → Quat) :
    permMat w.symm * diagMat d * permMat w = diagMat (fun i => d (w i)) := by
  apply Matrix.ext
  intro i j
  rw [permMat_mul_right, permMat_mul_left]
  simp only [Equiv.symm_symm, diagMat]
  by_cases h : i = j
  · subst h; simp
  · have hne : w i ≠ w j := fun heq => h (w.injective heq)
    simp [h, hne]

end MatrixHelpers

/-!
## Section 2: Bruhat Decomposition & Canonical Schubert Cell Parametrization over `ℍ`
-/

section BruhatAndSchubert

private theorem bruhat_unique {n : ℕ} (g : (Matrix (Fin n) (Fin n) Quat)ˣ)
    {w₁ w₂ : Equiv.Perm (Fin n)} (h₁ : InBruhatCell w₁ g) (h₂ : InBruhatCell w₂ g) :
    w₁ = w₂ := by
  rcases h₁ with ⟨a₁, b₁, ha₁, hb₁, hg₁⟩
  rcases h₂ with ⟨a₂, b₂, ha₂, hb₂, hg₂⟩
  let x : (Matrix (Fin n) (Fin n) Quat)ˣ := a₂⁻¹ * a₁
  let y : (Matrix (Fin n) (Fin n) Quat)ˣ := b₂ * b₁⁻¹
  have hx : IsUpperTri x.val := isUpperTri_mul (isUpperTri_inv ha₂) ha₁
  have hy : IsUpperTri y.val := isUpperTri_mul hb₂ (isUpperTri_inv hb₁)
  have hxy : x * permUnit w₁ = permUnit w₂ * y := by
    calc x * permUnit w₁ = a₂⁻¹ * (a₁ * permUnit w₁ * b₁) * b₁⁻¹ := by simp [x, mul_assoc]
      _ = a₂⁻¹ * (a₂ * permUnit w₂ * b₂) * b₁⁻¹ := by rw [← hg₁, hg₂]
      _ = permUnit w₂ * y := by simp [y, mul_assoc]
  have hentry : ∀ i j : Fin n, x.val i (w₁ j) = y.val (w₂.symm i) j := by
    intro i j
    have h := congrArg (fun u : (Matrix (Fin n) (Fin n) Quat)ˣ => u.val i j) hxy
    change (x.val * permMat w₁) i j = (permMat w₂ * y.val) i j at h
    rw [permMat_mul_right, permMat_mul_left] at h
    exact h
  have hentry_sym : ∀ i j : Fin n, x.inv i (w₂ j) = y.inv (w₁.symm i) j := by
    have hxy' : x⁻¹ * permUnit w₂ = permUnit w₁ * y⁻¹ := by
      calc x⁻¹ * permUnit w₂ = x⁻¹ * (permUnit w₂ * y) * y⁻¹ := by simp [mul_assoc]
        _ = x⁻¹ * (x * permUnit w₁) * y⁻¹ := by rw [← hxy]
        _ = permUnit w₁ * y⁻¹ := by rw [← mul_assoc (x⁻¹), inv_mul_cancel, one_mul]
    intro i j
    have h := congrArg (fun u : (Matrix (Fin n) (Fin n) Quat)ˣ => u.val i j) hxy'
    change (x.inv * permMat w₂) i j = (permMat w₁ * y.inv) i j at h
    rw [permMat_mul_right, permMat_mul_left] at h
    exact h
  ext j
  have hle1 : w₂ j ≤ w₁ j := by
    by_contra hgt
    have hlt : w₁ j < w₂ j := not_le.mp hgt
    have h0 := hentry (w₂ j) j
    rw [hx (w₂ j) (w₁ j) hlt, Equiv.symm_apply_apply] at h0
    exact isUpperTri_diag_ne_zero hy j h0.symm
  have hle2 : w₁ j ≤ w₂ j := by
    by_contra hgt
    have hlt : w₂ j < w₁ j := not_le.mp hgt
    have h0 := hentry_sym (w₁ j) j
    rw [isUpperTri_inv hx (w₁ j) (w₂ j) hlt, Equiv.symm_apply_apply] at h0
    exact isUpperTri_diag_ne_zero (b := y⁻¹) (isUpperTri_inv hy) j h0.symm
  exact le_antisymm hle2 hle1

/-- Column-clearing left unipotent matrix for Gaussian elimination at pivot `(i₀, j₀)`. -/
private noncomputable def clearColAboveMat {n : ℕ} (M : Matrix (Fin n) (Fin n) Quat)
    (i₀ j₀ : Fin n) : Matrix (Fin n) (Fin n) Quat :=
  fun r c =>
    (if r = c then 1 else 0) +
    (if r < i₀ ∧ c = i₀ then -(M r j₀ * (M i₀ j₀)⁻¹) else 0)

private theorem isUnitUpperTri_clearColAbove {n : ℕ} (M : Matrix (Fin n) (Fin n) Quat)
    (i₀ j₀ : Fin n) : IsUnitUpperTri (clearColAboveMat M i₀ j₀) := by
  refine ⟨fun r c hcr => ?_, fun r => ?_⟩
  · simp only [clearColAboveMat, ne_of_gt hcr, ↓reduceIte, zero_add]
    have hnot : ¬ (r < i₀ ∧ c = i₀) := fun ⟨h1, h2⟩ => by subst h2; exact not_lt_of_gt hcr h1
    simp [hnot]
  · simp only [clearColAboveMat, ↓reduceIte]
    have hnot : ¬ (r < i₀ ∧ r = i₀) := fun ⟨h1, h2⟩ => by subst h2; exact lt_irrefl _ h1
    simp [hnot]

/-- Row-clearing right upper-triangular matrix for Gaussian elimination at pivot `(i₀, j₀)`. -/
private noncomputable def clearRowRightMat {n : ℕ} (M : Matrix (Fin n) (Fin n) Quat)
    (i₀ j₀ : Fin n) : Matrix (Fin n) (Fin n) Quat :=
  fun r c =>
    if r = j₀ ∧ c = j₀ then (M i₀ j₀)⁻¹
    else if r = j₀ ∧ j₀ < c then -((M i₀ j₀)⁻¹ * M i₀ c)
    else if r = c then 1
    else 0

private noncomputable def clearRowRightInvMat {n : ℕ} (M : Matrix (Fin n) (Fin n) Quat)
    (i₀ j₀ : Fin n) : Matrix (Fin n) (Fin n) Quat :=
  fun r c =>
    if r = j₀ ∧ c = j₀ then M i₀ j₀
    else if r = j₀ ∧ j₀ < c then M i₀ c
    else if r = c then 1
    else 0

private noncomputable def clearRowRightUnit {n : ℕ} (M : Matrix (Fin n) (Fin n) Quat)
    (i₀ j₀ : Fin n) (hpiv : M i₀ j₀ ≠ 0) : (Matrix (Fin n) (Fin n) Quat)ˣ where
  val := clearRowRightMat M i₀ j₀
  inv := clearRowRightInvMat M i₀ j₀
  val_inv := by
    apply Matrix.ext; intro r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hr : r = j₀
    · subst r
      by_cases hc : c = j₀
      · subst c
        rw [Finset.sum_eq_single j₀]
        · simp [clearRowRightMat, clearRowRightInvMat, inv_mul_cancel₀ hpiv]
        · intro k _ hk
          have h1 : clearRowRightInvMat M i₀ j₀ k j₀ = 0 := by
            simp [clearRowRightInvMat, hk]
          rw [h1, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg (Ne.symm hc)]
        by_cases hlt : j₀ < c
        · rw [Finset.sum_eq_add j₀ c (ne_of_lt hlt)]
          · simp only [clearRowRightMat, clearRowRightInvMat, ↓reduceIte, hlt,
              ne_of_gt hlt, and_false, and_true, mul_one]
            exact add_neg_cancel _
          · intro k _ ⟨hkj, hkc⟩
            have h1 : clearRowRightInvMat M i₀ j₀ k c = 0 := by
              simp [clearRowRightInvMat, hkj, hkc]
            rw [h1, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        · apply Finset.sum_eq_zero
          intro k _
          by_cases hkj : k = j₀
          · subst k; simp [clearRowRightInvMat, hc, Ne.symm hc, hlt]
          · by_cases hlt' : j₀ < k
            · have hkc : k ≠ c := fun h => by subst h; exact hlt hlt'
              simp [clearRowRightInvMat, hkj, hkc]
            · simp [clearRowRightMat, hkj, Ne.symm hkj, hlt']
    · rw [Finset.sum_eq_single r]
      · simp only [clearRowRightMat, hr, false_and, ↓reduceIte, one_mul]
        simp [clearRowRightInvMat, hr]
      · intro k _ hkr
        simp [clearRowRightMat, hr, Ne.symm hkr]
      · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    apply Matrix.ext; intro r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hr : r = j₀
    · subst r
      by_cases hc : c = j₀
      · subst c
        rw [Finset.sum_eq_single j₀]
        · simp [clearRowRightMat, clearRowRightInvMat, mul_inv_cancel₀ hpiv]
        · intro k _ hk
          have h1 : clearRowRightMat M i₀ j₀ k j₀ = 0 := by
            simp [clearRowRightMat, hk]
          rw [h1, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg (Ne.symm hc)]
        by_cases hlt : j₀ < c
        · rw [Finset.sum_eq_add j₀ c (ne_of_lt hlt)]
          · simp only [clearRowRightMat, clearRowRightInvMat, ↓reduceIte, hlt,
              ne_of_gt hlt, and_false, and_true, mul_one]
            exact quat_mul_neg_add hpiv
          · intro k _ ⟨hkj, hkc⟩
            have h1 : clearRowRightMat M i₀ j₀ k c = 0 := by
              simp [clearRowRightMat, hkj, hkc]
            rw [h1, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        · apply Finset.sum_eq_zero
          intro k _
          by_cases hkj : k = j₀
          · subst k; simp [clearRowRightMat, hc, Ne.symm hc, hlt]
          · by_cases hlt' : j₀ < k
            · have hkc : k ≠ c := fun h => by subst h; exact hlt hlt'
              simp [clearRowRightMat, hkj, hkc]
            · simp [clearRowRightInvMat, hkj, Ne.symm hkj, hlt']
    · rw [Finset.sum_eq_single r]
      · simp only [clearRowRightInvMat, hr, false_and, ↓reduceIte, one_mul]
        simp [clearRowRightMat, hr]
      · intro k _ hkr
        simp [clearRowRightInvMat, hr, Ne.symm hkr]
      · intro h; exact absurd (Finset.mem_univ _) h

private theorem isUpperTri_clearRowRight {n : ℕ} (M : Matrix (Fin n) (Fin n) Quat)
    (i₀ j₀ : Fin n) : IsUpperTri (clearRowRightMat M i₀ j₀) := by
  intro r c hcr
  simp only [clearRowRightMat]
  have hne : r ≠ c := ne_of_gt hcr
  have hnot1 : ¬ (r = j₀ ∧ c = j₀) := fun ⟨h1, h2⟩ => hne (h1.trans h2.symm)
  have hnot2 : ¬ (r = j₀ ∧ j₀ < c) := fun ⟨h1, h2⟩ => by subst h1; exact not_lt_of_gt hcr h2
  simp [hnot1, hnot2, hne]

open Classical in
private theorem bruhat_exists {n : ℕ} (g : (Matrix (Fin n) (Fin n) Quat)ˣ) :
    ∃ w : Equiv.Perm (Fin n), InBruhatCell w g := by
  have hstep : ∀ k : ℕ, (hkn : k ≤ n) →
      ∃ (b₁ b₂ : (Matrix (Fin n) (Fin n) Quat)ˣ) (p : Fin k → Fin n),
        IsUpperTri b₁.val ∧ IsUpperTri b₂.val ∧ Function.Injective p ∧
        (∀ (m : Fin k) (r : Fin n),
          (b₁ * g * b₂).val r ⟨m.val, lt_of_lt_of_le m.isLt hkn⟩ = if r = p m then 1 else 0) ∧
        (∀ (m : Fin k) (c : Fin n),
          (b₁ * g * b₂).val (p m) c = if c.val = m.val then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, 1, Fin.elim0, isUpperTri_one, isUpperTri_one,
        fun a => Fin.elim0 a, fun m => Fin.elim0 m, fun m => Fin.elim0 m⟩
    | succ k ih =>
      intro hkn
      rcases ih (Nat.le_of_succ_le hkn) with ⟨b₁, b₂, p, hb₁, hb₂, hpinj, hcol, hrow⟩
      let Munit : (Matrix (Fin n) (Fin n) Quat)ˣ := b₁ * g * b₂
      let M : Matrix (Fin n) (Fin n) Quat := Munit.val
      let j₀ : Fin n := ⟨k, hkn⟩
      -- Column j₀ of M is nonzero because M is a unit
      have hcol_nz : (Finset.univ.filter (fun i : Fin n => M i j₀ ≠ 0)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : ∀ i : Fin n, M i j₀ = 0 := by
          intro i
          by_contra hne
          have hmem : i ∈ Finset.univ.filter (fun i : Fin n => M i j₀ ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty i hmem
        have h1 : (Munit.inv * M) j₀ j₀ = 1 := by
          change (Munit.inv * Munit.val) j₀ j₀ = 1
          rw [Munit.inv_val, Matrix.one_apply, if_pos rfl]
        rw [Matrix.mul_apply] at h1
        have hsum0 : (∑ i : Fin n, Munit.inv j₀ i * M i j₀) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hzero i, mul_zero]
        rw [hsum0] at h1
        exact zero_ne_one h1
      let i₀ : Fin n := (Finset.univ.filter (fun i : Fin n => M i j₀ ≠ 0)).max' hcol_nz
      have hi₀_ne : M i₀ j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hcol_nz)).2
      have hi₀_max : ∀ i : Fin n, i₀ < i → M i j₀ = 0 := by
        intro i hi
        by_contra hne
        have hle := Finset.le_max' (Finset.univ.filter (fun i : Fin n => M i j₀ ≠ 0)) i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        exact not_le_of_gt hi hle
      have hi₀_fresh : ∀ m : Fin k, p m ≠ i₀ := by
        intro m heq
        have h0 := hrow m j₀
        rw [heq] at h0
        have hne : j₀.val ≠ m.val := ne_of_gt m.isLt
        rw [if_neg hne] at h0
        exact hi₀_ne h0
      -- Left unipotent clearing of column j₀ above i₀
      let Lmat := clearColAboveMat M i₀ j₀
      have hLut : IsUnitUpperTri Lmat := isUnitUpperTri_clearColAbove M i₀ j₀
      let Lunit := unitUpperToUnit Lmat hLut
      let M1 := Lmat * M
      have hM1_eq : ∀ r c : Fin n, M1 r c =
          M r c + (if r < i₀ then -(M r j₀ * (M i₀ j₀)⁻¹) * M i₀ c else 0) := by
        intro r c
        change (∑ t : Fin n, clearColAboveMat M i₀ j₀ r t * M t c) = _
        simp only [clearColAboveMat, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single r]
          · simp
          · intro t _ htr; simp [Ne.symm htr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hr : r < i₀
          · rw [if_pos hr, Finset.sum_eq_single i₀]
            · simp [hr]
            · intro t _ hti; simp [hti]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hr]
            apply Finset.sum_eq_zero
            intro t _; simp [hr]
      have hM1_i₀ : ∀ c : Fin n, M1 i₀ c = M i₀ c := by
        intro c; rw [hM1_eq, if_neg (lt_irrefl i₀), add_zero]
      have hM1_col_j₀ : ∀ r : Fin n, M1 r j₀ = if r = i₀ then M i₀ j₀ else 0 := by
        intro r
        rw [hM1_eq]
        rcases lt_trichotomy r i₀ with hlt | rfl | hgt
        · rw [if_pos hlt, if_neg (ne_of_lt hlt)]
          exact quat_neg_mul_add hi₀_ne
        · rw [if_neg (lt_irrefl i₀), if_pos rfl, add_zero]
        · rw [if_neg (not_lt_of_gt hgt), if_neg (ne_of_gt hgt), add_zero, hi₀_max r hgt]
      have hM1_old_row : ∀ (m : Fin k) (c : Fin n), M1 (p m) c = if c.val = m.val then 1 else 0 := by
        intro m c
        rw [hM1_eq]
        have hrc : M (p m) c = if c.val = m.val then 1 else 0 := hrow m c
        rw [hrc]
        have hpm0 : M (p m) j₀ = 0 := by
          have := hrow m j₀
          rwa [if_neg (ne_of_gt m.isLt)] at this
        by_cases hlt : p m < i₀
        · rw [if_pos hlt, hpm0, zero_mul, neg_zero, zero_mul, add_zero]
        · rw [if_neg hlt, add_zero]
      have hM1_old_col : ∀ (m : Fin k) (r : Fin n),
          M1 r ⟨m.val, lt_of_lt_of_le m.isLt (Nat.le_of_succ_le hkn)⟩ = if r = p m then 1 else 0 := by
        intro m r
        rw [hM1_eq]
        have hcr : M r ⟨m.val, lt_of_lt_of_le m.isLt (Nat.le_of_succ_le hkn)⟩ = if r = p m then 1 else 0 := hcol m r
        rw [hcr]
        have hi0_m : M i₀ ⟨m.val, lt_of_lt_of_le m.isLt (Nat.le_of_succ_le hkn)⟩ = 0 := by
          have := hcol m i₀
          rwa [if_neg (Ne.symm (hi₀_fresh m))] at this
        by_cases hlt : r < i₀
        · rw [if_pos hlt, hi0_m, mul_zero, add_zero]
        · rw [if_neg hlt, add_zero]
      -- Right upper-triangular clearing of row i₀ to the right of j₀
      have hM1_piv : M1 i₀ j₀ ≠ 0 := by rw [hM1_i₀]; exact hi₀_ne
      let Runit := clearRowRightUnit M1 i₀ j₀ hM1_piv
      let M2 := M1 * Runit.val
      have hM2_eq : ∀ r c : Fin n, M2 r c =
          if c = j₀ then M1 r j₀ * (M1 i₀ j₀)⁻¹
          else if j₀ < c then M1 r c - M1 r j₀ * ((M1 i₀ j₀)⁻¹ * M1 i₀ c)
          else M1 r c := by
        intro r c
        change (∑ t : Fin n, M1 r t * clearRowRightMat M1 i₀ j₀ t c) = _
        by_cases hc : c = j₀
        · subst hc
          rw [if_pos rfl, Finset.sum_eq_single j₀]
          · simp [clearRowRightMat]
          · intro t _ htj
            simp [clearRowRightMat, htj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hc]
          by_cases hlt : j₀ < c
          · rw [if_pos hlt, Finset.sum_eq_add j₀ c (ne_of_lt hlt)]
            · simp only [clearRowRightMat, ↓reduceIte, hlt, ne_of_gt hlt,
                and_false, and_true, mul_one]
              exact quat_mul_neg_comm_sub _ _ _
            · intro t _ ⟨htj, htc⟩
              simp [clearRowRightMat, htj, htc]
            · intro h; exact absurd (Finset.mem_univ _) h
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hlt, Finset.sum_eq_single c]
            · simp [clearRowRightMat, hc, hlt]
            · intro t _ htc
              by_cases htj : t = j₀
              · subst t; simp [clearRowRightMat, hc, Ne.symm hc, hlt]
              · simp [clearRowRightMat, htj, htc]
            · intro h; exact absurd (Finset.mem_univ _) h
      let p' : Fin (k + 1) → Fin n := fun m =>
        if h : m.val < k then p ⟨m.val, h⟩ else i₀
      have hp'inj : Function.Injective p' := by
        intro a b hab
        by_cases ha : a.val < k <;> by_cases hb : b.val < k
        · simp only [p', ha, hb, ↓reduceDIte] at hab
          have h := hpinj hab
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
        · simp only [p', ha, hb, ↓reduceDIte] at hab
          exact absurd hab (hi₀_fresh ⟨a.val, ha⟩)
        · simp only [p', ha, hb, ↓reduceDIte] at hab
          exact absurd hab.symm (hi₀_fresh ⟨b.val, hb⟩)
        · exact Fin.ext (by omega)
      refine ⟨Lunit * b₁, b₂ * Runit, p',
        isUpperTri_mul hLut.1 hb₁, isUpperTri_mul hb₂ (isUpperTri_clearRowRight M1 i₀ j₀),
        hp'inj, ?_, ?_⟩
      · intro m r
        have heq_val : ((Lunit * b₁) * g * (b₂ * Runit)).val = M2 := by
          simp only [M2, M1, M, Munit, Lunit, unitUpperToUnit_val, Units.val_mul, Matrix.mul_assoc]
        rw [heq_val, hM2_eq]
        by_cases hm : m.val < k
        · have hne : (⟨m.val, lt_of_lt_of_le m.isLt hkn⟩ : Fin n) ≠ j₀ := by
            intro h; exact ne_of_lt hm (congrArg Fin.val h)
          have hnotlt : ¬ (j₀ < (⟨m.val, lt_of_lt_of_le m.isLt hkn⟩ : Fin n)) := by
            change ¬ (k < m.val); omega
          rw [if_neg hne, if_neg hnotlt]
          simp only [p', hm, ↓reduceDIte]
          exact hM1_old_col ⟨m.val, hm⟩ r
        · have hmeq : m.val = k := by omega
          have hceq : (⟨m.val, lt_of_lt_of_le m.isLt hkn⟩ : Fin n) = j₀ := Fin.ext hmeq
          rw [if_pos hceq, hM1_col_j₀ r, hM1_i₀ j₀]
          simp only [p', hm, ↓reduceDIte]
          by_cases hr : r = i₀
          · subst r; rw [if_pos rfl, if_pos rfl, mul_inv_cancel₀ hi₀_ne]
          · rw [if_neg hr, if_neg hr, zero_mul]
      · intro m c
        have heq_val : ((Lunit * b₁) * g * (b₂ * Runit)).val = M2 := by
          simp only [M2, M1, M, Munit, Lunit, unitUpperToUnit_val, Units.val_mul, Matrix.mul_assoc]
        rw [heq_val, hM2_eq]
        by_cases hm : m.val < k
        · simp only [p', hm, ↓reduceDIte]
          have hpm0 : M1 (p ⟨m.val, hm⟩) j₀ = 0 := by
            rw [hM1_old_row ⟨m.val, hm⟩ j₀, if_neg (ne_of_gt hm)]
          by_cases hc : c = j₀
          · subst hc
            rw [if_pos rfl, hpm0, zero_mul, if_neg (ne_of_gt hm)]
          · rw [if_neg hc]
            by_cases hlt : j₀ < c
            · rw [if_pos hlt, hpm0, zero_mul, sub_zero]
              exact hM1_old_row ⟨m.val, hm⟩ c
            · rw [if_neg hlt]
              exact hM1_old_row ⟨m.val, hm⟩ c
        · have hmeq : m.val = k := by omega
          simp only [p', hm, ↓reduceDIte]
          rw [hmeq]
          by_cases hc : c = j₀
          · subst hc
            rw [if_pos rfl, mul_inv_cancel₀ hM1_piv, if_pos rfl]
          · rw [if_neg hc, if_neg (fun h => hc (Fin.ext h))]
            by_cases hlt : j₀ < c
            · rw [if_pos hlt, ← mul_assoc, mul_inv_cancel₀ hM1_piv, one_mul, sub_self]
            · rw [if_neg hlt]
              have hc_lt : c.val < k := by
                have : c.val ≠ k := fun h => hc (Fin.ext h)
                have : ¬ (k < c.val) := hlt
                omega
              have := hM1_old_col ⟨c.val, hc_lt⟩ i₀
              rwa [if_neg (Ne.symm (hi₀_fresh ⟨c.val, hc_lt⟩))] at this
  rcases hstep n (le_refl n) with ⟨b₁, b₂, p, hb₁, hb₂, hpinj, hcol, _⟩
  let w : Equiv.Perm (Fin n) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj)
  have hprod : b₁ * g * b₂ = permUnit w := by
    apply Units.ext; apply Matrix.ext; intro r c
    change (b₁ * g * b₂).val r c = permMat w r c
    simpa [permMat, w] using hcol c r
  refine ⟨w, b₁⁻¹, b₂⁻¹, isUpperTri_inv hb₁, isUpperTri_inv hb₂, ?_⟩
  calc g = b₁⁻¹ * (b₁ * g * b₂) * b₂⁻¹ := by simp [mul_assoc]
    _ = b₁⁻¹ * permUnit w * b₂⁻¹ := by rw [hprod]

private theorem schubertPairs_card {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (schubertPairs w).card = coxeterLen w := by
  unfold schubertPairs coxeterLen
  apply Finset.card_bij (fun p _ => (w.symm p.2, w.symm p.1))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2, by simpa using hp.1⟩
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.2 = p₂.2 := w.symm.injective (congrArg Prod.fst heq)
    have h2 : p₁.1 = p₂.1 := w.symm.injective (congrArg Prod.snd heq)
    exact Prod.ext h2 h1
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(w q.2, w q.1), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hq.2, by simpa using hq.1⟩

private theorem isSchubertUnipotent_mul {n : ℕ} {w : Equiv.Perm (Fin n)}
    {u₁ u₂ : Matrix (Fin n) (Fin n) Quat}
    (h₁ : IsSchubertUnipotent w u₁) (h₂ : IsSchubertUnipotent w u₂) :
    IsSchubertUnipotent w (u₁ * u₂) := by
  refine ⟨isUnitUpperTri_mul h₁.1 h₂.1, fun i j hij hw => ?_⟩
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k < i
  · rw [h₁.1.1 i k hki, zero_mul]
  · by_cases hjk : j < k
    · rw [h₂.1.1 k j hjk, mul_zero]
    · by_cases hik : i = k
      · subst hik; rw [h₂.2 i j hij hw, mul_zero]
      · by_cases hkj : k = j
        · subst hkj; rw [h₁.2 i k hij hw, zero_mul]
        · have h1 : i < k := lt_of_le_of_ne (not_lt.mp hki) hik
          have h2 : k < j := lt_of_le_of_ne (not_lt.mp hjk) hkj
          by_cases hwk : w.symm i < w.symm k
          · rw [h₁.2 i k h1 hwk, zero_mul]
          · have hwk' : w.symm k < w.symm j := lt_of_le_of_lt (not_lt.mp hwk) hw
            rw [h₂.2 k j h2 hwk', mul_zero]

private theorem isSchubertUnipotent_inv {n : ℕ} {w : Equiv.Perm (Fin n)}
    (u : Matrix (Fin n) (Fin n) Quat) (hu : IsSchubertUnipotent w u) :
    IsSchubertUnipotent w (unitUpperToUnit u hu.1).inv := by
  let v := (unitUpperToUnit u hu.1).inv
  have hv_ut : IsUnitUpperTri v := unitUpperToUnit_inv_isUnitUpper u hu.1
  have hmul : u * v = 1 := (unitUpperToUnit u hu.1).val_inv
  refine ⟨hv_ut, fun i j hij hw => ?_⟩
  have hrec : ∀ d : ℕ, ∀ (a b : Fin n), a < b → b.val - a.val ≤ d →
      w.symm a < w.symm b → v a b = 0 := by
    intro d
    induction d with
    | zero => intro a b hab hle _; exfalso; have : a.val < b.val := hab; omega
    | succ d ih =>
      intro a b hab hle hwab
      have h0 : (u * v) a b = 0 := by
        rw [hmul, Matrix.one_apply, if_neg (ne_of_lt hab)]
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h0
      rw [hu.1.2 a, one_mul] at h0
      have hrest : (∑ k ∈ Finset.univ.erase a, u a k * v k b) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hka : k ≠ a := (Finset.mem_erase.mp hk).1
        by_cases hlt : k < a
        · rw [hu.1.1 a k hlt, zero_mul]
        · have hak : a < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hka)
          by_cases hbk : b < k
          · rw [hv_ut.1 k b hbk, mul_zero]
          · by_cases hkb : k = b
            · subst hkb; rw [hu.2 a k hab hwab, zero_mul]
            · have hkb_lt : k < b := lt_of_le_of_ne (not_lt.mp hbk) hkb
              by_cases hwk : w.symm a < w.symm k
              · rw [hu.2 a k hak hwk, zero_mul]
              · have hwk' : w.symm k < w.symm b := lt_of_le_of_lt (not_lt.mp hwk) hwab
                rw [ih k b hkb_lt (by have : a.val < k.val := hak; omega) hwk', mul_zero]
      rw [hrest, add_zero] at h0
      exact h0
  exact hrec n i j hij (by omega) hw

private theorem schubert_cell_factor {n : ℕ} (w : Equiv.Perm (Fin n))
    (u₀ : Matrix (Fin n) (Fin n) Quat) (hu₀ : IsUnitUpperTri u₀) :
    ∃ (u : Matrix (Fin n) (Fin n) Quat) (v : (Matrix (Fin n) (Fin n) Quat)ˣ),
      IsSchubertUnipotent w u ∧ IsUpperTri v.val ∧ u₀ * permMat w = u * permMat w * v.val := by
  -- Clear bad entries `(r, c)` (`r < c`, `w⁻¹ r < w⁻¹ c`) column by column from `0` to `n - 1`
  have hcol_clear : ∀ c_lim : ℕ, c_lim ≤ n →
      ∃ (u : Matrix (Fin n) (Fin n) Quat) (v : (Matrix (Fin n) (Fin n) Quat)ˣ),
        IsUnitUpperTri u ∧ IsUpperTri v.val ∧
        (∀ r c : Fin n, c.val < c_lim → r < c → w.symm r < w.symm c → u r c = 0) ∧
        u₀ * permMat w = u * permMat w * v.val := by
    intro c_lim
    induction c_lim with
    | zero =>
      intro _
      exact ⟨u₀, 1, hu₀, isUpperTri_one, fun _ _ h => absurd h (Nat.not_lt_zero _), by simp⟩
    | succ c₀ ih =>
      intro hc₀
      rcases ih (Nat.le_of_succ_le hc₀) with ⟨u1, v1, hu1, hv1, hgood1, heq1⟩
      let c : Fin n := ⟨c₀, hc₀⟩
      -- Clear column `c` from row `c₀ - 1` down to `0`
      have hrow_clear : ∀ t : ℕ, t ≤ c₀ →
          ∃ (u : Matrix (Fin n) (Fin n) Quat) (v : (Matrix (Fin n) (Fin n) Quat)ˣ),
            IsUnitUpperTri u ∧ IsUpperTri v.val ∧
            (∀ r c' : Fin n, c'.val < c₀ → r < c' → w.symm r < w.symm c' → u r c' = 0) ∧
            (∀ r : Fin n, c₀ - t ≤ r.val → r < c → w.symm r < w.symm c → u r c = 0) ∧
            u1 * permMat w = u * permMat w * v.val := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨u1, 1, hu1, isUpperTri_one, hgood1, fun r hr hrc => ?_, by simp⟩
          exfalso; change r.val < c₀ at hrc; omega
        | succ t iht =>
          intro htc
          rcases iht (Nat.le_of_succ_le htc) with ⟨u2, v2, hu2, hv2, hgood2, hrow2, heq2⟩
          let r₀ : Fin n := ⟨c₀ - (t + 1), by omega⟩
          have hr₀c : r₀ < c := by change c₀ - (t + 1) < c₀; omega
          by_cases hwrc : w.symm r₀ < w.symm c
          · let α := -(u2 r₀ c)
            let E := transvectionUnit r₀ c (ne_of_lt hr₀c) α
            let u3 := u2 * E.val
            let Econj := transvectionUnit (w.symm r₀) (w.symm c) (ne_of_lt hwrc) (-α)
            have hEconj_ut : IsUpperTri Econj.val := (isUnitUpperTri_transvection hwrc (-α)).1
            have hu3_ut : IsUnitUpperTri u3 :=
              isUnitUpperTri_mul hu2 (isUnitUpperTri_transvection hr₀c α)
            have hu3_entry : ∀ i j : Fin n, u3 i j =
                u2 i j + (if j = c then u2 i r₀ * α else 0) := by
              intro i j
              change (∑ k : Fin n, u2 i k * transvectionMat r₀ c α k j) = _
              simp only [transvectionMat, mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.sum_eq_single j]
                · simp
                · intro k _ hkj; simp [hkj]
                · intro h; exact absurd (Finset.mem_univ _) h
              · by_cases hjc : j = c
                · subst hjc
                  rw [if_pos rfl, Finset.sum_eq_single r₀]
                  · simp
                  · intro k _ hkr; simp [hkr]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · rw [if_neg hjc]
                  apply Finset.sum_eq_zero
                  intro k _; simp [hjc]
            have hconj : permMat w * Econj.val = E.inv * permMat w := by
              have h1 := permMat_conj_transvection w r₀ c (-α)
              have h2 : permMat w * (permMat w.symm * transvectionMat r₀ c (-α) * permMat w) =
                  permMat w * transvectionMat (w.symm r₀) (w.symm c) (-α) :=
                congrArg (permMat w * ·) h1
              have hpw : permMat w * permMat w.symm = 1 := (permUnit w).val_inv
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpw, one_mul] at h2
              exact h2.symm
            refine ⟨u3, Econj * v2, hu3_ut, isUpperTri_mul hEconj_ut hv2, ?_, ?_, ?_⟩
            · intro r c' hc' hrc' hw'
              rw [hu3_entry, if_neg (fun h => ne_of_lt hc' (congrArg Fin.val h)), add_zero]
              exact hgood2 r c' hc' hrc' hw'
            · intro r hr hrc hwr
              rw [hu3_entry, if_pos rfl]
              by_cases hrr₀ : r = r₀
              · subst hrr₀; rw [hu2.2 r₀, one_mul]; simp [α]
              · have hgt : r₀ < r := by
                  change c₀ - (t + 1) < r.val
                  have : r.val ≠ c₀ - (t + 1) := fun h => hrr₀ (Fin.ext h)
                  omega
                rw [hu2.1 r r₀ hgt, zero_mul, add_zero]
                exact hrow2 r (by change c₀ - (t + 1) < r.val at hgt; omega) hrc hwr
            · calc u1 * permMat w = u2 * permMat w * v2.val := heq2
                _ = u2 * (E.val * E.inv) * permMat w * v2.val := by rw [E.val_inv, mul_one]
                _ = u3 * (E.inv * permMat w) * v2.val := by simp [u3, Matrix.mul_assoc]
                _ = u3 * (permMat w * Econj.val) * v2.val := by rw [← hconj]
                _ = u3 * permMat w * (Econj * v2).val := by simp [Matrix.mul_assoc]
          · refine ⟨u2, v2, hu2, hv2, hgood2, fun r hr hrc hwr => ?_, heq2⟩
            have hne : r ≠ r₀ := fun h => by subst h; exact hwrc hwr
            have hgt : c₀ - t ≤ r.val := by
              have : r.val ≠ c₀ - (t + 1) := fun h => hne (Fin.ext h)
              omega
            exact hrow2 r hgt hrc hwr
      rcases hrow_clear c₀ (le_refl c₀) with ⟨u', v', hu', hv', hgood', hrow', heq'⟩
      refine ⟨u', v' * v1, hu', isUpperTri_mul hv' hv1, ?_, ?_⟩
      · intro r c' hc' hrc' hwr'
        by_cases hlt : c'.val < c₀
        · exact hgood' r c' hlt hrc' hwr'
        · have heqc : c' = c := Fin.ext (show c'.val = c₀ by omega)
          subst heqc
          exact hrow' r (by omega) hrc' hwr'
      · calc u₀ * permMat w = u1 * permMat w * v1.val := heq1
          _ = u' * permMat w * v'.val * v1.val := by rw [heq']
          _ = u' * permMat w * (v' * v1).val := by simp [Matrix.mul_assoc]
  rcases hcol_clear n (le_refl n) with ⟨u, v, hu, hv, hgood, heq⟩
  exact ⟨u, v, ⟨hu, fun i j hij hw => hgood i j j.isLt hij hw⟩, hv, heq⟩

private theorem schubert_cell_exists_unique {n : ℕ} (w : Equiv.Perm (Fin n))
    (g : (Matrix (Fin n) (Fin n) Quat)ˣ) (hg : InBruhatCell w g) :
    ∃! u : Matrix (Fin n) (Fin n) Quat,
      IsSchubertUnipotent w u ∧
      ∃ b : (Matrix (Fin n) (Fin n) Quat)ˣ,
        IsUpperTri b.val ∧ g.val = u * permMat w * b.val := by
  -- Existence: factor b₁ = u₀ * d, push d across P_w, then factor u₀ via schubert_cell_factor
  rcases hg with ⟨b₁, b₂, hb₁, hb₂, rfl⟩
  let d : Fin n → Quat := fun i => b₁.val i i
  have hd : ∀ i, d i ≠ 0 := fun i => isUpperTri_diag_ne_zero hb₁ i
  let dU := diagUnit d hd
  let u₀ := b₁.val * dU.inv
  have hu₀ : IsUnitUpperTri u₀ := by
    refine ⟨isUpperTri_mul hb₁ (isUpperTri_diagMat _), fun i => ?_⟩
    change (∑ k : Fin n, b₁.val i k * diagMat (fun j => (d j)⁻¹) k i) = 1
    rw [Finset.sum_eq_single i]
    · simp [diagMat, d, mul_inv_cancel₀ (hd i)]
    · intro k _ hki; simp [diagMat, hki]
    · intro h; exact absurd (Finset.mem_univ _) h
  rcases schubert_cell_factor w u₀ hu₀ with ⟨u, v, hu, hv, hfac⟩
  let dConj := diagUnit (fun i => d (w i)) (fun i => hd (w i))
  have hd_push : dU.val * permMat w = permMat w * dConj.val := by
    have h1 := permMat_conj_diag w d
    have h2 : permMat w * (permMat w.symm * diagMat d * permMat w) =
        permMat w * diagMat (fun i => d (w i)) := congrArg (permMat w * ·) h1
    have hpw : permMat w * permMat w.symm = 1 := (permUnit w).val_inv
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpw, one_mul] at h2
    exact h2
  refine ⟨u, ⟨hu, v * dConj * b₂,
    isUpperTri_mul (isUpperTri_mul hv (isUpperTri_diagMat _)) hb₂, ?_⟩, ?_⟩
  · calc (b₁ * permUnit w * b₂).val
        = b₁.val * permMat w * b₂.val := by simp [permUnit]
      _ = (b₁.val * (dU.inv * dU.val)) * permMat w * b₂.val := by rw [dU.inv_val, mul_one]
      _ = (u₀ * (dU.val * permMat w)) * b₂.val := by simp [u₀, Matrix.mul_assoc]
      _ = ((u₀ * permMat w) * dConj.val) * b₂.val := by rw [hd_push]; simp [Matrix.mul_assoc]
      _ = u * permMat w * (v * dConj * b₂).val := by rw [hfac]; simp [Matrix.mul_assoc]
  · -- Uniqueness
    rintro u' ⟨hu', b', hb', hgeq⟩
    have hgeq0 : u * permMat w * (v * dConj * b₂).val = u' * permMat w * b'.val := by
      have h1 : (b₁ * permUnit w * b₂).val = u * permMat w * (v * dConj * b₂).val := by
        calc (b₁ * permUnit w * b₂).val
            = b₁.val * permMat w * b₂.val := by simp [permUnit]
          _ = (b₁.val * (dU.inv * dU.val)) * permMat w * b₂.val := by rw [dU.inv_val, mul_one]
          _ = (u₀ * (dU.val * permMat w)) * b₂.val := by simp [u₀, Matrix.mul_assoc]
          _ = ((u₀ * permMat w) * dConj.val) * b₂.val := by rw [hd_push]; simp [Matrix.mul_assoc]
          _ = u * permMat w * (v * dConj * b₂).val := by rw [hfac]; simp [Matrix.mul_assoc]
      exact h1.symm.trans hgeq
    let bAll := v * dConj * b₂
    have hbAll : IsUpperTri bAll.val :=
      isUpperTri_mul (isUpperTri_mul hv (isUpperTri_diagMat _)) hb₂
    let uU := unitUpperToUnit u hu.1
    let u'U := unitUpperToUnit u' hu'.1
    let x := u'U⁻¹ * uU
    let y := b' * bAll⁻¹
    have hx_sch : IsSchubertUnipotent w x.val :=
      isSchubertUnipotent_mul (isSchubertUnipotent_inv u' hu') hu
    have hy_ut : IsUpperTri y.val := isUpperTri_mul hb' (isUpperTri_inv hbAll)
    have hxy : x.val * permMat w = permMat w * y.val := by
      have h1 : uU.val * permMat w * bAll.val = u'U.val * permMat w * b'.val := hgeq0
      calc x.val * permMat w
          = u'U.inv * (uU.val * permMat w * bAll.val) * bAll.inv := by
              simp only [x, Units.val_mul, Matrix.mul_assoc]
              rw [bAll.val_inv, mul_one]
              rfl
        _ = u'U.inv * (u'U.val * permMat w * b'.val) * bAll.inv := by rw [h1]
        _ = permMat w * y.val := by
              simp only [y, Units.val_mul, ← Matrix.mul_assoc]
              rw [u'U.inv_val, one_mul]
              rfl
    have hx_eq1 : x.val = 1 := by
      apply Matrix.ext; intro i j
      rw [Matrix.one_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [if_neg (ne_of_lt hij)]
        by_cases hw : w.symm i < w.symm j
        · exact hx_sch.2 i j hij hw
        · have hw' : w.symm j < w.symm i :=
            lt_of_le_of_ne (not_lt.mp hw) (fun h => ne_of_lt hij (w.symm.injective h.symm))
          have h := congrArg (fun M : Matrix (Fin n) (Fin n) Quat => M i (w.symm j)) hxy
          rw [permMat_mul_right, permMat_mul_left, Equiv.apply_symm_apply] at h
          rw [h, hy_ut (w.symm i) (w.symm j) hw']
      · rw [if_pos rfl, hx_sch.1.2 i]
      · rw [if_neg (ne_of_gt hji), hx_sch.1.1 i j hji]
    calc u' = u'U.val * 1 := by simp [u'U, unitUpperToUnit_val]
      _ = u'U.val * x.val := by rw [hx_eq1]
      _ = u := by
          change u'U.val * (u'U.inv * uU.val) = u
          rw [← Matrix.mul_assoc, u'U.val_inv, one_mul]
          rfl

private theorem schubert_coords_exists_unique {n : ℕ} (w : Equiv.Perm (Fin n))
    (coords : { p : Fin n × Fin n // p ∈ schubertPairs w } → Quat) :
    ∃! u : Matrix (Fin n) (Fin n) Quat,
      IsSchubertUnipotent w u ∧
      ∀ p : { p : Fin n × Fin n // p ∈ schubertPairs w }, u p.val.1 p.val.2 = coords p := by
  let u₀ : Matrix (Fin n) (Fin n) Quat := fun i j =>
    if i = j then 1
    else if h : (i, j) ∈ schubertPairs w then coords ⟨(i, j), h⟩
    else 0
  refine ⟨u₀, ⟨⟨⟨fun i j hji => ?_, fun i => ?_⟩, fun i j hij hw => ?_⟩, fun p => ?_⟩, ?_⟩
  · simp only [u₀, ne_of_gt hji, ↓reduceIte]
    have hnot : (i, j) ∉ schubertPairs w := by
      simp only [schubertPairs, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hij; exact absurd hij (not_lt_of_gt hji)
    simp [hnot]
  · simp [u₀]
  · simp only [u₀, ne_of_lt hij, ↓reduceIte]
    have hnot : (i, j) ∉ schubertPairs w := by
      simp only [schubertPairs, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro _; exact not_lt_of_gt hw
    simp [hnot]
  · have hmem := p.property
    simp only [schubertPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simp [u₀, ne_of_lt hmem.1, p.property]
  · rintro u ⟨hu, hcoords⟩
    apply Matrix.ext; intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · by_cases hw : w.symm i < w.symm j
      · have hnot : (i, j) ∉ schubertPairs w := by
          simp only [schubertPairs, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro _; exact not_lt_of_gt hw
        rw [hu.2 i j hij hw]; simp [u₀, ne_of_lt hij, hnot]
      · have hw' : w.symm j < w.symm i :=
          lt_of_le_of_ne (not_lt.mp hw) (fun h => ne_of_lt hij (w.symm.injective h.symm))
        have hmem : (i, j) ∈ schubertPairs w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hw'⟩
        rw [hcoords ⟨(i, j), hmem⟩]
        simp [u₀, ne_of_lt hij, hmem]
    · rw [hu.1.2 i]; simp [u₀]
    · have hnot : (i, j) ∉ schubertPairs w := by
        simp only [schubertPairs, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro hij; exact absurd hij (not_lt_of_gt hji)
      rw [hu.1.1 i j hji]; simp [u₀, ne_of_gt hji, hnot]

end BruhatAndSchubert

/-!
## Section 3: Tits `BN`-Pair Double-Coset Multiplication over `ℍ`
-/

section BNPair

private theorem simpleRefl_sq {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    simpleRefl i hi * simpleRefl i hi = 1 :=
  Equiv.swap_mul_self i ⟨i.val + 1, hi⟩

private theorem simpleRefl_symm {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleRefl i hi).symm = simpleRefl i hi :=
  inv_eq_of_mul_eq_one_right (simpleRefl_sq i hi)

private theorem perm_conj_upper_of_zero {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (b : (Matrix (Fin n) (Fin n) Quat)ˣ) (hb : IsUpperTri b.val)
    (hb0 : b.val i ⟨i.val + 1, hi⟩ = 0) :
    IsUpperTri (permUnit (simpleRefl i hi) * b * permUnit (simpleRefl i hi)).val := by
  let s := simpleRefl i hi
  let j : Fin n := ⟨i.val + 1, hi⟩
  intro r c hcr
  change (permMat s * b.val * permMat s) r c = 0
  rw [permMat_mul_right, permMat_mul_left, simpleRefl_symm]
  by_cases hrc : r = j ∧ c = i
  · rcases hrc with ⟨hr, hc⟩
    subst r; subst c
    have hsj : s j = i := Equiv.swap_apply_right i j
    have hsi : s i = j := Equiv.swap_apply_left i j
    rw [hsj, hsi, hb0]
  · have hlt : s c < s r := by
      have hcr_val : c.val < r.val := hcr
      by_cases hci : c = i
      · subst c
        have hrj : r ≠ j := fun h => hrc ⟨h, rfl⟩
        have hr_gt : i.val + 1 < r.val := by
          have : r.val ≠ i.val + 1 := fun h => hrj (Fin.ext h)
          omega
        have hsr : s r = r := Equiv.swap_apply_of_ne_of_ne (ne_of_gt hcr) hrj
        have hsc : s i = j := Equiv.swap_apply_left i j
        rw [hsr, hsc]; exact hr_gt
      · by_cases hcj : c = j
        · subst c
          have hr_gt : i.val + 1 < r.val := hcr_val
          have hsr : s r = r := Equiv.swap_apply_of_ne_of_ne
            (by intro h; subst h; omega) (by intro h; subst h; omega)
          have hsc : s j = i := Equiv.swap_apply_right i j
          rw [hsr, hsc]; change i.val < r.val; omega
        · have hsc : s c = c := Equiv.swap_apply_of_ne_of_ne hci hcj
          by_cases hri : r = i
          · subst r
            have hsr : s i = j := Equiv.swap_apply_left i j
            rw [hsc, hsr]; change c.val < i.val + 1; omega
          · by_cases hrj : r = j
            · subst r
              have hsr : s j = i := Equiv.swap_apply_right i j
              have hc_lt : c.val < i.val := by
                have : c.val ≠ i.val := fun h => hci (Fin.ext h)
                change c.val < i.val + 1 at hcr_val
                omega
              rw [hsc, hsr]; exact hc_lt
            · have hsr : s r = r := Equiv.swap_apply_of_ne_of_ne hri hrj
              rw [hsc, hsr]; exact hcr
    exact hb (s r) (s c) hlt

private theorem factor_upper_by_transvection {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (b : (Matrix (Fin n) (Fin n) Quat)ˣ) (hb : IsUpperTri b.val) :
    ∃ (b' : (Matrix (Fin n) (Fin n) Quat)ˣ) (β : Quat),
      IsUpperTri b'.val ∧ b'.val i ⟨i.val + 1, hi⟩ = 0 ∧
      b = b' * transvectionUnit i ⟨i.val + 1, hi⟩ (by intro h; have h' := congrArg Fin.val h; change i.val = i.val + 1 at h'; omega) β := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i < j := Nat.lt_succ_self i.val
  have hdi : b.val i i ≠ 0 := isUpperTri_diag_ne_zero hb i
  let β : Quat := (b.val i i)⁻¹ * b.val i j
  let E := transvectionUnit i j (ne_of_lt hij) β
  let b' := b * E⁻¹
  have hEinv_ut : IsUpperTri E⁻¹.val := (isUnitUpperTri_transvection hij (-β)).1
  refine ⟨b', β, isUpperTri_mul hb hEinv_ut, ?_, by
    change b = (b * E⁻¹) * E
    rw [mul_assoc, inv_mul_cancel, mul_one]⟩
  change (b.val * transvectionMat i j (-β)) i j = 0
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_add i j (ne_of_lt hij)]
  · simp only [transvectionMat, ne_of_lt hij, ne_of_gt hij, ↓reduceIte, zero_add, and_self,
      false_and, add_zero, mul_one, β]
    exact quat_mul_neg_add hdi
  · intro k _ ⟨hki, hkj⟩
    simp [transvectionMat, hki, hkj]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Noncommutative 2×2 Bruhat identity in `GL_n(ℍ)` for `β ≠ 0`:
`P_s * E_{i, i+1}(β) = E_{i, i+1}(β⁻¹) * diag(-β⁻¹, β) * E_{i+1, i}(β⁻¹)`. -/
private theorem bruhat_sl2_identity {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    {β : Quat} (hβ : β ≠ 0) :
    let j : Fin n := ⟨i.val + 1, hi⟩
    let s := simpleRefl i hi
    let d : Fin n → Quat := fun k => if k = i then -β⁻¹ else if k = j then β else 1
    have hd : ∀ k, d k ≠ 0 := fun k => by
      dsimp only [d]
      by_cases h1 : k = i
      · rw [if_pos h1]; exact neg_ne_zero.mpr (inv_ne_zero hβ)
      · rw [if_neg h1]
        by_cases h2 : k = j
        · rw [if_pos h2]; exact hβ
        · rw [if_neg h2]; exact one_ne_zero
    permUnit s * transvectionUnit i j (ne_of_lt (Nat.lt_succ_self i.val)) β =
      transvectionUnit i j (ne_of_lt (Nat.lt_succ_self i.val)) β⁻¹ *
        diagUnit d hd *
        transvectionUnit j i (ne_of_gt (Nat.lt_succ_self i.val)) β⁻¹ := by
  intro j s d hd
  have hij : i ≠ j := ne_of_lt (Nat.lt_succ_self i.val)
  apply Units.ext
  apply Matrix.ext
  intro r c
  change (permMat s * transvectionMat i j β) r c =
    (transvectionMat i j β⁻¹ * diagMat d * transvectionMat j i β⁻¹) r c
  rw [permMat_mul_left, simpleRefl_symm]
  -- Evaluate RHS explicitly
  have hTD : ∀ a b : Fin n, (transvectionMat i j β⁻¹ * diagMat d) a b =
      (if a = b then d b else 0) + (if a = i ∧ b = j then 1 else 0) := by
    intro a b
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp only [transvectionMat, diagMat, ↓reduceIte, add_mul, ite_mul, one_mul, zero_mul]
      congr 1
      by_cases hab : a = i ∧ b = j
      · rcases hab with ⟨ha, hb⟩; subst a; subst b
        simp [d, hij.symm, inv_mul_cancel₀ hβ]
      · simp [hab]
    · intro k _ hkb; simp [diagMat, hkb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply]
  have hRHS : (∑ k : Fin n, (transvectionMat i j β⁻¹ * diagMat d) r k * transvectionMat j i β⁻¹ k c) =
      (transvectionMat i j β⁻¹ * diagMat d) r c +
      (if c = i then (transvectionMat i j β⁻¹ * diagMat d) r j * β⁻¹ else 0) := by
    simp only [transvectionMat, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hkc; simp [hkc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hci : c = i
      · subst hci
        rw [if_pos rfl, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hci]
        apply Finset.sum_eq_zero
        intro k _; simp [hci]
  rw [hRHS, hTD, hTD]
  by_cases hri : r = i
  · subst r
    have hsi : s i = j := Equiv.swap_apply_left i j
    rw [hsi]
    by_cases hci : c = i
    · subst hci; simp [transvectionMat, d, hij, hij.symm]
    · by_cases hcj : c = j
      · subst hcj; simp [transvectionMat, hij, hij.symm]
      · simp [transvectionMat, hci, Ne.symm hci, hcj, Ne.symm hcj, hij.symm]
  · by_cases hrj : r = j
    · subst r
      have hsj : s j = i := Equiv.swap_apply_right i j
      rw [hsj]
      by_cases hci : c = i
      · subst hci; simp [transvectionMat, d, hij, hij.symm, mul_inv_cancel₀ hβ]
      · by_cases hcj : c = j
        · subst hcj; simp [transvectionMat, d, hij, hij.symm]
        · simp [transvectionMat, hci, Ne.symm hci, hcj, Ne.symm hcj, hij.symm]
    · have hsr : s r = r := Equiv.swap_apply_of_ne_of_ne hri hrj
      rw [hsr]
      by_cases hci : c = i
      · subst c; simp [transvectionMat, hri, hrj]
      · by_cases hrc : r = c
        · subst r; simp [transvectionMat, d, hri, hrj]
        · simp [transvectionMat, hri, hrj, hrc]

private theorem bn_pair_mul {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (w : Equiv.Perm (Fin n)) :
    let s := simpleRefl i hi
    (w.symm i < w.symm ⟨i.val + 1, hi⟩ →
      (∀ g₁ g₂ : (Matrix (Fin n) (Fin n) Quat)ˣ,
        InBruhatCell s g₁ → InBruhatCell w g₂ → InBruhatCell (s * w) (g₁ * g₂)) ∧
      (∀ g : (Matrix (Fin n) (Fin n) Quat)ˣ,
        InBruhatCell (s * w) g →
        ∃ g₁ g₂ : (Matrix (Fin n) (Fin n) Quat)ˣ,
          InBruhatCell s g₁ ∧ InBruhatCell w g₂ ∧ g = g₁ * g₂)) ∧
    (w.symm ⟨i.val + 1, hi⟩ < w.symm i →
      (∀ g₁ g₂ : (Matrix (Fin n) (Fin n) Quat)ˣ,
        InBruhatCell s g₁ → InBruhatCell w g₂ →
        InBruhatCell (s * w) (g₁ * g₂) ∨ InBruhatCell w (g₁ * g₂)) ∧
      (∃ g₁ g₂ : (Matrix (Fin n) (Fin n) Quat)ˣ,
        InBruhatCell s g₁ ∧ InBruhatCell w g₂ ∧ InBruhatCell (s * w) (g₁ * g₂)) ∧
      (∃ g₁ g₂ : (Matrix (Fin n) (Fin n) Quat)ˣ,
        InBruhatCell s g₁ ∧ InBruhatCell w g₂ ∧ InBruhatCell w (g₁ * g₂))) := by
  intro s
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i < j := Nat.lt_succ_self i.val
  have hs_sq : permUnit s * permUnit s = 1 := by
    rw [permUnit_mul, simpleRefl_sq]
    apply Units.ext; apply Matrix.ext; intro r c
    simp [permUnit, permMat, Matrix.one_apply, Equiv.Perm.one_apply]; rfl
  constructor
  · intro hw_lt
    refine ⟨fun g₁ g₂ hg₁ hg₂ => ?_, fun g hg => ?_⟩
    · rcases hg₁ with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
      rcases hg₂ with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
      rcases factor_upper_by_transvection i hi (b₁ * a₂) (isUpperTri_mul hb₁ ha₂) with
        ⟨b', β, hb', hb'0, hfac⟩
      let Econj := transvectionUnit (w.symm i) (w.symm j) (ne_of_lt hw_lt) β
      have hEconj_ut : IsUpperTri Econj.val := (isUnitUpperTri_transvection hw_lt β).1
      have hpush : transvectionUnit i j (ne_of_lt hij) β * permUnit w = permUnit w * Econj := by
        apply Units.ext; apply Matrix.ext; intro r c
        have h1 := permMat_conj_transvection w i j β
        have h2 : permMat w * (permMat w.symm * transvectionMat i j β * permMat w) =
            permMat w * transvectionMat (w.symm i) (w.symm j) β :=
          congrArg (permMat w * ·) h1
        have hpw : permMat w * permMat w.symm = 1 := (permUnit w).val_inv
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpw, one_mul] at h2
        exact congrArg (fun M : Matrix (Fin n) (Fin n) Quat => M r c) h2
      let bL := a₁ * (permUnit s * b' * permUnit s)
      have hbL : IsUpperTri bL.val := isUpperTri_mul ha₁ (perm_conj_upper_of_zero i hi b' hb' hb'0)
      refine ⟨bL, Econj * b₂, hbL, isUpperTri_mul hEconj_ut hb₂, ?_⟩
      calc (a₁ * permUnit s * b₁) * (a₂ * permUnit w * b₂)
          = a₁ * permUnit s * (b₁ * a₂) * permUnit w * b₂ := by simp [mul_assoc]
        _ = a₁ * permUnit s * (b' * transvectionUnit i j (ne_of_lt hij) β) * permUnit w * b₂ := by
            rw [hfac]
        _ = a₁ * (permUnit s * b' * (permUnit s * permUnit s)) *
            (transvectionUnit i j (ne_of_lt hij) β * permUnit w) * b₂ := by
            rw [hs_sq, mul_one]; simp [mul_assoc]
        _ = bL * (permUnit s * permUnit w) * (Econj * b₂) := by
            rw [hpush]; simp [bL, mul_assoc]
        _ = bL * permUnit (s * w) * (Econj * b₂) := by rw [permUnit_mul]
    · rcases hg with ⟨a, b, ha, hb, rfl⟩
      refine ⟨a * permUnit s, permUnit w * b,
        ⟨a, 1, ha, isUpperTri_one, by simp⟩,
        ⟨1, b, isUpperTri_one, hb, by simp⟩, ?_⟩
      rw [← permUnit_mul]; simp [mul_assoc]
  · intro hw_gt
    refine ⟨fun g₁ g₂ hg₁ hg₂ => ?_, ?_, ?_⟩
    · rcases hg₁ with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
      rcases hg₂ with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
      rcases factor_upper_by_transvection i hi (b₁ * a₂) (isUpperTri_mul hb₁ ha₂) with
        ⟨b', β, hb', hb'0, hfac⟩
      let bL := a₁ * (permUnit s * b' * permUnit s)
      have hbL : IsUpperTri bL.val := isUpperTri_mul ha₁ (perm_conj_upper_of_zero i hi b' hb' hb'0)
      by_cases hβ : β = 0
      · left
        have hE1 : transvectionUnit i j (ne_of_lt hij) β = 1 := by
          apply Units.ext; apply Matrix.ext; intro r c
          simp [transvectionUnit, transvectionMat, hβ, Matrix.one_apply]
        refine ⟨bL, b₂, hbL, hb₂, ?_⟩
        calc (a₁ * permUnit s * b₁) * (a₂ * permUnit w * b₂)
            = a₁ * permUnit s * (b₁ * a₂) * permUnit w * b₂ := by simp [mul_assoc]
          _ = a₁ * permUnit s * b' * permUnit w * b₂ := by rw [hfac, hE1, mul_one]
          _ = a₁ * (permUnit s * b' * (permUnit s * permUnit s)) * permUnit w * b₂ := by
              rw [hs_sq, mul_one]; simp [mul_assoc]
          _ = bL * (permUnit s * permUnit w) * b₂ := by simp [bL, mul_assoc]
          _ = bL * permUnit (s * w) * b₂ := by rw [permUnit_mul]
      · right
        have hsl2 := bruhat_sl2_identity i hi hβ
        let d : Fin n → Quat := fun k => if k = i then -β⁻¹ else if k = j then β else 1
        have hd : ∀ k, d k ≠ 0 := fun k => by
          dsimp only [d]
          by_cases h1 : k = i
          · rw [if_pos h1]; exact neg_ne_zero.mpr (inv_ne_zero hβ)
          · rw [if_neg h1]
            by_cases h2 : k = j
            · rw [if_pos h2]; exact hβ
            · rw [if_neg h2]; exact one_ne_zero
        let Econj := transvectionUnit (w.symm j) (w.symm i) (ne_of_lt hw_gt) β⁻¹
        have hEconj_ut : IsUpperTri Econj.val := (isUnitUpperTri_transvection hw_gt β⁻¹).1
        have hpush : transvectionUnit j i (ne_of_gt hij) β⁻¹ * permUnit w = permUnit w * Econj := by
          apply Units.ext; apply Matrix.ext; intro r c
          have h1 := permMat_conj_transvection w j i β⁻¹
          have h2 : permMat w * (permMat w.symm * transvectionMat j i β⁻¹ * permMat w) =
              permMat w * transvectionMat (w.symm j) (w.symm i) β⁻¹ :=
            congrArg (permMat w * ·) h1
          have hpw : permMat w * permMat w.symm = 1 := (permUnit w).val_inv
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpw, one_mul] at h2
          exact congrArg (fun M : Matrix (Fin n) (Fin n) Quat => M r c) h2
        let bL2 := bL * transvectionUnit i j (ne_of_lt hij) β⁻¹ * diagUnit d hd
        have hbL2 : IsUpperTri bL2.val :=
          isUpperTri_mul (isUpperTri_mul hbL (isUnitUpperTri_transvection hij β⁻¹).1)
            (isUpperTri_diagMat d)
        refine ⟨bL2, Econj * b₂, hbL2, isUpperTri_mul hEconj_ut hb₂, ?_⟩
        calc (a₁ * permUnit s * b₁) * (a₂ * permUnit w * b₂)
            = a₁ * permUnit s * (b₁ * a₂) * permUnit w * b₂ := by simp [mul_assoc]
          _ = a₁ * (permUnit s * b' * (permUnit s * permUnit s)) *
              (transvectionUnit i j (ne_of_lt hij) β * permUnit w) * b₂ := by
              rw [hs_sq, mul_one, hfac]; simp [mul_assoc]; rfl
          _ = bL * (permUnit s * transvectionUnit i j (ne_of_lt hij) β) * permUnit w * b₂ := by
              simp [bL, mul_assoc]
          _ = bL2 * (transvectionUnit j i (ne_of_gt hij) β⁻¹ * permUnit w) * b₂ := by
              dsimp only at hsl2
              rw [hsl2]; simp [bL2, d, mul_assoc]; rfl
          _ = bL2 * permUnit w * (Econj * b₂) := by
              rw [hpush]; simp [mul_assoc]
    · refine ⟨permUnit s, permUnit w,
        ⟨1, 1, isUpperTri_one, isUpperTri_one, by simp⟩,
        ⟨1, 1, isUpperTri_one, isUpperTri_one, by simp⟩,
        ⟨1, 1, isUpperTri_one, isUpperTri_one, by rw [permUnit_mul]; simp⟩⟩
    · let E1 := transvectionUnit i j (ne_of_lt hij) 1
      have hE1_ut : IsUpperTri E1.val := (isUnitUpperTri_transvection hij 1).1
      have h1ne : (1 : Quat) ≠ 0 := one_ne_zero
      have hsl2 := bruhat_sl2_identity i hi h1ne
      let d : Fin n → Quat := fun k => if k = i then -(1 : Quat)⁻¹ else if k = j then 1 else 1
      have hd : ∀ k, d k ≠ 0 := fun k => by
        dsimp only [d]
        by_cases h1 : k = i
        · rw [if_pos h1]; exact neg_ne_zero.mpr (inv_ne_zero one_ne_zero)
        · rw [if_neg h1]
          by_cases h2 : k = j
          · rw [if_pos h2]; exact one_ne_zero
          · rw [if_neg h2]; exact one_ne_zero
      let Econj := transvectionUnit (w.symm j) (w.symm i) (ne_of_lt hw_gt) (1 : Quat)⁻¹
      have hEconj_ut : IsUpperTri Econj.val := (isUnitUpperTri_transvection hw_gt (1 : Quat)⁻¹).1
      have hpush : transvectionUnit j i (ne_of_gt hij) (1 : Quat)⁻¹ * permUnit w =
          permUnit w * Econj := by
        apply Units.ext; apply Matrix.ext; intro r c
        have h1 := permMat_conj_transvection w j i (1 : Quat)⁻¹
        have h2 : permMat w * (permMat w.symm * transvectionMat j i (1 : Quat)⁻¹ * permMat w) =
            permMat w * transvectionMat (w.symm j) (w.symm i) (1 : Quat)⁻¹ :=
          congrArg (permMat w * ·) h1
        have hpw : permMat w * permMat w.symm = 1 := (permUnit w).val_inv
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpw, one_mul] at h2
        exact congrArg (fun M : Matrix (Fin n) (Fin n) Quat => M r c) h2
      refine ⟨permUnit s * E1, permUnit w,
        ⟨1, E1, isUpperTri_one, hE1_ut, by simp⟩,
        ⟨1, 1, isUpperTri_one, isUpperTri_one, by simp⟩,
        ⟨transvectionUnit i j (ne_of_lt hij) (1 : Quat)⁻¹ * diagUnit d hd, Econj,
          isUpperTri_mul (isUnitUpperTri_transvection hij (1 : Quat)⁻¹).1 (isUpperTri_diagMat d),
          hEconj_ut, ?_⟩⟩
      calc (permUnit s * E1) * permUnit w
          = (transvectionUnit i j (ne_of_lt hij) (1 : Quat)⁻¹ * diagUnit d hd) *
            (transvectionUnit j i (ne_of_gt hij) (1 : Quat)⁻¹ * permUnit w) := by
              dsimp only at hsl2
              change (permUnit s * transvectionUnit i j (ne_of_lt hij) 1) * permUnit w = _
              rw [hsl2]; simp [d, mul_assoc]; rfl
        _ = (transvectionUnit i j (ne_of_lt hij) (1 : Quat)⁻¹ * diagUnit d hd) *
            permUnit w * Econj := by rw [hpush, ← mul_assoc]

end BNPair

/-!
## Section 4: Infinitude of the `B_n(ℍ)`-Cosets in `C_{s_0}` for `n ≥ 2`
-/

section InfiniteCosets

private theorem simple_cell_infinite (n : ℕ) (hn : 2 ≤ n) :
    let s₀ := simpleRefl ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
        (Nat.lt_of_lt_of_le (by decide : 1 < 2) hn)
    ∃ f : ℕ → (Matrix (Fin n) (Fin n) Quat)ˣ,
      (∀ k : ℕ, InBruhatCell s₀ (f k)) ∧
      (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
        ∀ b : (Matrix (Fin n) (Fin n) Quat)ˣ, IsUpperTri b.val → f k₁ ≠ f k₂ * b) := by
  intro s₀
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  let i₁ : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hn⟩
  have h01 : i₀ < i₁ := Nat.zero_lt_one
  let f : ℕ → (Matrix (Fin n) (Fin n) Quat)ˣ :=
    fun k => transvectionUnit i₀ i₁ (ne_of_lt h01) (k : Quat) * permUnit s₀
  refine ⟨f, fun k => ⟨transvectionUnit i₀ i₁ (ne_of_lt h01) (k : Quat), 1,
    (isUnitUpperTri_transvection h01 (k : Quat)).1, isUpperTri_one, by simp [f]⟩, ?_⟩
  intro k₁ k₂ hne b hb heq
  have hsch : ∀ k : ℕ, IsSchubertUnipotent s₀ (transvectionMat i₀ i₁ (k : Quat)) := by
    intro k
    refine ⟨isUnitUpperTri_transvection h01 (k : Quat), fun r c hrc hw => ?_⟩
    simp only [transvectionMat, ne_of_lt hrc, ↓reduceIte, zero_add]
    have hnot : ¬ (r = i₀ ∧ c = i₁) := by
      rintro ⟨rfl, rfl⟩
      rw [simpleRefl_symm] at hw
      have h1 : s₀ i₀ = i₁ := Equiv.swap_apply_left i₀ i₁
      have h2 : s₀ i₁ = i₀ := Equiv.swap_apply_right i₀ i₁
      rw [h1, h2] at hw
      exact not_lt_of_gt h01 hw
    simp [hnot]
  rcases schubert_cell_exists_unique s₀ (f k₁)
    ⟨transvectionUnit i₀ i₁ (ne_of_lt h01) (k₁ : Quat), 1,
      (isUnitUpperTri_transvection h01 (k₁ : Quat)).1, isUpperTri_one, by simp [f]⟩ with
    ⟨uStar, _, huniq⟩
  have hu1 : transvectionMat i₀ i₁ (k₁ : Quat) = uStar :=
    huniq (transvectionMat i₀ i₁ (k₁ : Quat)) ⟨hsch k₁, 1, isUpperTri_one, by simp [f, transvectionUnit, permUnit]⟩
  have hu2 : transvectionMat i₀ i₁ (k₂ : Quat) = uStar := by
    refine huniq (transvectionMat i₀ i₁ (k₂ : Quat)) ⟨hsch k₂, b, hb, ?_⟩
    have := congrArg Units.val heq
    simpa [f, transvectionUnit, permUnit, Matrix.mul_assoc] using this
  have hmat : transvectionMat i₀ i₁ (k₁ : Quat) = transvectionMat i₀ i₁ (k₂ : Quat) :=
    hu1.trans hu2.symm
  have hent := congrArg (fun M : Matrix (Fin n) (Fin n) Quat => M i₀ i₁) hmat
  simp only [transvectionMat, ne_of_lt h01, ↓reduceIte, zero_add, and_self] at hent
  have hre : (k₁ : ℝ) = (k₂ : ℝ) := congrArg (fun q : Quat => q.re) hent
  exact hne (Nat.cast_injective hre)

end InfiniteCosets

/-!
## Section 5: Cellular Poincaré Polynomial of `Fl_n(ℍ)` at `q = t^4`
-/

section PoincarePolynomial

/-- Canonical bijection `Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1))`
mapping `(j, v)` to the permutation `0 ↦ j`, `a.succ ↦ j.succAbove (v a)`. -/
private noncomputable def insertZero {n : ℕ} (j : Fin (n + 1)) (v : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  let toFun : Fin (n + 1) → Fin (n + 1) := Fin.cases j (fun a => j.succAbove (v a))
  have hinj : Function.Injective toFun := by
    intro x y hxy
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨a, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨b, rfl⟩
    · rfl
    · simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hxy
      exact absurd hxy.symm (Fin.succAbove_ne j (v b))
    · simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hxy
      exact absurd hxy (Fin.succAbove_ne j (v a))
    · simp only [toFun, Fin.cases_succ] at hxy
      exact congrArg Fin.succ (v.injective (Fin.succAbove_right_injective hxy))
  Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)

private theorem insertZero_zero {n : ℕ} (j : Fin (n + 1)) (v : Equiv.Perm (Fin n)) :
    insertZero j v 0 = j := rfl

private theorem insertZero_succ {n : ℕ} (j : Fin (n + 1)) (v : Equiv.Perm (Fin n)) (a : Fin n) :
    insertZero j v a.succ = j.succAbove (v a) := rfl

private noncomputable def permSplitEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) := by
  refine Equiv.ofBijective (fun p => insertZero p.1 p.2) ?_
  constructor
  · rintro ⟨j₁, v₁⟩ ⟨j₂, v₂⟩ heq
    have hj : j₁ = j₂ := by
      have := congrArg (fun w : Equiv.Perm (Fin (n + 1)) => w 0) heq
      simpa [insertZero_zero] using this
    subst hj
    have hv : v₁ = v₂ := by
      apply Equiv.ext; intro a
      have := congrArg (fun w : Equiv.Perm (Fin (n + 1)) => w a.succ) heq
      simp only [insertZero_succ] at this
      exact Fin.succAbove_right_injective this
    exact Prod.ext rfl hv
  · intro w
    let j := w 0
    have hne : ∀ a : Fin n, w a.succ ≠ j := fun a h =>
      Fin.succ_ne_zero a (w.injective h)
    let f : Fin n → Fin n := fun a =>
      if h : (w a.succ).val < j.val then ⟨(w a.succ).val, by omega⟩
      else ⟨(w a.succ).val - 1, by
        have hne' : (w a.succ).val ≠ j.val := fun heq => hne a (Fin.ext heq)
        omega⟩
    have hf_succ : ∀ a : Fin n, j.succAbove (f a) = w a.succ := by
      intro a
      dsimp only [f]
      split_ifs with h
      · rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨(w a.succ).val, _⟩ : Fin n).castSucc < j from h)]
        exact Fin.ext rfl
      · have hne' : (w a.succ).val ≠ j.val := fun heq => hne a (Fin.ext heq)
        rw [Fin.succAbove_of_le_castSucc _ _ (show j ≤ (⟨(w a.succ).val - 1, _⟩ : Fin n).castSucc by
          change j.val ≤ (w a.succ).val - 1; omega)]
        exact Fin.ext (by change (w a.succ).val - 1 + 1 = (w a.succ).val; omega)
    have hfinj : Function.Injective f := by
      intro a b hab
      have h1 : w a.succ = w b.succ := by
        rw [← hf_succ a, ← hf_succ b, hab]
      exact Fin.succ_injective _ (w.injective h1)
    let v : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨(j, v), ?_⟩
    apply Equiv.ext; intro x
    refine Fin.cases ?_ (fun a => ?_) x
    · exact insertZero_zero j v
    · exact hf_succ a

private theorem coxeterLen_insertZero {n : ℕ} (j : Fin (n + 1)) (v : Equiv.Perm (Fin n)) :
    coxeterLen (insertZero j v) = coxeterLen v + j.val := by
  unfold coxeterLen
  let S := Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
    p.1 < p.2 ∧ insertZero j v p.2 < insertZero j v p.1)
  let S₀ := S.filter (fun p => p.1 = 0)
  let S₁ := S.filter (fun p => p.1 ≠ 0)
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : S₀ ∪ S₁ = S := by
    ext p
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h0 : p.1 = 0
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h0⟩
  have hcard : S.card = S₁.card + S₀.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, add_comm]
  rw [hcard]
  congr 1
  · -- `S₁` bijects with inversions of `v`
    apply Finset.card_bij (fun p hp => (p.1.pred (by
        exact (Finset.mem_filter.mp hp).2),
      p.2.pred (by
        intro h2
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        rw [h2] at hlt
        exact Fin.not_lt_zero p.1 hlt)))
    · intro p hp
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨hlt, hinv⟩, hp1⟩
      have hp2 : p.2 ≠ 0 := fun h => by rw [h] at hlt; exact Fin.not_lt_zero p.1 hlt
      have h1 : (p.1.pred hp1).succ = p.1 := Fin.succ_pred p.1 hp1
      have h2 : (p.2.pred hp2).succ = p.2 := Fin.succ_pred p.2 hp2
      rw [← h1, ← h2, Fin.succ_lt_succ_iff] at hlt
      rw [← h1, ← h2, insertZero_succ, insertZero_succ, Fin.succAbove_lt_succAbove_iff] at hinv
      exact ⟨hlt, hinv⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hp1_2 : p₁.2 ≠ 0 := fun h => by rw [h] at hp₁; exact Fin.not_lt_zero p₁.1 hp₁.1.1
      have hp2_2 : p₂.2 ≠ 0 := fun h => by rw [h] at hp₂; exact Fin.not_lt_zero p₂.1 hp₂.1.1
      have h1 : p₁.1 = p₂.1 := by
        have := congrArg (fun x => x.1.succ) heq
        simpa [Fin.succ_pred] using this
      have h2 : p₁.2 = p₂.2 := by
        have := congrArg (fun x => x.2.succ) heq
        simpa [Fin.succ_pred] using this
      exact Prod.ext h1 h2
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.1.succ, q.2.succ), ?_, by simp⟩
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.succ_ne_zero,
        not_false_eq_true, and_true]
      exact ⟨Fin.succ_lt_succ_iff.mpr hq.1, by
        rw [insertZero_succ, insertZero_succ, Fin.succAbove_lt_succAbove_iff]; exact hq.2⟩
  · -- `S₀` bijects with `{ k : Fin n | k.val < j.val }` of cardinality `j.val`
    have hsuccAbove_lt : ∀ k : Fin n, j.succAbove k < j ↔ k.val < j.val := by
      intro k
      by_cases h : k.castSucc < j
      · rw [Fin.succAbove_of_castSucc_lt _ _ h]
        exact ⟨fun _ => h, fun _ => h⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
        have hle : j.val ≤ k.val := not_lt.mp h
        constructor
        · intro hlt; change k.val + 1 < j.val at hlt; omega
        · intro hlt; omega
    have hbij : S₀.card = (Finset.univ.filter (fun k : Fin n => k.val < j.val)).card := by
      apply Finset.card_bij (fun p hp => v (p.2.pred (by
        have h1 : p.1 = 0 := (Finset.mem_filter.mp hp).2
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        intro h2; rw [h1, h2] at hlt; exact lt_irrefl _ hlt)))
      · intro p hp
        simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨⟨hlt, hinv⟩, hp1⟩
        have hp2 : p.2 ≠ 0 := fun h => by rw [hp1, h] at hlt; exact lt_irrefl _ hlt
        have h2 : (p.2.pred hp2).succ = p.2 := Fin.succ_pred p.2 hp2
        rw [hp1, ← h2, insertZero_zero, insertZero_succ] at hinv
        exact (hsuccAbove_lt _).mp hinv
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hp1_2 : p₁.2 ≠ 0 := fun h => by rw [hp₁.2, h] at hp₁; exact lt_irrefl _ hp₁.1.1
        have hp2_2 : p₂.2 ≠ 0 := fun h => by rw [hp₂.2, h] at hp₂; exact lt_irrefl _ hp₂.1.1
        have hpred : p₁.2.pred hp1_2 = p₂.2.pred hp2_2 := v.injective heq
        have h2 : p₁.2 = p₂.2 := by
          have := congrArg Fin.succ hpred
          simpa [Fin.succ_pred] using this
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨(0, (v.symm k).succ), ?_, by simp⟩
        simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        refine ⟨Fin.succ_pos _, ?_⟩
        rw [insertZero_zero, insertZero_succ, Equiv.apply_symm_apply]
        exact (hsuccAbove_lt _).mpr hk
    rw [hbij]
    have hcard_lt : (Finset.univ.filter (fun k : Fin n => k.val < j.val)).card =
        (Finset.range j.val).card := by
      apply Finset.card_bij (fun k _ => k.val)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr hk
      · intro k₁ _ k₂ _ heq; exact Fin.ext heq
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm'
    rw [hcard_lt, Finset.card_range]

private theorem poincare_poly_quaternionic_flag (n : ℕ) :
    (∑ w : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ (4 * coxeterLen w)) =
      ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), (Polynomial.X : Polynomial ℤ) ^ (4 * j) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have huniq : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext w; simp [Subsingleton.elim w 1]
    rw [huniq, Finset.sum_singleton]
    have hlen0 : coxeterLen (1 : Equiv.Perm (Fin 0)) = 0 := by
      unfold coxeterLen
      simp
    rw [hlen0, mul_zero, pow_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    rw [← Equiv.sum_comp (permSplitEquiv n)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (j : Fin (n + 1)) (v : Equiv.Perm (Fin n)),
        (Polynomial.X : Polynomial ℤ) ^ (4 * coxeterLen (permSplitEquiv n (j, v))) =
          (Polynomial.X : Polynomial ℤ) ^ (4 * coxeterLen v) *
            (Polynomial.X : Polynomial ℤ) ^ (4 * j.val) := by
      intro j v
      change (Polynomial.X : Polynomial ℤ) ^ (4 * coxeterLen (insertZero j v)) = _
      rw [coxeterLen_insertZero, mul_add, pow_add]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => (Polynomial.X : Polynomial ℤ) ^ (4 * j))]

end PoincarePolynomial

end MO332974Proof

/-- Main solution theorem matching `OMA.S_mo_332974.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_332974.main :=
  ⟨fun _ =>
    ⟨fun g =>
      let ⟨w, hw⟩ := MO332974Proof.bruhat_exists g
      ⟨w, hw, fun _ hw' => MO332974Proof.bruhat_unique g hw' hw⟩,
     fun w =>
      ⟨MO332974Proof.schubertPairs_card w,
       fun g hg => MO332974Proof.schubert_cell_exists_unique w g hg,
       fun coords => MO332974Proof.schubert_coords_exists_unique w coords⟩⟩,
   fun _ i hi w => MO332974Proof.bn_pair_mul i hi w,
   fun n hn => MO332974Proof.simple_cell_infinite n hn,
   fun n => MO332974Proof.poincare_poly_quaternionic_flag n⟩
