import OMAStatements.S_mo_510731
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.HahnSeries.PowerSeries

/-!
# Proof of Regularity for Multiple Polylogarithm Extensions (`mo-510731`)

We prove that for any finitely many single-variable multiple polylogarithms
`Li_{s₁}(z), ..., Li_{sₙ}(z) ∈ ℂ((z))`, the base field `ℂ(z)` (`ratFuncSubfield`) is
algebraically closed in `ℂ(z)(Li_{s₁}, ..., Li_{sₙ})`.

## Proof Overview (Elementary Differential Algebra)

Let `D := LaurentSeries.derivative ℂ : ℂ((z)) →ₗ[ℂ] ℂ((z))` be formal differentiation `d/dz`.

1. **Derivation & Constants**: `D` satisfies the Leibniz rule `D (x * y) = D x * y + x * D y`
   (proved directly via interval truncation on `ℤ`), the quotient rule `D x⁻¹ = -(D x) * x⁻¹ * x⁻¹`,
   and has constant field `ker D = ℂ ⊆ ℂ(z)`. Moreover `ℂ(z)` is closed under `D`.

2. **Primitive-Step Theorem (`mem_of_isAlgebraic_sup_closure`)**: Let `K ⊆ ℂ((z))` be any
   differential subfield containing `ℂ`, and let `t ∈ ℂ((z))` satisfy `D t ∈ K`.
   - If `t` is algebraic over `K`, pick a monic nonzero polynomial `p ∈ K[X]` of minimal degree
     `m ≥ 1` with `p(t) = 0`. Applying `D` gives `Q(X) = p^D(X) + D(t) · p'(X) ∈ K[X]` of degree
     `< m` with `Q(t) = 0`, whence `Q = 0`. Reading the coefficient of `X^{m-1}` yields
     `D(a_{m-1} + m · t) = 0`, so `a_{m-1} + m · t ∈ ℂ ⊆ K`, and hence `t ∈ K` (since `char ℂ = 0`).
   - If `t` is transcendental over `K`, every element of `K(t)` has the form `p(t)/q(t)` with
     coprime `p, q ∈ K[X]`, `q ≠ 0`. Clearing denominators in any algebraic relation over `K` forces
     `q ∣ p^d`, hence `q` is a constant unit and `x = r(t)` for some `r ∈ K[X]`; then `F(r(X)) = 0`
     forces `deg r = 0`, so `x ∈ K`.
   In both cases, `K` is algebraically closed in `K(t) = K ⊔ Subfield.closure {t}`!

3. **Weight Induction for Multiple Polylogarithms**: From the defining recurrence of `mplCoeff`,
   - `mpl [] = 1`,
   - `(1 - z) * D (mpl (1 :: ss)) = mpl ss`,
   - `z * D (mpl ((m + 2) :: ss)) = mpl ((m + 1) :: ss)`.
   Induction on the weight `∑ sᵢ` (then on `n`) embeds `mplExtension s` into a differential
   subfield `K ≥ ℂ(z)` in which `ℂ(z)` is algebraically closed.
-/

namespace OMA.P_mo_510731

open OMA.S_mo_510731

noncomputable section

/-- Formal Laurent series over `ℂ`. -/
abbrev L := LaurentSeries ℂ

/-- Formal differentiation `d/dz` on `ℂ((z))`. -/
abbrev D : L →ₗ[ℂ] L := LaurentSeries.derivative ℂ

/-- The indeterminate `z = single 1 1 ∈ ℂ((z))`. -/
abbrev zVar : L := HahnSeries.single 1 (1 : ℂ)

/-! ### Section 1: Formal Derivation `D` on `LaurentSeries ℂ` -/

lemma D_coeff (f : L) (n : ℤ) : (D f).coeff n = ((n + 1 : ℤ) : ℂ) * f.coeff (n + 1) := by
  change (LaurentSeries.hasseDeriv ℂ 1 f).coeff n = _
  rw [LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

lemma D_zero : D 0 = 0 := map_zero D

lemma D_C (c : ℂ) : D (HahnSeries.C c) = 0 := by
  ext n
  rw [D_coeff, HahnSeries.coeff_zero]
  by_cases h : n + 1 = 0
  · rw [h]; simp
  · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h, mul_zero]

lemma D_one : D 1 = 0 := by
  simpa [HahnSeries.C_one] using D_C 1

lemma coeff_ofPowerSeries_neg (x : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ x).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨k, hk⟩
  have h1 : (k : ℤ) = n := hk
  omega

/-- Interval formula for the product of two Laurent series vanishing strictly below `m`. -/
lemma coeff_mul_eq_sum_Icc (x y : L) (m n : ℤ)
    (hx : ∀ k < m, x.coeff k = 0) (hy : ∀ k < m, y.coeff k = 0) :
    (x * y).coeff n = ∑ k ∈ Finset.Icc m (n - m), x.coeff k * y.coeff (n - k) := by
  classical
  rw [HahnSeries.coeff_mul]
  let A := Finset.antidiagonal x.isPWO_support y.isPWO_support n
  change ∑ ij ∈ A, x.coeff ij.1 * y.coeff ij.2 = _
  have hsub : A.image Prod.fst ⊆ Finset.Icc m (n - m) := by
    intro k hk
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_antidiagonal] at hab
    obtain ⟨ha, hb, hsum⟩ := hab
    have hma : m ≤ a := by
      by_contra hlt; push Not at hlt
      exact ha (hx a hlt)
    have hmb : m ≤ b := by
      by_contra hlt; push Not at hlt
      exact hb (hy b hlt)
    exact Finset.mem_Icc.mpr ⟨hma, by omega⟩
  have hbij : ∑ ij ∈ A, x.coeff ij.1 * y.coeff ij.2 =
      ∑ k ∈ A.image Prod.fst, x.coeff k * y.coeff (n - k) := by
    refine Finset.sum_nbij' (fun ij => ij.1) (fun k => (k, n - k)) ?_ ?_ ?_ ?_ ?_
    · intro ij hij; exact Finset.mem_image_of_mem Prod.fst hij
    · intro k hk
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hk
      have hsum : a + b = n := (Finset.mem_antidiagonal.mp hab).2.2
      have hb : n - a = b := by omega
      rwa [hb]
    · intro ij hij
      have hsum : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
      exact Prod.ext rfl (by omega)
    · intro k _; rfl
    · intro ij hij
      have hsum : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
      have : n - ij.1 = ij.2 := by omega
      rw [this]
  rw [hbij]
  refine Finset.sum_subset hsub fun k _ hk => ?_
  by_contra hne
  apply hk
  have hxne : x.coeff k ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have hyne : y.coeff (n - k) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  exact Finset.mem_image.mpr ⟨(k, n - k),
    Finset.mem_antidiagonal.mpr ⟨hxne, hyne, by omega⟩, rfl⟩

lemma coeff_eq_zero_of_lt_min_order (x : L) {m : ℤ} (hm : m ≤ x.order) :
    ∀ k < m, x.coeff k = 0 :=
  fun _ hk => HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hk hm)

lemma D_coeff_eq_zero_of_lt (x : L) {m : ℤ} (hx : ∀ k < m + 1, x.coeff k = 0) :
    ∀ k < m, (D x).coeff k = 0 := by
  intro k hk
  rw [D_coeff, hx (k + 1) (by omega), mul_zero]

/-- Leibniz rule `D (x * y) = D x * y + x * D y` on `LaurentSeries ℂ`. -/
lemma D_mul (x y : L) : D (x * y) = D x * y + x * D y := by
  ext n
  let m : ℤ := min x.order y.order - 2
  have hx0 : ∀ k < m + 1, x.coeff k = 0 :=
    coeff_eq_zero_of_lt_min_order x (by simp only [m]; omega)
  have hy0 : ∀ k < m + 1, y.coeff k = 0 :=
    coeff_eq_zero_of_lt_min_order y (by simp only [m]; omega)
  have hx1 : ∀ k < m, x.coeff k = 0 := fun k hk => hx0 k (by omega)
  have hy1 : ∀ k < m, y.coeff k = 0 := fun k hk => hy0 k (by omega)
  have hDx : ∀ k < m, (D x).coeff k = 0 := D_coeff_eq_zero_of_lt x hx0
  have hDy : ∀ k < m, (D y).coeff k = 0 := D_coeff_eq_zero_of_lt y hy0
  rw [D_coeff, HahnSeries.coeff_add,
    coeff_mul_eq_sum_Icc x y (m + 1) (n + 1) hx0 hy0,
    coeff_mul_eq_sum_Icc (D x) y m n hDx hy1,
    coeff_mul_eq_sum_Icc x (D y) m n hx1 hDy]
  -- Split ((n + 1) : ℂ) = (k : ℂ) + ((n + 1 - k) : ℂ) inside the LHS sum.
  rw [Finset.mul_sum]
  have hsplit :
      ∑ k ∈ Finset.Icc (m + 1) (n + 1 - (m + 1)),
        ((n + 1 : ℤ) : ℂ) * (x.coeff k * y.coeff (n + 1 - k)) =
      (∑ k ∈ Finset.Icc (m + 1) (n - m),
        ((k : ℤ) : ℂ) * x.coeff k * y.coeff (n + 1 - k)) +
      (∑ k ∈ Finset.Icc (m + 1) (n - m),
        x.coeff k * (((n + 1 - k : ℤ) : ℂ) * y.coeff (n + 1 - k))) := by
    have hhi : n + 1 - (m + 1) = n - m := by omega
    rw [hhi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcast : ((n + 1 : ℤ) : ℂ) = (k : ℂ) + ((n + 1 - k : ℤ) : ℂ) := by
      push_cast; ring
    rw [hcast]; ring
  rw [hsplit]
  congr 1
  · -- First sum: reindex k = k' + 1, k' ∈ Icc m (n - m - 1), and add vanishing endpoint k' = n - m.
    have h1 :
        ∑ k ∈ Finset.Icc (m + 1) (n - m), ((k : ℤ) : ℂ) * x.coeff k * y.coeff (n + 1 - k) =
        ∑ k' ∈ Finset.Icc m (n - m - 1), (D x).coeff k' * y.coeff (n - k') := by
      refine Finset.sum_nbij' (fun k => k - 1) (fun k' => k' + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k' hk'; rw [Finset.mem_Icc] at hk' ⊢; omega
      · intro k _; omega
      · intro k' _; omega
      · intro k _
        rw [D_coeff]
        have h1 : k - 1 + 1 = k := by omega
        have h2 : n - (k - 1) = n + 1 - k := by omega
        rw [h1, h2]
    rw [h1]
    refine Finset.sum_subset (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega) ?_
    intro k hk hnot
    rw [Finset.mem_Icc] at hk hnot
    have hkeq : k = n - m := by omega
    have hnk : n - k < m + 1 := by omega
    rw [hy0 (n - k) hnk, mul_zero]
  · -- Second sum: add vanishing left endpoint k = m.
    have h2 :
        ∑ k ∈ Finset.Icc (m + 1) (n - m),
          x.coeff k * (((n + 1 - k : ℤ) : ℂ) * y.coeff (n + 1 - k)) =
        ∑ k ∈ Finset.Icc (m + 1) (n - m), x.coeff k * (D y).coeff (n - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [D_coeff]
      have hnk : n - k + 1 = n + 1 - k := by omega
      rw [hnk]
    rw [h2]
    refine Finset.sum_subset (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega) ?_
    intro k hk hnot
    rw [Finset.mem_Icc] at hk hnot
    have hkeq : k = m := by omega
    rw [hx0 k (by omega), zero_mul]

lemma D_pow (x : L) : ∀ k : ℕ, D (x ^ (k + 1)) = ((k + 1 : ℕ) : L) * x ^ k * D x
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, D_mul, D_pow x k]
    push_cast
    ring

lemma D_inv (x : L) : D x⁻¹ = -(D x) * x⁻¹ * x⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 : D (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx, D_one]
    rw [D_mul] at h1
    have h2 : x * D x⁻¹ = -(D x * x⁻¹) := eq_neg_of_add_eq_zero_right h1
    calc D x⁻¹ = x⁻¹ * (x * D x⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
      _ = x⁻¹ * -(D x * x⁻¹) := by rw [h2]
      _ = -(D x) * x⁻¹ * x⁻¹ := by ring

/-- Constants of `D` in `ℂ((z))` are precisely `ℂ`. -/
lemma eq_C_of_D_eq_zero {x : L} (hx : D x = 0) : x = HahnSeries.C (x.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hm]
    have h1 : (D x).coeff (m - 1) = 0 := by rw [hx, HahnSeries.coeff_zero]
    rw [D_coeff] at h1
    have h2 : m - 1 + 1 = m := by omega
    rw [h2] at h1
    have hmC : ((m : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact (mul_eq_zero.mp h1).resolve_left hmC

/-! ### Section 2: Differential Subfields and `ratFuncSubfield` -/

/-- A subfield `K ⊆ ℂ((z))` is a differential subfield if it is closed under `D`. -/
def IsDiffSubfield (K : Subfield L) : Prop :=
  ∀ x ∈ K, D x ∈ K

/-- If every generator of `S` has derivative in `Subfield.closure S`, then
`Subfield.closure S` is a differential subfield. -/
lemma isDiffSubfield_closure {S : Set L} (hS : ∀ s ∈ S, D s ∈ Subfield.closure S) :
    IsDiffSubfield (Subfield.closure S) := by
  let K := Subfield.closure S
  let K' : Subfield L :=
    { carrier := {x | x ∈ K ∧ D x ∈ K}
      zero_mem' := ⟨K.zero_mem, by rw [D_zero]; exact K.zero_mem⟩
      one_mem' := ⟨K.one_mem, by rw [D_one]; exact K.zero_mem⟩
      add_mem' := fun hx hy => ⟨K.add_mem hx.1 hy.1, by rw [map_add]; exact K.add_mem hx.2 hy.2⟩
      neg_mem' := fun hx => ⟨K.neg_mem hx.1, by rw [map_neg]; exact K.neg_mem hx.2⟩
      mul_mem' := fun hx hy =>
        ⟨K.mul_mem hx.1 hy.1, by
          rw [D_mul]
          exact K.add_mem (K.mul_mem hx.2 hy.1) (K.mul_mem hx.1 hy.2)⟩
      inv_mem' := fun _ hx =>
        ⟨K.inv_mem hx.1, by
          rw [D_inv]
          exact K.mul_mem (K.mul_mem (K.neg_mem hx.2) (K.inv_mem hx.1)) (K.inv_mem hx.1)⟩ }
  have hle : K ≤ K' := Subfield.closure_le.mpr fun s hs => ⟨Subfield.subset_closure hs, hS s hs⟩
  intro x hx
  exact (hle hx).2

lemma isDiffSubfield_sup_closure {K : Subfield L} (hK : IsDiffSubfield K) {t : L} (ht : D t ∈ K) :
    IsDiffSubfield (K ⊔ Subfield.closure {t}) := by
  have heq : K ⊔ Subfield.closure {t} = Subfield.closure ((K : Set L) ∪ {t}) := by
    rw [Subfield.closure_union, Subfield.closure_eq]
  rw [heq]
  apply isDiffSubfield_closure
  rintro s (hs | rfl)
  · exact Subfield.subset_closure (Or.inl (hK s hs))
  · exact Subfield.subset_closure (Or.inl ht)

lemma poly_mem_ratFuncSubfield (p : Polynomial ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (p : PowerSeries ℂ) ∈ ratFuncSubfield :=
  Subfield.subset_closure ⟨p, rfl⟩

lemma C_mem_ratFuncSubfield (c : ℂ) : HahnSeries.C c ∈ ratFuncSubfield := by
  have h : HahnSeries.C c = HahnSeries.ofPowerSeries ℤ ℂ ((Polynomial.C c : Polynomial ℂ) : PowerSeries ℂ) := by
    rw [Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
  rw [h]
  exact poly_mem_ratFuncSubfield (Polynomial.C c)

lemma zVar_mem_ratFuncSubfield : zVar ∈ ratFuncSubfield := by
  have h : zVar = HahnSeries.ofPowerSeries ℤ ℂ ((Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) := by
    rw [Polynomial.coe_X, HahnSeries.ofPowerSeries_X]
  rw [h]
  exact poly_mem_ratFuncSubfield Polynomial.X

lemma D_ofPowerSeries_poly (p : Polynomial ℂ) :
    D (HahnSeries.ofPowerSeries ℤ ℂ (p : PowerSeries ℂ)) =
      HahnSeries.ofPowerSeries ℤ ℂ (p.derivative : PowerSeries ℂ) := by
  ext n
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, D_coeff]
    have h1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [h1, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_derivative]
    push_cast
    ring
  | negSucc k =>
    rw [D_coeff, coeff_ofPowerSeries_neg _ (Int.negSucc_lt_zero k)]
    cases k with
    | zero =>
      have h0 : (Int.negSucc 0 + 1 : ℤ) = 0 := rfl
      rw [h0]; simp
    | succ k' =>
      have hneg : Int.negSucc (k' + 1) + 1 < 0 := by omega
      rw [coeff_ofPowerSeries_neg _ hneg, mul_zero]

lemma isDiffSubfield_ratFuncSubfield : IsDiffSubfield ratFuncSubfield := by
  apply isDiffSubfield_closure
  rintro _ ⟨p, rfl⟩
  change D (HahnSeries.ofPowerSeries ℤ ℂ (p : PowerSeries ℂ)) ∈ ratFuncSubfield
  rw [D_ofPowerSeries_poly]
  exact poly_mem_ratFuncSubfield p.derivative

/-! ### Section 3: Primitive-Step Algebraic Closure Lemma -/

/-- Applying `D` to `aeval t p` for a monic polynomial `p ∈ K[X]` of degree `m ≥ 1`. -/
lemma D_aeval_monic {K : Subfield L} (hK : IsDiffSubfield K) (t : L) (ht : D t ∈ K)
    (p : Polynomial K) {m : ℕ} (hm_deg : p.natDegree = m) (hmon : p.coeff m = 1) :
    let pD : Polynomial K :=
      ∑ j ∈ Finset.range m, Polynomial.C ⟨D (p.coeff j).1, hK _ (p.coeff j).2⟩ * Polynomial.X ^ j
    D (Polynomial.aeval t p) =
      Polynomial.aeval t (pD + Polynomial.C ⟨D t, ht⟩ * p.derivative) := by
  intro pD
  have hp_sum : p = ∑ j ∈ Finset.range (m + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j := by
    rw [← hm_deg]
    exact p.as_sum_range_C_mul_X_pow
  have h1 : Polynomial.aeval t p =
      ∑ j ∈ Finset.range (m + 1), (p.coeff j).1 * t ^ j := by
    conv_lhs => rw [hp_sum]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl
  rw [h1, map_sum, Finset.sum_range_succ]
  have htop : D ((p.coeff m).1 * t ^ m) = ((m : ℕ) : L) * t ^ (m - 1) * D t := by
    rw [hmon, Subfield.coe_one, one_mul]
    cases m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      exact D_one
    | succ m' => exact D_pow t m'
  have hlow : ∑ j ∈ Finset.range m, D ((p.coeff j).1 * t ^ j) =
      (∑ j ∈ Finset.range m, D (p.coeff j).1 * t ^ j) +
      (∑ j ∈ Finset.range m, (p.coeff j).1 * D (t ^ j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => D_mul _ _
  rw [hlow, htop]
  -- Evaluate RHS: aeval t pD + D t * aeval t p.derivative.
  rw [map_add, map_mul, Polynomial.aeval_C]
  have hpD_eval : Polynomial.aeval t pD = ∑ j ∈ Finset.range m, D (p.coeff j).1 * t ^ j := by
    simp only [pD, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl
  have hderiv_eval :
      D t * Polynomial.aeval t p.derivative =
        (∑ j ∈ Finset.range m, (p.coeff j).1 * D (t ^ j)) + ((m : ℕ) : L) * t ^ (m - 1) * D t := by
    have hd_sum : p.derivative =
        ∑ j ∈ Finset.range m, Polynomial.C (p.coeff (j + 1) * ((j + 1 : ℕ) : K)) * Polynomial.X ^ j := by
      apply Polynomial.ext
      intro j
      rw [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff]
      by_cases hj : j < m
      · rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
          push_cast; ring
        · intro i _ hij; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hij)]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      · have hgt : p.natDegree < j + 1 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : j ≠ i := by rw [Finset.mem_range] at hi; omega
        rw [Polynomial.coeff_C_mul_X_pow, if_neg hne]
    rw [hd_sum, map_sum, Finset.mul_sum]
    cases m with
    | zero => simp
    | succ m' =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [pow_zero, D_one, mul_zero, add_zero, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_natCast, Nat.add_sub_cancel]
      rw [hmon, map_one, one_mul]
      have hterm : ∀ j ∈ Finset.range m',
          D t * ((algebraMap K L) (p.coeff (j + 1)) * ((j + 1 : ℕ) : L) * t ^ j) =
            (p.coeff (j + 1)).1 * D (t ^ (j + 1)) := fun j _ => by
        change D t * ((p.coeff (j + 1)).1 * ((j + 1 : ℕ) : L) * t ^ j) = _
        rw [D_pow t j]; ring
      rw [Finset.sum_congr rfl hterm]
      ring
  change _ = Polynomial.aeval t pD + D t * Polynomial.aeval t p.derivative
  rw [hpD_eval, hderiv_eval]
  ring

/-- **Case 1 of Primitive Step**: If `D t ∈ K` (where `K` is a differential subfield containing `ℂ`)
and `t` is algebraic over `K`, then `t ∈ K` already! -/
lemma mem_of_D_mem_of_isAlgebraic {K : Subfield L} (hK : IsDiffSubfield K)
    (hC : ∀ c : ℂ, HahnSeries.C c ∈ K) {t : L} (ht : D t ∈ K) (halg : IsAlgebraic K t) :
    t ∈ K := by
  classical
  have hex : ∃ m : ℕ, ∃ p : Polynomial K, p ≠ 0 ∧ p.natDegree = m ∧ Polynomial.aeval t p = 0 := by
    obtain ⟨p, hp0, hpe⟩ := halg
    exact ⟨p.natDegree, p, hp0, rfl, hpe⟩
  let m := Nat.find hex
  obtain ⟨p₀, hp₀0, hp₀deg, hp₀ev⟩ := Nat.find_spec hex
  have hm_min : ∀ p : Polynomial K, p ≠ 0 → Polynomial.aeval t p = 0 → m ≤ p.natDegree :=
    fun p hp0 hpe => Nat.find_min' hex ⟨p, hp0, rfl, hpe⟩
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    have hdeg0 : p₀.natDegree = 0 := by omega
    have hpC : p₀ = Polynomial.C (p₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : p₀.coeff 0 ≠ 0 := fun h => hp₀0 (by rw [hpC, h, map_zero])
    rw [hpC, Polynomial.aeval_C] at hp₀ev
    exact hc0 (Subtype.ext hp₀ev)
  -- Normalize p₀ to a monic polynomial p of degree m.
  let lc : K := p₀.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₀0
  let p : Polynomial K := Polynomial.C lc⁻¹ * p₀
  have hp_deg : p.natDegree = m := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), hp₀deg]
  have hp₀deg' : p₀.natDegree = m := hp₀deg
  have hp_mon : p.coeff m = 1 := by
    rw [Polynomial.coeff_C_mul, ← hp₀deg']
    exact inv_mul_cancel₀ hlc_ne
  have hp_ev : Polynomial.aeval t p = 0 := by
    rw [map_mul, hp₀ev, mul_zero]
  -- Differentiate aeval t p = 0 to get Q of degree < m vanishing at t.
  let pD : Polynomial K :=
    ∑ j ∈ Finset.range m, Polynomial.C ⟨D (p.coeff j).1, hK _ (p.coeff j).2⟩ * Polynomial.X ^ j
  let Q : Polynomial K := pD + Polynomial.C ⟨D t, ht⟩ * p.derivative
  have hQ_ev : Polynomial.aeval t Q = 0 := by
    have h := D_aeval_monic hK t ht p hp_deg hp_mon
    rw [hp_ev, D_zero] at h
    exact h.symm
  have hQ_deg : Q.natDegree < m := by
    have hpD_deg : pD.natDegree ≤ m - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      rw [Finset.mem_range] at hj
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      omega
    have hpd_deg : (Polynomial.C (⟨D t, ht⟩ : K) * p.derivative).natDegree ≤ m - 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have := Polynomial.natDegree_derivative_le p
      omega
    have hle : Q.natDegree ≤ m - 1 := (Polynomial.natDegree_add_le _ _).trans (max_le hpD_deg hpd_deg)
    omega
  have hQ_zero : Q = 0 := by
    by_contra hQ0
    have := hm_min Q hQ0 hQ_ev
    omega
  -- Read coefficient of X^{m - 1} in Q = 0: D (a_{m-1} + m * t) = 0!
  have hcoeff : Q.coeff (m - 1) = 0 := by rw [hQ_zero, Polynomial.coeff_zero]
  have hpD_coeff : pD.coeff (m - 1) = ⟨D (p.coeff (m - 1)).1, hK _ (p.coeff (m - 1)).2⟩ := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (m - 1)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hderiv_coeff : p.derivative.coeff (m - 1) = (m : K) := by
    rw [Polynomial.coeff_derivative]
    have hm_succ : m - 1 + 1 = m := by omega
    rw [hm_succ, hp_mon, one_mul, ← Nat.cast_add_one, hm_succ]
  have hq_val : D (p.coeff (m - 1)).1 + D t * (m : L) = 0 := by
    have h1 := congrArg (K.subtype) hcoeff
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, hpD_coeff, hderiv_coeff,
      map_add, map_mul, map_natCast, map_zero] at h1
    exact h1
  have hD_comb : D ((p.coeff (m - 1)).1 + (m : L) * t) = 0 := by
    rw [map_add, D_mul]
    have hDm : D ((m : L)) = 0 := by
      have : (m : L) = HahnSeries.C (m : ℂ) := by simp
      rw [this, D_C]
    rw [hDm, zero_mul, zero_add]
    linear_combination hq_val
  have hconst := eq_C_of_D_eq_zero hD_comb
  have hcomb_mem : (p.coeff (m - 1)).1 + (m : L) * t ∈ K := by
    rw [hconst]
    exact hC _
  have hmt_mem : (m : L) * t ∈ K := by
    have := K.sub_mem hcomb_mem (p.coeff (m - 1)).2
    simpa using this
  have hm_ne : (m : L) ≠ 0 := by
    intro h0
    have h0' := congrArg (fun f : L => f.coeff 0) h0
    have hC_m : (m : L) = HahnSeries.C (m : ℂ) := by simp
    rw [hC_m, HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at h0'
    exact (Nat.cast_ne_zero (R := ℂ).mpr (Nat.pos_iff_ne_zero.mp hm_pos)) h0'
  have hm_mem : (m : L) ∈ K := natCast_mem K m
  have ht_eq : t = (m : L)⁻¹ * ((m : L) * t) := by
    rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
  rw [ht_eq]
  exact K.mul_mem (K.inv_mem hm_mem) hmt_mem

/-- **Case 2 of Primitive Step**: If `t` is transcendental over `K`, then `K` is algebraically
closed in `K(t) = K ⊔ Subfield.closure {t}`. -/
lemma mem_of_transcendental_extension {K : Subfield L} {t : L} (htr : ¬ IsAlgebraic K t)
    {x : L} (hx : x ∈ K ⊔ Subfield.closure {t}) (halg : IsAlgebraic K x) :
    x ∈ K := by
  classical
  have haeval_ne : ∀ p : Polynomial K, p ≠ 0 → Polynomial.aeval t p ≠ 0 :=
    fun p hp0 h0 => htr ⟨p, hp0, h0⟩
  -- Every element of K ⊔ Subfield.closure {t} is a quotient aeval t p / aeval t q with q ≠ 0.
  let R : Subfield L :=
    { carrier := {y | ∃ p q : Polynomial K, q ≠ 0 ∧ y = Polynomial.aeval t p / Polynomial.aeval t q}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul,
          div_add_div _ _ (haeval_ne q₁ hq₁) (haeval_ne q₂ hq₂)]
        ring
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        exact ⟨-p, q, hq, by rw [map_neg]; ring⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · subst hp; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hle : K ⊔ Subfield.closure {t} ≤ R := by
    refine sup_le ?_ ?_
    · intro a ha
      exact ⟨Polynomial.C ⟨a, ha⟩, 1, one_ne_zero, by simp; rfl⟩
    · rw [Subfield.closure_le, Set.singleton_subset_iff]
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
  obtain ⟨p₀, q₀, hq₀_ne, hx_eq⟩ := hle hx
  -- Reduce p₀ / q₀ by gcd to coprime p, q.
  let g := EuclideanDomain.gcd p₀ q₀
  have hg_ne : g ≠ 0 := fun h0 => hq₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  obtain ⟨p, hp_eq⟩ := EuclideanDomain.gcd_dvd_left p₀ q₀
  obtain ⟨q, hq_eq⟩ := EuclideanDomain.gcd_dvd_right p₀ q₀
  have hq_ne : q ≠ 0 := fun h0 => hq₀_ne (by rw [hq_eq, h0, mul_zero])
  have hx_pq : x = Polynomial.aeval t p / Polynomial.aeval t q := by
    change p₀ = g * p at hp_eq
    change q₀ = g * q at hq_eq
    rw [hx_eq, hp_eq, hq_eq, map_mul, map_mul,
      mul_div_mul_left _ _ (haeval_ne g hg_ne)]
  have hcop : IsCoprime p q := by
    refine ⟨EuclideanDomain.gcdA p₀ q₀, EuclideanDomain.gcdB p₀ q₀, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p₀ q₀
    have hmul : g * (EuclideanDomain.gcdA p₀ q₀ * p + EuclideanDomain.gcdB p₀ q₀ * q) = g * 1 := by
      calc g * (EuclideanDomain.gcdA p₀ q₀ * p + EuclideanDomain.gcdB p₀ q₀ * q)
          = (g * p) * EuclideanDomain.gcdA p₀ q₀ + (g * q) * EuclideanDomain.gcdB p₀ q₀ := by ring
        _ = p₀ * EuclideanDomain.gcdA p₀ q₀ + q₀ * EuclideanDomain.gcdB p₀ q₀ := by
            rw [← hp_eq, ← hq_eq]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  -- Clear denominators in the algebraic equation F(p(t)/q(t)) = 0.
  obtain ⟨F, hF0, hFev⟩ := halg
  let d := F.natDegree
  let H : Polynomial K :=
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (F.coeff j) * p ^ j * q ^ (d - j)
  have hH_ev : Polynomial.aeval t H = 0 := by
    have hFsum : F = ∑ j ∈ Finset.range (d + 1), Polynomial.C (F.coeff j) * Polynomial.X ^ j :=
      F.as_sum_range_C_mul_X_pow
    have h0 : Polynomial.aeval x F * Polynomial.aeval t q ^ d = 0 := by rw [hFev, zero_mul]
    rw [hFsum, map_sum, Finset.sum_mul] at h0
    rw [← h0, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hq_ne' : Polynomial.aeval t q ≠ 0 := haeval_ne q hq_ne
    have hsplit : Polynomial.aeval t q ^ d =
        Polynomial.aeval t q ^ j * Polynomial.aeval t q ^ (d - j) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hx_pq, div_pow]
    rw [hsplit]
    have hqj : Polynomial.aeval t q ^ j ≠ 0 := pow_ne_zero j hq_ne'
    calc (F.coeff j).1 * Polynomial.aeval t p ^ j * Polynomial.aeval t q ^ (d - j)
        = (F.coeff j).1 * (Polynomial.aeval t p ^ j / Polynomial.aeval t q ^ j *
            Polynomial.aeval t q ^ j) * Polynomial.aeval t q ^ (d - j) := by
          rw [div_mul_cancel₀ _ hqj]
      _ = (F.coeff j).1 * (Polynomial.aeval t p ^ j / Polynomial.aeval t q ^ j) *
            (Polynomial.aeval t q ^ j * Polynomial.aeval t q ^ (d - j)) := by ring
  -- By transcendence of t, H = 0 in Polynomial K!
  have hH0 : H = 0 := by
    by_contra hne
    exact haeval_ne H hne hH_ev
  -- Extract q ∣ p ^ d from H = 0.
  have hq_dvd_top : q ∣ Polynomial.C (F.coeff d) * p ^ d := by
    have hsum : Polynomial.C (F.coeff d) * p ^ d +
        ∑ j ∈ Finset.range d, Polynomial.C (F.coeff j) * p ^ j * q ^ (d - j) = 0 := by
      have h1 : H = (∑ j ∈ Finset.range d, Polynomial.C (F.coeff j) * p ^ j * q ^ (d - j)) +
          Polynomial.C (F.coeff d) * p ^ d := by
        simp [H, Finset.sum_range_succ]
      rw [hH0] at h1
      linear_combination -h1
    have hq_dvd_low : q ∣ ∑ j ∈ Finset.range d, Polynomial.C (F.coeff j) * p ^ j * q ^ (d - j) := by
      refine Finset.dvd_sum fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hpow : q ∣ q ^ (d - j) := dvd_pow_self q (by omega)
      exact dvd_mul_of_dvd_right hpow _
    have hneg : Polynomial.C (F.coeff d) * p ^ d =
        -(∑ j ∈ Finset.range d, Polynomial.C (F.coeff j) * p ^ j * q ^ (d - j)) :=
      eq_neg_of_add_eq_zero_left hsum
    rw [hneg]
    exact dvd_neg.mpr hq_dvd_low
  have hFd_ne : F.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF0
  have hq_dvd_pd : q ∣ p ^ d := by
    obtain ⟨u, hu⟩ := hq_dvd_top
    refine ⟨Polynomial.C (F.coeff d)⁻¹ * u, ?_⟩
    calc p ^ d = Polynomial.C (F.coeff d)⁻¹ * (Polynomial.C (F.coeff d) * p ^ d) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hFd_ne, map_one, one_mul]
      _ = Polynomial.C (F.coeff d)⁻¹ * (q * u) := by rw [hu]
      _ = q * (Polynomial.C (F.coeff d)⁻¹ * u) := by ring
  -- Since IsCoprime p q, q is a unit in Polynomial K, so q = C c with c ≠ 0!
  have hcop_pd : IsCoprime (p ^ d) q := hcop.pow_left
  have hq_unit : IsUnit q := isUnit_of_dvd_one (hcop_pd.symm.dvd_of_dvd_mul_right (by simpa using hq_dvd_pd))
  have hq_deg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
  have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
  have hqc_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hq_C, h0, map_zero])
  -- Hence x = aeval t r for the polynomial r = C (q.coeff 0)⁻¹ * p.
  let r : Polynomial K := Polynomial.C (q.coeff 0)⁻¹ * p
  have hx_r : x = Polynomial.aeval t r := by
    rw [hx_pq, hq_C]
    simp only [r, map_mul, Polynomial.aeval_C]
    have hqc_neL : (q.coeff 0).1 ≠ 0 := fun h0 => hqc_ne (Subtype.ext h0)
    change Polynomial.aeval t p / (q.coeff 0).1 = ((q.coeff 0).1)⁻¹ * Polynomial.aeval t p
    rw [div_eq_inv_mul]
  -- Then aeval t (F.comp r) = aeval (aeval t r) F = aeval x F = 0, so F.comp r = 0!
  have hcomp_zero : F.comp r = 0 := by
    by_contra hne
    apply haeval_ne (F.comp r) hne
    rw [Polynomial.aeval_comp, ← hx_r, hFev]
  -- Since F ≠ 0 and F.comp r = 0, we must have r.natDegree = 0!
  have hr_deg0 : r.natDegree = 0 := by
    by_contra hr_pos
    have hFd_pos : F.natDegree ≠ 0 := by
      intro hd0
      have hFC : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hFc0 : F.coeff 0 ≠ 0 := fun h0 => hF0 (by rw [hFC, h0, map_zero])
      rw [hFC, Polynomial.C_comp] at hcomp_zero
      exact hFc0 (Polynomial.C_eq_zero.mp hcomp_zero)
    have hdeg_pos : 0 < (F.comp r).natDegree := by
      rw [Polynomial.natDegree_comp]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hFd_pos) (Nat.pos_of_ne_zero hr_pos)
    rw [hcomp_zero, Polynomial.natDegree_zero] at hdeg_pos
    omega
  have hr_C : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg0
  rw [hx_r, hr_C, Polynomial.aeval_C]
  exact (r.coeff 0).2

/-- **Primitive-Step Theorem**: If `K ⊆ ℂ((z))` is a differential subfield containing `ℂ`
and `D t ∈ K`, then `K` is algebraically closed in `K ⊔ Subfield.closure {t}`. -/
lemma mem_of_isAlgebraic_sup_closure {K : Subfield L} (hK : IsDiffSubfield K)
    (hC : ∀ c : ℂ, HahnSeries.C c ∈ K) {t : L} (ht : D t ∈ K)
    {x : L} (hx : x ∈ K ⊔ Subfield.closure {t}) (halg : IsAlgebraic K x) :
    x ∈ K := by
  by_cases hta : IsAlgebraic K t
  · have htK : t ∈ K := mem_of_D_mem_of_isAlgebraic hK hC ht hta
    have hle : K ⊔ Subfield.closure {t} ≤ K :=
      sup_le le_rfl (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr htK))
    exact hle hx
  · exact mem_of_transcendental_extension hta hx halg

/-- Algebraic over a smaller subfield implies algebraic over a larger subfield. -/
lemma isAlgebraic_of_le {K₁ K₂ : Subfield L} (hle : K₁ ≤ K₂) {x : L}
    (h : IsAlgebraic K₁ x) : IsAlgebraic K₂ x := by
  obtain ⟨p, hp0, hpev⟩ := h
  let incl : K₁ →+* K₂ := Subfield.inclusion hle
  have hinj : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (Subtype.val : K₂ → L) h)
  refine ⟨p.map incl, Polynomial.map_ne_zero_iff hinj |>.mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap K₂ L).comp incl = algebraMap K₁ L := by
    ext a; rfl
  rw [hcomp]
  exact hpev

/-! ### Section 4: Differential Equations for `mpl` and Weight Induction -/

lemma mpl_nil : mpl [] = 1 := by
  ext n
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, mpl, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    cases k with
    | zero => simp [mplCoeff]
    | succ k' =>
      simp [mplCoeff, HahnSeries.coeff_one]
      omega
  | negSucc k =>
    rw [mpl, coeff_ofPowerSeries_neg _ (Int.negSucc_lt_zero k)]
    have hne : Int.negSucc k ≠ 0 := by omega
    simp [HahnSeries.coeff_one, hne]

lemma coeff_zVar_mul (f : L) (n : ℤ) : (zVar * f).coeff n = f.coeff (n - 1) := by
  have := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := f) (a := n - 1) (b := (1 : ℤ))
  have h1 : (n - 1 : ℤ) + 1 = n := by omega
  simpa [zVar, h1] using this

/-- Differential recurrence for `s = 1 :: ss`: `(1 - z) * D (mpl (1 :: ss)) = mpl ss`. -/
lemma one_sub_zVar_mul_D_mpl_one_cons (ss : List ℕ+) :
    (1 - zVar) * D (mpl (1 :: ss)) = mpl ss := by
  ext n
  rw [sub_mul, one_mul, HahnSeries.coeff_sub, coeff_zVar_mul, D_coeff, D_coeff]
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast]
    cases k with
    | zero =>
      have h0 : ((0 : ℕ) : ℤ) - 1 + 1 = ((0 : ℕ) : ℤ) := by omega
      have h1 : ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by omega
      rw [h0, h1, mpl, mpl, HahnSeries.ofPowerSeries_apply_coeff,
        HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      simp [mplCoeff]
    | succ k' =>
      have h1 : ((k' + 1 : ℕ) : ℤ) + 1 = ((k' + 2 : ℕ) : ℤ) := by omega
      have h2 : ((k' + 1 : ℕ) : ℤ) - 1 + 1 = ((k' + 1 : ℕ) : ℤ) := by omega
      rw [h1, h2, mpl, mpl, HahnSeries.ofPowerSeries_apply_coeff,
        HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      simp only [mplCoeff, PNat.val_ofNat, pow_one, Int.cast_natCast]
      have hne2 : ((k' + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hne1 : ((k' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hmul2 : ((k' + 2 : ℕ) : ℂ) * (((k' + 1 : ℕ) : ℂ) + 1)⁻¹ = 1 := by
        have : (((k' + 1 : ℕ) : ℂ) + 1) = ((k' + 2 : ℕ) : ℂ) := by push_cast; ring
        rw [this, mul_inv_cancel₀ hne2]
      have hmul1 : ((k' + 1 : ℕ) : ℂ) * ((k' : ℂ) + 1)⁻¹ = 1 := by
        have : ((k' : ℂ) + 1) = ((k' + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [this, mul_inv_cancel₀ hne1]
      rw [← mul_assoc, hmul2, one_mul, ← mul_assoc, hmul1, one_mul, Finset.sum_range_succ]
      ring
  | negSucc k =>
    rw [mpl, mpl, coeff_ofPowerSeries_neg _ (Int.negSucc_lt_zero k)]
    cases k with
    | zero =>
      have h1 : Int.negSucc 0 + 1 = 0 := rfl
      have h2 : Int.negSucc 0 - 1 + 1 < 0 := by omega
      rw [h1, coeff_ofPowerSeries_neg _ h2]
      simp
    | succ k' =>
      have h1 : Int.negSucc (k' + 1) + 1 < 0 := by omega
      have h2 : Int.negSucc (k' + 1) - 1 + 1 < 0 := by omega
      rw [coeff_ofPowerSeries_neg _ h1, coeff_ofPowerSeries_neg _ h2]
      simp

/-- Differential recurrence for `s = (m + 2) :: ss`: `z * D (mpl ((m + 2) :: ss)) = mpl ((m + 1) :: ss)`. -/
lemma zVar_mul_D_mpl_succ_succ_cons (m : ℕ) (ss : List ℕ+) :
    zVar * D (mpl ((⟨m + 2, Nat.succ_pos _⟩ : ℕ+) :: ss)) =
      mpl ((⟨m + 1, Nat.succ_pos _⟩ : ℕ+) :: ss) := by
  ext n
  rw [coeff_zVar_mul, D_coeff]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, mpl, mpl, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    cases k with
    | zero => simp [mplCoeff]
    | succ k' =>
      simp only [mplCoeff, Int.cast_natCast, PNat.mk_coe]
      have hne : ((k' : ℂ) + 1) ≠ 0 := by
        have : ((k' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k')
        simpa using this
      have hpow : ((k' + 1 : ℕ) : ℂ) * (((k' + 1 : ℂ) ^ (m + 2))⁻¹) = ((k' + 1 : ℂ) ^ (m + 1))⁻¹ := by
        rw [pow_succ, mul_inv]
        push_cast
        calc ((k' : ℂ) + 1) * ((((k' : ℂ) + 1) ^ (m + 1))⁻¹ * ((k' : ℂ) + 1)⁻¹)
            = (((k' : ℂ) + 1) * ((k' : ℂ) + 1)⁻¹) * (((k' : ℂ) + 1) ^ (m + 1))⁻¹ := by ring
          _ = (((k' : ℂ) + 1) ^ (m + 1))⁻¹ := by rw [mul_inv_cancel₀ hne, one_mul]
      rw [← mul_assoc, hpow]
  | negSucc k =>
    rw [mpl, mpl, coeff_ofPowerSeries_neg _ (Int.negSucc_lt_zero k),
      coeff_ofPowerSeries_neg _ (Int.negSucc_lt_zero k), mul_zero]

lemma zVar_ne_zero : zVar ≠ 0 := by
  intro h0
  have := congrArg (fun f : L => f.coeff 1) h0
  simp [zVar] at this

lemma one_sub_zVar_ne_zero : (1 - zVar : L) ≠ 0 := by
  intro h0
  have := congrArg (fun f : L => f.coeff 0) h0
  simp [zVar] at this

/-- Weight `s₁ + ... + sᵣ` of a multiple polylogarithm index tuple. -/
def mplWeight (s : List ℕ+) : ℕ :=
  (s.map fun k : ℕ+ => (k : ℕ)).sum

/-- Weight induction: any single `mpl s` embeds into a differential extension `K' ≥ K`
preserving algebraic closure of `ratFuncSubfield`. -/
lemma exists_diff_ext_mpl :
    ∀ (w : ℕ) (s : List ℕ+), mplWeight s ≤ w →
    ∀ (K : Subfield L),
      IsDiffSubfield K →
      ratFuncSubfield ≤ K →
      (∀ x ∈ K, IsAlgebraic ratFuncSubfield x → x ∈ ratFuncSubfield) →
      ∃ K' : Subfield L,
        K ≤ K' ∧ IsDiffSubfield K' ∧ mpl s ∈ K' ∧
        (∀ x ∈ K', IsAlgebraic ratFuncSubfield x → x ∈ ratFuncSubfield) := by
  intro w
  induction w with
  | zero =>
    intro s hw K hK hrat hclosed
    cases s with
    | nil =>
      refine ⟨K, le_rfl, hK, ?_, hclosed⟩
      rw [mpl_nil]
      exact K.one_mem
    | cons a ss =>
      exfalso
      have ha : 1 ≤ (a : ℕ) := a.2
      simp only [mplWeight, List.map_cons, List.sum_cons] at hw
      omega
  | succ w ih =>
    intro s hw K hK hrat hclosed
    cases s with
    | nil =>
      refine ⟨K, le_rfl, hK, ?_, hclosed⟩
      rw [mpl_nil]
      exact K.one_mem
    | cons a ss =>
      by_cases ha1 : (a : ℕ) = 1
      · have ha_eq : a = 1 := Subtype.ext ha1
        subst ha_eq
        have hw_ss : mplWeight ss ≤ w := by
          simp only [mplWeight, List.map_cons, List.sum_cons, PNat.val_ofNat] at hw ⊢
          omega
        obtain ⟨K₁, hK_le, hK₁_diff, hss_mem, hK₁_closed⟩ := ih ss hw_ss K hK hrat hclosed
        have hD_mem : D (mpl (1 :: ss)) ∈ K₁ := by
          have heq : D (mpl (1 :: ss)) = (1 - zVar)⁻¹ * mpl ss := by
            rw [← one_sub_zVar_mul_D_mpl_one_cons ss, ← mul_assoc,
              inv_mul_cancel₀ one_sub_zVar_ne_zero, one_mul]
          rw [heq]
          have h1z : 1 - zVar ∈ K₁ :=
            hK_le (hrat (ratFuncSubfield.sub_mem ratFuncSubfield.one_mem zVar_mem_ratFuncSubfield))
          exact K₁.mul_mem (K₁.inv_mem h1z) hss_mem
        let K' := K₁ ⊔ Subfield.closure {mpl (1 :: ss)}
        have hmem' : mpl (1 :: ss) ∈ K' :=
          (@le_sup_right (Subfield L) _ K₁ _) (Subfield.subset_closure (Set.mem_singleton _))
        refine ⟨K', hK_le.trans le_sup_left, isDiffSubfield_sup_closure hK₁_diff hD_mem,
          hmem', ?_⟩
        intro x hx halg
        have hC₁ : ∀ c : ℂ, HahnSeries.C c ∈ K₁ := fun c => hK_le (hrat (C_mem_ratFuncSubfield c))
        have halg₁ : IsAlgebraic K₁ x := isAlgebraic_of_le (hrat.trans hK_le) halg
        have hx₁ : x ∈ K₁ := mem_of_isAlgebraic_sup_closure hK₁_diff hC₁ hD_mem hx halg₁
        exact hK₁_closed x hx₁ halg
      · have ha_pos : 0 < (a : ℕ) := a.2
        have ha_ge2 : 2 ≤ (a : ℕ) := by omega
        let m := (a : ℕ) - 2
        have ha_val : (a : ℕ) = m + 2 := by dsimp [m]; omega
        have ha_eq : a = (⟨m + 2, Nat.succ_pos _⟩ : ℕ+) := Subtype.ext ha_val
        rw [ha_eq] at hw ⊢
        let a' : ℕ+ := ⟨m + 1, Nat.succ_pos _⟩
        have hw_pred : mplWeight (a' :: ss) ≤ w := by
          have hw' : (m + 2) + mplWeight ss ≤ w + 1 := hw
          change (m + 1) + mplWeight ss ≤ w
          omega
        obtain ⟨K₁, hK_le, hK₁_diff, hpred_mem, hK₁_closed⟩ :=
          ih (a' :: ss) hw_pred K hK hrat hclosed
        have hD_mem : D (mpl ((⟨m + 2, Nat.succ_pos _⟩ : ℕ+) :: ss)) ∈ K₁ := by
          have heq : D (mpl ((⟨m + 2, Nat.succ_pos _⟩ : ℕ+) :: ss)) = zVar⁻¹ * mpl (a' :: ss) := by
            rw [← zVar_mul_D_mpl_succ_succ_cons m ss, ← mul_assoc,
              inv_mul_cancel₀ zVar_ne_zero, one_mul]
          rw [heq]
          exact K₁.mul_mem (K₁.inv_mem (hK_le (hrat zVar_mem_ratFuncSubfield))) hpred_mem
        let K' := K₁ ⊔ Subfield.closure {mpl ((⟨m + 2, Nat.succ_pos _⟩ : ℕ+) :: ss)}
        have hmem' : mpl ((⟨m + 2, Nat.succ_pos _⟩ : ℕ+) :: ss) ∈ K' :=
          (@le_sup_right (Subfield L) _ K₁ _) (Subfield.subset_closure (Set.mem_singleton _))
        refine ⟨K', hK_le.trans le_sup_left, isDiffSubfield_sup_closure hK₁_diff hD_mem,
          hmem', ?_⟩
        intro x hx halg
        have hC₁ : ∀ c : ℂ, HahnSeries.C c ∈ K₁ := fun c => hK_le (hrat (C_mem_ratFuncSubfield c))
        have halg₁ : IsAlgebraic K₁ x := isAlgebraic_of_le (hrat.trans hK_le) halg
        have hx₁ : x ∈ K₁ := mem_of_isAlgebraic_sup_closure hK₁_diff hC₁ hD_mem hx halg₁
        exact hK₁_closed x hx₁ halg

/-- Any finite tuple of multiple polylogarithms embeds into a differential subfield `K ≥ ℂ(z)`
in which `ℂ(z)` is algebraically closed. -/
lemma exists_diff_ext_fin :
    ∀ (n : ℕ) (s : Fin n → List ℕ+),
      ∃ K : Subfield L,
        mplExtension s ≤ K ∧
        IsDiffSubfield K ∧
        (∀ x ∈ K, IsAlgebraic ratFuncSubfield x → x ∈ ratFuncSubfield) := by
  intro n
  induction n with
  | zero =>
    intro s
    refine ⟨ratFuncSubfield, ?_, isDiffSubfield_ratFuncSubfield, fun _ hx _ => hx⟩
    refine sup_le le_rfl (Subfield.closure_le.mpr ?_)
    rintro _ ⟨i, _⟩
    exact Fin.elim0 i
  | succ n ih =>
    intro s
    obtain ⟨K, hK_ext, hK_diff, hK_closed⟩ := ih (fun i : Fin n => s i.castSucc)
    have hrat_le : ratFuncSubfield ≤ K := le_sup_left.trans hK_ext
    obtain ⟨K', hK_le, hK'_diff, hlast_mem, hK'_closed⟩ :=
      exists_diff_ext_mpl (mplWeight (s (Fin.last n))) (s (Fin.last n)) le_rfl
        K hK_diff hrat_le hK_closed
    refine ⟨K', ?_, hK'_diff, hK'_closed⟩
    refine sup_le (hrat_le.trans hK_le) (Subfield.closure_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases hlast_mem (fun j => ?_) i
    have hj_mem : mpl (s j.castSucc) ∈ mplExtension (fun k : Fin n => s k.castSucc) :=
      (@le_sup_right (Subfield L) _ ratFuncSubfield _) (Subfield.subset_closure ⟨j, rfl⟩)
    exact hK_le (hK_ext hj_mem)

end

end OMA.P_mo_510731

open OMA.S_mo_510731 OMA.P_mo_510731 in
theorem OMA.solution : type_of% @OMA.S_mo_510731.main := by
  intro n s x hx halg
  obtain ⟨K, hle, _, hclosed⟩ := exists_diff_ext_fin n s
  exact hclosed x (hle hx) halg

