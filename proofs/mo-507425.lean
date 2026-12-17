import OMAStatements.S_mo_507425
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Proof for `mo-507425`: Integrality of Power Series Coefficients of Modular Parametrizations
-/

namespace OMA.P_mo_507425

open OMA.S_mo_507425

/-! ## Section 1: Coefficient helpers & Universal Formal Weierstrass Series `U` -/

private lemma coeff_mul_eq_sum_fin {R : Type*} [CommRing R] (f g : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (f * g) =
      ∑ i : Fin (k + 1), PowerSeries.coeff i.1 f * PowerSeries.coeff (k - i.1) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) k,
    Fin.sum_univ_eq_sum_range (fun i => PowerSeries.coeff i f * PowerSeries.coeff (k - i) g) (k + 1)]

private lemma coeff_X_pow_mul_eq {R : Type*} [CommRing R] (k n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) =
      if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  by_cases h : k ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [if_pos h, Nat.add_sub_cancel_left]
    rw [add_comm, PowerSeries.coeff_X_pow_mul]
  · rw [if_neg h, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]

private lemma coeff_C_mul_X_pow_mul {R : Type*} [CommRing R] (c : R) (k n : ℕ)
    (f : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k * f) =
      if k ≤ n then c * PowerSeries.coeff (n - k) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq]
  split_ifs <;> simp

private lemma coeff_C_mul_X_mul {R : Type*} [CommRing R] (c : R) (n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X * f) =
      if 1 ≤ n then c * PowerSeries.coeff (n - 1) f else 0 := by
  simpa [pow_one] using coeff_C_mul_X_pow_mul c 1 n f

private def uCoeff (a₁ a₂ a₃ a₄ a₆ : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    a₁ * uCoeff a₁ a₂ a₃ a₄ a₆ n +
    (if 1 ≤ n then a₂ * uCoeff a₁ a₂ a₃ a₄ a₆ (n - 1) else 0) +
    (if 2 ≤ n then
      a₃ * ∑ i : Fin (n - 2 + 1),
        uCoeff a₁ a₂ a₃ a₄ a₆ i.1 * uCoeff a₁ a₂ a₃ a₄ a₆ (n - 2 - i.1)
    else 0) +
    (if 3 ≤ n then
      a₄ * ∑ i : Fin (n - 3 + 1),
        uCoeff a₁ a₂ a₃ a₄ a₆ i.1 * uCoeff a₁ a₂ a₃ a₄ a₆ (n - 3 - i.1)
    else 0) +
    (if 5 ≤ n then
      a₆ * ∑ i : Fin (n - 5 + 1),
        (∑ j : Fin (i.1 + 1),
          uCoeff a₁ a₂ a₃ a₄ a₆ j.1 * uCoeff a₁ a₂ a₃ a₄ a₆ (i.1 - j.1)) *
        uCoeff a₁ a₂ a₃ a₄ a₆ (n - 5 - i.1)
    else 0)

private noncomputable def univU (a₁ a₂ a₃ a₄ a₆ : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (uCoeff a₁ a₂ a₃ a₄ a₆)

private lemma univU_constantCoeff (a₁ a₂ a₃ a₄ a₆ : ℤ) :
    PowerSeries.constantCoeff (univU a₁ a₂ a₃ a₄ a₆) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, univU, PowerSeries.coeff_mk, uCoeff]

private lemma univU_eq (a₁ a₂ a₃ a₄ a₆ : ℤ) :
    univU a₁ a₂ a₃ a₄ a₆ =
      1 + PowerSeries.C a₁ * PowerSeries.X * univU a₁ a₂ a₃ a₄ a₆ +
      PowerSeries.C a₂ * PowerSeries.X ^ 2 * univU a₁ a₂ a₃ a₄ a₆ +
      PowerSeries.C a₃ * PowerSeries.X ^ 3 * univU a₁ a₂ a₃ a₄ a₆ ^ 2 +
      PowerSeries.C a₄ * PowerSeries.X ^ 4 * univU a₁ a₂ a₃ a₄ a₆ ^ 2 +
      PowerSeries.C a₆ * PowerSeries.X ^ 6 * univU a₁ a₂ a₃ a₄ a₆ ^ 3 := by
  set U := univU a₁ a₂ a₃ a₄ a₆
  ext n
  have hcoeff : ∀ k : ℕ, PowerSeries.coeff k U = uCoeff a₁ a₂ a₃ a₄ a₆ k := fun k => by
    simp [U, univU]
  cases n with
  | zero =>
    simp only [hcoeff, map_add, PowerSeries.coeff_one, ↓reduceIte,
      coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul]
    simp [uCoeff]
  | succ n =>
    rw [hcoeff (n + 1)]
    simp only [map_add, PowerSeries.coeff_one, show n + 1 ≠ 0 by omega, ↓reduceIte, zero_add,
      coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul]
    have h1 : 1 ≤ n + 1 := by omega
    have h1s : n + 1 - 1 = n := by omega
    have h2 : (2 ≤ n + 1) ↔ (1 ≤ n) := by omega
    have h2s : n + 1 - 2 = n - 1 := by omega
    have h3 : (3 ≤ n + 1) ↔ (2 ≤ n) := by omega
    have h3s : n + 1 - 3 = n - 2 := by omega
    have h4 : (4 ≤ n + 1) ↔ (3 ≤ n) := by omega
    have h4s : n + 1 - 4 = n - 3 := by omega
    have h6 : (6 ≤ n + 1) ↔ (5 ≤ n) := by omega
    have h6s : n + 1 - 6 = n - 5 := by omega
    have hsq : ∀ k : ℕ, PowerSeries.coeff k (U ^ 2) =
        ∑ i : Fin (k + 1), uCoeff a₁ a₂ a₃ a₄ a₆ i.1 * uCoeff a₁ a₂ a₃ a₄ a₆ (k - i.1) := fun k => by
      rw [sq, coeff_mul_eq_sum_fin]
      simp only [hcoeff]
    have hcube : ∀ k : ℕ, PowerSeries.coeff k (U ^ 3) =
        ∑ i : Fin (k + 1),
          (∑ j : Fin (i.1 + 1),
            uCoeff a₁ a₂ a₃ a₄ a₆ j.1 * uCoeff a₁ a₂ a₃ a₄ a₆ (i.1 - j.1)) *
          uCoeff a₁ a₂ a₃ a₄ a₆ (k - i.1) := fun k => by
      rw [pow_succ, coeff_mul_eq_sum_fin]
      simp only [hsq, hcoeff]
    simp only [h1, ↓reduceIte, h1s, h2, h2s, h3, h3s, h4, h4s, h6, h6s, hcoeff, hsq, hcube]
    rw [uCoeff]

private lemma zero_of_eq_mul_of_constantCoeff_zero {R : Type*} [CommRing R]
    (D z M : PowerSeries R) (hz : PowerSeries.constantCoeff z = 0) (h : D = z * (D * M)) :
    D = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [h, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    cases hp1 : p.1 with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hz, zero_mul]
    | succ k =>
      have hp2_lt : p.2 < n := by omega
      have hDM : PowerSeries.coeff p.2 (D * M) = 0 := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hq_sum : q.1 + q.2 = p.2 := Finset.mem_antidiagonal.mp hq
        rw [ih q.1 (by omega), zero_mul]
      rw [hDM, mul_zero]

private lemma weierstrass_U_unique {R : Type*} [CommRing R] (a₁ a₂ a₃ a₄ a₆ : R)
    (z : PowerSeries R) (hz : PowerSeries.constantCoeff z = 0)
    (U₁ U₂ : PowerSeries R)
    (hU₁ : U₁ = 1 + PowerSeries.C a₁ * z * U₁ + PowerSeries.C a₂ * z ^ 2 * U₁ +
      PowerSeries.C a₃ * z ^ 3 * U₁ ^ 2 + PowerSeries.C a₄ * z ^ 4 * U₁ ^ 2 +
      PowerSeries.C a₆ * z ^ 6 * U₁ ^ 3)
    (hU₂ : U₂ = 1 + PowerSeries.C a₁ * z * U₂ + PowerSeries.C a₂ * z ^ 2 * U₂ +
      PowerSeries.C a₃ * z ^ 3 * U₂ ^ 2 + PowerSeries.C a₄ * z ^ 4 * U₂ ^ 2 +
      PowerSeries.C a₆ * z ^ 6 * U₂ ^ 3) :
    U₁ = U₂ := by
  apply sub_eq_zero.mp
  let M : PowerSeries R :=
    PowerSeries.C a₁ + PowerSeries.C a₂ * z +
    PowerSeries.C a₃ * z ^ 2 * (U₁ + U₂) +
    PowerSeries.C a₄ * z ^ 3 * (U₁ + U₂) +
    PowerSeries.C a₆ * z ^ 5 * (U₁ ^ 2 + U₁ * U₂ + U₂ ^ 2)
  refine zero_of_eq_mul_of_constantCoeff_zero (U₁ - U₂) z M hz ?_
  have hsub : U₁ - U₂ =
      PowerSeries.C a₁ * z * (U₁ - U₂) +
      PowerSeries.C a₂ * z ^ 2 * (U₁ - U₂) +
      PowerSeries.C a₃ * z ^ 3 * (U₁ ^ 2 - U₂ ^ 2) +
      PowerSeries.C a₄ * z ^ 4 * (U₁ ^ 2 - U₂ ^ 2) +
      PowerSeries.C a₆ * z ^ 6 * (U₁ ^ 3 - U₂ ^ 3) := by
    calc U₁ - U₂
        = (1 + PowerSeries.C a₁ * z * U₁ + PowerSeries.C a₂ * z ^ 2 * U₁ +
            PowerSeries.C a₃ * z ^ 3 * U₁ ^ 2 + PowerSeries.C a₄ * z ^ 4 * U₁ ^ 2 +
            PowerSeries.C a₆ * z ^ 6 * U₁ ^ 3) -
          (1 + PowerSeries.C a₁ * z * U₂ + PowerSeries.C a₂ * z ^ 2 * U₂ +
            PowerSeries.C a₃ * z ^ 3 * U₂ ^ 2 + PowerSeries.C a₄ * z ^ 4 * U₂ ^ 2 +
            PowerSeries.C a₆ * z ^ 6 * U₂ ^ 3) := by rw [← hU₁, ← hU₂]
      _ = _ := by ring
  calc U₁ - U₂
      = PowerSeries.C a₁ * z * (U₁ - U₂) +
        PowerSeries.C a₂ * z ^ 2 * (U₁ - U₂) +
        PowerSeries.C a₃ * z ^ 3 * (U₁ ^ 2 - U₂ ^ 2) +
        PowerSeries.C a₄ * z ^ 4 * (U₁ ^ 2 - U₂ ^ 2) +
        PowerSeries.C a₆ * z ^ 6 * (U₁ ^ 3 - U₂ ^ 3) := hsub
    _ = z * ((U₁ - U₂) * M) := by dsimp only [M]; ring

private lemma derivative_X_eq_one {R : Type*} [CommRing R] :
    PowerSeries.derivative R (PowerSeries.X : PowerSeries R) = 1 := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_X, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n => simp

private lemma derivative_C_eq_zero {R : Type*} [CommRing R] (c : R) :
    PowerSeries.derivative R (PowerSeries.C c) = 0 := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C, map_zero]
  simp

private lemma part1_universal_weierstrass :
    ∀ a₁ a₂ a₃ a₄ a₆ : ℤ,
      ∃ U : PowerSeries ℤ,
        PowerSeries.constantCoeff U = 1 ∧
        U = 1 + PowerSeries.C a₁ * PowerSeries.X * U +
          PowerSeries.C a₂ * PowerSeries.X ^ 2 * U +
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * U ^ 2 +
          PowerSeries.C a₄ * PowerSeries.X ^ 4 * U ^ 2 +
          PowerSeries.C a₆ * PowerSeries.X ^ 6 * U ^ 3 ∧
        (∀ U' : PowerSeries ℤ,
          PowerSeries.constantCoeff U' = 1 →
          U' = 1 + PowerSeries.C a₁ * PowerSeries.X * U' +
            PowerSeries.C a₂ * PowerSeries.X ^ 2 * U' +
            PowerSeries.C a₃ * PowerSeries.X ^ 3 * U' ^ 2 +
            PowerSeries.C a₄ * PowerSeries.X ^ 4 * U' ^ 2 +
            PowerSeries.C a₆ * PowerSeries.X ^ 6 * U' ^ 3 →
          U' = U) ∧
        ∃ X Y Ω : PowerSeries ℤ,
          X * U = 1 ∧ Y = -X ∧ PowerSeries.constantCoeff Ω = 1 ∧
          WeierstrassRel a₁ a₂ a₃ a₄ a₆ X Y ∧
          PullbackDiffRel a₁ a₃ X Y Ω := by
  intro a₁ a₂ a₃ a₄ a₆
  let U := univU a₁ a₂ a₃ a₄ a₆
  have hU0 : PowerSeries.constantCoeff U = 1 := univU_constantCoeff a₁ a₂ a₃ a₄ a₆
  have hUeq : U = 1 + PowerSeries.C a₁ * PowerSeries.X * U +
      PowerSeries.C a₂ * PowerSeries.X ^ 2 * U +
      PowerSeries.C a₃ * PowerSeries.X ^ 3 * U ^ 2 +
      PowerSeries.C a₄ * PowerSeries.X ^ 4 * U ^ 2 +
      PowerSeries.C a₆ * PowerSeries.X ^ 6 * U ^ 3 := univU_eq a₁ a₂ a₃ a₄ a₆
  refine ⟨U, hU0, hUeq, ?_, ?_⟩
  · intro U' _ hU'
    exact weierstrass_U_unique a₁ a₂ a₃ a₄ a₆ PowerSeries.X (by simp) U' U hU' hUeq
  · let X_u := PowerSeries.invOfUnit U 1
    have hXU : X_u * U = 1 := PowerSeries.invOfUnit_mul U 1 (by simpa using hU0)
    let Y_u := -X_u
    let D : PowerSeries ℤ :=
      1 - PowerSeries.C a₁ * PowerSeries.X - PowerSeries.C a₂ * PowerSeries.X ^ 2 -
      2 * PowerSeries.C a₃ * PowerSeries.X ^ 3 * U -
      2 * PowerSeries.C a₄ * PowerSeries.X ^ 4 * U -
      3 * PowerSeries.C a₆ * PowerSeries.X ^ 6 * U ^ 2
    have hD0 : PowerSeries.constantCoeff D = 1 := by
      simp [D]
    let Ω := PowerSeries.invOfUnit D 1
    have hΩD : Ω * D = 1 := PowerSeries.invOfUnit_mul D 1 (by simpa using hD0)
    have hΩ0 : PowerSeries.constantCoeff Ω = 1 := by
      simp [Ω]
    have hW : WeierstrassRel a₁ a₂ a₃ a₄ a₆ X_u Y_u := by
      unfold WeierstrassRel
      have hmul : X_u ^ 3 * U = X_u ^ 3 * (1 + PowerSeries.C a₁ * PowerSeries.X * U +
          PowerSeries.C a₂ * PowerSeries.X ^ 2 * U +
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * U ^ 2 +
          PowerSeries.C a₄ * PowerSeries.X ^ 4 * U ^ 2 +
          PowerSeries.C a₆ * PowerSeries.X ^ 6 * U ^ 3) := congrArg (X_u ^ 3 * ·) hUeq
      have hXU2 : X_u ^ 2 * U ^ 2 = 1 := by
        calc X_u ^ 2 * U ^ 2 = (X_u * U) ^ 2 := by ring
          _ = 1 := by rw [hXU]; ring
      have hXU3 : X_u ^ 3 * U ^ 3 = 1 := by
        calc X_u ^ 3 * U ^ 3 = (X_u * U) ^ 3 := by ring
          _ = 1 := by rw [hXU]; ring
      have h1 : X_u ^ 3 * U = X_u ^ 2 := by
        calc X_u ^ 3 * U = X_u ^ 2 * (X_u * U) := by ring
          _ = X_u ^ 2 := by rw [hXU, mul_one]
      have h2 : X_u ^ 3 * U ^ 2 = X_u := by
        calc X_u ^ 3 * U ^ 2 = X_u * (X_u ^ 2 * U ^ 2) := by ring
          _ = X_u := by rw [hXU2, mul_one]
      have hexp : X_u ^ 2 = X_u ^ 3 + PowerSeries.C a₁ * PowerSeries.X * X_u ^ 2 +
          PowerSeries.C a₂ * PowerSeries.X ^ 2 * X_u ^ 2 +
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * X_u +
          PowerSeries.C a₄ * PowerSeries.X ^ 4 * X_u +
          PowerSeries.C a₆ * PowerSeries.X ^ 6 := by
        calc X_u ^ 2 = X_u ^ 3 * U := h1.symm
          _ = X_u ^ 3 * (1 + PowerSeries.C a₁ * PowerSeries.X * U +
              PowerSeries.C a₂ * PowerSeries.X ^ 2 * U +
              PowerSeries.C a₃ * PowerSeries.X ^ 3 * U ^ 2 +
              PowerSeries.C a₄ * PowerSeries.X ^ 4 * U ^ 2 +
              PowerSeries.C a₆ * PowerSeries.X ^ 6 * U ^ 3) := hmul
          _ = X_u ^ 3 + PowerSeries.C a₁ * PowerSeries.X * (X_u ^ 3 * U) +
              PowerSeries.C a₂ * PowerSeries.X ^ 2 * (X_u ^ 3 * U) +
              PowerSeries.C a₃ * PowerSeries.X ^ 3 * (X_u ^ 3 * U ^ 2) +
              PowerSeries.C a₄ * PowerSeries.X ^ 4 * (X_u ^ 3 * U ^ 2) +
              PowerSeries.C a₆ * PowerSeries.X ^ 6 * (X_u ^ 3 * U ^ 3) := by ring
          _ = _ := by rw [h1, h2, hXU3, mul_one]
      dsimp only [Y_u]
      calc (-X_u) ^ 2 + PowerSeries.C a₁ * PowerSeries.X * X_u * (-X_u) +
            PowerSeries.C a₃ * PowerSeries.X ^ 3 * (-X_u)
          = X_u ^ 2 + (-PowerSeries.C a₁ * PowerSeries.X * X_u ^ 2 -
            PowerSeries.C a₃ * PowerSeries.X ^ 3 * X_u) := by ring
        _ = (X_u ^ 3 + PowerSeries.C a₁ * PowerSeries.X * X_u ^ 2 +
            PowerSeries.C a₂ * PowerSeries.X ^ 2 * X_u ^ 2 +
            PowerSeries.C a₃ * PowerSeries.X ^ 3 * X_u +
            PowerSeries.C a₄ * PowerSeries.X ^ 4 * X_u +
            PowerSeries.C a₆ * PowerSeries.X ^ 6) +
            (-PowerSeries.C a₁ * PowerSeries.X * X_u ^ 2 -
            PowerSeries.C a₃ * PowerSeries.X ^ 3 * X_u) := congrArg (· + _) hexp
        _ = _ := by ring
    have hDiff : PullbackDiffRel a₁ a₃ X_u Y_u Ω := by
      unfold PullbackDiffRel
      set d := PowerSeries.derivative ℤ
      have hdU : d U =
          PowerSeries.C a₁ * U + PowerSeries.C a₁ * PowerSeries.X * d U +
          2 * PowerSeries.C a₂ * PowerSeries.X * U + PowerSeries.C a₂ * PowerSeries.X ^ 2 * d U +
          3 * PowerSeries.C a₃ * PowerSeries.X ^ 2 * U ^ 2 +
            2 * PowerSeries.C a₃ * PowerSeries.X ^ 3 * U * d U +
          4 * PowerSeries.C a₄ * PowerSeries.X ^ 3 * U ^ 2 +
            2 * PowerSeries.C a₄ * PowerSeries.X ^ 4 * U * d U +
          6 * PowerSeries.C a₆ * PowerSeries.X ^ 5 * U ^ 3 +
            3 * PowerSeries.C a₆ * PowerSeries.X ^ 6 * U ^ 2 * d U := by
        have h := congrArg d hUeq
        simp only [d, map_add, PowerSeries.derivative_one, Derivation.leibniz,
          PowerSeries.derivative_pow, derivative_X_eq_one, derivative_C_eq_zero,
          smul_eq_mul, Nat.cast_ofNat, mul_one, mul_zero, add_zero, zero_add] at h
        exact h.trans (by ring)
      have hD_key : D * (2 * U + PowerSeries.X * d U) =
          2 * U - PowerSeries.C a₁ * PowerSeries.X * U - PowerSeries.C a₃ * PowerSeries.X ^ 3 * U ^ 2 := by
        have hDdU : D * d U =
            PowerSeries.C a₁ * U + 2 * PowerSeries.C a₂ * PowerSeries.X * U +
            3 * PowerSeries.C a₃ * PowerSeries.X ^ 2 * U ^ 2 +
            4 * PowerSeries.C a₄ * PowerSeries.X ^ 3 * U ^ 2 +
            6 * PowerSeries.C a₆ * PowerSeries.X ^ 5 * U ^ 3 := by
          calc D * d U
              = d U - (PowerSeries.C a₁ * PowerSeries.X * d U +
                  PowerSeries.C a₂ * PowerSeries.X ^ 2 * d U +
                  2 * PowerSeries.C a₃ * PowerSeries.X ^ 3 * U * d U +
                  2 * PowerSeries.C a₄ * PowerSeries.X ^ 4 * U * d U +
                  3 * PowerSeries.C a₆ * PowerSeries.X ^ 6 * U ^ 2 * d U) := by
                    dsimp only [D]; ring
            _ = (PowerSeries.C a₁ * U + PowerSeries.C a₁ * PowerSeries.X * d U +
                  2 * PowerSeries.C a₂ * PowerSeries.X * U + PowerSeries.C a₂ * PowerSeries.X ^ 2 * d U +
                  3 * PowerSeries.C a₃ * PowerSeries.X ^ 2 * U ^ 2 +
                    2 * PowerSeries.C a₃ * PowerSeries.X ^ 3 * U * d U +
                  4 * PowerSeries.C a₄ * PowerSeries.X ^ 3 * U ^ 2 +
                    2 * PowerSeries.C a₄ * PowerSeries.X ^ 4 * U * d U +
                  6 * PowerSeries.C a₆ * PowerSeries.X ^ 5 * U ^ 3 +
                    3 * PowerSeries.C a₆ * PowerSeries.X ^ 6 * U ^ 2 * d U) -
                (PowerSeries.C a₁ * PowerSeries.X * d U +
                  PowerSeries.C a₂ * PowerSeries.X ^ 2 * d U +
                  2 * PowerSeries.C a₃ * PowerSeries.X ^ 3 * U * d U +
                  2 * PowerSeries.C a₄ * PowerSeries.X ^ 4 * U * d U +
                  3 * PowerSeries.C a₆ * PowerSeries.X ^ 6 * U ^ 2 * d U) := congrArg (· - _) hdU
            _ = _ := by ring
        calc D * (2 * U + PowerSeries.X * d U)
            = D * (2 * U) + PowerSeries.X * (D * d U) := by ring
          _ = _ := by rw [hDdU]; dsimp only [D]; ring
      have hdXU : d X_u * U + X_u * d U = 0 := by
        have h := congrArg d hXU
        simp only [d, Derivation.leibniz, PowerSeries.derivative_one, smul_eq_mul] at h
        rw [← h]
        ring
      have hmul_id : U ^ 2 * (D * (PowerSeries.X * d X_u - 2 * X_u)) =
          U ^ 2 * (2 * Y_u + PowerSeries.C a₁ * PowerSeries.X * X_u + PowerSeries.C a₃ * PowerSeries.X ^ 3) := by
        have hU_rel : U ^ 2 * (PowerSeries.X * d X_u - 2 * X_u) = -(2 * U + PowerSeries.X * d U) := by
          have hdXU' : d X_u * U = -(X_u * d U) := eq_neg_of_add_eq_zero_left hdXU
          calc U ^ 2 * (PowerSeries.X * d X_u - 2 * X_u)
              = U * PowerSeries.X * (d X_u * U) - 2 * U * (X_u * U) := by ring
            _ = U * PowerSeries.X * (-(X_u * d U)) - 2 * U * 1 := by rw [hdXU', hXU]
            _ = -(PowerSeries.X * ((X_u * U) * d U) + 2 * U) := by ring
            _ = -(2 * U + PowerSeries.X * d U) := by rw [hXU]; ring
        have hY_rel : U ^ 2 * (2 * Y_u + PowerSeries.C a₁ * PowerSeries.X * X_u +
            PowerSeries.C a₃ * PowerSeries.X ^ 3) =
            -(2 * U - PowerSeries.C a₁ * PowerSeries.X * U - PowerSeries.C a₃ * PowerSeries.X ^ 3 * U ^ 2) := by
          dsimp only [Y_u]
          calc U ^ 2 * (2 * -X_u + PowerSeries.C a₁ * PowerSeries.X * X_u +
                PowerSeries.C a₃ * PowerSeries.X ^ 3)
              = (-2 * U + PowerSeries.C a₁ * PowerSeries.X * U) * (X_u * U) +
                PowerSeries.C a₃ * PowerSeries.X ^ 3 * U ^ 2 := by ring
            _ = _ := by rw [hXU]; ring
        calc U ^ 2 * (D * (PowerSeries.X * d X_u - 2 * X_u))
            = D * (U ^ 2 * (PowerSeries.X * d X_u - 2 * X_u)) := by ring
          _ = -(D * (2 * U + PowerSeries.X * d U)) := by rw [hU_rel]; ring
          _ = -(2 * U - PowerSeries.C a₁ * PowerSeries.X * U -
                PowerSeries.C a₃ * PowerSeries.X ^ 3 * U ^ 2) := by rw [hD_key]
          _ = _ := hY_rel.symm
      have hD_cancel : D * (PowerSeries.X * d X_u - 2 * X_u) =
          2 * Y_u + PowerSeries.C a₁ * PowerSeries.X * X_u + PowerSeries.C a₃ * PowerSeries.X ^ 3 := by
        have hXU2 : X_u ^ 2 * U ^ 2 = 1 := by
          calc X_u ^ 2 * U ^ 2 = (X_u * U) ^ 2 := by ring
            _ = 1 := by rw [hXU]; ring
        calc D * (PowerSeries.X * d X_u - 2 * X_u)
            = (X_u ^ 2 * U ^ 2) * (D * (PowerSeries.X * d X_u - 2 * X_u)) := by rw [hXU2, one_mul]
          _ = X_u ^ 2 * (U ^ 2 * (D * (PowerSeries.X * d X_u - 2 * X_u))) := by ring
          _ = X_u ^ 2 * (U ^ 2 * (2 * Y_u + PowerSeries.C a₁ * PowerSeries.X * X_u +
                PowerSeries.C a₃ * PowerSeries.X ^ 3)) := by rw [hmul_id]
          _ = (X_u ^ 2 * U ^ 2) * (2 * Y_u + PowerSeries.C a₁ * PowerSeries.X * X_u +
                PowerSeries.C a₃ * PowerSeries.X ^ 3) := by ring
          _ = _ := by rw [hXU2, one_mul]
      calc PowerSeries.X * d X_u - 2 * X_u
          = (Ω * D) * (PowerSeries.X * d X_u - 2 * X_u) := by rw [hΩD, one_mul]
        _ = Ω * (D * (PowerSeries.X * d X_u - 2 * X_u)) := by ring
        _ = _ := by rw [hD_cancel]
    exact ⟨X_u, Y_u, Ω, hXU, rfl, hΩ0, hW, hDiff⟩

/-! ## Section 2: Part 2 — Sufficiency via formal composition with `z(q) = q Z(q)` -/

private lemma part2_sufficiency :
    ∀ (a₁ a₂ a₃ a₄ a₆ : ℤ) (Z : PowerSeries ℤ),
      (PowerSeries.constantCoeff Z = 1 ∨ PowerSeries.constantCoeff Z = -1) →
      ∃ X Y F : PowerSeries ℤ,
        PowerSeries.constantCoeff X = 1 ∧
        PowerSeries.constantCoeff Y = -(PowerSeries.constantCoeff Z) ∧
        PowerSeries.constantCoeff F = PowerSeries.constantCoeff Z ∧
        WeierstrassRel a₁ a₂ a₃ a₄ a₆ X Y ∧
        PullbackDiffRel a₁ a₃ X Y F ∧
        Z * Y = -X := by
  intro a₁ a₂ a₃ a₄ a₆ Z hZ
  rcases part1_universal_weierstrass a₁ a₂ a₃ a₄ a₆ with
    ⟨U, hU0, _, _, X_u, Y_u, Ω, hXU, hYu, hΩ0, hWu, hDiffu⟩
  have hXu0 : PowerSeries.constantCoeff X_u = 1 := by
    have h := congrArg PowerSeries.constantCoeff hXU
    simp only [map_mul, map_one, hU0, mul_one] at h
    exact h
  have hYu0 : PowerSeries.constantCoeff Y_u = -1 := by
    rw [hYu, map_neg, hXu0]
  let u : ℤˣ := if PowerSeries.constantCoeff Z = 1 then 1 else -1
  have hu : PowerSeries.constantCoeff Z = (u : ℤ) := by
    rcases hZ with h | h <;> simp [u, h]
  have hu_sq : ((u⁻¹ : ℤˣ) : ℤ) ^ 2 = 1 := by
    rcases hZ with h | h <;> simp [u, h]
  have hu_cube : ((u⁻¹ : ℤˣ) : ℤ) ^ 3 = (u : ℤ) := by
    rcases hZ with h | h <;> simp [u, h]
  let Zinv := PowerSeries.invOfUnit Z u
  have hZZinv : Z * Zinv = 1 := PowerSeries.mul_invOfUnit Z u hu
  have hZinv0 : PowerSeries.constantCoeff Zinv = ((u⁻¹ : ℤˣ) : ℤ) :=
    PowerSeries.constantCoeff_invOfUnit Z u
  let z : PowerSeries ℤ := PowerSeries.X * Z
  have hz0 : PowerSeries.constantCoeff z = 0 := by simp [z]
  have hz : PowerSeries.HasSubst z := PowerSeries.HasSubst.of_constantCoeff_zero' hz0
  let s : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := PowerSeries.substAlgHom hz
  have hs_eq : ∀ f : PowerSeries ℤ, s f = PowerSeries.subst z f := fun f =>
    congrFun (PowerSeries.coe_substAlgHom hz) f
  have hs_C : ∀ c : ℤ, s (PowerSeries.C c) = PowerSeries.C c := fun c =>
    AlgHom.commutes s c
  have hs_X : s PowerSeries.X = z := PowerSeries.substAlgHom_X hz
  have hs_const : ∀ f : PowerSeries ℤ, PowerSeries.constantCoeff (s f) = PowerSeries.constantCoeff f :=
    fun f => by
      let g := f - PowerSeries.C (PowerSeries.constantCoeff f)
      have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
      have hfg : f = PowerSeries.C (PowerSeries.constantCoeff f) + g := by simp [g]
      have hsg0 : PowerSeries.constantCoeff (s g) = 0 := by
        rw [hs_eq]
        exact PowerSeries.constantCoeff_subst_eq_zero hz0 g hg0
      conv_lhs => rw [hfg]
      rw [map_add, hs_C, map_add, PowerSeries.constantCoeff_C, hsg0, add_zero]
  let Xq := Zinv ^ 2 * s X_u
  let Yq := Zinv ^ 3 * s Y_u
  let Fq := s Ω * (Z + PowerSeries.X * PowerSeries.derivative ℤ Z)
  have hXq0 : PowerSeries.constantCoeff Xq = 1 := by
    simp only [Xq, map_mul, map_pow, hZinv0, hs_const, hXu0, hu_sq, mul_one]
  have hYq0 : PowerSeries.constantCoeff Yq = -(PowerSeries.constantCoeff Z) := by
    simp only [Yq, map_mul, map_pow, hZinv0, hs_const, hYu0, hu_cube, hu, mul_neg, mul_one]
  have hFq0 : PowerSeries.constantCoeff Fq = PowerSeries.constantCoeff Z := by
    simp only [Fq, map_mul, map_add, hs_const, hΩ0, one_mul, PowerSeries.constantCoeff_X,
      zero_mul, add_zero]
  have hZY : Z * Yq = -Xq := by
    dsimp only [Xq, Yq]
    rw [hYu, map_neg]
    calc Z * (Zinv ^ 3 * -s X_u) = -(Z * Zinv) * (Zinv ^ 2 * s X_u) := by ring
      _ = -(Zinv ^ 2 * s X_u) := by rw [hZZinv, neg_one_mul]
  have hWq : WeierstrassRel a₁ a₂ a₃ a₄ a₆ Xq Yq := by
    unfold WeierstrassRel at hWu ⊢
    have hsW := congrArg s hWu
    simp only [map_add, map_mul, map_pow, hs_C, hs_X] at hsW
    have hmul := congrArg (Zinv ^ 6 * ·) hsW
    dsimp only [Xq, Yq, z] at hmul ⊢
    have hZZ2 : Z ^ 2 * Zinv ^ 2 = 1 := by
      calc Z ^ 2 * Zinv ^ 2 = (Z * Zinv) ^ 2 := by ring
        _ = 1 := by rw [hZZinv]; ring
    have hZZ3 : Z ^ 3 * Zinv ^ 3 = 1 := by
      calc Z ^ 3 * Zinv ^ 3 = (Z * Zinv) ^ 3 := by ring
        _ = 1 := by rw [hZZinv]; ring
    have hZZ4 : Z ^ 4 * Zinv ^ 4 = 1 := by
      calc Z ^ 4 * Zinv ^ 4 = (Z * Zinv) ^ 4 := by ring
        _ = 1 := by rw [hZZinv]; ring
    have hZZ6 : Z ^ 6 * Zinv ^ 6 = 1 := by
      calc Z ^ 6 * Zinv ^ 6 = (Z * Zinv) ^ 6 := by ring
        _ = 1 := by rw [hZZinv]; ring
    calc (Zinv ^ 3 * s Y_u) ^ 2 +
          PowerSeries.C a₁ * PowerSeries.X * (Zinv ^ 2 * s X_u) * (Zinv ^ 3 * s Y_u) +
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * (Zinv ^ 3 * s Y_u)
        = Zinv ^ 6 * (s Y_u) ^ 2 +
          PowerSeries.C a₁ * PowerSeries.X * Zinv ^ 5 * s X_u * s Y_u * 1 +
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * Zinv ^ 3 * s Y_u * 1 := by ring
      _ = Zinv ^ 6 * (s Y_u) ^ 2 +
          PowerSeries.C a₁ * PowerSeries.X * Zinv ^ 5 * s X_u * s Y_u * (Z * Zinv) +
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * Zinv ^ 3 * s Y_u * (Z ^ 3 * Zinv ^ 3) := by
            rw [hZZinv, hZZ3]
      _ = Zinv ^ 6 * ((s Y_u) ^ 2 + PowerSeries.C a₁ * (PowerSeries.X * Z) * s X_u * s Y_u +
          PowerSeries.C a₃ * (PowerSeries.X * Z) ^ 3 * s Y_u) := by ring
      _ = Zinv ^ 6 * ((s X_u) ^ 3 + PowerSeries.C a₂ * (PowerSeries.X * Z) ^ 2 * (s X_u) ^ 2 +
          PowerSeries.C a₄ * (PowerSeries.X * Z) ^ 4 * s X_u +
          PowerSeries.C a₆ * (PowerSeries.X * Z) ^ 6) := hmul
      _ = (Zinv ^ 2 * s X_u) ^ 3 +
          PowerSeries.C a₂ * PowerSeries.X ^ 2 * (Zinv ^ 2 * s X_u) ^ 2 * (Z ^ 2 * Zinv ^ 2) +
          PowerSeries.C a₄ * PowerSeries.X ^ 4 * (Zinv ^ 2 * s X_u) * (Z ^ 4 * Zinv ^ 4) +
          PowerSeries.C a₆ * PowerSeries.X ^ 6 * (Z ^ 6 * Zinv ^ 6) := by ring
      _ = _ := by rw [hZZ2, hZZ4, hZZ6]; ring
  have hDiffq : PullbackDiffRel a₁ a₃ Xq Yq Fq := by
    unfold PullbackDiffRel at hDiffu ⊢
    set d := PowerSeries.derivative ℤ
    have hsD := congrArg s hDiffu
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hs_C, hs_X] at hsD
    have hdZinv : d Z * Zinv + Z * d Zinv = 0 := by
      have h := congrArg d hZZinv
      simp only [d, Derivation.leibniz, PowerSeries.derivative_one, smul_eq_mul] at h
      rw [← h]
      ring
    have hdZinv_eq : d Zinv = -(Zinv ^ 2 * d Z) := by
      have hZd : Z * d Zinv = -(d Z * Zinv) := eq_neg_of_add_eq_zero_right hdZinv
      calc d Zinv = (Z * Zinv) * d Zinv := by rw [hZZinv, one_mul]
        _ = Zinv * (Z * d Zinv) := by ring
        _ = Zinv * (-(d Z * Zinv)) := by rw [hZd]
        _ = -(Zinv ^ 2 * d Z) := by ring
    have hdz : d z = Z + PowerSeries.X * d Z := by
      simp only [d, z, Derivation.leibniz, derivative_X_eq_one, smul_eq_mul, mul_one, add_comm]
    have hdsXu : d (s X_u) = s (d X_u) * d z := by
      rw [hs_eq, hs_eq]
      dsimp only [d]
      rw [PowerSeries.derivative_subst hz, mul_comm]
    have hdXq : d Xq = 2 * Zinv * d Zinv * s X_u + Zinv ^ 2 * d (s X_u) := by
      simp only [d, Xq, Derivation.leibniz, PowerSeries.derivative_pow, smul_eq_mul]
      ring
    have hLHS : PowerSeries.X * d Xq - 2 * Xq =
        Zinv ^ 3 * (Z + PowerSeries.X * d Z) * (z * s (d X_u) - 2 * s X_u) := by
      rw [hdXq, hdZinv_eq, hdsXu, hdz]
      dsimp only [Xq, z]
      calc PowerSeries.X * (2 * Zinv * -(Zinv ^ 2 * d Z) * s X_u +
            Zinv ^ 2 * (s (d X_u) * (Z + PowerSeries.X * d Z))) - 2 * (Zinv ^ 2 * s X_u)
          = PowerSeries.X * (2 * Zinv * -(Zinv ^ 2 * d Z) * s X_u) +
            PowerSeries.X * Zinv ^ 2 * (s (d X_u) * (Z + PowerSeries.X * d Z)) * (Z * Zinv) -
            2 * (Zinv ^ 2 * s X_u) * (Z * Zinv) := by rw [hZZinv, mul_one, mul_one]; ring
        _ = _ := by ring
    have hZZ3 : Z ^ 3 * Zinv ^ 3 = 1 := by
      calc Z ^ 3 * Zinv ^ 3 = (Z * Zinv) ^ 3 := by ring
        _ = 1 := by rw [hZZinv]; ring
    rw [hLHS, hsD]
    dsimp only [Xq, Yq, Fq, z]
    calc Zinv ^ 3 * (Z + PowerSeries.X * d Z) *
          (s Ω * (2 * s Y_u + PowerSeries.C a₁ * (PowerSeries.X * Z) * s X_u +
            PowerSeries.C a₃ * (PowerSeries.X * Z) ^ 3))
        = s Ω * (Z + PowerSeries.X * d Z) *
          (2 * (Zinv ^ 3 * s Y_u) +
            PowerSeries.C a₁ * PowerSeries.X * (Zinv ^ 2 * s X_u) * (Z * Zinv) +
            PowerSeries.C a₃ * PowerSeries.X ^ 3 * (Z ^ 3 * Zinv ^ 3)) := by ring
      _ = _ := by rw [hZZinv, hZZ3]; ring
  exact ⟨Xq, Yq, Fq, hXq0, hYq0, hFq0, hWq, hDiffq, hZY⟩

/-! ## Section 3: Part 3 — Rational Manin constant obstruction & integral converse -/

private lemma part3a_manin_obstruction :
    ∀ (a₁ a₂ a₃ a₄ a₆ : ℤ) (X Y F : PowerSeries ℚ),
      WeierstrassRel (a₁ : ℚ) (a₂ : ℚ) (a₃ : ℚ) (a₄ : ℚ) (a₆ : ℚ) X Y →
      PullbackDiffRel (a₁ : ℚ) (a₃ : ℚ) X Y F →
      PowerSeries.constantCoeff X ≠ 0 →
      PowerSeries.constantCoeff Y ≠ 0 →
      let c : ℚ := PowerSeries.constantCoeff F
      c ≠ 0 ∧ c ^ 2 * PowerSeries.constantCoeff X = 1 ∧
      c ^ 3 * PowerSeries.constantCoeff Y = -1 ∧
      ((∃ Xz : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) Xz = X) →
       (∃ m : ℤ, (m : ℚ) = c) → c = 1 ∨ c = -1) := by
  intro a₁ a₂ a₃ a₄ a₆ X Y F hW hD hX0 hY0
  dsimp only
  set x₀ := PowerSeries.constantCoeff X
  set y₀ := PowerSeries.constantCoeff Y
  set c := PowerSeries.constantCoeff F
  have hW0 : y₀ ^ 2 = x₀ ^ 3 := by
    have h := congrArg PowerSeries.constantCoeff hW
    simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_mul, mul_zero,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 6 ≠ 0), add_zero] at h
    exact h
  have hD0 : -x₀ = c * y₀ := by
    have h := congrArg PowerSeries.constantCoeff hD
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.constantCoeff_X,
      zero_mul, mul_zero, zero_pow (by decide : 3 ≠ 0), zero_sub, add_zero] at h
    have h2 : (2 : ℚ) * (-x₀) = 2 * (c * y₀) := by
      calc (2 : ℚ) * (-x₀) = -(2 * x₀) := by ring
        _ = c * (2 * y₀) := h
        _ = 2 * (c * y₀) := by ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) h2
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, zero_mul] at hD0
    exact hX0 (neg_eq_zero.mp hD0)
  have hc2 : c ^ 2 * x₀ = 1 := by
    have hsq : x₀ ^ 2 = c ^ 2 * x₀ ^ 3 := by
      calc x₀ ^ 2 = (-x₀) ^ 2 := by ring
        _ = (c * y₀) ^ 2 := by rw [hD0]
        _ = c ^ 2 * y₀ ^ 2 := by ring
        _ = c ^ 2 * x₀ ^ 3 := by rw [hW0]
    have hx2 : x₀ ^ 2 ≠ 0 := pow_ne_zero 2 hX0
    have hmul : x₀ ^ 2 * (c ^ 2 * x₀ - 1) = 0 := by
      calc x₀ ^ 2 * (c ^ 2 * x₀ - 1) = c ^ 2 * x₀ ^ 3 - x₀ ^ 2 := by ring
        _ = x₀ ^ 2 - x₀ ^ 2 := by rw [← hsq]
        _ = 0 := sub_self _
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx2)
  have hc3 : c ^ 3 * y₀ = -1 := by
    calc c ^ 3 * y₀ = c ^ 2 * (c * y₀) := by ring
      _ = c ^ 2 * (-x₀) := by rw [← hD0]
      _ = -(c ^ 2 * x₀) := by ring
      _ = -1 := by rw [hc2]
  refine ⟨hc0, hc2, hc3, ?_⟩
  rintro ⟨Xz, rfl⟩ ⟨m, hm⟩
  have hx₀_int : x₀ = ((PowerSeries.constantCoeff Xz : ℤ) : ℚ) := by
    dsimp only [x₀]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff]
    rfl
  have hq : ((m ^ 2 * PowerSeries.constantCoeff Xz : ℤ) : ℚ) = 1 := by
    push_cast
    rw [hm, ← hx₀_int]
    exact hc2
  have hz : m ^ 2 * PowerSeries.constantCoeff Xz = 1 := Int.cast_injective hq
  have hm_unit : m = 1 ∨ m = -1 := by
    have hd : m ∣ 1 := ⟨m * PowerSeries.constantCoeff Xz, by rw [← hz]; ring⟩
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  rcases hm_unit with rfl | rfl
  · left; simpa using hm.symm
  · right; simpa using hm.symm

private lemma part3b_integral_converse :
    ∀ (a₁ a₂ a₃ a₄ a₆ : ℤ) (X Y : PowerSeries ℤ),
      WeierstrassRel a₁ a₂ a₃ a₄ a₆ X Y →
      PowerSeries.constantCoeff X = 1 →
      PowerSeries.constantCoeff Y = -1 →
      ∃ Z F : PowerSeries ℤ,
        PowerSeries.constantCoeff Z = 1 ∧
        PowerSeries.constantCoeff F = 1 ∧
        Z * Y = -X ∧
        PullbackDiffRel a₁ a₃ X Y F := by
  intro a₁ a₂ a₃ a₄ a₆ X Y hW hX0 hY0
  let Yinv := PowerSeries.invOfUnit Y (-1)
  have hYYinv : Y * Yinv = 1 := PowerSeries.mul_invOfUnit Y (-1) (by simpa using hY0)
  let Z : PowerSeries ℤ := -X * Yinv
  have hZ0 : PowerSeries.constantCoeff Z = 1 := by
    have hYinv0 : PowerSeries.constantCoeff Yinv = -1 := by
      simp [Yinv]
    simp [Z, hX0, hYinv0]
  have hZY : Z * Y = -X := by
    calc Z * Y = -X * (Y * Yinv) := by dsimp only [Z]; ring
      _ = -X := by rw [hYYinv, mul_one]
  rcases part2_sufficiency a₁ a₂ a₃ a₄ a₆ Z (Or.inl hZ0) with
    ⟨Xq, Yq, Fq, hXq0, _, hFq0, hWq, hDiffq, hZYq⟩
  let Xinv := PowerSeries.invOfUnit X 1
  have hXXinv : X * Xinv = 1 := PowerSeries.mul_invOfUnit X 1 (by simpa using hX0)
  let Xqinv := PowerSeries.invOfUnit Xq 1
  have hXqXqinv : Xq * Xqinv = 1 := PowerSeries.mul_invOfUnit Xq 1 (by simpa using hXq0)
  let Zinv := PowerSeries.invOfUnit Z 1
  have hZZinv : Z * Zinv = 1 := PowerSeries.mul_invOfUnit Z 1 (by simpa using hZ0)
  let z : PowerSeries ℤ := PowerSeries.X * Z
  have hz0 : PowerSeries.constantCoeff z = 0 := by simp [z]
  have hfixed : ∀ (A B Ainv : PowerSeries ℤ),
      WeierstrassRel a₁ a₂ a₃ a₄ a₆ A B → A * Ainv = 1 → Z * B = -A →
      let V := Zinv ^ 2 * Ainv
      V = 1 + PowerSeries.C a₁ * z * V + PowerSeries.C a₂ * z ^ 2 * V +
        PowerSeries.C a₃ * z ^ 3 * V ^ 2 + PowerSeries.C a₄ * z ^ 4 * V ^ 2 +
        PowerSeries.C a₆ * z ^ 6 * V ^ 3 := by
    intro A B Ainv hWA hAAinv hZB
    dsimp only
    have hB : B = -A * Zinv := by
      calc B = (Z * Zinv) * B := by rw [hZZinv, one_mul]
        _ = Zinv * (Z * B) := by ring
        _ = -A * Zinv := by rw [hZB]; ring
    unfold WeierstrassRel at hWA
    rw [hB] at hWA
    have hmul := congrArg (Ainv ^ 3 * ·) hWA
    have hAA2 : A ^ 2 * Ainv ^ 2 = 1 := by
      calc A ^ 2 * Ainv ^ 2 = (A * Ainv) ^ 2 := by ring
        _ = 1 := by rw [hAAinv]; ring
    have hAA3 : A ^ 3 * Ainv ^ 3 = 1 := by
      calc A ^ 3 * Ainv ^ 3 = (A * Ainv) ^ 3 := by ring
        _ = 1 := by rw [hAAinv]; ring
    have hZZ2 : Z ^ 2 * Zinv ^ 2 = 1 := by
      calc Z ^ 2 * Zinv ^ 2 = (Z * Zinv) ^ 2 := by ring
        _ = 1 := by rw [hZZinv]; ring
    have hZZ3 : Z ^ 3 * Zinv ^ 3 = 1 := by
      calc Z ^ 3 * Zinv ^ 3 = (Z * Zinv) ^ 3 := by ring
        _ = 1 := by rw [hZZinv]; ring
    have hZZ4 : Z ^ 4 * Zinv ^ 4 = 1 := by
      calc Z ^ 4 * Zinv ^ 4 = (Z * Zinv) ^ 4 := by ring
        _ = 1 := by rw [hZZinv]; ring
    have hZZ6 : Z ^ 6 * Zinv ^ 6 = 1 := by
      calc Z ^ 6 * Zinv ^ 6 = (Z * Zinv) ^ 6 := by ring
        _ = 1 := by rw [hZZinv]; ring
    have hL : Ainv ^ 3 * ((-A * Zinv) ^ 2 + PowerSeries.C a₁ * PowerSeries.X * A * (-A * Zinv) +
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * (-A * Zinv)) =
        Zinv ^ 2 * Ainv - PowerSeries.C a₁ * PowerSeries.X * Zinv * Ainv -
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * Zinv * Ainv ^ 2 := by
      calc Ainv ^ 3 * ((-A * Zinv) ^ 2 + PowerSeries.C a₁ * PowerSeries.X * A * (-A * Zinv) +
            PowerSeries.C a₃ * PowerSeries.X ^ 3 * (-A * Zinv))
          = Zinv ^ 2 * Ainv * (A ^ 2 * Ainv ^ 2) -
            PowerSeries.C a₁ * PowerSeries.X * Zinv * Ainv * (A ^ 2 * Ainv ^ 2) -
            PowerSeries.C a₃ * PowerSeries.X ^ 3 * Zinv * Ainv ^ 2 * (A * Ainv) := by ring
        _ = _ := by rw [hAA2, hAAinv]; ring
    have hR : Ainv ^ 3 * (A ^ 3 + PowerSeries.C a₂ * PowerSeries.X ^ 2 * A ^ 2 +
          PowerSeries.C a₄ * PowerSeries.X ^ 4 * A + PowerSeries.C a₆ * PowerSeries.X ^ 6) =
        1 + PowerSeries.C a₂ * PowerSeries.X ^ 2 * Ainv +
          PowerSeries.C a₄ * PowerSeries.X ^ 4 * Ainv ^ 2 +
          PowerSeries.C a₆ * PowerSeries.X ^ 6 * Ainv ^ 3 := by
      calc Ainv ^ 3 * (A ^ 3 + PowerSeries.C a₂ * PowerSeries.X ^ 2 * A ^ 2 +
            PowerSeries.C a₄ * PowerSeries.X ^ 4 * A + PowerSeries.C a₆ * PowerSeries.X ^ 6)
          = (A ^ 3 * Ainv ^ 3) +
            PowerSeries.C a₂ * PowerSeries.X ^ 2 * Ainv * (A ^ 2 * Ainv ^ 2) +
            PowerSeries.C a₄ * PowerSeries.X ^ 4 * Ainv ^ 2 * (A * Ainv) +
            PowerSeries.C a₆ * PowerSeries.X ^ 6 * Ainv ^ 3 := by ring
        _ = _ := by rw [hAA3, hAA2, hAAinv]; ring
    rw [hL, hR] at hmul
    have hV : Zinv ^ 2 * Ainv =
        1 + PowerSeries.C a₁ * PowerSeries.X * Zinv * Ainv +
          PowerSeries.C a₂ * PowerSeries.X ^ 2 * Ainv +
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * Zinv * Ainv ^ 2 +
          PowerSeries.C a₄ * PowerSeries.X ^ 4 * Ainv ^ 2 +
          PowerSeries.C a₆ * PowerSeries.X ^ 6 * Ainv ^ 3 := by
      have hadd := congrArg (· + PowerSeries.C a₁ * PowerSeries.X * Zinv * Ainv +
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * Zinv * Ainv ^ 2) hmul
      calc Zinv ^ 2 * Ainv
          = (Zinv ^ 2 * Ainv - PowerSeries.C a₁ * PowerSeries.X * Zinv * Ainv -
              PowerSeries.C a₃ * PowerSeries.X ^ 3 * Zinv * Ainv ^ 2) +
              PowerSeries.C a₁ * PowerSeries.X * Zinv * Ainv +
              PowerSeries.C a₃ * PowerSeries.X ^ 3 * Zinv * Ainv ^ 2 := by ring
        _ = _ := by rw [hadd]; ring
    dsimp only [z]
    calc Zinv ^ 2 * Ainv
        = 1 + PowerSeries.C a₁ * PowerSeries.X * Zinv * Ainv * (Z * Zinv) +
          PowerSeries.C a₂ * PowerSeries.X ^ 2 * Ainv * (Z ^ 2 * Zinv ^ 2) +
          PowerSeries.C a₃ * PowerSeries.X ^ 3 * Zinv * Ainv ^ 2 * (Z ^ 3 * Zinv ^ 3) +
          PowerSeries.C a₄ * PowerSeries.X ^ 4 * Ainv ^ 2 * (Z ^ 4 * Zinv ^ 4) +
          PowerSeries.C a₆ * PowerSeries.X ^ 6 * Ainv ^ 3 * (Z ^ 6 * Zinv ^ 6) := by
            rw [hZZinv, hZZ2, hZZ3, hZZ4, hZZ6]
            simpa [mul_one] using hV
      _ = _ := by ring
  have hVeq : Zinv ^ 2 * Xinv = Zinv ^ 2 * Xqinv :=
    weierstrass_U_unique a₁ a₂ a₃ a₄ a₆ z hz0 (Zinv ^ 2 * Xinv) (Zinv ^ 2 * Xqinv)
      (hfixed X Y Xinv hW hXXinv hZY) (hfixed Xq Yq Xqinv hWq hXqXqinv hZYq)
  have hXinv_eq : Xinv = Xqinv := by
    have hZZ2 : Z ^ 2 * Zinv ^ 2 = 1 := by
      calc Z ^ 2 * Zinv ^ 2 = (Z * Zinv) ^ 2 := by ring
        _ = 1 := by rw [hZZinv]; ring
    calc Xinv = (Z ^ 2 * Zinv ^ 2) * Xinv := by rw [hZZ2, one_mul]
      _ = Z ^ 2 * (Zinv ^ 2 * Xinv) := by ring
      _ = Z ^ 2 * (Zinv ^ 2 * Xqinv) := by rw [hVeq]
      _ = (Z ^ 2 * Zinv ^ 2) * Xqinv := by ring
      _ = Xqinv := by rw [hZZ2, one_mul]
  have hXeq : X = Xq := by
    calc X = X * (Xq * Xqinv) := by rw [hXqXqinv, mul_one]
      _ = Xq * (X * Xinv) := by rw [← hXinv_eq]; ring
      _ = Xq := by rw [hXXinv, mul_one]
  have hYeq : Y = Yq := by
    calc Y = (Z * Zinv) * Y := by rw [hZZinv, one_mul]
      _ = Zinv * (Z * Y) := by ring
      _ = Zinv * (-Xq) := by rw [hZY, hXeq]
      _ = Zinv * (Z * Yq) := by rw [hZYq]
      _ = (Z * Zinv) * Yq := by ring
      _ = Yq := by rw [hZZinv, one_mul]
  rw [hZ0] at hFq0
  rw [← hXeq, ← hYeq] at hDiffq
  exact ⟨Z, Fq, hZ0, hFq0, hZY, hDiffq⟩

/-! ## Section 4: Part 4 — Sharp non-integrality counterexample for `f(q) = q + q²` -/

private lemma part4_non_modular_counterexample :
    ∀ X Y : PowerSeries ℚ,
      WeierstrassRel (0 : ℚ) 0 0 (-1) 0 X Y →
      PullbackDiffRel (0 : ℚ) 0 X Y (1 + PowerSeries.X) →
      PowerSeries.constantCoeff X = 1 →
      PowerSeries.constantCoeff Y = -1 →
      PowerSeries.coeff 1 X = -1 ∧
      PowerSeries.coeff 1 Y = 3 / 2 ∧
      ¬ ∃ Yz : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℚ) Yz = Y := by
  intro X Y hW hD hX0 hY0
  have hX0' : PowerSeries.coeff 0 X = 1 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  have hY0' : PowerSeries.coeff 0 Y = -1 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  have hW1 : -2 * PowerSeries.coeff 1 Y = 3 * PowerSeries.coeff 1 X := by
    unfold WeierstrassRel at hW
    simp only [map_zero, zero_mul, add_zero] at hW
    have h := congrArg (PowerSeries.coeff 1) hW
    have hX4 : PowerSeries.coeff 1 (PowerSeries.C (-1 : ℚ) * PowerSeries.X ^ 4 * X) = 0 := by
      rw [coeff_C_mul_X_pow_mul]; simp
    simp only [map_add, hX4, add_zero] at h
    have hY2 : PowerSeries.coeff 1 (Y ^ 2) = 2 * PowerSeries.coeff 0 Y * PowerSeries.coeff 1 Y := by
      rw [sq, coeff_mul_eq_sum_fin, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self]
      ring
    have hX3 : PowerSeries.coeff 1 (X ^ 3) =
        3 * (PowerSeries.coeff 0 X) ^ 2 * PowerSeries.coeff 1 X := by
      rw [pow_succ, coeff_mul_eq_sum_fin, Fin.sum_univ_two]
      have hX20 : PowerSeries.coeff 0 (X ^ 2) = (PowerSeries.coeff 0 X) ^ 2 := by
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
      have hX21 : PowerSeries.coeff 1 (X ^ 2) = 2 * PowerSeries.coeff 0 X * PowerSeries.coeff 1 X := by
        rw [sq, coeff_mul_eq_sum_fin, Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self]
        ring
      simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, hX20, hX21]
      ring
    rw [hY2, hX3, hX0', hY0'] at h
    calc -2 * PowerSeries.coeff 1 Y = 2 * -1 * PowerSeries.coeff 1 Y := by ring
      _ = 3 * 1 ^ 2 * PowerSeries.coeff 1 X := h
      _ = 3 * PowerSeries.coeff 1 X := by ring
  have hD1 : -PowerSeries.coeff 1 X = 2 * PowerSeries.coeff 1 Y - 2 := by
    unfold PullbackDiffRel at hD
    simp only [map_zero, zero_mul, add_zero] at hD
    have h := congrArg (PowerSeries.coeff 1) hD
    rw [map_sub] at h
    have hXdX : PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.derivative ℚ X) =
        PowerSeries.coeff 1 X := by
      have h1 : PowerSeries.coeff 1 (PowerSeries.X ^ 1 * PowerSeries.derivative ℚ X) =
          PowerSeries.coeff 0 (PowerSeries.derivative ℚ X) := by
        rw [coeff_X_pow_mul_eq]; simp
      rw [pow_one] at h1
      rw [h1, PowerSeries.coeff_derivative]
      simp
    have h2X : PowerSeries.coeff 1 (2 * X) = 2 * PowerSeries.coeff 1 X := by
      rw [show (2 : PowerSeries ℚ) * X = PowerSeries.C 2 * X by rw [map_ofNat],
        PowerSeries.coeff_C_mul]
    have hRHS : PowerSeries.coeff 1 ((1 + PowerSeries.X) * (2 * Y)) =
        2 * PowerSeries.coeff 1 Y + 2 * PowerSeries.coeff 0 Y := by
      rw [add_mul, one_mul, map_add,
        show (2 : PowerSeries ℚ) * Y = PowerSeries.C 2 * Y by rw [map_ofNat],
        PowerSeries.coeff_C_mul,
        show PowerSeries.X * (PowerSeries.C 2 * Y) = PowerSeries.X ^ 1 * (PowerSeries.C 2 * Y) by
          rw [pow_one], coeff_X_pow_mul_eq]
      simp [PowerSeries.coeff_C_mul]
    rw [hXdX, h2X, hRHS, hY0'] at h
    calc -PowerSeries.coeff 1 X = PowerSeries.coeff 1 X - 2 * PowerSeries.coeff 1 X := by ring
      _ = 2 * PowerSeries.coeff 1 Y + 2 * -1 := h
      _ = 2 * PowerSeries.coeff 1 Y - 2 := by ring
  have hX1 : PowerSeries.coeff 1 X = -1 := by
    have h2X : (2 : ℚ) * PowerSeries.coeff 1 X = 2 * (-1) := by
      calc (2 : ℚ) * PowerSeries.coeff 1 X
          = 3 * PowerSeries.coeff 1 X + (-PowerSeries.coeff 1 X) := by ring
        _ = (-2 * PowerSeries.coeff 1 Y) + (2 * PowerSeries.coeff 1 Y - 2) := by rw [← hW1, hD1]
        _ = 2 * (-1) := by ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) h2X
  have hY1 : PowerSeries.coeff 1 Y = 3 / 2 := by
    have h2Y : (2 : ℚ) * PowerSeries.coeff 1 Y = 2 * (3 / 2) := by
      calc (2 : ℚ) * PowerSeries.coeff 1 Y = -(-2 * PowerSeries.coeff 1 Y) := by ring
        _ = -(3 * PowerSeries.coeff 1 X) := by rw [hW1]
        _ = -(3 * -1) := by rw [hX1]
        _ = 2 * (3 / 2) := by norm_num
    exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) h2Y
  refine ⟨hX1, hY1, ?_⟩
  rintro ⟨Yz, hYz⟩
  have h1 : ((PowerSeries.coeff 1 Yz : ℤ) : ℚ) = 3 / 2 := by
    have h := congrArg (PowerSeries.coeff 1) hYz
    rw [PowerSeries.coeff_map] at h
    exact h.trans hY1
  have h2 : ((2 * PowerSeries.coeff 1 Yz : ℤ) : ℚ) = (3 : ℤ) := by
    push_cast
    rw [h1]
    norm_num
  have h3 : 2 * PowerSeries.coeff 1 Yz = 3 := Int.cast_injective h2
  omega

end OMA.P_mo_507425

theorem OMA.solution : type_of% @OMA.S_mo_507425.main :=
  ⟨OMA.P_mo_507425.part1_universal_weierstrass,
   OMA.P_mo_507425.part2_sufficiency,
   ⟨OMA.P_mo_507425.part3a_manin_obstruction,
    OMA.P_mo_507425.part3b_integral_converse⟩,
   OMA.P_mo_507425.part4_non_modular_counterexample⟩
