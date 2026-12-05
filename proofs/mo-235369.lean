import OMAStatements.S_mo_235369
import Mathlib.Tactic

/-!
# Proof of the differentiated Christoffel-Darboux identity (`mo-235369`)

We prove the finite sum identity for physicists' Hermite functions `H` by
induction on `n`, reducing both the base case `n = 0` and the inductive step
`n ↦ n + 1` to polynomial algebra via the defining three-term recurrence.
-/

namespace OMA.P_mo_235369

open OMA.S_mo_235369

private noncomputable def rhs (n : ℕ) (x y : ℝ) : ℝ :=
  1 / (2 ^ (n + 2) * ((n + 1).factorial : ℝ)) *
    (2 * (((n : ℝ) + 2) * H (n + 1) x * H (n + 1) y -
        ((n : ℝ) + 1) * H (n + 2) x * H n y) / (y - x) +
      (H (n + 2) x * H (n + 1) y - H (n + 1) x * H (n + 2) y) / (y - x) ^ 2)

private lemma H_succ_succ (k : ℕ) (x : ℝ) :
    H (k + 2) x = 2 * x * H (k + 1) x - 2 * ((k : ℝ) + 1) * H k x := by
  rw [H]

private lemma rhs_zero {x y : ℝ} (hxy : x ≠ y) :
    rhs 0 x y = H 1 x * H 0 y / (2 ^ 0 * (Nat.factorial 0 : ℝ)) := by
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  dsimp only [rhs]
  have h0x : H 0 x = 1 := rfl
  have h0y : H 0 y = 1 := rfl
  have h1x : H 1 x = 2 * x := rfl
  have h1y : H 1 y = 2 * y := rfl
  have h2x := H_succ_succ 0 x
  have h2y := H_succ_succ 0 y
  rw [h2x, h2y, h1x, h1y, h0x, h0y]
  norm_num [Nat.factorial]
  field_simp [hyx]
  ring

private lemma rhs_step (n : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    rhs (n + 1) x y - rhs n x y =
      H (n + 2) x * H (n + 1) y / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have h2n : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hfac : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hpow2 : (2 : ℝ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have hpow3 : (2 : ℝ) ^ (n + 3) = 4 * 2 ^ (n + 1) := by ring
  have hfac2 : (((n + 2).factorial : ℕ) : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have ha3 := H_succ_succ (n + 1) x
  have hb2 := H_succ_succ n y
  have hb3 := H_succ_succ (n + 1) y
  dsimp only [rhs]
  rw [ha3, hb3, hb2, hpow2, hpow3, hfac2]
  push_cast
  field_simp [hyx, h2n, hfac, hn2]
  ring

private lemma main_eq (n : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    ∑ k ∈ Finset.range (n + 1), H (k + 1) x * H k y / (2 ^ k * (k.factorial : ℝ)) =
      rhs n x y := by
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, rhs_zero hxy]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← rhs_step k hxy]
    ring

end OMA.P_mo_235369

theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  exact OMA.P_mo_235369.main_eq n hxy
