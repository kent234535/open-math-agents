import OMAStatements.S_mo_477949
import Mathlib

/-!
# Proof of balanced clustering objective invariance (`mo-477949`)

For any `B > 0` and bijection `e : Fin g × Fin B ≃ Fin (g * B)`, summing the
cluster average over all `B` items in each cluster `s` cancels the division by `B`,
so `cost x w e` equals `∑ i, ∑ j, w j * x i j` independently of `e`.
-/

namespace OMA.P_mo_477949

open OMA.S_mo_477949

private lemma solve_main :
    ∀ (g B p : ℕ), 0 < B →
      ∀ (x : Fin (g * B) → Fin p → ℝ) (w : Fin p → ℝ)
        (e : Fin g × Fin B ≃ Fin (g * B)),
        cost x w e = ∑ i : Fin (g * B), ∑ j : Fin p, w j * x i j := by
  intro g B p hB x w e
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB)
  have hcluster :
      ∀ s : Fin g,
        (∑ _i : Fin B, ∑ j : Fin p, w j * ((∑ k : Fin B, x (e (s, k)) j) / (B : ℝ))) =
          ∑ k : Fin B, ∑ j : Fin p, w j * x (e (s, k)) j := by
    intro s
    calc
      (∑ _i : Fin B, ∑ j : Fin p, w j * ((∑ k : Fin B, x (e (s, k)) j) / (B : ℝ)))
          = (B : ℝ) * ∑ j : Fin p, w j * ((∑ k : Fin B, x (e (s, k)) j) / (B : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ j : Fin p, (B : ℝ) * (w j * ((∑ k : Fin B, x (e (s, k)) j) / (B : ℝ))) := by
        rw [Finset.mul_sum]
      _ = ∑ j : Fin p, w j * ∑ k : Fin B, x (e (s, k)) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        calc
          (B : ℝ) * (w j * ((∑ k : Fin B, x (e (s, k)) j) / (B : ℝ)))
              = w j * ((∑ k : Fin B, x (e (s, k)) j) / (B : ℝ) * (B : ℝ)) := by ring
          _ = w j * ∑ k : Fin B, x (e (s, k)) j := by rw [div_mul_cancel₀ _ hB_ne]
      _ = ∑ k : Fin B, ∑ j : Fin p, w j * x (e (s, k)) j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
  unfold cost
  simp_rw [hcluster]
  rw [← Fintype.sum_prod_type (fun q : Fin g × Fin B => ∑ j : Fin p, w j * x (e q) j)]
  exact Equiv.sum_comp e (fun i : Fin (g * B) => ∑ j : Fin p, w j * x i j)

end OMA.P_mo_477949

theorem OMA.solution : type_of% @OMA.S_mo_477949.main :=
  OMA.P_mo_477949.solve_main
