import OMAStatements.S_mo_26365

open Filter Topology
open OMA.S_mo_26365

noncomputable section

namespace OMA.P_mo_26365

private def matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -2, -1, 0; -2, 1, 0, -1; 4, 0, 1, 2; 0, 4, 2, 1]

private def linearUpdate (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![2 * x 1 + x 2, 2 * x 0 + x 3, -4 * x 0 - 2 * x 3, -4 * x 1 - 2 * x 2]

private theorem jacobi_eq (x : Fin 4 → ℝ) : jacobi matrix 0 x = linearUpdate x := by
  funext i
  have hsum := Finset.sum_erase_add Finset.univ (fun j : Fin 4 => matrix i j * x j)
    (Finset.mem_univ i)
  simp only [jacobi, Pi.zero_apply, eq_sub_of_add_eq hsum]
  fin_cases i <;>
    norm_num [matrix, linearUpdate, Fin.sum_univ_succ] <;>
    (try simp only [show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
      show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
      show (⟨3, by decide⟩ : Fin 4) = 3 from rfl]) <;> ring

private theorem update_square (x : Fin 4 → ℝ) : linearUpdate (linearUpdate x) = 0 := by
  funext i
  fin_cases i <;> simp [linearUpdate] <;> ring

private theorem ordinary_converges (x : Fin 4 → ℝ) : convergesFrom (jacobi matrix 0) x := by
  refine ⟨0, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  symm
  rw [Function.iterate_add_apply]
  let y := (jacobi matrix 0)^[m] x
  change jacobi matrix 0 (jacobi matrix 0 y) = 0
  rw [jacobi_eq, jacobi_eq, update_square]

private def state (t : ℝ) : Fin 4 → ℝ := ![t, t, 0, 0]

private theorem projected_update (t : ℝ) (ht : 0 ≤ t) :
    (projection ∘ jacobi matrix 0) (state t) = state (2 * t) := by
  rw [Function.comp_apply, jacobi_eq]
  funext i
  fin_cases i <;> simp [projection, linearUpdate, state, ht]

private theorem projected_iterate (n : ℕ) :
    (projection ∘ jacobi matrix 0)^[n] (state 1) = state (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, projected_update _ (by positivity), pow_succ']

end OMA.P_mo_26365

open OMA.P_mo_26365 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  obtain ⟨y, hy⟩ := h 4 matrix 0 (by intro i; fin_cases i <;> norm_num [matrix])
    ordinary_converges (state 1) (by intro i; fin_cases i <;> norm_num [state])
  have hcoordinate : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop (𝓝 (y 0)) := by
    have heq : (fun n : ℕ => (2 : ℝ)^n) = ((fun u : Fin 4 → ℝ => u 0) ∘
        fun n => (projection ∘ jacobi matrix 0)^[n] (state 1)) := by
      funext n
      rw [Function.comp_apply, projected_iterate]
      rfl
    rw [heq]
    exact (continuous_apply (0 : Fin 4)).continuousAt.tendsto.comp hy
  have hup : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlow := hup.eventually (eventually_gt_atTop (y 0 + 1))
  have hhigh := hcoordinate.eventually (gt_mem_nhds (show y 0 < y 0 + 1 by linarith))
  obtain ⟨n, hn₁, hn₂⟩ := (hlow.and hhigh).exists
  exact (not_lt_of_ge hn₁.le) hn₂
