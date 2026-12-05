import OMAStatements.S_mo_218699
import Mathlib

/-!
# Proof of `OMA.S_mo_218699.main`

For the substochastic matrix `Q = !![0, 1/2; 1/2, 0]` of the simple random walk on `K₃` with
one absorbing target, the all-ones vector is an eigenvector with eigenvalue `1 / 2`, so by
induction `(Q ^ k).mulVec (fun _ => 1) = (1 / 2) ^ k • (fun _ => 1)` for every `k : ℕ`. The
first-passage law `(1 / 2) ^ k - (1 / 2) ^ (k + 1) = (1 / 2) ^ (k + 1)` follows by ring arithmetic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]
  let v : Fin 2 → ℝ := fun _ => 1
  change (∀ k : ℕ, (Q ^ k).mulVec v = (1 / 2 : ℝ) ^ k • v) ∧
    (∀ k : ℕ, (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1))
  have hQv : Q.mulVec v = (1 / 2 : ℝ) • v := by
    ext i
    fin_cases i <;>
      simp [Q, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, fun k => by ring⟩
  intro k
  induction k with
  | zero => simp [v]
  | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hQv, Matrix.mulVec_smul, ih, smul_smul,
        mul_comm, ← pow_succ]
