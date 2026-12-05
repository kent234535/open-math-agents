import OMAStatements.S_mo_202096
import Mathlib

/-!
# Proof for mo-202096: Singular 3×3 symmetric random matrix with pairwise independent entries

Proves:
1. `(matrix s).det = 0` and diagonal `1` by `Matrix.det_fin_three` and splitting the 8 sign triples.
2. Off-diagonal entries lie in `(-1, 1)` directly from `-1/2, 1/2`.
3. Zero mean by flipping coordinate `i` (`matrix (flip s) i j = -matrix s i j`).
4. Pairwise independence of distinct pairs via `decide`.
-/

open OMA.S_mo_202096

/-- Proof of `OMA.S_mo_202096.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, fun i => by simp [matrix]⟩
    rw [Matrix.det_fin_three]
    dsimp [matrix]
    rcases Bool.dichotomy (s 0) with h0 | h0 <;>
      rcases Bool.dichotomy (s 1) with h1 | h1 <;>
      rcases Bool.dichotomy (s 2) with h2 | h2 <;>
      simp [h0, h1, h2] <;> norm_num
  · intro s i j hij
    dsimp [matrix]
    rw [if_neg hij]
    split_ifs <;> norm_num
  · intro i j hij
    let σ : Equiv.Perm (Fin 3 → Bool) :=
      { toFun := fun s t => if t = i then !(s t) else s t
        invFun := fun s t => if t = i then !(s t) else s t
        left_inv := fun s => funext fun t => by by_cases h : t = i <;> simp [h]
        right_inv := fun s => funext fun t => by by_cases h : t = i <;> simp [h] }
    have hneg : ∀ s : Fin 3 → Bool, matrix (σ s) i j = -matrix s i j := by
      intro s
      dsimp [matrix, σ]
      simp only [if_neg hij, if_pos rfl, if_neg hij.symm]
      cases s i <;> cases s j <;> simp <;> norm_num
    have hsum : ∑ s : Fin 3 → Bool, matrix (σ s) i j = ∑ s : Fin 3 → Bool, matrix s i j :=
      Equiv.sum_comp σ (fun s => matrix s i j)
    have hsum_neg : ∑ s : Fin 3 → Bool, matrix (σ s) i j = -∑ s : Fin 3 → Bool, matrix s i j := by
      simp only [hneg, Finset.sum_neg_distrib]
    linarith
  · decide
