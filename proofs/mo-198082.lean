import OMAStatements.S_mo_198082

/-!
# Proof for MathOverflow 198082

Proves `OMA.S_mo_198082.main`: the classical Nemhauser–Wolsey–Fisher finite-budget greedy
approximation guarantee for monotone submodular maximization.

For any finite set `O` of size at most `k` and step `i`, telescoping `f (S i ∪ O) - f (S i)` via
diminishing marginal returns bounds `f O - f (S i)` by `k * (f (S (i + 1)) - f (S i))`, yielding
`f O - f (S (i + 1)) ≤ (1 - 1 / k) * (f O - f (S i))`. Induction on `i` and specialization at
`i = k` with `f (S 0) = 0` gives both bounds.
-/

namespace OMA.P_mo_198082

private lemma submodular_union_le {X : Type} [DecidableEq X] (f : Finset X → ℝ)
    (dr : ∀ A B : Finset X, A ⊆ B → ∀ x ∉ B, f (insert x B) - f B ≤ f (insert x A) - f A)
    (S T : Finset X) :
    f (S ∪ T) - f S ≤ ∑ x ∈ T, (f (insert x S) - f S) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hxT ih =>
    rw [Finset.union_insert, Finset.sum_insert hxT]
    by_cases hxS : x ∈ S
    · have hxST : x ∈ S ∪ T := Finset.mem_union_left T hxS
      rw [Finset.insert_eq_of_mem hxST, Finset.insert_eq_of_mem hxS, sub_self, zero_add]
      exact ih
    · have hxST : x ∉ S ∪ T := by
        simp [Finset.mem_union, hxS, hxT]
      have hstep := dr S (S ∪ T) Finset.subset_union_left x hxST
      linarith

private lemma step_gap_le {X : Type} [DecidableEq X] (f : Finset X → ℝ) (mf : Monotone f)
    (dr : ∀ A B : Finset X, A ⊆ B → ∀ x ∉ B, f (insert x B) - f B ≤ f (insert x A) - f A)
    (S : ℕ → Finset X) (pick : ℕ → X) (step : ∀ i, S (i + 1) = insert (pick i) (S i))
    (best : ∀ i x, f (insert x (S i)) - f (S i) ≤ f (S (i + 1)) - f (S i))
    (O : Finset X) (k : ℕ) (hc : O.card ≤ k) (i : ℕ) :
    f O - f (S i) ≤ (k : ℝ) * (f (S (i + 1)) - f (S i)) := by
  have hO_le : f O ≤ f (S i ∪ O) := mf Finset.subset_union_right
  have htel := submodular_union_le f dr (S i) O
  have hsum : ∑ x ∈ O, (f (insert x (S i)) - f (S i)) ≤
      (O.card : ℝ) * (f (S (i + 1)) - f (S i)) := by
    calc
      ∑ x ∈ O, (f (insert x (S i)) - f (S i))
          ≤ ∑ _x ∈ O, (f (S (i + 1)) - f (S i)) := Finset.sum_le_sum fun x _ => best i x
      _ = (O.card : ℝ) * (f (S (i + 1)) - f (S i)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hstep_nonneg : 0 ≤ f (S (i + 1)) - f (S i) := by
    have hsub : S i ⊆ S (i + 1) := by
      rw [step i]
      exact Finset.subset_insert _ _
    exact sub_nonneg.mpr (mf hsub)
  have hcard : (O.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hc
  have hmul : (O.card : ℝ) * (f (S (i + 1)) - f (S i)) ≤
      (k : ℝ) * (f (S (i + 1)) - f (S i)) :=
    mul_le_mul_of_nonneg_right hcard hstep_nonneg
  linarith

end OMA.P_mo_198082

/-- Proves `OMA.S_mo_198082.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X _ f mf dr S pick step best O k hk hc
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hfactor_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    have h1 : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk_ge_one hk_pos.le
    linarith
  have hbound : ∀ i : ℕ, f O - f (S i) ≤ (1 - 1 / (k : ℝ)) ^ i * (f O - f (S 0)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hgap := OMA.P_mo_198082.step_gap_le f mf dr S pick step best O k hc i
      have hdiv : (1 / (k : ℝ)) * (f O - f (S i)) ≤ f (S (i + 1)) - f (S i) := by
        rw [one_div, inv_mul_le_iff₀ hk_pos]
        exact hgap
      have hrec : f O - f (S (i + 1)) ≤ (1 - 1 / (k : ℝ)) * (f O - f (S i)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left ih hfactor_nonneg
      rw [← mul_assoc, ← pow_succ'] at hmul
      exact le_trans hrec hmul
  refine ⟨hbound, fun h0 => ?_⟩
  have hk_bound := hbound k
  rw [h0, sub_zero] at hk_bound
  linarith
