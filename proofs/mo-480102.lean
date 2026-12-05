import OMAStatements.S_mo_480102

/-!
Proof of `OMA.S_mo_480102.main`:
Expanding the coordinatewise product of sums in `approx` via `Fintype.prod_sum` and
summing over `b : Fin k → Fin M` isolates the unique `b = fun i => label (a i)` for
each `a : Fin k → Fin N`, giving
`approx = ∑ a, if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0`.
From the bin bounds `x_i ≤ upper (label a_i) ≤ c * x_i`, we obtain
`x a ≤ ∏ i, upper (label (a i)) ≤ c ^ k * x a`, so the indicators in `sum` and `approx`
can differ only when `x a ≤ X < c ^ k * x a`. Summing the pointwise difference via
`Finset.abs_sum_le_sum_abs` yields the boundary strip bound.
-/

namespace OMA.Proof_mo_480102

open scoped BigOperators
open Finset

private theorem approx_eq_sum {k N M : ℕ} (X : ℝ)
    (label : Fin N → Fin M) (upper : Fin M → ℝ) (w : Fin k → Fin N → ℝ) :
    (∑ b : Fin k → Fin M,
      if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0
      else 0) =
    ∑ a : Fin k → Fin N,
      if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0 := by
  classical
  have hterm : ∀ b : Fin k → Fin M,
      (if (∏ i, upper (b i)) ≤ X then
        ∏ i, ∑ a : Fin N, if label a = b i then w i a else 0
      else 0) =
      ∑ a : Fin k → Fin N,
        if (∏ i, upper (b i)) ≤ X ∧ (fun i => label (a i)) = b then ∏ i, w i (a i) else 0 := by
    intro b
    have hprod : (∏ i, ∑ a : Fin N, if label a = b i then w i a else 0) =
        ∑ a : Fin k → Fin N, ∏ i, (if label (a i) = b i then w i (a i) else 0) :=
      Fintype.prod_sum (fun i a => if label a = b i then w i a else 0)
    rw [hprod]
    by_cases hU : (∏ i, upper (b i)) ≤ X
    · rw [if_pos hU]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hab : (fun i => label (a i)) = b
      · rw [if_pos ⟨hU, hab⟩]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : label (a i) = b i := congrFun hab i
        simp [hi]
      · rw [if_neg (fun h => hab h.2)]
        have hex : ∃ i, label (a i) ≠ b i := by
          by_contra hall
          push Not at hall
          exact hab (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hz : (∏ i : Fin k, if label (a i) = b i then w i (a i) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
        exact hz
    · rw [if_neg hU]
      symm
      refine Finset.sum_eq_zero fun a _ => if_neg (fun h => hU h.1)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let b₀ : Fin k → Fin M := fun i => label (a i)
  rw [Finset.sum_eq_single b₀]
  · simp [b₀]
  · intro b _ hne
    exact if_neg (fun h => hne h.2.symm)
  · intro hmem
    exact absurd (Finset.mem_univ b₀) hmem

end OMA.Proof_mo_480102

theorem OMA.solution : type_of% @OMA.S_mo_480102.main := by
  classical
  intro k N M c X label upper w _ hbounds x approx
  have happrox : approx =
      ∑ a : Fin k → Fin N, if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0 :=
    OMA.Proof_mo_480102.approx_eq_sum X label upper w
  rw [happrox, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun a _ => ?_
  have hlow : x a ≤ ∏ i, upper (label (a i)) := by
    refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => (hbounds (a i)).1
  have hhigh : (∏ i, upper (label (a i))) ≤ c ^ k * x a := by
    calc (∏ i, upper (label (a i)))
        ≤ ∏ i, (c * ((a i).val + 1 : ℝ)) := by
          refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => (hbounds (a i)).2)
          exact le_trans (by positivity) (hbounds (a i)).1
      _ = (∏ _i : Fin k, c) * (∏ i, ((a i).val + 1 : ℝ)) := Finset.prod_mul_distrib
      _ = c ^ k * x a := by simp [x]
  by_cases hx : x a ≤ X
  · by_cases hU : (∏ i, upper (label (a i))) ≤ X
    · simp only [hx, if_pos, hU, sub_self, abs_zero]
      split_ifs <;> positivity
    · have hlt : X < c ^ k * x a := lt_of_lt_of_le (lt_of_not_ge hU) hhigh
      simp [hx, hU, hlt]
  · have hU : ¬ (∏ i, upper (label (a i))) ≤ X := fun h => hx (le_trans hlow h)
    simp [hx, hU]
