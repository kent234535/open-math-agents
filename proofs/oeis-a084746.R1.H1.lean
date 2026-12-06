import OMAReductions.R_oeis_a084746_R1

/-!
Finite bounded verification of `OMA.R_oeis_a084746_R1.H1` for `2 ≤ n ≤ 10`.
For each `n ∈ {2, ..., 10}`, we provide the minimal positive witness `k` such that
`n ^ k - k` is prime (`2, 2, 3, 23, 5, 47, 7, 79, 997`), certified via `norm_num`.
-/

/-- Every `n` with `2 ≤ n ≤ 10` admits `0 < k` such that `n ^ k - k` is prime. -/
theorem OMA.solution : OMA.R_oeis_a084746_R1.H1 := by
  intro n hge hle
  interval_cases n
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
