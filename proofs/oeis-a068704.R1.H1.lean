import OMAReductions.R_oeis_a068704_R1

/-!
Finite-range proof (`1 ≤ n ≤ 10`) for OEIS A068704 (`OMA.R_oeis_a068704_R1.H1`),
providing explicit prime concatenation witnesses for `n = 1, …, 10`.
-/

open OMA.S_oeis_a068704

private lemma witness_ok {n k p : ℕ} (hk : 1 ≤ k) (heq : powerConcat n k = p) (hp : Nat.Prime p) :
    ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (powerConcat n k) :=
  ⟨k, hk, heq ▸ hp⟩

/-- Explicit prime concatenation witnesses for `1 ≤ n ≤ 10` (`k ∈ {1, 2}`). -/
theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  intro n hn1 hn10
  interval_cases n
  · exact witness_ok (k := 1) (p := 11) (by decide) (by decide) (by norm_num)
  · exact witness_ok (k := 2) (p := 421) (by decide) (by decide) (by norm_num)
  · exact witness_ok (k := 1) (p := 31) (by decide) (by decide) (by norm_num)
  · exact witness_ok (k := 1) (p := 41) (by decide) (by decide) (by norm_num)
  · exact witness_ok (k := 2) (p := 2551) (by decide) (by decide) (by norm_num)
  · exact witness_ok (k := 1) (p := 61) (by decide) (by decide) (by norm_num)
  · exact witness_ok (k := 1) (p := 71) (by decide) (by decide) (by norm_num)
  · exact witness_ok (k := 2) (p := 6481) (by decide) (by decide) (by norm_num)
  · exact witness_ok (k := 2) (p := 8191) (by decide) (by decide) (by norm_num)
  · exact witness_ok (k := 1) (p := 101) (by decide) (by decide) (by norm_num)
