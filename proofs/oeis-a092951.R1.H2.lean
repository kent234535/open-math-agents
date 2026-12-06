import OMAReductions.R_oeis_a092951_R1

/-!
# Proof of reduction step `oeis-a092951.R1.H2`

We prove `OMA.R_oeis_a092951_R1.H2`: if a finite set `s : Finset ℕ` contains a prime `p`,
then the supremum `(s.filter Nat.Prime).sup id` is nonzero.
-/

theorem OMA.solution : OMA.R_oeis_a092951_R1.H2 := by
  rintro s ⟨p, hps, hp⟩ hsup
  have hmem : p ∈ s.filter Nat.Prime := Finset.mem_filter.mpr ⟨hps, hp⟩
  have hle : p ≤ (s.filter Nat.Prime).sup id := Finset.le_sup (f := id) hmem
  rw [hsup] at hle
  have h2 : 2 ≤ p := hp.two_le
  omega
