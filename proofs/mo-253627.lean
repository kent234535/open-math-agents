import OMAStatements.S_mo_253627
import Mathlib

open scoped BigOperators

private theorem chooseSmall {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (S : Finset ι) :
    ∀ k ≤ S.card, ∃ T ⊆ S, T.card = k ∧
      (S.card : ℝ) * (∑ i ∈ T, f i) ≤ (k : ℝ) * ∑ i ∈ S, f i := by
  refine S.strongInductionOn ?_
  intro S ih k hk
  by_cases h0 : k = 0
  · subst k
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  by_cases he : k = S.card
  · subst k
    exact ⟨S, Finset.Subset.refl _, rfl, le_rfl⟩
  have hS : 0 < S.card := by omega
  obtain ⟨u, hu, hmax⟩ := S.exists_max_image f (Finset.card_pos.mp hS)
  let S' := S.erase u
  have hcard : S'.card + 1 = S.card := by
    change (S.erase u).card + 1 = S.card
    rw [Finset.card_erase_of_mem hu]
    omega
  have hcard' : (S'.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hcard
  have hk' : k ≤ S'.card := by omega
  obtain ⟨T, hTS', hTc, hT⟩ := ih S' (Finset.erase_ssubset hu) k hk'
  have hrem : (S.card : ℝ) * (∑ i ∈ S', f i) ≤ (S'.card : ℝ) * ∑ i ∈ S, f i := by
    have hs := Finset.sum_erase_add S f hu
    change (∑ i ∈ S', f i) + f u = ∑ i ∈ S, f i at hs
    have hbound : (∑ i ∈ S', f i) ≤ (S'.card : ℝ) * f u := calc
      _ ≤ ∑ _i ∈ S', f u := Finset.sum_le_sum (fun i hi => hmax i (Finset.mem_of_mem_erase hi))
      _ = _ := by simp [nsmul_eq_mul]
    rw [← hs, ← hcard']
    nlinarith only [hbound]
  refine ⟨T, hTS'.trans (Finset.erase_subset _ _), hTc, ?_⟩
  have hpos : (0 : ℝ) < S'.card := by
    exact_mod_cast (show 0 < S'.card by omega)
  have hL := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg S.card)
  have hR := mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg k)
  exact le_of_mul_le_mul_left (by nlinarith only [hL, hR]) hpos

private theorem consecutiveSum (k : ℕ) :
    (∑ j : Fin k, ((j.val : ℝ)+1)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_253627.main := by
  classical
  intro n m hm hmn A hrow hcol
  let i₀ : Fin n := ⟨0, by omega⟩
  let e := Equiv.ofBijective (A i₀) (hrow i₀)
  let c : Fin m ↪ Fin n := (Fin.castLEEmb hmn.le).trans e.symm.toEmbedding
  let C : Finset (Fin n) := Finset.univ.map c
  have hCc : C.card = m := by simp [C]
  let cost (i : Fin n) := ∑ j ∈ C, (((A i j).val : ℝ) + 1)
  have hfirst : cost i₀ = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    unfold cost C
    rw [Finset.sum_map]
    rw [← consecutiveSum m]
    apply Finset.sum_congr rfl
    intro j _
    have he : A i₀ (c j) = Fin.castLE hmn.le j := e.apply_symm_apply _
    rw [he]
    rfl
  have hcolsum (j : Fin n) :
      (∑ i : Fin n, (((A i j).val : ℝ) + 1)) = (n : ℝ) * ((n : ℝ)+1) / 2 := by
    rw [← consecutiveSum n]
    exact Fintype.sum_equiv (Equiv.ofBijective (fun i => A i j) (hcol j))
      (fun i => ((A i j).val : ℝ)+1) (fun i => (i.val : ℝ)+1) (fun _ => rfl)
  have htotal : (∑ i : Fin n, cost i) = (m : ℝ) * ((n : ℝ) * ((n : ℝ)+1) / 2) := by
    unfold cost
    rw [Finset.sum_comm]
    simp [hcolsum, hCc, nsmul_eq_mul]
  let S : Finset (Fin n) := Finset.univ.erase i₀
  have hi₀ : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hSc : S.card = n - 1 := by simp [S, Finset.card_erase_of_mem hi₀]
  have hrest : (∑ i ∈ S, cost i) = (m : ℝ) * ((n : ℝ) * ((n : ℝ)+1) / 2) - cost i₀ := by
    have h := Finset.sum_erase_add Finset.univ cost hi₀
    change (∑ i ∈ S, cost i) + cost i₀ = _ at h
    rw [htotal] at h
    linarith
  obtain ⟨T, hTsub, hTc, hT⟩ := chooseSmall cost S (m - 1) (by omega)
  have hiT : i₀ ∉ T := fun hin => (Finset.mem_erase.mp (hTsub hin)).1 rfl
  refine ⟨insert i₀ T, C, by rw [Finset.card_insert_of_notMem hiT, hTc]; omega, hCc, ?_⟩
  have hn : 1 ≤ n := by omega
  have hden : (0 : ℝ) < (n : ℝ)-1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    linarith
  rw [hSc, Nat.cast_sub hn, Nat.cast_sub hm, Nat.cast_one, hrest] at hT
  have hbound : (∑ i ∈ T, cost i) ≤
      ((m : ℝ)-1) * ((m : ℝ) * ((n : ℝ) * ((n : ℝ)+1) / 2) - cost i₀) / ((n : ℝ)-1) :=
    (le_div_iff₀ hden).mpr (by simpa [mul_comm] using hT)
  change (∑ i ∈ insert i₀ T, cost i) ≤ _
  rw [Finset.sum_insert hiT]
  calc
    _ ≤ cost i₀ + (((m : ℝ)-1) * ((m : ℝ) * ((n : ℝ) * ((n : ℝ)+1) / 2)
      - cost i₀)) / ((n : ℝ)-1) := by linarith only [hbound]
    _ = _ := by
      rw [hfirst]
      field_simp [ne_of_gt hden]
      <;> ring
