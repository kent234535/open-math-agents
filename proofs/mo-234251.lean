import OMAStatements.S_mo_234251
import Mathlib.Tactic

/-!
# Proof of MathOverflow 234251

Given `V : ℝ`, choose an integer `m ≥ 2` with `V < m`. For each `i : Fin m` with `i.val + 1 < m`,
let `B i` be the set of points `1 / (k * m + i + 3)` and `1 - 1 / (k * m + i + 3)` (`k : ℕ`).
All such points lie strictly in `(0, 1)` and are disjoint for distinct `i` by arithmetic mod `m`
(and left points lie below `1/2`, right points above `1/2`).
Define `A i = B i` for `i.val + 1 < m` and `A ⟨m - 1, _⟩ = [0, 1] \ ⋃ j, B j`.
Then `A` is a finite partition of `[0, 1]` whose every block has `sInf = 0` and `sSup = 1`,
yielding total oscillation `m > V`.
-/

namespace OMA.P234251

def B (m i : ℕ) : Set ℝ :=
  { x : ℝ | ∃ k : ℕ,
    x = 1 / ((k * m + i + 3 : ℕ) : ℝ) ∨ x = 1 - 1 / ((k * m + i + 3 : ℕ) : ℝ) }

lemma B_bounds {m i : ℕ} {x : ℝ} (hx : x ∈ B m i) : 0 < x ∧ x < 1 := by
  rcases hx with ⟨k, rfl | rfl⟩
  · have h3 : (3 : ℝ) ≤ (k * m + i + 3 : ℕ) := by exact_mod_cast Nat.le_add_left 3 (k * m + i)
    have hpos : (0 : ℝ) < (k * m + i + 3 : ℕ) := by linarith
    refine ⟨div_pos one_pos hpos, ?_⟩
    rw [div_lt_one hpos]
    linarith
  · have h3 : (3 : ℝ) ≤ (k * m + i + 3 : ℕ) := by exact_mod_cast Nat.le_add_left 3 (k * m + i)
    have hpos : (0 : ℝ) < (k * m + i + 3 : ℕ) := by linarith
    have hlt1 : 1 / ((k * m + i + 3 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hpos]
      linarith
    exact ⟨by linarith, by linarith [div_pos one_pos hpos]⟩

lemma B_disjoint {m i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) :
    Disjoint (B m i) (B m j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases hxi with ⟨k₁, rfl | rfl⟩ <;> rcases hxj with ⟨k₂, h2 | h2⟩
  · have hpos₁ : (0 : ℝ) < (k₁ * m + i + 3 : ℕ) := by positivity
    have hpos₂ : (0 : ℝ) < (k₂ * m + j + 3 : ℕ) := by positivity
    have hcast : ((k₁ * m + i + 3 : ℕ) : ℝ) = ((k₂ * m + j + 3 : ℕ) : ℝ) := by
      have h' := h2
      field_simp [hpos₁.ne', hpos₂.ne'] at h'
      linarith
    have hnat : k₁ * m + i + 3 = k₂ * m + j + 3 := by exact_mod_cast hcast
    have hmod : (k₁ * m + i) % m = (k₂ * m + j) % m := congrArg (· % m) (by omega : k₁ * m + i = k₂ * m + j)
    rw [Nat.mul_comm k₁, Nat.mul_comm k₂, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    exact hij hmod
  · have h13 : 1 / ((k₁ * m + i + 3 : ℕ) : ℝ) ≤ 1 / 3 := by
      have h3 : (3 : ℝ) ≤ (k₁ * m + i + 3 : ℕ) := by exact_mod_cast Nat.le_add_left 3 (k₁ * m + i)
      exact one_div_le_one_div_of_le (by norm_num) h3
    have h23 : (2 : ℝ) / 3 ≤ 1 - 1 / ((k₂ * m + j + 3 : ℕ) : ℝ) := by
      have h3 : (3 : ℝ) ≤ (k₂ * m + j + 3 : ℕ) := by exact_mod_cast Nat.le_add_left 3 (k₂ * m + j)
      have h' : 1 / ((k₂ * m + j + 3 : ℕ) : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) h3
      linarith
    linarith
  · have h13 : 1 / ((k₂ * m + j + 3 : ℕ) : ℝ) ≤ 1 / 3 := by
      have h3 : (3 : ℝ) ≤ (k₂ * m + j + 3 : ℕ) := by exact_mod_cast Nat.le_add_left 3 (k₂ * m + j)
      exact one_div_le_one_div_of_le (by norm_num) h3
    have h23 : (2 : ℝ) / 3 ≤ 1 - 1 / ((k₁ * m + i + 3 : ℕ) : ℝ) := by
      have h3 : (3 : ℝ) ≤ (k₁ * m + i + 3 : ℕ) := by exact_mod_cast Nat.le_add_left 3 (k₁ * m + i)
      have h' : 1 / ((k₁ * m + i + 3 : ℕ) : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) h3
      linarith
    linarith
  · have hpos₁ : (0 : ℝ) < (k₁ * m + i + 3 : ℕ) := by positivity
    have hpos₂ : (0 : ℝ) < (k₂ * m + j + 3 : ℕ) := by positivity
    have hcast : ((k₁ * m + i + 3 : ℕ) : ℝ) = ((k₂ * m + j + 3 : ℕ) : ℝ) := by
      have h' : 1 / ((k₁ * m + i + 3 : ℕ) : ℝ) = 1 / ((k₂ * m + j + 3 : ℕ) : ℝ) := by linarith
      field_simp [hpos₁.ne', hpos₂.ne'] at h'
      linarith
    have hnat : k₁ * m + i + 3 = k₂ * m + j + 3 := by exact_mod_cast hcast
    have hmod : (k₁ * m + i) % m = (k₂ * m + j) % m := congrArg (· % m) (by omega : k₁ * m + i = k₂ * m + j)
    rw [Nat.mul_comm k₁, Nat.mul_comm k₂, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    exact hij hmod

end OMA.P234251

theorem OMA.solution : type_of% @OMA.S_mo_234251.main := by
  intro V
  obtain ⟨m, hm⟩ := exists_nat_gt (max V 1)
  have hm2 : 2 ≤ m := by
    have h1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_right V 1) hm
    have h1n : 1 < m := by exact_mod_cast h1
    omega
  have hmV : V < m := lt_of_le_of_lt (le_max_left V 1) hm
  let A : Fin m → Set ℝ := fun i =>
    if i.val + 1 < m then OMA.P234251.B m i.val
    else Set.Icc (0 : ℝ) 1 \ ⋃ j : { j : Fin m // j.val + 1 < m }, OMA.P234251.B m j.1.val
  have hA_icc : ∀ i, A i ⊆ Set.Icc (0 : ℝ) 1 := by
    intro i x hx
    dsimp [A] at hx
    split_ifs at hx
    · have hb := OMA.P234251.B_bounds hx
      exact ⟨hb.1.le, hb.2.le⟩
    · exact hx.1
  have h0_mem : (0 : ℝ) ∈ A ⟨m - 1, by omega⟩ := by
    dsimp [A]
    have hnot : ¬ (m - 1 + 1 < m) := by omega
    rw [if_neg hnot]
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [Set.mem_iUnion]
    rintro ⟨j, hj⟩
    exact (OMA.P234251.B_bounds hj).1.ne' rfl
  have h1_mem : (1 : ℝ) ∈ A ⟨m - 1, by omega⟩ := by
    dsimp [A]
    have hnot : ¬ (m - 1 + 1 < m) := by omega
    rw [if_neg hnot]
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    simp only [Set.mem_iUnion]
    rintro ⟨j, hj⟩
    exact (OMA.P234251.B_bounds hj).2.ne rfl
  have hpart : OMA.S_mo_234251.IsPartition A := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val + 1 < m
      · refine ⟨1 / ((0 * m + i.val + 3 : ℕ) : ℝ), ?_⟩
        dsimp [A]
        rw [if_pos hi]
        exact ⟨0, Or.inl rfl⟩
      · have hval : i.val = m - 1 := by have := i.isLt; omega
        have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext hval
        rw [hieq]
        exact ⟨0, h0_mem⟩
    · intro i j hij
      by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
      · dsimp [A]
        rw [if_pos hi, if_pos hj]
        exact OMA.P234251.B_disjoint i.isLt j.isLt (fun h => hij (Fin.ext h))
      · dsimp [A]
        rw [if_pos hi, if_neg hj, Set.disjoint_left]
        intro x hxi hxj
        apply hxj.2
        exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
      · dsimp [A]
        rw [if_neg hi, if_pos hj, Set.disjoint_left]
        intro x hxi hxj
        apply hxi.2
        exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
      · exact absurd (Fin.ext (by omega : i.val = j.val)) hij
    · apply Set.Subset.antisymm
      · exact Set.iUnion_subset hA_icc
      · intro x hx
        by_cases hB : ∃ j : { j : Fin m // j.val + 1 < m }, x ∈ OMA.P234251.B m j.1.val
        · obtain ⟨⟨j, hj⟩, hxj⟩ := hB
          refine Set.mem_iUnion.mpr ⟨j, ?_⟩
          dsimp [A]
          rw [if_pos hj]
          exact hxj
        · refine Set.mem_iUnion.mpr ⟨⟨m - 1, by omega⟩, ?_⟩
          dsimp [A]
          have hnot : ¬ (m - 1 + 1 < m) := by omega
          rw [if_neg hnot]
          refine ⟨hx, ?_⟩
          simpa only [Set.mem_iUnion] using hB
  have hosc : ∀ i, sSup (A i) - sInf (A i) = 1 := by
    intro i
    have hbdd_above : BddAbove (A i) := ⟨1, fun x hx => (hA_icc i hx).2⟩
    have hbdd_below : BddBelow (A i) := ⟨0, fun x hx => (hA_icc i hx).1⟩
    have hne : (A i).Nonempty := hpart.1 i
    have hsup_le : sSup (A i) ≤ 1 := csSup_le hne fun x hx => (hA_icc i hx).2
    have hinf_ge : 0 ≤ sInf (A i) := le_csInf hne fun x hx => (hA_icc i hx).1
    have hsup_ge : 1 ≤ sSup (A i) := by
      by_cases hi : i.val + 1 < m
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        have hm1 : 1 ≤ m := by omega
        have hkD : (k : ℝ) < (k * m + i.val + 3 : ℕ) := by
          have hk_le : k ≤ k * m := Nat.le_mul_of_pos_right k hm1
          exact_mod_cast (by omega : k < k * m + i.val + 3)
        have hDpos : (0 : ℝ) < (k * m + i.val + 3 : ℕ) := by positivity
        have h1D : 1 / ((k * m + i.val + 3 : ℕ) : ℝ) < ε := by
          have hlt : 1 / ε < (k * m + i.val + 3 : ℕ) := lt_trans hk hkD
          exact (div_lt_iff₀ hDpos).mpr (by
            have h1 : 1 < ((k * m + i.val + 3 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
            linarith)
        have hx_mem : 1 - 1 / ((k * m + i.val + 3 : ℕ) : ℝ) ∈ A i := by
          dsimp [A]
          rw [if_pos hi]
          exact ⟨k, Or.inr rfl⟩
        have hle := le_csSup hbdd_above hx_mem
        linarith
      · have hval : i.val = m - 1 := by have := i.isLt; omega
        have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext hval
        rw [← hieq] at h1_mem
        exact le_csSup hbdd_above h1_mem
    have hinf_le : sInf (A i) ≤ 0 := by
      by_cases hi : i.val + 1 < m
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        have hm1 : 1 ≤ m := by omega
        have hkD : (k : ℝ) < (k * m + i.val + 3 : ℕ) := by
          have hk_le : k ≤ k * m := Nat.le_mul_of_pos_right k hm1
          exact_mod_cast (by omega : k < k * m + i.val + 3)
        have hDpos : (0 : ℝ) < (k * m + i.val + 3 : ℕ) := by positivity
        have h1D : 1 / ((k * m + i.val + 3 : ℕ) : ℝ) < ε := by
          have hlt : 1 / ε < (k * m + i.val + 3 : ℕ) := lt_trans hk hkD
          exact (div_lt_iff₀ hDpos).mpr (by
            have h1 : 1 < ((k * m + i.val + 3 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
            linarith)
        have hx_mem : 1 / ((k * m + i.val + 3 : ℕ) : ℝ) ∈ A i := by
          dsimp [A]
          rw [if_pos hi]
          exact ⟨k, Or.inl rfl⟩
        have hle := csInf_le hbdd_below hx_mem
        linarith
      · have hval : i.val = m - 1 := by have := i.isLt; omega
        have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext hval
        rw [← hieq] at h0_mem
        exact csInf_le hbdd_below h0_mem
    linarith
  refine ⟨m, A, hpart, ?_⟩
  simp only [hosc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact hmV
