import OMAStatements.S_mo_230455
import Mathlib

/-!
# Hoffman–Wielandt perturbation inequality for normal complex matrices

We prove `OMA.S_mo_230455.main` by unitary invariance of the Frobenius norm
(`W = Uᴴ * V` reduces the difference to `∑ i j, ‖W i j‖^2 * ‖lams i - ν j‖^2`),
followed by Birkhoff-type cycle elimination on the doubly stochastic matrix
`B i j = ‖W i j‖^2` to extract a permutation `π` with at most the weighted sum.
-/

namespace OMA.P_mo_230455

open Matrix

private lemma mul_star_self_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [show star z = (starRingEnd ℂ) z from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_eq]

private lemma frobeniusSq_eq_trace_re {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ((OMA.S_mo_230455.frobeniusSq A : ℝ) : ℂ) = (A * Aᴴ).trace := by
  simp only [OMA.S_mo_230455.frobeniusSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_pow]
  exact (mul_star_self_eq (A i j)).symm

private lemma frobeniusSq_mul_left {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℂ)
    (hU : OMA.S_mo_230455.UnitaryMatrix U) :
    OMA.S_mo_230455.frobeniusSq (U * A) = OMA.S_mo_230455.frobeniusSq A := by
  apply Complex.ofReal_injective
  rw [frobeniusSq_eq_trace_re, frobeniusSq_eq_trace_re]
  calc
    (U * A * (U * A)ᴴ).trace
        = (U * (A * Aᴴ) * Uᴴ).trace := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = (Uᴴ * (U * (A * Aᴴ))).trace := Matrix.trace_mul_comm (U * (A * Aᴴ)) Uᴴ
    _ = ((Uᴴ * U) * (A * Aᴴ)).trace := by rw [← Matrix.mul_assoc]
    _ = (A * Aᴴ).trace := by rw [hU.1, Matrix.one_mul]

private lemma frobeniusSq_mul_right {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℂ)
    (hV : OMA.S_mo_230455.UnitaryMatrix V) :
    OMA.S_mo_230455.frobeniusSq (A * V) = OMA.S_mo_230455.frobeniusSq A := by
  apply Complex.ofReal_injective
  rw [frobeniusSq_eq_trace_re, frobeniusSq_eq_trace_re]
  calc
    (A * V * (A * V)ᴴ).trace
        = (A * ((V * Vᴴ) * Aᴴ)).trace := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (A * Aᴴ).trace := by rw [hV.2, Matrix.one_mul]

private lemma unitary_conjTranspose {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : OMA.S_mo_230455.UnitaryMatrix U) : OMA.S_mo_230455.UnitaryMatrix Uᴴ := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.conjTranspose_conjTranspose] using hU.2
  · simpa [Matrix.conjTranspose_conjTranspose] using hU.1

private lemma unitary_mul {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℂ}
    (hU : OMA.S_mo_230455.UnitaryMatrix U) (hV : OMA.S_mo_230455.UnitaryMatrix V) :
    OMA.S_mo_230455.UnitaryMatrix (U * V) := by
  refine ⟨?_, ?_⟩
  · calc
      (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = Vᴴ * 1 * V := by rw [hU.1]
      _ = 1 := by simpa using hV.1
  · calc
      (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by rw [hV.2]
      _ = 1 := by simpa using hU.2

private def DoublyStochastic {n : ℕ} (B : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ B i j) ∧ (∀ i, ∑ j, B i j = 1) ∧ (∀ j, ∑ i, B i j = 1)

private lemma ds_le_one {n : ℕ} {B : Fin n → Fin n → ℝ} (hB : DoublyStochastic B)
    (i j : Fin n) : B i j ≤ 1 := by
  calc
    B i j ≤ ∑ j', B i j' := Finset.single_le_sum (fun j' _ => hB.1 i j') (Finset.mem_univ j)
    _ = 1 := hB.2.1 i

private noncomputable def fracFinset {n : ℕ} (B : Fin n → Fin n → ℝ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => 0 < B p.1 p.2 ∧ B p.1 p.2 < 1

private lemma ds_zero_frac_perm {n : ℕ} {B : Fin n → Fin n → ℝ} (hB : DoublyStochastic B)
    (h0 : fracFinset B = ∅) (c : Fin n → Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), ∑ i, c i (π i) ≤ ∑ i, ∑ j, B i j * c i j := by
  have h01 : ∀ i j, B i j = 0 ∨ B i j = 1 := by
    intro i j
    have hnot : ¬ (0 < B i j ∧ B i j < 1) := by
      intro hlt
      have hmem : (i, j) ∈ fracFinset B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [h0] at hmem
      exact Finset.notMem_empty _ hmem
    have hge := hB.1 i j
    have hle := ds_le_one hB i j
    rcases eq_or_lt_of_le hge with h | h
    · exact Or.inl h.symm
    · rcases eq_or_lt_of_le hle with h1 | h1
      · exact Or.inr h1
      · exact False.elim (hnot ⟨h, h1⟩)
  have hrow_uniq : ∀ i j₁ j₂, B i j₁ = 1 → B i j₂ = 1 → j₁ = j₂ := by
    intro i j₁ j₂ h1 h2
    by_contra hne
    have hsum_le : B i j₁ + B i j₂ ≤ ∑ j, B i j := by
      have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hB.1 i j
      rw [Finset.sum_pair hne] at hle
      exact hle
    linarith [hB.2.1 i]
  have hrow_ex : ∀ i, ∃ j, B i j = 1 := by
    intro i
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ j, B i j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases h01 i j with hz | ho
      · exact hz
      · exact False.elim (hnone j ho)
    linarith [hB.2.1 i]
  have hcol_ex : ∀ j, ∃ i, B i j = 1 := by
    intro j
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ i, B i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases h01 i j with hz | ho
      · exact hz
      · exact False.elim (hnone i ho)
    linarith [hB.2.2 j]
  let πFun : Fin n → Fin n := fun i => Classical.choose (hrow_ex i)
  have hπFun : ∀ i, B i (πFun i) = 1 := fun i => Classical.choose_spec (hrow_ex i)
  have hsurj : Function.Surjective πFun := by
    intro j
    obtain ⟨i, hi⟩ := hcol_ex j
    exact ⟨i, hrow_uniq i (πFun i) j (hπFun i) hi⟩
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective πFun ((Fintype.bijective_iff_surjective_and_card πFun).mpr ⟨hsurj, rfl⟩)
  refine ⟨π, le_of_eq ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  have hπi : B i (π i) = 1 := hπFun i
  rw [Finset.sum_eq_single (π i)]
  · simp [hπi]
  · intro j _ hj
    rcases h01 i j with hz | ho
    · simp [hz]
    · exact False.elim (hj (hrow_uniq i j (π i) ho hπi))
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma exists_frac_col {n : ℕ} {B : Fin n → Fin n → ℝ} (hB : DoublyStochastic B)
    (i j : Fin n) (h : 0 < B i j ∧ B i j < 1) :
    ∃ j' ≠ j, 0 < B i j' ∧ B i j' < 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ j' ≠ j, B i j' = 0 := by
    intro j' hj'
    have hle : B i j' ≤ 1 := ds_le_one hB i j'
    have hge : 0 ≤ B i j' := hB.1 i j'
    have hnot := hnone j' hj'
    rcases eq_or_lt_of_le hge with hz | hpos
    · exact hz.symm
    · have hge1 : 1 ≤ B i j' := hnot hpos
      have h1 : B i j' = 1 := le_antisymm hle hge1
      have hsum_le : B i j + B i j' ≤ ∑ x, B i x := by
        have hle' := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({j, j'} : Finset (Fin n))) fun x _ _ => hB.1 i x
        rw [Finset.sum_pair hj'.symm] at hle'
        exact hle'
      linarith [hB.2.1 i]
  have hsum : ∑ x, B i x = B i j := by
    rw [Finset.sum_eq_single j]
    · intro j' _ hj'
      exact hzero j' hj'
    · intro hm
      exact False.elim (hm (Finset.mem_univ _))
  linarith [hB.2.1 i]

private lemma exists_frac_row {n : ℕ} {B : Fin n → Fin n → ℝ} (hB : DoublyStochastic B)
    (i j : Fin n) (h : 0 < B i j ∧ B i j < 1) :
    ∃ i' ≠ i, 0 < B i' j ∧ B i' j < 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ i' ≠ i, B i' j = 0 := by
    intro i' hi'
    have hle : B i' j ≤ 1 := ds_le_one hB i' j
    have hge : 0 ≤ B i' j := hB.1 i' j
    have hnot := hnone i' hi'
    rcases eq_or_lt_of_le hge with hz | hpos
    · exact hz.symm
    · have hge1 : 1 ≤ B i' j := hnot hpos
      have h1 : B i' j = 1 := le_antisymm hle hge1
      have hsum_le : B i j + B i' j ≤ ∑ x, B x j := by
        have hle' := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, i'} : Finset (Fin n))) fun x _ _ => hB.1 x j
        rw [Finset.sum_pair hi'.symm] at hle'
        exact hle'
      linarith [hB.2.2 j]
  have hsum : ∑ x, B x j = B i j := by
    rw [Finset.sum_eq_single i]
    · intro i' _ hi'
      exact hzero i' hi'
    · intro hm
      exact False.elim (hm (Finset.mem_univ _))
  linarith [hB.2.2 j]

private lemma ds_exists_cycle_delta {n : ℕ} {B : Fin n → Fin n → ℝ} (hB : DoublyStochastic B)
    (hne : (fracFinset B).Nonempty) :
    ∃ δ : Fin n → Fin n → ℝ,
      (∀ i j, δ i j = 0 ∨ δ i j = 1 ∨ δ i j = -1) ∧
      (∀ i j, δ i j ≠ 0 → 0 < B i j ∧ B i j < 1) ∧
      (∃ i j, δ i j ≠ 0) ∧
      (∀ i, ∑ j, δ i j = 0) ∧
      (∀ j, ∑ i, δ i j = 0) := by
  obtain ⟨⟨i₀, j₀⟩, h0mem⟩ := hne
  have h0frac : 0 < B i₀ j₀ ∧ B i₀ j₀ < 1 := (Finset.mem_filter.mp h0mem).2
  let stepFn : (p : Fin n × Fin n) → (0 < B p.1 p.2 ∧ B p.1 p.2 < 1) →
      {q : Fin n × Fin n × Fin n //
        q.1 ≠ p.1 ∧ q.2.1 ≠ p.2 ∧
        (0 < B p.1 q.2.1 ∧ B p.1 q.2.1 < 1) ∧
        (0 < B q.1 q.2.1 ∧ B q.1 q.2.1 < 1) ∧
        q.2.2 = q.2.1} := fun p hp => by
    let j' := Classical.choose (exists_frac_col hB p.1 p.2 hp)
    have hj' : j' ≠ p.2 ∧ 0 < B p.1 j' ∧ B p.1 j' < 1 :=
      Classical.choose_spec (exists_frac_col hB p.1 p.2 hp)
    let i' := Classical.choose (exists_frac_row hB p.1 j' hj'.2)
    have hi' : i' ≠ p.1 ∧ 0 < B i' j' ∧ B i' j' < 1 :=
      Classical.choose_spec (exists_frac_row hB p.1 j' hj'.2)
    exact ⟨⟨i', j', j'⟩, hi'.1, hj'.1, hj'.2, hi'.2, rfl⟩
  let seq : ℕ → {p : Fin n × Fin n // 0 < B p.1 p.2 ∧ B p.1 p.2 < 1} :=
    Nat.rec ⟨(i₀, j₀), h0frac⟩ fun _ cur =>
      let q := stepFn cur.1 cur.2
      ⟨(q.1.1, q.1.2.1), q.2.2.2.2.1⟩
  let mid : ℕ → Fin n := fun t => (seq (t + 1)).1.2
  have hmid_frac : ∀ t, 0 < B (seq t).1.1 (mid t) ∧ B (seq t).1.1 (mid t) < 1 := fun t => by
    dsimp [mid, seq]
    exact (stepFn (seq t).1 (seq t).2).2.2.2.1
  have hmid_ne : ∀ t, mid t ≠ (seq t).1.2 := fun t => by
    dsimp [mid, seq]
    exact (stepFn (seq t).1 (seq t).2).2.2.1
  have hrow_ne : ∀ t, (seq (t + 1)).1.1 ≠ (seq t).1.1 := fun t => by
    dsimp [seq]
    exact (stepFn (seq t).1 (seq t).2).2.1
  let v : ℕ → Fin n ⊕ Fin n := fun k =>
    if k % 2 = 0 then Sum.inl (seq (k / 2)).1.1 else Sum.inr (mid (k / 2))
  have hv_even : ∀ t, v (2 * t) = Sum.inl (seq t).1.1 := fun t => by
    simp [v]
  have hv_odd : ∀ t, v (2 * t + 1) = Sum.inr (mid t) := fun t => by
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    have hdiv : (2 * t + 1) / 2 = t := by omega
    simp [v, hmod, hdiv]
  have hv_step2 : ∀ k, v (k + 2) ≠ v k := by
    intro k
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [show t + t = 2 * t by omega, hv_even, show 2 * t + 2 = 2 * (t + 1) by omega, hv_even]
      intro h
      exact hrow_ne t (Sum.inl.inj h)
    · rw [hv_odd, show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega, hv_odd]
      intro h
      exact hmid_ne (t + 1) (Sum.inr.inj h)
  have hex_rep : ∃ b, ∃ a < b, v a = v b := by
    have hnotinj : ¬ Function.Injective v :=
      not_injective_infinite_finite v
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨x, y, hxy, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨y, x, hlt, hxy⟩
    · exact ⟨x, y, hgt, hxy.symm⟩
  let b := Nat.find hex_rep
  have hb_spec : ∃ a < b, v a = v b := Nat.find_spec hex_rep
  obtain ⟨a, hab, hvab⟩ := hb_spec
  have hv_inj : ∀ k₁ < b, ∀ k₂ < b, v k₁ = v k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ hveq
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact Nat.find_min hex_rep hk₂ ⟨k₁, hlt, hveq⟩
    · exact Nat.find_min hex_rep hk₁ ⟨k₂, hgt, hveq.symm⟩
  have ha_step2 : a + 2 ≠ b := fun h => by
    rw [← h] at hvab
    exact hv_step2 a hvab.symm
  have hparity : a % 2 = b % 2 := by
    rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · rw [ha0, hb0]
    · exfalso
      rw [show a = 2 * (a / 2) by omega, show b = 2 * (b / 2) + 1 by omega,
        hv_even, hv_odd] at hvab
      cases hvab
    · exfalso
      rw [show a = 2 * (a / 2) + 1 by omega, show b = 2 * (b / 2) by omega,
        hv_odd, hv_even] at hvab
      cases hvab
    · rw [ha1, hb1]
  have hab4 : a + 4 ≤ b := by omega
  let e : ℕ → Fin n × Fin n := fun k =>
    if k % 2 = 0 then ((seq (k / 2)).1.1, mid (k / 2))
    else ((seq (k / 2 + 1)).1.1, mid (k / 2))
  have he_frac : ∀ k, 0 < B (e k).1 (e k).2 ∧ B (e k).1 (e k).2 < 1 := by
    intro k
    dsimp [e]
    split_ifs
    · exact hmid_frac (k / 2)
    · exact (seq (k / 2 + 1)).2
  have he_vert : ∀ k,
      (k % 2 = 0 → v k = Sum.inl (e k).1 ∧ v (k + 1) = Sum.inr (e k).2) ∧
      (k % 2 ≠ 0 → v (k + 1) = Sum.inl (e k).1 ∧ v k = Sum.inr (e k).2) := by
    intro k
    constructor
    · intro hk
      obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
      simp [e, hv_even, hv_odd]
    · intro hk
      obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
      have hmod : (2 * t + 1) % 2 = 1 := by omega
      have hdiv : (2 * t + 1) / 2 = t := by omega
      simp [e, hmod, hdiv, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, hv_even, hv_odd]
  have he_inj : ∀ k₁ ∈ Finset.Ico a b, ∀ k₂ ∈ Finset.Ico a b, e k₁ = e k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Ico] at hk₁ hk₂
    rcases Nat.mod_two_eq_zero_or_one k₁ with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one k₂ with h2 | h2
    · have hv1 := ((he_vert k₁).1 h1).1
      have hv2 := ((he_vert k₂).1 h2).1
      have hveq : v k₁ = v k₂ := by rw [hv1, hv2, heq]
      exact hv_inj k₁ hk₁.2 k₂ hk₂.2 hveq
    · exfalso
      have hv1 := (he_vert k₁).1 h1
      have hv2 := (he_vert k₂).2 (by omega)
      have hvL : v k₁ = v (k₂ + 1) := by rw [hv1.1, hv2.1, heq]
      have hvR : v (k₁ + 1) = v k₂ := by rw [hv1.2, hv2.2, heq]
      rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp hk₂.2) with hk2_lt | hk2_eq
      · have hkk : k₁ = k₂ + 1 := hv_inj k₁ hk₁.2 (k₂ + 1) hk2_lt hvL
        rw [hkk] at hvR
        exact hv_step2 k₂ hvR
      · have hk1_eq : k₁ = a := by
          rw [hk2_eq] at hvL
          exact hv_inj k₁ hk₁.2 a (by omega) (hvL.trans hvab.symm)
        rw [hk1_eq] at hvR
        have hk2_eq' : k₂ = b - 1 := by omega
        have hlt1 : a + 1 < b := by omega
        have hlt2 : k₂ < b := hk₂.2
        have hseq := hv_inj (a + 1) hlt1 k₂ hlt2 hvR
        omega
    · exfalso
      have hv1 := (he_vert k₁).2 (by omega)
      have hv2 := (he_vert k₂).1 h2
      have hvL : v k₂ = v (k₁ + 1) := by rw [hv2.1, hv1.1, heq]
      have hvR : v (k₂ + 1) = v k₁ := by rw [hv2.2, hv1.2, heq]
      rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp hk₁.2) with hk1_lt | hk1_eq
      · have hkk : k₂ = k₁ + 1 := hv_inj k₂ hk₂.2 (k₁ + 1) hk1_lt hvL
        rw [hkk] at hvR
        exact hv_step2 k₁ hvR
      · have hk2_eq : k₂ = a := by
          rw [hk1_eq] at hvL
          exact hv_inj k₂ hk₂.2 a (by omega) (hvL.trans hvab.symm)
        rw [hk2_eq] at hvR
        have hlt1 : a + 1 < b := by omega
        have hlt2 : k₁ < b := hk₁.2
        have hseq := hv_inj (a + 1) hlt1 k₁ hlt2 hvR
        omega
    · have hv1 := ((he_vert k₁).2 (by omega)).2
      have hv2 := ((he_vert k₂).2 (by omega)).2
      have hveq : v k₁ = v k₂ := by rw [hv1, hv2, heq]
      exact hv_inj k₁ hk₁.2 k₂ hk₂.2 hveq
  let w : ℕ → ℝ := fun k => if k % 2 = 0 then 1 else -1
  let δ : Fin n → Fin n → ℝ := fun i j =>
    ∑ k ∈ Finset.Ico a b, if e k = (i, j) then w k else 0
  refine ⟨δ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases hex : ∃ k ∈ Finset.Ico a b, e k = (i, j)
    · rcases hex with ⟨k₀, hk₀, hek₀⟩
      have hsum : δ i j = w k₀ := by
        dsimp [δ]
        rw [Finset.sum_eq_single k₀]
        · simp [hek₀]
        · intro k hk hkne
          have hene : e k ≠ (i, j) := fun h => hkne (he_inj k hk k₀ hk₀ (h.trans hek₀.symm))
          simp [hene]
        · intro hmem
          exact False.elim (hmem hk₀)
      rw [hsum]
      dsimp [w]
      split_ifs <;> simp
    · push Not at hex
      have hsum : δ i j = 0 := by
        dsimp [δ]
        refine Finset.sum_eq_zero fun k hk => ?_
        simp [hex k hk]
      simp [hsum]
  · intro i j hne0
    by_contra hnot
    have hzero : δ i j = 0 := by
      dsimp [δ]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hek
      · exfalso
        apply hnot
        simpa [hek] using he_frac k
      · rfl
    exact hne0 hzero
  · refine ⟨(e a).1, (e a).2, ?_⟩
    have ha_mem : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hab⟩
    have hsum : δ (e a).1 (e a).2 = w a := by
      dsimp [δ]
      rw [Finset.sum_eq_single a]
      · simp
      · intro k hk hkne
        have hene : e k ≠ ((e a).1, (e a).2) := fun h =>
          hkne (he_inj k hk a ha_mem (by simpa using h))
        simp [hene]
      · intro hmem
        exact False.elim (hmem ha_mem)
    rw [hsum]
    dsimp [w]
    split_ifs <;> norm_num
  · intro i
    dsimp [δ]
    rw [Finset.sum_comm]
    have hterm : ∀ k ∈ Finset.Ico a b,
        (∑ j : Fin n, if e k = (i, j) then w k else 0) =
          (if v k = Sum.inl i then (1 : ℝ) else 0) -
            (if v (k + 1) = Sum.inl i then (1 : ℝ) else 0) := by
      intro k _
      have hsumj : (∑ j : Fin n, if e k = (i, j) then w k else 0) =
          if (e k).1 = i then w k else 0 := by
        by_cases hi : (e k).1 = i
        · rw [if_pos hi, Finset.sum_eq_single (e k).2]
          · simp [Prod.ext_iff, hi]
          · intro j _ hj
            simp [Prod.ext_iff, hj.symm]
          · intro hm
            exact False.elim (hm (Finset.mem_univ _))
        · rw [if_neg hi]
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [Prod.ext_iff, hi]
      rw [hsumj]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hvk := (he_vert k).1 hk0
        have hvk_inr : v (k + 1) ≠ Sum.inl i := by rw [hvk.2]; intro h; cases h
        rw [if_neg hvk_inr, sub_zero, hvk.1]
        by_cases h : (e k).1 = i <;> simp [w, hk0, h]
      · have hvk := (he_vert k).2 (by omega)
        have hvk_inr : v k ≠ Sum.inl i := by rw [hvk.2]; intro h; cases h
        rw [if_neg hvk_inr, zero_sub, hvk.1]
        by_cases h : (e k).1 = i <;> simp [w, hk1, h]
    rw [Finset.sum_congr rfl hterm]
    have htel : ∀ a' b', a' ≤ b' →
        (∑ k ∈ Finset.Ico a' b',
          ((if v k = Sum.inl i then (1 : ℝ) else 0) -
            (if v (k + 1) = Sum.inl i then (1 : ℝ) else 0))) =
          (if v a' = Sum.inl i then (1 : ℝ) else 0) -
            (if v b' = Sum.inl i then (1 : ℝ) else 0) := by
      intro a' b' hle
      induction b', hle using Nat.le_induction with
      | base => simp
      | succ b' hle ih => rw [Finset.sum_Ico_succ_top hle, ih]; ring
    rw [htel a b hab.le, hvab, sub_self]
  · intro j
    dsimp [δ]
    rw [Finset.sum_comm]
    have hterm : ∀ k ∈ Finset.Ico a b,
        (∑ i : Fin n, if e k = (i, j) then w k else 0) =
          (if v (k + 1) = Sum.inr j then (1 : ℝ) else 0) -
            (if v k = Sum.inr j then (1 : ℝ) else 0) := by
      intro k _
      have hsumi : (∑ i : Fin n, if e k = (i, j) then w k else 0) =
          if (e k).2 = j then w k else 0 := by
        by_cases hj : (e k).2 = j
        · rw [if_pos hj, Finset.sum_eq_single (e k).1]
          · simp [Prod.ext_iff, hj]
          · intro i _ hi
            simp [Prod.ext_iff, hi.symm]
          · intro hm
            exact False.elim (hm (Finset.mem_univ _))
        · rw [if_neg hj]
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [Prod.ext_iff, hj]
      rw [hsumi]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hvk := (he_vert k).1 hk0
        have hvk_inl : v k ≠ Sum.inr j := by rw [hvk.1]; intro h; cases h
        rw [if_neg hvk_inl, sub_zero, hvk.2]
        by_cases h : (e k).2 = j <;> simp [w, hk0, h]
      · have hvk := (he_vert k).2 (by omega)
        have hvk_inl : v (k + 1) ≠ Sum.inr j := by rw [hvk.1]; intro h; cases h
        rw [if_neg hvk_inl, zero_sub, hvk.2]
        by_cases h : (e k).2 = j <;> simp [w, hk1, h]
    rw [Finset.sum_congr rfl hterm]
    have htel : ∀ a' b', a' ≤ b' →
        (∑ k ∈ Finset.Ico a' b',
          ((if v (k + 1) = Sum.inr j then (1 : ℝ) else 0) -
            (if v k = Sum.inr j then (1 : ℝ) else 0))) =
          (if v b' = Sum.inr j then (1 : ℝ) else 0) -
            (if v a' = Sum.inr j then (1 : ℝ) else 0) := by
      intro a' b' hle
      induction b', hle using Nat.le_induction with
      | base => simp
      | succ b' hle ih => rw [Finset.sum_Ico_succ_top hle, ih]; ring
    rw [htel a b hab.le, hvab, sub_self]

private lemma ds_perm_bound_aux {n : ℕ} (c : Fin n → Fin n → ℝ) :
    ∀ k : ℕ, ∀ B : Fin n → Fin n → ℝ,
      (fracFinset B).card ≤ k → DoublyStochastic B →
      ∃ π : Equiv.Perm (Fin n), ∑ i, c i (π i) ≤ ∑ i, ∑ j, B i j * c i j := by
  intro k
  induction k with
  | zero =>
      intro B hk hB
      have h0 : fracFinset B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      exact ds_zero_frac_perm hB h0 c
  | succ k ih =>
      intro B hk hB
      by_cases hempty : fracFinset B = ∅
      · exact ds_zero_frac_perm hB hempty c
      · have hne : (fracFinset B).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨δ, hδ01, hδsupp, ⟨i₀, j₀, hδne⟩, hδrow, hδcol⟩ := ds_exists_cycle_delta hB hne
        let margin1 : Fin n × Fin n → ℝ := fun p =>
          if δ p.1 p.2 = -1 then B p.1 p.2
          else if δ p.1 p.2 = 1 then 1 - B p.1 p.2
          else 1
        let margin2 : Fin n × Fin n → ℝ := fun p =>
          if δ p.1 p.2 = 1 then B p.1 p.2
          else if δ p.1 p.2 = -1 then 1 - B p.1 p.2
          else 1
        let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => δ p.1 p.2 ≠ 0
        have hSne : S.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδne⟩⟩
        have hm1_pos : ∀ p ∈ S, 0 < margin1 p := by
          intro p hp
          have hpne : δ p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
          have hfp := hδsupp p.1 p.2 hpne
          dsimp [margin1]
          rcases hδ01 p.1 p.2 with h0 | h1 | hm1
          · exact False.elim (hpne h0)
          · rw [if_neg (by norm_num [h1]), if_pos h1]; linarith
          · rw [if_pos hm1]; linarith
        have hm2_pos : ∀ p ∈ S, 0 < margin2 p := by
          intro p hp
          have hpne : δ p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
          have hfp := hδsupp p.1 p.2 hpne
          dsimp [margin2]
          rcases hδ01 p.1 p.2 with h0 | h1 | hm1
          · exact False.elim (hpne h0)
          · rw [if_pos h1]; linarith
          · rw [if_neg (by norm_num [hm1]), if_pos hm1]; linarith
        let ε₁ := S.inf' hSne margin1
        let ε₂ := S.inf' hSne margin2
        obtain ⟨p₁, hp₁S, hp₁eq⟩ := Finset.exists_mem_eq_inf' hSne margin1
        obtain ⟨p₂, hp₂S, hp₂eq⟩ := Finset.exists_mem_eq_inf' hSne margin2
        have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; rw [hp₁eq]; exact hm1_pos p₁ hp₁S
        have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; rw [hp₂eq]; exact hm2_pos p₂ hp₂S
        have hε₁_le : ∀ p ∈ S, ε₁ ≤ margin1 p := fun p hp => Finset.inf'_le margin1 hp
        have hε₂_le : ∀ p ∈ S, ε₂ ≤ margin2 p := fun p hp => Finset.inf'_le margin2 hp
        let B₁ : Fin n → Fin n → ℝ := fun i j => B i j + ε₁ * δ i j
        let B₂ : Fin n → Fin n → ℝ := fun i j => B i j - ε₂ * δ i j
        have hB₁_ds : DoublyStochastic B₁ := by
          refine ⟨?_, ?_, ?_⟩
          · intro i j
            dsimp [B₁]
            rcases hδ01 i j with h0 | h1 | hm1
            · rw [h0, mul_zero, add_zero]; exact hB.1 i j
            · rw [h1, mul_one]; linarith [hB.1 i j]
            · have hm := hε₁_le (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by norm_num [hm1]⟩)
              dsimp [margin1] at hm
              rw [if_pos hm1] at hm
              rw [hm1]; linarith
          · intro i
            simp only [B₁, Finset.sum_add_distrib, ← Finset.mul_sum, hδrow i, mul_zero,
              add_zero, hB.2.1 i]
          · intro j
            simp only [B₁, Finset.sum_add_distrib, ← Finset.mul_sum, hδcol j, mul_zero,
              add_zero, hB.2.2 j]
        have hB₂_ds : DoublyStochastic B₂ := by
          refine ⟨?_, ?_, ?_⟩
          · intro i j
            dsimp [B₂]
            rcases hδ01 i j with h0 | h1 | hm1
            · rw [h0, mul_zero, sub_zero]; exact hB.1 i j
            · have hm := hε₂_le (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by norm_num [h1]⟩)
              dsimp [margin2] at hm
              rw [if_pos h1] at hm
              rw [h1]; linarith
            · rw [hm1]; linarith [hB.1 i j]
          · intro i
            simp only [B₂, Finset.sum_sub_distrib, ← Finset.mul_sum, hδrow i, mul_zero,
              sub_zero, hB.2.1 i]
          · intro j
            simp only [B₂, Finset.sum_sub_distrib, ← Finset.mul_sum, hδcol j, mul_zero,
              sub_zero, hB.2.2 j]
        have hfrac_sub₁ : fracFinset B₁ ⊂ fracFinset B := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hδsupp p₁.1 p₁.2 (Finset.mem_filter.mp hp₁S).2⟩, ?_⟩
            intro hmem
            have hlt := (Finset.mem_filter.mp hmem).2
            have hp₁ne : δ p₁.1 p₁.2 ≠ 0 := (Finset.mem_filter.mp hp₁S).2
            dsimp [B₁, ε₁] at hlt
            rw [hp₁eq] at hlt
            dsimp [margin1] at hlt
            rcases hδ01 p₁.1 p₁.2 with h0 | h1 | hm1
            · exact hp₁ne h0
            · rw [if_neg (by norm_num [h1]), if_pos h1, h1] at hlt; linarith
            · rw [if_pos hm1, hm1] at hlt; linarith
          · intro p hp
            have hlt := (Finset.mem_filter.mp hp).2
            dsimp [B₁] at hlt
            by_cases hp0 : δ p.1 p.2 = 0
            · rw [hp0, mul_zero, add_zero] at hlt
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδsupp p.1 p.2 hp0⟩
        have hfrac_sub₂ : fracFinset B₂ ⊂ fracFinset B := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hδsupp p₂.1 p₂.2 (Finset.mem_filter.mp hp₂S).2⟩, ?_⟩
            intro hmem
            have hlt := (Finset.mem_filter.mp hmem).2
            have hp₂ne : δ p₂.1 p₂.2 ≠ 0 := (Finset.mem_filter.mp hp₂S).2
            dsimp [B₂, ε₂] at hlt
            rw [hp₂eq] at hlt
            dsimp [margin2] at hlt
            rcases hδ01 p₂.1 p₂.2 with h0 | h1 | hm1
            · exact hp₂ne h0
            · rw [if_pos h1, h1] at hlt; linarith
            · rw [if_neg (by norm_num [hm1]), if_pos hm1, hm1] at hlt; linarith
          · intro p hp
            have hlt := (Finset.mem_filter.mp hp).2
            dsimp [B₂] at hlt
            by_cases hp0 : δ p.1 p.2 = 0
            · rw [hp0, mul_zero, sub_zero] at hlt
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδsupp p.1 p.2 hp0⟩
        have hcard₁ : (fracFinset B₁).card ≤ k :=
          Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hfrac_sub₁) hk)
        have hcard₂ : (fracFinset B₂).card ≤ k :=
          Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hfrac_sub₂) hk)
        have hden : 0 < ε₁ + ε₂ := by linarith
        have hconvex : ε₂ / (ε₁ + ε₂) * (∑ i, ∑ j, B₁ i j * c i j) +
            ε₁ / (ε₁ + ε₂) * (∑ i, ∑ j, B₂ i j * c i j) = ∑ i, ∑ j, B i j * c i j := by
          have hpt : ∀ i j, ε₂ / (ε₁ + ε₂) * (B₁ i j * c i j) +
              ε₁ / (ε₁ + ε₂) * (B₂ i j * c i j) = B i j * c i j := fun i j => by
            dsimp [B₁, B₂]
            field_simp [hden.ne']
            ring
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
        by_cases hcmp : ∑ i, ∑ j, B₁ i j * c i j ≤ ∑ i, ∑ j, B i j * c i j
        · obtain ⟨π, hπ⟩ := ih B₁ hcard₁ hB₁_ds
          exact ⟨π, hπ.trans hcmp⟩
        · have hle₂ : ∑ i, ∑ j, B₂ i j * c i j ≤ ∑ i, ∑ j, B i j * c i j := by
            by_contra hgt₂
            push Not at hcmp hgt₂
            have h1 : ε₂ / (ε₁ + ε₂) * (∑ i, ∑ j, B i j * c i j) <
                ε₂ / (ε₁ + ε₂) * (∑ i, ∑ j, B₁ i j * c i j) :=
              mul_lt_mul_of_pos_left hcmp (div_pos hε₂_pos hden)
            have h2 : ε₁ / (ε₁ + ε₂) * (∑ i, ∑ j, B i j * c i j) <
                ε₁ / (ε₁ + ε₂) * (∑ i, ∑ j, B₂ i j * c i j) :=
              mul_lt_mul_of_pos_left hgt₂ (div_pos hε₁_pos hden)
            have hsum_one : ε₂ / (ε₁ + ε₂) + ε₁ / (ε₁ + ε₂) = 1 := by
              field_simp [hden.ne']; ring
            have hcomb : ε₂ / (ε₁ + ε₂) * (∑ i, ∑ j, B i j * c i j) +
                ε₁ / (ε₁ + ε₂) * (∑ i, ∑ j, B i j * c i j) = ∑ i, ∑ j, B i j * c i j := by
              rw [← add_mul, hsum_one, one_mul]
            linarith
          obtain ⟨π, hπ⟩ := ih B₂ hcard₂ hB₂_ds
          exact ⟨π, hπ.trans hle₂⟩

private lemma ds_perm_bound {n : ℕ} (B : Fin n → Fin n → ℝ) (hB : DoublyStochastic B)
    (c : Fin n → Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), ∑ i, c i (π i) ≤ ∑ i, ∑ j, B i j * c i j :=
  ds_perm_bound_aux c (fracFinset B).card B le_rfl hB

private lemma solution_aux : type_of% @OMA.S_mo_230455.main := by
  intro n U V lams ν hU hV
  let W : Matrix (Fin n) (Fin n) ℂ := Uᴴ * V
  have hW : OMA.S_mo_230455.UnitaryMatrix W := unitary_mul (unitary_conjTranspose hU) hV
  let M : Matrix (Fin n) (Fin n) ℂ := U * diagonal lams * Uᴴ - V * diagonal ν * Vᴴ
  have hM : Uᴴ * M * V = diagonal lams * W - W * diagonal ν := by
    dsimp [M, W]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : Uᴴ * (U * diagonal lams * Uᴴ) * V = diagonal lams * (Uᴴ * V) := by
      calc
        Uᴴ * (U * diagonal lams * Uᴴ) * V
            = (Uᴴ * U) * diagonal lams * (Uᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = 1 * diagonal lams * (Uᴴ * V) := by rw [hU.1]
        _ = diagonal lams * (Uᴴ * V) := by rw [Matrix.one_mul]
    have h2 : Uᴴ * (V * diagonal ν * Vᴴ) * V = (Uᴴ * V) * diagonal ν := by
      calc
        Uᴴ * (V * diagonal ν * Vᴴ) * V
            = (Uᴴ * V) * diagonal ν * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * V) * diagonal ν * 1 := by rw [hV.1]
        _ = (Uᴴ * V) * diagonal ν := by rw [Matrix.mul_one]
    rw [h1, h2]
  have hfrob : OMA.S_mo_230455.frobeniusSq M =
      OMA.S_mo_230455.frobeniusSq (diagonal lams * W - W * diagonal ν) := by
    rw [← hM, frobeniusSq_mul_right _ V hV, frobeniusSq_mul_left Uᴴ M (unitary_conjTranspose hU)]
  have hfrob_sum : OMA.S_mo_230455.frobeniusSq (diagonal lams * W - W * diagonal ν) =
      ∑ i, ∑ j, ‖W i j‖ ^ 2 * ‖lams i - ν j‖ ^ 2 := by
    simp only [OMA.S_mo_230455.frobeniusSq, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hpt : lams i * W i j - W i j * ν j = (lams i - ν j) * W i j := by ring
    rw [hpt, norm_mul, mul_pow, mul_comm]
  let B : Fin n → Fin n → ℝ := fun i j => ‖W i j‖ ^ 2
  have hB_ds : DoublyStochastic B := by
    refine ⟨fun i j => sq_nonneg _, ?_, ?_⟩
    · intro i
      have hW2 : (W * Wᴴ) i i = 1 := by rw [hW.2]; simp
      have hre := congrArg Complex.re hW2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.one_re] at hre
      have hterm : ∀ j : Fin n, (W i j * star (W i j)).re = B i j := fun j => by
        rw [mul_star_self_eq, Complex.ofReal_re]
      rw [Complex.re_sum] at hre
      simp_rw [hterm] at hre
      exact hre
    · intro j
      have hW1 : (Wᴴ * W) j j = 1 := by rw [hW.1]; simp
      have hre := congrArg Complex.re hW1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.one_re] at hre
      have hterm : ∀ i : Fin n, (star (W i j) * W i j).re = B i j := fun i => by
        rw [star_mul_self_eq, Complex.ofReal_re]
      rw [Complex.re_sum] at hre
      simp_rw [hterm] at hre
      exact hre
  obtain ⟨π, hπ⟩ := ds_perm_bound B hB_ds (fun i j => ‖lams i - ν j‖ ^ 2)
  refine ⟨π, ?_⟩
  rw [hfrob, hfrob_sum]
  exact hπ

end OMA.P_mo_230455

theorem OMA.solution : type_of% @OMA.S_mo_230455.main := OMA.P_mo_230455.solution_aux
