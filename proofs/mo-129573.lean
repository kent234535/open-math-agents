import OMAStatements.S_mo_129573
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.BilinearMap

open scoped BigOperators
open OMA.S_mo_129573

/-! ### Part 1: Parity Signs, Koszul Signs, and Unshuffle Combinatorics -/

private lemma parSign_eq_one_or_neg_one (a b : ℤ) : parSign a b = 1 ∨ parSign a b = -1 := by
  unfold parSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma parSign_mul_self (a b : ℤ) : parSign a b * parSign a b = 1 := by
  rcases parSign_eq_one_or_neg_one a b with h | h <;> simp [h]

private lemma parSign_comm (a b : ℤ) : parSign a b = parSign b a := by
  unfold parSign; rw [mul_comm]

private lemma parSign_zero_left (b : ℤ) : parSign 0 b = 1 := by
  simp [parSign]

private lemma parSign_zero_right (a : ℤ) : parSign a 0 = 1 := by
  simp [parSign]

private lemma parSign_one_one : parSign 1 1 = -1 := by
  norm_num [parSign]

private lemma parSign_add_left (a b c : ℤ) : parSign (a + b) c = parSign a c * parSign b c := by
  unfold parSign
  have h : (a + b) * c = a * c + b * c := add_mul a b c
  rw [h]
  have h1 : (a * c) % 2 = 0 ∨ (a * c) % 2 = 1 := Int.emod_two_eq_zero_or_one (a * c)
  have h2 : (b * c) % 2 = 0 ∨ (b * c) % 2 = 1 := Int.emod_two_eq_zero_or_one (b * c)
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;>
    simp [Int.add_emod, ha, hb]

private lemma parSign_add_right (a b c : ℤ) : parSign a (b + c) = parSign a b * parSign a c := by
  rw [parSign_comm, parSign_add_left, parSign_comm b a, parSign_comm c a]

private lemma parSign_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℤ) (b : ℤ) :
    parSign (∑ i ∈ s, f i) b = ∏ i ∈ s, parSign (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [parSign_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, parSign_add_left, ih]

private lemma parSign_sum_right {ι : Type*} (s : Finset ι) (a : ℤ) (f : ι → ℤ) :
    parSign a (∑ i ∈ s, f i) = ∏ i ∈ s, parSign a (f i) := by
  rw [parSign_comm, parSign_sum_left]
  exact Finset.prod_congr rfl (fun i _ => parSign_comm (f i) a)

private lemma fin_add_cases {r s : ℕ} (i : Fin (r + s)) :
    (∃ a : Fin r, i = Fin.castAdd s a) ∨ (∃ b : Fin s, i = Fin.natAdd r b) :=
  Fin.addCases (fun a => Or.inl ⟨a, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) i

private lemma koszulSign_eq_prod_lt {n : ℕ} (ds : Fin n → ℤ) (τ : Equiv.Perm (Fin n)) :
    koszulSign ds τ =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        if τ p.2 < τ p.1 then parSign (ds (τ p.1)) (ds (τ p.2)) else 1 := by
  unfold koszulSign
  rw [← Finset.prod_filter]
  congr 1
  ext p
  simp

private lemma koszulSign_eq_prod_target {n : ℕ} (ds : Fin n → ℤ) (τ : Equiv.Perm (Fin n)) :
    koszulSign ds τ =
      ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
        if τ.symm q.2 < τ.symm q.1 then parSign (ds q.1) (ds q.2) else 1 := by
  rw [koszulSign_eq_prod_lt]
  refine Finset.prod_bij
    (fun p _ => (min (τ p.1) (τ p.2), max (τ p.1) (τ p.2))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hp (τ.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
    · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    simp only [Prod.mk.injEq] at heq
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hp₁ (τ.injective h)) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hp₂ (τ.injective h)) with h₂ | h₂
    · simp only [min_eq_left (le_of_lt h₁), max_eq_right (le_of_lt h₁),
        min_eq_left (le_of_lt h₂), max_eq_right (le_of_lt h₂)] at heq
      exact Prod.ext (τ.injective heq.1) (τ.injective heq.2)
    · simp only [min_eq_left (le_of_lt h₁), max_eq_right (le_of_lt h₁),
        min_eq_right (le_of_lt h₂), max_eq_left (le_of_lt h₂)] at heq
      have ha : p₁.1 = p₂.2 := τ.injective heq.1
      have hb : p₁.2 = p₂.1 := τ.injective heq.2
      omega
    · simp only [min_eq_right (le_of_lt h₁), max_eq_left (le_of_lt h₁),
        min_eq_left (le_of_lt h₂), max_eq_right (le_of_lt h₂)] at heq
      have ha : p₁.2 = p₂.1 := τ.injective heq.1
      have hb : p₁.1 = p₂.2 := τ.injective heq.2
      omega
    · simp only [min_eq_right (le_of_lt h₁), max_eq_left (le_of_lt h₁),
        min_eq_right (le_of_lt h₂), max_eq_left (le_of_lt h₂)] at heq
      exact Prod.ext (τ.injective heq.2) (τ.injective heq.1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(min (τ.symm q.1) (τ.symm q.2), max (τ.symm q.1) (τ.symm q.2)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : τ.symm q.1 ≠ τ.symm q.2 := fun h => ne_of_lt hq (τ.symm.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
    · rcases lt_or_gt_of_ne (fun h => ne_of_lt hq (τ.symm.injective h)) with h | h
      · simp [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h),
          min_eq_left (le_of_lt hq), max_eq_right (le_of_lt hq)]
      · simp [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
          min_eq_right (le_of_lt hq), max_eq_left (le_of_lt hq)]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hp (τ.injective h)) with h | h
    · have hnot : ¬ τ p.2 < τ p.1 := not_lt_of_gt h
      simp [hnot, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), not_lt_of_gt hp]
    · simp [h, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), hp, parSign_comm]

private lemma koszulSign_one {n : ℕ} (ds : Fin n → ℤ) : koszulSign ds 1 = 1 := by
  rw [koszulSign_eq_prod_lt]
  apply Finset.prod_eq_one
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  simp [not_lt_of_gt hp]

private lemma koszulSign_mul_self {n : ℕ} (ds : Fin n → ℤ) (τ : Equiv.Perm (Fin n)) :
    koszulSign ds τ * koszulSign ds τ = 1 := by
  rw [koszulSign_eq_prod_lt, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro p _
  split_ifs
  · exact parSign_mul_self _ _
  · ring

private lemma koszulSign_mul {n : ℕ} (ds : Fin n → ℤ) (τ₂ τ₁ : Equiv.Perm (Fin n)) :
    koszulSign ds (τ₂ * τ₁) = koszulSign (ds ∘ τ₂) τ₁ * koszulSign ds τ₂ := by
  rw [koszulSign_eq_prod_target ds (τ₂ * τ₁), koszulSign_eq_prod_target ds τ₂]
  have h1 : koszulSign (ds ∘ τ₂) τ₁ =
      ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
        if (τ₂.symm q.2 < τ₂.symm q.1) ≠ (τ₁.symm (τ₂.symm q.2) < τ₁.symm (τ₂.symm q.1)) then
          parSign (ds q.1) (ds q.2) else 1 := by
    rw [koszulSign_eq_prod_target]
    refine Finset.prod_bij
      (fun p _ => (min (τ₂ p.1) (τ₂ p.2), max (τ₂ p.1) (τ₂ p.2))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hne : τ₂ p.1 ≠ τ₂ p.2 := fun h => ne_of_lt hp (τ₂.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      simp only [Prod.mk.injEq] at heq
      rcases lt_or_gt_of_ne (fun h => ne_of_lt hp₁ (τ₂.injective h)) with h₁ | h₁ <;>
      rcases lt_or_gt_of_ne (fun h => ne_of_lt hp₂ (τ₂.injective h)) with h₂ | h₂
      · simp only [min_eq_left (le_of_lt h₁), max_eq_right (le_of_lt h₁),
          min_eq_left (le_of_lt h₂), max_eq_right (le_of_lt h₂)] at heq
        exact Prod.ext (τ₂.injective heq.1) (τ₂.injective heq.2)
      · simp only [min_eq_left (le_of_lt h₁), max_eq_right (le_of_lt h₁),
          min_eq_right (le_of_lt h₂), max_eq_left (le_of_lt h₂)] at heq
        have ha : p₁.1 = p₂.2 := τ₂.injective heq.1
        have hb : p₁.2 = p₂.1 := τ₂.injective heq.2
        omega
      · simp only [min_eq_right (le_of_lt h₁), max_eq_left (le_of_lt h₁),
          min_eq_left (le_of_lt h₂), max_eq_right (le_of_lt h₂)] at heq
        have ha : p₁.2 = p₂.1 := τ₂.injective heq.1
        have hb : p₁.1 = p₂.2 := τ₂.injective heq.2
        omega
      · simp only [min_eq_right (le_of_lt h₁), max_eq_left (le_of_lt h₁),
          min_eq_right (le_of_lt h₂), max_eq_left (le_of_lt h₂)] at heq
        exact Prod.ext (τ₂.injective heq.2) (τ₂.injective heq.1)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(min (τ₂.symm q.1) (τ₂.symm q.2), max (τ₂.symm q.1) (τ₂.symm q.2)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : τ₂.symm q.1 ≠ τ₂.symm q.2 := fun h => ne_of_lt hq (τ₂.symm.injective h)
        rcases lt_or_gt_of_ne hne with h | h
        · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]; exact h
        · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]; exact h
      · rcases lt_or_gt_of_ne (fun h => ne_of_lt hq (τ₂.symm.injective h)) with h | h
        · simp [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h),
            min_eq_left (le_of_lt hq), max_eq_right (le_of_lt hq)]
        · simp [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
            min_eq_right (le_of_lt hq), max_eq_left (le_of_lt hq)]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hne1 : τ₁.symm p.1 ≠ τ₁.symm p.2 := fun h => ne_of_lt hp (τ₁.symm.injective h)
      rcases lt_or_gt_of_ne (fun h => ne_of_lt hp (τ₂.injective h)) with h | h
      · simp only [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h),
          Equiv.symm_apply_apply, Function.comp_apply, not_lt_of_gt hp]
        by_cases hlt : τ₁.symm p.2 < τ₁.symm p.1 <;> simp [hlt]
      · simp only [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
          Equiv.symm_apply_apply, Function.comp_apply, hp]
        rcases lt_or_gt_of_ne hne1 with hlt | hlt
        · simp [not_lt_of_gt hlt, hlt]
        · simp [hlt, not_lt_of_gt hlt, parSign_comm]
  rw [h1, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q _
  have hsymm : (τ₂ * τ₁).symm q.2 < (τ₂ * τ₁).symm q.1 ↔
      τ₁.symm (τ₂.symm q.2) < τ₁.symm (τ₂.symm q.1) := by
    simp [Equiv.Perm.mul_def]
  simp only [hsymm]
  by_cases hP : τ₂.symm q.2 < τ₂.symm q.1 <;>
  by_cases hQ : τ₁.symm (τ₂.symm q.2) < τ₁.symm (τ₂.symm q.1) <;>
    simp [hP, hQ, parSign_mul_self]

private def permCast {m n : ℕ} (h : m = n) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  Equiv.permCongr (finCongr h) τ

private lemma koszulSign_permCast {m n : ℕ} (h : m = n) (ds : Fin n → ℤ)
    (τ : Equiv.Perm (Fin m)) :
    koszulSign ds (permCast h τ) = koszulSign (ds ∘ Fin.cast h) τ := by
  subst h
  rfl

private def blockPerm {r s : ℕ} (σ₁ : Equiv.Perm (Fin r)) (σ₂ : Equiv.Perm (Fin s)) :
    Equiv.Perm (Fin (r + s)) :=
  Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr σ₁ σ₂)

private lemma blockPerm_castAdd {r s : ℕ} (σ₁ : Equiv.Perm (Fin r)) (σ₂ : Equiv.Perm (Fin s))
    (a : Fin r) :
    blockPerm σ₁ σ₂ (Fin.castAdd s a) = Fin.castAdd s (σ₁ a) := by
  simp [blockPerm, finSumFinEquiv_symm_apply_castAdd]

private lemma blockPerm_natAdd {r s : ℕ} (σ₁ : Equiv.Perm (Fin r)) (σ₂ : Equiv.Perm (Fin s))
    (b : Fin s) :
    blockPerm σ₁ σ₂ (Fin.natAdd r b) = Fin.natAdd r (σ₂ b) := by
  simp [blockPerm, finSumFinEquiv_symm_apply_natAdd]

private lemma blockPerm_mul {r s : ℕ} (σ₁ τ₁ : Equiv.Perm (Fin r)) (σ₂ τ₂ : Equiv.Perm (Fin s)) :
    blockPerm σ₁ σ₂ * blockPerm τ₁ τ₂ = blockPerm (σ₁ * τ₁) (σ₂ * τ₂) := by
  ext i
  rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · simp [blockPerm_castAdd]
  · simp [blockPerm_natAdd]

private lemma blockPerm_inv {r s : ℕ} (σ₁ : Equiv.Perm (Fin r)) (σ₂ : Equiv.Perm (Fin s)) :
    (blockPerm σ₁ σ₂)⁻¹ = blockPerm σ₁⁻¹ σ₂⁻¹ := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [blockPerm_mul, inv_mul_cancel, inv_mul_cancel]
  ext i
  rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
    simp [blockPerm_castAdd, blockPerm_natAdd]

private lemma koszulSign_blockPerm {r s : ℕ} (ds : Fin (r + s) → ℤ)
    (σ₁ : Equiv.Perm (Fin r)) (σ₂ : Equiv.Perm (Fin s)) :
    koszulSign ds (blockPerm σ₁ σ₂) =
      koszulSign (ds ∘ Fin.castAdd s) σ₁ * koszulSign (ds ∘ Fin.natAdd r) σ₂ := by
  unfold koszulSign
  set S := Finset.univ.filter (fun p : Fin (r + s) × Fin (r + s) =>
    p.1 < p.2 ∧ blockPerm σ₁ σ₂ p.2 < blockPerm σ₁ σ₂ p.1)
  set S₁ := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ σ₁ p.2 < σ₁ p.1)
  set S₂ := Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2 ∧ σ₂ p.2 < σ₂ p.1)
  have hS : S = S₁.image (fun p => (Fin.castAdd s p.1, Fin.castAdd s p.2)) ∪
                S₂.image (fun p => (Fin.natAdd r p.1, Fin.natAdd r p.2)) := by
    ext ⟨i, j⟩
    simp only [S, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro ⟨hij, hinv⟩
      rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases fin_add_cases j with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · left; refine ⟨(a, a'), ⟨?_, ?_⟩, rfl, rfl⟩
        · exact Fin.lt_def.mpr hij
        · rw [blockPerm_castAdd, blockPerm_castAdd] at hinv
          exact Fin.lt_def.mpr hinv
      · rw [blockPerm_castAdd, blockPerm_natAdd] at hinv
        have : (Fin.castAdd s (σ₁ a)).val < (Fin.natAdd r (σ₂ b')).val := by simp; omega
        exact absurd hinv (not_lt_of_gt this)
      · have : (Fin.castAdd s a').val < (Fin.natAdd r b).val := by simp; omega
        exact absurd hij (not_lt_of_gt this)
      · right; refine ⟨(b, b'), ⟨?_, ?_⟩, rfl, rfl⟩
        · have hlt : (Fin.natAdd r b).val < (Fin.natAdd r b').val := hij
          simp only [Fin.val_natAdd] at hlt
          exact Fin.lt_def.mpr (by dsimp only; omega)
        · rw [blockPerm_natAdd, blockPerm_natAdd] at hinv
          have hlt : (Fin.natAdd r (σ₂ b')).val < (Fin.natAdd r (σ₂ b)).val := hinv
          simp only [Fin.val_natAdd] at hlt
          exact Fin.lt_def.mpr (by dsimp only; omega)
    · rintro (⟨⟨a, a'⟩, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨⟨b, b'⟩, ⟨h1, h2⟩, rfl, rfl⟩)
      · refine ⟨Fin.lt_def.mpr h1, ?_⟩
        rw [blockPerm_castAdd, blockPerm_castAdd]; exact Fin.lt_def.mpr h2
      · refine ⟨Fin.lt_def.mpr (by simp; exact h1), ?_⟩
        rw [blockPerm_natAdd, blockPerm_natAdd]; exact Fin.lt_def.mpr (by simp; exact h2)
  have hdisj : Disjoint
      (S₁.image (fun p => (Fin.castAdd s p.1, Fin.castAdd s p.2)))
      (S₂.image (fun p => (Fin.natAdd r p.1, Fin.natAdd r p.2))) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨⟨a, _⟩, _, rfl⟩
    rcases hp₂ with ⟨⟨b, _⟩, _, h⟩
    have h1 := congrArg (fun q => q.1.val) h
    simp at h1
    omega
  rw [hS, Finset.prod_union hdisj, Finset.prod_image, Finset.prod_image]
  · congr 1
    · apply Finset.prod_congr rfl; intro p _; simp [blockPerm_castAdd]
    · apply Finset.prod_congr rfl; intro p _; simp [blockPerm_natAdd]
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.natAdd_injective s r h.1) (Fin.natAdd_injective s r h.2)
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.castAdd_injective r s h.1) (Fin.castAdd_injective r s h.2)

private def swapPerm (r s : ℕ) : Equiv.Perm (Fin (r + s)) :=
  (finCongr (add_comm r s)).trans
    (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin s) (Fin r)).trans finSumFinEquiv))

private lemma swapPerm_castAdd {r s : ℕ} (b : Fin s) :
    swapPerm r s (Fin.cast (add_comm s r) (Fin.castAdd r b)) = Fin.natAdd r b := by
  simp [swapPerm, finSumFinEquiv_symm_apply_castAdd]

private lemma swapPerm_natAdd {r s : ℕ} (a : Fin r) :
    swapPerm r s (Fin.cast (add_comm s r) (Fin.natAdd s a)) = Fin.castAdd s a := by
  simp [swapPerm, finSumFinEquiv_symm_apply_natAdd]

private lemma koszulSign_swapPerm {r s : ℕ} (ds : Fin (r + s) → ℤ) :
    koszulSign ds (swapPerm r s) =
      parSign (∑ a : Fin r, ds (Fin.castAdd s a)) (∑ b : Fin s, ds (Fin.natAdd r b)) := by
  rw [parSign_sum_left]
  simp_rw [parSign_sum_right]
  unfold koszulSign
  set S := Finset.univ.filter (fun p : Fin (r + s) × Fin (r + s) =>
    p.1 < p.2 ∧ swapPerm r s p.2 < swapPerm r s p.1)
  have hS : S = (Finset.univ : Finset (Fin r × Fin s)).image
      (fun p => (Fin.cast (add_comm s r) (Fin.castAdd r p.2),
                 Fin.cast (add_comm s r) (Fin.natAdd s p.1))) := by
    ext ⟨i, j⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro ⟨hij, hinv⟩
      obtain ⟨i', rfl⟩ : ∃ i' : Fin (s + r), i = Fin.cast (add_comm s r) i' :=
        ⟨Fin.cast (add_comm r s) i, by simp⟩
      obtain ⟨j', rfl⟩ : ∃ j' : Fin (s + r), j = Fin.cast (add_comm s r) j' :=
        ⟨Fin.cast (add_comm r s) j, by simp⟩
      rcases fin_add_cases i' with ⟨b, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases fin_add_cases j' with ⟨b', rfl⟩ | ⟨a', rfl⟩
      · rw [swapPerm_castAdd, swapPerm_castAdd] at hinv
        have h1 : b.val < b'.val := hij
        have h2 : r + b'.val < r + b.val := hinv
        omega
      · exact ⟨(a', b), rfl, rfl⟩
      · have : s + a.val < b'.val := hij; omega
      · rw [swapPerm_natAdd, swapPerm_natAdd] at hinv
        have h1 : s + a.val < s + a'.val := hij
        have h2 : a'.val < a.val := hinv
        omega
    · rintro ⟨⟨a, b⟩, rfl, rfl⟩
      rw [swapPerm_castAdd, swapPerm_natAdd]
      exact ⟨by change b.val < s + a.val; omega, by change a.val < r + b.val; omega⟩
  rw [hS, Finset.prod_image]
  · rw [← Fintype.prod_prod_type']
    apply Finset.prod_congr rfl
    intro ⟨a, b⟩ _
    rw [swapPerm_castAdd, swapPerm_natAdd, parSign_comm]
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    have h1 : p₁.1.val = p₂.1.val := by
      have := congrArg Fin.val h.2; simp at this; omega
    have h2 : p₁.2.val = p₂.2.val := by
      have := congrArg Fin.val h.1; simp at this; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Every permutation `π ∈ S_{r+s}` factors uniquely as `τ * blockPerm σ₁ σ₂`
with `IsUnshuffle r s τ`. -/
private lemma unshuffle_factor_exists {r s : ℕ} (π : Equiv.Perm (Fin (r + s))) :
    ∃ (τ : Equiv.Perm (Fin (r + s))) (σ₁ : Equiv.Perm (Fin r)) (σ₂ : Equiv.Perm (Fin s)),
      IsUnshuffle r s τ ∧ π = τ * blockPerm σ₁ σ₂ := by
  let S₁ : Finset (Fin (r + s)) := Finset.univ.image (fun a : Fin r => π (Fin.castAdd s a))
  let S₂ : Finset (Fin (r + s)) := Finset.univ.image (fun b : Fin s => π (Fin.natAdd r b))
  have hc₁ : S₁.card = r := by
    dsimp only [S₁]
    rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => Fin.castAdd_injective r s (π.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hc₂ : S₂.card = s := by
    dsimp only [S₂]
    rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => Fin.natAdd_injective s r (π.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨a, rfl⟩
    rcases hx₂ with ⟨b, hb⟩
    have h := congrArg Fin.val (π.injective hb)
    simp at h
    omega
  let e₁ : Fin r ↪o Fin (r + s) := S₁.orderEmbOfFin hc₁
  let e₂ : Fin s ↪o Fin (r + s) := S₂.orderEmbOfFin hc₂
  let f : Fin (r + s) → Fin (r + s) := fun i =>
    Fin.addCases (fun a => e₁ a) (fun b => e₂ b) i
  have hf_inj : Function.Injective f := by
    intro i j hij
    rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases fin_add_cases j with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · simp only [f, Fin.addCases_left] at hij
      exact congrArg (Fin.castAdd s) (e₁.injective hij)
    · simp only [f, Fin.addCases_left, Fin.addCases_right] at hij
      exfalso
      exact Finset.disjoint_left.mp hdisj (S₁.orderEmbOfFin_mem hc₁ a) (hij ▸ S₂.orderEmbOfFin_mem hc₂ b')
    · simp only [f, Fin.addCases_left, Fin.addCases_right] at hij
      exfalso
      exact Finset.disjoint_left.mp hdisj (hij ▸ S₁.orderEmbOfFin_mem hc₁ a') (S₂.orderEmbOfFin_mem hc₂ b)
    · simp only [f, Fin.addCases_right] at hij
      exact congrArg (Fin.natAdd r) (e₂.injective hij)
  let τ : Equiv.Perm (Fin (r + s)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hτ_cast : ∀ a : Fin r, τ (Fin.castAdd s a) = e₁ a := fun a => by
    change Fin.addCases (fun a => e₁ a) (fun b => e₂ b) (Fin.castAdd s a) = e₁ a
    exact Fin.addCases_left a
  have hτ_nat : ∀ b : Fin s, τ (Fin.natAdd r b) = e₂ b := fun b => by
    change Fin.addCases (fun a => e₁ a) (fun b => e₂ b) (Fin.natAdd r b) = e₂ b
    exact Fin.addCases_right b
  have hτ_unsh : IsUnshuffle r s τ := by
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · rw [hτ_cast, hτ_cast]; exact e₁.strictMono hij
    · rw [hτ_nat, hτ_nat]; exact e₂.strictMono hij
  have hpres₁ : ∀ a : Fin r, ∃ a' : Fin r, (τ.symm * π) (Fin.castAdd s a) = Fin.castAdd s a' := by
    intro a
    have hmem : π (Fin.castAdd s a) ∈ S₁ := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hrange : π (Fin.castAdd s a) ∈ Set.range e₁ := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    rcases hrange with ⟨a', ha'⟩
    refine ⟨a', ?_⟩
    rw [Equiv.Perm.mul_apply, ← hτ_cast a'] at *
    exact τ.injective (by simp [ha'])
  have hpres₂ : ∀ b : Fin s, ∃ b' : Fin s, (τ.symm * π) (Fin.natAdd r b) = Fin.natAdd r b' := by
    intro b
    have hmem : π (Fin.natAdd r b) ∈ S₂ := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    have hrange : π (Fin.natAdd r b) ∈ Set.range e₂ := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    rcases hrange with ⟨b', hb'⟩
    refine ⟨b', ?_⟩
    rw [Equiv.Perm.mul_apply, ← hτ_nat b'] at *
    exact τ.injective (by simp [hb'])
  choose g₁ hg₁ using hpres₁
  choose g₂ hg₂ using hpres₂
  have hg₁_inj : Function.Injective g₁ := fun a₁ a₂ h => by
    have := (hg₁ a₁).trans ((congrArg (Fin.castAdd s) h).trans (hg₁ a₂).symm)
    exact Fin.castAdd_injective r s ((τ.symm * π).injective this)
  have hg₂_inj : Function.Injective g₂ := fun b₁ b₂ h => by
    have := (hg₂ b₁).trans ((congrArg (Fin.natAdd r) h).trans (hg₂ b₂).symm)
    exact Fin.natAdd_injective s r ((τ.symm * π).injective this)
  let σ₁ : Equiv.Perm (Fin r) := Equiv.ofBijective g₁ (Finite.injective_iff_bijective.mp hg₁_inj)
  let σ₂ : Equiv.Perm (Fin s) := Equiv.ofBijective g₂ (Finite.injective_iff_bijective.mp hg₂_inj)
  refine ⟨τ, σ₁, σ₂, hτ_unsh, ?_⟩
  ext i
  rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · apply congrArg Fin.val
    rw [Equiv.Perm.mul_apply, blockPerm_castAdd]
    have h1 := hg₁ a
    rw [Equiv.Perm.mul_apply] at h1
    change π (Fin.castAdd s a) = τ (Fin.castAdd s (g₁ a))
    rw [← h1, Equiv.apply_symm_apply]
  · apply congrArg Fin.val
    rw [Equiv.Perm.mul_apply, blockPerm_natAdd]
    have h2 := hg₂ b
    rw [Equiv.Perm.mul_apply] at h2
    change π (Fin.natAdd r b) = τ (Fin.natAdd r (g₂ b))
    rw [← h2, Equiv.apply_symm_apply]

private lemma unshuffle_factor_unique {r s : ℕ}
    {τ τ' : Equiv.Perm (Fin (r + s))} {σ₁ σ₁' : Equiv.Perm (Fin r)} {σ₂ σ₂' : Equiv.Perm (Fin s)}
    (hτ : IsUnshuffle r s τ) (hτ' : IsUnshuffle r s τ')
    (heq : τ * blockPerm σ₁ σ₂ = τ' * blockPerm σ₁' σ₂') :
    τ = τ' ∧ σ₁ = σ₁' ∧ σ₂ = σ₂' := by
  have hS₁ : ∀ a : Fin r, τ (Fin.castAdd s a) = τ' (Fin.castAdd s a) := by
    let e₁ : Fin r ↪o Fin (r + s) := OrderEmbedding.ofStrictMono (fun a => τ (Fin.castAdd s a)) hτ.1
    let e₁' : Fin r ↪o Fin (r + s) := OrderEmbedding.ofStrictMono (fun a => τ' (Fin.castAdd s a)) hτ'.1
    have hrange : Set.range e₁ = Set.range e₁' := by
      ext x
      simp only [Set.mem_range, e₁, e₁']
      constructor
      · rintro ⟨a, rfl⟩
        have h := congrArg (fun p => p (Fin.castAdd s (σ₁.symm a))) heq
        simp only [Equiv.Perm.mul_apply, blockPerm_castAdd, Equiv.apply_symm_apply] at h
        exact ⟨σ₁' (σ₁.symm a), h.symm⟩
      · rintro ⟨a, rfl⟩
        have h := congrArg (fun p => p (Fin.castAdd s (σ₁'.symm a))) heq
        simp only [Equiv.Perm.mul_apply, blockPerm_castAdd, Equiv.apply_symm_apply] at h
        exact ⟨σ₁ (σ₁'.symm a), h⟩
    have hfun : (e₁ : Fin r → Fin (r + s)) = e₁' :=
      (StrictMono.range_inj hτ.1 hτ'.1).mp hrange
    intro a; exact congrFun hfun a
  have hS₂ : ∀ b : Fin s, τ (Fin.natAdd r b) = τ' (Fin.natAdd r b) := by
    let e₂ : Fin s ↪o Fin (r + s) := OrderEmbedding.ofStrictMono (fun b => τ (Fin.natAdd r b)) hτ.2
    let e₂' : Fin s ↪o Fin (r + s) := OrderEmbedding.ofStrictMono (fun b => τ' (Fin.natAdd r b)) hτ'.2
    have hrange : Set.range e₂ = Set.range e₂' := by
      ext x
      simp only [Set.mem_range, e₂, e₂']
      constructor
      · rintro ⟨b, rfl⟩
        have h := congrArg (fun p => p (Fin.natAdd r (σ₂.symm b))) heq
        simp only [Equiv.Perm.mul_apply, blockPerm_natAdd, Equiv.apply_symm_apply] at h
        exact ⟨σ₂' (σ₂.symm b), h.symm⟩
      · rintro ⟨b, rfl⟩
        have h := congrArg (fun p => p (Fin.natAdd r (σ₂'.symm b))) heq
        simp only [Equiv.Perm.mul_apply, blockPerm_natAdd, Equiv.apply_symm_apply] at h
        exact ⟨σ₂ (σ₂'.symm b), h⟩
    have hfun : (e₂ : Fin s → Fin (r + s)) = e₂' :=
      (StrictMono.range_inj hτ.2 hτ'.2).mp hrange
    intro b; exact congrFun hfun b
  have hτeq : τ = τ' := by
    ext i
    rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg Fin.val (hS₁ a)
    · exact congrArg Fin.val (hS₂ b)
  subst hτeq
  have hblk : blockPerm σ₁ σ₂ = blockPerm σ₁' σ₂' := mul_left_cancel heq
  refine ⟨rfl, ?_, ?_⟩
  · ext a
    have h := congrArg (fun p => p (Fin.castAdd s a)) hblk
    simp only [blockPerm_castAdd] at h
    exact congrArg Fin.val (Fin.castAdd_injective r s h)
  · ext b
    have h := congrArg (fun p => p (Fin.natAdd r b)) hblk
    simp only [blockPerm_natAdd] at h
    exact congrArg Fin.val (Fin.natAdd_injective s r h)

/-! ### Part 2: Pillar 1a (Degree & Graded Symmetry of `httMu`, `httF`, `httQ`) -/

private lemma httMu_zero {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    (ds : Fin 0 → ℤ) (x : Fin 0 → V) : httMu C 0 ds x = 0 := by unfold httMu; rw [httPair]

private lemma httMu_one {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    (ds : Fin 1 → ℤ) (x : Fin 1 → V) : httMu C 1 ds x = 0 := by unfold httMu; rw [httPair]

private lemma httF_zero {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    (ds : Fin 0 → ℤ) (x : Fin 0 → V) : httF C 0 ds x = 0 := by unfold httF; rw [httPair]

private lemma httF_one {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    (ds : Fin 1 → ℤ) (x : Fin 1 → V) : httF C 1 ds x = C.i (x 0) := by unfold httF; rw [httPair]

private lemma httF_succ_succ {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    (k : ℕ) (ds : Fin (k + 2) → ℤ) (x : Fin (k + 2) → V) :
    httF C (k + 2) ds x = -(C.h (httMu C (k + 2) ds x)) := by
  unfold httF httMu
  rw [httPair]

private lemma httMu_succ_succ {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    (k : ℕ) (ds : Fin (k + 2) → ℤ) (x : Fin (k + 2) → V) :
    httMu C (k + 2) ds x =
      (1 / 2 : ℚ) • ∑ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          koszulSign ds' τ •
            DL.b
              (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b)))) := by
  unfold httMu httF
  rw [httPair]

private lemma gradedVec_sum_mem {V : Type} [AddCommGroup V] [Module ℚ V]
    (G : GradedVec V) {ι : Type*} (s : Finset ι) (d : ℤ) (f : ι → V)
    (hf : ∀ i ∈ s, G.IsDeg d (f i)) : G.IsDeg d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.zero_mem d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact G.add_mem (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma sum_fin_add_perm {r s : ℕ} (ds : Fin (r + s) → ℤ) (τ : Equiv.Perm (Fin (r + s))) :
    (∑ a : Fin r, ds (τ (Fin.castAdd s a))) + (∑ b : Fin s, ds (τ (Fin.natAdd r b))) =
      ∑ i : Fin (r + s), ds i := by
  rw [← Fin.sum_univ_add (fun i => ds (τ i))]
  exact Equiv.sum_comp τ ds

private lemma pillar1a_all {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    (DL : ShiftedDGLA L) (DV : CochainComplex V) (C : Contraction DL DV) :
    ∀ (k : ℕ) (ds : Fin k → ℤ) (x : Fin k → V),
      (∀ a, DV.IsDeg (ds a) (x a)) →
      DL.IsDeg (1 + ∑ a, ds a) (httMu C k ds x) ∧
      DL.IsDeg (∑ a, ds a) (httF C k ds x) ∧
      DV.IsDeg (1 + ∑ a, ds a) (httQ C k ds x) ∧
      (∀ τ : Equiv.Perm (Fin k),
        httMu C k (ds ∘ τ) (x ∘ τ) = koszulSign ds τ • httMu C k ds x ∧
        httF C k (ds ∘ τ) (x ∘ τ) = koszulSign ds τ • httF C k ds x ∧
        httQ C k (ds ∘ τ) (x ∘ τ) = koszulSign ds τ • httQ C k ds x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      intro ds x _
      refine ⟨by rw [httMu_zero]; exact DL.zero_mem _, by rw [httF_zero]; exact DL.zero_mem _, DV.zero_mem _, fun τ => ?_⟩
      simp [httMu_zero, httF_zero, httQ]
    | 1 =>
      intro ds x hx
      refine ⟨by rw [httMu_one]; exact DL.zero_mem _, ?_, ?_, fun τ => ?_⟩
      · simpa [httF_one] using C.i_deg (hx 0)
      · have h1 : (1 : ℤ) + ∑ a : Fin 1, ds a = ds 0 + 1 := by simp [add_comm]
        rw [h1]
        exact DV.d_deg (hx 0)
      · have hτ : τ = 1 := Subsingleton.elim τ 1
        subst hτ
        simp [httMu_one, httF_one, httQ, koszulSign_one]
    | k + 2 =>
      intro ds x hx
      have hμ_deg : DL.IsDeg (1 + ∑ a, ds a) (httMu C (k + 2) ds x) := by
        rw [httMu_succ_succ]
        apply DL.smul_mem
        apply gradedVec_sum_mem DL.toGradedVec
        intro r _
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        have hr' : r' < k + 2 := by omega
        have hs' : s' < k + 2 := by omega
        apply gradedVec_sum_mem DL.toGradedVec
        intro τ _
        apply DL.smul_mem
        have hfr := (ih r' hr' (fun a => (ds ∘ Fin.cast hsum) (τ (Fin.castAdd s' a)))
          (fun a => (x ∘ Fin.cast hsum) (τ (Fin.castAdd s' a)))
          (fun a => hx _)).2.1
        have hfs := (ih s' hs' (fun b => (ds ∘ Fin.cast hsum) (τ (Fin.natAdd r' b)))
          (fun b => (x ∘ Fin.cast hsum) (τ (Fin.natAdd r' b)))
          (fun b => hx _)).2.1
        have hdeg := DL.b_deg hfr hfs
        have hsum_eq : (∑ a : Fin r', (ds ∘ Fin.cast hsum) (τ (Fin.castAdd s' a))) +
            (∑ b : Fin s', (ds ∘ Fin.cast hsum) (τ (Fin.natAdd r' b))) + 1 =
            1 + ∑ a : Fin (k + 2), ds a := by
          rw [sum_fin_add_perm (ds ∘ Fin.cast hsum) τ]
          have hc : ∑ i : Fin (r' + s'), ds (Fin.cast hsum i) = ∑ a : Fin (k + 2), ds a :=
            Equiv.sum_comp (finCongr hsum) ds
          rw [Function.comp_def, hc, add_comm]
        rwa [hsum_eq] at hdeg
      have hf_deg : DL.IsDeg (∑ a, ds a) (httF C (k + 2) ds x) := by
        rw [httF_succ_succ]
        have h1 := DL.neg_mem (C.h_deg hμ_deg)
        have h2 : 1 + (∑ a, ds a) - 1 = ∑ a, ds a := by omega
        rwa [h2] at h1
      have hq_deg : DV.IsDeg (1 + ∑ a, ds a) (httQ C (k + 2) ds x) :=
        C.p_deg hμ_deg
      have hμ_symm : ∀ π : Equiv.Perm (Fin (k + 2)),
          httMu C (k + 2) (ds ∘ π) (x ∘ π) = koszulSign ds π • httMu C (k + 2) ds x := by
        intro π
        rw [httMu_succ_succ, httMu_succ_succ, smul_comm]
        congr 1
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro r _
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        have hr' : r' < k + 2 := by omega
        have hs' : s' < k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        let π' : Equiv.Perm (Fin (r' + s')) := permCast hsum.symm π
        have hπ_ds : (ds ∘ π) ∘ Fin.cast hsum = ds' ∘ π' := by
          ext i; simp [ds', π', permCast]
        have hπ_x : (x ∘ π) ∘ Fin.cast hsum = x' ∘ π' := by
          ext i; simp [x', π', permCast]
        have hπ_sign : koszulSign ds π = koszulSign ds' π' := by
          have := koszulSign_permCast hsum.symm ds' π
          have h1 : ds' ∘ Fin.cast hsum.symm = ds := by ext i; simp [ds']
          have h2 : permCast hsum π' = π := by
            ext i; simp [π', permCast]
          rw [← h2, koszulSign_permCast]
        rw [Finset.smul_sum]
        -- Bijection on Unsh(r', s') via τ ↦ unshPart(π' * τ)
        have hfac : ∀ τ : Equiv.Perm (Fin (r' + s')),
            ∃ (τ' : Equiv.Perm (Fin (r' + s'))) (σ₁ : Equiv.Perm (Fin r')) (σ₂ : Equiv.Perm (Fin s')),
              IsUnshuffle r' s' τ' ∧ π' * τ = τ' * blockPerm σ₁ σ₂ :=
          fun τ => unshuffle_factor_exists (π' * τ)
        choose Fτ Fσ₁ Fσ₂ hFτ hFeq using hfac
        refine Finset.sum_bij (fun τ _ => Fτ τ) ?_ ?_ ?_ ?_
        · intro τ _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hFτ τ
        · intro τ₁ hτ₁ τ₂ hτ₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
          have h1 := hFeq τ₁
          have h2 := hFeq τ₂
          rw [heq] at h1
          have h3 : τ₁ * (blockPerm (Fσ₁ τ₁) (Fσ₂ τ₁))⁻¹ = τ₂ * (blockPerm (Fσ₁ τ₂) (Fσ₂ τ₂))⁻¹ := by
            have h4 : π' * τ₁ * (blockPerm (Fσ₁ τ₁) (Fσ₂ τ₁))⁻¹ =
                π' * τ₂ * (blockPerm (Fσ₁ τ₂) (Fσ₂ τ₂))⁻¹ := by
              rw [h1, h2, mul_inv_cancel_right, mul_inv_cancel_right]
            rw [mul_assoc, mul_assoc] at h4
            exact mul_left_cancel h4
          rw [blockPerm_inv, blockPerm_inv] at h3
          exact (unshuffle_factor_unique hτ₁ hτ₂ h3).1
        · intro τ' hτ'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
          obtain ⟨τ, σ₁, σ₂, hτ, heq⟩ := unshuffle_factor_exists (π'⁻¹ * τ')
          refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩, ?_⟩
          have hmul : π' * τ = τ' * blockPerm σ₁⁻¹ σ₂⁻¹ := by
            have h1 : τ' = π' * (τ * blockPerm σ₁ σ₂) := by
              rw [← heq, mul_inv_cancel_left]
            rw [h1, mul_assoc, ← blockPerm_inv, mul_inv_cancel_right]
          exact (unshuffle_factor_unique (hFτ τ) hτ' ((hFeq τ).symm.trans hmul)).1
        · intro τ _
          rw [hπ_ds, hπ_x, hπ_sign]
          have heq := hFeq τ
          have hcast : ∀ a : Fin r', (π' * τ) (Fin.castAdd s' a) =
              Fτ τ (Fin.castAdd s' (Fσ₁ τ a)) := fun a => by
            rw [heq, Equiv.Perm.mul_apply, blockPerm_castAdd]
          have hnat : ∀ b : Fin s', (π' * τ) (Fin.natAdd r' b) =
              Fτ τ (Fin.natAdd r' (Fσ₂ τ b)) := fun b => by
            rw [heq, Equiv.Perm.mul_apply, blockPerm_natAdd]
          have hfr_eq :
              httF C r' (fun a => (ds' ∘ π') (τ (Fin.castAdd s' a)))
                (fun a => (x' ∘ π') (τ (Fin.castAdd s' a))) =
              koszulSign (fun a => ds' (Fτ τ (Fin.castAdd s' a))) (Fσ₁ τ) •
                httF C r' (fun a => ds' (Fτ τ (Fin.castAdd s' a)))
                  (fun a => x' (Fτ τ (Fin.castAdd s' a))) := by
            have h1 : (fun a => (ds' ∘ π') (τ (Fin.castAdd s' a))) =
                (fun a => ds' (Fτ τ (Fin.castAdd s' a))) ∘ Fσ₁ τ := by
              ext a; exact congrArg ds' (hcast a)
            have h2 : (fun a => (x' ∘ π') (τ (Fin.castAdd s' a))) =
                (fun a => x' (Fτ τ (Fin.castAdd s' a))) ∘ Fσ₁ τ := by
              ext a; exact congrArg x' (hcast a)
            rw [h1, h2]
            exact ((ih r' hr' _ _ (fun a => hx _)).2.2.2 (Fσ₁ τ)).2.1
          have hfs_eq :
              httF C s' (fun b => (ds' ∘ π') (τ (Fin.natAdd r' b)))
                (fun b => (x' ∘ π') (τ (Fin.natAdd r' b))) =
              koszulSign (fun b => ds' (Fτ τ (Fin.natAdd r' b))) (Fσ₂ τ) •
                httF C s' (fun b => ds' (Fτ τ (Fin.natAdd r' b)))
                  (fun b => x' (Fτ τ (Fin.natAdd r' b))) := by
            have h1 : (fun b => (ds' ∘ π') (τ (Fin.natAdd r' b))) =
                (fun b => ds' (Fτ τ (Fin.natAdd r' b))) ∘ Fσ₂ τ := by
              ext b; exact congrArg ds' (hnat b)
            have h2 : (fun b => (x' ∘ π') (τ (Fin.natAdd r' b))) =
                (fun b => x' (Fτ τ (Fin.natAdd r' b))) ∘ Fσ₂ τ := by
              ext b; exact congrArg x' (hnat b)
            rw [h1, h2]
            exact ((ih s' hs' _ _ (fun b => hx _)).2.2.2 (Fσ₂ τ)).2.1
          rw [hfr_eq, hfs_eq, map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul, smul_smul]
          congr 1
          have hmul1 : koszulSign ds' (π' * τ) = koszulSign (ds' ∘ π') τ * koszulSign ds' π' :=
            koszulSign_mul ds' π' τ
          have hmul2 : koszulSign ds' (Fτ τ * blockPerm (Fσ₁ τ) (Fσ₂ τ)) =
              koszulSign (ds' ∘ Fτ τ) (blockPerm (Fσ₁ τ) (Fσ₂ τ)) * koszulSign ds' (Fτ τ) :=
            koszulSign_mul ds' (Fτ τ) (blockPerm (Fσ₁ τ) (Fσ₂ τ))
          rw [← heq, hmul1] at hmul2
          rw [koszulSign_blockPerm] at hmul2
          have hsq1 : koszulSign (fun a => ds' (Fτ τ (Fin.castAdd s' a))) (Fσ₁ τ) *
              koszulSign (fun a => ds' (Fτ τ (Fin.castAdd s' a))) (Fσ₁ τ) = 1 :=
            koszulSign_mul_self _ _
          have hsq2 : koszulSign (fun b => ds' (Fτ τ (Fin.natAdd r' b))) (Fσ₂ τ) *
              koszulSign (fun b => ds' (Fτ τ (Fin.natAdd r' b))) (Fσ₂ τ) = 1 :=
            koszulSign_mul_self _ _
          have hsqπ : koszulSign ds' π' * koszulSign ds' π' = 1 := koszulSign_mul_self _ _
          have hEq : koszulSign (ds' ∘ π') τ * koszulSign ds' π' =
              koszulSign (fun a => ds' (Fτ τ (Fin.castAdd s' a))) (Fσ₁ τ) *
              koszulSign (fun b => ds' (Fτ τ (Fin.natAdd r' b))) (Fσ₂ τ) *
              koszulSign ds' (Fτ τ) := by
            simpa [Function.comp_def] using hmul2
          calc koszulSign (ds' ∘ π') τ *
                koszulSign (fun b => ds' (Fτ τ (Fin.natAdd r' b))) (Fσ₂ τ) *
                koszulSign (fun a => ds' (Fτ τ (Fin.castAdd s' a))) (Fσ₁ τ)
              = koszulSign (ds' ∘ π') τ *
                (koszulSign (fun a => ds' (Fτ τ (Fin.castAdd s' a))) (Fσ₁ τ) *
                 koszulSign (fun b => ds' (Fτ τ (Fin.natAdd r' b))) (Fσ₂ τ)) := by ring
            _
              = (koszulSign (ds' ∘ π') τ * koszulSign ds' π') * koszulSign ds' π' *
                (koszulSign (fun a => ds' (Fτ τ (Fin.castAdd s' a))) (Fσ₁ τ) *
                 koszulSign (fun b => ds' (Fτ τ (Fin.natAdd r' b))) (Fσ₂ τ)) := by
                  rw [mul_assoc (koszulSign (ds' ∘ π') τ), hsqπ, mul_one]
            _ = (koszulSign (fun a => ds' (Fτ τ (Fin.castAdd s' a))) (Fσ₁ τ) *
                 koszulSign (fun b => ds' (Fτ τ (Fin.natAdd r' b))) (Fσ₂ τ) *
                 koszulSign ds' (Fτ τ)) * koszulSign ds' π' *
                (koszulSign (fun a => ds' (Fτ τ (Fin.castAdd s' a))) (Fσ₁ τ) *
                 koszulSign (fun b => ds' (Fτ τ (Fin.natAdd r' b))) (Fσ₂ τ)) := by
                  rw [hEq]
            _ = koszulSign ds' π' * koszulSign ds' (Fτ τ) *
                (koszulSign (fun a => ds' (Fτ τ (Fin.castAdd s' a))) (Fσ₁ τ) *
                 koszulSign (fun a => ds' (Fτ τ (Fin.castAdd s' a))) (Fσ₁ τ)) *
                (koszulSign (fun b => ds' (Fτ τ (Fin.natAdd r' b))) (Fσ₂ τ) *
                 koszulSign (fun b => ds' (Fτ τ (Fin.natAdd r' b))) (Fσ₂ τ)) := by ring
            _ = koszulSign ds' π' * koszulSign ds' (Fτ τ) := by rw [hsq1, hsq2]; ring
      refine ⟨hμ_deg, hf_deg, hq_deg, fun π => ⟨hμ_symm π, ?_, ?_⟩⟩
      · rw [httF_succ_succ, httF_succ_succ, hμ_symm π, map_smul, smul_neg]
      · simp only [httQ, hμ_symm π, map_smul]


/-! ### Part 3: 3-Block Unshuffles, Master Identity, Stasheff Jacobi & L_∞-Morphism (Pillar 1b & 1c) -/

private lemma strictMono_perm_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : StrictMono σ) :
    σ = 1 := by
  have hrange : Set.range (σ : Fin n → Fin n) = Set.range (id : Fin n → Fin n) := by
    rw [σ.range_eq_univ, Set.range_id]
  have hfun : (σ : Fin n → Fin n) = id := (StrictMono.range_inj h strictMono_id).mp hrange
  ext i; exact congrArg Fin.val (congrFun hfun i)

private def httSum {L V W : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    (g : (m : ℕ) → (Fin m → ℤ) → (Fin m → V) → W)
    (n : ℕ) (ds : Fin n → ℤ) (x : Fin n → V) : W :=
  ∑ r : Fin n,
    let r' : ℕ := r.val + 1
    let s' : ℕ := n - r'
    have hsum : r' + s' = n := by omega
    let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
    let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
    ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
      koszulSign ds' τ •
        g (s' + 1)
          (Fin.cons (1 + ∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
                    (fun b => ds' (τ (Fin.natAdd r' b))))
          (Fin.cons (httQ C r'
                      (fun a => ds' (τ (Fin.castAdd s' a)))
                      (fun a => x' (τ (Fin.castAdd s' a))))
                    (fun b => x' (τ (Fin.natAdd r' b))))

private lemma httF_cast {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    {m n : ℕ} (h : m = n) (ds : Fin n → ℤ) (x : Fin n → V) :
    httF C m (ds ∘ Fin.cast h) (x ∘ Fin.cast h) = httF C n ds x := by
  subst h; rfl

private lemma httMu_cast {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    {m n : ℕ} (h : m = n) (ds : Fin n → ℤ) (x : Fin n → V) :
    httMu C m (ds ∘ Fin.cast h) (x ∘ Fin.cast h) = httMu C n ds x := by
  subst h; rfl

private lemma httQ_cast {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    {m n : ℕ} (h : m = n) (ds : Fin n → ℤ) (x : Fin n → V) :
    httQ C m (ds ∘ Fin.cast h) (x ∘ Fin.cast h) = httQ C n ds x := by
  subst h; rfl

private def IsUnshuffle3 (a b c : ℕ) (ρ : Equiv.Perm (Fin (a + b + c))) : Prop :=
  (∀ i j : Fin a, i < j →
    ρ (Fin.castAdd c (Fin.castAdd b i)) < ρ (Fin.castAdd c (Fin.castAdd b j))) ∧
  (∀ i j : Fin b, i < j →
    ρ (Fin.castAdd c (Fin.natAdd a i)) < ρ (Fin.castAdd c (Fin.natAdd a j))) ∧
  (∀ i j : Fin c, i < j →
    ρ (Fin.natAdd (a + b) i) < ρ (Fin.natAdd (a + b) j))

private instance (a b c : ℕ) (ρ : Equiv.Perm (Fin (a + b + c))) :
    Decidable (IsUnshuffle3 a b c ρ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private lemma unsh3_left_mem {a b c : ℕ} {τ : Equiv.Perm (Fin (a + b + c))}
    {σ : Equiv.Perm (Fin (a + b))}
    (hτ : IsUnshuffle (a + b) c τ) (hσ : IsUnshuffle a b σ) :
    IsUnshuffle3 a b c (τ * blockPerm σ (1 : Equiv.Perm (Fin c))) := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · simp only [Equiv.Perm.mul_apply, blockPerm_castAdd]
    exact hτ.1 _ _ (hσ.1 i j hij)
  · simp only [Equiv.Perm.mul_apply, blockPerm_castAdd]
    exact hτ.1 _ _ (hσ.2 i j hij)
  · simp only [Equiv.Perm.mul_apply, blockPerm_natAdd, Equiv.Perm.coe_one, id_eq]
    exact hτ.2 i j hij

private lemma unsh3_left_surj {a b c : ℕ} {ρ : Equiv.Perm (Fin (a + b + c))}
    (hρ : IsUnshuffle3 a b c ρ) :
    ∃ (τ : Equiv.Perm (Fin (a + b + c))) (σ : Equiv.Perm (Fin (a + b))),
      IsUnshuffle (a + b) c τ ∧ IsUnshuffle a b σ ∧
      ρ = τ * blockPerm σ (1 : Equiv.Perm (Fin c)) := by
  obtain ⟨τ, σ₁, σ₂, hτ, heq⟩ := unshuffle_factor_exists (r := a + b) (s := c) ρ
  have hσ₂ : σ₂ = 1 := by
    apply strictMono_perm_eq_one
    intro i j hij
    have h1 := hρ.2.2 i j hij
    rw [heq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, blockPerm_natAdd, blockPerm_natAdd] at h1
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq2 | hlt2
    · exact ne_of_lt hij (σ₂.injective heq2.symm)
    · exact not_lt_of_gt (hτ.2 _ _ hlt2) h1
  subst hσ₂
  have hσ₁ : IsUnshuffle a b σ₁ := by
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · have h1 := hρ.1 i j hij
      rw [heq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, blockPerm_castAdd, blockPerm_castAdd] at h1
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with h2 | h2
      · exact ne_of_lt hij (Fin.castAdd_injective a b (σ₁.injective h2.symm))
      · exact not_lt_of_gt (hτ.1 _ _ h2) h1
    · have h1 := hρ.2.1 i j hij
      rw [heq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, blockPerm_castAdd, blockPerm_castAdd] at h1
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with h2 | h2
      · exact ne_of_lt hij (Fin.natAdd_injective b a (σ₁.injective h2.symm))
      · exact not_lt_of_gt (hτ.1 _ _ h2) h1
  exact ⟨τ, σ₁, hτ, hσ₁, heq⟩

private lemma unsh3_right_mem {a b c : ℕ} {τ : Equiv.Perm (Fin (a + (b + c)))}
    {σ : Equiv.Perm (Fin (b + c))}
    (hτ : IsUnshuffle a (b + c) τ) (hσ : IsUnshuffle b c σ) :
    IsUnshuffle3 a b c (permCast (add_assoc a b c).symm (τ * blockPerm (1 : Equiv.Perm (Fin a)) σ)) := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · have hcast : ∀ k : Fin a, Fin.cast (add_assoc a b c) (Fin.castAdd c (Fin.castAdd b k)) =
        Fin.castAdd (b + c) k := fun k => by ext; simp
    simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, hcast,
      Equiv.Perm.mul_apply, blockPerm_castAdd, Equiv.Perm.coe_one, id_eq]
    exact Fin.lt_def.mpr (by simpa using hτ.1 i j hij)
  · have hcast : ∀ k : Fin b, Fin.cast (add_assoc a b c) (Fin.castAdd c (Fin.natAdd a k)) =
        Fin.natAdd a (Fin.castAdd c k) := fun k => by ext; simp
    simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, hcast,
      Equiv.Perm.mul_apply, blockPerm_natAdd]
    exact Fin.lt_def.mpr (by simpa using hτ.2 _ _ (hσ.1 i j hij))
  · have hcast : ∀ k : Fin c, Fin.cast (add_assoc a b c) (Fin.natAdd (a + b) k) =
        Fin.natAdd a (Fin.natAdd b k) := fun k => by ext; simp [add_assoc]
    simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, hcast,
      Equiv.Perm.mul_apply, blockPerm_natAdd]
    exact Fin.lt_def.mpr (by simpa using hτ.2 _ _ (hσ.2 i j hij))

private lemma unsh3_right_surj {a b c : ℕ} {ρ : Equiv.Perm (Fin (a + b + c))}
    (hρ : IsUnshuffle3 a b c ρ) :
    ∃ (τ : Equiv.Perm (Fin (a + (b + c)))) (σ : Equiv.Perm (Fin (b + c))),
      IsUnshuffle a (b + c) τ ∧ IsUnshuffle b c σ ∧
      ρ = permCast (add_assoc a b c).symm (τ * blockPerm (1 : Equiv.Perm (Fin a)) σ) := by
  let ρ' : Equiv.Perm (Fin (a + (b + c))) := permCast (add_assoc a b c) ρ
  obtain ⟨τ, σ₁, σ₂, hτ, heq⟩ := unshuffle_factor_exists (r := a) (s := b + c) ρ'
  have hσ₁ : σ₁ = 1 := by
    apply strictMono_perm_eq_one
    intro i j hij
    have h1 : ρ' (Fin.castAdd (b + c) i) < ρ' (Fin.castAdd (b + c) j) := by
      have := hρ.1 i j hij
      exact Fin.lt_def.mpr (by
        change (ρ (Fin.cast (add_assoc a b c).symm (Fin.castAdd (b + c) i))).val <
               (ρ (Fin.cast (add_assoc a b c).symm (Fin.castAdd (b + c) j))).val
        have hi : Fin.cast (add_assoc a b c).symm (Fin.castAdd (b + c) i) =
            Fin.castAdd c (Fin.castAdd b i) := by ext; simp
        have hj : Fin.cast (add_assoc a b c).symm (Fin.castAdd (b + c) j) =
            Fin.castAdd c (Fin.castAdd b j) := by ext; simp
        rw [hi, hj]; exact this)
    rw [heq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, blockPerm_castAdd, blockPerm_castAdd] at h1
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with h2 | h2
    · exact ne_of_lt hij (σ₁.injective h2.symm)
    · exact not_lt_of_gt (hτ.1 _ _ h2) h1
  subst hσ₁
  have hσ₂ : IsUnshuffle b c σ₂ := by
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · have h1 : ρ' (Fin.natAdd a (Fin.castAdd c i)) < ρ' (Fin.natAdd a (Fin.castAdd c j)) := by
        have := hρ.2.1 i j hij
        exact Fin.lt_def.mpr (by
          change (ρ (Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c i)))).val <
                 (ρ (Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c j)))).val
          have hi : Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c i)) =
              Fin.castAdd c (Fin.natAdd a i) := by ext; simp
          have hj : Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c j)) =
              Fin.castAdd c (Fin.natAdd a j) := by ext; simp
          rw [hi, hj]; exact this)
      rw [heq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, blockPerm_natAdd, blockPerm_natAdd] at h1
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with h2 | h2
      · exact ne_of_lt hij (Fin.castAdd_injective b c (σ₂.injective h2.symm))
      · exact not_lt_of_gt (hτ.2 _ _ h2) h1
    · have h1 : ρ' (Fin.natAdd a (Fin.natAdd b i)) < ρ' (Fin.natAdd a (Fin.natAdd b j)) := by
        have := hρ.2.2 i j hij
        exact Fin.lt_def.mpr (by
          change (ρ (Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b i)))).val <
                 (ρ (Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b j)))).val
          have hi : Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b i)) =
              Fin.natAdd (a + b) i := by ext; simp [add_assoc]
          have hj : Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b j)) =
              Fin.natAdd (a + b) j := by ext; simp [add_assoc]
          rw [hi, hj]; exact this)
      rw [heq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, blockPerm_natAdd, blockPerm_natAdd] at h1
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with h2 | h2
      · exact ne_of_lt hij (Fin.natAdd_injective c b (σ₂.injective h2.symm))
      · exact not_lt_of_gt (hτ.2 _ _ h2) h1
  refine ⟨τ, σ₂, hτ, hσ₂, ?_⟩
  rw [← heq]
  ext i
  simp [ρ', permCast]

private def liftZero {d : ℕ} (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) :=
  Equiv.permCongr (finSuccEquiv d).symm (Equiv.optionCongr σ)

private lemma liftZero_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) : liftZero σ 0 = 0 := by
  simp [liftZero]

private lemma liftZero_succ {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    liftZero σ (Fin.succ i) = Fin.succ (σ i) := by
  simp [liftZero]

private lemma koszulSign_liftZero {d : ℕ} (d0 : ℤ) (ds : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    koszulSign (Fin.cons d0 ds) (liftZero σ) = koszulSign ds σ := by
  unfold koszulSign
  set S := Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) =>
    p.1 < p.2 ∧ liftZero σ p.2 < liftZero σ p.1)
  set S' := Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2 ∧ σ p.2 < σ p.1)
  have hS : S = S'.image (fun p => (Fin.succ p.1, Fin.succ p.2)) := by
    ext ⟨i, j⟩
    simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro ⟨hij, hinv⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rw [liftZero_zero] at hinv
        exact absurd hinv (not_lt_of_ge (Fin.zero_le _))
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hij (not_lt_of_ge (Fin.zero_le _))
        · rw [liftZero_succ, liftZero_succ] at hinv
          exact ⟨(i', j'), ⟨Fin.succ_lt_succ_iff.mp hij, Fin.succ_lt_succ_iff.mp hinv⟩, rfl, rfl⟩
    · rintro ⟨⟨i', j'⟩, ⟨h1, h2⟩, rfl, rfl⟩
      rw [liftZero_succ, liftZero_succ]
      exact ⟨Fin.succ_lt_succ_iff.mpr h1, Fin.succ_lt_succ_iff.mpr h2⟩
  rw [hS, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro p _
    simp [liftZero_succ]
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.succ_injective d h.1) (Fin.succ_injective d h.2)

private lemma unsh_swap_mem {r s : ℕ} {τ : Equiv.Perm (Fin (r + s))} (hτ : IsUnshuffle r s τ) :
    IsUnshuffle s r (permCast (add_comm r s) (τ * swapPerm r s)) := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply,
      swapPerm_castAdd]
    exact Fin.lt_def.mpr (by simpa using hτ.2 i j hij)
  · simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply,
      swapPerm_natAdd]
    exact Fin.lt_def.mpr (by simpa using hτ.1 i j hij)

private lemma swapPerm_inv_apply {r s : ℕ} (i : Fin (r + s)) :
    (swapPerm r s)⁻¹ i =
      Fin.cast (add_comm s r) (Fin.addCases (fun a => Fin.natAdd s a) (fun b => Fin.castAdd r b) i) := by
  apply (swapPerm r s).injective
  have hinv : (swapPerm r s) ((swapPerm r s)⁻¹ i) = i := Equiv.apply_symm_apply _ _
  rw [hinv]
  rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · simp only [Fin.addCases_left]; exact (swapPerm_natAdd a).symm
  · simp only [Fin.addCases_right]; exact (swapPerm_castAdd b).symm

private lemma unsh_swap_eq_iff {r s r2 s2 : ℕ} (hr : r2 = s) (hs : s2 = r)
    (τ : Equiv.Perm (Fin (r + s))) :
    IsUnshuffle r s τ ↔
      IsUnshuffle r2 s2 (permCast (by omega : r + s = r2 + s2) (τ * swapPerm r s)) := by
  cases hr; cases hs
  constructor
  · intro hτ; exact unsh_swap_mem hτ
  · intro hτ'
    have h1 := unsh_swap_mem hτ'
    have hback : permCast (add_comm s r) (permCast (add_comm r s) (τ * swapPerm r s) * swapPerm s r) = τ := by
      ext i
      rcases fin_add_cases i with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have hcast : Fin.cast (add_comm r s) (Fin.castAdd s a) =
            Fin.cast (add_comm r s) (Fin.castAdd s a) := rfl
        simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
          Equiv.Perm.mul_apply, swapPerm_castAdd, swapPerm_natAdd, Fin.val_cast]
      · simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
          Equiv.Perm.mul_apply, swapPerm_natAdd, swapPerm_castAdd, Fin.val_cast]
    rwa [hback] at h1

/-- Expanding `httMu` on a `Fin.cons` argument splits into `0` in the left vs right block;
by graded symmetry of `DL.b` the two halves are equal, cancelling `1/2`. -/
private lemma httMu_cons_eq {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    (d : ℕ) (hd : 1 ≤ d) (d0 : ℤ) (ds : Fin d → ℤ) (y0 : V) (y : Fin d → V)
    (hy0 : DV.IsDeg d0 y0) (hy : ∀ i, DV.IsDeg (ds i) (y i)) :
    httMu C (d + 1) (Fin.cons d0 ds) (Fin.cons y0 y) =
      ∑ b : Fin d,
        let b' : ℕ := b.val
        let c' : ℕ := d - b'
        have hsum : b' + c' = d := by omega
        let ds' : Fin (b' + c') → ℤ := ds ∘ Fin.cast hsum
        let y' : Fin (b' + c') → V := y ∘ Fin.cast hsum
        ∑ σ ∈ Finset.univ.filter (IsUnshuffle b' c'),
          koszulSign ds' σ •
            DL.b
              (httF C (b' + 1)
                (Fin.cons d0 (fun a => ds' (σ (Fin.castAdd c' a))))
                (Fin.cons y0 (fun a => y' (σ (Fin.castAdd c' a)))))
              (httF C c'
                (fun j => ds' (σ (Fin.natAdd b' j)))
                (fun j => y' (σ (Fin.natAdd b' j)))) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [httMu_succ_succ]
  have hcons_deg : ∀ j : Fin (k + 2), DV.IsDeg (Fin.cons (α := fun _ => ℤ) d0 ds j) (Fin.cons (α := fun _ => V) y0 y j) := by
    intro j
    by_cases hj : j = 0
    · subst hj; simpa using hy0
    · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj; simpa using hy j'
  have hsplit : ∀ (r : Fin (k + 1)),
      let r' : ℕ := r.val + 1
      let s' : ℕ := (k + 2) - r'
      have hsum : r' + s' = k + 2 := by omega
      let ds' : Fin (r' + s') → ℤ := (Fin.cons d0 ds) ∘ Fin.cast hsum
      let x' : Fin (r' + s') → V := (Fin.cons y0 y) ∘ Fin.cast hsum
      (∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
        koszulSign ds' τ •
          DL.b
            (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
            (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) =
      (∑ τ ∈ (Finset.univ.filter (IsUnshuffle r' s')).filter (fun τ => τ ⟨0, by omega⟩ = ⟨0, by omega⟩),
        koszulSign ds' τ •
          DL.b
            (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
            (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) +
      (∑ τ ∈ (Finset.univ.filter (IsUnshuffle r' s')).filter (fun τ => τ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩),
        koszulSign ds' τ •
          DL.b
            (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
            (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) := by
    intro r
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hpart2_eq :
      (∑ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := (Fin.cons d0 ds) ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := (Fin.cons y0 y) ∘ Fin.cast hsum
        ∑ τ ∈ (Finset.univ.filter (IsUnshuffle r' s')).filter (fun τ => τ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩),
          koszulSign ds' τ •
            DL.b
              (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) =
      (∑ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := (Fin.cons d0 ds) ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := (Fin.cons y0 y) ∘ Fin.cast hsum
        ∑ τ ∈ (Finset.univ.filter (IsUnshuffle r' s')).filter (fun τ => τ ⟨0, by omega⟩ = ⟨0, by omega⟩),
          koszulSign ds' τ •
            DL.b
              (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) := by
    refine Finset.sum_bij (fun r _ => (⟨k - r.val, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h; ext; simp only [Fin.mk.injEq] at h; omega
    · intro r _
      exact ⟨⟨k - r.val, by omega⟩, Finset.mem_univ _, by ext; simp; omega⟩
    · intro r _
      let r' : ℕ := r.val + 1
      let s' : ℕ := (k + 2) - r'
      have hsum : r' + s' = k + 2 := by omega
      let r2 : Fin (k + 1) := ⟨k - r.val, by omega⟩
      have hr2 : r2.val + 1 = s' := by dsimp [r2, s', r']; omega
      have hs2 : (k + 2) - (r2.val + 1) = r' := by dsimp [r2, s', r']; omega
      refine Finset.sum_bij
        (fun τ _ => permCast (by omega : r' + s' = (r2.val + 1) + ((k + 2) - (r2.val + 1))) (τ * swapPerm r' s'))
        ?_ ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        have hzero : τ (Fin.natAdd r' ⟨0, by omega⟩) = ⟨0, by omega⟩ := by
          obtain ⟨idx, hidx⟩ : ∃ idx : Fin (r' + s'), τ idx = ⟨0, by omega⟩ :=
            ⟨τ.symm ⟨0, by omega⟩, Equiv.apply_symm_apply _ _⟩
          rcases fin_add_cases idx with ⟨a, rfl⟩ | ⟨b, rfl⟩
          · exfalso
            have ha0 : a = ⟨0, by omega⟩ := by
              by_contra hne
              have hpos : (⟨0, by omega⟩ : Fin r') < a :=
                Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun h => hne (Fin.ext h)))
              have hlt := hτ.1.1 ⟨0, by omega⟩ a hpos
              rw [hidx] at hlt
              exact absurd hlt (not_lt_of_ge (Fin.zero_le _))
            rw [ha0] at hidx
            have h0 : Fin.castAdd s' (⟨0, by omega⟩ : Fin r') = ⟨0, by omega⟩ := by ext; simp
            rw [h0] at hidx
            exact hτ.2 hidx
          · have hb0 : b = ⟨0, by omega⟩ := by
              by_contra hne
              have hpos : (⟨0, by omega⟩ : Fin s') < b :=
                Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun h => hne (Fin.ext h)))
              have hlt := hτ.1.2 ⟨0, by omega⟩ b hpos
              rw [hidx] at hlt
              exact absurd hlt (not_lt_of_ge (Fin.zero_le _))
            rwa [hb0] at hidx
        refine ⟨(unsh_swap_eq_iff hr2 hs2 τ).mp hτ.1, ?_⟩
        ext
        have h0 : Fin.cast (by omega : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = r' + s') ⟨0, by omega⟩ =
            Fin.cast (add_comm s' r') (Fin.castAdd r' ⟨0, by omega⟩) := by ext; simp
        simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, h0,
          Equiv.Perm.mul_apply, swapPerm_castAdd, hzero, Fin.val_cast]
      · intro τ₁ _ τ₂ _ h
        have h1 : τ₁ * swapPerm r' s' = τ₂ * swapPerm r' s' := by
          ext i
          have := congrArg (fun p => (p (Fin.cast (by omega) i)).val) h
          simpa [permCast] using this
        exact mul_right_cancel h1
      · intro τ' hτ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
        let τ : Equiv.Perm (Fin (r' + s')) :=
          permCast (by omega : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = r' + s') τ' * (swapPerm r' s')⁻¹
        have hback : permCast (by omega : r' + s' = (r2.val + 1) + ((k + 2) - (r2.val + 1))) (τ * swapPerm r' s') = τ' := by
          ext i; simp [τ, permCast]
        refine ⟨τ, ?_, hback⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(unsh_swap_eq_iff hr2 hs2 τ).mpr (by rw [hback]; exact hτ'.1), ?_⟩
        intro h0
        have h1 : τ ⟨0, by omega⟩ = Fin.cast (by omega) (τ' (Fin.natAdd (r2.val + 1) ⟨0, by omega⟩)) := by
          have h0' : (⟨0, by omega⟩ : Fin (r' + s')) = Fin.castAdd s' ⟨0, by omega⟩ := rfl
          rw [h0']
          simp only [τ, Equiv.Perm.mul_apply, swapPerm_inv_apply, Fin.addCases_left, permCast,
            Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
          congr 2; ext; simp [hr2]
        rw [h1] at h0
        have h2 : τ' (Fin.natAdd (r2.val + 1) ⟨0, by omega⟩) = ⟨0, by omega⟩ := by
          ext; simpa using congrArg Fin.val h0
        have h3 := τ'.injective (h2.trans hτ'.2.symm)
        have h4 := congrArg Fin.val h3
        simp at h4
      · intro τ _
        let ds' : Fin (r' + s') → ℤ := (Fin.cons d0 ds) ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := (Fin.cons y0 y) ∘ Fin.cast hsum
        have hsum2 : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = k + 2 := by omega
        let ds2 : Fin ((r2.val + 1) + ((k + 2) - (r2.val + 1))) → ℤ := (Fin.cons d0 ds) ∘ Fin.cast hsum2
        let x2 : Fin ((r2.val + 1) + ((k + 2) - (r2.val + 1))) → V := (Fin.cons y0 y) ∘ Fin.cast hsum2
        let τ2 := permCast (by omega : r' + s' = (r2.val + 1) + ((k + 2) - (r2.val + 1))) (τ * swapPerm r' s')
        have hdeg_r : DL.IsDeg (∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
            (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a)))) :=
          (pillar1a_all DL DV C r' _ _ (fun a => hcons_deg _)).2.1
        have hdeg_s : DL.IsDeg (∑ b : Fin s', ds' (τ (Fin.natAdd r' b)))
            (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b)))) :=
          (pillar1a_all DL DV C s' _ _ (fun b => hcons_deg _)).2.1
        have hsymm := DL.b_symm hdeg_r hdeg_s
        have hfr_eq : httF C ((k + 2) - (r2.val + 1))
            (fun b => ds2 (τ2 (Fin.natAdd (r2.val + 1) b)))
            (fun b => x2 (τ2 (Fin.natAdd (r2.val + 1) b))) =
            httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))) := by
          rw [← httF_cast C hs2]
          congr 1
          · ext b; simp only [Function.comp_def, ds2, ds', τ2, permCast, Equiv.permCongr_apply,
              finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
            have hb : Fin.cast (by omega : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = r' + s')
                (Fin.natAdd (r2.val + 1) b) = Fin.cast (add_comm s' r') (Fin.natAdd s' (Fin.cast hs2 b)) := by
              ext; simp [hr2, r', s']; omega
            rw [hb, swapPerm_natAdd]; rfl
          · ext b; simp only [Function.comp_def, x2, x', τ2, permCast, Equiv.permCongr_apply,
              finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
            have hb : Fin.cast (by omega : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = r' + s')
                (Fin.natAdd (r2.val + 1) b) = Fin.cast (add_comm s' r') (Fin.natAdd s' (Fin.cast hs2 b)) := by
              ext; simp [hr2, r', s']; omega
            rw [hb, swapPerm_natAdd]; rfl
        have hfs_eq : httF C (r2.val + 1)
            (fun a => ds2 (τ2 (Fin.castAdd ((k + 2) - (r2.val + 1)) a)))
            (fun a => x2 (τ2 (Fin.castAdd ((k + 2) - (r2.val + 1)) a))) =
            httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))) := by
          rw [← httF_cast C hr2]
          congr 1
          · ext a; simp only [Function.comp_def, ds2, ds', τ2, permCast, Equiv.permCongr_apply,
              finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
            have ha : Fin.cast (by omega : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = r' + s')
                (Fin.castAdd _ a) = Fin.cast (add_comm s' r') (Fin.castAdd r' (Fin.cast hr2 a)) := by
              ext; simp
            rw [ha, swapPerm_castAdd]; rfl
          · ext a; simp only [Function.comp_def, x2, x', τ2, permCast, Equiv.permCongr_apply,
              finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
            have ha : Fin.cast (by omega : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = r' + s')
                (Fin.castAdd _ a) = Fin.cast (add_comm s' r') (Fin.castAdd r' (Fin.cast hr2 a)) := by
              ext; simp
            rw [ha, swapPerm_castAdd]; rfl
        have hsign : koszulSign ds2 τ2 =
            parSign (∑ a : Fin r', ds' (τ (Fin.castAdd s' a))) (∑ b : Fin s', ds' (τ (Fin.natAdd r' b))) *
              koszulSign ds' τ := by
          dsimp only [τ2]
          rw [koszulSign_permCast]
          have hds_eq : ds2 ∘ Fin.cast (by omega : r' + s' = (r2.val + 1) + ((k + 2) - (r2.val + 1))) = ds' := by
            ext i; simp [ds2, ds']
          rw [hds_eq, koszulSign_mul, koszulSign_swapPerm]
          rfl
        change koszulSign ds' τ • DL.b _ _ = koszulSign ds2 τ2 • DL.b _ _
        rw [hfr_eq, hfs_eq, hsymm, hsign, smul_smul]
        congr 1
        have hsq := parSign_mul_self (∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
          (∑ b : Fin s', ds' (τ (Fin.natAdd r' b)))
        calc koszulSign ds' τ
            = (parSign (∑ a : Fin r', ds' (τ (Fin.castAdd s' a))) (∑ b : Fin s', ds' (τ (Fin.natAdd r' b))) *
               parSign (∑ a : Fin r', ds' (τ (Fin.castAdd s' a))) (∑ b : Fin s', ds' (τ (Fin.natAdd r' b)))) *
              koszulSign ds' τ := by rw [hsq, one_mul]
          _ = _ := by ring
  rw [hpart2_eq, ← two_smul ℚ, smul_smul]
  norm_num
  -- Now match each b : Fin (k + 1) via liftZero : Unsh(b', c') ≃ {τ ∈ Unsh(b'+1, c') | τ 0 = 0}
  apply Finset.sum_congr rfl
  intro b _
  let b' : ℕ := b.val
  let c' : ℕ := (k + 1) - b'
  have hsum_d : b' + c' = k + 1 := by omega
  have hsum_big : (b' + 1) + c' = k + 2 := by omega
  have hc_eq : (k + 2) - (b.val + 1) = c' := by omega
  let ds' : Fin (b' + c') → ℤ := ds ∘ Fin.cast hsum_d
  let y' : Fin (b' + c') → V := y ∘ Fin.cast hsum_d
  symm
  refine Finset.sum_bij
    (fun σ _ => permCast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1))) (liftZero σ))
    ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i j hij => ?_, fun i j hij => ?_⟩⟩, ?_⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hij (lt_irrefl _)
        · have hi0 : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1)
              (Fin.castAdd _ 0) = 0 := by ext; simp
          have hj0 : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1)
              (Fin.castAdd _ (Fin.succ j')) = Fin.succ (Fin.castAdd c' j') := by ext; simp
          simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, hi0, hj0,
            liftZero_zero, liftZero_succ]
          exact Fin.lt_def.mpr (by simp)
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hij (not_lt_of_ge (Fin.zero_le _))
        · have hi0 : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1)
              (Fin.castAdd _ (Fin.succ i')) = Fin.succ (Fin.castAdd c' i') := by ext; simp
          have hj0 : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1)
              (Fin.castAdd _ (Fin.succ j')) = Fin.succ (Fin.castAdd c' j') := by ext; simp
          simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, hi0, hj0,
            liftZero_succ]
          exact Fin.lt_def.mpr (by simpa using hσ.1 i' j' (Fin.succ_lt_succ_iff.mp hij))
    · have hi0 : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1)
          (Fin.natAdd (b.val + 1) i) = Fin.succ (Fin.natAdd b' (Fin.cast hc_eq i)) := by
        ext; simp [b']; omega
      have hj0 : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1)
          (Fin.natAdd (b.val + 1) j) = Fin.succ (Fin.natAdd b' (Fin.cast hc_eq j)) := by
        ext; simp [b']; omega
      simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, hi0, hj0,
        liftZero_succ]
      exact Fin.lt_def.mpr (by simpa using hσ.2 (Fin.cast hc_eq i) (Fin.cast hc_eq j) (Fin.lt_def.mpr hij))
    · ext
      simp [permCast, liftZero_zero]
  · intro σ₁ _ σ₂ _ h
    ext i
    have h1 := congrArg (fun p => (p (Fin.cast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1))) (Fin.succ i))).val) h
    have hc : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1)
        (Fin.cast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1))) (Fin.succ i)) = Fin.succ i := by
      ext; simp
    simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, hc,
      liftZero_succ, Fin.val_cast, Fin.val_succ] at h1
    omega
  · intro τ hτ
    have hτ := (Finset.mem_filter.mp hτ)
    have hτ_unsh := (Finset.mem_filter.mp hτ.1).2
    have hτ_zero := hτ.2
    have hτ : IsUnshuffle (b.val + 1) ((k + 2) - (b.val + 1)) τ ∧ τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := ⟨hτ_unsh, hτ_zero⟩
    let τ1 : Equiv.Perm (Fin ((b' + c') + 1)) :=
      permCast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1) τ
    have hτ1_0 : τ1 0 = 0 := by
      ext; simpa [τ1, permCast] using congrArg Fin.val hτ.2
    let g : Fin (b' + c') → Fin (b' + c') := fun i =>
      Fin.pred (τ1 (Fin.succ i)) (fun h0 => Fin.succ_ne_zero i (τ1.injective (h0.trans hτ1_0.symm)))
    have hg_inj : Function.Injective g := fun i j hij => by
      have h1 : τ1 (Fin.succ i) = τ1 (Fin.succ j) := by
        have := congrArg Fin.succ hij
        simpa [g] using this
      exact Fin.succ_injective _ (τ1.injective h1)
    let σ : Equiv.Perm (Fin (b' + c')) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hlift : liftZero σ = τ1 := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rw [liftZero_zero, hτ1_0]
      · rw [liftZero_succ]; simp [σ, g]
    refine ⟨σ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
      · have h1 := hτ.1.1 (Fin.succ i) (Fin.succ j) (Fin.succ_lt_succ_iff.mpr hij)
        have h2 : Fin.succ (σ (Fin.castAdd c' i)) < Fin.succ (σ (Fin.castAdd c' j)) := by
          rw [← liftZero_succ, ← liftZero_succ, hlift]
          have hi : Fin.cast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1)))
              (Fin.succ (Fin.castAdd c' i)) = Fin.castAdd ((k + 2) - (b.val + 1)) (Fin.succ i) := by
            ext; simp
          have hj : Fin.cast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1)))
              (Fin.succ (Fin.castAdd c' j)) = Fin.castAdd ((k + 2) - (b.val + 1)) (Fin.succ j) := by
            ext; simp
          exact Fin.lt_def.mpr (by simpa [τ1, permCast, hi, hj] using h1)
        exact Fin.succ_lt_succ_iff.mp h2
      · have h1 := hτ.1.2 (Fin.cast hc_eq.symm i) (Fin.cast hc_eq.symm j) (Fin.lt_def.mpr hij)
        have h2 : Fin.succ (σ (Fin.natAdd b' i)) < Fin.succ (σ (Fin.natAdd b' j)) := by
          rw [← liftZero_succ, ← liftZero_succ, hlift]
          have hi : Fin.cast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1)))
              (Fin.succ (Fin.natAdd b' i)) = Fin.natAdd (b.val + 1) (Fin.cast hc_eq.symm i) := by
            ext; simp [b']; omega
          have hj : Fin.cast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1)))
              (Fin.succ (Fin.natAdd b' j)) = Fin.natAdd (b.val + 1) (Fin.cast hc_eq.symm j) := by
            ext; simp [b']; omega
          exact Fin.lt_def.mpr (by simpa [τ1, permCast, hi, hj] using h1)
        exact Fin.succ_lt_succ_iff.mp h2
    · rw [hlift]; ext i; simp [τ1, permCast]
  · intro σ _
    have hsign : koszulSign ((Fin.cons d0 ds) ∘ Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = k + 2))
        (permCast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1))) (liftZero σ)) =
        koszulSign ds' σ := by
      rw [koszulSign_permCast]
      have hds_eq : ((Fin.cons d0 ds) ∘ Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = k + 2)) ∘
          Fin.cast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1))) =
          Fin.cons d0 ds' := by
        ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · simp
        · simp [ds']
      rw [hds_eq, koszulSign_liftZero]
    rw [hsign]
    congr 1
    have hL : httF C (b' + 1)
        (Fin.cons d0 (fun a => ds' (σ (Fin.castAdd c' a))))
        (Fin.cons y0 (fun a => y' (σ (Fin.castAdd c' a)))) =
        httF C (b.val + 1)
          (fun a => ((Fin.cons d0 ds) ∘ Fin.cast (by omega))
            (permCast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1))) (liftZero σ) (Fin.castAdd _ a)))
          (fun a => ((Fin.cons y0 y) ∘ Fin.cast (by omega))
            (permCast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1))) (liftZero σ) (Fin.castAdd _ a))) := by
      congr 1
      · ext a
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
        · have h0 : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1) (Fin.castAdd _ 0) = 0 := by
            ext; simp
          simp [permCast, h0, liftZero_zero]
        · have ha : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1)
              (Fin.castAdd _ (Fin.succ a')) = Fin.succ (Fin.castAdd c' a') := by ext; simp
          simp [permCast, ha, liftZero_succ, ds']
      · ext a
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
        · have h0 : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1) (Fin.castAdd _ 0) = 0 := by
            ext; simp
          simp [permCast, h0, liftZero_zero]
        · have ha : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1)
              (Fin.castAdd _ (Fin.succ a')) = Fin.succ (Fin.castAdd c' a') := by ext; simp
          simp [permCast, ha, liftZero_succ, y']
    have hR : httF C c'
        (fun j => ds' (σ (Fin.natAdd b' j)))
        (fun j => y' (σ (Fin.natAdd b' j))) =
        httF C ((k + 2) - (b.val + 1))
          (fun j => ((Fin.cons d0 ds) ∘ Fin.cast (by omega))
            (permCast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1))) (liftZero σ) (Fin.natAdd (b.val + 1) j)))
          (fun j => ((Fin.cons y0 y) ∘ Fin.cast (by omega))
            (permCast (by omega : (b' + c') + 1 = (b.val + 1) + ((k + 2) - (b.val + 1))) (liftZero σ) (Fin.natAdd (b.val + 1) j))) := by
      rw [← httF_cast C hc_eq.symm]
      congr 1
      · ext j
        have hj : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1)
            (Fin.natAdd (b.val + 1) (Fin.cast hc_eq.symm j)) = Fin.succ (Fin.natAdd b' j) := by
          ext; simp [b']; omega
        simp [permCast, hj, liftZero_succ, ds']
      · ext j
        have hj : Fin.cast (by omega : (b.val + 1) + ((k + 2) - (b.val + 1)) = (b' + c') + 1)
            (Fin.natAdd (b.val + 1) (Fin.cast hc_eq.symm j)) = Fin.succ (Fin.natAdd b' j) := by
          ext; simp [b']; omega
        simp [permCast, hj, liftZero_succ, y']
    exact congrArg₂ (fun u v => DL.b u v) hL hR


/-- Triple-block unshuffle sum over all `a, b, c` with `a + b + c = n` and `a ≥ 1, c ≥ 1`
(with `b ≥ 0` or `b ≥ 1`). -/
private lemma sum_unsh_left_eq_unsh3 {W : Type} [AddCommGroup W] [Module ℚ W]
    (a b c : ℕ) (ds : Fin (a + b + c) → ℤ)
    (F : Equiv.Perm (Fin (a + b + c)) → W) :
    (∑ τ ∈ Finset.univ.filter (IsUnshuffle (a + b) c),
      ∑ σ ∈ Finset.univ.filter (IsUnshuffle a b),
        (koszulSign (ds ∘ τ ∘ Fin.castAdd c) σ * koszulSign ds τ) •
          F (τ * blockPerm σ (1 : Equiv.Perm (Fin c)))) =
    ∑ ρ ∈ Finset.univ.filter (IsUnshuffle3 a b c), koszulSign ds ρ • F ρ := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun p _ => p.1 * blockPerm p.2 (1 : Equiv.Perm (Fin c))) ?_ ?_ ?_ ?_
  · intro ⟨τ, σ⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact unsh3_left_mem hp.1 hp.2
  · intro ⟨τ₁, σ₁⟩ hp₁ ⟨τ₂, σ₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hu := unshuffle_factor_unique hp₁.1 hp₂.1 heq
    exact Prod.ext hu.1 hu.2.1
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    obtain ⟨τ, σ, hτ, hσ, heq⟩ := unsh3_left_surj hρ
    exact ⟨(τ, σ), by simp [hτ, hσ], heq.symm⟩
  · intro ⟨τ, σ⟩ _
    rw [koszulSign_mul, koszulSign_blockPerm, koszulSign_one, mul_one]
    rfl

private lemma sum_unsh_right_eq_unsh3 {W : Type} [AddCommGroup W] [Module ℚ W]
    (a b c : ℕ) (ds : Fin (a + b + c) → ℤ)
    (F : Equiv.Perm (Fin (a + b + c)) → W) :
    (∑ τ ∈ Finset.univ.filter (IsUnshuffle a (b + c)),
      ∑ σ ∈ Finset.univ.filter (IsUnshuffle b c),
        (koszulSign ((ds ∘ Fin.cast (add_assoc a b c).symm) ∘ τ ∘ Fin.natAdd a) σ *
          koszulSign (ds ∘ Fin.cast (add_assoc a b c).symm) τ) •
          F (permCast (add_assoc a b c).symm (τ * blockPerm (1 : Equiv.Perm (Fin a)) σ))) =
    ∑ ρ ∈ Finset.univ.filter (IsUnshuffle3 a b c), koszulSign ds ρ • F ρ := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun p _ => permCast (add_assoc a b c).symm (p.1 * blockPerm (1 : Equiv.Perm (Fin a)) p.2))
    ?_ ?_ ?_ ?_
  · intro ⟨τ, σ⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact unsh3_right_mem hp.1 hp.2
  · intro ⟨τ₁, σ₁⟩ hp₁ ⟨τ₂, σ₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have heq' : τ₁ * blockPerm (1 : Equiv.Perm (Fin a)) σ₁ =
        τ₂ * blockPerm (1 : Equiv.Perm (Fin a)) σ₂ := by
      ext i
      have := congrArg (fun p => (p (Fin.cast (add_assoc a b c).symm i)).val) heq
      simpa [permCast] using this
    have hu := unshuffle_factor_unique hp₁.1 hp₂.1 heq'
    exact Prod.ext hu.1 hu.2.2
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    obtain ⟨τ, σ, hτ, hσ, heq⟩ := unsh3_right_surj hρ
    exact ⟨(τ, σ), by simp [hτ, hσ], heq.symm⟩
  · intro ⟨τ, σ⟩ _
    rw [koszulSign_permCast, koszulSign_mul, koszulSign_blockPerm, koszulSign_one, one_mul]
    rfl

/-- Cyclic shift on 3-block unshuffles `(a, b, c) ↦ (b, c, a)` via `swapPerm a (b + c)`. -/
private def cycUnsh3 (a b c : ℕ) (ρ : Equiv.Perm (Fin (a + b + c))) :
    Equiv.Perm (Fin (b + c + a)) :=
  permCast (by omega : a + (b + c) = b + c + a)
    (permCast (add_assoc a b c) ρ * swapPerm a (b + c))

private lemma cycUnsh3_mem {a b c : ℕ} {ρ : Equiv.Perm (Fin (a + b + c))}
    (hρ : IsUnshuffle3 a b c ρ) : IsUnshuffle3 b c a (cycUnsh3 a b c ρ) := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · have hi : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.castAdd a (Fin.castAdd c i)) =
        Fin.cast (add_comm (b + c) a) (Fin.castAdd a (Fin.castAdd c i)) := by ext; simp
    have hj : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.castAdd a (Fin.castAdd c j)) =
        Fin.cast (add_comm (b + c) a) (Fin.castAdd a (Fin.castAdd c j)) := by ext; simp
    simp only [cycUnsh3, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, hi, hj,
      Equiv.Perm.mul_apply, swapPerm_castAdd]
    have hi2 : Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c i)) =
        Fin.castAdd c (Fin.natAdd a i) := by ext; simp
    have hj2 : Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c j)) =
        Fin.castAdd c (Fin.natAdd a j) := by ext; simp
    rw [hi2, hj2]
    exact Fin.lt_def.mpr (by simpa using hρ.2.1 i j hij)
  · have hi : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.castAdd a (Fin.natAdd b i)) =
        Fin.cast (add_comm (b + c) a) (Fin.castAdd a (Fin.natAdd b i)) := by ext; simp
    have hj : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.castAdd a (Fin.natAdd b j)) =
        Fin.cast (add_comm (b + c) a) (Fin.castAdd a (Fin.natAdd b j)) := by ext; simp
    simp only [cycUnsh3, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, hi, hj,
      Equiv.Perm.mul_apply, swapPerm_castAdd]
    have hi2 : Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b i)) =
        Fin.natAdd (a + b) i := by ext; simp [add_assoc]
    have hj2 : Fin.cast (add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b j)) =
        Fin.natAdd (a + b) j := by ext; simp [add_assoc]
    rw [hi2, hj2]
    exact Fin.lt_def.mpr (by simpa using hρ.2.2 i j hij)
  · have hi : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.natAdd (b + c) i) =
        Fin.cast (add_comm (b + c) a) (Fin.natAdd (b + c) i) := by ext; simp
    have hj : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.natAdd (b + c) j) =
        Fin.cast (add_comm (b + c) a) (Fin.natAdd (b + c) j) := by ext; simp
    simp only [cycUnsh3, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, hi, hj,
      Equiv.Perm.mul_apply, swapPerm_natAdd]
    have hi2 : Fin.cast (add_assoc a b c).symm (Fin.castAdd (b + c) i) =
        Fin.castAdd c (Fin.castAdd b i) := by ext; simp
    have hj2 : Fin.cast (add_assoc a b c).symm (Fin.castAdd (b + c) j) =
        Fin.castAdd c (Fin.castAdd b j) := by ext; simp
    rw [hi2, hj2]
    exact Fin.lt_def.mpr (by simpa using hρ.1 i j hij)

private lemma cycUnsh3_cube {a b c : ℕ} (ρ : Equiv.Perm (Fin (a + b + c))) :
    cycUnsh3 c a b (cycUnsh3 b c a (cycUnsh3 a b c ρ)) = ρ := by
  ext i
  rcases fin_add_cases i with ⟨ab, rfl⟩ | ⟨ic, rfl⟩
  · rcases fin_add_cases ab with ⟨ia, rfl⟩ | ⟨ib, rfl⟩
    · have h1 : Fin.cast (by omega : a + b + c = c + (a + b)) (Fin.castAdd c (Fin.castAdd b ia)) =
          Fin.cast (add_comm (a + b) c) (Fin.castAdd c (Fin.castAdd b ia)) := by ext; simp
      have h2 : Fin.cast (by omega : c + a + b = b + (c + a)) (Fin.cast (add_assoc c a b).symm (Fin.natAdd c (Fin.castAdd b ia))) =
          Fin.cast (add_comm (c + a) b) (Fin.castAdd b (Fin.natAdd c ia)) := by ext; simp
      have h3 : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.cast (add_assoc b c a).symm (Fin.natAdd b (Fin.natAdd c ia))) =
          Fin.cast (add_comm (b + c) a) (Fin.natAdd (b + c) ia) := by ext; simp; omega
      simp only [cycUnsh3, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
        Equiv.Perm.mul_apply, h1, swapPerm_castAdd, h2, h3, swapPerm_natAdd, Fin.val_cast]
      congr 2
    · have h1 : Fin.cast (by omega : a + b + c = c + (a + b)) (Fin.castAdd c (Fin.natAdd a ib)) =
          Fin.cast (add_comm (a + b) c) (Fin.castAdd c (Fin.natAdd a ib)) := by ext; simp
      have h2 : Fin.cast (by omega : c + a + b = b + (c + a)) (Fin.cast (add_assoc c a b).symm (Fin.natAdd c (Fin.natAdd a ib))) =
          Fin.cast (add_comm (c + a) b) (Fin.natAdd (c + a) ib) := by ext; simp; omega
      have h3 : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.cast (add_assoc b c a).symm (Fin.castAdd (c + a) ib)) =
          Fin.cast (add_comm (b + c) a) (Fin.castAdd a (Fin.castAdd c ib)) := by ext; simp
      simp only [cycUnsh3, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
        Equiv.Perm.mul_apply, h1, swapPerm_castAdd, h2, swapPerm_natAdd, h3, Fin.val_cast]
      congr 2
  · have h1 : Fin.cast (by omega : a + b + c = c + (a + b)) (Fin.natAdd (a + b) ic) =
        Fin.cast (add_comm (a + b) c) (Fin.natAdd (a + b) ic) := by ext; simp
    have h2 : Fin.cast (by omega : c + a + b = b + (c + a)) (Fin.cast (add_assoc c a b).symm (Fin.castAdd (a + b) ic)) =
        Fin.cast (add_comm (c + a) b) (Fin.castAdd b (Fin.castAdd a ic)) := by ext; simp
    have h3 : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.cast (add_assoc b c a).symm (Fin.natAdd b (Fin.castAdd a ic))) =
        Fin.cast (add_comm (b + c) a) (Fin.castAdd a (Fin.natAdd b ic)) := by ext; simp
    simp only [cycUnsh3, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
      Equiv.Perm.mul_apply, h1, swapPerm_natAdd, h2, swapPerm_castAdd, h3, Fin.val_cast]
    congr 2; ext; simp [add_assoc]

private lemma koszulSign_cycUnsh3 {a b c : ℕ} (ds : Fin (a + b + c) → ℤ)
    (ρ : Equiv.Perm (Fin (a + b + c))) :
    koszulSign (ds ∘ Fin.cast (by omega : b + c + a = a + b + c)) (cycUnsh3 a b c ρ) =
      parSign (∑ i : Fin a, ds (ρ (Fin.castAdd c (Fin.castAdd b i))))
        ((∑ j : Fin b, ds (ρ (Fin.castAdd c (Fin.natAdd a j)))) +
         (∑ k : Fin c, ds (ρ (Fin.natAdd (a + b) k)))) * koszulSign ds ρ := by
  unfold cycUnsh3
  rw [koszulSign_permCast, koszulSign_mul, koszulSign_swapPerm]
  have hds1 : (ds ∘ Fin.cast (by omega : b + c + a = a + b + c)) ∘
      Fin.cast (by omega : a + (b + c) = b + c + a) = ds ∘ Fin.cast (add_assoc a b c).symm := by
    ext i; simp
  rw [hds1, koszulSign_permCast]
  have hds2 : (ds ∘ Fin.cast (add_assoc a b c).symm) ∘ Fin.cast (add_assoc a b c) = ds := by
    ext i; simp
  rw [hds2]
  congr 1
  apply congrArg₂ parSign
  · apply Finset.sum_congr rfl; intro i _
    simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
    apply congrArg ds; apply congrArg ρ; ext; simp
  · change (∑ x : Fin (b + c), ((ds ∘ Fin.cast (add_assoc a b c).symm) ∘ permCast (add_assoc a b c) ρ) (Fin.natAdd a x)) = _
    rw [Fin.sum_univ_add]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl; intro j _
      simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
      apply congrArg ds; apply congrArg ρ; ext; simp
    · apply Finset.sum_congr rfl; intro k _
      simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
      apply congrArg ds; apply congrArg ρ; ext; simp; omega

/-- Master identity of the $L_\infty[1]$ Homotopy Transfer Theorem:
for `n ≥ 2`, assuming the $L_\infty$-morphism identity holds for all `1 ≤ k < n`,
we have `d_L (httMu n) = - httSum (httMu) n`. -/
private lemma d_httMu_step1
    {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    (DL : ShiftedDGLA L) (DV : CochainComplex V) (C : Contraction DL DV)
    (k : ℕ) (ds : Fin (k + 2) → ℤ) (x : Fin (k + 2) → V) (hx : ∀ a, DV.IsDeg (ds a) (x a)) :
    DL.d (httMu C (k + 2) ds x) =
      -(∑ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          koszulSign ds' τ •
            DL.b
              (DL.d (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a)))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) := by
  rw [httMu_succ_succ, map_smul, map_sum]
  have hleib : ∀ (r : Fin (k + 1)),
      let r' : ℕ := r.val + 1
      let s' : ℕ := (k + 2) - r'
      have hsum : r' + s' = k + 2 := by omega
      let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
      let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
      DL.d (∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
        koszulSign ds' τ •
          DL.b
            (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
            (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) =
      -(∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
        koszulSign ds' τ •
          DL.b
            (DL.d (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a)))))
            (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) +
      -(∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
        (koszulSign ds' τ * parSign (∑ a : Fin r', ds' (τ (Fin.castAdd s' a))) 1) •
          DL.b
            (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
            (DL.d (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b)))))) := by
    intro r
    let r' : ℕ := r.val + 1
    let s' : ℕ := (k + 2) - r'
    have hsum : r' + s' = k + 2 := by omega
    dsimp only
    let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
    let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
    rw [map_sum, ← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    rw [map_smul]
    have hfr := (pillar1a_all DL DV C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))) (fun a => hx _)).2.1
    have hL := DL.b_leibniz hfr
      (y := httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))
    have hdb : DL.d (DL.b
        (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
        (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) =
        -(DL.b (DL.d (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a)))))
               (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b)))) +
          parSign (∑ a : Fin r', ds' (τ (Fin.castAdd s' a))) 1 •
            DL.b (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
                 (DL.d (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b)))))) := by
      exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hL)
    rw [hdb, smul_neg, smul_add, smul_smul]
  simp_rw [hleib]
  rw [Finset.sum_add_distrib]
  -- Show the second sum equals the first sum via (r, τ) ↦ (k - r, swapPerm)
  have hsym_eq :
      (∑ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum;
        -(∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          (koszulSign ds' τ * parSign (∑ a : Fin r', ds' (τ (Fin.castAdd s' a))) 1) •
            DL.b
              (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
              (DL.d (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))))) =
      (∑ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum;
        -(∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          koszulSign ds' τ •
            DL.b
              (DL.d (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a)))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b)))))) := by
    refine Finset.sum_bij (fun r _ => (⟨k - r.val, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h; ext; simp only [Fin.mk.injEq] at h; omega
    · intro r _; exact ⟨⟨k - r.val, by omega⟩, Finset.mem_univ _, by ext; simp; omega⟩
    · intro r _
      dsimp only
      congr 1
      let r' : ℕ := r.val + 1
      let s' : ℕ := (k + 2) - r'
      have hsum : r' + s' = k + 2 := by omega
      let r2 : Fin (k + 1) := ⟨k - r.val, by omega⟩
      have hr2 : r2.val + 1 = s' := by dsimp [r2, s', r']; omega
      have hs2 : (k + 2) - (r2.val + 1) = r' := by dsimp [r2, s', r']; omega
      refine Finset.sum_bij
        (fun τ _ => permCast (by omega : r' + s' = (r2.val + 1) + ((k + 2) - (r2.val + 1))) (τ * swapPerm r' s'))
        ?_ ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        exact (unsh_swap_eq_iff hr2 hs2 τ).mp hτ
      · intro τ₁ _ τ₂ _ h
        have h1 : τ₁ * swapPerm r' s' = τ₂ * swapPerm r' s' := by
          ext i
          have := congrArg (fun p => (p (Fin.cast (by omega) i)).val) h
          simpa [permCast] using this
        exact mul_right_cancel h1
      · intro τ' hτ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
        let τ := permCast (by omega : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = r' + s') τ' * (swapPerm r' s')⁻¹
        have hback : permCast (by omega : r' + s' = (r2.val + 1) + ((k + 2) - (r2.val + 1))) (τ * swapPerm r' s') = τ' := by
          ext i; simp [τ, permCast]
        exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (unsh_swap_eq_iff hr2 hs2 τ).mpr (by rwa [hback])⟩, hback⟩
      · intro τ _
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        have hsum2 : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = k + 2 := by omega
        let ds2 : Fin ((r2.val + 1) + ((k + 2) - (r2.val + 1))) → ℤ := ds ∘ Fin.cast hsum2
        let x2 : Fin ((r2.val + 1) + ((k + 2) - (r2.val + 1))) → V := x ∘ Fin.cast hsum2
        let τ2 := permCast (by omega : r' + s' = (r2.val + 1) + ((k + 2) - (r2.val + 1))) (τ * swapPerm r' s')
        have hdeg_r : DL.IsDeg (∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
            (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a)))) :=
          (pillar1a_all DL DV C r' _ _ (fun a => hx _)).2.1
        have hdeg_ds : DL.IsDeg ((∑ b : Fin s', ds' (τ (Fin.natAdd r' b))) + 1)
            (DL.d (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) :=
          DL.d_deg (pillar1a_all DL DV C s' _ _ (fun b => hx _)).2.1
        have hsymm := DL.b_symm hdeg_r hdeg_ds
        have hfr_eq : httF C ((k + 2) - (r2.val + 1))
            (fun b => ds2 (τ2 (Fin.natAdd (r2.val + 1) b)))
            (fun b => x2 (τ2 (Fin.natAdd (r2.val + 1) b))) =
            httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))) := by
          rw [← httF_cast C hs2]
          congr 1
          · ext b; simp only [Function.comp_def, ds2, ds', τ2, permCast, Equiv.permCongr_apply,
              finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
            have hb : Fin.cast (by omega : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = r' + s')
                (Fin.natAdd (r2.val + 1) b) = Fin.cast (add_comm s' r') (Fin.natAdd s' (Fin.cast hs2 b)) := by
              ext; simp [hr2]; omega
            rw [hb, swapPerm_natAdd]; rfl
          · ext b; simp only [Function.comp_def, x2, x', τ2, permCast, Equiv.permCongr_apply,
              finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
            have hb : Fin.cast (by omega : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = r' + s')
                (Fin.natAdd (r2.val + 1) b) = Fin.cast (add_comm s' r') (Fin.natAdd s' (Fin.cast hs2 b)) := by
              ext; simp [hr2]; omega
            rw [hb, swapPerm_natAdd]; rfl
        have hfs_eq : httF C (r2.val + 1)
            (fun a => ds2 (τ2 (Fin.castAdd ((k + 2) - (r2.val + 1)) a)))
            (fun a => x2 (τ2 (Fin.castAdd ((k + 2) - (r2.val + 1)) a))) =
            httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))) := by
          rw [← httF_cast C hr2]
          congr 1
          · ext a; simp only [Function.comp_def, ds2, ds', τ2, permCast, Equiv.permCongr_apply,
              finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
            have ha : Fin.cast (by omega : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = r' + s')
                (Fin.castAdd _ a) = Fin.cast (add_comm s' r') (Fin.castAdd r' (Fin.cast hr2 a)) := by
              ext; simp
            rw [ha, swapPerm_castAdd]; rfl
          · ext a; simp only [Function.comp_def, x2, x', τ2, permCast, Equiv.permCongr_apply,
              finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
            have ha : Fin.cast (by omega : (r2.val + 1) + ((k + 2) - (r2.val + 1)) = r' + s')
                (Fin.castAdd _ a) = Fin.cast (add_comm s' r') (Fin.castAdd r' (Fin.cast hr2 a)) := by
              ext; simp
            rw [ha, swapPerm_castAdd]; rfl
        have hsign : koszulSign ds2 τ2 =
            parSign (∑ a : Fin r', ds' (τ (Fin.castAdd s' a))) (∑ b : Fin s', ds' (τ (Fin.natAdd r' b))) *
              koszulSign ds' τ := by
          dsimp only [τ2]
          rw [koszulSign_permCast]
          have hds_eq : ds2 ∘ Fin.cast (by omega : r' + s' = (r2.val + 1) + ((k + 2) - (r2.val + 1))) = ds' := by
            ext i; simp [ds2, ds']
          rw [hds_eq, koszulSign_mul, koszulSign_swapPerm]; rfl
        change (koszulSign ds' τ * parSign _ 1) • DL.b _ _ = koszulSign ds2 τ2 • DL.b _ _
        rw [hfr_eq, hfs_eq, hsymm, hsign, parSign_add_right, smul_smul]
        congr 1
        have hsq := parSign_mul_self (∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
          (∑ b : Fin s', ds' (τ (Fin.natAdd r' b)))
        calc koszulSign ds' τ * parSign (∑ a : Fin r', ds' (τ (Fin.castAdd s' a))) 1
            = (parSign (∑ a : Fin r', ds' (τ (Fin.castAdd s' a))) (∑ b : Fin s', ds' (τ (Fin.natAdd r' b))) *
               parSign (∑ a : Fin r', ds' (τ (Fin.castAdd s' a))) (∑ b : Fin s', ds' (τ (Fin.natAdd r' b)))) *
              koszulSign ds' τ * parSign (∑ a : Fin r', ds' (τ (Fin.castAdd s' a))) 1 := by
                rw [hsq, one_mul]
          _ = _ := by ring
  rw [hsym_eq, ← two_smul ℚ, smul_smul]
  norm_num

private lemma map_sum_b {L : Type} [AddCommGroup L] [Module ℚ L] (DL : ShiftedDGLA L)
    {ι : Type*} (s : Finset ι) (f : ι → L) (v : L) :
    DL.b (∑ i ∈ s, f i) v = ∑ i ∈ s, DL.b (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, map_add, LinearMap.add_apply, ih, Finset.sum_insert ha]

private lemma httMu_jacobi_zero
    {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    (DL : ShiftedDGLA L) (DV : CochainComplex V) (C : Contraction DL DV)
    (k : ℕ) (ds : Fin (k + 2) → ℤ) (x : Fin (k + 2) → V) (hx : ∀ a, DV.IsDeg (ds a) (x a)) :
    (∑ r : Fin (k + 1),
      let r' : ℕ := r.val + 1
      let s' : ℕ := (k + 2) - r'
      have hsum : r' + s' = k + 2 := by omega
      let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
      let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
      ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
        koszulSign ds' τ •
          DL.b
            (httMu C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
            (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) = 0 := by
  -- Rewrite as (1/2) • triple sum S over (a, b, c) with a ≥ 1, b ≥ 1, c ≥ 1, a+b+c = k+2
  let T3 : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.Icc 1 (k + 2)) ×ˢ ((Finset.Icc 1 (k + 2)) ×ˢ (Finset.Icc 1 (k + 2)))).filter
      (fun t => t.1 + t.2.1 + t.2.2 = k + 2)
  let term3 : (t : ℕ × ℕ × ℕ) → (ht : t.1 + t.2.1 + t.2.2 = k + 2) → L := fun t ht =>
    let a := t.1; let b := t.2.1; let c := t.2.2
    let ds3 : Fin (a + b + c) → ℤ := ds ∘ Fin.cast ht
    let x3 : Fin (a + b + c) → V := x ∘ Fin.cast ht
    ∑ ρ ∈ Finset.univ.filter (IsUnshuffle3 a b c),
      koszulSign ds3 ρ •
        DL.b
          (DL.b
            (httF C a (fun i => ds3 (ρ (Fin.castAdd c (Fin.castAdd b i))))
                      (fun i => x3 (ρ (Fin.castAdd c (Fin.castAdd b i)))))
            (httF C b (fun j => ds3 (ρ (Fin.castAdd c (Fin.natAdd a j))))
                      (fun j => x3 (ρ (Fin.castAdd c (Fin.natAdd a j))))))
          (httF C c (fun m => ds3 (ρ (Fin.natAdd (a + b) m)))
                    (fun m => x3 (ρ (Fin.natAdd (a + b) m))))
  let S : L := ∑ t ∈ T3.attach, term3 t.1 (Finset.mem_filter.mp t.2).2
  have hLHS_eq :
      (∑ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          koszulSign ds' τ •
            DL.b
              (httMu C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) =
      (1 / 2 : ℚ) • S := by
    -- For r = 0, r' = 1 so httMu C 1 = 0; for r = m + 1, expand httMu (m + 2)
    have hterm_r : ∀ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        (∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          koszulSign ds' τ •
            DL.b
              (httMu C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) =
        (1 / 2 : ℚ) • ∑ a : Fin r.val,
          term3 (a.val + 1, r' - (a.val + 1), s') (by dsimp [r', s']; omega) := by
      intro r
      rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
      · have hr1 : r.val + 1 = 1 := by omega
        have h1 : ∀ τ : Equiv.Perm (Fin ((r.val + 1) + ((k + 2) - (r.val + 1)))),
            httMu C (r.val + 1)
              (fun a => (ds ∘ Fin.cast (by omega)) (τ (Fin.castAdd _ a)))
              (fun a => (x ∘ Fin.cast (by omega)) (τ (Fin.castAdd _ a))) = 0 := by
          intro τ
          rw [← httMu_cast C hr1.symm, httMu_one]
        dsimp only
        rw [Finset.sum_eq_zero (fun τ _ => by rw [h1 τ, map_zero, LinearMap.zero_apply, smul_zero])]
        have hzero_rhs : (∑ a : Fin r.val, term3 (a.val + 1, r.val + 1 - (a.val + 1), k + 2 - (r.val + 1)) (by omega)) = 0 := by
          apply Finset.sum_eq_zero; intro a _; have := a.isLt; omega
        rw [hzero_rhs, smul_zero]
      · obtain ⟨m, hm⟩ : ∃ m, r.val = m + 1 := ⟨r.val - 1, by omega⟩
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        have hr2 : r' = m + 2 := by omega
        -- Expand httMu C r' using httMu_cast + httMu_succ_succ
        have hexp : ∀ τ : Equiv.Perm (Fin (r' + s')),
            httMu C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))) =
            (1 / 2 : ℚ) • ∑ a : Fin r.val,
              let a' : ℕ := a.val + 1
              let b' : ℕ := r' - a'
              have hab : a' + b' = r' := by omega
              ∑ σ ∈ Finset.univ.filter (IsUnshuffle a' b'),
                koszulSign ((fun u => ds' (τ (Fin.castAdd s' u))) ∘ Fin.cast hab) σ •
                  DL.b
                    (httF C a' (fun i => ds' (τ (Fin.castAdd s' (Fin.cast hab (σ (Fin.castAdd b' i))))))
                               (fun i => x' (τ (Fin.castAdd s' (Fin.cast hab (σ (Fin.castAdd b' i)))))))
                    (httF C b' (fun j => ds' (τ (Fin.castAdd s' (Fin.cast hab (σ (Fin.natAdd a' j))))))
                               (fun j => x' (τ (Fin.castAdd s' (Fin.cast hab (σ (Fin.natAdd a' j))))))) := by
          intro τ
          rw [← httMu_cast C hr2.symm, httMu_succ_succ]
          congr 1
          refine Finset.sum_bij (fun a _ => Fin.cast hm.symm a) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ h; exact (finCongr hm.symm).injective h
          · intro a _; exact ⟨Fin.cast hm a, Finset.mem_univ _, by ext; simp⟩
          · intro a _
            have hab1 : (a.val + 1) + (m + 2 - (a.val + 1)) = m + 2 := by omega
            have hab2 : ((Fin.cast hm.symm a).val + 1) + (r' - ((Fin.cast hm.symm a).val + 1)) = r' := by
              dsimp [r']; omega
            have hbe : m + 2 - (a.val + 1) = r' - ((Fin.cast hm.symm a).val + 1) := by
              dsimp [r']; simp [hm]
            have hcast_eq : (a.val + 1) + (m + 2 - (a.val + 1)) =
                ((Fin.cast hm.symm a).val + 1) + (r' - ((Fin.cast hm.symm a).val + 1)) := by omega
            refine Finset.sum_bij (fun σ _ => permCast hcast_eq σ) ?_ ?_ ?_ ?_
            · intro σ hσ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
              refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
              · exact Fin.lt_def.mpr (by
                  have h1 := hσ.1 i j hij
                  have hi : Fin.cast hcast_eq.symm (Fin.castAdd _ i) = Fin.castAdd _ i := by ext; simp
                  have hj : Fin.cast hcast_eq.symm (Fin.castAdd _ j) = Fin.castAdd _ j := by ext; simp
                  simpa [permCast, hi, hj] using h1)
              · exact Fin.lt_def.mpr (by
                  have h1 := hσ.2 (Fin.cast hbe.symm i) (Fin.cast hbe.symm j) (Fin.lt_def.mpr (Fin.lt_def.mp hij))
                  have hi : Fin.cast hcast_eq.symm (Fin.natAdd ((Fin.cast hm.symm a).val + 1) i) = Fin.natAdd (a.val + 1) (Fin.cast hbe.symm i) := by
                    ext; simp
                  have hj : Fin.cast hcast_eq.symm (Fin.natAdd ((Fin.cast hm.symm a).val + 1) j) = Fin.natAdd (a.val + 1) (Fin.cast hbe.symm j) := by
                    ext; simp
                  simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
                  have hi' : Fin.cast hcast_eq.symm (Fin.natAdd (a.val + 1) i) = Fin.natAdd (a.val + 1) (Fin.cast hbe.symm i) := by
                    ext; simp
                  have hj' : Fin.cast hcast_eq.symm (Fin.natAdd (a.val + 1) j) = Fin.natAdd (a.val + 1) (Fin.cast hbe.symm j) := by
                    ext; simp
                  change (σ (Fin.cast hcast_eq.symm (Fin.natAdd (a.val + 1) i))).val < (σ (Fin.cast hcast_eq.symm (Fin.natAdd (a.val + 1) j))).val
                  rw [hi', hj']
                  exact h1)
            · intro σ₁ _ σ₂ _ h
              ext i
              have := congrArg (fun p => (p (Fin.cast hcast_eq i)).val) h
              simpa [permCast] using this
            · intro σ' hσ'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
              refine ⟨permCast hcast_eq.symm σ', ?_, by ext i; simp [permCast]⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
              · exact Fin.lt_def.mpr (by
                  have h1 := hσ'.1 i j hij
                  have hi : Fin.cast hcast_eq (Fin.castAdd _ i) = Fin.castAdd _ i := by ext; simp
                  have hj : Fin.cast hcast_eq (Fin.castAdd _ j) = Fin.castAdd _ j := by ext; simp
                  simpa [permCast, hi, hj] using h1)
              · exact Fin.lt_def.mpr (by
                  have h1 := hσ'.2 (Fin.cast hbe i) (Fin.cast hbe j) (Fin.lt_def.mpr (Fin.lt_def.mp hij))
                  have hi : Fin.cast hcast_eq (Fin.natAdd (a.val + 1) i) = Fin.natAdd ((Fin.cast hm.symm a).val + 1) (Fin.cast hbe i) := by
                    ext; simp
                  have hj : Fin.cast hcast_eq (Fin.natAdd (a.val + 1) j) = Fin.natAdd ((Fin.cast hm.symm a).val + 1) (Fin.cast hbe j) := by
                    ext; simp
                  simpa [permCast, hi, hj] using h1)
            · intro σ _
              rw [koszulSign_permCast]
              have hks_eq : koszulSign (((fun a => ds' (τ (Fin.castAdd s' a))) ∘ Fin.cast hr2.symm) ∘ Fin.cast hab1) σ =
                  koszulSign (((fun u => ds' (τ (Fin.castAdd s' u))) ∘ Fin.cast hab2) ∘ Fin.cast hcast_eq) σ := by
                apply congrFun (congrArg koszulSign _); ext i; rfl
              rw [hks_eq]
              congr 1
              apply congrArg₂ (fun u v => DL.b u v)
              · apply congrArg₂ (httF C (a.val + 1)) <;> (ext i; simp [permCast, Function.comp_def])
              · rw [← httF_cast C hbe]
                apply congrArg₂ (httF C (m + 2 - (a.val + 1)))
                · ext j; simp only [permCast, Function.comp_def, Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
                  apply congrArg (fun u => ds' (τ (Fin.castAdd s' u))); apply congrArg (fun u => Fin.cast hab2 (Fin.cast hcast_eq (σ u)))
                  ext; simp
                · ext j; simp only [permCast, Function.comp_def, Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
                  apply congrArg (fun u => x' (τ (Fin.castAdd s' u))); apply congrArg (fun u => Fin.cast hab2 (Fin.cast hcast_eq (σ u)))
                  ext; simp
        have hstep_rw : (∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
            koszulSign ds' τ • DL.b (httMu C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) =
            ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
              (1 / 2 : ℚ) • koszulSign ds' τ • DL.b
                (∑ a : Fin r.val,
                  let a' : ℕ := a.val + 1
                  let b' : ℕ := r' - a'
                  have hab : a' + b' = r' := by omega
                  ∑ σ ∈ Finset.univ.filter (IsUnshuffle a' b'),
                    koszulSign ((fun u => ds' (τ (Fin.castAdd s' u))) ∘ Fin.cast hab) σ •
                      DL.b
                        (httF C a' (fun i => ds' (τ (Fin.castAdd s' (Fin.cast hab (σ (Fin.castAdd b' i))))))
                                   (fun i => x' (τ (Fin.castAdd s' (Fin.cast hab (σ (Fin.castAdd b' i)))))))
                        (httF C b' (fun j => ds' (τ (Fin.castAdd s' (Fin.cast hab (σ (Fin.natAdd a' j))))))
                                   (fun j => x' (τ (Fin.castAdd s' (Fin.cast hab (σ (Fin.natAdd a' j))))))))
                (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b)))) := by
          apply Finset.sum_congr rfl; intro τ _
          rw [hexp τ, map_smul, LinearMap.smul_apply, smul_comm]
        dsimp only; rw [hstep_rw]
        rw [← Finset.smul_sum]
        congr 1
        simp_rw [map_sum_b DL, Finset.smul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        let a' : ℕ := a.val + 1
        let b' : ℕ := r' - a'
        have hab : a' + b' = r' := by omega
        have htot : a' + b' + s' = k + 2 := by omega
        dsimp only [term3]
        rw [← sum_unsh_left_eq_unsh3 a' b' s' (ds ∘ Fin.cast htot)]
        refine Finset.sum_bij (fun τ _ => permCast (by omega : r' + s' = a' + b' + s') τ) ?_ ?_ ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
          · exact Fin.lt_def.mpr (by
              have h1 := hτ.1 (Fin.cast hab i) (Fin.cast hab j) (Fin.lt_def.mpr hij)
              have hi : Fin.cast (by omega : a' + b' + s' = r' + s') (Fin.castAdd s' i) =
                  Fin.castAdd s' (Fin.cast hab i) := by ext; simp
              have hj : Fin.cast (by omega : a' + b' + s' = r' + s') (Fin.castAdd s' j) =
                  Fin.castAdd s' (Fin.cast hab j) := by ext; simp
              simpa [permCast, hi, hj] using h1)
          · exact Fin.lt_def.mpr (by
              have h1 := hτ.2 i j hij
              have hi : Fin.cast (by omega : a' + b' + s' = r' + s') (Fin.natAdd (a' + b') i) =
                  Fin.natAdd r' i := by ext; simp
              have hj : Fin.cast (by omega : a' + b' + s' = r' + s') (Fin.natAdd (a' + b') j) =
                  Fin.natAdd r' j := by ext; simp
              simpa [permCast, hi, hj] using h1)
        · intro τ₁ _ τ₂ _ h
          ext i
          have := congrArg (fun p => (p (Fin.cast (by omega) i)).val) h
          simpa [permCast] using this
        · intro τ' hτ'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
          refine ⟨permCast (by omega : a' + b' + s' = r' + s') τ', ?_, by ext i; simp [permCast]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
          · exact Fin.lt_def.mpr (by
              have h1 := hτ'.1 (Fin.cast hab.symm i) (Fin.cast hab.symm j) (Fin.lt_def.mpr hij)
              have hi : Fin.cast (by omega : r' + s' = a' + b' + s') (Fin.castAdd s' i) =
                  Fin.castAdd s' (Fin.cast hab.symm i) := by ext; simp
              have hj : Fin.cast (by omega : r' + s' = a' + b' + s') (Fin.castAdd s' j) =
                  Fin.castAdd s' (Fin.cast hab.symm j) := by ext; simp
              simpa [permCast, hi, hj] using h1)
          · exact Fin.lt_def.mpr (by
              have h1 := hτ'.2 i j hij
              have hi : Fin.cast (by omega : r' + s' = a' + b' + s') (Fin.natAdd r' i) =
                  Fin.natAdd (a' + b') i := by ext; simp [hab]
              have hj : Fin.cast (by omega : r' + s' = a' + b' + s') (Fin.natAdd r' j) =
                  Fin.natAdd (a' + b') j := by ext; simp [hab]
              simpa [permCast, hi, hj] using h1)
        · intro τ _
          simp_rw [map_smul, LinearMap.smul_apply, smul_smul]
          apply Finset.sum_congr rfl
          intro σ _
          rw [mul_comm (koszulSign ds' τ)]
          congr 1
          · rw [koszulSign_permCast]
            apply congrArg₂ (· * ·)
            · apply congrFun (congrArg koszulSign _) σ
              ext u; simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, ds']
              apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
              exact congrArg Fin.val (congrArg τ (Fin.ext (by simp)))
            · apply congrFun (congrArg koszulSign _) τ
              ext u; simp [Function.comp_def, ds']
          · apply congrArg₂ (fun u v => DL.b u v)
            · apply congrArg₂ (fun u v => DL.b u v)
              · apply congrArg₂ (httF C a')
                · ext i; simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply, ds']
                  apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
                  exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_castAdd]; simp)))
                · ext i; simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply, x']
                  apply congrArg x; apply Fin.ext; simp only [Fin.val_cast]
                  exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_castAdd]; simp)))
              · apply congrArg₂ (httF C b')
                · ext j; simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply, ds']
                  apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
                  exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_castAdd]; simp)))
                · ext j; simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply, x']
                  apply congrArg x; apply Fin.ext; simp only [Fin.val_cast]
                  exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_castAdd]; simp)))
            · apply congrArg₂ (httF C s')
              · ext m; simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply, ds']
                apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
                exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_natAdd, Equiv.Perm.coe_one, id_eq]; simp; omega)))
              · ext m; simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply, x']
                apply congrArg x; apply Fin.ext; simp only [Fin.val_cast]
                exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_natAdd, Equiv.Perm.coe_one, id_eq]; simp; omega)))
    simp_rw [hterm_r]
    rw [← Finset.smul_sum]
    congr 1
    rw [Finset.sum_sigma' Finset.univ (fun x : Fin (k + 1) => (Finset.univ : Finset (Fin x.val)))]
    refine Finset.sum_bij
      (fun p _ => ⟨(p.2.val + 1, (p.1.val + 1) - (p.2.val + 1), (k + 2) - (p.1.val + 1)), by
        simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have h1 := p.1.isLt; have h2 := p.2.isLt
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro p₁ _ p₂ _ h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      have hr1 : p₁.1 = p₂.1 := by ext; have := p₁.1.isLt; have := p₂.1.isLt; omega
      cases p₁; cases p₂; dsimp at hr1 h; subst hr1
      congr 1; ext; omega
    · intro ⟨⟨a, b, c⟩, ht⟩ _
      simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      rcases ht with ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, hsum_abc⟩
      refine ⟨⟨⟨a + b - 1, by omega⟩, ⟨a - 1, by dsimp only; omega⟩⟩, Finset.mem_univ _, ?_⟩
      ext <;> dsimp <;> omega
    · intro _ _; rfl
  rw [hLHS_eq]
  -- Show 3 • S = 0 by cyclic permutation + DL.b_jacobi
  have h3S : (3 : ℚ) • S = 0 := by
    have hcyc : ∀ (f : (t : ℕ × ℕ × ℕ) → (ht : t.1 + t.2.1 + t.2.2 = k + 2) → L),
        (∑ t ∈ T3.attach, f t.1 (Finset.mem_filter.mp t.2).2) =
        ∑ t ∈ T3.attach, f (t.1.2.1, t.1.2.2, t.1.1) (by dsimp only; have := (Finset.mem_filter.mp t.2).2; omega) := by
      intro f
      refine Finset.sum_bij
        (fun t _ => ⟨(t.1.2.2, t.1.1, t.1.2.1), by
          rcases t with ⟨⟨a, b, c⟩, ht⟩
          simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht ⊢
          rcases ht with ⟨⟨h1, h2, h3⟩, h4⟩
          exact ⟨⟨h3, h1, h2⟩, by omega⟩⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_attach _ _
      · intro t₁ _ t₂ _ h
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
        exact Subtype.ext (Prod.ext h.2.1 (Prod.ext h.2.2 h.1))
      · intro t _
        refine ⟨⟨(t.1.2.1, t.1.2.2, t.1.1), by
          rcases t with ⟨⟨a, b, c⟩, ht⟩
          simp only [T3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht ⊢
          rcases ht with ⟨⟨h1, h2, h3⟩, h4⟩
          exact ⟨⟨h2, h3, h1⟩, by omega⟩⟩, Finset.mem_attach _ _, ?_⟩
        exact Subtype.ext rfl
      · intro t _; rfl
    -- Compute term3 (b, c, a) and term3 (c, a, b) by cycUnsh3
    have hshift1 : ∀ (a b c : ℕ) (ht : a + b + c = k + 2),
        term3 (b, c, a) (by dsimp only; omega) =
        let ds3 : Fin (a + b + c) → ℤ := ds ∘ Fin.cast ht
        let x3 : Fin (a + b + c) → V := x ∘ Fin.cast ht
        ∑ ρ ∈ Finset.univ.filter (IsUnshuffle3 a b c),
          koszulSign ds3 ρ •
            parSign (∑ i : Fin a, ds3 (ρ (Fin.castAdd c (Fin.castAdd b i))))
              ((∑ j : Fin b, ds3 (ρ (Fin.castAdd c (Fin.natAdd a j)))) +
               (∑ m : Fin c, ds3 (ρ (Fin.natAdd (a + b) m)))) •
              DL.b
                (DL.b
                  (httF C b (fun j => ds3 (ρ (Fin.castAdd c (Fin.natAdd a j))))
                            (fun j => x3 (ρ (Fin.castAdd c (Fin.natAdd a j)))))
                  (httF C c (fun m => ds3 (ρ (Fin.natAdd (a + b) m)))
                            (fun m => x3 (ρ (Fin.natAdd (a + b) m)))))
                (httF C a (fun i => ds3 (ρ (Fin.castAdd c (Fin.castAdd b i))))
                          (fun i => x3 (ρ (Fin.castAdd c (Fin.castAdd b i))))) := by
      intro a b c ht
      dsimp only [term3]
      symm
      refine Finset.sum_bij (fun ρ _ => cycUnsh3 a b c ρ) ?_ ?_ ?_ ?_
      · intro ρ hρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        exact cycUnsh3_mem hρ
      · intro ρ₁ _ ρ₂ _ h
        have h1 := congrArg (fun p => cycUnsh3 c a b (cycUnsh3 b c a p)) h
        rwa [cycUnsh3_cube, cycUnsh3_cube] at h1
      · intro ρ' hρ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
        exact ⟨cycUnsh3 c a b (cycUnsh3 b c a ρ'),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, cycUnsh3_mem (cycUnsh3_mem hρ')⟩,
          cycUnsh3_cube (a := b) (b := c) (c := a) ρ'⟩
      · intro ρ _
        have hks := koszulSign_cycUnsh3 (ds ∘ Fin.cast ht) ρ
        have hds_eq : (ds ∘ Fin.cast ht) ∘ Fin.cast (by omega : b + c + a = a + b + c) =
            ds ∘ Fin.cast (by omega : b + c + a = k + 2) := by ext i; simp
        rw [hds_eq] at hks
        rw [hks, mul_comm, smul_smul]
        congr 1
        apply congrArg₂ (fun u v => DL.b u v)
        · apply congrArg₂ (fun u v => DL.b u v)
          · apply congrArg₂ (httF C b)
            · ext j
              simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
                finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
              have hj : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.castAdd a (Fin.castAdd c j)) =
                  Fin.cast (add_comm (b + c) a) (Fin.castAdd a (Fin.castAdd c j)) := by ext; simp
              rw [hj, swapPerm_castAdd]
              apply congrArg (fun u => ds (Fin.cast ht (ρ u))); ext; simp
            · ext j
              simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
                finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
              have hj : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.castAdd a (Fin.castAdd c j)) =
                  Fin.cast (add_comm (b + c) a) (Fin.castAdd a (Fin.castAdd c j)) := by ext; simp
              rw [hj, swapPerm_castAdd]
              apply congrArg (fun u => x (Fin.cast ht (ρ u))); ext; simp
          · apply congrArg₂ (httF C c)
            · ext m
              simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
                finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
              have hm : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.castAdd a (Fin.natAdd b m)) =
                  Fin.cast (add_comm (b + c) a) (Fin.castAdd a (Fin.natAdd b m)) := by ext; simp
              rw [hm, swapPerm_castAdd]
              apply congrArg (fun u => ds (Fin.cast ht (ρ u))); ext; simp [add_assoc]
            · ext m
              simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
                finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
              have hm : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.castAdd a (Fin.natAdd b m)) =
                  Fin.cast (add_comm (b + c) a) (Fin.castAdd a (Fin.natAdd b m)) := by ext; simp
              rw [hm, swapPerm_castAdd]
              apply congrArg (fun u => x (Fin.cast ht (ρ u))); ext; simp [add_assoc]
        · apply congrArg₂ (httF C a)
          · ext i
            simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
              finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
            have hi : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.natAdd (b + c) i) =
                Fin.cast (add_comm (b + c) a) (Fin.natAdd (b + c) i) := by ext; simp
            rw [hi, swapPerm_natAdd]
            apply congrArg (fun u => ds (Fin.cast ht (ρ u))); ext; simp
          · ext i
            simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
              finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
            have hi : Fin.cast (by omega : b + c + a = a + (b + c)) (Fin.natAdd (b + c) i) =
                Fin.cast (add_comm (b + c) a) (Fin.natAdd (b + c) i) := by ext; simp
            rw [hi, swapPerm_natAdd]
            apply congrArg (fun u => x (Fin.cast ht (ρ u))); ext; simp
    have hS1 : S = ∑ t ∈ T3.attach, term3 (t.1.2.1, t.1.2.2, t.1.1) (by dsimp only; have := (Finset.mem_filter.mp t.2).2; omega) :=
      hcyc term3
    have hS2 : S = ∑ t ∈ T3.attach, term3 (t.1.2.2, t.1.1, t.1.2.1) (by dsimp only; have := (Finset.mem_filter.mp t.2).2; omega) := by
      rw [hS1]; exact hcyc (fun t ht => term3 (t.2.1, t.2.2, t.1) (by dsimp only; omega))
    have h3eq : (3 : ℚ) • S = S + S + S := by
      rw [show (3 : ℚ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [h3eq]
    conv_lhs => arg 1; arg 2; rw [hS1]
    conv_lhs => arg 2; rw [hS2]
    dsimp only [S]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t _
    have ht := (Finset.mem_filter.mp t.2).2
    rw [hshift1 t.1.1 t.1.2.1 t.1.2.2 ht]
    have hshift2 : term3 (t.1.2.2, t.1.1, t.1.2.1) (by dsimp only; omega) =
        let a := t.1.1; let b := t.1.2.1; let c := t.1.2.2
        let ds3 : Fin (a + b + c) → ℤ := ds ∘ Fin.cast ht
        let x3 : Fin (a + b + c) → V := x ∘ Fin.cast ht
        ∑ ρ ∈ Finset.univ.filter (IsUnshuffle3 a b c),
          koszulSign ds3 ρ •
            parSign (∑ m : Fin c, ds3 (ρ (Fin.natAdd (a + b) m)))
              ((∑ i : Fin a, ds3 (ρ (Fin.castAdd c (Fin.castAdd b i)))) +
               (∑ j : Fin b, ds3 (ρ (Fin.castAdd c (Fin.natAdd a j))))) •
              DL.b
                (DL.b
                  (httF C c (fun m => ds3 (ρ (Fin.natAdd (a + b) m)))
                            (fun m => x3 (ρ (Fin.natAdd (a + b) m))))
                  (httF C a (fun i => ds3 (ρ (Fin.castAdd c (Fin.castAdd b i))))
                            (fun i => x3 (ρ (Fin.castAdd c (Fin.castAdd b i))))))
                (httF C b (fun j => ds3 (ρ (Fin.castAdd c (Fin.natAdd a j))))
                          (fun j => x3 (ρ (Fin.castAdd c (Fin.natAdd a j))))) := by
      -- Apply hshift1 twice!
      let a := t.1.1; let b := t.1.2.1; let c := t.1.2.2
      have h1 := hshift1 b c a (by omega : b + c + a = k + 2)
      -- Actually even simpler: directly use cycUnsh3 b c a ∘ cycUnsh3 a b c!
      dsimp only [term3]
      symm
      refine Finset.sum_bij (fun ρ _ => cycUnsh3 b c a (cycUnsh3 a b c ρ)) ?_ ?_ ?_ ?_
      · intro ρ hρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        exact cycUnsh3_mem (cycUnsh3_mem hρ)
      · intro ρ₁ _ ρ₂ _ h
        have h2 := congrArg (cycUnsh3 c a b) h
        rwa [cycUnsh3_cube, cycUnsh3_cube] at h2
      · intro ρ' hρ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
        exact ⟨cycUnsh3 c a b ρ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, cycUnsh3_mem hρ'⟩,
          cycUnsh3_cube (a := c) (b := a) (c := b) ρ'⟩
      · intro ρ _
        -- Koszul sign of cycUnsh3 b c a (cycUnsh3 a b c ρ):
        -- Since cycUnsh3 c a b (cycUnsh3 b c a (cycUnsh3 a b c ρ)) = ρ,
        -- applying koszulSign_cycUnsh3 to ρ' = cycUnsh3 b c a (cycUnsh3 a b c ρ) gives
        -- koszulSign ds ρ = parSign |c| (|a| + |b|) * koszulSign ds' ρ'!
        let ρ' := cycUnsh3 b c a (cycUnsh3 a b c ρ)
        have hback : cycUnsh3 c a b ρ' = ρ := cycUnsh3_cube ρ
        have hks := koszulSign_cycUnsh3 (ds ∘ Fin.cast (by omega : c + a + b = k + 2)) ρ'
        have hds_eq : (ds ∘ Fin.cast (by omega : c + a + b = k + 2)) ∘
            Fin.cast (by omega : a + b + c = c + a + b) = ds ∘ Fin.cast ht := by ext i; simp
        rw [hds_eq, hback] at hks
        have hblock_c : ∀ m : Fin c,
            (ds ∘ Fin.cast (by omega : c + a + b = k + 2)) (ρ' (Fin.castAdd b (Fin.castAdd a m))) =
            (ds ∘ Fin.cast ht) (ρ (Fin.natAdd (a + b) m)) := by
          intro m; rw [← hback]
          simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
            finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
          have hm : Fin.cast (by omega : a + b + c = c + (a + b)) (Fin.natAdd (a + b) m) =
              Fin.cast (add_comm (a + b) c) (Fin.natAdd (a + b) m) := by ext; simp
          rw [hm, swapPerm_natAdd]
          apply congrArg (fun u => ds (Fin.cast _ (ρ' u))); ext; simp
        have hblock_a : ∀ i : Fin a,
            (ds ∘ Fin.cast (by omega : c + a + b = k + 2)) (ρ' (Fin.castAdd b (Fin.natAdd c i))) =
            (ds ∘ Fin.cast ht) (ρ (Fin.castAdd c (Fin.castAdd b i))) := by
          intro i; rw [← hback]
          simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
            finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
          have hi : Fin.cast (by omega : a + b + c = c + (a + b)) (Fin.castAdd c (Fin.castAdd b i)) =
              Fin.cast (add_comm (a + b) c) (Fin.castAdd c (Fin.castAdd b i)) := by ext; simp
          rw [hi, swapPerm_castAdd]
          apply congrArg (fun u => ds (Fin.cast _ (ρ' u))); ext; simp
        have hblock_b : ∀ j : Fin b,
            (ds ∘ Fin.cast (by omega : c + a + b = k + 2)) (ρ' (Fin.natAdd (c + a) j)) =
            (ds ∘ Fin.cast ht) (ρ (Fin.castAdd c (Fin.natAdd a j))) := by
          intro j; rw [← hback]
          simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
            finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
          have hj : Fin.cast (by omega : a + b + c = c + (a + b)) (Fin.castAdd c (Fin.natAdd a j)) =
              Fin.cast (add_comm (a + b) c) (Fin.castAdd c (Fin.natAdd a j)) := by ext; simp
          rw [hj, swapPerm_castAdd]
          apply congrArg (fun u => ds (Fin.cast _ (ρ' u))); ext; simp [add_assoc]
        have hblock_c_x : ∀ m : Fin c,
            (x ∘ Fin.cast (by omega : c + a + b = k + 2)) (ρ' (Fin.castAdd b (Fin.castAdd a m))) =
            (x ∘ Fin.cast ht) (ρ (Fin.natAdd (a + b) m)) := by
          intro m; rw [← hback]
          simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
            finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
          have hm : Fin.cast (by omega : a + b + c = c + (a + b)) (Fin.natAdd (a + b) m) =
              Fin.cast (add_comm (a + b) c) (Fin.natAdd (a + b) m) := by ext; simp
          rw [hm, swapPerm_natAdd]
          apply congrArg (fun u => x (Fin.cast _ (ρ' u))); ext; simp
        have hblock_a_x : ∀ i : Fin a,
            (x ∘ Fin.cast (by omega : c + a + b = k + 2)) (ρ' (Fin.castAdd b (Fin.natAdd c i))) =
            (x ∘ Fin.cast ht) (ρ (Fin.castAdd c (Fin.castAdd b i))) := by
          intro i; rw [← hback]
          simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
            finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
          have hi : Fin.cast (by omega : a + b + c = c + (a + b)) (Fin.castAdd c (Fin.castAdd b i)) =
              Fin.cast (add_comm (a + b) c) (Fin.castAdd c (Fin.castAdd b i)) := by ext; simp
          rw [hi, swapPerm_castAdd]
          apply congrArg (fun u => x (Fin.cast _ (ρ' u))); ext; simp
        have hblock_b_x : ∀ j : Fin b,
            (x ∘ Fin.cast (by omega : c + a + b = k + 2)) (ρ' (Fin.natAdd (c + a) j)) =
            (x ∘ Fin.cast ht) (ρ (Fin.castAdd c (Fin.natAdd a j))) := by
          intro j; rw [← hback]
          simp only [Function.comp_def, cycUnsh3, permCast, Equiv.permCongr_apply,
            finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
          have hj : Fin.cast (by omega : a + b + c = c + (a + b)) (Fin.castAdd c (Fin.natAdd a j)) =
              Fin.cast (add_comm (a + b) c) (Fin.castAdd c (Fin.natAdd a j)) := by ext; simp
          rw [hj, swapPerm_castAdd]
          apply congrArg (fun u => x (Fin.cast _ (ρ' u))); ext; simp [add_assoc]
        have hks' : koszulSign (ds ∘ Fin.cast (by omega : c + a + b = k + 2)) ρ' =
            koszulSign (ds ∘ Fin.cast ht) ρ *
            parSign (∑ m : Fin c, (ds ∘ Fin.cast ht) (ρ (Fin.natAdd (a + b) m)))
              ((∑ i : Fin a, (ds ∘ Fin.cast ht) (ρ (Fin.castAdd c (Fin.castAdd b i)))) +
               (∑ j : Fin b, (ds ∘ Fin.cast ht) (ρ (Fin.castAdd c (Fin.natAdd a j))))) := by
          simp_rw [hblock_c, hblock_a, hblock_b] at hks
          rw [hks, mul_comm, ← mul_assoc, parSign_mul_self, one_mul]
        rw [smul_smul, hks']
        congr 1
        apply congrArg₂ (fun u v => DL.b u v)
        · apply congrArg₂ (fun u v => DL.b u v)
          · apply congrArg₂ (httF C c)
            · funext m; exact (hblock_c m).symm
            · funext m; exact (hblock_c_x m).symm
          · apply congrArg₂ (httF C a)
            · funext i; exact (hblock_a i).symm
            · funext i; exact (hblock_a_x i).symm
        · apply congrArg₂ (httF C b)
          · funext j; exact (hblock_b j).symm
          · funext j; exact (hblock_b_x j).symm
    rw [hshift2]
    dsimp only [term3]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro ρ _
    rw [← smul_add, ← smul_add]
    have ht_sum : t.1.1 + t.1.2.1 + t.1.2.2 = k + 2 := by
      have := (Finset.mem_filter.mp t.2).2; omega
    have hfa := (pillar1a_all DL DV C t.1.1
      (fun i => (ds ∘ Fin.cast ht_sum) (ρ (Fin.castAdd t.1.2.2 (Fin.castAdd t.1.2.1 i))))
      (fun i => (x ∘ Fin.cast ht_sum) (ρ (Fin.castAdd t.1.2.2 (Fin.castAdd t.1.2.1 i))))
      (fun i => hx _)).2.1
    have hfb := (pillar1a_all DL DV C t.1.2.1
      (fun j => (ds ∘ Fin.cast ht_sum) (ρ (Fin.castAdd t.1.2.2 (Fin.natAdd t.1.1 j))))
      (fun j => (x ∘ Fin.cast ht_sum) (ρ (Fin.castAdd t.1.2.2 (Fin.natAdd t.1.1 j))))
      (fun j => hx _)).2.1
    have hfc := (pillar1a_all DL DV C t.1.2.2
      (fun m => (ds ∘ Fin.cast ht_sum) (ρ (Fin.natAdd (t.1.1 + t.1.2.1) m)))
      (fun m => (x ∘ Fin.cast ht_sum) (ρ (Fin.natAdd (t.1.1 + t.1.2.1) m)))
      (fun m => hx _)).2.1
    rw [DL.b_jacobi hfa hfb hfc, smul_zero]
  have hS0 : S = 0 := by
    have h := congrArg (fun v => (1 / 3 : ℚ) • v) h3S
    simpa [smul_smul] using h
  rw [hS0, smul_zero]

private lemma httMu_step4
    {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    (DL : ShiftedDGLA L) (DV : CochainComplex V) (C : Contraction DL DV)
    (k : ℕ) (ds : Fin (k + 2) → ℤ) (x : Fin (k + 2) → V) (hx : ∀ a, DV.IsDeg (ds a) (x a)) :
    (∑ r : Fin (k + 1),
      let r' : ℕ := r.val + 1
      let s' : ℕ := (k + 2) - r'
      have hsum : r' + s' = k + 2 := by omega
      let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
      let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
      ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
        koszulSign ds' τ •
          DL.b
            (httSum C (httF C) r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
            (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) =
    httSum C (httMu C) (k + 2) ds x := by
  let T3' : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.Icc 1 (k + 2)) ×ˢ ((Finset.Icc 0 (k + 2)) ×ˢ (Finset.Icc 1 (k + 2)))).filter
      (fun t => t.1 + t.2.1 + t.2.2 = k + 2)
  let term3' : (t : ℕ × ℕ × ℕ) → (ht : t.1 + t.2.1 + t.2.2 = k + 2) → L := fun t ht =>
    let a := t.1; let b := t.2.1; let c := t.2.2
    let ds3 : Fin (a + b + c) → ℤ := ds ∘ Fin.cast ht
    let x3 : Fin (a + b + c) → V := x ∘ Fin.cast ht
    ∑ ρ ∈ Finset.univ.filter (IsUnshuffle3 a b c),
      koszulSign ds3 ρ •
        DL.b
          (httF C (b + 1)
            (Fin.cons (1 + ∑ i : Fin a, ds3 (ρ (Fin.castAdd c (Fin.castAdd b i))))
                      (fun j => ds3 (ρ (Fin.castAdd c (Fin.natAdd a j)))))
            (Fin.cons (httQ C a (fun i => ds3 (ρ (Fin.castAdd c (Fin.castAdd b i))))
                                (fun i => x3 (ρ (Fin.castAdd c (Fin.castAdd b i)))))
                      (fun j => x3 (ρ (Fin.castAdd c (Fin.natAdd a j))))))
          (httF C c (fun m => ds3 (ρ (Fin.natAdd (a + b) m)))
                    (fun m => x3 (ρ (Fin.natAdd (a + b) m))))
  have hLHS_T3' :
      (∑ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          koszulSign ds' τ •
            DL.b
              (httSum C (httF C) r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) =
      ∑ t ∈ T3'.attach, term3' t.1 (Finset.mem_filter.mp t.2).2 := by
    have hstep : ∀ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        (∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          koszulSign ds' τ •
            DL.b
              (httSum C (httF C) r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) =
        ∑ a : Fin r', term3' (a.val + 1, r' - (a.val + 1), s') (by dsimp [r', s']; omega) := by
      intro r
      let r' : ℕ := r.val + 1
      let s' : ℕ := (k + 2) - r'
      have hsum : r' + s' = k + 2 := by omega
      let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
      let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
      dsimp only [httSum]
      simp_rw [map_sum_b DL, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      let a' : ℕ := a.val + 1
      let b' : ℕ := r' - a'
      have hab : a' + b' = r' := by omega
      have htot : a' + b' + s' = k + 2 := by omega
      dsimp only [term3']
      rw [← sum_unsh_left_eq_unsh3 a' b' s' (ds ∘ Fin.cast htot)]
      refine Finset.sum_bij (fun τ _ => permCast (by omega : r' + s' = a' + b' + s') τ) ?_ ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
        · exact Fin.lt_def.mpr (by
            have h1 := hτ.1 (Fin.cast hab i) (Fin.cast hab j) (Fin.lt_def.mpr hij)
            have hi : Fin.cast (by omega : a' + b' + s' = r' + s') (Fin.castAdd s' i) =
                Fin.castAdd s' (Fin.cast hab i) := by ext; simp
            have hj : Fin.cast (by omega : a' + b' + s' = r' + s') (Fin.castAdd s' j) =
                Fin.castAdd s' (Fin.cast hab j) := by ext; simp
            simpa [permCast, hi, hj] using h1)
        · exact Fin.lt_def.mpr (by
            have h1 := hτ.2 i j hij
            have hi : Fin.cast (by omega : a' + b' + s' = r' + s') (Fin.natAdd (a' + b') i) =
                Fin.natAdd r' i := by ext; simp
            have hj : Fin.cast (by omega : a' + b' + s' = r' + s') (Fin.natAdd (a' + b') j) =
                Fin.natAdd r' j := by ext; simp
            simpa [permCast, hi, hj] using h1)
      · intro τ₁ _ τ₂ _ h
        ext i
        have := congrArg (fun p => (p (Fin.cast (by omega) i)).val) h
        simpa [permCast] using this
      · intro τ' hτ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
        refine ⟨permCast (by omega : a' + b' + s' = r' + s') τ', ?_, by ext i; simp [permCast]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
        · exact Fin.lt_def.mpr (by
            have h1 := hτ'.1 (Fin.cast hab.symm i) (Fin.cast hab.symm j) (Fin.lt_def.mpr (Fin.lt_def.mp hij))
            have hi : Fin.cast (by omega : r' + s' = a' + b' + s') (Fin.castAdd s' i) =
                Fin.castAdd s' (Fin.cast hab.symm i) := by ext; simp
            have hj : Fin.cast (by omega : r' + s' = a' + b' + s') (Fin.castAdd s' j) =
                Fin.castAdd s' (Fin.cast hab.symm j) := by ext; simp
            simp only [permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
            change (τ' (Fin.cast (by omega : r' + s' = a' + b' + s') (Fin.castAdd s' i))).val <
                   (τ' (Fin.cast (by omega : r' + s' = a' + b' + s') (Fin.castAdd s' j))).val
            rw [hi, hj]; exact h1)
        · exact Fin.lt_def.mpr (by
            have h1 := hτ'.2 i j hij
            have hi : Fin.cast (by omega : r' + s' = a' + b' + s') (Fin.natAdd r' i) =
                Fin.natAdd (a' + b') i := by ext; simp [hab]
            have hj : Fin.cast (by omega : r' + s' = a' + b' + s') (Fin.natAdd r' j) =
                Fin.natAdd (a' + b') j := by ext; simp [hab]
            simpa [permCast, hi, hj] using h1)
      · intro τ _
        simp_rw [map_smul, LinearMap.smul_apply, smul_smul]
        apply Finset.sum_congr rfl
        intro σ _
        rw [mul_comm (koszulSign ds' τ)]
        congr 1
        · rw [koszulSign_permCast]
          apply congrArg₂ (· * ·)
          · apply congrFun (congrArg koszulSign _) σ
            ext u; simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
            apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
            exact congrArg Fin.val (congrArg τ (Fin.ext (by simp)))
          · apply congrFun (congrArg koszulSign _) τ
            ext u; simp [Function.comp_def, ds']
        · apply congrArg₂ (fun u v => DL.b u v)
          · apply congrArg₂ (httF C (b' + 1))
            · apply congrArg₂ Fin.cons
              · congr 1; apply Finset.sum_congr rfl; intro i _
                simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
                apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
                exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_castAdd]; simp)))
              · ext j
                simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
                apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
                exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_castAdd]; simp)))
            · apply congrArg₂ Fin.cons
              · apply congrArg₂ (httQ C a')
                · ext i
                  simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
                  apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
                  exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_castAdd]; simp)))
                · ext i
                  simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
                  apply congrArg x; apply Fin.ext; simp only [Fin.val_cast]
                  exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_castAdd]; simp)))
              · ext j
                simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
                apply congrArg x; apply Fin.ext; simp only [Fin.val_cast]
                exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_castAdd]; simp)))
          · apply congrArg₂ (httF C s')
            · ext m
              simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
              apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
              exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_natAdd, Equiv.Perm.coe_one, id_eq]; simp; omega)))
            · ext m
              simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply]
              apply congrArg x; apply Fin.ext; simp only [Fin.val_cast]
              exact congrArg Fin.val (congrArg τ (Fin.ext (by dsimp only [a', b', r', s']; rw [blockPerm_natAdd, Equiv.Perm.coe_one, id_eq]; simp; omega)))
    simp_rw [hstep]
    rw [Finset.sum_sigma' Finset.univ (fun x : Fin (k + 1) => (Finset.univ : Finset (Fin (x.val + 1))))]
    refine Finset.sum_bij
      (fun p _ => ⟨(p.2.val + 1, (p.1.val + 1) - (p.2.val + 1), (k + 2) - (p.1.val + 1)), by
        simp only [T3', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have h1 := p.1.isLt; have h2 := p.2.isLt
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro p₁ _ p₂ _ h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      have hr1 : p₁.1 = p₂.1 := by ext; have := p₁.1.isLt; have := p₂.1.isLt; omega
      cases p₁; cases p₂; dsimp at hr1 h; subst hr1
      congr 1; ext; omega
    · intro ⟨⟨a, b, c⟩, ht⟩ _
      simp only [T3', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      rcases ht with ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, hsum_abc⟩
      refine ⟨⟨⟨a + b - 1, by omega⟩, ⟨a - 1, by dsimp only; omega⟩⟩, Finset.mem_univ _, ?_⟩
      ext <;> dsimp <;> omega
    · intro _ _; rfl
  have hRHS_T3' : httSum C (httMu C) (k + 2) ds x =
      ∑ t ∈ T3'.attach, term3' t.1 (Finset.mem_filter.mp t.2).2 := by
    unfold httSum
    rw [Fin.sum_univ_castSucc]
    -- The last term r = Fin.last (k + 1) has s' = 0, so httMu C 1 = 0
    have hlast :
        let r' : ℕ := (Fin.last (k + 1)).val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        (∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          koszulSign ds' τ •
            httMu C (s' + 1)
              (Fin.cons (1 + ∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
                        (fun b => ds' (τ (Fin.natAdd r' b))))
              (Fin.cons (httQ C r'
                          (fun a => ds' (τ (Fin.castAdd s' a)))
                          (fun a => x' (τ (Fin.castAdd s' a))))
                        (fun b => x' (τ (Fin.natAdd r' b))))) = 0 := by
      apply Finset.sum_eq_zero
      intro τ _
      have hs0 : (k + 2) - ((Fin.last (k + 1)).val + 1) + 1 = 1 := by simp
      rw [← httMu_cast C hs0.symm, httMu_one, smul_zero]
    rw [hlast, add_zero]
    -- For each a : Fin (k + 1), expand httMu C (s' + 1) via httMu_cons_eq!
    have hstep : ∀ a : Fin (k + 1),
        let a' : ℕ := a.val + 1
        let d' : ℕ := (k + 2) - a'
        have hsum : a' + d' = k + 2 := by omega
        let ds' : Fin (a' + d') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (a' + d') → V := x ∘ Fin.cast hsum
        (∑ τ ∈ Finset.univ.filter (IsUnshuffle a' d'),
          koszulSign ds' τ •
            httMu C (d' + 1)
              (Fin.cons (1 + ∑ i : Fin a', ds' (τ (Fin.castAdd d' i)))
                        (fun j => ds' (τ (Fin.natAdd a' j))))
              (Fin.cons (httQ C a'
                          (fun i => ds' (τ (Fin.castAdd d' i)))
                          (fun i => x' (τ (Fin.castAdd d' i))))
                        (fun j => x' (τ (Fin.natAdd a' j))))) =
        ∑ b : Fin d', term3' (a', b.val, d' - b.val) (by dsimp [a', d']; omega) := by
      intro a
      let a' : ℕ := a.val + 1
      let d' : ℕ := (k + 2) - a'
      have hsum : a' + d' = k + 2 := by omega
      have hd' : 1 ≤ d' := by dsimp [a', d']; omega
      let ds' : Fin (a' + d') → ℤ := ds ∘ Fin.cast hsum
      let x' : Fin (a' + d') → V := x ∘ Fin.cast hsum
      have hexp : ∀ τ ∈ Finset.univ.filter (IsUnshuffle a' d'),
          httMu C (d' + 1)
            (Fin.cons (1 + ∑ i : Fin a', ds' (τ (Fin.castAdd d' i)))
                      (fun j => ds' (τ (Fin.natAdd a' j))))
            (Fin.cons (httQ C a'
                        (fun i => ds' (τ (Fin.castAdd d' i)))
                        (fun i => x' (τ (Fin.castAdd d' i))))
                      (fun j => x' (τ (Fin.natAdd a' j)))) =
          ∑ b : Fin d',
            let b' : ℕ := b.val
            let c' : ℕ := d' - b'
            have hbc : b' + c' = d' := by omega
            ∑ σ ∈ Finset.univ.filter (IsUnshuffle b' c'),
              koszulSign ((fun j => ds' (τ (Fin.natAdd a' j))) ∘ Fin.cast hbc) σ •
                DL.b
                  (httF C (b' + 1)
                    (Fin.cons (1 + ∑ i : Fin a', ds' (τ (Fin.castAdd d' i)))
                              (fun j => ds' (τ (Fin.natAdd a' (Fin.cast hbc (σ (Fin.castAdd c' j)))))))
                    (Fin.cons (httQ C a'
                                (fun i => ds' (τ (Fin.castAdd d' i)))
                                (fun i => x' (τ (Fin.castAdd d' i))))
                              (fun j => x' (τ (Fin.natAdd a' (Fin.cast hbc (σ (Fin.castAdd c' j))))))))
                  (httF C c'
                    (fun m => ds' (τ (Fin.natAdd a' (Fin.cast hbc (σ (Fin.natAdd b' m))))))
                    (fun m => x' (τ (Fin.natAdd a' (Fin.cast hbc (σ (Fin.natAdd b' m))))))) := by
        intro τ _
        exact httMu_cons_eq C d' hd' _ _ _ _
          (pillar1a_all DL DV C a' _ _ (fun i => hx _)).2.2.1 (fun j => hx _)
      have hrew : (∑ τ ∈ Finset.univ.filter (IsUnshuffle a' d'),
          koszulSign ds' τ •
            httMu C (d' + 1)
              (Fin.cons (1 + ∑ i : Fin a', ds' (τ (Fin.castAdd d' i)))
                        (fun j => ds' (τ (Fin.natAdd a' j))))
              (Fin.cons (httQ C a'
                          (fun i => ds' (τ (Fin.castAdd d' i)))
                          (fun i => x' (τ (Fin.castAdd d' i))))
                        (fun j => x' (τ (Fin.natAdd a' j))))) =
          ∑ τ ∈ Finset.univ.filter (IsUnshuffle a' d'),
            koszulSign ds' τ •
              ∑ b : Fin d',
                let b' : ℕ := b.val
                let c' : ℕ := d' - b'
                have hbc : b' + c' = d' := by omega
                ∑ σ ∈ Finset.univ.filter (IsUnshuffle b' c'),
                  koszulSign ((fun j => ds' (τ (Fin.natAdd a' j))) ∘ Fin.cast hbc) σ •
                    DL.b
                      (httF C (b' + 1)
                        (Fin.cons (1 + ∑ i : Fin a', ds' (τ (Fin.castAdd d' i)))
                                  (fun j => ds' (τ (Fin.natAdd a' (Fin.cast hbc (σ (Fin.castAdd c' j)))))))
                        (Fin.cons (httQ C a'
                                    (fun i => ds' (τ (Fin.castAdd d' i)))
                                    (fun i => x' (τ (Fin.castAdd d' i))))
                                  (fun j => x' (τ (Fin.natAdd a' (Fin.cast hbc (σ (Fin.castAdd c' j))))))))
                      (httF C c'
                        (fun m => ds' (τ (Fin.natAdd a' (Fin.cast hbc (σ (Fin.natAdd b' m))))))
                        (fun m => x' (τ (Fin.natAdd a' (Fin.cast hbc (σ (Fin.natAdd b' m))))))) :=
        Finset.sum_congr rfl (fun τ hτ => congrArg (koszulSign ds' τ • ·) (hexp τ hτ))
      dsimp only; rw [hrew]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      let b' : ℕ := b.val
      let c' : ℕ := d' - b'
      have hbc : b' + c' = d' := by omega
      have htot : a' + b' + c' = k + 2 := by omega
      dsimp only [term3']
      rw [← sum_unsh_right_eq_unsh3 a' b' c' (ds ∘ Fin.cast htot)]
      refine Finset.sum_bij (fun τ _ => permCast (by omega : a' + d' = a' + (b' + c')) τ) ?_ ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
        · exact Fin.lt_def.mpr (by
            have h1 := hτ.1 i j hij
            have hi : Fin.cast (by omega : a' + (b' + c') = a' + d') (Fin.castAdd (b' + c') i) =
                Fin.castAdd d' i := by ext; simp
            have hj : Fin.cast (by omega : a' + (b' + c') = a' + d') (Fin.castAdd (b' + c') j) =
                Fin.castAdd d' j := by ext; simp
            simpa [permCast, hi, hj] using h1)
        · exact Fin.lt_def.mpr (by
            have h1 := hτ.2 (Fin.cast hbc i) (Fin.cast hbc j) (Fin.lt_def.mpr hij)
            have hi : Fin.cast (by omega : a' + (b' + c') = a' + d') (Fin.natAdd a' i) =
                Fin.natAdd a' (Fin.cast hbc i) := by ext; simp
            have hj : Fin.cast (by omega : a' + (b' + c') = a' + d') (Fin.natAdd a' j) =
                Fin.natAdd a' (Fin.cast hbc j) := by ext; simp
            simpa [permCast, hi, hj] using h1)
      · intro τ₁ _ τ₂ _ h
        ext i
        have := congrArg (fun p => (p (Fin.cast (by omega) i)).val) h
        simpa [permCast] using this
      · intro τ' hτ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
        refine ⟨permCast (by omega : a' + (b' + c') = a' + d') τ', ?_, by ext i; simp [permCast]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
        · exact Fin.lt_def.mpr (by
            have h1 := hτ'.1 i j hij
            have hi : Fin.cast (by omega : a' + d' = a' + (b' + c')) (Fin.castAdd d' i) =
                Fin.castAdd (b' + c') i := by ext; simp
            have hj : Fin.cast (by omega : a' + d' = a' + (b' + c')) (Fin.castAdd d' j) =
                Fin.castAdd (b' + c') j := by ext; simp
            simpa [permCast, hi, hj] using h1)
        · exact Fin.lt_def.mpr (by
            have h1 := hτ'.2 (Fin.cast hbc.symm i) (Fin.cast hbc.symm j) (Fin.lt_def.mpr hij)
            have hi : Fin.cast (by omega : a' + d' = a' + (b' + c')) (Fin.natAdd a' i) =
                Fin.natAdd a' (Fin.cast hbc.symm i) := by ext; simp
            have hj : Fin.cast (by omega : a' + d' = a' + (b' + c')) (Fin.natAdd a' j) =
                Fin.natAdd a' (Fin.cast hbc.symm j) := by ext; simp
            simpa [permCast, hi, hj] using h1)
      · intro τ _
        simp_rw [smul_smul]
        apply Finset.sum_congr rfl
        intro σ _
        rw [mul_comm (koszulSign ds' τ)]
        congr 1
        · rw [koszulSign_permCast]
          apply congrArg₂ (· * ·)
          · apply congrFun (congrArg koszulSign _) σ
            ext u; simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, ds']
            apply congrArg (fun v => ds (Fin.cast hsum (τ v))); ext; simp
          · apply congrFun (congrArg koszulSign _) τ
            ext u; simp [Function.comp_def, ds']
        · apply congrArg₂ (fun u v => DL.b u v)
          · apply congrArg₂ (httF C (b' + 1))
            · apply congrArg₂ Fin.cons
              · congr 1; apply Finset.sum_congr rfl; intro i _
                simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm,
                  finCongr_apply, Equiv.Perm.mul_apply, ds']
                have hi : Fin.cast (add_assoc a' b' c') (Fin.castAdd c' (Fin.castAdd b' i)) =
                    Fin.castAdd (b' + c') i := by ext; simp
                rw [hi, blockPerm_castAdd, Equiv.Perm.coe_one, id_eq]
                apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
                exact congrArg Fin.val (congrArg τ (Fin.ext (by simp)))
                all_goals (dsimp only; omega)
              · ext j
                simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm,
                  finCongr_apply, Equiv.Perm.mul_apply, ds']
                have hj : Fin.cast (add_assoc a' b' c') (Fin.castAdd c' (Fin.natAdd a' j)) =
                    Fin.natAdd a' (Fin.castAdd c' j) := by ext; simp
                rw [hj, blockPerm_natAdd]
                apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
                exact congrArg Fin.val (congrArg τ (Fin.ext (by simp [b', c'])))
            · apply congrArg₂ Fin.cons
              · apply congrArg₂ (httQ C a')
                · ext i
                  simp only [Function.comp_def, permCast, Equiv.permCongr_apply,
                    finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply, ds']
                  have hi : Fin.cast (add_assoc a' b' c') (Fin.castAdd c' (Fin.castAdd b' i)) =
                      Fin.castAdd (b' + c') i := by ext; simp
                  rw [hi, blockPerm_castAdd, Equiv.Perm.coe_one, id_eq]
                  apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
                  exact congrArg Fin.val (congrArg τ (Fin.ext (by simp)))
                  all_goals (dsimp only; omega)
                · ext i
                  simp only [Function.comp_def, permCast, Equiv.permCongr_apply,
                    finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply, x']
                  have hi : Fin.cast (add_assoc a' b' c') (Fin.castAdd c' (Fin.castAdd b' i)) =
                      Fin.castAdd (b' + c') i := by ext; simp
                  rw [hi, blockPerm_castAdd, Equiv.Perm.coe_one, id_eq]
                  apply congrArg x; apply Fin.ext; simp only [Fin.val_cast]
                  exact congrArg Fin.val (congrArg τ (Fin.ext (by simp)))
                  all_goals (dsimp only; omega)
              · ext j
                simp only [Function.comp_def, permCast, Equiv.permCongr_apply, finCongr_symm,
                  finCongr_apply, Equiv.Perm.mul_apply, x']
                have hj : Fin.cast (add_assoc a' b' c') (Fin.castAdd c' (Fin.natAdd a' j)) =
                    Fin.natAdd a' (Fin.castAdd c' j) := by ext; simp
                rw [hj, blockPerm_natAdd]
                apply congrArg x; apply Fin.ext; simp only [Fin.val_cast]
                exact congrArg Fin.val (congrArg τ (Fin.ext (by simp [b', c'])))
          · apply congrArg₂ (httF C c')
            · ext m
              simp only [Function.comp_def, permCast, Equiv.permCongr_apply,
                finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply, ds']
              have hm : Fin.cast (add_assoc a' b' c') (Fin.natAdd (a' + b') m) =
                  Fin.natAdd a' (Fin.natAdd b' m) := by ext; simp [add_assoc]
              rw [hm, blockPerm_natAdd]
              apply congrArg ds; apply Fin.ext; simp only [Fin.val_cast]
              exact congrArg Fin.val (congrArg τ (Fin.ext (by simp [b'])))
            · ext m
              simp only [Function.comp_def, permCast, Equiv.permCongr_apply,
                finCongr_symm, finCongr_apply, Equiv.Perm.mul_apply, x']
              have hm : Fin.cast (add_assoc a' b' c') (Fin.natAdd (a' + b') m) =
                  Fin.natAdd a' (Fin.natAdd b' m) := by ext; simp [add_assoc]
              rw [hm, blockPerm_natAdd]
              apply congrArg x; apply Fin.ext; simp only [Fin.val_cast]
              exact congrArg Fin.val (congrArg τ (Fin.ext (by simp [b'])))
    simp_rw [Fin.val_castSucc]
    rw [Finset.sum_congr rfl (fun a _ => hstep a)]
    rw [Finset.sum_sigma' Finset.univ (fun x : Fin (k + 1) => (Finset.univ : Finset (Fin ((k + 2) - (x.val + 1)))))]
    refine Finset.sum_bij
      (fun p _ => ⟨(p.1.val + 1, p.2.val, ((k + 2) - (p.1.val + 1)) - p.2.val), by
        simp only [T3', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have h1 := p.1.isLt; have h2 := p.2.isLt
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro p₁ _ p₂ _ h
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      have ha1 : p₁.1 = p₂.1 := by ext; have := p₁.1.isLt; have := p₂.1.isLt; omega
      cases p₁; cases p₂; dsimp at ha1 h; subst ha1
      congr 1; ext; omega
    · intro ⟨⟨a, b, c⟩, ht⟩ _
      simp only [T3', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      rcases ht with ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, hsum_abc⟩
      refine ⟨⟨⟨a - 1, by omega⟩, ⟨b, by dsimp only; omega⟩⟩, Finset.mem_univ _, ?_⟩
      ext <;> dsimp <;> omega
    · intro _ _; rfl
  rw [hLHS_T3', hRHS_T3']


private lemma d_httMu_eq_neg_httSum_httMu
    {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    (DL : ShiftedDGLA L) (DV : CochainComplex V) (C : Contraction DL DV)
    (n : ℕ) (hn : 2 ≤ n)
    (ihM : ∀ (k : ℕ), 1 ≤ k → k < n → ∀ (ds : Fin k → ℤ) (x : Fin k → V),
      (∀ a, DV.IsDeg (ds a) (x a)) →
      DL.d (httF C k ds x) + httMu C k ds x = httSum C (httF C) k ds x)
    (ds : Fin n → ℤ) (x : Fin n → V) (hx : ∀ a, DV.IsDeg (ds a) (x a)) :
    DL.d (httMu C n ds x) = -(httSum C (httMu C) n ds x) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [d_httMu_step1 DL DV C k ds x hx]
  have hsubst :
      (∑ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          koszulSign ds' τ •
            DL.b
              (DL.d (httF C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a)))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) =
      (∑ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          koszulSign ds' τ •
            DL.b
              (httSum C (httF C) r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) -
      (∑ r : Fin (k + 1),
        let r' : ℕ := r.val + 1
        let s' : ℕ := (k + 2) - r'
        have hsum : r' + s' = k + 2 := by omega
        let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
        let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
        ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
          koszulSign ds' τ •
            DL.b
              (httMu C r' (fun a => ds' (τ (Fin.castAdd s' a))) (fun a => x' (τ (Fin.castAdd s' a))))
              (httF C s' (fun b => ds' (τ (Fin.natAdd r' b))) (fun b => x' (τ (Fin.natAdd r' b))))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro τ _
    have hih := ihM (r.val + 1) (by omega) (by omega)
      (fun a => (ds ∘ Fin.cast (by omega)) (τ (Fin.castAdd _ a)))
      (fun a => (x ∘ Fin.cast (by omega)) (τ (Fin.castAdd _ a)))
      (fun a => hx _)
    have hd_eq : DL.d (httF C (r.val + 1) _ _) =
        httSum C (httF C) (r.val + 1) _ _ - httMu C (r.val + 1) _ _ :=
      eq_sub_of_add_eq hih
    rw [hd_eq, map_sub, LinearMap.sub_apply, smul_sub]
  rw [hsubst, httMu_jacobi_zero DL DV C k ds x hx, sub_zero, httMu_step4 DL DV C k ds x hx]

/-- Pillar 1b & 1c proved simultaneously by strong induction on `n ≥ 1`. -/
private lemma pillar1bc {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    (DL : ShiftedDGLA L) (DV : CochainComplex V) (C : Contraction DL DV) :
    ∀ (n : ℕ) (_hn : 1 ≤ n) (ds : Fin n → ℤ) (x : Fin n → V),
      (∀ a, DV.IsDeg (ds a) (x a)) →
      httSum C (httQ C) n ds x = 0 ∧
      DL.d (httF C n ds x) + httMu C n ds x = httSum C (httF C) n ds x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn ds x hx
    match n with
    | 0 => omega
    | 1 =>
      have h1 : ∀ {W : Type} [AddCommGroup W] [Module ℚ W]
          (g : (m : ℕ) → (Fin m → ℤ) → (Fin m → V) → W),
          httSum C g 1 ds x = g 1 (Fin.cons (1 + ds 0) (fun b => Fin.elim0 b))
            (Fin.cons (DV.d (x 0)) (fun b => Fin.elim0 b)) := by
        intro W _ _ g
        unfold httSum
        rw [Fin.sum_univ_one]
        have hunsh : Finset.univ.filter (IsUnshuffle 1 0) = {1} := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ => strictMono_perm_eq_one τ (fun i j h => by omega),
            fun _ => ⟨fun i j h => by omega, fun i => Fin.elim0 i⟩⟩
        dsimp only
        change (∑ τ ∈ Finset.univ.filter (IsUnshuffle 1 0), _) = _
        rw [hunsh, Finset.sum_singleton, koszulSign_one, one_smul]
        congr 1
        · ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', _⟩
          · simp
          · exact Fin.elim0 i'
        · ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', _⟩
          · simp [httQ]
          · exact Fin.elim0 i'
      constructor
      · rw [h1 (httQ C)]; simp [httQ, DV.d_sq]
      · rw [h1 (httF C), httF_one, httMu_one, add_zero, httF_one]
        simp [C.i_chain]
    | k + 2 =>
      have hmaster := d_httMu_eq_neg_httSum_httMu DL DV C (k + 2) (by omega)
        (fun m hm hlt ds' x' hx' => (ih m hlt hm ds' x' hx').2) ds x hx
      -- Helper to split off the last term r = Fin.last (k + 1) from httSum
      have hlast_term : ∀ {W : Type} [AddCommGroup W] [Module ℚ W]
          (g : (m : ℕ) → (Fin m → ℤ) → (Fin m → V) → W)
          (h1g : ∀ (d0 : ℤ) (v0 : V) (ds1 : Fin 1 → ℤ) (x1 : Fin 1 → V),
            ds1 0 = d0 → x1 0 = v0 → g 1 ds1 x1 = g 1 (fun _ => d0) (fun _ => v0)),
          httSum C g (k + 2) ds x =
          (∑ r : Fin (k + 1),
            let r' : ℕ := r.val + 1
            let s' : ℕ := (k + 2) - r'
            have hsum : r' + s' = k + 2 := by omega
            let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
            let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
            ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
              koszulSign ds' τ •
                g (s' + 1)
                  (Fin.cons (1 + ∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
                            (fun b => ds' (τ (Fin.natAdd r' b))))
                  (Fin.cons (httQ C r'
                              (fun a => ds' (τ (Fin.castAdd s' a)))
                              (fun a => x' (τ (Fin.castAdd s' a))))
                            (fun b => x' (τ (Fin.natAdd r' b))))) +
          g 1 (fun _ => 1 + ∑ a, ds a) (fun _ => httQ C (k + 2) ds x) := by
        intro W _ _ g h1g
        unfold httSum
        rw [Fin.sum_univ_castSucc]
        congr 1
        have hunsh : Finset.univ.filter (IsUnshuffle ((Fin.last (k + 1)).val + 1)
            ((k + 2) - ((Fin.last (k + 1)).val + 1))) = {1} := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hτ
            apply strictMono_perm_eq_one
            intro i j hij
            have h1 := hτ.1 (Fin.cast (by simp) i) (Fin.cast (by simp) j) (Fin.lt_def.mpr hij)
            have hi : Fin.castAdd (k + 2 - ((Fin.last (k + 1)).val + 1)) (Fin.cast (by simp) i) = i := by ext; simp
            have hj : Fin.castAdd (k + 2 - ((Fin.last (k + 1)).val + 1)) (Fin.cast (by simp) j) = j := by ext; simp
            rwa [hi, hj] at h1
          · rintro rfl
            exact ⟨fun i j hij => Fin.lt_def.mpr hij, fun i => by simp at i; exact Fin.elim0 i⟩
        dsimp only
        rw [hunsh, Finset.sum_singleton, koszulSign_one, one_smul]
        have hs0 : (k + 2) - ((Fin.last (k + 1)).val + 1) + 1 = 1 := by simp
        have hg_cast : ∀ (m : ℕ) (hm : m = 1) (d1 : Fin m → ℤ) (v1 : Fin m → V),
            g m d1 v1 = g 1 (d1 ∘ Fin.cast hm.symm) (v1 ∘ Fin.cast hm.symm) := by
          intro m hm d1 v1; subst hm; rfl
        rw [hg_cast _ hs0]
        apply h1g
        · simp only [Function.comp_def]
          have h0 : Fin.cast hs0.symm 0 = 0 := by ext; simp
          rw [h0, Fin.cons_zero]
          congr 1
        · simp only [Function.comp_def]
          have h0 : Fin.cast hs0.symm 0 = 0 := by ext; simp
          rw [h0, Fin.cons_zero]
          have hr_eq : (Fin.last (k + 1)).val + 1 = k + 2 := by simp
          rw [← httQ_cast C hr_eq]
          apply congrArg₂ (httQ C (k + 2))
          · ext a; apply congrArg ds; ext; simp
          · ext a; apply congrArg x; ext; simp
      constructor
      · -- Apply C.p to hmaster
        have hp := congrArg C.p hmaster
        rw [← C.p_chain, map_neg] at hp
        rw [hlast_term (httQ C) (fun d0 v0 ds1 x1 _ hx1 => by simp [httQ]; exact congrArg DV.d hx1)]
        have hq1 : httQ C 1 (fun _ => 1 + ∑ a, ds a) (fun _ => httQ C (k + 2) ds x) =
            DV.d (C.p (httMu C (k + 2) ds x)) := rfl
        rw [hq1, hp]
        -- Show C.p (httSum (httMu)) = first sum of httSum (httQ)
        have hsum_p : C.p (httSum C (httMu C) (k + 2) ds x) =
            ∑ r : Fin (k + 1),
              let r' : ℕ := r.val + 1
              let s' : ℕ := (k + 2) - r'
              have hsum : r' + s' = k + 2 := by omega
              let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
              let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
              ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
                koszulSign ds' τ •
                  httQ C (s' + 1)
                    (Fin.cons (1 + ∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
                              (fun b => ds' (τ (Fin.natAdd r' b))))
                    (Fin.cons (httQ C r'
                                (fun a => ds' (τ (Fin.castAdd s' a)))
                                (fun a => x' (τ (Fin.castAdd s' a))))
                              (fun b => x' (τ (Fin.natAdd r' b)))) := by
          rw [hlast_term (httMu C) (fun d0 v0 ds1 x1 _ _ => by simp [httMu_one]),
            httMu_one, add_zero, map_sum]
          apply Finset.sum_congr rfl
          intro r _
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro τ _
          rw [map_smul]
          congr 1
          have hs2 : ∃ m, (k + 2) - (r.val + 1) + 1 = m + 2 := ⟨(k + 2) - (r.val + 1) - 1, by omega⟩
          rcases hs2 with ⟨m, hm⟩
          rw [← httMu_cast C hm.symm, ← httQ_cast C hm.symm]
          rfl
        rw [hsum_p, add_neg_cancel]
      · -- Apply C.h to hmaster and use homotopy!
        rw [httF_succ_succ, map_neg]
        have hhom := C.homotopy (httMu C (k + 2) ds x)
        have hstep : -(DL.d (C.h (httMu C (k + 2) ds x))) + httMu C (k + 2) ds x =
            C.h (DL.d (httMu C (k + 2) ds x)) + C.i (C.p (httMu C (k + 2) ds x)) := by
          have h1 : DL.d (C.h (httMu C (k + 2) ds x)) =
              httMu C (k + 2) ds x - C.i (C.p (httMu C (k + 2) ds x)) - C.h (DL.d (httMu C (k + 2) ds x)) := by
            rw [← hhom]; abel
          rw [h1]; abel
        rw [hstep, hmaster, map_neg]
        rw [hlast_term (httF C) (fun d0 v0 ds1 x1 _ hx1 => by simp [httF_one, hx1])]
        have hf1 : httF C 1 (fun _ => 1 + ∑ a, ds a) (fun _ => httQ C (k + 2) ds x) =
            C.i (C.p (httMu C (k + 2) ds x)) := by
          rw [httF_one]; rfl
        rw [hf1]
        congr 1
        rw [hlast_term (httMu C) (fun d0 v0 ds1 x1 _ _ => by simp [httMu_one]),
          httMu_one, add_zero, map_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro r _
        rw [map_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro τ _
        rw [map_smul, ← smul_neg]
        congr 1
        have hs2 : ∃ m, (k + 2) - (r.val + 1) + 1 = m + 2 := ⟨(k + 2) - (r.val + 1) - 1, by omega⟩
        rcases hs2 with ⟨m, hm⟩
        rw [← httMu_cast C hm.symm, ← httF_cast C hm.symm, httF_succ_succ]

/-! ### Part 4: Cosimplicial Coboundary, Polynomial Calculus & Thom–Whitney Contraction (Pillar 2) -/

private lemma cosimpDiff_sq (A : CosimplicialDGLA) (n : ℕ) (x : A.G n) :
    cosimpDiff A (n + 1) (cosimpDiff A n x) = 0 := by
  unfold cosimpDiff
  simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product']
  let Slt : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p => p.2.val < p.1.val)
  let Sge : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter (fun p => ¬ (p.2.val < p.1.val))
  have hsplit : (∑ p ∈ (Finset.univ : Finset (Fin (n + 3))) ×ˢ (Finset.univ : Finset (Fin (n + 2))),
      ((-1 : ℚ) ^ (p.1.val + p.2.val)) • A.coface p.1 (A.coface p.2 x)) =
      (∑ p ∈ Slt, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • A.coface p.1 (A.coface p.2 x)) +
      (∑ p ∈ Sge, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • A.coface p.1 (A.coface p.2 x)) := by
    have huniv : (Finset.univ : Finset (Fin (n + 3))) ×ˢ (Finset.univ : Finset (Fin (n + 2))) =
        Finset.univ := Finset.univ_product_univ
    rw [huniv]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (n + 3) × Fin (n + 2) => p.2.val < p.1.val) _).symm
  rw [hsplit]
  have hneg : (∑ p ∈ Slt, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • A.coface p.1 (A.coface p.2 x)) =
      -(∑ p ∈ Sge, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • A.coface p.1 (A.coface p.2 x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp =>
        have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
        (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only; omega
    · intro p₁ hp₁ p₂ hp₂ h
      have hlt₁ : p₁.2.val < p₁.1.val := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : p₂.2.val < p₂.1.val := (Finset.mem_filter.mp hp₂).2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      have hge : ¬ (q.2.val < q.1.val) := (Finset.mem_filter.mp hq).2
      refine ⟨(⟨q.2.val + 1, by omega⟩, ⟨q.1.val, by omega⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only; omega
      · exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
    · intro p hp
      have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
      rw [A.coface_coface p.2 p.1 hlt x, ← neg_smul]
      congr 1
      have hexp : p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  rw [hneg, neg_add_cancel]

private lemma cosimpDiff_isNormalized (A : CosimplicialDGLA) (n : ℕ) (x : A.G n)
    (hx : IsNormalized A n x) : IsNormalized A (n + 1) (cosimpDiff A n x) := by
  cases n with
  | zero =>
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    unfold cosimpDiff
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul]
    have h0 := A.codeg_coface_eq (0 : Fin 1) x
    have h1 := A.codeg_coface_succ (0 : Fin 1) x
    change ((-1 : ℚ) ^ 0) • A.codeg 0 (A.coface ⟨(0 : Fin 1).val, by omega⟩ x) +
      ((-1 : ℚ) ^ 1) • A.codeg 0 (A.coface ⟨(0 : Fin 1).val + 1, by omega⟩ x) = 0
    rw [h0, h1]
    simp
  | succ m =>
    intro j
    unfold cosimpDiff
    rw [map_sum]
    let i0 : Fin (m + 3) := ⟨j.val, by omega⟩
    let i1 : Fin (m + 3) := ⟨j.val + 1, by omega⟩
    have hne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hsum : (∑ i : Fin (m + 3), A.codeg j (((-1 : ℚ) ^ i.val) • A.coface i x)) =
        A.codeg j (((-1 : ℚ) ^ i0.val) • A.coface i0 x) +
        A.codeg j (((-1 : ℚ) ^ i1.val) • A.coface i1 x) := by
      have hsub : ({i0, i1} : Finset (Fin (m + 3))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [map_smul]
        have hval0 : i.val ≠ j.val := fun h => hi.1 (Fin.ext h)
        have hval1 : i.val ≠ j.val + 1 := fun h => hi.2 (Fin.ext h)
        rcases lt_or_gt_of_ne hval0 with hlt | hgt
        · rw [A.codeg_coface_lt i j hlt x, hx ⟨j.val - 1, by omega⟩, map_zero, smul_zero]
        · have hgt1 : j.val + 1 < i.val := by omega
          rw [A.codeg_coface_gt i j hgt1 x, hx ⟨j.val, by omega⟩, map_zero, smul_zero]
    rw [hsum, map_smul, map_smul]
    have h0 := A.codeg_coface_eq j x
    have h1 := A.codeg_coface_succ j x
    change ((-1 : ℚ) ^ j.val) • A.codeg j (A.coface ⟨j.val, by omega⟩ x) +
      ((-1 : ℚ) ^ (j.val + 1)) • A.codeg j (A.coface ⟨j.val + 1, by omega⟩ x) = 0
    rw [h0, h1, pow_succ, ← add_smul]
    have hc : (-1 : ℚ) ^ j.val + (-1 : ℚ) ^ j.val * (-1) = 0 := by ring
    rw [hc, zero_smul]

/-! #### Polynomial Calculus on `ℕ →₀ M` -/

private lemma polyEval0_zero {M : Type} [AddCommGroup M] : polyEval0 (0 : ℕ →₀ M) = 0 := rfl

private lemma polyEval0_add {M : Type} [AddCommGroup M] (p q : ℕ →₀ M) :
    polyEval0 (p + q) = polyEval0 p + polyEval0 q := rfl

private lemma polyEval0_neg {M : Type} [AddCommGroup M] (p : ℕ →₀ M) :
    polyEval0 (-p) = -polyEval0 p := rfl

private lemma polyEval0_sub {M : Type} [AddCommGroup M] (p q : ℕ →₀ M) :
    polyEval0 (p - q) = polyEval0 p - polyEval0 q := rfl

private lemma polyEval0_smul {M : Type} [AddCommGroup M] [Module ℚ M] (c : ℚ) (p : ℕ →₀ M) :
    polyEval0 (c • p) = c • polyEval0 p := rfl

private lemma polyEval0_single {M : Type} [AddCommGroup M] (n : ℕ) (m : M) :
    polyEval0 (Finsupp.single n m) = if n = 0 then m else 0 := by
  unfold polyEval0
  simp [Finsupp.single_apply]

private lemma polyEval1_zero {M : Type} [AddCommGroup M] : polyEval1 (0 : ℕ →₀ M) = 0 := by
  simp [polyEval1]

private lemma polyEval1_add {M : Type} [AddCommGroup M] (p q : ℕ →₀ M) :
    polyEval1 (p + q) = polyEval1 p + polyEval1 q := by
  unfold polyEval1
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma polyEval1_neg {M : Type} [AddCommGroup M] (p : ℕ →₀ M) :
    polyEval1 (-p) = -polyEval1 p := by
  have h := polyEval1_add p (-p)
  rw [add_neg_cancel, polyEval1_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma polyEval1_sub {M : Type} [AddCommGroup M] (p q : ℕ →₀ M) :
    polyEval1 (p - q) = polyEval1 p - polyEval1 q := by
  rw [sub_eq_add_neg, polyEval1_add, polyEval1_neg, ← sub_eq_add_neg]

private lemma polyEval1_smul {M : Type} [AddCommGroup M] [Module ℚ M] (c : ℚ) (p : ℕ →₀ M) :
    polyEval1 (c • p) = c • polyEval1 p := by
  unfold polyEval1
  rw [Finsupp.sum_smul_index' (fun _ => rfl)]
  simp [Finsupp.sum, Finset.smul_sum]

private lemma polyEval1_single {M : Type} [AddCommGroup M] (n : ℕ) (m : M) :
    polyEval1 (Finsupp.single n m) = m := by
  unfold polyEval1
  exact Finsupp.sum_single_index rfl

private noncomputable def polyMap {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M →ₗ[ℚ] N) : (ℕ →₀ M) →ₗ[ℚ] (ℕ →₀ N) :=
  Finsupp.mapRange.linearMap f

private lemma polyMap_apply {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M →ₗ[ℚ] N) (p : ℕ →₀ M) (n : ℕ) : polyMap f p n = f (p n) := rfl

private lemma polyMap_single {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M →ₗ[ℚ] N) (n : ℕ) (m : M) : polyMap f (Finsupp.single n m) = Finsupp.single n (f m) := by
  ext k
  simp only [polyMap_apply, Finsupp.single_apply]
  split_ifs <;> simp

private lemma polyEval0_polyMap {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M →ₗ[ℚ] N) (p : ℕ →₀ M) : polyEval0 (polyMap f p) = f (polyEval0 p) := rfl

private lemma polyEval1_polyMap {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M →ₗ[ℚ] N) (p : ℕ →₀ M) : polyEval1 (polyMap f p) = f (polyEval1 p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp [polyEval1_zero]
  | add p₁ p₂ ih₁ ih₂ => simp [polyEval1_add, ih₁, ih₂]
  | single n m => simp [polyMap_single, polyEval1_single]

private noncomputable def polyDeriv {M : Type} [AddCommGroup M] [Module ℚ M] : (ℕ →₀ M) →ₗ[ℚ] (ℕ →₀ M) where
  toFun p := p.sum (fun n m =>
    match n with
    | 0 => 0
    | k + 1 => Finsupp.single k (((k + 1 : ℕ) : ℚ) • m))
  map_add' p q := by
    refine Finsupp.sum_add_index' (fun n => by cases n <;> simp) (fun n m₁ m₂ => by
      cases n <;> simp [smul_add, Finsupp.single_add])
  map_smul' c p := by
    rw [Finsupp.sum_smul_index' (fun n => by cases n <;> simp)]
    simp only [RingHom.id_apply, Finsupp.sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    cases n with
    | zero => simp
    | succ k => rw [Finsupp.smul_single, smul_comm]

private lemma polyDeriv_single_zero {M : Type} [AddCommGroup M] [Module ℚ M] (m : M) :
    polyDeriv (Finsupp.single 0 m) = 0 := by
  unfold polyDeriv; simp [Finsupp.sum_single_index]

private lemma polyDeriv_single_succ {M : Type} [AddCommGroup M] [Module ℚ M] (k : ℕ) (m : M) :
    polyDeriv (Finsupp.single (k + 1) m) = Finsupp.single k (((k + 1 : ℕ) : ℚ) • m) := by
  unfold polyDeriv; simp [Finsupp.sum_single_index]

private lemma polyDeriv_apply {M : Type} [AddCommGroup M] [Module ℚ M] (p : ℕ →₀ M) (k : ℕ) :
    polyDeriv p k = ((k + 1 : ℕ) : ℚ) • p (k + 1) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂, smul_add]
  | single n m =>
    cases n with
    | zero => simp [polyDeriv_single_zero]
    | succ j =>
      simp only [polyDeriv_single_succ, Finsupp.single_apply, Nat.succ.injEq]
      split_ifs with h <;> simp [h]

private lemma polyDeriv_polyMap {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M →ₗ[ℚ] N) (p : ℕ →₀ M) : polyDeriv (polyMap f p) = polyMap f (polyDeriv p) := by
  ext k; simp [polyDeriv_apply, polyMap_apply]

private noncomputable def polyInteg {M : Type} [AddCommGroup M] [Module ℚ M] : (ℕ →₀ M) →ₗ[ℚ] (ℕ →₀ M) where
  toFun p := p.sum (fun n m => Finsupp.single (n + 1) ((((n + 1 : ℕ) : ℚ)⁻¹) • m))
  map_add' p q := by
    refine Finsupp.sum_add_index' (fun n => by simp) (fun n m₁ m₂ => by simp [smul_add, Finsupp.single_add])
  map_smul' c p := by
    rw [Finsupp.sum_smul_index' (fun n => by simp)]
    simp only [RingHom.id_apply, Finsupp.sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _; rw [Finsupp.smul_single, smul_comm]

private lemma polyInteg_single {M : Type} [AddCommGroup M] [Module ℚ M] (n : ℕ) (m : M) :
    polyInteg (Finsupp.single n m) = Finsupp.single (n + 1) ((((n + 1 : ℕ) : ℚ)⁻¹) • m) := by
  unfold polyInteg; simp [Finsupp.sum_single_index]

private lemma polyInteg_apply_zero {M : Type} [AddCommGroup M] [Module ℚ M] (p : ℕ →₀ M) :
    polyInteg p 0 = 0 := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single n m => simp [polyInteg_single]

private lemma polyInteg_apply_succ {M : Type} [AddCommGroup M] [Module ℚ M] (p : ℕ →₀ M) (k : ℕ) :
    polyInteg p (k + 1) = (((k + 1 : ℕ) : ℚ)⁻¹) • p k := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂, smul_add]
  | single n m =>
    simp only [polyInteg_single, Finsupp.single_apply, Nat.succ.injEq]
    split_ifs with h <;> simp [h]

private lemma polyInteg_polyMap {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M →ₗ[ℚ] N) (p : ℕ →₀ M) : polyInteg (polyMap f p) = polyMap f (polyInteg p) := by
  ext k
  cases k with
  | zero => simp [polyInteg_apply_zero, polyMap_apply]
  | succ j => simp [polyInteg_apply_succ, polyMap_apply]

private lemma polyDeriv_polyInteg {M : Type} [AddCommGroup M] [Module ℚ M] (p : ℕ →₀ M) :
    polyDeriv (polyInteg p) = p := by
  ext k
  rw [polyDeriv_apply, polyInteg_apply_succ, smul_smul]
  have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [mul_inv_cancel₀ hne, one_smul]

private lemma polyInteg_polyDeriv {M : Type} [AddCommGroup M] [Module ℚ M] (p : ℕ →₀ M) :
    polyInteg (polyDeriv p) = p - Finsupp.single 0 (polyEval0 p) := by
  ext k
  cases k with
  | zero => simp [polyInteg_apply_zero, polyEval0]
  | succ j =>
    rw [polyInteg_apply_succ, polyDeriv_apply, smul_smul]
    have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [inv_mul_cancel₀ hne, one_smul]
    simp

private noncomputable def polyInt01 {M : Type} [AddCommGroup M] [Module ℚ M] : (ℕ →₀ M) →ₗ[ℚ] M where
  toFun p := polyEval1 (polyInteg p)
  map_add' p q := by rw [map_add, polyEval1_add]
  map_smul' c p := by rw [map_smul, polyEval1_smul, RingHom.id_apply]

private lemma polyInt01_single {M : Type} [AddCommGroup M] [Module ℚ M] (n : ℕ) (m : M) :
    polyInt01 (Finsupp.single n m) = (((n + 1 : ℕ) : ℚ)⁻¹) • m := by
  simp [polyInt01, polyInteg_single, polyEval1_single]

private lemma polyInt01_polyMap {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M →ₗ[ℚ] N) (p : ℕ →₀ M) : polyInt01 (polyMap f p) = f (polyInt01 p) := by
  simp [polyInt01, polyInteg_polyMap, polyEval1_polyMap]

private lemma polyInt01_polyDeriv {M : Type} [AddCommGroup M] [Module ℚ M] (p : ℕ →₀ M) :
    polyInt01 (polyDeriv p) = polyEval1 p - polyEval0 p := by
  simp [polyInt01, polyInteg_polyDeriv, polyEval1_sub, polyEval1_single]

private noncomputable def polyBr {M : Type} [AddCommGroup M] [Module ℚ M] (G : DGLA M) :
    (ℕ →₀ M) →ₗ[ℚ] (ℕ →₀ M) →ₗ[ℚ] (ℕ →₀ M) :=
  LinearMap.mk₂ ℚ
    (fun p q => p.sum (fun i a => q.sum (fun j b => Finsupp.single (i + j) (G.br a b))))
    (fun p₁ p₂ q => by
      refine Finsupp.sum_add_index' (fun _ => by simp) (fun i a₁ a₂ => ?_)
      simp only [map_add, LinearMap.add_apply, Finsupp.single_add]
      rw [Finsupp.sum_add])
    (fun c p q => by
      rw [Finsupp.sum_smul_index' (fun _ => by simp)]
      simp only [map_smul, LinearMap.smul_apply, Finsupp.smul_single, Finsupp.sum, Finset.smul_sum])
    (fun p q₁ q₂ => by
      change ∑ i ∈ p.support, (q₁ + q₂).sum (fun j b => Finsupp.single (i + j) (G.br (p i) b)) =
        (∑ i ∈ p.support, q₁.sum (fun j b => Finsupp.single (i + j) (G.br (p i) b))) +
        (∑ i ∈ p.support, q₂.sum (fun j b => Finsupp.single (i + j) (G.br (p i) b)))
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      exact Finsupp.sum_add_index' (fun _ => by simp) (fun j b₁ b₂ => by simp [Finsupp.single_add]))
    (fun c p q => by
      change ∑ i ∈ p.support, (c • q).sum (fun j b => Finsupp.single (i + j) (G.br (p i) b)) =
        c • ∑ i ∈ p.support, q.sum (fun j b => Finsupp.single (i + j) (G.br (p i) b))
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finsupp.sum_smul_index' (fun _ => by simp)]
      simp only [map_smul, Finsupp.smul_single, Finsupp.sum, Finset.smul_sum])

private lemma polyBr_single {M : Type} [AddCommGroup M] [Module ℚ M] (G : DGLA M)
    (i j : ℕ) (a b : M) :
    polyBr G (Finsupp.single i a) (Finsupp.single j b) = Finsupp.single (i + j) (G.br a b) := by
  simp only [polyBr, LinearMap.mk₂_apply]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private lemma polyEval0_polyBr {M : Type} [AddCommGroup M] [Module ℚ M] (G : DGLA M)
    (p q : ℕ →₀ M) : polyEval0 (polyBr G p q) = G.br (polyEval0 p) (polyEval0 q) := by
  induction p using Finsupp.induction_linear with
  | zero => simp [polyEval0_zero]
  | add p₁ p₂ ih₁ ih₂ => simp [polyEval0_add, ih₁, ih₂]
  | single i a =>
    induction q using Finsupp.induction_linear with
    | zero => simp [polyEval0_zero]
    | add q₁ q₂ ih₁ ih₂ => simp [polyEval0_add, ih₁, ih₂]
    | single j b =>
      rw [polyBr_single, polyEval0_single, polyEval0_single, polyEval0_single]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

private lemma polyEval1_polyBr {M : Type} [AddCommGroup M] [Module ℚ M] (G : DGLA M)
    (p q : ℕ →₀ M) : polyEval1 (polyBr G p q) = G.br (polyEval1 p) (polyEval1 q) := by
  induction p using Finsupp.induction_linear with
  | zero => simp [polyEval1_zero]
  | add p₁ p₂ ih₁ ih₂ => simp [polyEval1_add, ih₁, ih₂]
  | single i a =>
    induction q using Finsupp.induction_linear with
    | zero => simp [polyEval1_zero]
    | add q₁ q₂ ih₁ ih₂ => simp [polyEval1_add, ih₁, ih₂]
    | single j b => simp [polyBr_single, polyEval1_single]

private lemma polyDeriv_polyBr {M : Type} [AddCommGroup M] [Module ℚ M] (G : DGLA M)
    (p q : ℕ →₀ M) :
    polyDeriv (polyBr G p q) = polyBr G (polyDeriv p) q + polyBr G p (polyDeriv q) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]; abel
  | single i a =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]; abel
    | single j b =>
      rw [polyBr_single]
      cases i with
      | zero =>
        cases j with
        | zero => simp [polyDeriv_single_zero]
        | succ j' =>
          simp only [zero_add, polyDeriv_single_zero, polyDeriv_single_succ, map_zero,
            LinearMap.zero_apply, zero_add, polyBr_single, map_smul]
      | succ i' =>
        cases j with
        | zero =>
          simp only [add_zero, polyDeriv_single_zero, polyDeriv_single_succ, map_zero,
            add_zero, polyBr_single, map_smul, LinearMap.smul_apply]
        | succ j' =>
          have hij : (i' + 1) + (j' + 1) = (i' + j' + 1) + 1 := by omega
          rw [hij, polyDeriv_single_succ, polyDeriv_single_succ, polyDeriv_single_succ,
            polyBr_single, polyBr_single, map_smul, LinearMap.smul_apply, map_smul]
          have h1 : i' + (j' + 1) = i' + j' + 1 := by omega
          have h2 : (i' + 1) + j' = i' + j' + 1 := by omega
          rw [h1, h2, ← Finsupp.single_add, ← add_smul]
          congr 2; push_cast; ring

private lemma polyBr_isDeg {M : Type} [AddCommGroup M] [Module ℚ M] (G : DGLA M)
    {k l : ℤ} {p q : ℕ →₀ M} (hp : ∀ n, G.IsDeg k (p n)) (hq : ∀ n, G.IsDeg l (q n)) :
    ∀ n, G.IsDeg (k + l) (polyBr G p q n) := by
  intro n
  have hmem : ∀ (s : Finset ℕ) (f : ℕ → M), (∀ i ∈ s, G.IsDeg (k + l) (f i)) →
      G.IsDeg (k + l) (∑ i ∈ s, f i) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using G.zero_mem (k + l)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact G.add_mem (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  simp only [polyBr, LinearMap.mk₂_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine hmem _ _ (fun i _ => hmem _ _ (fun j _ => ?_))
  simp only [Finsupp.single_apply]
  split_ifs
  · exact G.br_deg (hp i) (hq j)
  · exact G.zero_mem (k + l)

private lemma polyMap_sigma_deg {M : Type} [AddCommGroup M] [Module ℚ M] (G : DGLA M)
    {k : ℤ} {p : ℕ →₀ M} (hp : ∀ n, G.IsDeg k (p n)) :
    polyMap G.σ p = parSign k 1 • p := by
  ext n
  simp [polyMap_apply, G.σ_deg (hp n)]

private lemma polyBr_skew {M : Type} [AddCommGroup M] [Module ℚ M] (G : DGLA M)
    {k l : ℤ} {p q : ℕ →₀ M} (hp : ∀ n, G.IsDeg k (p n)) (hq : ∀ n, G.IsDeg l (q n)) :
    polyBr G q p = -(parSign k l • polyBr G p q) := by
  ext n
  simp only [polyBr, LinearMap.mk₂_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.neg_apply, Finsupp.smul_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp only [Finsupp.single_apply, add_comm j i]
  split_ifs with h
  · rw [G.br_skew (hp i) (hq j)]
  · simp

private lemma polyMap_d_polyBr {M : Type} [AddCommGroup M] [Module ℚ M] (G : DGLA M)
    {k : ℤ} {p q : ℕ →₀ M} (hp : ∀ n, G.IsDeg k (p n)) :
    polyMap G.d (polyBr G p q) =
      polyBr G (polyMap G.d p) q + parSign k 1 • polyBr G p (polyMap G.d q) := by
  ext n
  simp only [polyMap_apply, polyBr, LinearMap.mk₂_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.add_apply, Finsupp.smul_apply, map_sum, Finset.smul_sum]
  have hsub : (∑ i ∈ p.support, ∑ j ∈ q.support, G.d ((Finsupp.single (i + j) (G.br (p i) (q j))) n)) =
      (∑ i ∈ p.support, ∑ j ∈ q.support, (Finsupp.single (i + j) (G.br (G.d (p i)) (q j))) n) +
      (∑ i ∈ p.support, ∑ j ∈ q.support, parSign k 1 • (Finsupp.single (i + j) (G.br (p i) (G.d (q j)))) n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [Finsupp.single_apply]
    split_ifs
    · exact G.br_leibniz (hp i)
    · simp
  rw [hsub]
  congr 1
  · refine (Finset.sum_subset (Finsupp.support_mapRange (f := G.d) (hf := map_zero G.d) (g := p)) ?_).symm
    intro i _ hi
    simp only [Finsupp.mem_support_iff, not_not] at hi
    change ∑ j ∈ q.support, (Finsupp.single (i + j) (G.br (polyMap G.d p i) (q j))) n = 0
    have hi' : polyMap G.d p i = 0 := hi
    simp [hi']
  · apply Finset.sum_congr rfl; intro i _
    refine (Finset.sum_subset (Finsupp.support_mapRange (f := G.d) (hf := map_zero G.d) (g := q)) ?_).symm
    intro j _ hj
    simp only [Finsupp.mem_support_iff, not_not] at hj
    change parSign k 1 • (Finsupp.single (i + j) (G.br (p i) (polyMap G.d q j))) n = 0
    have hj' : polyMap G.d q j = 0 := hj
    simp [hj']

private lemma polyBr_jacobi {M : Type} [AddCommGroup M] [Module ℚ M] (G : DGLA M)
    {k l m : ℤ} {p q r : ℕ →₀ M}
    (hp : ∀ n, G.IsDeg k (p n)) (hq : ∀ n, G.IsDeg l (q n)) (hr : ∀ n, G.IsDeg m (r n)) :
    polyBr G p (polyBr G q r) =
      polyBr G (polyBr G p q) r + parSign k l • polyBr G q (polyBr G p r) := by
  ext n
  have hexp : ∀ (a b c : ℕ →₀ M),
      polyBr G a (polyBr G b c) n =
      ∑ i ∈ a.support, ∑ j ∈ b.support, ∑ t ∈ c.support,
        (Finsupp.single (i + (j + t)) (G.br (a i) (G.br (b j) (c t)))) n := by
    intro a b c
    have h1 : ∀ (i : ℕ) (x : M),
        polyBr G (Finsupp.single i x) (polyBr G b c) n =
        ∑ j ∈ b.support, ∑ t ∈ c.support,
          (Finsupp.single (i + (j + t)) (G.br x (G.br (b j) (c t)))) n := by
      intro i x
      have h2 : polyBr G (Finsupp.single i x) (polyBr G b c) =
          ∑ j ∈ b.support, ∑ t ∈ c.support,
            Finsupp.single (i + (j + t)) (G.br x (G.br (b j) (c t))) := by
        conv_lhs => rw [show polyBr G b c = ∑ j ∈ b.support, ∑ t ∈ c.support,
          Finsupp.single (j + t) (G.br (b j) (c t)) from rfl]
        simp_rw [map_sum, polyBr_single]
      rw [h2]; simp [Finsupp.finsetSum_apply]
    have hsumL : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ →₀ M) (v : ℕ →₀ M),
        polyBr G (∑ i ∈ s, f i) v = ∑ i ∈ s, polyBr G (f i) v := by
      intro ι s f v; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => rw [Finset.sum_insert hx, map_add, LinearMap.add_apply, ih, Finset.sum_insert hx]
    conv_lhs => rw [← Finsupp.sum_single a, Finsupp.sum]
    rw [hsumL, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl; intro i _; exact h1 i (a i)
  have hexpL : ∀ (a b c : ℕ →₀ M),
      polyBr G (polyBr G a b) c n =
      ∑ i ∈ a.support, ∑ j ∈ b.support, ∑ t ∈ c.support,
        (Finsupp.single ((i + j) + t) (G.br (G.br (a i) (b j)) (c t))) n := by
    intro a b c
    have hsumL : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ →₀ M) (v : ℕ →₀ M),
        polyBr G (∑ i ∈ s, f i) v = ∑ i ∈ s, polyBr G (f i) v := by
      intro ι s f v; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => rw [Finset.sum_insert hx, map_add, LinearMap.add_apply, ih, Finset.sum_insert hx]
    conv_lhs => rw [show polyBr G a b = ∑ i ∈ a.support, ∑ j ∈ b.support,
      Finsupp.single (i + j) (G.br (a i) (b j)) from rfl]
    rw [hsumL, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl; intro i _
    rw [hsumL, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl; intro j _
    conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    simp_rw [map_sum, polyBr_single, Finsupp.finsetSum_apply]
  simp only [Finsupp.add_apply, Finsupp.smul_apply]
  rw [hexp p q r, hexpL p q r, hexp q p r]
  rw [Finset.sum_comm (s := q.support) (t := p.support)]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro t _
  have hadd : i + (j + t) = (i + j) + t := (add_assoc i j t).symm
  have hadd2 : j + (i + t) = (i + j) + t := by omega
  simp only [hadd, hadd2, Finsupp.single_apply]
  split_ifs
  · exact G.br_jacobi (hp i) (hq j) (hr t)
  · simp

/-! #### Thom–Whitney Shifted DGLA on `TW1 A` and Dupont Contraction onto `Tot1 A` -/

private lemma TW1_ext {A : CosimplicialDGLA} {x y : TW1 A}
    (h0 : x.x0 = y.x0) (hα : x.α = y.α) (hβ : x.β = y.β) : x = y := by
  cases x; cases y; simp only [TW1.mk.injEq]; exact ⟨h0, hα, hβ⟩

private lemma polyEval1_nsmul {M : Type} [AddCommGroup M] (n : ℕ) (p : ℕ →₀ M) :
    polyEval1 (n • p) = n • polyEval1 p := by
  induction n with
  | zero => simp [polyEval1_zero]
  | succ k ih => rw [succ_nsmul, polyEval1_add, ih, succ_nsmul]

private lemma polyEval1_zsmul {M : Type} [AddCommGroup M] (z : ℤ) (p : ℕ →₀ M) :
    polyEval1 (z • p) = z • polyEval1 p := by
  cases z with
  | ofNat n => simpa using polyEval1_nsmul n p
  | negSucc n => simp [negSucc_zsmul, polyEval1_neg, polyEval1_nsmul]

private noncomputable abbrev tw1AddCommGroup (A : CosimplicialDGLA) : AddCommGroup (TW1 A) where
  zero := ⟨0, 0, 0, by simp [polyEval0_zero], by simp [polyEval1_zero]⟩
  add x y := ⟨x.x0 + y.x0, x.α + y.α, x.β + y.β,
    by rw [polyEval0_add, x.eval0_eq, y.eval0_eq, map_add],
    by rw [polyEval1_add, x.eval1_eq, y.eval1_eq, map_add]⟩
  neg x := ⟨-x.x0, -x.α, -x.β,
    by rw [polyEval0_neg, x.eval0_eq, map_neg],
    by rw [polyEval1_neg, x.eval1_eq, map_neg]⟩
  sub x y := ⟨x.x0 - y.x0, x.α - y.α, x.β - y.β,
    by rw [polyEval0_sub, x.eval0_eq, y.eval0_eq, map_sub],
    by rw [polyEval1_sub, x.eval1_eq, y.eval1_eq, map_sub]⟩
  add_assoc a b c := TW1_ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := TW1_ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := TW1_ext (add_zero _) (add_zero _) (add_zero _)
  nsmul n x := ⟨n • x.x0, n • x.α, n • x.β,
    by change (n • x.α) 0 = _; rw [Finsupp.smul_apply, ← polyEval0, x.eval0_eq, map_nsmul],
    by rw [polyEval1_nsmul, x.eval1_eq, map_nsmul]⟩
  nsmul_zero x := TW1_ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := TW1_ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul z x := ⟨z • x.x0, z • x.α, z • x.β,
    by change (z • x.α) 0 = _; rw [Finsupp.smul_apply, ← polyEval0, x.eval0_eq, map_zsmul],
    by rw [polyEval1_zsmul, x.eval1_eq, map_zsmul]⟩
  zsmul_zero' x := TW1_ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := TW1_ext (SubNegMonoid.zsmul_succ' n x.x0) (SubNegMonoid.zsmul_succ' n x.α) (SubNegMonoid.zsmul_succ' n x.β)
  zsmul_neg' n x := TW1_ext (SubNegMonoid.zsmul_neg' n x.x0) (SubNegMonoid.zsmul_neg' n x.α) (SubNegMonoid.zsmul_neg' n x.β)
  sub_eq_add_neg a b := TW1_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel a := TW1_ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := TW1_ext (add_comm _ _) (add_comm _ _) (add_comm _ _)

private noncomputable abbrev tw1Module (A : CosimplicialDGLA) : @Module ℚ (TW1 A) _ (tw1AddCommGroup A).toAddCommMonoid :=
  letI : AddCommGroup (TW1 A) := tw1AddCommGroup A
  { smul := fun c x => ⟨c • x.x0, c • x.α, c • x.β,
      by rw [polyEval0_smul, x.eval0_eq, map_smul],
      by rw [polyEval1_smul, x.eval1_eq, map_smul]⟩
    one_smul := fun x => TW1_ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
    mul_smul := fun r s x => TW1_ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
    smul_zero := fun r => TW1_ext (smul_zero _) (smul_zero _) (smul_zero _)
    smul_add := fun r x y => TW1_ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
    add_smul := fun r s x => TW1_ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
    zero_smul := fun x => TW1_ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) }

private lemma decalage_jacobi_aux {M : Type} [AddCommGroup M] [Module ℚ M]
    (br : M →ₗ[ℚ] M →ₗ[ℚ] M)
    {k l m : ℤ} {x y z : M}
    (hxz : br z x = -(parSign (k + 1) (m + 1) • br x z))
    (h_yz_x : br (br y z) x = -(parSign (k + 1) ((l + 1) + (m + 1)) • br x (br y z)))
    (h_zx_y : br (br z x) y = -(parSign (l + 1) ((m + 1) + (k + 1)) • br y (br z x)))
    (hjac : br x (br y z) = br (br x y) z + parSign (k + 1) (l + 1) • br y (br x z)) :
    parSign (l + 1) 1 • br (br x y) z +
      parSign k (l + m) • (parSign (m + 1) 1 • br (br y z) x) +
      parSign m (k + l) • (parSign (k + 1) 1 • br (br z x) y) = 0 := by
  rw [h_yz_x, h_zx_y, hxz, map_neg, map_smul]
  simp only [smul_neg, neg_neg, smul_smul]
  rw [hjac, smul_add, smul_smul, neg_add]
  have hsq : ∀ a b, parSign a b ^ 2 = 1 := fun a b => by rw [sq, parSign_mul_self]
  have hcube : ∀ a b, parSign a b ^ 3 = parSign a b := fun a b => by rw [pow_succ, hsq, one_mul]
  have hpar : parSign k (l + m) * (parSign (m + 1) 1 * parSign (k + 1) (l + 1 + (m + 1))) =
      parSign (l + 1) 1 := by
    simp only [parSign_add_left, parSign_add_right, parSign_one_one,
      parSign_comm 1 l, parSign_comm 1 m]
    ring_nf
    simp only [hsq]
    ring
  have hs2 : parSign m (k + l) *
      (parSign (k + 1) 1 * (parSign (l + 1) (m + 1 + (k + 1)) * parSign (k + 1) (m + 1))) =
      parSign (l + 1) 1 * parSign (k + 1) (l + 1) := by
    simp only [parSign_add_left, parSign_add_right, parSign_one_one,
      parSign_comm k m, parSign_comm l m, parSign_comm l k,
      parSign_comm 1 m, parSign_comm 1 k, parSign_comm 1 l]
    ring_nf
    simp only [hsq, hcube]
    ring
  rw [hpar, hs2]
  abel

private lemma tw1_beta_jacobi_aux {M : Type} [AddCommGroup M] [Module ℚ M] (G : DGLA M)
    {k l m : ℤ} {a b c : ℕ →₀ M}
    (ha : ∀ n, G.IsDeg (k + 1) (a n)) (hb : ∀ n, G.IsDeg (l + 1) (b n)) (hc : ∀ n, G.IsDeg m (c n)) :
    parSign (k + 1) 1 • polyBr G (polyBr G a b) c +
      parSign k (l + m) • (-(parSign (l + m + 1) 1 • polyBr G (polyBr G b c) a)) +
      parSign m (k + l) • (parSign (k + 1) 1 • polyBr G (polyBr G c a) b) = 0 := by
  have hbc_deg : ∀ n, G.IsDeg (l + 1 + m) (polyBr G b c n) := polyBr_isDeg G hb hc
  have hca_deg : ∀ n, G.IsDeg (m + (k + 1)) (polyBr G c a n) := polyBr_isDeg G hc ha
  have h1 : polyBr G (polyBr G b c) a = -(parSign (k + 1) (l + 1 + m) • polyBr G a (polyBr G b c)) :=
    polyBr_skew G ha hbc_deg
  have h2 : polyBr G (polyBr G c a) b = -(parSign (l + 1) (m + (k + 1)) • polyBr G b (polyBr G c a)) :=
    polyBr_skew G hb hca_deg
  have h3 : polyBr G c a = -(parSign (k + 1) m • polyBr G a c) := polyBr_skew G ha hc
  have hjac := polyBr_jacobi G ha hb hc
  rw [h1, h2, h3, map_neg, map_smul]
  simp only [smul_neg, neg_neg, smul_smul]
  rw [hjac, smul_add, smul_smul]
  have hsq : ∀ a b, parSign a b ^ 2 = 1 := fun a b => by rw [sq, parSign_mul_self]
  have hs1 : parSign k (l + m) * (parSign (l + m + 1) 1 * parSign (k + 1) (l + 1 + m)) =
      -parSign (k + 1) 1 := by
    simp only [parSign_add_left, parSign_add_right, parSign_one_one,
      parSign_comm 1 l, parSign_comm 1 m]
    ring_nf
    simp only [hsq]
    ring
  have hs2 : parSign m (k + l) * (parSign (k + 1) 1 * (parSign (l + 1) (m + (k + 1)) * parSign (k + 1) m)) =
      parSign (k + 1) 1 * parSign (k + 1) (l + 1) := by
    simp only [parSign_add_left, parSign_add_right, parSign_one_one,
      parSign_comm k m, parSign_comm l m, parSign_comm l k,
      parSign_comm 1 m, parSign_comm 1 k, parSign_comm 1 l]
    ring_nf
    simp only [hsq]
    ring
  rw [hs1, hs2, neg_smul, neg_mul, neg_smul]
  abel

private noncomputable def tw1ShiftedDGLA (A : CosimplicialDGLA) :
    @ShiftedDGLA (TW1 A) (tw1AddCommGroup A) (tw1Module A) :=
  let _ : AddCommGroup (TW1 A) := tw1AddCommGroup A
  let _ : Module ℚ (TW1 A) := tw1Module A
  { IsDeg := fun k x =>
      (A.dgla 0).IsDeg (k + 1) x.x0 ∧
      (∀ n, (A.dgla 1).IsDeg (k + 1) (x.α n)) ∧
      (∀ n, (A.dgla 1).IsDeg k (x.β n))
    zero_mem := fun k => ⟨(A.dgla 0).zero_mem _, fun _ => (A.dgla 1).zero_mem _, fun _ => (A.dgla 1).zero_mem _⟩
    add_mem := fun hx hy => ⟨(A.dgla 0).add_mem hx.1 hy.1, fun n => (A.dgla 1).add_mem (hx.2.1 n) (hy.2.1 n),
      fun n => (A.dgla 1).add_mem (hx.2.2 n) (hy.2.2 n)⟩
    neg_mem := fun hx => ⟨(A.dgla 0).neg_mem hx.1, fun n => (A.dgla 1).neg_mem (hx.2.1 n),
      fun n => (A.dgla 1).neg_mem (hx.2.2 n)⟩
    smul_mem := fun q hx => ⟨(A.dgla 0).smul_mem q hx.1, fun n => (A.dgla 1).smul_mem q (hx.2.1 n),
      fun n => (A.dgla 1).smul_mem q (hx.2.2 n)⟩
    d := {
      toFun := fun x => ⟨(A.dgla 0).d x.x0, polyMap (A.dgla 1).d x.α, polyDeriv x.α - polyMap (A.dgla 1).d x.β,
        by rw [polyEval0_polyMap, x.eval0_eq, A.coface_d],
        by rw [polyEval1_polyMap, x.eval1_eq, A.coface_d]⟩
      map_add' := fun x y => TW1_ext (map_add _ _ _) (map_add _ _ _) (by
        change polyDeriv (x.α + y.α) - polyMap (A.dgla 1).d (x.β + y.β) =
          (polyDeriv x.α - polyMap (A.dgla 1).d x.β) + (polyDeriv y.α - polyMap (A.dgla 1).d y.β)
        rw [map_add, map_add, sub_add_sub_comm])
      map_smul' := fun c x => TW1_ext (map_smul _ _ _) (map_smul _ _ _) (by
        change polyDeriv (c • x.α) - polyMap (A.dgla 1).d (c • x.β) =
          c • (polyDeriv x.α - polyMap (A.dgla 1).d x.β)
        rw [map_smul, map_smul, smul_sub]) }
    d_deg := fun {k x} hx => by
      refine ⟨(A.dgla 0).d_deg hx.1, fun n => (A.dgla 1).d_deg (hx.2.1 n), fun n => ?_⟩
      change (polyDeriv x.α - polyMap (A.dgla 1).d x.β) n |> (A.dgla 1).IsDeg (k + 1)
      rw [Finsupp.sub_apply, polyDeriv_apply, polyMap_apply, sub_eq_add_neg]
      exact (A.dgla 1).add_mem ((A.dgla 1).smul_mem _ (hx.2.1 (n + 1)))
        ((A.dgla 1).neg_mem ((A.dgla 1).d_deg (hx.2.2 n)))
    d_sq := fun x => TW1_ext ((A.dgla 0).d_sq x.x0)
      (by ext n; exact (A.dgla 1).d_sq (x.α n))
      (by
        change polyDeriv (polyMap (A.dgla 1).d x.α) - polyMap (A.dgla 1).d (polyDeriv x.α - polyMap (A.dgla 1).d x.β) = 0
        rw [map_sub, ← polyDeriv_polyMap]
        have hdd : polyMap (A.dgla 1).d (polyMap (A.dgla 1).d x.β) = 0 := by
          ext n; exact (A.dgla 1).d_sq (x.β n)
        rw [hdd, sub_zero, sub_self])
    b := LinearMap.mk₂ ℚ
      (fun x y => ⟨(A.dgla 0).br ((A.dgla 0).σ x.x0) y.x0,
        polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.α) y.α,
        polyBr (A.dgla 1) x.α y.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.β) y.α,
        by rw [polyEval0_polyBr, polyEval0_polyMap, x.eval0_eq, y.eval0_eq, A.coface_σ, A.coface_br],
        by rw [polyEval1_polyBr, polyEval1_polyMap, x.eval1_eq, y.eval1_eq, A.coface_σ, A.coface_br]⟩)
      (fun x₁ x₂ y => TW1_ext
        (by change (A.dgla 0).br ((A.dgla 0).σ (x₁.x0 + x₂.x0)) y.x0 =
              (A.dgla 0).br ((A.dgla 0).σ x₁.x0) y.x0 + (A.dgla 0).br ((A.dgla 0).σ x₂.x0) y.x0
            simp)
        (by change polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (x₁.α + x₂.α)) y.α =
              polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x₁.α) y.α + polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x₂.α) y.α
            simp)
        (by change polyBr (A.dgla 1) (x₁.α + x₂.α) y.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (x₁.β + x₂.β)) y.α =
              (polyBr (A.dgla 1) x₁.α y.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x₁.β) y.α) +
              (polyBr (A.dgla 1) x₂.α y.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x₂.β) y.α)
            simp [sub_add_sub_comm]))
      (fun c x y => TW1_ext
        (by change (A.dgla 0).br ((A.dgla 0).σ (c • x.x0)) y.x0 = c • _; simp)
        (by change polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (c • x.α)) y.α = c • _; simp)
        (by change polyBr (A.dgla 1) (c • x.α) y.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (c • x.β)) y.α =
              c • (polyBr (A.dgla 1) x.α y.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.β) y.α)
            simp [smul_sub]))
      (fun x y₁ y₂ => TW1_ext
        (by change (A.dgla 0).br ((A.dgla 0).σ x.x0) (y₁.x0 + y₂.x0) =
              (A.dgla 0).br ((A.dgla 0).σ x.x0) y₁.x0 + (A.dgla 0).br ((A.dgla 0).σ x.x0) y₂.x0
            simp)
        (by change polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.α) (y₁.α + y₂.α) =
              polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.α) y₁.α + polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.α) y₂.α
            simp)
        (by change polyBr (A.dgla 1) x.α (y₁.β + y₂.β) - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.β) (y₁.α + y₂.α) =
              (polyBr (A.dgla 1) x.α y₁.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.β) y₁.α) +
              (polyBr (A.dgla 1) x.α y₂.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.β) y₂.α)
            simp [sub_add_sub_comm]))
      (fun c x y => TW1_ext
        (by change (A.dgla 0).br ((A.dgla 0).σ x.x0) (c • y.x0) = c • _; simp)
        (by change polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.α) (c • y.α) = c • _; simp)
        (by change polyBr (A.dgla 1) x.α (c • y.β) - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.β) (c • y.α) =
              c • (polyBr (A.dgla 1) x.α y.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.β) y.α)
            simp [smul_sub]))
    b_deg := fun {k l x y} hx hy => by
      refine ⟨?_, ?_, ?_⟩
      · have hσ : (A.dgla 0).IsDeg (k + 1) ((A.dgla 0).σ x.x0) := by
          rw [(A.dgla 0).σ_deg hx.1]; exact (A.dgla 0).smul_mem _ hx.1
        have h := (A.dgla 0).br_deg hσ hy.1
        rwa [show (k + 1) + (l + 1) = (k + l + 1) + 1 by omega] at h
      · intro n
        have hσ : ∀ m, (A.dgla 1).IsDeg (k + 1) (polyMap (A.dgla 1).σ x.α m) := fun m => by
          rw [polyMap_apply, (A.dgla 1).σ_deg (hx.2.1 m)]; exact (A.dgla 1).smul_mem _ (hx.2.1 m)
        have h := polyBr_isDeg (A.dgla 1) hσ hy.2.1 n
        rwa [show (k + 1) + (l + 1) = (k + l + 1) + 1 by omega] at h
      · intro n
        simp only [sub_eq_add_neg]
        have h1 := polyBr_isDeg (A.dgla 1) hx.2.1 hy.2.2 n
        rw [show (k + 1) + l = k + l + 1 by omega] at h1
        have hσ : ∀ m, (A.dgla 1).IsDeg k (polyMap (A.dgla 1).σ x.β m) := fun m => by
          rw [polyMap_apply, (A.dgla 1).σ_deg (hx.2.2 m)]; exact (A.dgla 1).smul_mem _ (hx.2.2 m)
        have h2 := polyBr_isDeg (A.dgla 1) hσ hy.2.1 n
        rw [show k + (l + 1) = k + l + 1 by omega] at h2
        exact (A.dgla 1).add_mem h1 ((A.dgla 1).neg_mem h2)
    b_symm := fun {k l x y} hx hy => by
      have hsign0 : -(parSign (l + 1) 1 * parSign (k + 1) (l + 1)) = parSign k l * parSign (k + 1) 1 := by
        simp only [parSign_add_left, parSign_add_right, parSign_one_one]
        have h := parSign_mul_self l 1
        rw [parSign_comm 1 l]
        calc -(parSign l 1 * (-1) * (parSign k l * parSign l 1 * (parSign k 1 * (-1))))
            = -((parSign l 1 * parSign l 1) * ((-1) * (-1)) * (parSign k l * parSign k 1)) := by ring
          _ = parSign k l * (parSign k 1 * (-1)) := by rw [h]; ring
      apply TW1_ext
      · change (A.dgla 0).br ((A.dgla 0).σ y.x0) x.x0 = parSign k l • (A.dgla 0).br ((A.dgla 0).σ x.x0) y.x0
        rw [(A.dgla 0).σ_deg hy.1, (A.dgla 0).σ_deg hx.1, map_smul, LinearMap.smul_apply,
          map_smul, LinearMap.smul_apply, (A.dgla 0).br_skew hx.1 hy.1, smul_neg, ← neg_smul,
          smul_smul, smul_smul, neg_mul, hsign0]
      · change polyBr (A.dgla 1) (polyMap (A.dgla 1).σ y.α) x.α =
          parSign k l • polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.α) y.α
        rw [polyMap_sigma_deg (A.dgla 1) hy.2.1, polyMap_sigma_deg (A.dgla 1) hx.2.1,
          map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
          polyBr_skew (A.dgla 1) hx.2.1 hy.2.1, smul_neg, ← neg_smul, smul_smul, smul_smul, neg_mul, hsign0]
      · change polyBr (A.dgla 1) y.α x.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ y.β) x.α =
          parSign k l • (polyBr (A.dgla 1) x.α y.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.β) y.α)
        rw [polyMap_sigma_deg (A.dgla 1) hy.2.2, polyMap_sigma_deg (A.dgla 1) hx.2.2,
          map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
          polyBr_skew (A.dgla 1) hx.2.2 hy.2.1, polyBr_skew (A.dgla 1) hx.2.1 hy.2.2,
          smul_neg, sub_neg_eq_add, smul_sub, smul_smul, smul_smul]
        have hs1 : parSign l 1 * parSign (k + 1) l = parSign k l := by
          simp only [parSign_add_left, parSign_comm 1 l]
          have h := parSign_mul_self l 1
          calc parSign l 1 * (parSign k l * parSign l 1) = (parSign l 1 * parSign l 1) * parSign k l := by ring
            _ = parSign k l := by rw [h, one_mul]
        have hs2 : parSign k (l + 1) = parSign k l * parSign k 1 := parSign_add_right k l 1
        rw [hs1, hs2]
        abel
    b_leibniz := fun {k x y} hx => by
      have hdk : parSign (k + 2) 1 = -parSign (k + 1) 1 := by
        rw [show k + 2 = (k + 1) + 1 by omega, parSign_add_left, parSign_one_one]; ring
      have hkk : parSign k 1 * parSign (k + 1) 1 = -1 := by
        rw [parSign_add_left, parSign_one_one, ← mul_assoc, parSign_mul_self, one_mul]
      apply TW1_ext
      · change (A.dgla 0).d ((A.dgla 0).br ((A.dgla 0).σ x.x0) y.x0) +
          (A.dgla 0).br ((A.dgla 0).σ ((A.dgla 0).d x.x0)) y.x0 +
            parSign k 1 • (A.dgla 0).br ((A.dgla 0).σ x.x0) ((A.dgla 0).d y.x0) = 0
        rw [(A.dgla 0).σ_deg hx.1, (A.dgla 0).σ_deg ((A.dgla 0).d_deg hx.1)]
        simp only [map_smul, LinearMap.smul_apply]
        rw [(A.dgla 0).br_leibniz hx.1, smul_add, smul_smul, smul_smul,
          parSign_mul_self, one_smul, hkk, show (k + 1) + 1 = k + 2 by omega, hdk]
        simp only [neg_smul, one_smul]
        abel
      · change polyMap (A.dgla 1).d (polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.α) y.α) +
          polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (polyMap (A.dgla 1).d x.α)) y.α +
            parSign k 1 • polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.α) (polyMap (A.dgla 1).d y.α) = 0
        have hdx : ∀ n, (A.dgla 1).IsDeg (k + 2) (polyMap (A.dgla 1).d x.α n) := fun n => by
          have h := (A.dgla 1).d_deg (hx.2.1 n); rwa [show (k + 1) + 1 = k + 2 by omega] at h
        rw [polyMap_sigma_deg (A.dgla 1) hx.2.1, polyMap_sigma_deg (A.dgla 1) hdx]
        simp only [map_smul, LinearMap.smul_apply]
        rw [polyMap_d_polyBr (A.dgla 1) hx.2.1, smul_add, smul_smul, smul_smul,
          parSign_mul_self, one_smul, hkk, hdk]
        simp only [neg_smul, one_smul]
        abel
      · change (polyDeriv (polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.α) y.α) -
            polyMap (A.dgla 1).d (polyBr (A.dgla 1) x.α y.β - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.β) y.α)) +
          (polyBr (A.dgla 1) (polyMap (A.dgla 1).d x.α) y.β -
            polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (polyDeriv x.α - polyMap (A.dgla 1).d x.β)) y.α) +
          parSign k 1 • (polyBr (A.dgla 1) x.α (polyDeriv y.α - polyMap (A.dgla 1).d y.β) -
            polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.β) (polyMap (A.dgla 1).d y.α)) = 0
        have hdxβ : ∀ n, (A.dgla 1).IsDeg (k + 1) ((polyDeriv x.α - polyMap (A.dgla 1).d x.β) n) := fun n => by
          change (A.dgla 1).IsDeg (k + 1) (polyDeriv x.α n - polyMap (A.dgla 1).d x.β n)
          rw [sub_eq_add_neg, polyDeriv_apply, polyMap_apply]
          exact (A.dgla 1).add_mem ((A.dgla 1).smul_mem _ (hx.2.1 (n + 1)))
            ((A.dgla 1).neg_mem ((A.dgla 1).d_deg (hx.2.2 n)))
        rw [polyMap_sigma_deg (A.dgla 1) hx.2.1, polyMap_sigma_deg (A.dgla 1) hx.2.2,
          polyMap_sigma_deg (A.dgla 1) hdxβ]
        simp only [map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
          polyDeriv_polyBr, polyMap_d_polyBr (A.dgla 1) hx.2.1, polyMap_d_polyBr (A.dgla 1) hx.2.2,
          smul_add, smul_sub, smul_smul, parSign_mul_self, one_smul]
        have hk1 : parSign (k + 1) 1 = -parSign k 1 := by
          rw [parSign_add_left, parSign_one_one]; ring
        rw [hk1]
        simp only [neg_smul]
        abel
    b_jacobi := fun {k l m x y z} hx hy hz => by
      have hkl : ∀ (a b : ℤ), parSign (a + 1) 1 * parSign (a + b + 1 + 1) 1 = parSign (b + 1) 1 := by
        intro a b
        simp only [parSign_add_left, parSign_one_one]
        have ha := parSign_mul_self a 1
        calc parSign a 1 * (-1) * (parSign a 1 * parSign b 1 * (-1) * (-1))
            = (parSign a 1 * parSign a 1) * (parSign b 1 * (-1)) * ((-1) * (-1)) := by ring
          _ = parSign b 1 * (-1) := by rw [ha]; ring
      apply TW1_ext
      · change (A.dgla 0).br ((A.dgla 0).σ ((A.dgla 0).br ((A.dgla 0).σ x.x0) y.x0)) z.x0 +
          parSign k (l + m) • (A.dgla 0).br ((A.dgla 0).σ ((A.dgla 0).br ((A.dgla 0).σ y.x0) z.x0)) x.x0 +
          parSign m (k + l) • (A.dgla 0).br ((A.dgla 0).σ ((A.dgla 0).br ((A.dgla 0).σ z.x0) x.x0)) y.x0 = 0
        have hxy_d := (A.dgla 0).br_deg hx.1 hy.1
        have hyz_d := (A.dgla 0).br_deg hy.1 hz.1
        have hzx_d := (A.dgla 0).br_deg hz.1 hx.1
        rw [(A.dgla 0).σ_deg hx.1, (A.dgla 0).σ_deg hy.1, (A.dgla 0).σ_deg hz.1]
        simp only [map_smul, LinearMap.smul_apply]
        rw [(A.dgla 0).σ_deg hxy_d, (A.dgla 0).σ_deg hyz_d, (A.dgla 0).σ_deg hzx_d]
        simp only [map_smul, LinearMap.smul_apply,
          show (k + 1) + (l + 1) = k + l + 1 + 1 by omega,
          show (l + 1) + (m + 1) = l + m + 1 + 1 by omega,
          show (m + 1) + (k + 1) = m + k + 1 + 1 by omega]
        rw [smul_smul, hkl k l, smul_smul (parSign (l + 1) 1), hkl l m, smul_smul (parSign (m + 1) 1), hkl m k]
        exact decalage_jacobi_aux (A.dgla 0).br
          ((A.dgla 0).br_skew hx.1 hz.1)
          ((A.dgla 0).br_skew hx.1 hyz_d) ((A.dgla 0).br_skew hy.1 hzx_d)
          ((A.dgla 0).br_jacobi hx.1 hy.1 hz.1)
      · change polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.α) y.α)) z.α +
          parSign k (l + m) • polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (polyBr (A.dgla 1) (polyMap (A.dgla 1).σ y.α) z.α)) x.α +
          parSign m (k + l) • polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (polyBr (A.dgla 1) (polyMap (A.dgla 1).σ z.α) x.α)) y.α = 0
        have hxy_d := polyBr_isDeg (A.dgla 1) hx.2.1 hy.2.1
        have hyz_d := polyBr_isDeg (A.dgla 1) hy.2.1 hz.2.1
        have hzx_d := polyBr_isDeg (A.dgla 1) hz.2.1 hx.2.1
        rw [polyMap_sigma_deg (A.dgla 1) hx.2.1, polyMap_sigma_deg (A.dgla 1) hy.2.1, polyMap_sigma_deg (A.dgla 1) hz.2.1]
        simp only [map_smul, LinearMap.smul_apply]
        rw [polyMap_sigma_deg (A.dgla 1) hxy_d, polyMap_sigma_deg (A.dgla 1) hyz_d, polyMap_sigma_deg (A.dgla 1) hzx_d]
        simp only [map_smul, LinearMap.smul_apply,
          show (k + 1) + (l + 1) = k + l + 1 + 1 by omega,
          show (l + 1) + (m + 1) = l + m + 1 + 1 by omega,
          show (m + 1) + (k + 1) = m + k + 1 + 1 by omega]
        rw [smul_smul, hkl k l, smul_smul (parSign (l + 1) 1), hkl l m, smul_smul (parSign (m + 1) 1), hkl m k]
        exact decalage_jacobi_aux (polyBr (A.dgla 1))
          (polyBr_skew (A.dgla 1) hx.2.1 hz.2.1)
          (polyBr_skew (A.dgla 1) hx.2.1 hyz_d) (polyBr_skew (A.dgla 1) hy.2.1 hzx_d)
          (polyBr_jacobi (A.dgla 1) hx.2.1 hy.2.1 hz.2.1)
      · -- β-component: splits cleanly into z.β, x.β, y.β parts, each vanishing by tw1_beta_jacobi_aux!
        change (polyBr (A.dgla 1) (polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.α) y.α) z.β -
            polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (polyBr (A.dgla 1) x.α y.β -
              polyBr (A.dgla 1) (polyMap (A.dgla 1).σ x.β) y.α)) z.α) +
          parSign k (l + m) • (polyBr (A.dgla 1) (polyBr (A.dgla 1) (polyMap (A.dgla 1).σ y.α) z.α) x.β -
            polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (polyBr (A.dgla 1) y.α z.β -
              polyBr (A.dgla 1) (polyMap (A.dgla 1).σ y.β) z.α)) x.α) +
          parSign m (k + l) • (polyBr (A.dgla 1) (polyBr (A.dgla 1) (polyMap (A.dgla 1).σ z.α) x.α) y.β -
            polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (polyBr (A.dgla 1) z.α x.β -
              polyBr (A.dgla 1) (polyMap (A.dgla 1).σ z.β) x.α)) y.α) = 0
        have hxyb : ∀ n, (A.dgla 1).IsDeg (k + l + 1) (polyBr (A.dgla 1) x.α y.β n) := fun n => by
          have h := polyBr_isDeg (A.dgla 1) hx.2.1 hy.2.2 n; rwa [show k + 1 + l = k + l + 1 by omega] at h
        have hyzb : ∀ n, (A.dgla 1).IsDeg (l + m + 1) (polyBr (A.dgla 1) y.α z.β n) := fun n => by
          have h := polyBr_isDeg (A.dgla 1) hy.2.1 hz.2.2 n; rwa [show l + 1 + m = l + m + 1 by omega] at h
        have hzxb : ∀ n, (A.dgla 1).IsDeg (m + k + 1) (polyBr (A.dgla 1) z.α x.β n) := fun n => by
          have h := polyBr_isDeg (A.dgla 1) hz.2.1 hx.2.2 n; rwa [show m + 1 + k = m + k + 1 by omega] at h
        have hxb_y : ∀ n, (A.dgla 1).IsDeg (k + l + 1) (polyBr (A.dgla 1) x.β y.α n) := fun n => by
          have h := polyBr_isDeg (A.dgla 1) hx.2.2 hy.2.1 n; rwa [show k + (l + 1) = k + l + 1 by omega] at h
        have hyb_z : ∀ n, (A.dgla 1).IsDeg (l + m + 1) (polyBr (A.dgla 1) y.β z.α n) := fun n => by
          have h := polyBr_isDeg (A.dgla 1) hy.2.2 hz.2.1 n; rwa [show l + (m + 1) = l + m + 1 by omega] at h
        have hzb_x : ∀ n, (A.dgla 1).IsDeg (m + k + 1) (polyBr (A.dgla 1) z.β x.α n) := fun n => by
          have h := polyBr_isDeg (A.dgla 1) hz.2.2 hx.2.1 n; rwa [show m + (k + 1) = m + k + 1 by omega] at h
        have hmul : ∀ (a b : ℤ), parSign a 1 * parSign (a + b + 1) 1 = parSign (b + 1) 1 := by
          intro a b
          simp only [parSign_add_left, parSign_one_one]
          have ha := parSign_mul_self a 1
          calc parSign a 1 * (parSign a 1 * parSign b 1 * (-1))
              = (parSign a 1 * parSign a 1) * (parSign b 1 * (-1)) := by ring
            _ = parSign b 1 * (-1) := by rw [ha, one_mul]
        rw [polyMap_sigma_deg (A.dgla 1) hx.2.1, polyMap_sigma_deg (A.dgla 1) hy.2.1, polyMap_sigma_deg (A.dgla 1) hz.2.1,
          polyMap_sigma_deg (A.dgla 1) hx.2.2, polyMap_sigma_deg (A.dgla 1) hy.2.2, polyMap_sigma_deg (A.dgla 1) hz.2.2]
        simp only [map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply]
        rw [polyMap_sigma_deg (A.dgla 1) hxyb, polyMap_sigma_deg (A.dgla 1) hyzb, polyMap_sigma_deg (A.dgla 1) hzxb,
          polyMap_sigma_deg (A.dgla 1) hxb_y, polyMap_sigma_deg (A.dgla 1) hyb_z, polyMap_sigma_deg (A.dgla 1) hzb_x]
        simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_smul]
        rw [hmul k l, hmul l m, hmul m k]
        have hz_zero := tw1_beta_jacobi_aux (A.dgla 1) hx.2.1 hy.2.1 hz.2.2
        have hx_zero := congrArg (parSign k (l + m) • ·) (tw1_beta_jacobi_aux (A.dgla 1) hy.2.1 hz.2.1 hx.2.2)
        have hy_zero := congrArg (parSign m (k + l) • ·) (tw1_beta_jacobi_aux (A.dgla 1) hz.2.1 hx.2.1 hy.2.2)
        simp only [smul_add, smul_neg, smul_smul, smul_zero] at hx_zero hy_zero
        have hc1 : parSign k (l + m) * parSign l (m + k) = parSign m (k + l) := by
          simp only [parSign_add_right]
          rw [parSign_comm l m, parSign_comm l k, parSign_comm k m]
          have h := parSign_mul_self k l
          calc parSign k l * parSign m k * (parSign m l * parSign k l)
              = (parSign k l * parSign k l) * (parSign m k * parSign m l) := by ring
            _ = parSign m k * parSign m l := by rw [h, one_mul]
        have hc2 : parSign k (l + m) * parSign k (l + m) = 1 := parSign_mul_self _ _
        have hc3 : parSign m (k + l) * parSign m (k + l) = 1 := parSign_mul_self _ _
        have hc4 : parSign m (k + l) * parSign l (m + k) = parSign k (l + m) := by
          simp only [parSign_add_right]
          rw [parSign_comm l m, parSign_comm l k, parSign_comm m k]
          have h := parSign_mul_self m l
          calc parSign k m * parSign m l * (parSign m l * parSign k l)
              = (parSign m l * parSign m l) * (parSign k l * parSign k m) := by ring
            _ = parSign k l * parSign k m := by rw [h, one_mul]
        rw [← mul_assoc (parSign k (l + m)), hc1, ← mul_assoc (parSign k (l + m)), hc2, one_mul] at hx_zero
        rw [← mul_assoc (parSign m (k + l)), hc3, ← mul_assoc (parSign m (k + l)), hc4, one_mul] at hy_zero
        have htot : (parSign (k + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) x.α y.α) z.β +
            parSign k (l + m) • (-(parSign (l + m + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) y.α z.β) x.α)) +
            parSign m (k + l) • (parSign (k + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) z.β x.α) y.α)) +
          (parSign k (l + m) • (parSign (l + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) y.α z.α) x.β) +
            parSign m (k + l) • (-(parSign (m + k + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) z.α x.β) y.α)) +
            parSign (l + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) x.β y.α) z.α) +
          (parSign m (k + l) • (parSign (m + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) z.α x.α) y.β) +
            -(parSign (k + l + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) x.α y.β) z.α) +
            parSign k (l + m) • (parSign (m + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) y.β z.α) x.α)) = 0 := by
          rw [hz_zero, zero_add]
          have hx_z : parSign k (l + m) • (parSign (l + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) y.α z.α) x.β) +
              parSign m (k + l) • (-(parSign (m + k + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) z.α x.β) y.α)) +
              parSign (l + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) x.β y.α) z.α = 0 := by
            simpa [smul_smul, smul_neg] using hx_zero
          have hy_z : parSign m (k + l) • (parSign (m + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) z.α x.α) y.β) +
              -(parSign (k + l + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) x.α y.β) z.α) +
              parSign k (l + m) • (parSign (m + 1) 1 • polyBr (A.dgla 1) (polyBr (A.dgla 1) y.β z.α) x.α) = 0 := by
            simpa [smul_smul, smul_neg] using hy_zero
          rw [hx_z, hy_z, add_zero]
        rw [← htot]
        simp only [smul_neg, smul_smul]
        abel }

private noncomputable def dupontContraction (A : CosimplicialDGLA) :
    @Contraction (TW1 A) (Tot1 A) (tw1AddCommGroup A) (tw1Module A) _ _
      (tw1ShiftedDGLA A) (tot1Complex A) :=
  let _ : AddCommGroup (TW1 A) := tw1AddCommGroup A
  let _ : Module ℚ (TW1 A) := tw1Module A
  { i := {
      toFun := fun v => ⟨v.1,
        Finsupp.single 0 (A.coface 1 v.1) + Finsupp.single 1 (A.coface 0 v.1 - A.coface 1 v.1),
        Finsupp.single 0 v.2,
        by rw [polyEval0_add, polyEval0_single, polyEval0_single]; simp,
        by rw [polyEval1_add, polyEval1_single, polyEval1_single, add_sub_cancel]⟩
      map_add' := fun v w => TW1_ext rfl
        (by
          change Finsupp.single 0 (A.coface 1 (v.1 + w.1)) +
              Finsupp.single 1 (A.coface 0 (v.1 + w.1) - A.coface 1 (v.1 + w.1)) =
            (Finsupp.single 0 (A.coface 1 v.1) + Finsupp.single 1 (A.coface 0 v.1 - A.coface 1 v.1)) +
            (Finsupp.single 0 (A.coface 1 w.1) + Finsupp.single 1 (A.coface 0 w.1 - A.coface 1 w.1))
          rw [map_add, map_add, add_sub_add_comm, Finsupp.single_add, Finsupp.single_add]; abel)
        (by change Finsupp.single 0 (v.2 + w.2) = Finsupp.single 0 v.2 + Finsupp.single 0 w.2; exact Finsupp.single_add _ _ _)
      map_smul' := fun c v => TW1_ext rfl
        (by
          change Finsupp.single 0 (A.coface 1 (c • v.1)) +
              Finsupp.single 1 (A.coface 0 (c • v.1) - A.coface 1 (c • v.1)) =
            c • (Finsupp.single 0 (A.coface 1 v.1) + Finsupp.single 1 (A.coface 0 v.1 - A.coface 1 v.1))
          simp only [map_smul, ← smul_sub, smul_add, Finsupp.smul_single])
        (by change Finsupp.single 0 (c • v.2) = c • Finsupp.single 0 v.2; exact (Finsupp.smul_single c 0 v.2).symm) }
    p := {
      toFun := fun x => (x.x0, polyInt01 x.β)
      map_add' := fun x y => Prod.ext rfl (map_add polyInt01 x.β y.β)
      map_smul' := fun c x => Prod.ext rfl (map_smul polyInt01 c x.β) }
    h := {
      toFun := fun x => ⟨0, polyInteg x.β - Finsupp.single 1 (polyInt01 x.β), 0,
        by rw [polyEval0_sub, polyEval0, polyInteg_apply_zero, polyEval0_single]; simp,
        by rw [polyEval1_sub, polyEval1_single]; simp [polyInt01]⟩
      map_add' := fun x y => TW1_ext (by change (0 : A.G 0) = 0 + 0; simp)
        (by
          change polyInteg (x.β + y.β) - Finsupp.single 1 (polyInt01 (x.β + y.β)) =
            (polyInteg x.β - Finsupp.single 1 (polyInt01 x.β)) +
            (polyInteg y.β - Finsupp.single 1 (polyInt01 y.β))
          rw [map_add, map_add, Finsupp.single_add, sub_add_sub_comm])
        (by change (0 : ℕ →₀ A.G 1) = 0 + 0; simp)
      map_smul' := fun c x => TW1_ext (by change (0 : A.G 0) = c • 0; simp)
        (by
          change polyInteg (c • x.β) - Finsupp.single 1 (polyInt01 (c • x.β)) =
            c • (polyInteg x.β - Finsupp.single 1 (polyInt01 x.β))
          rw [map_smul, map_smul, ← Finsupp.smul_single, smul_sub])
        (by change (0 : ℕ →₀ A.G 1) = c • 0; simp) }
    i_deg := fun {k v} hv => by
      refine ⟨hv.1, fun n => ?_, fun n => ?_⟩
      · change (A.dgla 1).IsDeg (k + 1) (((Finsupp.single 0 (A.coface 1 v.1) +
            Finsupp.single 1 (A.coface 0 v.1 - A.coface 1 v.1)) : ℕ →₀ A.G 1) n)
        simp only [Finsupp.add_apply, Finsupp.single_apply, sub_eq_add_neg]
        have h0 := A.coface_deg 0 hv.1
        have h1 := A.coface_deg 1 hv.1
        split_ifs
        · exact (A.dgla 1).add_mem h1 ((A.dgla 1).add_mem h0 ((A.dgla 1).neg_mem h1))
        · exact (A.dgla 1).add_mem h1 ((A.dgla 1).zero_mem _)
        · exact (A.dgla 1).add_mem ((A.dgla 1).zero_mem _) ((A.dgla 1).add_mem h0 ((A.dgla 1).neg_mem h1))
        · exact (A.dgla 1).add_mem ((A.dgla 1).zero_mem _) ((A.dgla 1).zero_mem _)
      · change (A.dgla 1).IsDeg k ((Finsupp.single 0 v.2) n)
        simp only [Finsupp.single_apply]
        split_ifs
        · exact hv.2
        · exact (A.dgla 1).zero_mem k
    p_deg := fun {k x} hx => by
      refine ⟨hx.1, ?_⟩
      simp only [polyInt01, LinearMap.coe_mk, AddHom.coe_mk, polyEval1, Finsupp.sum]
      have hmem : ∀ (s : Finset ℕ) (f : ℕ → A.G 1), (∀ i ∈ s, (A.dgla 1).IsDeg k (f i)) →
          (A.dgla 1).IsDeg k (∑ i ∈ s, f i) := by
        intro s f hf
        classical
        induction s using Finset.induction_on with
        | empty => simpa using (A.dgla 1).zero_mem k
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (A.dgla 1).add_mem (hf a (Finset.mem_insert_self a s))
            (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      refine hmem _ _ (fun n _ => ?_)
      cases n with
      | zero => rw [polyInteg_apply_zero]; exact (A.dgla 1).zero_mem k
      | succ j => rw [polyInteg_apply_succ]; exact (A.dgla 1).smul_mem _ (hx.2.2 j)
    h_deg := fun {k x} hx => by
      refine ⟨(A.dgla 0).zero_mem _, fun n => ?_, fun _ => (A.dgla 1).zero_mem _⟩
      simp only [sub_eq_add_neg]
      have h1 : (A.dgla 1).IsDeg k (polyInteg x.β n) := by
        cases n with
        | zero => rw [polyInteg_apply_zero]; exact (A.dgla 1).zero_mem k
        | succ j => rw [polyInteg_apply_succ]; exact (A.dgla 1).smul_mem _ (hx.2.2 j)
      have h2 : (A.dgla 1).IsDeg k (polyInt01 x.β) := by
        simp only [polyInt01, LinearMap.coe_mk, AddHom.coe_mk, polyEval1, Finsupp.sum]
        have hmem : ∀ (s : Finset ℕ) (f : ℕ → A.G 1), (∀ i ∈ s, (A.dgla 1).IsDeg k (f i)) →
            (A.dgla 1).IsDeg k (∑ i ∈ s, f i) := by
          intro s f hf
          classical
          induction s using Finset.induction_on with
          | empty => simpa using (A.dgla 1).zero_mem k
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact (A.dgla 1).add_mem (hf a (Finset.mem_insert_self a s))
              (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
        refine hmem _ _ (fun j _ => ?_)
        cases j with
        | zero => rw [polyInteg_apply_zero]; exact (A.dgla 1).zero_mem k
        | succ m => rw [polyInteg_apply_succ]; exact (A.dgla 1).smul_mem _ (hx.2.2 m)
      have h3 : (A.dgla 1).IsDeg k ((Finsupp.single 1 (polyInt01 x.β)) n) := by
        simp only [Finsupp.single_apply]; split_ifs; exact h2; exact (A.dgla 1).zero_mem k
      have hsum := (A.dgla 1).add_mem h1 ((A.dgla 1).neg_mem h3)
      rwa [show k = (k - 1) + 1 by omega] at hsum
    i_chain := fun v => TW1_ext rfl
      (by
        change polyMap (A.dgla 1).d (Finsupp.single 0 (A.coface 1 v.1) +
            Finsupp.single 1 (A.coface 0 v.1 - A.coface 1 v.1)) =
          Finsupp.single 0 (A.coface 1 ((A.dgla 0).d v.1)) +
            Finsupp.single 1 (A.coface 0 ((A.dgla 0).d v.1) - A.coface 1 ((A.dgla 0).d v.1))
        rw [map_add, polyMap_single, polyMap_single, map_sub, A.coface_d, A.coface_d])
      (by
        change polyDeriv (Finsupp.single 0 (A.coface 1 v.1) +
            Finsupp.single 1 (A.coface 0 v.1 - A.coface 1 v.1)) -
            polyMap (A.dgla 1).d (Finsupp.single 0 v.2) =
          Finsupp.single 0 (A.coface 0 v.1 - A.coface 1 v.1 - (A.dgla 1).d v.2)
        have hd1 : polyDeriv (Finsupp.single 1 (A.coface 0 v.1 - A.coface 1 v.1)) =
            Finsupp.single 0 (A.coface 0 v.1 - A.coface 1 v.1) := by
          simpa using polyDeriv_single_succ 0 (A.coface 0 v.1 - A.coface 1 v.1)
        simp only [map_add, polyDeriv_single_zero, zero_add, hd1, polyMap_single, ← Finsupp.single_sub])
    p_chain := fun x => Prod.ext rfl (by
      change A.coface 0 x.x0 - A.coface 1 x.x0 - (A.dgla 1).d (polyInt01 x.β) =
        polyInt01 (polyDeriv x.α - polyMap (A.dgla 1).d x.β)
      rw [map_sub, polyInt01_polyDeriv, polyInt01_polyMap, x.eval0_eq, x.eval1_eq])
    homotopy := fun x => TW1_ext (by change (A.dgla 0).d 0 + 0 = x.x0 - x.x0; simp)
      (by
        change polyMap (A.dgla 1).d (polyInteg x.β - Finsupp.single 1 (polyInt01 x.β)) +
            (polyInteg (polyDeriv x.α - polyMap (A.dgla 1).d x.β) -
              Finsupp.single 1 (polyInt01 (polyDeriv x.α - polyMap (A.dgla 1).d x.β))) =
          x.α - (Finsupp.single 0 (A.coface 1 x.x0) +
            Finsupp.single 1 (A.coface 0 x.x0 - A.coface 1 x.x0))
        simp only [map_sub, polyMap_single, ← polyInteg_polyMap, ← polyInt01_polyMap,
          polyInteg_polyDeriv, polyInt01_polyDeriv, x.eval0_eq, x.eval1_eq, Finsupp.single_sub]
        abel)
      (by
        change polyDeriv (polyInteg x.β - Finsupp.single 1 (polyInt01 x.β)) -
            polyMap (A.dgla 1).d 0 + 0 = x.β - Finsupp.single 0 (polyInt01 x.β)
        simp [map_sub, polyDeriv_polyInteg, polyDeriv_single_succ]) }

private lemma dupont_p_i (A : CosimplicialDGLA) (v : Tot1 A) :
    let _ : AddCommGroup (TW1 A) := tw1AddCommGroup A
    let _ : Module ℚ (TW1 A) := tw1Module A
    (dupontContraction A).p ((dupontContraction A).i v) = v := by
  refine Prod.ext rfl ?_
  change polyInt01 (Finsupp.single 0 v.2) = v.2
  rw [polyInt01_single]
  norm_num

/-! #### Explicit Closed-Form `q_2` (1/2) and `q_3` (1/12) on `TW1 A` -/

private lemma unsh11_eq : Finset.univ.filter (IsUnshuffle 1 1) =
    {(1 : Equiv.Perm (Fin 2)), Equiv.swap 0 1} := by
  decide

private lemma unsh21_eq : Finset.univ.filter (IsUnshuffle 2 1) =
    {(1 : Equiv.Perm (Fin 3)), Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2} := by
  decide

private lemma dupont_mu2_x0_y1 (A : CosimplicialDGLA)
    (x0 : A.G 0) (y1 : A.G 1)
    (hx0 : (A.dgla 0).IsDeg 0 x0) (hy1 : (A.dgla 1).IsDeg 0 y1) :
    letI : AddCommGroup (TW1 A) := tw1AddCommGroup A
    letI : Module ℚ (TW1 A) := tw1Module A
    httMu (dupontContraction A) 2 ![-1, 0] ![(x0, 0), (0, y1)] =
      ⟨0, 0,
        Finsupp.single 0 ((A.dgla 1).br (A.coface 1 x0) y1) +
          Finsupp.single 1 ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1),
        by simp [polyEval0_zero], by simp [polyEval1_zero]⟩ := by
  let _ : AddCommGroup (TW1 A) := tw1AddCommGroup A
  let _ : Module ℚ (TW1 A) := tw1Module A
  let C := dupontContraction A
  let DL := tw1ShiftedDGLA A
  rw [httMu_succ_succ, Fin.sum_univ_one]
  dsimp only
  simp only [Fin.val_zero]
  rw [unsh11_eq, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  have hks1 : koszulSign ((![-1, 0] : Fin 2 → ℤ) ∘ Fin.cast rfl) (1 : Equiv.Perm (Fin 2)) = 1 :=
    koszulSign_one _
  have hks2 : koszulSign ((![-1, 0] : Fin 2 → ℤ) ∘ Fin.cast rfl) (Equiv.swap (0 : Fin 2) 1) = 1 := by
    rw [koszulSign_eq_prod_lt]
    have hlt : Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2) = {(0, 1)} := by decide
    rw [hlt, Finset.prod_singleton]
    simp [parSign_zero_left]
  rw [hks1, hks2, one_smul, one_smul]
  have hf1_eq : httF C 1 (fun a => (![-1, 0] ∘ Fin.cast rfl) ((1 : Equiv.Perm (Fin 2)) (Fin.castAdd 1 a)))
      (fun a => (![(x0, (0 : A.G 1)), ((0 : A.G 0), y1)] ∘ Fin.cast rfl) ((1 : Equiv.Perm (Fin 2)) (Fin.castAdd 1 a))) =
      C.i (x0, 0) := by rw [httF_one]; rfl
  have hf2_eq : httF C 1 (fun b => (![-1, 0] ∘ Fin.cast rfl) ((1 : Equiv.Perm (Fin 2)) (Fin.natAdd 1 b)))
      (fun b => (![(x0, (0 : A.G 1)), ((0 : A.G 0), y1)] ∘ Fin.cast rfl) ((1 : Equiv.Perm (Fin 2)) (Fin.natAdd 1 b))) =
      C.i (0, y1) := by rw [httF_one]; rfl
  have hf1_sw : httF C 1 (fun a => (![-1, 0] ∘ Fin.cast rfl) ((Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 1 a)))
      (fun a => (![(x0, (0 : A.G 1)), ((0 : A.G 0), y1)] ∘ Fin.cast rfl) ((Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 1 a))) =
      C.i (0, y1) := by rw [httF_one]; rfl
  have hf2_sw : httF C 1 (fun b => (![-1, 0] ∘ Fin.cast rfl) ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 1 b)))
      (fun b => (![(x0, (0 : A.G 1)), ((0 : A.G 0), y1)] ∘ Fin.cast rfl) ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 1 b))) =
      C.i (x0, 0) := by rw [httF_one]; rfl
  rw [hf1_eq, hf2_eq, hf1_sw, hf2_sw]
  have hx_deg : DL.IsDeg (-1) (C.i (x0, 0)) :=
    C.i_deg ⟨by simpa using hx0, (A.dgla 1).zero_mem _⟩
  have hy_deg : DL.IsDeg 0 (C.i (0, y1)) :=
    C.i_deg ⟨(A.dgla 0).zero_mem _, hy1⟩
  rw [DL.b_symm hx_deg hy_deg, parSign_zero_right, one_smul, ← two_smul ℚ, smul_smul]
  norm_num
  apply TW1_ext
  · change (A.dgla 0).br ((A.dgla 0).σ x0) 0 = 0; simp
  · change polyBr (A.dgla 1) (polyMap (A.dgla 1).σ _) (Finsupp.single 0 (A.coface 1 0) + Finsupp.single 1 (A.coface 0 0 - A.coface 1 0)) = 0
    simp
  · change polyBr (A.dgla 1) (Finsupp.single 0 (A.coface 1 x0) + Finsupp.single 1 (A.coface 0 x0 - A.coface 1 x0))
      (Finsupp.single 0 y1) - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (Finsupp.single 0 0)) _ =
      Finsupp.single 0 ((A.dgla 1).br (A.coface 1 x0) y1) +
        (Finsupp.single 1 ((A.dgla 1).br (A.coface 0 x0) y1) - Finsupp.single 1 ((A.dgla 1).br (A.coface 1 x0) y1))
    simp [polyBr_single, map_sub, Finsupp.single_sub]

private lemma dupont_q2_closed_form (A : CosimplicialDGLA)
    (x0 : A.G 0) (y1 : A.G 1)
    (hx0 : (A.dgla 0).IsDeg 0 x0) (hy1 : (A.dgla 1).IsDeg 0 y1) :
    letI : AddCommGroup (TW1 A) := tw1AddCommGroup A
    letI : Module ℚ (TW1 A) := tw1Module A
    httQ (dupontContraction A) 2 ![-1, 0] ![(x0, 0), (0, y1)] =
      (0, (1 / 2 : ℚ) • (A.dgla 1).br (A.coface 0 x0 + A.coface 1 x0) y1) := by
  let _ : AddCommGroup (TW1 A) := tw1AddCommGroup A
  let _ : Module ℚ (TW1 A) := tw1Module A
  change (dupontContraction A).p (httMu (dupontContraction A) 2 ![-1, 0] ![(x0, 0), (0, y1)]) = _
  rw [dupont_mu2_x0_y1 A x0 y1 hx0 hy1]
  ext
  · rfl
  · change polyInt01 (Finsupp.single 0 ((A.dgla 1).br (A.coface 1 x0) y1) +
      Finsupp.single 1 ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1)) =
      (1 / 2 : ℚ) • (A.dgla 1).br (A.coface 0 x0 + A.coface 1 x0) y1
    rw [map_add, polyInt01_single, polyInt01_single,
      map_sub, LinearMap.sub_apply, smul_sub, map_add, LinearMap.add_apply, smul_add]
    have h0 : ((0 + 1 : ℕ) : ℚ)⁻¹ = 1 := by norm_num
    have h1 : ((1 + 1 : ℕ) : ℚ)⁻¹ = (1 / 2 : ℚ) := by norm_num
    rw [h0, h1, one_smul]
    have hhalf : (A.dgla 1).br (A.coface 1 x0) y1 =
        (1 / 2 : ℚ) • (A.dgla 1).br (A.coface 1 x0) y1 + (1 / 2 : ℚ) • (A.dgla 1).br (A.coface 1 x0) y1 := by
      rw [← add_smul]; norm_num
    conv_lhs => arg 1; rw [hhalf]
    abel

private lemma dupont_f2_x0_y1 (A : CosimplicialDGLA)
    (x0 : A.G 0) (y1 : A.G 1)
    (hx0 : (A.dgla 0).IsDeg 0 x0) (hy1 : (A.dgla 1).IsDeg 0 y1) :
    letI : AddCommGroup (TW1 A) := tw1AddCommGroup A
    letI : Module ℚ (TW1 A) := tw1Module A
    httF (dupontContraction A) 2 ![-1, 0] ![(x0, 0), (0, y1)] =
      ⟨0,
        Finsupp.single 1 ((1 / 2 : ℚ) • (A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1) -
          Finsupp.single 2 ((1 / 2 : ℚ) • (A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1),
        0,
        by simp [polyEval0_sub, polyEval0_single],
        by simp [polyEval1_sub, polyEval1_single]⟩ := by
  let _ : AddCommGroup (TW1 A) := tw1AddCommGroup A
  let _ : Module ℚ (TW1 A) := tw1Module A
  rw [httF_succ_succ, dupont_mu2_x0_y1 A x0 y1 hx0 hy1]
  apply TW1_ext
  · change -(0 : A.G 0) = 0; simp
  · change -(polyInteg (Finsupp.single 0 ((A.dgla 1).br (A.coface 1 x0) y1) +
        Finsupp.single 1 ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1)) -
      Finsupp.single 1 (polyInt01 (Finsupp.single 0 ((A.dgla 1).br (A.coface 1 x0) y1) +
        Finsupp.single 1 ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1)))) = _
    simp only [map_add, polyInteg_single, polyInt01_single, Finsupp.single_add]
    norm_num
  · change -(0 : ℕ →₀ A.G 1) = 0; simp

private lemma dupont_f2_y1_z1 (A : CosimplicialDGLA)
    (y1 z1 : A.G 1) :
    letI : AddCommGroup (TW1 A) := tw1AddCommGroup A
    letI : Module ℚ (TW1 A) := tw1Module A
    httF (dupontContraction A) 2 ![0, 0] ![(0, y1), (0, z1)] = 0 := by
  let _ : AddCommGroup (TW1 A) := tw1AddCommGroup A
  let _ : Module ℚ (TW1 A) := tw1Module A
  let C := dupontContraction A
  rw [httF_succ_succ, httMu_succ_succ, Fin.sum_univ_one]
  dsimp only
  simp only [Fin.val_zero]
  rw [unsh11_eq, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  have hb0 : ∀ (u v : A.G 1), (tw1ShiftedDGLA A).b (C.i (0, u)) (C.i (0, v)) = 0 := fun u v =>
    TW1_ext
      (by change (A.dgla 0).br ((A.dgla 0).σ 0) 0 = 0; simp)
      (by change polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (Finsupp.single 0 (A.coface 1 0) + Finsupp.single 1 (A.coface 0 0 - A.coface 1 0))) _ = 0; simp)
      (by change polyBr (A.dgla 1) (Finsupp.single 0 (A.coface 1 0) + Finsupp.single 1 (A.coface 0 0 - A.coface 1 0)) _ -
            polyBr (A.dgla 1) (polyMap (A.dgla 1).σ (Finsupp.single 0 u)) (Finsupp.single 0 (A.coface 1 0) + Finsupp.single 1 (A.coface 0 0 - A.coface 1 0)) = 0; simp)
  have ht1 : (tw1ShiftedDGLA A).b
      (httF C 1 (fun a => (![0, 0] ∘ Fin.cast rfl) ((1 : Equiv.Perm (Fin 2)) (Fin.castAdd 1 a)))
        (fun a => (![((0 : A.G 0), y1), ((0 : A.G 0), z1)] ∘ Fin.cast rfl) ((1 : Equiv.Perm (Fin 2)) (Fin.castAdd 1 a))))
      (httF C 1 (fun b => (![0, 0] ∘ Fin.cast rfl) ((1 : Equiv.Perm (Fin 2)) (Fin.natAdd 1 b)))
        (fun b => (![((0 : A.G 0), y1), ((0 : A.G 0), z1)] ∘ Fin.cast rfl) ((1 : Equiv.Perm (Fin 2)) (Fin.natAdd 1 b)))) = 0 := by
    rw [httF_one, httF_one]; exact hb0 y1 z1
  have ht2 : (tw1ShiftedDGLA A).b
      (httF C 1 (fun a => (![0, 0] ∘ Fin.cast rfl) ((Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 1 a)))
        (fun a => (![((0 : A.G 0), y1), ((0 : A.G 0), z1)] ∘ Fin.cast rfl) ((Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 1 a))))
      (httF C 1 (fun b => (![0, 0] ∘ Fin.cast rfl) ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 1 b)))
        (fun b => (![((0 : A.G 0), y1), ((0 : A.G 0), z1)] ∘ Fin.cast rfl) ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 1 b)))) = 0 := by
    rw [httF_one, httF_one]; exact hb0 z1 y1
  rw [ht1, ht2, smul_zero, smul_zero, add_zero, smul_zero, map_zero, neg_zero]

private lemma dupont_q3_closed_form (A : CosimplicialDGLA)
    (x0 : A.G 0) (y1 z1 : A.G 1)
    (hx0 : (A.dgla 0).IsDeg 0 x0) (hy1 : (A.dgla 1).IsDeg 0 y1) (hz1 : (A.dgla 1).IsDeg 0 z1) :
    letI : AddCommGroup (TW1 A) := tw1AddCommGroup A
    letI : Module ℚ (TW1 A) := tw1Module A
    httQ (dupontContraction A) 3 ![-1, 0, 0] ![(x0, 0), (0, y1), (0, z1)] =
      (0, (1 / 12 : ℚ) •
        ((A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1) z1 +
         (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) z1) y1)) := by
  let _ : AddCommGroup (TW1 A) := tw1AddCommGroup A
  let _ : Module ℚ (TW1 A) := tw1Module A
  let C := dupontContraction A
  let DL := tw1ShiftedDGLA A
  let DV := tot1Complex A
  let ds3 : Fin 3 → ℤ := ![-1, 0, 0]
  let x3 : Fin 3 → Tot1 A := ![(x0, 0), (0, y1), (0, z1)]
  have hx3 : ∀ a : Fin 3, DV.IsDeg (ds3 a) (x3 a) := fun a => by
    fin_cases a
    · exact ⟨by simpa [ds3, x3] using hx0, (A.dgla 1).zero_mem _⟩
    · exact ⟨(A.dgla 0).zero_mem _, hy1⟩
    · exact ⟨(A.dgla 0).zero_mem _, hz1⟩
  have hks_one : ∀ (τ : Equiv.Perm (Fin 3)), koszulSign ds3 τ = 1 := by
    intro τ
    rw [koszulSign_eq_prod_lt]
    apply Finset.prod_eq_one
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    split_ifs
    · have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hp (τ.injective h)
      have h0 : ds3 (τ p.1) = 0 ∨ ds3 (τ p.2) = 0 := by
        rcases Fin.eq_zero_or_eq_succ (τ p.1) with h1 | ⟨i, h1⟩
        · right
          rcases Fin.eq_zero_or_eq_succ (τ p.2) with h2 | ⟨j, h2⟩
          · exact absurd (h1.trans h2.symm) hne
          · rw [h2]; fin_cases j <;> rfl
        · left; rw [h1]; fin_cases i <;> rfl
      rcases h0 with h0 | h0
      · rw [h0, parSign_zero_left]
      · rw [h0, parSign_zero_right]
    · rfl
  have hsum_symm : ∀ (a b : TW1 A) (da db : ℤ),
      DL.IsDeg da a → DL.IsDeg db b → (da = 0 ∨ db = 0) → DL.b b a = DL.b a b := by
    intro a b da db ha hb h0
    rw [DL.b_symm ha hb]
    rcases h0 with rfl | rfl
    · rw [parSign_zero_left, one_smul]
    · rw [parSign_zero_right, one_smul]
  have hterm_calc : ∀ (u v : A.G 1), (A.dgla 1).IsDeg 0 u → (A.dgla 1).IsDeg 0 v →
      DL.b (httF C 2 ![-1, 0] ![(x0, 0), (0, u)]) (C.i (0, v)) =
        ⟨0, 0,
          Finsupp.single 1 ((1 / 2 : ℚ) • (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) u) v) -
            Finsupp.single 2 ((1 / 2 : ℚ) • (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) u) v),
          by simp [polyEval0_zero], by simp [polyEval1_zero]⟩ := by
    intro u v hu _hv
    rw [dupont_f2_x0_y1 A x0 u hx0 hu]
    apply TW1_ext
    · change (A.dgla 0).br ((A.dgla 0).σ 0) 0 = 0; simp
    · change polyBr (A.dgla 1) _ (Finsupp.single 0 (A.coface 1 0) + Finsupp.single 1 (A.coface 0 0 - A.coface 1 0)) = 0; simp
    · change polyBr (A.dgla 1)
          (Finsupp.single 1 ((1 / 2 : ℚ) • (A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) u) -
           Finsupp.single 2 ((1 / 2 : ℚ) • (A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) u))
          (Finsupp.single 0 v) - polyBr (A.dgla 1) (polyMap (A.dgla 1).σ 0) _ = _
      simp [map_sub, polyBr_single]
  change C.p (httMu C 3 ds3 x3) = _
  rw [httMu_succ_succ, Fin.sum_univ_two]
  dsimp only
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub]
  have h12_eq_21 :
      (∑ τ ∈ Finset.univ.filter (IsUnshuffle 1 2),
        koszulSign (ds3 ∘ Fin.cast rfl) τ •
          DL.b
            (httF C 1 (fun a => (ds3 ∘ Fin.cast rfl) (τ (Fin.castAdd 2 a)))
                      (fun a => (x3 ∘ Fin.cast rfl) (τ (Fin.castAdd 2 a))))
            (httF C 2 (fun b => (ds3 ∘ Fin.cast rfl) (τ (Fin.natAdd 1 b)))
                      (fun b => (x3 ∘ Fin.cast rfl) (τ (Fin.natAdd 1 b))))) =
      (∑ τ ∈ Finset.univ.filter (IsUnshuffle 2 1),
        koszulSign (ds3 ∘ Fin.cast rfl) τ •
          DL.b
            (httF C 2 (fun a => (ds3 ∘ Fin.cast rfl) (τ (Fin.castAdd 1 a)))
                      (fun a => (x3 ∘ Fin.cast rfl) (τ (Fin.castAdd 1 a))))
            (httF C 1 (fun b => (ds3 ∘ Fin.cast rfl) (τ (Fin.natAdd 2 b)))
                      (fun b => (x3 ∘ Fin.cast rfl) (τ (Fin.natAdd 2 b))))) := by
    refine Finset.sum_bij (fun τ _ => permCast (by omega : 1 + 2 = 2 + 1) (τ * swapPerm 1 2)) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact (unsh_swap_eq_iff (r := 1) (s := 2) (r2 := 2) (s2 := 1) rfl rfl τ).mp hτ
    · intro τ₁ _ τ₂ _ h
      have h1 : τ₁ * swapPerm 1 2 = τ₂ * swapPerm 1 2 := by
        ext i; have := congrArg (fun p => (p (Fin.cast (by omega) i)).val) h; simpa [permCast] using this
      exact mul_right_cancel h1
    · intro τ' hτ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
      let τ := permCast (by omega : 2 + 1 = 1 + 2) τ' * (swapPerm 1 2)⁻¹
      have hback : permCast (by omega : 1 + 2 = 2 + 1) (τ * swapPerm 1 2) = τ' := by ext i; simp [τ, permCast]
      exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (unsh_swap_eq_iff (r := 1) (s := 2) (r2 := 2) (s2 := 1) rfl rfl τ).mpr (by rw [hback]; exact hτ')⟩, hback⟩
    · intro τ _
      simp only [Fin.cast_refl, Function.comp_id]
      rw [hks_one, hks_one, one_smul, one_smul]
      have hfa := (pillar1a_all DL DV C 1
        (fun a => ds3 (τ (Fin.castAdd 2 a)))
        (fun a => x3 (τ (Fin.castAdd 2 a)))
        (fun a => hx3 _)).2.1
      have hfb := (pillar1a_all DL DV C 2
        (fun b => ds3 (τ (Fin.natAdd 1 b)))
        (fun b => x3 (τ (Fin.natAdd 1 b)))
        (fun b => hx3 _)).2.1
      have hswap_a : httF C 1 (fun b => ds3 ((permCast (by omega : 1 + 2 = 2 + 1) (τ * swapPerm 1 2)) (Fin.natAdd 2 b)))
          (fun b => x3 ((permCast (by omega : 1 + 2 = 2 + 1) (τ * swapPerm 1 2)) (Fin.natAdd 2 b))) =
          httF C 1 (fun a => ds3 (τ (Fin.castAdd 2 a)))
            (fun a => x3 (τ (Fin.castAdd 2 a))) := by
        apply congrArg₂ (httF C 1)
        · funext b; fin_cases b; simp only [permCast, Equiv.permCongr_apply, Equiv.Perm.mul_apply, finCongr_symm, finCongr_apply]
          apply congrArg (fun i => ds3 (τ i)); decide
        · funext b; fin_cases b; simp only [permCast, Equiv.permCongr_apply, Equiv.Perm.mul_apply, finCongr_symm, finCongr_apply]
          apply congrArg (fun i => x3 (τ i)); decide
      have hswap_b : httF C 2 (fun a => ds3 ((permCast (by omega : 1 + 2 = 2 + 1) (τ * swapPerm 1 2)) (Fin.castAdd 1 a)))
          (fun a => x3 ((permCast (by omega : 1 + 2 = 2 + 1) (τ * swapPerm 1 2)) (Fin.castAdd 1 a))) =
          httF C 2 (fun b => ds3 (τ (Fin.natAdd 1 b)))
            (fun b => x3 (τ (Fin.natAdd 1 b))) := by
        apply congrArg₂ (httF C 2)
        · funext a; fin_cases a <;> (simp only [permCast, Equiv.permCongr_apply, Equiv.Perm.mul_apply, finCongr_symm, finCongr_apply]; apply congrArg (fun i => ds3 (τ i)); decide)
        · funext a; fin_cases a <;> (simp only [permCast, Equiv.permCongr_apply, Equiv.Perm.mul_apply, finCongr_symm, finCongr_apply]; apply congrArg (fun i => x3 (τ i)); decide)
      rw [hswap_a, hswap_b]
      have hzero : (∑ a : Fin 1, ds3 (τ (Fin.castAdd 2 a))) = 0 ∨
          (∑ b : Fin 2, ds3 (τ (Fin.natAdd 1 b))) = 0 := by
        rcases Fin.eq_zero_or_eq_succ (τ 0) with h0 | ⟨i, h0⟩
        · right
          have h1 : τ 1 ≠ 0 := fun h => by have := τ.injective (h.trans h0.symm); exact absurd this (by decide)
          have h2 : τ 2 ≠ 0 := fun h => by have := τ.injective (h.trans h0.symm); exact absurd this (by decide)
          obtain ⟨j1, hj1⟩ := Fin.eq_succ_of_ne_zero h1
          obtain ⟨j2, hj2⟩ := Fin.eq_succ_of_ne_zero h2
          rw [Fin.sum_univ_two]
          change ds3 (τ 1) + ds3 (τ 2) = 0
          rw [hj1, hj2]; fin_cases j1 <;> fin_cases j2 <;> rfl
        · left
          rw [Fin.sum_univ_one]
          change ds3 (τ 0) = 0
          rw [h0]; fin_cases i <;> rfl
      exact (hsum_symm _ _ _ _ hfa hfb hzero).symm
  rw [h12_eq_21, ← two_smul ℚ, smul_smul]
  norm_num
  rw [unsh21_eq]
  have hne1 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
  have hne2 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
  have hne3 : (Equiv.swap (1 : Fin 3) 2) ≠ Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
  rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
  rw [hks_one, hks_one, hks_one, one_smul, one_smul, one_smul]
  have ht1 : DL.b
      (httF C 2 (fun a => ds3 ((1 : Equiv.Perm (Fin 3)) (Fin.castAdd 1 a)))
                (fun a => x3 ((1 : Equiv.Perm (Fin 3)) (Fin.castAdd 1 a))))
      (httF C 1 (fun b => ds3 ((1 : Equiv.Perm (Fin 3)) (Fin.natAdd 2 b)))
                (fun b => x3 ((1 : Equiv.Perm (Fin 3)) (Fin.natAdd 2 b)))) =
      DL.b (httF C 2 ![-1, 0] ![(x0, 0), (0, y1)]) (C.i (0, z1)) := by
    apply congrArg₂ (fun u v => DL.b u v)
    · apply congrArg₂ (httF C 2) <;> (funext a; fin_cases a <;> rfl)
    · rw [httF_one]; rfl
  have ht2 : DL.b
      (httF C 2 (fun a => ds3 ((Equiv.swap (1 : Fin 3) 2) (Fin.castAdd 1 a)))
                (fun a => x3 ((Equiv.swap (1 : Fin 3) 2) (Fin.castAdd 1 a))))
      (httF C 1 (fun b => ds3 ((Equiv.swap (1 : Fin 3) 2) (Fin.natAdd 2 b)))
                (fun b => x3 ((Equiv.swap (1 : Fin 3) 2) (Fin.natAdd 2 b)))) =
      DL.b (httF C 2 ![-1, 0] ![(x0, 0), (0, z1)]) (C.i (0, y1)) := by
    apply congrArg₂ (fun u v => DL.b u v)
    · apply congrArg₂ (httF C 2) <;> (funext a; fin_cases a <;> rfl)
    · rw [httF_one]; rfl
  have ht3 : DL.b
      (httF C 2 (fun a => ds3 ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) (Fin.castAdd 1 a)))
                (fun a => x3 ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) (Fin.castAdd 1 a))))
      (httF C 1 (fun b => ds3 ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) (Fin.natAdd 2 b)))
                (fun b => x3 ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) (Fin.natAdd 2 b)))) = 0 := by
    have hf : httF C 2 (fun a => ds3 ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) (Fin.castAdd 1 a)))
        (fun a => x3 ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) (Fin.castAdd 1 a))) =
        httF C 2 ![0, 0] ![(0, y1), (0, z1)] := by
      apply congrArg₂ (httF C 2) <;> (funext a; fin_cases a <;> rfl)
    rw [hf, dupont_f2_y1_z1 A y1 z1, map_zero, LinearMap.zero_apply]
  rw [ht1, ht2, ht3, map_zero, add_zero, hterm_calc y1 z1 hy1 hz1, hterm_calc z1 y1 hz1 hy1]
  apply Prod.ext
  · change (0 : A.G 0) + 0 = 0; simp
  · change polyInt01 (Finsupp.single 1 ((1 / 2 : ℚ) • (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1) z1) -
        Finsupp.single 2 ((1 / 2 : ℚ) • (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1) z1)) +
      polyInt01 (Finsupp.single 1 ((1 / 2 : ℚ) • (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) z1) y1) -
        Finsupp.single 2 ((1 / 2 : ℚ) • (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) z1) y1)) =
      (1 / 12 : ℚ) • ((A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0) y1) z1 -
          (A.dgla 1).br ((A.dgla 1).br (A.coface 1 x0) y1) z1) +
        (1 / 12 : ℚ) • ((A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0) z1) y1 -
          (A.dgla 1).br ((A.dgla 1).br (A.coface 1 x0) z1) y1)
    simp only [map_sub, LinearMap.sub_apply, polyInt01_single, smul_smul, ← sub_smul]
    norm_num

/-! ### Part 5: Concrete Čech Cosimplicial `sl_2(ℚ)` Realization with `q_3 ≠ 0` (Pillar 3) -/

private structure SL2 where
  h : ℚ
  e : ℚ
  f : ℚ

private lemma SL2_ext {x y : SL2} (hh : x.h = y.h) (he : x.e = y.e) (hf : x.f = y.f) : x = y := by
  cases x; cases y; simp only [SL2.mk.injEq]; exact ⟨hh, he, hf⟩

private instance : AddCommGroup SL2 where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.h + y.h, x.e + y.e, x.f + y.f⟩
  neg x := ⟨-x.h, -x.e, -x.f⟩
  sub x y := ⟨x.h - y.h, x.e - y.e, x.f - y.f⟩
  add_assoc _ _ _ := SL2_ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := SL2_ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := SL2_ext (add_zero _) (add_zero _) (add_zero _)
  nsmul n x := ⟨n • x.h, n • x.e, n • x.f⟩
  nsmul_zero _ := SL2_ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := SL2_ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul z x := ⟨z • x.h, z • x.e, z • x.f⟩
  zsmul_zero' _ := SL2_ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := SL2_ext (SubNegMonoid.zsmul_succ' n x.h) (SubNegMonoid.zsmul_succ' n x.e) (SubNegMonoid.zsmul_succ' n x.f)
  zsmul_neg' n x := SL2_ext (SubNegMonoid.zsmul_neg' n x.h) (SubNegMonoid.zsmul_neg' n x.e) (SubNegMonoid.zsmul_neg' n x.f)
  sub_eq_add_neg _ _ := SL2_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := SL2_ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := SL2_ext (add_comm _ _) (add_comm _ _) (add_comm _ _)

private instance : Module ℚ SL2 where
  smul q x := ⟨q * x.h, q * x.e, q * x.f⟩
  one_smul _ := SL2_ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := SL2_ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := SL2_ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := SL2_ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := SL2_ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := SL2_ext (zero_mul _) (zero_mul _) (zero_mul _)

private def sl2Br : SL2 →ₗ[ℚ] SL2 →ₗ[ℚ] SL2 :=
  LinearMap.mk₂ ℚ
    (fun x y => ⟨x.e * y.f - x.f * y.e, 2 * (x.h * y.e - x.e * y.h), -2 * (x.h * y.f - x.f * y.h)⟩)
    (fun x₁ x₂ y => SL2_ext
      (by change (x₁.e + x₂.e) * y.f - (x₁.f + x₂.f) * y.e = (x₁.e * y.f - x₁.f * y.e) + (x₂.e * y.f - x₂.f * y.e); ring)
      (by change 2 * ((x₁.h + x₂.h) * y.e - (x₁.e + x₂.e) * y.h) = 2 * (x₁.h * y.e - x₁.e * y.h) + 2 * (x₂.h * y.e - x₂.e * y.h); ring)
      (by change -2 * ((x₁.h + x₂.h) * y.f - (x₁.f + x₂.f) * y.h) = -2 * (x₁.h * y.f - x₁.f * y.h) + -2 * (x₂.h * y.f - x₂.f * y.h); ring))
    (fun c x y => SL2_ext
      (by change (c * x.e) * y.f - (c * x.f) * y.e = c * (x.e * y.f - x.f * y.e); ring)
      (by change 2 * ((c * x.h) * y.e - (c * x.e) * y.h) = c * (2 * (x.h * y.e - x.e * y.h)); ring)
      (by change -2 * ((c * x.h) * y.f - (c * x.f) * y.h) = c * (-2 * (x.h * y.f - x.f * y.h)); ring))
    (fun x y₁ y₂ => SL2_ext
      (by change x.e * (y₁.f + y₂.f) - x.f * (y₁.e + y₂.e) = (x.e * y₁.f - x.f * y₁.e) + (x.e * y₂.f - x.f * y₂.e); ring)
      (by change 2 * (x.h * (y₁.e + y₂.e) - x.e * (y₁.h + y₂.h)) = 2 * (x.h * y₁.e - x.e * y₁.h) + 2 * (x.h * y₂.e - x.e * y₂.h); ring)
      (by change -2 * (x.h * (y₁.f + y₂.f) - x.f * (y₁.h + y₂.h)) = -2 * (x.h * y₁.f - x.f * y₁.h) + -2 * (x.h * y₂.f - x.f * y₂.h); ring))
    (fun c x y => SL2_ext
      (by change x.e * (c * y.f) - x.f * (c * y.e) = c * (x.e * y.f - x.f * y.e); ring)
      (by change 2 * (x.h * (c * y.e) - x.e * (c * y.h)) = c * (2 * (x.h * y.e - x.e * y.h)); ring)
      (by change -2 * (x.h * (c * y.f) - x.f * (c * y.h)) = c * (-2 * (x.h * y.f - x.f * y.h)); ring))

private def cechLevelDGLA (n : ℕ) : DGLA ((Fin (n + 1) → Bool) → SL2) where
  IsDeg d x := d = 0 ∨ x = 0
  zero_mem _ := Or.inr rfl
  add_mem := fun {k x y} hx hy => by
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (add_zero 0)
  neg_mem := fun {k x} hx => by
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr neg_zero
  smul_mem := fun q hx => by
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (smul_zero q)
  d := 0
  d_deg := fun _ => Or.inr rfl
  d_sq := fun _ => rfl
  br := LinearMap.mk₂ ℚ
    (fun x y u => sl2Br (x u) (y u))
    (fun x₁ x₂ y => by funext u; exact congrArg (fun f => f (y u)) (map_add sl2Br (x₁ u) (x₂ u)))
    (fun c x y => by ext u; simp)
    (fun x y₁ y₂ => by ext u; simp)
    (fun c x y => by ext u; simp)
  br_deg := fun {k l x y} hx hy => by
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by ext u; simp)
    · exact Or.inr (by ext u; simp)
  br_skew := fun {k l x y} hx hy => by
    have hskew : ∀ a b : SL2, sl2Br b a = -sl2Br a b := fun a b => SL2_ext
      (by change b.e * a.f - b.f * a.e = -(a.e * b.f - a.f * b.e); ring)
      (by change 2 * (b.h * a.e - b.e * a.h) = -(2 * (a.h * b.e - a.e * b.h)); ring)
      (by change -2 * (b.h * a.f - b.f * a.h) = -(-2 * (a.h * b.f - a.f * b.h)); ring)
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · rw [parSign_zero_left, one_smul]
        funext u; exact hskew (x u) (y u)
      · funext u; change sl2Br 0 (x u) = -(parSign 0 l • sl2Br (x u) 0); simp
    · funext u; change sl2Br (y u) 0 = -(parSign k l • sl2Br 0 (y u)); simp
  br_leibniz := fun _ => by funext u; simp
  br_jacobi := fun {k l m x y z} hx hy hz => by
    have hjac : ∀ a b c : SL2, sl2Br a (sl2Br b c) = sl2Br (sl2Br a b) c + sl2Br b (sl2Br a c) :=
      fun a b c => SL2_ext
        (by
          change a.e * (-2 * (b.h * c.f - b.f * c.h)) - a.f * (2 * (b.h * c.e - b.e * c.h)) =
            (2 * (a.h * b.e - a.e * b.h) * c.f - (-2 * (a.h * b.f - a.f * b.h)) * c.e) +
            (b.e * (-2 * (a.h * c.f - a.f * c.h)) - b.f * (2 * (a.h * c.e - a.e * c.h)))
          ring)
        (by
          change 2 * (a.h * (2 * (b.h * c.e - b.e * c.h)) - a.e * (b.e * c.f - b.f * c.e)) =
            2 * ((a.e * b.f - a.f * b.e) * c.e - 2 * (a.h * b.e - a.e * b.h) * c.h) +
            2 * (b.h * (2 * (a.h * c.e - a.e * c.h)) - b.e * (a.e * c.f - a.f * c.e))
          ring)
        (by
          change -2 * (a.h * (-2 * (b.h * c.f - b.f * c.h)) - a.f * (b.e * c.f - b.f * c.e)) =
            -2 * ((a.e * b.f - a.f * b.e) * c.f - (-2 * (a.h * b.f - a.f * b.h)) * c.h) +
            -2 * (b.h * (-2 * (a.h * c.f - a.f * c.h)) - b.f * (a.e * c.f - a.f * c.e))
          ring)
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · rw [parSign_zero_left, one_smul]
        funext u; exact hjac (x u) (y u) (z u)
      · funext u; change sl2Br (x u) (sl2Br 0 (z u)) = sl2Br (sl2Br (x u) 0) (z u) + parSign 0 l • sl2Br 0 (sl2Br (x u) (z u)); simp
    · funext u; change sl2Br 0 (sl2Br (y u) (z u)) = sl2Br (sl2Br 0 (y u)) (z u) + parSign k l • sl2Br (y u) (sl2Br 0 (z u)); simp
  σ := LinearMap.id
  σ_deg := fun {k x} hx => by
    rcases hx with rfl | rfl
    · rw [parSign_zero_left, one_smul]; rfl
    · simp

private def simpCofaceVal (i k : ℕ) : ℕ :=
  if k < i then k else k + 1

private def simpCodegVal (j k : ℕ) : ℕ :=
  if k ≤ j then k else k - 1

private def simpCoface {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) : Fin (n + 2) :=
  ⟨simpCofaceVal i.val k.val, by unfold simpCofaceVal; split_ifs <;> omega⟩

private def simpCodeg {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  ⟨simpCodegVal j.val k.val, by
    have hj := j.isLt; have hk := k.isLt
    unfold simpCodegVal; split_ifs <;> omega⟩

private lemma simpCoface_coface_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
    (k : Fin (n + 1)) :
    simpCoface j (simpCoface i k) =
      simpCoface ⟨i.val, by omega⟩ (simpCoface ⟨j.val - 1, by omega⟩ k) := by
  apply Fin.ext; dsimp only [simpCoface, simpCofaceVal]; split_ifs <;> omega

private lemma simpCodeg_codeg_le {n : ℕ} (i j : Fin (n + 1)) (hij : i.val ≤ j.val)
    (k : Fin (n + 3)) :
    simpCodeg i (simpCodeg ⟨j.val + 1, by omega⟩ k) =
      simpCodeg j (simpCodeg ⟨i.val, by omega⟩ k) := by
  apply Fin.ext; dsimp only [simpCodeg, simpCodegVal]; split_ifs <;> omega

private lemma simpCodeg_coface_lt {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : i.val < j.val)
    (k : Fin (n + 2)) :
    simpCodeg j (simpCoface i k) =
      simpCoface ⟨i.val, by omega⟩ (simpCodeg ⟨j.val - 1, by omega⟩ k) := by
  apply Fin.ext; dsimp only [simpCoface, simpCodeg, simpCofaceVal, simpCodegVal]; split_ifs <;> omega

private lemma simpCodeg_coface_eq {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 1)) :
    simpCodeg j (simpCoface ⟨j.val, by omega⟩ k) = k := by
  apply Fin.ext; dsimp only [simpCoface, simpCodeg, simpCofaceVal, simpCodegVal]; split_ifs <;> omega

private lemma simpCodeg_coface_succ {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 1)) :
    simpCodeg j (simpCoface ⟨j.val + 1, by omega⟩ k) = k := by
  apply Fin.ext; dsimp only [simpCoface, simpCodeg, simpCofaceVal, simpCodegVal]; split_ifs <;> omega

private lemma simpCodeg_coface_gt {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : j.val + 1 < i.val)
    (k : Fin (n + 2)) :
    simpCodeg j (simpCoface i k) =
      simpCoface ⟨i.val - 1, by omega⟩ (simpCodeg ⟨j.val, by omega⟩ k) := by
  apply Fin.ext; dsimp only [simpCoface, simpCodeg, simpCofaceVal, simpCodegVal]; split_ifs <;> omega

private def cechCosimplicialDGLA : CosimplicialDGLA where
  G n := (Fin (n + 1) → Bool) → SL2
  instAdd _ := inferInstance
  instMod _ := inferInstance
  dgla := cechLevelDGLA
  coface i := {
    toFun := fun f u => f (u ∘ simpCoface i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  codeg j := {
    toFun := fun f u => f (u ∘ simpCodeg j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  coface_deg := fun {_} _ {_ _} hx => by
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  coface_d := fun _ _ => rfl
  coface_br := fun _ _ _ => rfl
  coface_σ := fun _ _ => rfl
  codeg_deg := fun {_} _ {_ _} hx => by
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  codeg_d := fun _ _ => rfl
  codeg_br := fun _ _ _ => rfl
  coface_coface := fun i j hij x => by
    funext u; apply congrArg x; funext k; exact congrArg u (simpCoface_coface_lt i j hij k)
  codeg_codeg := fun i j hij x => by
    funext u; apply congrArg x; funext k; exact congrArg u (simpCodeg_codeg_le i j hij k)
  codeg_coface_lt := fun i j hij x => by
    funext u; apply congrArg x; funext k; exact congrArg u (simpCodeg_coface_lt i j hij k)
  codeg_coface_eq := fun j x => by
    funext u; apply congrArg x; funext k; exact congrArg u (simpCodeg_coface_eq j k)
  codeg_coface_succ := fun j x => by
    funext u; apply congrArg x; funext k; exact congrArg u (simpCodeg_coface_succ j k)
  codeg_coface_gt := fun i j hij x => by
    funext u; apply congrArg x; funext k; exact congrArg u (simpCodeg_coface_gt i j hij k)

theorem OMA.solution : type_of% @OMA.S_mo_129573.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Pillar 1: General L_∞[1] Homotopy Transfer Theorem
    intro L V _ _ _ _ DL DV C
    refine ⟨?_, ?_, ?_⟩
    · intro k ds x hx
      have h := pillar1a_all DL DV C k ds x hx
      exact ⟨h.2.1, h.2.2.1, fun τ => ⟨(h.2.2.2 τ).2.1, (h.2.2.2 τ).2.2⟩⟩
    · intro n hn ds x hx
      exact (pillar1bc DL DV C n hn ds x hx).1
    · intro n hn ds x hx
      exact (pillar1bc DL DV C n hn ds x hx).2
  · -- Pillar 2: Cosimplicial DG Lie algebras, Thom–Whitney totalization & explicit q_2, q_3
    intro A
    refine ⟨cosimpDiff_sq A, cosimpDiff_isNormalized A, ?_⟩
    refine ⟨tw1AddCommGroup A, tw1Module A, tw1ShiftedDGLA A, dupontContraction A,
      dupont_p_i A, dupont_q2_closed_form A, dupont_q3_closed_form A⟩
  · -- Pillar 3: Non-vacuous concrete realization with strictly non-zero ternary bracket q_3
    let A := cechCosimplicialDGLA
    let x0 : A.G 0 := fun u => if u 0 then ⟨1, 0, 0⟩ else 0
    let y1 : A.G 1 := fun _ => ⟨0, 1, 0⟩
    let z1 : A.G 1 := fun _ => ⟨0, 0, 1⟩
    refine ⟨A, tw1AddCommGroup A, tw1Module A, tw1ShiftedDGLA A, dupontContraction A,
      x0, y1, z1, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
    rw [dupont_q3_closed_form A x0 y1 z1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
    intro hzero
    have h2 : (((1 / 12 : ℚ) •
        ((A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1) z1 +
         (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) z1) y1))
        (![false, true] : Fin 2 → Bool)).h = (0 : ℚ) := by
      have := congrArg (fun v : Tot1 A => (v.2 ![false, true]).h) hzero
      exact this
    have hval : (((1 / 12 : ℚ) •
        ((A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1) z1 +
         (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) z1) y1))
        (![false, true] : Fin 2 → Bool)).h = (1 / 3 : ℚ) := by
      have hd0 : (A.coface 0 x0 (![false, true] : Fin 2 → Bool)) = ⟨1, 0, 0⟩ := rfl
      have hd1 : (A.coface 1 x0 (![false, true] : Fin 2 → Bool)) = ⟨0, 0, 0⟩ := rfl
      have hdiff : ((A.coface 0 x0 - A.coface 1 x0) (![false, true] : Fin 2 → Bool)) = ⟨1, 0, 0⟩ := by
        change A.coface 0 x0 ![false, true] - A.coface 1 x0 ![false, true] = ⟨1, 0, 0⟩
        rw [hd0, hd1]; exact SL2_ext (by change (1 : ℚ) - 0 = 1; norm_num) (by change (0 : ℚ) - 0 = 0; norm_num) (by change (0 : ℚ) - 0 = 0; norm_num)
      have hbr1 : sl2Br (sl2Br ⟨1, 0, 0⟩ ⟨0, 1, 0⟩) ⟨0, 0, 1⟩ = ⟨2, 0, 0⟩ :=
        SL2_ext (by change (2 * (1 * 1 - 0 * 0)) * 1 - (-2 * (1 * 0 - 0 * 0)) * 0 = 2; norm_num)
          (by change 2 * ((0 * 0 - 0 * 1) * 0 - (2 * (1 * 1 - 0 * 0)) * 0) = 0; norm_num)
          (by change -2 * ((0 * 0 - 0 * 1) * 1 - (-2 * (1 * 0 - 0 * 0)) * 0) = 0; norm_num)
      have hbr2 : sl2Br (sl2Br ⟨1, 0, 0⟩ ⟨0, 0, 1⟩) ⟨0, 1, 0⟩ = ⟨2, 0, 0⟩ :=
        SL2_ext (by change (2 * (1 * 0 - 0 * 0)) * 0 - (-2 * (1 * 1 - 0 * 0)) * 1 = 2; norm_num)
          (by change 2 * ((0 * 1 - 0 * 0) * 1 - (2 * (1 * 0 - 0 * 0)) * 0) = 0; norm_num)
          (by change -2 * ((0 * 1 - 0 * 0) * 0 - (-2 * (1 * 1 - 0 * 0)) * 0) = 0; norm_num)
      change (1 / 12 : ℚ) * (sl2Br (sl2Br ((A.coface 0 x0 - A.coface 1 x0) ![false, true]) ⟨0, 1, 0⟩) ⟨0, 0, 1⟩ +
        sl2Br (sl2Br ((A.coface 0 x0 - A.coface 1 x0) ![false, true]) ⟨0, 0, 1⟩) ⟨0, 1, 0⟩).h = 1 / 3
      rw [hdiff, hbr1, hbr2]
      change (1 / 12 : ℚ) * (2 + 2) = 1 / 3
      norm_num
    rw [hval] at h2
    norm_num at h2
