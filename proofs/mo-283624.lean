import OMAStatements.S_mo_283624
import Mathlib.Algebra.Polynomial.Roots

/-!
# Proof of MathOverflow 283624

We prove all three parts of `OMA.S_mo_283624.main`:
1. **Center-action vanishing (`part1_center_vanishing`)**: Using the simplicial prism
   operator `prism z j x` on the homogeneous bar complex, we establish the contracting
   homotopy identity `barDiff (h f) + h' (barDiff f) = (λ - 1) • f` for any central
   element `z ∈ Z(G)` acting by scalar `λ ≠ 1`, yielding `VanishingCohomology ρ q` in
   every degree `q ≥ 0`.
2. **Tautological direct sum `V = (k^n)^⊕m` (`part2_taut_vanishing`)**: For any infinite
   field `k` (any characteristic) and any degree `d > 0`, the polynomial `X^d - 1` has
   finitely many roots, so there exists `t ∈ kˣ` with `t^d ≠ 1`. The central scalar matrix
   `scalarGL n t` acts on `Γ(V)_d` by `t^d ≠ 1`, so Part 1 yields vanishing in all degrees
   `q ≥ 0`, independently of the characteristic.
3. **Characteristic-`2` higher cohomology (`part3_char2_nonvanishing`)**: Over any field
   `k` of characteristic `2` with `∃ t, t ≠ 0 ∧ t ≠ 1`, `scalarGL 2 t` acts trivially on
   `frobTwistRep k`, while the explicit homogeneous `1`-cocycle induced by
   `c(g) = det(g)⁻¹ (g₀₀ g₀₁, g₁₀ g₁₁)` is not a coboundary (tested on the two elementary
   unipotent matrices and `diag(t, 1)`).
-/

namespace OMA.P_mo_283624

open scoped BigOperators
open Matrix OMA.S_mo_283624

/-! ### Part 1: Simplicial prism homotopy and center-action vanishing -/

/-- The `j`-th simplicial prism map `(Fin (q + 1) → G) → (Fin (q + 2) → G)` multiplying
entries past index `j` on the right by `z`. -/
private def prism {G : Type*} [Group G] {q : ℕ} (z : G) (j : Fin (q + 1))
    (x : Fin (q + 1) → G) : Fin (q + 2) → G :=
  fun a =>
    if h : (a : ℕ) ≤ (j : ℕ) then
      x ⟨a, Nat.lt_of_le_of_lt h j.isLt⟩
    else
      x ⟨a - 1, by omega⟩ * z

/-- The `j`-th intermediate twisted simplex `twist z j x`, multiplying entries `a ≥ j`
on the right by `z`. -/
private def twist {G : Type*} [Group G] {q : ℕ} (z : G) (j : ℕ)
    (x : Fin (q + 1) → G) : Fin (q + 1) → G :=
  fun a => if (a : ℕ) < j then x a else x a * z

private lemma prism_mul_left {G : Type*} [Group G] {q : ℕ} (z g : G) (j : Fin (q + 1))
    (x : Fin (q + 1) → G) :
    prism z j (fun i => g * x i) = fun a => g * prism z j x a := by
  funext a
  unfold prism
  split_ifs
  · rfl
  · exact mul_assoc _ _ _

private lemma prism_comp_succAbove_lt {G : Type*} [Group G] {q : ℕ} (z : G)
    (i : Fin (q + 2)) (j : Fin (q + 1)) (hij : (i : ℕ) ≤ (j : ℕ)) (x : Fin (q + 2) → G) :
    prism z j.succ x ∘ Fin.succAbove i.castSucc = prism z j (x ∘ Fin.succAbove i) := by
  funext a
  dsimp only [Function.comp_apply, prism, Fin.succAbove]
  by_cases ha : (a : ℕ) ≤ (j : ℕ)
  · rw [dif_pos ha]
    by_cases hai : (a : ℕ) < (i : ℕ)
    · have h1 : a.castSucc < i.castSucc := hai
      have h2 : (a.castSucc : ℕ) ≤ (j.succ : ℕ) := by simp only [Fin.val_castSucc, Fin.val_succ]; omega
      have h3 : (⟨(a : ℕ), Nat.lt_of_le_of_lt ha j.isLt⟩ : Fin (q + 1)).castSucc < i := hai
      rw [if_pos h1, dif_pos h2, if_pos h3]
      rfl
    · have h1 : ¬ a.castSucc < i.castSucc := hai
      have h2 : (a.succ : ℕ) ≤ (j.succ : ℕ) := by simp only [Fin.val_succ]; omega
      have h3 : ¬ (⟨(a : ℕ), Nat.lt_of_le_of_lt ha j.isLt⟩ : Fin (q + 1)).castSucc < i := hai
      rw [if_neg h1, dif_pos h2, if_neg h3]
      rfl
  · rw [dif_neg ha]
    have h1 : ¬ a.castSucc < i.castSucc := by
      simp only [Fin.lt_def, Fin.val_castSucc]; omega
    have h2 : ¬ (a.succ : ℕ) ≤ (j.succ : ℕ) := by
      simp only [Fin.val_succ]; omega
    have h3 : ¬ (⟨(a : ℕ) - 1, by omega⟩ : Fin (q + 1)).castSucc < i := by
      simp only [Fin.lt_def, Fin.val_castSucc]; omega
    rw [if_neg h1, dif_neg h2, if_neg h3]
    congr 2
    ext
    simp only [Fin.val_succ]
    omega

private lemma prism_comp_succAbove_gt {G : Type*} [Group G] {q : ℕ} (z : G)
    (i : Fin (q + 2)) (j : Fin (q + 1)) (hji : (j : ℕ) < (i : ℕ)) (x : Fin (q + 2) → G) :
    prism z j.castSucc x ∘ Fin.succAbove i.succ = prism z j (x ∘ Fin.succAbove i) := by
  funext a
  dsimp only [Function.comp_apply, prism, Fin.succAbove]
  by_cases ha : (a : ℕ) ≤ (j : ℕ)
  · rw [dif_pos ha]
    have h1 : a.castSucc < i.succ := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
    have h2 : (a.castSucc : ℕ) ≤ (j.castSucc : ℕ) := ha
    have h3 : (⟨(a : ℕ), Nat.lt_of_le_of_lt ha j.isLt⟩ : Fin (q + 1)).castSucc < i := by
      simp only [Fin.lt_def, Fin.val_castSucc]; omega
    rw [if_pos h1, dif_pos h2, if_pos h3]
    rfl
  · rw [dif_neg ha]
    by_cases hai : (a : ℕ) < (i : ℕ) + 1
    · have h1 : a.castSucc < i.succ := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; exact hai
      have h2 : ¬ (a.castSucc : ℕ) ≤ (j.castSucc : ℕ) := ha
      have h3 : (⟨(a : ℕ) - 1, by omega⟩ : Fin (q + 1)).castSucc < i := by
        simp only [Fin.lt_def, Fin.val_castSucc]; omega
      rw [if_pos h1, dif_neg h2, if_pos h3]
      rfl
    · have h1 : ¬ a.castSucc < i.succ := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; exact hai
      have h2 : ¬ (a.succ : ℕ) ≤ (j.castSucc : ℕ) := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      have h3 : ¬ (⟨(a : ℕ) - 1, by omega⟩ : Fin (q + 1)).castSucc < i := by
        simp only [Fin.lt_def, Fin.val_castSucc]; omega
      rw [if_neg h1, dif_neg h2, if_neg h3]
      congr 2
      ext
      simp only [Fin.val_succ]
      omega

private lemma prism_comp_succAbove_eq {G : Type*} [Group G] {q : ℕ} (z : G)
    (j : Fin (q + 2)) (x : Fin (q + 2) → G) :
    prism z j x ∘ Fin.succAbove j.castSucc = twist z (j : ℕ) x := by
  funext a
  dsimp only [Function.comp_apply, prism, twist, Fin.succAbove]
  by_cases ha : (a : ℕ) < (j : ℕ)
  · have h1 : a.castSucc < j.castSucc := ha
    have h2 : (a.castSucc : ℕ) ≤ (j : ℕ) := by simp only [Fin.val_castSucc]; omega
    rw [if_pos h1, dif_pos h2, if_pos ha]
    rfl
  · have h1 : ¬ a.castSucc < j.castSucc := ha
    have h2 : ¬ (a.succ : ℕ) ≤ (j : ℕ) := by simp only [Fin.val_succ]; omega
    rw [if_neg h1, dif_neg h2, if_neg ha]
    rfl

private lemma prism_comp_succAbove_succ {G : Type*} [Group G] {q : ℕ} (z : G)
    (j : Fin (q + 2)) (x : Fin (q + 2) → G) :
    prism z j x ∘ Fin.succAbove j.succ = twist z ((j : ℕ) + 1) x := by
  funext a
  dsimp only [Function.comp_apply, prism, twist, Fin.succAbove]
  by_cases ha : (a : ℕ) < (j : ℕ) + 1
  · have h1 : a.castSucc < j.succ := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; exact ha
    have h2 : (a.castSucc : ℕ) ≤ (j : ℕ) := by simp only [Fin.val_castSucc]; omega
    rw [if_pos h1, dif_pos h2, if_pos ha]
    rfl
  · have h1 : ¬ a.castSucc < j.succ := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; exact ha
    have h2 : ¬ (a.succ : ℕ) ≤ (j : ℕ) := by simp only [Fin.val_succ]; omega
    rw [if_neg h1, dif_neg h2, if_neg ha]
    rfl

private lemma prism_homotopy_id {G : Type*} [Group G] {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M] [Module k M]
    (ρ : G →* (M →ₗ[k] M)) (z : G) (lam : k)
    (hz : ∀ g : G, z * g = g * z) (hρz : ∀ m : M, ρ z m = lam • m)
    {r : ℕ} (f : (Fin (r + 2) → G) → M) (hf : IsEquivariantCochain ρ f)
    (x : Fin (r + 2) → G) :
    barDiff (k := k) (fun y : Fin (r + 1) → G =>
        ∑ j : Fin (r + 1), ((-1 : k) ^ (j : ℕ)) • f (prism z j y)) x +
      ∑ j : Fin (r + 2), ((-1 : k) ^ (j : ℕ)) • barDiff (k := k) f (prism z j x) =
      (lam - 1) • f x := by
  let T₁ : Fin (r + 2) × Fin (r + 1) → M :=
    fun p => ((-1 : k) ^ ((p.1 : ℕ) + (p.2 : ℕ))) • f (prism z p.2 (x ∘ Fin.succAbove p.1))
  let T₂ : Fin (r + 2) × Fin (r + 3) → M :=
    fun p => ((-1 : k) ^ ((p.1 : ℕ) + (p.2 : ℕ))) • f (prism z p.1 x ∘ Fin.succAbove p.2)
  have hL : barDiff (k := k) (fun y : Fin (r + 1) → G =>
      ∑ j : Fin (r + 1), ((-1 : k) ^ (j : ℕ)) • f (prism z j y)) x =
      ∑ p ∈ (Finset.univ : Finset (Fin (r + 2) × Fin (r + 1))), T₁ p := by
    simp only [barDiff, Finset.smul_sum, smul_smul, ← pow_add, T₁]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hR : ∑ j : Fin (r + 2), ((-1 : k) ^ (j : ℕ)) • barDiff (k := k) f (prism z j x) =
      ∑ p ∈ (Finset.univ : Finset (Fin (r + 2) × Fin (r + 3))), T₂ p := by
    simp only [barDiff, Finset.smul_sum, smul_smul, ← pow_add, T₂]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hL, hR]
  let diag : Finset (Fin (r + 2) × Fin (r + 3)) :=
    Finset.univ.filter fun p => (p.2 : ℕ) = (p.1 : ℕ) ∨ (p.2 : ℕ) = (p.1 : ℕ) + 1
  let off : Finset (Fin (r + 2) × Fin (r + 3)) :=
    Finset.univ.filter fun p => ¬ ((p.2 : ℕ) = (p.1 : ℕ) ∨ (p.2 : ℕ) = (p.1 : ℕ) + 1)
  have hsplit : ∑ p ∈ (Finset.univ : Finset (Fin (r + 2) × Fin (r + 3))), T₂ p =
      ∑ p ∈ diag, T₂ p + ∑ p ∈ off, T₂ p := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (r + 2) × Fin (r + 3) => (p.2 : ℕ) = (p.1 : ℕ) ∨ (p.2 : ℕ) = (p.1 : ℕ) + 1)]
  rw [hsplit]
  have hcancel : ∑ p ∈ (Finset.univ : Finset (Fin (r + 2) × Fin (r + 1))), T₁ p +
      ∑ p ∈ off, T₂ p = 0 := by
    have hoff : ∑ p ∈ off, T₂ p =
        ∑ p ∈ (Finset.univ : Finset (Fin (r + 2) × Fin (r + 1))), (- T₁ p) := by
      symm
      refine Finset.sum_bij
        (fun p _ => if (p.1 : ℕ) ≤ (p.2 : ℕ) then (p.2.succ, p.1.castSucc)
                    else (p.2.castSucc, p.1.succ))
        (fun p _ => ?_) (fun p₁ _ p₂ _ heq => ?_) (fun q hq => ?_) (fun p _ => ?_)
      · simp only [off, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h
        · simp only [Fin.val_succ, Fin.val_castSucc]; omega
        · simp only [Fin.val_succ, Fin.val_castSucc]; omega
      · split_ifs at heq with h₁ h₂
        · rcases Prod.mk.inj heq with ⟨hj, hi⟩
          exact Prod.ext (Fin.castSucc_injective _ hi) (Fin.succ_injective _ hj)
        · rcases Prod.mk.inj heq with ⟨hj, hi⟩
          have hj' := congr_arg Fin.val hj
          have hi' := congr_arg Fin.val hi
          simp only [Fin.val_succ, Fin.val_castSucc] at hj' hi'
          omega
        · rcases Prod.mk.inj heq with ⟨hj, hi⟩
          have hj' := congr_arg Fin.val hj
          have hi' := congr_arg Fin.val hi
          simp only [Fin.val_succ, Fin.val_castSucc] at hj' hi'
          omega
        · rcases Prod.mk.inj heq with ⟨hj, hi⟩
          exact Prod.ext (Fin.succ_injective _ hi) (Fin.castSucc_injective _ hj)
      · simp only [off, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases q with ⟨j', i'⟩
        dsimp only at hq
        by_cases hlt : (i' : ℕ) < (j' : ℕ)
        · refine ⟨(⟨i', by omega⟩, ⟨(j' : ℕ) - 1, by omega⟩), Finset.mem_univ _, ?_⟩
          have hle : (i' : ℕ) ≤ (j' : ℕ) - 1 := by omega
          simp only [hle, ↓reduceIte]
          ext
          · simp only [Fin.val_succ]; omega
          · simp only [Fin.val_castSucc]
        · have hgt : (j' : ℕ) + 1 < (i' : ℕ) := by omega
          refine ⟨(⟨(i' : ℕ) - 1, by omega⟩, ⟨j', by omega⟩), Finset.mem_univ _, ?_⟩
          have hle : ¬ (i' : ℕ) - 1 ≤ (j' : ℕ) := by omega
          simp only [hle, ↓reduceIte]
          ext
          · simp only [Fin.val_castSucc]
          · simp only [Fin.val_succ]; omega
      · rcases p with ⟨i, j⟩
        dsimp only
        split_ifs with h
        · simp only [T₁, T₂]
          rw [prism_comp_succAbove_lt z i j h x]
          have hsign : ((-1 : k) ^ ((j.succ : ℕ) + (i.castSucc : ℕ))) =
              - ((-1 : k) ^ ((i : ℕ) + (j : ℕ))) := by
            rw [show (j.succ : ℕ) + (i.castSucc : ℕ) = ((i : ℕ) + (j : ℕ)) + 1 by
              simp only [Fin.val_succ, Fin.val_castSucc]; omega, pow_succ]
            ring
          rw [hsign, neg_smul]
        · have hji : (j : ℕ) < (i : ℕ) := by omega
          simp only [T₁, T₂]
          rw [prism_comp_succAbove_gt z i j hji x]
          have hsign : ((-1 : k) ^ ((j.castSucc : ℕ) + (i.succ : ℕ))) =
              - ((-1 : k) ^ ((i : ℕ) + (j : ℕ))) := by
            rw [show (j.castSucc : ℕ) + (i.succ : ℕ) = ((i : ℕ) + (j : ℕ)) + 1 by
              simp only [Fin.val_succ, Fin.val_castSucc]; omega, pow_succ]
            ring
          rw [hsign, neg_smul]
    rw [hoff, Finset.sum_neg_distrib, add_neg_cancel]
  have hdiag : ∑ p ∈ diag, T₂ p = (lam - 1) • f x := by
    have hpair : ∑ p ∈ diag, T₂ p =
        ∑ j : Fin (r + 2), (T₂ (j, j.castSucc) + T₂ (j, j.succ)) := by
      have hdisj : Disjoint
          (Finset.univ.image fun j : Fin (r + 2) => (j, j.castSucc))
          (Finset.univ.image fun j : Fin (r + 2) => (j, j.succ)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨j1, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨j2, _, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, hi⟩
        have hi' := congr_arg Fin.val hi
        simp [Fin.val_castSucc, Fin.val_succ] at hi'
      have hunion : diag =
          (Finset.univ.image fun j : Fin (r + 2) => (j, j.castSucc)) ∪
          (Finset.univ.image fun j : Fin (r + 2) => (j, j.succ)) := by
        ext ⟨j, i⟩
        simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro (h | h)
          · left; exact ⟨j, rfl, Fin.ext (by simp [Fin.val_castSucc, h])⟩
          · right; exact ⟨j, rfl, Fin.ext (by simp [Fin.val_succ, h])⟩
        · rintro (⟨j', rfl, rfl⟩ | ⟨j', rfl, rfl⟩)
          · left; simp [Fin.val_castSucc]
          · right; simp [Fin.val_succ]
      rw [hunion, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
      · intro a _ b _ hab; exact (Prod.mk.inj hab).1
      · intro a _ b _ hab; exact (Prod.mk.inj hab).1
    rw [hpair]
    have hterm : ∀ j : Fin (r + 2),
        T₂ (j, j.castSucc) + T₂ (j, j.succ) =
          f (twist z (j : ℕ) x) - f (twist z ((j : ℕ) + 1) x) := by
      intro j
      simp only [T₂, prism_comp_succAbove_eq, prism_comp_succAbove_succ,
        Fin.val_castSucc, Fin.val_succ]
      have h1 : ((-1 : k) ^ ((j : ℕ) + (j : ℕ))) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have h2 : ((-1 : k) ^ ((j : ℕ) + ((j : ℕ) + 1))) = -1 := by
        rw [show (j : ℕ) + ((j : ℕ) + 1) = 2 * (j : ℕ) + 1 by omega, pow_succ, pow_mul]
        norm_num
      rw [h1, h2, one_smul, neg_one_smul, sub_eq_add_neg]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j => f (twist z j x) - f (twist z (j + 1) x)) (r + 2)]
    rw [Finset.sum_range_sub' (fun j => f (twist z j x)) (r + 2)]
    have h0 : twist z 0 x = fun a => z * x a := by
      funext a
      simp only [twist, Nat.not_lt_zero, ↓reduceIte]
      exact (hz (x a)).symm
    have hend : twist z (r + 2) x = x := by
      funext a
      simp only [twist, a.isLt, ↓reduceIte]
    rw [h0, hend, hf z x, hρz (f x), sub_smul, one_smul]
  rw [add_left_comm, hcancel, add_zero, hdiag]

theorem part1_center_vanishing :
    ∀ {G : Type*} [Group G] {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]
      (ρ : G →* (M →ₗ[k] M)) (z : G) (lam : k),
      (∀ g : G, z * g = g * z) →
      (∀ m : M, ρ z m = lam • m) →
      lam ≠ 1 →
      ∀ q : ℕ, VanishingCohomology ρ q := by
  intro G _ k _ M _ _ ρ z lam hz hρz hlam q
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  cases q with
  | zero =>
    intro f hf hdf
    funext x
    let y : Fin 2 → G := fun i => if i = 0 then x 0 else z * x 0
    have hy : barDiff (k := k) f y = 0 := congr_fun hdf y
    unfold barDiff at hy
    rw [Fin.sum_univ_two] at hy
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul] at hy
    have h0 : y ∘ Fin.succAbove 0 = fun i => z * x i := by
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [y]
    have h1 : y ∘ Fin.succAbove 1 = x := by
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [y]
    rw [h0, h1, hf z x, hρz (f x)] at hy
    have hsmul : (lam - 1) • f x = 0 := by
      rw [sub_smul, one_smul, sub_eq_add_neg]
      exact hy
    exact (smul_eq_zero.mp hsmul).resolve_left hsub
  | succ r =>
    intro f hf hdf
    let h : (Fin (r + 1) → G) → M :=
      fun y => ∑ j : Fin (r + 1), ((-1 : k) ^ (j : ℕ)) • f (prism z j y)
    refine ⟨fun y => (lam - 1)⁻¹ • h y, ?_, ?_⟩
    · intro g y
      simp only [h, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [prism_mul_left, hf g]
    · funext x
      have hid := prism_homotopy_id ρ z lam hz hρz f hf x
      simp only [hdf, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero] at hid
      have hbar : barDiff (k := k) (fun y => (lam - 1)⁻¹ • h y) x =
          (lam - 1)⁻¹ • barDiff (k := k) h x := by
        simp only [barDiff, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      rw [hbar, hid, smul_smul, inv_mul_cancel₀ hsub, one_smul]

/-! ### Part 2: Tautological direct sum `V = (k^n)^⊕m` in arbitrary characteristic -/

private lemma exists_unit_pow_ne_one {k : Type*} [Field k] [Infinite k] {d : ℕ} (hd : 0 < d) :
    ∃ t : kˣ, (t : k) ^ d ≠ 1 := by
  classical
  let P : Polynomial k := Polynomial.X ^ d - 1
  have hP : P ≠ 0 := by
    intro h0
    have hdeg := congr_arg Polynomial.natDegree h0
    rw [Polynomial.natDegree_zero] at hdeg
    have hdegP : P.natDegree = d := by
      dsimp only [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow d
      · simp [hd]
    omega
  let S : Set k := {0} ∪ (P.roots.toFinset : Set k)
  have hS : S.Finite := (Set.finite_singleton 0).union P.roots.toFinset.finite_toSet
  obtain ⟨a, ha⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff hS)
  have ha0 : a ≠ 0 := fun h => ha.2 (Or.inl h)
  have hap : a ^ d ≠ 1 := by
    intro h1
    apply ha.2
    right
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    simp [P, h1]
  exact ⟨Units.mk0 a ha0, hap⟩

private lemma scalarGL_comm {k : Type*} [CommRing k] (n : ℕ) (t : kˣ) (g : GL (Fin n) k) :
    scalarGL n t * g = g * scalarGL n t := by
  apply Units.ext
  change ((t : k) • (1 : Matrix (Fin n) (Fin n) k)) * (g : Matrix (Fin n) (Fin n) k) =
    (g : Matrix (Fin n) (Fin n) k) * ((t : k) • (1 : Matrix (Fin n) (Fin n) k))
  simp

private lemma tautPolyAction_scalarGL {k : Type*} [CommRing k] {n m d : ℕ}
    (t : kˣ) {p : MvPolynomial (Fin m × Fin n) k} (hp : p.IsHomogeneous d) :
    tautPolyAction (n := n) (m := m) (scalarGL n t) p = ((t : k) ^ d) • p := by
  have hX : ∀ s : Fin m × Fin n,
      tautPolyAction (n := n) (m := m) (scalarGL n t) (MvPolynomial.X s) =
        (t : k) • MvPolynomial.X s := by
    rintro ⟨j, i⟩
    simp [tautPolyAction, scalarGL, Matrix.one_apply]
  rw [p.as_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : s.degree = d := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hs) (hp.coeff_eq_zero hne)
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : tautPolyAction (n := n) (m := m) (scalarGL n t) (MvPolynomial.C (p.coeff s)) =
      MvPolynomial.C (p.coeff s) := by
    simp [tautPolyAction]
  rw [hC]
  have hprod : ∏ i ∈ s.support,
      tautPolyAction (n := n) (m := m) (scalarGL n t) (MvPolynomial.X i ^ s i) =
      ((t : k) ^ ∑ i ∈ s.support, s i) • ∏ i ∈ s.support, MvPolynomial.X i ^ s i := by
    simp_rw [map_pow, hX, smul_pow]
    clear hdeg hs hC
    induction s.support using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih,
        smul_mul_smul_comm, ← pow_add]
  have hsum_deg : ∑ i ∈ s.support, s i = d := hdeg
  rw [hprod, hsum_deg, mul_smul_comm]

theorem part2_taut_vanishing :
    ∀ {k : Type*} [Field k] [Infinite k] (n m : ℕ),
      (∀ (g : GL (Fin n) k) (c : k),
        tautPolyAction (n := n) (m := m) g (MvPolynomial.C c) = MvPolynomial.C c) ∧
      (∀ (d : ℕ), 0 < d → ∀ q : ℕ, VanishingCohomology (tautHomRep (k := k) n m d) q) := by
  intro k _ _ n m
  refine ⟨fun g c => by simp [tautPolyAction], fun d hd q => ?_⟩
  obtain ⟨t, ht⟩ := exists_unit_pow_ne_one (k := k) hd
  refine part1_center_vanishing (tautHomRep (k := k) n m d) (scalarGL n t) ((t : k) ^ d)
    (scalarGL_comm n t) ?_ ht q
  rintro ⟨p, hp⟩
  apply Subtype.ext
  exact tautPolyAction_scalarGL t hp

/-! ### Part 3: Characteristic-`2` higher cohomology when the center acts trivially -/

private lemma char2_add_self {k : Type*} [Field k] [CharP k 2] (x : k) : x + x = 0 := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  calc x + x = (2 : k) * x := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma char2_neg_eq {k : Type*} [Field k] [CharP k 2] (x : k) : -x = x := by
  have h := char2_add_self x
  exact neg_eq_of_add_eq_zero_left h

/-- The inhomogeneous `1`-cocycle `c(g) = det(g)⁻¹ (g₀₀ g₀₁, g₁₀ g₁₁)` on `GL₂(k)`
with values in `frobTwistRep k`. -/
private def frobCocycle (k : Type*) [Field k] (g : GL (Fin 2) k) : k × k :=
  ((((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
      ((g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 0 1),
    (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
      ((g : Matrix (Fin 2) (Fin 2) k) 1 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 1))

private lemma frobCocycle_mul {k : Type*} [Field k] [CharP k 2] (g h : GL (Fin 2) k) :
    frobCocycle k (g * h) = frobCocycle k g + frobTwistRep k g (frobCocycle k h) := by
  have hdet_val : ((Matrix.GeneralLinearGroup.det h : kˣ) : k) =
      (h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1 +
      (h : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0 := by
    have hd : ((Matrix.GeneralLinearGroup.det h : kˣ) : k) =
        (h : Matrix (Fin 2) (Fin 2) k).det := rfl
    rw [hd, Matrix.det_fin_two, sub_eq_add_neg, char2_neg_eq]
  have hinv_h : (((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
      ((h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1 +
       (h : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0) = 1 := by
    rw [← hdet_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  apply Prod.ext
  · simp only [frobCocycle, frobTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.fst_add, map_mul, mul_inv, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    calc
      (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
        (((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
        (((g : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 0 +
          (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0) *
         ((g : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 1 +
          (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 1))
        = (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
            ((g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 0 1) *
            ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
              ((h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1 +
               (h : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0)) +
          (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
            (((g : Matrix (Fin 2) (Fin 2) k) 0 0) ^ 2 *
              ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                ((h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 1)) +
             ((g : Matrix (Fin 2) (Fin 2) k) 0 1) ^ 2 *
              ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                ((h : Matrix (Fin 2) (Fin 2) k) 1 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1))) := by
          ring
      _ = _ := by rw [hinv_h, mul_one]
  · simp only [frobCocycle, frobTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.snd_add, map_mul, mul_inv, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    calc
      (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
        (((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
        (((g : Matrix (Fin 2) (Fin 2) k) 1 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 0 +
          (g : Matrix (Fin 2) (Fin 2) k) 1 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0) *
         ((g : Matrix (Fin 2) (Fin 2) k) 1 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 1 +
          (g : Matrix (Fin 2) (Fin 2) k) 1 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 1))
        = (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
            ((g : Matrix (Fin 2) (Fin 2) k) 1 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 1) *
            ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
              ((h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1 +
               (h : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0)) +
          (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
            (((g : Matrix (Fin 2) (Fin 2) k) 1 0) ^ 2 *
              ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                ((h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 1)) +
             ((g : Matrix (Fin 2) (Fin 2) k) 1 1) ^ 2 *
              ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                ((h : Matrix (Fin 2) (Fin 2) k) 1 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1))) := by
          ring
      _ = _ := by rw [hinv_h, mul_one]

theorem part3_char2_nonvanishing :
    ∀ {k : Type*} [Field k] [CharP k 2],
      (∃ t : k, t ≠ 0 ∧ t ≠ 1) →
      (∀ t : kˣ, frobTwistRep k (scalarGL 2 t) = LinearMap.id) ∧
      ¬ VanishingCohomology (frobTwistRep k) 1 := by
  intro k _ _ ⟨t, ht0, ht1⟩
  constructor
  · intro s
    have hdet : ((Matrix.GeneralLinearGroup.det (scalarGL 2 s) : kˣ) : k) = (s : k) ^ 2 := by
      have hd : ((Matrix.GeneralLinearGroup.det (scalarGL 2 s) : kˣ) : k) =
          (scalarGL 2 s : Matrix (Fin 2) (Fin 2) k).det := rfl
      rw [hd, Matrix.det_fin_two]
      simp [scalarGL, pow_two]
    have hinv : (((Matrix.GeneralLinearGroup.det (scalarGL 2 s))⁻¹ : kˣ) : k) * (s : k) ^ 2 = 1 := by
      rw [← hdet, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h00 : (scalarGL 2 s : Matrix (Fin 2) (Fin 2) k) 0 0 = s := by simp [scalarGL]
    have h01 : (scalarGL 2 s : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by simp [scalarGL]
    have h10 : (scalarGL 2 s : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by simp [scalarGL]
    have h11 : (scalarGL 2 s : Matrix (Fin 2) (Fin 2) k) 1 1 = s := by simp [scalarGL]
    apply LinearMap.ext
    rintro ⟨a, c⟩
    apply Prod.ext
    · simp only [frobTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.id_coe, id_eq, h00, h01, zero_pow two_ne_zero, zero_mul, add_zero]
      rw [← mul_assoc, hinv, one_mul]
    · simp only [frobTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.id_coe, id_eq, h10, h11, zero_pow two_ne_zero, zero_mul, zero_add]
      rw [← mul_assoc, hinv, one_mul]
  · intro hvan
    let f : (Fin 2 → GL (Fin 2) k) → k × k :=
      fun x => frobTwistRep k (x 0) (frobCocycle k ((x 0)⁻¹ * x 1))
    have hfeq : IsEquivariantCochain (frobTwistRep k) f := by
      intro g x
      simp only [f]
      have harg : (g * x 0)⁻¹ * (g * x 1) = (x 0)⁻¹ * x 1 := by group
      rw [harg, map_mul, Module.End.mul_apply]
    have hfcoc : barDiff (k := k) f = 0 := by
      funext x
      unfold barDiff
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        one_smul, neg_one_smul, Pi.zero_apply]
      have hsq : (-1 : k) ^ 2 = 1 := by norm_num
      rw [hsq, one_smul]
      have h0 : x ∘ Fin.succAbove 0 = ![x 1, x 2] := by
        funext i; fin_cases i <;> rfl
      have h1 : x ∘ Fin.succAbove 1 = ![x 0, x 2] := by
        funext i; fin_cases i <;> rfl
      have h2 : x ∘ Fin.succAbove 2 = ![x 0, x 1] := by
        funext i; fin_cases i <;> rfl
      rw [h0, h1, h2]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hmul : (x 0)⁻¹ * x 2 = ((x 0)⁻¹ * x 1) * ((x 1)⁻¹ * x 2) := by group
      have hsplit := frobCocycle_mul ((x 0)⁻¹ * x 1) ((x 1)⁻¹ * x 2)
      rw [hmul, hsplit, map_add, ← Module.End.mul_apply, ← map_mul,
        mul_inv_cancel_left]
      abel
    obtain ⟨b, hbeq, hbdiff⟩ := hvan f hfeq hfcoc
    let v := b (fun _ => 1)
    have hcob : ∀ g : GL (Fin 2) k, frobCocycle k g = frobTwistRep k g v - v := by
      intro g
      have hval := congr_fun hbdiff ![1, g]
      unfold barDiff at hval
      rw [Fin.sum_univ_two] at hval
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul] at hval
      have h0 : (![1, g] : Fin 2 → GL (Fin 2) k) ∘ Fin.succAbove 0 = fun _ => g * 1 := by
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp
      have h1 : (![1, g] : Fin 2 → GL (Fin 2) k) ∘ Fin.succAbove 1 = fun _ => 1 := by
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp [Fin.succAbove]
      rw [h0, h1, hbeq g (fun _ => 1)] at hval
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, one_mul, map_one,
        Module.End.one_apply] at hval
      rw [← hval, sub_eq_add_neg]
    -- Test on upper unipotent g1 = !![1, 1; 0, 1]
    let g1 : GL (Fin 2) k :=
      { val := !![1, 1; 0, 1]
        inv := !![1, 1; 0, 1]
        val_inv := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, char2_add_self]
        inv_val := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, char2_add_self] }
    have hdet1 : Matrix.GeneralLinearGroup.det g1 = 1 := by
      apply Units.ext
      change (g1 : Matrix (Fin 2) (Fin 2) k).det = 1
      simp [g1, Matrix.det_fin_two]
    have hv2 : v.2 = 1 := by
      have h1 := congr_arg Prod.fst (hcob g1)
      simp only [frobCocycle, frobTwistRep, hdet1, inv_one, Units.val_one, one_mul,
        MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub,
        g1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow] at h1
      have h1' : (1 : k) = v.2 := by
        calc (1 : k) = (v.1 + v.2) - v.1 := h1
          _ = v.2 := by ring
      exact h1'.symm
    -- Test on lower unipotent g2 = !![1, 0; 1, 1]
    let g2 : GL (Fin 2) k :=
      { val := !![1, 0; 1, 1]
        inv := !![1, 0; 1, 1]
        val_inv := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, char2_add_self]
        inv_val := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, char2_add_self] }
    have hdet2 : Matrix.GeneralLinearGroup.det g2 = 1 := by
      apply Units.ext
      change (g2 : Matrix (Fin 2) (Fin 2) k).det = 1
      simp [g2, Matrix.det_fin_two]
    have hv1 : v.1 = 1 := by
      have h2 := congr_arg Prod.snd (hcob g2)
      simp only [frobCocycle, frobTwistRep, hdet2, inv_one, Units.val_one, one_mul,
        MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub,
        g2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow] at h2
      have h2' : (1 : k) = v.1 := by
        calc (1 : k) = (v.1 + v.2) - v.2 := h2
          _ = v.1 := by ring
      exact h2'.symm
    -- Test on diagonal g3 = !![t, 0; 0, 1]
    let g3 : GL (Fin 2) k :=
      { val := !![t, 0; 0, 1]
        inv := !![t⁻¹, 0; 0, 1]
        val_inv := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ht0]
        inv_val := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ ht0] }
    have hdet3 : ((Matrix.GeneralLinearGroup.det g3 : kˣ) : k) = t := by
      change (g3 : Matrix (Fin 2) (Fin 2) k).det = t
      simp [g3, Matrix.det_fin_two]
    have hinv3 : (((Matrix.GeneralLinearGroup.det g3)⁻¹ : kˣ) : k) = t⁻¹ := by
      apply mul_left_cancel₀ ht0
      rw [mul_inv_cancel₀ ht0, ← hdet3, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h3 := congr_arg Prod.fst (hcob g3)
    simp only [frobCocycle, frobTwistRep, hinv3, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, g3, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_pow two_ne_zero, zero_mul, add_zero, hv1, mul_one] at h3
    have ht_eq : t⁻¹ * t ^ 2 = t := by
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
    rw [ht_eq] at h3
    exact ht1 (sub_eq_zero.mp h3.symm)

end OMA.P_mo_283624

theorem OMA.solution : type_of% @OMA.S_mo_283624.main :=
  ⟨OMA.P_mo_283624.part1_center_vanishing,
   OMA.P_mo_283624.part2_taut_vanishing,
   OMA.P_mo_283624.part3_char2_nonvanishing⟩
