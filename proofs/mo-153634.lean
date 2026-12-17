import OMAStatements.S_mo_153634

/-!
# Proof of MathOverflow 153634

Proves `OMA.S_mo_153634.main`, establishing the four equivalent characterizations of the affine
roots of the pro-unipotent radical `R_u(P̂_{α₀})` (Moy–Prasad strict inequality, explicit
root-subgroup valuations, punctured Iwahori radical `Φ_aff⁺ \ {α₀}`, and Weyl-group intersection
`Φ_aff⁺ ∩ s_{α₀}(Φ_aff⁺)`), together with the parahoric root set, the rank-`1` Levi quotient
roots `{α₀, -α₀}`, and concavity/normality under root addition.
-/

open OMA.S_mo_153634

namespace OMA.P_mo_153634

private lemma root_neg_self {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (β : ι) :
    P.root (P.reflectionPerm β β) = -P.root β := by
  rw [P.root_reflectionPerm, P.reflection_apply_self]

private lemma eval_neg_self {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (x : N) (β : ι) :
    P.toLinearMap (P.root (P.reflectionPerm β β)) x = -P.toLinearMap (P.root β) x := by
  rw [root_neg_self, map_neg, LinearMap.neg_apply]

private lemma neg_self_eq_iff {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (β θ : ι) :
    P.reflectionPerm β β = θ ↔ β = P.reflectionPerm θ θ := by
  constructor
  · intro h
    apply P.root.injective
    rw [root_neg_self, ← h, root_neg_self, neg_neg]
  · intro h
    apply P.root.injective
    rw [root_neg_self, h, root_neg_self, neg_neg]

private lemma isPos_neg_self_iff {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (β : ι) :
    b.IsPos (P.reflectionPerm β β) ↔ ¬ b.IsPos β := by
  let := P.indexNeg
  exact RootPairing.Base.IsPos.neg_iff_not b β

private lemma eval_pos_of_isPos {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)
    {x₀ : N} (hx₀ : ∀ j ∈ b.support, 0 < P.toLinearMap (P.root j) x₀)
    {β : ι} (hβ : b.IsPos β) :
    0 < P.toLinearMap (P.root β) x₀ := by
  obtain ⟨f, hsupp, hf_sign, hf_eq⟩ := b.exists_root_eq_sum_int β
  have hht : b.height β = ∑ j ∈ b.support, f j := b.height_eq_sum hf_eq
  have hf_pos : 0 < f := by
    rcases hf_sign with hpos | hneg
    · exact hpos
    · exfalso
      have hle : ∑ j ∈ b.support, f j ≤ 0 :=
        Finset.sum_nonpos fun j _ => (Pi.le_def.mp hneg.le) j
      rw [← hht] at hle
      exact not_lt_of_ge hle hβ
  rw [Pi.lt_def] at hf_pos
  rcases hf_pos with ⟨hf_nonneg, ⟨j₀, hj₀_pos⟩⟩
  have hj₀_mem : j₀ ∈ b.support := hsupp (Function.mem_support.mpr (ne_of_gt hj₀_pos))
  rw [hf_eq, map_sum, LinearMap.sum_apply]
  refine Finset.sum_pos' (fun j hj => ?_) ⟨j₀, hj₀_mem, ?_⟩
  · rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    exact mul_nonneg (by exact_mod_cast hf_nonneg j) (le_of_lt (hx₀ j hj))
  · rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    exact mul_pos (Int.cast_pos.mpr hj₀_pos) (hx₀ j₀ hj₀_mem)

private lemma eval_neg_of_not_isPos {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)
    {x₀ : N} (hx₀ : ∀ j ∈ b.support, 0 < P.toLinearMap (P.root j) x₀)
    {β : ι} (hβ : ¬ b.IsPos β) :
    P.toLinearMap (P.root β) x₀ < 0 := by
  have hpos : b.IsPos (P.reflectionPerm β β) := (isPos_neg_self_iff b β).mpr hβ
  have hev : 0 < P.toLinearMap (P.root (P.reflectionPerm β β)) x₀ :=
    eval_pos_of_isPos b hx₀ hpos
  rw [eval_neg_self] at hev
  exact neg_pos.mp hev

private lemma eval_lt_one_of_ne {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) {θ : ι}
    (hθ_top : ∀ β : ι, ∃ c : ι → ℕ, P.root θ - P.root β = ∑ j ∈ b.support, (c j : ℝ) • P.root j)
    {x₀ : N} (hx₀_pos : ∀ j ∈ b.support, 0 < P.toLinearMap (P.root j) x₀)
    (hx₀_top : P.toLinearMap (P.root θ) x₀ = 1)
    {β : ι} (hβ : β ≠ θ) :
    P.toLinearMap (P.root β) x₀ < 1 := by
  obtain ⟨c, hc⟩ := hθ_top β
  have hne : P.root θ - P.root β ≠ 0 := sub_ne_zero.mpr (fun h => hβ (P.root.injective h.symm))
  have hex : ∃ j₀ ∈ b.support, c j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [hc]
    exact Finset.sum_eq_zero fun j hj => by simp [hall j hj]
  rcases hex with ⟨j₀, hj₀_mem, hj₀_ne⟩
  have hdiff : 1 - P.toLinearMap (P.root β) x₀ =
      ∑ j ∈ b.support, (c j : ℝ) * P.toLinearMap (P.root j) x₀ := by
    rw [← hx₀_top, ← LinearMap.sub_apply, ← map_sub, hc, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hpos : 0 < 1 - P.toLinearMap (P.root β) x₀ := by
    rw [hdiff]
    refine Finset.sum_pos' (fun j hj => ?_) ⟨j₀, hj₀_mem, ?_⟩
    · exact mul_nonneg (Nat.cast_nonneg (c j)) (le_of_lt (hx₀_pos j hj))
    · exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj₀_ne)) (hx₀_pos j₀ hj₀_mem)
  exact sub_pos.mp hpos

private lemma eval_gt_neg_one_of_ne {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) {θ : ι}
    (hθ_top : ∀ β : ι, ∃ c : ι → ℕ, P.root θ - P.root β = ∑ j ∈ b.support, (c j : ℝ) • P.root j)
    {x₀ : N} (hx₀_pos : ∀ j ∈ b.support, 0 < P.toLinearMap (P.root j) x₀)
    (hx₀_top : P.toLinearMap (P.root θ) x₀ = 1)
    {β : ι} (hβ : β ≠ P.reflectionPerm θ θ) :
    -1 < P.toLinearMap (P.root β) x₀ := by
  have hne : P.reflectionPerm β β ≠ θ := fun h => hβ ((neg_self_eq_iff P β θ).mp h)
  have hlt := eval_lt_one_of_ne b hθ_top hx₀_pos hx₀_top hne
  rw [eval_neg_self] at hlt
  exact neg_lt.mp hlt

private lemma affineReflection_involutive {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic]
    (θ : ι) (γ : ι × ℤ) :
    affineReflection P θ (affineReflection P θ γ) = γ := by
  rcases γ with ⟨β, k⟩
  have hpair : P.pairingIn ℤ (P.reflectionPerm θ β) θ = -P.pairingIn ℤ β θ :=
    (P.pairingIn_reflectionPerm ℤ θ β θ).symm.trans (P.pairingIn_reflectionPerm_self_right ℤ β θ)
  simp only [affineReflection, P.reflectionPerm_self, hpair, add_neg_cancel_right]

private lemma affineReflection_alpha0 {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic] (θ : ι) :
    affineReflection P θ (P.reflectionPerm θ θ, 1) = (θ, -1) := by
  simp only [affineReflection, P.reflectionPerm_self, P.pairingIn_reflectionPerm_self_left,
    P.pairingIn_same]
  norm_num

private lemma affRootEval_affineReflection {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic]
    {θ : ι} {x₀ : N} (hx₀_top : P.toLinearMap (P.root θ) x₀ = 1) (γ : ι × ℤ) :
    affRootEval P x₀ (affineReflection P θ γ) = affRootEval P x₀ γ := by
  rcases γ with ⟨β, k⟩
  simp only [affRootEval, affineReflection, Int.cast_add, P.root_reflectionPerm,
    P.reflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hx₀_top, mul_one]
  rw [P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ β θ]
  change (k : ℝ) + (P.pairingIn ℤ β θ : ℝ) +
      (P.toLinearMap (P.root β) x₀ - (P.pairingIn ℤ β θ : ℝ)) =
    (k : ℝ) + P.toLinearMap (P.root β) x₀
  ring

private lemma affRootEval_pos_iff_explicit {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) {θ : ι}
    (hθ_pos : b.IsPos θ)
    (hθ_top : ∀ β : ι, ∃ c : ι → ℕ, P.root θ - P.root β = ∑ j ∈ b.support, (c j : ℝ) • P.root j)
    {x₀ : N} (hx₀_pos : ∀ j ∈ b.support, 0 < P.toLinearMap (P.root j) x₀)
    (hx₀_top : P.toLinearMap (P.root θ) x₀ = 1) (γ : ι × ℤ) :
    0 < affRootEval P x₀ γ ↔ isUnipRadExplicit b θ γ := by
  rcases γ with ⟨β, k⟩
  simp only [affRootEval, isUnipRadExplicit]
  by_cases hpos : b.IsPos β
  · have hβ_pos : 0 < P.toLinearMap (P.root β) x₀ := eval_pos_of_isPos b hx₀_pos hpos
    have hβ_le : P.toLinearMap (P.root β) x₀ ≤ 1 := by
      by_cases hθ : β = θ
      · rw [hθ, hx₀_top]
      · exact le_of_lt (eval_lt_one_of_ne b hθ_top hx₀_pos hx₀_top hθ)
    have hne_neg : β ≠ P.reflectionPerm θ θ := by
      intro h
      rw [h] at hpos
      exact (isPos_neg_self_iff b θ).mp hpos hθ_pos
    constructor
    · intro h
      refine Or.inl ⟨hpos, ?_⟩
      by_contra hk
      have hk_le : k ≤ -1 := Int.le_sub_one_of_lt (not_le.mp hk)
      have hk_r : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
      linarith
    · rintro (⟨_, hk⟩ | ⟨hEq, _⟩ | ⟨hnot, _, _⟩)
      · have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      · exact (hne_neg hEq).elim
      · exact (hnot hpos).elim
  · by_cases hnegθ : β = P.reflectionPerm θ θ
    · have hev : P.toLinearMap (P.root β) x₀ = -1 := by
        rw [hnegθ, eval_neg_self, hx₀_top]
      rw [hev]
      constructor
      · intro h
        refine Or.inr (Or.inl ⟨hnegθ, ?_⟩)
        have h1 : (1 : ℝ) < (k : ℝ) := by linarith
        have h1z : (1 : ℤ) < k := by exact_mod_cast h1
        exact Int.add_one_le_iff.mpr h1z
      · rintro (⟨hp, _⟩ | ⟨_, hk⟩ | ⟨_, hne, _⟩)
        · exact (hpos hp).elim
        · have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        · exact (hne hnegθ).elim
    · have hβ_neg : P.toLinearMap (P.root β) x₀ < 0 := eval_neg_of_not_isPos b hx₀_pos hpos
      have hβ_gt : -1 < P.toLinearMap (P.root β) x₀ :=
        eval_gt_neg_one_of_ne b hθ_top hx₀_pos hx₀_top hnegθ
      constructor
      · intro h
        refine Or.inr (Or.inr ⟨hpos, hnegθ, ?_⟩)
        have h0 : (0 : ℝ) < (k : ℝ) := by linarith
        have h0z : (0 : ℤ) < k := by exact_mod_cast h0
        exact Int.add_one_le_iff.mpr h0z
      · rintro (⟨hp, _⟩ | ⟨hEq, _⟩ | ⟨_, _, hk⟩)
        · exact (hpos hp).elim
        · exact (hnegθ hEq).elim
        · have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith

private lemma affRootEval_pos_iff_punctured {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) {θ : ι}
    (hθ_pos : b.IsPos θ)
    (hθ_top : ∀ β : ι, ∃ c : ι → ℕ, P.root θ - P.root β = ∑ j ∈ b.support, (c j : ℝ) • P.root j)
    {x₀ : N} (hx₀_pos : ∀ j ∈ b.support, 0 < P.toLinearMap (P.root j) x₀)
    (hx₀_top : P.toLinearMap (P.root θ) x₀ = 1) (γ : ι × ℤ) :
    0 < affRootEval P x₀ γ ↔ isPosAffRoot b γ ∧ γ ≠ (P.reflectionPerm θ θ, 1) := by
  rw [affRootEval_pos_iff_explicit b hθ_pos hθ_top hx₀_pos hx₀_top]
  rcases γ with ⟨β, k⟩
  simp only [isUnipRadExplicit, isPosAffRoot, ne_eq, Prod.mk.injEq]
  have hnegθ_not_pos : ¬ b.IsPos (P.reflectionPerm θ θ) :=
    fun h => (isPos_neg_self_iff b θ).mp h hθ_pos
  constructor
  · rintro (⟨hp, hk⟩ | ⟨hEq, hk⟩ | ⟨hnp, hne, hk⟩)
    · refine ⟨Or.inl ⟨hp, hk⟩, ?_⟩
      rintro ⟨hEq, _⟩
      rw [hEq] at hp
      exact hnegθ_not_pos hp
    · refine ⟨Or.inr ⟨hEq ▸ hnegθ_not_pos, le_trans (by decide : (1 : ℤ) ≤ 2) hk⟩, ?_⟩
      rintro ⟨_, hk1⟩
      rw [hk1] at hk
      exact absurd hk (by decide)
    · refine ⟨Or.inr ⟨hnp, hk⟩, ?_⟩
      rintro ⟨hEq, _⟩
      exact hne hEq
  · rintro ⟨(⟨hp, hk⟩ | ⟨hnp, hk⟩), hne⟩
    · exact Or.inl ⟨hp, hk⟩
    · by_cases hEq : β = P.reflectionPerm θ θ
      · refine Or.inr (Or.inl ⟨hEq, ?_⟩)
        have hk_ne : k ≠ 1 := fun hk1 => hne ⟨hEq, hk1⟩
        have hk_gt : 1 < k := lt_of_le_of_ne hk hk_ne.symm
        exact Int.add_one_le_iff.mpr hk_gt
      · exact Or.inr (Or.inr ⟨hnp, hEq, hk⟩)

private lemma affRootEval_nonneg_iff {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) {θ : ι}
    (hθ_pos : b.IsPos θ)
    (hθ_top : ∀ β : ι, ∃ c : ι → ℕ, P.root θ - P.root β = ∑ j ∈ b.support, (c j : ℝ) • P.root j)
    {x₀ : N} (hx₀_pos : ∀ j ∈ b.support, 0 < P.toLinearMap (P.root j) x₀)
    (hx₀_top : P.toLinearMap (P.root θ) x₀ = 1) (γ : ι × ℤ) :
    0 ≤ affRootEval P x₀ γ ↔ isPosAffRoot b γ ∨ γ = (θ, -1) := by
  rcases γ with ⟨β, k⟩
  simp only [affRootEval, isPosAffRoot, Prod.mk.injEq]
  by_cases hpos : b.IsPos β
  · have hβ_pos : 0 < P.toLinearMap (P.root β) x₀ := eval_pos_of_isPos b hx₀_pos hpos
    by_cases hθ : β = θ
    · rw [hθ, hx₀_top]
      constructor
      · intro h
        have hle : (-1 : ℤ) ≤ k := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ (k : ℝ))
        by_cases hk0 : 0 ≤ k
        · exact Or.inl (Or.inl ⟨hθ_pos, hk0⟩)
        · refine Or.inr ⟨rfl, ?_⟩
          have hk_le : k ≤ -1 := Int.le_sub_one_of_lt (not_le.mp hk0)
          exact le_antisymm hk_le hle
      · rintro ((⟨_, hk⟩ | ⟨hnp, _⟩) | ⟨_, hk⟩)
        · have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        · exact (hnp hθ_pos).elim
        · rw [hk]; norm_num
    · have hβ_lt : P.toLinearMap (P.root β) x₀ < 1 :=
        eval_lt_one_of_ne b hθ_top hx₀_pos hx₀_top hθ
      constructor
      · intro h
        refine Or.inl (Or.inl ⟨hpos, ?_⟩)
        by_contra hk
        have hk_le : k ≤ -1 := Int.le_sub_one_of_lt (not_le.mp hk)
        have hk_r : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
        linarith
      · rintro ((⟨_, hk⟩ | ⟨hnp, _⟩) | ⟨hEq, _⟩)
        · have hk_r : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        · exact (hnp hpos).elim
        · exact (hθ hEq).elim
  · have hβ_neg : P.toLinearMap (P.root β) x₀ < 0 := eval_neg_of_not_isPos b hx₀_pos hpos
    have hβ_ge : -1 ≤ P.toLinearMap (P.root β) x₀ := by
      by_cases hnegθ : β = P.reflectionPerm θ θ
      · rw [hnegθ, eval_neg_self, hx₀_top]
      · exact le_of_lt (eval_gt_neg_one_of_ne b hθ_top hx₀_pos hx₀_top hnegθ)
    constructor
    · intro h
      refine Or.inl (Or.inr ⟨hpos, ?_⟩)
      have h0 : (0 : ℝ) < (k : ℝ) := by linarith
      have h0z : (0 : ℤ) < k := by exact_mod_cast h0
      exact Int.add_one_le_iff.mpr h0z
    · rintro ((⟨hp, _⟩ | ⟨_, hk⟩) | ⟨hEq, _⟩)
      · exact (hpos hp).elim
      · have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      · exact (hpos (hEq ▸ hθ_pos)).elim

private lemma affRootEval_eq_zero_iff {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) {θ : ι}
    (hθ_pos : b.IsPos θ)
    (hθ_top : ∀ β : ι, ∃ c : ι → ℕ, P.root θ - P.root β = ∑ j ∈ b.support, (c j : ℝ) • P.root j)
    {x₀ : N} (hx₀_pos : ∀ j ∈ b.support, 0 < P.toLinearMap (P.root j) x₀)
    (hx₀_top : P.toLinearMap (P.root θ) x₀ = 1) (γ : ι × ℤ) :
    affRootEval P x₀ γ = 0 ↔ γ = (P.reflectionPerm θ θ, 1) ∨ γ = (θ, -1) := by
  constructor
  · intro h0
    have hle : 0 ≤ affRootEval P x₀ γ := le_of_eq h0.symm
    have hnot : ¬ (0 < affRootEval P x₀ γ) := by rw [h0]; exact lt_irrefl 0
    rw [affRootEval_nonneg_iff b hθ_pos hθ_top hx₀_pos hx₀_top] at hle
    rw [affRootEval_pos_iff_punctured b hθ_pos hθ_top hx₀_pos hx₀_top] at hnot
    rcases hle with hpos | hneg
    · left
      by_contra hne
      exact hnot ⟨hpos, hne⟩
    · exact Or.inr hneg
  · rintro (rfl | rfl)
    · simp only [affRootEval, eval_neg_self, hx₀_top, Int.cast_one, add_neg_cancel]
    · simp only [affRootEval, hx₀_top, Int.cast_neg, Int.cast_one, neg_add_cancel]

end OMA.P_mo_153634

open OMA.P_mo_153634 in
theorem OMA.solution : type_of% @OMA.S_mo_153634.main := by
  intro ι M N _ _ _ _ P _ b θ hθ_pos hθ_top x₀ hx₀_pos hx₀_top
  refine ⟨affineReflection_involutive P θ, affineReflection_alpha0 P θ,
    affRootEval_pos_iff_explicit b hθ_pos hθ_top hx₀_pos hx₀_top,
    affRootEval_pos_iff_punctured b hθ_pos hθ_top hx₀_pos hx₀_top, ?_,
    affRootEval_nonneg_iff b hθ_pos hθ_top hx₀_pos hx₀_top,
    affRootEval_eq_zero_iff b hθ_pos hθ_top hx₀_pos hx₀_top, ?_⟩
  · intro γ
    constructor
    · intro hpos
      have h1 := (affRootEval_pos_iff_punctured b hθ_pos hθ_top hx₀_pos hx₀_top γ).mp hpos
      have hpos' : 0 < affRootEval P x₀ (affineReflection P θ γ) := by
        rw [affRootEval_affineReflection P hx₀_top]
        exact hpos
      have h2 := (affRootEval_pos_iff_punctured b hθ_pos hθ_top hx₀_pos hx₀_top
        (affineReflection P θ γ)).mp hpos'
      exact ⟨h1.1, h2.1⟩
    · rintro ⟨h1, h2⟩
      refine (affRootEval_pos_iff_punctured b hθ_pos hθ_top hx₀_pos hx₀_top γ).mpr ⟨h1, ?_⟩
      intro hEq
      rw [hEq, affineReflection_alpha0] at h2
      rcases h2 with ⟨_, hk⟩ | ⟨hnp, _⟩
      · simp at hk
      · exact hnp hθ_pos
  · intro γ₁ γ₂ β h1 h2 hroot
    simp only [affRootEval, Int.cast_add, hroot, map_add, LinearMap.add_apply] at h1 h2 ⊢
    linarith
