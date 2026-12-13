import OMAStatements.S_mo_465890
import Mathlib.Tactic.Linarith

open OMA.S_mo_465890

namespace MO465890Proof

section ChainHelpers

private lemma chain_exists_max {P : Type*} [PartialOrder P]
    {s : Finset P} (hne : s.Nonempty) (hch : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) :
    ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a t ha ih =>
      by_cases ht : t.Nonempty
      · have hch_t : ∀ x ∈ t, ∀ y ∈ t, x ≤ y ∨ y ≤ x := fun x hx y hy =>
          hch x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
        rcases ih ht hch_t with ⟨m, hm, hmax⟩
        rcases hch a (Finset.mem_insert_self a t) m (Finset.mem_insert_of_mem hm) with hle | hle
        · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxt
          · exact hle
          · exact hmax x hxt
        · refine ⟨a, Finset.mem_insert_self a t, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxt
          · exact le_rfl
          · exact le_trans (hmax x hxt) hle
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        exact ⟨a, Finset.mem_singleton_self a, fun x hx => (Finset.mem_singleton.mp hx).le⟩

private lemma chain_exists_min {P : Type*} [PartialOrder P]
    {s : Finset P} (hne : s.Nonempty) (hch : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) :
    ∃ m ∈ s, ∀ x ∈ s, m ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a t ha ih =>
      by_cases ht : t.Nonempty
      · have hch_t : ∀ x ∈ t, ∀ y ∈ t, x ≤ y ∨ y ≤ x := fun x hx y hy =>
          hch x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
        rcases ih ht hch_t with ⟨m, hm, hmin⟩
        rcases hch a (Finset.mem_insert_self a t) m (Finset.mem_insert_of_mem hm) with hle | hle
        · refine ⟨a, Finset.mem_insert_self a t, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxt
          · exact le_rfl
          · exact le_trans hle (hmin x hxt)
        · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxt
          · exact hle
          · exact hmin x hxt
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        exact ⟨a, Finset.mem_singleton_self a, fun x hx => (Finset.mem_singleton.mp hx).symm.le⟩

private lemma exists_barycentricMap (P : Type*) [PartialOrder P] :
    ∃ π : DerivedPoset P → P, IsBarycentricMap π := by
  have h : ∀ c : DerivedPoset P, ∃ m : P, m ∈ c.1 ∧ ∀ x ∈ c.1, x ≤ m :=
    fun c => chain_exists_max c.2.1 c.2.2
  exact ⟨fun c => Classical.choose (h c), fun c => Classical.choose_spec (h c)⟩

private lemma isBarycentricMap_monotone {P : Type*} [PartialOrder P]
    {π : DerivedPoset P → P} (hπ : IsBarycentricMap π) : Monotone π := by
  intro c₁ c₂ hle
  exact (hπ c₂).2 (π c₁) (hle (hπ c₁).1)

private lemma geoReal_support_nonempty {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableEq P] (v : GeoReal P) :
    (Finset.univ.filter (fun x : P => 0 < v.1 x)).Nonempty := by
  classical
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ x : P, v.1 x = 0 := by
    intro x
    have hnot : ¬ (0 < v.1 x) := by
      intro hpos
      have hmem : x ∈ Finset.univ.filter (fun x : P => 0 < v.1 x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩
      rw [h] at hmem
      exact Finset.notMem_empty x hmem
    exact le_antisymm (not_lt.mp hnot) (v.2.1 x)
  have hsum : ∑ x : P, v.1 x = 0 := Finset.sum_eq_zero fun x _ => hzero x
  linarith [v.2.2.1]

end ChainHelpers

section FinsetRealHelpers

private lemma continuous_finset_inf' {P : Type*} [DecidableEq P]
    {s : Finset P} (hs : s.Nonempty) :
    Continuous (fun μ : P → ℝ => s.inf' hs μ) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      simpa using continuous_apply a
  | cons a t ha ht ih =>
      have heq : (fun μ : P → ℝ => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) μ) =
          fun μ => min (μ a) (t.inf' ht μ) := by
        funext μ
        exact Finset.inf'_cons (α := ℝ) ht μ
      rw [heq]
      exact (continuous_apply a).min ih

private lemma continuous_finset_fold_max {P : Type*} [DecidableEq P] (s : Finset P) :
    Continuous (fun μ : P → ℝ => s.fold max (0 : ℝ) μ) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using continuous_const
  | @insert a t ha ih =>
      have heq : (fun μ : P → ℝ => (insert a t).fold max (0 : ℝ) μ) =
          fun μ => max (μ a) (t.fold max (0 : ℝ) μ) := by
        funext μ
        exact Finset.fold_insert ha
      rw [heq]
      exact (continuous_apply a).max ih

private lemma zero_le_fold_max {P : Type*} [DecidableEq P] (s : Finset P) (μ : P → ℝ) :
    0 ≤ s.fold max (0 : ℝ) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.fold_insert ha]
      exact le_trans ih (le_max_right _ _)

private lemma le_fold_max {P : Type*} [DecidableEq P]
    {s : Finset P} {μ : P → ℝ} {y : P} (hy : y ∈ s) :
    μ y ≤ s.fold max (0 : ℝ) μ := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty y hy).elim
  | @insert a t ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hy with rfl | hyt
      · exact le_max_left _ _
      · exact le_trans (ih hyt) (le_max_right _ _)

private lemma fold_max_le {P : Type*} [DecidableEq P]
    {s : Finset P} {μ : P → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hs : ∀ y ∈ s, μ y ≤ r) :
    s.fold max (0 : ℝ) μ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr0
  | @insert a t ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (hs a (Finset.mem_insert_self a t))
        (ih fun y hy => hs y (Finset.mem_insert_of_mem hy))

private lemma fold_max_eq_zero_or_exists {P : Type*} [DecidableEq P]
    (s : Finset P) (μ : P → ℝ) :
    s.fold max (0 : ℝ) μ = 0 ∨ ∃ y ∈ s, μ y = s.fold max (0 : ℝ) μ := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl rfl
  | @insert a t ha ih =>
      rw [Finset.fold_insert ha]
      rcases le_total (μ a) (t.fold max (0 : ℝ) μ) with hle | hle
      · rw [max_eq_right hle]
        rcases ih with h0 | ⟨y, hy, hy_eq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨y, Finset.mem_insert_of_mem hy, hy_eq⟩
      · rw [max_eq_left hle]
        exact Or.inr ⟨a, Finset.mem_insert_self a t, rfl⟩

end FinsetRealHelpers

section BarycentricSubdivision

variable {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]

private noncomputable def baryFwdFun [DecidableLE P] (v : DerivedPoset P → ℝ) (x : P) : ℝ :=
  ∑ c : DerivedPoset P, if x ∈ c.1 then v c / (c.1.card : ℝ) else 0

private def minIn (μ : P → ℝ) (c : DerivedPoset P) : ℝ :=
  c.1.inf' c.2.1 μ

private def maxOut (μ : P → ℝ) (c : DerivedPoset P) : ℝ :=
  (Finset.univ \ c.1).fold max 0 μ

private noncomputable def baryInvFun (μ : P → ℝ) (c : DerivedPoset P) : ℝ :=
  (c.1.card : ℝ) * max 0 (minIn μ c - maxOut μ c)

private lemma continuous_baryFwdFun [DecidableLE P] : Continuous (baryFwdFun (P := P)) := by
  refine continuous_pi fun x => continuous_finsetSum Finset.univ fun c _ => ?_
  by_cases hx : x ∈ c.1
  · simp only [hx, ↓reduceIte]
    exact (continuous_apply c).div_const _
  · simp only [hx, ↓reduceIte]
    exact continuous_const

private lemma continuous_baryInvFun : Continuous (baryInvFun (P := P)) := by
  refine continuous_pi fun c => continuous_const.mul (continuous_const.max ?_)
  exact (continuous_finset_inf' c.2.1).sub (continuous_finset_fold_max (Finset.univ \ c.1))

private lemma zero_le_maxOut (μ : P → ℝ) (c : DerivedPoset P) : 0 ≤ maxOut μ c :=
  zero_le_fold_max _ _

private lemma le_maxOut {μ : P → ℝ} {c : DerivedPoset P} {y : P} (hy : y ∉ c.1) :
    μ y ≤ maxOut μ c :=
  le_fold_max (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩)

private lemma maxOut_le {μ : P → ℝ} {c : DerivedPoset P} {r : ℝ}
    (hr0 : 0 ≤ r) (h : ∀ y : P, y ∉ c.1 → μ y ≤ r) : maxOut μ c ≤ r :=
  fold_max_le hr0 fun y hy => h y (Finset.mem_sdiff.mp hy).2

private lemma maxOut_eq_zero_or_exists (μ : P → ℝ) (c : DerivedPoset P) :
    maxOut μ c = 0 ∨ ∃ y : P, y ∉ c.1 ∧ μ y = maxOut μ c := by
  rcases fold_max_eq_zero_or_exists (Finset.univ \ c.1) μ with h0 | ⟨y, hy, hy_eq⟩
  · exact Or.inl h0
  · exact Or.inr ⟨y, (Finset.mem_sdiff.mp hy).2, hy_eq⟩

variable [DecidableLE P]

private lemma sum_baryFwdFun (v : DerivedPoset P → ℝ) :
    ∑ x : P, baryFwdFun v x = ∑ c : DerivedPoset P, v c := by
  unfold baryFwdFun
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (c.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr c.2.1)
  field_simp [hcard]

private lemma baryFwdFun_mem_geoReal (v : GeoReal (DerivedPoset P)) :
    baryFwdFun v.1 ∈ GeoReal P := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine Finset.sum_nonneg fun c _ => ?_
    split_ifs
    · exact div_nonneg (v.2.1 c) (Nat.cast_nonneg _)
    · exact le_rfl
  · rw [sum_baryFwdFun, v.2.2.1]
  · intro x y hx hy
    have hterm_nonneg : ∀ (z : P) (c : DerivedPoset P),
        0 ≤ (if z ∈ c.1 then v.1 c / (c.1.card : ℝ) else 0) := by
      intro z c
      split_ifs
      · exact div_nonneg (v.2.1 c) (Nat.cast_nonneg _)
      · exact le_rfl
    have hex : ∀ z : P, 0 < baryFwdFun v.1 z → ∃ c : DerivedPoset P, z ∈ c.1 ∧ 0 < v.1 c := by
      intro z hz
      by_contra hno
      push Not at hno
      have hsum0 : baryFwdFun v.1 z = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hzc : z ∈ c.1
        · have hv0 : v.1 c = 0 := le_antisymm (hno c hzc) (v.2.1 c)
          simp [hzc, hv0]
        · simp [hzc]
      linarith
    rcases hex x hx with ⟨c₁, hx₁, hv₁⟩
    rcases hex y hy with ⟨c₂, hy₂, hv₂⟩
    rcases v.2.2.2 c₁ c₂ hv₁ hv₂ with hle | hle
    · exact c₂.2.2 x (hle hx₁) y hy₂
    · exact c₁.2.2 x hx₁ y (hle hy₂)

private lemma baryFwdFun_baryInvFun_aux :
    ∀ n : ℕ, ∀ (f : P → ℝ),
      (∀ x, 0 ≤ f x) →
      (∀ x y, 0 < f x → 0 < f y → x ≤ y ∨ y ≤ x) →
      (Finset.univ.filter (fun x : P => 0 < f x)).card ≤ n →
      ∀ x : P, baryFwdFun (baryInvFun f) x = f x := by
  intro n
  induction n with
  | zero =>
      intro f hf0 _ hcard x
      have hSempty : Finset.univ.filter (fun z : P => 0 < f z) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hf_zero : ∀ z : P, f z = 0 := by
        intro z
        by_contra hne
        have hpos : 0 < f z := lt_of_le_of_ne (hf0 z) (Ne.symm hne)
        have hmem : z ∈ Finset.univ.filter (fun w : P => 0 < f w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, hpos⟩
        rw [hSempty] at hmem
        exact Finset.notMem_empty z hmem
      rw [hf_zero x]
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs
      · unfold baryInvFun minIn
        rcases c.2.1 with ⟨a, ha⟩
        have hmin0 : c.1.inf' c.2.1 f ≤ 0 := by
          have := Finset.inf'_le (f := f) ha
          rwa [hf_zero a] at this
        have hmax0 : 0 ≤ maxOut f c := zero_le_maxOut f c
        have hdiff : max 0 (c.1.inf' c.2.1 f - maxOut f c) = 0 := max_eq_left (by linarith)
        rw [hdiff, mul_zero, zero_div]
      · rfl
  | succ n ih =>
      intro f hf0 hfch hcard x
      set S : Finset P := Finset.univ.filter (fun z : P => 0 < f z)
      by_cases hSne : S.Nonempty
      · have hSch : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a := fun a ha b hb =>
          hfch a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        let cS : DerivedPoset P := ⟨S, hSne, hSch⟩
        set t : ℝ := S.inf' hSne f
        rcases Finset.exists_mem_eq_inf' hSne f with ⟨z₀, hz₀S, hfz₀⟩
        have hfz₀_eq : f z₀ = t := hfz₀.symm
        have ht_pos : 0 < t := by
          rw [← hfz₀_eq]
          exact (Finset.mem_filter.mp hz₀S).2
        let f' : P → ℝ := fun z => max 0 (f z - t)
        have hf'0 : ∀ z, 0 ≤ f' z := fun z => le_max_left _ _
        have hf'_mem : ∀ z ∈ S, f' z = f z - t := by
          intro z hz
          have hle : t ≤ f z := Finset.inf'_le (f := f) hz
          exact max_eq_right (by linarith)
        have hf'_not_mem : ∀ z, z ∉ S → f' z = 0 := by
          intro z hz
          have hf_eq0 : f z = 0 := by
            have hnot : ¬ (0 < f z) := fun hp => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hp⟩)
            exact le_antisymm (not_lt.mp hnot) (hf0 z)
          dsimp [f']
          rw [hf_eq0]
          exact max_eq_left (by linarith)
        have hf'ch : ∀ a b, 0 < f' a → 0 < f' b → a ≤ b ∨ b ≤ a := by
          intro a b ha hb
          have haS : a ∈ S := by
            by_contra hna; rw [hf'_not_mem a hna] at ha; linarith
          have hbS : b ∈ S := by
            by_contra hnb; rw [hf'_not_mem b hnb] at hb; linarith
          exact hSch a haS b hbS
        have hS'_sub : Finset.univ.filter (fun z : P => 0 < f' z) ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro z hz
            have hpos := (Finset.mem_filter.mp hz).2
            by_contra hnz
            rw [hf'_not_mem z hnz] at hpos
            linarith
          · intro heq
            have hz₀_in : z₀ ∈ Finset.univ.filter (fun z : P => 0 < f' z) := by
              rw [heq]; exact hz₀S
            have hpos := (Finset.mem_filter.mp hz₀_in).2
            rw [hf'_mem z₀ hz₀S, hfz₀_eq, sub_self] at hpos
            linarith
        have hcard' : (Finset.univ.filter (fun z : P => 0 < f' z)).card ≤ n :=
          Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hS'_sub) hcard)
        have hih := ih f' hf'0 hf'ch hcard' x
        -- Compare terms of `baryFwdFun (baryInvFun f) x` and `baryFwdFun (baryInvFun f') x`.
        have hterm_ne : ∀ c : DerivedPoset P, c ≠ cS →
            max 0 (minIn f c - maxOut f c) = max 0 (minIn f' c - maxOut f' c) := by
          intro c hc_ne
          by_cases hsub : c.1 ⊆ S
          · have hssub : c.1 ⊂ S :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hc_ne (Subtype.ext heq)⟩
            rcases Finset.exists_of_ssubset hssub with ⟨w₀, hw₀S, hw₀c⟩
            have hmin_eq : minIn f' c = minIn f c - t := by
              apply le_antisymm
              · rcases Finset.exists_mem_eq_inf' c.2.1 f with ⟨a, ha, hfa⟩
                have hle : minIn f' c ≤ f' a := Finset.inf'_le (f := f') ha
                have hfa' : f a = minIn f c := hfa.symm
                rw [hf'_mem a (hsub ha), hfa'] at hle
                exact hle
              · refine Finset.le_inf' c.2.1 _ fun a ha => ?_
                rw [hf'_mem a (hsub ha)]
                have : minIn f c ≤ f a := Finset.inf'_le (f := f) ha
                linarith
            have hmax_ge_t : t ≤ maxOut f c :=
              le_trans (Finset.inf'_le (f := f) hw₀S) (le_maxOut hw₀c)
            have hmax_eq : maxOut f' c = maxOut f c - t := by
              apply le_antisymm
              · refine maxOut_le (by linarith) fun y hy => ?_
                by_cases hyS : y ∈ S
                · rw [hf'_mem y hyS]
                  have := le_maxOut (μ := f) hy
                  linarith
                · rw [hf'_not_mem y hyS]
                  linarith
              · rcases maxOut_eq_zero_or_exists f c with h0 | ⟨y, hyc, hfy⟩
                · linarith
                · have hyS : y ∈ S := by
                    have hfy_pos : 0 < f y := by linarith
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hfy_pos⟩
                  have hle : f' y ≤ maxOut f' c := le_maxOut hyc
                  rw [hf'_mem y hyS, hfy] at hle
                  exact hle
            rw [hmin_eq, hmax_eq]
            ring_nf
          · rw [Finset.not_subset] at hsub
            rcases hsub with ⟨a, hac, haS⟩
            have hfa0 : f a = 0 := by
              have hnot : ¬ (0 < f a) := fun hp => haS (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩)
              exact le_antisymm (not_lt.mp hnot) (hf0 a)
            have hmin1 : minIn f c ≤ 0 := by
              have := Finset.inf'_le (f := f) hac; rwa [hfa0] at this
            have hmin2 : minIn f' c ≤ 0 := by
              have := Finset.inf'_le (f := f') hac; rwa [hf'_not_mem a haS] at this
            have h1 : max 0 (minIn f c - maxOut f c) = 0 :=
              max_eq_left (by linarith [zero_le_maxOut f c])
            have h2 : max 0 (minIn f' c - maxOut f' c) = 0 :=
              max_eq_left (by linarith [zero_le_maxOut f' c])
            rw [h1, h2]
        have hterm_cS_f : max 0 (minIn f cS - maxOut f cS) = t := by
          have hmax0 : maxOut f cS = 0 := by
            apply le_antisymm _ (zero_le_maxOut f cS)
            refine maxOut_le le_rfl fun y hy => ?_
            have hnot : ¬ (0 < f y) := fun hp => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hp⟩)
            exact not_lt.mp hnot
          have hmin_eq : minIn f cS = t := rfl
          rw [hmin_eq, hmax0, sub_zero, max_eq_right ht_pos.le]
        have hterm_cS_f' : max 0 (minIn f' cS - maxOut f' cS) = 0 := by
          have hmin0 : minIn f' cS ≤ 0 := by
            have : minIn f' cS ≤ f' z₀ := Finset.inf'_le (f := f') hz₀S
            rwa [hf'_mem z₀ hz₀S, hfz₀_eq, sub_self] at this
          exact max_eq_left (by linarith [zero_le_maxOut f' cS])
        have hsimp_term : ∀ (g : P → ℝ) (c : DerivedPoset P),
            (if x ∈ c.1 then baryInvFun g c / (c.1.card : ℝ) else 0) =
            if x ∈ c.1 then max 0 (minIn g c - maxOut g c) else 0 := by
          intro g c
          split_ifs
          · unfold baryInvFun
            have hcard_ne : (c.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr c.2.1)
            field_simp [hcard_ne]
          · rfl
        have hdiff_sum :
            baryFwdFun (baryInvFun f) x - baryFwdFun (baryInvFun f') x =
            if x ∈ S then t else 0 := by
          unfold baryFwdFun
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single cS]
          · rw [hsimp_term f cS, hsimp_term f' cS, hterm_cS_f, hterm_cS_f']
            split_ifs <;> simp
          · intro c _ hc_ne
            rw [hsimp_term f c, hsimp_term f' c, hterm_ne c hc_ne, sub_self]
          · intro hnot
            exact (hnot (Finset.mem_univ cS)).elim
        rw [hih] at hdiff_sum
        by_cases hxS : x ∈ S
        · rw [if_pos hxS, hf'_mem x hxS] at hdiff_sum
          linarith
        · rw [if_neg hxS, hf'_not_mem x hxS] at hdiff_sum
          have hfx0 : f x = 0 := by
            have hnot : ¬ (0 < f x) := fun hp => hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp⟩)
            exact le_antisymm (not_lt.mp hnot) (hf0 x)
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        have hcard0 : (Finset.univ.filter (fun z : P => 0 < f z)).card ≤ n := by
          change S.card ≤ n
          rw [hSne]; simp
        exact ih f hf0 hfch hcard0 x

private lemma baryFwdFun_baryInvFun (μ : GeoReal P) :
    baryFwdFun (baryInvFun μ.1) = μ.1 := by
  funext x
  exact baryFwdFun_baryInvFun_aux (Fintype.card P) μ.1 μ.2.1 μ.2.2.2
    (Finset.card_le_univ _) x

private lemma baryInvFun_mem_geoReal (μ : GeoReal P) :
    baryInvFun μ.1 ∈ GeoReal (DerivedPoset P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  · rw [← sum_baryFwdFun, baryFwdFun_baryInvFun μ, μ.2.2.1]
  · intro c₁ c₂ h₁ h₂
    have hpos₁ : maxOut μ.1 c₁ < minIn μ.1 c₁ := by
      unfold baryInvFun at h₁
      have hcard_pos : (0 : ℝ) < (c₁.1.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr c₁.2.1)
      have hm : 0 < max 0 (minIn μ.1 c₁ - maxOut μ.1 c₁) := by nlinarith
      by_contra hle
      rw [max_eq_left (by linarith)] at hm
      linarith
    have hpos₂ : maxOut μ.1 c₂ < minIn μ.1 c₂ := by
      unfold baryInvFun at h₂
      have hcard_pos : (0 : ℝ) < (c₂.1.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr c₂.2.1)
      have hm : 0 < max 0 (minIn μ.1 c₂ - maxOut μ.1 c₂) := by nlinarith
      by_contra hle
      rw [max_eq_left (by linarith)] at hm
      linarith
    by_contra hnot
    push Not at hnot
    have h1 : ¬ (c₁.1 ⊆ c₂.1) := hnot.1
    have h2 : ¬ (c₂.1 ⊆ c₁.1) := hnot.2
    rcases Finset.not_subset.mp h1 with ⟨x, hx₁, hx₂⟩
    rcases Finset.not_subset.mp h2 with ⟨y, hy₂, hy₁⟩
    have hxy : μ.1 y < μ.1 x :=
      lt_of_le_of_lt (le_maxOut hy₁) (lt_of_lt_of_le hpos₁ (Finset.inf'_le (f := μ.1) hx₁))
    have hyx : μ.1 x < μ.1 y :=
      lt_of_le_of_lt (le_maxOut hx₂) (lt_of_lt_of_le hpos₂ (Finset.inf'_le (f := μ.1) hy₂))
    linarith

private lemma baryInvFun_baryFwdFun (v : GeoReal (DerivedPoset P)) :
    baryInvFun (baryFwdFun v.1) = v.1 := by
  funext c
  set μ := baryFwdFun v.1
  set D : Finset (DerivedPoset P) := Finset.univ.filter (fun d => 0 < v.1 d)
  have hD_ch : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≤ d₂ ∨ d₂ ≤ d₁ := fun d₁ h₁ d₂ h₂ =>
    v.2.2.2 d₁ d₂ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hμ_eq : ∀ x : P, μ x = ∑ d ∈ D, if x ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0 := by
    intro x
    unfold μ baryFwdFun
    symm
    refine Finset.sum_subset (Finset.subset_univ D) fun d _ hd => ?_
    have hv0 : v.1 d = 0 := by
      have hnot : ¬ (0 < v.1 d) := fun hp => hd (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hp⟩)
      exact le_antisymm (not_lt.mp hnot) (v.2.1 d)
    simp [hv0]
  have hterm_nn : ∀ d : DerivedPoset P, 0 ≤ v.1 d / (d.1.card : ℝ) := fun d =>
    div_nonneg (v.2.1 d) (Nat.cast_nonneg _)
  set Dsup : Finset (DerivedPoset P) := D.filter (fun d => c.1 ⊂ d.1)
  have hDsup_sum_le : ∀ x ∈ c.1, ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ) ≤ μ x := by
    intro x hx
    rw [hμ_eq x]
    have hsub : Dsup ⊆ D := Finset.filter_subset _ _
    calc ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ)
        = ∑ d ∈ Dsup, if x ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hcd : c.1 ⊂ d.1 := (Finset.mem_filter.mp hd).2
          rw [if_pos (hcd.subset hx)]
      _ ≤ ∑ d ∈ D, if x ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by
            split_ifs
            · exact hterm_nn d
            · exact le_rfl
  have hDsup_le_maxOut : ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ) ≤ maxOut μ c := by
    by_cases hne : Dsup.Nonempty
    · have hch_sup : ∀ d₁ ∈ Dsup, ∀ d₂ ∈ Dsup, d₁ ≤ d₂ ∨ d₂ ≤ d₁ := fun d₁ h₁ d₂ h₂ =>
        hD_ch d₁ (Finset.mem_filter.mp h₁).1 d₂ (Finset.mem_filter.mp h₂).1
      rcases chain_exists_min hne hch_sup with ⟨dmin, hdmin, hdmin_le⟩
      have hssub : c.1 ⊂ dmin.1 := (Finset.mem_filter.mp hdmin).2
      rcases Finset.exists_of_ssubset hssub with ⟨y₀, hy₀_dmin, hy₀_c⟩
      have hle_y₀ : ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ) ≤ μ y₀ := by
        rw [hμ_eq y₀]
        calc ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ)
            = ∑ d ∈ Dsup, if y₀ ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun d hd => ?_
              rw [if_pos (hdmin_le d hd hy₀_dmin)]
          _ ≤ ∑ d ∈ D, if y₀ ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => by
                split_ifs
                · exact hterm_nn d
                · exact le_rfl
      exact le_trans hle_y₀ (le_maxOut hy₀_c)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      exact zero_le_maxOut μ c
  by_cases hvc : 0 < v.1 c
  · have hcD : c ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hvc⟩
    have hD_split : ∀ d ∈ D, d.1 ⊂ c.1 ∨ d = c ∨ c.1 ⊂ d.1 := by
      intro d hd
      rcases hD_ch d hd c hcD with hle | hle
      · by_cases heq : d = c
        · exact Or.inr (Or.inl heq)
        · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hle, fun h => heq (Subtype.ext h)⟩)
      · by_cases heq : d = c
        · exact Or.inr (Or.inl heq)
        · exact Or.inr (Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hle, fun h => heq (Subtype.ext h.symm)⟩))
    have hmaxOut_eq : maxOut μ c = ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ) := by
      apply le_antisymm _ hDsup_le_maxOut
      refine maxOut_le (Finset.sum_nonneg fun d _ => hterm_nn d) fun y hyc => ?_
      rw [hμ_eq y]
      have hsub_le : ∑ d ∈ D, (if y ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0) =
          ∑ d ∈ Dsup, if y ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
        have hny : y ∉ d.1 := by
          intro hyd
          rcases hD_split d hd with hlt | rfl | hgt
          · exact hyc (hlt.subset hyd)
          · exact hyc hyd
          · exact hnot (Finset.mem_filter.mpr ⟨hd, hgt⟩)
        simp [hny]
      rw [hsub_le]
      refine Finset.sum_le_sum fun d _ => ?_
      split_ifs
      · exact le_rfl
      · exact hterm_nn d
    have hminIn_eq : minIn μ c = v.1 c / (c.1.card : ℝ) + ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ) := by
      apply le_antisymm
      · set Dsub : Finset (DerivedPoset P) := D.filter (fun d => d.1 ⊂ c.1)
        have hx₀ : ∃ x₀ ∈ c.1, ∀ d ∈ Dsub, x₀ ∉ d.1 := by
          by_cases hne : Dsub.Nonempty
          · have hch_sub : ∀ d₁ ∈ Dsub, ∀ d₂ ∈ Dsub, d₁ ≤ d₂ ∨ d₂ ≤ d₁ := fun d₁ h₁ d₂ h₂ =>
              hD_ch d₁ (Finset.mem_filter.mp h₁).1 d₂ (Finset.mem_filter.mp h₂).1
            rcases chain_exists_max hne hch_sub with ⟨dmax, hdmax, hdmax_ge⟩
            rcases Finset.exists_of_ssubset (Finset.mem_filter.mp hdmax).2 with ⟨x₀, hx₀c, hx₀d⟩
            exact ⟨x₀, hx₀c, fun d hd hmem => hx₀d (hdmax_ge d hd hmem)⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            rcases c.2.1 with ⟨x₀, hx₀c⟩
            exact ⟨x₀, hx₀c, fun d hd => by rw [hne] at hd; exact (Finset.notMem_empty d hd).elim⟩
        rcases hx₀ with ⟨x₀, hx₀c, hx₀_not⟩
        refine le_trans (Finset.inf'_le (f := μ) hx₀c) ?_
        rw [hμ_eq x₀]
        have hdisj : c ∉ Dsup := fun hc => (Finset.mem_filter.mp hc).2.ne rfl
        have hsub_eq : ∑ d ∈ D, (if x₀ ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0) =
            ∑ d ∈ insert c Dsup, if x₀ ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0 := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | hds
            · exact hcD
            · exact (Finset.mem_filter.mp hds).1
          · intro d hd hnot
            rcases hD_split d hd with hlt | rfl | hgt
            · have hnx : x₀ ∉ d.1 := hx₀_not d (Finset.mem_filter.mpr ⟨hd, hlt⟩)
              simp [hnx]
            · exact (hnot (Finset.mem_insert_self d Dsup)).elim
            · exact (hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hd, hgt⟩))).elim
        rw [hsub_eq, Finset.sum_insert hdisj, if_pos hx₀c]
        have hsum_sup : (∑ d ∈ Dsup, if x₀ ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0) =
            ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [if_pos ((Finset.mem_filter.mp hd).2.subset hx₀c)]
        rw [hsum_sup]
      · refine Finset.le_inf' c.2.1 _ fun x hx => ?_
        rw [hμ_eq x]
        have hdisj : c ∉ Dsup := fun hc => (Finset.mem_filter.mp hc).2.ne rfl
        calc v.1 c / (c.1.card : ℝ) + ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ)
            = ∑ d ∈ insert c Dsup, if x ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0 := by
              rw [Finset.sum_insert hdisj, if_pos hx]
              congr 1
              refine Finset.sum_congr rfl fun d hd => ?_
              rw [if_pos ((Finset.mem_filter.mp hd).2.subset hx)]
          _ ≤ ∑ d ∈ D, if x ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.insert_subset hcD (Finset.filter_subset _ _)) fun d _ _ => by
                  split_ifs
                  · exact hterm_nn d
                  · exact le_rfl
    unfold baryInvFun
    rw [hminIn_eq, hmaxOut_eq]
    have hdiff : v.1 c / (c.1.card : ℝ) + ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ) -
        ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ) = v.1 c / (c.1.card : ℝ) := by ring
    rw [hdiff, max_eq_right (hterm_nn c)]
    have hcard_ne : (c.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr c.2.1)
    field_simp [hcard_ne]
  · have hvc0 : v.1 c = 0 := le_antisymm (not_lt.mp hvc) (v.2.1 c)
    rw [hvc0]
    unfold baryInvFun
    suffices hle : minIn μ c ≤ maxOut μ c by
      rw [max_eq_left (by linarith), mul_zero]
    set Drest : Finset (DerivedPoset P) := D.filter (fun d => ¬ (c.1 ⊆ d.1))
    by_cases hne : Drest.Nonempty
    · have hch_rest : ∀ d₁ ∈ Drest, ∀ d₂ ∈ Drest, d₁ ≤ d₂ ∨ d₂ ≤ d₁ := fun d₁ h₁ d₂ h₂ =>
        hD_ch d₁ (Finset.mem_filter.mp h₁).1 d₂ (Finset.mem_filter.mp h₂).1
      rcases chain_exists_max hne hch_rest with ⟨dmax, hdmax, hdmax_ge⟩
      have hnsub : ¬ (c.1 ⊆ dmax.1) := (Finset.mem_filter.mp hdmax).2
      rcases Finset.not_subset.mp hnsub with ⟨x₀, hx₀c, hx₀d⟩
      have hμx₀ : μ x₀ = ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ) := by
        rw [hμ_eq x₀]
        have hsub_eq : ∑ d ∈ D, (if x₀ ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0) =
            ∑ d ∈ Dsup, if x₀ ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
          have hnx : x₀ ∉ d.1 := by
            intro hx₀_in
            by_cases hcd : c.1 ⊆ d.1
            · have hne_dc : c.1 ≠ d.1 := by
                intro heq
                have hdc : d = c := Subtype.ext heq.symm
                subst hdc
                have := (Finset.mem_filter.mp hd).2
                linarith
              exact hnot (Finset.mem_filter.mpr ⟨hd, Finset.ssubset_iff_subset_ne.mpr ⟨hcd, hne_dc⟩⟩)
            · exact hx₀d (hdmax_ge d (Finset.mem_filter.mpr ⟨hd, hcd⟩) hx₀_in)
          simp [hnx]
        rw [hsub_eq]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [if_pos ((Finset.mem_filter.mp hd).2.subset hx₀c)]
      exact le_trans (Finset.inf'_le (f := μ) hx₀c) (hμx₀ ▸ hDsup_le_maxOut)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hD_eq_Dsup : D = Dsup := by
        ext d
        simp only [Dsup, Finset.mem_filter]
        refine ⟨fun hd => ⟨hd, ?_⟩, And.left⟩
        have hcd : c.1 ⊆ d.1 := by
          by_contra hnc
          have hmem : d ∈ Drest := Finset.mem_filter.mpr ⟨hd, hnc⟩
          rw [hne] at hmem
          exact Finset.notMem_empty d hmem
        have hne_cd : c.1 ≠ d.1 := by
          intro heq
          have hdc : d = c := Subtype.ext heq.symm
          have := (Finset.mem_filter.mp hd).2
          rw [hdc] at this
          linarith
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hcd, hne_cd⟩
      rcases c.2.1 with ⟨x₀, hx₀c⟩
      have hμx₀ : μ x₀ = ∑ d ∈ Dsup, v.1 d / (d.1.card : ℝ) := by
        rw [hμ_eq x₀, hD_eq_Dsup]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [if_pos ((Finset.mem_filter.mp hd).2.subset hx₀c)]
      exact le_trans (Finset.inf'_le (f := μ) hx₀c) (hμx₀ ▸ hDsup_le_maxOut)

private noncomputable def baryHomeo : GeoReal (DerivedPoset P) ≃ₜ GeoReal P where
  toFun v := ⟨baryFwdFun v.1, baryFwdFun_mem_geoReal v⟩
  invFun μ := ⟨baryInvFun μ.1, baryInvFun_mem_geoReal μ⟩
  left_inv v := Subtype.ext (baryInvFun_baryFwdFun v)
  right_inv μ := Subtype.ext (baryFwdFun_baryInvFun μ)
  continuous_toFun := (continuous_baryFwdFun.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_baryInvFun.comp continuous_subtype_val).subtype_mk _

private lemma barycentric_isSubdivisionMap {π : DerivedPoset P → P}
    (hπ : IsBarycentricMap π) : IsSubdivisionMap π := by
  refine ⟨isBarycentricMap_monotone hπ, baryHomeo, ?_⟩
  intro q v
  constructor
  · intro hv y hy
    change 0 < baryFwdFun v.1 y at hy
    have hex : ∃ c : DerivedPoset P, y ∈ c.1 ∧ 0 < v.1 c := by
      by_contra hno
      push Not at hno
      have h0 : baryFwdFun v.1 y = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hyc : y ∈ c.1
        · have hv0 : v.1 c = 0 := le_antisymm (hno c hyc) (v.2.1 c)
          simp [hyc, hv0]
        · simp [hyc]
      linarith
    rcases hex with ⟨c, hyc, hvc⟩
    exact le_trans ((hπ c).2 y hyc) (hv c hvc)
  · intro hw c hvc
    apply hw (π c)
    change 0 < baryFwdFun v.1 (π c)
    unfold baryFwdFun
    have hterm_pos : 0 < v.1 c / (c.1.card : ℝ) :=
      div_pos hvc (Nat.cast_pos.mpr (Finset.card_pos.mpr c.2.1))
    have hle : (if π c ∈ c.1 then v.1 c / (c.1.card : ℝ) else 0) ≤
        ∑ d : DerivedPoset P, if π c ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0 := by
      refine Finset.single_le_sum (f := fun d : DerivedPoset P =>
        if π c ∈ d.1 then v.1 d / (d.1.card : ℝ) else 0) (fun d _ => ?_) (Finset.mem_univ c)
      split_ifs
      · exact div_nonneg (v.2.1 d) (Nat.cast_nonneg _)
      · exact le_rfl
    rw [if_pos (hπ c).1] at hle
    linarith

end BarycentricSubdivision

section PullbackTheorems

private noncomputable def subposetGeoHomeo {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableEq P] (S : Set P) [DecidablePred (· ∈ S)] :
    GeoReal {a : P // a ∈ S} ≃ₜ {v : GeoReal P // ∀ a : P, 0 < v.1 a → a ∈ S} where
  toFun w :=
    ⟨⟨fun a => if ha : a ∈ S then w.1 ⟨a, ha⟩ else 0, by
      refine ⟨?_, ?_, ?_⟩
      · intro a
        dsimp only
        split_ifs
        · exact w.2.1 _
        · exact le_rfl
      · have hsum : (∑ a : P, if ha : a ∈ S then w.1 ⟨a, ha⟩ else 0) =
            ∑ a : {a : P // a ∈ S}, w.1 a := by
          have hfilt : (∑ a : P, if ha : a ∈ S then w.1 ⟨a, ha⟩ else 0) =
              ∑ a ∈ Finset.univ.filter (fun a : P => a ∈ S),
                if ha : a ∈ S then w.1 ⟨a, ha⟩ else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
            have hna : a ∉ S := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
            simp [hna]
          rw [hfilt]
          symm
          refine Finset.sum_nbij (fun a : {a : P // a ∈ S} => a.1) ?_ ?_ ?_ ?_
          · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, a.2⟩
          · intro a₁ _ a₂ _ h; exact Subtype.ext h
          · intro a ha
            have haS : a ∈ S := (Finset.mem_filter.mp ha).2
            exact ⟨⟨a, haS⟩, Finset.mem_univ _, rfl⟩
          · intro a _; simp [a.2]
        rw [hsum, w.2.2.1]
      · intro a b ha hb
        have haS : a ∈ S := by
          by_contra hna; simp [hna] at ha
        have hbS : b ∈ S := by
          by_contra hnb; simp [hnb] at hb
        simp only [haS, hbS, ↓reduceDIte] at ha hb
        exact w.2.2.2 ⟨a, haS⟩ ⟨b, hbS⟩ ha hb⟩, by
      intro a ha
      by_contra hna
      simp [hna] at ha⟩
  invFun v :=
    ⟨fun a => v.1.1 a.1, by
      refine ⟨fun a => v.1.2.1 a.1, ?_, fun a b ha hb => v.1.2.2.2 a.1 b.1 ha hb⟩
      have hsum : (∑ a : {a : P // a ∈ S}, v.1.1 a.1) = ∑ a : P, v.1.1 a := by
        have h1 : (∑ a : {a : P // a ∈ S}, v.1.1 a.1) =
            ∑ a ∈ Finset.univ.filter (fun a : P => a ∈ S), v.1.1 a := by
          refine Finset.sum_nbij (fun a : {a : P // a ∈ S} => a.1) ?_ ?_ ?_ ?_
          · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, a.2⟩
          · intro a₁ _ a₂ _ h; exact Subtype.ext h
          · intro a ha
            have haS : a ∈ S := (Finset.mem_filter.mp ha).2
            exact ⟨⟨a, haS⟩, Finset.mem_univ _, rfl⟩
          · intro a _; rfl
        rw [h1]
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
        have hna : a ∉ S := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        have hnotpos : ¬ (0 < v.1.1 a) := fun hp => hna (v.2 a hp)
        exact le_antisymm (not_lt.mp hnotpos) (v.1.2.1 a)
      rw [hsum, v.1.2.2.1]⟩
  left_inv w := by
    ext a
    simp [a.2]
  right_inv v := by
    ext a
    by_cases ha : a ∈ S
    · simp [ha]
    · simp only [ha, ↓reduceDIte]
      have hnotpos : ¬ (0 < v.1.1 a) := fun hp => ha (v.2 a hp)
      exact (le_antisymm (not_lt.mp hnotpos) (v.1.2.1 a)).symm
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_pi fun a => ?_
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceDIte]
      exact (continuous_apply (⟨a, ha⟩ : {x : P // x ∈ S})).comp continuous_subtype_val
    · simp only [ha, ↓reduceDIte]
      exact continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun a => ?_
    exact (continuous_apply a.1).comp (continuous_subtype_val.comp continuous_subtype_val)

private lemma pullback_of_respectsSubcomplex {P Q : Type*}
    [Fintype P] [PartialOrder P] [DecidableEq P]
    [Fintype Q] [PartialOrder Q] [DecidableEq Q]
    (f : P → Q) (U : Set Q) [DecidablePred (· ∈ U)]
    (hf : Monotone f) (h : GeoReal P ≃ₜ GeoReal Q)
    (hh : IsSubdivisionHomeo f h) (hU : RespectsSubcomplex f U h) :
    IsSubdivisionMap (PullbackMap f U) := by
  refine ⟨fun a b hab => hf hab, ?_⟩
  let eP := subposetGeoHomeo {a : P | f a ∈ U}
  let eQ := subposetGeoHomeo U
  let hSub : {v : GeoReal P // ∀ a : P, 0 < v.1 a → f a ∈ U} ≃ₜ
      {w : GeoReal Q // ∀ b : Q, 0 < w.1 b → b ∈ U} :=
    { toFun := fun v => ⟨h v.1, (hU v.1).mp v.2⟩
      invFun := fun w => ⟨h.symm w.1, by
        have hEq := hU (h.symm w.1)
        rw [h.apply_symm_apply] at hEq
        exact hEq.mpr w.2⟩
      left_inv := fun v => Subtype.ext (h.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (h.apply_symm_apply w.1)
      continuous_toFun := Continuous.subtype_mk (h.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (h.symm.continuous.comp continuous_subtype_val) (fun w => by
        have hEq := hU (h.symm w.1)
        rw [h.apply_symm_apply] at hEq
        exact hEq.mpr w.2) }
  refine ⟨eP.trans (hSub.trans eQ.symm), ?_⟩
  intro q w
  have h1 : (∀ x : {a : P // f a ∈ U}, 0 < w.1 x → PullbackMap f U x ≤ q) ↔
      (∀ a : P, 0 < (eP w).1.1 a → f a ≤ q.1) := by
    constructor
    · intro h' a ha
      have haU : f a ∈ U := (eP w).2 a ha
      have hwa : 0 < w.1 ⟨a, haU⟩ := by
        change 0 < (if ha' : f a ∈ U then w.1 ⟨a, ha'⟩ else 0) at ha
        simpa [haU] using ha
      exact h' ⟨a, haU⟩ hwa
    · intro h' x hx
      apply h' x.1
      change 0 < (if ha' : f x.1 ∈ U then w.1 ⟨x.1, ha'⟩ else 0)
      simpa [x.2] using hx
  have h2 : (∀ y : {b : Q // b ∈ U}, 0 < ((eP.trans (hSub.trans eQ.symm)) w).1 y → y ≤ q) ↔
      (∀ b : Q, 0 < (h (eP w).1).1 b → b ≤ q.1) := by
    constructor
    · intro h' b hb
      have hbU : b ∈ U := (hU (eP w).1).mp (eP w).2 b hb
      exact h' ⟨b, hbU⟩ hb
    · intro h' y hy
      exact h' y.1 hy
  rw [h1, h2]
  exact hh q.1 (eP w).1

private lemma pullback_of_orderIdeal {P Q : Type*}
    [Fintype P] [PartialOrder P] [DecidableEq P]
    [Fintype Q] [PartialOrder Q] [DecidableEq Q]
    (f : P → Q) (U : Set Q) [DecidablePred (· ∈ U)]
    (hf : IsSubdivisionMap f) (hU : IsOrderIdeal U) :
    IsSubdivisionMap (PullbackMap f U) := by
  rcases hf with ⟨hmono, h, hh⟩
  refine pullback_of_respectsSubcomplex f U hmono h hh ?_
  intro v
  have hL : (∀ x : P, 0 < v.1 x → f x ∈ U) ↔ ∃ u ∈ U, ∀ x : P, 0 < v.1 x → f x ≤ u := by
    constructor
    · intro hv
      set S := Finset.univ.filter (fun x : P => 0 < v.1 x)
      have hSne : S.Nonempty := geoReal_support_nonempty v
      have hSch : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a := fun a ha b hb =>
        v.2.2.2 a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      rcases chain_exists_max hSne hSch with ⟨m, hmS, hmax⟩
      have hm_pos : 0 < v.1 m := (Finset.mem_filter.mp hmS).2
      refine ⟨f m, hv m hm_pos, fun x hx => ?_⟩
      exact hmono (hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
    · rintro ⟨u, huU, hle⟩ x hx
      exact hU (hle x hx) huU
  have hR : (∀ y : Q, 0 < (h v).1 y → y ∈ U) ↔ ∃ u ∈ U, ∀ y : Q, 0 < (h v).1 y → y ≤ u := by
    constructor
    · intro hw
      set T := Finset.univ.filter (fun y : Q => 0 < (h v).1 y)
      have hTne : T.Nonempty := geoReal_support_nonempty (h v)
      have hTch : ∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a := fun a ha b hb =>
        (h v).2.2.2 a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      rcases chain_exists_max hTne hTch with ⟨m, hmT, hmax⟩
      have hm_pos : 0 < (h v).1 m := (Finset.mem_filter.mp hmT).2
      refine ⟨m, hw m hm_pos, fun y hy => ?_⟩
      exact hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
    · rintro ⟨u, huU, hle⟩ y hy
      exact hU (hle y hy) huU
  rw [hL, hR]
  constructor
  · rintro ⟨u, huU, hle⟩
    exact ⟨u, huU, (hh u v).mp hle⟩
  · rintro ⟨u, huU, hle⟩
    exact ⟨u, huU, (hh u v).mpr hle⟩

private lemma pullback_of_orderIso {P Q : Type*}
    [Fintype P] [PartialOrder P] [DecidableEq P]
    [Fintype Q] [PartialOrder Q] [DecidableEq Q]
    (f : P → Q) (U : Set Q) [DecidablePred (· ∈ U)]
    (hf : Monotone f)
    (hiso : ∃ e : {a : P // f a ∈ U} ≃o {b : Q // b ∈ U}, ∀ x, e x = PullbackMap f U x) :
    IsSubdivisionMap (PullbackMap f U) := by
  rcases hiso with ⟨e, he⟩
  refine ⟨fun a b hab => hf hab, ?_⟩
  let h : GeoReal {a : P // f a ∈ U} ≃ₜ GeoReal {b : Q // b ∈ U} :=
    { toFun := fun v => ⟨fun y => v.1 (e.symm y), by
        refine ⟨fun y => v.2.1 _, ?_, fun y₁ y₂ h₁ h₂ => ?_⟩
        · have hsum : (∑ y : {b : Q // b ∈ U}, v.1 (e.symm y)) =
              ∑ x : {a : P // f a ∈ U}, v.1 x :=
            Equiv.sum_comp e.symm.toEquiv v.1
          rw [hsum, v.2.2.1]
        · rcases v.2.2.2 (e.symm y₁) (e.symm y₂) h₁ h₂ with hle | hle
          · exact Or.inl (e.symm.le_iff_le.mp hle)
          · exact Or.inr (e.symm.le_iff_le.mp hle)⟩
      invFun := fun w => ⟨fun x => w.1 (e x), by
        refine ⟨fun x => w.2.1 _, ?_, fun x₁ x₂ h₁ h₂ => ?_⟩
        · have hsum : (∑ x : {a : P // f a ∈ U}, w.1 (e x)) =
              ∑ y : {b : Q // b ∈ U}, w.1 y :=
            Equiv.sum_comp e.toEquiv w.1
          rw [hsum, w.2.2.1]
        · rcases w.2.2.2 (e x₁) (e x₂) h₁ h₂ with hle | hle
          · exact Or.inl (e.le_iff_le.mp hle)
          · exact Or.inr (e.le_iff_le.mp hle)⟩
      left_inv := fun v => by ext x; simp
      right_inv := fun w => by ext y; simp
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun y => ?_) _
        exact (continuous_apply (e.symm y)).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun x => ?_) _
        exact (continuous_apply (e x)).comp continuous_subtype_val }
  refine ⟨h, ?_⟩
  intro q v
  constructor
  · intro hv y hy
    have h1 := hv (e.symm y) hy
    rw [← he (e.symm y), e.apply_symm_apply] at h1
    exact h1
  · intro hw x hx
    rw [← he x]
    apply hw (e x)
    change 0 < v.1 (e.symm (e x))
    simpa using hx

end PullbackTheorems

section OneSimplexCounterexample

private lemma one_simplex_counterexample :
    ∃ π : DerivedPoset {s : Finset (Fin 2) // s.Nonempty} → {s : Finset (Fin 2) // s.Nonempty},
      IsBarycentricMap π ∧
      IsSubdivisionMap π ∧
      ¬ IsOrderIdeal ({q : {s : Finset (Fin 2) // s.Nonempty} | q.1 = Finset.univ}) ∧
      ¬ IsSubdivisionMap
          (PullbackMap π {q : {s : Finset (Fin 2) // s.Nonempty} | q.1 = Finset.univ}) := by
  let Q := {s : Finset (Fin 2) // s.Nonempty}
  let U : Set Q := {q : Q | q.1 = Finset.univ}
  rcases exists_barycentricMap Q with ⟨π, hπ⟩
  refine ⟨π, hπ, barycentric_isSubdivisionMap hπ, ?_, ?_⟩
  · intro hId
    let a : Q := ⟨{0}, Finset.singleton_nonempty 0⟩
    let c : Q := ⟨Finset.univ, ⟨0, Finset.mem_univ 0⟩⟩
    have hac : a ≤ c := Finset.subset_univ _
    have hcU : c ∈ U := rfl
    have haU : a ∈ U := hId hac hcU
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by
      change ({0} : Finset (Fin 2)) = Finset.univ at haU
      rw [haU]
      exact Finset.mem_univ 1
    simp at h1
  · rintro ⟨_, h, _⟩
    let a : Q := ⟨{0}, Finset.singleton_nonempty 0⟩
    let c : Q := ⟨Finset.univ, ⟨0, Finset.mem_univ 0⟩⟩
    have hac : a ≤ c := Finset.subset_univ _
    let d₁ : DerivedPoset Q :=
      ⟨{c}, Finset.singleton_nonempty c, fun x hx y hy => by
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact Or.inl le_rfl⟩
    let d₂ : DerivedPoset Q :=
      ⟨{a, c}, ⟨a, Finset.mem_insert_self a {c}⟩, fun x hx y hy => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact Or.inl le_rfl
          · rw [Finset.mem_singleton.mp hy']; exact Or.inl hac
        · rw [Finset.mem_singleton.mp hx']
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact Or.inr hac
          · rw [Finset.mem_singleton.mp hy']; exact Or.inl le_rfl⟩
    have hπ₁ : π d₁ = c := Finset.mem_singleton.mp (hπ d₁).1
    have hπ₂ : π d₂ = c := by
      have hge : c ≤ π d₂ := (hπ d₂).2 c (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
      have hle : π d₂ ≤ c := Finset.subset_univ _
      exact le_antisymm hle hge
    have hd₁U : π d₁ ∈ U := by change (π d₁).1 = Finset.univ; rw [hπ₁]
    have hd₂U : π d₂ ∈ U := by change (π d₂).1 = Finset.univ; rw [hπ₂]
    let x₁ : {d : DerivedPoset Q // π d ∈ U} := ⟨d₁, hd₁U⟩
    let x₂ : {d : DerivedPoset Q // π d ∈ U} := ⟨d₂, hd₂U⟩
    have hx_ne : x₁ ≠ x₂ := by
      intro heq
      have h12 : d₁.1 = d₂.1 := congrArg (fun z => z.1.1) heq
      have ha_in : a ∈ d₁.1 := by
        rw [h12]
        exact Finset.mem_insert_self a {c}
      have ha_eq_c : a = c := Finset.mem_singleton.mp ha_in
      have h1 : (1 : Fin 2) ∈ a.1 := by
        rw [ha_eq_c]
        exact Finset.mem_univ 1
      simp [a] at h1
    let v₁ : GeoReal {d : DerivedPoset Q // π d ∈ U} :=
      ⟨fun x => if x = x₁ then 1 else 0, by
        refine ⟨fun x => by dsimp only; split_ifs <;> norm_num, by simp, fun x y hx hy => ?_⟩
        have hx' : x = x₁ := by by_contra hne; simp [hne] at hx
        have hy' : y = x₁ := by by_contra hne; simp [hne] at hy
        subst hx'; subst hy'; exact Or.inl le_rfl⟩
    let v₂ : GeoReal {d : DerivedPoset Q // π d ∈ U} :=
      ⟨fun x => if x = x₂ then 1 else 0, by
        refine ⟨fun x => by dsimp only; split_ifs <;> norm_num, by simp, fun x y hx hy => ?_⟩
        have hx' : x = x₂ := by by_contra hne; simp [hne] at hx
        have hy' : y = x₂ := by by_contra hne; simp [hne] at hy
        subst hx'; subst hy'; exact Or.inl le_rfl⟩
    have hv_ne : v₁ ≠ v₂ := by
      intro heq
      have hval : v₁.1 x₁ = v₂.1 x₁ := congrArg (fun z => z.1 x₁) heq
      simp [v₁, v₂, hx_ne] at hval
    have hsubsing : ∀ w₁ w₂ : GeoReal {q : Q // q ∈ U}, w₁ = w₂ := by
      intro w₁ w₂
      ext y
      have huniq : ∀ z : {q : Q // q ∈ U}, z = y := fun z =>
        Subtype.ext (Subtype.ext (z.2.trans y.2.symm))
      have hw₁ : w₁.1 y = 1 := by
        have := w₁.2.2.1
        rw [Finset.sum_eq_single y (fun z _ hz => (hz (huniq z)).elim)
          (fun hy => (hy (Finset.mem_univ y)).elim)] at this
        exact this
      have hw₂ : w₂.1 y = 1 := by
        have := w₂.2.2.1
        rw [Finset.sum_eq_single y (fun z _ hz => (hz (huniq z)).elim)
          (fun hy => (hy (Finset.mem_univ y)).elim)] at this
        exact this
      rw [hw₁, hw₂]
    exact hv_ne (h.injective (hsubsing (h v₁) (h v₂)))

end OneSimplexCounterexample

end MO465890Proof

theorem OMA.solution : type_of% @OMA.S_mo_465890.main := by
  refine ⟨?_, ?_, ?_, MO465890Proof.one_simplex_counterexample⟩
  · intro P _ _ _ _
    exact ⟨MO465890Proof.exists_barycentricMap P,
      fun π hπ => MO465890Proof.barycentric_isSubdivisionMap hπ⟩
  · intro P Q _ _ _ _ _ _ f U _ hf hU
    exact MO465890Proof.pullback_of_orderIdeal f U hf hU
  · intro P Q _ _ _ _ _ _ f U _ hmono
    exact ⟨fun h hh hU => MO465890Proof.pullback_of_respectsSubcomplex f U hmono h hh hU,
      fun hiso => MO465890Proof.pullback_of_orderIso f U hmono hiso⟩
