import OMAStatements.S_mo_215798

/-!
# Solution to MathOverflow 215798: A colimit for domination of continuous functions at infinity

We prove all five parts of `OMA.S_mo_215798.main`:
1. Any function continuous on an open ray `(s, ∞)` agrees on `[n, ∞)` with a globally
   continuous function `x ↦ f (max x n)` for any natural `n > s`.
2. Asymptotic domination `f =O[atTop] g` is equivalent to finiteness of both `liminf` and
   `limsup` of the extended-real ratio `ratio (f x) (g x)` as `x → ∞`.
3. The strictly positive continuous functions `1` and `x ↦ exp (x * sin x)` are incomparable
   under domination at infinity.
4. The maps `inclusion n : Stage (some n) →o Stage none` form a cocone over `transition`.
5. `Stage none` with `inclusion` satisfies the colimit universal property in `PartialOrder`.
-/

namespace OMA.S_mo_215798_Proof

open Filter Asymptotics OMA.S_mo_215798
open scoped Filter

universe u

private lemma part1 :
    ∀ (f : ℝ → ℝ) (s : ℝ), ContinuousOn f (Set.Ioi s) →
      ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n : ℝ) ≤ x → g x = f x := by
  intro f s hf
  obtain ⟨n, hn⟩ := exists_nat_gt s
  have hcont : Continuous (fun x : ℝ => f (max x (n : ℝ))) :=
    hf.comp_continuous (continuous_id.max continuous_const)
      (fun x => lt_of_lt_of_le hn (le_max_right x (n : ℝ)))
  refine ⟨⟨fun x => f (max x (n : ℝ)), hcont⟩, n, fun x hx => ?_⟩
  simp [max_eq_left hx]

private lemma ratio_bounds_of_norm_le {a b M : ℝ} (hM : 0 ≤ M) (h : ‖a‖ ≤ M * ‖b‖) :
    ((-M : ℝ) : EReal) ≤ ratio a b ∧ ratio a b ≤ (M : EReal) := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  by_cases hb : b = 0
  · have ha : a = 0 := by
      rw [hb, abs_zero, mul_zero] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg a))
    have hrat : ratio a b = (0 : EReal) := by
      simp [ratio, hb, ha]
    rw [hrat]
    exact ⟨EReal.coe_le_coe_iff.mpr (by linarith), EReal.coe_le_coe_iff.mpr hM⟩
  · have hrat : ratio a b = ((a / b : ℝ) : EReal) := by
      simp [ratio, hb]
    have habs : |a / b| ≤ M := by
      rw [abs_div]
      exact (div_le_iff₀ (abs_pos.mpr hb)).mpr h
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    rw [hrat]
    exact ⟨EReal.coe_le_coe_iff.mpr hl, EReal.coe_le_coe_iff.mpr hu⟩

private lemma part2 :
    ∀ f g : FunctionRep, ofFunction none f ≤ ofFunction none g ↔ finiteLimits f g := by
  intro f g
  change (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ) ↔ finiteLimits f g
  constructor
  · intro h
    rw [Asymptotics.isBigO_iff] at h
    obtain ⟨C, hC⟩ := h
    set M : ℝ := max C 0
    have hM0 : 0 ≤ M := le_max_right C 0
    have hCM : C ≤ M := le_max_left C 0
    have hev : ∀ᶠ x in atTop,
        ((-M : ℝ) : EReal) ≤ ratio (f x) (g x) ∧ ratio (f x) (g x) ≤ (M : EReal) :=
      hC.mono fun x hx => ratio_bounds_of_norm_le hM0
        (le_trans hx (mul_le_mul_of_nonneg_right hCM (norm_nonneg (g x))))
    constructor
    · refine lt_of_lt_of_le (EReal.bot_lt_coe (-M)) ?_
      exact Filter.le_liminf_of_le (h := hev.mono fun _ h => h.1)
    · refine lt_of_le_of_lt ?_ (EReal.coe_lt_top M)
      exact Filter.limsup_le_of_le (h := hev.mono fun _ h => h.2)
  · rintro ⟨hbot, htop⟩
    have ha : ∃ a : ℝ, (a : EReal) < liminf (fun x => ratio (f x) (g x)) atTop := by
      set L := liminf (fun x => ratio (f x) (g x)) atTop
      by_cases hL : L = ⊤
      · exact ⟨0, hL ▸ EReal.coe_lt_top 0⟩
      · refine ⟨L.toReal - 1, ?_⟩
        calc
          ((L.toReal - 1 : ℝ) : EReal) < (L.toReal : EReal) :=
            EReal.coe_lt_coe_iff.mpr (by linarith)
          _ = L := EReal.coe_toReal hL hbot.ne'
    have hb : ∃ b : ℝ, limsup (fun x => ratio (f x) (g x)) atTop < (b : EReal) := by
      set U := limsup (fun x => ratio (f x) (g x)) atTop
      by_cases hU : U = ⊥
      · exact ⟨0, hU ▸ EReal.bot_lt_coe 0⟩
      · refine ⟨U.toReal + 1, ?_⟩
        calc
          U = (U.toReal : EReal) := (EReal.coe_toReal htop.ne hU).symm
          _ < ((U.toReal + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    have heva : ∀ᶠ x in atTop, (a : EReal) < ratio (f x) (g x) :=
      Filter.eventually_lt_of_lt_liminf ha
    have hevb : ∀ᶠ x in atTop, ratio (f x) (g x) < (b : EReal) :=
      Filter.eventually_lt_of_limsup_lt hb
    rw [Asymptotics.isBigO_iff]
    refine ⟨max |a| |b|, (heva.and hevb).mono fun x ⟨hxa, hxb⟩ => ?_⟩
    have hnot : ¬ (g x = 0 ∧ f x ≠ 0) := by
      intro hzero
      have hrat : ratio (f x) (g x) = ⊤ := if_pos hzero
      rw [hrat] at hxb
      exact not_lt_of_ge le_top hxb
    by_cases hg : g x = 0
    · have hf0 : f x = 0 := by
        by_contra hne
        exact hnot ⟨hg, hne⟩
      simp [hg, hf0]
    · have hrat : ratio (f x) (g x) = ((f x / g x : ℝ) : EReal) := if_neg hnot
      rw [hrat] at hxa hxb
      have hlt_a : a < f x / g x := EReal.coe_lt_coe_iff.mp hxa
      have hlt_b : f x / g x < b := EReal.coe_lt_coe_iff.mp hxb
      have habs : |f x / g x| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
         by linarith [le_abs_self b, le_max_right |a| |b|]⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rw [abs_div] at habs
      exact (div_le_iff₀ (abs_pos.mpr hg)).mp habs

private lemma part3 :
    ∃ f g : FunctionRep, (∀ x, 0 < f x ∧ 0 < g x) ∧
      ¬ ofFunction none f ≤ ofFunction none g ∧ ¬ ofFunction none g ≤ ofFunction none f := by
  let f : FunctionRep := ⟨fun _ => 1, continuous_const⟩
  let g : FunctionRep := ⟨fun x => Real.exp (x * Real.sin x), by fun_prop⟩
  refine ⟨f, g, fun x => ⟨zero_lt_one, Real.exp_pos _⟩, ?_, ?_⟩
  · intro h
    change (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ) at h
    rw [Asymptotics.isBigO_iff] at h
    obtain ⟨C, hC⟩ := h
    rw [Filter.eventually_atTop] at hC
    obtain ⟨M, hM⟩ := hC
    obtain ⟨k, hk⟩ := exists_nat_gt (max M (max C 1))
    set x : ℝ := -Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hx_gt_k : (k : ℝ) < x := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast [x]
      nlinarith
    have hxM : M ≤ x := le_of_lt (lt_trans (lt_of_le_of_lt (le_max_left _ _) hk) hx_gt_k)
    have hxC : C < x := lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hk) hx_gt_k
    have hsin : Real.sin x = -1 := by
      dsimp [x]
      rw [Real.sin_add_nat_mul_two_pi, neg_div, Real.sin_neg, Real.sin_pi_div_two]
    have hbound := hM x hxM
    have h1 : 1 ≤ C * Real.exp (-x) := by
      have hfx : ‖f x‖ = 1 := by simp [f]
      have hgx : ‖g x‖ = Real.exp (-x) := by
        simp [g, hsin, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [hfx, hgx] at hbound
      exact hbound
    have h2 : Real.exp x ≤ C := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      have hexp : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hmul' : C * Real.exp (-x) * Real.exp x = C := by
        rw [mul_assoc, hexp, mul_one]
      linarith
    linarith [Real.add_one_le_exp x]
  · intro h
    change (g : ℝ → ℝ) =O[atTop] (f : ℝ → ℝ) at h
    rw [Asymptotics.isBigO_iff] at h
    obtain ⟨C, hC⟩ := h
    rw [Filter.eventually_atTop] at hC
    obtain ⟨M, hM⟩ := hC
    obtain ⟨k, hk⟩ := exists_nat_gt (max M C)
    set x : ℝ := Real.pi / 2 + (k : ℕ) * (2 * Real.pi)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hx_gt_k : (k : ℝ) < x := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [x]
      nlinarith
    have hxM : M ≤ x := le_of_lt (lt_trans (lt_of_le_of_lt (le_max_left _ _) hk) hx_gt_k)
    have hxC : C < x := lt_trans (lt_of_le_of_lt (le_max_right _ _) hk) hx_gt_k
    have hsin : Real.sin x = 1 := by
      dsimp [x]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hbound := hM x hxM
    have h1 : Real.exp x ≤ C := by
      have hfx : ‖f x‖ = 1 := by simp [f]
      have hgx : ‖g x‖ = Real.exp x := by
        simp [g, hsin, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [hfx, hgx, mul_one] at hbound
      exact hbound
    linarith [Real.add_one_le_exp x]

private lemma part4 :
    ∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)),
      inclusion m (transition n m h x) = inclusion n x := by
  intro n m h x
  induction x using Quotient.inductionOn with
  | h f => rfl

private lemma exists_stage_le_of_le {f g : Representative none} (h : f ≤ g) :
    ∃ n : ℕ, (⟨f.val⟩ : Representative (some n)) ≤ ⟨g.val⟩ := by
  change (f.val : ℝ → ℝ) =O[atTop] (g.val : ℝ → ℝ) at h
  rw [Asymptotics.isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  rw [Filter.eventually_atTop] at hC
  obtain ⟨M, hM⟩ := hC
  obtain ⟨n, hn⟩ := exists_nat_ge M
  refine ⟨n, ?_⟩
  change (f.val : ℝ → ℝ) =O[𝓟 (Set.Ici (n : ℝ))] (g.val : ℝ → ℝ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [Filter.eventually_principal]
  exact fun x hx => hM x (le_trans hn hx)

private lemma part5 :
    ∀ (P : Type u) [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P),
      (∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)), F m (transition n m h x) = F n x) →
      ∃! v : Stage none →o P, ∀ (n : ℕ) (x : Stage (some n)), v (inclusion n x) = F n x := by
  intro P _ F hF
  let vRaw : Representative none →o P :=
    { toFun := fun r => F 0 (ofFunction (some 0) r.val)
      monotone' := fun r₁ r₂ h => by
        obtain ⟨n, hn⟩ := exists_stage_le_of_le h
        have h1 : F 0 (ofFunction (some 0) r₁.val) = F n (ofFunction (some n) r₁.val) :=
          (hF 0 n (Nat.zero_le n) (ofFunction (some 0) r₁.val)).symm
        have h2 : F 0 (ofFunction (some 0) r₂.val) = F n (ofFunction (some n) r₂.val) :=
          (hF 0 n (Nat.zero_le n) (ofFunction (some 0) r₂.val)).symm
        dsimp only
        rw [h1, h2]
        exact (F n).monotone hn }
  let v : Stage none →o P :=
    { toFun := Quotient.lift vRaw (fun r₁ r₂ h => le_antisymm (vRaw.monotone h.1) (vRaw.monotone h.2))
      monotone' := fun x y => Quotient.inductionOn₂ x y fun r₁ r₂ h => vRaw.monotone h }
  refine ⟨v, ?_, ?_⟩
  · intro n x
    induction x using Quotient.inductionOn with
    | h r =>
      change F 0 (ofFunction (some 0) r.val) = F n (ofFunction (some n) r.val)
      exact (hF 0 n (Nat.zero_le n) (ofFunction (some 0) r.val)).symm
  · intro w hw
    ext y
    induction y using Quotient.inductionOn with
    | h r =>
      exact hw 0 (ofFunction (some 0) r.val)

end OMA.S_mo_215798_Proof

theorem OMA.solution : type_of% @OMA.S_mo_215798.main :=
  ⟨OMA.S_mo_215798_Proof.part1, OMA.S_mo_215798_Proof.part2, OMA.S_mo_215798_Proof.part3,
   OMA.S_mo_215798_Proof.part4, OMA.S_mo_215798_Proof.part5⟩
