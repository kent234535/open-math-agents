import OMAStatements.S_mo_278086

open OMA.S_mo_278086

-- Part 1: General Nakayama syzygy & cosyzygy theory

private theorem kupisch_step_le {n : ℕ} [NeZero n] {c : ZMod n → ℕ} (hc : IsKupischSeries c) :
    ∀ (l : ℕ) (i : ZMod n), c i ≤ c (i + (l : ZMod n)) + l
  | 0, i => by simp
  | l + 1, i => by
      have h1 : c i ≤ c (i + 1) + 1 := (hc i).2
      have ih : c (i + 1) ≤ c (i + 1 + (l : ZMod n)) + l := kupisch_step_le hc l (i + 1)
      have heq : i + 1 + (l : ZMod n) = i + ((l + 1 : ℕ) : ZMod n) := by
        push_cast
        rw [add_assoc, add_comm (1 : ZMod n) (l : ZMod n)]
      rw [heq] at ih
      omega

private theorem syzygyStep_preserves_isIndec {n : ℕ} [NeZero n] {c : ZMod n → ℕ}
    (hc : IsKupischSeries c) {m m' : ZMod n × ℕ} (hm : IsIndec c m)
    (h : syzygyStep c (some m) = some m') : IsIndec c m' := by
  rcases m with ⟨i, l⟩
  simp only [syzygyStep] at h
  split_ifs at h with hlt
  injection h with hEq
  subst hEq
  have hstep := kupisch_step_le hc l i
  exact ⟨by dsimp; omega, by dsimp; omega⟩

private theorem syzygyStep_none {n : ℕ} [NeZero n] (c : ZMod n → ℕ) :
    ∀ k : ℕ, (syzygyStep c)^[k] none = none
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', syzygyStep_none c k]
      rfl

private theorem syzygyStep_iter_preserves_isIndec {n : ℕ} [NeZero n] {c : ZMod n → ℕ}
    (hc : IsKupischSeries c) :
    ∀ (k : ℕ) {m m' : ZMod n × ℕ},
      IsIndec c m → (syzygyStep c)^[k] (some m) = some m' → IsIndec c m'
  | 0, _, _, hm, h => by
      injection h with hEq
      exact hEq ▸ hm
  | k + 1, m, m', hm, h => by
      rw [Function.iterate_succ_apply] at h
      cases h1 : syzygyStep c (some m) with
      | none =>
          rw [h1, syzygyStep_none] at h
          cases h
      | some m₁ =>
          rw [h1] at h
          exact syzygyStep_iter_preserves_isIndec hc k (syzygyStep_preserves_isIndec hc hm h1) h

private theorem inOmegaK_succ_imp {n : ℕ} [NeZero n] {c : ZMod n → ℕ}
    (hc : IsKupischSeries c) (k : ℕ) (m : ZMod n × ℕ)
    (h : InOmegaK c (k + 1) m) : InOmegaK c k m := by
  rcases h with ⟨m₀, hm₀, hstep⟩
  rw [Function.iterate_succ_apply] at hstep
  cases h1 : syzygyStep c (some m₀) with
  | none =>
      rw [h1, syzygyStep_none] at hstep
      cases hstep
  | some m₁ =>
      rw [h1] at hstep
      exact ⟨m₁, syzygyStep_preserves_isIndec hc hm₀ h1, hstep⟩

private theorem inOmegaK_succ_iff_step {n : ℕ} [NeZero n] (c : ZMod n → ℕ)
    (r : ℕ) (m : ZMod n × ℕ) :
    InOmegaK c (r + 1) m ↔ ∃ mid : ZMod n × ℕ, InOmegaK c r mid ∧ syzygyStep c (some mid) = some m := by
  constructor
  · rintro ⟨m₀, hm₀, hstep⟩
    rw [Function.iterate_succ_apply'] at hstep
    cases hmid : (syzygyStep c)^[r] (some m₀) with
    | none =>
        rw [hmid] at hstep
        cases hstep
    | some mid =>
        rw [hmid] at hstep
        exact ⟨mid, ⟨m₀, hm₀, hmid⟩, hstep⟩
  · rintro ⟨mid, ⟨m₀, hm₀, hmid⟩, hstep⟩
    refine ⟨m₀, hm₀, ?_⟩
    rw [Function.iterate_succ_apply', hmid]
    exact hstep

private theorem inOmegaK_stabilize {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (k : ℕ)
    (hstab : ∀ m : ZMod n × ℕ, InOmegaK c (k + 1) m ↔ InOmegaK c k m) :
    ∀ (j : ℕ) (m : ZMod n × ℕ), InOmegaK c (k + j) m ↔ InOmegaK c k m
  | 0, _ => Iff.rfl
  | j + 1, m => by
      have ih := inOmegaK_stabilize c k hstab j
      rw [← add_assoc, inOmegaK_succ_iff_step]
      constructor
      · rintro ⟨mid, hmid, hstep⟩
        exact (hstab m).mp ((inOmegaK_succ_iff_step c k m).mpr ⟨mid, (ih mid).mp hmid, hstep⟩)
      · intro hm
        rcases (inOmegaK_succ_iff_step c k m).mp ((hstab m).mpr hm) with ⟨mid, hmid, hstep⟩
        exact ⟨mid, (ih mid).mpr hmid, hstep⟩

private theorem iterate_mul_eq_self {α : Type} (f : α → α) (x : α) (p : ℕ)
    (hp : f^[p] x = x) : ∀ q : ℕ, f^[q * p] x = x
  | 0 => by simp
  | q + 1 => by
      rw [Nat.succ_mul, Function.iterate_add_apply, hp, iterate_mul_eq_self f x p hp q]

private theorem periodic_syzygy_inOmegaK_and_infPdim {n : ℕ} [NeZero n] (c : ZMod n → ℕ)
    (m : ZMod n × ℕ) (p : ℕ) (hc : IsKupischSeries c) (hm : IsIndec c m) (hp : 1 ≤ p)
    (hper : (syzygyStep c)^[p] (some m) = some m) :
    (∀ k : ℕ, InOmegaK c k m) ∧ HasInfinitePdim c m := by
  constructor
  · intro k
    have hmul : (syzygyStep c)^[k * p] (some m) = some m :=
      iterate_mul_eq_self (syzygyStep c) (some m) p hper k
    have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
    have hsplit : k + (k * p - k) = k * p := Nat.add_sub_of_le hle
    rw [← hsplit, Function.iterate_add_apply] at hmul
    cases hr : (syzygyStep c)^[k * p - k] (some m) with
    | none =>
        rw [hr, syzygyStep_none] at hmul
        cases hmul
    | some m₀ =>
        rw [hr] at hmul
        exact ⟨m₀, syzygyStep_iter_preserves_isIndec hc (k * p - k) hm hr, hmul⟩
  · intro k hk
    have hmul : (syzygyStep c)^[k * p] (some m) = some m :=
      iterate_mul_eq_self (syzygyStep c) (some m) p hper k
    have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
    have hsplit : (k * p - k) + k = k * p := Nat.sub_add_cancel hle
    rw [← hsplit, Function.iterate_add_apply, hk, syzygyStep_none] at hmul
    cases hmul

private theorem isInjHull_unique {n : ℕ} [NeZero n] (c : ZMod n → ℕ)
    (m e₁ e₂ : ZMod n × ℕ) (h₁ : IsInjHull c m e₁) (h₂ : IsInjHull c m e₂) :
    e₁ = e₂ := by
  rcases h₁ with ⟨⟨hi₁, hmax₁⟩, hs₁⟩
  rcases h₂ with ⟨⟨hi₂, hmax₂⟩, hs₂⟩
  have hle1 : e₂.2 ≤ e₁.2 := hmax₁ e₂ hi₂ (hs₂.trans hs₁.symm)
  have hle2 : e₁.2 ≤ e₂.2 := hmax₂ e₁ hi₁ (hs₁.trans hs₂.symm)
  have h2 : e₁.2 = e₂.2 := Nat.le_antisymm hle2 hle1
  have hs : socle e₁ = socle e₂ := hs₁.trans hs₂.symm
  unfold socle at hs
  rw [h2] at hs
  have h1 : e₁.1 = e₂.1 := add_right_cancel hs
  exact Prod.ext h1 h2

private theorem isCosyzygy_unique {n : ℕ} [NeZero n] (c : ZMod n → ℕ)
    (m m₁ m₂ : ZMod n × ℕ) (h₁ : IsCosyzygy c m m₁) (h₂ : IsCosyzygy c m m₂) :
    m₁ = m₂ := by
  rcases h₁ with ⟨e₁, he₁, _, rfl⟩
  rcases h₂ with ⟨e₂, he₂, _, rfl⟩
  have he : e₁ = e₂ := isInjHull_unique c m e₁ e₂ he₁ he₂
  rw [he]

-- Part 2: Question 1 counterexample — Kupisch series [3, 4]

private theorem kupisch34_isKupisch : IsKupischSeries kupisch34 := by
  intro i
  fin_cases i <;> decide

private theorem indec_kupisch34_cases {m : ZMod 2 × ℕ} (hm : IsIndec kupisch34 m) :
    m = (0, 1) ∨ m = (0, 2) ∨ m = (0, 3) ∨
    m = (1, 1) ∨ m = (1, 2) ∨ m = (1, 3) ∨ m = (1, 4) := by
  rcases m with ⟨i, l⟩
  rcases hm with ⟨h1, h2⟩
  fin_cases i
  · have hl : l ≤ 3 := h2
    have hcases : l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  · have hl : l ≤ 4 := h2
    have hcases : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide

private theorem infPdim_of_step {n : ℕ} [NeZero n] {c : ZMod n → ℕ} {m m' : ZMod n × ℕ}
    (hstep : syzygyStep c (some m) = some m') (hinf : HasInfinitePdim c m') :
    HasInfinitePdim c m := by
  intro k
  cases k with
  | zero => simp
  | succ k =>
      rw [Function.iterate_succ_apply, hstep]
      exact hinf k

private theorem kupisch34_pdim_dichotomy (m : ZMod 2 × ℕ) (hm : IsIndec kupisch34 m) :
    HasPdimAtMost kupisch34 1 m ∨ HasInfinitePdim kupisch34 m := by
  have hinf12 : HasInfinitePdim kupisch34 (1, 2) :=
    (periodic_syzygy_inOmegaK_and_infPdim kupisch34 (1, 2) 1 kupisch34_isKupisch
      (by unfold IsIndec; decide) (by omega) rfl).2
  have hinf01 : HasInfinitePdim kupisch34 (0, 1) :=
    infPdim_of_step (m' := (1, 2)) rfl hinf12
  have hinf02 : HasInfinitePdim kupisch34 (0, 2) :=
    infPdim_of_step (m' := (0, 1)) rfl hinf01
  have hinf13 : HasInfinitePdim kupisch34 (1, 3) :=
    infPdim_of_step (m' := (0, 1)) rfl hinf01
  rcases indec_kupisch34_cases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr hinf01
  · exact Or.inr hinf02
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr hinf12
  · exact Or.inr hinf13
  · exact Or.inl rfl

private theorem kupisch34_inOmega2_iff (m : ZMod 2 × ℕ) :
    InOmegaK kupisch34 2 m ↔ m = (1, 2) := by
  constructor
  · rintro ⟨m₀, hm₀, hstep⟩
    rcases indec_kupisch34_cases hm₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change some (1, 2) = some m at hstep; exact (Option.some.inj hstep).symm
    · change some (1, 2) = some m at hstep; exact (Option.some.inj hstep).symm
    · change none = some m at hstep; cases hstep
    · change none = some m at hstep; cases hstep
    · change some (1, 2) = some m at hstep; exact (Option.some.inj hstep).symm
    · change some (1, 2) = some m at hstep; exact (Option.some.inj hstep).symm
    · change none = some m at hstep; cases hstep
  · rintro rfl
    exact ⟨(1, 2), by unfold IsIndec; decide, rfl⟩

private theorem kupisch34_inOmega3_iff (m : ZMod 2 × ℕ) :
    InOmegaK kupisch34 3 m ↔ m = (1, 2) := by
  rw [inOmegaK_succ_iff_step]
  constructor
  · rintro ⟨mid, hmid, hstep⟩
    rw [kupisch34_inOmega2_iff] at hmid
    subst hmid
    change some (1, 2) = some m at hstep
    exact (Option.some.inj hstep).symm
  · rintro rfl
    exact ⟨(1, 2), (kupisch34_inOmega2_iff (1, 2)).mpr rfl, rfl⟩

private theorem kupisch34_inOmegaK_ge2 (k : ℕ) (hk : 2 ≤ k) (m : ZMod 2 × ℕ) :
    InOmegaK kupisch34 k m ↔ m = (1, 2) := by
  have hstab : ∀ x : ZMod 2 × ℕ, InOmegaK kupisch34 (2 + 1) x ↔ InOmegaK kupisch34 2 x := fun x =>
    (kupisch34_inOmega3_iff x).trans (kupisch34_inOmega2_iff x).symm
  have hkEq : k = 2 + (k - 2) := (Nat.add_sub_of_le hk).symm
  rw [hkEq, inOmegaK_stabilize kupisch34 2 hstab (k - 2) m, kupisch34_inOmega2_iff]

-- Part 3: Question 2 / Edit 2 counterexample — Kupisch series [2, 3, 3, 2, 1]

private theorem kupisch23321_isKupisch : IsKupischSeries kupisch23321 := by
  intro i
  fin_cases i <;> decide

private theorem indec_kupisch23321_cases {m : ZMod 5 × ℕ} (hm : IsIndec kupisch23321 m) :
    m = (0, 1) ∨ m = (0, 2) ∨
    m = (1, 1) ∨ m = (1, 2) ∨ m = (1, 3) ∨
    m = (2, 1) ∨ m = (2, 2) ∨ m = (2, 3) ∨
    m = (3, 1) ∨ m = (3, 2) ∨ m = (4, 1) := by
  rcases m with ⟨i, l⟩
  rcases hm with ⟨h1, h2⟩
  fin_cases i
  · have hl : l ≤ 2 := h2
    have hc : l = 1 ∨ l = 2 := by omega
    rcases hc with rfl | rfl <;> decide
  · have hl : l ≤ 3 := h2
    have hc : l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  · have hl : l ≤ 3 := h2
    have hc : l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  · have hl : l ≤ 2 := h2
    have hc : l = 1 ∨ l = 2 := by omega
    rcases hc with rfl | rfl <;> decide
  · have hl : l ≤ 1 := h2
    have hc : l = 1 := by omega
    subst hc; decide

private theorem kupisch23321_gldim_le3 (m : ZMod 5 × ℕ) (hm : IsIndec kupisch23321 m) :
    HasPdimAtMost kupisch23321 3 m := by
  rcases indec_kupisch23321_cases hm with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def injOfSocle23321 (s : ZMod 5) : ZMod 5 × ℕ :=
  match s.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 2)
  | 3 => (1, 3)
  | _ => (2, 3)

private theorem isInjHull_injOfSocle23321 (m : ZMod 5 × ℕ) :
    IsInjHull kupisch23321 m (injOfSocle23321 (socle m)) := by
  have hs : ∀ s : ZMod 5, IsInjective kupisch23321 (injOfSocle23321 s) ∧
      socle (injOfSocle23321 s) = s := by
    intro s
    fin_cases s <;>
    · refine ⟨⟨by unfold IsIndec; decide, fun x hx hxs => ?_⟩, rfl⟩
      rcases indec_kupisch23321_cases hx with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (first | decide | exact absurd hxs (by decide))
  exact ⟨(hs (socle m)).1, (hs (socle m)).2⟩

private theorem isInjHull_kupisch23321_iff (m e : ZMod 5 × ℕ) :
    IsInjHull kupisch23321 m e ↔ e = injOfSocle23321 (socle m) := by
  constructor
  · intro h
    exact isInjHull_unique kupisch23321 m e (injOfSocle23321 (socle m)) h
      (isInjHull_injOfSocle23321 m)
  · rintro rfl
    exact isInjHull_injOfSocle23321 m

private theorem isCosyzygy_kupisch23321_iff (m m' : ZMod 5 × ℕ) :
    IsCosyzygy kupisch23321 m m' ↔
      m.2 < (injOfSocle23321 (socle m)).2 ∧
      m' = ((injOfSocle23321 (socle m)).1, (injOfSocle23321 (socle m)).2 - m.2) := by
  constructor
  · rintro ⟨e, he, hlt, rfl⟩
    rw [isInjHull_kupisch23321_iff] at he
    subst he
    exact ⟨hlt, rfl⟩
  · rintro ⟨hlt, rfl⟩
    exact ⟨injOfSocle23321 (socle m), isInjHull_injOfSocle23321 m, hlt, rfl⟩

private theorem kupisch23321_proj_idim_le3 (i : ZMod 5) :
    HasIdimAtMost kupisch23321 3 (i, kupisch23321 i) := by
  rintro ⟨m4, m3, ⟨m2, ⟨m1, ⟨m0, rfl, h1⟩, h2⟩, h3⟩, h4⟩
  rw [isCosyzygy_kupisch23321_iff] at h1 h2 h3 h4
  fin_cases i
  · exact absurd h1.1 (by decide)
  · exact absurd h1.1 (by decide)
  · exact absurd h1.1 (by decide)
  · have hm1 : m1 = (2, 1) := h1.2
    subst hm1
    have hm2 : m2 = (1, 1) := h2.2
    subst hm2
    have hm3 : m3 = (0, 1) := h3.2
    subst hm3
    exact absurd h4.1 (by decide)
  · have hm1 : m1 = (2, 2) := h1.2
    subst hm1
    have hm2 : m2 = (1, 1) := h2.2
    subst hm2
    have hm3 : m3 = (0, 1) := h3.2
    subst hm3
    exact absurd h4.1 (by decide)

private theorem kupisch23321_is_1Gorenstein : IsKGorenstein kupisch23321 1 := by
  intro i j hj m e hcos he
  have hj0 : j = 0 := by omega
  subst hj0
  change m = (i, kupisch23321 i) at hcos
  subst hcos
  rw [isInjHull_kupisch23321_iff] at he
  subst he
  fin_cases i <;> rfl

private theorem kupisch23321_not_2Gorenstein : ¬ IsKGorenstein kupisch23321 2 := by
  intro h2
  have hcos1 : IsCosyzygyPow kupisch23321 1 (3, kupisch23321 3) (2, 1) := by
    refine ⟨(3, 2), rfl, ?_⟩
    rw [isCosyzygy_kupisch23321_iff]
    exact ⟨by decide, rfl⟩
  have he1 : IsInjHull kupisch23321 (2, 1) (1, 2) := by
    rw [isInjHull_kupisch23321_iff]
    rfl
  have hp1 : HasPdimAtMost kupisch23321 1 (1, 2) := h2 3 1 (by omega) (2, 1) (1, 2) hcos1 he1
  exact absurd hp1 (by unfold HasPdimAtMost; decide)

theorem OMA.solution : type_of% @OMA.S_mo_278086.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun n _ c hc m m' hm h => syzygyStep_preserves_isIndec hc hm h,
      fun n _ c hc k m h => inOmegaK_succ_imp hc k m h,
      fun n _ c k hstab j m => inOmegaK_stabilize c k hstab j m,
      fun n _ c m p hc hm hp hper => periodic_syzygy_inOmegaK_and_infPdim c m p hc hm hp hper,
      fun n _ c m e₁ e₂ h₁ h₂ => isInjHull_unique c m e₁ e₂ h₁ h₂,
      fun n _ c m m₁ m₂ h₁ h₂ => isCosyzygy_unique c m m₁ m₂ h₁ h₂⟩
  · refine ⟨kupisch34_isKupisch,
      kupisch34_pdim_dichotomy,
      ⟨by unfold HasPdimAtMost; decide, rfl⟩,
      ⟨(0, 2), by unfold IsIndec; decide, rfl⟩,
      fun h => by
        have hEq := (kupisch34_inOmega2_iff (0, 1)).mp h
        exact absurd hEq (by decide),
      kupisch34_inOmegaK_ge2⟩
  · refine ⟨kupisch23321_isKupisch,
      kupisch23321_gldim_le3,
      by unfold HasPdimAtMost; decide,
      kupisch23321_proj_idim_le3,
      fun e he => kupisch23321_gldim_le3 e he.1,
      kupisch23321_is_1Gorenstein,
      kupisch23321_not_2Gorenstein⟩
