import OMAStatements.S_mo_307288

/-!
# Proof of Time Functions of Non-Deterministic Turing Machines (mo-307288)

Proves all seven parts of `OMA.S_mo_307288.main`:
1. Existence and uniqueness of `TimeFnRel M n y`.
2. Monotonicity of `T_M(n)` in `n`.
3. Monotonicity of `approxTimeFn M k n` in `(k, n)`.
4. Exact limit-from-below characterization `TimeFnRel M n y ↔ ∃ K, ∀ k ≥ K, approxTimeFn M k n = y`.
5. Bounded-time computability `TimeFnRel M n (approxTimeFn M B n)`.
6. Exponential branching bound `(reach M u t).length ≤ b ^ t`.
7. Realizability `∀ c, ∃ M, ∀ n, TimeFnRel M n (n + c + 1)`.
-/

namespace OMA.P_mo_307288

open OMA.S_mo_307288

/-! ### All Words Up To Length `n` -/

private lemma mem_allWordsUpTo (n : Nat) (u : List Bool) :
    u ∈ allWordsUpTo n ↔ u.length ≤ n := by
  induction n generalizing u with
  | zero =>
    simp only [allWordsUpTo, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [allWordsUpTo, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (hu | ⟨w, hw, rfl | rfl⟩)
      · exact Nat.le_succ_of_le ((ih u).mp hu)
      · exact Nat.succ_le_succ ((ih w).mp hw)
      · exact Nat.succ_le_succ ((ih w).mp hw)
    · intro hlen
      cases u with
      | nil => exact Or.inl ((ih []).mpr (Nat.zero_le n))
      | cons b w =>
        have hw : w ∈ allWordsUpTo n := (ih w).mpr (Nat.succ_le_succ_iff.mp hlen)
        cases b
        · exact Or.inr ⟨w, hw, Or.inl rfl⟩
        · exact Or.inr ⟨w, hw, Or.inr rfl⟩

/-! ### `firstAcceptBelow` Specification -/

private lemma find?_range_some (P : Nat → Bool) :
    ∀ m t : Nat, (List.range m).find? P = some t →
      t < m ∧ P t = true ∧ ∀ s : Nat, s < t → P s = false
  | 0, _, h => by simp at h
  | m + 1, t, h => by
    rw [List.range_succ, List.find?_append] at h
    cases hfind : (List.range m).find? P with
    | some t' =>
      rw [hfind] at h
      simp only [Option.some_or] at h
      have ht' : t' = t := Option.some.inj h
      subst ht'
      obtain ⟨hlt, hpt, hmin⟩ := find?_range_some P m t' hfind
      exact ⟨Nat.lt_succ_of_lt hlt, hpt, hmin⟩
    | none =>
      rw [hfind] at h
      simp only [Option.none_or, List.find?_singleton] at h
      split at h
      · next hpm =>
        have hmt : m = t := Option.some.inj h
        subst hmt
        refine ⟨Nat.lt_succ_self m, hpm, fun s hs => ?_⟩
        have hnone : ∀ x ∈ List.range m, P x = false := by
          intro x hx
          cases hpx : P x
          · rfl
          · exfalso
            have hsome := List.find?_eq_none.mp hfind x hx
            rw [hpx] at hsome
            exact hsome rfl
        exact hnone s (List.mem_range.mpr hs)
      · simp at h

private lemma find?_range_of_min (P : Nat → Bool) :
    ∀ m t : Nat, t < m → P t = true → (∀ s : Nat, s < t → P s = false) →
      (List.range m).find? P = some t
  | 0, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | m + 1, t, hlt, hpt, hmin => by
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · rw [find?_range_of_min P m t hlt' hpt hmin]
      rfl
    · have hnone : (List.range t).find? P = none := by
        apply List.find?_eq_none.mpr
        intro s hs
        have hst : s < t := List.mem_range.mp hs
        rw [hmin s hst]
        decide
      rw [hnone]
      simp [hpt]

private lemma firstAcceptBelow_eq_some_iff (M : NTM) (u : List Bool) (k t : Nat) :
    firstAcceptBelow M u k = some t ↔ t ≤ k ∧ MinAcceptTime M u t := by
  constructor
  · intro h
    obtain ⟨hlt, hacc, hmin⟩ := find?_range_some (fun t => AcceptsIn M u t) (k + 1) t h
    exact ⟨Nat.lt_succ_iff.mp hlt, hacc, hmin⟩
  · rintro ⟨hle, hacc, hmin⟩
    exact find?_range_of_min (fun t => AcceptsIn M u t) (k + 1) t (Nat.lt_succ_of_le hle) hacc hmin

private lemma minAcceptTime_unique {M : NTM} {u : List Bool} {t₁ t₂ : Nat}
    (h₁ : MinAcceptTime M u t₁) (h₂ : MinAcceptTime M u t₂) : t₁ = t₂ := by
  rcases Nat.lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have := h₂.2 t₁ hlt
    rw [h₁.1] at this
    exact absurd this (by decide)
  · rfl
  · have := h₁.2 t₂ hgt
    rw [h₂.1] at this
    exact absurd this (by decide)

private lemma minAcceptTime_of_accepts {M : NTM} {u : List Bool} (h : Accepts M u) :
    ∃ t : Nat, MinAcceptTime M u t := by
  obtain ⟨t, ht⟩ := h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hmin : ∀ s : Nat, s < t → AcceptsIn M u s = false
    · exact ⟨t, ht, hmin⟩
    · have hex : ∃ s : Nat, s < t ∧ AcceptsIn M u s = true := by
        cases hfind : firstAcceptBelow M u t with
        | none =>
          exfalso
          apply hmin
          intro s hs
          cases hps : AcceptsIn M u s
          · rfl
          · exfalso
            have hnone : ∀ x ∈ List.range (t + 1), AcceptsIn M u x = false := by
              intro x hx
              cases hpx : AcceptsIn M u x
              · rfl
              · have := List.find?_eq_none.mp hfind x hx
                rw [hpx] at this
                exact absurd rfl this
            have := hnone s (List.mem_range.mpr (Nat.lt_succ_of_lt hs))
            rw [hps] at this
            exact absurd this (by decide)
        | some s =>
          obtain ⟨hsle, hsacc, hsmin⟩ := (firstAcceptBelow_eq_some_iff M u t s).mp hfind
          rcases Nat.lt_or_eq_of_le hsle with hslt | rfl
          · exact ⟨s, hslt, hsacc⟩
          · exact absurd hsmin hmin
      obtain ⟨s, hslt, hsacc⟩ := hex
      exact ih s hslt hsacc

/-! ### `approxTimeFn` Monotonicity and Properties -/

private def foldMaxTime (M : NTM) (k : Nat) (L : List (List Bool)) (init : Nat) : Nat :=
  L.foldl
    (fun acc u =>
      match firstAcceptBelow M u k with
      | none => acc
      | some t => max acc t)
    init

private lemma foldMaxTime_ge_init (M : NTM) (k : Nat) (L : List (List Bool)) (init : Nat) :
    init ≤ foldMaxTime M k L init := by
  induction L generalizing init with
  | nil => exact Nat.le_refl init
  | cons u L ih =>
    dsimp [foldMaxTime] at ih ⊢
    cases firstAcceptBelow M u k with
    | none => exact ih init
    | some t => exact Nat.le_trans (Nat.le_max_left init t) (ih (max init t))

private lemma foldMaxTime_mono_init (M : NTM) (k : Nat) (L : List (List Bool))
    {a b : Nat} (hab : a ≤ b) : foldMaxTime M k L a ≤ foldMaxTime M k L b := by
  induction L generalizing a b with
  | nil => exact hab
  | cons u L ih =>
    dsimp [foldMaxTime] at ih ⊢
    cases firstAcceptBelow M u k with
    | none => exact ih hab
    | some t => exact ih (Nat.max_le.mpr ⟨Nat.le_trans hab (Nat.le_max_left b t), Nat.le_max_right b t⟩)

private lemma foldMaxTime_mem_le (M : NTM) (k : Nat) (L : List (List Bool)) (init : Nat)
    {u : List Bool} (hu : u ∈ L) {t : Nat} (ht : firstAcceptBelow M u k = some t) :
    t ≤ foldMaxTime M k L init := by
  induction L generalizing init with
  | nil => simp at hu
  | cons v L ih =>
    dsimp [foldMaxTime] at ih ⊢
    rcases List.mem_cons.mp hu with rfl | hu'
    · rw [ht]
      exact Nat.le_trans (Nat.le_max_right init t) (foldMaxTime_ge_init M k L (max init t))
    · cases firstAcceptBelow M v k with
      | none => exact ih init hu'
      | some t' => exact ih (max init t') hu'

private lemma foldMaxTime_spec (M : NTM) (k : Nat) (L : List (List Bool)) (init : Nat) :
    foldMaxTime M k L init = init ∨
      ∃ u ∈ L, ∃ t : Nat, firstAcceptBelow M u k = some t ∧
        foldMaxTime M k L init = t ∧ init ≤ t := by
  induction L generalizing init with
  | nil => exact Or.inl rfl
  | cons u L ih =>
    dsimp [foldMaxTime] at ih ⊢
    cases hu : firstAcceptBelow M u k with
    | none =>
      rcases ih init with h | ⟨v, hv, t, ht, heq, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_of_mem u hv, t, ht, heq, hle⟩
    | some t₀ =>
      dsimp only
      rcases ih (max init t₀) with h | ⟨v, hv, t, ht, heq, hle⟩
      · by_cases hle0 : init ≤ t₀
        · rw [Nat.max_eq_right hle0] at h ⊢
          exact Or.inr ⟨u, List.mem_cons_self, t₀, hu, h, hle0⟩
        · have hgt : t₀ ≤ init := Nat.le_of_not_le hle0
          rw [Nat.max_eq_left hgt] at h ⊢
          exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_of_mem u hv, t, ht, heq,
          Nat.le_trans (Nat.le_max_left init t₀) hle⟩

private lemma foldMaxTime_mono_k (M : NTM) {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    (L : List (List Bool)) (init : Nat) :
    foldMaxTime M k₁ L init ≤ foldMaxTime M k₂ L init := by
  induction L generalizing init with
  | nil => exact Nat.le_refl init
  | cons u L ih =>
    dsimp [foldMaxTime] at ih ⊢
    cases h1 : firstAcceptBelow M u k₁ with
    | none =>
      cases firstAcceptBelow M u k₂ with
      | none => exact ih init
      | some t₂ => exact Nat.le_trans (ih init) (foldMaxTime_mono_init M k₂ L (Nat.le_max_left init t₂))
    | some t₁ =>
      obtain ⟨hle, hmin⟩ := (firstAcceptBelow_eq_some_iff M u k₁ t₁).mp h1
      have h2 : firstAcceptBelow M u k₂ = some t₁ :=
        (firstAcceptBelow_eq_some_iff M u k₂ t₁).mpr ⟨Nat.le_trans hle hk, hmin⟩
      rw [h2]
      exact ih (max init t₁)

private lemma approxTimeFn_mono (M : NTM) {k₁ k₂ n₁ n₂ : Nat}
    (hk : k₁ ≤ k₂) (hn : n₁ ≤ n₂) :
    approxTimeFn M k₁ n₁ ≤ approxTimeFn M k₂ n₂ := by
  have h1 : approxTimeFn M k₁ n₁ ≤ approxTimeFn M k₂ n₁ :=
    foldMaxTime_mono_k M hk (allWordsUpTo n₁) 0
  have h2 : approxTimeFn M k₂ n₁ ≤ approxTimeFn M k₂ n₂ := by
    change foldMaxTime M k₂ (allWordsUpTo n₁) 0 ≤ foldMaxTime M k₂ (allWordsUpTo n₂) 0
    rcases foldMaxTime_spec M k₂ (allWordsUpTo n₁) 0 with h0 | ⟨u, hu, t, ht, heq, _⟩
    · rw [h0]
      exact Nat.zero_le _
    · rw [heq]
      have hu2 : u ∈ allWordsUpTo n₂ :=
        (mem_allWordsUpTo n₂ u).mpr (Nat.le_trans ((mem_allWordsUpTo n₁ u).mp hu) hn)
      exact foldMaxTime_mem_le M k₂ (allWordsUpTo n₂) 0 hu2 ht
  exact Nat.le_trans h1 h2

/-! ### Existence, Uniqueness, Stabilization, and Bounded Computability -/

private lemma bounded_accepts_list (M : NTM) (L : List (List Bool)) :
    ∃ K : Nat, ∀ u ∈ L, Accepts M u → ∃ t : Nat, t ≤ K ∧ AcceptsIn M u t = true := by
  classical
  induction L with
  | nil => exact ⟨0, fun _ hu => by simp at hu⟩
  | cons u L ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases hu : Accepts M u
    · obtain ⟨t₀, ht₀⟩ := hu
      refine ⟨max t₀ K, fun v hv hacc => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨t₀, Nat.le_max_left t₀ K, ht₀⟩
      · obtain ⟨t, ht, hta⟩ := hK v hv' hacc
        exact ⟨t, Nat.le_trans ht (Nat.le_max_right t₀ K), hta⟩
    · refine ⟨K, fun v hv hacc => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact absurd hacc hu
      · exact hK v hv' hacc

private lemma timeFnRel_of_bound (M : NTM) (n B : Nat)
    (hB : ∀ u : List Bool, ∀ t : Nat, u.length ≤ n → MinAcceptTime M u t → t ≤ B) :
    TimeFnRel M n (approxTimeFn M B n) := by
  classical
  dsimp [TimeFnRel]
  constructor
  · rcases foldMaxTime_spec M B (allWordsUpTo n) 0 with h0 | ⟨u, hu, t, ht, heq, _⟩
    · change approxTimeFn M B n = 0 at h0
      rw [h0]
      by_cases hex : ∃ u : List Bool, u.length ≤ n ∧ MinAcceptTime M u 0
      · exact Or.inr hex
      · refine Or.inl ⟨rfl, fun u hlen hacc => ?_⟩
        obtain ⟨t, htmin⟩ := minAcceptTime_of_accepts hacc
        have htB := hB u t hlen htmin
        have hsome : firstAcceptBelow M u B = some t :=
          (firstAcceptBelow_eq_some_iff M u B t).mpr ⟨htB, htmin⟩
        have hle := foldMaxTime_mem_le M B (allWordsUpTo n) 0 ((mem_allWordsUpTo n u).mpr hlen) hsome
        change t ≤ approxTimeFn M B n at hle
        rw [h0] at hle
        have ht0 : t = 0 := Nat.le_zero.mp hle
        subst ht0
        exact hex ⟨u, hlen, htmin⟩
    · refine Or.inr ⟨u, (mem_allWordsUpTo n u).mp hu, ?_⟩
      change approxTimeFn M B n = t at heq
      rw [heq]
      exact ((firstAcceptBelow_eq_some_iff M u B t).mp ht).2
  · intro u t hlen htmin
    have htB := hB u t hlen htmin
    have hsome : firstAcceptBelow M u B = some t :=
      (firstAcceptBelow_eq_some_iff M u B t).mpr ⟨htB, htmin⟩
    exact foldMaxTime_mem_le M B (allWordsUpTo n) 0 ((mem_allWordsUpTo n u).mpr hlen) hsome

private lemma timeFnRel_unique {M : NTM} {n y₁ y₂ : Nat}
    (h₁ : TimeFnRel M n y₁) (h₂ : TimeFnRel M n y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨h1a, h1b⟩
  rcases h₂ with ⟨h2a, h2b⟩
  rcases h1a with ⟨hy1, hno1⟩ | ⟨u₁, hlen₁, hmin₁⟩
  · rcases h2a with ⟨hy2, _⟩ | ⟨u₂, hlen₂, hmin₂⟩
    · rw [hy1, hy2]
    · exact absurd ⟨y₂, hmin₂.1⟩ (hno1 u₂ hlen₂)
  · rcases h2a with ⟨_, hno2⟩ | ⟨u₂, hlen₂, hmin₂⟩
    · exact absurd ⟨y₁, hmin₁.1⟩ (hno2 u₁ hlen₁)
    · exact Nat.le_antisymm (h2b u₁ y₁ hlen₁ hmin₁) (h1b u₂ y₂ hlen₂ hmin₂)

private lemma timeFnRel_exists (M : NTM) (n : Nat) : ∃ y : Nat, TimeFnRel M n y := by
  obtain ⟨K, hK⟩ := bounded_accepts_list M (allWordsUpTo n)
  refine ⟨approxTimeFn M K n, timeFnRel_of_bound M n K fun u t hlen htmin => ?_⟩
  obtain ⟨s, hsK, hsacc⟩ := hK u ((mem_allWordsUpTo n u).mpr hlen) ⟨t, htmin.1⟩
  have hts : t ≤ s := by
    by_contra hgt
    have hslt : s < t := Nat.lt_of_not_le hgt
    have hfalse := htmin.2 s hslt
    rw [hsacc] at hfalse
    exact absurd hfalse (by decide)
  exact Nat.le_trans hts hsK

private lemma timeFnRel_mono (M : NTM) {m n y₁ y₂ : Nat} (hmn : m ≤ n)
    (h₁ : TimeFnRel M m y₁) (h₂ : TimeFnRel M n y₂) : y₁ ≤ y₂ := by
  rcases h₁ with ⟨⟨rfl, _⟩ | ⟨u, hlen, hmin⟩, _⟩
  · exact Nat.zero_le y₂
  · exact h₂.2 u y₁ (Nat.le_trans hlen hmn) hmin

private lemma timeFnRel_iff_limit (M : NTM) (n y : Nat) :
    TimeFnRel M n y ↔ ∃ K : Nat, ∀ k : Nat, K ≤ k → approxTimeFn M k n = y := by
  constructor
  · intro hy
    obtain ⟨K, hK⟩ := bounded_accepts_list M (allWordsUpTo n)
    refine ⟨K, fun k hk => ?_⟩
    have hbound : ∀ u : List Bool, ∀ t : Nat, u.length ≤ n → MinAcceptTime M u t → t ≤ k := by
      intro u t hlen htmin
      obtain ⟨s, hsK, hsacc⟩ := hK u ((mem_allWordsUpTo n u).mpr hlen) ⟨t, htmin.1⟩
      have hts : t ≤ s := by
        by_contra hgt
        have hfalse := htmin.2 s (Nat.lt_of_not_le hgt)
        rw [hsacc] at hfalse
        exact absurd hfalse (by decide)
      exact Nat.le_trans hts (Nat.le_trans hsK hk)
    exact timeFnRel_unique (timeFnRel_of_bound M n k hbound) hy
  · rintro ⟨K, hK⟩
    obtain ⟨y₀, hy₀⟩ := timeFnRel_exists M n
    have hlim0 : ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k → approxTimeFn M k n = y₀ := by
      obtain ⟨B, hB⟩ := bounded_accepts_list M (allWordsUpTo n)
      refine ⟨B, fun k hk => ?_⟩
      have hbound : ∀ u : List Bool, ∀ t : Nat, u.length ≤ n → MinAcceptTime M u t → t ≤ k := by
        intro u t hlen htmin
        obtain ⟨s, hsB, hsacc⟩ := hB u ((mem_allWordsUpTo n u).mpr hlen) ⟨t, htmin.1⟩
        have hts : t ≤ s := by
          by_contra hgt
          have hfalse := htmin.2 s (Nat.lt_of_not_le hgt)
          rw [hsacc] at hfalse
          exact absurd hfalse (by decide)
        exact Nat.le_trans hts (Nat.le_trans hsB hk)
      exact timeFnRel_unique (timeFnRel_of_bound M n k hbound) hy₀
    obtain ⟨K₀, hK₀⟩ := hlim0
    have heq : y = y₀ := by
      have h1 := hK (max K K₀) (Nat.le_max_left K K₀)
      have h2 := hK₀ (max K K₀) (Nat.le_max_right K K₀)
      exact h1.symm.trans h2
    rw [heq]
    exact hy₀

/-! ### Exponential Branching Bound -/

private lemma flatMap_length_le {α β : Type} (f : α → List β) (b : Nat)
    (hf : ∀ a : α, (f a).length ≤ b) : ∀ L : List α, (L.flatMap f).length ≤ L.length * b
  | [] => by simp
  | a :: L => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hf a; have h2 := flatMap_length_le f b hf L; omega

private lemma reach_length_le (M : NTM) (b : Nat)
    (hb : ∀ q : Fin M.numStates, ∀ s : Option Bool, (M.trans q s).length ≤ b)
    (u : List Bool) (t : Nat) : (reach M u t).length ≤ b ^ t := by
  induction t with
  | zero => simp [reach]
  | succ t ih =>
    rw [reach, Nat.pow_succ]
    have hstep : ∀ c : Cfg M.numStates, (stepCfg M c).length ≤ b := fun c => by
      dsimp [stepCfg]
      rw [List.length_map]
      exact hb c.state c.head
    exact Nat.le_trans (flatMap_length_le (stepCfg M) b hstep (reach M u t))
      (Nat.mul_le_mul_right b ih)

/-! ### Realizability of `n + c + 1` -/

private def clockNTM (c : Nat) : NTM where
  numStates := c + 2
  start := ⟨0, Nat.zero_lt_succ (c + 1)⟩
  accept := ⟨c + 1, Nat.lt_succ_self (c + 1)⟩
  trans q s :=
    if q.val = 0 then
      match s with
      | some _ => [(⟨0, Nat.zero_lt_succ (c + 1)⟩, s, .right)]
      | none => [(⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ c)⟩, none, .right)]
    else if hlt : q.val < c + 1 then
      [(⟨q.val + 1, Nat.succ_lt_succ hlt⟩, s, .right)]
    else
      []

private lemma clockNTM_reach_scan (c : Nat) (u : List Bool) :
    ∀ k : Nat, k ≤ u.length →
      ∃ L : List (Option Bool),
        reach (clockNTM c) u k =
          [⟨⟨0, Nat.zero_lt_succ (c + 1)⟩, L,
            match u.drop k with | [] => none | b :: _ => some b,
            (u.drop (k + 1)).map some⟩] := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨[], ?_⟩
    cases u with
    | nil => rfl
    | cons b bs => rfl
  | succ k ih =>
    obtain ⟨L, hL⟩ := ih (Nat.le_of_succ_le hk)
    rw [reach, hL, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hdrop : u.drop k ≠ [] := by
      intro hnil
      have hlen : (u.drop k).length = 0 := by rw [hnil]; rfl
      rw [List.length_drop] at hlen
      omega
    cases hdk : u.drop k with
    | nil => exact absurd hdk hdrop
    | cons b bs =>
      have hbs : bs = u.drop (k + 1) := by
        have := congrArg List.tail hdk
        simpa [List.tail_drop] using this.symm
      have htail : u.drop (k + 1 + 1) = bs.tail := by
        rw [← List.tail_drop, ← hbs]
      rw [← hbs, htail]
      refine ⟨some b :: L, ?_⟩
      dsimp [stepCfg, clockNTM]
      cases bs with
      | nil => rfl
      | cons b' bs' => rfl

private lemma clockNTM_reach_after_scan (c : Nat) (u : List Bool) (j : Nat) (hj : j ≤ c + 1) :
    ∃ L : List (Option Bool),
      reach (clockNTM c) u (u.length + j) =
        [⟨⟨j, Nat.lt_of_le_of_lt hj (Nat.lt_succ_self (c + 1))⟩, L, none, []⟩] := by
  induction j with
  | zero =>
    obtain ⟨L, hL⟩ := clockNTM_reach_scan c u u.length (Nat.le_refl u.length)
    have hdrop1 : u.drop u.length = [] := List.drop_length
    have hdrop2 : u.drop (u.length + 1) = [] := List.drop_eq_nil_of_le (Nat.le_succ u.length)
    rw [hdrop1, hdrop2] at hL
    exact ⟨L, by simpa using hL⟩
  | succ j ih =>
    obtain ⟨L, hL⟩ := ih (Nat.le_of_succ_le hj)
    rw [← Nat.add_assoc, reach, hL, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨none :: L, ?_⟩
    dsimp [stepCfg, clockNTM]
    by_cases hj0 : j = 0
    · subst hj0
      rfl
    · have hjlt : j < c + 1 := hj
      simp [hj0, hjlt]

private lemma clockNTM_minAcceptTime (c : Nat) (u : List Bool) :
    MinAcceptTime (clockNTM c) u (u.length + c + 1) := by
  constructor
  · obtain ⟨L, hL⟩ := clockNTM_reach_after_scan c u (c + 1) (Nat.le_refl (c + 1))
    dsimp [AcceptsIn]
    rw [Nat.add_assoc u.length c 1, hL]
    simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
    rfl
  · intro s hs
    by_cases hsu : s ≤ u.length
    · obtain ⟨L, hL⟩ := clockNTM_reach_scan c u s hsu
      dsimp [AcceptsIn]
      rw [hL]
      simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_false_iff_not, Fin.ext_iff]
      dsimp [clockNTM]
      omega
    · have hlt : u.length < s := Nat.lt_of_not_le hsu
      obtain ⟨j, rfl⟩ : ∃ j, s = u.length + j := ⟨s - u.length, by omega⟩
      have hj : j < c + 1 := by omega
      obtain ⟨L, hL⟩ := clockNTM_reach_after_scan c u j (Nat.le_of_lt hj)
      dsimp [AcceptsIn]
      rw [hL]
      simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_false_iff_not, Fin.ext_iff]
      dsimp [clockNTM]
      omega

private lemma clockNTM_timeFn (c n : Nat) : TimeFnRel (clockNTM c) n (n + c + 1) := by
  dsimp [TimeFnRel]
  constructor
  · refine Or.inr ⟨List.replicate n false, ?_, ?_⟩
    · simp
    · simpa [List.length_replicate] using clockNTM_minAcceptTime c (List.replicate n false)
  · intro u t hlen htmin
    have heq : t = u.length + c + 1 :=
      minAcceptTime_unique htmin (clockNTM_minAcceptTime c u)
    omega

/-! ### Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_307288.main := by
  refine ⟨timeFnRel_exists, @timeFnRel_unique, timeFnRel_mono, approxTimeFn_mono,
    timeFnRel_iff_limit, timeFnRel_of_bound, reach_length_le, fun c => ⟨clockNTM c, clockNTM_timeFn c⟩⟩

end OMA.P_mo_307288

theorem OMA.solution : type_of% @OMA.S_mo_307288.main :=
  OMA.P_mo_307288.main_proof
