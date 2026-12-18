import OMAStatements.S_mo_357397

open OMA.S_mo_357397

/-! ### Part 1: Well-order helpers, step determinism, transfinite uniqueness, and limit laws -/

private theorem wo_not_lt_of_lt {α : Type} (W : WellOrder α) {a b : α} (h : W.lt a b) :
    ¬ W.lt b a :=
  fun hba => W.irrefl a (W.trans h hba)

private theorem wo_cases {α : Type} (W : WellOrder α) (a : α) :
    IsZero W a ∨ (∃ b, IsSuccOf W b a) ∨ IsLimit W a := by
  by_cases h0 : ∃ b, W.lt b a
  · by_cases hlim : ∀ b, W.lt b a → ∃ c, W.lt b c ∧ W.lt c a
    · exact Or.inr (Or.inr ⟨h0, hlim⟩)
    · refine Or.inr (Or.inl ?_)
      apply Classical.byContradiction
      intro hno
      apply hlim
      intro b hba
      apply Classical.byContradiction
      intro hnoc
      apply hno
      refine ⟨b, hba, fun c hbc hca => hnoc ⟨c, hbc, hca⟩⟩
  · exact Or.inl (fun b hba => h0 ⟨b, hba⟩)

private theorem step_det {n : Nat} {M : HigherITTM n} {c c₁ c₂ : Config M}
    (h₁ : Step M c c₁) (h₂ : Step M c c₂) : c₁ = c₂ := by
  unfold Step at h₁ h₂
  cases hp : M.prog c.state with
  | halt =>
      rw [hp] at h₁ h₂; dsimp only at h₁ h₂
      exact h₁.trans h₂.symm
  | branchType1 t sTrue sFalse =>
      rw [hp] at h₁ h₂; dsimp only at h₁ h₂
      rcases h₁ with ⟨ht1, rfl⟩ | ⟨hf1, rfl⟩ <;> rcases h₂ with ⟨ht2, rfl⟩ | ⟨hf2, rfl⟩
      · rfl
      · exact False.elim (hf2 ht1)
      · exact False.elim (hf1 ht2)
      · rfl
  | writeType1 t b mv sNext =>
      rw [hp] at h₁ h₂; dsimp only at h₁ h₂
      exact h₁.trans h₂.symm
  | branchHigher i src dst sTrue sFalse =>
      rw [hp] at h₁ h₂; dsimp only at h₁ h₂
      rcases h₁ with ⟨ht1, rfl⟩ | ⟨hf1, rfl⟩ <;> rcases h₂ with ⟨ht2, rfl⟩ | ⟨hf2, rfl⟩
      · rfl
      · exact False.elim (hf2 ht1)
      · exact False.elim (hf1 ht2)
      · rfl
  | writeHigher i src dst b sNext =>
      rw [hp] at h₁ h₂; dsimp only at h₁ h₂
      exact h₁.trans h₂.symm

private theorem config_ext {n : Nat} {M : HigherITTM n} {c₁ c₂ : Config M}
    (hs : c₁.state = c₂.state)
    (hh : ∀ t, c₁.heads t = c₂.heads t)
    (ht : ∀ (i : Fin (n + 1)) (t : Fin (M.tapeCount i)) (x : TapeObj i.val),
      c₁.tapes i t x ↔ c₂.tapes i t x) :
    c₁ = c₂ := by
  cases c₁
  cases c₂
  dsimp only at hs hh ht
  congr 1
  · funext t; exact hh t
  · funext i t x; exact propext (ht i t x)

private theorem isLimitConfig_unique {n : Nat} {α : Type} {W : WellOrder α} {M : HigherITTM n}
    {run : α → Config M} {a : α} {c₁ c₂ : Config M}
    (h₁ : IsLimitConfig W M run a c₁) (h₂ : IsLimitConfig W M run a c₂) :
    c₁ = c₂ := by
  rcases h₁ with ⟨⟨lam₁, hlam₁a, hge₁⟩, hcof₁, hh₁, ht₁⟩
  rcases h₂ with ⟨⟨lam₂, hlam₂a, hge₂⟩, hcof₂, hh₂, ht₂⟩
  have hle12 : c₁.state.val ≤ c₂.state.val := by
    rcases hcof₂ lam₁ hlam₁a with ⟨β, hlam₁β, hβa, hst⟩
    have := hge₁ β (wo_not_lt_of_lt W hlam₁β) hβa
    rw [hst] at this
    exact this
  have hle21 : c₂.state.val ≤ c₁.state.val := by
    rcases hcof₁ lam₂ hlam₂a with ⟨β, hlam₂β, hβa, hst⟩
    have := hge₂ β (wo_not_lt_of_lt W hlam₂β) hβa
    rw [hst] at this
    exact this
  refine config_ext (Fin.ext (Nat.le_antisymm hle12 hle21)) (fun t => (hh₁ t).trans (hh₂ t).symm) ?_
  intro i t x
  exact (ht₁ i t x).trans (ht₂ i t x).symm

private theorem isLimitConfig_congr {n : Nat} {α : Type} {W : WellOrder α} {M : HigherITTM n}
    {run₁ run₂ : α → Config M} {a : α} {c : Config M}
    (heq : ∀ β, W.lt β a → run₁ β = run₂ β)
    (h : IsLimitConfig W M run₂ a c) :
    IsLimitConfig W M run₁ a c := by
  rcases h with ⟨⟨lam, hlama, hge⟩, hcof, hh, ht⟩
  refine ⟨⟨lam, hlama, fun β h1 h2 => ?_⟩, fun lam' hl' => ?_, hh, fun i t x => ?_⟩
  · rw [heq β h2]; exact hge β h1 h2
  · rcases hcof lam' hl' with ⟨β, h1, h2, h3⟩
    exact ⟨β, h1, h2, by rw [heq β h2]; exact h3⟩
  · refine (ht i t x).trans ⟨?_, ?_⟩
    · rintro ⟨lam', hl', hall⟩
      refine ⟨lam', hl', fun β h1 h2 => ?_⟩
      dsimp only; rw [heq β h2]; exact hall β h1 h2
    · rintro ⟨lam', hl', hall⟩
      refine ⟨lam', hl', fun β h1 h2 => ?_⟩
      dsimp only; rw [← heq β h2]; exact hall β h1 h2

private theorem validRun_unique {n : Nat} (M : HigherITTM n) {α : Type} (W : WellOrder α)
    (c₀ : Config M) (run₁ run₂ : α → Config M)
    (h₁ : ValidRunFrom W M c₀ run₁) (h₂ : ValidRunFrom W M c₀ run₂) :
    ∀ a, run₁ a = run₂ a := by
  intro a
  refine W.wf.induction (C := fun x => run₁ x = run₂ x) a (fun x ih => ?_)
  rcases wo_cases W x with hz | ⟨b, hsucc⟩ | hlim
  · exact (h₁.1 x hz).trans (h₂.1 x hz).symm
  · have hb : run₁ b = run₂ b := ih b hsucc.1
    have hs1 : Step M (run₁ b) (run₁ x) := h₁.2.1 b x hsucc
    have hs2 : Step M (run₁ b) (run₂ x) := hb ▸ h₂.2.1 b x hsucc
    exact step_det hs1 hs2
  · have hl1 := h₁.2.2 x hlim
    have hl2 := isLimitConfig_congr ih (h₂.2.2 x hlim)
    exact isLimitConfig_unique hl1 hl2

private theorem limit_laws {α : Type} (W : WellOrder α) (P : α → Prop) (a : α)
    (hlim : IsLimit W a) :
    (LimInfAt W P a → LimSupAt W P a) ∧
    (∀ Q : Prop, (∃ lam, W.lt lam a ∧ ∀ β, ¬ W.lt β lam → W.lt β a → (P β ↔ Q)) →
      (LimInfAt W P a ↔ Q) ∧ (LimSupAt W P a ↔ Q)) ∧
    ((∀ β₁ β₂, W.lt β₁ β₂ → W.lt β₂ a → P β₁ → P β₂) →
      (LimInfAt W P a ↔ ∃ β, W.lt β a ∧ P β)) := by
  have hInfSup : LimInfAt W P a → LimSupAt W P a := by
    rintro ⟨lam₁, hl1a, hall⟩ lam₂ hl2a
    rcases W.trichotomy lam₁ lam₂ with h12 | rfl | h21
    · rcases hlim.2 lam₂ hl2a with ⟨β, h2β, hβa⟩
      have h1β := W.trans h12 h2β
      exact ⟨β, h2β, hβa, hall β (wo_not_lt_of_lt W h1β) hβa⟩
    · rcases hlim.2 lam₁ hl1a with ⟨β, h1β, hβa⟩
      exact ⟨β, h1β, hβa, hall β (wo_not_lt_of_lt W h1β) hβa⟩
    · rcases hlim.2 lam₁ hl1a with ⟨β, h1β, hβa⟩
      exact ⟨β, W.trans h21 h1β, hβa, hall β (wo_not_lt_of_lt W h1β) hβa⟩
  refine ⟨hInfSup, ?_, ?_⟩
  · intro Q ⟨lam, hlama, hconst⟩
    have hq_inf : Q → LimInfAt W P a :=
      fun hq => ⟨lam, hlama, fun β h1 h2 => (hconst β h1 h2).mpr hq⟩
    have hsup_q : LimSupAt W P a → Q := by
      intro hsup
      rcases hsup lam hlama with ⟨β, h1, h2, hp⟩
      exact (hconst β (wo_not_lt_of_lt W h1) h2).mp hp
    exact ⟨⟨fun h => hsup_q (hInfSup h), hq_inf⟩, ⟨hsup_q, fun hq => hInfSup (hq_inf hq)⟩⟩
  · intro hmono
    constructor
    · rintro ⟨lam, hlama, hall⟩
      exact ⟨lam, hlama, hall lam (W.irrefl lam) hlama⟩
    · rintro ⟨β₀, hβ₀a, hp₀⟩
      refine ⟨β₀, hβ₀a, fun β hnotlt hβa => ?_⟩
      rcases W.trichotomy β₀ β with hlt | rfl | hgt
      · exact hmono β₀ β hlt hβa hp₀
      · exact hp₀
      · exact False.elim (hnotlt hgt)

/-! ### Part 2: Type-2 tape compression and explicit ω-step tagging machine -/

private theorem tagReal_inj (k : Nat) (j₁ j₂ : Fin k) (r₁ r₂ : TapeObj 1)
    (heq : tagReal k j₁ r₁ = tagReal k j₂ r₂) : j₁ = j₂ ∧ r₁ = r₂ := by
  have hpt : ∀ m : Nat, tagReal k j₁ r₁ m ↔ tagReal k j₂ r₂ m := by
    intro m; rw [heq]
  have hj : j₁ = j₂ := by
    have h1 := (hpt j₁.val).mp (Or.inl rfl)
    rcases h1 with h1eq | ⟨hk, _⟩
    · exact Fin.ext h1eq
    · exact False.elim (Nat.not_lt_of_le hk j₁.isLt)
  subst hj
  refine ⟨rfl, ?_⟩
  funext (m : Nat)
  apply propext
  have h2 := hpt (k + m)
  have hne : k + m ≠ j₁.val := Nat.ne_of_gt (Nat.lt_of_lt_of_le j₁.isLt (Nat.le_add_right k m))
  have hle : k ≤ k + m := Nat.le_add_right k m
  have hsub : k + m - k = m := Nat.add_sub_cancel_left k m
  constructor
  · intro hr1
    rcases h2.mp (Or.inr ⟨hle, hsub.symm ▸ hr1⟩) with hbad | ⟨_, hr2⟩
    · exact False.elim (hne hbad)
    · rwa [hsub] at hr2
  · intro hr2
    rcases h2.mpr (Or.inr ⟨hle, hsub.symm ▸ hr2⟩) with hbad | ⟨_, hr1⟩
    · exact False.elim (hne hbad)
    · rwa [hsub] at hr1

private theorem packType2_tagReal_iff (k : Nat) {α : Type} (T : α → Fin k → TapeObj 2)
    (β : α) (j : Fin k) (r : TapeObj 1) :
    packType2 k T β (tagReal k j r) ↔ T β j r := by
  constructor
  · rintro ⟨j', r', heq, ht⟩
    rcases tagReal_inj k j j' r r' heq with ⟨rfl, rfl⟩
    exact ht
  · intro ht
    exact ⟨j, r, rfl, ht⟩

private theorem packType2_commutes (k : Nat) {α : Type} (W : WellOrder α)
    (T : α → Fin k → TapeObj 2) (a : α) (j : Fin k) (r : TapeObj 1) :
    (LimInfAt W (fun β => packType2 k T β (tagReal k j r)) a ↔
      LimInfAt W (fun β => T β j r) a) ∧
    (LimSupAt W (fun β => packType2 k T β (tagReal k j r)) a ↔
      LimSupAt W (fun β => T β j r) a) := by
  have heq : (fun β => packType2 k T β (tagReal k j r)) = (fun β => T β j r) := by
    funext β
    exact propext (packType2_tagReal_iff k T β j r)
  rw [heq]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Explicit 2-tape type-1 ITTM (`n = 0`) that copies input `r` on tape `0` to `tagReal k j r`
    on tape `1` in `ω` steps. -/
private def tagMachine (k : Nat) (j : Fin k) : HigherITTM 0 where
  numStates := k + 5
  hStates := Nat.zero_lt_succ (k + 4)
  tapeCount := fun _ => 2
  hTape0 := Nat.zero_lt_succ 1
  prog := fun s =>
    if hs : s.val < k then
      Instr.writeType1 ⟨1, Nat.lt_succ_self 1⟩ (decide (s.val = j.val)) Move.right
        ⟨s.val + 1, by omega⟩
    else if s.val = k then
      Instr.branchType1 ⟨0, Nat.zero_lt_succ 1⟩ ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
    else if s.val = k + 1 then
      Instr.writeType1 ⟨0, Nat.zero_lt_succ 1⟩ true Move.right ⟨k + 3, by omega⟩
    else if s.val = k + 2 then
      Instr.writeType1 ⟨0, Nat.zero_lt_succ 1⟩ false Move.right ⟨k + 4, by omega⟩
    else if s.val = k + 3 then
      Instr.writeType1 ⟨1, Nat.lt_succ_self 1⟩ true Move.right ⟨k, by omega⟩
    else
      Instr.writeType1 ⟨1, Nat.lt_succ_self 1⟩ false Move.right ⟨k, by omega⟩

private theorem updateTape_self {n : Nat} {M : HigherITTM n}
    (tapes : (i : Fin (n + 1)) → Fin (M.tapeCount i) → TapeObj (i.val + 1))
    (i : Fin (n + 1)) (t : Fin (M.tapeCount i)) (T : TapeObj (i.val + 1)) :
    updateTape tapes i t T i t = T := by
  unfold updateTape
  rw [dif_pos rfl, if_pos rfl]

private theorem updateTape_other_idx {n : Nat} {M : HigherITTM n}
    (tapes : (i : Fin (n + 1)) → Fin (M.tapeCount i) → TapeObj (i.val + 1))
    (i : Fin (n + 1)) (t s : Fin (M.tapeCount i)) (T : TapeObj (i.val + 1))
    (hne : s ≠ t) :
    updateTape tapes i t T i s = tapes i s := by
  unfold updateTape
  rw [dif_pos rfl, if_neg hne]

private theorem updateTape_other_level {n : Nat} {M : HigherITTM n}
    (tapes : (i : Fin (n + 1)) → Fin (M.tapeCount i) → TapeObj (i.val + 1))
    (i j : Fin (n + 1)) (t : Fin (M.tapeCount i)) (s : Fin (M.tapeCount j))
    (T : TapeObj (i.val + 1)) (hne : j ≠ i) :
    updateTape tapes i t T j s = tapes j s := by
  unfold updateTape
  rw [dif_neg hne]

private theorem setBit_same_true (r : TapeObj 1) (m : Nat) (hr : r m) :
    setBit (i := 0) r m true = r := by
  funext (x : Nat)
  apply propext
  change (x = m ∨ r x) ↔ r x
  constructor
  · rintro (rfl | hx)
    · exact hr
    · exact hx
  · exact Or.inr

private theorem setBit_same_false (r : TapeObj 1) (m : Nat) (hr : ¬ r m) :
    setBit (i := 0) r m false = r := by
  funext (x : Nat)
  apply propext
  change (x ≠ m ∧ r x) ↔ r x
  constructor
  · rintro ⟨_, hx⟩; exact hx
  · intro hx; exact ⟨fun heq => hr (heq ▸ hx), hx⟩

private theorem setBit_at (T : TapeObj 1) (m : Nat) (b : Bool) :
    setBit (i := 0) T m b m ↔ b = true := by
  cases b
  · change (m ≠ m ∧ T m) ↔ false = true
    exact ⟨fun h => False.elim (h.1 rfl), fun h => Bool.noConfusion h⟩
  · change (m = m ∨ T m) ↔ true = true
    exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩

private theorem setBit_ne (T : TapeObj 1) (m x : Nat) (b : Bool) (hne : x ≠ m) :
    setBit (i := 0) T m b x ↔ T x := by
  cases b
  · change (x ≠ m ∧ T x) ↔ T x
    exact ⟨fun h => h.2, fun hx => ⟨hne, hx⟩⟩
  · change (x = m ∨ T x) ↔ T x
    exact ⟨fun h => h.elim (fun heq => False.elim (hne heq)) id, Or.inr⟩

private noncomputable def stepFun {n : Nat} (M : HigherITTM n) (c : Config M) : Config M :=
  match M.prog c.state with
  | .halt => c
  | .branchType1 t sTrue sFalse =>
      @ite _ (c.tapes ⟨0, Nat.zero_lt_succ n⟩ t (c.heads t)) (Classical.propDecidable _)
        { c with state := sTrue }
        { c with state := sFalse }
  | .writeType1 t b mv sNext =>
      {
        state := sNext
        heads := updateHead c.heads t (applyMove (c.heads t) mv)
        tapes := updateTape c.tapes ⟨0, Nat.zero_lt_succ n⟩ t
          (setBit (i := 0) (c.tapes ⟨0, Nat.zero_lt_succ n⟩ t) (c.heads t) b)
      }
  | .branchHigher i src dst sTrue sFalse =>
      let S : TapeObj (i.val + 1) :=
        c.tapes ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩ src
      let T : TapeObj (i.val + 2) :=
        c.tapes ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ dst
      @ite _ (T S) (Classical.propDecidable _)
        { c with state := sTrue }
        { c with state := sFalse }
  | .writeHigher i src dst b sNext =>
      let S : TapeObj (i.val + 1) :=
        c.tapes ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩ src
      let T : TapeObj (i.val + 2) :=
        c.tapes ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ dst
      {
        state := sNext
        heads := c.heads
        tapes := updateTape c.tapes ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ dst
          (setBit (i := i.val + 1) T S b)
      }

private theorem step_stepFun {n : Nat} (M : HigherITTM n) (c : Config M) :
    Step M c (stepFun M c) := by
  unfold Step stepFun
  cases hp : M.prog c.state with
  | halt => rfl
  | branchType1 t sTrue sFalse =>
      dsimp only
      by_cases h : c.tapes ⟨0, Nat.zero_lt_succ n⟩ t (c.heads t)
      · exact Or.inl ⟨h, if_pos h⟩
      · exact Or.inr ⟨h, if_neg h⟩
  | writeType1 t b mv sNext => rfl
  | branchHigher i src dst sTrue sFalse =>
      dsimp only
      by_cases h : c.tapes ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ dst
          (c.tapes ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩ src)
      · exact Or.inl ⟨h, if_pos h⟩
      · exact Or.inr ⟨h, if_neg h⟩
  | writeHigher i src dst b sNext => rfl

private noncomputable def iterConfig {n : Nat} (M : HigherITTM n) (c₀ : Config M) :
    Nat → Config M
  | 0 => c₀
  | t + 1 => stepFun M (iterConfig M c₀ t)

private theorem fin0_ne_fin1 {k : Nat} {j : Fin k} :
    (⟨0, Nat.zero_lt_succ 1⟩ : Fin ((tagMachine k j).tapeCount ⟨0, Nat.zero_lt_succ 0⟩)) ≠
      ⟨1, Nat.lt_succ_self 1⟩ :=
  fun h => Nat.zero_ne_one (congrArg Fin.val h)

private theorem fin1_ne_fin0 {k : Nat} {j : Fin k} :
    (⟨1, Nat.lt_succ_self 1⟩ : Fin ((tagMachine k j).tapeCount ⟨0, Nat.zero_lt_succ 0⟩)) ≠
      ⟨0, Nat.zero_lt_succ 1⟩ :=
  fun h => Nat.zero_ne_one (congrArg Fin.val h).symm

private theorem tagMachine_phaseA (k : Nat) (j : Fin k) (r : TapeObj 1) :
    ∀ t : Nat, t ≤ k →
      let c := iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) t
      c.state.val = t ∧
      c.heads ⟨0, Nat.zero_lt_succ 1⟩ = 0 ∧
      c.heads ⟨1, Nat.lt_succ_self 1⟩ = t ∧
      c.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ = r ∧
      (∀ x : Nat, c.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩ x ↔ (x < t ∧ x = j.val)) := by
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨rfl, rfl, rfl, rfl, fun x => ?_⟩
      change False ↔ (x < 0 ∧ x = j.val)
      exact ⟨fun h => False.elim h, fun h => False.elim (Nat.not_lt_zero x h.1)⟩
  | succ t ih =>
      intro htk
      rcases ih (Nat.le_of_succ_le htk) with ⟨hst, hh0, hh1, ht0, ht1⟩
      let c := iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) t
      have hstc : c.state.val = t := hst
      have hh0c : c.heads ⟨0, Nat.zero_lt_succ 1⟩ = 0 := hh0
      have hh1c : c.heads ⟨1, Nat.lt_succ_self 1⟩ = t := hh1
      have hst_lt : c.state.val < k := by omega
      have hst_succ_lt : c.state.val + 1 < (tagMachine k j).numStates := by
        show c.state.val + 1 < k + 5; omega
      have hprog : (tagMachine k j).prog c.state =
          Instr.writeType1 ⟨1, Nat.lt_succ_self 1⟩ (decide (c.state.val = j.val)) Move.right
            ⟨c.state.val + 1, hst_succ_lt⟩ := by
        unfold tagMachine
        dsimp only
        rw [dif_pos hst_lt]
      have hnext : iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) (t + 1) =
          { state := ⟨c.state.val + 1, hst_succ_lt⟩
            heads := updateHead c.heads ⟨1, Nat.lt_succ_self 1⟩ (applyMove (c.heads ⟨1, Nat.lt_succ_self 1⟩) Move.right)
            tapes := updateTape c.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩
              (setBit (i := 0) (c.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩)
                (c.heads ⟨1, Nat.lt_succ_self 1⟩) (decide (c.state.val = j.val))) } := by
        show stepFun (tagMachine k j) c = _
        unfold stepFun
        rw [hprog]
      dsimp only
      rw [hnext]
      refine ⟨by dsimp only; omega, ?_, ?_, ?_, ?_⟩
      · dsimp only [updateHead]; rw [if_neg fin0_ne_fin1]; exact hh0c
      · dsimp only [updateHead, applyMove]; rw [if_pos rfl]; omega
      · dsimp only
        rw [updateTape_other_idx _ _ _ _ _ fin0_ne_fin1]
        exact ht0
      · intro x
        dsimp only
        rw [updateTape_self, hh1c, hstc]
        by_cases hxt : x = t
        · subst hxt
          rw [setBit_at, decide_eq_true_iff]
          exact ⟨fun h => ⟨Nat.lt_succ_self x, h⟩, fun h => h.2⟩
        · rw [setBit_ne _ _ _ _ hxt, ht1 x]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

private theorem tagMachine_phaseB (k : Nat) (j : Fin k) (r : TapeObj 1) :
    ∀ m : Nat,
      let c := iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) (k + 3 * m)
      c.state.val = k ∧
      c.heads ⟨0, Nat.zero_lt_succ 1⟩ = m ∧
      c.heads ⟨1, Nat.lt_succ_self 1⟩ = k + m ∧
      c.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ = r ∧
      (∀ x : Nat, c.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩ x ↔
        (x < k + m ∧ tagReal k j r x)) := by
  intro m
  have hk0 : k < (tagMachine k j).numStates := by show k < k + 5; omega
  have hk1 : k + 1 < (tagMachine k j).numStates := by show k + 1 < k + 5; omega
  have hk2 : k + 2 < (tagMachine k j).numStates := by show k + 2 < k + 5; omega
  have hk3 : k + 3 < (tagMachine k j).numStates := by show k + 3 < k + 5; omega
  have hk4 : k + 4 < (tagMachine k j).numStates := by show k + 4 < k + 5; omega
  induction m with
  | zero =>
      have hA := tagMachine_phaseA k j r k (Nat.le_refl k)
      rcases hA with ⟨hst, hh0, hh1, ht0, ht1⟩
      dsimp only
      refine ⟨hst, hh0, hh1, ht0, fun x => ?_⟩
      change (iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) k).tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩ x ↔ _
      rw [ht1 x]
      unfold tagReal
      constructor
      · rintro ⟨hxk, hxj⟩; exact ⟨hxk, Or.inl hxj⟩
      · rintro ⟨hxk, hxj | ⟨hge, _⟩⟩
        · exact ⟨hxk, hxj⟩
        · exact False.elim (Nat.not_lt_of_le hge hxk)
  | succ m ih =>
      rcases ih with ⟨hst, hh0, hh1, ht0, ht1⟩
      let c0 := iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) (k + 3 * m)
      let c1 := iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) (k + 3 * m + 1)
      let c2 := iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) (k + 3 * m + 2)
      let c3 := iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) (k + 3 * (m + 1))
      have hst0 : c0.state.val = k := hst
      have hh00 : c0.heads ⟨0, Nat.zero_lt_succ 1⟩ = m := hh0
      have hh10 : c0.heads ⟨1, Nat.lt_succ_self 1⟩ = k + m := hh1
      have hprog0 : (tagMachine k j).prog c0.state =
          Instr.branchType1 ⟨0, Nat.zero_lt_succ 1⟩ ⟨k + 1, hk1⟩ ⟨k + 2, hk2⟩ := by
        unfold tagMachine; dsimp only
        rw [dif_neg (by omega), if_pos hst0]
      have hread : c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ (c0.heads ⟨0, Nat.zero_lt_succ 1⟩) ↔ r m := by
        rw [ht0, hh00]
      by_cases hrm : r m
      · have hc1 : c1 = { c0 with state := ⟨k + 1, hk1⟩ } := by
          show stepFun (tagMachine k j) c0 = _
          unfold stepFun; rw [hprog0]
          have htr : c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ (c0.heads ⟨0, Nat.zero_lt_succ 1⟩) :=
            hread.mpr hrm
          dsimp only; exact if_pos htr
        have hprog1 : (tagMachine k j).prog c1.state =
            Instr.writeType1 ⟨0, Nat.zero_lt_succ 1⟩ true Move.right ⟨k + 3, hk3⟩ := by
          rw [hc1]; unfold tagMachine; dsimp only
          rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]
        have hc2 : c2 = {
            state := ⟨k + 3, hk3⟩
            heads := updateHead c0.heads ⟨0, Nat.zero_lt_succ 1⟩ (m + 1)
            tapes := c0.tapes } := by
          show stepFun (tagMachine k j) c1 = _
          unfold stepFun; rw [hprog1, hc1]
          dsimp only [applyMove]
          rw [hh00]
          have htp : updateTape c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩
              (setBit (i := 0) (c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩) m true) = c0.tapes := by
            funext i s
            have hiz : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
            subst hiz
            by_cases hs0 : s = ⟨0, Nat.zero_lt_succ 1⟩
            · subst hs0
              rw [updateTape_self, ht0, setBit_same_true r m hrm]
            · rw [updateTape_other_idx _ _ _ _ _ hs0]
          rw [htp]
        have hprog2 : (tagMachine k j).prog c2.state =
            Instr.writeType1 ⟨1, Nat.lt_succ_self 1⟩ true Move.right ⟨k, hk0⟩ := by
          rw [hc2]; unfold tagMachine; dsimp only
          rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        have hc3 : c3 = {
            state := ⟨k, hk0⟩
            heads := updateHead (updateHead c0.heads ⟨0, Nat.zero_lt_succ 1⟩ (m + 1)) ⟨1, Nat.lt_succ_self 1⟩ (k + m + 1)
            tapes := updateTape c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩
              (setBit (i := 0) (c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩) (k + m) true) } := by
          show stepFun (tagMachine k j) c2 = _
          unfold stepFun; rw [hprog2, hc2]
          dsimp only [updateHead, applyMove]
          rw [if_neg fin1_ne_fin0, hh10]
        change c3.state.val = k ∧ c3.heads ⟨0, Nat.zero_lt_succ 1⟩ = m + 1 ∧
          c3.heads ⟨1, Nat.lt_succ_self 1⟩ = k + (m + 1) ∧
          c3.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ = r ∧
          (∀ x : Nat, c3.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩ x ↔ (x < k + (m + 1) ∧ tagReal k j r x))
        rw [hc3]
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · dsimp only [updateHead]; rw [if_neg fin0_ne_fin1, if_pos rfl]
        · dsimp only [updateHead]; rw [if_pos rfl]; omega
        · dsimp only; rw [updateTape_other_idx _ _ _ _ _ fin0_ne_fin1]; exact ht0
        · intro x; dsimp only; rw [updateTape_self]
          by_cases hxkm : x = k + m
          · subst hxkm
            rw [setBit_at]
            refine ⟨fun _ => ⟨by omega, Or.inr ⟨Nat.le_add_right k m, ?_⟩⟩, fun _ => rfl⟩
            rwa [Nat.add_sub_cancel_left]
          · rw [setBit_ne _ _ _ _ hxkm, ht1 x]
            exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
      · have hc1 : c1 = { c0 with state := ⟨k + 2, hk2⟩ } := by
          show stepFun (tagMachine k j) c0 = _
          unfold stepFun; rw [hprog0]
          have hfl : ¬ c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ (c0.heads ⟨0, Nat.zero_lt_succ 1⟩) :=
            fun h => hrm (hread.mp h)
          dsimp only; exact if_neg hfl
        have hprog1 : (tagMachine k j).prog c1.state =
            Instr.writeType1 ⟨0, Nat.zero_lt_succ 1⟩ false Move.right ⟨k + 4, hk4⟩ := by
          rw [hc1]; unfold tagMachine; dsimp only
          rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        have hc2 : c2 = {
            state := ⟨k + 4, hk4⟩
            heads := updateHead c0.heads ⟨0, Nat.zero_lt_succ 1⟩ (m + 1)
            tapes := c0.tapes } := by
          show stepFun (tagMachine k j) c1 = _
          unfold stepFun; rw [hprog1, hc1]
          dsimp only [applyMove]
          rw [hh00]
          have htp : updateTape c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩
              (setBit (i := 0) (c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩) m false) = c0.tapes := by
            funext i s
            have hiz : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
            subst hiz
            by_cases hs0 : s = ⟨0, Nat.zero_lt_succ 1⟩
            · subst hs0
              rw [updateTape_self, ht0, setBit_same_false r m hrm]
            · rw [updateTape_other_idx _ _ _ _ _ hs0]
          rw [htp]
        have hprog2 : (tagMachine k j).prog c2.state =
            Instr.writeType1 ⟨1, Nat.lt_succ_self 1⟩ false Move.right ⟨k, hk0⟩ := by
          rw [hc2]; unfold tagMachine; dsimp only
          rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hc3 : c3 = {
            state := ⟨k, hk0⟩
            heads := updateHead (updateHead c0.heads ⟨0, Nat.zero_lt_succ 1⟩ (m + 1)) ⟨1, Nat.lt_succ_self 1⟩ (k + m + 1)
            tapes := updateTape c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩
              (setBit (i := 0) (c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩) (k + m) false) } := by
          show stepFun (tagMachine k j) c2 = _
          unfold stepFun; rw [hprog2, hc2]
          dsimp only [updateHead, applyMove]
          rw [if_neg fin1_ne_fin0, hh10]
        change c3.state.val = k ∧ c3.heads ⟨0, Nat.zero_lt_succ 1⟩ = m + 1 ∧
          c3.heads ⟨1, Nat.lt_succ_self 1⟩ = k + (m + 1) ∧
          c3.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ = r ∧
          (∀ x : Nat, c3.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩ x ↔ (x < k + (m + 1) ∧ tagReal k j r x))
        rw [hc3]
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · dsimp only [updateHead]; rw [if_neg fin0_ne_fin1, if_pos rfl]
        · dsimp only [updateHead]; rw [if_pos rfl]; omega
        · dsimp only; rw [updateTape_other_idx _ _ _ _ _ fin0_ne_fin1]; exact ht0
        · intro x; dsimp only; rw [updateTape_self]
          by_cases hxkm : x = k + m
          · subst hxkm
            rw [setBit_at]
            constructor
            · intro h; exact Bool.noConfusion h
            · rintro ⟨_, htag⟩
              rcases htag with hbad | ⟨_, hrx⟩
              · exact False.elim (Nat.ne_of_gt (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right k m)) hbad)
              · rw [Nat.add_sub_cancel_left] at hrx
                exact False.elim (hrm hrx)
          · rw [setBit_ne _ _ _ _ hxkm, ht1 x]
            exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

private theorem tagMachine_phaseB_all (k : Nat) (j : Fin k) (r : TapeObj 1) :
    ∀ t : Nat, k ≤ t →
      let c := iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) t
      k ≤ c.state.val ∧
      c.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ = r ∧
      (∀ x : Nat, x < k + (t - k) / 3 →
        (c.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩ x ↔ tagReal k j r x)) := by
  intro t hkt
  have hk1 : k + 1 < (tagMachine k j).numStates := by show k + 1 < k + 5; omega
  have hk2 : k + 2 < (tagMachine k j).numStates := by show k + 2 < k + 5; omega
  have hk3 : k + 3 < (tagMachine k j).numStates := by show k + 3 < k + 5; omega
  have hk4 : k + 4 < (tagMachine k j).numStates := by show k + 4 < k + 5; omega
  let m := (t - k) / 3
  let rem := (t - k) % 3
  have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
  have hbase := tagMachine_phaseB k j r m
  rcases hbase with ⟨hst, hh0, hh1, ht0, ht1⟩
  let c0 := iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) (k + 3 * m)
  have hst0 : c0.state.val = k := hst
  have hh00 : c0.heads ⟨0, Nat.zero_lt_succ 1⟩ = m := hh0
  have hprog0 : (tagMachine k j).prog c0.state =
      Instr.branchType1 ⟨0, Nat.zero_lt_succ 1⟩ ⟨k + 1, hk1⟩ ⟨k + 2, hk2⟩ := by
    unfold tagMachine; dsimp only
    rw [dif_neg (by omega), if_pos hst0]
  have hread : c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ (c0.heads ⟨0, Nat.zero_lt_succ 1⟩) ↔ r m := by
    rw [ht0, hh00]
  rcases hrem with hr0 | hr1 | hr2
  · have hteq : t = k + 3 * m := by omega
    dsimp only
    rw [hteq]
    exact ⟨by omega, ht0, fun x hx => (ht1 x).trans ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩⟩
  · have hteq : t = k + 3 * m + 1 := by omega
    let c1 := iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) (k + 3 * m + 1)
    dsimp only
    rw [hteq]
    by_cases hrm : r m
    · have hc1 : c1 = { c0 with state := ⟨k + 1, hk1⟩ } := by
        show stepFun (tagMachine k j) c0 = _
        unfold stepFun; rw [hprog0]
        have htr : c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ (c0.heads ⟨0, Nat.zero_lt_succ 1⟩) :=
          hread.mpr hrm
        dsimp only; exact if_pos htr
      change k ≤ c1.state.val ∧ c1.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ = r ∧
        (∀ x : Nat, x < k + (k + 3 * m + 1 - k) / 3 →
          (c1.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩ x ↔ tagReal k j r x))
      rw [hc1]
      exact ⟨by dsimp only; omega, ht0, fun x hx => (ht1 x).trans ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩⟩
    · have hc1 : c1 = { c0 with state := ⟨k + 2, hk2⟩ } := by
        show stepFun (tagMachine k j) c0 = _
        unfold stepFun; rw [hprog0]
        have hfl : ¬ c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ (c0.heads ⟨0, Nat.zero_lt_succ 1⟩) :=
          fun h => hrm (hread.mp h)
        dsimp only; exact if_neg hfl
      change k ≤ c1.state.val ∧ c1.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ = r ∧
        (∀ x : Nat, x < k + (k + 3 * m + 1 - k) / 3 →
          (c1.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩ x ↔ tagReal k j r x))
      rw [hc1]
      exact ⟨by dsimp only; omega, ht0, fun x hx => (ht1 x).trans ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩⟩
  · have hteq : t = k + 3 * m + 2 := by omega
    dsimp only
    rw [hteq]
    let c1 := iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) (k + 3 * m + 1)
    by_cases hrm : r m
    · have hc1 : c1 = { c0 with state := ⟨k + 1, hk1⟩ } := by
        show stepFun (tagMachine k j) c0 = _
        unfold stepFun; rw [hprog0]
        have htr : c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ (c0.heads ⟨0, Nat.zero_lt_succ 1⟩) :=
          hread.mpr hrm
        dsimp only; exact if_pos htr
      have hprog1 : (tagMachine k j).prog c1.state =
          Instr.writeType1 ⟨0, Nat.zero_lt_succ 1⟩ true Move.right ⟨k + 3, hk3⟩ := by
        rw [hc1]; unfold tagMachine; dsimp only
        rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]
      have hc2 : iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) (k + 3 * m + 2) =
          { state := ⟨k + 3, hk3⟩
            heads := updateHead c0.heads ⟨0, Nat.zero_lt_succ 1⟩ (m + 1)
            tapes := c0.tapes } := by
        show stepFun (tagMachine k j) c1 = _
        unfold stepFun; rw [hprog1, hc1]; dsimp only [applyMove]; rw [hh00]
        have htp : updateTape c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩
            (setBit (i := 0) (c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩) m true) = c0.tapes := by
          funext i s
          have hiz : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
          subst hiz
          by_cases hs0 : s = ⟨0, Nat.zero_lt_succ 1⟩
          · subst hs0; rw [updateTape_self, ht0, setBit_same_true r m hrm]
          · rw [updateTape_other_idx _ _ _ _ _ hs0]
        rw [htp]
      rw [hc2]
      exact ⟨by dsimp only; omega, ht0, fun x hx => (ht1 x).trans ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩⟩
    · have hc1 : c1 = { c0 with state := ⟨k + 2, hk2⟩ } := by
        show stepFun (tagMachine k j) c0 = _
        unfold stepFun; rw [hprog0]
        have hfl : ¬ c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ (c0.heads ⟨0, Nat.zero_lt_succ 1⟩) :=
          fun h => hrm (hread.mp h)
        dsimp only; exact if_neg hfl
      have hprog1 : (tagMachine k j).prog c1.state =
          Instr.writeType1 ⟨0, Nat.zero_lt_succ 1⟩ false Move.right ⟨k + 4, hk4⟩ := by
        rw [hc1]; unfold tagMachine; dsimp only
        rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      have hc2 : iterConfig (tagMachine k j) (initConfig (tagMachine k j) r) (k + 3 * m + 2) =
          { state := ⟨k + 4, hk4⟩
            heads := updateHead c0.heads ⟨0, Nat.zero_lt_succ 1⟩ (m + 1)
            tapes := c0.tapes } := by
        show stepFun (tagMachine k j) c1 = _
        unfold stepFun; rw [hprog1, hc1]; dsimp only [applyMove]; rw [hh00]
        have htp : updateTape c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩
            (setBit (i := 0) (c0.tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩) m false) = c0.tapes := by
          funext i s
          have hiz : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
          subst hiz
          by_cases hs0 : s = ⟨0, Nat.zero_lt_succ 1⟩
          · subst hs0; rw [updateTape_self, ht0, setBit_same_false r m hrm]
          · rw [updateTape_other_idx _ _ _ _ _ hs0]
        rw [htp]
      rw [hc2]
      exact ⟨by dsimp only; omega, ht0, fun x hx => (ht1 x).trans ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩⟩

private theorem tagMachine_computes (k : Nat) (j : Fin k) (Wω : WellOrder (Option Nat))
    (hlt_nat : ∀ m n, Wω.lt (some m) (some n) ↔ m < n)
    (hlt_top : ∀ m, Wω.lt (some m) none) :
    ∃ (M : HigherITTM 0) (ht1 : 1 < M.tapeCount ⟨0, Nat.zero_lt_succ 0⟩),
      ∀ (r : TapeObj 1),
        ∃ run : Option Nat → Config M,
          ValidRunFrom Wω M (initConfig M r) run ∧
          (run none).tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, ht1⟩ = tagReal k j r := by
  refine ⟨tagMachine k j, Nat.lt_succ_self 1, fun r => ?_⟩
  let M := tagMachine k j
  have hkM : k < M.numStates := by show k < k + 5; omega
  let cLim : Config M := {
    state := ⟨k, hkM⟩
    heads := fun _ => 0
    tapes := fun i s =>
      if s.val = 0 then (Fin.ext (by omega) : i = ⟨0, Nat.zero_lt_succ 0⟩) ▸ r
      else (Fin.ext (by omega) : i = ⟨0, Nat.zero_lt_succ 0⟩) ▸ tagReal k j r
  }
  let run : Option Nat → Config M := fun o =>
    match o with
    | some t => iterConfig M (initConfig M r) t
    | none => cLim
  refine ⟨run, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a hz
    cases a with
    | none => exact False.elim (hz (some 0) (hlt_top 0))
    | some t =>
        cases t with
        | zero => rfl
        | succ t' => exact False.elim (hz (some t') ((hlt_nat t' (t' + 1)).mpr (Nat.lt_succ_self t')))
  · intro b a hsucc
    cases b with
    | none =>
        cases a with
        | none => exact False.elim (Wω.irrefl none hsucc.1)
        | some t => exact False.elim (wo_not_lt_of_lt Wω (hlt_top t) hsucc.1)
    | some tb =>
        cases a with
        | none =>
            exact False.elim (hsucc.2 (some (tb + 1)) ((hlt_nat tb (tb + 1)).mpr (Nat.lt_succ_self tb)) (hlt_top (tb + 1)))
        | some ta =>
            have hlt : tb < ta := (hlt_nat tb ta).mp hsucc.1
            have hta : ta = tb + 1 := by
              by_cases hgt : tb + 1 < ta
              · exact False.elim (hsucc.2 (some (tb + 1)) ((hlt_nat _ _).mpr (Nat.lt_succ_self tb)) ((hlt_nat _ _).mpr hgt))
              · omega
            subst hta
            exact step_stepFun M (iterConfig M (initConfig M r) tb)
  · intro a hlim
    cases a with
    | some t =>
        cases t with
        | zero =>
            rcases hlim.1 with ⟨b, hb⟩
            cases b with
            | none => exact False.elim (wo_not_lt_of_lt Wω (hlt_top 0) hb)
            | some tb => exact False.elim (Nat.not_lt_zero tb ((hlt_nat tb 0).mp hb))
        | succ t' =>
            rcases hlim.2 (some t') ((hlt_nat _ _).mpr (Nat.lt_succ_self t')) with ⟨c, h1, h2⟩
            cases c with
            | none => exact False.elim (wo_not_lt_of_lt Wω (hlt_top (t' + 1)) h2)
            | some tc =>
                have hlt1 := (hlt_nat t' tc).mp h1
                have hlt2 := (hlt_nat tc (t' + 1)).mp h2
                omega
    | none =>
        refine ⟨?_, ?_, fun _ => rfl, ?_⟩
        · refine ⟨some k, hlt_top k, fun β hnotlt hlt => ?_⟩
          cases β with
          | none => exact False.elim (Wω.irrefl none hlt)
          | some t =>
              have hkt : k ≤ t := by
                have : ¬ t < k := fun h => hnotlt ((hlt_nat t k).mpr h)
                omega
              exact (tagMachine_phaseB_all k j r t hkt).1
        · intro lam hlam
          cases lam with
          | none => exact False.elim (Wω.irrefl none hlam)
          | some t =>
              refine ⟨some (k + 3 * (t + 1)), (hlt_nat _ _).mpr (by omega), hlt_top _, ?_⟩
              exact Fin.ext (tagMachine_phaseB k j r (t + 1)).1
        · intro i s x
          have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
          subst hi
          have hslt : s.val < 2 := s.isLt
          by_cases hs0 : s.val = 0
          · have hs : s = ⟨0, Nat.zero_lt_succ 1⟩ := Fin.ext hs0
            subst hs
            dsimp only [run, cLim]
            constructor
            · intro hrx
              refine ⟨some k, hlt_top k, fun β hnotlt hlt => ?_⟩
              cases β with
              | none => exact False.elim (Wω.irrefl none hlt)
              | some t =>
                  have hkt : k ≤ t := by
                    have : ¬ t < k := fun h => hnotlt ((hlt_nat t k).mpr h)
                    omega
                  rw [(tagMachine_phaseB_all k j r t hkt).2.1]
                  exact hrx
            · rintro ⟨lam, hlam, hall⟩
              cases lam with
              | none => exact False.elim (Wω.irrefl none hlam)
              | some t =>
                  let t' := max t k
                  have h1 : ¬ Wω.lt (some t') (some t) := by
                    rw [hlt_nat]; omega
                  have hsat := hall (some t') h1 (hlt_top t')
                  have hkt' : k ≤ t' := Nat.le_max_right t k
                  dsimp only [run] at hsat
                  rw [(tagMachine_phaseB_all k j r t' hkt').2.1] at hsat
                  exact hsat
          · have hs1 : s.val = 1 := by omega
            have hs : s = ⟨1, Nat.lt_succ_self 1⟩ := Fin.ext hs1
            subst hs
            let xn : Nat := x
            dsimp only [run, cLim]
            constructor
            · intro htag
              let T0 := k + 3 * (xn + 1)
              refine ⟨some T0, hlt_top T0, fun β hnotlt hlt => ?_⟩
              cases β with
              | none => exact False.elim (Wω.irrefl none hlt)
              | some t =>
                  have hT0t : T0 ≤ t := by
                    have : ¬ t < T0 := fun h => hnotlt ((hlt_nat t T0).mpr h)
                    omega
                  have hkt : k ≤ t := by omega
                  have hlt_x : xn < k + (t - k) / 3 := by omega
                  exact ((tagMachine_phaseB_all k j r t hkt).2.2 xn hlt_x).mpr htag
            · rintro ⟨lam, hlam, hall⟩
              cases lam with
              | none => exact False.elim (Wω.irrefl none hlam)
              | some t =>
                  let T0 := max t (k + 3 * (xn + 1))
                  have h1 : ¬ Wω.lt (some T0) (some t) := by
                    rw [hlt_nat]; omega
                  have hsat := hall (some T0) h1 (hlt_top T0)
                  have hkt : k ≤ T0 := by omega
                  have hlt_x : xn < k + (T0 - k) / 3 := by omega
                  exact ((tagMachine_phaseB_all k j r T0 hkt).2.2 xn hlt_x).mp hsat
  · rfl

/-! ### Part 3: liminf / limsup De Morgan duality at limit stages -/

private theorem limInf_limSup_duality {α : Type} (W : WellOrder α) (P : α → Prop) (a : α)
    (hlim : IsLimit W a) :
    (LimInfAt W (fun β => ¬ P β) a ↔ ¬ LimSupAt W P a) ∧
    (LimSupAt W P a ↔ ¬ LimInfAt W (fun β => ¬ P β) a) := by
  have h1 : LimInfAt W (fun β => ¬ P β) a ↔ ¬ LimSupAt W P a := by
    constructor
    · rintro ⟨lam, hlama, hall⟩ hsup
      rcases hsup lam hlama with ⟨β, h1, h2, hp⟩
      exact hall β (wo_not_lt_of_lt W h1) h2 hp
    · intro hnsup
      apply Classical.byContradiction
      intro hninf
      apply hnsup
      intro lam hlama
      rcases hlim.2 lam hlama with ⟨lam', hll', hl'a⟩
      apply Classical.byContradiction
      intro hno
      apply hninf
      refine ⟨lam', hl'a, fun β hnotlt hβa hp => ?_⟩
      have hlβ : W.lt lam β := by
        rcases W.trichotomy lam' β with hlt | rfl | hgt
        · exact W.trans hll' hlt
        · exact hll'
        · exact False.elim (hnotlt hgt)
      exact hno ⟨β, hlβ, hβa, hp⟩
  refine ⟨h1, ?_⟩
  constructor
  · intro hsup hinf; exact h1.mp hinf hsup
  · intro hninf
    apply Classical.byContradiction
    intro hnsup
    exact hninf (h1.mpr hnsup)

/-! ### Part 4: General Hamkins-Lewis-Welch transfinite snapshot looping theorem -/

private theorem transfinite_looping {n : Nat} (M : HigherITTM n) (Q δ : Type)
    (WQ : WellOrder Q) (Wδ : WellOrder δ) (W : WellOrder (Q × δ))
    (hlex : ∀ p₁ p₂, W.lt p₁ p₂ ↔ WQ.lt p₁.1 p₂.1 ∨ (p₁.1 = p₂.1 ∧ Wδ.lt p₁.2 p₂.2))
    (hzδ : ∃ z : δ, IsZero Wδ z)
    (hNoMax : ∀ r : δ, ∃ r' : δ, Wδ.lt r r')
    (c₀ : Config M) (seg : δ → Config M)
    (hSeg : ValidRunFrom Wδ M c₀ seg)
    (hGe : ∀ r : δ, ConfigLe c₀ (seg r))
    (hGlob : IsGlobalLimitConfig Wδ M seg c₀)
    (hNoHalt : ∀ r : δ, ¬ IsHalted M (seg r)) :
    ValidRunFrom W M c₀ (fun p => seg p.2) ∧ (∀ p : Q × δ, ¬ IsHalted M (seg p.2)) := by
  rcases hzδ with ⟨z, hz⟩
  have hsegz : seg z = c₀ := hSeg.1 z hz
  refine ⟨⟨?_, ?_, ?_⟩, fun p => hNoHalt p.2⟩
  · intro ⟨q, r⟩ hzp
    have hzr : IsZero Wδ r := fun r' hr' =>
      hzp (q, r') ((hlex (q, r') (q, r)).mpr (Or.inr ⟨rfl, hr'⟩))
    exact hSeg.1 r hzr
  · intro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ hsucc
    have hlt := (hlex (q₁, r₁) (q₂, r₂)).mp hsucc.1
    rcases hlt with hqlt | ⟨hqeq, hrlt⟩
    · rcases hNoMax r₁ with ⟨r₁', hr₁'⟩
      exact False.elim (hsucc.2 (q₁, r₁')
        ((hlex _ _).mpr (Or.inr ⟨rfl, hr₁'⟩))
        ((hlex _ _).mpr (Or.inl hqlt)))
    · subst hqeq
      have hsuccδ : IsSuccOf Wδ r₁ r₂ :=
        ⟨hrlt, fun r' h1 h2 =>
          hsucc.2 (q₁, r')
            ((hlex _ _).mpr (Or.inr ⟨rfl, h1⟩))
            ((hlex _ _).mpr (Or.inr ⟨rfl, h2⟩))⟩
      exact hSeg.2.1 r₁ r₂ hsuccδ
  · intro ⟨q, r⟩ hlim
    by_cases hzr : IsZero Wδ r
    · have hsegr : seg r = c₀ := hSeg.1 r hzr
      have hq_nonz : ∃ q₀, WQ.lt q₀ q := by
        rcases hlim.1 with ⟨⟨q₀, r₀⟩, hlt⟩
        rcases (hlex _ _).mp hlt with hqlt | ⟨_, hrlt⟩
        · exact ⟨q₀, hqlt⟩
        · exact False.elim (hzr r₀ hrlt)
      rcases wo_cases WQ q with hqz | ⟨q₀, hqsucc⟩ | hqlim
      · rcases hq_nonz with ⟨q₀, hlt⟩
        exact False.elim (hqz q₀ hlt)
      · -- q is immediate successor of q₀: limit approaches through (q₀, β) as β → ∞ in Wδ
        dsimp only; rw [hsegr]
        rcases hGlob with ⟨⟨lamS, hgeS⟩, hcofS, hh0, htGlob⟩
        refine ⟨?_, ?_, hh0, ?_⟩
        · refine ⟨(q₀, lamS), (hlex _ _).mpr (Or.inl hqsucc.1), fun ⟨q', β⟩ hnotlt hlt => ?_⟩
          have hq'eq : q' = q₀ := by
            rcases (hlex _ _).mp hlt with hq'lt | ⟨rfl, hrlt⟩
            · rcases WQ.trichotomy q' q₀ with h1 | rfl | h2
              · exact False.elim (hnotlt ((hlex _ _).mpr (Or.inl h1)))
              · rfl
              · exact False.elim (hqsucc.2 q' h2 hq'lt)
            · exact False.elim (hzr β hrlt)
          subst q'
          have hnotltβ : ¬ Wδ.lt β lamS := fun h => hnotlt ((hlex _ _).mpr (Or.inr ⟨rfl, h⟩))
          exact hgeS β hnotltβ
        · intro ⟨q', β'⟩ hlt
          rcases (hlex _ _).mp hlt with hq'lt | ⟨rfl, hrlt⟩
          · rcases WQ.trichotomy q' q₀ with h1 | heq | h2
            · rcases hcofS z with ⟨β, _, hst⟩
              exact ⟨(q₀, β), (hlex _ _).mpr (Or.inl h1), (hlex _ _).mpr (Or.inl hqsucc.1), hst⟩
            · subst q'
              rcases hcofS β' with ⟨β, hβ, hst⟩
              exact ⟨(q₀, β), (hlex _ _).mpr (Or.inr ⟨rfl, hβ⟩), (hlex _ _).mpr (Or.inl hqsucc.1), hst⟩
            · exact False.elim (hqsucc.2 q' h2 hq'lt)
          · exact False.elim (hzr β' hrlt)
        · intro i t x
          rw [htGlob i t x]
          constructor
          · rintro ⟨lam, hall⟩
            refine ⟨(q₀, lam), (hlex _ _).mpr (Or.inl hqsucc.1), fun ⟨q', β⟩ hnotlt hlt => ?_⟩
            have hq'eq : q' = q₀ := by
              rcases (hlex _ _).mp hlt with hq'lt | ⟨rfl, hrlt⟩
              · rcases WQ.trichotomy q' q₀ with h1 | rfl | h2
                · exact False.elim (hnotlt ((hlex _ _).mpr (Or.inl h1)))
                · rfl
                · exact False.elim (hqsucc.2 q' h2 hq'lt)
              · exact False.elim (hzr β hrlt)
            subst q'
            exact hall β (fun h => hnotlt ((hlex _ _).mpr (Or.inr ⟨rfl, h⟩)))
          · rintro ⟨⟨q', lam⟩, hlt, hall⟩
            rcases (hlex _ _).mp hlt with hq'lt | ⟨rfl, hrlt⟩
            · rcases WQ.trichotomy q' q₀ with h1 | heq | h2
              · refine ⟨z, fun β _ => ?_⟩
                exact hall (q₀, β) (wo_not_lt_of_lt W ((hlex _ _).mpr (Or.inl h1)))
                  ((hlex _ _).mpr (Or.inl hqsucc.1))
              · subst q'
                refine ⟨lam, fun β hnotlt => ?_⟩
                have hnotltW : ¬ W.lt (q₀, β) (q₀, lam) := by
                  intro hW
                  rcases (hlex _ _).mp hW with hbad | ⟨_, hβlt⟩
                  · exact WQ.irrefl q₀ hbad
                  · exact hnotlt hβlt
                exact hall (q₀, β) hnotltW ((hlex _ _).mpr (Or.inl hqsucc.1))
              · exact False.elim (hqsucc.2 q' h2 hq'lt)
            · exact False.elim (hzr lam hrlt)
      · -- q is a limit in WQ: monotone lower bound hGe and cofinal (q'', z) copies of c₀
        dsimp only; rw [hsegr]
        rcases hq_nonz with ⟨q₀, hq₀q⟩
        refine ⟨?_, ?_, hGlob.2.2.1, ?_⟩
        · exact ⟨(q₀, z), (hlex _ _).mpr (Or.inl hq₀q), fun ⟨_, β⟩ _ _ => (hGe β).1⟩
        · intro ⟨q', β'⟩ hlt
          have hq'lt : WQ.lt q' q := by
            rcases (hlex _ _).mp hlt with h1 | ⟨rfl, h2⟩
            · exact h1
            · exact False.elim (hzr β' h2)
          rcases hqlim.2 q' hq'lt with ⟨q'', h1, h2⟩
          exact ⟨(q'', z), (hlex _ _).mpr (Or.inl h1), (hlex _ _).mpr (Or.inl h2), by dsimp only; rw [hsegz]⟩
        · intro i t x
          constructor
          · intro hc0
            exact ⟨(q₀, z), (hlex _ _).mpr (Or.inl hq₀q), fun ⟨_, β⟩ _ _ => (hGe β).2 i t x hc0⟩
          · rintro ⟨⟨q', β'⟩, hlt, hall⟩
            have hq'lt : WQ.lt q' q := by
              rcases (hlex _ _).mp hlt with h1 | ⟨rfl, h2⟩
              · exact h1
              · exact False.elim (hzr β' h2)
            rcases hqlim.2 q' hq'lt with ⟨q'', h1, h2⟩
            have hsat := hall (q'', z) (wo_not_lt_of_lt W ((hlex _ _).mpr (Or.inl h1)))
              ((hlex _ _).mpr (Or.inl h2))
            dsimp only at hsat; rwa [hsegz] at hsat
    · -- r is not zero in Wδ, so r is a limit in Wδ
      have hr_nonz : ∃ r₀, Wδ.lt r₀ r := by
        apply Classical.byContradiction
        intro hno; exact hzr (fun r₀ hr₀ => hno ⟨r₀, hr₀⟩)
      have hrlim : IsLimit Wδ r := by
        refine ⟨hr_nonz, fun r₁ hr₁ => ?_⟩
        rcases hlim.2 (q, r₁) ((hlex _ _).mpr (Or.inr ⟨rfl, hr₁⟩)) with ⟨⟨q', r'⟩, h1, h2⟩
        have hq'eq : q' = q := by
          rcases (hlex _ _).mp h1 with hqlt1 | ⟨rfl, _⟩
          · rcases (hlex _ _).mp h2 with hqlt2 | ⟨heq, _⟩
            · exact False.elim (WQ.irrefl q (WQ.trans hqlt1 hqlt2))
            · dsimp only at heq; subst q'
              exact False.elim (WQ.irrefl q hqlt1)
          · rfl
        subst q'
        have hr1' : Wδ.lt r₁ r' := by
          rcases (hlex _ _).mp h1 with hbad | ⟨_, h⟩
          · exact False.elim (WQ.irrefl q hbad)
          · exact h
        have hr'2 : Wδ.lt r' r := by
          rcases (hlex _ _).mp h2 with hbad | ⟨_, h⟩
          · exact False.elim (WQ.irrefl q hbad)
          · exact h
        exact ⟨r', hr1', hr'2⟩
      rcases hSeg.2.2 r hrlim with ⟨⟨lamS, hlamSr, hgeS⟩, hcofS, hh0, htS⟩
      refine ⟨?_, ?_, hh0, ?_⟩
      · refine ⟨(q, lamS), (hlex _ _).mpr (Or.inr ⟨rfl, hlamSr⟩), fun ⟨q', β⟩ hnotlt hlt => ?_⟩
        have hq'eq : q' = q := by
          rcases (hlex _ _).mp hlt with hq'lt | ⟨rfl, _⟩
          · exact False.elim (hnotlt ((hlex _ _).mpr (Or.inl hq'lt)))
          · rfl
        subst q'
        have hβlt : Wδ.lt β r := by
          rcases (hlex _ _).mp hlt with hbad | ⟨_, h⟩
          · exact False.elim (WQ.irrefl q hbad)
          · exact h
        have hnotltβ : ¬ Wδ.lt β lamS := fun h => hnotlt ((hlex _ _).mpr (Or.inr ⟨rfl, h⟩))
        exact hgeS β hnotltβ hβlt
      · intro ⟨q', β'⟩ hlt
        rcases (hlex _ _).mp hlt with hq'lt | ⟨heq, hβ'lt⟩
        · rcases hr_nonz with ⟨r₀, hr₀r⟩
          rcases hcofS r₀ hr₀r with ⟨β, _, hβr, hst⟩
          exact ⟨(q, β), (hlex _ _).mpr (Or.inl hq'lt), (hlex _ _).mpr (Or.inr ⟨rfl, hβr⟩), hst⟩
        · dsimp only at heq; subst q'
          rcases hcofS β' hβ'lt with ⟨β, hβ'β, hβr, hst⟩
          exact ⟨(q, β), (hlex _ _).mpr (Or.inr ⟨rfl, hβ'β⟩), (hlex _ _).mpr (Or.inr ⟨rfl, hβr⟩), hst⟩
      · intro i t x
        rw [htS i t x]
        constructor
        · rintro ⟨lam, hlamr, hall⟩
          refine ⟨(q, lam), (hlex _ _).mpr (Or.inr ⟨rfl, hlamr⟩), fun ⟨q', β⟩ hnotlt hlt => ?_⟩
          have hq'eq : q' = q := by
            rcases (hlex _ _).mp hlt with hq'lt | ⟨rfl, _⟩
            · exact False.elim (hnotlt ((hlex _ _).mpr (Or.inl hq'lt)))
            · rfl
          subst q'
          have hβlt : Wδ.lt β r := by
            rcases (hlex _ _).mp hlt with hbad | ⟨_, h⟩
            · exact False.elim (WQ.irrefl q hbad)
            · exact h
          exact hall β (fun h => hnotlt ((hlex _ _).mpr (Or.inr ⟨rfl, h⟩))) hβlt
        · rintro ⟨⟨q', lam⟩, hlt, hall⟩
          rcases (hlex _ _).mp hlt with hq'lt | ⟨heq, hlamr⟩
          · rcases hr_nonz with ⟨r₀, hr₀r⟩
            refine ⟨r₀, hr₀r, fun β _ hβr => ?_⟩
            exact hall (q, β) (wo_not_lt_of_lt W ((hlex _ _).mpr (Or.inl hq'lt)))
              ((hlex _ _).mpr (Or.inr ⟨rfl, hβr⟩))
          · dsimp only at heq; subst q'
            refine ⟨lam, hlamr, fun β hnotlt hβr => ?_⟩
            have hnotltW : ¬ W.lt (q, β) (q, lam) := by
              intro hW
              rcases (hlex _ _).mp hW with hbad | ⟨_, hβlt⟩
              · exact WQ.irrefl q hbad
              · exact hnotlt hβlt
            exact hall (q, β) hnotltW ((hlex _ _).mpr (Or.inr ⟨rfl, hβr⟩))

/-! ### Part 5: 3-step type-2 real equality decision vs. type-1 finite-time impossibility -/

/-- Concrete 1-type-2-tape ITTM (`n = 1`) deciding equality `r₁ = r₂` in 3 steps. -/
private def eqMachine : HigherITTM 1 where
  numStates := 4
  hStates := Nat.zero_lt_succ 3
  tapeCount := fun i => if i.val = 0 then 2 else 1
  hTape0 := Nat.zero_lt_succ 1
  prog := fun s =>
    if s.val = 0 then
      Instr.writeHigher ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 0⟩ true ⟨1, by omega⟩
    else if s.val = 1 then
      Instr.branchHigher ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_succ 0⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    else
      Instr.halt

private theorem validRun_nat {n : Nat} (M : HigherITTM n) (c₀ : Config M)
    (W : WellOrder Nat) (hlt : ∀ a b, W.lt a b ↔ a < b) :
    ValidRunFrom W M c₀ (iterConfig M c₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a hz
    cases a with
    | zero => rfl
    | succ a' => exact False.elim (hz a' ((hlt a' (a' + 1)).mpr (Nat.lt_succ_self a')))
  · intro b a hsucc
    have hba : b < a := (hlt b a).mp hsucc.1
    have ha : a = b + 1 := by
      by_cases hgt : b + 1 < a
      · exact False.elim (hsucc.2 (b + 1) ((hlt _ _).mpr (Nat.lt_succ_self b)) ((hlt _ _).mpr hgt))
      · omega
    subst ha
    exact step_stepFun M (iterConfig M c₀ b)
  · intro a hlim
    cases a with
    | zero =>
        rcases hlim.1 with ⟨b, hb⟩
        exact False.elim (Nat.not_lt_zero b ((hlt b 0).mp hb))
    | succ a' =>
        rcases hlim.2 a' ((hlt _ _).mpr (Nat.lt_succ_self a')) with ⟨c, h1, h2⟩
        have hlt1 := (hlt a' c).mp h1
        have hlt2 := (hlt c (a' + 1)).mp h2
        omega

private theorem eqMachine_decides :
    ∃ (M : HigherITTM 1) (sAcc sRej : Fin M.numStates),
      sAcc ≠ sRej ∧
      (∀ (W : WellOrder Nat), (∀ a b, W.lt a b ↔ a < b) →
        ∀ (r₁ r₂ : TapeObj 1),
          ∃ run : Nat → Config M,
            ValidRunFrom W M (initConfig2 M r₁ r₂) run ∧
            IsHalted M (run 3) ∧
            ((run 3).state = sAcc ↔ r₁ = r₂) ∧
            ((run 3).state = sRej ↔ r₁ ≠ r₂)) := by
  refine ⟨eqMachine, ⟨2, by decide⟩, ⟨3, by decide⟩, by decide, fun W hlt r₁ r₂ => ?_⟩
  let c0 := initConfig2 eqMachine r₁ r₂
  let run := iterConfig eqMachine c0
  refine ⟨run, validRun_nat eqMachine c0 W hlt, ?_⟩
  have hc1 : run 1 = {
      state := ⟨1, by decide⟩
      heads := c0.heads
      tapes := updateTape c0.tapes ⟨1, by decide⟩ ⟨0, by decide⟩
        (setBit (i := 1) (emptyTape 1) r₁ true) } := by
    show stepFun eqMachine c0 = _
    unfold stepFun eqMachine c0 initConfig2
    dsimp only
    rfl
  have hmem : (run 1).tapes ⟨1, by decide⟩ ⟨0, by decide⟩
      ((run 1).tapes ⟨0, by decide⟩ ⟨1, by decide⟩) ↔ r₁ = r₂ := by
    rw [hc1]
    dsimp only
    rw [updateTape_self]
    rw [updateTape_other_level _ _ _ _ _ _ (by decide)]
    dsimp only [c0, initConfig2, setBit, emptyTape]
    constructor
    · rintro (heq | hfl)
      · exact heq.symm
      · exact False.elim hfl
    · intro heq; exact Or.inl heq.symm
  have hprog1 : eqMachine.prog (run 1).state =
      Instr.branchHigher ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_succ 0⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ := by
    rw [hc1]; rfl
  by_cases heq : r₁ = r₂
  · have hc2 : run 2 = { run 1 with state := ⟨2, by decide⟩ } := by
      show stepFun eqMachine (run 1) = _
      unfold stepFun; rw [hprog1]
      have ht : (run 1).tapes ⟨1, by decide⟩ ⟨0, by decide⟩ ((run 1).tapes ⟨0, by decide⟩ ⟨1, by decide⟩) :=
        hmem.mpr heq
      exact if_pos ht
    have hc3 : run 3 = run 2 := by
      show stepFun eqMachine (run 2) = run 2
      unfold stepFun; rw [hc2]; rfl
    rw [hc3, hc2]
    refine ⟨rfl, ⟨fun _ => heq, fun _ => rfl⟩, ⟨fun h => False.elim (by cases h), fun h => False.elim (h heq)⟩⟩
  · have hc2 : run 2 = { run 1 with state := ⟨3, by decide⟩ } := by
      show stepFun eqMachine (run 1) = _
      unfold stepFun; rw [hprog1]
      have hf : ¬ (run 1).tapes ⟨1, by decide⟩ ⟨0, by decide⟩ ((run 1).tapes ⟨0, by decide⟩ ⟨1, by decide⟩) :=
        fun h => heq (hmem.mp h)
      exact if_neg hf
    have hc3 : run 3 = run 2 := by
      show stepFun eqMachine (run 2) = run 2
      unfold stepFun; rw [hc2]; rfl
    rw [hc3, hc2]
    refine ⟨rfl, ⟨fun h => False.elim (by cases h), fun h => False.elim (heq h)⟩, ⟨fun _ => heq, fun _ => rfl⟩⟩

private theorem type1_locality (M : HigherITTM 0) (K : Nat) (c₁ c₂ : Config M) :
    ∀ t : Nat, t ≤ K →
      c₁.state = c₂.state →
      c₁.heads = c₂.heads →
      (∀ s, c₁.heads s = 0) →
      (∀ s m, m ≤ K → (c₁.tapes ⟨0, Nat.zero_lt_succ 0⟩ s m ↔ c₂.tapes ⟨0, Nat.zero_lt_succ 0⟩ s m)) →
      (iterConfig M c₁ t).state = (iterConfig M c₂ t).state ∧
      (iterConfig M c₁ t).heads = (iterConfig M c₂ t).heads ∧
      (∀ s, (iterConfig M c₁ t).heads s ≤ t) ∧
      (∀ s m, m ≤ K →
        ((iterConfig M c₁ t).tapes ⟨0, Nat.zero_lt_succ 0⟩ s m ↔
         (iterConfig M c₂ t).tapes ⟨0, Nat.zero_lt_succ 0⟩ s m)) := by
  intro t
  induction t with
  | zero =>
      intro _ hst hh hh0 htp
      exact ⟨hst, hh, fun s => by dsimp only [iterConfig]; rw [hh0 s]; exact Nat.le_refl 0, htp⟩
  | succ t ih =>
      intro htk hst hh hh0 htp
      rcases ih (Nat.le_of_succ_le htk) hst hh hh0 htp with ⟨hst', hh', hbd', htp'⟩
      let a := iterConfig M c₁ t
      let b := iterConfig M c₂ t
      change (stepFun M a).state = (stepFun M b).state ∧
        (stepFun M a).heads = (stepFun M b).heads ∧
        (∀ s, (stepFun M a).heads s ≤ t + 1) ∧
        (∀ s m, m ≤ K →
          ((stepFun M a).tapes ⟨0, Nat.zero_lt_succ 0⟩ s m ↔
           (stepFun M b).tapes ⟨0, Nat.zero_lt_succ 0⟩ s m))
      unfold stepFun
      rw [← hst']
      cases hpr : M.prog a.state with
      | halt =>
          exact ⟨hst', hh', fun s => Nat.le_succ_of_le (hbd' s), htp'⟩
      | branchType1 s sTrue sFalse =>
          have hhd_le : a.heads s ≤ K := Nat.le_trans (hbd' s) (Nat.le_of_succ_le htk)
          have hbit : a.tapes ⟨0, Nat.zero_lt_succ 0⟩ s (a.heads s) ↔
              b.tapes ⟨0, Nat.zero_lt_succ 0⟩ s (b.heads s) := by
            rw [← hh']; exact htp' s (a.heads s) hhd_le
          dsimp only
          by_cases h : a.tapes ⟨0, Nat.zero_lt_succ 0⟩ s (a.heads s)
          · have hb : b.tapes ⟨0, Nat.zero_lt_succ 0⟩ s (b.heads s) := hbit.mp h
            rw [if_pos h, if_pos hb]
            exact ⟨rfl, hh', fun s' => Nat.le_succ_of_le (hbd' s'), htp'⟩
          · have hb : ¬ b.tapes ⟨0, Nat.zero_lt_succ 0⟩ s (b.heads s) := fun h' => h (hbit.mpr h')
            rw [if_neg h, if_neg hb]
            exact ⟨rfl, hh', fun s' => Nat.le_succ_of_le (hbd' s'), htp'⟩
      | writeType1 s bit mv sNext =>
          refine ⟨rfl, ?_, ?_, ?_⟩
          · dsimp only; rw [hh']
          · intro s'
            dsimp only [updateHead]
            by_cases hs' : s' = s
            · subst hs'
              rw [if_pos rfl]
              have hle : a.heads s' ≤ t := hbd' s'
              cases mv <;> dsimp only [applyMove] <;> omega
            · rw [if_neg hs']
              exact Nat.le_succ_of_le (hbd' s')
          · intro s' m hm
            dsimp only
            by_cases hs' : s' = s
            · subst hs'
              rw [updateTape_self, updateTape_self, ← hh']
              by_cases hmeq : m = a.heads s'
              · subst hmeq; rw [setBit_at, setBit_at]
              · rw [setBit_ne _ _ _ _ hmeq, setBit_ne _ _ _ _ hmeq]
                exact htp' s' m hm
            · rw [updateTape_other_idx _ _ _ _ _ hs', updateTape_other_idx _ _ _ _ _ hs']
              exact htp' s' m hm
      | branchHigher i _ _ _ _ => exact False.elim (Nat.not_lt_zero i.val i.isLt)
      | writeHigher i _ _ _ _ => exact False.elim (Nat.not_lt_zero i.val i.isLt)

private theorem type1_cannot_decide_eq (M : HigherITTM 0) (K : Nat)
    (sAcc : Fin M.numStates) (W : WellOrder Nat) (hlt : ∀ a b, W.lt a b ↔ a < b) :
    ¬ (∀ (r₁ r₂ : TapeObj 1) (run : Nat → Config M),
        ValidRunFrom W M (initConfig2 M r₁ r₂) run →
        ((run K).state = sAcc ↔ r₁ = r₂)) := by
  intro hdec
  let r₁ : TapeObj 1 := emptyTape 0
  let r₂ : TapeObj 1 := emptyTape 0
  let r₂' : TapeObj 1 := fun m => m = K + 1
  have hne : r₁ ≠ r₂' := by
    intro heq
    have hpt : r₁ (K + 1) ↔ r₂' (K + 1) := by rw [heq]
    exact hpt.mpr rfl
  let c1 := initConfig2 M r₁ r₂
  let c2 := initConfig2 M r₁ r₂'
  have htp_init : ∀ s m, m ≤ K →
      (c1.tapes ⟨0, Nat.zero_lt_succ 0⟩ s m ↔ c2.tapes ⟨0, Nat.zero_lt_succ 0⟩ s m) := by
    intro s m hm
    dsimp only [c1, c2, initConfig2]
    by_cases hs0 : s.val = 0
    · simp only [hs0, ite_true]
    · by_cases hs1 : s.val = 1
      · simp only [hs1, ite_true]
        change False ↔ m = K + 1
        exact ⟨fun h => False.elim h, fun heq => by omega⟩
      · simp only [hs0, hs1, ite_false]
  have hloc := type1_locality M K c1 c2 K (Nat.le_refl K) rfl rfl (fun _ => rfl) htp_init
  have hacc1 : (iterConfig M c1 K).state = sAcc :=
    (hdec r₁ r₂ (iterConfig M c1) (validRun_nat M c1 W hlt)).mpr rfl
  have hacc2 : (iterConfig M c2 K).state = sAcc := hloc.1.symm.trans hacc1
  have heq : r₁ = r₂' :=
    (hdec r₁ r₂' (iterConfig M c2) (validRun_nat M c2 W hlt)).mp hacc2
  exact hne heq

theorem OMA.solution : type_of% @OMA.S_mo_357397.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n M α W c₀ run₁ run₂ h₁ h₂
    exact validRun_unique M W c₀ run₁ run₂ h₁ h₂
  · intro α W P a hlim
    exact limit_laws W P a hlim
  · exact tagReal_inj
  · intro k α W T a j r
    exact packType2_commutes k W T a j r
  · exact tagMachine_computes
  · intro α W P a hlim
    exact limInf_limSup_duality W P a hlim
  · intro n M Q δ WQ Wδ W hlex hzδ hNoMax c₀ seg hSeg hGe hGlob hNoHalt
    exact transfinite_looping M Q δ WQ Wδ W hlex hzδ hNoMax c₀ seg hSeg hGe hGlob hNoHalt
  · exact eqMachine_decides
  · exact type1_cannot_decide_eq
