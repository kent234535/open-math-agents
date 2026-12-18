import OMAStatements.S_mo_221628

open OMA.S_mo_221628

namespace OMA.S_mo_221628.Proof

/-! ### Part 0: Basic order, liminf, and head-movement lemmas -/

private theorem le_refl (M : OrdinalModel) (α : M.Ord) : M.le α α :=
  Or.inr rfl

private theorem lt_of_lt_of_le (M : OrdinalModel) {α β γ : M.Ord}
    (h1 : M.lt α β) (h2 : M.le β γ) : M.lt α γ := by
  rcases h2 with hlt | rfl
  · exact M.lt_trans h1 hlt
  · exact h1

private theorem not_lt_of_le (M : OrdinalModel) {α β : M.Ord}
    (h1 : M.le α β) (h2 : M.lt β α) : False := by
  rcases h1 with hlt | rfl
  · exact M.lt_irrefl α (M.lt_trans hlt h2)
  · exact M.lt_irrefl α h2

private theorem succ_le_iff_lt (M : OrdinalModel) {α β : M.Ord} :
    M.le (M.succ α) β ↔ M.lt α β := by
  constructor
  · intro h
    exact lt_of_lt_of_le M (M.lt_succ α) h
  · intro h
    rcases M.succ_le_of_lt h with hEq | hLt
    · exact Or.inr hEq
    · exact Or.inl hLt

private theorem succ_inj (M : OrdinalModel) {α β : M.Ord}
    (h : M.succ α = M.succ β) : α = β := by
  rcases M.lt_trichotomy α β with hlt | hEq | hgt
  · have hle : M.le (M.succ α) β := (succ_le_iff_lt M).2 hlt
    rw [h] at hle
    exact False.elim (not_lt_of_le M hle (M.lt_succ β))
  · exact hEq
  · have hle : M.le (M.succ β) α := (succ_le_iff_lt M).2 hgt
    rw [← h] at hle
    exact False.elim (not_lt_of_le M hle (M.lt_succ α))

private theorem zero_ne_succ (M : OrdinalModel) (α : M.Ord) : M.zero ≠ M.succ α := by
  intro h
  rcases M.zero_le α with rfl | hlt
  · have h1 := M.lt_succ M.zero
    rw [← h] at h1
    exact M.lt_irrefl M.zero h1
  · have h1 := M.lt_trans hlt (M.lt_succ α)
    rw [← h] at h1
    exact M.lt_irrefl M.zero h1

private theorem ord_cases (M : OrdinalModel) (τ : M.Ord) :
    τ = M.zero ∨ (∃ β, τ = M.succ β) ∨ M.IsLimit τ := by
  rcases M.zero_le τ with rfl | hpos
  · exact Or.inl rfl
  · have hne0 : τ ≠ M.zero := fun h => by
      rw [h] at hpos
      exact M.lt_irrefl M.zero hpos
    by_cases hs : ∃ β, τ = M.succ β
    · exact Or.inr (Or.inl hs)
    · refine Or.inr (Or.inr ⟨hne0, fun α hEq => hs ⟨α, hEq⟩⟩)

private theorem boolLt_irrefl (a : Bool) : ¬ BoolLt a a := by
  intro ⟨h1, h2⟩
  rw [h1] at h2
  cases h2

private theorem boolLt_trans {a b c : Bool} (h1 : BoolLt a b) (h2 : BoolLt b c) :
    BoolLt a c := by
  rw [h1.2] at h2
  cases h2.1

private theorem boolLt_trichotomy (a b : Bool) :
    BoolLt a b ∨ a = b ∨ BoolLt b a := by
  cases a <;> cases b
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl rfl)

private theorem isLimInf_unique (M : OrdinalModel) {X : Type} (ltX : X → X → Prop)
    (irrefl : ∀ x, ¬ ltX x x)
    (trans : ∀ {x y z}, ltX x y → ltX y z → ltX x z)
    (trich : ∀ x y, ltX x y ∨ x = y ∨ ltX y x)
    {lim : M.Ord} {f : M.Ord → X} {v₁ v₂ : X}
    (h1 : IsLimInf M ltX lim f v₁) (h2 : IsLimInf M ltX lim f v₂) :
    v₁ = v₂ := by
  rcases trich v₁ v₂ with hlt | hEq | hgt
  · rcases h2.1 v₁ hlt with ⟨α, hα, hAll⟩
    rcases h1.2 α hα with ⟨τ, hατ, hτ, hle⟩
    have hgt' := hAll τ hατ hτ
    rcases hle with hlt' | hEq'
    · exact False.elim (irrefl v₁ (trans hgt' hlt'))
    · rw [hEq'] at hgt'
      exact False.elim (irrefl v₁ hgt')
  · exact hEq
  · rcases h1.1 v₂ hgt with ⟨α, hα, hAll⟩
    rcases h2.2 α hα with ⟨τ, hατ, hτ, hle⟩
    have hgt' := hAll τ hατ hτ
    rcases hle with hlt' | hEq'
    · exact False.elim (irrefl v₂ (trans hgt' hlt'))
    · rw [hEq'] at hgt'
      exact False.elim (irrefl v₂ hgt')

private theorem isLimInf_congr (M : OrdinalModel) {X : Type} (ltX : X → X → Prop)
    {lim : M.Ord} {f g : M.Ord → X} {v : X}
    (hfg : ∀ τ, M.lt τ lim → f τ = g τ)
    (hf : IsLimInf M ltX lim f v) :
    IsLimInf M ltX lim g v := by
  constructor
  · intro u hu
    rcases hf.1 u hu with ⟨α, hα, hAll⟩
    refine ⟨α, hα, fun τ hατ hτ => ?_⟩
    rw [← hfg τ hτ]
    exact hAll τ hατ hτ
  · intro α hα
    rcases hf.2 α hα with ⟨τ, hατ, hτ, hle⟩
    refine ⟨τ, hατ, hτ, ?_⟩
    rw [← hfg τ hτ]
    exact hle

private theorem isLimInf_nat_le_of_lt (M : OrdinalModel) {lim : M.Ord}
    {f : M.Ord → Nat} {N v : Nat}
    (hBound : ∀ τ, M.lt τ lim → f τ < N)
    (hLim : IsLimInf M Nat.lt lim f v) :
    v ≤ N := by
  by_cases hle : v ≤ N
  · exact hle
  · have hgt : N < v := Nat.lt_of_not_ge hle
    rcases hLim.1 N hgt with ⟨α, hα, hAll⟩
    have h1 := hAll α (le_refl M α) hα
    have h2 := hBound α hα
    exact False.elim (Nat.lt_irrefl N (Nat.lt_trans h1 h2))

private theorem isLimInf_nat_const_tail (M : OrdinalModel) {lim α₀ : M.Ord}
    {f : M.Ord → Nat} {c v : Nat}
    (hα₀ : M.lt α₀ lim)
    (hConst : ∀ τ, M.le α₀ τ → M.lt τ lim → f τ = c)
    (hLim : IsLimInf M Nat.lt lim f v) :
    v = c := by
  have hConstLim : IsLimInf M Nat.lt lim f c := by
    constructor
    · intro u hu
      refine ⟨α₀, hα₀, fun τ hατ hτ => ?_⟩
      rw [hConst τ hατ hτ]
      exact hu
    · intro α hα
      rcases M.lt_trichotomy α α₀ with hlt | hEq | hgt
      · refine ⟨α₀, Or.inl hlt, hα₀, Or.inr (hConst α₀ (le_refl M α₀) hα₀)⟩
      · refine ⟨α₀, Or.inr hEq, hα₀, Or.inr (hConst α₀ (le_refl M α₀) hα₀)⟩
      · refine ⟨α, le_refl M α, hα, Or.inr (hConst α (Or.inl hgt) hα)⟩
  exact isLimInf_unique M Nat.lt Nat.lt_irrefl Nat.lt_trans Nat.lt_trichotomy hLim hConstLim

private theorem isLimInf_bool_const_false (M : OrdinalModel) {lim : M.Ord}
    {f : M.Ord → Bool} {v : Bool}
    (hPos : M.lt M.zero lim)
    (hConst : ∀ τ, M.lt τ lim → f τ = false)
    (hLim : IsLimInf M BoolLt lim f v) :
    v = false := by
  have hFalse : IsLimInf M BoolLt lim f false := by
    constructor
    · intro u hu
      cases hu.2
    · intro α hα
      exact ⟨α, le_refl M α, hα, Or.inr (hConst α hα)⟩
  have _ := hPos
  exact isLimInf_unique M BoolLt boolLt_irrefl boolLt_trans boolLt_trichotomy hLim hFalse

private theorem moveHead_unique (M : OrdinalModel) {d : MoveDir} {ξ ξ₁ ξ₂ : M.Ord}
    (h1 : MoveHead M d ξ ξ₁) (h2 : MoveHead M d ξ ξ₂) : ξ₁ = ξ₂ := by
  cases d
  · rcases h1 with ⟨β₁, hξ1, h1'⟩ | ⟨hNo1, h1'⟩
    · rcases h2 with ⟨β₂, hξ2, h2'⟩ | ⟨hNo2, _⟩
      · rw [h1', h2']
        exact succ_inj M (hξ1.symm.trans hξ2)
      · exact False.elim (hNo2 β₁ hξ1)
    · rcases h2 with ⟨β₂, hξ2, _⟩ | ⟨_, h2'⟩
      · exact False.elim (hNo1 β₂ hξ2)
      · exact h1'.trans h2'.symm
  · exact h1.trans h2.symm
  · exact h1.trans h2.symm

/-! ### Part 1: Determinism / Uniqueness of OTMKleeneT -/

private theorem otm_agree_upto (M : OrdinalModel) (P : OTMProgram) (α : M.Ord)
    (H₁ H₂ : OTMTranscript M)
    (h1 : OTMKleeneT M P α H₁) (h2 : OTMKleeneT M P α H₂) :
    ∀ τ, M.le τ H₁.haltTime → M.le τ H₂.haltTime →
      H₁.state τ = H₂.state τ ∧
      H₁.head τ = H₂.head τ ∧
      ∀ ξ, H₁.tape τ ξ = H₂.tape τ ξ := by
  intro τ
  induction τ using M.wf.induction with
  | h τ ih =>
  intro hτ1 hτ2
  rcases ord_cases M τ with rfl | ⟨β, rfl⟩ | hLim
  · refine ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, ?_⟩
    intro ξ
    have hIff : H₁.tape M.zero ξ = true ↔ H₂.tape M.zero ξ = true :=
      (h1.2.2.1 ξ).trans (h2.2.2.1 ξ).symm
    cases hb1 : H₁.tape M.zero ξ <;> cases hb2 : H₂.tape M.zero ξ
    · rfl
    · have := hIff.2 hb2; rw [hb1] at this; cases this
    · have := hIff.1 hb1; rw [hb2] at this; cases this
    · rfl
  · have hβ1 : M.lt β H₁.haltTime := (succ_le_iff_lt M).1 hτ1
    have hβ2 : M.lt β H₂.haltTime := (succ_le_iff_lt M).1 hτ2
    have hPrev := ih β (M.lt_succ β) (Or.inl hβ1) (Or.inl hβ2)
    have hs1 := h1.2.2.2.2.2.1 β hβ1
    have hs2 := h2.2.2.2.2.2.1 β hβ2
    dsimp only at hs1 hs2
    have hInstr : P.step (H₁.state β) (H₁.tape β (H₁.head β)) =
        P.step (H₂.state β) (H₂.tape β (H₂.head β)) := by
      rw [hPrev.1, hPrev.2.1, hPrev.2.2 (H₂.head β)]
    refine ⟨?_, ?_, ?_⟩
    · rw [hs1.1, hs2.1, hInstr]
    · rw [hInstr, hPrev.2.1] at hs1
      exact moveHead_unique M hs1.2.1 hs2.2.1
    · intro ξ
      by_cases hξ : ξ = H₁.head β
      · subst hξ
        rw [hs1.2.2.1, hInstr, hPrev.2.1, hs2.2.2.1]
      · have hξ2 : ξ ≠ H₂.head β := by rw [← hPrev.2.1]; exact hξ
        rw [hs1.2.2.2 ξ hξ, hs2.2.2.2 ξ hξ2, hPrev.2.2 ξ]
  · have hl1 := h1.2.2.2.2.2.2 τ hLim hτ1
    have hl2 := h2.2.2.2.2.2.2 τ hLim hτ2
    have hAllPrev : ∀ σ, M.lt σ τ →
        H₁.state σ = H₂.state σ ∧ H₁.head σ = H₂.head σ ∧ ∀ ξ, H₁.tape σ ξ = H₂.tape σ ξ :=
      fun σ hσ => ih σ hσ (Or.inl (lt_of_lt_of_le M hσ hτ1)) (Or.inl (lt_of_lt_of_le M hσ hτ2))
    refine ⟨?_, ?_, ?_⟩
    · exact isLimInf_unique M Nat.lt Nat.lt_irrefl Nat.lt_trans Nat.lt_trichotomy
        (isLimInf_congr M Nat.lt (fun σ hσ => (hAllPrev σ hσ).1) hl1.1) hl2.1
    · exact isLimInf_unique M M.lt M.lt_irrefl M.lt_trans M.lt_trichotomy
        (isLimInf_congr M M.lt (fun σ hσ => (hAllPrev σ hσ).2.1) hl1.2.1) hl2.2.1
    · intro ξ
      exact isLimInf_unique M BoolLt boolLt_irrefl boolLt_trans boolLt_trichotomy
        (isLimInf_congr M BoolLt (fun σ hσ => (hAllPrev σ hσ).2.2 ξ) (hl1.2.2 ξ)) (hl2.2.2 ξ)

private theorem part1_determinism (M : OrdinalModel) (P : OTMProgram) (α : M.Ord)
    (H₁ H₂ : OTMTranscript M)
    (h1 : OTMKleeneT M P α H₁) (h2 : OTMKleeneT M P α H₂) :
    H₁.haltTime = H₂.haltTime ∧
    ∀ τ, M.le τ H₁.haltTime →
      H₁.state τ = H₂.state τ ∧
      H₁.head τ = H₂.head τ ∧
      ∀ ξ, H₁.tape τ ξ = H₂.tape τ ξ := by
  have hAgree := otm_agree_upto M P α H₁ H₂ h1 h2
  have hHalt : H₁.haltTime = H₂.haltTime := by
    rcases M.lt_trichotomy H₁.haltTime H₂.haltTime with hlt | hEq | hgt
    · have hEqSt := (hAgree H₁.haltTime (le_refl M H₁.haltTime) (Or.inl hlt)).1
      have hLtSt := h2.2.2.2.1 H₁.haltTime hlt
      rw [← hEqSt] at hLtSt
      exact False.elim (Nat.not_lt_of_ge h1.2.2.2.2.1 hLtSt)
    · exact hEq
    · have hEqSt := (hAgree H₂.haltTime (Or.inl hgt) (le_refl M H₂.haltTime)).1
      have hLtSt := h1.2.2.2.1 H₂.haltTime hgt
      rw [hEqSt] at hLtSt
      exact False.elim (Nat.not_lt_of_ge h2.2.2.2.2.1 hLtSt)
  refine ⟨hHalt, fun τ hτ => hAgree τ hτ (by rw [← hHalt]; exact hτ)⟩

/-! ### Part 2: Absoluteness across Initial-Segment Embeddings -/

private theorem emb_inj {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {α β : M₁.Ord} (h : e.toFun α = e.toFun β) : α = β := by
  rcases M₁.lt_trichotomy α β with hlt | hEq | hgt
  · have := e.map_lt hlt
    rw [h] at this
    exact False.elim (M₂.lt_irrefl _ this)
  · exact hEq
  · have := e.map_lt hgt
    rw [h] at this
    exact False.elim (M₂.lt_irrefl _ this)

private theorem emb_lt_iff {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {α β : M₁.Ord} : M₂.lt (e.toFun α) (e.toFun β) ↔ M₁.lt α β := by
  constructor
  · intro h
    rcases M₁.lt_trichotomy α β with hlt | rfl | hgt
    · exact hlt
    · exact False.elim (M₂.lt_irrefl _ h)
    · exact False.elim (M₂.lt_irrefl _ (M₂.lt_trans h (e.map_lt hgt)))
  · exact e.map_lt

private theorem emb_le_iff {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {α β : M₁.Ord} : M₂.le (e.toFun α) (e.toFun β) ↔ M₁.le α β := by
  constructor
  · intro h
    rcases h with hlt | hEq
    · exact Or.inl ((emb_lt_iff e).1 hlt)
    · exact Or.inr (emb_inj e hEq)
  · intro h
    rcases h with hlt | rfl
    · exact Or.inl (e.map_lt hlt)
    · exact Or.inr rfl

private theorem emb_isLimit {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {lim : M₁.Ord} (hLim : M₁.IsLimit lim) : M₂.IsLimit (e.toFun lim) := by
  constructor
  · intro h0
    apply hLim.1
    apply emb_inj e
    exact h0.trans e.map_zero.symm
  · intro y hy
    have hlt : M₂.lt y (e.toFun lim) := by
      rw [hy]
      exact M₂.lt_succ y
    rcases e.downward_closed lim y hlt with ⟨α, _, rfl⟩
    apply hLim.2 α
    apply emb_inj e
    exact hy.trans (e.map_succ α).symm

private theorem emb_moveHead {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {d : MoveDir} {ξ ξ' : M₁.Ord} (h : MoveHead M₁ d ξ ξ') :
    MoveHead M₂ d (e.toFun ξ) (e.toFun ξ') := by
  cases d
  · rcases h with ⟨β, hξ, hξ'⟩ | ⟨hNo, rfl⟩
    · exact Or.inl ⟨e.toFun β, by rw [hξ, e.map_succ], by rw [hξ']⟩
    · refine Or.inr ⟨?_, e.map_zero⟩
      intro y hy
      have hlt : M₂.lt y (e.toFun ξ) := by
        rw [hy]
        exact M₂.lt_succ y
      rcases e.downward_closed ξ y hlt with ⟨β, _, rfl⟩
      exact hNo β (emb_inj e (hy.trans (e.map_succ β).symm))
  · exact congrArg e.toFun h
  · dsimp [MoveHead] at h ⊢; rw [h, e.map_succ]

private theorem emb_isLimInf_val {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {X : Type} (ltX : X → X → Prop) {lim : M₁.Ord}
    {f₁ : M₁.Ord → X} {f₂ : M₂.Ord → X} {v : X}
    (hEq : ∀ σ, M₁.lt σ lim → f₂ (e.toFun σ) = f₁ σ)
    (h1 : IsLimInf M₁ ltX lim f₁ v) :
    IsLimInf M₂ ltX (e.toFun lim) f₂ v := by
  constructor
  · intro u hu
    rcases h1.1 u hu with ⟨α, hα, hAll⟩
    refine ⟨e.toFun α, e.map_lt hα, ?_⟩
    intro τ₂ hατ hτ
    rcases e.downward_closed lim τ₂ hτ with ⟨τ₁, hτ1, rfl⟩
    rw [hEq τ₁ hτ1]
    exact hAll τ₁ ((emb_le_iff e).1 hατ) hτ1
  · intro α₂ hα₂
    rcases e.downward_closed lim α₂ hα₂ with ⟨α₁, hα1, rfl⟩
    rcases h1.2 α₁ hα1 with ⟨τ₁, hατ, hτ1, hle⟩
    refine ⟨e.toFun τ₁, (emb_le_iff e).2 hατ, e.map_lt hτ1, ?_⟩
    rw [hEq τ₁ hτ1]
    exact hle

private theorem emb_isLimInf_ord {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {lim : M₁.Ord} {f₁ : M₁.Ord → M₁.Ord} {f₂ : M₂.Ord → M₂.Ord} {v : M₁.Ord}
    (hEq : ∀ σ, M₁.lt σ lim → f₂ (e.toFun σ) = e.toFun (f₁ σ))
    (h1 : IsLimInf M₁ M₁.lt lim f₁ v) :
    IsLimInf M₂ M₂.lt (e.toFun lim) f₂ (e.toFun v) := by
  constructor
  · intro u₂ hu₂
    rcases e.downward_closed v u₂ hu₂ with ⟨u₁, hu1, rfl⟩
    rcases h1.1 u₁ hu1 with ⟨α, hα, hAll⟩
    refine ⟨e.toFun α, e.map_lt hα, ?_⟩
    intro τ₂ hατ hτ
    rcases e.downward_closed lim τ₂ hτ with ⟨τ₁, hτ1, rfl⟩
    rw [hEq τ₁ hτ1]
    exact e.map_lt (hAll τ₁ ((emb_le_iff e).1 hατ) hτ1)
  · intro α₂ hα₂
    rcases e.downward_closed lim α₂ hα₂ with ⟨α₁, hα1, rfl⟩
    rcases h1.2 α₁ hα1 with ⟨τ₁, hατ, hτ1, hle⟩
    refine ⟨e.toFun τ₁, (emb_le_iff e).2 hατ, e.map_lt hτ1, ?_⟩
    rw [hEq τ₁ hτ1]
    rcases hle with hlt | hEqv
    · exact Or.inl (e.map_lt hlt)
    · exact Or.inr (congrArg e.toFun hEqv)

private theorem emb_agree_upto (M₁ M₂ : OrdinalModel) (e : OrdinalEmbedding M₁ M₂)
    (P : OTMProgram) (α : M₁.Ord) (H₁ : OTMTranscript M₁) (H₂ : OTMTranscript M₂)
    (h1 : OTMKleeneT M₁ P α H₁) (h2 : OTMKleeneT M₂ P (e.toFun α) H₂) :
    ∀ τ, M₁.le τ H₁.haltTime → M₂.le (e.toFun τ) H₂.haltTime →
      H₂.state (e.toFun τ) = H₁.state τ ∧
      H₂.head (e.toFun τ) = e.toFun (H₁.head τ) ∧
      (∀ ξ, H₂.tape (e.toFun τ) (e.toFun ξ) = H₁.tape τ ξ) ∧
      (∀ ξ₂, (∀ ξ, e.toFun ξ ≠ ξ₂) → H₂.tape (e.toFun τ) ξ₂ = false) := by
  intro τ
  induction τ using M₁.wf.induction with
  | h τ ih =>
  intro hτ1 hτ2
  rcases ord_cases M₁ τ with rfl | ⟨β, rfl⟩ | hLim
  · rw [e.map_zero]
    refine ⟨h2.1.trans h1.1.symm, h2.2.1.trans (by rw [h1.2.1, e.map_zero]), ?_, ?_⟩
    · intro ξ
      have hIff : H₂.tape M₂.zero (e.toFun ξ) = true ↔ H₁.tape M₁.zero ξ = true := by
        rw [h2.2.2.1 (e.toFun ξ), h1.2.2.1 ξ]
        exact ⟨emb_inj e, fun h => congrArg e.toFun h⟩
      cases hb2 : H₂.tape M₂.zero (e.toFun ξ) <;> cases hb1 : H₁.tape M₁.zero ξ
      · rfl
      · have := hIff.2 hb1; rw [hb2] at this; cases this
      · have := hIff.1 hb2; rw [hb1] at this; cases this
      · rfl
    · intro ξ₂ hOut
      cases hb : H₂.tape M₂.zero ξ₂
      · rfl
      · have hEq := (h2.2.2.1 ξ₂).1 hb
        exact False.elim (hOut α hEq.symm)
  · have hβ1 : M₁.lt β H₁.haltTime := (succ_le_iff_lt M₁).1 hτ1
    have hβ2 : M₂.lt (e.toFun β) H₂.haltTime := by
      rw [e.map_succ] at hτ2
      exact (succ_le_iff_lt M₂).1 hτ2
    have hPrev := ih β (M₁.lt_succ β) (Or.inl hβ1) (Or.inl hβ2)
    have hs1 := h1.2.2.2.2.2.1 β hβ1
    have hs2 := h2.2.2.2.2.2.1 (e.toFun β) hβ2
    dsimp only at hs1 hs2
    have hInstr : P.step (H₂.state (e.toFun β)) (H₂.tape (e.toFun β) (H₂.head (e.toFun β))) =
        P.step (H₁.state β) (H₁.tape β (H₁.head β)) := by
      rw [hPrev.1, hPrev.2.1, hPrev.2.2.1 (H₁.head β)]
    rw [e.map_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs2.1, hs1.1, hInstr]
    · have hMove1 := emb_moveHead e hs1.2.1
      rw [hInstr, hPrev.2.1] at hs2
      exact moveHead_unique M₂ hs2.2.1 hMove1
    · intro ξ
      by_cases hξ : ξ = H₁.head β
      · subst hξ
        rw [← hPrev.2.1, hs2.2.2.1, hs1.2.2.1, hInstr]
      · have hξ2 : e.toFun ξ ≠ H₂.head (e.toFun β) := by
          rw [hPrev.2.1]
          intro hEq
          exact hξ (emb_inj e hEq)
        rw [hs2.2.2.2 (e.toFun ξ) hξ2, hs1.2.2.2 ξ hξ, hPrev.2.2.1 ξ]
    · intro ξ₂ hOut
      have hξ2 : ξ₂ ≠ H₂.head (e.toFun β) := by
        rw [hPrev.2.1]
        intro hEq
        exact hOut (H₁.head β) hEq.symm
      rw [hs2.2.2.2 ξ₂ hξ2, hPrev.2.2.2 ξ₂ hOut]
  · have hLim2 := emb_isLimit e hLim
    have hl1 := h1.2.2.2.2.2.2 τ hLim hτ1
    have hl2 := h2.2.2.2.2.2.2 (e.toFun τ) hLim2 hτ2
    have hAllPrev : ∀ σ, M₁.lt σ τ →
        H₂.state (e.toFun σ) = H₁.state σ ∧
        H₂.head (e.toFun σ) = e.toFun (H₁.head σ) ∧
        (∀ ξ, H₂.tape (e.toFun σ) (e.toFun ξ) = H₁.tape σ ξ) ∧
        (∀ ξ₂, (∀ ξ, e.toFun ξ ≠ ξ₂) → H₂.tape (e.toFun σ) ξ₂ = false) :=
      fun σ hσ => ih σ hσ (Or.inl (lt_of_lt_of_le M₁ hσ hτ1))
        (Or.inl (lt_of_lt_of_le M₂ (e.map_lt hσ) hτ2))
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact isLimInf_unique M₂ Nat.lt Nat.lt_irrefl Nat.lt_trans Nat.lt_trichotomy
        hl2.1 (emb_isLimInf_val e Nat.lt (fun σ hσ => (hAllPrev σ hσ).1) hl1.1)
    · exact isLimInf_unique M₂ M₂.lt M₂.lt_irrefl M₂.lt_trans M₂.lt_trichotomy
        hl2.2.1 (emb_isLimInf_ord e (fun σ hσ => (hAllPrev σ hσ).2.1) hl1.2.1)
    · intro ξ
      exact isLimInf_unique M₂ BoolLt boolLt_irrefl boolLt_trans boolLt_trichotomy
        (hl2.2.2 (e.toFun ξ))
        (emb_isLimInf_val e BoolLt (fun σ hσ => (hAllPrev σ hσ).2.2.1 ξ) (hl1.2.2 ξ))
    · intro ξ₂ hOut
      have hPos2 : M₂.lt M₂.zero (e.toFun τ) := by
        rcases M₂.zero_le (e.toFun τ) with h0 | hlt
        · exact False.elim (hLim2.1 h0)
        · exact hlt
      apply isLimInf_bool_const_false M₂ hPos2 _ (hl2.2.2 ξ₂)
      intro σ₂ hσ₂
      rcases e.downward_closed τ σ₂ hσ₂ with ⟨σ₁, hσ1, rfl⟩
      exact (hAllPrev σ₁ hσ1).2.2.2 ξ₂ hOut

private theorem part2_absoluteness (M₁ M₂ : OrdinalModel) (e : OrdinalEmbedding M₁ M₂)
    (P : OTMProgram) (α : M₁.Ord) (H₁ : OTMTranscript M₁) (H₂ : OTMTranscript M₂)
    (h1 : OTMKleeneT M₁ P α H₁) (h2 : OTMKleeneT M₂ P (e.toFun α) H₂) :
    e.toFun H₁.haltTime = H₂.haltTime ∧
    H₁.state H₁.haltTime = H₂.state H₂.haltTime ∧
    e.toFun (H₁.head H₁.haltTime) = H₂.head H₂.haltTime := by
  have hAgree := emb_agree_upto M₁ M₂ e P α H₁ H₂ h1 h2
  have hHalt : e.toFun H₁.haltTime = H₂.haltTime := by
    rcases M₂.lt_trichotomy (e.toFun H₁.haltTime) H₂.haltTime with hlt | hEq | hgt
    · have hEqSt := (hAgree H₁.haltTime (le_refl M₁ H₁.haltTime) (Or.inl hlt)).1
      have hLtSt := h2.2.2.2.1 (e.toFun H₁.haltTime) hlt
      rw [hEqSt] at hLtSt
      exact False.elim (Nat.not_lt_of_ge h1.2.2.2.2.1 hLtSt)
    · exact hEq
    · rcases e.downward_closed H₁.haltTime H₂.haltTime hgt with ⟨τ, hτ, hEq⟩
      have hEqSt := (hAgree τ (Or.inl hτ) (Or.inr hEq)).1
      have hLtSt := h1.2.2.2.1 τ hτ
      rw [← hEqSt, hEq] at hLtSt
      exact False.elim (Nat.not_lt_of_ge h2.2.2.2.2.1 hLtSt)
  have hEnd := hAgree H₁.haltTime (le_refl M₁ H₁.haltTime) (Or.inr hHalt)
  refine ⟨hHalt, ?_, ?_⟩
  · rw [← hHalt, hEnd.1]
  · rw [← hHalt, hEnd.2.1]

/-! ### Part 3: Ordinal Kleene Hierarchy, Program Transformations, and Diagonalization -/

private def flipLoop (P : OTMProgram) : OTMProgram where
  numStates := P.numStates + 1
  step := fun q b =>
    if q < P.numStates then
      let instr := P.step q b
      if P.numStates < instr.nextState then
        { write := instr.write, dir := instr.dir, nextState := P.numStates + 1 }
      else
        instr
    else
      { write := false, dir := MoveDir.stay, nextState := P.numStates }

private def swapAcceptReject (P : OTMProgram) : OTMProgram where
  numStates := P.numStates + 1
  step := fun q b =>
    if q < P.numStates then
      let instr := P.step q b
      if P.numStates < instr.nextState then
        { write := instr.write, dir := instr.dir, nextState := P.numStates + 1 }
      else
        instr
    else
      { write := false, dir := MoveDir.stay, nextState := P.numStates + 2 }

private theorem reject_haltTime_is_succ (M : OrdinalModel) (P : OTMProgram) (α : M.Ord)
    (H : OTMTranscript M) (hH : OTMKleeneT M P α H)
    (hRej : P.numStates < H.state H.haltTime) :
    ∃ β, H.haltTime = M.succ β := by
  rcases ord_cases M H.haltTime with h0 | hSucc | hLim
  · rw [h0, hH.1] at hRej
    exact False.elim (Nat.not_lt_zero P.numStates hRej)
  · exact hSucc
  · have hLe := isLimInf_nat_le_of_lt M hH.2.2.2.1 (hH.2.2.2.2.2.2 H.haltTime hLim (le_refl M H.haltTime)).1
    exact False.elim (Nat.not_lt_of_ge hLe hRej)

private theorem flipLoop_no_halt_of_accept (M : OrdinalModel) (P : OTMProgram) (α : M.Ord)
    (H : OTMTranscript M) (hH : OTMKleeneT M P α H)
    (hAcc : H.state H.haltTime = P.numStates) :
    ¬ ∃ H' : OTMTranscript M, OTMKleeneT M (flipLoop P) α H' := by
  rintro ⟨H', hH'⟩
  have hAgreeBefore : ∀ τ, M.le τ H.haltTime → M.le τ H'.haltTime →
      H'.state τ = H.state τ ∧ H'.head τ = H.head τ ∧ ∀ ξ, H'.tape τ ξ = H.tape τ ξ := by
    intro τ
    induction τ using M.wf.induction with
    | h τ ih =>
    intro hτ1 hτ2
    rcases ord_cases M τ with rfl | ⟨β, rfl⟩ | hLim
    · refine ⟨hH'.1.trans hH.1.symm, hH'.2.1.trans hH.2.1.symm, ?_⟩
      intro ξ
      have hIff : H'.tape M.zero ξ = true ↔ H.tape M.zero ξ = true :=
        (hH'.2.2.1 ξ).trans (hH.2.2.1 ξ).symm
      cases hb1 : H'.tape M.zero ξ <;> cases hb2 : H.tape M.zero ξ
      · rfl
      · have := hIff.2 hb2; rw [hb1] at this; cases this
      · have := hIff.1 hb1; rw [hb2] at this; cases this
      · rfl
    · have hβ1 : M.lt β H.haltTime := (succ_le_iff_lt M).1 hτ1
      have hβ2 : M.lt β H'.haltTime := (succ_le_iff_lt M).1 hτ2
      have hPrev := ih β (M.lt_succ β) (Or.inl hβ1) (Or.inl hβ2)
      have hs1 := hH.2.2.2.2.2.1 β hβ1
      have hs2 := hH'.2.2.2.2.2.1 β hβ2
      dsimp only at hs1 hs2
      have hqLt : H.state β < P.numStates := hH.2.2.2.1 β hβ1
      have hNotGt : ¬ (P.numStates < (P.step (H.state β) (H.tape β (H.head β))).nextState) := by
        rw [← hs1.1]
        rcases hτ1 with hlt | hEq
        · exact Nat.not_lt_of_ge (Nat.le_of_lt (hH.2.2.2.1 (M.succ β) hlt))
        · rw [hEq, hAcc]
          exact Nat.lt_irrefl P.numStates
      have hStepEq : (flipLoop P).step (H'.state β) (H'.tape β (H'.head β)) =
          P.step (H.state β) (H.tape β (H.head β)) := by
        rw [hPrev.1, hPrev.2.1, hPrev.2.2 (H.head β)]
        dsimp [flipLoop]
        rw [if_pos hqLt, if_neg hNotGt]
      refine ⟨?_, ?_, ?_⟩
      · rw [hs2.1, hs1.1, hStepEq]
      · rw [hStepEq, hPrev.2.1] at hs2
        exact moveHead_unique M hs2.2.1 hs1.2.1
      · intro ξ
        by_cases hξ : ξ = H.head β
        · subst hξ
          rw [hs1.2.2.1, ← hPrev.2.1, hs2.2.2.1, hStepEq, hPrev.2.1]
        · have hξ2 : ξ ≠ H'.head β := by rw [hPrev.2.1]; exact hξ
          rw [hs2.2.2.2 ξ hξ2, hs1.2.2.2 ξ hξ, hPrev.2.2 ξ]
    · have hl1 := hH.2.2.2.2.2.2 τ hLim hτ1
      have hl2 := hH'.2.2.2.2.2.2 τ hLim hτ2
      have hAllPrev : ∀ σ, M.lt σ τ →
          H'.state σ = H.state σ ∧ H'.head σ = H.head σ ∧ ∀ ξ, H'.tape σ ξ = H.tape σ ξ :=
        fun σ hσ => ih σ hσ (Or.inl (lt_of_lt_of_le M hσ hτ1)) (Or.inl (lt_of_lt_of_le M hσ hτ2))
      refine ⟨?_, ?_, ?_⟩
      · exact isLimInf_unique M Nat.lt Nat.lt_irrefl Nat.lt_trans Nat.lt_trichotomy
          (isLimInf_congr M Nat.lt (fun σ hσ => (hAllPrev σ hσ).1) hl2.1) hl1.1
      · exact isLimInf_unique M M.lt M.lt_irrefl M.lt_trans M.lt_trichotomy
          (isLimInf_congr M M.lt (fun σ hσ => (hAllPrev σ hσ).2.1) hl2.2.1) hl1.2.1
      · intro ξ
        exact isLimInf_unique M BoolLt boolLt_irrefl boolLt_trans boolLt_trichotomy
          (isLimInf_congr M BoolLt (fun σ hσ => (hAllPrev σ hσ).2.2 ξ) (hl2.2.2 ξ)) (hl1.2.2 ξ)
  have hHaltLe : M.le H.haltTime H'.haltTime := by
    rcases M.lt_trichotomy H'.haltTime H.haltTime with hlt | hEq | hgt
    · have hEqSt := (hAgreeBefore H'.haltTime (Or.inl hlt) (le_refl M H'.haltTime)).1
      have hLt := hH.2.2.2.1 H'.haltTime hlt
      have hGe := hH'.2.2.2.2.1
      dsimp [flipLoop] at hGe
      rw [hEqSt] at hGe
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_succ P.numStates) hGe) hLt)
    · exact Or.inr hEq.symm
    · exact Or.inl hgt
  have hStuck : ∀ τ, M.le H.haltTime τ → M.le τ H'.haltTime → H'.state τ = P.numStates := by
    intro τ
    induction τ using M.wf.induction with
    | h τ ih =>
    intro hGe hLe
    rcases hGe with hGt | rfl
    · rcases ord_cases M τ with h0 | ⟨β, rfl⟩ | hLim
      · rw [h0] at hGt
        rcases M.zero_le H.haltTime with hH0 | hHpos
        · rw [hH0] at hGt
          exact False.elim (M.lt_irrefl M.zero hGt)
        · exact False.elim (M.lt_irrefl M.zero (M.lt_trans hHpos hGt))
      · have hβGe : M.le H.haltTime β := by
          rcases M.lt_trichotomy β H.haltTime with hlt | hEq | hgt
          · have hSuccLe := (succ_le_iff_lt M).2 hlt
            exact False.elim (not_lt_of_le M hSuccLe hGt)
          · exact Or.inr hEq.symm
          · exact Or.inl hgt
        have hβLt : M.lt β H'.haltTime := (succ_le_iff_lt M).1 hLe
        have hPrevSt := ih β (M.lt_succ β) hβGe (Or.inl hβLt)
        have hs := (hH'.2.2.2.2.2.1 β hβLt).1
        dsimp only [flipLoop] at hs
        rw [hPrevSt, if_neg (Nat.lt_irrefl P.numStates)] at hs
        exact hs
      · have hLimInf := (hH'.2.2.2.2.2.2 τ hLim hLe).1
        exact isLimInf_nat_const_tail M hGt
          (fun σ hσGe hσLt => ih σ hσLt hσGe (Or.inl (lt_of_lt_of_le M hσLt hLe))) hLimInf
    · exact (hAgreeBefore H.haltTime (le_refl M H.haltTime) hLe).1.trans hAcc
  have hEndSt := hStuck H'.haltTime hHaltLe (le_refl M H'.haltTime)
  have hGe := hH'.2.2.2.2.1
  dsimp [flipLoop] at hGe
  rw [hEndSt] at hGe
  exact Nat.not_lt_of_ge hGe (Nat.lt_succ_self P.numStates)

private theorem modified_halts_of_reject (M : OrdinalModel) (P Q : OTMProgram) (α : M.Ord)
    (H : OTMTranscript M) (hH : OTMKleeneT M P α H)
    (hRej : P.numStates < H.state H.haltTime)
    (hNum : Q.numStates = P.numStates + 1)
    (hStepLt : ∀ q b, q < P.numStates →
      Q.step q b =
        if P.numStates < (P.step q b).nextState then
          { write := (P.step q b).write, dir := (P.step q b).dir, nextState := P.numStates + 1 }
        else P.step q b) :
    ∃ H' : OTMTranscript M,
      OTMKleeneT M Q α H' ∧ H'.state H'.haltTime = P.numStates + 1 := by
  rcases reject_haltTime_is_succ M P α H hH hRej with ⟨β₀, hHaltEq⟩
  let H' : OTMTranscript M :=
    { haltTime := H.haltTime
      state := fun τ => by
        by_cases hEq : τ = H.haltTime
        · exact P.numStates + 1
        · exact H.state τ
      head := H.head
      tape := H.tape }
  have hNe0 : M.zero ≠ H.haltTime := by
    rw [hHaltEq]
    exact zero_ne_succ M β₀
  have hStAt : H'.state H.haltTime = P.numStates + 1 := by
    dsimp [H']; rw [if_pos rfl]
  have hStNe : ∀ τ, τ ≠ H.haltTime → H'.state τ = H.state τ := by
    intro τ hne; dsimp [H']; rw [if_neg hne]
  refine ⟨H', ?_, hStAt⟩
  refine ⟨?_, hH.2.1, hH.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hStNe M.zero hNe0]; exact hH.1
  · intro τ hτ
    have hne : τ ≠ H.haltTime := fun h => by rw [h] at hτ; exact M.lt_irrefl _ hτ
    rw [hStNe τ hne, hNum]
    exact Nat.lt_trans (hH.2.2.2.1 τ hτ) (Nat.lt_succ_self P.numStates)
  · rw [hNum, hStAt]; exact Nat.le_refl _
  · intro τ hτ
    have hne : τ ≠ H.haltTime := fun h => by rw [h] at hτ; exact M.lt_irrefl _ hτ
    have hqLt : H.state τ < P.numStates := hH.2.2.2.1 τ hτ
    have hs := hH.2.2.2.2.2.1 τ hτ
    dsimp only at hs ⊢
    rw [hStNe τ hne, hStepLt (H.state τ) (H.tape τ (H.head τ)) hqLt]
    by_cases hSuccEq : M.succ τ = H.haltTime
    · have hGt : P.numStates < (P.step (H.state τ) (H.tape τ (H.head τ))).nextState := by
        rw [← hs.1, hSuccEq]
        exact hRej
      rw [if_pos hGt, hSuccEq, hStAt]
      exact ⟨rfl, hSuccEq ▸ hs.2.1, hSuccEq ▸ hs.2.2.1, hSuccEq ▸ hs.2.2.2⟩
    · have hLtSucc : M.lt (M.succ τ) H.haltTime := by
        rcases (succ_le_iff_lt M).2 hτ with hlt | hEq
        · exact hlt
        · exact False.elim (hSuccEq hEq)
      have hNotGt : ¬ (P.numStates < (P.step (H.state τ) (H.tape τ (H.head τ))).nextState) := by
        rw [← hs.1]
        exact Nat.not_lt_of_ge (Nat.le_of_lt (hH.2.2.2.1 (M.succ τ) hLtSucc))
      rw [if_neg hNotGt, hStNe (M.succ τ) hSuccEq]
      exact hs
  · intro lim hLim hLe
    have hNeHalt : lim ≠ H.haltTime := by
      rw [hHaltEq]
      exact hLim.2 β₀
    have hl := hH.2.2.2.2.2.2 lim hLim hLe
    refine ⟨?_, hl.2.1, hl.2.2⟩
    rw [hStNe lim hNeHalt]
    apply isLimInf_congr M Nat.lt _ hl.1
    intro σ hσ
    have hσLt : M.lt σ H.haltTime := lt_of_lt_of_le M hσ hLe
    have hσNe : σ ≠ H.haltTime := fun h => by rw [h] at hσLt; exact M.lt_irrefl _ hσLt
    exact (hStNe σ hσNe).symm

private theorem flipLoop_halts_of_reject (M : OrdinalModel) (P : OTMProgram) (α : M.Ord)
    (H : OTMTranscript M) (hH : OTMKleeneT M P α H)
    (hRej : P.numStates < H.state H.haltTime) :
    ∃ H' : OTMTranscript M, OTMKleeneT M (flipLoop P) α H' := by
  rcases modified_halts_of_reject M P (flipLoop P) α H hH hRej rfl
    (fun q b hq => by dsimp [flipLoop]; rw [if_pos hq]) with ⟨H', hH', _⟩
  exact ⟨H', hH'⟩

private theorem swapAcceptReject_rejects_of_accept (M : OrdinalModel) (P : OTMProgram) (α : M.Ord)
    (H : OTMTranscript M) (hH : OTMKleeneT M P α H)
    (hAcc : H.state H.haltTime = P.numStates) :
    ∃ H' : OTMTranscript M,
      OTMKleeneT M (swapAcceptReject P) α H' ∧ H'.state H'.haltTime = P.numStates + 2 := by
  let H' : OTMTranscript M :=
    { haltTime := M.succ H.haltTime
      state := fun τ => by
        by_cases hEq : τ = M.succ H.haltTime
        · exact P.numStates + 2
        · exact H.state τ
      head := fun τ => by
        by_cases hEq : τ = M.succ H.haltTime
        · exact H.head H.haltTime
        · exact H.head τ
      tape := fun τ ξ => by
        by_cases hEq : τ = M.succ H.haltTime
        · by_cases hξ : ξ = H.head H.haltTime
          · exact false
          · exact H.tape H.haltTime ξ
        · exact H.tape τ ξ }
  have hStAt : H'.state (M.succ H.haltTime) = P.numStates + 2 := by
    dsimp [H']; rw [if_pos rfl]
  have hStNe : ∀ τ, τ ≠ M.succ H.haltTime → H'.state τ = H.state τ := by
    intro τ hne; dsimp [H']; rw [if_neg hne]
  have hHdAt : H'.head (M.succ H.haltTime) = H.head H.haltTime := by
    dsimp [H']; rw [if_pos rfl]
  have hHdNe : ∀ τ, τ ≠ M.succ H.haltTime → H'.head τ = H.head τ := by
    intro τ hne; dsimp [H']; rw [if_neg hne]
  have hTpNe : ∀ τ, τ ≠ M.succ H.haltTime → ∀ ξ, H'.tape τ ξ = H.tape τ ξ := by
    intro τ hne ξ; dsimp [H']; rw [if_neg hne]
  have h0Ne : M.zero ≠ M.succ H.haltTime := zero_ne_succ M H.haltTime
  refine ⟨H', ?_, hStAt⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hStNe M.zero h0Ne]; exact hH.1
  · rw [hHdNe M.zero h0Ne]; exact hH.2.1
  · intro ξ; rw [hTpNe M.zero h0Ne ξ]; exact hH.2.2.1 ξ
  · intro τ hτ
    have hτLe : M.le τ H.haltTime := by
      rcases M.lt_trichotomy τ H.haltTime with hlt | hEq | hgt
      · exact Or.inl hlt
      · exact Or.inr hEq
      · exact False.elim (not_lt_of_le M ((succ_le_iff_lt M).2 hgt) hτ)
    have hne : τ ≠ M.succ H.haltTime := fun h => by rw [h] at hτ; exact M.lt_irrefl _ hτ
    rw [hStNe τ hne]
    dsimp [swapAcceptReject]
    rcases hτLe with hlt | rfl
    · exact Nat.lt_trans (hH.2.2.2.1 τ hlt) (Nat.lt_succ_self P.numStates)
    · rw [hAcc]; exact Nat.lt_succ_self P.numStates
  · dsimp [swapAcceptReject]; rw [hStAt]; exact Nat.le_succ _
  · intro τ hτ
    have hτLe : M.le τ H.haltTime := by
      rcases M.lt_trichotomy τ H.haltTime with hlt | hEq | hgt
      · exact Or.inl hlt
      · exact Or.inr hEq
      · exact False.elim (not_lt_of_le M ((succ_le_iff_lt M).2 hgt) hτ)
    have hne : τ ≠ M.succ H.haltTime := fun h => by rw [h] at hτ; exact M.lt_irrefl _ hτ
    rcases hτLe with hlt | rfl
    · have hSuccNe : M.succ τ ≠ M.succ H.haltTime := fun h =>
        M.lt_irrefl H.haltTime (by rw [succ_inj M h] at hlt; exact hlt)
      have hqLt : H.state τ < P.numStates := hH.2.2.2.1 τ hlt
      have hs := hH.2.2.2.2.2.1 τ hlt
      dsimp only at hs ⊢
      have hNotGt : ¬ (P.numStates < (P.step (H.state τ) (H.tape τ (H.head τ))).nextState) := by
        rw [← hs.1]
        rcases (succ_le_iff_lt M).2 hlt with hlt' | hEq'
        · exact Nat.not_lt_of_ge (Nat.le_of_lt (hH.2.2.2.1 (M.succ τ) hlt'))
        · rw [hEq', hAcc]; exact Nat.lt_irrefl P.numStates
      rw [hStNe τ hne, hHdNe τ hne, hTpNe τ hne (H.head τ)]
      dsimp [swapAcceptReject]
      rw [if_pos hqLt, if_neg hNotGt, hStNe (M.succ τ) hSuccNe, hHdNe (M.succ τ) hSuccNe,
          hTpNe (M.succ τ) hSuccNe (H.head τ)]
      refine ⟨hs.1, hs.2.1, hs.2.2.1, fun ξ hξ => ?_⟩
      rw [hTpNe (M.succ τ) hSuccNe ξ, hTpNe τ hne ξ]
      exact hs.2.2.2 ξ hξ
    · dsimp only
      rw [hStNe H.haltTime hne, hHdNe H.haltTime hne, hAcc]
      dsimp [swapAcceptReject]
      rw [if_neg (Nat.lt_irrefl P.numStates), hStAt, hHdAt]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · dsimp [H']; rw [if_pos rfl, if_pos rfl]
      · intro ξ hξ
        rw [hTpNe H.haltTime hne ξ]
        dsimp [H']
        rw [if_pos rfl, if_neg hξ]
  · intro lim hLim hLe
    have hNeSucc : lim ≠ M.succ H.haltTime := hLim.2 H.haltTime
    have hLeOld : M.le lim H.haltTime := by
      rcases hLe with hlt | hEq
      · rcases M.lt_trichotomy lim H.haltTime with hlt' | hEq' | hgt'
        · exact Or.inl hlt'
        · exact Or.inr hEq'
        · exact False.elim (not_lt_of_le M ((succ_le_iff_lt M).2 hgt') hlt)
      · exact False.elim (hNeSucc hEq)
    have hl := hH.2.2.2.2.2.2 lim hLim hLeOld
    have hNeBelow : ∀ σ, M.lt σ lim → σ ≠ M.succ H.haltTime := fun σ hσ hEq => by
      have h1 : M.lt σ (M.succ H.haltTime) := lt_of_lt_of_le M hσ hLe
      rw [hEq] at h1
      exact M.lt_irrefl _ h1
    refine ⟨?_, ?_, ?_⟩
    · rw [hStNe lim hNeSucc]
      exact isLimInf_congr M Nat.lt (fun σ hσ => (hStNe σ (hNeBelow σ hσ)).symm) hl.1
    · rw [hHdNe lim hNeSucc]
      exact isLimInf_congr M M.lt (fun σ hσ => (hHdNe σ (hNeBelow σ hσ)).symm) hl.2.1
    · intro ξ
      rw [hTpNe lim hNeSucc ξ]
      exact isLimInf_congr M BoolLt (fun σ hσ => (hTpNe σ (hNeBelow σ hσ) ξ).symm) (hl.2.2 ξ)

private theorem otmDecidable_compl (M : OrdinalModel) (S : M.Ord → Prop)
    (hS : OTMDecidable M S) : OTMDecidable M (fun α => ¬ S α) := by
  rcases hS with ⟨P, hP⟩
  refine ⟨swapAcceptReject P, ?_⟩
  intro α
  rcases hP α with ⟨H, hH, hIff⟩
  have hGe := hH.2.2.2.2.1
  rcases Nat.eq_or_lt_of_le hGe with hEq | hGt
  · rcases swapAcceptReject_rejects_of_accept M P α H hH hEq.symm with ⟨H', hH', hSt⟩
    refine ⟨H', hH', ?_⟩
    constructor
    · intro hAcc
      dsimp [swapAcceptReject] at hAcc
      rw [hSt] at hAcc
      exact False.elim (Nat.succ_ne_self (P.numStates + 1) hAcc)
    · intro hNotS
      exact False.elim (hNotS (hIff.1 hEq.symm))
  · rcases modified_halts_of_reject M P (swapAcceptReject P) α H hH hGt rfl
      (fun q b hq => by dsimp [swapAcceptReject]; rw [if_pos hq]) with ⟨H', hH', hSt⟩
    refine ⟨H', hH', ?_⟩
    constructor
    · intro _ hSα
      have hEq := hIff.2 hSα
      rw [hEq] at hGt
      exact Nat.lt_irrefl P.numStates hGt
    · intro _
      exact hSt

private theorem otmCoSemiDecidable_of_decidable (M : OrdinalModel) (S : M.Ord → Prop)
    (hS : OTMDecidable M S) : OTMCoSemiDecidable M S := by
  rcases hS with ⟨P, hP⟩
  refine ⟨flipLoop P, ?_⟩
  intro α
  rcases hP α with ⟨H, hH, hIff⟩
  constructor
  · intro hSα
    exact flipLoop_no_halt_of_accept M P α H hH (hIff.2 hSα)
  · intro hNoHalt
    rcases Nat.eq_or_lt_of_le hH.2.2.2.2.1 with hEq | hGt
    · exact hIff.1 hEq.symm
    · exact False.elim (hNoHalt (flipLoop_halts_of_reject M P α H hH hGt))

private theorem otmSemiDecidable_of_decidable (M : OrdinalModel) (S : M.Ord → Prop)
    (hS : OTMDecidable M S) : OTMSemiDecidable M S := by
  rcases otmDecidable_compl M S hS with ⟨Q, hQ⟩
  refine ⟨flipLoop Q, ?_⟩
  intro α
  rcases hQ α with ⟨H, hH, hIff⟩
  constructor
  · intro hSα
    rcases Nat.eq_or_lt_of_le hH.2.2.2.2.1 with hEq | hGt
    · exact False.elim ((hIff.1 hEq.symm) hSα)
    · exact flipLoop_halts_of_reject M Q α H hH hGt
  · intro hHalt
    rcases Nat.eq_or_lt_of_le hH.2.2.2.2.1 with hEq | hGt
    · exact False.elim (flipLoop_no_halt_of_accept M Q α H hH hEq.symm hHalt)
    · by_cases hSα : S α
      · exact hSα
      · have hEq := hIff.2 hSα
        rw [hEq] at hGt
        exact False.elim (Nat.lt_irrefl Q.numStates hGt)

private theorem haltsOnSelf_not_decidable (M : OrdinalModel) (enum : M.Ord → OTMProgram)
    (hSurj : ∀ P, ∃ e, enum e = P) :
    ¬ OTMDecidable M (HaltsOnSelf M enum) := by
  rintro ⟨D, hD⟩
  rcases hSurj (flipLoop D) with ⟨e, he⟩
  rcases hD e with ⟨H, hH, hIff⟩
  rcases Nat.eq_or_lt_of_le hH.2.2.2.2.1 with hEq | hGt
  · have hHalts : HaltsOnSelf M enum e := hIff.1 hEq.symm
    unfold HaltsOnSelf at hHalts
    rw [he] at hHalts
    exact flipLoop_no_halt_of_accept M D e H hH hEq.symm hHalts
  · have hHalts : ∃ H' : OTMTranscript M, OTMKleeneT M (flipLoop D) e H' :=
      flipLoop_halts_of_reject M D e H hH hGt
    have hSelf : HaltsOnSelf M enum e := by
      unfold HaltsOnSelf
      rw [he]
      exact hHalts
    have hEq := hIff.2 hSelf
    rw [hEq] at hGt
    exact Nat.lt_irrefl D.numStates hGt

private theorem finTail_finCons {A : Type} {n : Nat} (a : A) (v : Fin n → A) :
    finTail (finCons a v) = v := by
  funext i
  rfl

private theorem evalQ_cumul (M : OrdinalModel) (b : Bool) (n : Nat)
    (R : (Fin n → M.Ord) → Prop) :
    EvalQ M b n R ↔ EvalQ M (!b) (n + 1) (fun v => R (finTail v)) := by
  cases b
  · change EvalQ M false n R ↔ ∃ β : M.Ord, EvalQ M false n (fun v => R (finTail (finCons β v)))
    constructor
    · intro h
      refine ⟨M.zero, ?_⟩
      have hEq : (fun v => R (finTail (finCons M.zero v))) = R := by
        funext v; rw [finTail_finCons]
      rw [hEq]
      exact h
    · rintro ⟨β, h⟩
      have hEq : (fun v => R (finTail (finCons β v))) = R := by
        funext v; rw [finTail_finCons]
      rw [hEq] at h
      exact h
  · change EvalQ M true n R ↔ ∀ β : M.Ord, EvalQ M true n (fun v => R (finTail (finCons β v)))
    constructor
    · intro h β
      have hEq : (fun v => R (finTail (finCons β v))) = R := by
        funext v; rw [finTail_finCons]
      rw [hEq]
      exact h
    · intro h
      have h0 := h M.zero
      have hEq : (fun v => R (finTail (finCons M.zero v))) = R := by
        funext v; rw [finTail_finCons]
      rw [hEq] at h0
      exact h0

private theorem evalQ_dual (M : OrdinalModel) :
    ∀ (n : Nat) (b : Bool) (R : (Fin n → M.Ord) → Prop),
      EvalQ M (!b) n (fun v => ¬ R v) → ¬ EvalQ M b n R
  | 0, _, _, h => h
  | n + 1, true, R, hAll => by
      rintro ⟨β, hEx⟩
      exact evalQ_dual M n false (fun v => R (finCons β v)) (hAll β) hEx
  | n + 1, false, R, ⟨β, hEx⟩ => by
      intro hAll
      exact evalQ_dual M n true (fun v => R (finCons β v)) hEx (hAll β)

/-! ### Part 4: Genuine Transfinite Witness in ω² -/

private def omegaSqLt (x y : Nat × Nat) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

private theorem omegaSqLt_wf : WellFounded omegaSqLt := by
  refine ⟨fun ⟨a, b⟩ => ?_⟩
  revert b
  refine Nat.lt_wfRel.wf.induction (C := fun a => ∀ b, Acc omegaSqLt (a, b)) a ?_
  intro a iha b
  refine Nat.lt_wfRel.wf.induction (C := fun b => Acc omegaSqLt (a, b)) b ?_
  intro b ihb
  refine Acc.intro (a, b) ?_
  rintro ⟨a', b'⟩ (h1 | ⟨hEq, h2⟩)
  · exact iha a' h1 b'
  · subst hEq
    exact ihb b' h2

private def omegaSq : OrdinalModel where
  Ord := Nat × Nat
  lt := omegaSqLt
  zero := (0, 0)
  succ := fun p => (p.1, p.2 + 1)
  lt_irrefl := fun ⟨a, b⟩ h => by
    rcases h with h1 | ⟨_, h2⟩
    · exact Nat.lt_irrefl a h1
    · exact Nat.lt_irrefl b h2
  lt_trans := fun {x y z} h1 h2 => by
    rcases h1 with h1a | ⟨h1e, h1b⟩
    · rcases h2 with h2a | ⟨h2e, _⟩
      · exact Or.inl (Nat.lt_trans h1a h2a)
      · exact Or.inl (by rw [← h2e]; exact h1a)
    · rcases h2 with h2a | ⟨h2e, h2b⟩
      · exact Or.inl (by rw [h1e]; exact h2a)
      · exact Or.inr ⟨h1e.trans h2e, Nat.lt_trans h1b h2b⟩
  lt_trichotomy := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
    rcases Nat.lt_trichotomy a₁ a₂ with ha | rfl | ha
    · exact Or.inl (Or.inl ha)
    · rcases Nat.lt_trichotomy b₁ b₂ with hb | rfl | hb
      · exact Or.inl (Or.inr ⟨rfl, hb⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hb⟩))
    · exact Or.inr (Or.inr (Or.inl ha))
  wf := omegaSqLt_wf
  zero_le := fun ⟨a, b⟩ => by
    cases a with
    | zero =>
      cases b with
      | zero => exact Or.inl rfl
      | succ b' => exact Or.inr (Or.inr ⟨rfl, Nat.zero_lt_succ b'⟩)
    | succ a' => exact Or.inr (Or.inl (Nat.zero_lt_succ a'))
  lt_succ := fun ⟨_, b⟩ => Or.inr ⟨rfl, Nat.lt_succ_self b⟩
  succ_le_of_lt := fun {x y} h => by
    rcases x with ⟨a₁, b₁⟩
    rcases y with ⟨a₂, b₂⟩
    rcases h with h1 | ⟨rfl, h2⟩
    · exact Or.inr (Or.inl h1)
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h2) with hEq | hLt
      · exact Or.inl (by dsimp at hEq; exact congrArg (fun k => (a₁, k)) hEq)
      · exact Or.inr (Or.inr ⟨rfl, hLt⟩)

private def scanProg : OTMProgram where
  numStates := 1
  step := fun q b =>
    match q, b with
    | 0, false => { write := true, dir := MoveDir.right, nextState := 0 }
    | 0, true => { write := true, dir := MoveDir.stay, nextState := 1 }
    | _ + 1, _ => { write := false, dir := MoveDir.stay, nextState := 1 }

private def scanState : Nat × Nat → Nat
  | (0, _) => 0
  | (1, 0) => 0
  | _ => 1

private def scanHead : Nat × Nat → Nat × Nat
  | (0, n) => (0, n)
  | _ => (1, 0)

private def scanTape : Nat × Nat → Nat × Nat → Bool
  | (0, n), (0, k) => decide (k < n)
  | (0, _), (1, 0) => true
  | (0, _), _ => false
  | (1, _), (0, _) => true
  | (1, _), (1, 0) => true
  | _, _ => false

private def scanTranscript : OTMTranscript omegaSq where
  haltTime := (1, 1)
  state := scanState
  head := scanHead
  tape := scanTape

private theorem part4_transfinite_witness :
    ∃ (M : OrdinalModel) (lim : M.Ord) (P : OTMProgram) (H : OTMTranscript M),
      M.IsLimit lim ∧ OTMKleeneT M P lim H ∧ M.lt lim H.haltTime ∧ H.head H.haltTime = lim := by
  refine ⟨omegaSq, (1, 0), scanProg, scanTranscript, ?_, ?_, ?_, rfl⟩
  · constructor
    · intro h; cases h
    · intro ⟨a, b⟩ h; cases h
  · refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨a, b⟩
      cases a with
      | zero =>
        simp [omegaSq, scanTranscript, scanTape]
      | succ a' =>
        cases a' with
        | zero =>
          cases b with
          | zero => simp [omegaSq, scanTranscript, scanTape]
          | succ b' => simp [omegaSq, scanTranscript, scanTape]
        | succ a'' => simp [omegaSq, scanTranscript, scanTape]
    · intro ⟨a, b⟩ hlt
      rcases hlt with h1 | ⟨hEq, h2⟩
      · have ha : a = 0 := Nat.lt_one_iff.1 h1
        subst ha
        exact Nat.zero_lt_one
      · subst hEq
        have hb : b = 0 := Nat.lt_one_iff.1 h2
        subst hb
        exact Nat.zero_lt_one
    · exact Nat.le_refl 1
    · intro ⟨a, b⟩ hlt
      rcases hlt with h1 | ⟨hEq, h2⟩
      · have ha : a = 0 := Nat.lt_one_iff.1 h1
        subst ha
        have hRead : scanTranscript.tape (0, b) (0, b) = false := by
          simp [omegaSq, scanTranscript, scanTape]
        dsimp [scanProg, omegaSq, MoveHead]
        rw [show scanTranscript.state (0, b) = 0 from rfl,
            show scanTranscript.head (0, b) = (0, b) from rfl, hRead]
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp [omegaSq, scanTranscript, scanTape]
        · intro ⟨c, d⟩ hne
          cases c with
          | zero =>
            have hdb : d ≠ b := fun h => hne (by rw [h])
            dsimp [omegaSq, scanTranscript, scanTape]
            by_cases hlt' : d < b
            · have hlt2 : d < b + 1 := Nat.lt_succ_of_lt hlt'
              simp [hlt', hlt2]
            · have hnot2 : ¬ (d < b + 1) := by
                intro h
                rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | h'
                · exact hdb rfl
                · exact hlt' h'
              simp [hlt', hnot2]
          | succ c' =>
            cases c' with
            | zero =>
              cases d <;> rfl
            | succ c'' => rfl
      · subst hEq
        have hb : b = 0 := Nat.lt_one_iff.1 h2
        subst hb
        refine ⟨rfl, rfl, rfl, ?_⟩
        intro ⟨c, d⟩ _
        cases c with
        | zero => rfl
        | succ c' =>
          cases c' with
          | zero => cases d <;> rfl
          | succ c'' => rfl
    · intro ⟨a, b⟩ hLim hLe
      have hb0 : b = 0 := by
        cases b with
        | zero => rfl
        | succ b' => exact False.elim (hLim.2 (a, b') rfl)
      subst hb0
      have ha1 : a = 1 := by
        rcases hLe with (h1 | ⟨hEq, _⟩) | hEq
        · have ha0 : a = 0 := Nat.lt_one_iff.1 h1
          subst ha0
          exact False.elim (hLim.1 rfl)
        · exact hEq
        · cases hEq
      subst ha1
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro u hu
          exact False.elim (Nat.not_lt_zero u hu)
        · intro ⟨c, d⟩ hlt
          rcases hlt with h1 | ⟨_, h2⟩
          · have hc : c = 0 := Nat.lt_one_iff.1 h1
            subst hc
            exact ⟨(0, d), le_refl omegaSq (0, d), Or.inl Nat.zero_lt_one, Or.inr rfl⟩
          · exact False.elim (Nat.not_lt_zero d h2)
      · constructor
        · intro ⟨u1, u2⟩ hu
          rcases hu with h1 | ⟨_, h2⟩
          · have hu1 : u1 = 0 := Nat.lt_one_iff.1 h1
            subst hu1
            refine ⟨(0, u2 + 1), Or.inl Nat.zero_lt_one, ?_⟩
            intro ⟨t1, t2⟩ hGe hLt
            rcases hLt with ht1 | ⟨_, ht2⟩
            · have ht10 : t1 = 0 := Nat.lt_one_iff.1 ht1
              subst ht10
              rcases hGe with (hgt | ⟨_, hgt⟩) | hEq
              · exact False.elim (Nat.lt_irrefl 0 hgt)
              · exact Or.inr ⟨rfl, Nat.lt_trans (Nat.lt_succ_self u2) hgt⟩
              · cases hEq
                exact Or.inr ⟨rfl, Nat.lt_succ_self u2⟩
            · exact False.elim (Nat.not_lt_zero t2 ht2)
          · exact False.elim (Nat.not_lt_zero u2 h2)
        · intro ⟨c, d⟩ hlt
          rcases hlt with h1 | ⟨_, h2⟩
          · have hc : c = 0 := Nat.lt_one_iff.1 h1
            subst hc
            exact ⟨(0, d), le_refl omegaSq (0, d), Or.inl Nat.zero_lt_one,
              Or.inl (Or.inl Nat.zero_lt_one)⟩
          · exact False.elim (Nat.not_lt_zero d h2)
      · intro ⟨c, d⟩
        cases c with
        | zero =>
          constructor
          · intro u hu
            rcases hu with ⟨rfl, _⟩
            refine ⟨(0, d + 1), Or.inl Nat.zero_lt_one, ?_⟩
            intro ⟨t1, t2⟩ hGe hLt
            rcases hLt with ht1 | ⟨_, ht2⟩
            · have ht10 : t1 = 0 := Nat.lt_one_iff.1 ht1
              subst ht10
              have hdLt : d < t2 := by
                rcases hGe with (hgt | ⟨_, hgt⟩) | hEq
                · exact False.elim (Nat.lt_irrefl 0 hgt)
                · exact Nat.lt_trans (Nat.lt_succ_self d) hgt
                · cases hEq; exact Nat.lt_succ_self d
              exact ⟨rfl, by change decide (d < t2) = true; simp [hdLt]⟩
            · exact False.elim (Nat.not_lt_zero t2 ht2)
          · intro ⟨t1, t2⟩ hlt
            rcases hlt with h1 | ⟨_, h2⟩
            · have ht10 : t1 = 0 := Nat.lt_one_iff.1 h1
              subst ht10
              refine ⟨(0, t2), le_refl omegaSq (0, t2), Or.inl Nat.zero_lt_one, ?_⟩
              by_cases hd : d < t2
              · exact Or.inr (by change decide (d < t2) = true; simp [hd])
              · exact Or.inl ⟨by change decide (d < t2) = false; simp [hd], rfl⟩
            · exact False.elim (Nat.not_lt_zero t2 h2)
        | succ c' =>
          cases c' with
          | zero =>
            cases d with
            | zero =>
              constructor
              · intro u hu
                rcases hu with ⟨rfl, _⟩
                refine ⟨(0, 0), Or.inl Nat.zero_lt_one, ?_⟩
                intro ⟨t1, t2⟩ _ hLt
                rcases hLt with ht1 | ⟨_, ht2⟩
                · have ht10 : t1 = 0 := Nat.lt_one_iff.1 ht1
                  subst ht10
                  exact ⟨rfl, rfl⟩
                · exact False.elim (Nat.not_lt_zero t2 ht2)
              · intro ⟨t1, t2⟩ hlt
                rcases hlt with h1 | ⟨_, h2⟩
                · have ht10 : t1 = 0 := Nat.lt_one_iff.1 h1
                  subst ht10
                  exact ⟨(0, t2), le_refl omegaSq (0, t2), Or.inl Nat.zero_lt_one, Or.inr rfl⟩
                · exact False.elim (Nat.not_lt_zero t2 h2)
            | succ d' =>
              constructor
              · intro u hu; cases hu.2
              · intro ⟨t1, t2⟩ hlt
                rcases hlt with h1 | ⟨_, h2⟩
                · have ht10 : t1 = 0 := Nat.lt_one_iff.1 h1
                  subst ht10
                  exact ⟨(0, t2), le_refl omegaSq (0, t2), Or.inl Nat.zero_lt_one, Or.inr rfl⟩
                · exact False.elim (Nat.not_lt_zero t2 h2)
          | succ c'' =>
            constructor
            · intro u hu; cases hu.2
            · intro ⟨t1, t2⟩ hlt
              rcases hlt with h1 | ⟨_, h2⟩
              · have ht10 : t1 = 0 := Nat.lt_one_iff.1 h1
                subst ht10
                exact ⟨(0, t2), le_refl omegaSq (0, t2), Or.inl Nat.zero_lt_one, Or.inr rfl⟩
              · exact False.elim (Nat.not_lt_zero t2 h2)
  · exact Or.inr ⟨rfl, Nat.zero_lt_one⟩

end OMA.S_mo_221628.Proof

theorem OMA.solution : type_of% @OMA.S_mo_221628.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_221628.Proof.part1_determinism
  · exact OMA.S_mo_221628.Proof.part2_absoluteness
  · intro M
    refine ⟨?_, ?_, ?_⟩
    · intro S hS
      exact ⟨OMA.S_mo_221628.Proof.otmDecidable_compl M S hS,
        OMA.S_mo_221628.Proof.otmSemiDecidable_of_decidable M S hS,
        OMA.S_mo_221628.Proof.otmCoSemiDecidable_of_decidable M S hS⟩
    · exact OMA.S_mo_221628.Proof.haltsOnSelf_not_decidable M
    · intro b n R
      exact ⟨OMA.S_mo_221628.Proof.evalQ_cumul M b n R,
        OMA.S_mo_221628.Proof.evalQ_dual M n b R⟩
  · exact OMA.S_mo_221628.Proof.part4_transfinite_witness
