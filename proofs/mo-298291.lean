import OMAStatements.S_mo_298291

/-!
# Proof for mo-298291: Infinite-Time Turing Machines, Formal Church's Thesis, and Double-Negation Translation
-/

namespace OMA.S_mo_298291.Proof

open OMA.S_mo_298291

/-! ## Part 1: Determinism of ITTM transfinite runs -/

private theorem runsTo_det (M : ITTM) (init : Nat → Bool) (α : WOrd)
    (cfg₁ cfg₂ : Config) (h₁ : RunsTo M init α cfg₁) (h₂ : RunsTo M init α cfg₂) :
    cfg₁ = cfg₂ := by
  induction h₁ generalizing cfg₂ with
  | zero =>
    cases h₂
    rfl
  | succ _ ih =>
    cases h₂ with
    | succ h₂' =>
      rw [ih _ h₂']
  | @lim _ cs₁ cfg₁' hcs₁ hst₁ hhd₁ htp₁ ih =>
    cases h₂ with
    | lim hcs₂ hst₂ hhd₂ htp₂ =>
      rename_i cs₂
      cases cfg₁' with
      | mk s₁ hd₁ tp₁ =>
        cases cfg₂ with
        | mk s₂ hd₂ tp₂ =>
          simp only at hst₁ hhd₁ htp₁ hst₂ hhd₂ htp₂
          subst hst₁; subst hst₂; subst hhd₁; subst hhd₂
          congr 1
          funext c
          have hcs_eq : ∀ n, (cs₁ n).tape c = (cs₂ n).tape c := by
            intro n
            rw [ih n _ (hcs₂ n)]
          have hiff : tp₁ c = true ↔ tp₂ c = true := by
            rw [htp₁ c, htp₂ c]
            constructor
            · intro h k
              obtain ⟨n, hkn, hn⟩ := h k
              exact ⟨n, hkn, by rw [← hcs_eq n]; exact hn⟩
            · intro h k
              obtain ⟨n, hkn, hn⟩ := h k
              exact ⟨n, hkn, by rw [hcs_eq n]; exact hn⟩
          cases h1 : tp₁ c <;> cases h2 : tp₂ c
          · rfl
          · rw [h1, h2] at hiff
            exact absurd (hiff.mpr rfl) Bool.noConfusion
          · rw [h1, h2] at hiff
            exact absurd (hiff.mp rfl) Bool.noConfusion
          · rfl

/-! ## Part 2: Fixed ITTM deciding `Σ⁰₁` at ordinal stage `ω` -/

private def sigma1Machine : ITTM where
  trans q b :=
    match q, b with
    | 0, _ => (3, false, .right)
    | 3, false => (3, true, .right)
    | 3, true => (4, true, .left)
    | 4, true => (4, true, .left)
    | 4, false => (5, true, .stay)
    | _, _ => (5, true, .stay)

private def finRun (M : ITTM) (init : Nat → Bool) : Nat → Config
  | 0 => ⟨0, 0, init⟩
  | n + 1 => step M (finRun M init n)

private theorem runsTo_finRun (M : ITTM) (init : Nat → Bool) (n : Nat) :
    RunsTo M init (finOrd n) (finRun M init n) := by
  induction n with
  | zero => exact RunsTo.zero
  | succ n ih => exact RunsTo.succ ih

private theorem sigma1_scan_no_witness (init : Nat → Bool)
    (h0 : init 0 = false) (m : Nat)
    (hnone : ∀ j : Nat, j < m → init (j + 1) = false) :
    finRun sigma1Machine init (m + 1) =
      ⟨3, m + 1, fun c => if 1 ≤ c ∧ c ≤ m then true else init c⟩ := by
  induction m with
  | zero =>
    simp only [finRun, step, sigma1Machine]
    rw [if_neg (by decide)]
    congr 1
    funext c
    by_cases hc : c = 0
    · subst hc; simp [h0]
    · simp [hc]
  | succ m ih =>
    have ihm := ih (fun j hj => hnone j (by omega))
    have hm : init (m + 1) = false := hnone m (by omega)
    change step sigma1Machine (finRun sigma1Machine init (m + 1)) = _
    rw [ihm]
    simp only [step, sigma1Machine]
    rw [if_neg (by decide)]
    have hbit : (if 1 ≤ m + 1 ∧ m + 1 ≤ m then true else init (m + 1)) = false := by
      simp [hm]
    simp only [hbit]
    congr 1
    funext c
    by_cases hc : c = m + 1
    · subst hc
      have h1 : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
      simp [h1]
    · by_cases hle : 1 ≤ c ∧ c ≤ m
      · have hle' : 1 ≤ c ∧ c ≤ m + 1 := by omega
        simp [hc, hle, hle']
      · have hle' : ¬ (1 ≤ c ∧ c ≤ m + 1) := by omega
        simp [hc, hle, hle']

private theorem least_witness (P : Nat → Bool) (k : Nat) (hk : P k = true) :
    ∃ k₀ : Nat, P k₀ = true ∧ ∀ j : Nat, j < k₀ → P j = false := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hdec : ∀ m : Nat, (∃ j : Nat, j < m ∧ P j = true) ∨ (∀ j : Nat, j < m → P j = false) := by
      intro m
      induction m with
      | zero => exact Or.inr (fun _ hj => absurd hj (Nat.not_lt_zero _))
      | succ m ihm =>
        cases ihm with
        | inl hex =>
          obtain ⟨j, hjm, hj⟩ := hex
          exact Or.inl ⟨j, by omega, hj⟩
        | inr hall =>
          cases hPm : P m with
          | true => exact Or.inl ⟨m, by omega, hPm⟩
          | false =>
            exact Or.inr (fun j hj => by
              by_cases hjm : j < m
              · exact hall j hjm
              · have heq : j = m := by omega
                subst heq; exact hPm)
    cases hdec k with
    | inl hex =>
      obtain ⟨j, hjk, hj⟩ := hex
      exact ih j hjk hj
    | inr hall =>
      exact ⟨k, hk, hall⟩

private theorem sigma1_return_left (init : Nat → Bool)
    (h0 : init 0 = false) (k₀ : Nat)
    (hk₀ : init (k₀ + 1) = true)
    (hmin : ∀ j : Nat, j < k₀ → init (j + 1) = false)
    (j : Nat) (hj : j ≤ k₀) :
    finRun sigma1Machine init (k₀ + 2 + j) =
      ⟨4, k₀ - j, fun c => if 1 ≤ c ∧ c ≤ k₀ + 1 then true else init c⟩ := by
  induction j with
  | zero =>
    have hscan := sigma1_scan_no_witness init h0 k₀ hmin
    have hstep : finRun sigma1Machine init (k₀ + 2) =
        step sigma1Machine (finRun sigma1Machine init (k₀ + 1)) := rfl
    rw [Nat.add_zero, hstep, hscan]
    simp only [step, sigma1Machine]
    rw [if_neg (by decide)]
    have hbit : (if 1 ≤ k₀ + 1 ∧ k₀ + 1 ≤ k₀ then true else init (k₀ + 1)) = true := by
      simp [hk₀]
    simp only [hbit]
    congr 1
    funext c
    by_cases hc : c = k₀ + 1
    · subst hc
      have h1 : 1 ≤ k₀ + 1 ∧ k₀ + 1 ≤ k₀ + 1 := by omega
      simp [h1]
    · by_cases hle : 1 ≤ c ∧ c ≤ k₀
      · have hle' : 1 ≤ c ∧ c ≤ k₀ + 1 := by omega
        simp [hc, hle, hle']
      · have hle' : ¬ (1 ≤ c ∧ c ≤ k₀ + 1) := by omega
        simp [hc, hle, hle']
  | succ j ih =>
    have ihj := ih (by omega)
    have hstep : finRun sigma1Machine init (k₀ + 2 + (j + 1)) =
        step sigma1Machine (finRun sigma1Machine init (k₀ + 2 + j)) := rfl
    rw [hstep, ihj]
    simp only [step, sigma1Machine]
    rw [if_neg (by decide)]
    have hbit : (if 1 ≤ k₀ - j ∧ k₀ - j ≤ k₀ + 1 then true else init (k₀ - j)) = true := by
      have : 1 ≤ k₀ - j ∧ k₀ - j ≤ k₀ + 1 := by omega
      simp [this]
    simp only [hbit]
    congr 1
    funext c
    by_cases hc : c = k₀ - j
    · subst hc
      have : 1 ≤ k₀ - j ∧ k₀ - j ≤ k₀ + 1 := by omega
      simp [this]
    · simp [hc]

private theorem sigma1_done_forever (init : Nat → Bool)
    (h0 : init 0 = false) (k₀ : Nat)
    (hk₀ : init (k₀ + 1) = true)
    (hmin : ∀ j : Nat, j < k₀ → init (j + 1) = false)
    (m : Nat) :
    finRun sigma1Machine init (2 * k₀ + 3 + m) =
      ⟨5, 0, fun c => if c ≤ k₀ + 1 then true else init c⟩ := by
  induction m with
  | zero =>
    have hret := sigma1_return_left init h0 k₀ hk₀ hmin k₀ (Nat.le_refl k₀)
    have hidx : 2 * k₀ + 3 + 0 = (k₀ + 2 + k₀) + 1 := by omega
    rw [hidx]
    change step sigma1Machine (finRun sigma1Machine init (k₀ + 2 + k₀)) = _
    rw [hret]
    simp only [Nat.sub_self, step, sigma1Machine]
    rw [if_neg (by decide)]
    have hbit : (if 1 ≤ 0 ∧ 0 ≤ k₀ + 1 then true else init 0) = false := by
      simp [h0]
    simp only [hbit]
    congr 1
    funext c
    by_cases hc : c = 0
    · subst hc; simp
    · have hiff : (1 ≤ c ∧ c ≤ k₀ + 1) ↔ c ≤ k₀ + 1 := by omega
      simp [hc, hiff]
  | succ m ih =>
    have hidx : 2 * k₀ + 3 + (m + 1) = (2 * k₀ + 3 + m) + 1 := by omega
    rw [hidx]
    change step sigma1Machine (finRun sigma1Machine init (2 * k₀ + 3 + m)) = _
    rw [ih]
    simp only [step, sigma1Machine]
    rw [if_neg (by decide)]
    congr 1
    funext c
    by_cases hc : c = 0
    · subst hc; simp
    · simp [hc]

private theorem sigma1_omega_correct :
    ∃ M : ITTM,
      (∀ init : Nat → Bool, init 0 = false → (∀ k : Nat, init (k + 1) = false) →
        ∃ cfg : Config, RunsTo M init omegaOrd cfg ∧ cfg.tape 0 = false) ∧
      (∀ init : Nat → Bool, init 0 = false → (∃ k : Nat, init (k + 1) = true) →
        ∃ cfg : Config, RunsTo M init omegaOrd cfg ∧ cfg.tape 0 = true) := by
  refine ⟨sigma1Machine, ?_, ?_⟩
  · intro init h0 hall
    let limCfg : Config := ⟨2, 0, fun c => decide (1 ≤ c)⟩
    refine ⟨limCfg, RunsTo.lim (runsTo_finRun sigma1Machine init) rfl rfl ?_, rfl⟩
    intro c
    cases c with
    | zero =>
      simp only [limCfg, decide_eq_true_eq]
      constructor
      · intro h; omega
      · intro h
        obtain ⟨n, _, hn⟩ := h 0
        cases n with
        | zero =>
          simp [finRun, h0] at hn
        | succ m =>
          have hscan := sigma1_scan_no_witness init h0 m (fun j _ => hall j)
          rw [hscan] at hn
          simp [h0] at hn
    | succ c' =>
      simp only [limCfg, decide_eq_true_eq]
      constructor
      · intro _ k
        refine ⟨max k (c' + 1) + 1, by omega, ?_⟩
        have hscan := sigma1_scan_no_witness init h0 (max k (c' + 1)) (fun j _ => hall j)
        rw [hscan]
        have hle : 1 ≤ c' + 1 ∧ c' + 1 ≤ max k (c' + 1) := by omega
        simp [hle]
      · intro _; omega
  · intro init h0 ⟨k, hk⟩
    obtain ⟨k₀, hk₀, hmin⟩ := least_witness (fun j => init (j + 1)) k hk
    let limTape : Nat → Bool := fun c => if c ≤ k₀ + 1 then true else init c
    let limCfg : Config := ⟨2, 0, limTape⟩
    refine ⟨limCfg, RunsTo.lim (runsTo_finRun sigma1Machine init) rfl rfl ?_, ?_⟩
    · intro c
      constructor
      · intro hc l
        refine ⟨2 * k₀ + 3 + l, by omega, ?_⟩
        rw [sigma1_done_forever init h0 k₀ hk₀ hmin l]
        exact hc
      · intro hall
        obtain ⟨n, hge, hn⟩ := hall (2 * k₀ + 3)
        have hdone := sigma1_done_forever init h0 k₀ hk₀ hmin (n - (2 * k₀ + 3))
        have heq : 2 * k₀ + 3 + (n - (2 * k₀ + 3)) = n := by omega
        rw [heq] at hdone
        rw [hdone] at hn
        exact hn
    · simp [limCfg, limTape]

/-! ## Part 3: Formal Church's Thesis refutes any total halting decider -/

private theorem formalCT_refutes_halting_decider (φ : Nat → Nat → Option Nat)
    (hdiag : HasDiag φ) (hct : FormalCT φ) :
    ¬ ∃ h : Nat → Nat, ∀ e : Nat, (∃ y : Nat, φ e e = some y) ↔ h e = 0 := by
  rintro ⟨h, hh⟩
  obtain ⟨d, hd⟩ := hdiag h (hct h)
  have hdd := hh d
  rw [hd d] at hdd
  by_cases h0 : h d = 0
  · simp only [h0, ↓reduceIte] at hdd
    obtain ⟨y, hy⟩ := hdd.mpr trivial
    cases hy
  · simp only [h0, ↓reduceIte] at hdd
    exact hdd.mp ⟨0, rfl⟩

/-! ## Part 4: Intuitionistic & classical deduction and Gödel–Gentzen translation -/

private inductive IHyp : List IFormula → IFormula → Prop
  | var {Γ : List IFormula} {φ : IFormula} : φ ∈ Γ → IHyp Γ φ
  | ax {Γ : List IFormula} {φ : IFormula} : IProv φ → IHyp Γ φ
  | mp {Γ : List IFormula} {φ ψ : IFormula} : IHyp Γ (.imp φ ψ) → IHyp Γ φ → IHyp Γ ψ

private theorem iProv_id (φ : IFormula) : IProv (.imp φ φ) :=
  IProv.mp (IProv.mp (IProv.axS φ (.imp φ φ) φ) (IProv.axK φ (.imp φ φ))) (IProv.axK φ φ)

private theorem iHyp_deduction {Γ : List IFormula} {φ ψ : IFormula}
    (h : IHyp (φ :: Γ) ψ) : IHyp Γ (.imp φ ψ) := by
  induction h with
  | var hmem =>
    cases hmem with
    | head _ => exact IHyp.ax (iProv_id φ)
    | tail _ hmem' => exact IHyp.mp (IHyp.ax (IProv.axK _ φ)) (IHyp.var hmem')
  | ax hp =>
    exact IHyp.mp (IHyp.ax (IProv.axK _ φ)) (IHyp.ax hp)
  | mp _ _ ih₁ ih₂ =>
    exact IHyp.mp (IHyp.mp (IHyp.ax (IProv.axS φ _ _)) ih₁) ih₂

private theorem iHyp_to_iProv {φ : IFormula} (h : IHyp [] φ) : IProv φ := by
  induction h with
  | var hmem => cases hmem
  | ax hp => exact hp
  | mp _ _ ih₁ ih₂ => exact IProv.mp ih₁ ih₂

private theorem iProv_dni (φ : IFormula) : IProv (.imp φ (ineg (ineg φ))) := by
  apply iHyp_to_iProv
  apply iHyp_deduction
  apply iHyp_deduction
  exact IHyp.mp (IHyp.var (List.Mem.head _)) (IHyp.var (List.Mem.tail _ (List.Mem.head _)))

private theorem iProv_triple_neg (φ : IFormula) :
    IProv (.imp (ineg (ineg (ineg φ))) (ineg φ)) := by
  apply iHyp_to_iProv
  apply iHyp_deduction
  apply iHyp_deduction
  exact IHyp.mp
    (IHyp.var (List.Mem.tail _ (List.Mem.head _)))
    (IHyp.mp (IHyp.ax (iProv_dni φ)) (IHyp.var (List.Mem.head _)))

private theorem iProv_dn_stability (φ : IFormula) :
    IProv (.imp (ineg (ineg (dnTrans φ))) (dnTrans φ)) := by
  induction φ with
  | atom p =>
    exact iProv_triple_neg (ineg (.atom p))
  | bot =>
    apply iHyp_to_iProv
    apply iHyp_deduction
    exact IHyp.mp (IHyp.var (List.Mem.head _)) (IHyp.ax (iProv_id .bot))
  | imp φ ψ _ ih₂ =>
    apply iHyp_to_iProv
    apply iHyp_deduction
    apply iHyp_deduction
    refine IHyp.mp (IHyp.ax ih₂) ?_
    apply iHyp_deduction
    refine IHyp.mp (IHyp.var (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) ?_
    apply iHyp_deduction
    exact IHyp.mp
      (IHyp.var (List.Mem.tail _ (List.Mem.head _)))
      (IHyp.mp (IHyp.var (List.Mem.head _)) (IHyp.var (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  | and φ ψ ih₁ ih₂ =>
    apply iHyp_to_iProv
    apply iHyp_deduction
    have h₁ : IHyp [ineg (ineg (.and (dnTrans φ) (dnTrans ψ)))] (dnTrans φ) := by
      refine IHyp.mp (IHyp.ax ih₁) ?_
      apply iHyp_deduction
      refine IHyp.mp (IHyp.var (List.Mem.tail _ (List.Mem.head _))) ?_
      apply iHyp_deduction
      exact IHyp.mp
        (IHyp.var (List.Mem.tail _ (List.Mem.head _)))
        (IHyp.mp (IHyp.ax (IProv.axAndEL _ _)) (IHyp.var (List.Mem.head _)))
    have h₂ : IHyp [ineg (ineg (.and (dnTrans φ) (dnTrans ψ)))] (dnTrans ψ) := by
      refine IHyp.mp (IHyp.ax ih₂) ?_
      apply iHyp_deduction
      refine IHyp.mp (IHyp.var (List.Mem.tail _ (List.Mem.head _))) ?_
      apply iHyp_deduction
      exact IHyp.mp
        (IHyp.var (List.Mem.tail _ (List.Mem.head _)))
        (IHyp.mp (IHyp.ax (IProv.axAndER _ _)) (IHyp.var (List.Mem.head _)))
    exact IHyp.mp (IHyp.mp (IHyp.ax (IProv.axAndI _ _)) h₁) h₂
  | or φ ψ _ _ =>
    exact iProv_triple_neg (.and (ineg (dnTrans φ)) (ineg (dnTrans ψ)))

private theorem iProv_dnTrans_of_iProv {φ : IFormula} (h : IProv φ) :
    IProv (dnTrans φ) := by
  induction h with
  | axK φ ψ => exact IProv.axK (dnTrans φ) (dnTrans ψ)
  | axS φ ψ χ => exact IProv.axS (dnTrans φ) (dnTrans ψ) (dnTrans χ)
  | axEFQ φ => exact IProv.axEFQ (dnTrans φ)
  | axAndI φ ψ => exact IProv.axAndI (dnTrans φ) (dnTrans ψ)
  | axAndEL φ ψ => exact IProv.axAndEL (dnTrans φ) (dnTrans ψ)
  | axAndER φ ψ => exact IProv.axAndER (dnTrans φ) (dnTrans ψ)
  | axOrIL φ ψ =>
    apply iHyp_to_iProv
    apply iHyp_deduction
    apply iHyp_deduction
    exact IHyp.mp
      (IHyp.mp (IHyp.ax (IProv.axAndEL _ _)) (IHyp.var (List.Mem.head _)))
      (IHyp.var (List.Mem.tail _ (List.Mem.head _)))
  | axOrIR φ ψ =>
    apply iHyp_to_iProv
    apply iHyp_deduction
    apply iHyp_deduction
    exact IHyp.mp
      (IHyp.mp (IHyp.ax (IProv.axAndER _ _)) (IHyp.var (List.Mem.head _)))
      (IHyp.var (List.Mem.tail _ (List.Mem.head _)))
  | axOrE φ ψ χ =>
    apply iHyp_to_iProv
    apply iHyp_deduction
    apply iHyp_deduction
    apply iHyp_deduction
    refine IHyp.mp (IHyp.ax (iProv_dn_stability χ)) ?_
    apply iHyp_deduction
    refine IHyp.mp (IHyp.var (List.Mem.tail _ (List.Mem.head _))) ?_
    refine IHyp.mp (IHyp.mp (IHyp.ax (IProv.axAndI _ _)) ?_) ?_
    · apply iHyp_deduction
      exact IHyp.mp
        (IHyp.var (List.Mem.tail _ (List.Mem.head _)))
        (IHyp.mp
          (IHyp.var (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
          (IHyp.var (List.Mem.head _)))
    · apply iHyp_deduction
      exact IHyp.mp
        (IHyp.var (List.Mem.tail _ (List.Mem.head _)))
        (IHyp.mp
          (IHyp.var (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
          (IHyp.var (List.Mem.head _)))
  | mp _ _ ih₁ ih₂ =>
    exact IProv.mp ih₁ ih₂

private theorem iProv_dnTrans_of_cProv {φ : IFormula} (h : CProv φ) :
    IProv (dnTrans φ) := by
  induction h with
  | ofIProv hi => exact iProv_dnTrans_of_iProv hi
  | axDNE φ => exact iProv_dn_stability φ
  | mp _ _ ih₁ ih₂ => exact IProv.mp ih₁ ih₂

private inductive CHyp : List IFormula → IFormula → Prop
  | var {Γ : List IFormula} {φ : IFormula} : φ ∈ Γ → CHyp Γ φ
  | ax {Γ : List IFormula} {φ : IFormula} : CProv φ → CHyp Γ φ
  | mp {Γ : List IFormula} {φ ψ : IFormula} : CHyp Γ (.imp φ ψ) → CHyp Γ φ → CHyp Γ ψ

private theorem cHyp_deduction {Γ : List IFormula} {φ ψ : IFormula}
    (h : CHyp (φ :: Γ) ψ) : CHyp Γ (.imp φ ψ) := by
  induction h with
  | var hmem =>
    cases hmem with
    | head _ => exact CHyp.ax (CProv.ofIProv (iProv_id φ))
    | tail _ hmem' => exact CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axK _ φ))) (CHyp.var hmem')
  | ax hp =>
    exact CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axK _ φ))) (CHyp.ax hp)
  | mp _ _ ih₁ ih₂ =>
    exact CHyp.mp (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axS φ _ _))) ih₁) ih₂

private theorem cHyp_to_cProv {φ : IFormula} (h : CHyp [] φ) : CProv φ := by
  induction h with
  | var hmem => cases hmem
  | ax hp => exact hp
  | mp _ _ ih₁ ih₂ => exact CProv.mp ih₁ ih₂

private theorem cProv_dnTrans_equiv (φ : IFormula) :
    CProv (.imp φ (dnTrans φ)) ∧ CProv (.imp (dnTrans φ) φ) := by
  induction φ with
  | atom p =>
    exact ⟨CProv.ofIProv (iProv_dni (.atom p)), CProv.axDNE (.atom p)⟩
  | bot =>
    exact ⟨CProv.ofIProv (iProv_id .bot), CProv.ofIProv (iProv_id .bot)⟩
  | imp φ ψ ih₁ ih₂ =>
    constructor
    · apply cHyp_to_cProv
      apply cHyp_deduction
      apply cHyp_deduction
      exact CHyp.mp (CHyp.ax ih₂.1)
        (CHyp.mp (CHyp.var (List.Mem.tail _ (List.Mem.head _)))
          (CHyp.mp (CHyp.ax ih₁.2) (CHyp.var (List.Mem.head _))))
    · apply cHyp_to_cProv
      apply cHyp_deduction
      apply cHyp_deduction
      exact CHyp.mp (CHyp.ax ih₂.2)
        (CHyp.mp (CHyp.var (List.Mem.tail _ (List.Mem.head _)))
          (CHyp.mp (CHyp.ax ih₁.1) (CHyp.var (List.Mem.head _))))
  | and φ ψ ih₁ ih₂ =>
    constructor
    · apply cHyp_to_cProv
      apply cHyp_deduction
      exact CHyp.mp
        (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axAndI _ _)))
          (CHyp.mp (CHyp.ax ih₁.1) (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axAndEL _ _))) (CHyp.var (List.Mem.head _)))))
        (CHyp.mp (CHyp.ax ih₂.1) (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axAndER _ _))) (CHyp.var (List.Mem.head _))))
    · apply cHyp_to_cProv
      apply cHyp_deduction
      exact CHyp.mp
        (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axAndI _ _)))
          (CHyp.mp (CHyp.ax ih₁.2) (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axAndEL _ _))) (CHyp.var (List.Mem.head _)))))
        (CHyp.mp (CHyp.ax ih₂.2) (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axAndER _ _))) (CHyp.var (List.Mem.head _))))
  | or φ ψ ih₁ ih₂ =>
    constructor
    · apply cHyp_to_cProv
      apply cHyp_deduction
      apply cHyp_deduction
      refine CHyp.mp (CHyp.mp (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axOrE φ ψ .bot))) ?_) ?_)
        (CHyp.var (List.Mem.tail _ (List.Mem.head _)))
      · apply cHyp_deduction
        exact CHyp.mp
          (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axAndEL _ _))) (CHyp.var (List.Mem.tail _ (List.Mem.head _))))
          (CHyp.mp (CHyp.ax ih₁.1) (CHyp.var (List.Mem.head _)))
      · apply cHyp_deduction
        exact CHyp.mp
          (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axAndER _ _))) (CHyp.var (List.Mem.tail _ (List.Mem.head _))))
          (CHyp.mp (CHyp.ax ih₂.1) (CHyp.var (List.Mem.head _)))
    · apply cHyp_to_cProv
      apply cHyp_deduction
      refine CHyp.mp (CHyp.ax (CProv.axDNE (.or φ ψ))) ?_
      apply cHyp_deduction
      refine CHyp.mp (CHyp.var (List.Mem.tail _ (List.Mem.head _))) ?_
      refine CHyp.mp (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axAndI _ _))) ?_) ?_
      · apply cHyp_deduction
        exact CHyp.mp
          (CHyp.var (List.Mem.tail _ (List.Mem.head _)))
          (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axOrIL φ ψ)))
            (CHyp.mp (CHyp.ax ih₁.2) (CHyp.var (List.Mem.head _))))
      · apply cHyp_deduction
        exact CHyp.mp
          (CHyp.var (List.Mem.tail _ (List.Mem.head _)))
          (CHyp.mp (CHyp.ax (CProv.ofIProv (IProv.axOrIR φ ψ)))
            (CHyp.mp (CHyp.ax ih₂.2) (CHyp.var (List.Mem.head _))))

private theorem cProv_iff_iProv_dnTrans (φ : IFormula) :
    CProv φ ↔ IProv (dnTrans φ) := by
  constructor
  · exact iProv_dnTrans_of_cProv
  · intro hi
    exact CProv.mp (cProv_dnTrans_equiv φ).2 (CProv.ofIProv hi)

private theorem iProv_dn_lem (φ : IFormula) :
    IProv (ineg (ineg (.or φ (ineg φ)))) := by
  apply iHyp_to_iProv
  apply iHyp_deduction
  have hneg : IHyp [ineg (.or φ (ineg φ))] (ineg φ) := by
    apply iHyp_deduction
    exact IHyp.mp
      (IHyp.var (List.Mem.tail _ (List.Mem.head _)))
      (IHyp.mp (IHyp.ax (IProv.axOrIL φ (ineg φ))) (IHyp.var (List.Mem.head _)))
  exact IHyp.mp
    (IHyp.var (List.Mem.head _))
    (IHyp.mp (IHyp.ax (IProv.axOrIR φ (ineg φ))) hneg)

end OMA.S_mo_298291.Proof

theorem OMA.solution : type_of% @OMA.S_mo_298291.main :=
  ⟨OMA.S_mo_298291.Proof.runsTo_det,
   OMA.S_mo_298291.Proof.sigma1_omega_correct,
   OMA.S_mo_298291.Proof.formalCT_refutes_halting_decider,
   OMA.S_mo_298291.Proof.cProv_dnTrans_equiv,
   OMA.S_mo_298291.Proof.cProv_iff_iProv_dnTrans,
   OMA.S_mo_298291.Proof.iProv_dn_lem⟩
