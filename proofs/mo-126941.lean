import OMAStatements.S_mo_126941

/-!
# Proof for mo-126941: η-Reduction in Interaction Nets and Untyped λ-Calculus
-/

namespace OMA.S_mo_126941.Proof

open OMA.S_mo_126941

/-! ## Part 1: β-normality characterization -/

private theorem betaNormal_no_step (t : Term) :
    IsBetaNormal t = true → ¬ ∃ t' : Term, BetaStep t t' := by
  induction t with
  | var _ =>
    intro _ ⟨_, h⟩
    cases h
  | app t₁ t₂ ih₁ ih₂ =>
    intro hn ⟨t', h⟩
    cases t₁ with
    | var k =>
      simp [IsBetaNormal] at hn
      cases h with
      | appL h₁ => exact ih₁ rfl ⟨_, h₁⟩
      | appR h₂ => exact ih₂ hn ⟨_, h₂⟩
    | app a b =>
      simp [IsBetaNormal] at hn
      cases h with
      | appL h₁ => exact ih₁ hn.1 ⟨_, h₁⟩
      | appR h₂ => exact ih₂ hn.2 ⟨_, h₂⟩
    | lam u =>
      simp [IsBetaNormal] at hn
  | lam t ih =>
    intro hn ⟨t', h⟩
    simp [IsBetaNormal] at hn
    cases h with
    | lam h₁ => exact ih hn ⟨_, h₁⟩

private theorem no_step_betaNormal (t : Term) :
    (¬ ∃ t' : Term, BetaStep t t') → IsBetaNormal t = true := by
  induction t with
  | var _ =>
    intro _
    rfl
  | app t₁ t₂ ih₁ ih₂ =>
    intro hno
    cases t₁ with
    | var k =>
      simp [IsBetaNormal]
      apply ih₂
      intro ⟨t₂', h₂⟩
      exact hno ⟨.app (.var k) t₂', BetaStep.appR h₂⟩
    | app a b =>
      simp [IsBetaNormal]
      constructor
      · apply ih₁
        intro ⟨t₁', h₁⟩
        exact hno ⟨.app t₁' t₂, BetaStep.appL h₁⟩
      · apply ih₂
        intro ⟨t₂', h₂⟩
        exact hno ⟨.app (.app a b) t₂', BetaStep.appR h₂⟩
    | lam u =>
      exfalso
      exact hno ⟨subst 0 t₂ u, BetaStep.beta u t₂⟩
  | lam t ih =>
    intro hno
    simp [IsBetaNormal]
    apply ih
    intro ⟨t', h₁⟩
    exact hno ⟨.lam t', BetaStep.lam h₁⟩

private theorem isBetaNormal_iff (t : Term) :
    IsBetaNormal t = true ↔ ¬ ∃ t' : Term, BetaStep t t' :=
  ⟨betaNormal_no_step t, no_step_betaNormal t⟩

/-! ## Part 2: Strong normalization & β-normality preservation for `EtaStep` -/

private theorem termSize_shift (d c : Nat) (t : Term) :
    termSize (shift d c t) = termSize t := by
  induction t generalizing c with
  | var k =>
    simp [shift]
    split <;> simp [termSize]
  | app t₁ t₂ ih₁ ih₂ =>
    simp [shift, termSize, ih₁ c, ih₂ c]
  | lam t ih =>
    simp [shift, termSize, ih (c + 1)]

private theorem etaStep_size_lt {t₁ t₂ : Term} (h : EtaStep t₁ t₂) :
    termSize t₂ < termSize t₁ := by
  induction h with
  | eta t =>
    simp [termSize, termSize_shift]
    omega
  | appL _ ih =>
    simp [termSize]
    omega
  | appR _ ih =>
    simp [termSize]
    omega
  | lam _ ih =>
    simp [termSize]
    omega

private theorem isBetaNormal_shift (d c : Nat) (t : Term) :
    IsBetaNormal (shift d c t) = IsBetaNormal t := by
  induction t generalizing c with
  | var k =>
    simp [shift]
    split <;> simp [IsBetaNormal]
  | app t₁ t₂ ih₁ ih₂ =>
    cases t₁ with
    | var k =>
      simp [shift]
      split <;> simp [IsBetaNormal, ih₂ c]
    | app a b =>
      have h₁ := ih₁ c
      simp [shift, IsBetaNormal] at h₁ ⊢
      simp [h₁, ih₂ c]
    | lam u =>
      simp [shift, IsBetaNormal]
  | lam t ih =>
    simp [shift, IsBetaNormal, ih (c + 1)]

private theorem isBetaNormal_app_app (x y b : Term) :
    IsBetaNormal (.app (.app x y) b) = (IsBetaNormal (.app x y) && IsBetaNormal b) := rfl

private theorem isBetaNormal_app_var (k : Nat) (b : Term) :
    IsBetaNormal (.app (.var k) b) = IsBetaNormal b := rfl

private theorem etaStep_preserves_betaNormal {t₁ t₂ : Term}
    (hb : IsBetaNormal t₁ = true) (he : EtaStep t₁ t₂) :
    IsBetaNormal t₂ = true := by
  induction he with
  | eta t =>
    cases hst : shift 1 0 t with
    | var _ =>
      rw [← isBetaNormal_shift 1 0 t, hst]
      rfl
    | app x y =>
      rw [hst] at hb
      change IsBetaNormal ((x.app y).app (.var 0)) = true at hb
      rw [isBetaNormal_app_app] at hb
      simp only [Bool.and_eq_true] at hb
      rw [← isBetaNormal_shift 1 0 t, hst]
      exact hb.1
    | lam _ =>
      rw [hst] at hb
      exact Bool.noConfusion hb
  | appL h₁ ih =>
    rename_i a a' b
    cases a with
    | var _ => cases h₁
    | lam _ => exact Bool.noConfusion hb
    | app x y =>
      rw [isBetaNormal_app_app, Bool.and_eq_true] at hb
      have hbn : IsBetaNormal a' = true := ih hb.1
      cases h₁ with
      | appL _ =>
        rw [isBetaNormal_app_app, Bool.and_eq_true]
        exact ⟨hbn, hb.2⟩
      | appR _ =>
        rw [isBetaNormal_app_app, Bool.and_eq_true]
        exact ⟨hbn, hb.2⟩
  | appR h₂ ih =>
    rename_i a b b'
    cases a with
    | var k =>
      rw [isBetaNormal_app_var] at hb ⊢
      exact ih hb
    | lam _ => exact Bool.noConfusion hb
    | app x y =>
      rw [isBetaNormal_app_app, Bool.and_eq_true] at hb ⊢
      exact ⟨hb.1, ih hb.2⟩
  | lam _ ih =>
    exact ih hb

/-! ## Part 3: η-normalization function and uniqueness of η-normal forms -/

private def unshift (c : Nat) : Term → Term
  | .var m => if c < m then .var (m - 1) else .var m
  | .app t₁ t₂ => .app (unshift c t₁) (unshift c t₂)
  | .lam t => .lam (unshift (c + 1) t)

private theorem unshift_shift (c : Nat) (t : Term) :
    unshift c (shift 1 c t) = t := by
  induction t generalizing c with
  | var m =>
    simp [shift]
    split
    · next h =>
      have hnc : ¬ (c < m) := by omega
      simp [unshift, hnc]
    · next h =>
      have hc : c < m + 1 := by omega
      simp [unshift, hc]
  | app t₁ t₂ ih₁ ih₂ =>
    simp [shift, unshift, ih₁ c, ih₂ c]
  | lam t ih =>
    simp [shift, unshift, ih (c + 1)]

private theorem shift_unshift_of_not_free (c : Nat) (t : Term)
    (hf : freeIn c t = false) :
    shift 1 c (unshift c t) = t := by
  induction t generalizing c with
  | var m =>
    simp [freeIn] at hf
    simp [unshift]
    split
    · next h =>
      have hnc : ¬ (m - 1 < c) := by omega
      simp [shift, hnc]
      omega
    · next h =>
      have hmc : m < c := by omega
      simp [shift, hmc]
  | app t₁ t₂ ih₁ ih₂ =>
    simp [freeIn] at hf
    simp [unshift, shift, ih₁ c hf.1, ih₂ c hf.2]
  | lam t ih =>
    simp [freeIn] at hf
    simp [unshift, shift, ih (c + 1) hf]

private theorem freeIn_shift_lt (d c k : Nat) (hk : k < c) (t : Term) :
    freeIn k (shift d c t) = freeIn k t := by
  induction t generalizing c k with
  | var m =>
    simp [shift, freeIn]
    split
    · rfl
    · next h =>
      have hm : m ≠ k := by omega
      have hmd : m + d ≠ k := by omega
      simp [freeIn, decide_eq_false hm, decide_eq_false hmd]
  | app t₁ t₂ ih₁ ih₂ =>
    simp [shift, freeIn, ih₁ c k hk, ih₂ c k hk]
  | lam t ih =>
    simp [shift, freeIn]
    exact ih (c + 1) (k + 1) (by omega)

private theorem freeIn_shift_eq (c : Nat) (t : Term) :
    freeIn c (shift 1 c t) = false := by
  induction t generalizing c with
  | var m =>
    simp [shift]
    split
    · next h => exact decide_eq_false (by omega)
    · next h => exact decide_eq_false (by omega)
  | app t₁ t₂ ih₁ ih₂ =>
    simp [shift, freeIn, ih₁ c, ih₂ c]
  | lam t ih =>
    simp [shift, freeIn, ih (c + 1)]

private theorem isEtaNormal_shift (d c : Nat) (t : Term) :
    IsEtaNormal (shift d c t) = IsEtaNormal t := by
  induction t generalizing c with
  | var m =>
    simp [shift]
    split <;> simp [IsEtaNormal]
  | app t₁ t₂ ih₁ ih₂ =>
    simp [shift, IsEtaNormal, ih₁ c, ih₂ c]
  | lam t ih =>
    cases t with
    | var m =>
      simp [shift]
      split <;> simp [IsEtaNormal]
    | lam u =>
      simpa [shift, IsEtaNormal] using ih (c + 1)
    | app u v =>
      cases v with
      | var m =>
        cases m with
        | zero =>
          have h0 : 0 < c + 1 := by omega
          have hu := ih (c + 1)
          simp [shift, h0, IsEtaNormal] at hu ⊢
          rw [freeIn_shift_lt d (c + 1) 0 h0 u, hu]
        | succ m' =>
          have hmd : m' + 1 + d ≠ 0 := by omega
          have hu := ih (c + 1)
          by_cases hmc : m' < c
          · simp [shift, hmc, IsEtaNormal] at hu ⊢
            exact hu
          · simp [shift, hmc, IsEtaNormal] at hu ⊢
            exact hu
      | app _ _ =>
        simpa [shift, IsEtaNormal] using ih (c + 1)
      | lam _ =>
        simpa [shift, IsEtaNormal] using ih (c + 1)

private def etaNorm : Term → Term
  | .var k => .var k
  | .app t₁ t₂ => .app (etaNorm t₁) (etaNorm t₂)
  | .lam t =>
    match etaNorm t with
    | .app u (.var 0) => if freeIn 0 u then .lam (.app u (.var 0)) else unshift 0 u
    | t' => .lam t'

private theorem star_appL {t₁ t₁' t₂ : Term} (h : Star EtaStep t₁ t₁') :
    Star EtaStep (.app t₁ t₂) (.app t₁' t₂) := by
  induction h with
  | refl _ => exact Star.refl _
  | step hstep _ ih => exact Star.step (EtaStep.appL hstep) ih

private theorem star_appR {t₁ t₂ t₂' : Term} (h : Star EtaStep t₂ t₂') :
    Star EtaStep (.app t₁ t₂) (.app t₁ t₂') := by
  induction h with
  | refl _ => exact Star.refl _
  | step hstep _ ih => exact Star.step (EtaStep.appR hstep) ih

private theorem star_lam {t t' : Term} (h : Star EtaStep t t') :
    Star EtaStep (.lam t) (.lam t') := by
  induction h with
  | refl _ => exact Star.refl _
  | step hstep _ ih => exact Star.step (EtaStep.lam hstep) ih

private theorem star_trans {α : Type} {R : α → α → Prop} {a b c : α}
    (h₁ : Star R a b) (h₂ : Star R b c) : Star R a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact Star.step hs (ih h₂)

private theorem etaNorm_spec (t : Term) :
    Star EtaStep t (etaNorm t) ∧ IsEtaNormal (etaNorm t) = true := by
  induction t with
  | var k =>
    exact ⟨Star.refl _, rfl⟩
  | app t₁ t₂ ih₁ ih₂ =>
    refine ⟨star_trans (star_appL ih₁.1) (star_appR ih₂.1), ?_⟩
    simp [etaNorm, IsEtaNormal, ih₁.2, ih₂.2]
  | lam t ih =>
    have hlam := star_lam ih.1
    have hn := ih.2
    simp only [etaNorm]
    cases h : etaNorm t with
    | var k =>
      rw [h] at hn hlam
      exact ⟨hlam, hn⟩
    | lam u =>
      rw [h] at hn hlam
      exact ⟨hlam, hn⟩
    | app u v =>
      cases v with
      | var m =>
        cases m with
        | zero =>
          by_cases hf : freeIn 0 u = true
          · simp [hf]
            rw [h] at hn hlam
            simp [IsEtaNormal] at hn
            exact ⟨hlam, by simp [IsEtaNormal, hf, hn]⟩
          · have hf' : freeIn 0 u = false := by
              cases hfv : freeIn 0 u with
              | true => exact absurd hfv hf
              | false => rfl
            simp [hf']
            rw [h] at hn hlam
            simp [IsEtaNormal] at hn
            have hsu : shift 1 0 (unshift 0 u) = u := shift_unshift_of_not_free 0 u hf'
            have heta := EtaStep.eta (unshift 0 u)
            rw [hsu] at heta
            refine ⟨star_trans hlam (Star.step heta (Star.refl _)), ?_⟩
            have hnorm := isEtaNormal_shift 1 0 (unshift 0 u)
            rw [hsu] at hnorm
            rw [← hnorm, hn]
        | succ m' =>
          rw [h] at hn hlam
          exact ⟨hlam, hn⟩
      | app _ _ =>
        rw [h] at hn hlam
        exact ⟨hlam, hn⟩
      | lam _ =>
        rw [h] at hn hlam
        exact ⟨hlam, hn⟩

private theorem unshift_shift_comm (d c k : Nat) (hk : k ≤ c) (t : Term)
    (hf : freeIn k t = false) :
    unshift k (shift d (c + 1) t) = shift d c (unshift k t) := by
  induction t generalizing c k with
  | var m =>
    simp [freeIn] at hf
    by_cases hmc : m < c + 1
    · by_cases hkm : k < m
      · have hmc' : m - 1 < c := by omega
        simp [shift, unshift, hmc, hkm, hmc']
      · have hmk : ¬ (k < m) := hkm
        have hmc' : m < c := by omega
        simp [shift, unshift, hmc, hmk, hmc']
    · have hkm : k < m := by omega
      have hkmd : k < m + d := by omega
      have hmc' : ¬ (m - 1 < c) := by omega
      simp [shift, unshift, hmc, hkm, hkmd, hmc']
      omega
  | app t₁ t₂ ih₁ ih₂ =>
    simp [freeIn] at hf
    simp [shift, unshift, ih₁ c k hk hf.1, ih₂ c k hk hf.2]
  | lam t ih =>
    simp [freeIn] at hf
    simp [shift, unshift, ih (c + 1) (k + 1) (by omega) hf]

private theorem etaNorm_shift (d c : Nat) (t : Term) :
    etaNorm (shift d c t) = shift d c (etaNorm t) := by
  induction t generalizing c with
  | var m =>
    simp [shift, etaNorm]
    split <;> rfl
  | app t₁ t₂ ih₁ ih₂ =>
    simp [shift, etaNorm, ih₁ c, ih₂ c]
  | lam t ih =>
    simp only [shift, etaNorm]
    rw [ih (c + 1)]
    cases h : etaNorm t with
    | var m =>
      by_cases hmc : m < c + 1 <;> simp [shift, hmc]
    | lam u =>
      simp [shift]
    | app u v =>
      cases v with
      | var m =>
        cases m with
        | zero =>
          have h0 : 0 < c + 1 := by omega
          simp [shift, h0]
          rw [freeIn_shift_lt d (c + 1) 0 h0 u]
          by_cases hf : freeIn 0 u = true
          · simp [hf, shift, h0]
          · have hf' : freeIn 0 u = false := by
              cases hfv : freeIn 0 u with
              | true => exact absurd hfv hf
              | false => rfl
            simp [hf']
            exact unshift_shift_comm d c 0 (Nat.zero_le c) u hf'
        | succ m' =>
          by_cases hmc : m' < c
          · simp [shift, hmc]
          · have hmd : m' + 1 + d ≠ 0 := by omega
            cases hm_eq : m' + 1 + d with
            | zero => exact absurd hm_eq hmd
            | succ k => simp [shift, hmc, hm_eq]
      | app _ _ =>
        simp [shift]
      | lam _ =>
        simp [shift]

private theorem etaStep_etaNorm_eq {t₁ t₂ : Term} (h : EtaStep t₁ t₂) :
    etaNorm t₁ = etaNorm t₂ := by
  induction h with
  | eta t =>
    simp only [etaNorm]
    rw [etaNorm_shift 1 0 t, freeIn_shift_eq 0 (etaNorm t)]
    simp [unshift_shift 0 (etaNorm t)]
  | appL _ ih =>
    simp [etaNorm, ih]
  | appR _ ih =>
    simp [etaNorm, ih]
  | lam _ ih =>
    simp only [etaNorm]
    rw [ih]

private theorem star_etaStep_etaNorm_eq {t u : Term} (h : Star EtaStep t u) :
    etaNorm t = etaNorm u := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact (etaStep_etaNorm_eq hs).trans ih

private theorem etaNorm_of_isEtaNormal (u : Term) (hu : IsEtaNormal u = true) :
    etaNorm u = u := by
  induction u with
  | var _ => rfl
  | app u₁ u₂ ih₁ ih₂ =>
    simp [IsEtaNormal] at hu
    simp [etaNorm, ih₁ hu.1, ih₂ hu.2]
  | lam t ih =>
    have ht_norm : IsEtaNormal t = true := by
      cases t with
      | var _ => exact hu
      | lam _ => exact hu
      | app a b =>
        cases b with
        | var m =>
          cases m with
          | zero =>
            simp [IsEtaNormal] at hu
            simp [IsEtaNormal, hu.2]
          | succ _ => exact hu
        | app _ _ => exact hu
        | lam _ => exact hu
    have h := ih ht_norm
    simp only [etaNorm, h]
    cases t with
    | var _ => rfl
    | lam _ => rfl
    | app a b =>
      cases b with
      | var m =>
        cases m with
        | zero =>
          simp [IsEtaNormal] at hu
          simp [hu.1]
        | succ _ => rfl
      | app _ _ => rfl
      | lam _ => rfl

private theorem etaNorm_unique {t u : Term} (hs : Star EtaStep t u)
    (hu : IsEtaNormal u = true) : u = etaNorm t := by
  rw [star_etaStep_etaNorm_eq hs, etaNorm_of_isEtaNormal u hu]

/-! ## Part 4: Interaction nets diamond property and Church-Rosser confluence -/

private theorem netEq_refl (N : INet) : NetEq N N :=
  ⟨List.Perm.refl _, List.Perm.refl _⟩

private theorem netEq_symm {N₁ N₂ : INet} (h : NetEq N₁ N₂) : NetEq N₂ N₁ :=
  ⟨h.1.symm, h.2.symm⟩

private theorem netEq_trans {N₁ N₂ N₃ : INet} (h₁ : NetEq N₁ N₂) (h₂ : NetEq N₂ N₃) :
    NetEq N₁ N₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

private theorem list_split_at_getElem? {α : Type} (l : List α) (i : Nat) (p : α)
    (h : l[i]? = some p) :
    l = l.take i ++ [p] ++ l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at h
      subst h
      simp
    | succ i =>
      simp at h
      have hxs := ih i h
      rw [List.take_succ_cons, List.drop_succ_cons, List.append_assoc, List.cons_append,
        ← List.append_assoc, ← hxs]

private theorem list_take_lt_getElem? {α : Type} (l : List α) (i j : Nat) (p q : α)
    (hij : i < j) (hi : l[i]? = some p) (hj : l[j]? = some q) :
    (l.drop (i + 1))[j - i - 1]? = some q ∧
    (l.take j)[i]? = some p := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp at hi hj ⊢
        exact ⟨hj, hi⟩
      | succ i =>
        simp at hi hj
        have h' := ih i j (by omega) hi hj
        simp only [List.drop_succ_cons, List.take_succ_cons]
        have hidx : j + 1 - (i + 1) - 1 = j - i - 1 := by omega
        rw [hidx]
        exact ⟨h'.1, h'.2⟩

private theorem list_getElem?_append_right {α : Type} (a b : List α) (k : Nat) :
    (a ++ b)[a.length + k]? = b[k]? := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp [Nat.succ_add]
    exact ih

private theorem list_take_length_lt {α : Type} (l : List α) (j : Nat) (q : α)
    (hj : l[j]? = some q) :
    j < l.length ∧ (l.take j).length = j := by
  have hlt : j < l.length := by
    induction l generalizing j with
    | nil => simp at hj
    | cons x xs ih =>
      cases j with
      | zero => simp
      | succ j =>
        simp at hj
        have := ih j hj
        simp [List.length_cons]
        omega
  exact ⟨hlt, List.length_take_of_le (Nat.le_of_lt hlt)⟩

private theorem netStep_diamond_lt (R : INRule) (N N₁ N₂ : INet)
    (i j : Nat) (p q : Nat × Nat) (hij : i < j)
    (hi : N.active[i]? = some p) (hj : N.active[j]? = some q)
    (hN₁a : N₁.active = N.active.take i ++ (R.apply p.1 p.2).1 ++ N.active.drop (i + 1))
    (hN₁i : N₁.inert = N.inert ++ (R.apply p.1 p.2).2)
    (hN₂a : N₂.active = N.active.take j ++ (R.apply q.1 q.2).1 ++ N.active.drop (j + 1))
    (hN₂i : N₂.inert = N.inert ++ (R.apply q.1 q.2).2) :
    ∃ N₃ N₃' : INet, NetStep R N₁ N₃ ∧ NetStep R N₂ N₃' ∧ NetEq N₃ N₃' := by
  have ⟨hdrop, htake⟩ := list_take_lt_getElem? N.active i j p q hij hi hj
  have ⟨_, hlen_take_i⟩ := list_take_length_lt N.active i p hi
  let act₁ := (R.apply p.1 p.2).1
  let in₁ := (R.apply p.1 p.2).2
  let act₂ := (R.apply q.1 q.2).1
  let in₂ := (R.apply q.1 q.2).2
  let mid := (N.active.drop (i + 1)).take (j - i - 1)
  let rest := N.active.drop (j + 1)
  have h2 : N.active.drop (i + 1) = mid ++ [q] ++ rest := by
    have h := list_split_at_getElem? (N.active.drop (i + 1)) (j - i - 1) q hdrop
    rw [List.drop_drop] at h
    have hsum : i + 1 + (j - i - 1 + 1) = j + 1 := by omega
    rw [hsum] at h
    exact h
  let pre₁ := N.active.take i ++ act₁ ++ mid
  have hN₁' : N₁.active = pre₁ ++ [q] ++ rest := by
    rw [hN₁a, h2]
    simp [pre₁, act₁, mid, rest, List.append_assoc]
  have htake_j : N.active.take j = N.active.take i ++ [p] ++ mid := by
    have h1 := list_split_at_getElem? (N.active.take j) i p htake
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)] at h1
    have hdrop_take : (N.active.take j).drop (i + 1) = mid := by
      rw [List.drop_take]
      have : j - (i + 1) = j - i - 1 := by omega
      rw [this]
    rw [hdrop_take] at h1
    exact h1
  have hN₂' : N₂.active = N.active.take i ++ [p] ++ (mid ++ act₂ ++ rest) := by
    rw [hN₂a, htake_j]
    simp [act₂, mid, rest, List.append_assoc]
  let j' := pre₁.length
  have hj'_get : N₁.active[j']? = some q := by
    rw [hN₁', List.append_assoc]
    have h := list_getElem?_append_right pre₁ ([q] ++ rest) 0
    rwa [Nat.add_zero] at h
  have hi_get : N₂.active[i]? = some p := by
    rw [hN₂', List.append_assoc]
    have h := list_getElem?_append_right (N.active.take i) ([p] ++ (mid ++ act₂ ++ rest)) 0
    rwa [Nat.add_zero, hlen_take_i] at h
  let actAll := pre₁ ++ act₂ ++ rest
  refine ⟨⟨actAll, N₁.inert ++ in₂⟩, ⟨actAll, N₂.inert ++ in₁⟩, ?_, ?_, ?_⟩
  · refine ⟨j', q, hj'_get, ?_, rfl⟩
    have htk : N₁.active.take j' = pre₁ := by
      rw [hN₁', List.append_assoc]
      exact List.take_left' rfl
    have hdr : N₁.active.drop (j' + 1) = rest := by
      rw [hN₁']
      exact List.drop_left' (by simp [j'])
    rw [htk, hdr]
  · refine ⟨i, p, hi_get, ?_, rfl⟩
    have htk : N₂.active.take i = N.active.take i := by
      rw [hN₂', List.append_assoc]
      exact List.take_left' hlen_take_i
    have hdr : N₂.active.drop (i + 1) = mid ++ act₂ ++ rest := by
      rw [hN₂']
      exact List.drop_left' (by simp [hlen_take_i])
    rw [htk, hdr]
    simp [actAll, pre₁, act₁, List.append_assoc]
  · refine ⟨List.Perm.refl _, ?_⟩
    rw [hN₁i, hN₂i, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left N.inert List.perm_append_comm

private theorem netStep_diamond (R : INRule) (N N₁ N₂ : INet)
    (h₁ : NetStep R N N₁) (h₂ : NetStep R N N₂) :
    ∃ N₃ N₃' : INet,
      (NetEq N₁ N₃ ∨ NetStep R N₁ N₃) ∧
      (NetEq N₂ N₃' ∨ NetStep R N₂ N₃') ∧
      NetEq N₃ N₃' := by
  rcases h₁ with ⟨i, p, hi, hN₁a, hN₁i⟩
  rcases h₂ with ⟨j, q, hj, hN₂a, hN₂i⟩
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨N₃, N₃', hs₁, hs₂, heq⟩ :=
      netStep_diamond_lt R N N₁ N₂ i j p q hij hi hj hN₁a hN₁i hN₂a hN₂i
    exact ⟨N₃, N₃', Or.inr hs₁, Or.inr hs₂, heq⟩
  · have hpq : p = q := by
      rw [hi] at hj
      exact Option.some.inj hj
    subst hpq
    have hN : N₁ = N₂ := by
      cases N₁; cases N₂
      simp only [INet.mk.injEq]
      exact ⟨hN₁a.trans hN₂a.symm, hN₁i.trans hN₂i.symm⟩
    subst hN
    exact ⟨N₁, N₁, Or.inl (netEq_refl _), Or.inl (netEq_refl _), netEq_refl _⟩
  · obtain ⟨N₃', N₃, hs₂, hs₁, heq⟩ :=
      netStep_diamond_lt R N N₂ N₁ j i q p hji hj hi hN₂a hN₂i hN₁a hN₁i
    exact ⟨N₃, N₃', Or.inr hs₁, Or.inr hs₂, netEq_symm heq⟩

private theorem list_getElem?_of_mem {α : Type} (l : List α) (p : α) (h : p ∈ l) :
    ∃ i : Nat, l[i]? = some p := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head _ => exact ⟨0, rfl⟩
    | tail _ hmem =>
      obtain ⟨i, hi⟩ := ih hmem
      exact ⟨i + 1, hi⟩

private theorem list_perm_middle_remove {α : Type} (l₁ l₂ : List α) (i j : Nat) (p : α)
    (hperm : l₁.Perm l₂) (hi : l₁[i]? = some p) (hj : l₂[j]? = some p) :
    (l₁.take i ++ l₁.drop (i + 1)).Perm (l₂.take j ++ l₂.drop (j + 1)) := by
  have h1 : l₁ = l₁.take i ++ [p] ++ l₁.drop (i + 1) := list_split_at_getElem? l₁ i p hi
  have h2 : l₂ = l₂.take j ++ [p] ++ l₂.drop (j + 1) := list_split_at_getElem? l₂ j p hj
  have hp1 : l₁.Perm (p :: (l₁.take i ++ l₁.drop (i + 1))) := by
    have h' : (l₁.take i ++ ([p] ++ l₁.drop (i + 1))).Perm (p :: (l₁.take i ++ l₁.drop (i + 1))) :=
      List.perm_middle
    rw [← List.append_assoc, ← h1] at h'
    exact h'
  have hp2 : l₂.Perm (p :: (l₂.take j ++ l₂.drop (j + 1))) := by
    have h' : (l₂.take j ++ ([p] ++ l₂.drop (j + 1))).Perm (p :: (l₂.take j ++ l₂.drop (j + 1))) :=
      List.perm_middle
    rw [← List.append_assoc, ← h2] at h'
    exact h'
  exact (hp1.symm.trans (hperm.trans hp2)).cons_inv

private theorem list_perm_insert_mid {α : Type} (a b c : List α) :
    (a ++ b ++ c).Perm (b ++ (a ++ c)) := by
  have h1 : (a ++ b ++ c).Perm ((b ++ a) ++ c) :=
    List.Perm.append_right c List.perm_append_comm
  simpa [List.append_assoc] using h1

private theorem netEq_bisim (R : INRule) {A B A' : INet}
    (heq : NetEq A B) (hstep : NetStep R A A') :
    ∃ B' : INet, NetStep R B B' ∧ NetEq A' B' := by
  rcases hstep with ⟨i, p, hi, hAa, hAi⟩
  have hmemA : p ∈ A.active := List.mem_of_getElem? hi
  have hmemB : p ∈ B.active := heq.1.mem_iff.mp hmemA
  obtain ⟨j, hj⟩ := list_getElem?_of_mem B.active p hmemB
  let act := (R.apply p.1 p.2).1
  let inN := (R.apply p.1 p.2).2
  let B' : INet := ⟨B.active.take j ++ act ++ B.active.drop (j + 1), B.inert ++ inN⟩
  refine ⟨B', ⟨j, p, hj, rfl, rfl⟩, ?_, ?_⟩
  · have hrem := list_perm_middle_remove A.active B.active i j p heq.1 hi hj
    rw [hAa]
    exact (list_perm_insert_mid (A.active.take i) act (A.active.drop (i + 1))).trans
      ((hrem.append_left act).trans
        (list_perm_insert_mid (B.active.take j) act (B.active.drop (j + 1))).symm)
  · rw [hAi]
    exact heq.2.append_right inN

private theorem netEq_star_bisim (R : INRule) {A B A' : INet}
    (heq : NetEq A B) (hstar : Star (NetStep R) A A') :
    ∃ B' : INet, Star (NetStep R) B B' ∧ NetEq A' B' := by
  induction hstar generalizing B with
  | refl _ => exact ⟨B, Star.refl B, heq⟩
  | step hs _ ih =>
    obtain ⟨B₁, hBstep, heq₁⟩ := netEq_bisim R heq hs
    obtain ⟨B', hBstar, heq'⟩ := ih heq₁
    exact ⟨B', Star.step hBstep hBstar, heq'⟩

private theorem strip_lemma (R : INRule) {N N₁ N₂ : INet}
    (hs : NetStep R N N₁) (hstar : Star (NetStep R) N N₂) :
    ∃ N₃ N₃' : INet,
      Star (NetStep R) N₁ N₃ ∧
      (NetEq N₂ N₃' ∨ NetStep R N₂ N₃') ∧
      NetEq N₃ N₃' := by
  induction hstar generalizing N₁ with
  | refl N =>
    exact ⟨N₁, N₁, Star.refl N₁, Or.inr hs, netEq_refl N₁⟩
  | step hNstep hrest ih =>
    rename_i N M N₂'
    obtain ⟨K, K', h₁, hM, heqKK'⟩ := netStep_diamond R N N₁ M hs hNstep
    rcases hM with heqMK' | hstepMK'
    · have heqMN₁ : NetEq M K := netEq_trans heqMK' (netEq_symm heqKK')
      obtain ⟨M', hrest', heqM'⟩ := netEq_star_bisim R heqMN₁ hrest
      rcases h₁ with heqN₁K | hstepN₁K
      · obtain ⟨N₃, hN₁star, heqN₃⟩ := netEq_star_bisim R (netEq_symm heqN₁K) hrest'
        exact ⟨N₃, N₂', hN₁star, Or.inl (netEq_refl N₂'), netEq_trans (netEq_symm heqN₃) (netEq_symm heqM')⟩
      · exact ⟨M', N₂', Star.step hstepN₁K hrest', Or.inl (netEq_refl N₂'), netEq_symm heqM'⟩
    · obtain ⟨N₃, N₃', hK'star, hN₂', heqN₃⟩ := ih hstepMK'
      obtain ⟨N₃'', hKstar, heqK''⟩ := netEq_star_bisim R (netEq_symm heqKK') hK'star
      rcases h₁ with heqN₁K | hstepN₁K
      · obtain ⟨N₃''', hstar''', heq'''⟩ := netEq_star_bisim R (netEq_symm heqN₁K) hKstar
        exact ⟨N₃''', N₃', hstar''', hN₂', netEq_trans (netEq_symm heq''') (netEq_trans (netEq_symm heqK'') heqN₃)⟩
      · exact ⟨N₃'', N₃', Star.step hstepN₁K hKstar, hN₂', netEq_trans (netEq_symm heqK'') heqN₃⟩

private theorem net_confluence (R : INRule) {N N₁ N₂ : INet}
    (h₁ : Star (NetStep R) N N₁) (h₂ : Star (NetStep R) N N₂) :
    ∃ N₃ N₃' : INet,
      Star (NetStep R) N₁ N₃ ∧ Star (NetStep R) N₂ N₃' ∧ NetEq N₃ N₃' := by
  induction h₁ generalizing N₂ with
  | refl _ =>
    exact ⟨N₂, N₂, h₂, Star.refl N₂, netEq_refl N₂⟩
  | step hs _ ih =>
    rename_i N M N₁'
    obtain ⟨K, K', hMstar, hN₂, heqKK'⟩ := strip_lemma R hs h₂
    obtain ⟨N₃, N₃', h₁star, hKstar, heqN₃⟩ := ih hMstar
    obtain ⟨N₃'', hK'star, heqK''⟩ := netEq_star_bisim R heqKK' hKstar
    rcases hN₂ with heqN₂K' | hstepN₂K'
    · obtain ⟨N₃''', hN₂star, heqN₃'''⟩ := netEq_star_bisim R (netEq_symm heqN₂K') hK'star
      exact ⟨N₃, N₃''', h₁star, hN₂star, netEq_trans heqN₃ (netEq_trans heqK'' heqN₃''')⟩
    · exact ⟨N₃, N₃'', h₁star, Star.step hstepN₂K' hK'star, netEq_trans heqN₃ heqK''⟩

private theorem isNetNormal_no_step (R : INRule) {N N' : INet}
    (hn : IsNetNormal N) (hs : NetStep R N N') : False := by
  rcases hs with ⟨i, p, hi, _⟩
  rw [hn] at hi
  simp at hi

private theorem isNetNormal_star (R : INRule) {N N' : INet}
    (hn : IsNetNormal N) (hs : Star (NetStep R) N N') : N' = N := by
  cases hs with
  | refl _ => rfl
  | step hstep _ => exact absurd hstep (isNetNormal_no_step R hn)

private theorem net_normal_unique (R : INRule) (N N₁ N₂ : INet)
    (h₁ : Star (NetStep R) N N₁) (h₂ : Star (NetStep R) N N₂)
    (hn₁ : IsNetNormal N₁) (hn₂ : IsNetNormal N₂) :
    NetEq N₁ N₂ := by
  obtain ⟨N₃, N₃', hs₁, hs₂, heq⟩ := net_confluence R h₁ h₂
  rw [isNetNormal_star R hn₁ hs₁, isNetNormal_star R hn₂ hs₂] at heq
  exact heq

end OMA.S_mo_126941.Proof

theorem OMA.solution : type_of% @OMA.S_mo_126941.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_126941.Proof.isBetaNormal_iff
  · intro t₁ t₂ h
    exact OMA.S_mo_126941.Proof.etaStep_size_lt h
  · intro t₁ t₂ hb he
    exact OMA.S_mo_126941.Proof.etaStep_preserves_betaNormal hb he
  · refine ⟨OMA.S_mo_126941.Proof.etaNorm, ?_, ?_⟩
    · exact OMA.S_mo_126941.Proof.etaNorm_spec
    · intro t u hs hu
      exact OMA.S_mo_126941.Proof.etaNorm_unique hs hu
  · exact OMA.S_mo_126941.Proof.netStep_diamond
  · exact OMA.S_mo_126941.Proof.net_normal_unique
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    decide
