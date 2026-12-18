import OMAStatements.S_mo_320751

namespace OMA.S_mo_320751

universe u v

/-! ### Section 1: Part 1 — Fundamental Critical-Point Laws -/

private theorem act_ge_self {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    (j : A) (α : O) : L.le α (L.act j α) := by
  refine L.wf.induction (C := fun β => L.le β (L.act j β)) α (fun β ih => ?_)
  cases L.lt_trichotomy β (L.act j β) with
  | inl hlt => exact Or.inl hlt
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inr heq
    | inr hgt =>
      exfalso
      have h1 : L.le (L.act j β) (L.act j (L.act j β)) := ih (L.act j β) hgt
      have h2 : L.lt (L.act j (L.act j β)) (L.act j β) := L.act_strictMono j _ _ hgt
      cases h1 with
      | inl hlt => exact L.lt_irrefl _ (L.lt_trans _ _ _ hlt h2)
      | inr heq => rw [← heq] at h2; exact L.lt_irrefl _ h2

private theorem crit_jump_eq {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    {x y : A} (heq : L.crit x = L.crit y) :
    L.lt (L.crit y) (L.crit (L.op x y)) := by
  rw [L.crit_op, ← heq]
  exact L.act_crit_gt x

private theorem crit_drop {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    {x y : A} (hlt : L.lt (L.crit y) (L.crit x)) :
    L.crit (L.op x y) = L.crit y := by
  rw [L.crit_op]
  exact L.act_fix_lt x (L.crit y) hlt

private theorem crit_op_ge {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    (x y : A) : L.le (L.crit y) (L.crit (L.op x y)) := by
  rw [L.crit_op]
  exact act_ge_self L x (L.crit y)

private theorem crit_reassoc_left {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    {x y z : A} (hlt : L.lt (L.crit z) (L.crit x)) :
    L.crit (L.op x (L.op y z)) = L.crit (L.op (L.op x y) z) := by
  rw [L.crit_op, L.crit_op, L.crit_op]
  have hfix : L.act x (L.crit z) = L.crit z := L.act_fix_lt x (L.crit z) hlt
  calc
    L.act x (L.act y (L.crit z)) = L.act (L.op x y) (L.act x (L.crit z)) := (L.act_op x y (L.crit z)).symm
    _ = L.act (L.op x y) (L.crit z) := by rw [hfix]

private theorem crit_shift_conj {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    {x y : A} (hlt : L.lt (L.crit x) (L.crit y)) :
    L.crit (L.op (L.op y x) x) = L.act y (L.crit (L.op x x)) := by
  rw [L.crit_op, L.crit_op]
  have hfix : L.act y (L.crit x) = L.crit x := L.act_fix_lt y (L.crit x) hlt
  calc
    L.act (L.op y x) (L.crit x) = L.act (L.op y x) (L.act y (L.crit x)) := by rw [hfix]
    _ = L.act y (L.act x (L.crit x)) := L.act_op y x (L.crit x)

private theorem part1_laws :
    ∀ (A : Type u) (O : Type v) (L : CritLDAlgebra A O) (x y z : A),
      (∀ α : O, L.le α (L.act x α)) ∧
      (L.crit x = L.crit y → L.lt (L.crit y) (L.crit (L.op x y))) ∧
      (L.lt (L.crit y) (L.crit x) → L.crit (L.op x y) = L.crit y) ∧
      L.le (L.crit y) (L.crit (L.op x y)) ∧
      (L.lt (L.crit z) (L.crit x) → L.crit (L.op x (L.op y z)) = L.crit (L.op (L.op x y) z)) ∧
      (L.lt (L.crit x) (L.crit y) → L.crit (L.op (L.op y x) x) = L.act y (L.crit (L.op x x))) :=
  fun _ _ L x y _ =>
    ⟨act_ge_self L x, crit_jump_eq L, crit_drop L, crit_op_ge L x y,
      crit_reassoc_left L, crit_shift_conj L⟩

/-! ### Section 2: Sequence Utilities and Single-Generator 2-Adic Ladder -/

private theorem evalSeq_constSeq {A : Type u} {r : Nat}
    (op : A → A → A) (j : Fin r → A) (i : Fin r) (k : Nat) :
    evalSeq op j (constSeq i k) = leftPow op (j i) k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold evalSeq constSeq leftPow
    rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact congrArg (fun a => op a (j i)) ih

private theorem prefixSeq_constSeq {r : Nat} (i : Fin r) {k u : Nat} (h : u < k) :
    prefixSeq (constSeq i k) u = constSeq i u := by
  unfold prefixSeq constSeq
  simp only [List.take_replicate, Nat.min_eq_left (Nat.le_of_lt h)]

private theorem seq_eq_constSeq_fin1 (w : NonemptySeq 1) :
    w = constSeq ⟨0, by decide⟩ w.2.length := by
  rcases w with ⟨a, rest⟩
  have ha : a = ⟨0, by decide⟩ := by
    cases a with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ hv))
  have hrest : ∀ (L : List (Fin 1)), L = List.replicate L.length ⟨0, by decide⟩ := by
    intro L
    induction L with
    | nil => rfl
    | cons b tl ih =>
      have hb : b = ⟨0, by decide⟩ := by
        cases b with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ hv))
      rw [hb, List.length_cons, List.replicate_succ]
      exact congrArg (List.cons ⟨0, by decide⟩) ih
  unfold constSeq
  exact Prod.ext ha (hrest rest)

private theorem uniqueArrival_fin1 {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    (j : Fin 1 → A) : UniqueArrival L.op L.crit L.lt j := by
  intro α w₁ w₂ h₁ h₂
  have hw₁ := seq_eq_constSeq_fin1 w₁
  have hw₂ := seq_eq_constSeq_fin1 w₂
  cases Nat.lt_trichotomy w₁.2.length w₂.2.length with
  | inl hlt =>
    exfalso
    have hp : prefixSeq w₂ w₁.2.length = w₁ := by
      rw [hw₂, prefixSeq_constSeq ⟨0, by decide⟩ hlt, ← hw₁]
    have hlt' : L.lt (L.crit (evalSeq L.op j w₁)) α := by
      rw [← hp]
      exact h₂.2 w₁.2.length hlt
    rw [h₁.1] at hlt'
    exact L.lt_irrefl α hlt'
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [hw₁, hw₂, heq]
    | inr hgt =>
      exfalso
      have hp : prefixSeq w₁ w₂.2.length = w₂ := by
        rw [hw₁, prefixSeq_constSeq ⟨0, by decide⟩ hgt, ← hw₂]
      have hlt' : L.lt (L.crit (evalSeq L.op j w₂)) α := by
        rw [← hp]
        exact h₁.2 w₂.2.length hgt
      rw [h₂.1] at hlt'
      exact L.lt_irrefl α hlt'

private theorem ruler_facts {A : Type u} {O : Type v} (L : CritLDAlgebra A O) (x : A) :
    let p := leftPow L.op x
    L.lt (L.crit (p 0)) (L.crit (p 1)) ∧
    L.lt (L.crit (p 1)) (L.crit (p 3)) ∧
    L.lt (L.crit (p 3)) (L.crit (p 7)) ∧
    L.crit (p 2) = L.crit (p 0) ∧
    L.crit (p 4) = L.crit (p 0) ∧
    L.crit (p 5) = L.crit (p 1) ∧
    L.crit (p 6) = L.crit (p 0) := by
  intro p
  have hp0 : p 0 = x := rfl
  have hp1 : p 1 = L.op x x := rfl
  have hp2 : p 2 = L.op (p 1) x := rfl
  have hp3 : p 3 = L.op (p 2) x := rfl
  have hp4 : p 4 = L.op (p 3) x := rfl
  have hp5 : p 5 = L.op (p 4) x := rfl
  have hp6 : p 6 = L.op (p 5) x := rfl
  have hp7 : p 7 = L.op (p 6) x := rfl
  have h01 : L.lt (L.crit (p 0)) (L.crit (p 1)) := by
    rw [hp1, hp0]
    exact crit_jump_eq L rfl
  have hc2 : L.crit (p 2) = L.crit (p 0) := by
    rw [hp2]
    exact crit_drop L h01
  have hc3_eq1 : L.crit (p 3) = L.act (p 1) (L.crit (p 1)) := by
    rw [hp3, L.crit_op, hp2]
    have hfix : L.act (p 1) (L.crit x) = L.crit x := L.act_fix_lt (p 1) (L.crit x) h01
    calc
      L.act (L.op (p 1) x) (L.crit x) = L.act (L.op (p 1) x) (L.act (p 1) (L.crit x)) := by rw [hfix]
      _ = L.act (p 1) (L.act x (L.crit x)) := L.act_op (p 1) x (L.crit x)
      _ = L.act (p 1) (L.crit (p 1)) := by rw [hp1, L.crit_op]
  have h13 : L.lt (L.crit (p 1)) (L.crit (p 3)) := by
    rw [hc3_eq1]
    exact L.act_crit_gt (p 1)
  have h03 : L.lt (L.crit (p 0)) (L.crit (p 3)) := L.lt_trans _ _ _ h01 h13
  have hc3_eq2 : L.crit (p 3) = L.act x (L.crit (p 1)) := by
    rw [hc3_eq1, hp1, L.crit_op, L.act_op]
  have hc4 : L.crit (p 4) = L.crit (p 0) := by
    rw [hp4]
    exact crit_drop L h03
  have hc5 : L.crit (p 5) = L.crit (p 1) := by
    rw [hp5, L.crit_op, hp4]
    have hfix0 : L.act (p 3) (L.crit x) = L.crit x := L.act_fix_lt (p 3) (L.crit x) h03
    have hfix1 : L.act (p 3) (L.crit (p 1)) = L.crit (p 1) := L.act_fix_lt (p 3) (L.crit (p 1)) h13
    calc
      L.act (L.op (p 3) x) (L.crit x) = L.act (L.op (p 3) x) (L.act (p 3) (L.crit x)) := by rw [hfix0]
      _ = L.act (p 3) (L.act x (L.crit x)) := L.act_op (p 3) x (L.crit x)
      _ = L.act (p 3) (L.crit (p 1)) := by rw [hp1, L.crit_op]
      _ = L.crit (p 1) := hfix1
  have hc6 : L.crit (p 6) = L.crit (p 0) := by
    rw [hp6]
    exact crit_drop L (hc5.symm ▸ h01)
  have hc7_eq : L.crit (p 7) = L.act (p 3) (L.crit (p 3)) := by
    rw [hp7, L.crit_op, hp6]
    have hfix5 : L.act (p 5) (L.crit x) = L.crit x := L.act_fix_lt (p 5) (L.crit x) (hc5.symm ▸ h01)
    have hact40 : L.act (p 4) (L.crit x) = L.crit (p 1) := by
      rw [← L.crit_op, ← hp5, hc5]
    have hfix3 : L.act (p 3) (L.crit (p 1)) = L.crit (p 1) := L.act_fix_lt (p 3) (L.crit (p 1)) h13
    calc
      L.act (L.op (p 5) x) (L.crit x) = L.act (L.op (p 5) x) (L.act (p 5) (L.crit x)) := by rw [hfix5]
      _ = L.act (p 5) (L.act x (L.crit x)) := L.act_op (p 5) x (L.crit x)
      _ = L.act (p 5) (L.crit (p 1)) := by rw [hp1, L.crit_op]
      _ = L.act (L.op (p 4) x) (L.act (p 4) (L.crit x)) := by rw [hp5, hact40]
      _ = L.act (p 4) (L.act x (L.crit x)) := L.act_op (p 4) x (L.crit x)
      _ = L.act (p 4) (L.crit (p 1)) := by rw [hp1, L.crit_op]
      _ = L.act (L.op (p 3) x) (L.act (p 3) (L.crit (p 1))) := by rw [hp4, hfix3]
      _ = L.act (p 3) (L.act x (L.crit (p 1))) := L.act_op (p 3) x (L.crit (p 1))
      _ = L.act (p 3) (L.crit (p 3)) := by rw [← hc3_eq2]
  have h37 : L.lt (L.crit (p 3)) (L.crit (p 7)) := by
    rw [hc7_eq]
    exact L.act_crit_gt (p 3)
  exact ⟨h01, h13, h37, hc2, hc4, hc5, hc6⟩

private theorem arrives_constSeq_0137 {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    {r : Nat} (j : Fin r → A) (i : Fin r) :
    let p := leftPow L.op (j i)
    ArrivesAt L.op L.crit L.lt j (constSeq i 0) (L.crit (p 0)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 1) (L.crit (p 1)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 3) (L.crit (p 3)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 7) (L.crit (p 7)) := by
  intro p
  obtain ⟨h01, h13, h37, hc2, hc4, hc5, hc6⟩ := ruler_facts L (j i)
  have h03 : L.lt (L.crit (p 0)) (L.crit (p 3)) := L.lt_trans _ _ _ h01 h13
  have h07 : L.lt (L.crit (p 0)) (L.crit (p 7)) := L.lt_trans _ _ _ h03 h37
  have h17 : L.lt (L.crit (p 1)) (L.crit (p 7)) := L.lt_trans _ _ _ h13 h37
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [evalSeq_constSeq], fun u hu => False.elim (Nat.not_lt_zero u hu)⟩
  · refine ⟨by rw [evalSeq_constSeq], fun u hu => ?_⟩
    have hu' : u < 1 := by simpa [constSeq] using hu
    rw [prefixSeq_constSeq i hu', evalSeq_constSeq]
    cases u with
    | zero => exact h01
    | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ hu'))
  · refine ⟨by rw [evalSeq_constSeq], fun u hu => ?_⟩
    have hu' : u < 3 := by simpa [constSeq] using hu
    rw [prefixSeq_constSeq i hu', evalSeq_constSeq]
    match u, hu' with
    | 0, _ => exact h03
    | 1, _ => exact h13
    | 2, _ => rw [hc2]; exact h03
  · refine ⟨by rw [evalSeq_constSeq], fun u hu => ?_⟩
    have hu' : u < 7 := by simpa [constSeq] using hu
    rw [prefixSeq_constSeq i hu', evalSeq_constSeq]
    match u, hu' with
    | 0, _ => exact h07
    | 1, _ => exact h17
    | 2, _ => rw [hc2]; exact h07
    | 3, _ => exact h37
    | 4, _ => rw [hc4]; exact h07
    | 5, _ => rw [hc5]; exact h17
    | 6, _ => rw [hc6]; exact h07

private theorem part2_single_gen :
    ∀ (A : Type u) (O : Type v) (L : CritLDAlgebra A O) (j : Fin 1 → A),
      UniqueArrival L.op L.crit L.lt j ∧
      let p := leftPow L.op (j ⟨0, by decide⟩)
      L.lt (L.crit (p 0)) (L.crit (p 1)) ∧
      L.lt (L.crit (p 1)) (L.crit (p 3)) ∧
      L.lt (L.crit (p 3)) (L.crit (p 7)) ∧
      L.crit (p 2) = L.crit (p 0) ∧
      L.crit (p 4) = L.crit (p 0) ∧
      L.crit (p 5) = L.crit (p 1) ∧
      L.crit (p 6) = L.crit (p 0) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 0) (L.crit (p 0)) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 1) (L.crit (p 1)) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 3) (L.crit (p 3)) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 7) (L.crit (p 7)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 2) (L.crit (p 2)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 4) (L.crit (p 4)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 5) (L.crit (p 5)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 6) (L.crit (p 6)) := by
  intro A O L j
  let z : Fin 1 := ⟨0, by decide⟩
  obtain ⟨h01, h13, h37, hc2, hc4, hc5, hc6⟩ := ruler_facts L (j z)
  obtain ⟨ha0, ha1, ha3, ha7⟩ := arrives_constSeq_0137 L j z
  refine ⟨uniqueArrival_fin1 L j, h01, h13, h37, hc2, hc4, hc5, hc6,
    ha0, ha1, ha3, ha7, ?_, ?_, ?_, ?_⟩
  · intro h
    have hlt := h.2 0 (by simp [constSeq])
    rw [prefixSeq_constSeq z (by decide : 0 < 2), evalSeq_constSeq, hc2] at hlt
    exact L.lt_irrefl _ hlt
  · intro h
    have hlt := h.2 0 (by simp [constSeq])
    rw [prefixSeq_constSeq z (by decide : 0 < 4), evalSeq_constSeq, hc4] at hlt
    exact L.lt_irrefl _ hlt
  · intro h
    have hlt := h.2 1 (by simp [constSeq])
    rw [prefixSeq_constSeq z (by decide : 1 < 5), evalSeq_constSeq, hc5] at hlt
    exact L.lt_irrefl _ hlt
  · intro h
    have hlt := h.2 0 (by simp [constSeq])
    rw [prefixSeq_constSeq z (by decide : 0 < 6), evalSeq_constSeq, hc6] at hlt
    exact L.lt_irrefl _ hlt

/-! ### Section 3: Part 3 — Structural Obstructions to Unique Arrival -/

private theorem arrives_singleton {A : Type u} {O : Type v} {r : Nat}
    (op : A → A → A) (crit : A → O) (lt : O → O → Prop)
    (j : Fin r → A) (q : Fin r) :
    ArrivesAt op crit lt j (q, []) (crit (j q)) :=
  ⟨rfl, fun u hu => False.elim (Nat.not_lt_zero u hu)⟩

private theorem part3_obstructions :
    ∀ (A : Type u) (O : Type v) (L : CritLDAlgebra A O) (r : Nat) (j : Fin r → A),
      UniqueArrival L.op L.crit L.lt j →
      (∀ p q : Fin r, L.crit (j p) = L.crit (j q) → p = q) ∧
      (∀ (q : Fin r) (w : NonemptySeq r),
        ArrivesAt L.op L.crit L.lt j w (L.crit (j q)) → w = (q, [])) ∧
      (∀ p q : Fin r, L.lt (L.crit (j p)) (L.crit (j q)) →
        L.crit (leftPow L.op (j p) 1) ≠ L.crit (j q) ∧
        L.crit (leftPow L.op (j p) 3) ≠ L.crit (j q) ∧
        L.crit (leftPow L.op (j p) 7) ≠ L.crit (j q)) ∧
      (∀ (a : Fin r) (mid : List (Fin r)) (last : Fin r) (α : O),
        ArrivesAt L.op L.crit L.lt j (a, mid ++ [last]) α →
        L.le (L.crit (evalSeq L.op j (a, mid))) (L.crit (j last)) ∧
        L.lt (L.crit (j last)) α) := by
  intro A O L r j huniq
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Injectivity of generator critical points
    intro p q heq
    have hp : ArrivesAt L.op L.crit L.lt j (p, []) (L.crit (j q)) := by
      rw [← heq]
      exact arrives_singleton L.op L.crit L.lt j p
    have hq : ArrivesAt L.op L.crit L.lt j (q, []) (L.crit (j q)) :=
      arrives_singleton L.op L.crit L.lt j q
    have hseq : (p, ([] : List (Fin r))) = (q, []) := huniq _ _ _ hp hq
    exact congrArg Prod.fst hseq
  · -- Generator isolation
    intro q w hw
    exact huniq _ _ _ hw (arrives_singleton L.op L.crit L.lt j q)
  · -- Single-generator orbit avoidance
    intro p q _
    obtain ⟨_, ha1, ha3, ha7⟩ := arrives_constSeq_0137 L j p
    have hq := arrives_singleton L.op L.crit L.lt j q
    refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
    · have hseq : constSeq p 1 = (q, []) := huniq _ _ _ (heq ▸ ha1) hq
      have hlen := congrArg (fun s : NonemptySeq r => s.2.length) hseq
      simp [constSeq] at hlen
    · have hseq : constSeq p 3 = (q, []) := huniq _ _ _ (heq ▸ ha3) hq
      have hlen := congrArg (fun s : NonemptySeq r => s.2.length) hseq
      simp [constSeq] at hlen
    · have hseq : constSeq p 7 = (q, []) := huniq _ _ _ (heq ▸ ha7) hq
      have hlen := congrArg (fun s : NonemptySeq r => s.2.length) hseq
      simp [constSeq] at hlen
  · -- Final-step strict monotonicity
    intro a mid last α harr
    let u := evalSeq L.op j (a, mid)
    have heval : evalSeq L.op j (a, mid ++ [last]) = L.op u (j last) := by
      unfold evalSeq u
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    have hα : L.crit (L.op u (j last)) = α := by
      rw [← heval]
      exact harr.1
    have hpref_len : mid.length < (mid ++ [last]).length := by
      simp
    have hpref_eq : prefixSeq (a, mid ++ [last]) mid.length = (a, mid) := by
      unfold prefixSeq
      simp
    have hu_lt : L.lt (L.crit u) α := by
      have h := harr.2 mid.length hpref_len
      rw [hpref_eq] at h
      exact h
    constructor
    · cases L.lt_trichotomy (L.crit u) (L.crit (j last)) with
      | inl hlt => exact Or.inl hlt
      | inr hrest =>
        cases hrest with
        | inl heq => exact Or.inr heq
        | inr hgt =>
          exfalso
          have hdrop : L.crit (L.op u (j last)) = L.crit (j last) := crit_drop L hgt
          rw [hdrop] at hα
          rw [← hα] at hu_lt
          exact L.lt_irrefl _ (L.lt_trans _ _ _ hgt hu_lt)
    · have hle : L.le (L.crit (j last)) α := by
        rw [← hα]
        exact crit_op_ge L u (j last)
      cases hle with
      | inl hlt => exact hlt
      | inr heq =>
        exfalso
        have hsing : ArrivesAt L.op L.crit L.lt j (last, []) α := by
          rw [← heq]
          exact arrives_singleton L.op L.crit L.lt j last
        have hseq : (a, mid ++ [last]) = (last, []) := huniq α _ _ harr hsing
        have hlen := congrArg (fun s : NonemptySeq r => s.2.length) hseq
        simp at hlen

/-! ### Section 4: Part 4 — Explicit Laver Table A_2 Model and r = 2 Failure -/

private theorem part4_laver2 :
    (∀ x y z : Fin 4, laver2Op x (laver2Op y z) = laver2Op (laver2Op x y) (laver2Op x z)) ∧
    (∀ x : Fin 4, laver2Op ⟨3, by decide⟩ x = x ∧ laver2Op x ⟨3, by decide⟩ = ⟨3, by decide⟩) ∧
    (leftPow laver2Op ⟨0, by decide⟩ 0 = ⟨0, by decide⟩ ∧
     leftPow laver2Op ⟨0, by decide⟩ 1 = ⟨1, by decide⟩ ∧
     leftPow laver2Op ⟨0, by decide⟩ 2 = ⟨2, by decide⟩ ∧
     leftPow laver2Op ⟨0, by decide⟩ 3 = ⟨3, by decide⟩) ∧
    (∃ j : Fin 2 → Fin 4,
      laver2Crit (j ⟨0, by decide⟩) < laver2Crit (j ⟨1, by decide⟩) ∧
      ¬ UniqueArrival laver2Op laver2Crit (· < ·) j) := by
  refine ⟨by decide, by decide, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  let j : Fin 2 → Fin 4 := fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  refine ⟨j, by decide, fun huniq => ?_⟩
  let w₁ : NonemptySeq 2 := (⟨1, by decide⟩, [])
  let w₂ : NonemptySeq 2 := (⟨0, by decide⟩, [⟨0, by decide⟩])
  have h₁ : ArrivesAt laver2Op laver2Crit (· < ·) j w₁ 1 :=
    ⟨rfl, fun u hu => False.elim (Nat.not_lt_zero u hu)⟩
  have h₂ : ArrivesAt laver2Op laver2Crit (· < ·) j w₂ 1 := by
    refine ⟨rfl, fun u hu => ?_⟩
    have hu' : u < 1 := hu
    cases u with
    | zero => decide
    | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ hu'))
  have heq : w₁ = w₂ := huniq 1 w₁ w₂ h₁ h₂
  have hlen := congrArg (fun s : NonemptySeq 2 => s.2.length) heq
  cases hlen

/-! ### Main Theorem -/

private theorem main_proof :
    (∀ (A : Type u) (O : Type v) (L : CritLDAlgebra A O) (x y z : A),
      (∀ α : O, L.le α (L.act x α)) ∧
      (L.crit x = L.crit y → L.lt (L.crit y) (L.crit (L.op x y))) ∧
      (L.lt (L.crit y) (L.crit x) → L.crit (L.op x y) = L.crit y) ∧
      L.le (L.crit y) (L.crit (L.op x y)) ∧
      (L.lt (L.crit z) (L.crit x) → L.crit (L.op x (L.op y z)) = L.crit (L.op (L.op x y) z)) ∧
      (L.lt (L.crit x) (L.crit y) → L.crit (L.op (L.op y x) x) = L.act y (L.crit (L.op x x)))) ∧
    (∀ (A : Type u) (O : Type v) (L : CritLDAlgebra A O) (j : Fin 1 → A),
      UniqueArrival L.op L.crit L.lt j ∧
      let p := leftPow L.op (j ⟨0, by decide⟩)
      L.lt (L.crit (p 0)) (L.crit (p 1)) ∧
      L.lt (L.crit (p 1)) (L.crit (p 3)) ∧
      L.lt (L.crit (p 3)) (L.crit (p 7)) ∧
      L.crit (p 2) = L.crit (p 0) ∧
      L.crit (p 4) = L.crit (p 0) ∧
      L.crit (p 5) = L.crit (p 1) ∧
      L.crit (p 6) = L.crit (p 0) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 0) (L.crit (p 0)) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 1) (L.crit (p 1)) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 3) (L.crit (p 3)) ∧
      ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 7) (L.crit (p 7)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 2) (L.crit (p 2)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 4) (L.crit (p 4)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 5) (L.crit (p 5)) ∧
      ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 6) (L.crit (p 6))) ∧
    (∀ (A : Type u) (O : Type v) (L : CritLDAlgebra A O) (r : Nat) (j : Fin r → A),
      UniqueArrival L.op L.crit L.lt j →
      (∀ p q : Fin r, L.crit (j p) = L.crit (j q) → p = q) ∧
      (∀ (q : Fin r) (w : NonemptySeq r),
        ArrivesAt L.op L.crit L.lt j w (L.crit (j q)) → w = (q, [])) ∧
      (∀ p q : Fin r, L.lt (L.crit (j p)) (L.crit (j q)) →
        L.crit (leftPow L.op (j p) 1) ≠ L.crit (j q) ∧
        L.crit (leftPow L.op (j p) 3) ≠ L.crit (j q) ∧
        L.crit (leftPow L.op (j p) 7) ≠ L.crit (j q)) ∧
      (∀ (a : Fin r) (mid : List (Fin r)) (last : Fin r) (α : O),
        ArrivesAt L.op L.crit L.lt j (a, mid ++ [last]) α →
        L.le (L.crit (evalSeq L.op j (a, mid))) (L.crit (j last)) ∧
        L.lt (L.crit (j last)) α)) ∧
    ((∀ x y z : Fin 4, laver2Op x (laver2Op y z) = laver2Op (laver2Op x y) (laver2Op x z)) ∧
     (∀ x : Fin 4, laver2Op ⟨3, by decide⟩ x = x ∧ laver2Op x ⟨3, by decide⟩ = ⟨3, by decide⟩) ∧
     (leftPow laver2Op ⟨0, by decide⟩ 0 = ⟨0, by decide⟩ ∧
      leftPow laver2Op ⟨0, by decide⟩ 1 = ⟨1, by decide⟩ ∧
      leftPow laver2Op ⟨0, by decide⟩ 2 = ⟨2, by decide⟩ ∧
      leftPow laver2Op ⟨0, by decide⟩ 3 = ⟨3, by decide⟩) ∧
     (∃ j : Fin 2 → Fin 4,
       laver2Crit (j ⟨0, by decide⟩) < laver2Crit (j ⟨1, by decide⟩) ∧
       ¬ UniqueArrival laver2Op laver2Crit (· < ·) j)) :=
  ⟨part1_laws, part2_single_gen, part3_obstructions, part4_laver2⟩

end OMA.S_mo_320751

theorem OMA.solution : type_of% @OMA.S_mo_320751.main :=
  OMA.S_mo_320751.main_proof
