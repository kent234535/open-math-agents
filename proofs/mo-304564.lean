import OMAStatements.S_mo_304564

namespace OMA.P_mo_304564

open OMA.S_mo_304564

/-! ## 1. Precedence, Reversal, and Langlands Sorting -/

private theorem precedes_irrefl (Δ : Segment) : ¬ Precedes Δ Δ := by
  intro h
  have := h.1
  omega

private theorem precedes_asymm (Δ₁ Δ₂ : Segment) (h : Precedes Δ₁ Δ₂) : ¬ Precedes Δ₂ Δ₁ := by
  intro h2
  have := h.1
  have := h2.1
  omega

private theorem isZelevinskyOrdered_append : ∀ (L₁ L₂ : List Segment),
    IsZelevinskyOrdered (L₁ ++ L₂) ↔
      IsZelevinskyOrdered L₁ ∧ IsZelevinskyOrdered L₂ ∧
        ∀ x ∈ L₁, ∀ y ∈ L₂, ¬ Precedes y x
  | [], L₂ => by
    constructor
    · intro h; exact ⟨trivial, h, fun _ hx => False.elim (List.not_mem_nil hx)⟩
    · rintro ⟨_, h2, _⟩; exact h2
  | a :: L₁, L₂ => by
    constructor
    · rintro ⟨ha, htail⟩
      obtain ⟨h1, h2, hcross⟩ := (isZelevinskyOrdered_append L₁ L₂).1 htail
      refine ⟨⟨fun y hy => ha y (List.mem_append_left L₂ hy), h1⟩, h2, ?_⟩
      intro x hx y hy
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ha y (List.mem_append_right L₁ hy)
      · exact hcross x hx' y hy
    · rintro ⟨⟨ha1, h1⟩, h2, hcross⟩
      refine ⟨?_, (isZelevinskyOrdered_append L₁ L₂).2 ⟨h1, h2, fun x hx y hy =>
        hcross x (List.mem_cons_of_mem a hx) y hy⟩⟩
      intro y hy
      rcases List.mem_append.1 hy with hy1 | hy2
      · exact ha1 y hy1
      · exact hcross a (List.mem_cons_self ..) y hy2

private theorem isLanglandsOrdered_iff_reverse : ∀ L : List Segment,
    IsLanglandsOrdered L ↔ IsZelevinskyOrdered L.reverse
  | [] => ⟨fun _ => trivial, fun _ => trivial⟩
  | a :: L => by
    rw [List.reverse_cons, isZelevinskyOrdered_append]
    constructor
    · rintro ⟨ha, hL⟩
      refine ⟨(isLanglandsOrdered_iff_reverse L).1 hL, ⟨fun _ h => False.elim (List.not_mem_nil h), trivial⟩, ?_⟩
      intro x hx y hy
      have hy' : y = a := List.mem_singleton.1 hy
      subst hy'
      exact ha x (List.mem_reverse.1 hx)
    · rintro ⟨hrev, _, hcross⟩
      refine ⟨?_, (isLanglandsOrdered_iff_reverse L).2 hrev⟩
      intro x hx
      exact hcross x (List.mem_reverse.2 hx) a (List.mem_singleton.2 rfl)

private theorem not_precedes_of_segGe {Δ₁ Δ₂ : Segment} (h : segGe Δ₁ Δ₂ = true) :
    ¬ Precedes Δ₁ Δ₂ := by
  intro hp
  have hge : Δ₂.stop < Δ₁.stop ∨ (Δ₁.stop = Δ₂.stop ∧ Δ₂.start ≤ Δ₁.start) :=
    of_decide_eq_true h
  have := hp.2.2
  omega

private theorem segGe_of_not_segGe {Δ₁ Δ₂ : Segment} (h : segGe Δ₁ Δ₂ = false) :
    segGe Δ₂ Δ₁ = true := by
  have hnot : ¬ (Δ₂.stop < Δ₁.stop ∨ (Δ₁.stop = Δ₂.stop ∧ Δ₂.start ≤ Δ₁.start)) :=
    of_decide_eq_false h
  apply decide_eq_true
  omega

private theorem mem_insertSeg {Δ x : Segment} : ∀ L : List Segment,
    x ∈ insertSeg Δ L ↔ x = Δ ∨ x ∈ L
  | [] => by simp only [insertSeg, List.mem_singleton, List.not_mem_nil, or_false]
  | hd :: tl => by
    unfold insertSeg
    cases h : segGe Δ hd
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [mem_insertSeg tl]
      constructor
      · rintro (rfl | rfl | htl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr htl)
      · rintro (rfl | rfl | htl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr htl)
    · simp only [↓reduceIte, List.mem_cons]

/-- Stronger invariant: `L` is sorted in descending `(stop, start)` order (`segGe`). -/
private def IsSegSorted : List Segment → Prop
  | [] => True
  | hd :: tl => (∀ y ∈ tl, segGe hd y = true) ∧ IsSegSorted tl

private theorem segGe_trans {a b c : Segment} (h1 : segGe a b = true) (h2 : segGe b c = true) :
    segGe a c = true := by
  have h1' : b.stop < a.stop ∨ (a.stop = b.stop ∧ b.start ≤ a.start) := of_decide_eq_true h1
  have h2' : c.stop < b.stop ∨ (b.stop = c.stop ∧ c.start ≤ b.start) := of_decide_eq_true h2
  apply decide_eq_true
  omega

private theorem isSegSorted_insertSeg (Δ : Segment) : ∀ L : List Segment,
    IsSegSorted L → IsSegSorted (insertSeg Δ L)
  | [], _ => ⟨fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  | hd :: tl, ⟨hhd, htl⟩ => by
    unfold insertSeg
    cases h : segGe Δ hd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hge : segGe hd Δ = true := segGe_of_not_segGe h
      refine ⟨?_, isSegSorted_insertSeg Δ tl htl⟩
      intro y hy
      rcases (mem_insertSeg tl).1 hy with rfl | hytl
      · exact hge
      · exact hhd y hytl
    · simp only [↓reduceIte]
      refine ⟨?_, hhd, htl⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hytl
      · exact h
      · exact segGe_trans h (hhd y hytl)

private theorem isSegSorted_sortLanglands : ∀ m : List Segment, IsSegSorted (sortLanglands m)
  | [] => trivial
  | hd :: tl => isSegSorted_insertSeg hd (sortLanglands tl) (isSegSorted_sortLanglands tl)

private theorem isLanglandsOrdered_of_isSegSorted : ∀ L : List Segment,
    IsSegSorted L → IsLanglandsOrdered L
  | [], _ => trivial
  | _ :: tl, ⟨hhd, htl⟩ =>
    ⟨fun y hy => not_precedes_of_segGe (hhd y hy), isLanglandsOrdered_of_isSegSorted tl htl⟩

private theorem msegContent_insertSeg (Δ : Segment) (x : Int) : ∀ L : List Segment,
    msegContent (insertSeg Δ L) x = segCount Δ x + msegContent L x
  | [] => rfl
  | hd :: tl => by
    unfold insertSeg
    cases h : segGe Δ hd
    · simp only [Bool.false_eq_true, ↓reduceIte, msegContent]
      rw [msegContent_insertSeg Δ x tl]
      omega
    · simp only [↓reduceIte, msegContent]

private theorem msegContent_sortLanglands (x : Int) : ∀ m : List Segment,
    msegContent (sortLanglands m) x = msegContent m x
  | [] => rfl
  | hd :: tl => by
    unfold sortLanglands
    rw [msegContent_insertSeg, msegContent_sortLanglands x tl]
    rfl

/-! ## 2. Moeglin–Waldspurger Support & Weight Conservation -/

private theorem maxStopAux_mem (acc : Int) : ∀ m : List Segment,
    maxStopAux acc m = acc ∨ ∃ Δ ∈ m, Δ.stop = maxStopAux acc m
  | [] => Or.inl rfl
  | Δ :: rest => by
    unfold maxStopAux
    rcases maxStopAux_mem (if acc < Δ.stop then Δ.stop else acc) rest with h1 | ⟨Δ', hmem, hstop⟩
    · by_cases hlt : acc < Δ.stop
      · rw [if_pos hlt] at h1 ⊢
        exact Or.inr ⟨Δ, List.mem_cons_self .., h1.symm⟩
      · rw [if_neg hlt] at h1 ⊢
        exact Or.inl h1
    · exact Or.inr ⟨Δ', List.mem_cons_of_mem Δ hmem, hstop⟩

private theorem maxStop_mem (m : List Segment) (h : m ≠ []) :
    ∃ Δ ∈ m, Δ.stop = maxStop m h := by
  cases m with
  | nil => exact False.elim (h rfl)
  | cons Δ rest =>
    dsimp only [maxStop]
    rcases maxStopAux_mem Δ.stop rest with h1 | ⟨Δ', hmem, hstop⟩
    · exact ⟨Δ, List.mem_cons_self .., h1.symm⟩
    · exact ⟨Δ', List.mem_cons_of_mem Δ hmem, hstop⟩

private theorem pickMaxStart_spec (e : Int) (bound : Option Int) :
    ∀ (m : List Segment) (Δ : Segment) (rest : List Segment),
      pickMaxStart e bound m = some (Δ, rest) →
      Δ.stop = e ∧
      (∀ x : Int, msegContent m x = segCount Δ x + msegContent rest x) ∧
      msegWeight m = segLen Δ + msegWeight rest
  | [], _, _, h => by cases h
  | hd :: tl, Δ, rest, h => by
    unfold pickMaxStart at h
    cases hp : pickMaxStart e bound tl with
    | none =>
      rw [hp] at h
      cases hel : isEligible e bound hd
      · rw [hel] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
      · rw [hel] at h; simp only [↓reduceIte] at h
        injection h with hpair
        injection hpair with h1 h2
        subst h1; subst h2
        have hstop : hd.stop = e := by
          unfold isEligible at hel
          rw [Bool.and_eq_true] at hel
          exact of_decide_eq_true hel.1
        exact ⟨hstop, fun _ => rfl, rfl⟩
    | some bestPair =>
      rcases bestPair with ⟨best, restRem⟩
      rw [hp] at h
      obtain ⟨hb_stop, hb_cnt, hb_wt⟩ := pickMaxStart_spec e bound tl best restRem hp
      cases hel : isEligible e bound hd
      · rw [hel] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        injection h with hpair
        injection hpair with h1 h2
        subst h1; subst h2
        refine ⟨hb_stop, fun x => ?_, ?_⟩
        · change segCount hd x + msegContent tl x = segCount best x + (segCount hd x + msegContent restRem x)
          rw [hb_cnt x]; omega
        · change segLen hd + msegWeight tl = segLen best + (segLen hd + msegWeight restRem)
          rw [hb_wt]; omega
      · rw [hel] at h; simp only [↓reduceIte] at h
        by_cases hlt : best.start < hd.start
        · simp only [hlt, ↓reduceIte] at h
          injection h with hpair
          injection hpair with h1 h2
          subst h1; subst h2
          have hstop : hd.stop = e := by
            unfold isEligible at hel
            rw [Bool.and_eq_true] at hel
            exact of_decide_eq_true hel.1
          exact ⟨hstop, fun _ => rfl, rfl⟩
        · simp only [hlt, ↓reduceIte] at h
          injection h with hpair
          injection hpair with h1 h2
          subst h1; subst h2
          refine ⟨hb_stop, fun x => ?_, ?_⟩
          · change segCount hd x + msegContent tl x = segCount best x + (segCount hd x + msegContent restRem x)
            rw [hb_cnt x]; omega
          · change segLen hd + msegWeight tl = segLen best + (segLen hd + msegWeight restRem)
            rw [hb_wt]; omega

private theorem pickMaxStart_ne_none_of_mem (e : Int) (bound : Option Int) :
    ∀ m : List Segment, (∃ Δ ∈ m, isEligible e bound Δ = true) →
      pickMaxStart e bound m ≠ none
  | [], ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)
  | hd :: tl, ⟨Δ, hmem, hel⟩ => by
    unfold pickMaxStart
    cases hp : pickMaxStart e bound tl with
    | none =>
      rcases List.mem_cons.1 hmem with rfl | htl
      · simp only [hel, ↓reduceIte]; exact fun h => by cases h
      · exact False.elim (pickMaxStart_ne_none_of_mem e bound tl ⟨Δ, htl, hel⟩ hp)
    | some bestPair =>
      rcases bestPair with ⟨best, restRem⟩
      cases isEligible e bound hd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact fun h => by cases h
      · simp only [↓reduceIte]
        by_cases hlt : best.start < hd.start
        · simp only [hlt, ↓reduceIte]; exact fun h => by cases h
        · simp only [hlt, ↓reduceIte]; exact fun h => by cases h

private theorem truncateRight_spec (Δ : Segment) (rest : List Segment) :
    (∀ x : Int, segCount Δ x + msegContent rest x =
      (if x = Δ.stop then 1 else 0) + msegContent (truncateRight Δ rest) x) ∧
    msegWeight (truncateRight Δ rest) + 1 = segLen Δ + msegWeight rest := by
  unfold truncateRight
  by_cases hlt : Δ.start < Δ.stop
  · simp only [hlt, ↓reduceDIte]
    constructor
    · intro x
      change segCount Δ x + msegContent rest x =
        (if x = Δ.stop then 1 else 0) + (segCount ⟨Δ.start, Δ.stop - 1, _⟩ x + msegContent rest x)
      unfold segCount
      dsimp only
      by_cases hx : x = Δ.stop
      · subst hx
        have h1 : Δ.start ≤ Δ.stop ∧ Δ.stop ≤ Δ.stop := ⟨Δ.le, Int.le_refl _⟩
        have h2 : ¬ (Δ.start ≤ Δ.stop ∧ Δ.stop ≤ Δ.stop - 1) := by omega
        rw [if_pos rfl, if_pos h1, if_neg h2]
        omega
      · have hiff : (Δ.start ≤ x ∧ x ≤ Δ.stop) ↔ (Δ.start ≤ x ∧ x ≤ Δ.stop - 1) := by omega
        by_cases h1 : Δ.start ≤ x ∧ x ≤ Δ.stop
        · have h2 : Δ.start ≤ x ∧ x ≤ Δ.stop - 1 := hiff.1 h1
          rw [if_neg hx, if_pos h1, if_pos h2]
          omega
        · have h2 : ¬ (Δ.start ≤ x ∧ x ≤ Δ.stop - 1) := fun h => h1 (hiff.2 h)
          rw [if_neg hx, if_neg h1, if_neg h2]
          omega
    · change (segLen ⟨Δ.start, Δ.stop - 1, _⟩ + msegWeight rest) + 1 = segLen Δ + msegWeight rest
      unfold segLen
      dsimp only
      omega
  · simp only [hlt, ↓reduceDIte]
    have heq : Δ.start = Δ.stop := by have := Δ.le; omega
    constructor
    · intro x
      unfold segCount
      by_cases hx : x = Δ.stop
      · subst hx
        have h1 : Δ.start ≤ Δ.stop ∧ Δ.stop ≤ Δ.stop := ⟨Δ.le, Int.le_refl _⟩
        rw [if_pos rfl, if_pos h1]
      · have h1 : ¬ (Δ.start ≤ x ∧ x ≤ Δ.stop) := by omega
        rw [if_neg hx, if_neg h1]
    · unfold segLen
      omega

private theorem segment_ext {s₁ s₂ : Segment} (h1 : s₁.start = s₂.start) (h2 : s₁.stop = s₂.stop) :
    s₁ = s₂ := by
  cases s₁; cases s₂; dsimp only at h1 h2; subst h1; subst h2; rfl

private theorem mwChain_step_indicator (e x : Int) (k : Nat) :
    (if x = e then 1 else 0) + (if e - 1 - (k : Int) < x ∧ x ≤ e - 1 then 1 else 0) =
    if e - ((k + 1 : Nat) : Int) < x ∧ x ≤ e then 1 else 0 := by
  by_cases hxe : x = e
  · subst hxe
    have h1 : ¬ (x - 1 - (k : Int) < x ∧ x ≤ x - 1) := by omega
    have h2 : x - ((k + 1 : Nat) : Int) < x ∧ x ≤ x := by omega
    rw [if_pos rfl, if_neg h1, if_pos h2]
  · have hiff : (e - 1 - (k : Int) < x ∧ x ≤ e - 1) ↔ (e - ((k + 1 : Nat) : Int) < x ∧ x ≤ e) := by omega
    by_cases h1 : e - 1 - (k : Int) < x ∧ x ≤ e - 1
    · rw [if_neg hxe, if_pos h1, if_pos (hiff.1 h1)]
    · have h2 : ¬ (e - ((k + 1 : Nat) : Int) < x ∧ x ≤ e) := fun h => h1 (hiff.2 h)
      rw [if_neg hxe, if_neg h1, if_neg h2]

private theorem mwChainAux_spec : ∀ (fuel : Nat) (e : Int) (bound : Option Int) (m : List Segment),
    let res := mwChainAux fuel e bound m
    msegWeight m = res.1 + msegWeight res.2 ∧
    ∀ x : Int, msegContent m x =
      (if e - (res.1 : Int) < x ∧ x ≤ e then 1 else 0) + msegContent res.2 x
  | 0, e, _, m => by
    refine ⟨(Nat.zero_add _).symm, fun x => ?_⟩
    have hnot : ¬ (e - ((0 : Nat) : Int) < x ∧ x ≤ e) := by omega
    simp only [mwChainAux, hnot, ↓reduceIte, Nat.zero_add]
  | fuel + 1, e, bound, m => by
    unfold mwChainAux
    cases hp : pickMaxStart e bound m with
    | none =>
      refine ⟨(Nat.zero_add _).symm, fun x => ?_⟩
      have hnot : ¬ (e - ((0 : Nat) : Int) < x ∧ x ≤ e) := by omega
      dsimp only
      rw [if_neg hnot, Nat.zero_add]
    | some pair =>
      rcases pair with ⟨Δ, rest⟩
      obtain ⟨hstop, hcnt, hwt⟩ := pickMaxStart_spec e bound m Δ rest hp
      obtain ⟨ht_cnt, ht_wt⟩ := truncateRight_spec Δ rest
      obtain ⟨hih_wt, hih_cnt⟩ := mwChainAux_spec fuel (e - 1) (some Δ.start) (truncateRight Δ rest)
      constructor
      · dsimp only
        omega
      · intro x
        dsimp only
        rw [hcnt x, ht_cnt x, hstop, hih_cnt x]
        have hstep := mwChain_step_indicator e x (mwChainAux fuel (e - 1) (some Δ.start) (truncateRight Δ rest)).1
        omega

private theorem msegWeight_pos_of_ne_nil (m : List Segment) (h : m ≠ []) :
    1 ≤ msegWeight m := by
  cases m with
  | nil => exact False.elim (h rfl)
  | cons Δ _ =>
    change 1 ≤ ((Δ.stop - Δ.start).toNat + 1) + _
    omega

private theorem mwDualAux_spec : ∀ (fuel : Nat) (m : List Segment),
    msegWeight m ≤ fuel →
    (∀ x : Int, msegContent (mwDualAux fuel m) x = msegContent m x) ∧
    msegWeight (mwDualAux fuel m) = msegWeight m
  | 0, m, hle => by
    have hm : m = [] := by
      cases m with
      | nil => rfl
      | cons Δ rest =>
        have hpos := msegWeight_pos_of_ne_nil (Δ :: rest) (fun h => by cases h)
        omega
    subst hm
    exact ⟨fun _ => rfl, rfl⟩
  | fuel + 1, m, hle => by
    unfold mwDualAux
    by_cases hm : m = []
    · subst hm
      rw [dif_pos rfl]
      exact ⟨fun _ => rfl, rfl⟩
    · simp only [hm, ↓reduceDIte]
      let e := maxStop m hm
      have hpos : 1 ≤ msegWeight m := msegWeight_pos_of_ne_nil m hm
      obtain ⟨Δ0, hΔ0_mem, hΔ0_stop⟩ := maxStop_mem m hm
      have hel0 : isEligible e none Δ0 = true := by
        unfold isEligible
        dsimp only [e]
        rw [hΔ0_stop]
        simp only [decide_true, Bool.and_self]
      have hne_none : pickMaxStart e none m ≠ none :=
        pickMaxStart_ne_none_of_mem e none m ⟨Δ0, hΔ0_mem, hel0⟩
      obtain ⟨hchain_wt, hchain_cnt⟩ := mwChainAux_spec (msegWeight m) e none m
      have hchain_pos : 1 ≤ (mwChainAux (msegWeight m) e none m).1 := by
        cases hw : msegWeight m with
        | zero => omega
        | succ w =>
          unfold mwChainAux
          cases hp : pickMaxStart e none m with
          | none => exact False.elim (hne_none hp)
          | some _ => dsimp only; omega
      cases hk : (mwChainAux (msegWeight m) e none m).1 with
      | zero => omega
      | succ k =>
        rw [hk] at hchain_wt hchain_cnt
        dsimp only
        have hrem_le : msegWeight (mwChainAux (msegWeight m) e none m).2 ≤ fuel := by omega
        obtain ⟨hih_cnt, hih_wt⟩ := mwDualAux_spec fuel (mwChainAux (msegWeight m) e none m).2 hrem_le
        constructor
        · intro x
          change segCount ⟨e - (k : Int), e, _⟩ x +
            msegContent (mwDualAux fuel (mwChainAux (msegWeight m) e none m).2) x = msegContent m x
          rw [hih_cnt x, hchain_cnt x]
          have hseg : segCount ⟨e - (k : Int), e, by omega⟩ x =
              if e - ((k + 1 : Nat) : Int) < x ∧ x ≤ e then 1 else 0 := by
            unfold segCount
            dsimp only
            have hiff : (e - (k : Int) ≤ x ∧ x ≤ e) ↔ (e - ((k + 1 : Nat) : Int) < x ∧ x ≤ e) := by
              omega
            by_cases h1 : e - (k : Int) ≤ x ∧ x ≤ e
            · rw [if_pos h1, if_pos (hiff.1 h1)]
            · have h2 : ¬ (e - ((k + 1 : Nat) : Int) < x ∧ x ≤ e) := fun h => h1 (hiff.2 h)
              rw [if_neg h1, if_neg h2]
          rw [hseg]
        · change segLen ⟨e - (k : Int), e, _⟩ +
            msegWeight (mwDualAux fuel (mwChainAux (msegWeight m) e none m).2) = msegWeight m
          rw [hih_wt]
          unfold segLen
          dsimp only
          omega

private theorem mwDual_conserves (m : List Segment) :
    (∀ x : Int, msegContent (mwDual m) x = msegContent m x) ∧
    msegWeight (mwDual m) = msegWeight m :=
  mwDualAux_spec (msegWeight m) m (Nat.le_refl _)

/-! ## 3. General Steinberg ↔ Trivial Involution for Every Segment `[a, b]` -/

private theorem mwDualAux_single : ∀ (d : Nat) (fuel : Nat) (Δ : Segment),
    (Δ.stop - Δ.start).toNat = d →
    d + 1 ≤ fuel →
    mwDualAux fuel [Δ] = singletonChainAux Δ.stop d
  | 0, fuel, Δ, hd, hfuel => by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have heq : Δ.start = Δ.stop := by have := Δ.le; omega
      unfold mwDualAux
      have hne : ([Δ] : List Segment) ≠ [] := fun h => by cases h
      simp only [hne, ↓reduceDIte]
      have hmax : maxStop [Δ] hne = Δ.stop := rfl
      have hwt : msegWeight [Δ] = 1 := by
        change ((Δ.stop - Δ.start).toNat + 1) + 0 = 1; omega
      have hchain : mwChainAux (msegWeight [Δ]) (maxStop [Δ] hne) none [Δ] = (1, []) := by
        rw [hwt, hmax]
        unfold mwChainAux pickMaxStart
        dsimp only [pickMaxStart]
        unfold isEligible
        simp only [decide_true, Bool.and_self, ↓reduceIte]
        have htr : truncateRight Δ [] = [] := by
          unfold truncateRight
          have hnot : ¬ Δ.start < Δ.stop := by omega
          simp only [hnot, ↓reduceDIte]
        rw [htr]
        rfl
      rw [hchain]
      dsimp only
      have hnil : mwDualAux fuel' [] = [] := by
        cases fuel' with
        | zero => rfl
        | succ _ => rfl
      rw [hnil]
      have hseg : (⟨Δ.stop - (0 : Int), Δ.stop, by omega⟩ : Segment) = ⟨Δ.stop, Δ.stop, Int.le_refl _⟩ := by
        cases Δ; dsimp only; congr 1; omega
      exact congrArg (fun s => [s]) hseg
  | d + 1, fuel, Δ, hd, hfuel => by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hlt : Δ.start < Δ.stop := by have := Δ.le; omega
      let Δ' : Segment := ⟨Δ.start, Δ.stop - 1, by omega⟩
      unfold mwDualAux
      have hne : ([Δ] : List Segment) ≠ [] := fun h => by cases h
      simp only [hne, ↓reduceDIte]
      have hmax : maxStop [Δ] hne = Δ.stop := rfl
      have hwt : msegWeight [Δ] = d + 2 := by
        change ((Δ.stop - Δ.start).toNat + 1) + 0 = d + 2; omega
      have hchain : mwChainAux (msegWeight [Δ]) (maxStop [Δ] hne) none [Δ] = (1, [Δ']) := by
        rw [hwt, hmax]
        unfold mwChainAux pickMaxStart
        dsimp only [pickMaxStart]
        unfold isEligible
        simp only [decide_true, Bool.and_self, ↓reduceIte]
        have htr : truncateRight Δ [] = [Δ'] := by
          unfold truncateRight
          simp only [hlt, ↓reduceDIte]
          rfl
        rw [htr]
        unfold mwChainAux pickMaxStart
        dsimp only [pickMaxStart]
        unfold isEligible
        have hnot : ¬ Δ'.start < Δ.start := by dsimp only [Δ']; omega
        simp only [hnot, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [hchain]
      dsimp only
      have hd' : (Δ'.stop - Δ'.start).toNat = d := by dsimp only [Δ']; omega
      rw [mwDualAux_single d fuel' Δ' hd' (by omega)]
      dsimp only [singletonChainAux, Δ']
      congr 1
      exact segment_ext (by dsimp only [maxStop, maxStopAux]; omega) (by dsimp only [maxStop, maxStopAux])

private theorem msegWeight_singletonChainAux (b : Int) : ∀ d : Nat,
    msegWeight (singletonChainAux b d) = d + 1
  | 0 => by
    change ((b - b).toNat + 1) + 0 = 1
    omega
  | d + 1 => by
    unfold singletonChainAux
    change segLen ⟨b, b, Int.le_refl b⟩ + msegWeight (singletonChainAux (b - 1) d) = d + 2
    rw [msegWeight_singletonChainAux (b - 1) d]
    unfold segLen
    dsimp only
    omega

private theorem maxStopAux_singletonChainAux (acc : Int) : ∀ (d : Nat) (b : Int),
    b ≤ acc → maxStopAux acc (singletonChainAux b d) = acc
  | 0, b, hle => by
    unfold singletonChainAux maxStopAux
    have hnot : ¬ acc < b := by omega
    simp only [hnot, ↓reduceIte]
    rfl
  | d + 1, b, hle => by
    unfold singletonChainAux maxStopAux
    have hnot : ¬ acc < b := by omega
    simp only [hnot, ↓reduceIte]
    exact maxStopAux_singletonChainAux acc d (b - 1) (by omega)

private theorem pickMaxStart_singletonChainAux_none (e : Int) (bound : Option Int) :
    ∀ (d : Nat) (b : Int), b < e → pickMaxStart e bound (singletonChainAux b d) = none
  | 0, b, hlt => by
    unfold singletonChainAux pickMaxStart
    dsimp only [pickMaxStart]
    unfold isEligible
    have hne : b ≠ e := by omega
    simp only [hne, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | d + 1, b, hlt => by
    unfold singletonChainAux pickMaxStart
    rw [pickMaxStart_singletonChainAux_none e bound d (b - 1) (by omega)]
    unfold isEligible
    have hne : b ≠ e := by omega
    simp only [hne, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem mwChainAux_singletonChainAux : ∀ (d : Nat) (fuel : Nat) (b : Int) (bound : Option Int),
    d + 1 ≤ fuel →
    (∀ aPrev, bound = some aPrev → b < aPrev) →
    mwChainAux fuel b bound (singletonChainAux b d) = (d + 1, [])
  | 0, fuel, b, bound, hfuel, hbound => by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold singletonChainAux mwChainAux pickMaxStart
      dsimp only [pickMaxStart]
      have hel : isEligible b bound ⟨b, b, Int.le_refl b⟩ = true := by
        unfold isEligible
        cases bound with
        | none => simp only [decide_true, Bool.and_self]
        | some aPrev =>
          have hlt := hbound aPrev rfl
          simp only [hlt, decide_true, Bool.and_self]
      simp only [hel, ↓reduceIte]
      have htr : truncateRight ⟨b, b, Int.le_refl b⟩ [] = [] := by
        unfold truncateRight
        have hnot : ¬ b < b := by omega
        simp only [hnot, ↓reduceDIte]
      rw [htr]
      cases fuel' with
      | zero => rfl
      | succ _ => rfl
  | d + 1, fuel, b, bound, hfuel, hbound => by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold singletonChainAux mwChainAux pickMaxStart
      rw [pickMaxStart_singletonChainAux_none b bound d (b - 1) (by omega)]
      have hel : isEligible b bound ⟨b, b, Int.le_refl b⟩ = true := by
        unfold isEligible
        cases bound with
        | none => simp only [decide_true, Bool.and_self]
        | some aPrev =>
          have hlt := hbound aPrev rfl
          simp only [hlt, decide_true, Bool.and_self]
      simp only [hel, ↓reduceIte]
      have htr : truncateRight ⟨b, b, Int.le_refl b⟩ (singletonChainAux (b - 1) d) =
          singletonChainAux (b - 1) d := by
        unfold truncateRight
        have hnot : ¬ b < b := by omega
        simp only [hnot, ↓reduceDIte]
      rw [htr, mwChainAux_singletonChainAux d fuel' (b - 1) (some b) (by omega)
        (fun aPrev h => by injection h with h'; omega)]

private theorem mwDual_singletonChainAux (b : Int) (d : Nat) :
    mwDual (singletonChainAux b d) = [⟨b - (d : Int), b, by omega⟩] := by
  unfold mwDual
  have hwt : msegWeight (singletonChainAux b d) = d + 1 := msegWeight_singletonChainAux b d
  rw [hwt]
  unfold mwDualAux
  have hne : singletonChainAux b d ≠ [] := by
    cases d with
    | zero => exact fun h => by cases h
    | succ _ => exact fun h => by cases h
  simp only [hne, ↓reduceDIte]
  have hmax : maxStop (singletonChainAux b d) hne = b := by
    cases d with
    | zero => rfl
    | succ d' =>
      dsimp only [singletonChainAux, maxStop]
      exact maxStopAux_singletonChainAux b d' (b - 1) (by omega)
  have hchain : mwChainAux (msegWeight (singletonChainAux b d)) (maxStop (singletonChainAux b d) hne)
      none (singletonChainAux b d) = (d + 1, []) := by
    rw [hwt, hmax]
    exact mwChainAux_singletonChainAux d (d + 1) b none (Nat.le_refl _) (fun _ h => by cases h)
  have hfst : (mwChainAux (msegWeight (singletonChainAux b d)) (maxStop (singletonChainAux b d) hne)
      none (singletonChainAux b d)).1 = d + 1 := congrArg Prod.fst hchain
  have hsnd : (mwChainAux (msegWeight (singletonChainAux b d)) (maxStop (singletonChainAux b d) hne)
      none (singletonChainAux b d)).2 = [] := congrArg Prod.snd hchain
  rw [hsnd]
  split
  · rename_i h0; rw [h0] at hfst; cases hfst
  · rename_i k hk
    rw [hk] at hfst
    have hkd : k = d := Nat.succ.inj hfst
    subst hkd
    have hnil : mwDualAux k [] = [] := by cases k <;> rfl
    rw [hnil]
    refine congrArg (fun s => [s]) (segment_ext ?_ ?_)
    · exact congrArg (· - (k : Int)) hmax
    · exact hmax

private theorem steinberg_trivial_involution (Δ : Segment) :
    mwDual [Δ] = singletonChain Δ.start Δ.stop Δ.le ∧
    mwDual (singletonChain Δ.start Δ.stop Δ.le) = [Δ] ∧
    mwDual (mwDual [Δ]) = [Δ] := by
  have h1 : mwDual [Δ] = singletonChain Δ.start Δ.stop Δ.le := by
    unfold mwDual singletonChain
    have hwt : msegWeight [Δ] = (Δ.stop - Δ.start).toNat + 1 := by
      change ((Δ.stop - Δ.start).toNat + 1) + 0 = _; omega
    exact mwDualAux_single (Δ.stop - Δ.start).toNat (msegWeight [Δ]) Δ rfl (by omega)
  have h2 : mwDual (singletonChain Δ.start Δ.stop Δ.le) = [Δ] := by
    unfold singletonChain
    rw [mwDual_singletonChainAux]
    have hseg : (⟨Δ.stop - ((Δ.stop - Δ.start).toNat : Int), Δ.stop, by omega⟩ : Segment) = Δ := by
      cases Δ with
      | mk a b h =>
        dsimp only
        congr 1
        omega
    rw [hseg]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]

/-! ## 4. Concrete `GL_2(F)` Prompt Witness & `GL_4(F)` Ladder Witness -/

private theorem concrete_witnesses :
    (let s00 : Segment := ⟨0, 0, by omega⟩
     let s11 : Segment := ⟨1, 1, by omega⟩
     let s22 : Segment := ⟨2, 2, by omega⟩
     let s01 : Segment := ⟨0, 1, by omega⟩
     let s12 : Segment := ⟨1, 2, by omega⟩
     mwDual [s01] = [s11, s00] ∧
     mwDual [s00, s11] = [s01] ∧
     Precedes s00 s11 ∧
     IsLanglandsOrdered [s11, s00] ∧
     IsZelevinskyOrdered [s00, s11] ∧
     mwDual [s00, s22] = [s22, s00] ∧
     mwDual [s01, s12] = [s12, s01] ∧
     mwDual (mwDual [s01, s12]) = [s12, s01]) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  · refine ⟨?_, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
    intro x hx
    have hx' : x = ⟨0, 0, by omega⟩ := List.mem_singleton.1 hx
    subst hx'
    intro hp
    have := hp.1
    dsimp only at this
    omega
  · refine ⟨?_, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
    intro x hx
    have hx' : x = ⟨1, 1, by omega⟩ := List.mem_singleton.1 hx
    subst hx'
    intro hp
    have := hp.1
    dsimp only at this
    omega

end OMA.P_mo_304564

theorem OMA.solution : type_of% @OMA.S_mo_304564.main :=
  ⟨⟨OMA.P_mo_304564.precedes_irrefl,
    OMA.P_mo_304564.precedes_asymm,
    OMA.P_mo_304564.isLanglandsOrdered_iff_reverse,
    fun m => ⟨OMA.P_mo_304564.isLanglandsOrdered_of_isSegSorted _
        (OMA.P_mo_304564.isSegSorted_sortLanglands m),
      fun x => OMA.P_mo_304564.msegContent_sortLanglands x m⟩⟩,
   OMA.P_mo_304564.mwDual_conserves,
   OMA.P_mo_304564.steinberg_trivial_involution,
   OMA.P_mo_304564.concrete_witnesses⟩
