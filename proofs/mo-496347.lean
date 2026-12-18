import OMAStatements.S_mo_496347

open OMA.S_mo_496347

/-!
Constructive, zero-`Classical.choice` proof of `OMA.S_mo_496347.main`.
-/

private lemma rowLen_anti_le (Y : YoungDiag) {i k : ℕ} (h : i ≤ k) :
    Y.rowLen k ≤ Y.rowLen i := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (Y.anti _) ih

private lemma range_filter_anti_ge (p : ℕ → Bool)
    (hanti : ∀ k m, k ≤ m → p m = true → p k = true) :
    ∀ n i, i < n → p i = true → i + 1 ≤ ((List.range n).filter p).length := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi hpi
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hin : i < n
    · have h1 := ih i hin hpi
      omega
    · have heq : i = n := by omega
      subst heq
      cases i with
      | zero => simp [List.filter, hpi]
      | succ m =>
        have hpm : p m = true := hanti m (m + 1) (Nat.le_succ m) hpi
        have h1 := ih m (Nat.lt_succ_self m) hpm
        simp only [List.filter, hpi, List.length_cons, List.length_nil]
        omega

private lemma range_filter_anti_le (p : ℕ → Bool)
    (hanti : ∀ k m, k ≤ m → p m = true → p k = true) :
    ∀ n i, p i = false → ((List.range n).filter p).length ≤ i := by
  intro n
  induction n with
  | zero => intro i _; simp
  | succ n ih =>
    intro i hpi
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hni : n < i
    · have hlen : ((List.range n).filter p).length ≤ n := by
        calc ((List.range n).filter p).length ≤ (List.range n).length := List.length_filter_le _ _
        _ = n := List.length_range
      have h1 : ([n].filter p).length ≤ 1 := by
        calc ([n].filter p).length ≤ [n].length := List.length_filter_le _ _
        _ = 1 := rfl
      omega
    · have hpn : p n = false := by
        cases h : p n with
        | false => rfl
        | true =>
          have := hanti i n (by omega) h
          rw [this] at hpi
          cases hpi
      simp only [List.filter, hpn, List.length_nil, Nat.add_zero]
      exact ih i hpi

private lemma lt_colLen_iff (Y : YoungDiag) (i j : ℕ) :
    i < Y.colLen j ↔ j < Y.rowLen i := by
  unfold YoungDiag.colLen
  let p : ℕ → Bool := fun k => decide (j < Y.rowLen k)
  have hanti : ∀ k m, k ≤ m → p m = true → p k = true := by
    intro k m hkm hm
    have h1 : j < Y.rowLen m := of_decide_eq_true hm
    exact decide_eq_true (Nat.lt_of_lt_of_le h1 (rowLen_anti_le Y hkm))
  constructor
  · intro hi
    by_cases h : j < Y.rowLen i
    · exact h
    · exfalso
      have hpi : p i = false := decide_eq_false h
      have hle : ((List.range Y.bound).filter (fun k => decide (j < Y.rowLen k))).length ≤ i :=
        range_filter_anti_le p hanti Y.bound i hpi
      omega
  · intro hj
    have hib : i < Y.bound := by
      by_cases h : i < Y.bound
      · exact h
      · have h0 := Y.zero_ge i (by omega)
        omega
    have hpi : p i = true := decide_eq_true hj
    have hge : i + 1 ≤ ((List.range Y.bound).filter (fun k => decide (j < Y.rowLen k))).length :=
      range_filter_anti_ge p hanti Y.bound i hib hpi
    omega

private lemma conj_mem_iff (Y : YoungDiag) (p : ℕ × ℕ) :
    Y.conj.mem p ↔ Y.mem (swapBox p) :=
  lt_colLen_iff Y p.2 p.1

private lemma nat_eq_of_lt_iff {x y : ℕ} (h : ∀ k, k < x ↔ k < y) : x = y := by
  have h1 : x ≤ y := by
    cases x with
    | zero => exact Nat.zero_le y
    | succ x' =>
      have := (h x').mp (Nat.lt_succ_self x')
      omega
  have h2 : y ≤ x := by
    cases y with
    | zero => exact Nat.zero_le x
    | succ y' =>
      have := (h y').mpr (Nat.lt_succ_self y')
      omega
  omega

private lemma colLen_conj (Y : YoungDiag) (i : ℕ) :
    Y.conj.colLen i = Y.rowLen i := by
  apply nat_eq_of_lt_iff
  intro k
  rw [lt_colLen_iff]
  exact lt_colLen_iff Y i k

private lemma rowLen_eq_of_mem_iff {Y₁ Y₂ : YoungDiag} (h : ∀ p, Y₁.mem p ↔ Y₂.mem p) (i : ℕ) :
    Y₁.rowLen i = Y₂.rowLen i := by
  apply nat_eq_of_lt_iff
  intro j
  exact h (i, j)

private lemma colLen_eq_of_mem_iff {Y₁ Y₂ : YoungDiag} (h : ∀ p, Y₁.mem p ↔ Y₂.mem p) (j : ℕ) :
    Y₁.colLen j = Y₂.colLen j := by
  apply nat_eq_of_lt_iff
  intro i
  rw [lt_colLen_iff, lt_colLen_iff]
  exact h (i, j)

private lemma innerCorner_rowLen {Y : YoungDiag} {a : ℕ × ℕ} (ha : isInnerCorner Y a) :
    Y.rowLen a.1 = a.2 + 1 := by
  have h1 : a.2 < Y.rowLen a.1 := ha.1
  have h2 : ¬ (a.2 + 1 < Y.rowLen a.1) := ha.2.2
  omega

private lemma innerCorner_colLen {Y : YoungDiag} {a : ℕ × ℕ} (ha : isInnerCorner Y a) :
    Y.colLen a.2 = a.1 + 1 := by
  have h1 : a.1 < Y.colLen a.2 := (lt_colLen_iff Y a.1 a.2).mpr ha.1
  have h2 : ¬ (a.1 + 1 < Y.colLen a.2) := by
    intro hlt
    exact ha.2.1 ((lt_colLen_iff Y (a.1 + 1) a.2).mp hlt)
  omega

private lemma outerCorner_rowLen {Y : YoungDiag} {b : ℕ × ℕ} (hb : isOuterCorner Y b) :
    Y.rowLen b.1 = b.2 := by
  have h1 : ¬ (b.2 < Y.rowLen b.1) := hb.1
  cases hb.2.2 with
  | inl h0 => omega
  | inr hmem =>
    have h2 : b.2 - 1 < Y.rowLen b.1 := hmem
    omega

private lemma outerCorner_colLen {Y : YoungDiag} {b : ℕ × ℕ} (hb : isOuterCorner Y b) :
    Y.colLen b.2 = b.1 := by
  have h1 : ¬ (b.1 < Y.colLen b.2) := by
    intro hlt
    exact hb.1 ((lt_colLen_iff Y b.1 b.2).mp hlt)
  cases hb.2.1 with
  | inl h0 => omega
  | inr hmem =>
    have h2 : b.1 - 1 < Y.colLen b.2 := (lt_colLen_iff Y (b.1 - 1) b.2).mpr hmem
    omega

private lemma exists_moveBox (Y₁ : YoungDiag) (a b : ℕ × ℕ)
    (ha : isInnerCorner Y₁ a) (hb : isOuterCorner Y₁ b) (hr : b.1 < a.1) :
    ∃ Y₂ : YoungDiag, ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b := by
  have hra := innerCorner_rowLen ha
  have hrb := outerCorner_rowLen hb
  have hab_lt : a.1 < Y₁.bound := by
    by_cases h : a.1 < Y₁.bound
    · exact h
    · have := Y₁.zero_ge a.1 (by omega)
      omega
  refine ⟨{
    rowLen := fun i =>
      if i = a.1 then a.2
      else if i = b.1 then b.2 + 1
      else Y₁.rowLen i
    anti := fun i => by
      by_cases hia : i = a.1
      · subst hia
        have hne1 : a.1 + 1 ≠ a.1 := by omega
        have hne2 : a.1 + 1 ≠ b.1 := by omega
        simp only [hne1, hne2, ↓reduceIte]
        have hna : ¬ (a.2 < Y₁.rowLen (a.1 + 1)) := ha.2.1
        omega
      · by_cases hi1a : i + 1 = a.1
        · have hne1 : i ≠ a.1 := hia
          by_cases hib : i = b.1
          · subst hib
            simp only [hi1a, ↓reduceIte, hne1]
            have hle := rowLen_anti_le Y₁ (Nat.le_of_lt hr)
            omega
          · simp only [hi1a, ↓reduceIte, hne1, hib]
            have hle := Y₁.anti i
            rw [hi1a, hra] at hle
            omega
        · by_cases hib : i = b.1
          · subst hib
            have hne1 : b.1 + 1 ≠ a.1 := hi1a
            have hne2 : b.1 + 1 ≠ b.1 := by omega
            simp only [hne1, hne2, hia, ↓reduceIte]
            have hle := Y₁.anti b.1
            omega
          · by_cases hi1b : i + 1 = b.1
            · have hne1 : i ≠ b.1 := hib
              have hba : b.1 ≠ a.1 := by omega
              simp only [hi1b, hba, ↓reduceIte, hia, hne1]
              cases hb.2.1 with
              | inl hb0 => omega
              | inr hmem =>
                have heqi : b.1 - 1 = i := by omega
                rw [heqi] at hmem
                have hlt : b.2 < Y₁.rowLen i := hmem
                omega
            · simp only [hi1a, hi1b, hia, hib, ↓reduceIte]
              exact Y₁.anti i
    bound := Y₁.bound
    zero_ge := fun i hi => by
      have hne1 : i ≠ a.1 := by omega
      have hne2 : i ≠ b.1 := by omega
      simp only [hne1, hne2, ↓reduceIte]
      exact Y₁.zero_ge i hi
  }, ?_⟩
  intro ⟨i, j⟩
  change (j < if i = a.1 then a.2 else if i = b.1 then b.2 + 1 else Y₁.rowLen i) ↔
    (j < Y₁.rowLen i ∧ (i, j) ≠ a) ∨ (i, j) = b
  by_cases hia : i = a.1
  · subst hia
    simp only [↓reduceIte]
    constructor
    · intro hj
      left
      refine ⟨by omega, ?_⟩
      intro heq
      have hsnd := congrArg Prod.snd heq
      dsimp only at hsnd
      omega
    · rintro (⟨hj, hne⟩ | heq)
      · by_cases hja : j = a.2
        · exfalso; exact hne (Prod.ext rfl hja)
        · omega
      · exfalso
        have hfst := congrArg Prod.fst heq
        dsimp only at hfst
        omega
  · by_cases hib : i = b.1
    · subst hib
      simp only [hia, ↓reduceIte]
      constructor
      · intro hj
        by_cases hjb : j = b.2
        · right; exact Prod.ext rfl hjb
        · left
          refine ⟨by omega, ?_⟩
          intro heq
          have hfst := congrArg Prod.fst heq
          dsimp only at hfst
          omega
      · rintro (⟨hj, _⟩ | heq)
        · omega
        · have hsnd := congrArg Prod.snd heq
          dsimp only at hsnd
          omega
    · simp only [hia, hib, ↓reduceIte]
      constructor
      · intro hj
        left
        refine ⟨hj, ?_⟩
        intro heq
        have hfst := congrArg Prod.fst heq
        dsimp only at hfst
        exact hia hfst
      · rintro (⟨hj, _⟩ | heq)
        · exact hj
        · exfalso
          have hfst := congrArg Prod.fst heq
          dsimp only at hfst
          exact hib hfst

private lemma rowLen_move {Y₁ Y₂ : YoungDiag} {a b : ℕ × ℕ}
    (ha : isInnerCorner Y₁ a) (hb : isOuterCorner Y₁ b) (hr : b.1 < a.1)
    (hmove : ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b) (i : ℕ) :
    Y₂.rowLen i = if i = a.1 then a.2 else if i = b.1 then b.2 + 1 else Y₁.rowLen i := by
  have hra := innerCorner_rowLen ha
  have hrb := outerCorner_rowLen hb
  apply nat_eq_of_lt_iff
  intro j
  change Y₂.mem (i, j) ↔ _
  rw [hmove (i, j)]
  change (j < Y₁.rowLen i ∧ (i, j) ≠ a) ∨ (i, j) = b ↔ _
  by_cases hia : i = a.1
  · subst hia
    simp only [↓reduceIte]
    constructor
    · rintro (⟨hj, hne⟩ | heq)
      · by_cases hja : j = a.2
        · exfalso; exact hne (Prod.ext rfl hja)
        · omega
      · exfalso
        have hfst := congrArg Prod.fst heq
        dsimp only at hfst
        omega
    · intro hj
      left
      refine ⟨by omega, ?_⟩
      intro heq
      have hsnd := congrArg Prod.snd heq
      dsimp only at hsnd
      omega
  · by_cases hib : i = b.1
    · subst hib
      simp only [hia, ↓reduceIte]
      constructor
      · rintro (⟨hj, _⟩ | heq)
        · omega
        · have hsnd := congrArg Prod.snd heq
          dsimp only at hsnd
          omega
      · intro hj
        by_cases hjb : j = b.2
        · right; exact Prod.ext rfl hjb
        · left
          refine ⟨by omega, ?_⟩
          intro heq
          have hfst := congrArg Prod.fst heq
          dsimp only at hfst
          omega
    · simp only [hia, hib, ↓reduceIte]
      constructor
      · rintro (⟨hj, _⟩ | heq)
        · exact hj
        · exfalso
          have hfst := congrArg Prod.fst heq
          dsimp only at hfst
          exact hib hfst
      · intro hj
        left
        refine ⟨hj, ?_⟩
        intro heq
        have hfst := congrArg Prod.fst heq
        dsimp only at hfst
        exact hia hfst

private lemma colLen_move {Y₁ Y₂ : YoungDiag} {a b : ℕ × ℕ}
    (ha : isInnerCorner Y₁ a) (hb : isOuterCorner Y₁ b) (hc : a.2 < b.2)
    (hmove : ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b) (j : ℕ) :
    Y₂.colLen j = if j = a.2 then a.1 else if j = b.2 then b.1 + 1 else Y₁.colLen j := by
  have hca := innerCorner_colLen ha
  have hcb := outerCorner_colLen hb
  apply nat_eq_of_lt_iff
  intro i
  rw [lt_colLen_iff]
  change Y₂.mem (i, j) ↔ _
  rw [hmove (i, j)]
  change (j < Y₁.rowLen i ∧ (i, j) ≠ a) ∨ (i, j) = b ↔ _
  rw [← lt_colLen_iff Y₁ i j]
  by_cases hja : j = a.2
  · subst hja
    simp only [↓reduceIte]
    constructor
    · rintro (⟨hi, hne⟩ | heq)
      · by_cases hia : i = a.1
        · exfalso; exact hne (Prod.ext hia rfl)
        · omega
      · exfalso
        have hsnd := congrArg Prod.snd heq
        dsimp only at hsnd
        omega
    · intro hi
      left
      refine ⟨by omega, ?_⟩
      intro heq
      have hfst := congrArg Prod.fst heq
      dsimp only at hfst
      omega
  · by_cases hjb : j = b.2
    · subst hjb
      simp only [hja, ↓reduceIte]
      constructor
      · rintro (⟨hi, _⟩ | heq)
        · omega
        · have hfst := congrArg Prod.fst heq
          dsimp only at hfst
          omega
      · intro hi
        by_cases hib : i = b.1
        · right; exact Prod.ext hib rfl
        · left
          refine ⟨by omega, ?_⟩
          intro heq
          have hsnd := congrArg Prod.snd heq
          dsimp only at hsnd
          omega
    · simp only [hja, hjb, ↓reduceIte]
      constructor
      · rintro (⟨hi, _⟩ | heq)
        · exact hi
        · exfalso
          have hsnd := congrArg Prod.snd heq
          dsimp only at hsnd
          exact hjb hsnd
      · intro hi
        left
        refine ⟨hi, ?_⟩
        intro heq
        have hsnd := congrArg Prod.snd heq
        dsimp only at hsnd
        exact hja hsnd

private lemma dual_setup {Y₁ Y₂ : YoungDiag} {a b : ℕ × ℕ}
    (ha : isInnerCorner Y₁ a) (hb : isOuterCorner Y₁ b) (hr : b.1 < a.1) (hc : a.2 < b.2)
    (hmove : ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b) :
    isInnerCorner Y₂.conj (swapBox b) ∧
    isOuterCorner Y₂.conj (swapBox a) ∧
    (swapBox a).1 < (swapBox b).1 ∧
    (swapBox b).2 < (swapBox a).2 ∧
    (∀ p, Y₁.conj.mem p ↔ (Y₂.conj.mem p ∧ p ≠ swapBox b) ∨ p = swapBox a) := by
  have hra := innerCorner_rowLen ha
  have hca := innerCorner_colLen ha
  have hrow2 := rowLen_move ha hb hr hmove
  have hcol2 := colLen_move ha hb hc hmove
  refine ⟨?_, ?_, hc, hr, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [conj_mem_iff]
      change Y₂.mem b
      exact (hmove b).mpr (Or.inr rfl)
    · rw [conj_mem_iff]
      change ¬ (b.2 + 1 < Y₂.rowLen b.1)
      have h1 := hrow2 b.1
      have hne : b.1 ≠ a.1 := by omega
      simp only [hne, ↓reduceIte] at h1
      omega
    · rw [conj_mem_iff]
      change ¬ (b.2 < Y₂.rowLen (b.1 + 1))
      rw [← lt_colLen_iff]
      have h1 := hcol2 b.2
      have hne : b.2 ≠ a.2 := by omega
      simp only [hne, ↓reduceIte] at h1
      omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [conj_mem_iff]
      change ¬ Y₂.mem a
      rw [hmove a]
      rintro (⟨_, hne⟩ | heq)
      · exact hne rfl
      · have hfst := congrArg Prod.fst heq
        omega
    · cases ha2 : a.2 with
      | zero => left; exact ha2
      | succ c =>
        right
        rw [conj_mem_iff]
        have hsw : swapBox ((swapBox a).1 - 1, (swapBox a).2) = (a.1, c) := by
          unfold swapBox; rw [ha2]; rfl
        rw [hsw, hmove (a.1, c)]
        left
        refine ⟨?_, ?_⟩
        · change c < Y₁.rowLen a.1
          omega
        · intro heq
          have hsnd := congrArg Prod.snd heq
          dsimp only at hsnd
          omega
    · right
      rw [conj_mem_iff]
      change Y₂.mem (a.1 - 1, a.2)
      rw [hmove (a.1 - 1, a.2)]
      left
      refine ⟨?_, ?_⟩
      · change a.2 < Y₁.rowLen (a.1 - 1)
        rw [← lt_colLen_iff]
        omega
      · intro heq
        have hfst := congrArg Prod.fst heq
        dsimp only at hfst
        omega
  · intro ⟨j, i⟩
    rw [conj_mem_iff, conj_mem_iff]
    change Y₁.mem (i, j) ↔ (Y₂.mem (i, j) ∧ (j, i) ≠ (b.2, b.1)) ∨ (j, i) = (a.2, a.1)
    rw [hmove (i, j)]
    constructor
    · intro h1
      by_cases hia : (i, j) = a
      · right
        exact Prod.ext (congrArg Prod.snd hia) (congrArg Prod.fst hia)
      · left
        refine ⟨Or.inl ⟨h1, hia⟩, ?_⟩
        intro heq
        have hib : (i, j) = b := Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        rw [hib] at h1
        exact hb.1 h1
    · rintro (⟨(⟨h1, _⟩ | hib), hneb⟩ | hia)
      · exact h1
      · exfalso
        exact hneb (Prod.ext (congrArg Prod.snd hib) (congrArg Prod.fst hib))
      · have : (i, j) = a := Prod.ext (congrArg Prod.snd hia) (congrArg Prod.fst hia)
        rw [this]
        exact ha.1

private lemma pivot_jackHook {Y₁ Y₂ : YoungDiag} {a b : ℕ × ℕ}
    (ha : isInnerCorner Y₁ a) (hb : isOuterCorner Y₁ b) (hr : b.1 < a.1) (hc : a.2 < b.2)
    (hmove : ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b) :
    jackHook Y₁ .upper (b.1, a.2) = jackHook Y₂ .lower (b.1, a.2) := by
  have hrb := outerCorner_rowLen hb
  have hca := innerCorner_colLen ha
  have hrow2 := rowLen_move ha hb hr hmove b.1
  have hcol2 := colLen_move ha hb hc hmove a.2
  have hne : b.1 ≠ a.1 := by omega
  simp only [hne, ↓reduceIte] at hrow2
  simp only [↓reduceIte] at hcol2
  unfold jackHook armLen legLen
  simp only [hrow2, hcol2, hrb, hca]
  exact Prod.ext (by omega) (by omega)

private lemma non_highlighted_fixed {Y₁ Y₂ : YoungDiag} {a b p : ℕ × ℕ}
    (ha : isInnerCorner Y₁ a) (hb : isOuterCorner Y₁ b) (hr : b.1 < a.1) (hc : a.2 < b.2)
    (hmove : ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b)
    (hp : Y₁.mem p) (hnh : ¬ isHighlighted a b p) :
    ldMap Y₁ Y₂ a b p = p ∧
    ldFlip Y₁ Y₂ a b p = false ∧
    armLen Y₂ p = armLen Y₁ p ∧
    legLen Y₂ p = legLen Y₁ p := by
  have hra := innerCorner_rowLen ha
  have hca := innerCorner_colLen ha
  have hrb := outerCorner_rowLen hb
  have hcb := outerCorner_colLen hb
  have h1 : p ≠ (b.1, a.2) := fun h => hnh (Or.inl h)
  have h2 : ¬ ((p.1 = a.1 ∨ p.1 = b.1) ∧ p.2 < a.2) := fun h => hnh (Or.inr (Or.inl h))
  have h3 : ¬ ((p.2 = a.2 ∨ p.2 = b.2) ∧ p.1 < b.1) := fun h => hnh (Or.inr (Or.inr (Or.inl h)))
  have h4 : ¬ (p.2 = a.2 ∧ b.1 < p.1 ∧ p.1 ≤ a.1) := fun h => hnh (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have h5 : ¬ (p.1 = b.1 ∧ a.2 < p.2 ∧ p.2 < b.2) := fun h => hnh (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have h2a : ¬ (p.1 = a.1 ∧ p.2 < a.2) := fun ⟨h, hlt⟩ => h2 ⟨Or.inl h, hlt⟩
  have h2b : ¬ (p.1 = b.1 ∧ p.2 < a.2) := fun ⟨h, hlt⟩ => h2 ⟨Or.inr h, hlt⟩
  have h3a : ¬ (p.2 = a.2 ∧ p.1 < b.1) := fun ⟨h, hlt⟩ => h3 ⟨Or.inl h, hlt⟩
  have h3b : ¬ (p.2 = b.2 ∧ p.1 < b.1) := fun ⟨h, hlt⟩ => h3 ⟨Or.inr h, hlt⟩
  have hmem_row : p.2 < Y₁.rowLen p.1 := hp
  have hmem_col : p.1 < Y₁.colLen p.2 := (lt_colLen_iff Y₁ p.1 p.2).mpr hp
  have hne_ra : p.1 ≠ a.1 := by
    intro h
    rw [h, hra] at hmem_row
    by_cases hlt : p.2 < a.2
    · exact h2a ⟨h, hlt⟩
    · have hpa : p.2 = a.2 := by omega
      exact h4 ⟨hpa, by omega, by omega⟩
  have hne_rb : p.1 ≠ b.1 := by
    intro h
    rw [h, hrb] at hmem_row
    by_cases hlt : p.2 < a.2
    · exact h2b ⟨h, hlt⟩
    · by_cases heq : p.2 = a.2
      · exact h1 (Prod.ext h heq)
      · exact h5 ⟨h, by omega, by omega⟩
  have hne_ca : p.2 ≠ a.2 := by
    intro h
    rw [h, hca] at hmem_col
    by_cases hlt : p.1 < b.1
    · exact h3a ⟨h, hlt⟩
    · by_cases heq : p.1 = b.1
      · exact h1 (Prod.ext heq h)
      · exact h4 ⟨h, by omega, by omega⟩
  have hne_cb : p.2 ≠ b.2 := by
    intro h
    rw [h, hcb] at hmem_col
    exact h3b ⟨h, hmem_col⟩
  have hrow2 := rowLen_move ha hb hr hmove p.1
  have hcol2 := colLen_move ha hb hc hmove p.2
  simp only [hne_ra, hne_rb, ↓reduceIte] at hrow2
  simp only [hne_ca, hne_cb, ↓reduceIte] at hcol2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ldMap
    rw [if_neg h1, if_neg h2a, if_neg h2b, if_neg h3a, if_neg h3b, if_neg h4, if_neg h5]
  · unfold ldFlip
    rw [if_neg h1, if_neg h4, if_neg h5]
  · unfold armLen; rw [hrow2]
  · unfold legLen; rw [hcol2]

private lemma ldMap_forward_props {Y₁ Y₂ : YoungDiag} {a b p : ℕ × ℕ}
    (ha : isInnerCorner Y₁ a) (hb : isOuterCorner Y₁ b) (hr : b.1 < a.1) (hc : a.2 < b.2)
    (hmove : ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b) (hp : Y₁.mem p) :
    Y₂.mem (ldMap Y₁ Y₂ a b p) ∧
    ldMap Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox (ldMap Y₁ Y₂ a b p)) = swapBox p ∧
    ldFlip Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox (ldMap Y₁ Y₂ a b p)) =
      ldFlip Y₁ Y₂ a b p := by
  have hra := innerCorner_rowLen ha
  have hrb := outerCorner_rowLen hb
  have hcb := outerCorner_colLen hb
  have hrow2 := rowLen_move ha hb hr hmove
  have hcol2 := colLen_move ha hb hc hmove
  -- Case 1: p = d = (b.1, a.2)
  by_cases h1 : p = (b.1, a.2)
  · subst h1
    have hd2 : Y₂.mem (b.1, a.2) := by
      rw [hmove]
      left
      refine ⟨hp, ?_⟩
      intro heq
      have hfst := congrArg Prod.fst heq
      dsimp only at hfst
      omega
    refine ⟨?_, ?_, ?_⟩
    · unfold ldMap; rw [if_pos rfl]; exact hd2
    · unfold ldMap swapBox; rw [if_pos rfl, if_pos rfl]
    · unfold ldMap ldFlip swapBox; rw [if_pos rfl, if_pos rfl, if_pos rfl]
  -- Case 2: p.1 = a.1 ∧ p.2 < a.2
  · by_cases h2 : p.1 = a.1 ∧ p.2 < a.2
    · have h2m : ldMap Y₁ Y₂ a b p = (b.1, p.2) := by
        unfold ldMap; rw [if_neg h1, if_pos h2]
      have h2f : ldFlip Y₁ Y₂ a b p = false := by
        unfold ldFlip
        rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
      rw [h2m, h2f]
      have hmem2 : Y₂.mem (b.1, p.2) := by
        change p.2 < Y₂.rowLen b.1
        rw [hrow2 b.1]
        have hne : b.1 ≠ a.1 := by omega
        simp only [hne, ↓reduceIte]
        omega
      refine ⟨hmem2, ?_, ?_⟩
      · unfold ldMap swapBox
        have g1 : ¬ ((p.2, b.1) = (a.2, b.1)) := by
          intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
        rw [if_neg g1, if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, h2.2⟩]
        exact Prod.ext rfl h2.1.symm
      · unfold ldFlip swapBox
        have g1 : ¬ ((p.2, b.1) = (a.2, b.1)) := by
          intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
        rw [if_neg g1, if_neg (by omega), if_neg (by omega)]
    -- Case 3: p.1 = b.1 ∧ p.2 < a.2
    · by_cases h3 : p.1 = b.1 ∧ p.2 < a.2
      · have h3m : ldMap Y₁ Y₂ a b p = (a.1, p.2) := by
          unfold ldMap; rw [if_neg h1, if_neg h2, if_pos h3]
        have h3f : ldFlip Y₁ Y₂ a b p = false := by
          unfold ldFlip
          rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
        rw [h3m, h3f]
        have hmem2 : Y₂.mem (a.1, p.2) := by
          change p.2 < Y₂.rowLen a.1
          rw [hrow2 a.1]
          simp only [↓reduceIte]
          exact h3.2
        refine ⟨hmem2, ?_, ?_⟩
        · unfold ldMap swapBox
          have g1 : ¬ ((p.2, a.1) = (a.2, b.1)) := by
            intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
          rw [if_neg g1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, h3.2⟩]
          exact Prod.ext rfl h3.1.symm
        · unfold ldFlip swapBox
          have g1 : ¬ ((p.2, a.1) = (a.2, b.1)) := by
            intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
          rw [if_neg g1, if_neg (by omega), if_neg (by omega)]
      -- Case 4: p.2 = a.2 ∧ p.1 < b.1
      · by_cases h4 : p.2 = a.2 ∧ p.1 < b.1
        · have h4m : ldMap Y₁ Y₂ a b p = (p.1, b.2) := by
            unfold ldMap; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          have h4f : ldFlip Y₁ Y₂ a b p = false := by
            unfold ldFlip
            rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
          rw [h4m, h4f]
          have hmem2 : Y₂.mem (p.1, b.2) := by
            change b.2 < Y₂.rowLen p.1
            rw [← lt_colLen_iff, hcol2 b.2]
            have hne : b.2 ≠ a.2 := by omega
            simp only [hne, ↓reduceIte]
            omega
          refine ⟨hmem2, ?_, ?_⟩
          · unfold ldMap swapBox
            have g1 : ¬ ((b.2, p.1) = (a.2, b.1)) := by
              intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
            rw [if_neg g1, if_pos ⟨rfl, h4.2⟩]
            exact Prod.ext h4.1.symm rfl
          · unfold ldFlip swapBox
            have g1 : ¬ ((b.2, p.1) = (a.2, b.1)) := by
              intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
            rw [if_neg g1, if_neg (by omega), if_neg (by omega)]
        -- Case 5: p.2 = b.2 ∧ p.1 < b.1
        · by_cases h5 : p.2 = b.2 ∧ p.1 < b.1
          · have h5m : ldMap Y₁ Y₂ a b p = (p.1, a.2) := by
              unfold ldMap; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
            have h5f : ldFlip Y₁ Y₂ a b p = false := by
              unfold ldFlip
              rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
            rw [h5m, h5f]
            have hmem2 : Y₂.mem (p.1, a.2) := by
              change a.2 < Y₂.rowLen p.1
              rw [← lt_colLen_iff, hcol2 a.2]
              simp only [↓reduceIte]
              omega
            refine ⟨hmem2, ?_, ?_⟩
            · unfold ldMap swapBox
              have g1 : ¬ ((a.2, p.1) = (a.2, b.1)) := by
                intro heq; have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
              rw [if_neg g1, if_neg (by omega), if_pos ⟨rfl, h5.2⟩]
              exact Prod.ext h5.1.symm rfl
            · unfold ldFlip swapBox
              have g1 : ¬ ((a.2, p.1) = (a.2, b.1)) := by
                intro heq; have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
              rw [if_neg g1, if_neg (by omega), if_neg (by omega)]
          -- Case 6: p.2 = a.2 ∧ b.1 < p.1 ∧ p.1 ≤ a.1
          · by_cases h6 : p.2 = a.2 ∧ b.1 < p.1 ∧ p.1 ≤ a.1
            · by_cases hfl : Y₁.rowLen p.1 < Y₂.rowLen (p.1 - 1)
              · -- Subcase 6a: flipped, maps (p.1, a.2) to (b.1, Y₁.rowLen p.1)
                set c := Y₁.rowLen p.1
                have h6m : ldMap Y₁ Y₂ a b p = (b.1, c) := by
                  unfold ldMap
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6, if_pos hfl]
                have h6f : ldFlip Y₁ Y₂ a b p = true := by
                  unfold ldFlip
                  rw [if_neg h1, if_pos h6]
                  exact decide_eq_true hfl
                rw [h6m, h6f]
                have hc_gt : a.2 < c := by
                  have := rowLen_anti_le Y₁ h6.2.2
                  omega
                have hc_le : c ≤ b.2 := by
                  have := rowLen_anti_le Y₁ (Nat.le_of_lt h6.2.1)
                  omega
                have hmem2 : Y₂.mem (b.1, c) := by
                  change c < Y₂.rowLen b.1
                  rw [hrow2 b.1]
                  have hne : b.1 ≠ a.1 := by omega
                  simp only [hne, ↓reduceIte]
                  omega
                have hcol2_c : Y₂.colLen c = p.1 := by
                  have hle1 : Y₁.colLen c ≤ p.1 := by
                    by_cases hlt : p.1 < Y₁.colLen c
                    · have := (lt_colLen_iff Y₁ p.1 c).mp hlt
                      omega
                    · omega
                  have hge2 : p.1 ≤ Y₂.colLen c := by
                    have hlt : p.1 - 1 < Y₂.colLen c := (lt_colLen_iff Y₂ (p.1 - 1) c).mpr hfl
                    omega
                  have hc_eq := hcol2 c
                  by_cases hcb2 : c = b.2
                  · rw [hcb2] at hc_eq
                    have hne : b.2 ≠ a.2 := by omega
                    simp only [hne, ↓reduceIte] at hc_eq
                    rw [hcb2] at hge2 ⊢
                    omega
                  · have hne1 : c ≠ a.2 := by omega
                    simp only [hne1, hcb2, ↓reduceIte] at hc_eq
                    omega
                have hdual_fl : Y₂.conj.rowLen c < Y₁.conj.rowLen (c - 1) := by
                  change Y₂.colLen c < Y₁.colLen (c - 1)
                  rw [hcol2_c]
                  exact (lt_colLen_iff Y₁ p.1 (c - 1)).mpr (by omega)
                refine ⟨hmem2, ?_, ?_⟩
                · unfold ldMap swapBox
                  have g1 : ¬ ((c, b.1) = (a.2, b.1)) := by
                    intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
                  rw [if_neg g1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    if_neg (by omega), if_pos ⟨rfl, hc_gt, hc_le⟩, if_pos hdual_fl]
                  exact Prod.ext h6.1.symm hcol2_c
                · unfold ldFlip swapBox
                  have g1 : ¬ ((c, b.1) = (a.2, b.1)) := by
                    intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
                  rw [if_neg g1, if_pos ⟨rfl, hc_gt, hc_le⟩]
                  exact decide_eq_true hdual_fl
              · -- Subcase 6b: unflipped, maps (p.1, a.2) to (p.1 - 1, a.2)
                have h6m : ldMap Y₁ Y₂ a b p = (p.1 - 1, a.2) := by
                  unfold ldMap
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6, if_neg hfl]
                have h6f : ldFlip Y₁ Y₂ a b p = false := by
                  unfold ldFlip
                  rw [if_neg h1, if_pos h6]
                  exact decide_eq_false hfl
                rw [h6m, h6f]
                have hp1_gt : b.1 < p.1 - 1 := by
                  by_cases heq : p.1 - 1 = b.1
                  · exfalso
                    have hle := rowLen_anti_le Y₁ (Nat.le_of_lt h6.2.1)
                    have h2b := hrow2 b.1
                    have hne : b.1 ≠ a.1 := by omega
                    simp only [hne, ↓reduceIte] at h2b
                    rw [heq, h2b] at hfl
                    omega
                  · omega
                have hmem2 : Y₂.mem (p.1 - 1, a.2) := by
                  change a.2 < Y₂.rowLen (p.1 - 1)
                  rw [← lt_colLen_iff, hcol2 a.2]
                  simp only [↓reduceIte]
                  omega
                have hdual_nfl : ¬ (Y₁.conj.colLen ((p.1 - 1) + 1) < Y₂.conj.colLen (p.1 - 1)) := by
                  rw [colLen_conj, colLen_conj]
                  have heq : (p.1 - 1) + 1 = p.1 := by omega
                  rw [heq]
                  exact hfl
                refine ⟨hmem2, ?_, ?_⟩
                · unfold ldMap swapBox
                  have g1 : ¬ ((a.2, p.1 - 1) = (a.2, b.1)) := by
                    intro heq; have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
                  rw [if_neg g1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, hp1_gt, by omega⟩,
                    if_neg hdual_nfl]
                  exact Prod.ext h6.1.symm (by omega)
                · unfold ldFlip swapBox
                  have g1 : ¬ ((a.2, p.1 - 1) = (a.2, b.1)) := by
                    intro heq; have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
                  rw [if_neg g1, if_neg (by omega), if_pos ⟨rfl, hp1_gt, by omega⟩]
                  exact decide_eq_false hdual_nfl
            -- Case 7: p.1 = b.1 ∧ a.2 < p.2 ∧ p.2 < b.2
            · by_cases h7 : p.1 = b.1 ∧ a.2 < p.2 ∧ p.2 < b.2
              · by_cases hfl : Y₂.colLen (p.2 + 1) < Y₁.colLen p.2
                · -- Subcase 7a: flipped, maps (b.1, p.2) to (Y₁.colLen p.2 - 1, a.2)
                  set r := Y₁.colLen p.2 - 1
                  have h7m : ldMap Y₁ Y₂ a b p = (r, a.2) := by
                    unfold ldMap
                    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
                      if_pos h7, if_pos hfl]
                  have h7f : ldFlip Y₁ Y₂ a b p = true := by
                    unfold ldFlip
                    rw [if_neg h1, if_neg h6, if_pos h7]
                    exact decide_eq_true hfl
                  rw [h7m, h7f]
                  have hcol1_le : Y₁.colLen p.2 ≤ a.1 := by
                    by_cases hlt : a.1 < Y₁.colLen p.2
                    · have := (lt_colLen_iff Y₁ a.1 p.2).mp hlt
                      omega
                    · omega
                  have hcol2_ge : b.1 + 1 ≤ Y₂.colLen (p.2 + 1) := by
                    by_cases hpb : p.2 + 1 = b.2
                    · rw [hpb, hcol2 b.2]
                      have hne : b.2 ≠ a.2 := by omega
                      simp only [hne, ↓reduceIte]
                      omega
                    · have hne1 : p.2 + 1 ≠ a.2 := by omega
                      rw [hcol2 (p.2 + 1)]
                      simp only [hne1, hpb, ↓reduceIte]
                      have hmem_pb : p.2 + 1 < Y₁.rowLen b.1 := by omega
                      have := (lt_colLen_iff Y₁ b.1 (p.2 + 1)).mpr hmem_pb
                      omega
                  have hr_gt : b.1 < r := by omega
                  have hr_lt : r < a.1 := by omega
                  have hmem2 : Y₂.mem (r, a.2) := by
                    change a.2 < Y₂.rowLen r
                    rw [← lt_colLen_iff, hcol2 a.2]
                    simp only [↓reduceIte]
                    exact hr_lt
                  have hrow2_r : Y₂.rowLen r = p.2 + 1 := by
                    have h1r : p.2 < Y₂.rowLen r := by
                      rw [hrow2 r]
                      have hne1 : r ≠ a.1 := by omega
                      have hne2 : r ≠ b.1 := by omega
                      simp only [hne1, hne2, ↓reduceIte]
                      exact (lt_colLen_iff Y₁ r p.2).mp (by omega)
                    have h2r : ¬ (p.2 + 1 < Y₂.rowLen r) := by
                      intro hlt
                      have := (lt_colLen_iff Y₂ r (p.2 + 1)).mpr hlt
                      omega
                    omega
                  have hdual_fl : Y₁.conj.colLen (r + 1) < Y₂.conj.colLen r := by
                    rw [colLen_conj, colLen_conj, hrow2_r]
                    by_cases hlt : p.2 < Y₁.rowLen (r + 1)
                    · exfalso
                      have := (lt_colLen_iff Y₁ (r + 1) p.2).mpr hlt
                      omega
                    · omega
                  refine ⟨hmem2, ?_, ?_⟩
                  · unfold ldMap swapBox
                    have g1 : ¬ ((a.2, r) = (a.2, b.1)) := by
                      intro heq; have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
                    rw [if_neg g1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, hr_gt, hr_lt⟩,
                      if_pos hdual_fl]
                    rw [colLen_conj, hrow2_r]
                    exact Prod.ext (by omega) h7.1.symm
                  · unfold ldFlip swapBox
                    have g1 : ¬ ((a.2, r) = (a.2, b.1)) := by
                      intro heq; have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
                    rw [if_neg g1, if_neg (by omega), if_pos ⟨rfl, hr_gt, hr_lt⟩]
                    exact decide_eq_true hdual_fl
                · -- Subcase 7b: unflipped, maps (b.1, p.2) to (b.1, p.2 + 1)
                  have h7m : ldMap Y₁ Y₂ a b p = (b.1, p.2 + 1) := by
                    unfold ldMap
                    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
                      if_pos h7, if_neg hfl]
                  have h7f : ldFlip Y₁ Y₂ a b p = false := by
                    unfold ldFlip
                    rw [if_neg h1, if_neg h6, if_pos h7]
                    exact decide_eq_false hfl
                  rw [h7m, h7f]
                  have hmem2 : Y₂.mem (b.1, p.2 + 1) := by
                    change p.2 + 1 < Y₂.rowLen b.1
                    rw [hrow2 b.1]
                    have hne : b.1 ≠ a.1 := by omega
                    simp only [hne, ↓reduceIte]
                    omega
                  have hdual_nfl : ¬ (Y₂.conj.rowLen (p.2 + 1) < Y₁.conj.rowLen ((p.2 + 1) - 1)) := by
                    change ¬ (Y₂.colLen (p.2 + 1) < Y₁.colLen ((p.2 + 1) - 1))
                    simp only [Nat.add_sub_cancel]
                    exact hfl
                  refine ⟨hmem2, ?_, ?_⟩
                  · unfold ldMap swapBox
                    have g1 : ¬ ((p.2 + 1, b.1) = (a.2, b.1)) := by
                      intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
                    rw [if_neg g1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (by omega), if_pos ⟨rfl, by omega, by omega⟩, if_neg hdual_nfl]
                    exact Prod.ext (by omega) h7.1.symm
                  · unfold ldFlip swapBox
                    have g1 : ¬ ((p.2 + 1, b.1) = (a.2, b.1)) := by
                      intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
                    rw [if_neg g1, if_pos ⟨rfl, by omega, by omega⟩]
                    exact decide_eq_false hdual_nfl
              -- Case 8: non-highlighted box
              · have hnh : ¬ isHighlighted a b p := by
                  rintro (c1 | ⟨c2 | c2, c2lt⟩ | ⟨c3 | c3, c3lt⟩ | c4 | c5)
                  · exact h1 c1
                  · exact h2 ⟨c2, c2lt⟩
                  · exact h3 ⟨c2, c2lt⟩
                  · exact h4 ⟨c3, c3lt⟩
                  · exact h5 ⟨c3, c3lt⟩
                  · exact h6 c4
                  · exact h7 c5
                have ⟨hfix, hfl0, _, _⟩ := non_highlighted_fixed ha hb hr hc hmove hp hnh
                rw [hfix, hfl0]
                have hne_a : p ≠ a := by
                  intro heq; subst heq; exact h6 ⟨rfl, hr, Nat.le_refl _⟩
                have hmem2 : Y₂.mem p := (hmove p).mpr (Or.inl ⟨hp, hne_a⟩)
                have ⟨hd_a, hd_b, hd_r, hd_c, hd_m⟩ := dual_setup ha hb hr hc hmove
                have hnh_dual : ¬ isHighlighted (swapBox b) (swapBox a) (swapBox p) := by
                  unfold isHighlighted swapBox
                  rintro (c1 | ⟨c2 | c2, c2lt⟩ | ⟨c3 | c3, c3lt⟩ | c4 | c5)
                  · exact h1 (Prod.ext (congrArg Prod.snd c1) (congrArg Prod.fst c1))
                  · exact h5 ⟨c2, c2lt⟩
                  · exact h4 ⟨c2, c2lt⟩
                  · exact h3 ⟨c3, c3lt⟩
                  · exact h2 ⟨c3, c3lt⟩
                  · by_cases hpb : p.2 = b.2
                    · have : p.1 < Y₁.colLen b.2 := (lt_colLen_iff Y₁ p.1 b.2).mpr (by rw [← hpb]; exact hp)
                      omega
                    · exact h7 ⟨c4.1, c4.2.1, by omega⟩
                  · exact h6 ⟨c5.1, c5.2.1, by omega⟩
                have hmem2c : Y₂.conj.mem (swapBox p) := (conj_mem_iff Y₂ (swapBox p)).mpr hmem2
                have ⟨hdfix, hdfl, _, _⟩ :=
                  non_highlighted_fixed hd_a hd_b hd_r hd_c hd_m hmem2c hnh_dual
                exact ⟨hmem2, hdfix, hdfl⟩

private lemma ldMap_congr_mem {Y₁ Y₂ Z₁ Z₂ : YoungDiag} {a b p : ℕ × ℕ}
    (h1 : ∀ q, Y₁.mem q ↔ Z₁.mem q) (h2 : ∀ q, Y₂.mem q ↔ Z₂.mem q) :
    ldMap Y₁ Y₂ a b p = ldMap Z₁ Z₂ a b p := by
  have hr1 : ∀ i, Y₁.rowLen i = Z₁.rowLen i := rowLen_eq_of_mem_iff h1
  have hr2 : ∀ i, Y₂.rowLen i = Z₂.rowLen i := rowLen_eq_of_mem_iff h2
  have hc1 : ∀ j, Y₁.colLen j = Z₁.colLen j := colLen_eq_of_mem_iff h1
  have hc2 : ∀ j, Y₂.colLen j = Z₂.colLen j := colLen_eq_of_mem_iff h2
  unfold ldMap
  simp only [hr1, hr2, hc1, hc2]

private lemma conj_conj_mem (Y : YoungDiag) (p : ℕ × ℕ) :
    Y.conj.conj.mem p ↔ Y.mem p := by
  rw [conj_mem_iff, conj_mem_iff]
  rfl

private lemma ldMap_backward_props {Y₁ Y₂ : YoungDiag} {a b q : ℕ × ℕ}
    (ha : isInnerCorner Y₁ a) (hb : isOuterCorner Y₁ b) (hr : b.1 < a.1) (hc : a.2 < b.2)
    (hmove : ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b) (hq : Y₂.mem q) :
    let pre := swapBox (ldMap Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox q))
    Y₁.mem pre ∧ ldMap Y₁ Y₂ a b pre = q := by
  have ⟨hd_a, hd_b, hd_r, hd_c, hd_m⟩ := dual_setup ha hb hr hc hmove
  have hqc : Y₂.conj.mem (swapBox q) := (conj_mem_iff Y₂ (swapBox q)).mpr hq
  have ⟨hmem1c, hinv, _⟩ := ldMap_forward_props hd_a hd_b hd_r hd_c hd_m hqc
  have hmem1 : Y₁.mem (swapBox (ldMap Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox q))) :=
    (conj_mem_iff Y₁ _).mp hmem1c
  have hcongr := ldMap_congr_mem (conj_conj_mem Y₁) (conj_conj_mem Y₂)
    (a := a) (b := b) (p := swapBox (ldMap Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox q)))
  have hinv' : ldMap Y₁.conj.conj Y₂.conj.conj a b
      (swapBox (ldMap Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox q))) = q := by
    have := hinv
    simpa only [swapBox] using this
  exact ⟨hmem1, by rw [← hcongr, hinv']⟩

private lemma ldAction_props {Y₁ Y₂ : YoungDiag} {a b : ℕ × ℕ}
    (ha : isInnerCorner Y₁ a) (hb : isOuterCorner Y₁ b) (hr : b.1 < a.1) (hc : a.2 < b.2)
    (hmove : ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b)
    (L : ℕ × ℕ → HookKind) (p : ℕ × ℕ) (hp : Y₁.mem p) :
    ldAction Y₁ Y₂ a b L (ldMap Y₁ Y₂ a b p) =
      (if ldFlip Y₁ Y₂ a b p then (L p).flip else L p) ∧
    ldAction Y₂.conj Y₁.conj (swapBox b) (swapBox a)
      (fun q => ldAction Y₁ Y₂ a b L (swapBox q)) (swapBox p) = L p := by
  have ⟨_, hinv, hfl⟩ := ldMap_forward_props ha hb hr hc hmove hp
  have hact1 : ldAction Y₁ Y₂ a b L (ldMap Y₁ Y₂ a b p) =
      (if ldFlip Y₁ Y₂ a b p then (L p).flip else L p) := by
    unfold ldAction
    rw [hinv]
    rfl
  refine ⟨hact1, ?_⟩
  unfold ldAction
  have hcongr := ldMap_congr_mem (conj_conj_mem Y₁) (conj_conj_mem Y₂)
    (a := a) (b := b) (p := p)
  change (if ldFlip Y₂.conj Y₁.conj (swapBox b) (swapBox a)
      (swapBox (ldMap Y₁.conj.conj Y₂.conj.conj a b p))
    then (ldAction Y₁ Y₂ a b L (swapBox (swapBox (ldMap Y₁.conj.conj Y₂.conj.conj a b p)))).flip
    else ldAction Y₁ Y₂ a b L (swapBox (swapBox (ldMap Y₁.conj.conj Y₂.conj.conj a b p)))) = L p
  rw [hcongr]
  change (if ldFlip Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox (ldMap Y₁ Y₂ a b p))
    then (ldAction Y₁ Y₂ a b L (ldMap Y₁ Y₂ a b p)).flip
    else ldAction Y₁ Y₂ a b L (ldMap Y₁ Y₂ a b p)) = L p
  rw [hfl, hact1]
  cases ldFlip Y₁ Y₂ a b p with
  | false => rfl
  | true =>
    cases L p <;> rfl

private lemma unflipped_nonswap_hook {Y₁ Y₂ : YoungDiag} {a b p : ℕ × ℕ}
    (ha : isInnerCorner Y₁ a) (hb : isOuterCorner Y₁ b) (hr : b.1 < a.1) (hc : a.2 < b.2)
    (hmove : ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b)
    (hp : Y₁.mem p) (hnf : ldFlip Y₁ Y₂ a b p = false)
    (hnl : ¬ ((p.1 = a.1 ∨ p.1 = b.1) ∧ p.2 < a.2))
    (hnb : ¬ ((p.2 = a.2 ∨ p.2 = b.2) ∧ p.1 < b.1)) :
    armLen Y₂ (ldMap Y₁ Y₂ a b p) = armLen Y₁ p ∧
    legLen Y₂ (ldMap Y₁ Y₂ a b p) = legLen Y₁ p := by
  have hca := innerCorner_colLen ha
  have hrb := outerCorner_rowLen hb
  have hrow2 := rowLen_move ha hb hr hmove
  have hcol2 := colLen_move ha hb hc hmove
  have h1 : p ≠ (b.1, a.2) := by
    intro heq
    rw [heq] at hnf
    unfold ldFlip at hnf
    rw [if_pos rfl] at hnf
    cases hnf
  have h2 : ¬ (p.1 = a.1 ∧ p.2 < a.2) := fun ⟨h, hlt⟩ => hnl ⟨Or.inl h, hlt⟩
  have h3 : ¬ (p.1 = b.1 ∧ p.2 < a.2) := fun ⟨h, hlt⟩ => hnl ⟨Or.inr h, hlt⟩
  have h4 : ¬ (p.2 = a.2 ∧ p.1 < b.1) := fun ⟨h, hlt⟩ => hnb ⟨Or.inl h, hlt⟩
  have h5 : ¬ (p.2 = b.2 ∧ p.1 < b.1) := fun ⟨h, hlt⟩ => hnb ⟨Or.inr h, hlt⟩
  by_cases h6 : p.2 = a.2 ∧ b.1 < p.1 ∧ p.1 ≤ a.1
  · have hnfl : ¬ (Y₁.rowLen p.1 < Y₂.rowLen (p.1 - 1)) := by
      unfold ldFlip at hnf
      rw [if_neg h1, if_pos h6] at hnf
      exact of_decide_eq_false hnf
    have h6m : ldMap Y₁ Y₂ a b p = (p.1 - 1, a.2) := by
      unfold ldMap
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6, if_neg hnfl]
    rw [h6m]
    have hrow_eq : Y₂.rowLen (p.1 - 1) = Y₁.rowLen p.1 := by
      have hge : Y₁.rowLen p.1 ≤ Y₁.rowLen (p.1 - 1) := rowLen_anti_le Y₁ (by omega)
      have h2eq := hrow2 (p.1 - 1)
      have hne1 : p.1 - 1 ≠ a.1 := by omega
      by_cases h2b : p.1 - 1 = b.1
      · have hba : b.1 ≠ a.1 := by omega
        rw [h2b] at h2eq hge hnfl ⊢
        simp only [hba, ↓reduceIte] at h2eq
        omega
      · simp only [hne1, h2b, ↓reduceIte] at h2eq
        omega
    unfold armLen legLen
    rw [hrow_eq, hcol2 a.2]
    simp only [↓reduceIte]
    rw [h6.1, hca]
    exact ⟨rfl, by omega⟩
  · by_cases h7 : p.1 = b.1 ∧ a.2 < p.2 ∧ p.2 < b.2
    · have hnfl : ¬ (Y₂.colLen (p.2 + 1) < Y₁.colLen p.2) := by
        unfold ldFlip at hnf
        rw [if_neg h1, if_neg h6, if_pos h7] at hnf
        exact of_decide_eq_false hnf
      have h7m : ldMap Y₁ Y₂ a b p = (b.1, p.2 + 1) := by
        unfold ldMap
        rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7,
          if_neg hnfl]
      rw [h7m]
      have hcol_eq : Y₂.colLen (p.2 + 1) = Y₁.colLen p.2 := by
        have h2eq := hcol2 (p.2 + 1)
        have hne1 : p.2 + 1 ≠ a.2 := by omega
        by_cases h2b : p.2 + 1 = b.2
        · have hba : b.2 ≠ a.2 := by omega
          rw [h2b] at h2eq hnfl ⊢
          simp only [hba, ↓reduceIte] at h2eq
          have hmem_col : b.1 < Y₁.colLen p.2 := (lt_colLen_iff Y₁ b.1 p.2).mpr (by rw [← h7.1]; exact hp)
          omega
        · simp only [hne1, h2b, ↓reduceIte] at h2eq
          have hle : Y₁.colLen (p.2 + 1) ≤ Y₁.colLen p.2 := Y₁.conj.anti p.2
          omega
      unfold armLen legLen
      rw [hcol_eq, hrow2 b.1]
      have hne : b.1 ≠ a.1 := by omega
      simp only [hne, ↓reduceIte]
      rw [h7.1, hrb]
      exact ⟨by omega, rfl⟩
    · have hnh : ¬ isHighlighted a b p := by
        rintro (c1 | c2 | c3 | c4 | c5)
        · exact h1 c1
        · exact hnl c2
        · exact hnb c3
        · exact h6 c4
        · exact h7 c5
      have ⟨hfix, _, harm, hleg⟩ := non_highlighted_fixed ha hb hr hc hmove hp hnh
      rw [hfix]
      exact ⟨harm, hleg⟩

private lemma list_remove_one {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ l →
      ∃ l' : List α, l'.length + 1 = l.length ∧ ∀ x ∈ l, x ≠ a → x ∈ l' := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons b t ih =>
    intro h
    by_cases hba : b = a
    · subst hba
      refine ⟨t, rfl, ?_⟩
      intro x hx hne
      cases hx with
      | head => exact absurd rfl hne
      | tail _ hxt => exact hxt
    · have hat : a ∈ t := by
        cases h with
        | head => exact absurd rfl hba
        | tail _ ht => exact ht
      rcases ih hat with ⟨t', hlen, hmem⟩
      refine ⟨b :: t', by simp [hlen], ?_⟩
      intro x hx hne
      cases hx with
      | head => exact List.mem_cons_self ..
      | tail _ hxt => exact List.mem_cons_of_mem b (hmem x hxt hne)

private lemma nodup_length_le_of_subset {α : Type*} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro l₂ hnd hsub
    have ⟨hat, hndt⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    rcases list_remove_one a l₂ ha2 with ⟨l₂', hlen, hmem⟩
    have hsub' : ∀ x ∈ t, x ∈ l₂' := by
      intro x hxt
      have hne : x ≠ a := fun heq => hat (heq ▸ hxt)
      exact hmem x (hsub x (List.mem_cons_of_mem a hxt)) hne
    have hle := ih l₂' hndt hsub'
    simp only [List.length_cons]
    omega

private lemma length_eq_of_nodup_bij {α β : Type*} [DecidableEq α] [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (f : α → β) (g : β → α)
    (hnd1 : l₁.Nodup) (hnd2 : l₂.Nodup)
    (hf : ∀ x ∈ l₁, f x ∈ l₂) (hg : ∀ y ∈ l₂, g y ∈ l₁)
    (hgf : ∀ x ∈ l₁, g (f x) = x) (hfg : ∀ y ∈ l₂, f (g y) = y) :
    l₁.length = l₂.length := by
  have hnd_map1 : (l₁.map f).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd1]
    intro x hx y hy hxy
    have := congrArg g hxy
    rw [hgf x hx, hgf y hy] at this
    exact this
  have hle1 : l₁.length ≤ l₂.length := by
    rw [← List.length_map (f := f)]
    apply nodup_length_le_of_subset (l₁.map f) l₂ hnd_map1
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hf x hx
  have hnd_map2 : (l₂.map g).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd2]
    intro x hx y hy hxy
    have := congrArg f hxy
    rw [hfg x hx, hfg y hy] at this
    exact this
  have hle2 : l₂.length ≤ l₁.length := by
    rw [← List.length_map (f := g)]
    apply nodup_length_le_of_subset (l₂.map g) l₁ hnd_map2
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact hg y hy
  omega

private lemma filter_complement_length {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [List.filter, h] <;> omega

private lemma range_filter_gt_length (m : ℕ) :
    ∀ n, ((List.range n).filter (fun i => decide (m < i))).length = n - m - 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hmn : m < n
    · simp only [List.filter, decide_eq_true hmn, List.length_cons, List.length_nil]
      omega
    · simp only [List.filter, decide_eq_false hmn, List.length_nil]
      omega

private lemma flip_count_identity {Y₁ Y₂ : YoungDiag} {a b : ℕ × ℕ}
    (ha : isInnerCorner Y₁ a) (hb : isOuterCorner Y₁ b) (hr : b.1 < a.1) (hc : a.2 < b.2)
    (hmove : ∀ p, Y₂.mem p ↔ (Y₁.mem p ∧ p ≠ a) ∨ p = b) :
    countFlipsUp Y₁ Y₂ a b = countFlipsRight Y₁ Y₂ a b + 1 := by
  have hca := innerCorner_colLen ha
  have hrb := outerCorner_rowLen hb
  let upList := (List.range (a.1 + 1)).filter (fun i => decide (b.1 < i))
  let upFlips := upList.filter (fun i => ldFlip Y₁ Y₂ a b (i, a.2))
  let upNoFlips := upList.filter (fun i => !ldFlip Y₁ Y₂ a b (i, a.2))
  let rightFlips := (List.range b.2).filter (fun j =>
    decide (a.2 < j) && ldFlip Y₁ Y₂ a b (b.1, j))
  let srcA := upNoFlips.map (fun i => (i, a.2))
  let srcB := rightFlips.map (fun j => (b.1, j))
  let src := srcA ++ srcB
  let tgt := ((List.range a.1).filter (fun i => decide (b.1 < i))).map (fun i => (i, a.2))
  have hup_eq : countFlipsUp Y₁ Y₂ a b = upFlips.length := by
    unfold countFlipsUp upFlips upList
    rw [List.filter_filter]
    have hfun : (fun i => decide (b.1 < i) && ldFlip Y₁ Y₂ a b (i, a.2)) =
        (fun i => ldFlip Y₁ Y₂ a b (i, a.2) && decide (b.1 < i)) :=
      funext fun i => Bool.and_comm _ _
    rw [hfun]
  have hup_len : upList.length = a.1 - b.1 := by
    change ((List.range (a.1 + 1)).filter (fun i => decide (b.1 < i))).length = a.1 - b.1
    rw [range_filter_gt_length b.1 (a.1 + 1)]
    omega
  have hsum_up : upFlips.length + upNoFlips.length = a.1 - b.1 := by
    rw [filter_complement_length upList (fun i => ldFlip Y₁ Y₂ a b (i, a.2)), hup_len]
  have htgt_len : tgt.length = a.1 - b.1 - 1 := by
    change (((List.range a.1).filter (fun i => decide (b.1 < i))).map (fun i => (i, a.2))).length = _
    rw [List.length_map, range_filter_gt_length b.1 a.1]
  have hnd_srcA : srcA.Nodup := by
    refine List.Nodup.map (fun x y h => congrArg Prod.fst h) ?_
    exact List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range)
  have hnd_srcB : srcB.Nodup := by
    refine List.Nodup.map (fun x y h => congrArg Prod.snd h) ?_
    exact List.Nodup.filter _ List.nodup_range
  have hnd_src : src.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_srcA, hnd_srcB, ?_⟩
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
    have hi1 := (List.mem_filter.mp (List.mem_filter.mp hi).1).2
    have hbi : b.1 < i := of_decide_eq_true hi1
    have hfst := congrArg Prod.fst hxy
    dsimp only at hfst
    omega
  have hnd_tgt : tgt.Nodup := by
    refine List.Nodup.map (fun x y h => congrArg Prod.fst h) ?_
    exact List.Nodup.filter _ List.nodup_range
  let f : ℕ × ℕ → ℕ × ℕ := ldMap Y₁ Y₂ a b
  let g : ℕ × ℕ → ℕ × ℕ := fun q => swapBox (ldMap Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox q))
  have hmem_src_Y1 : ∀ x ∈ src, Y₁.mem x := by
    intro x hx
    rcases List.mem_append.mp hx with hxA | hxB
    · rcases List.mem_map.mp hxA with ⟨i, hi, rfl⟩
      have hi1 := List.mem_filter.mp (List.mem_filter.mp hi).1
      have hil : i < a.1 + 1 := List.mem_range.mp hi1.1
      change a.2 < Y₁.rowLen i
      rw [← lt_colLen_iff, hca]
      exact hil
    · rcases List.mem_map.mp hxB with ⟨j, hj, rfl⟩
      have hjl : j < b.2 := List.mem_range.mp (List.mem_filter.mp hj).1
      change j < Y₁.rowLen b.1
      rw [hrb]
      exact hjl
  have hmem_tgt_Y2 : ∀ y ∈ tgt, Y₂.mem y := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩
    have hil : i < a.1 := List.mem_range.mp (List.mem_filter.mp hi).1
    change a.2 < Y₂.rowLen i
    rw [← lt_colLen_iff, colLen_move ha hb hc hmove a.2]
    simp only [↓reduceIte]
    exact hil
  have hf_mem : ∀ x ∈ src, f x ∈ tgt := by
    intro x hx
    rcases List.mem_append.mp hx with hxA | hxB
    · rcases List.mem_map.mp hxA with ⟨i, hi, rfl⟩
      have hi_f := List.mem_filter.mp hi
      have hi1 := List.mem_filter.mp hi_f.1
      have hil : i < a.1 + 1 := List.mem_range.mp hi1.1
      have hbi : b.1 < i := of_decide_eq_true hi1.2
      have hnf : ldFlip Y₁ Y₂ a b (i, a.2) = false := by
        cases h : ldFlip Y₁ Y₂ a b (i, a.2) with
        | false => rfl
        | true =>
          have := hi_f.2
          rw [h] at this
          cases this
      have h1 : (i, a.2) ≠ (b.1, a.2) := by
        intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
      have h6 : a.2 = a.2 ∧ b.1 < i ∧ i ≤ a.1 := ⟨rfl, hbi, by omega⟩
      have hnfl : ¬ (Y₁.rowLen i < Y₂.rowLen (i - 1)) := by
        unfold ldFlip at hnf
        rw [if_neg h1, if_pos h6] at hnf
        exact of_decide_eq_false hnf
      have hfx : f (i, a.2) = (i - 1, a.2) := by
        unfold f ldMap
        rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos h6, if_neg hnfl]
      rw [hfx]
      have hbi1 : b.1 < i - 1 := by
        by_cases heq : i - 1 = b.1
        · exfalso
          have hle := rowLen_anti_le Y₁ (Nat.le_of_lt hbi)
          have h2b := rowLen_move ha hb hr hmove b.1
          have hne : b.1 ≠ a.1 := by omega
          simp only [hne, ↓reduceIte] at h2b
          rw [heq, h2b] at hnfl
          omega
        · omega
      exact List.mem_map.mpr ⟨i - 1, List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega), decide_eq_true hbi1⟩, rfl⟩
    · rcases List.mem_map.mp hxB with ⟨j, hj, rfl⟩
      have hj_f := List.mem_filter.mp hj
      have hjl : j < b.2 := List.mem_range.mp hj_f.1
      have hband := Bool.and_eq_true_iff.mp hj_f.2
      have haj : a.2 < j := of_decide_eq_true hband.1
      have hfl_b : ldFlip Y₁ Y₂ a b (b.1, j) = true := hband.2
      have h1 : (b.1, j) ≠ (b.1, a.2) := by
        intro heq; have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
      have h6 : ¬ (j = a.2 ∧ b.1 < b.1 ∧ b.1 ≤ a.1) := by omega
      have h7 : b.1 = b.1 ∧ a.2 < j ∧ j < b.2 := ⟨rfl, haj, hjl⟩
      have hfl : Y₂.colLen (j + 1) < Y₁.colLen j := by
        unfold ldFlip at hfl_b
        rw [if_neg h1, if_neg h6, if_pos h7] at hfl_b
        exact of_decide_eq_true hfl_b
      have hfx : f (b.1, j) = (Y₁.colLen j - 1, a.2) := by
        unfold f ldMap
        rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg h6, if_pos h7, if_pos hfl]
      rw [hfx]
      have hcol1_le : Y₁.colLen j ≤ a.1 := by
        by_cases hlt : a.1 < Y₁.colLen j
        · have := (lt_colLen_iff Y₁ a.1 j).mp hlt
          have hra := innerCorner_rowLen ha
          omega
        · omega
      have hcol2_ge : b.1 + 1 ≤ Y₂.colLen (j + 1) := by
        by_cases hjb : j + 1 = b.2
        · rw [hjb, colLen_move ha hb hc hmove b.2]
          have hne : b.2 ≠ a.2 := by omega
          simp only [hne, ↓reduceIte]
          omega
        · have hne1 : j + 1 ≠ a.2 := by omega
          rw [colLen_move ha hb hc hmove (j + 1)]
          simp only [hne1, hjb, ↓reduceIte]
          have := (lt_colLen_iff Y₁ b.1 (j + 1)).mpr (by rw [hrb]; omega)
          omega
      exact List.mem_map.mpr ⟨Y₁.colLen j - 1, List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega), decide_eq_true (by omega)⟩, rfl⟩
  have hg_mem : ∀ y ∈ tgt, g y ∈ src := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩
    have hi_f := List.mem_filter.mp hi
    have hil : i < a.1 := List.mem_range.mp hi_f.1
    have hbi : b.1 < i := of_decide_eq_true hi_f.2
    have hgy_unfold : g (i, a.2) =
        if Y₁.rowLen (i + 1) < Y₂.rowLen i then (b.1, Y₂.rowLen i - 1) else (i + 1, a.2) := by
      unfold g ldMap swapBox
      have g1 : ¬ ((a.2, i) = (a.2, b.1)) := by
        intro heq; have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
      rw [if_neg g1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, hbi, hil⟩]
      rw [colLen_conj, colLen_conj]
      by_cases hcmp : Y₁.rowLen (i + 1) < Y₂.rowLen i
      · rw [if_pos hcmp, if_pos hcmp]
      · rw [if_neg hcmp, if_neg hcmp]
    rw [hgy_unfold]
    by_cases hcmp : Y₁.rowLen (i + 1) < Y₂.rowLen i
    · rw [if_pos hcmp]
      apply List.mem_append_right
      set j := Y₂.rowLen i - 1
      have hj_row1 : Y₂.rowLen i = Y₁.rowLen i := by
        rw [rowLen_move ha hb hr hmove i]
        have hne1 : i ≠ a.1 := by omega
        have hne2 : i ≠ b.1 := by omega
        simp only [hne1, hne2, ↓reduceIte]
      have hj_gt : a.2 < j := by
        have hle := rowLen_anti_le Y₁ (show i + 1 ≤ a.1 by omega)
        have hra := innerCorner_rowLen ha
        omega
      have hj_lt : j < b.2 := by
        have hle := rowLen_anti_le Y₁ (Nat.le_of_lt hbi)
        omega
      have hfl_j : ldFlip Y₁ Y₂ a b (b.1, j) = true := by
        have h1 : (b.1, j) ≠ (b.1, a.2) := by
          intro heq; have hsnd := congrArg Prod.snd heq; dsimp only at hsnd; omega
        have h6 : ¬ (j = a.2 ∧ b.1 < b.1 ∧ b.1 ≤ a.1) := by omega
        have h7 : b.1 = b.1 ∧ a.2 < j ∧ j < b.2 := ⟨rfl, hj_gt, hj_lt⟩
        unfold ldFlip
        rw [if_neg h1, if_neg h6, if_pos h7]
        apply decide_eq_true
        dsimp only
        have hcol1_j : i < Y₁.colLen j := (lt_colLen_iff Y₁ i j).mpr (by omega)
        have hcol2_j1 : Y₂.colLen (j + 1) ≤ i := by
          by_cases hlt : i < Y₂.colLen (j + 1)
          · have := (lt_colLen_iff Y₂ i (j + 1)).mp hlt
            omega
          · omega
        omega
      exact List.mem_map.mpr ⟨j, List.mem_filter.mpr
        ⟨List.mem_range.mpr hj_lt, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hj_gt, hfl_j⟩⟩, rfl⟩
    · rw [if_neg hcmp]
      apply List.mem_append_left
      have hnf : ldFlip Y₁ Y₂ a b (i + 1, a.2) = false := by
        have h1 : (i + 1, a.2) ≠ (b.1, a.2) := by
          intro heq; have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
        have h6 : a.2 = a.2 ∧ b.1 < i + 1 ∧ i + 1 ≤ a.1 := ⟨rfl, by omega, by omega⟩
        unfold ldFlip
        rw [if_neg h1, if_pos h6]
        simp only [Nat.add_sub_cancel]
        exact decide_eq_false hcmp
      exact List.mem_map.mpr ⟨i + 1, List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (by omega)⟩,
          by simp [hnf]⟩, rfl⟩
  have hgf : ∀ x ∈ src, g (f x) = x := by
    intro x hx
    have ⟨_, hinv, _⟩ := ldMap_forward_props ha hb hr hc hmove (hmem_src_Y1 x hx)
    change swapBox (ldMap Y₂.conj Y₁.conj (swapBox b) (swapBox a) (swapBox (ldMap Y₁ Y₂ a b x))) = x
    rw [hinv]
    rfl
  have hfg : ∀ y ∈ tgt, f (g y) = y := by
    intro y hy
    exact (ldMap_backward_props ha hb hr hc hmove (hmem_tgt_Y2 y hy)).2
  have hbij := length_eq_of_nodup_bij f g hnd_src hnd_tgt hf_mem hg_mem hgf hfg
  have hsrc_len : src.length = upNoFlips.length + countFlipsRight Y₁ Y₂ a b := by
    change (srcA ++ srcB).length = _
    rw [List.length_append, List.length_map, List.length_map]
    rfl
  rw [hsrc_len, htgt_len] at hbij
  rw [hup_eq]
  omega

private lemma example_222_to_321 :
    ∀ q, diag321.mem q →
      ldAction diag222 diag321 (2, 1) (0, 2) exampleLabel222 q = exampleLabel321 q := by
  intro ⟨i, j⟩ hq
  change j < (if i < 3 then 3 - i else 0) at hq
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    by_cases hlt : i < 3
    · omega
    · simp only [hlt, ↓reduceIte] at hq; omega
  rcases hi with rfl | rfl | rfl
  · simp only [show (0 : ℕ) < 3 by omega, ↓reduceIte] at hq
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl <;> rfl
  · simp only [show (1 : ℕ) < 3 by omega, ↓reduceIte] at hq
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> rfl
  · simp only [show (2 : ℕ) < 3 by omega, ↓reduceIte] at hq
    have hj : j = 0 := by omega
    subst hj
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_496347.main := by
  refine ⟨?_, example_222_to_321⟩
  intro Y₁ a b ha hb hr hc
  refine ⟨exists_moveBox Y₁ a b ha hb hr, ?_⟩
  intro Y₂ hmove
  refine ⟨pivot_jackHook ha hb hr hc hmove,
    fun p hp hnh => non_highlighted_fixed ha hb hr hc hmove hp hnh,
    fun p hp => ldMap_forward_props ha hb hr hc hmove hp,
    fun q hq => ldMap_backward_props ha hb hr hc hmove hq,
    fun L p hp => ldAction_props ha hb hr hc hmove L p hp,
    fun p hp hnf hnl hnb => unflipped_nonswap_hook ha hb hr hc hmove hp hnf hnl hnb,
    flip_count_identity ha hb hr hc hmove⟩
