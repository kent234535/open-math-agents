import OMAStatements.S_mo_260002

/-!
# Proof of `mo-260002`: Rabin's Infinite Binary Tree Automata

We prove all six parts of `OMA.S_mo_260002.main`:
1. Constructive finite fixed-point decision procedure for Büchi tree automaton emptiness
   (Rabin's Theorem 1.6);
2. Rabin's Regular Tree Basis Theorem via memoryless rank-decreasing strategy extraction;
3. Closure of nondeterministic Büchi tree languages under union;
4. Closure under intersection via the 1-bit alternation product construction;
5. Closure under alphabet projection;
6. Complementation and determinization obstruction for deterministic Büchi tree automata
   witnessed by `L_{∃1}`.
-/

namespace OMA.S_mo_260002

/-! ## Section 1: Finite Boolean Search, Counting, and Chain Stabilization -/

private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ (u : List α) (b : α), P u → P (u ++ [b])) :
    ∀ w : List α, P w := by
  have hsplit : ∀ (xs : List α) (k : Nat), xs.length = k + 1 →
      ∃ u b, xs = u ++ [b] ∧ u.length = k := by
    intro xs
    induction xs with
    | nil => intro k h; cases h
    | cons x rest ihr =>
      intro k hlen
      cases rest with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hlen
        have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨[], x, rfl, rfl⟩
      | cons y ys =>
        simp only [List.length_cons] at hlen
        have hk_pos : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rcases hk_pos with ⟨k', hk'⟩
        subst hk'
        rcases ihr k' (by simp only [List.length_cons]; omega) with ⟨u, b, heq, hulen⟩
        exact ⟨x :: u, b, by rw [heq]; rfl, by simp only [List.length_cons, hulen]⟩
  intro w
  suffices h : ∀ n (l : List α), l.length = n → P l from h w.length w rfl
  intro n
  induction n with
  | zero =>
    intro l hl
    have h0 : l = [] := List.eq_nil_of_length_eq_zero hl
    rw [h0]; exact hnil
  | succ m ih =>
    intro l hl
    rcases hsplit l m hl with ⟨u, b, heq, hulen⟩
    rw [heq]
    exact hsnoc u b (ih u hulen)

private def finAny : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | k + 1, p =>
    p ⟨k, Nat.lt_succ_self k⟩ ||
    finAny k (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem finAny_eq_true (n : Nat) (p : Fin n → Bool) :
    finAny n p = true ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · intro ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    simp only [finAny, Bool.or_eq_true]
    constructor
    · intro h
      rcases h with hlast | hrest
      · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
      · rcases (ih _).mp hrest with ⟨i, hi⟩
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    · intro ⟨i, hi⟩
      by_cases hlast : i.val = k
      · left
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
        rw [← heq]; exact hi
      · right
        have hlt : i.val < k := by omega
        exact (ih _).mpr ⟨⟨i.val, hlt⟩, hi⟩

private def finFind : (n : Nat) → (p : Fin n → Bool) → finAny n p = true →
    { i : Fin n // p i = true }
  | 0, _, h => by cases h
  | k + 1, p, h =>
    if hl : p ⟨k, Nat.lt_succ_self k⟩ = true then
      ⟨⟨k, Nat.lt_succ_self k⟩, hl⟩
    else
      have hrest : finAny k (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true := by
        simp only [finAny, Bool.or_eq_true] at h
        rcases h with h1 | h2
        · exact absurd h1 hl
        · exact h2
      let r := finFind k (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hrest
      ⟨⟨r.val.val, Nat.lt_succ_of_lt r.val.isLt⟩, r.property⟩

private def finCount : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | k + 1, p =>
    (if p ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) +
    finCount k (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem finCount_le (n : Nat) (p : Fin n → Bool) : finCount n p ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [finCount]
    have hrest := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    cases p ⟨k, Nat.lt_succ_self k⟩ <;> simp <;> omega

private theorem finCount_mono (n : Nat) (p q : Fin n → Bool)
    (h : ∀ i, p i = true → q i = true) : finCount n p ≤ finCount n q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [finCount]
    have hrest := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
    have hlast := h ⟨k, Nat.lt_succ_self k⟩
    cases hp : p ⟨k, Nat.lt_succ_self k⟩ <;> cases hq : q ⟨k, Nat.lt_succ_self k⟩
    · simp; omega
    · simp; omega
    · exact absurd (hlast hp) (by rw [hq]; decide)
    · simp; omega

private theorem finCount_lt_of_strict (n : Nat) (p q : Fin n → Bool)
    (h : ∀ i, p i = true → q i = true) (i0 : Fin n)
    (hp : p i0 = false) (hq : q i0 = true) : finCount n p < finCount n q := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [finCount]
    have hrest_mono := finCount_mono k
      (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
    by_cases hlast : i0.val = k
    · have heq : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      rw [heq] at hp hq
      rw [hp, hq]
      simp; omega
    · have hlt : i0.val < k := by omega
      have hrest_lt := ih
        (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
        ⟨i0.val, hlt⟩ hp hq
      have htop := h ⟨k, Nat.lt_succ_self k⟩
      cases hp' : p ⟨k, Nat.lt_succ_self k⟩ <;> cases hq' : q ⟨k, Nat.lt_succ_self k⟩
      · simp; omega
      · simp; omega
      · exact absurd (htop hp') (by rw [hq']; decide)
      · simp; omega

private def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFn f k x)

private theorem iterFn_eq_of_step {n : Nat} (f : (Fin n → Bool) → (Fin n → Bool))
    (s0 : Fin n → Bool) (k : Nat) (h : ∀ i, iterFn f (k + 1) s0 i = iterFn f k s0 i) :
    ∀ m i, k ≤ m → iterFn f m s0 i = iterFn f k s0 i := by
  have heq : iterFn f (k + 1) s0 = iterFn f k s0 := funext h
  intro m
  induction m with
  | zero =>
    intro i hm
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ r ih =>
    intro i hr
    by_cases hkr : k = r + 1
    · subst hkr; rfl
    · have hle : k ≤ r := by omega
      have hfr : iterFn f r s0 = iterFn f k s0 := funext (fun j => ih j hle)
      change f (iterFn f r s0) i = iterFn f k s0 i
      rw [hfr]
      exact h i

private theorem iterFn_inc_stabilizes {n : Nat} (f : (Fin n → Bool) → (Fin n → Bool))
    (hf : ∀ p q, (∀ i, p i = true → q i = true) → ∀ i, f p i = true → f q i = true)
    (s0 : Fin n → Bool) (hinc0 : ∀ i, s0 i = true → f s0 i = true) :
    ∀ i, iterFn f (n + 1) s0 i = iterFn f n s0 i := by
  have hstep_le : ∀ k i, iterFn f k s0 i = true → iterFn f (k + 1) s0 i = true := by
    intro k
    induction k with
    | zero => exact hinc0
    | succ m ih => exact hf _ _ ih
  have hbound : ∀ m, (∀ k < m, ∃ i, iterFn f k s0 i = false ∧ iterFn f (k + 1) s0 i = true) →
      m ≤ finCount n (iterFn f m s0) := by
    intro m
    induction m with
    | zero => intro _; omega
    | succ r ih =>
      intro hall
      have hr := ih (fun k hk => hall k (Nat.lt_succ_of_lt hk))
      rcases hall r (Nat.lt_succ_self r) with ⟨i0, h0, h1⟩
      have hlt := finCount_lt_of_strict n (iterFn f r s0) (iterFn f (r + 1) s0)
        (hstep_le r) i0 h0 h1
      omega
  have hex : ∃ k, k ≤ n ∧ ∀ i, iterFn f (k + 1) s0 i = iterFn f k s0 i := by
    by_cases hall : ∀ k < n + 1, ∃ i, iterFn f k s0 i = false ∧ iterFn f (k + 1) s0 i = true
    · exfalso
      have h1 := hbound (n + 1) hall
      have h2 := finCount_le n (iterFn f (n + 1) s0)
      omega
    · have hfind : ∀ m, (¬ ∀ k < m, ∃ i, iterFn f k s0 i = false ∧ iterFn f (k + 1) s0 i = true) →
          ∃ k, k < m ∧ ∀ i, iterFn f (k + 1) s0 i = iterFn f k s0 i := by
        intro m
        induction m with
        | zero => intro h; exfalso; exact h (fun k hk => absurd hk (Nat.not_lt_zero k))
        | succ r ih =>
          intro hnot
          by_cases hlast : finAny n (fun i => !(iterFn f r s0 i) && iterFn f (r + 1) s0 i) = true
          · have hlast' : ∃ i, iterFn f r s0 i = false ∧ iterFn f (r + 1) s0 i = true := by
              rcases (finAny_eq_true n _).mp hlast with ⟨i, hi⟩
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
              exact ⟨i, hi.1, hi.2⟩
            have hnotr : ¬ ∀ k < r, ∃ i, iterFn f k s0 i = false ∧ iterFn f (k + 1) s0 i = true := by
              intro hprev
              apply hnot
              intro k hk
              by_cases hkr : k = r
              · subst hkr; exact hlast'
              · exact hprev k (by omega)
            rcases ih hnotr with ⟨k, hkr, hk⟩
            exact ⟨k, Nat.lt_succ_of_lt hkr, hk⟩
          · refine ⟨r, Nat.lt_succ_self r, fun i => ?_⟩
            cases h0 : iterFn f r s0 i with
            | true => exact hstep_le r i h0
            | false =>
              cases h1 : iterFn f (r + 1) s0 i with
              | false => rfl
              | true =>
                exfalso
                apply hlast
                exact (finAny_eq_true n _).mpr ⟨i, by simp [h0, h1]⟩
      rcases hfind (n + 1) hall with ⟨k, hkn, hk⟩
      exact ⟨k, by omega, hk⟩
  rcases hex with ⟨k, hkn, hk⟩
  intro i
  rw [iterFn_eq_of_step f s0 k hk (n + 1) i (by omega),
      iterFn_eq_of_step f s0 k hk n i hkn]

private theorem iterFn_dec_stabilizes {n : Nat} (f : (Fin n → Bool) → (Fin n → Bool))
    (hf : ∀ p q, (∀ i, p i = true → q i = true) → ∀ i, f p i = true → f q i = true)
    (s0 : Fin n → Bool) (hdec0 : ∀ i, f s0 i = true → s0 i = true) :
    ∀ i, iterFn f (n + 1) s0 i = iterFn f n s0 i := by
  have hstep_ge : ∀ k i, iterFn f (k + 1) s0 i = true → iterFn f k s0 i = true := by
    intro k
    induction k with
    | zero => exact hdec0
    | succ m ih => exact hf _ _ ih
  have hbound : ∀ m, (∀ k < m, ∃ i, iterFn f (k + 1) s0 i = false ∧ iterFn f k s0 i = true) →
      finCount n (iterFn f m s0) + m ≤ finCount n s0 := by
    intro m
    induction m with
    | zero => intro _; simp only [iterFn]; omega
    | succ r ih =>
      intro hall
      have hr := ih (fun k hk => hall k (Nat.lt_succ_of_lt hk))
      rcases hall r (Nat.lt_succ_self r) with ⟨i0, h1, h0⟩
      have hlt := finCount_lt_of_strict n (iterFn f (r + 1) s0) (iterFn f r s0)
        (hstep_ge r) i0 h1 h0
      omega
  have hex : ∃ k, k ≤ n ∧ ∀ i, iterFn f (k + 1) s0 i = iterFn f k s0 i := by
    by_cases hall : ∀ k < n + 1, ∃ i, iterFn f (k + 1) s0 i = false ∧ iterFn f k s0 i = true
    · exfalso
      have h1 := hbound (n + 1) hall
      have h2 := finCount_le n s0
      omega
    · have hfind : ∀ m, (¬ ∀ k < m, ∃ i, iterFn f (k + 1) s0 i = false ∧ iterFn f k s0 i = true) →
          ∃ k, k < m ∧ ∀ i, iterFn f (k + 1) s0 i = iterFn f k s0 i := by
        intro m
        induction m with
        | zero => intro h; exfalso; exact h (fun k hk => absurd hk (Nat.not_lt_zero k))
        | succ r ih =>
          intro hnot
          by_cases hlast : finAny n (fun i => !(iterFn f (r + 1) s0 i) && iterFn f r s0 i) = true
          · have hlast' : ∃ i, iterFn f (r + 1) s0 i = false ∧ iterFn f r s0 i = true := by
              rcases (finAny_eq_true n _).mp hlast with ⟨i, hi⟩
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
              exact ⟨i, hi.1, hi.2⟩
            have hnotr : ¬ ∀ k < r, ∃ i, iterFn f (k + 1) s0 i = false ∧ iterFn f k s0 i = true := by
              intro hprev
              apply hnot
              intro k hk
              by_cases hkr : k = r
              · subst hkr; exact hlast'
              · exact hprev k (by omega)
            rcases ih hnotr with ⟨k, hkr, hk⟩
            exact ⟨k, Nat.lt_succ_of_lt hkr, hk⟩
          · refine ⟨r, Nat.lt_succ_self r, fun i => ?_⟩
            cases h1 : iterFn f (r + 1) s0 i with
            | true => exact (hstep_ge r i h1).symm
            | false =>
              cases h0 : iterFn f r s0 i with
              | false => rfl
              | true =>
                exfalso
                apply hlast
                exact (finAny_eq_true n _).mpr ⟨i, by simp [h0, h1]⟩
      rcases hfind (n + 1) hall with ⟨k, hkn, hk⟩
      exact ⟨k, by omega, hk⟩
  rcases hex with ⟨k, hkn, hk⟩
  intro i
  rw [iterFn_eq_of_step f s0 k hk (n + 1) i (by omega),
      iterFn_eq_of_step f s0 k hk n i hkn]

/-! ## Section 2: Emptiness Decision Procedure and Regular Tree Basis (Parts 1 & 2) -/

private def hasTrans (A : BuchiTreeAuto) (q : Fin A.numStates)
    (P : Fin A.numStates → Bool) : Bool :=
  finAny A.numAlpha (fun a =>
    finAny A.numStates (fun qL =>
      finAny A.numStates (fun qR =>
        A.delta q a qL qR && P qL && P qR)))

private theorem hasTrans_eq_true (A : BuchiTreeAuto) (q : Fin A.numStates)
    (P : Fin A.numStates → Bool) :
    hasTrans A q P = true ↔
      ∃ (a : Fin A.numAlpha) (qL qR : Fin A.numStates),
        A.delta q a qL qR = true ∧ P qL = true ∧ P qR = true := by
  unfold hasTrans
  rw [finAny_eq_true]
  constructor
  · intro ⟨a, ha⟩
    rw [finAny_eq_true] at ha
    rcases ha with ⟨qL, hL⟩
    rw [finAny_eq_true] at hL
    rcases hL with ⟨qR, hR⟩
    simp only [Bool.and_eq_true] at hR
    exact ⟨a, qL, qR, hR.1.1, hR.1.2, hR.2⟩
  · intro ⟨a, qL, qR, hd, hL, hR⟩
    refine ⟨a, (finAny_eq_true _ _).mpr ⟨qL, (finAny_eq_true _ _).mpr ⟨qR, ?_⟩⟩⟩
    simp [hd, hL, hR]

private theorem hasTrans_mono (A : BuchiTreeAuto) (q : Fin A.numStates)
    (P Q : Fin A.numStates → Bool) (h : ∀ x, P x = true → Q x = true) :
    hasTrans A q P = true → hasTrans A q Q = true := by
  intro ht
  rcases (hasTrans_eq_true A q P).mp ht with ⟨a, qL, qR, hd, hL, hR⟩
  exact (hasTrans_eq_true A q Q).mpr ⟨a, qL, qR, hd, h qL hL, h qR hR⟩

private def findTrans (A : BuchiTreeAuto) (q : Fin A.numStates)
    (P : Fin A.numStates → Bool) (h : hasTrans A q P = true) :
    { t : Fin A.numAlpha × Fin A.numStates × Fin A.numStates //
      A.delta q t.1 t.2.1 t.2.2 = true ∧ P t.2.1 = true ∧ P t.2.2 = true } :=
  let ra := finFind A.numAlpha _ h
  let rL := finFind A.numStates _ ra.property
  let rR := finFind A.numStates _ rL.property
  ⟨(ra.val, rL.val, rR.val), by
    have hp := rR.property
    simp only [Bool.and_eq_true] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩⟩

private def reachFStep (A : BuchiTreeAuto) (S P : Fin A.numStates → Bool)
    (q : Fin A.numStates) : Bool :=
  P q || (S q && hasTrans A q P)

private theorem reachFStep_mono (A : BuchiTreeAuto) (S : Fin A.numStates → Bool)
    (P Q : Fin A.numStates → Bool) (h : ∀ x, P x = true → Q x = true) :
    ∀ q, reachFStep A S P q = true → reachFStep A S Q q = true := by
  intro q hq
  simp only [reachFStep, Bool.or_eq_true, Bool.and_eq_true] at hq ⊢
  rcases hq with hp | ⟨hS, ht⟩
  · exact Or.inl (h q hp)
  · exact Or.inr ⟨hS, hasTrans_mono A q P Q h ht⟩

private def reachFIter (A : BuchiTreeAuto) (S : Fin A.numStates → Bool) (k : Nat) :
    Fin A.numStates → Bool :=
  iterFn (reachFStep A S) k (fun q => S q && A.acc q)

private def reachF (A : BuchiTreeAuto) (S : Fin A.numStates → Bool) :
    Fin A.numStates → Bool :=
  reachFIter A S A.numStates

private theorem reachFIter_sub_S (A : BuchiTreeAuto) (S : Fin A.numStates → Bool) (k : Nat) :
    ∀ q, reachFIter A S k q = true → S q = true := by
  induction k with
  | zero =>
    intro q hq
    simp only [reachFIter, iterFn, Bool.and_eq_true] at hq
    exact hq.1
  | succ m ih =>
    intro q hq
    simp only [reachFIter, iterFn, reachFStep, Bool.or_eq_true, Bool.and_eq_true] at hq
    rcases hq with hp | ⟨hS, _⟩
    · exact ih q hp
    · exact hS

private theorem reachFIter_mono_k (A : BuchiTreeAuto) (S : Fin A.numStates → Bool)
    (k1 k2 : Nat) (h : k1 ≤ k2) :
    ∀ q, reachFIter A S k1 q = true → reachFIter A S k2 q = true := by
  induction h with
  | refl => intro _ hq; exact hq
  | step _ ih =>
    intro q hq
    simp only [reachFIter, iterFn, reachFStep, Bool.or_eq_true]
    exact Or.inl (ih q hq)

private theorem reachF_fixed (A : BuchiTreeAuto) (S : Fin A.numStates → Bool) :
    ∀ q, reachFStep A S (reachF A S) q = reachF A S q :=
  iterFn_inc_stabilizes (reachFStep A S) (reachFStep_mono A S)
    (fun q => S q && A.acc q)
    (fun q hq => by simp only [reachFStep, Bool.or_eq_true]; exact Or.inl hq)

private theorem reachF_mono_S (A : BuchiTreeAuto) (S1 S2 : Fin A.numStates → Bool)
    (h : ∀ q, S1 q = true → S2 q = true) :
    ∀ q, reachF A S1 q = true → reachF A S2 q = true := by
  have hiter : ∀ k q, reachFIter A S1 k q = true → reachFIter A S2 k q = true := by
    intro k
    induction k with
    | zero =>
      intro q hq
      simp only [reachFIter, iterFn, Bool.and_eq_true] at hq ⊢
      exact ⟨h q hq.1, hq.2⟩
    | succ m ih =>
      intro q hq
      simp only [reachFIter, iterFn, reachFStep, Bool.or_eq_true, Bool.and_eq_true] at hq ⊢
      rcases hq with hp | ⟨hS, ht⟩
      · exact Or.inl (ih q hp)
      · exact Or.inr ⟨h q hS, hasTrans_mono A q _ _ ih ht⟩
  exact hiter A.numStates

private def liveStep (A : BuchiTreeAuto) (S : Fin A.numStates → Bool)
    (q : Fin A.numStates) : Bool :=
  S q && hasTrans A q (reachF A S)

private theorem liveStep_mono (A : BuchiTreeAuto) (S1 S2 : Fin A.numStates → Bool)
    (h : ∀ q, S1 q = true → S2 q = true) :
    ∀ q, liveStep A S1 q = true → liveStep A S2 q = true := by
  intro q hq
  simp only [liveStep, Bool.and_eq_true] at hq ⊢
  exact ⟨h q hq.1, hasTrans_mono A q _ _ (reachF_mono_S A S1 S2 h) hq.2⟩

private def liveIter (A : BuchiTreeAuto) (k : Nat) : Fin A.numStates → Bool :=
  iterFn (liveStep A) k (fun _ => true)

private def liveSet (A : BuchiTreeAuto) : Fin A.numStates → Bool :=
  liveIter A A.numStates

private theorem liveSet_fixed (A : BuchiTreeAuto) :
    ∀ q, liveStep A (liveSet A) q = liveSet A q :=
  iterFn_dec_stabilizes (liveStep A) (liveStep_mono A)
    (fun _ => true) (fun _ _ => rfl)

private def decideNonEmpty (A : BuchiTreeAuto) : Bool :=
  finAny A.numStates (fun q => A.init q && liveSet A q)

private def minRankStep (A : BuchiTreeAuto) (W : Fin A.numStates → Bool)
    (q : Fin A.numStates) : (k : Nat) → reachFIter A W k q = true →
    A.acc q = false →
    { r : Nat // r < k ∧ hasTrans A q (reachFIter A W r) = true }
  | 0, hk, hna => by
    exfalso
    simp only [reachFIter, iterFn, Bool.and_eq_true] at hk
    rw [hk.2] at hna; cases hna
  | k + 1, hk, hna =>
    if hprev : reachFIter A W k q = true then
      let res := minRankStep A W q k hprev hna
      ⟨res.val, Nat.lt_succ_of_lt res.property.1, res.property.2⟩
    else
      ⟨k, Nat.lt_succ_self k, by
        simp only [reachFIter, iterFn, reachFStep, Bool.or_eq_true, Bool.and_eq_true] at hk
        rcases hk with hp | ⟨_, ht⟩
        · exact absurd hp hprev
        · exact ht⟩

private def strategyStep (A : BuchiTreeAuto) (q0 : Fin A.numStates) (a0 : Fin A.numAlpha)
    (q : Fin A.numStates) : Fin A.numAlpha × Fin A.numStates × Fin A.numStates :=
  let W := liveSet A
  if hW : W q = true then
    if hR : reachF A W q = true then
      if hAcc : A.acc q = true then
        have htr : hasTrans A q (reachF A W) = true := by
          have hfx := liveSet_fixed A q
          have hW' : liveSet A q = true := hW
          rw [hW'] at hfx
          simp only [liveStep, Bool.and_eq_true] at hfx
          exact hfx.2
        (findTrans A q (reachF A W) htr).val
      else
        have hna : A.acc q = false := by cases h : A.acc q <;> simp_all
        let mr := minRankStep A W q A.numStates hR hna
        (findTrans A q (reachFIter A W mr.val) mr.property.2).val
    else
      have htr : hasTrans A q (reachF A W) = true := by
        have hfx := liveSet_fixed A q
        have hW' : liveSet A q = true := hW
        rw [hW'] at hfx
        simp only [liveStep, Bool.and_eq_true] at hfx
        exact hfx.2
      (findTrans A q (reachF A W) htr).val
  else
    (a0, q0, q0)

private theorem strategyStep_delta_and_reach (A : BuchiTreeAuto)
    (q0 : Fin A.numStates) (a0 : Fin A.numAlpha) (q : Fin A.numStates)
    (hW : liveSet A q = true) :
    let t := strategyStep A q0 a0 q
    A.delta q t.1 t.2.1 t.2.2 = true ∧
    reachF A (liveSet A) t.2.1 = true ∧
    reachF A (liveSet A) t.2.2 = true := by
  unfold strategyStep
  dsimp only
  rw [dif_pos hW]
  by_cases hR : reachF A (liveSet A) q = true
  · rw [dif_pos hR]
    by_cases hAcc : A.acc q = true
    · rw [dif_pos hAcc]
      exact (findTrans A q (reachF A (liveSet A)) _).property
    · rw [dif_neg hAcc]
      have hna : A.acc q = false := by cases h : A.acc q <;> simp_all
      let mr := minRankStep A (liveSet A) q A.numStates hR hna
      have hp := (findTrans A q (reachFIter A (liveSet A) mr.val) mr.property.2).property
      refine ⟨hp.1, ?_, ?_⟩
      · exact reachFIter_mono_k A (liveSet A) mr.val A.numStates (Nat.le_of_lt mr.property.1) _ hp.2.1
      · exact reachFIter_mono_k A (liveSet A) mr.val A.numStates (Nat.le_of_lt mr.property.1) _ hp.2.2
  · rw [dif_neg hR]
    exact (findTrans A q (reachF A (liveSet A)) _).property

private theorem strategyStep_rank_dec (A : BuchiTreeAuto)
    (q0 : Fin A.numStates) (a0 : Fin A.numAlpha) (q : Fin A.numStates)
    (hW : liveSet A q = true) (hna : A.acc q = false)
    (r : Nat) (hr : reachFIter A (liveSet A) (r + 1) q = true) :
    let t := strategyStep A q0 a0 q
    reachFIter A (liveSet A) r t.2.1 = true ∧
    reachFIter A (liveSet A) r t.2.2 = true := by
  have hle_n : ∀ m, reachFIter A (liveSet A) m q = true → reachF A (liveSet A) q = true := by
    intro m hm
    by_cases hmn : m ≤ A.numStates
    · exact reachFIter_mono_k A (liveSet A) m A.numStates hmn q hm
    · have hgt : A.numStates ≤ m := by omega
      have hfx : ∀ i, iterFn (reachFStep A (liveSet A)) (A.numStates + 1)
          (fun x => liveSet A x && A.acc x) i =
          iterFn (reachFStep A (liveSet A)) A.numStates
          (fun x => liveSet A x && A.acc x) i := reachF_fixed A (liveSet A)
      have heq := iterFn_eq_of_step (reachFStep A (liveSet A))
        (fun x => liveSet A x && A.acc x) A.numStates hfx m q hgt
      change iterFn (reachFStep A (liveSet A)) A.numStates (fun x => liveSet A x && A.acc x) q = true
      rw [← heq]
      exact hm
  have hR : reachF A (liveSet A) q = true := hle_n (r + 1) hr
  have hAcc : ¬ A.acc q = true := by rw [hna]; decide
  unfold strategyStep
  dsimp only
  rw [dif_pos hW, dif_pos hR, dif_neg hAcc]
  let mr := minRankStep A (liveSet A) q A.numStates hR hna
  have hp := (findTrans A q (reachFIter A (liveSet A) mr.val) mr.property.2).property
  have hmin : ∀ k (hk : reachFIter A (liveSet A) k q = true),
      (minRankStep A (liveSet A) q k hk hna).val ≤ r := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [reachFIter, iterFn, Bool.and_eq_true] at hk
      rw [hk.2] at hna; cases hna
    | succ m ih =>
      intro hk
      unfold minRankStep
      split
      · rename_i hprev
        exact ih hprev
      · rename_i hnotprev
        by_cases hmr : m ≤ r
        · exact hmr
        · exfalso
          have hle : r + 1 ≤ m := by omega
          exact hnotprev (reachFIter_mono_k A (liveSet A) (r + 1) m hle q hr)
  have hmr_le : mr.val ≤ r := hmin A.numStates hR
  exact ⟨reachFIter_mono_k A (liveSet A) mr.val r hmr_le _ hp.2.1,
         reachFIter_mono_k A (liveSet A) mr.val r hmr_le _ hp.2.2⟩

private theorem soundness_and_regular (A : BuchiTreeAuto) (h : decideNonEmpty A = true) :
    ∃ t : InfTree A.numAlpha, Lang A t ∧ IsRegularTree t := by
  let rq0 := finFind A.numStates _ h
  let q0 := rq0.val
  have hq0_props := rq0.property
  simp only [Bool.and_eq_true] at hq0_props
  have hq0_init : A.init q0 = true := hq0_props.1
  have hq0_W : liveSet A q0 = true := hq0_props.2
  have htr0 : hasTrans A q0 (reachF A (liveSet A)) = true := by
    have hfx := liveSet_fixed A q0
    rw [hq0_W] at hfx
    simp only [liveStep, Bool.and_eq_true] at hfx
    exact hfx.2
  let a0 := (findTrans A q0 (reachF A (liveSet A)) htr0).val.1
  let stepL : Fin A.numStates → Fin A.numStates := fun q => (strategyStep A q0 a0 q).2.1
  let stepR : Fin A.numStates → Fin A.numStates := fun q => (strategyStep A q0 a0 q).2.2
  let out : Fin A.numStates → Fin A.numAlpha := fun q => (strategyStep A q0 a0 q).1
  let ρ : List Bool → Fin A.numStates :=
    fun w => w.foldl (fun s b => if b then stepR s else stepL s) q0
  let t : InfTree A.numAlpha := fun w => out (ρ w)
  have hρ_snoc : ∀ w b, ρ (w ++ [b]) = if b then stepR (ρ w) else stepL (ρ w) := by
    intro w b
    simp only [ρ, List.foldl_append, List.foldl]
  have hρ_W : ∀ w, liveSet A (ρ w) = true := by
    apply list_snoc_ind
    · exact hq0_W
    · intro u b ih
      rw [hρ_snoc]
      have hst := strategyStep_delta_and_reach A q0 a0 (ρ u) ih
      cases b with
      | false => exact reachFIter_sub_S A (liveSet A) A.numStates _ hst.2.1
      | true => exact reachFIter_sub_S A (liveSet A) A.numStates _ hst.2.2
  refine ⟨t, ⟨ρ, ⟨hq0_init, ?_⟩, ?_⟩, ⟨A.numStates, q0, stepL, stepR, out, fun _ => rfl⟩⟩
  · intro w
    rw [hρ_snoc w false, hρ_snoc w true]
    exact (strategyStep_delta_and_reach A q0 a0 (ρ w) (hρ_W w)).1
  · intro π k
    have hnext_reach : reachF A (liveSet A) (ρ (branchPrefix π (k + 1))) = true := by
      simp only [branchPrefix, hρ_snoc]
      have hst := strategyStep_delta_and_reach A q0 a0 (ρ (branchPrefix π k)) (hρ_W _)
      cases π k with
      | false => exact hst.2.1
      | true => exact hst.2.2
    have hhit : ∀ r m, reachFIter A (liveSet A) r (ρ (branchPrefix π m)) = true →
        ∃ j, m ≤ j ∧ A.acc (ρ (branchPrefix π j)) = true := by
      intro r
      induction r with
      | zero =>
        intro m hm
        simp only [reachFIter, iterFn, Bool.and_eq_true] at hm
        exact ⟨m, Nat.le_refl m, hm.2⟩
      | succ r ih =>
        intro m hm
        cases hacc : A.acc (ρ (branchPrefix π m)) with
        | true => exact ⟨m, Nat.le_refl m, hacc⟩
        | false =>
          have hdec := strategyStep_rank_dec A q0 a0 (ρ (branchPrefix π m))
            (hρ_W _) hacc r hm
          have hnext : reachFIter A (liveSet A) r (ρ (branchPrefix π (m + 1))) = true := by
            simp only [branchPrefix, hρ_snoc]
            cases π m with
            | false => exact hdec.1
            | true => exact hdec.2
          rcases ih (m + 1) hnext with ⟨j, hj, hja⟩
          exact ⟨j, by omega, hja⟩
    rcases hhit A.numStates (k + 1) hnext_reach with ⟨j, hj, hja⟩
    exact ⟨j, by omega, hja⟩

private def badPath (A : BuchiTreeAuto) (S : Fin A.numStates → Bool)
    (ρ : List Bool → Fin A.numStates) (u : List Bool) : Nat → List Bool
  | 0 => u
  | k + 1 =>
    let cur := badPath A S ρ u k
    if reachF A S (ρ (cur ++ [false])) then cur ++ [true] else cur ++ [false]

private def badDir (A : BuchiTreeAuto) (S : Fin A.numStates → Bool)
    (ρ : List Bool → Fin A.numStates) (u : List Bool) (k : Nat) : Bool :=
  if reachF A S (ρ (badPath A S ρ u k ++ [false])) then true else false

private theorem badPath_step (A : BuchiTreeAuto) (S : Fin A.numStates → Bool)
    (ρ : List Bool → Fin A.numStates) (u : List Bool) (k : Nat) :
    badPath A S ρ u (k + 1) = badPath A S ρ u k ++ [badDir A S ρ u k] := by
  simp only [badPath, badDir]
  cases reachF A S (ρ (badPath A S ρ u k ++ [false])) <;> rfl

private def listGetD (u : List Bool) (i : Nat) : Bool :=
  match u, i with
  | [], _ => false
  | b :: _, 0 => b
  | _ :: rest, k + 1 => listGetD rest k

private theorem branchPrefix_of_list (u : List Bool) (f : Nat → Bool) :
    branchPrefix (fun i => if i < u.length then listGetD u i else f (i - u.length)) u.length = u := by
  have hgen : ∀ k (hk : k ≤ u.length),
      branchPrefix (fun i => if i < u.length then listGetD u i else f (i - u.length)) k =
      u.take k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [branchPrefix, ih (by omega), show m < u.length by omega, ↓reduceIte]
      have htake : ∀ (l : List Bool) (idx : Nat), idx < l.length →
          l.take idx ++ [listGetD l idx] = l.take (idx + 1) := by
        intro l
        induction l with
        | nil => intro idx h; cases h
        | cons x xs ihx =>
          intro idx h
          cases idx with
          | zero => rfl
          | succ j =>
            simp only [List.take, List.cons_append, listGetD]
            congr 1
            exact ihx j (Nat.lt_of_succ_lt_succ h)
      exact htake u m hm
  rw [hgen u.length (Nat.le_refl _), List.take_length]

private theorem completeness (A : BuchiTreeAuto) (t : InfTree A.numAlpha)
    (ρ : List Bool → Fin A.numStates) (hrun : IsRun A t ρ) (hacc : BuchiAccepts A ρ) :
    decideNonEmpty A = true := by
  have hsub : ∀ step : Nat, ∀ (t' : InfTree A.numAlpha) (ρ' : List Bool → Fin A.numStates),
      (∀ w, A.delta (ρ' w) (t' w) (ρ' (w ++ [false])) (ρ' (w ++ [true])) = true) →
      BuchiAccepts A ρ' →
      liveIter A step (ρ' []) = true := by
    intro step
    induction step with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
      intro t' ρ' htr' hacc'
      let S := liveIter A m
      have hallS : ∀ u, S (ρ' u) = true := by
        intro u
        have hsub_tr : ∀ w, A.delta (ρ' (u ++ w)) (t' (u ++ w))
            (ρ' (u ++ (w ++ [false]))) (ρ' (u ++ (w ++ [true]))) = true := by
          intro w
          rw [← List.append_assoc, ← List.append_assoc]
          exact htr' (u ++ w)
        have hsub_acc : BuchiAccepts A (fun w => ρ' (u ++ w)) := by
          intro π k
          let π' : Nat → Bool := fun i =>
            if i < u.length then listGetD u i else π (i - u.length)
          have hpref : ∀ r, branchPrefix π' (u.length + r) = u ++ branchPrefix π r := by
            intro r
            induction r with
            | zero =>
              simp only [Nat.add_zero, branchPrefix, List.append_nil]
              exact branchPrefix_of_list u π
            | succ s ihs =>
              rw [show u.length + (s + 1) = (u.length + s) + 1 by omega]
              simp only [branchPrefix, ihs, List.append_assoc]
              have hnotlt : ¬ (u.length + s < u.length) := by omega
              have hsub_eq : u.length + s - u.length = s := by omega
              simp only [π', hnotlt, ↓reduceIte, hsub_eq]
          rcases hacc' π' (u.length + k) with ⟨j, hj, hja⟩
          refine ⟨j - u.length, by omega, ?_⟩
          have hjeq : u.length + (j - u.length) = j := by omega
          dsimp only
          rw [← hpref (j - u.length), hjeq]
          exact hja
        have hres := ih (fun w => t' (u ++ w)) (fun w => ρ' (u ++ w)) hsub_tr hsub_acc
        simp only [List.append_nil] at hres
        exact hres
      have hallR : ∀ u, reachF A S (ρ' u) = true := by
        intro u
        cases hru : reachF A S (ρ' u) with
        | true => rfl
        | false =>
          exfalso
          have hbad_false : ∀ k, reachF A S (ρ' (badPath A S ρ' u k)) = false := by
            intro k
            induction k with
            | zero => exact hru
            | succ r ihr =>
              rw [badPath_step]
              simp only [badDir]
              cases hL : reachF A S (ρ' (badPath A S ρ' u r ++ [false])) with
              | false => exact hL
              | true =>
                cases hR : reachF A S (ρ' (badPath A S ρ' u r ++ [true])) with
                | false => exact hR
                | true =>
                  exfalso
                  have htr_cur := htr' (badPath A S ρ' u r)
                  have hstep_true : reachFStep A S (reachF A S) (ρ' (badPath A S ρ' u r)) = true := by
                    simp only [reachFStep, Bool.or_eq_true, Bool.and_eq_true]
                    right
                    refine ⟨hallS _, (hasTrans_eq_true A _ _).mpr
                      ⟨t' (badPath A S ρ' u r), _, _, htr_cur, hL, hR⟩⟩
                  rw [reachF_fixed A S] at hstep_true
                  rw [ihr] at hstep_true
                  cases hstep_true
          let π : Nat → Bool := fun i =>
            if i < u.length then listGetD u i else badDir A S ρ' u (i - u.length)
          have hpref : ∀ r, branchPrefix π (u.length + r) = badPath A S ρ' u r := by
            intro r
            induction r with
            | zero =>
              simp only [Nat.add_zero, badPath]
              exact branchPrefix_of_list u (badDir A S ρ' u)
            | succ s ihs =>
              rw [show u.length + (s + 1) = (u.length + s) + 1 by omega]
              simp only [branchPrefix, ihs, badPath_step]
              have hnotlt : ¬ (u.length + s < u.length) := by omega
              have hsub_eq : u.length + s - u.length = s := by omega
              simp only [π, hnotlt, ↓reduceIte, hsub_eq]
          rcases hacc' π u.length with ⟨j, hj, hja⟩
          have hjeq : u.length + (j - u.length) = j := by omega
          rw [← hjeq, hpref (j - u.length)] at hja
          have hrf : reachF A S (ρ' (badPath A S ρ' u (j - u.length))) = true := by
            apply reachFIter_mono_k A S 0 A.numStates (Nat.zero_le _)
            simp only [reachFIter, iterFn, Bool.and_eq_true]
            exact ⟨hallS _, hja⟩
          rw [hbad_false (j - u.length)] at hrf
          cases hrf
      simp only [liveIter, iterFn, liveStep, Bool.and_eq_true]
      refine ⟨hallS [], (hasTrans_eq_true A _ _).mpr ⟨t' [], ρ' [false], ρ' [true], ?_, ?_, ?_⟩⟩
      · exact htr' []
      · exact hallR [false]
      · exact hallR [true]
  have hlive : liveSet A (ρ []) = true := hsub A.numStates t ρ hrun.2 hacc
  exact (finAny_eq_true A.numStates _).mpr ⟨ρ [], by simp [hrun.1, hlive]⟩

private theorem emptiness_decidable :
    ∃ f : BuchiTreeAuto → Bool, ∀ A : BuchiTreeAuto, f A = true ↔ ∃ t : InfTree A.numAlpha, Lang A t := by
  refine ⟨decideNonEmpty, fun A => ⟨?_, ?_⟩⟩
  · intro h
    rcases soundness_and_regular A h with ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · intro ⟨t, ρ, hrun, hacc⟩
    exact completeness A t ρ hrun hacc

private theorem regular_tree_basis (A : BuchiTreeAuto)
    (hne : ∃ t : InfTree A.numAlpha, Lang A t) :
    ∃ t : InfTree A.numAlpha, Lang A t ∧ IsRegularTree t := by
  rcases hne with ⟨t, ρ, hrun, hacc⟩
  exact soundness_and_regular A (completeness A t ρ hrun hacc)

/-! ## Section 3: Closure under Union (Part 3) -/

private def unionAuto (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) : BuchiTreeAuto where
  numStates := A1.numStates + A2.numStates
  numAlpha := A1.numAlpha
  init := fun q =>
    if h1 : q.val < A1.numStates then A1.init ⟨q.val, h1⟩
    else A2.init ⟨q.val - A1.numStates, by omega⟩
  delta := fun q a qL qR =>
    if h1 : q.val < A1.numStates then
      if hL : qL.val < A1.numStates then
        if hR : qR.val < A1.numStates then
          A1.delta ⟨q.val, h1⟩ a ⟨qL.val, hL⟩ ⟨qR.val, hR⟩
        else false
      else false
    else
      if hL : qL.val < A1.numStates then false
      else if hR : qR.val < A1.numStates then false
      else A2.delta ⟨q.val - A1.numStates, by omega⟩ (a.cast h)
        ⟨qL.val - A1.numStates, by omega⟩ ⟨qR.val - A1.numStates, by omega⟩
  acc := fun q =>
    if h1 : q.val < A1.numStates then A1.acc ⟨q.val, h1⟩
    else A2.acc ⟨q.val - A1.numStates, by omega⟩

private theorem closure_union (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) :
    ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = A1.numAlpha,
      ∀ t : InfTree A1.numAlpha,
        Lang A (fun w => (t w).cast hA.symm) ↔
        Lang A1 t ∨ Lang A2 (fun w => (t w).cast h) := by
  refine ⟨unionAuto A1 A2 h, rfl, fun t => ⟨?_, ?_⟩⟩
  · intro ⟨ρ, hrun, hacc⟩
    by_cases h0 : (ρ []).val < A1.numStates
    · have hall1 : ∀ w, (ρ w).val < A1.numStates := by
        apply list_snoc_ind
        · exact h0
        · intro u b ih
          have hd := hrun.2 u
          simp only [unionAuto, dif_pos ih] at hd
          cases b with
          | false =>
            by_cases hL : (ρ (u ++ [false])).val < A1.numStates
            · exact hL
            · rw [dif_neg hL] at hd; cases hd
          | true =>
            by_cases hL : (ρ (u ++ [false])).val < A1.numStates
            · rw [dif_pos hL] at hd
              by_cases hR : (ρ (u ++ [true])).val < A1.numStates
              · exact hR
              · rw [dif_neg hR] at hd; cases hd
            · rw [dif_neg hL] at hd; cases hd
      left
      refine ⟨fun w => ⟨(ρ w).val, hall1 w⟩, ⟨?_, ?_⟩, ?_⟩
      · have hi := hrun.1
        simp only [unionAuto, dif_pos h0] at hi
        exact hi
      · intro w
        have hd := hrun.2 w
        simp only [unionAuto, dif_pos (hall1 w), dif_pos (hall1 (w ++ [false])),
          dif_pos (hall1 (w ++ [true]))] at hd
        exact hd
      · intro π k
        rcases hacc π k with ⟨j, hj, hja⟩
        simp only [unionAuto, dif_pos (hall1 (branchPrefix π j))] at hja
        exact ⟨j, hj, hja⟩
    · have hall2 : ∀ w, ¬ ((ρ w).val < A1.numStates) := by
        apply list_snoc_ind
        · exact h0
        · intro u b ih
          have hd := hrun.2 u
          simp only [unionAuto, dif_neg ih] at hd
          cases b with
          | false =>
            intro hL
            rw [dif_pos hL] at hd; cases hd
          | true =>
            intro hR
            by_cases hL : (ρ (u ++ [false])).val < A1.numStates
            · rw [dif_pos hL] at hd; cases hd
            · rw [dif_neg hL, dif_pos hR] at hd; cases hd
      right
      refine ⟨fun w => ⟨(ρ w).val - A1.numStates, by have hlt : (ρ w).val < A1.numStates + A2.numStates := (ρ w).isLt; have := hall2 w; omega⟩,
        ⟨?_, ?_⟩, ?_⟩
      · have hi := hrun.1
        simp only [unionAuto, dif_neg h0] at hi
        exact hi
      · intro w
        have hd := hrun.2 w
        simp only [unionAuto, dif_neg (hall2 w), dif_neg (hall2 (w ++ [false])),
          dif_neg (hall2 (w ++ [true]))] at hd
        exact hd
      · intro π k
        rcases hacc π k with ⟨j, hj, hja⟩
        simp only [unionAuto, dif_neg (hall2 (branchPrefix π j))] at hja
        exact ⟨j, hj, hja⟩
  · intro hor
    rcases hor with ⟨ρ1, hrun1, hacc1⟩ | ⟨ρ2, hrun2, hacc2⟩
    · refine ⟨fun w => ⟨(ρ1 w).val, Nat.lt_of_lt_of_le (ρ1 w).isLt (Nat.le_add_right _ _)⟩,
        ⟨?_, ?_⟩, ?_⟩
      · simp only [unionAuto, dif_pos (ρ1 []).isLt]
        exact hrun1.1
      · intro w
        simp only [unionAuto, dif_pos (ρ1 w).isLt, dif_pos (ρ1 (w ++ [false])).isLt,
          dif_pos (ρ1 (w ++ [true])).isLt]
        exact hrun1.2 w
      · intro π k
        rcases hacc1 π k with ⟨j, hj, hja⟩
        refine ⟨j, hj, ?_⟩
        simp only [unionAuto, dif_pos (ρ1 (branchPrefix π j)).isLt]
        exact hja
    · refine ⟨fun w => ⟨A1.numStates + (ρ2 w).val, Nat.add_lt_add_left (ρ2 w).isLt _⟩,
        ⟨?_, ?_⟩, ?_⟩
      · have hnot : ¬ (A1.numStates + (ρ2 []).val < A1.numStates) := by omega
        simp only [unionAuto, dif_neg hnot]
        have heq : (⟨A1.numStates + (ρ2 []).val - A1.numStates, by omega⟩ : Fin A2.numStates) = ρ2 [] :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [heq]; exact hrun2.1
      · intro w
        have hn0 : ¬ (A1.numStates + (ρ2 w).val < A1.numStates) := by omega
        have hnL : ¬ (A1.numStates + (ρ2 (w ++ [false])).val < A1.numStates) := by omega
        have hnR : ¬ (A1.numStates + (ρ2 (w ++ [true])).val < A1.numStates) := by omega
        simp only [unionAuto, dif_neg hn0, dif_neg hnL, dif_neg hnR]
        have e0 : (⟨A1.numStates + (ρ2 w).val - A1.numStates, by omega⟩ : Fin A2.numStates) = ρ2 w :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        have eL : (⟨A1.numStates + (ρ2 (w ++ [false])).val - A1.numStates, by omega⟩ : Fin A2.numStates) =
            ρ2 (w ++ [false]) := Fin.ext (Nat.add_sub_cancel_left _ _)
        have eR : (⟨A1.numStates + (ρ2 (w ++ [true])).val - A1.numStates, by omega⟩ : Fin A2.numStates) =
            ρ2 (w ++ [true]) := Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [e0, eL, eR]
        exact hrun2.2 w
      · intro π k
        rcases hacc2 π k with ⟨j, hj, hja⟩
        refine ⟨j, hj, ?_⟩
        have hnot : ¬ (A1.numStates + (ρ2 (branchPrefix π j)).val < A1.numStates) := by omega
        simp only [unionAuto, dif_neg hnot]
        have heq : (⟨A1.numStates + (ρ2 (branchPrefix π j)).val - A1.numStates, by omega⟩ : Fin A2.numStates) =
            ρ2 (branchPrefix π j) := Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [heq]; exact hja

/-! ## Section 4: Closure under Intersection via 1-Bit Alternation Product (Part 4) -/

private def prodEnc {n1 n2 : Nat} (q1 : Fin n1) (q2 : Fin n2) (b : Bool) :
    Fin (n1 * n2 * 2) :=
  ⟨(q1.val * n2 + q2.val) * 2 + (if b then 1 else 0), by
    have h1 : q1.val * n2 + q2.val < n1 * n2 := by
      have hlt : (q1.val + 1) * n2 ≤ n1 * n2 := Nat.mul_le_mul_right n2 q1.isLt
      rw [Nat.add_mul, Nat.one_mul] at hlt
      omega
    cases b <;> simp <;> omega⟩

private def prodQ1 {n1 n2 : Nat} (q : Fin (n1 * n2 * 2)) : Fin n1 :=
  ⟨(q.val / 2) / n2, by
    have h1 : q.val / 2 < n1 * n2 := by omega
    by_cases hn2 : n2 = 0
    · subst hn2; simp at h1
    · exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h1 (Nat.mul_comm n1 n2))⟩

private def prodQ2 {n1 n2 : Nat} (q : Fin (n1 * n2 * 2)) : Fin n2 :=
  ⟨(q.val / 2) % n2, by
    have h1 : q.val / 2 < n1 * n2 := by omega
    have hn2 : 0 < n2 := by
      cases n2 with
      | zero => simp at h1
      | succ _ => exact Nat.succ_pos _
    exact Nat.mod_lt _ hn2⟩

private def prodB {n1 n2 : Nat} (q : Fin (n1 * n2 * 2)) : Bool :=
  q.val % 2 == 1

private theorem prod_dec_enc {n1 n2 : Nat} (q1 : Fin n1) (q2 : Fin n2) (b : Bool) :
    prodQ1 (prodEnc q1 q2 b) = q1 ∧
    prodQ2 (prodEnc q1 q2 b) = q2 ∧
    prodB (prodEnc q1 q2 b) = b := by
  have hdiv2 : (prodEnc q1 q2 b).val / 2 = q1.val * n2 + q2.val := by
    simp only [prodEnc]
    cases b <;> simp <;> omega
  have hn2 : 0 < n2 := Nat.lt_of_le_of_lt (Nat.zero_le _) q2.isLt
  refine ⟨Fin.ext ?_, Fin.ext ?_, ?_⟩
  · simp only [prodQ1, hdiv2]
    rw [Nat.mul_comm, Nat.mul_add_div hn2, Nat.div_eq_of_lt q2.isLt, Nat.add_zero]
  · simp only [prodQ2, hdiv2]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q2.isLt]
  · simp only [prodB, prodEnc]
    cases b <;> simp

private def nextFlag (b a1 a2 : Bool) : Bool :=
  match b with
  | false => if a1 then true else false
  | true => if a2 then false else true

private def interAuto (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) : BuchiTreeAuto where
  numStates := A1.numStates * A2.numStates * 2
  numAlpha := A1.numAlpha
  init := fun q => A1.init (prodQ1 q) && A2.init (prodQ2 q) && (prodB q == false)
  delta := fun q a qL qR =>
    let b' := nextFlag (prodB q) (A1.acc (prodQ1 q)) (A2.acc (prodQ2 q))
    A1.delta (prodQ1 q) a (prodQ1 qL) (prodQ1 qR) &&
    A2.delta (prodQ2 q) (a.cast h) (prodQ2 qL) (prodQ2 qR) &&
    (prodB qL == b') && (prodB qR == b')
  acc := fun q => (prodB q == false) && A1.acc (prodQ1 q)

private def buildFlag (A1 A2 : BuchiTreeAuto)
    (ρ1 : List Bool → Fin A1.numStates) (ρ2 : List Bool → Fin A2.numStates) :
    List Bool → Bool
  | [] => false
  | w =>
    let rec go (pref : List Bool) (b : Bool) : List Bool → Bool
      | [] => b
      | d :: rest =>
        go (pref ++ [d]) (nextFlag b (A1.acc (ρ1 pref)) (A2.acc (ρ2 pref))) rest
    go [] false w

private theorem buildFlag_snoc (A1 A2 : BuchiTreeAuto)
    (ρ1 : List Bool → Fin A1.numStates) (ρ2 : List Bool → Fin A2.numStates)
    (w : List Bool) (d : Bool) :
    buildFlag A1 A2 ρ1 ρ2 (w ++ [d]) =
      nextFlag (buildFlag A1 A2 ρ1 ρ2 w) (A1.acc (ρ1 w)) (A2.acc (ρ2 w)) := by
  have hgo : ∀ (l pref : List Bool) (b : Bool),
      buildFlag.go A1 A2 ρ1 ρ2 pref b (l ++ [d]) =
      nextFlag (buildFlag.go A1 A2 ρ1 ρ2 pref b l)
        (A1.acc (ρ1 (pref ++ l))) (A2.acc (ρ2 (pref ++ l))) := by
    intro l
    induction l with
    | nil =>
      intro pref b
      simp only [List.nil_append, List.append_nil, buildFlag.go]
    | cons x xs ih =>
      intro pref b
      simp only [List.cons_append, buildFlag.go]
      rw [ih (pref ++ [x]) (nextFlag b (A1.acc (ρ1 pref)) (A2.acc (ρ2 pref)))]
      simp only [List.append_assoc, List.singleton_append]
  cases w with
  | nil =>
    simp only [List.nil_append, buildFlag, buildFlag.go]
  | cons x xs =>
    simp only [List.cons_append, buildFlag]
    have h1 := hgo (x :: xs) [] false
    simp only [List.cons_append, List.nil_append] at h1
    exact h1

private theorem closure_inter (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) :
    ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = A1.numAlpha,
      ∀ t : InfTree A1.numAlpha,
        Lang A (fun w => (t w).cast hA.symm) ↔
        Lang A1 t ∧ Lang A2 (fun w => (t w).cast h) := by
  refine ⟨interAuto A1 A2 h, rfl, fun t => ⟨?_, ?_⟩⟩
  · intro ⟨ρ, hrun, hacc⟩
    have h1 : Lang A1 t := by
      refine ⟨fun w => prodQ1 (ρ w), ⟨?_, ?_⟩, ?_⟩
      · have hi := hrun.1
        simp only [interAuto, Bool.and_eq_true] at hi
        exact hi.1.1
      · intro w
        have hd := hrun.2 w
        simp only [interAuto, Bool.and_eq_true] at hd
        exact hd.1.1.1
      · intro π k
        rcases hacc π k with ⟨j, hj, hja⟩
        simp only [interAuto, Bool.and_eq_true] at hja
        exact ⟨j, hj, hja.2⟩
    have h2 : Lang A2 (fun w => (t w).cast h) := by
      refine ⟨fun w => prodQ2 (ρ w), ⟨?_, ?_⟩, ?_⟩
      · have hi := hrun.1
        simp only [interAuto, Bool.and_eq_true] at hi
        exact hi.1.2
      · intro w
        have hd := hrun.2 w
        simp only [interAuto, Bool.and_eq_true] at hd
        exact hd.1.1.2
      · intro π k
        rcases hacc π k with ⟨j1, hj1, hja1⟩
        simp only [interAuto, Bool.and_eq_true, beq_iff_eq] at hja1
        have hb_step : ∀ m, prodB (ρ (branchPrefix π (m + 1))) =
            nextFlag (prodB (ρ (branchPrefix π m)))
              (A1.acc (prodQ1 (ρ (branchPrefix π m))))
              (A2.acc (prodQ2 (ρ (branchPrefix π m)))) := by
          intro m
          have hd := hrun.2 (branchPrefix π m)
          simp only [interAuto, Bool.and_eq_true, beq_iff_eq] at hd
          simp only [branchPrefix]
          cases π m with
          | false => exact hd.1.2
          | true => exact hd.2
        have hb_true : prodB (ρ (branchPrefix π (j1 + 1))) = true := by
          rw [hb_step j1, hja1.1, hja1.2]; rfl
        rcases hacc π (j1 + 1) with ⟨j2, hj2, hja2⟩
        simp only [interAuto, Bool.and_eq_true, beq_iff_eq] at hja2
        have hfind : ∀ d, prodB (ρ (branchPrefix π (j1 + 1 + d))) = false →
            ∃ m, j1 + 1 ≤ m ∧ m < j1 + 1 + d ∧ A2.acc (prodQ2 (ρ (branchPrefix π m))) = true := by
          intro d
          induction d with
          | zero =>
            intro hf
            rw [Nat.add_zero, hb_true] at hf; cases hf
          | succ s ih =>
            intro hf
            cases hcur : prodB (ρ (branchPrefix π (j1 + 1 + s))) with
            | false =>
              rcases ih hcur with ⟨m, hm1, hm2, hma⟩
              exact ⟨m, hm1, by omega, hma⟩
            | true =>
              refine ⟨j1 + 1 + s, by omega, by omega, ?_⟩
              have hs := hb_step (j1 + 1 + s)
              rw [show j1 + 1 + (s + 1) = (j1 + 1 + s) + 1 by omega] at hf
              rw [hf, hcur] at hs
              cases ha2 : A2.acc (prodQ2 (ρ (branchPrefix π (j1 + 1 + s)))) with
              | true => rfl
              | false => rw [ha2] at hs; cases hs
        have hd_eq : j1 + 1 + (j2 - (j1 + 1)) = j2 := by omega
        rcases hfind (j2 - (j1 + 1)) (by rw [hd_eq]; exact hja2.1) with ⟨m, hm1, _, hma⟩
        exact ⟨m, by omega, hma⟩
    exact ⟨h1, h2⟩
  · intro ⟨⟨ρ1, hrun1, hacc1⟩, ⟨ρ2, hrun2, hacc2⟩⟩
    let β := buildFlag A1 A2 ρ1 ρ2
    let ρ : List Bool → Fin (A1.numStates * A2.numStates * 2) :=
      fun w => prodEnc (ρ1 w) (ρ2 w) (β w)
    refine ⟨ρ, ⟨?_, ?_⟩, ?_⟩
    · simp only [interAuto, ρ, Bool.and_eq_true, beq_iff_eq]
      have hde := prod_dec_enc (ρ1 []) (ρ2 []) (β [])
      rw [hde.1, hde.2.1, hde.2.2]
      exact ⟨⟨hrun1.1, hrun2.1⟩, rfl⟩
    · intro w
      simp only [interAuto, ρ, Bool.and_eq_true, beq_iff_eq]
      have hd0 := prod_dec_enc (ρ1 w) (ρ2 w) (β w)
      have hdL := prod_dec_enc (ρ1 (w ++ [false])) (ρ2 (w ++ [false])) (β (w ++ [false]))
      have hdR := prod_dec_enc (ρ1 (w ++ [true])) (ρ2 (w ++ [true])) (β (w ++ [true]))
      rw [hd0.1, hd0.2.1, hd0.2.2, hdL.1, hdL.2.1, hdL.2.2, hdR.1, hdR.2.1, hdR.2.2]
      exact ⟨⟨⟨hrun1.2 w, hrun2.2 w⟩, buildFlag_snoc A1 A2 ρ1 ρ2 w false⟩,
             buildFlag_snoc A1 A2 ρ1 ρ2 w true⟩
    · intro π k
      have hβ_step : ∀ m, β (branchPrefix π (m + 1)) =
          nextFlag (β (branchPrefix π m)) (A1.acc (ρ1 (branchPrefix π m)))
            (A2.acc (ρ2 (branchPrefix π m))) := fun m =>
        buildFlag_snoc A1 A2 ρ1 ρ2 (branchPrefix π m) (π m)
      have hfrom_false : ∀ m, β (branchPrefix π m) = false →
          ∃ j, m ≤ j ∧ β (branchPrefix π j) = false ∧ A1.acc (ρ1 (branchPrefix π j)) = true := by
        have hfind : ∀ d m, β (branchPrefix π m) = false →
            A1.acc (ρ1 (branchPrefix π (m + d))) = true →
            ∃ j, m ≤ j ∧ β (branchPrefix π j) = false ∧ A1.acc (ρ1 (branchPrefix π j)) = true := by
          intro d
          induction d with
          | zero =>
            intro m hm ha
            rw [Nat.add_zero] at ha
            exact ⟨m, Nat.le_refl m, hm, ha⟩
          | succ s ih =>
            intro m hm ha
            cases ha0 : A1.acc (ρ1 (branchPrefix π m)) with
            | true => exact ⟨m, Nat.le_refl m, hm, ha0⟩
            | false =>
              have hm1 : β (branchPrefix π (m + 1)) = false := by
                rw [hβ_step m, hm, ha0]; rfl
              have ha' : A1.acc (ρ1 (branchPrefix π ((m + 1) + s))) = true := by
                rw [show (m + 1) + s = m + (s + 1) by omega]; exact ha
              rcases ih (m + 1) hm1 ha' with ⟨j, hj, hb, hja⟩
              exact ⟨j, by omega, hb, hja⟩
        intro m hm
        rcases hacc1 π m with ⟨j0, hj0, hja0⟩
        have hdeq : m + (j0 - m) = j0 := by omega
        exact hfind (j0 - m) m hm (by rw [hdeq]; exact hja0)
      have hhit : ∃ j, k ≤ j ∧ β (branchPrefix π j) = false ∧ A1.acc (ρ1 (branchPrefix π j)) = true := by
        cases hbk : β (branchPrefix π k) with
        | false => exact hfrom_false k hbk
        | true =>
          rcases hacc2 π k with ⟨j0, hj0, hja0⟩
          have hreach_false : ∀ d m, β (branchPrefix π m) = true →
              A2.acc (ρ2 (branchPrefix π (m + d))) = true →
              ∃ m', m ≤ m' ∧ β (branchPrefix π m') = false := by
            intro d
            induction d with
            | zero =>
              intro m hm ha
              rw [Nat.add_zero] at ha
              refine ⟨m + 1, by omega, ?_⟩
              rw [hβ_step m, hm, ha]; rfl
            | succ s ih =>
              intro m hm ha
              cases ha0 : A2.acc (ρ2 (branchPrefix π m)) with
              | true =>
                refine ⟨m + 1, by omega, ?_⟩
                rw [hβ_step m, hm, ha0]; rfl
              | false =>
                have hm1 : β (branchPrefix π (m + 1)) = true := by
                  rw [hβ_step m, hm, ha0]; rfl
                have ha' : A2.acc (ρ2 (branchPrefix π ((m + 1) + s))) = true := by
                  rw [show (m + 1) + s = m + (s + 1) by omega]; exact ha
                rcases ih (m + 1) hm1 ha' with ⟨m', hm', hbf⟩
                exact ⟨m', by omega, hbf⟩
          have hdeq : k + (j0 - k) = j0 := by omega
          rcases hreach_false (j0 - k) k hbk (by rw [hdeq]; exact hja0) with ⟨m', hm', hbf⟩
          rcases hfrom_false m' hbf with ⟨j, hj, hbj, hja⟩
          exact ⟨j, by omega, hbj, hja⟩
      rcases hhit with ⟨j, hj, hbj, hja⟩
      refine ⟨j, hj, ?_⟩
      simp only [interAuto, ρ, Bool.and_eq_true, beq_iff_eq]
      have hde := prod_dec_enc (ρ1 (branchPrefix π j)) (ρ2 (branchPrefix π j)) (β (branchPrefix π j))
      rw [hde.1, hde.2.2]
      exact ⟨hbj, hja⟩

/-! ## Section 5: Closure under Alphabet Projection (Part 5) -/

private def projAuto (A : BuchiTreeAuto) (m' : Nat) (f : Fin A.numAlpha → Fin m') :
    BuchiTreeAuto where
  numStates := A.numStates
  numAlpha := m'
  init := A.init
  delta := fun q b qL qR =>
    finAny A.numAlpha (fun a => (f a == b) && A.delta q a qL qR)
  acc := A.acc

private theorem closure_projection (A : BuchiTreeAuto) (m' : Nat)
    (f : Fin A.numAlpha → Fin m') :
    ∃ A' : BuchiTreeAuto, ∃ hA : A'.numAlpha = m',
      ∀ t' : InfTree m',
        Lang A' (fun w => (t' w).cast hA.symm) ↔
        ∃ t : InfTree A.numAlpha, (∀ w : List Bool, f (t w) = t' w) ∧ Lang A t := by
  refine ⟨projAuto A m' f, rfl, fun t' => ⟨?_, ?_⟩⟩
  · intro ⟨ρ, hrun, hacc⟩
    let t : InfTree A.numAlpha := fun w =>
      (finFind A.numAlpha _ (hrun.2 w)).val
    refine ⟨t, fun w => ?_, ⟨ρ, ⟨hrun.1, fun w => ?_⟩, hacc⟩⟩
    · have hp := (finFind A.numAlpha _ (hrun.2 w)).property
      simp only [Bool.and_eq_true] at hp
      exact beq_iff_eq.mp hp.1
    · have hp := (finFind A.numAlpha _ (hrun.2 w)).property
      simp only [Bool.and_eq_true] at hp
      exact hp.2
  · intro ⟨t, hft, ⟨ρ, hrun, hacc⟩⟩
    refine ⟨ρ, ⟨hrun.1, fun w => ?_⟩, hacc⟩
    simp only [projAuto]
    refine (finAny_eq_true A.numAlpha _).mpr ⟨t w, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨hft w, hrun.2 w⟩

/-! ## Section 6: Complementation & Determinization Obstruction (Part 6) -/

private def existsOneAuto : BuchiTreeAuto where
  numStates := 2
  numAlpha := 2
  init := fun q => q.val == 0
  delta := fun q a qL qR =>
    if q.val == 1 then (qL.val == 1) && (qR.val == 1)
    else if a.val == 1 then (qL.val == 1) && (qR.val == 1)
    else ((qL.val == 0) && (qR.val == 1)) || ((qL.val == 1) && (qR.val == 0))
  acc := fun q => q.val == 1

private def isPrefixList : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (x == y) && isPrefixList xs ys

private theorem isPrefixList_len_le : ∀ w1 w2 : List Bool,
    isPrefixList w1 w2 = true → w1.length ≤ w2.length
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [isPrefixList, Bool.and_eq_true] at h
    have ih := isPrefixList_len_le xs ys h.2
    simp only [List.length_cons]
    omega

private theorem isPrefixList_snoc_cases : ∀ w w0 : List Bool,
    isPrefixList w w0 = true → w ≠ w0 →
    (isPrefixList (w ++ [false]) w0 = true ∧ isPrefixList (w ++ [true]) w0 = false) ∨
    (isPrefixList (w ++ [false]) w0 = false ∧ isPrefixList (w ++ [true]) w0 = true)
  | [], [], _, hne => absurd rfl hne
  | [], false :: _, _, _ => Or.inl ⟨by simp [isPrefixList], by simp [isPrefixList]⟩
  | [], true :: _, _, _ => Or.inr ⟨by simp [isPrefixList], by simp [isPrefixList]⟩
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, h, hne => by
    simp only [isPrefixList, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hxy, hxs⟩
    subst hxy
    have hne' : xs ≠ ys := fun heq => hne (by rw [heq])
    rcases isPrefixList_snoc_cases xs ys hxs hne' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp [isPrefixList, h1, h2]
    · right; simp [isPrefixList, h1, h2]

private theorem isPrefixList_snoc_false_of_false : ∀ w w0 : List Bool, ∀ b : Bool,
    isPrefixList w w0 = false → isPrefixList (w ++ [b]) w0 = false
  | [], _, _, h => by cases h
  | _ :: _, [], _, _ => rfl
  | x :: xs, y :: ys, b, h => by
    simp only [List.cons_append, isPrefixList] at h ⊢
    cases hxy : (x == y) with
    | false => rfl
    | true =>
      simp only [hxy, Bool.true_and] at h ⊢
      exact isPrefixList_snoc_false_of_false xs ys b h

private theorem isPrefixList_snoc_self_false (w0 : List Bool) (b : Bool) :
    isPrefixList (w0 ++ [b]) w0 = false := by
  cases h : isPrefixList (w0 ++ [b]) w0 with
  | false => rfl
  | true =>
    have hle := isPrefixList_len_le (w0 ++ [b]) w0 h
    simp only [List.length_append, List.length_singleton] at hle
    omega

private def findMinPrefixOne (t : InfTree 2) (w : List Bool) (hw : (t w).val = 1) :
    { w0 : List Bool // (t w0).val = 1 ∧
      ∀ u : List Bool, isPrefixList u w0 = true → u ≠ w0 → (t u).val = 0 } := by
    have hcheck : ∀ l : List Bool, (t l).val = 1 →
        { w0 : List Bool // (t w0).val = 1 ∧
          ∀ v : List Bool, isPrefixList v w0 = true → v ≠ w0 → (t v).val = 0 } := by
      intro l
      suffices h : ∀ n (l : List Bool), l.length ≤ n → (t l).val = 1 →
          { w0 : List Bool // (t w0).val = 1 ∧
            ∀ v : List Bool, isPrefixList v w0 = true → v ≠ w0 → (t v).val = 0 } from
        h l.length l (Nat.le_refl _)
      intro n
      induction n with
      | zero =>
        intro l hlen hl
        have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hl0
        refine ⟨[], hl, fun v hv hne => ?_⟩
        cases v with
        | nil => exact absurd rfl hne
        | cons _ _ => cases hv
      | succ m ihm =>
        intro l hlen hl
        have hsearch : ∀ k (hk : k < l.length),
            { r : Option (List Bool) //
              (∀ p, r = some p → p.length ≤ k ∧ isPrefixList p l = true ∧ (t p).val = 1) ∧
              (r = none → ∀ v, isPrefixList v l = true → v.length ≤ k → (t v).val = 0) } := by
          intro k
          induction k with
          | zero =>
            intro _
            if h0 : (t []).val = 1 then
              exact ⟨some [], ⟨fun p hp => by
                have heq := Option.some.inj hp; subst heq; exact ⟨Nat.le_refl 0, rfl, h0⟩,
                fun h => by cases h⟩⟩
            else
              exact ⟨none, ⟨(fun _ h => by cases h), fun _ v _ hvlen => by
                have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hv0
                have hlt2 := (t []).isLt
                omega⟩⟩
          | succ r ihr =>
            intro hr
            let prev := ihr (by omega)
            match hprev : prev.val with
            | some p =>
              exact ⟨some p, ⟨fun p' hp' => by
                have heq := Option.some.inj hp'; subst heq
                have hp := prev.property.1 p hprev
                exact ⟨by omega, hp.2.1, hp.2.2⟩,
                fun h => by cases h⟩⟩
            | none =>
              let cand := l.take (r + 1)
              have hcand_pref : isPrefixList cand l = true := by
                have htp : ∀ (xs : List Bool) (j : Nat), isPrefixList (xs.take j) xs = true := by
                  intro xs
                  induction xs with
                  | nil => intro j; cases j <;> rfl
                  | cons x xs ihx =>
                    intro j
                    cases j with
                    | zero => rfl
                    | succ j' => simp [List.take, isPrefixList, ihx j']
                exact htp l (r + 1)
              have hcand_len : cand.length = r + 1 := List.length_take_of_le (by omega)
              if hc : (t cand).val = 1 then
                exact ⟨some cand, ⟨fun p hp => by
                  have heq := Option.some.inj hp; subst heq
                  exact ⟨by omega, hcand_pref, hc⟩,
                  fun h => by cases h⟩⟩
              else
                refine ⟨none, ⟨(fun _ h => by cases h), fun _ v hvp hvlen => ?_⟩⟩
                by_cases hvr : v.length ≤ r
                · exact prev.property.2 hprev v hvp hvr
                · have hv_eq : v.length = r + 1 := by omega
                  have hveqc : v = cand := by
                    have htake_eq : ∀ (a b : List Bool), isPrefixList a b = true → a = b.take a.length := by
                      intro a
                      induction a with
                      | nil => intro b _; rfl
                      | cons x xs ihx =>
                        intro b hab
                        cases b with
                        | nil => cases hab
                        | cons y ys =>
                          simp only [isPrefixList, Bool.and_eq_true, beq_iff_eq] at hab
                          rcases hab with ⟨hxy, hxs⟩
                          subst hxy
                          simp only [List.length_cons, List.take]
                          congr 1
                          exact ihx ys hxs
                    rw [htake_eq v l hvp, hv_eq]
                  rw [hveqc]
                  have hlt2 := (t cand).isLt
                  omega
        cases hl_eq : l with
        | nil =>
          subst hl_eq
          refine ⟨[], hl, fun v hv hne => ?_⟩
          cases v with
          | nil => exact absurd rfl hne
          | cons _ _ => cases hv
        | cons x xs =>
          have hpos : 0 < l.length := by rw [hl_eq]; exact Nat.succ_pos _
          let res := hsearch (l.length - 1) (by omega)
          match hres : res.val with
          | some p =>
            have hp := res.property.1 p hres
            exact ihm p (by omega) hp.2.2
          | none =>
            refine ⟨l, hl, fun v hvp hvne => ?_⟩
            have hvlt : v.length < l.length := by
              have hle := isPrefixList_len_le v l hvp
              by_cases heq : v.length = l.length
              · exfalso
                have htake_eq : ∀ (a b : List Bool), isPrefixList a b = true → a.length = b.length → a = b := by
                  intro a
                  induction a with
                  | nil => intro b _ hlen; exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
                  | cons a0 as iha =>
                    intro b hab hlen
                    cases b with
                    | nil => cases hab
                    | cons b0 bs =>
                      simp only [isPrefixList, Bool.and_eq_true, beq_iff_eq] at hab
                      rcases hab with ⟨h0, hs⟩
                      subst h0
                      congr 1
                      exact iha bs hs (by simp at hlen; omega)
                exact hvne (htake_eq v l hvp heq)
              · omega
            exact res.property.2 hres v hvp (by omega)
    exact hcheck w hw

private def zeroFollow (ρ : List Bool → Fin 2) : Nat → List Bool
  | 0 => []
  | k + 1 =>
    let cur := zeroFollow ρ k
    if (ρ (cur ++ [false])).val == 0 then cur ++ [false] else cur ++ [true]

private def zeroFollowDir (ρ : List Bool → Fin 2) (k : Nat) : Bool :=
  if (ρ (zeroFollow ρ k ++ [false])).val == 0 then false else true

private theorem zeroFollow_step (ρ : List Bool → Fin 2) (k : Nat) :
    zeroFollow ρ (k + 1) = zeroFollow ρ k ++ [zeroFollowDir ρ k] := by
  simp only [zeroFollow, zeroFollowDir]
  cases (ρ (zeroFollow ρ k ++ [false])).val == 0 <;> rfl

private theorem branchPrefix_zeroFollow (ρ : List Bool → Fin 2) (k : Nat) :
    branchPrefix (zeroFollowDir ρ) k = zeroFollow ρ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [branchPrefix, ih, zeroFollow_step]

private theorem existsOne_nbta :
    ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = 2,
      ∀ t : InfTree 2,
        Lang A (fun w => (t w).cast hA.symm) ↔ ∃ w : List Bool, (t w).val = 1 := by
  refine ⟨existsOneAuto, rfl, fun t => ⟨?_, ?_⟩⟩
  · intro ⟨ρ, hrun, hacc⟩
    let ρ2 : List Bool → Fin 2 := fun w => ρ w
    by_cases hex : ∃ w : List Bool, (t w).val = 1
    · exact hex
    · exfalso
      have hall0 : ∀ w : List Bool, (t w).val = 0 := by
        intro w
        have hlt := (t w).isLt
        by_cases h1 : (t w).val = 1
        · exact absurd ⟨w, h1⟩ hex
        · omega
      have hstay0 : ∀ k : Nat, (ρ2 (zeroFollow ρ2 k)).val = 0 := by
        intro k
        induction k with
        | zero =>
          have hi := hrun.1
          simp only [existsOneAuto, beq_iff_eq] at hi
          exact hi
        | succ m ih =>
          have hd := hrun.2 (zeroFollow ρ2 m)
          have ht0 : ((t (zeroFollow ρ2 m)).cast (rfl : 2 = existsOneAuto.numAlpha)).val = 0 :=
            hall0 (zeroFollow ρ2 m)
          have ih' : (ρ (zeroFollow ρ2 m)).val = 0 := ih
          simp only [existsOneAuto, ih', ht0] at hd
          simp only [zeroFollow]
          cases hL : (ρ2 (zeroFollow ρ2 m ++ [false])).val == 0 with
          | true =>
            simp only [beq_iff_eq] at hL
            exact hL
          | false =>
            have hL' : ((ρ (zeroFollow ρ2 m ++ [false])).val == 0) = false := hL
            have h01 : ((0 : Nat) == 1) = false := rfl
            simp only [h01, Bool.false_eq_true, ↓reduceIte, hL', Bool.false_and, Bool.false_or,
              Bool.and_eq_true, beq_iff_eq] at hd
            exact hd.2
      rcases hacc (zeroFollowDir ρ2) 0 with ⟨j, _, hja⟩
      rw [branchPrefix_zeroFollow ρ2 j] at hja
      have hsj : (ρ (zeroFollow ρ2 j)).val = 0 := hstay0 j
      simp only [existsOneAuto, hsj] at hja
      cases hja
  · intro ⟨w, hw⟩
    let res := findMinPrefixOne t w hw
    let w0 := res.val
    let ρ : List Bool → Fin 2 := fun u =>
      if isPrefixList u w0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
    refine ⟨ρ, ⟨?_, ?_⟩, ?_⟩
    · simp only [existsOneAuto, ρ, isPrefixList, ↓reduceIte]; rfl
    · intro u
      simp only [existsOneAuto, ρ]
      cases hp : isPrefixList u w0 with
      | false =>
        have hL := isPrefixList_snoc_false_of_false u w0 false hp
        have hR := isPrefixList_snoc_false_of_false u w0 true hp
        simp [hL, hR]
      | true =>
        by_cases heq : u = w0
        · subst heq
          have hL := isPrefixList_snoc_self_false w0 false
          have hR := isPrefixList_snoc_self_false w0 true
          have hw1 : ((t w0).cast (rfl : 2 = existsOneAuto.numAlpha)).val = 1 := res.property.1
          simp [hL, hR, hw1]
        · have hu0 : ((t u).cast (rfl : 2 = existsOneAuto.numAlpha)).val = 0 := res.property.2 u hp heq
          rcases isPrefixList_snoc_cases u w0 hp heq with ⟨hL, hR⟩ | ⟨hL, hR⟩
          · simp [hu0, hL, hR]
          · simp [hu0, hL, hR]
    · intro π k
      let j := max k (w0.length + 1)
      refine ⟨j, Nat.le_max_left k _, ?_⟩
      simp only [existsOneAuto, ρ]
      have hlen : (branchPrefix π j).length = j := by
        have hbl : ∀ n, (branchPrefix π n).length = n := by
          intro n
          induction n with
          | zero => rfl
          | succ m ih => simp [branchPrefix, ih]
        exact hbl j
      have hnotpref : isPrefixList (branchPrefix π j) w0 = false := by
        cases hp : isPrefixList (branchPrefix π j) w0 with
        | false => rfl
        | true =>
          have hle := isPrefixList_len_le _ w0 hp
          have hjge : w0.length + 1 ≤ j := Nat.le_max_right k _
          omega
      simp [hnotpref]

private def allZeroDetAuto : DetBuchiTreeAuto where
  numStates := 2
  numAlpha := 2
  q0 := ⟨0, by decide⟩
  delta := fun q a =>
    if q.val == 0 && a.val == 0 then (⟨0, by decide⟩, ⟨0, by decide⟩)
    else (⟨1, by decide⟩, ⟨1, by decide⟩)
  acc := fun q => q.val == 0

private theorem detRun_snoc (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha)
    (w : List Bool) (d : Bool) :
    detRun D t (w ++ [d]) =
      let p := D.delta (detRun D t w) (t w)
      if d then p.2 else p.1 := by
  have hgo : ∀ (l pref : List Bool) (q : Fin D.numStates),
      detRun.go D t pref q (l ++ [d]) =
        let p := D.delta (detRun.go D t pref q l) (t (pref ++ l))
        if d then p.2 else p.1 := by
    intro l
    induction l with
    | nil =>
      intro pref q
      simp only [List.nil_append, List.append_nil, detRun.go]
    | cons x xs ih =>
      intro pref q
      simp only [List.cons_append, detRun.go]
      rw [ih (pref ++ [x]) (if x then (D.delta q (t pref)).2 else (D.delta q (t pref)).1)]
      simp only [List.append_assoc, List.singleton_append]
  cases w with
  | nil =>
    simp only [List.nil_append, detRun, detRun.go]
  | cons x xs =>
    simp only [List.cons_append, detRun]
    have h1 := hgo (x :: xs) [] D.q0
    simp only [List.cons_append, List.nil_append] at h1
    exact h1

private theorem allZeroDetAuto_step_a1 (q : Fin allZeroDetAuto.numStates)
    (a : Fin allZeroDetAuto.numAlpha) (ha : a.val = 1) (b : Bool) :
    (if b then (allZeroDetAuto.delta q a).2 else (allZeroDetAuto.delta q a).1).val = 1 := by
  dsimp only [allZeroDetAuto]
  rw [ha]
  cases b <;> simp

private theorem allZeroDetAuto_step_q1 (q : Fin allZeroDetAuto.numStates)
    (a : Fin allZeroDetAuto.numAlpha) (hq : q.val = 1) (b : Bool) :
    (if b then (allZeroDetAuto.delta q a).2 else (allZeroDetAuto.delta q a).1).val = 1 := by
  dsimp only [allZeroDetAuto]
  rw [hq]
  cases b <;> rfl

private theorem allZeroDetAuto_step_q0_a0 (q : Fin allZeroDetAuto.numStates)
    (a : Fin allZeroDetAuto.numAlpha) (hq : q.val = 0) (ha : a.val = 0) (b : Bool) :
    (if b then (allZeroDetAuto.delta q a).2 else (allZeroDetAuto.delta q a).1).val = 0 := by
  dsimp only [allZeroDetAuto]
  rw [hq, ha]
  cases b <;> rfl

private theorem allZero_dbta :
    ∃ D : DetBuchiTreeAuto, ∃ hD : D.numAlpha = 2,
      ∀ t : InfTree 2,
        DetLang D (fun w => (t w).cast hD.symm) ↔ ¬ ∃ w : List Bool, (t w).val = 1 := by
  refine ⟨allZeroDetAuto, rfl, fun t => ?_⟩
  let t' : InfTree allZeroDetAuto.numAlpha := fun w => (t w).cast (rfl : 2 = allZeroDetAuto.numAlpha)
  change DetLang allZeroDetAuto t' ↔ ¬ ∃ w : List Bool, (t w).val = 1
  constructor
  · intro hlang ⟨w, hw⟩
    let π : Nat → Bool := fun i => if i < w.length then listGetD w i else false
    have hprefw : branchPrefix π w.length = w := branchPrefix_of_list w (fun _ => false)
    have htw1 : (t' w).val = 1 := hw
    have h1_next : (detRun allZeroDetAuto t' (branchPrefix π (w.length + 1))).val = 1 := by
      rw [branchPrefix, detRun_snoc allZeroDetAuto t', hprefw]
      exact allZeroDetAuto_step_a1 (detRun allZeroDetAuto t' w) (t' w) htw1 (π w.length)
    have hstay1 : ∀ d, (detRun allZeroDetAuto t' (branchPrefix π (w.length + 1 + d))).val = 1 := by
      intro d
      induction d with
      | zero => exact h1_next
      | succ s ih =>
        rw [show w.length + 1 + (s + 1) = (w.length + 1 + s) + 1 by omega]
        rw [branchPrefix, detRun_snoc allZeroDetAuto t']
        exact allZeroDetAuto_step_q1 _ _ ih (π (w.length + 1 + s))
    rcases hlang π (w.length + 1) with ⟨j, hj, hja⟩
    have hjeq : w.length + 1 + (j - (w.length + 1)) = j := by omega
    rw [← hjeq] at hja
    change ((detRun allZeroDetAuto t' (branchPrefix π (w.length + 1 + (j - (w.length + 1))))).val == 0) = true at hja
    rw [hstay1 (j - (w.length + 1))] at hja
    cases hja
  · intro hnot
    have hall0 : ∀ w : List Bool, (t' w).val = 0 := by
      intro w
      have hlt := (t w).isLt
      by_cases h1 : (t w).val = 1
      · exact absurd ⟨w, h1⟩ hnot
      · change (t w).val = 0; omega
    have hstay0 : ∀ w : List Bool, (detRun allZeroDetAuto t' w).val = 0 := by
      apply list_snoc_ind
      · rfl
      · intro u b ih
        rw [detRun_snoc allZeroDetAuto t']
        exact allZeroDetAuto_step_q0_a0 _ _ ih (hall0 u) b
    intro π k
    refine ⟨k, Nat.le_refl k, ?_⟩
    change ((detRun allZeroDetAuto t' (branchPrefix π k)).val == 0) = true
    rw [hstay0 (branchPrefix π k)]
    rfl

private theorem detRun_eq_of_branch_agree (D : DetBuchiTreeAuto)
    (t1 t2 : InfTree D.numAlpha) (π : Nat → Bool)
    (hagree : ∀ k : Nat, t1 (branchPrefix π k) = t2 (branchPrefix π k)) :
    ∀ k : Nat, detRun D t1 (branchPrefix π k) = detRun D t2 (branchPrefix π k) := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [branchPrefix, detRun_snoc, ih, hagree m]

private theorem existsOne_not_dbta (D : DetBuchiTreeAuto) (hD : D.numAlpha = 2) :
    ¬ ∀ t : InfTree 2,
      DetLang D (fun w => (t w).cast hD.symm) ↔ ∃ w : List Bool, (t w).val = 1 := by
  intro hrec
  let t0 : InfTree 2 := fun _ => ⟨0, by decide⟩
  have hnot0 : ¬ DetLang D (fun w => (t0 w).cast hD.symm) := by
    intro hacc0
    rcases (hrec t0).mp hacc0 with ⟨w, hw⟩
    simp [t0] at hw
  have hex_bad : ∃ (π : Nat → Bool) (k : Nat),
      ∀ j : Nat, k ≤ j → D.acc (detRun D (fun w => (t0 w).cast hD.symm) (branchPrefix π j)) = false := by
    by_cases h1 : ∃ (π : Nat → Bool) (k : Nat),
        ∀ j : Nat, k ≤ j → D.acc (detRun D (fun w => (t0 w).cast hD.symm) (branchPrefix π j)) = false
    · exact h1
    · exfalso
      apply hnot0
      intro π k
      by_cases h2 : ∃ j : Nat, k ≤ j ∧
          D.acc (detRun D (fun w => (t0 w).cast hD.symm) (branchPrefix π j)) = true
      · exact h2
      · exfalso
        apply h1
        refine ⟨π, k, fun j hj => ?_⟩
        cases ha : D.acc (detRun D (fun w => (t0 w).cast hD.symm) (branchPrefix π j)) with
        | false => rfl
        | true => exact absurd ⟨j, hj, ha⟩ h2
  rcases hex_bad with ⟨π, k, hbad⟩
  let wOff : List Bool := branchPrefix π k ++ [!(π k)]
  let t1 : InfTree 2 := fun w => if w == wOff then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have h1_in : ∃ w : List Bool, (t1 w).val = 1 := ⟨wOff, by simp [t1]⟩
  have h1_acc : DetLang D (fun w => (t1 w).cast hD.symm) := (hrec t1).mpr h1_in
  have hne_pref : ∀ m : Nat, branchPrefix π m ≠ wOff := by
    intro m heq
    have hbl : ∀ n, (branchPrefix π n).length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ r ih => simp [branchPrefix, ih]
    have hlen : m = k + 1 := by
      have h1 := congrArg List.length heq
      simp only [hbl, wOff, List.length_append, List.length_singleton] at h1
      exact h1
    subst hlen
    simp only [branchPrefix, wOff] at heq
    have hlast := List.append_inj_right' heq rfl
    have hbit : π k = !(π k) := by
      injection hlast
    cases hpk : π k <;> rw [hpk] at hbit <;> cases hbit
  have hagree : ∀ m : Nat,
      (t0 (branchPrefix π m)).cast hD.symm = (t1 (branchPrefix π m)).cast hD.symm := by
    intro m
    congr 1
    simp only [t0, t1]
    have hbeq : (branchPrefix π m == wOff) = false := by
      cases hb : (branchPrefix π m == wOff) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) (hne_pref m)
    rw [hbeq]
    rfl
  have hrun_eq := detRun_eq_of_branch_agree D
    (fun w => (t0 w).cast hD.symm) (fun w => (t1 w).cast hD.symm) π hagree
  rcases h1_acc π k with ⟨j, hj, hja⟩
  rw [← hrun_eq j, hbad j hj] at hja
  cases hja

end OMA.S_mo_260002

theorem OMA.solution : type_of% @OMA.S_mo_260002.main :=
  ⟨OMA.S_mo_260002.emptiness_decidable,
   OMA.S_mo_260002.regular_tree_basis,
   OMA.S_mo_260002.closure_union,
   OMA.S_mo_260002.closure_inter,
   OMA.S_mo_260002.closure_projection,
   ⟨OMA.S_mo_260002.existsOne_nbta,
    OMA.S_mo_260002.allZero_dbta,
    OMA.S_mo_260002.existsOne_not_dbta⟩⟩
