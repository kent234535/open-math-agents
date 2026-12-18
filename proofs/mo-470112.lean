import OMAStatements.S_mo_470112

/-!
# Proof of MathOverflow 470112: Effective Gaps in the c.e. Degrees

Complete first-principles, constructive proof of all six parts,
using only `Mathlib.Init` and zero `Classical.choice`.
-/

namespace OMA.S_mo_470112

/-! ## Part 1: Basic Preorder Lemmas and Structural Theory of Unfilled Gaps -/

private theorem lt_trans (P : IndexedPreorder) {x y z : Nat}
    (hxy : P.lt x y) (hyz : P.lt y z) : P.lt x z :=
  ⟨P.le_trans x y z hxy.1 hyz.1, fun hzx => hxy.2 (P.le_trans y z x hyz.1 hzx)⟩

private theorem lt_asymm (P : IndexedPreorder) {x y : Nat}
    (hxy : P.lt x y) (hyx : P.lt y x) : False :=
  hxy.2 hyx.1

private theorem comp_symm (P : IndexedPreorder) {x y : Nat}
    (h : P.comp x y) : P.comp y x :=
  match h with
  | Or.inl hxy => Or.inr hxy
  | Or.inr hyx => Or.inl hyx

private theorem gap_c_mono (P : IndexedPreorder) (c d : Nat → Nat)
    (hstep : ∀ i, P.lt (c i) (c (i + 1)) ∧ P.lt (c (i + 1)) (d (i + 1)) ∧ P.lt (d (i + 1)) (d i)) :
    ∀ i j, i < j → P.lt (c i) (c j) := by
  intro i j hij
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ k ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with
    | inl hik => exact lt_trans P (ih hik) (hstep k).1
    | inr hik =>
      subst hik
      exact (hstep i).1

private theorem gap_d_anti (P : IndexedPreorder) (c d : Nat → Nat)
    (hstep : ∀ i, P.lt (c i) (c (i + 1)) ∧ P.lt (c (i + 1)) (d (i + 1)) ∧ P.lt (d (i + 1)) (d i)) :
    ∀ i j, i < j → P.lt (d j) (d i) := by
  intro i j hij
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ k ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with
    | inl hik => exact lt_trans P (hstep k).2.2 (ih hik)
    | inr hik =>
      subst hik
      exact (hstep i).2.2

private theorem gap_c_lt_d_diag (P : IndexedPreorder) (c d : Nat → Nat)
    (hstep : ∀ i, P.lt (c i) (c (i + 1)) ∧ P.lt (c (i + 1)) (d (i + 1)) ∧ P.lt (d (i + 1)) (d i)) :
    ∀ i, P.lt (c i) (d i) := by
  intro i
  cases i with
  | zero =>
    exact lt_trans P (hstep 0).1 (lt_trans P (hstep 0).2.1 (hstep 0).2.2)
  | succ k =>
    exact (hstep k).2.1

private theorem gap_c_lt_d_all (P : IndexedPreorder) (c d : Nat → Nat)
    (hstep : ∀ i, P.lt (c i) (c (i + 1)) ∧ P.lt (c (i + 1)) (d (i + 1)) ∧ P.lt (d (i + 1)) (d i)) :
    ∀ i j, P.lt (c i) (d j) := by
  intro i j
  cases Nat.lt_trichotomy i j with
  | inl hij =>
    exact lt_trans P (gap_c_mono P c d hstep i j hij) (gap_c_lt_d_diag P c d hstep j)
  | inr h =>
    cases h with
    | inl heq =>
      subst heq
      exact gap_c_lt_d_diag P c d hstep i
    | inr hji =>
      exact lt_trans P (gap_c_lt_d_diag P c d hstep i) (gap_d_anti P c d hstep j i hji)

private theorem gap_interval_of_endpoints (P : IndexedPreorder) (c d : Nat → Nat)
    (hgap : IsGap P c d) (a b : Nat) (ha : P.lt a (c 0)) (hb : P.lt (d 0) b) :
    IsIntervalGap P a b c d := by
  refine ⟨hgap, fun i => ?_⟩
  cases i with
  | zero => exact ⟨ha, hb⟩
  | succ k =>
    refine ⟨lt_trans P ha (gap_c_mono P c d hgap.1 0 (k + 1) (Nat.zero_lt_succ k)),
            lt_trans P (gap_d_anti P c d hgap.1 0 (k + 1) (Nat.zero_lt_succ k)) hb⟩

private theorem strict_mono_ge (f : Nat → Nat) (hf : ∀ i, f i < f (i + 1)) :
    ∀ i, i ≤ f i := by
  intro i
  induction i with
  | zero => exact Nat.zero_le (f 0)
  | succ k ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hf k))

private theorem gap_subseq (P : IndexedPreorder) (a b : Nat) (c d f : Nat → Nat)
    (hig : IsIntervalGap P a b c d) (hf : ∀ i, f i < f (i + 1)) :
    IsIntervalGap P a b (fun i => c (f i)) (fun i => d (f i)) := by
  have hstep := hig.1.1
  have hcm := gap_c_mono P c d hstep
  have hda := gap_d_anti P c d hstep
  have hdiag := gap_c_lt_d_diag P c d hstep
  refine ⟨⟨fun i => ⟨hcm (f i) (f (i + 1)) (hf i), hdiag (f (i + 1)), hda (f i) (f (i + 1)) (hf i)⟩, ?_⟩,
          fun i => hig.2 (f i)⟩
  intro ⟨e, he⟩
  apply hig.1.2
  refine ⟨e, fun n => ?_⟩
  have hle : n ≤ f n := strict_mono_ge f hf n
  cases Nat.lt_or_eq_of_le hle with
  | inl hlt =>
    exact ⟨lt_trans P (hcm n (f n) hlt) (he n).1, lt_trans P (he n).2 (hda n (f n) hlt)⟩
  | inr heq =>
    rw [heq]
    exact he n

private theorem gap_no_cofinal_filler (P : IndexedPreorder) (c d : Nat → Nat)
    (hgap : IsGap P c d) :
    ¬ ∃ e, ∀ n, ∃ i, n ≤ i ∧ P.lt (c i) e ∧ P.lt e (d i) := by
  intro ⟨e, he⟩
  apply hgap.2
  refine ⟨e, fun n => ?_⟩
  rcases he n with ⟨i, hni, hci, hdi⟩
  cases Nat.lt_or_eq_of_le hni with
  | inl hlt =>
    exact ⟨lt_trans P (gap_c_mono P c d hgap.1 n i hlt) hci,
           lt_trans P hdi (gap_d_anti P c d hgap.1 n i hlt)⟩
  | inr heq =>
    subst heq
    exact ⟨hci, hdi⟩

/-! ## Part 2: Effective Dense (a, b)-Gaps (Constructive Diagonalization) -/

private def ltBool (P : EffectiveDensePreorder) (x y : Nat) : Bool :=
  P.leBool x y && !P.leBool y x

private theorem ltBool_iff (P : EffectiveDensePreorder) (x y : Nat) :
    ltBool P x y = true ↔ P.lt x y := by
  unfold ltBool IndexedPreorder.lt
  constructor
  · intro h
    cases h1 : P.leBool x y <;> cases h2 : P.leBool y x <;> simp [h1, h2] at h
    exact ⟨(P.leBool_iff x y).mp h1, fun hyx => by
      have ht := (P.leBool_iff y x).mpr hyx
      rw [h2] at ht
      cases ht⟩
  · intro ⟨hxy, hnyx⟩
    have h1 : P.leBool x y = true := (P.leBool_iff x y).mpr hxy
    have h2 : P.leBool y x = false := by
      cases hb : P.leBool y x with
      | false => rfl
      | true => exact absurd ((P.leBool_iff y x).mp hb) hnyx
    simp [h1, h2]

private def effGapStep (P : EffectiveDensePreorder) (e : Nat) (p : Nat × Nat) : Nat × Nat :=
  if ltBool P p.1 e && ltBool P e p.2 then
    let c' := P.mid p.1 e
    let d' := P.mid c' e
    (c', d')
  else
    let c' := P.mid p.1 p.2
    let d' := P.mid c' p.2
    (c', d')

private def effGapPair (P : EffectiveDensePreorder) (a b : Nat) : Nat → Nat × Nat
  | 0 =>
    let c0 := P.mid a b
    let d0 := P.mid c0 b
    (c0, d0)
  | i + 1 => effGapStep P i (effGapPair P a b i)

private theorem effGapStep_spec (P : EffectiveDensePreorder) (e : Nat) (p : Nat × Nat)
    (hp : P.lt p.1 p.2) :
    P.lt p.1 (effGapStep P e p).1 ∧
    P.lt (effGapStep P e p).1 (effGapStep P e p).2 ∧
    P.lt (effGapStep P e p).2 p.2 := by
  unfold effGapStep
  cases hcond : (ltBool P p.1 e && ltBool P e p.2) with
  | true =>
    simp only [↓reduceIte]
    have h1 : ltBool P p.1 e = true := by
      cases ha : ltBool P p.1 e <;> simp [ha] at hcond
      rfl
    have h2 : ltBool P e p.2 = true := by
      cases hb : ltBool P e p.2 <;> simp [h1, hb] at hcond
      rfl
    have hpe : P.lt p.1 e := (ltBool_iff P p.1 e).mp h1
    have hep : P.lt e p.2 := (ltBool_iff P e p.2).mp h2
    have hm1 := P.mid_spec p.1 e hpe
    have hm2 := P.mid_spec (P.mid p.1 e) e hm1.2
    exact ⟨hm1.1, hm2.1, lt_trans P.toIndexedPreorder hm2.2 hep⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hm1 := P.mid_spec p.1 p.2 hp
    have hm2 := P.mid_spec (P.mid p.1 p.2) p.2 hm1.2
    exact ⟨hm1.1, hm2.1, hm2.2⟩

private theorem effGapPair_lt (P : EffectiveDensePreorder) (a b : Nat) (hab : P.lt a b) :
    ∀ i, P.lt (effGapPair P a b i).1 (effGapPair P a b i).2 := by
  intro i
  induction i with
  | zero =>
    unfold effGapPair
    have hm1 := P.mid_spec a b hab
    exact (P.mid_spec (P.mid a b) b hm1.2).1
  | succ k ih =>
    exact (effGapStep_spec P k (effGapPair P a b k) ih).2.1

private theorem effGap_isIntervalGap (P : EffectiveDensePreorder) (a b : Nat) (hab : P.lt a b) :
    IsIntervalGap P.toIndexedPreorder a b
      (fun i => (effGapPair P a b i).1)
      (fun i => (effGapPair P a b i).2) := by
  have hstep : ∀ i,
      P.lt (effGapPair P a b i).1 (effGapPair P a b (i + 1)).1 ∧
      P.lt (effGapPair P a b (i + 1)).1 (effGapPair P a b (i + 1)).2 ∧
      P.lt (effGapPair P a b (i + 1)).2 (effGapPair P a b i).2 :=
    fun i => effGapStep_spec P i (effGapPair P a b i) (effGapPair_lt P a b hab i)
  have hgap : IsGap P.toIndexedPreorder
      (fun i => (effGapPair P a b i).1)
      (fun i => (effGapPair P a b i).2) := by
    refine ⟨hstep, ?_⟩
    intro ⟨e, he⟩
    have h1 : ltBool P (effGapPair P a b e).1 e = true :=
      (ltBool_iff P (effGapPair P a b e).1 e).mpr (he e).1
    have h2 : ltBool P e (effGapPair P a b e).2 = true :=
      (ltBool_iff P e (effGapPair P a b e).2).mpr (he e).2
    have hcond : (ltBool P (effGapPair P a b e).1 e && ltBool P e (effGapPair P a b e).2) = true := by
      simp [h1, h2]
    have hd_lt_e : P.lt (effGapPair P a b (e + 1)).2 e := by
      show P.lt (effGapStep P e (effGapPair P a b e)).2 e
      unfold effGapStep
      simp only [hcond, ↓reduceIte]
      have hm1 := P.mid_spec (effGapPair P a b e).1 e (he e).1
      exact (P.mid_spec (P.mid (effGapPair P a b e).1 e) e hm1.2).2
    exact lt_asymm P.toIndexedPreorder (he (e + 1)).2 hd_lt_e
  have hm0 := P.mid_spec a b hab
  have hm1 := P.mid_spec (P.mid a b) b hm0.2
  exact gap_interval_of_endpoints P.toIndexedPreorder
    (fun i => (effGapPair P a b i).1) (fun i => (effGapPair P a b i).2)
    hgap a b hm0.1 hm1.2

/-! ## Part 3: No Finite Maximal Chain in a Dense Open Interval -/

private theorem list_chain_has_max (P : IndexedPreorder) (L : List Nat)
    (hC : IsChain P (fun x => x ∈ L)) (hne : L ≠ []) :
    ∃ m, m ∈ L ∧ ∀ x, x ∈ L → P.le x m := by
  induction L with
  | nil => exact absurd rfl hne
  | cons h t ih =>
    cases t with
    | nil =>
      refine ⟨h, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hnil
      · exact P.le_refl x
      · cases hnil
    | cons h' t' =>
      have hCt : IsChain P (fun x => x ∈ h' :: t') :=
        fun x y hx hy => hC x y (List.mem_cons_of_mem h hx) (List.mem_cons_of_mem h hy)
      rcases ih hCt (by intro hc; cases hc) with ⟨m, hm, hmax⟩
      have hcomp : P.comp h m := hC h m List.mem_cons_self (List.mem_cons_of_mem h hm)
      cases hcomp with
      | inl hle =>
        refine ⟨m, List.mem_cons_of_mem h hm, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hle
        · exact hmax x hxt
      | inr hle =>
        refine ⟨h, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact P.le_refl x
        · exact P.le_trans x m h (hmax x hxt) hle

private theorem no_finite_maximal_interval_chain (P : IndexedPreorder)
    (hDense : IsDense P) (a b : Nat) (hab : P.lt a b) :
    ¬ ∃ L : List Nat, IsMaximalIntervalChain P a b (fun x => x ∈ L) := by
  intro ⟨L, hM⟩
  cases L with
  | nil =>
    rcases hDense a b hab with ⟨e, hae, heb⟩
    rcases hM.2 e hae heb (fun x hx => by cases hx) with ⟨x, hx, _⟩
    cases hx
  | cons h t =>
    rcases list_chain_has_max P (h :: t) hM.1.2 (by intro hc; cases hc) with ⟨m, hm, hmax⟩
    have hmb : P.lt m b := (hM.1.1 m hm).2
    have ham : P.lt a m := (hM.1.1 m hm).1
    rcases hDense m b hmb with ⟨e, hme, heb⟩
    have hae : P.lt a e := lt_trans P ham hme
    have hcomp_all : ∀ x, x ∈ h :: t → P.comp x e :=
      fun x hx => Or.inl (P.le_trans x m e (hmax x hx) hme.1)
    rcases hM.2 e hae heb hcomp_all with ⟨x, hx, heq⟩
    exact hme.2 (P.le_trans e x m heq.2 (hmax x hx))

/-! ## Part 4: Effective Maximal Chains and Maximal Antichains -/

private def compBool (P : EffectiveDensePreorder) (x y : Nat) : Bool :=
  P.leBool x y || P.leBool y x

private theorem compBool_iff (P : EffectiveDensePreorder) (x y : Nat) :
    compBool P x y = true ↔ P.comp x y := by
  unfold compBool IndexedPreorder.comp
  constructor
  · intro h
    cases h1 : P.leBool x y with
    | true => exact Or.inl ((P.leBool_iff x y).mp h1)
    | false =>
      rw [h1, Bool.false_or] at h
      exact Or.inr ((P.leBool_iff y x).mp h)
  · intro h
    cases h with
    | inl hxy => simp [(P.leBool_iff x y).mpr hxy]
    | inr hyx => simp [(P.leBool_iff y x).mpr hyx]

private def seedOrder (a n : Nat) : Nat :=
  if n = 0 then a
  else if n ≤ a then n - 1
  else n

private def seedInv (a k : Nat) : Nat :=
  if k = a then 0
  else if k < a then k + 1
  else k

private theorem seedOrder_seedInv (a k : Nat) : seedOrder a (seedInv a k) = k := by
  unfold seedOrder seedInv
  by_cases h1 : k = a
  · simp [h1]
  · by_cases h2 : k < a
    · have hle : k + 1 ≤ a := h2
      simp [h1, h2, hle]
    · have hne : k ≠ 0 := by omega
      have hnle : ¬ k ≤ a := by omega
      simp [h1, h2, hne, hnle]

private theorem seedInv_seedOrder (a n : Nat) : seedInv a (seedOrder a n) = n := by
  unfold seedOrder seedInv
  by_cases h1 : n = 0
  · simp [h1]
  · by_cases h2 : n ≤ a
    · have hne : n - 1 ≠ a := by omega
      have hlt : n - 1 < a := by omega
      have heq : n - 1 + 1 = n := by omega
      simp [h1, h2, hne, hlt, heq]
    · have hne : n ≠ a := by omega
      have hnlt : ¬ n < a := by omega
      simp [h1, h2, hne, hnlt]

private theorem list_all_iff {α : Type} (l : List α) (p : α → Bool) :
    l.all p = true ↔ ∀ x, x ∈ l → p x = true := by
  induction l with
  | nil => simp
  | cons h t ih =>
    simp only [List.all_cons, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hh, ht⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hh
      · exact ht x hxt
    · intro hall
      exact ⟨hall h List.mem_cons_self, fun x hx => hall x (List.mem_cons_of_mem h hx)⟩

private theorem list_all_false_exists {α : Type} (l : List α) (p : α → Bool)
    (h : l.all p = false) : ∃ x, x ∈ l ∧ p x = false := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.all_cons] at h
    cases ha : p a with
    | false => exact ⟨a, List.mem_cons_self, ha⟩
    | true =>
      rw [ha, Bool.true_and] at h
      rcases ih h with ⟨x, hxt, hpx⟩
      exact ⟨x, List.mem_cons_of_mem a hxt, hpx⟩

private def greedyChainList (P : EffectiveDensePreorder) (a : Nat) : Nat → List Nat
  | 0 => [a]
  | n + 1 =>
    let prev := greedyChainList P a n
    let cand := seedOrder a (n + 1)
    if prev.all (fun x => compBool P x cand) then cand :: prev else prev

private def inGreedyChain (P : EffectiveDensePreorder) (a x : Nat) : Bool :=
  match seedInv a x with
  | 0 => true
  | n + 1 => (greedyChainList P a n).all (fun y => compBool P y x)

private theorem mem_greedyChainList_iff (P : EffectiveDensePreorder) (a : Nat) :
    ∀ n y, y ∈ greedyChainList P a n ↔ seedInv a y ≤ n ∧ inGreedyChain P a y = true := by
  intro n
  induction n with
  | zero =>
    intro y
    unfold greedyChainList inGreedyChain
    constructor
    · intro hy
      rcases List.mem_cons.mp hy with rfl | hnil
      · have h0 : seedInv y y = 0 := by unfold seedInv; simp
        simp [h0]
      · cases hnil
    · intro ⟨hle, _⟩
      have h0 : seedInv a y = 0 := Nat.eq_zero_of_le_zero hle
      have hy : y = a := by
        have := seedOrder_seedInv a y
        rw [h0] at this
        unfold seedOrder at this
        simp at this
        exact this.symm
      subst hy
      exact List.mem_cons_self
  | succ k ih =>
    intro y
    unfold greedyChainList
    dsimp only
    cases hall : (greedyChainList P a k).all (fun x => compBool P x (seedOrder a (k + 1))) with
    | true =>
      simp only [↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl heq =>
          subst heq
          have hinv : seedInv a (seedOrder a (k + 1)) = k + 1 := seedInv_seedOrder a (k + 1)
          refine ⟨Nat.le_of_eq hinv, ?_⟩
          unfold inGreedyChain
          rw [hinv]
          exact hall
        | inr hmem =>
          exact ⟨Nat.le_succ_of_le hmem.1, hmem.2⟩
      · intro ⟨hle, hin⟩
        cases Nat.lt_or_eq_of_le hle with
        | inl hlt => exact Or.inr ⟨Nat.le_of_lt_succ hlt, hin⟩
        | inr heq =>
          left
          have := seedOrder_seedInv a y
          rw [heq] at this
          exact this.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro hmem
        exact ⟨Nat.le_succ_of_le hmem.1, hmem.2⟩
      · intro ⟨hle, hin⟩
        cases Nat.lt_or_eq_of_le hle with
        | inl hlt => exact ⟨Nat.le_of_lt_succ hlt, hin⟩
        | inr heq =>
          have hy : y = seedOrder a (k + 1) := by
            have := seedOrder_seedInv a y
            rw [heq] at this
            exact this.symm
          unfold inGreedyChain at hin
          rw [heq] at hin
          dsimp only at hin
          rw [hy] at hin
          rw [hall] at hin
          cases hin

private theorem inGreedyChain_isMaximal (P : EffectiveDensePreorder) (a : Nat) :
    inGreedyChain P a a = true ∧
    IsMaximalChain P.toIndexedPreorder (fun x => inGreedyChain P a x = true) := by
  have ha : inGreedyChain P a a = true := by
    unfold inGreedyChain seedInv
    simp
  refine ⟨ha, ⟨?_, ?_⟩⟩
  · intro x y hx hy
    cases Nat.lt_trichotomy (seedInv a x) (seedInv a y) with
    | inl hlt =>
      cases hiy : seedInv a y with
      | zero => rw [hiy] at hlt; exact absurd hlt (Nat.not_lt_zero _)
      | succ k =>
        have hle : seedInv a x ≤ k := Nat.le_of_lt_succ (by rw [hiy] at hlt; exact hlt)
        have hxmem : x ∈ greedyChainList P a k := (mem_greedyChainList_iff P a k x).mpr ⟨hle, hx⟩
        unfold inGreedyChain at hy
        rw [hiy] at hy
        exact (compBool_iff P x y).mp ((list_all_iff _ _).mp hy x hxmem)
    | inr h =>
      cases h with
      | inl heq =>
        have hxy : x = y := by
          have h1 := seedOrder_seedInv a x
          have h2 := seedOrder_seedInv a y
          rw [heq] at h1
          exact h1.symm.trans h2
        subst hxy
        exact Or.inl (P.le_refl x)
      | inr hgt =>
        cases hix : seedInv a x with
        | zero => rw [hix] at hgt; exact absurd hgt (Nat.not_lt_zero _)
        | succ k =>
          have hle : seedInv a y ≤ k := Nat.le_of_lt_succ (by rw [hix] at hgt; exact hgt)
          have hymem : y ∈ greedyChainList P a k := (mem_greedyChainList_iff P a k y).mpr ⟨hle, hy⟩
          unfold inGreedyChain at hx
          rw [hix] at hx
          exact comp_symm P.toIndexedPreorder
            ((compBool_iff P y x).mp ((list_all_iff _ _).mp hx y hymem))
  · intro e hall
    have he : inGreedyChain P a e = true := by
      unfold inGreedyChain
      cases hie : seedInv a e with
      | zero => rfl
      | succ k =>
        refine (list_all_iff _ _).mpr fun z hz => ?_
        have hzin : inGreedyChain P a z = true := ((mem_greedyChainList_iff P a k z).mp hz).2
        exact (compBool_iff P z e).mpr (hall z hzin)
    exact ⟨e, he, ⟨P.le_refl e, P.le_refl e⟩⟩

private def greedyAntichainList (P : EffectiveDensePreorder) (a : Nat) : Nat → List Nat
  | 0 => [a]
  | n + 1 =>
    let prev := greedyAntichainList P a n
    let cand := seedOrder a (n + 1)
    if prev.all (fun x => !compBool P x cand) then cand :: prev else prev

private def inGreedyAntichain (P : EffectiveDensePreorder) (a x : Nat) : Bool :=
  match seedInv a x with
  | 0 => true
  | n + 1 => (greedyAntichainList P a n).all (fun y => !compBool P y x)

private theorem mem_greedyAntichainList_iff (P : EffectiveDensePreorder) (a : Nat) :
    ∀ n y, y ∈ greedyAntichainList P a n ↔ seedInv a y ≤ n ∧ inGreedyAntichain P a y = true := by
  intro n
  induction n with
  | zero =>
    intro y
    unfold greedyAntichainList inGreedyAntichain
    constructor
    · intro hy
      rcases List.mem_cons.mp hy with rfl | hnil
      · have h0 : seedInv y y = 0 := by unfold seedInv; simp
        simp [h0]
      · cases hnil
    · intro ⟨hle, _⟩
      have h0 : seedInv a y = 0 := Nat.eq_zero_of_le_zero hle
      have hy : y = a := by
        have := seedOrder_seedInv a y
        rw [h0] at this
        unfold seedOrder at this
        simp at this
        exact this.symm
      subst hy
      exact List.mem_cons_self
  | succ k ih =>
    intro y
    unfold greedyAntichainList
    dsimp only
    cases hall : (greedyAntichainList P a k).all (fun x => !compBool P x (seedOrder a (k + 1))) with
    | true =>
      simp only [↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl heq =>
          subst heq
          have hinv : seedInv a (seedOrder a (k + 1)) = k + 1 := seedInv_seedOrder a (k + 1)
          refine ⟨Nat.le_of_eq hinv, ?_⟩
          unfold inGreedyAntichain
          rw [hinv]
          exact hall
        | inr hmem =>
          exact ⟨Nat.le_succ_of_le hmem.1, hmem.2⟩
      · intro ⟨hle, hin⟩
        cases Nat.lt_or_eq_of_le hle with
        | inl hlt => exact Or.inr ⟨Nat.le_of_lt_succ hlt, hin⟩
        | inr heq =>
          left
          have := seedOrder_seedInv a y
          rw [heq] at this
          exact this.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro hmem
        exact ⟨Nat.le_succ_of_le hmem.1, hmem.2⟩
      · intro ⟨hle, hin⟩
        cases Nat.lt_or_eq_of_le hle with
        | inl hlt => exact ⟨Nat.le_of_lt_succ hlt, hin⟩
        | inr heq =>
          have hy : y = seedOrder a (k + 1) := by
            have := seedOrder_seedInv a y
            rw [heq] at this
            exact this.symm
          unfold inGreedyAntichain at hin
          rw [heq] at hin
          dsimp only at hin
          rw [hy] at hin
          rw [hall] at hin
          cases hin

private theorem inGreedyAntichain_isMaximal (P : EffectiveDensePreorder) (a : Nat) :
    inGreedyAntichain P a a = true ∧
    IsMaximalAntichain P.toIndexedPreorder (fun x => inGreedyAntichain P a x = true) := by
  have ha : inGreedyAntichain P a a = true := by
    unfold inGreedyAntichain seedInv
    simp
  refine ⟨ha, ⟨?_, ?_⟩⟩
  · intro x y hx hy hcomp
    cases Nat.lt_trichotomy (seedInv a x) (seedInv a y) with
    | inl hlt =>
      cases hiy : seedInv a y with
      | zero => rw [hiy] at hlt; exact absurd hlt (Nat.not_lt_zero _)
      | succ k =>
        have hle : seedInv a x ≤ k := Nat.le_of_lt_succ (by rw [hiy] at hlt; exact hlt)
        have hxmem : x ∈ greedyAntichainList P a k :=
          (mem_greedyAntichainList_iff P a k x).mpr ⟨hle, hx⟩
        unfold inGreedyAntichain at hy
        rw [hiy] at hy
        have hnc : (!compBool P x y) = true := (list_all_iff _ _).mp hy x hxmem
        have hc : compBool P x y = true := (compBool_iff P x y).mpr hcomp
        rw [hc] at hnc
        cases hnc
    | inr h =>
      cases h with
      | inl heq =>
        have hxy : x = y := by
          have h1 := seedOrder_seedInv a x
          have h2 := seedOrder_seedInv a y
          rw [heq] at h1
          exact h1.symm.trans h2
        subst hxy
        exact ⟨P.le_refl x, P.le_refl x⟩
      | inr hgt =>
        cases hix : seedInv a x with
        | zero => rw [hix] at hgt; exact absurd hgt (Nat.not_lt_zero _)
        | succ k =>
          have hle : seedInv a y ≤ k := Nat.le_of_lt_succ (by rw [hix] at hgt; exact hgt)
          have hymem : y ∈ greedyAntichainList P a k :=
            (mem_greedyAntichainList_iff P a k y).mpr ⟨hle, hy⟩
          unfold inGreedyAntichain at hx
          rw [hix] at hx
          have hnc : (!compBool P y x) = true := (list_all_iff _ _).mp hx y hymem
          have hc : compBool P y x = true :=
            (compBool_iff P y x).mpr (comp_symm P.toIndexedPreorder hcomp)
          rw [hc] at hnc
          cases hnc
  · intro e
    cases hin : inGreedyAntichain P a e with
    | true => exact ⟨e, hin, Or.inl (P.le_refl e)⟩
    | false =>
      unfold inGreedyAntichain at hin
      cases hie : seedInv a e with
      | zero => rw [hie] at hin; cases hin
      | succ k =>
        rw [hie] at hin
        rcases list_all_false_exists _ _ hin with ⟨z, hzmem, hzf⟩
        have hzin : inGreedyAntichain P a z = true :=
          ((mem_greedyAntichainList_iff P a k z).mp hzmem).2
        have hcz : compBool P z e = true := by
          cases hc : compBool P z e with
          | true => rfl
          | false => rw [hc] at hzf; cases hzf
        exact ⟨z, hzin, (compBool_iff P z e).mp hcz⟩

/-! ## Part 5: Non-Triviality of Maximal Antichains in Non-Linear Orders -/

private theorem maximal_antichain_nontrivial (P : IndexedPreorder) (S : Nat → Prop) (a b : Nat)
    (hMA : IsMaximalAntichain P S) (hSa : S a) (hnc : ¬ P.comp a b) :
    ∃ y, S y ∧ ¬ P.equiv a y ∧ ¬ P.comp a y := by
  rcases hMA.2 b with ⟨y, hSy, hcyb⟩
  have hneq : ¬ P.equiv a y := by
    intro heq
    apply hnc
    cases hcyb with
    | inl hyb => exact Or.inl (P.le_trans a y b heq.1 hyb)
    | inr hby => exact Or.inr (P.le_trans b y a hby heq.2)
  have hncay : ¬ P.comp a y := fun hcay => hneq (hMA.1 a y hSa hSy hcay)
  exact ⟨y, hSy, hneq, hncay⟩

/-! ## Part 6: Concrete Non-Linear, Non-Antisymmetric Instantiation (Dyadic × Dyadic) -/

private def tri (n : Nat) : Nat := n * (n + 1) / 2

private theorem tri_succ (n : Nat) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
    have : (n + 1) * (n + 2) = (n + 1) * n + (n + 1) * 2 := Nat.mul_add (n + 1) n 2
    rw [this, Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]
  rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private theorem tri_mono : ∀ k m, tri k ≤ tri (k + m) := by
  intro k m
  induction m with
  | zero => exact Nat.le_refl (tri k)
  | succ m ih =>
    rw [← Nat.add_assoc, tri_succ]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private def pair (a b : Nat) : Nat := tri (a + b) + b

private def unpairAux (k n : Nat) : Nat × Nat :=
  if n ≤ k then (k - n, n)
  else unpairAux (k + 1) (n - (k + 1))
termination_by n

private def unpair (n : Nat) : Nat × Nat := unpairAux 0 n

private theorem unpairAux_spec : ∀ m k b, b ≤ k + m →
    unpairAux k (tri (k + m) - tri k + b) = (k + m - b, b) := by
  intro m
  induction m with
  | zero =>
    intro k b hb
    unfold unpairAux
    have hsub : tri (k + 0) - tri k + b = b := by rw [Nat.add_zero, Nat.sub_self, Nat.zero_add]
    rw [hsub]
    have hle : b ≤ k := by omega
    simp [hle]
  | succ m ih =>
    intro k b hb
    unfold unpairAux
    have htri : tri (k + (m + 1)) = tri (k + 1 + m) := by
      have : k + (m + 1) = k + 1 + m := by omega
      rw [this]
    have hle1 : tri (k + 1) ≤ tri (k + 1 + m) := tri_mono (k + 1) m
    have hstep : tri (k + 1) = tri k + (k + 1) := tri_succ k
    have hnle : ¬ (tri (k + (m + 1)) - tri k + b ≤ k) := by omega
    have hrem : tri (k + (m + 1)) - tri k + b - (k + 1) =
        tri ((k + 1) + m) - tri (k + 1) + b := by omega
    simp only [hnle, ↓reduceIte, hrem]
    have hb' : b ≤ (k + 1) + m := by omega
    have hres := ih (k + 1) b hb'
    have hfst : (k + 1) + m - b = k + (m + 1) - b := by omega
    rw [hfst] at hres
    exact hres

private theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  unfold unpair pair
  have h := unpairAux_spec (a + b) 0 b (by omega)
  have h0 : tri 0 = 0 := rfl
  have hsub : tri (0 + (a + b)) - tri 0 + b = tri (a + b) + b := by rw [Nat.zero_add, h0, Nat.sub_zero]
  have hfst : 0 + (a + b) - b = a := by omega
  rw [hsub, hfst] at h
  exact h

private def intToNat (z : Int) : Nat :=
  match z with
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

private def natToInt (n : Nat) : Int :=
  if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

private theorem natToInt_intToNat (z : Int) : natToInt (intToNat z) = z := by
  cases z with
  | ofNat n =>
    unfold intToNat natToInt
    have hm : (2 * n) % 2 = 0 := by omega
    have hd : (2 * n) / 2 = n := by omega
    simp [hm, hd]
  | negSucc n =>
    unfold intToNat natToInt
    have hd : (2 * n + 1) / 2 = n := by omega
    simp [hd]

private def encodeDyadic (p : Int × Nat) : Nat := pair (intToNat p.1) p.2

private def decodeDyadic (n : Nat) : Int × Nat :=
  let (a, b) := unpair n
  (natToInt a, b)

private theorem decodeDyadic_encodeDyadic (p : Int × Nat) :
    decodeDyadic (encodeDyadic p) = p := by
  unfold decodeDyadic encodeDyadic
  rw [unpair_pair]
  dsimp only
  rw [natToInt_intToNat]

private def encodePair (x : (Int × Nat) × (Int × Nat)) : Nat :=
  pair (encodeDyadic x.1) (encodeDyadic x.2)

private def decodePair (n : Nat) : (Int × Nat) × (Int × Nat) :=
  let (a, b) := unpair n
  (decodeDyadic a, decodeDyadic b)

private theorem decodePair_encodePair (x : (Int × Nat) × (Int × Nat)) :
    decodePair (encodePair x) = x := by
  unfold decodePair encodePair
  rw [unpair_pair]
  dsimp only
  rw [decodeDyadic_encodeDyadic, decodeDyadic_encodeDyadic]

private def pow2Int (e : Nat) : Int := Int.ofNat (2 ^ e)

private theorem pow2Int_pos (e : Nat) : (0 : Int) < pow2Int e := by
  unfold pow2Int
  have h : 0 < 2 ^ e := Nat.pow_pos (by omega : 0 < 2)
  exact Int.ofNat_lt.mpr h

private theorem pow2Int_add (a b : Nat) : pow2Int (a + b) = pow2Int a * pow2Int b := by
  unfold pow2Int
  rw [Nat.pow_add]
  rfl

private def dyadicLeProp (p q : Int × Nat) : Prop :=
  p.1 * pow2Int q.2 ≤ q.1 * pow2Int p.2

private def dyadicLeBool (p q : Int × Nat) : Bool :=
  decide (p.1 * pow2Int q.2 ≤ q.1 * pow2Int p.2)

private theorem dyadicLeBool_iff (p q : Int × Nat) :
    dyadicLeBool p q = true ↔ dyadicLeProp p q := by
  unfold dyadicLeBool dyadicLeProp
  exact ⟨of_decide_eq_true, decide_eq_true⟩

private theorem dyadicLe_refl (p : Int × Nat) : dyadicLeProp p p :=
  Int.le_refl _

private theorem dyadicLe_trans (p q r : Int × Nat)
    (hpq : dyadicLeProp p q) (hqr : dyadicLeProp q r) : dyadicLeProp p r := by
  unfold dyadicLeProp at *
  have hpos_r : (0 : Int) < pow2Int r.2 := pow2Int_pos r.2
  have hpos_p : (0 : Int) < pow2Int p.2 := pow2Int_pos p.2
  have hpos_q : (0 : Int) < pow2Int q.2 := pow2Int_pos q.2
  have h1 : p.1 * pow2Int q.2 * pow2Int r.2 ≤ q.1 * pow2Int p.2 * pow2Int r.2 :=
    Int.mul_le_mul_of_nonneg_right hpq (Int.le_of_lt hpos_r)
  have h2 : q.1 * pow2Int r.2 * pow2Int p.2 ≤ r.1 * pow2Int q.2 * pow2Int p.2 :=
    Int.mul_le_mul_of_nonneg_right hqr (Int.le_of_lt hpos_p)
  have hmid : q.1 * pow2Int p.2 * pow2Int r.2 = q.1 * pow2Int r.2 * pow2Int p.2 := by
    rw [Int.mul_assoc, Int.mul_comm (pow2Int p.2) (pow2Int r.2), ← Int.mul_assoc]
  have h3 : p.1 * pow2Int q.2 * pow2Int r.2 ≤ r.1 * pow2Int q.2 * pow2Int p.2 :=
    Int.le_trans h1 (hmid ▸ h2)
  have hl : p.1 * pow2Int q.2 * pow2Int r.2 = p.1 * pow2Int r.2 * pow2Int q.2 := by
    rw [Int.mul_assoc, Int.mul_comm (pow2Int q.2) (pow2Int r.2), ← Int.mul_assoc]
  have hr : r.1 * pow2Int q.2 * pow2Int p.2 = r.1 * pow2Int p.2 * pow2Int q.2 := by
    rw [Int.mul_assoc, Int.mul_comm (pow2Int q.2) (pow2Int p.2), ← Int.mul_assoc]
  rw [hl, hr] at h3
  exact Int.le_of_mul_le_mul_right h3 hpos_q

private def dyadicMid (p q : Int × Nat) : Int × Nat :=
  (p.1 * pow2Int q.2 + q.1 * pow2Int p.2, p.2 + q.2 + 1)

private theorem mul_double_left (a b c : Int) :
    a * (b * c * 2) = (a * c + a * c) * b := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, Int.mul_add, Int.mul_one, Int.mul_add, Int.add_mul]
  have h1 : a * (b * c) = a * c * b := by
    rw [Int.mul_comm b c, ← Int.mul_assoc]
  rw [h1]

private theorem mul_double_right (a b c : Int) :
    a * (b * c * 2) = (a * b + a * b) * c := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, Int.mul_add, Int.mul_one, Int.mul_add, Int.add_mul, ← Int.mul_assoc]

private theorem dyadicMid_le_left (p q : Int × Nat) (h : dyadicLeProp p q) :
    dyadicLeProp p (dyadicMid p q) := by
  unfold dyadicLeProp dyadicMid at *
  dsimp only
  have hpow : pow2Int (p.2 + q.2 + 1) = pow2Int p.2 * pow2Int q.2 * 2 := by
    rw [pow2Int_add, pow2Int_add]; rfl
  rw [hpow, mul_double_left]
  exact Int.mul_le_mul_of_nonneg_right (Int.add_le_add_left h _) (Int.le_of_lt (pow2Int_pos p.2))

private theorem dyadicMid_le_right (p q : Int × Nat) (h : dyadicLeProp p q) :
    dyadicLeProp (dyadicMid p q) q := by
  unfold dyadicLeProp dyadicMid at *
  dsimp only
  have hpow : pow2Int (p.2 + q.2 + 1) = pow2Int p.2 * pow2Int q.2 * 2 := by
    rw [pow2Int_add, pow2Int_add]; rfl
  rw [hpow, mul_double_right]
  exact Int.mul_le_mul_of_nonneg_right (Int.add_le_add_right h _) (Int.le_of_lt (pow2Int_pos q.2))

private theorem dyadicMid_lt_left (p q : Int × Nat) (h : ¬ dyadicLeProp q p) :
    ¬ dyadicLeProp (dyadicMid p q) p := by
  unfold dyadicLeProp dyadicMid at *
  dsimp only
  intro hle
  apply h
  have hpow : pow2Int (p.2 + q.2 + 1) = pow2Int p.2 * pow2Int q.2 * 2 := by
    rw [pow2Int_add, pow2Int_add]; rfl
  rw [hpow, mul_double_left] at hle
  have hsum := Int.le_of_mul_le_mul_right hle (pow2Int_pos p.2)
  omega

private theorem dyadicMid_lt_right (p q : Int × Nat) (h : ¬ dyadicLeProp q p) :
    ¬ dyadicLeProp q (dyadicMid p q) := by
  unfold dyadicLeProp dyadicMid at *
  dsimp only
  intro hle
  apply h
  have hpow : pow2Int (p.2 + q.2 + 1) = pow2Int p.2 * pow2Int q.2 * 2 := by
    rw [pow2Int_add, pow2Int_add]; rfl
  rw [hpow, mul_double_right] at hle
  have hsum := Int.le_of_mul_le_mul_right hle (pow2Int_pos q.2)
  omega

private def dyadicProdPreorder : EffectiveDensePreorder where
  le x y :=
    dyadicLeProp (decodePair x).1 (decodePair y).1 ∧
    dyadicLeProp (decodePair x).2 (decodePair y).2
  le_refl x := ⟨dyadicLe_refl _, dyadicLe_refl _⟩
  le_trans _ _ _ hxy hyz :=
    ⟨dyadicLe_trans _ _ _ hxy.1 hyz.1, dyadicLe_trans _ _ _ hxy.2 hyz.2⟩
  leBool x y :=
    dyadicLeBool (decodePair x).1 (decodePair y).1 &&
    dyadicLeBool (decodePair x).2 (decodePair y).2
  leBool_iff x y := by
    simp [Bool.and_eq_true, dyadicLeBool_iff]
  mid x y :=
    encodePair (dyadicMid (decodePair x).1 (decodePair y).1,
                dyadicMid (decodePair x).2 (decodePair y).2)
  mid_spec x y hxy := by
    rcases hxy with ⟨⟨hle1, hle2⟩, hnle⟩
    constructor
    · refine ⟨?_, ?_⟩
      · show dyadicLeProp (decodePair x).1 (decodePair (encodePair _)).1 ∧
             dyadicLeProp (decodePair x).2 (decodePair (encodePair _)).2
        rw [decodePair_encodePair]
        exact ⟨dyadicMid_le_left _ _ hle1, dyadicMid_le_left _ _ hle2⟩
      · intro hback
        change dyadicLeProp (decodePair (encodePair _)).1 (decodePair x).1 ∧
               dyadicLeProp (decodePair (encodePair _)).2 (decodePair x).2 at hback
        rw [decodePair_encodePair] at hback
        apply hnle
        constructor
        · cases hb1 : dyadicLeBool (decodePair y).1 (decodePair x).1 with
          | true => exact (dyadicLeBool_iff _ _).mp hb1
          | false =>
            have h1 : ¬ dyadicLeProp (decodePair y).1 (decodePair x).1 := fun h => by
              have ht := (dyadicLeBool_iff _ _).mpr h
              rw [hb1] at ht; cases ht
            exact absurd hback.1 (dyadicMid_lt_left _ _ h1)
        · cases hb2 : dyadicLeBool (decodePair y).2 (decodePair x).2 with
          | true => exact (dyadicLeBool_iff _ _).mp hb2
          | false =>
            have h2 : ¬ dyadicLeProp (decodePair y).2 (decodePair x).2 := fun h => by
              have ht := (dyadicLeBool_iff _ _).mpr h
              rw [hb2] at ht; cases ht
            exact absurd hback.2 (dyadicMid_lt_left _ _ h2)
    · refine ⟨?_, ?_⟩
      · show dyadicLeProp (decodePair (encodePair _)).1 (decodePair y).1 ∧
             dyadicLeProp (decodePair (encodePair _)).2 (decodePair y).2
        rw [decodePair_encodePair]
        exact ⟨dyadicMid_le_right _ _ hle1, dyadicMid_le_right _ _ hle2⟩
      · intro hback
        change dyadicLeProp (decodePair y).1 (decodePair (encodePair _)).1 ∧
               dyadicLeProp (decodePair y).2 (decodePair (encodePair _)).2 at hback
        rw [decodePair_encodePair] at hback
        apply hnle
        constructor
        · cases hb1 : dyadicLeBool (decodePair y).1 (decodePair x).1 with
          | true => exact (dyadicLeBool_iff _ _).mp hb1
          | false =>
            have h1 : ¬ dyadicLeProp (decodePair y).1 (decodePair x).1 := fun h => by
              have ht := (dyadicLeBool_iff _ _).mpr h
              rw [hb1] at ht; cases ht
            exact absurd hback.1 (dyadicMid_lt_right _ _ h1)
        · cases hb2 : dyadicLeBool (decodePair y).2 (decodePair x).2 with
          | true => exact (dyadicLeBool_iff _ _).mp hb2
          | false =>
            have h2 : ¬ dyadicLeProp (decodePair y).2 (decodePair x).2 := fun h => by
              have ht := (dyadicLeBool_iff _ _).mpr h
              rw [hb2] at ht; cases ht
            exact absurd hback.2 (dyadicMid_lt_right _ _ h2)

private theorem dyadicProd_witness :
    ∃ P : EffectiveDensePreorder,
      (∃ a b, ¬ P.comp a b) ∧
      (∃ i j, i ≠ j ∧ P.equiv i j) ∧
      (∃ a b, P.lt a b ∧ ∃ c d, IsIntervalGap P.toIndexedPreorder a b c d) ∧
      (∃ A : Nat → Bool,
        IsMaximalAntichain P.toIndexedPreorder (fun x => A x = true) ∧
        ∃ x y, A x = true ∧ A y = true ∧ ¬ P.comp x y) := by
  let P := dyadicProdPreorder
  let u := encodePair ((1, 0), (0, 0))
  let v := encodePair ((0, 0), (1, 0))
  let w := encodePair ((2, 1), (0, 0))
  let z0 := encodePair ((0, 0), (0, 0))
  let z1 := encodePair ((1, 0), (1, 0))
  have hnc_uv : ¬ P.comp u v := by
    intro h
    cases h with
    | inl huv =>
      have h1 : dyadicLeProp (decodePair u).1 (decodePair v).1 := huv.1
      rw [decodePair_encodePair, decodePair_encodePair] at h1
      unfold dyadicLeProp pow2Int at h1
      exact absurd h1 (by decide)
    | inr hvu =>
      have h2 : dyadicLeProp (decodePair v).2 (decodePair u).2 := hvu.2
      rw [decodePair_encodePair, decodePair_encodePair] at h2
      unfold dyadicLeProp pow2Int at h2
      exact absurd h2 (by decide)
  have hne_uw : u ≠ w := by
    intro heq
    have hd : decodePair u = decodePair w := congrArg decodePair heq
    rw [decodePair_encodePair, decodePair_encodePair] at hd
    cases hd
  have hequiv_uw : P.equiv u w := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    · show dyadicLeProp _ _
      rw [decodePair_encodePair, decodePair_encodePair]
      unfold dyadicLeProp pow2Int
      decide
  have hlt_z01 : P.lt z0 z1 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show dyadicLeProp _ _
      rw [decodePair_encodePair, decodePair_encodePair]
      unfold dyadicLeProp pow2Int
      decide
    · show dyadicLeProp _ _
      rw [decodePair_encodePair, decodePair_encodePair]
      unfold dyadicLeProp pow2Int
      decide
    · intro hback
      have h1 : dyadicLeProp (decodePair z1).1 (decodePair z0).1 := hback.1
      rw [decodePair_encodePair, decodePair_encodePair] at h1
      unfold dyadicLeProp pow2Int at h1
      exact absurd h1 (by decide)
  have hMA := inGreedyAntichain_isMaximal P u
  rcases maximal_antichain_nontrivial P.toIndexedPreorder
      (fun x => inGreedyAntichain P u x = true) u v hMA.2 hMA.1 hnc_uv with
      ⟨y, hyin, _, hnc_uy⟩
  exact ⟨P,
    ⟨u, v, hnc_uv⟩,
    ⟨u, w, hne_uw, hequiv_uw⟩,
    ⟨z0, z1, hlt_z01, _, _, effGap_isIntervalGap P z0 z1 hlt_z01⟩,
    ⟨inGreedyAntichain P u, hMA.2, u, y, hMA.1, hyin, hnc_uy⟩⟩

end OMA.S_mo_470112

theorem OMA.solution : type_of% @OMA.S_mo_470112.main :=
  ⟨fun P c d hgap =>
      ⟨⟨OMA.S_mo_470112.gap_c_mono P c d hgap.1,
        OMA.S_mo_470112.gap_d_anti P c d hgap.1,
        OMA.S_mo_470112.gap_c_lt_d_all P c d hgap.1⟩,
       fun a b ha hb => OMA.S_mo_470112.gap_interval_of_endpoints P c d hgap a b ha hb,
       fun a b f hig hf => OMA.S_mo_470112.gap_subseq P a b c d f hig hf,
       OMA.S_mo_470112.gap_no_cofinal_filler P c d hgap⟩,
    fun P a b hab => ⟨_, _, OMA.S_mo_470112.effGap_isIntervalGap P a b hab⟩,
    fun P hDense a b hab => OMA.S_mo_470112.no_finite_maximal_interval_chain P hDense a b hab,
    fun P a =>
      ⟨⟨_, (OMA.S_mo_470112.inGreedyChain_isMaximal P a).1,
           (OMA.S_mo_470112.inGreedyChain_isMaximal P a).2⟩,
       ⟨_, (OMA.S_mo_470112.inGreedyAntichain_isMaximal P a).1,
           (OMA.S_mo_470112.inGreedyAntichain_isMaximal P a).2⟩⟩,
    fun P S a b hMA hSa hnc => OMA.S_mo_470112.maximal_antichain_nontrivial P S a b hMA hSa hnc,
    OMA.S_mo_470112.dyadicProd_witness⟩
