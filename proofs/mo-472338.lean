import OMAStatements.S_mo_472338

open OMA.S_mo_472338

/-! ## Section 1: List and initial-segment helpers -/

private theorem list_get_append_left :
    ∀ (l₁ l₂ : List Bool) (i : Nat) (h₁ : i < l₁.length) (h₂ : i < (l₁ ++ l₂).length),
      (l₁ ++ l₂).get ⟨i, h₂⟩ = l₁.get ⟨i, h₁⟩ := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ h₁ _; exact False.elim (Nat.not_lt_zero _ h₁)
  | cons a as ih =>
    intro l₂ i h₁ h₂
    cases i with
    | zero => rfl
    | succ i => exact ih l₂ i (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

private theorem list_get_append_right :
    ∀ (l₁ l₂ : List Bool) (i : Nat) (_ : l₁.length ≤ i)
      (h₁ : i < (l₁ ++ l₂).length) (h₂ : i - l₁.length < l₂.length),
      (l₁ ++ l₂).get ⟨i, h₁⟩ = l₂.get ⟨i - l₁.length, h₂⟩ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ i _ h₁ h₂
    rfl
  | cons a as ih =>
    intro l₂ i hge h₁ h₂
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hge)
    | succ i =>
      have hsub : i + 1 - (a :: as).length = i - as.length := Nat.succ_sub_succ_eq_sub i as.length
      have h₂' : i - as.length < l₂.length := hsub ▸ h₂
      have hfin : (⟨i + 1 - (a :: as).length, h₂⟩ : Fin l₂.length) = ⟨i - as.length, h₂'⟩ :=
        Fin.ext hsub
      exact (ih l₂ i (Nat.le_of_succ_le_succ hge) (Nat.lt_of_succ_lt_succ h₁) h₂').trans
        (congrArg l₂.get hfin.symm)


private theorem initSeg_length (c : Nat → Bool) (n : Nat) :
    (initSeg c n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (initSeg c n ++ [c n]).length = n + 1
    rw [List.length_append, ih]
    rfl

private theorem initSeg_get (c : Nat → Bool) (n : Nat) (i : Nat) (hi : i < (initSeg c n).length) :
    (initSeg c n).get ⟨i, hi⟩ = c i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    have hlen : (initSeg c n).length = n := initSeg_length c n
    have hi' : i < n + 1 := by
      rw [initSeg_length] at hi
      exact hi
    by_cases hlt : i < n
    · have hi1 : i < (initSeg c n).length := hlen.symm ▸ hlt
      change (initSeg c n ++ [c n]).get ⟨i, hi⟩ = c i
      rw [list_get_append_left (initSeg c n) [c n] i hi1 hi]
      exact ih hi1
    · have heq : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi') (Nat.le_of_not_lt hlt)
      subst heq
      have hge : (initSeg c i).length ≤ i := Nat.le_of_eq hlen
      change (initSeg c i ++ [c i]).get ⟨i, hi⟩ = c i
      have hsub : i - (initSeg c i).length = 0 := by
        rw [hlen, Nat.sub_self]
      have hi2 : i - (initSeg c i).length < [c i].length := by
        rw [hsub]; exact Nat.zero_lt_one
      rw [list_get_append_right (initSeg c i) [c i] i hge hi hi2]
      have hidx : (⟨i - (initSeg c i).length, hi2⟩ : Fin [c i].length) = ⟨0, Nat.zero_lt_one⟩ := by
        apply Fin.ext
        exact hsub
      rw [hidx]
      rfl

private theorem list_eq_initSeg (c : Nat → Bool) (s : List Bool)
    (h : ∀ (i : Nat) (hi : i < s.length), s.get ⟨i, hi⟩ = c i) :
    s = initSeg c s.length := by
  apply List.ext_get
  · exact (initSeg_length c s.length).symm
  · intro i hi1 hi2
    exact (h i hi1).trans (initSeg_get c s.length i hi2).symm

/-! ## Section 2: Part 1 — Cohen real forcing in an `FSForcingTower` -/

private theorem forcesBit_down {P : ForcingPoset} (T : FSForcingTower P)
    {p q : P.Carrier} {n : Nat} {b : Bool}
    (hqp : P.le q p) (hp : ForcesBit T p n b) : ForcesBit T q n b := by
  cases b with
  | false => exact T.down0 hqp hp
  | true => exact T.down1 hqp hp

private theorem forcesSeq_down {P : ForcingPoset} (T : FSForcingTower P)
    {p q : P.Carrier} {s : List Bool}
    (hqp : P.le q p) (hp : ForcesSeq T p s) : ForcesSeq T q s :=
  fun i hi => forcesBit_down T hqp (hp i hi)

private theorem forcesSeq_snoc {P : ForcingPoset} (T : FSForcingTower P)
    {p : P.Carrier} {t : List Bool} {b : Bool}
    (ht : ForcesSeq T p t) (hb : ForcesBit T p t.length b) :
    ForcesSeq T p (t ++ [b]) := by
  intro i hi
  have hi' : i < t.length + 1 := by
    rw [List.length_append] at hi
    exact hi
  by_cases hlt : i < t.length
  · rw [list_get_append_left t [b] i hlt hi]
    exact ht i hlt
  · have heq : i = t.length := Nat.le_antisymm (Nat.le_of_lt_succ hi') (Nat.le_of_not_lt hlt)
    have hge : t.length ≤ i := Nat.le_of_eq heq.symm
    have hsub : i - t.length = 0 := by rw [heq, Nat.sub_self]
    have hi2 : i - t.length < [b].length := by rw [hsub]; exact Nat.zero_lt_one
    rw [list_get_append_right t [b] i hge hi hi2]
    have hidx : (⟨i - t.length, hi2⟩ : Fin [b].length) = ⟨0, Nat.zero_lt_one⟩ := by
      apply Fin.ext
      exact hsub
    rw [hidx, heq]
    exact hb

private theorem decide_prefix_in_stage {P : ForcingPoset} (T : FSForcingTower P)
    (k : Nat) : ∀ (j : Nat), j ≤ k → ∀ (p : P.Carrier), T.inStage k p →
      ∃ q : P.Carrier, ∃ t : List Bool,
        P.le q p ∧ T.inStage k q ∧ t.length = j ∧ ForcesSeq T q t := by
  intro j
  induction j with
  | zero =>
    intro _ p hp
    exact ⟨p, [], P.le_refl p, hp, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ j ih =>
    intro hjk p hp
    rcases ih (Nat.le_of_succ_le hjk) p hp with ⟨q, t, hqp, hq, htlen, hqt⟩
    rcases T.decide_in_stage hjk hq with ⟨r, hrq, hr, hdec⟩
    have hrt : ForcesSeq T r t := forcesSeq_down T hrq hqt
    cases hdec with
    | inl h0 =>
      refine ⟨r, t ++ [false], P.le_trans hrq hqp, hr, ?_, ?_⟩
      · rw [List.length_append, htlen]; rfl
      · exact forcesSeq_snoc T hrt (htlen.symm ▸ h0)
    | inr h1 =>
      refine ⟨r, t ++ [true], P.le_trans hrq hqp, hr, ?_, ?_⟩
      · rw [List.length_append, htlen]; rfl
      · exact forcesSeq_snoc T hrt (htlen.symm ▸ h1)

private theorem extend_seq_tail {P : ForcingPoset} (T : FSForcingTower P) :
    ∀ (u : List Bool) (k : Nat) (t : List Bool), t.length = k →
      ∀ (p : P.Carrier), T.inStage k p → ForcesSeq T p t →
        ∃ q : P.Carrier, P.le q p ∧ ForcesSeq T q (t ++ u) := by
  intro u
  induction u with
  | nil =>
    intro k t _ p _ hpt
    refine ⟨p, P.le_refl p, ?_⟩
    rw [List.append_nil]
    exact hpt
  | cons b rest ih =>
    intro k t htlen p hp hpt
    have hstep : ∃ q : P.Carrier, P.le q p ∧ T.inStage (k + 1) q ∧ ForcesBit T q k b := by
      cases b with
      | false => exact T.split0 hp
      | true => exact T.split1 hp
    rcases hstep with ⟨q, hqp, hq, hqb⟩
    have hqt : ForcesSeq T q (t ++ [b]) :=
      forcesSeq_snoc T (forcesSeq_down T hqp hpt) (htlen.symm ▸ hqb)
    have htlen' : (t ++ [b]).length = k + 1 := by
      rw [List.length_append, htlen]; rfl
    rcases ih (k + 1) (t ++ [b]) htlen' q hq hqt with ⟨r, hrq, hru⟩
    refine ⟨r, P.le_trans hrq hqp, ?_⟩
    rw [List.append_assoc] at hru
    exact hru

private theorem cohen_dense_forced {P : ForcingPoset} (T : FSForcingTower P)
    (D : List Bool → Prop) (hD : IsCohenDense D) :
    IsDense P (fun p => ∃ s : List Bool, D s ∧ ForcesSeq T p s) := by
  intro p
  rcases T.finite_support p with ⟨k, hk⟩
  rcases decide_prefix_in_stage T k k (Nat.le_refl k) p hk with ⟨q, t, hqp, hq, htlen, hqt⟩
  rcases hD t with ⟨s, ⟨u, rfl⟩, hs⟩
  rcases extend_seq_tail T u k t htlen q hq hqt with ⟨r, hrq, hrtu⟩
  exact ⟨r, P.le_trans hrq hqp, t ++ u, hs, hrtu⟩

private theorem new_real_dense {P : ForcingPoset} (T : FSForcingTower P)
    (x : Nat → Bool) :
    IsDense P (fun p => ∃ n : Nat, ForcesBit T p n (!x n)) := by
  intro p
  rcases T.finite_support p with ⟨n, hn⟩
  cases hx : x n with
  | false =>
    rcases T.split1 hn with ⟨q, hqp, _, h1⟩
    refine ⟨q, hqp, n, ?_⟩
    rw [hx]; exact h1
  | true =>
    rcases T.split0 hn with ⟨q, hqp, _, h0⟩
    refine ⟨q, hqp, n, ?_⟩
    rw [hx]; exact h0

private theorem filter_bit_unique {P : ForcingPoset} (T : FSForcingTower P)
    {G : P.Carrier → Prop} (hG : IsFilter P G)
    {p q : P.Carrier} {n : Nat} {b1 b2 : Bool}
    (hp : G p) (hq : G q) (h1 : ForcesBit T p n b1) (h2 : ForcesBit T q n b2) :
    b1 = b2 := by
  rcases hG.directed hp hq with ⟨r, _, hrp, hrq⟩
  have hr1 : ForcesBit T r n b1 := forcesBit_down T hrp h1
  have hr2 : ForcesBit T r n b2 := forcesBit_down T hrq h2
  cases b1 with
  | false =>
    cases b2 with
    | false => rfl
    | true => exact False.elim (T.disjoint n r ⟨hr1, hr2⟩)
  | true =>
    cases b2 with
    | false => exact False.elim (T.disjoint n r ⟨hr2, hr1⟩)
    | true => rfl

private theorem generic_filter_cohen_real {P : ForcingPoset} (T : FSForcingTower P)
    (G : P.Carrier → Prop) (𝒟 : (List Bool → Prop) → Prop)
    (hG : IsFilter P G)
    (hdec : ∀ n : Nat, ∃ p : P.Carrier, G p ∧ DecidesBit T n p)
    (hgen : ∀ D : List Bool → Prop, 𝒟 D →
      ∃ p : P.Carrier, G p ∧ ∃ s : List Bool, D s ∧ ForcesSeq T p s) :
    ∃ c : Nat → Bool,
      (∀ n : Nat, ∃ p : P.Carrier, G p ∧ ForcesBit T p n (c n)) ∧
      (∀ c' : Nat → Bool,
        (∀ n : Nat, ∃ p : P.Carrier, G p ∧ ForcesBit T p n (c' n)) → c' = c) ∧
      (∀ D : List Bool → Prop, 𝒟 D → ∃ n : Nat, D (initSeg c n)) := by
  let c : Nat → Bool := fun n =>
    @ite Bool (∃ p : P.Carrier, G p ∧ T.F1 n p) (Classical.propDecidable _) true false
  have hc : ∀ n : Nat, ∃ p : P.Carrier, G p ∧ ForcesBit T p n (c n) := by
    intro n
    by_cases h1 : ∃ p : P.Carrier, G p ∧ T.F1 n p
    · rcases h1 with ⟨p, hp, hf1⟩
      refine ⟨p, hp, ?_⟩
      change ForcesBit T p n (@ite Bool (∃ q : P.Carrier, G q ∧ T.F1 n q) (Classical.propDecidable _) true false)
      rw [if_pos ⟨p, hp, hf1⟩]
      exact hf1
    · rcases hdec n with ⟨p, hp, h01⟩
      cases h01 with
      | inl hf0 =>
        refine ⟨p, hp, ?_⟩
        change ForcesBit T p n (@ite Bool (∃ q : P.Carrier, G q ∧ T.F1 n q) (Classical.propDecidable _) true false)
        rw [if_neg h1]
        exact hf0
      | inr hf1 => exact False.elim (h1 ⟨p, hp, hf1⟩)
  refine ⟨c, hc, ?_, ?_⟩
  · intro c' hc'
    funext n
    rcases hc' n with ⟨p, hp, hbp⟩
    rcases hc n with ⟨q, hq, hbq⟩
    exact filter_bit_unique T hG hp hq hbp hbq
  · intro D hD
    rcases hgen D hD with ⟨p, hp, s, hDs, hps⟩
    have hs : s = initSeg c s.length := by
      apply list_eq_initSeg c s
      intro i hi
      rcases hc i with ⟨q, hq, hbq⟩
      exact filter_bit_unique T hG hp hq (hps i hi) hbq
    exact ⟨s.length, hs ▸ hDs⟩

/-! ## Section 3: Part 2 — Concrete finite-support product of nontrivial forcing posets -/

private def updateFSProd (Q : Nat → ForcingPoset)
    (p : FSProdElem Q) (n : Nat) (x : (Q n).Carrier) : FSProdElem Q where
  val m := if h : m = n then h ▸ x else p.val m
  supp_bound := by
    rcases p.supp_bound with ⟨N, hN⟩
    refine ⟨max N (n + 1), fun m hm => ?_⟩
    have hmN : N ≤ m := Nat.le_trans (Nat.le_max_left N (n + 1)) hm
    have hmn : n + 1 ≤ m := Nat.le_trans (Nat.le_max_right N (n + 1)) hm
    have hne : m ≠ n := fun heq => Nat.not_lt_of_ge hmn (heq ▸ Nat.lt_succ_self n)
    rw [dif_neg hne]
    exact hN m hmN

private theorem updateFSProd_self (Q : Nat → ForcingPoset)
    (p : FSProdElem Q) (n : Nat) (x : (Q n).Carrier) :
    (updateFSProd Q p n x).val n = x := by
  change (if h : n = n then h ▸ x else p.val n) = x
  rw [dif_pos rfl]

private theorem updateFSProd_ne (Q : Nat → ForcingPoset)
    (p : FSProdElem Q) (n m : Nat) (x : (Q n).Carrier) (hne : m ≠ n) :
    (updateFSProd Q p n x).val m = p.val m := by
  change (if h : m = n then h ▸ x else p.val m) = p.val m
  rw [dif_neg hne]

private theorem updateFSProd_le (Q : Nat → ForcingPoset)
    (p : FSProdElem Q) (n : Nat) (x : (Q n).Carrier) (hx : (Q n).le x (p.val n)) :
    (fsProdPoset Q).le (updateFSProd Q p n x) p := by
  intro m
  by_cases h : m = n
  · subst h
    rw [updateFSProd_self]
    exact hx
  · rw [updateFSProd_ne Q p n m x h]
    exact (Q m).le_refl (p.val m)

private def fsProdTower (Q : Nat → NontrivialForcingPoset) :
    FSForcingTower (fsProdPoset (fun n => (Q n).toForcingPoset)) where
  inStage k p := ∀ n : Nat, k ≤ n → p.val n = (Q n).top
  inStage_mono hmn hp n hkn := hp n (Nat.le_trans hmn hkn)
  finite_support p := p.supp_bound
  F0 n p := (Q n).le (p.val n) (Q n).witness0
  F1 n p := Incompat (Q n).toForcingPoset (p.val n) (Q n).witness0
  disjoint n p := fun ⟨h0, h1⟩ => h1 ⟨p.val n, (Q n).le_refl (p.val n), h0⟩
  down0 hqp hp := (Q _).le_trans (hqp _) hp
  down1 hqp hp := fun ⟨r, hrq, hrw⟩ => hp ⟨r, (Q _).le_trans hrq (hqp _), hrw⟩
  decide_in_stage {n k p} hnk hp := by
    by_cases hcompat : Compat (Q n).toForcingPoset (p.val n) (Q n).witness0
    · rcases hcompat with ⟨r, hrp, hrw⟩
      let q := updateFSProd (fun m => (Q m).toForcingPoset) p n r
      refine ⟨q, updateFSProd_le _ p n r hrp, ?_, Or.inl ?_⟩
      · intro m hkm
        have hne : m ≠ n := fun heq => Nat.not_lt_of_ge hkm (heq ▸ hnk)
        rw [updateFSProd_ne _ p n m r hne]
        exact hp m hkm
      · exact (updateFSProd_self (fun m => (Q m).toForcingPoset) p n r).symm ▸ hrw
    · exact ⟨p, (fsProdPoset _).le_refl p, hp, Or.inr hcompat⟩
  split0 {n p} hp := by
    let q := updateFSProd (fun m => (Q m).toForcingPoset) p n (Q n).witness0
    have htop : p.val n = (Q n).top := hp n (Nat.le_refl n)
    refine ⟨q, updateFSProd_le _ p n (Q n).witness0 (htop.symm ▸ (Q n).le_top (Q n).witness0), ?_, ?_⟩
    · intro m hm
      have hne : m ≠ n := fun heq => Nat.not_lt_of_ge hm (heq ▸ Nat.lt_succ_self n)
      rw [updateFSProd_ne _ p n m _ hne]
      exact hp m (Nat.le_trans (Nat.le_succ n) hm)
    · exact (updateFSProd_self (fun m => (Q m).toForcingPoset) p n (Q n).witness0).symm ▸
        (Q n).le_refl (Q n).witness0
  split1 {n p} hp := by
    let q := updateFSProd (fun m => (Q m).toForcingPoset) p n (Q n).witness1
    have htop : p.val n = (Q n).top := hp n (Nat.le_refl n)
    refine ⟨q, updateFSProd_le _ p n (Q n).witness1 (htop.symm ▸ (Q n).le_top (Q n).witness1), ?_, ?_⟩
    · intro m hm
      have hne : m ≠ n := fun heq => Nat.not_lt_of_ge hm (heq ▸ Nat.lt_succ_self n)
      rw [updateFSProd_ne _ p n m _ hne]
      exact hp m (Nat.le_trans (Nat.le_succ n) hm)
    · have hinc : Incompat (Q n).toForcingPoset (Q n).witness1 (Q n).witness0 :=
        fun ⟨r, hr1, hr0⟩ => (Q n).incompat_witnesses ⟨r, hr0, hr1⟩
      exact (updateFSProd_self (fun m => (Q m).toForcingPoset) p n (Q n).witness1).symm ▸ hinc

/-! ## Section 4: Part 3 — General limit step of countable cofinality -/

private theorem cofinal_lt (S : IndexedFSSystem) :
    ∀ {m n : Nat}, m < n → S.lt (S.cofinal m) (S.cofinal n) := by
  intro m n hmn
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hmn)
  | succ n ih =>
    by_cases hlt : m < n
    · exact S.lt_trans (ih hlt) (S.cofinal_strict n)
    · have heq : m = n := Nat.le_antisymm (Nat.le_of_lt_succ hmn) (Nat.le_of_not_lt hlt)
      subst heq
      exact S.cofinal_strict m

private def indexedToTower (S : IndexedFSSystem) : FSForcingTower S.poset where
  inStage n p := S.stage (S.cofinal n) p
  inStage_mono {m n p} hmn hp := by
    by_cases heq : m = n
    · subst heq; exact hp
    · exact S.stage_mono (cofinal_lt S (Nat.lt_of_le_of_ne hmn heq)) hp
  finite_support p := by
    rcases S.finite_support p with ⟨i, hi⟩
    rcases S.cofinal_unbounded i with ⟨n, hn⟩
    exact ⟨n, S.stage_mono hn hi⟩
  F0 := S.stepF0
  F1 := S.stepF1
  disjoint := S.step_disjoint
  down0 := S.step_down0
  down1 := S.step_down1
  decide_in_stage hnk hp := S.step_decide (cofinal_lt S hnk) hp
  split0 hp := S.step_split0 hp
  split1 hp := S.step_split1 hp

/-! ## Section 5: Final solution -/

theorem OMA.solution : type_of% @OMA.S_mo_472338.main :=
  ⟨fun _ T =>
    ⟨cohen_dense_forced T,
     new_real_dense T,
     generic_filter_cohen_real T⟩,
   fun Q => ⟨fsProdTower Q, fun _ _ => Iff.rfl⟩,
   fun S => ⟨indexedToTower S, rfl, rfl⟩⟩
