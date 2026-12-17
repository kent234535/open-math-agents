import OMAStatements.S_mo_426528

open OMA.S_mo_426528

-- ============================================================================
-- Section 1: Graph walks, reachability, and the unified bridge acyclicity lemma
-- ============================================================================

private theorem edgeWalk_mono {N : Nat} {wires : List (Fin N × Fin N)}
    {allow1 allow2 : Nat → Bool}
    (hmono : ∀ idx, allow1 idx = true → allow2 idx = true)
    {u v : Fin N} {tr : List Nat}
    (hw : EdgeWalk wires allow1 u v tr) :
    EdgeWalk wires allow2 u v tr := by
  induction hw with
  | nil x => exact .nil x
  | step hallow hend _ ih => exact .step (hmono _ hallow) hend ih

private theorem edgeWalk_append {N : Nat} {wires : List (Fin N × Fin N)}
    {allow : Nat → Bool} {u v w : Fin N} {tr1 tr2 : List Nat}
    (h1 : EdgeWalk wires allow u v tr1) (h2 : EdgeWalk wires allow v w tr2) :
    EdgeWalk wires allow u w (tr1 ++ tr2) := by
  induction h1 with
  | nil _ => exact h2
  | step hallow hend _ ih => exact .step hallow hend (ih h2)

private theorem edgeWalk_rev {N : Nat} {wires : List (Fin N × Fin N)}
    {allow : Nat → Bool} {u v : Fin N} {tr : List Nat}
    (hw : EdgeWalk wires allow u v tr) :
    EdgeWalk wires allow v u tr.reverse := by
  induction hw with
  | nil x => exact .nil x
  | step hallow hend _ ih =>
      rw [List.reverse_cons]
      exact edgeWalk_append ih (.step hallow hend.symm (.nil _))

private theorem reachable_trans {N : Nat} {wires : List (Fin N × Fin N)}
    {allow : Nat → Bool} {u v w : Fin N}
    (h1 : Reachable wires allow u v) (h2 : Reachable wires allow v w) :
    Reachable wires allow u w := by
  rcases h1 with ⟨tr1, hw1⟩
  rcases h2 with ⟨tr2, hw2⟩
  exact ⟨tr1 ++ tr2, edgeWalk_append hw1 hw2⟩

private theorem reachable_symm {N : Nat} {wires : List (Fin N × Fin N)}
    {allow : Nat → Bool} {u v : Fin N}
    (h : Reachable wires allow u v) :
    Reachable wires allow v u := by
  rcases h with ⟨tr, hw⟩
  exact ⟨tr.reverse, edgeWalk_rev hw⟩

private theorem isConnected_of_center {N : Nat} {wires : List (Fin N × Fin N)}
    {allow : Nat → Bool} (c : Fin N)
    (hc : ∀ v : Fin N, Reachable wires allow c v) :
    IsConnected N wires allow := by
  intro u v
  exact reachable_trans (reachable_symm (hc u)) (hc v)

/-- If no allowed wire in `tr` crosses `side`, then a walk preserves `side`. -/
private theorem walk_same_side {N : Nat} {wires : List (Fin N × Fin N)}
    {allow : Nat → Bool} (side : Fin N → Bool) (e_br : Nat)
    (hno_cross : ∀ idx a b, allow idx = true → idx ≠ e_br →
      (wires[idx]? = some (a, b) ∨ wires[idx]? = some (b, a)) → side a = side b)
    {u v : Fin N} {tr : List Nat}
    (hw : EdgeWalk wires allow u v tr) (hnot : e_br ∉ tr) :
    side u = side v := by
  induction hw with
  | nil _ => rfl
  | @step _ _ _ idx rest hallow hend _ ih =>
      have hne : idx ≠ e_br := fun heq => hnot (by rw [heq]; exact List.mem_cons_self)
      have hnot' : e_br ∉ rest := fun hm => hnot (List.mem_cons_of_mem _ hm)
      exact (hno_cross idx _ _ hallow hne hend).trans (ih hnot')

/-- Splitting a walk at an edge `e_br ∈ tr` when `tr.Nodup`. -/
private theorem walk_split_at_nodup {N : Nat} {wires : List (Fin N × Fin N)}
    {allow : Nat → Bool} {u v : Fin N} {tr : List Nat} {e_br : Nat}
    (hw : EdgeWalk wires allow u v tr) (hnodup : tr.Nodup) (hmem : e_br ∈ tr) :
    ∃ x y tr1 tr2,
      EdgeWalk wires allow u x tr1 ∧
      (wires[e_br]? = some (x, y) ∨ wires[e_br]? = some (y, x)) ∧
      EdgeWalk wires allow y v tr2 ∧
      e_br ∉ tr1 ∧ e_br ∉ tr2 := by
  induction hw with
  | nil _ => cases hmem
  | @step a b w idx rest hallow hend hw' ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hidx_not_in, hnodup_rest⟩
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · exact ⟨a, b, [], rest, .nil a, hend, hw', List.not_mem_nil, hidx_not_in⟩
      · rcases ih hnodup_rest hmem_rest with ⟨x, y, tr1, tr2, hw1, hebr, hw2, h1, h2⟩
        have hne : idx ≠ e_br := fun heq => hidx_not_in (heq ▸ hmem_rest)
        refine ⟨x, y, idx :: tr1, tr2, .step hallow hend hw1, hebr, hw2, ?_, h2⟩
        intro hm
        rcases List.mem_cons.mp hm with heq | hm1
        · exact hne heq.symm
        · exact h1 hm1

/-- **Unified Bridge Lemma**: if `e_br` is the ONLY allowed wire crossing `side`
    (connecting opposite sides), then NO `Nodup` closed walk can contain `e_br`. -/
private theorem no_bridge_in_nodup_cycle {N : Nat} {wires : List (Fin N × Fin N)}
    {allow : Nat → Bool} (side : Fin N → Bool) (e_br : Nat)
    (hcross : ∀ a b, (wires[e_br]? = some (a, b) ∨ wires[e_br]? = some (b, a)) → side a ≠ side b)
    (hno_cross : ∀ idx a b, allow idx = true → idx ≠ e_br →
      (wires[idx]? = some (a, b) ∨ wires[idx]? = some (b, a)) → side a = side b)
    {u : Fin N} {tr : List Nat}
    (hw : EdgeWalk wires allow u u tr) (hnodup : tr.Nodup) :
    e_br ∉ tr := by
  intro hmem
  rcases walk_split_at_nodup hw hnodup hmem with ⟨x, y, tr1, tr2, hw1, hebr, hw2, h1, h2⟩
  have hs1 : side u = side x := walk_same_side side e_br hno_cross hw1 h1
  have hs2 : side y = side u := walk_same_side side e_br hno_cross hw2 h2
  exact hcross x y hebr (hs1.symm.trans hs2.symm)

/-- Restricting a walk when a forbidden edge `e_br` is not in `tr`. -/
private theorem edgeWalk_remove_edge {N : Nat} {wires : List (Fin N × Fin N)}
    {allow : Nat → Bool} {e_br : Nat} {u v : Fin N} {tr : List Nat}
    (hw : EdgeWalk wires allow u v tr) (hnot : e_br ∉ tr) :
    EdgeWalk wires (fun idx => allow idx && decide (idx ≠ e_br)) u v tr := by
  induction hw with
  | nil x => exact .nil x
  | @step _ _ _ idx rest hallow hend _ ih =>
      have hne : idx ≠ e_br := fun heq => hnot (by rw [heq]; exact List.mem_cons_self)
      have hnot' : e_br ∉ rest := fun hm => hnot (List.mem_cons_of_mem _ hm)
      refine .step ?_ hend (ih hnot')
      simp only [hallow, hne, ne_eq, not_false_eq_true, decide_true, Bool.and_self]

/-- Base acyclicity: if no allowed wire exists at all, the graph is acyclic. -/
private theorem isAcyclic_no_edges {N : Nat} {wires : List (Fin N × Fin N)}
    {allow : Nat → Bool}
    (hempty : ∀ idx a b, allow idx = true → ¬ (wires[idx]? = some (a, b) ∨ wires[idx]? = some (b, a))) :
    IsAcyclic N wires allow := by
  intro u tr hne _ hw
  cases hw with
  | nil _ => exact hne rfl
  | step hallow hend _ => exact hempty _ _ _ hallow hend

/-- Peeling a bridge preserves acyclicity (used for concrete trees). -/
private theorem isAcyclic_of_bridge_peel {N : Nat} {wires : List (Fin N × Fin N)}
    {allow : Nat → Bool} (side : Fin N → Bool) (e_br : Nat)
    (hcross : ∀ a b, (wires[e_br]? = some (a, b) ∨ wires[e_br]? = some (b, a)) → side a ≠ side b)
    (hno_cross : ∀ idx a b, allow idx = true → idx ≠ e_br →
      (wires[idx]? = some (a, b) ∨ wires[idx]? = some (b, a)) → side a = side b)
    (hrest : IsAcyclic N wires (fun idx => allow idx && decide (idx ≠ e_br))) :
    IsAcyclic N wires allow := by
  intro u tr hne hnodup hw
  have hnot := no_bridge_in_nodup_cycle side e_br hcross hno_cross hw hnodup
  exact hrest u tr hne hnodup (edgeWalk_remove_edge hw hnot)

-- ============================================================================
-- Section 2: Part 1 — Switching empires & empireWitness strict separation
-- ============================================================================

private theorem switchingEmpire_properties (P : ProofCircuit) (c : Fin P.numNodes) :
    SwitchingEmpire P c c ∧
    (∀ v : Fin P.numNodes, SwitchingEmpire P c v → UnswComp P c v) ∧
    (∀ Q : Fin P.numNodes → Prop,
      Q c →
      (∀ (s : Switching P) (v : Fin P.numNodes), Q v → SwComp P s c v) →
      ∀ v : Fin P.numNodes, Q v → SwitchingEmpire P c v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _; exact ⟨[], .nil c⟩
  · intro v hv
    rcases hv (fun _ => false) with ⟨tr, hw⟩
    refine ⟨tr, edgeWalk_mono ?_ hw⟩
    intro idx h
    have h2 : decide (idx ≠ P.swMain c) = true := (Bool.and_eq_true _ _).mp h |>.2
    exact h2
  · intro Q _ hQ v hv s
    exact hQ s v hv

/-- Compute `wireActive empireWitness s idx` explicitly for `idx < 5`. -/
private theorem empireWitness_wireActive (s : Switching empireWitness) (idx : Nat) :
    wireActive empireWitness s idx =
      ((if s ⟨1, by decide⟩ then decide (idx ≠ 0) else decide (idx ≠ 1)) &&
       (if s ⟨3, by decide⟩ then decide (idx ≠ 2) else decide (idx ≠ 3))) := by
  dsimp [wireActive, empireWitness]
  change (List.all ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] : List (Fin 4)) _) = _
  have h31 : ((3 : Nat) = 1) = False := by decide
  simp only [List.all_cons, List.all_nil, Bool.true_and, Bool.and_true, h31, ↓reduceIte]
  rfl

/-- Helper for finite case analysis on `wires[idx]?` in `empireWitness`. -/
private theorem empireWitness_wires_cases {idx : Nat} {a b : Fin 4}
    (h : empireWitness.wires[idx]? = some (a, b) ∨ empireWitness.wires[idx]? = some (b, a)) :
    (idx = 0 ∧ ((a = ⟨0, by decide⟩ ∧ b = ⟨1, by decide⟩) ∨ (a = ⟨1, by decide⟩ ∧ b = ⟨0, by decide⟩))) ∨
    (idx = 1 ∧ ((a = ⟨2, by decide⟩ ∧ b = ⟨1, by decide⟩) ∨ (a = ⟨1, by decide⟩ ∧ b = ⟨2, by decide⟩))) ∨
    (idx = 2 ∧ ((a = ⟨1, by decide⟩ ∧ b = ⟨3, by decide⟩) ∨ (a = ⟨3, by decide⟩ ∧ b = ⟨1, by decide⟩))) ∨
    (idx = 3 ∧ ((a = ⟨2, by decide⟩ ∧ b = ⟨3, by decide⟩) ∨ (a = ⟨3, by decide⟩ ∧ b = ⟨2, by decide⟩))) ∨
    (idx = 4 ∧ ((a = ⟨0, by decide⟩ ∧ b = ⟨2, by decide⟩) ∨ (a = ⟨2, by decide⟩ ∧ b = ⟨0, by decide⟩))) := by
  match idx with
  | 0 =>
      left; refine ⟨rfl, ?_⟩
      rcases h with h | h
      · cases h; left; exact ⟨rfl, rfl⟩
      · cases h; right; exact ⟨rfl, rfl⟩
  | 1 =>
      right; left; refine ⟨rfl, ?_⟩
      rcases h with h | h
      · cases h; left; exact ⟨rfl, rfl⟩
      · cases h; right; exact ⟨rfl, rfl⟩
  | 2 =>
      right; right; left; refine ⟨rfl, ?_⟩
      rcases h with h | h
      · cases h; left; exact ⟨rfl, rfl⟩
      · cases h; right; exact ⟨rfl, rfl⟩
  | 3 =>
      right; right; right; left; refine ⟨rfl, ?_⟩
      rcases h with h | h
      · cases h; left; exact ⟨rfl, rfl⟩
      · cases h; right; exact ⟨rfl, rfl⟩
  | 4 =>
      right; right; right; right; refine ⟨rfl, ?_⟩
      rcases h with h | h
      · cases h; left; exact ⟨rfl, rfl⟩
      · cases h; right; exact ⟨rfl, rfl⟩
  | _ + 5 =>
      rcases h with h | h <;> cases h

private theorem empireWitness_netCriterion : NetCriterion empireWitness := by
  intro s
  have hact := empireWitness_wireActive s
  cases hs1 : s ⟨1, by decide⟩ <;> cases hs3 : s ⟨3, by decide⟩
  · -- Case (false, false): active wires = {0: (0,1), 2: (1,3), 4: (0,2)} — path 3-1-0-2
    have ha0 : wireActive empireWitness s 0 = true := by rw [hact, hs1, hs3]; rfl
    have ha2 : wireActive empireWitness s 2 = true := by rw [hact, hs1, hs3]; rfl
    have ha4 : wireActive empireWitness s 4 = true := by rw [hact, hs1, hs3]; rfl
    have ha1 : wireActive empireWitness s 1 = false := by rw [hact, hs1, hs3]; rfl
    have ha3 : wireActive empireWitness s 3 = false := by rw [hact, hs1, hs3]; rfl
    constructor
    · apply isConnected_of_center ⟨0, by decide⟩
      intro v; match v with
      | ⟨0, _⟩ => exact ⟨[], .nil _⟩
      | ⟨1, _⟩ => exact ⟨[0], .step ha0 (Or.inl rfl) (.nil _)⟩
      | ⟨2, _⟩ => exact ⟨[4], .step ha4 (Or.inl rfl) (.nil _)⟩
      | ⟨3, _⟩ => exact ⟨[0, 2], .step ha0 (Or.inl rfl) (.step ha2 (Or.inl rfl) (.nil _))⟩
    · -- Peel edge 2 (isolates 3), then edge 0 (isolates 1), then edge 4 (isolates 2)
      apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 3)) 2
      · intro a b h; rcases empireWitness_wires_cases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
        · omega
        · omega
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · omega
        · omega
      · intro idx a b hall hne h
        rcases empireWitness_wires_cases h with ⟨rfl, h0⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h4⟩
        · rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · rw [ha1] at hall; cases hall
        · exact absurd rfl hne
        · rw [ha3] at hall; cases hall
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 1)) 0
      · intro a b h; rcases empireWitness_wires_cases h with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
        · rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · omega
        · omega
        · omega
        · omega
      · intro idx a b hall hne h
        have hba := (Bool.and_eq_true _ _).mp hall
        rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h4⟩
        · exact absurd rfl hne
        · rw [ha1] at hba; cases hba.1
        · exact absurd rfl (of_decide_eq_true hba.2)
        · rw [ha3] at hba; cases hba.1
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 2)) 4
      · intro a b h; rcases empireWitness_wires_cases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, h4⟩
        · omega
        · omega
        · omega
        · omega
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · intro idx a b hall hne h
        have hba1 := (Bool.and_eq_true _ _).mp hall
        have hba2 := (Bool.and_eq_true _ _).mp hba1.1
        rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd rfl (of_decide_eq_true hba1.2)
        · rw [ha1] at hba2; cases hba2.1
        · exact absurd rfl (of_decide_eq_true hba2.2)
        · rw [ha3] at hba2; cases hba2.1
        · exact absurd rfl hne
      apply isAcyclic_no_edges
      intro idx a b hall h
      have hba0 := (Bool.and_eq_true _ _).mp hall
      have hba1 := (Bool.and_eq_true _ _).mp hba0.1
      have hba2 := (Bool.and_eq_true _ _).mp hba1.1
      rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd rfl (of_decide_eq_true hba1.2)
      · rw [ha1] at hba2; cases hba2.1
      · exact absurd rfl (of_decide_eq_true hba2.2)
      · rw [ha3] at hba2; cases hba2.1
      · exact absurd rfl (of_decide_eq_true hba0.2)
  · -- Case (false, true): active wires = {0: (0,1), 3: (2,3), 4: (0,2)} — path 1-0-2-3
    have ha0 : wireActive empireWitness s 0 = true := by rw [hact, hs1, hs3]; rfl
    have ha3 : wireActive empireWitness s 3 = true := by rw [hact, hs1, hs3]; rfl
    have ha4 : wireActive empireWitness s 4 = true := by rw [hact, hs1, hs3]; rfl
    have ha1 : wireActive empireWitness s 1 = false := by rw [hact, hs1, hs3]; rfl
    have ha2 : wireActive empireWitness s 2 = false := by rw [hact, hs1, hs3]; rfl
    constructor
    · apply isConnected_of_center ⟨0, by decide⟩
      intro v; match v with
      | ⟨0, _⟩ => exact ⟨[], .nil _⟩
      | ⟨1, _⟩ => exact ⟨[0], .step ha0 (Or.inl rfl) (.nil _)⟩
      | ⟨2, _⟩ => exact ⟨[4], .step ha4 (Or.inl rfl) (.nil _)⟩
      | ⟨3, _⟩ => exact ⟨[4, 3], .step ha4 (Or.inl rfl) (.step ha3 (Or.inl rfl) (.nil _))⟩
    · apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 3)) 3
      · intro a b h; rcases empireWitness_wires_cases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h3⟩ | ⟨h4, _⟩
        · omega
        · omega
        · omega
        · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · omega
      · intro idx a b hall hne h
        rcases empireWitness_wires_cases h with ⟨rfl, h0⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h4⟩
        · rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · rw [ha1] at hall; cases hall
        · rw [ha2] at hall; cases hall
        · exact absurd rfl hne
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 1)) 0
      · intro a b h; rcases empireWitness_wires_cases h with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
        · rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · omega
        · omega
        · omega
        · omega
      · intro idx a b hall hne h
        have hba := (Bool.and_eq_true _ _).mp hall
        rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h4⟩
        · exact absurd rfl hne
        · rw [ha1] at hba; cases hba.1
        · rw [ha2] at hba; cases hba.1
        · exact absurd rfl (of_decide_eq_true hba.2)
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 2)) 4
      · intro a b h; rcases empireWitness_wires_cases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, h4⟩
        · omega
        · omega
        · omega
        · omega
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · intro idx a b hall hne h
        have hba1 := (Bool.and_eq_true _ _).mp hall
        have hba2 := (Bool.and_eq_true _ _).mp hba1.1
        rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd rfl (of_decide_eq_true hba1.2)
        · rw [ha1] at hba2; cases hba2.1
        · rw [ha2] at hba2; cases hba2.1
        · exact absurd rfl (of_decide_eq_true hba2.2)
        · exact absurd rfl hne
      apply isAcyclic_no_edges
      intro idx a b hall h
      have hba0 := (Bool.and_eq_true _ _).mp hall
      have hba1 := (Bool.and_eq_true _ _).mp hba0.1
      have hba2 := (Bool.and_eq_true _ _).mp hba1.1
      rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd rfl (of_decide_eq_true hba1.2)
      · rw [ha1] at hba2; cases hba2.1
      · rw [ha2] at hba2; cases hba2.1
      · exact absurd rfl (of_decide_eq_true hba2.2)
      · exact absurd rfl (of_decide_eq_true hba0.2)
  · -- Case (true, false): active wires = {1: (2,1), 2: (1,3), 4: (0,2)} — path 0-2-1-3
    have ha1 : wireActive empireWitness s 1 = true := by rw [hact, hs1, hs3]; rfl
    have ha2 : wireActive empireWitness s 2 = true := by rw [hact, hs1, hs3]; rfl
    have ha4 : wireActive empireWitness s 4 = true := by rw [hact, hs1, hs3]; rfl
    have ha0 : wireActive empireWitness s 0 = false := by rw [hact, hs1, hs3]; rfl
    have ha3 : wireActive empireWitness s 3 = false := by rw [hact, hs1, hs3]; rfl
    constructor
    · apply isConnected_of_center ⟨2, by decide⟩
      intro v; match v with
      | ⟨0, _⟩ => exact ⟨[4], .step ha4 (Or.inr rfl) (.nil _)⟩
      | ⟨1, _⟩ => exact ⟨[1], .step ha1 (Or.inl rfl) (.nil _)⟩
      | ⟨2, _⟩ => exact ⟨[], .nil _⟩
      | ⟨3, _⟩ => exact ⟨[1, 2], .step ha1 (Or.inl rfl) (.step ha2 (Or.inl rfl) (.nil _))⟩
    · apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 3)) 2
      · intro a b h; rcases empireWitness_wires_cases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
        · omega
        · omega
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · omega
        · omega
      · intro idx a b hall hne h
        rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, h1⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h4⟩
        · rw [ha0] at hall; cases hall
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · exact absurd rfl hne
        · rw [ha3] at hall; cases hall
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 1)) 1
      · intro a b h; rcases empireWitness_wires_cases h with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
        · omega
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · omega
        · omega
        · omega
      · intro idx a b hall hne h
        have hba := (Bool.and_eq_true _ _).mp hall
        rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h4⟩
        · rw [ha0] at hba; cases hba.1
        · exact absurd rfl hne
        · exact absurd rfl (of_decide_eq_true hba.2)
        · rw [ha3] at hba; cases hba.1
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 0)) 4
      · intro a b h; rcases empireWitness_wires_cases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, h4⟩
        · omega
        · omega
        · omega
        · omega
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · intro idx a b hall hne h
        have hba1 := (Bool.and_eq_true _ _).mp hall
        have hba2 := (Bool.and_eq_true _ _).mp hba1.1
        rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [ha0] at hba2; cases hba2.1
        · exact absurd rfl (of_decide_eq_true hba1.2)
        · exact absurd rfl (of_decide_eq_true hba2.2)
        · rw [ha3] at hba2; cases hba2.1
        · exact absurd rfl hne
      apply isAcyclic_no_edges
      intro idx a b hall h
      have hba0 := (Bool.and_eq_true _ _).mp hall
      have hba1 := (Bool.and_eq_true _ _).mp hba0.1
      have hba2 := (Bool.and_eq_true _ _).mp hba1.1
      rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [ha0] at hba2; cases hba2.1
      · exact absurd rfl (of_decide_eq_true hba1.2)
      · exact absurd rfl (of_decide_eq_true hba2.2)
      · rw [ha3] at hba2; cases hba2.1
      · exact absurd rfl (of_decide_eq_true hba0.2)
  · -- Case (true, true): active wires = {1: (2,1), 3: (2,3), 4: (0,2)} — star centered at 2
    have ha1 : wireActive empireWitness s 1 = true := by rw [hact, hs1, hs3]; rfl
    have ha3 : wireActive empireWitness s 3 = true := by rw [hact, hs1, hs3]; rfl
    have ha4 : wireActive empireWitness s 4 = true := by rw [hact, hs1, hs3]; rfl
    have ha0 : wireActive empireWitness s 0 = false := by rw [hact, hs1, hs3]; rfl
    have ha2 : wireActive empireWitness s 2 = false := by rw [hact, hs1, hs3]; rfl
    constructor
    · apply isConnected_of_center ⟨2, by decide⟩
      intro v; match v with
      | ⟨0, _⟩ => exact ⟨[4], .step ha4 (Or.inr rfl) (.nil _)⟩
      | ⟨1, _⟩ => exact ⟨[1], .step ha1 (Or.inl rfl) (.nil _)⟩
      | ⟨2, _⟩ => exact ⟨[], .nil _⟩
      | ⟨3, _⟩ => exact ⟨[3], .step ha3 (Or.inl rfl) (.nil _)⟩
    · apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 3)) 3
      · intro a b h; rcases empireWitness_wires_cases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h3⟩ | ⟨h4, _⟩
        · omega
        · omega
        · omega
        · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · omega
      · intro idx a b hall hne h
        rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, h1⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h4⟩
        · rw [ha0] at hall; cases hall
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · rw [ha2] at hall; cases hall
        · exact absurd rfl hne
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 1)) 1
      · intro a b h; rcases empireWitness_wires_cases h with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
        · omega
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · omega
        · omega
        · omega
      · intro idx a b hall hne h
        have hba := (Bool.and_eq_true _ _).mp hall
        rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h4⟩
        · rw [ha0] at hba; cases hba.1
        · exact absurd rfl hne
        · rw [ha2] at hba; cases hba.1
        · exact absurd rfl (of_decide_eq_true hba.2)
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      apply isAcyclic_of_bridge_peel (fun x : Fin 4 => decide (x.1 = 0)) 4
      · intro a b h; rcases empireWitness_wires_cases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨_, h4⟩
        · omega
        · omega
        · omega
        · omega
        · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · intro idx a b hall hne h
        have hba1 := (Bool.and_eq_true _ _).mp hall
        have hba2 := (Bool.and_eq_true _ _).mp hba1.1
        rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [ha0] at hba2; cases hba2.1
        · exact absurd rfl (of_decide_eq_true hba1.2)
        · rw [ha2] at hba2; cases hba2.1
        · exact absurd rfl (of_decide_eq_true hba2.2)
        · exact absurd rfl hne
      apply isAcyclic_no_edges
      intro idx a b hall h
      have hba0 := (Bool.and_eq_true _ _).mp hall
      have hba1 := (Bool.and_eq_true _ _).mp hba0.1
      have hba2 := (Bool.and_eq_true _ _).mp hba1.1
      rcases empireWitness_wires_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [ha0] at hba2; cases hba2.1
      · exact absurd rfl (of_decide_eq_true hba1.2)
      · rw [ha2] at hba2; cases hba2.1
      · exact absurd rfl (of_decide_eq_true hba2.2)
      · exact absurd rfl (of_decide_eq_true hba0.2)

private theorem empireWitness_strict_separation :
    NetCriterion empireWitness ∧
    empireWitness.kind ⟨1, by decide⟩ = .sw ∧
    UnswComp empireWitness ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
    ¬ SwitchingEmpire empireWitness ⟨1, by decide⟩ ⟨3, by decide⟩ := by
  refine ⟨empireWitness_netCriterion, rfl, ?_, ?_⟩
  · -- UnswComp: walk 1 --(wire 1)--> 2 --(wire 3)--> 3 (neither is swMain 1 = 2)
    refine ⟨[1, 3], .step (by decide) (Or.inr rfl) (.step (by decide) (Or.inl rfl) (.nil _))⟩
  · -- Not in SwitchingEmpire: under s = const false, node 3 is isolated when wire 2 is removed!
    intro hemp
    rcases hemp (fun _ => false) with ⟨tr, hw⟩
    have hsame : decide ((⟨1, by decide⟩ : Fin 4).1 = 3) = decide ((⟨3, by decide⟩ : Fin 4).1 = 3) := by
      have hact := empireWitness_wireActive (fun _ => false)
      -- Use walk_same_side with a dummy nonexistent edge 99
      have hnot99 : 99 ∉ tr := by
        have hall_lt : ∀ {u v : Fin 4} {t : List Nat},
            EdgeWalk empireWitness.wires
              (fun idx => wireActive empireWitness (fun _ => false) idx && decide (idx ≠ empireWitness.swMain ⟨1, by decide⟩))
              u v t → 99 ∉ t := by
          intro u v t ht
          induction ht with
          | nil _ => intro h; cases h
          | @step a b _ idx rest _ hend _ ih =>
              intro hm
              rcases List.mem_cons.mp hm with rfl | hmr
              · rcases empireWitness_wires_cases hend with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
              · exact ih hmr
        exact hall_lt hw
      refine walk_same_side (fun x : Fin 4 => decide (x.1 = 3)) 99 ?_ hw hnot99
      intro idx a b hall _ hend
      have hba := (Bool.and_eq_true _ _).mp hall
      rcases empireWitness_wires_cases hend with ⟨rfl, h0⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h4⟩
      · rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · have : wireActive empireWitness (fun _ => false) 1 = false := by rw [hact]; rfl
        rw [this] at hba; cases hba.1
      · have hne2 : (2 : Nat) ≠ 2 := of_decide_eq_true hba.2
        exact absurd rfl hne2
      · have : wireActive empireWitness (fun _ => false) 3 = false := by rw [hact]; rfl
        rw [this] at hba; cases hba.1
      · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    exact (by decide : decide (1 = 3) ≠ decide (3 = 3)) hsame

-- ============================================================================
-- Section 3: Part 2 — Embedding PlanarDeriv into NonPlanarDeriv
-- ============================================================================

private def planarToNonPlanar : ∀ {P : TwoSidedCircuit}, PlanarDeriv P → NonPlanarDeriv P
  | _, .comp ins outs => .comp ins outs
  | _, .tensorI d1 d2 Δ1L a b Δ2R h1 h2 newLabel => by
      have d := NonPlanarDeriv.tensorI (planarToNonPlanar d1) (planarToNonPlanar d2)
        Δ1L [] a [] Δ2R b (by simpa only [List.append_nil] using h1) (by simpa only [List.nil_append] using h2) newLabel
      simp only [List.map_nil, List.append_nil] at d; exact d
  | _, .parE d1 d2 Γ1L a b Γ2R h1 h2 newLabel => by
      have d := NonPlanarDeriv.parE (planarToNonPlanar d1) (planarToNonPlanar d2)
        Γ1L [] a [] Γ2R b (by simpa only [List.append_nil] using h1) (by simpa only [List.nil_append] using h2) newLabel
      simp only [List.map_nil, List.append_nil] at d; exact d
  | _, .parI d ΔL ΔR a b h newLabel => by
      have d' := NonPlanarDeriv.parI (planarToNonPlanar d) ΔL [] ΔR a b
        (by simpa only [List.append_assoc, List.singleton_append] using h) newLabel
      simpa only [List.map_nil, List.nil_append, List.append_nil] using d'
  | _, .tensorE d ΓL ΓR a b h newLabel => by
      have d' := NonPlanarDeriv.tensorE (planarToNonPlanar d) ΓL [] ΓR a b
        (by simpa only [List.append_assoc, List.singleton_append] using h) newLabel
      simpa only [List.map_nil, List.nil_append, List.append_nil] using d'
  | _, @PlanarDeriv.cutLR P1 P2 d1 d2 Δ1L a b Γ2R h1 h2 hlab => by
      have d := NonPlanarDeriv.cut (planarToNonPlanar d1) (planarToNonPlanar d2)
        Δ1L [] a [] Γ2R b (by simpa only [List.append_nil] using h1) (by simpa only [List.nil_append] using h2) hlab
      simp only [List.map_nil, List.nil_append] at d
      have h_eq := congrArg (fun os =>
        TwoSidedCircuit.mk (cutCircuit P1.circuit P2.circuit a.node b.node)
          (List.map liftPortLeft P1.inputs ++ List.map liftPortRight Γ2R) os
          (cutCompSig P1.compIn P2.compIn) (cutCompSig P1.compOut P2.compOut))
        (List.append_nil (List.map liftPortLeft Δ1L ++ List.map liftPortRight P2.outputs))
      exact h_eq ▸ d
  | _, @PlanarDeriv.cutRL P1 P2 d1 d2 a Δ1R Γ2L b h1 h2 hlab => by
      have d := NonPlanarDeriv.cut (planarToNonPlanar d1) (planarToNonPlanar d2)
        [] Δ1R a Γ2L [] b (by simpa only [List.nil_append] using h1) (by simpa only [List.append_nil] using h2) hlab
      simp only [List.map_nil, List.nil_append] at d
      have h_eq := congrArg (fun ins =>
        TwoSidedCircuit.mk (cutCircuit P1.circuit P2.circuit a.node b.node)
          ins (List.map liftPortRight P2.outputs ++ List.map liftPortLeft Δ1R)
          (cutCompSig P1.compIn P2.compIn) (cutCompSig P1.compOut P2.compOut))
        (List.append_nil (List.map liftPortRight Γ2L ++ List.map liftPortLeft P1.inputs))
      exact h_eq ▸ d
  | _, @PlanarDeriv.cutTop P1 P2 d1 d2 a Γ2L Γ2R b h1 h2 hlab => by
      have d := NonPlanarDeriv.cut (planarToNonPlanar d1) (planarToNonPlanar d2)
        [] [] a Γ2L Γ2R b (by simpa only [List.nil_append, List.append_nil] using h1) h2 hlab
      simp only [List.map_nil, List.nil_append] at d
      have h_eq := congrArg (fun os =>
        TwoSidedCircuit.mk (cutCircuit P1.circuit P2.circuit a.node b.node)
          (List.map liftPortRight Γ2L ++ List.map liftPortLeft P1.inputs ++ List.map liftPortRight Γ2R) os
          (cutCompSig P1.compIn P2.compIn) (cutCompSig P1.compOut P2.compOut))
        (List.append_nil (List.map liftPortRight P2.outputs))
      exact h_eq ▸ d
  | _, @PlanarDeriv.cutBot P1 P2 d1 d2 Δ1L Δ1R a b h1 h2 hlab => by
      have d := NonPlanarDeriv.cut (planarToNonPlanar d1) (planarToNonPlanar d2)
        Δ1L Δ1R a [] [] b h1 (by simpa only [List.nil_append, List.append_nil] using h2) hlab
      simp only [List.map_nil, List.nil_append] at d
      have h_eq := congrArg (fun ins =>
        TwoSidedCircuit.mk (cutCircuit P1.circuit P2.circuit a.node b.node)
          ins (List.map liftPortLeft Δ1L ++ List.map liftPortRight P2.outputs ++ List.map liftPortLeft Δ1R)
          (cutCompSig P1.compIn P2.compIn) (cutCompSig P1.compOut P2.compOut))
        (List.append_nil (List.map liftPortLeft P1.inputs))
      exact h_eq ▸ d

-- ============================================================================
-- Section 4: Part 3 — Soundness: every NonPlanarDeriv satisfies NetCriterion
-- ============================================================================

/-- Invariant: every switching node's left and right wire indices lie strictly
    within `P.wires.length`. -/
private def ValidSwIndices (P : ProofCircuit) : Prop :=
  ∀ c : Fin P.numNodes, P.kind c = .sw →
    P.swLeft c < P.wires.length ∧ P.swRight c < P.wires.length

/-- Characterize `List.all` on `List.finRange n` via universal quantification. -/
private theorem finRange_all_eq_true {n : Nat} (p : Fin n → Bool) :
    (List.finRange n).all p = true ↔ ∀ i : Fin n, p i = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i; exact h i (List.mem_finRange i)
  · intro h i _; exact h i

private theorem wireActive_iff (P : ProofCircuit) (s : Switching P) (idx : Nat) :
    wireActive P s idx = true ↔
      ∀ c : Fin P.numNodes, P.kind c = .sw →
        (s c = true → idx ≠ P.swLeft c) ∧ (s c = false → idx ≠ P.swRight c) := by
  dsimp [wireActive]
  rw [finRange_all_eq_true]
  constructor
  · intro h c hc
    have h1 := h c
    rw [hc] at h1
    constructor
    · intro hst; rw [hst] at h1; exact of_decide_eq_true h1
    · intro hsf; rw [hsf] at h1; exact of_decide_eq_true h1
  · intro h c
    cases hc : P.kind c
    · rfl
    · rfl
    · have h1 := h c hc
      cases hsc : s c
      · exact decide_eq_true (h1.2 hsc)
      · exact decide_eq_true (h1.1 hsc)

private theorem edgeWalk_map_offset {M N : Nat}
    {w1 : List (Fin M × Fin M)} {w2 : List (Fin N × Fin N)}
    {allow1 allow2 : Nat → Bool} (f : Fin M → Fin N) (off : Nat)
    (hallow : ∀ i, i < w1.length → allow1 i = true → allow2 (off + i) = true)
    (hwires : ∀ i a b, w1[i]? = some (a, b) → w2[off + i]? = some (f a, f b))
    {u v : Fin M} {tr : List Nat}
    (hw : EdgeWalk w1 allow1 u v tr) :
    EdgeWalk w2 allow2 (f u) (f v) (tr.map (fun i => off + i)) := by
  induction hw with
  | nil x => exact .nil (f x)
  | @step a b w idx rest ha hend _ ih =>
      have hlt : idx < w1.length := by
        rcases hend with h | h
        · exact (List.getElem?_eq_some_iff.mp h).1
        · exact (List.getElem?_eq_some_iff.mp h).1
      refine .step (hallow idx hlt ha) ?_ ih
      rcases hend with h | h
      · exact Or.inl (hwires idx a b h)
      · exact Or.inr (hwires idx b a h)

/-- Helper: a `Nodup` list of natural numbers mapped by `fun i => i - off` is
    `Nodup` when all elements are `≥ off`. -/
private theorem nodup_map_sub {tr : List Nat} {off : Nat}
    (hnodup : tr.Nodup) (hge : ∀ i ∈ tr, off ≤ i) :
    (tr.map (fun i => i - off)).Nodup := by
  induction tr with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnodup.2 (fun i hi => hge i (List.mem_cons_of_mem _ hi))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
      have ha : off ≤ a := hge a List.mem_cons_self
      have hb' : off ≤ b := hge b (List.mem_cons_of_mem _ hb)
      have hab : b = a := by omega
      exact hnodup.1 (hab ▸ hb)

-- ---- 4.1: Cut preserves NetCriterion & ValidSwIndices ----

private theorem validSwIndices_cut {P1 P2 : ProofCircuit}
    (hv1 : ValidSwIndices P1) (hv2 : ValidSwIndices P2)
    (u : Fin P1.numNodes) (v : Fin P2.numNodes) :
    ValidSwIndices (cutCircuit P1 P2 u v) := by
  intro c hc
  dsimp [cutCircuit] at hc ⊢
  by_cases h : c.1 < P1.numNodes
  · simp only [h, ↓reduceDIte] at hc ⊢
    have ⟨h1, h2⟩ := hv1 ⟨c.1, h⟩ hc
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  · simp only [h, ↓reduceDIte] at hc ⊢
    have hc2 : c.1 < P1.numNodes + P2.numNodes := c.2
    have ⟨h1, h2⟩ := hv2 ⟨c.1 - P1.numNodes, by omega⟩ hc
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega

private theorem cutCircuit_wireActive_left {P1 P2 : ProofCircuit}
    (u : Fin P1.numNodes) (v : Fin P2.numNodes)
    (s : Switching (cutCircuit P1 P2 u v)) {idx : Nat}
    (hidx : idx < P1.wires.length) :
    wireActive (cutCircuit P1 P2 u v) s idx = true ↔
      wireActive P1 (fun x => s (liftLeft x)) idx = true := by
  rw [wireActive_iff, wireActive_iff]
  constructor
  · intro h c hc
    have h1 := h (liftLeft c) (by dsimp [cutCircuit, liftLeft]; simp only [c.2, ↓reduceDIte]; exact hc)
    dsimp [cutCircuit, liftLeft] at h1
    simp only [c.2, ↓reduceDIte] at h1
    exact h1
  · intro h c hc
    dsimp [cutCircuit] at hc ⊢
    by_cases hlt : c.1 < P1.numNodes
    · simp only [hlt, ↓reduceDIte] at hc ⊢
      exact h ⟨c.1, hlt⟩ hc
    · simp only [hlt, ↓reduceDIte] at hc ⊢
      exact ⟨fun _ => by omega, fun _ => by omega⟩

private theorem cutCircuit_wireActive_right {P1 P2 : ProofCircuit}
    (hv1 : ValidSwIndices P1)
    (u : Fin P1.numNodes) (v : Fin P2.numNodes)
    (s : Switching (cutCircuit P1 P2 u v)) {j : Nat} :
    wireActive (cutCircuit P1 P2 u v) s (P1.wires.length + j) = true ↔
      wireActive P2 (fun x => s (liftRight x)) j = true := by
  rw [wireActive_iff, wireActive_iff]
  constructor
  · intro h c hc
    have hnot : ¬ (P1.numNodes + c.1 < P1.numNodes) := by omega
    have h1 := h (liftRight c) (by
      dsimp [cutCircuit, liftRight]; simp only [hnot, ↓reduceDIte]
      have hsub : (⟨P1.numNodes + c.1 - P1.numNodes, by omega⟩ : Fin P2.numNodes) = c := Fin.ext (by dsimp; omega)
      rw [hsub]; exact hc)
    dsimp [cutCircuit, liftRight] at h1
    simp only [hnot, ↓reduceDIte] at h1
    have hsub : (⟨P1.numNodes + c.1 - P1.numNodes, by omega⟩ : Fin P2.numNodes) = c := Fin.ext (by dsimp; omega)
    rw [hsub] at h1
    exact ⟨fun ht heq => h1.1 ht (by omega), fun hf heq => h1.2 hf (by omega)⟩
  · intro h c hc
    dsimp [cutCircuit] at hc ⊢
    by_cases hlt : c.1 < P1.numNodes
    · simp only [hlt, ↓reduceDIte] at hc ⊢
      have ⟨h1, h2⟩ := hv1 ⟨c.1, hlt⟩ hc
      exact ⟨fun _ => by omega, fun _ => by omega⟩
    · simp only [hlt, ↓reduceDIte] at hc ⊢
      have hc2 : c.1 < P1.numNodes + P2.numNodes := c.2
      have h1 := h ⟨c.1 - P1.numNodes, by omega⟩ hc
      have heq : liftRight ⟨c.1 - P1.numNodes, by omega⟩ = c := Fin.ext (by dsimp [liftRight]; omega)
      rw [heq] at h1
      exact ⟨fun ht heq2 => h1.1 ht (by omega), fun hf heq2 => h1.2 hf (by omega)⟩

private theorem cutCircuit_wireActive_bridge {P1 P2 : ProofCircuit}
    (hv1 : ValidSwIndices P1) (hv2 : ValidSwIndices P2)
    (u : Fin P1.numNodes) (v : Fin P2.numNodes)
    (s : Switching (cutCircuit P1 P2 u v)) :
    wireActive (cutCircuit P1 P2 u v) s (P1.wires.length + P2.wires.length) = true := by
  rw [wireActive_iff]
  intro c hc
  dsimp [cutCircuit] at hc ⊢
  by_cases hlt : c.1 < P1.numNodes
  · simp only [hlt, ↓reduceDIte] at hc ⊢
    have ⟨h1, h2⟩ := hv1 ⟨c.1, hlt⟩ hc
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · simp only [hlt, ↓reduceDIte] at hc ⊢
    have hc2 : c.1 < P1.numNodes + P2.numNodes := c.2
    have ⟨h1, h2⟩ := hv2 ⟨c.1 - P1.numNodes, by omega⟩ hc
    exact ⟨fun _ => by omega, fun _ => by omega⟩

private theorem cutCircuit_wires_cases {P1 P2 : ProofCircuit}
    {u : Fin P1.numNodes} {v : Fin P2.numNodes} {idx : Nat}
    {a b : Fin (P1.numNodes + P2.numNodes)}
    (h : (cutCircuit P1 P2 u v).wires[idx]? = some (a, b)) :
    (idx < P1.wires.length ∧
      ∃ a1 b1 : Fin P1.numNodes, a = liftLeft a1 ∧ b = liftLeft b1 ∧ P1.wires[idx]? = some (a1, b1)) ∨
    (P1.wires.length ≤ idx ∧ idx < P1.wires.length + P2.wires.length ∧
      ∃ a2 b2 : Fin P2.numNodes, a = liftRight a2 ∧ b = liftRight b2 ∧
        P2.wires[idx - P1.wires.length]? = some (a2, b2)) ∨
    (idx = P1.wires.length + P2.wires.length ∧ a = liftLeft u ∧ b = liftRight v) := by
  have h : (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => (liftLeft (n := P2.numNodes) e.1, liftLeft e.2)) ++
      P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => (liftRight (m := P1.numNodes) e.1, liftRight e.2)) ++
      [(liftLeft u, liftRight v)])[idx]? = some (a, b) := h
  by_cases h1 : idx < P1.wires.length
  · left
    have hlt1 : idx < (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => (liftLeft (n := P2.numNodes) e.1, liftLeft e.2)) ++
        P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => (liftRight (m := P1.numNodes) e.1, liftRight e.2))).length := by
      simp only [List.length_append, List.length_map]; omega
    rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by simp only [List.length_map]; exact h1),
        List.getElem?_map] at h
    cases hp : P1.wires[idx]? with
    | none => rw [hp] at h; cases h
    | some e =>
        rw [hp] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h1, e.1, e.2, h.1.symm, h.2.symm, rfl⟩
  · by_cases h2 : idx < P1.wires.length + P2.wires.length
    · right; left
      have hlt1 : idx < (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => (liftLeft (n := P2.numNodes) e.1, liftLeft e.2)) ++
          P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => (liftRight (m := P1.numNodes) e.1, liftRight e.2))).length := by
        simp only [List.length_append, List.length_map]; omega
      rw [List.getElem?_append_left hlt1,
          List.getElem?_append_right (by simp only [List.length_map]; omega),
          List.length_map, List.getElem?_map] at h
      cases hp : P2.wires[idx - P1.wires.length]? with
      | none => rw [hp] at h; cases h
      | some e =>
          rw [hp] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨by omega, h2, e.1, e.2, h.1.symm, h.2.symm, rfl⟩
    · right; right
      have hge : (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => (liftLeft (n := P2.numNodes) e.1, liftLeft e.2)) ++
          P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => (liftRight (m := P1.numNodes) e.1, liftRight e.2))).length ≤ idx := by
        simp only [List.length_append, List.length_map]; omega
      rw [List.getElem?_append_right hge] at h
      have hlen : (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => (liftLeft (n := P2.numNodes) e.1, liftLeft e.2)) ++
          P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => (liftRight (m := P1.numNodes) e.1, liftRight e.2))).length =
          P1.wires.length + P2.wires.length := by simp only [List.length_append, List.length_map]
      rw [hlen] at h
      cases hdiff : idx - (P1.wires.length + P2.wires.length) with
      | zero =>
          rw [hdiff] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨by omega, h.1.symm, h.2.symm⟩
      | succ k =>
          rw [hdiff] at h
          simp only [List.getElem?_cons_succ, List.getElem?_nil] at h
          cases h

private theorem cutCircuit_netCriterion {P1 P2 : ProofCircuit}
    (ht1 : NetCriterion P1) (hv1 : ValidSwIndices P1)
    (ht2 : NetCriterion P2) (hv2 : ValidSwIndices P2)
    (u : Fin P1.numNodes) (v : Fin P2.numNodes) :
    NetCriterion (cutCircuit P1 P2 u v) := by
  intro s
  let s1 : Switching P1 := fun x => s (liftLeft x)
  let s2 : Switching P2 := fun x => s (liftRight x)
  have ⟨hconn1, hacyc1⟩ := ht1 s1
  have ⟨hconn2, hacyc2⟩ := ht2 s2
  have hbr_act := cutCircuit_wireActive_bridge hv1 hv2 u v s
  have hbr_wire : (cutCircuit P1 P2 u v).wires[P1.wires.length + P2.wires.length]? =
      some (liftLeft u, liftRight v) := by
    show ((P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => (liftLeft (n := P2.numNodes) e.1, liftLeft e.2)) ++
        P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => (liftRight (m := P1.numNodes) e.1, liftRight e.2)) ++
        [(liftLeft u, liftRight v)] : List (Fin (P1.numNodes + P2.numNodes) × Fin (P1.numNodes + P2.numNodes)))[P1.wires.length + P2.wires.length]?) =
        some (liftLeft u, liftRight v)
    have hlen : (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => (liftLeft (n := P2.numNodes) e.1, liftLeft e.2)) ++
        P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => (liftRight (m := P1.numNodes) e.1, liftRight e.2))).length =
        P1.wires.length + P2.wires.length := by simp only [List.length_append, List.length_map]
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
  -- Lift walks from P1 and P2
  have hlift1 : ∀ a b : Fin P1.numNodes,
      Reachable (cutCircuit P1 P2 u v).wires (wireActive (cutCircuit P1 P2 u v) s) (liftLeft a) (liftLeft b) := by
    intro a b
    rcases hconn1 a b with ⟨tr, hw⟩
    refine ⟨tr.map (fun i => 0 + i), edgeWalk_map_offset liftLeft 0 ?_ ?_ hw⟩
    · intro i hi ha; rw [Nat.zero_add]; exact (cutCircuit_wireActive_left u v s hi).mpr ha
    · intro i x y hxy
      rw [Nat.zero_add]
      have hlt : i < P1.wires.length := (List.getElem?_eq_some_iff.mp hxy).1
      dsimp [cutCircuit]
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
          List.getElem?_append_left (by simp only [List.length_map]; exact hlt),
          List.getElem?_map, hxy]; rfl
  have hlift2 : ∀ a b : Fin P2.numNodes,
      Reachable (cutCircuit P1 P2 u v).wires (wireActive (cutCircuit P1 P2 u v) s) (liftRight a) (liftRight b) := by
    intro a b
    rcases hconn2 a b with ⟨tr, hw⟩
    refine ⟨tr.map (fun i => P1.wires.length + i), edgeWalk_map_offset liftRight P1.wires.length ?_ ?_ hw⟩
    · intro i _ ha; exact (cutCircuit_wireActive_right hv1 u v s).mpr ha
    · intro i x y hxy
      have hlt : i < P2.wires.length := (List.getElem?_eq_some_iff.mp hxy).1
      dsimp [cutCircuit]
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
          List.getElem?_append_right (by simp only [List.length_map]; omega),
          List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, hxy]; rfl
  constructor
  · -- Connected: use center `liftLeft u`
    apply isConnected_of_center (liftLeft u)
    intro x
    by_cases hx : x.1 < P1.numNodes
    · have hx_eq : x = liftLeft ⟨x.1, hx⟩ := Fin.ext rfl
      rw [hx_eq]; exact hlift1 u ⟨x.1, hx⟩
    · have hx_eq : x = liftRight ⟨x.1 - P1.numNodes, by omega⟩ := Fin.ext (by dsimp [liftRight]; omega)
      rw [hx_eq]
      exact reachable_trans ⟨[P1.wires.length + P2.wires.length], .step hbr_act (Or.inl hbr_wire) (.nil _)⟩
        (hlift2 v ⟨x.1 - P1.numNodes, by omega⟩)
  · -- Acyclic: apply no_bridge_in_nodup_cycle with side := (< P1.numNodes)
    intro x tr hne hnodup hw
    let side : Fin (P1.numNodes + P2.numNodes) → Bool := fun z => decide (z.1 < P1.numNodes)
    let e_br := P1.wires.length + P2.wires.length
    have hnot_br : e_br ∉ tr := by
      refine no_bridge_in_nodup_cycle side e_br ?_ ?_ hw hnodup
      · intro a b hab
        rcases hab with h | h
        · rcases cutCircuit_wires_cases h with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, rfl, rfl⟩
          · omega
          · omega
          · dsimp [side, liftLeft, liftRight]
            have hlt : u.1 < P1.numNodes := u.2
            have hge : ¬ (P1.numNodes + v.1 < P1.numNodes) := by omega
            simp only [hlt, hge, decide_true, decide_false]; decide
        · rcases cutCircuit_wires_cases h with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, rfl, rfl⟩
          · omega
          · omega
          · dsimp [side, liftLeft, liftRight]
            have hlt : u.1 < P1.numNodes := u.2
            have hge : ¬ (P1.numNodes + v.1 < P1.numNodes) := by omega
            simp only [hlt, hge, decide_true, decide_false]; decide
      · intro idx a b _ hne_br hab
        rcases hab with h | h
        · rcases cutCircuit_wires_cases h with ⟨_, a1, b1, rfl, rfl, _⟩ | ⟨_, _, a2, b2, rfl, rfl, _⟩ | ⟨heq, _⟩
          · dsimp [side, liftLeft]; simp only [a1.2, b1.2, decide_true]
          · dsimp [side, liftRight]
            have ha : ¬ (P1.numNodes + a2.1 < P1.numNodes) := by omega
            have hb : ¬ (P1.numNodes + b2.1 < P1.numNodes) := by omega
            simp only [ha, hb, decide_false]
          · exact absurd heq hne_br
        · rcases cutCircuit_wires_cases h with ⟨_, a1, b1, rfl, rfl, _⟩ | ⟨_, _, a2, b2, rfl, rfl, _⟩ | ⟨heq, _⟩
          · dsimp [side, liftLeft]; simp only [a1.2, b1.2, decide_true]
          · dsimp [side, liftRight]
            have ha : ¬ (P1.numNodes + a2.1 < P1.numNodes) := by omega
            have hb : ¬ (P1.numNodes + b2.1 < P1.numNodes) := by omega
            simp only [ha, hb, decide_false]
          · exact absurd heq hne_br
    -- Since e_br ∉ tr, the walk stays entirely in P1 or entirely in P2
    by_cases hx : x.1 < P1.numNodes
    · -- Project to P1
      have hproj : ∀ {a b : Fin (P1.numNodes + P2.numNodes)} {t : List Nat},
          EdgeWalk (cutCircuit P1 P2 u v).wires (wireActive (cutCircuit P1 P2 u v) s) a b t →
          e_br ∉ t → (ha : a.1 < P1.numNodes) → (hb : b.1 < P1.numNodes) →
          EdgeWalk P1.wires (wireActive P1 s1) ⟨a.1, ha⟩ ⟨b.1, hb⟩ t := by
        intro a b t ht hnb ha hb
        induction ht with
        | nil z => exact .nil ⟨z.1, ha⟩
        | @step p q w idx rest hact hend _ ih =>
            have hne_i : idx ≠ e_br := fun heq => hnb (heq ▸ List.mem_cons_self)
            have hnb' : e_br ∉ rest := fun hm => hnb (List.mem_cons_of_mem _ hm)
            rcases hend with h | h
            · rcases cutCircuit_wires_cases h with ⟨hlt, a1, b1, hp, hq, hw1⟩ | ⟨_, _, a2, _, hp, _, _⟩ | ⟨heq, _⟩
              · have hp1 : (⟨p.1, ha⟩ : Fin P1.numNodes) = a1 := Fin.ext (by have := congrArg Fin.val hp; exact this)
                have hqlt : q.1 < P1.numNodes := by rw [hq]; exact b1.2
                have hq1 : (⟨q.1, hqlt⟩ : Fin P1.numNodes) = b1 := Fin.ext (by have := congrArg Fin.val hq; exact this)
                rw [hp1]
                exact .step ((cutCircuit_wireActive_left u v s hlt).mp hact) (Or.inl hw1)
                  (hq1 ▸ ih hnb' hqlt hb)
              · rw [hp] at ha; dsimp [liftRight] at ha; omega
              · exact absurd heq hne_i
            · rcases cutCircuit_wires_cases h with ⟨hlt, a1, b1, hq, hp, hw1⟩ | ⟨_, _, _, b2, _, hp, _⟩ | ⟨heq, _⟩
              · have hp1 : (⟨p.1, ha⟩ : Fin P1.numNodes) = b1 := Fin.ext (by have := congrArg Fin.val hp; exact this)
                have hqlt : q.1 < P1.numNodes := by rw [hq]; exact a1.2
                have hq1 : (⟨q.1, hqlt⟩ : Fin P1.numNodes) = a1 := Fin.ext (by have := congrArg Fin.val hq; exact this)
                rw [hp1]
                exact .step ((cutCircuit_wireActive_left u v s hlt).mp hact) (Or.inr hw1)
                  (hq1 ▸ ih hnb' hqlt hb)
              · rw [hp] at ha; dsimp [liftRight] at ha; omega
              · exact absurd heq hne_i
      exact hacyc1 ⟨x.1, hx⟩ tr hne hnodup (hproj hw hnot_br hx hx)
    · -- Project to P2
      have hproj : ∀ {a b : Fin (P1.numNodes + P2.numNodes)} {t : List Nat},
          EdgeWalk (cutCircuit P1 P2 u v).wires (wireActive (cutCircuit P1 P2 u v) s) a b t →
          e_br ∉ t → (ha : ¬ a.1 < P1.numNodes) → (hb : ¬ b.1 < P1.numNodes) →
          (∀ i ∈ t, P1.wires.length ≤ i) ∧
          EdgeWalk P2.wires (wireActive P2 s2) ⟨a.1 - P1.numNodes, by omega⟩ ⟨b.1 - P1.numNodes, by omega⟩
            (t.map (fun i => i - P1.wires.length)) := by
        intro a b t ht hnb ha hb
        induction ht with
        | nil z => exact ⟨fun _ hm => (by cases hm), .nil _⟩
        | @step p q w idx rest hact hend _ ih =>
            have hne_i : idx ≠ e_br := fun heq => hnb (heq ▸ List.mem_cons_self)
            have hnb' : e_br ∉ rest := fun hm => hnb (List.mem_cons_of_mem _ hm)
            rcases hend with h | h
            · rcases cutCircuit_wires_cases h with ⟨_, a1, _, hp, _, _⟩ | ⟨hge, _, a2, b2, hp, hq, hw2⟩ | ⟨heq, _⟩
              · rw [hp] at ha; exact absurd a1.2 ha
              · have hqge : ¬ q.1 < P1.numNodes := by rw [hq]; dsimp [liftRight]; omega
                have ⟨hge_rest, hw_rest⟩ := ih hnb' hqge hb
                have hp2 : (⟨p.1 - P1.numNodes, by omega⟩ : Fin P2.numNodes) = a2 :=
                  Fin.ext (by have := congrArg Fin.val hp; dsimp [liftRight] at this ⊢; omega)
                have hq2 : (⟨q.1 - P1.numNodes, by omega⟩ : Fin P2.numNodes) = b2 :=
                  Fin.ext (by have := congrArg Fin.val hq; dsimp [liftRight] at this ⊢; omega)
                have hact2 : wireActive P2 s2 (idx - P1.wires.length) = true := by
                  have hact' : wireActive (cutCircuit P1 P2 u v) s (P1.wires.length + (idx - P1.wires.length)) = true := by
                    have hid : P1.wires.length + (idx - P1.wires.length) = idx := by omega
                    rw [hid]; exact hact
                  exact (cutCircuit_wireActive_right hv1 u v s).mp hact'
                refine ⟨fun i hm => ?_, ?_⟩
                · rcases List.mem_cons.mp hm with rfl | hmr
                  · exact hge
                  · exact hge_rest i hmr
                · rw [List.map_cons, hp2]
                  exact .step hact2 (Or.inl hw2) (hq2 ▸ hw_rest)
              · exact absurd heq hne_i
            · rcases cutCircuit_wires_cases h with ⟨_, _, b1, _, hp, _⟩ | ⟨hge, _, a2, b2, hq, hp, hw2⟩ | ⟨heq, _⟩
              · rw [hp] at ha; exact absurd b1.2 ha
              · have hqge : ¬ q.1 < P1.numNodes := by rw [hq]; dsimp [liftRight]; omega
                have ⟨hge_rest, hw_rest⟩ := ih hnb' hqge hb
                have hp2 : (⟨p.1 - P1.numNodes, by omega⟩ : Fin P2.numNodes) = b2 :=
                  Fin.ext (by have := congrArg Fin.val hp; dsimp [liftRight] at this ⊢; omega)
                have hq2 : (⟨q.1 - P1.numNodes, by omega⟩ : Fin P2.numNodes) = a2 :=
                  Fin.ext (by have := congrArg Fin.val hq; dsimp [liftRight] at this ⊢; omega)
                have hact2 : wireActive P2 s2 (idx - P1.wires.length) = true := by
                  have hact' : wireActive (cutCircuit P1 P2 u v) s (P1.wires.length + (idx - P1.wires.length)) = true := by
                    have hid : P1.wires.length + (idx - P1.wires.length) = idx := by omega
                    rw [hid]; exact hact
                  exact (cutCircuit_wireActive_right hv1 u v s).mp hact'
                refine ⟨fun i hm => ?_, ?_⟩
                · rcases List.mem_cons.mp hm with rfl | hmr
                  · exact hge
                  · exact hge_rest i hmr
                · rw [List.map_cons, hp2]
                  exact .step hact2 (Or.inr hw2) (hq2 ▸ hw_rest)
              · exact absurd heq hne_i
      have ⟨hge, hw2⟩ := hproj hw hnot_br hx hx
      have hne' : tr.map (fun i => i - P1.wires.length) ≠ [] := by
        cases tr with
        | nil => exact absurd rfl hne
        | cons _ _ => intro hc; cases hc
      have hx2 : x.1 < P1.numNodes + P2.numNodes := x.2
      exact hacyc2 ⟨x.1 - P1.numNodes, by omega⟩ _ hne' (nodup_map_sub hnodup hge) hw2

-- ---- 4.2: addSwCircuit preserves NetCriterion & ValidSwIndices ----

private theorem validSwIndices_addSw {P : ProofCircuit}
    (hv : ValidSwIndices P) (u v : Fin P.numNodes) :
    ValidSwIndices (addSwCircuit P u v) := by
  intro c hc
  dsimp [addSwCircuit] at hc ⊢
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  by_cases h : c.1 < P.numNodes
  · simp only [h, ↓reduceDIte] at hc ⊢
    have ⟨h1, h2⟩ := hv ⟨c.1, h⟩ hc
    omega
  · simp only [h, ↓reduceDIte] at hc ⊢
    omega

private theorem addSwCircuit_wireActive_old {P : ProofCircuit}
    (u v : Fin P.numNodes) (s : Switching (addSwCircuit P u v)) {idx : Nat}
    (hidx : idx < P.wires.length) :
    wireActive (addSwCircuit P u v) s idx = true ↔
      wireActive P (fun x => s ⟨x.1, Nat.lt_succ_of_lt x.2⟩) idx = true := by
  rw [wireActive_iff, wireActive_iff]
  constructor
  · intro h c hc
    have h1 := h ⟨c.1, Nat.lt_succ_of_lt c.2⟩ (by dsimp [addSwCircuit]; simp only [c.2]; exact hc)
    dsimp [addSwCircuit] at h1; simp only [c.2] at h1; exact h1
  · intro h c hc
    dsimp [addSwCircuit] at hc ⊢
    by_cases hlt : c.1 < P.numNodes
    · simp only [hlt, ↓reduceDIte] at hc ⊢; exact h ⟨c.1, hlt⟩ hc
    · simp only [hlt, ↓reduceDIte] at hc ⊢
      exact ⟨fun _ => by omega, fun _ => by omega⟩

private theorem addSwCircuit_wireActive_new {P : ProofCircuit}
    (hv : ValidSwIndices P) (u v : Fin P.numNodes)
    (s : Switching (addSwCircuit P u v)) :
    (s ⟨P.numNodes, Nat.lt_succ_self _⟩ = false →
      wireActive (addSwCircuit P u v) s P.wires.length = true ∧
      wireActive (addSwCircuit P u v) s (P.wires.length + 1) = false) ∧
    (s ⟨P.numNodes, Nat.lt_succ_self _⟩ = true →
      wireActive (addSwCircuit P u v) s P.wires.length = false ∧
      wireActive (addSwCircuit P u v) s (P.wires.length + 1) = true) := by
  constructor
  · intro hsf
    constructor
    · rw [wireActive_iff]; intro c hc
      dsimp [addSwCircuit] at hc ⊢
      by_cases hlt : c.1 < P.numNodes
      · simp only [hlt, ↓reduceDIte] at hc ⊢
        have ⟨h1, h2⟩ := hv ⟨c.1, hlt⟩ hc
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · simp only [hlt, ↓reduceDIte] at hc ⊢
        have hc2 : c.1 < P.numNodes + 1 := c.2
        have hceq : c = ⟨P.numNodes, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
        rw [hceq]
        exact ⟨fun ht => (by rw [hsf] at ht; cases ht), fun _ => by omega⟩
    · cases hact : wireActive (addSwCircuit P u v) s (P.wires.length + 1)
      · rfl
      · exfalso
        have h1 := (wireActive_iff _ _ _).mp hact ⟨P.numNodes, Nat.lt_succ_self _⟩
          (by dsimp [addSwCircuit]; have hnot : ¬ (P.numNodes < P.numNodes) := Nat.lt_irrefl _; simp only [hnot, ↓reduceDIte])
        dsimp [addSwCircuit] at h1
        have hnot : ¬ (P.numNodes < P.numNodes) := Nat.lt_irrefl _
        simp only [hnot, ↓reduceDIte] at h1
        exact h1.2 hsf trivial
  · intro hst
    constructor
    · cases hact : wireActive (addSwCircuit P u v) s P.wires.length
      · rfl
      · exfalso
        have h1 := (wireActive_iff _ _ _).mp hact ⟨P.numNodes, Nat.lt_succ_self _⟩
          (by dsimp [addSwCircuit]; have hnot : ¬ (P.numNodes < P.numNodes) := Nat.lt_irrefl _; simp only [hnot, ↓reduceDIte])
        dsimp [addSwCircuit] at h1
        have hnot : ¬ (P.numNodes < P.numNodes) := Nat.lt_irrefl _
        simp only [hnot, ↓reduceDIte] at h1
        exact h1.1 hst trivial
    · rw [wireActive_iff]; intro c hc
      dsimp [addSwCircuit] at hc ⊢
      by_cases hlt : c.1 < P.numNodes
      · simp only [hlt, ↓reduceDIte] at hc ⊢
        have ⟨h1, h2⟩ := hv ⟨c.1, hlt⟩ hc
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · simp only [hlt, ↓reduceDIte] at hc ⊢
        have hc2 : c.1 < P.numNodes + 1 := c.2
        have hceq : c = ⟨P.numNodes, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
        rw [hceq]
        exact ⟨fun _ => by omega, fun hf => (by rw [hst] at hf; cases hf)⟩

private theorem addSwCircuit_wires_cases {P : ProofCircuit}
    {u v : Fin P.numNodes} {idx : Nat} {a b : Fin (P.numNodes + 1)}
    (h : (addSwCircuit P u v).wires[idx]? = some (a, b)) :
    (idx < P.wires.length ∧
      ∃ a1 b1 : Fin P.numNodes, a = ⟨a1.1, by omega⟩ ∧ b = ⟨b1.1, by omega⟩ ∧
        P.wires[idx]? = some (a1, b1)) ∨
    (idx = P.wires.length ∧ a = ⟨u.1, by omega⟩ ∧ b = ⟨P.numNodes, by omega⟩) ∨
    (idx = P.wires.length + 1 ∧ a = ⟨v.1, by omega⟩ ∧ b = ⟨P.numNodes, by omega⟩) := by
  have h : (P.wires.map (fun (e : Fin P.numNodes × Fin P.numNodes) => ((⟨e.1.1, Nat.lt_succ_of_lt e.1.2⟩ : Fin (P.numNodes + 1)), (⟨e.2.1, Nat.lt_succ_of_lt e.2.2⟩ : Fin (P.numNodes + 1)))) ++
      [(⟨u.1, Nat.lt_succ_of_lt u.2⟩, ⟨P.numNodes, Nat.lt_succ_self _⟩),
       (⟨v.1, Nat.lt_succ_of_lt v.2⟩, ⟨P.numNodes, Nat.lt_succ_self _⟩)])[idx]? = some (a, b) := h
  by_cases h1 : idx < P.wires.length
  · left
    rw [List.getElem?_append_left (by simp only [List.length_map]; exact h1), List.getElem?_map] at h
    cases hp : P.wires[idx]? with
    | none => rw [hp] at h; cases h
    | some e =>
        rw [hp] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h1, e.1, e.2, h.1.symm, h.2.symm, rfl⟩
  · right
    rw [List.getElem?_append_right (by simp only [List.length_map]; omega), List.length_map] at h
    cases hd : idx - P.wires.length with
    | zero =>
        rw [hd] at h; simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        left; exact ⟨by omega, h.1.symm, h.2.symm⟩
    | succ k =>
        cases k with
        | zero =>
            rw [hd] at h
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
            right; exact ⟨by omega, h.1.symm, h.2.symm⟩
        | succ _ =>
            rw [hd] at h
            simp only [List.getElem?_cons_succ, List.getElem?_nil] at h; cases h

private theorem addSwCircuit_netCriterion {P : ProofCircuit}
    (ht : NetCriterion P) (hv : ValidSwIndices P)
    (u v : Fin P.numNodes) :
    NetCriterion (addSwCircuit P u v) := by
  intro s
  let s0 : Switching P := fun x => s ⟨x.1, Nat.lt_succ_of_lt x.2⟩
  have ⟨hconn0, hacyc0⟩ := ht s0
  have hnew := addSwCircuit_wireActive_new hv u v s
  -- Lift walks from P into addSwCircuit
  have hlift : ∀ a b : Fin P.numNodes,
      Reachable (addSwCircuit P u v).wires (wireActive (addSwCircuit P u v) s)
        ⟨a.1, Nat.lt_succ_of_lt a.2⟩ ⟨b.1, Nat.lt_succ_of_lt b.2⟩ := by
    intro a b
    rcases hconn0 a b with ⟨tr, hw⟩
    refine ⟨tr.map (fun i => 0 + i), edgeWalk_map_offset (fun x : Fin P.numNodes => (⟨x.1, Nat.lt_succ_of_lt x.2⟩ : Fin (P.numNodes + 1))) 0 ?_ ?_ hw⟩
    · intro i hi ha; rw [Nat.zero_add]; exact (addSwCircuit_wireActive_old u v s hi).mpr ha
    · intro i x y hxy
      rw [Nat.zero_add]
      have hlt : i < P.wires.length := (List.getElem?_eq_some_iff.mp hxy).1
      dsimp [addSwCircuit]
      rw [List.getElem?_append_left (by simp only [List.length_map]; exact hlt), List.getElem?_map, hxy]; rfl
  have hleaf : ∃ (e_br : Nat) (att : Fin P.numNodes),
      wireActive (addSwCircuit P u v) s e_br = true ∧
      (addSwCircuit P u v).wires[e_br]? = some (⟨att.1, Nat.lt_succ_of_lt att.2⟩, ⟨P.numNodes, Nat.lt_succ_self _⟩) ∧
      (∀ idx a b, wireActive (addSwCircuit P u v) s idx = true → idx ≠ e_br →
        (addSwCircuit P u v).wires[idx]? = some (a, b) → idx < P.wires.length) := by
    cases hsn : s ⟨P.numNodes, Nat.lt_succ_self _⟩
    · have ⟨haL, haR⟩ := hnew.1 hsn
      refine ⟨P.wires.length, u, haL, ?_, ?_⟩
      · change (P.wires.map (fun (e : Fin P.numNodes × Fin P.numNodes) => ((⟨e.1.1, Nat.lt_succ_of_lt e.1.2⟩ : Fin (P.numNodes + 1)), (⟨e.2.1, Nat.lt_succ_of_lt e.2.2⟩ : Fin (P.numNodes + 1)))) ++
            [(⟨u.1, Nat.lt_succ_of_lt u.2⟩, ⟨P.numNodes, Nat.lt_succ_self _⟩),
             (⟨v.1, Nat.lt_succ_of_lt v.2⟩, ⟨P.numNodes, Nat.lt_succ_self _⟩)])[P.wires.length]? = _
        rw [List.getElem?_append_right (by simp only [List.length_map]; omega),
            List.length_map, Nat.sub_self]; rfl
      · intro idx a b ha hne hw
        rcases addSwCircuit_wires_cases hw with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
        · exact hlt
        · exact absurd heq hne
        · rw [heq, haR] at ha; cases ha
    · have ⟨haL, haR⟩ := hnew.2 hsn
      refine ⟨P.wires.length + 1, v, haR, ?_, ?_⟩
      · change (P.wires.map (fun (e : Fin P.numNodes × Fin P.numNodes) => ((⟨e.1.1, Nat.lt_succ_of_lt e.1.2⟩ : Fin (P.numNodes + 1)), (⟨e.2.1, Nat.lt_succ_of_lt e.2.2⟩ : Fin (P.numNodes + 1)))) ++
            [(⟨u.1, Nat.lt_succ_of_lt u.2⟩, ⟨P.numNodes, Nat.lt_succ_self _⟩),
             (⟨v.1, Nat.lt_succ_of_lt v.2⟩, ⟨P.numNodes, Nat.lt_succ_self _⟩)])[P.wires.length + 1]? = _
        rw [List.getElem?_append_right (by simp only [List.length_map]; omega),
            List.length_map, show P.wires.length + 1 - P.wires.length = 1 by omega]; rfl
      · intro idx a b ha hne hw
        rcases addSwCircuit_wires_cases hw with ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
        · exact hlt
        · rw [heq, haL] at ha; cases ha
        · exact absurd heq hne
  rcases hleaf with ⟨e_br, att, hbr_act, hbr_wire, hother_lt⟩
  constructor
  · apply isConnected_of_center ⟨att.1, Nat.lt_succ_of_lt att.2⟩
    intro x
    by_cases hx : x.1 < P.numNodes
    · exact hlift att ⟨x.1, hx⟩
    · have hx2 : x.1 < P.numNodes + 1 := x.2
      have hx_eq : x = ⟨P.numNodes, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
      rw [hx_eq]
      exact ⟨[e_br], .step hbr_act (Or.inl hbr_wire) (.nil _)⟩
  · intro x tr hne hnodup hw
    let side : Fin (P.numNodes + 1) → Bool := fun z => decide (z.1 < P.numNodes)
    have hnot_br : e_br ∉ tr := by
      refine no_bridge_in_nodup_cycle side e_br ?_ ?_ hw hnodup
      · intro a b hab
        rcases hab with h | h
        · have h : (addSwCircuit P u v).wires[e_br]? = some (a, b) := h
          rw [hbr_wire] at h; cases h
          dsimp [side]
          have h1 : att.1 < P.numNodes := att.2
          have h2 : ¬ (P.numNodes < P.numNodes) := Nat.lt_irrefl _
          simp only [h1, h2, decide_false]; decide
        · have h : (addSwCircuit P u v).wires[e_br]? = some (b, a) := h
          rw [hbr_wire] at h; cases h
          dsimp [side]
          have h1 : att.1 < P.numNodes := att.2
          have h2 : ¬ (P.numNodes < P.numNodes) := Nat.lt_irrefl _
          simp only [h1, h2, decide_false]; decide
      · intro idx a b ha hne_br hab
        rcases hab with h | h
        · have hlt := hother_lt idx a b ha hne_br h
          rcases addSwCircuit_wires_cases h with ⟨_, a1, b1, rfl, rfl, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
          · dsimp [side]; simp only [a1.2, b1.2, decide_true]
          · omega
          · omega
        · have hlt := hother_lt idx b a ha hne_br h
          rcases addSwCircuit_wires_cases h with ⟨_, a1, b1, rfl, rfl, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
          · dsimp [side]; simp only [a1.2, b1.2, decide_true]
          · omega
          · omega
    by_cases hx : x.1 < P.numNodes
    · have hproj : ∀ {a b : Fin (P.numNodes + 1)} {t : List Nat},
          EdgeWalk (addSwCircuit P u v).wires (wireActive (addSwCircuit P u v) s) a b t →
          e_br ∉ t → (ha : a.1 < P.numNodes) → (hb : b.1 < P.numNodes) →
          EdgeWalk P.wires (wireActive P s0) ⟨a.1, ha⟩ ⟨b.1, hb⟩ t := by
        intro a b t ht hnb ha hb
        induction ht with
        | nil z => exact .nil ⟨z.1, ha⟩
        | @step p q w idx rest hact hend _ ih =>
            have hne_i : idx ≠ e_br := fun heq => hnb (heq ▸ List.mem_cons_self)
            have hnb' : e_br ∉ rest := fun hm => hnb (List.mem_cons_of_mem _ hm)
            rcases hend with h | h
            · have hlt := hother_lt idx p q hact hne_i h
              rcases addSwCircuit_wires_cases h with ⟨_, a1, b1, hp, hq, hw0⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
              · have hp1 : (⟨p.1, ha⟩ : Fin P.numNodes) = a1 := Fin.ext (by have := congrArg Fin.val hp; exact this)
                have hqlt : q.1 < P.numNodes := by rw [hq]; exact b1.2
                have hq1 : (⟨q.1, hqlt⟩ : Fin P.numNodes) = b1 := Fin.ext (by have := congrArg Fin.val hq; exact this)
                rw [hp1]
                exact .step ((addSwCircuit_wireActive_old u v s hlt).mp hact) (Or.inl hw0) (hq1 ▸ ih hnb' hqlt hb)
              · omega
              · omega
            · have hlt := hother_lt idx q p hact hne_i h
              rcases addSwCircuit_wires_cases h with ⟨_, a1, b1, hq, hp, hw0⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
              · have hp1 : (⟨p.1, ha⟩ : Fin P.numNodes) = b1 := Fin.ext (by have := congrArg Fin.val hp; exact this)
                have hqlt : q.1 < P.numNodes := by rw [hq]; exact a1.2
                have hq1 : (⟨q.1, hqlt⟩ : Fin P.numNodes) = a1 := Fin.ext (by have := congrArg Fin.val hq; exact this)
                rw [hp1]
                exact .step ((addSwCircuit_wireActive_old u v s hlt).mp hact) (Or.inr hw0) (hq1 ▸ ih hnb' hqlt hb)
              · omega
              · omega
      exact hacyc0 ⟨x.1, hx⟩ tr hne hnodup (hproj hw hnot_br hx hx)
    · -- x = P.numNodes, and no allowed wire ≠ e_br touches x!
      cases hw with
      | nil _ => exact hne rfl
      | @step _ q _ idx rest hact hend _ =>
          have hne_i : idx ≠ e_br := fun heq => hnot_br (heq ▸ List.mem_cons_self)
          rcases hend with h | h
          · have hlt := hother_lt idx x q hact hne_i h
            rcases addSwCircuit_wires_cases h with ⟨_, a1, _, hx1, _, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [hx1] at hx; exact absurd a1.2 hx
            · omega
            · omega
          · have hlt := hother_lt idx q x hact hne_i h
            rcases addSwCircuit_wires_cases h with ⟨_, _, b1, _, hx1, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [hx1] at hx; exact absurd b1.2 hx
            · omega
            · omega

-- ---- 4.3: joinNonSwCircuit preserves NetCriterion & ValidSwIndices ----

private theorem validSwIndices_joinNonSw {P1 P2 : ProofCircuit}
    (hv1 : ValidSwIndices P1) (hv2 : ValidSwIndices P2)
    (u : Fin P1.numNodes) (v : Fin P2.numNodes) :
    ValidSwIndices (joinNonSwCircuit P1 P2 u v) := by
  intro c hc
  dsimp [joinNonSwCircuit] at hc ⊢
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
  by_cases h1 : c.1 < P1.numNodes
  · simp only [h1, ↓reduceDIte] at hc ⊢
    have ⟨ha, hb⟩ := hv1 ⟨c.1, h1⟩ hc; omega
  · simp only [h1, ↓reduceDIte] at hc ⊢
    by_cases h2 : c.1 < P1.numNodes + P2.numNodes
    · simp only [h2, ↓reduceDIte] at hc ⊢
      have ⟨ha, hb⟩ := hv2 ⟨c.1 - P1.numNodes, by omega⟩ hc; omega
    · simp only [h2, ↓reduceDIte] at hc; cases hc

private theorem joinNonSwCircuit_wireActive_left {P1 P2 : ProofCircuit}
    (u : Fin P1.numNodes) (v : Fin P2.numNodes)
    (s : Switching (joinNonSwCircuit P1 P2 u v)) {idx : Nat}
    (hidx : idx < P1.wires.length) :
    wireActive (joinNonSwCircuit P1 P2 u v) s idx = true ↔
      wireActive P1 (fun x => s ⟨x.1, Nat.lt_succ_of_lt (Nat.lt_add_right P2.numNodes x.2)⟩) idx = true := by
  rw [wireActive_iff, wireActive_iff]
  constructor
  · intro h c hc
    have h1 := h ⟨c.1, Nat.lt_succ_of_lt (Nat.lt_add_right P2.numNodes c.2)⟩ (by dsimp [joinNonSwCircuit]; simp only [c.2, ↓reduceDIte]; exact hc)
    dsimp [joinNonSwCircuit] at h1; simp only [c.2, ↓reduceDIte] at h1; exact h1
  · intro h c hc
    dsimp [joinNonSwCircuit] at hc ⊢
    by_cases h1 : c.1 < P1.numNodes
    · simp only [h1, ↓reduceDIte] at hc ⊢; exact h ⟨c.1, h1⟩ hc
    · simp only [h1, ↓reduceDIte] at hc ⊢
      by_cases h2 : c.1 < P1.numNodes + P2.numNodes
      · simp only [h2, ↓reduceDIte] at hc ⊢; exact ⟨fun _ => by omega, fun _ => by omega⟩
      · simp only [h2, ↓reduceDIte] at hc; cases hc

private theorem joinNonSwCircuit_wireActive_right {P1 P2 : ProofCircuit}
    (hv1 : ValidSwIndices P1) (u : Fin P1.numNodes) (v : Fin P2.numNodes)
    (s : Switching (joinNonSwCircuit P1 P2 u v)) {j : Nat} :
    wireActive (joinNonSwCircuit P1 P2 u v) s (P1.wires.length + j) = true ↔
      wireActive P2 (fun x => s ⟨P1.numNodes + x.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left x.2 P1.numNodes)⟩) j = true := by
  rw [wireActive_iff, wireActive_iff]
  constructor
  · intro h c hc
    have hnot1 : ¬ (P1.numNodes + c.1 < P1.numNodes) := by omega
    have hlt2 : P1.numNodes + c.1 < P1.numNodes + P2.numNodes := Nat.add_lt_add_left c.2 P1.numNodes
    have hsub : (⟨P1.numNodes + c.1 - P1.numNodes, by omega⟩ : Fin P2.numNodes) = c := Fin.ext (by dsimp; omega)
    have h1 := h ⟨P1.numNodes + c.1, Nat.lt_succ_of_lt hlt2⟩ (by
      dsimp [joinNonSwCircuit]; simp only [hnot1, hlt2, ↓reduceDIte]; rw [hsub]; exact hc)
    dsimp [joinNonSwCircuit] at h1; simp only [hnot1, hlt2, ↓reduceDIte] at h1; rw [hsub] at h1
    exact ⟨fun ht heq => h1.1 ht (by omega), fun hf heq => h1.2 hf (by omega)⟩
  · intro h c hc
    dsimp [joinNonSwCircuit] at hc ⊢
    by_cases h1 : c.1 < P1.numNodes
    · simp only [h1, ↓reduceDIte] at hc ⊢
      have ⟨ha, hb⟩ := hv1 ⟨c.1, h1⟩ hc; exact ⟨fun _ => by omega, fun _ => by omega⟩
    · simp only [h1, ↓reduceDIte] at hc ⊢
      by_cases h2 : c.1 < P1.numNodes + P2.numNodes
      · simp only [h2, ↓reduceDIte] at hc ⊢
        have hr := h ⟨c.1 - P1.numNodes, by omega⟩ hc
        dsimp at hr
        have heq : (⟨P1.numNodes + (c.1 - P1.numNodes), Nat.lt_succ_of_lt (by omega)⟩ : Fin (joinNonSwCircuit P1 P2 u v).numNodes) = c :=
          Fin.ext (by dsimp; omega)
        have hs : s c = s ⟨P1.numNodes + (c.1 - P1.numNodes), Nat.lt_succ_of_lt (by omega)⟩ := congrArg s heq.symm
        exact ⟨fun ht heq2 => hr.1 (hs ▸ ht) (by omega), fun hf heq2 => hr.2 (hs ▸ hf) (by omega)⟩
      · simp only [h2, ↓reduceDIte] at hc; cases hc

private theorem joinNonSwCircuit_wireActive_new {P1 P2 : ProofCircuit}
    (hv1 : ValidSwIndices P1) (hv2 : ValidSwIndices P2)
    (u : Fin P1.numNodes) (v : Fin P2.numNodes)
    (s : Switching (joinNonSwCircuit P1 P2 u v)) {k : Nat} :
    wireActive (joinNonSwCircuit P1 P2 u v) s (P1.wires.length + P2.wires.length + k) = true := by
  rw [wireActive_iff]
  intro c hc
  dsimp [joinNonSwCircuit] at hc ⊢
  by_cases h1 : c.1 < P1.numNodes
  · simp only [h1, ↓reduceDIte] at hc ⊢
    have ⟨ha, hb⟩ := hv1 ⟨c.1, h1⟩ hc; exact ⟨fun _ => by omega, fun _ => by omega⟩
  · simp only [h1, ↓reduceDIte] at hc ⊢
    by_cases h2 : c.1 < P1.numNodes + P2.numNodes
    · simp only [h2, ↓reduceDIte] at hc ⊢
      have ⟨ha, hb⟩ := hv2 ⟨c.1 - P1.numNodes, by omega⟩ hc; exact ⟨fun _ => by omega, fun _ => by omega⟩
    · simp only [h2, ↓reduceDIte] at hc; cases hc

private theorem joinNonSwCircuit_wires_cases {P1 P2 : ProofCircuit}
    {u : Fin P1.numNodes} {v : Fin P2.numNodes} {idx : Nat}
    {a b : Fin (P1.numNodes + P2.numNodes + 1)}
    (h : (joinNonSwCircuit P1 P2 u v).wires[idx]? = some (a, b)) :
    (idx < P1.wires.length ∧
      ∃ a1 b1 : Fin P1.numNodes, a = ⟨a1.1, by omega⟩ ∧ b = ⟨b1.1, by omega⟩ ∧
        P1.wires[idx]? = some (a1, b1)) ∨
    (P1.wires.length ≤ idx ∧ idx < P1.wires.length + P2.wires.length ∧
      ∃ a2 b2 : Fin P2.numNodes, a = ⟨P1.numNodes + a2.1, by omega⟩ ∧ b = ⟨P1.numNodes + b2.1, by omega⟩ ∧
        P2.wires[idx - P1.wires.length]? = some (a2, b2)) ∨
    (idx = P1.wires.length + P2.wires.length ∧
      a = ⟨u.1, by omega⟩ ∧ b = ⟨P1.numNodes + P2.numNodes, by omega⟩) ∨
    (idx = P1.wires.length + P2.wires.length + 1 ∧
      a = ⟨P1.numNodes + v.1, by omega⟩ ∧ b = ⟨P1.numNodes + P2.numNodes, by omega⟩) := by
  have h : (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => ((⟨e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)))) ++
      P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => ((⟨P1.numNodes + e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨P1.numNodes + e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)))) ++
      [(⟨u.1, by omega⟩, ⟨P1.numNodes + P2.numNodes, by omega⟩),
       (⟨P1.numNodes + v.1, by omega⟩, ⟨P1.numNodes + P2.numNodes, by omega⟩)])[idx]? = some (a, b) := h
  by_cases h1 : idx < P1.wires.length
  · left
    rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
        List.getElem?_append_left (by simp only [List.length_map]; exact h1),
        List.getElem?_map] at h
    cases hp : P1.wires[idx]? with
    | none => rw [hp] at h; cases h
    | some e =>
        rw [hp] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h1, e.1, e.2, h.1.symm, h.2.symm, rfl⟩
  · by_cases h2 : idx < P1.wires.length + P2.wires.length
    · right; left
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
          List.getElem?_append_right (by simp only [List.length_map]; omega),
          List.length_map, List.getElem?_map] at h
      cases hp : P2.wires[idx - P1.wires.length]? with
      | none => rw [hp] at h; cases h
      | some e =>
          rw [hp] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨by omega, h2, e.1, e.2, h.1.symm, h.2.symm, rfl⟩
    · right; right
      have hlen : (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => ((⟨e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)))) ++
          P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => ((⟨P1.numNodes + e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨P1.numNodes + e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1))))).length =
          P1.wires.length + P2.wires.length := by simp only [List.length_append, List.length_map]
      rw [List.getElem?_append_right (by omega), hlen] at h
      cases hd : idx - (P1.wires.length + P2.wires.length) with
      | zero =>
          rw [hd] at h; simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
          left; exact ⟨by omega, h.1.symm, h.2.symm⟩
      | succ k =>
          cases k with
          | zero =>
              rw [hd] at h
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
              right; exact ⟨by omega, h.1.symm, h.2.symm⟩
          | succ _ =>
              rw [hd] at h
              simp only [List.getElem?_cons_succ, List.getElem?_nil] at h; cases h

private theorem joinNonSwCircuit_netCriterion {P1 P2 : ProofCircuit}
    (ht1 : NetCriterion P1) (hv1 : ValidSwIndices P1)
    (ht2 : NetCriterion P2) (hv2 : ValidSwIndices P2)
    (u : Fin P1.numNodes) (v : Fin P2.numNodes) :
    NetCriterion (joinNonSwCircuit P1 P2 u v) := by
  intro s
  let s1 : Switching P1 := fun x => s ⟨x.1, Nat.lt_succ_of_lt (Nat.lt_add_right P2.numNodes x.2)⟩
  let s2 : Switching P2 := fun x => s ⟨P1.numNodes + x.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left x.2 P1.numNodes)⟩
  have ⟨hconn1, hacyc1⟩ := ht1 s1
  have ⟨hconn2, hacyc2⟩ := ht2 s2
  let e1 := P1.wires.length + P2.wires.length
  let e2 := P1.wires.length + P2.wires.length + 1
  have he1_act : wireActive (joinNonSwCircuit P1 P2 u v) s e1 = true :=
    joinNonSwCircuit_wireActive_new hv1 hv2 u v s (k := 0)
  have he2_act : wireActive (joinNonSwCircuit P1 P2 u v) s e2 = true :=
    joinNonSwCircuit_wireActive_new hv1 hv2 u v s (k := 1)
  have he1_wire : (joinNonSwCircuit P1 P2 u v).wires[e1]? =
      some (⟨u.1, Nat.lt_succ_of_lt (Nat.lt_add_right P2.numNodes u.2)⟩, ⟨P1.numNodes + P2.numNodes, Nat.lt_succ_self _⟩) := by
    change (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => ((⟨e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)))) ++
        P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => ((⟨P1.numNodes + e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨P1.numNodes + e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)))) ++
        [(⟨u.1, by omega⟩, ⟨P1.numNodes + P2.numNodes, by omega⟩),
         (⟨P1.numNodes + v.1, by omega⟩, ⟨P1.numNodes + P2.numNodes, by omega⟩)])[P1.wires.length + P2.wires.length]? = _
    have hlen : (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => ((⟨e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)))) ++
        P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => ((⟨P1.numNodes + e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨P1.numNodes + e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1))))).length =
        P1.wires.length + P2.wires.length := by simp only [List.length_append, List.length_map]
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
  have he2_wire : (joinNonSwCircuit P1 P2 u v).wires[e2]? =
      some (⟨P1.numNodes + v.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left v.2 P1.numNodes)⟩, ⟨P1.numNodes + P2.numNodes, Nat.lt_succ_self _⟩) := by
    change (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => ((⟨e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)))) ++
        P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => ((⟨P1.numNodes + e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨P1.numNodes + e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)))) ++
        [(⟨u.1, by omega⟩, ⟨P1.numNodes + P2.numNodes, by omega⟩),
         (⟨P1.numNodes + v.1, by omega⟩, ⟨P1.numNodes + P2.numNodes, by omega⟩)])[P1.wires.length + P2.wires.length + 1]? = _
    have hlen : (P1.wires.map (fun (e : Fin P1.numNodes × Fin P1.numNodes) => ((⟨e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)))) ++
        P2.wires.map (fun (e : Fin P2.numNodes × Fin P2.numNodes) => ((⟨P1.numNodes + e.1.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1)), (⟨P1.numNodes + e.2.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1))))).length =
        P1.wires.length + P2.wires.length := by simp only [List.length_append, List.length_map]
    rw [List.getElem?_append_right (by omega), hlen, show P1.wires.length + P2.wires.length + 1 - (P1.wires.length + P2.wires.length) = 1 by omega]; rfl
  have hlift1 : ∀ a b : Fin P1.numNodes,
      Reachable (joinNonSwCircuit P1 P2 u v).wires (wireActive (joinNonSwCircuit P1 P2 u v) s)
        ⟨a.1, Nat.lt_succ_of_lt (Nat.lt_add_right P2.numNodes a.2)⟩ ⟨b.1, Nat.lt_succ_of_lt (Nat.lt_add_right P2.numNodes b.2)⟩ := by
    intro a b
    rcases hconn1 a b with ⟨tr, hw⟩
    refine ⟨tr.map (fun i => 0 + i), edgeWalk_map_offset (fun x : Fin P1.numNodes => (⟨x.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1))) 0 ?_ ?_ hw⟩
    · intro i hi ha; rw [Nat.zero_add]; exact (joinNonSwCircuit_wireActive_left u v s hi).mpr ha
    · intro i x y hxy
      rw [Nat.zero_add]
      have hlt : i < P1.wires.length := (List.getElem?_eq_some_iff.mp hxy).1
      dsimp [joinNonSwCircuit]
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
          List.getElem?_append_left (by simp only [List.length_map]; exact hlt),
          List.getElem?_map, hxy]; rfl
  have hlift2 : ∀ a b : Fin P2.numNodes,
      Reachable (joinNonSwCircuit P1 P2 u v).wires (wireActive (joinNonSwCircuit P1 P2 u v) s)
        ⟨P1.numNodes + a.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left a.2 P1.numNodes)⟩ ⟨P1.numNodes + b.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left b.2 P1.numNodes)⟩ := by
    intro a b
    rcases hconn2 a b with ⟨tr, hw⟩
    refine ⟨tr.map (fun i => P1.wires.length + i),
      edgeWalk_map_offset (fun x : Fin P2.numNodes => (⟨P1.numNodes + x.1, by omega⟩ : Fin (P1.numNodes + P2.numNodes + 1))) P1.wires.length ?_ ?_ hw⟩
    · intro i _ ha; exact (joinNonSwCircuit_wireActive_right hv1 u v s).mpr ha
    · intro i x y hxy
      have hlt : i < P2.wires.length := (List.getElem?_eq_some_iff.mp hxy).1
      dsimp [joinNonSwCircuit]
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega),
          List.getElem?_append_right (by simp only [List.length_map]; omega),
          List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, hxy]; rfl
  constructor
  · -- Connected: use center `⟨P1.numNodes + P2.numNodes, _⟩`
    apply isConnected_of_center ⟨P1.numNodes + P2.numNodes, Nat.lt_succ_self _⟩
    intro x
    by_cases h1 : x.1 < P1.numNodes
    · exact reachable_trans ⟨[e1], .step he1_act (Or.inr he1_wire) (.nil _)⟩ (hlift1 u ⟨x.1, h1⟩)
    · by_cases h2 : x.1 < P1.numNodes + P2.numNodes
      · have hx_eq : x = ⟨P1.numNodes + (x.1 - P1.numNodes), Nat.lt_succ_of_lt (by omega)⟩ := Fin.ext (by dsimp; omega)
        rw [hx_eq]
        exact reachable_trans ⟨[e2], .step he2_act (Or.inr he2_wire) (.nil _)⟩
          (hlift2 v ⟨x.1 - P1.numNodes, by omega⟩)
      · have hx3 : x.1 < P1.numNodes + P2.numNodes + 1 := x.2
        have hx_eq : x = ⟨P1.numNodes + P2.numNodes, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
        rw [hx_eq]; exact ⟨[], .nil _⟩
  · -- Acyclic: apply no_bridge_in_nodup_cycle TWICE (for e1 and e2)!
    intro x tr hne hnodup hw
    have hnot1 : e1 ∉ tr := by
      refine no_bridge_in_nodup_cycle (fun z : Fin (P1.numNodes + P2.numNodes + 1) => decide (z.1 < P1.numNodes)) e1 ?_ ?_ hw hnodup
      · intro a b hab
        rcases hab with h | h
        · have h : (joinNonSwCircuit P1 P2 u v).wires[e1]? = some (a, b) := h
          rw [he1_wire] at h; cases h
          have hu : u.1 < P1.numNodes := u.2; have hv' : ¬ (P1.numNodes + P2.numNodes < P1.numNodes) := by omega
          simp only [hu, hv', decide_true, decide_false]; decide
        · have h : (joinNonSwCircuit P1 P2 u v).wires[e1]? = some (b, a) := h
          rw [he1_wire] at h; cases h
          have hu : u.1 < P1.numNodes := u.2; have hv' : ¬ (P1.numNodes + P2.numNodes < P1.numNodes) := by omega
          simp only [hu, hv', decide_true, decide_false]; decide
      · intro idx a b _ hne1 hab
        rcases hab with h | h <;> rcases joinNonSwCircuit_wires_cases h with
          ⟨_, a1, b1, rfl, rfl, _⟩ | ⟨_, _, a2, b2, rfl, rfl, _⟩ | ⟨heq, _⟩ | ⟨_, rfl, rfl⟩
        · simp only [a1.2, b1.2, decide_true]
        · have ha : ¬ (P1.numNodes + a2.1 < P1.numNodes) := by omega
          have hb : ¬ (P1.numNodes + b2.1 < P1.numNodes) := by omega
          simp only [ha, hb, decide_false]
        · exact absurd heq hne1
        · have ha : ¬ (P1.numNodes + v.1 < P1.numNodes) := by omega
          have hb : ¬ (P1.numNodes + P2.numNodes < P1.numNodes) := by omega
          simp only [ha, hb, decide_false]
        · simp only [a1.2, b1.2, decide_true]
        · have ha : ¬ (P1.numNodes + a2.1 < P1.numNodes) := by omega
          have hb : ¬ (P1.numNodes + b2.1 < P1.numNodes) := by omega
          simp only [ha, hb, decide_false]
        · exact absurd heq hne1
        · have ha : ¬ (P1.numNodes + v.1 < P1.numNodes) := by omega
          have hb : ¬ (P1.numNodes + P2.numNodes < P1.numNodes) := by omega
          simp only [ha, hb, decide_false]
    have hnot2 : e2 ∉ tr := by
      refine no_bridge_in_nodup_cycle
        (fun z : Fin (P1.numNodes + P2.numNodes + 1) => decide (P1.numNodes ≤ z.1 ∧ z.1 < P1.numNodes + P2.numNodes))
        e2 ?_ ?_ hw hnodup
      · intro a b hab
        rcases hab with h | h
        · have h : (joinNonSwCircuit P1 P2 u v).wires[e2]? = some (a, b) := h
          rw [he2_wire] at h; cases h
          have h1 : P1.numNodes ≤ P1.numNodes + v.1 ∧ P1.numNodes + v.1 < P1.numNodes + P2.numNodes := ⟨by omega, by omega⟩
          have h2 : ¬ (P1.numNodes ≤ P1.numNodes + P2.numNodes ∧ P1.numNodes + P2.numNodes < P1.numNodes + P2.numNodes) := by omega
          simp only [h1, h2, decide_false]; decide
        · have h : (joinNonSwCircuit P1 P2 u v).wires[e2]? = some (b, a) := h
          rw [he2_wire] at h; cases h
          have h1 : P1.numNodes ≤ P1.numNodes + v.1 ∧ P1.numNodes + v.1 < P1.numNodes + P2.numNodes := ⟨by omega, by omega⟩
          have h2 : ¬ (P1.numNodes ≤ P1.numNodes + P2.numNodes ∧ P1.numNodes + P2.numNodes < P1.numNodes + P2.numNodes) := by omega
          simp only [h1, h2, decide_false]; decide
      · intro idx a b _ hne2 hab
        rcases hab with h | h <;> rcases joinNonSwCircuit_wires_cases h with
          ⟨_, a1, b1, rfl, rfl, _⟩ | ⟨_, _, a2, b2, rfl, rfl, _⟩ | ⟨_, rfl, rfl⟩ | ⟨heq, _⟩
        · have ha : ¬ (P1.numNodes ≤ a1.1 ∧ a1.1 < P1.numNodes + P2.numNodes) := by omega
          have hb : ¬ (P1.numNodes ≤ b1.1 ∧ b1.1 < P1.numNodes + P2.numNodes) := by omega
          simp only [ha, hb, decide_false]
        · have ha : P1.numNodes ≤ P1.numNodes + a2.1 ∧ P1.numNodes + a2.1 < P1.numNodes + P2.numNodes := ⟨by omega, by omega⟩
          have hb : P1.numNodes ≤ P1.numNodes + b2.1 ∧ P1.numNodes + b2.1 < P1.numNodes + P2.numNodes := ⟨by omega, by omega⟩
          simp only [ha, hb]
        · have ha : ¬ (P1.numNodes ≤ u.1 ∧ u.1 < P1.numNodes + P2.numNodes) := by omega
          have hb : ¬ (P1.numNodes ≤ P1.numNodes + P2.numNodes ∧ P1.numNodes + P2.numNodes < P1.numNodes + P2.numNodes) := by omega
          simp only [ha, hb, decide_false]
        · exact absurd heq hne2
        · have ha : ¬ (P1.numNodes ≤ a1.1 ∧ a1.1 < P1.numNodes + P2.numNodes) := by omega
          have hb : ¬ (P1.numNodes ≤ b1.1 ∧ b1.1 < P1.numNodes + P2.numNodes) := by omega
          simp only [ha, hb, decide_false]
        · have ha : P1.numNodes ≤ P1.numNodes + a2.1 ∧ P1.numNodes + a2.1 < P1.numNodes + P2.numNodes := ⟨by omega, by omega⟩
          have hb : P1.numNodes ≤ P1.numNodes + b2.1 ∧ P1.numNodes + b2.1 < P1.numNodes + P2.numNodes := ⟨by omega, by omega⟩
          simp only [ha, hb]
        · have ha : ¬ (P1.numNodes ≤ u.1 ∧ u.1 < P1.numNodes + P2.numNodes) := by omega
          have hb : ¬ (P1.numNodes ≤ P1.numNodes + P2.numNodes ∧ P1.numNodes + P2.numNodes < P1.numNodes + P2.numNodes) := by omega
          simp only [ha, hb, decide_false]
        · exact absurd heq hne2
    -- With neither e1 nor e2 in tr, x cannot be the new node, and the walk projects to P1 or P2
    by_cases hx1 : x.1 < P1.numNodes
    · have hproj : ∀ {a b : Fin (P1.numNodes + P2.numNodes + 1)} {t : List Nat},
          EdgeWalk (joinNonSwCircuit P1 P2 u v).wires (wireActive (joinNonSwCircuit P1 P2 u v) s) a b t →
          e1 ∉ t → e2 ∉ t → (ha : a.1 < P1.numNodes) → (hb : b.1 < P1.numNodes) →
          EdgeWalk P1.wires (wireActive P1 s1) ⟨a.1, ha⟩ ⟨b.1, hb⟩ t := by
        intro a b t ht hn1 hn2 ha hb
        induction ht with
        | nil z => exact .nil ⟨z.1, ha⟩
        | @step p q w idx rest hact hend _ ih =>
            have hne1 : idx ≠ e1 := fun heq => hn1 (heq ▸ List.mem_cons_self)
            have hne2 : idx ≠ e2 := fun heq => hn2 (heq ▸ List.mem_cons_self)
            have hn1' : e1 ∉ rest := fun hm => hn1 (List.mem_cons_of_mem _ hm)
            have hn2' : e2 ∉ rest := fun hm => hn2 (List.mem_cons_of_mem _ hm)
            rcases hend with h | h
            · rcases joinNonSwCircuit_wires_cases h with ⟨hlt, a1, b1, hp, hq, hw1⟩ | ⟨_, _, a2, _, hp, _, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
              · have hp1 : (⟨p.1, ha⟩ : Fin P1.numNodes) = a1 := Fin.ext (by have := congrArg Fin.val hp; exact this)
                have hqlt : q.1 < P1.numNodes := by rw [hq]; exact b1.2
                have hq1 : (⟨q.1, hqlt⟩ : Fin P1.numNodes) = b1 := Fin.ext (by have := congrArg Fin.val hq; exact this)
                rw [hp1]
                exact .step ((joinNonSwCircuit_wireActive_left u v s hlt).mp hact) (Or.inl hw1) (hq1 ▸ ih hn1' hn2' hqlt hb)
              · rw [hp] at ha; dsimp at ha; omega
              · exact absurd heq hne1
              · exact absurd heq hne2
            · rcases joinNonSwCircuit_wires_cases h with ⟨hlt, a1, b1, hq, hp, hw1⟩ | ⟨_, _, _, b2, _, hp, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
              · have hp1 : (⟨p.1, ha⟩ : Fin P1.numNodes) = b1 := Fin.ext (by have := congrArg Fin.val hp; exact this)
                have hqlt : q.1 < P1.numNodes := by rw [hq]; exact a1.2
                have hq1 : (⟨q.1, hqlt⟩ : Fin P1.numNodes) = a1 := Fin.ext (by have := congrArg Fin.val hq; exact this)
                rw [hp1]
                exact .step ((joinNonSwCircuit_wireActive_left u v s hlt).mp hact) (Or.inr hw1) (hq1 ▸ ih hn1' hn2' hqlt hb)
              · rw [hp] at ha; dsimp at ha; omega
              · exact absurd heq hne1
              · exact absurd heq hne2
      exact hacyc1 ⟨x.1, hx1⟩ tr hne hnodup (hproj hw hnot1 hnot2 hx1 hx1)
    · by_cases hx2 : x.1 < P1.numNodes + P2.numNodes
      · have hproj : ∀ {a b : Fin (P1.numNodes + P2.numNodes + 1)} {t : List Nat},
            EdgeWalk (joinNonSwCircuit P1 P2 u v).wires (wireActive (joinNonSwCircuit P1 P2 u v) s) a b t →
            e1 ∉ t → e2 ∉ t →
            (ha1 : ¬ a.1 < P1.numNodes) → (ha2 : a.1 < P1.numNodes + P2.numNodes) →
            (hb1 : ¬ b.1 < P1.numNodes) → (hb2 : b.1 < P1.numNodes + P2.numNodes) →
            (∀ i ∈ t, P1.wires.length ≤ i) ∧
            EdgeWalk P2.wires (wireActive P2 s2) ⟨a.1 - P1.numNodes, by omega⟩ ⟨b.1 - P1.numNodes, by omega⟩
              (t.map (fun i => i - P1.wires.length)) := by
          intro a b t ht hn1 hn2 ha1 ha2 hb1 hb2
          induction ht with
          | nil z => exact ⟨fun _ hm => (by cases hm), .nil _⟩
          | @step p q w idx rest hact hend _ ih =>
              have hne1 : idx ≠ e1 := fun heq => hn1 (heq ▸ List.mem_cons_self)
              have hne2 : idx ≠ e2 := fun heq => hn2 (heq ▸ List.mem_cons_self)
              have hn1' : e1 ∉ rest := fun hm => hn1 (List.mem_cons_of_mem _ hm)
              have hn2' : e2 ∉ rest := fun hm => hn2 (List.mem_cons_of_mem _ hm)
              rcases hend with h | h
              · rcases joinNonSwCircuit_wires_cases h with ⟨_, a1, _, hp, _, _⟩ | ⟨hge, _, a2, b2, hp, hq, hw2⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
                · rw [hp] at ha1; exact absurd a1.2 ha1
                · have hq1 : ¬ q.1 < P1.numNodes := by rw [hq]; dsimp; omega
                  have hq2 : q.1 < P1.numNodes + P2.numNodes := by rw [hq]; dsimp; omega
                  have ⟨hge_rest, hw_rest⟩ := ih hn1' hn2' hq1 hq2 hb1 hb2
                  have hp2 : (⟨p.1 - P1.numNodes, by omega⟩ : Fin P2.numNodes) = a2 :=
                    Fin.ext (by have := congrArg Fin.val hp; dsimp at this ⊢; omega)
                  have hq2' : (⟨q.1 - P1.numNodes, by omega⟩ : Fin P2.numNodes) = b2 :=
                    Fin.ext (by have := congrArg Fin.val hq; dsimp at this ⊢; omega)
                  have hact2 : wireActive P2 s2 (idx - P1.wires.length) = true := by
                    have hact' : wireActive (joinNonSwCircuit P1 P2 u v) s (P1.wires.length + (idx - P1.wires.length)) = true := by
                      have hid : P1.wires.length + (idx - P1.wires.length) = idx := by omega
                      rw [hid]; exact hact
                    exact (joinNonSwCircuit_wireActive_right hv1 u v s).mp hact'
                  refine ⟨fun i hm => ?_, ?_⟩
                  · rcases List.mem_cons.mp hm with rfl | hmr
                    · exact hge
                    · exact hge_rest i hmr
                  · rw [List.map_cons, hp2]; exact .step hact2 (Or.inl hw2) (hq2' ▸ hw_rest)
                · exact absurd heq hne1
                · exact absurd heq hne2
              · rcases joinNonSwCircuit_wires_cases h with ⟨_, _, b1, _, hp, _⟩ | ⟨hge, _, a2, b2, hq, hp, hw2⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
                · rw [hp] at ha1; exact absurd b1.2 ha1
                · have hq1 : ¬ q.1 < P1.numNodes := by rw [hq]; dsimp; omega
                  have hq2 : q.1 < P1.numNodes + P2.numNodes := by rw [hq]; dsimp; omega
                  have ⟨hge_rest, hw_rest⟩ := ih hn1' hn2' hq1 hq2 hb1 hb2
                  have hp2 : (⟨p.1 - P1.numNodes, by omega⟩ : Fin P2.numNodes) = b2 :=
                    Fin.ext (by have := congrArg Fin.val hp; dsimp at this ⊢; omega)
                  have hq2' : (⟨q.1 - P1.numNodes, by omega⟩ : Fin P2.numNodes) = a2 :=
                    Fin.ext (by have := congrArg Fin.val hq; dsimp at this ⊢; omega)
                  have hact2 : wireActive P2 s2 (idx - P1.wires.length) = true := by
                    have hact' : wireActive (joinNonSwCircuit P1 P2 u v) s (P1.wires.length + (idx - P1.wires.length)) = true := by
                      have hid : P1.wires.length + (idx - P1.wires.length) = idx := by omega
                      rw [hid]; exact hact
                    exact (joinNonSwCircuit_wireActive_right hv1 u v s).mp hact'
                  refine ⟨fun i hm => ?_, ?_⟩
                  · rcases List.mem_cons.mp hm with rfl | hmr
                    · exact hge
                    · exact hge_rest i hmr
                  · rw [List.map_cons, hp2]; exact .step hact2 (Or.inr hw2) (hq2' ▸ hw_rest)
                · exact absurd heq hne1
                · exact absurd heq hne2
        have ⟨hge, hw2⟩ := hproj hw hnot1 hnot2 hx1 hx2 hx1 hx2
        have hne' : tr.map (fun i => i - P1.wires.length) ≠ [] := by
          cases tr with
          | nil => exact absurd rfl hne
          | cons _ _ => intro hc; cases hc
        exact hacyc2 ⟨x.1 - P1.numNodes, by omega⟩ _ hne' (nodup_map_sub hnodup hge) hw2
      · -- x = P1.numNodes + P2.numNodes, isolated once e1, e2 are excluded!
        cases hw with
        | nil _ => exact hne rfl
        | @step _ q _ idx rest _ hend _ =>
            have hne1 : idx ≠ e1 := fun heq => hnot1 (heq ▸ List.mem_cons_self)
            have hne2 : idx ≠ e2 := fun heq => hnot2 (heq ▸ List.mem_cons_self)
            rcases hend with h | h
            · rcases joinNonSwCircuit_wires_cases h with
                ⟨_, a1, _, hx', _, _⟩ | ⟨_, _, a2, _, hx', _, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
              · rw [hx'] at hx1; exact absurd a1.2 hx1
              · rw [hx'] at hx2; dsimp at hx2; omega
              · exact absurd heq hne1
              · exact absurd heq hne2
            · rcases joinNonSwCircuit_wires_cases h with
                ⟨_, _, b1, _, hx', _⟩ | ⟨_, _, _, b2, _, hx', _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
              · rw [hx'] at hx1; exact absurd b1.2 hx1
              · rw [hx'] at hx2; dsimp at hx2; omega
              · exact absurd heq hne1
              · exact absurd heq hne2

/-- Soundness of non-planar sequentialization: every `NonPlanarDeriv` satisfies
    the Danos–Regnier / BCST net criterion and `ValidSwIndices`. -/
private theorem nonPlanarDeriv_sound {P : TwoSidedCircuit} (d : NonPlanarDeriv P) :
    NetCriterion P.circuit ∧ ValidSwIndices P.circuit := by
  induction d with
  | comp ins outs =>
      constructor
      · intro s; constructor
        · intro u v
          have hu2 : u.1 < 1 := u.2
          have hv2 : v.1 < 1 := v.2
          have hu : u = v := Fin.ext (by omega)
          rw [hu]; exact ⟨[], .nil _⟩
        · apply isAcyclic_no_edges
          intro idx a b _ h
          rcases h with h | h <;> simp only [compTwoSided] at h <;> cases h
      · intro c hc; dsimp [compTwoSided] at hc; cases hc
  | tensorI _ _ _ _ a _ _ b _ _ _ ih1 ih2 =>
      exact ⟨joinNonSwCircuit_netCriterion ih1.1 ih1.2 ih2.1 ih2.2 a.node b.node,
             validSwIndices_joinNonSw ih1.2 ih2.2 a.node b.node⟩
  | parE _ _ _ _ a _ _ b _ _ _ ih1 ih2 =>
      exact ⟨joinNonSwCircuit_netCriterion ih1.1 ih1.2 ih2.1 ih2.2 a.node b.node,
             validSwIndices_joinNonSw ih1.2 ih2.2 a.node b.node⟩
  | parI _ _ _ _ a b _ _ ih =>
      exact ⟨addSwCircuit_netCriterion ih.1 ih.2 a.node b.node,
             validSwIndices_addSw ih.2 a.node b.node⟩
  | tensorE _ _ _ _ a b _ _ ih =>
      exact ⟨addSwCircuit_netCriterion ih.1 ih.2 a.node b.node,
             validSwIndices_addSw ih.2 a.node b.node⟩
  | cut _ _ _ _ a _ _ b _ _ _ ih1 ih2 =>
      exact ⟨cutCircuit_netCriterion ih1.1 ih1.2 ih2.1 ih2.2 a.node b.node,
             validSwIndices_cut ih1.2 ih2.2 a.node b.node⟩

-- ============================================================================
-- Section 5: Part 4 — BCST planar counterexample & impossibility of PlanarDeriv
-- ============================================================================

private def planarCounterex_deriv : NonPlanarDeriv planarCounterex := by
  have d := NonPlanarDeriv.cut
    (.comp [0] [1, 2, 3])
    (.comp [4, 2, 5] [6])
    [⟨1, ⟨0, by decide⟩⟩] [⟨3, ⟨0, by decide⟩⟩] ⟨2, ⟨0, by decide⟩⟩
    [⟨4, ⟨0, by decide⟩⟩] [⟨5, ⟨0, by decide⟩⟩] ⟨2, ⟨0, by decide⟩⟩
    rfl rfl rfl
  exact d

private theorem planarCounterex_realizes : RealizesTarget planarCounterex := by
  refine ⟨rfl, ?_, rfl, ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, rfl, rfl, rfl, rfl⟩⟩
  intro i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Every `PlanarDeriv` has at least 1 node. -/
private theorem planarDeriv_numNodes_pos {P : TwoSidedCircuit} (d : PlanarDeriv P) :
    1 ≤ P.circuit.numNodes := by
  induction d with
  | comp _ _ => exact Nat.le_refl 1
  | tensorI _ _ _ _ _ _ _ _ _ ih1 _ => dsimp [joinNonSwCircuit]; omega
  | parE _ _ _ _ _ _ _ _ _ ih1 _ => dsimp [joinNonSwCircuit]; omega
  | parI _ _ _ _ _ _ _ ih => dsimp [addSwCircuit]; omega
  | tensorE _ _ _ _ _ _ _ ih => dsimp [addSwCircuit]; omega
  | cutLR _ _ _ _ _ _ _ _ _ ih1 _ => dsimp [cutCircuit]; omega
  | cutRL _ _ _ _ _ _ _ _ _ ih1 _ => dsimp [cutCircuit]; omega
  | cutTop _ _ _ _ _ _ _ _ _ ih1 _ => dsimp [cutCircuit]; omega
  | cutBot _ _ _ _ _ _ _ _ _ ih1 _ => dsimp [cutCircuit]; omega

/-- Any `PlanarDeriv` with `numNodes = 1` must be an atomic `comp`, so its
    boundary port labels equal `compIn 0` and `compOut 0`. -/
private theorem planarDeriv_one_node {P : TwoSidedCircuit} (d : PlanarDeriv P)
    (h1 : P.circuit.numNodes = 1) :
    P.inputs.map PortRef.label = P.compIn ⟨0, by omega⟩ ∧
    P.outputs.map PortRef.label = P.compOut ⟨0, by omega⟩ := by
  cases d with
  | comp ins outs =>
      dsimp [compTwoSided]
      rw [List.map_map, List.map_map]
      have h1' : (PortRef.label ∘ fun l => ({ label := l, node := 0 } : PortRef 1)) = id := rfl
      rw [h1', List.map_id, List.map_id]; exact ⟨rfl, rfl⟩
  | tensorI d1 d2 _ _ _ _ _ _ _ =>
      have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
      dsimp [joinNonSwCircuit] at h1; omega
  | parE d1 d2 _ _ _ _ _ _ _ =>
      have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
      dsimp [joinNonSwCircuit] at h1; omega
  | parI d _ _ _ _ _ _ =>
      have := planarDeriv_numNodes_pos d; dsimp [addSwCircuit] at h1; omega
  | tensorE d _ _ _ _ _ _ =>
      have := planarDeriv_numNodes_pos d; dsimp [addSwCircuit] at h1; omega
  | cutLR d1 d2 _ _ _ _ _ _ _ =>
      have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
      dsimp [cutCircuit] at h1; omega
  | cutRL d1 d2 _ _ _ _ _ _ _ =>
      have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
      dsimp [cutCircuit] at h1; omega
  | cutTop d1 d2 _ _ _ _ _ _ _ =>
      have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
      dsimp [cutCircuit] at h1; omega
  | cutBot d1 d2 _ _ _ _ _ _ _ =>
      have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
      dsimp [cutCircuit] at h1; omega

/-- Helper: extract the two `(compIn, compOut)` signatures of a 2-node cut
    realizing `RealizesTarget`. -/
private theorem cut_two_comp_cases {P1 P2 : TwoSidedCircuit}
    (hn1 : P1.circuit.numNodes = 1) (hn2 : P2.circuit.numNodes = 1)
    {u : Fin P1.circuit.numNodes} {v : Fin P2.circuit.numNodes}
    {ins outs : List (PortRef (cutCircuit P1.circuit P2.circuit u v).numNodes)}
    (hreal : RealizesTarget
      { circuit := cutCircuit P1.circuit P2.circuit u v
        inputs := ins
        outputs := outs
        compIn := cutCompSig P1.compIn P2.compIn
        compOut := cutCompSig P1.compOut P2.compOut }) :
    (P1.compIn ⟨0, by omega⟩ = [0] ∧ P1.compOut ⟨0, by omega⟩ = [1, 2, 3] ∧
     P2.compIn ⟨0, by omega⟩ = [4, 2, 5] ∧ P2.compOut ⟨0, by omega⟩ = [6]) ∨
    (P1.compIn ⟨0, by omega⟩ = [4, 2, 5] ∧ P1.compOut ⟨0, by omega⟩ = [6] ∧
     P2.compIn ⟨0, by omega⟩ = [0] ∧ P2.compOut ⟨0, by omega⟩ = [1, 2, 3]) := by
  rcases hreal.2.2.2 with ⟨i, j, hne, hi_in, hi_out, hj_in, hj_out⟩
  have hlt_i : i.1 < 2 := by have := i.2; dsimp [cutCircuit] at this; omega
  have hlt_j : j.1 < 2 := by have := j.2; dsimp [cutCircuit] at this; omega
  have h01 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := by
    have hv : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    omega
  rcases h01 with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
  · left
    dsimp [cutCompSig] at hi_in hi_out hj_in hj_out
    have hlt0 : i.1 < P1.circuit.numNodes := by omega
    have hge1 : ¬ (j.1 < P1.circuit.numNodes) := by omega
    simp only [hlt0, hge1, ↓reduceDIte] at hi_in hi_out hj_in hj_out
    have hi_eq : (⟨i.1, hlt0⟩ : Fin P1.circuit.numNodes) = ⟨0, by omega⟩ := Fin.ext hi0
    have hj_eq : (⟨j.1 - P1.circuit.numNodes, by omega⟩ : Fin P2.circuit.numNodes) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hi_eq] at hi_in hi_out; rw [hj_eq] at hj_in hj_out
    exact ⟨hi_in, hi_out, hj_in, hj_out⟩
  · right
    dsimp [cutCompSig] at hi_in hi_out hj_in hj_out
    have hge1 : ¬ (i.1 < P1.circuit.numNodes) := by omega
    have hlt0 : j.1 < P1.circuit.numNodes := by omega
    simp only [hge1, hlt0, ↓reduceDIte] at hi_in hi_out hj_in hj_out
    have hj_eq : (⟨j.1, hlt0⟩ : Fin P1.circuit.numNodes) = ⟨0, by omega⟩ := Fin.ext hj0
    have hi_eq : (⟨i.1 - P1.circuit.numNodes, by omega⟩ : Fin P2.circuit.numNodes) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hj_eq] at hj_in hj_out; rw [hi_eq] at hi_in hi_out
    exact ⟨hj_in, hj_out, hi_in, hi_out⟩

/-- Helper: extract the last element of a list equality `l1 ++ [a] = l2`. -/
private theorem last_of_append_singleton {α : Type} {l : List α} {a x : α} {xs : List α}
    (h : l ++ [a] = xs ++ [x]) : a = x := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
             List.cons_append, List.cons.injEq] at hrev
  exact hrev.1

/-- No `PlanarDeriv` of any two-sided circuit `P` can satisfy `RealizesTarget P`. -/
private theorem no_planarDeriv_realizes (P : TwoSidedCircuit) (hreal : RealizesTarget P) :
    ¬ Nonempty (PlanarDeriv P) := by
  rintro ⟨d⟩
  cases d with
  | comp _ _ =>
      have h2 := hreal.1; dsimp [compTwoSided] at h2; omega
  | tensorI d1 d2 _ _ _ _ _ _ _ =>
      have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
      have h2 := hreal.1; dsimp [joinNonSwCircuit] at h2; omega
  | parE d1 d2 _ _ _ _ _ _ _ =>
      have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
      have h2 := hreal.1; dsimp [joinNonSwCircuit] at h2; omega
  | @parI P0 _ _ _ _ _ _ _ =>
      have hkind := hreal.2.1 ⟨P0.circuit.numNodes, Nat.lt_succ_self _⟩
      dsimp [addSwCircuit] at hkind
      have hnot : ¬ (P0.circuit.numNodes < P0.circuit.numNodes) := Nat.lt_irrefl _
      simp only [hnot, ↓reduceDIte] at hkind
      cases hkind
  | @tensorE P0 _ _ _ _ _ _ _ =>
      have hkind := hreal.2.1 ⟨P0.circuit.numNodes, Nat.lt_succ_self _⟩
      dsimp [addSwCircuit] at hkind
      have hnot : ¬ (P0.circuit.numNodes < P0.circuit.numNodes) := Nat.lt_irrefl _
      simp only [hnot, ↓reduceDIte] at hkind
      cases hkind
  | @cutLR P1 P2 d1 d2 Δ1L a b Γ2R h1 h2 hlab =>
      have hp1 := planarDeriv_numNodes_pos d1
      have hp2 := planarDeriv_numNodes_pos d2
      have hsum : P1.circuit.numNodes + P2.circuit.numNodes = 2 := hreal.1
      have hn1 : P1.circuit.numNodes = 1 := by omega
      have hn2 : P2.circuit.numNodes = 1 := by omega
      have ⟨_, h1_out⟩ := planarDeriv_one_node d1 hn1
      have ⟨h2_in, _⟩ := planarDeriv_one_node d2 hn2
      have h1_map := congrArg (List.map PortRef.label) h1
      have h2_map := congrArg (List.map PortRef.label) h2
      rw [h1_out, List.map_append, List.map_cons, List.map_nil] at h1_map
      rw [h2_in, List.map_cons] at h2_map
      rcases cut_two_comp_cases hn1 hn2 hreal with ⟨_, ho1, hi2, _⟩ | ⟨_, ho1, hi2, _⟩
      · rw [ho1] at h1_map; rw [hi2] at h2_map
        have ha : a.label = 3 := last_of_append_singleton (xs := [1, 2]) h1_map.symm
        have hb : b.label = 4 := (List.cons.inj h2_map.symm).1
        omega
      · rw [ho1] at h1_map; rw [hi2] at h2_map
        have ha : a.label = 6 := last_of_append_singleton (xs := []) h1_map.symm
        have hb : b.label = 0 := (List.cons.inj h2_map.symm).1
        omega
  | @cutRL P1 P2 d1 d2 a Δ1R Γ2L b h1 h2 hlab =>
      have hp1 := planarDeriv_numNodes_pos d1
      have hp2 := planarDeriv_numNodes_pos d2
      have hsum : P1.circuit.numNodes + P2.circuit.numNodes = 2 := hreal.1
      have hn1 : P1.circuit.numNodes = 1 := by omega
      have hn2 : P2.circuit.numNodes = 1 := by omega
      have ⟨_, h1_out⟩ := planarDeriv_one_node d1 hn1
      have ⟨h2_in, _⟩ := planarDeriv_one_node d2 hn2
      have h1_map := congrArg (List.map PortRef.label) h1
      have h2_map := congrArg (List.map PortRef.label) h2
      rw [h1_out, List.map_cons] at h1_map
      rw [h2_in, List.map_append, List.map_cons, List.map_nil] at h2_map
      rcases cut_two_comp_cases hn1 hn2 hreal with ⟨_, ho1, hi2, _⟩ | ⟨_, ho1, hi2, _⟩
      · rw [ho1] at h1_map; rw [hi2] at h2_map
        have ha : a.label = 1 := (List.cons.inj h1_map.symm).1
        have hb : b.label = 5 := last_of_append_singleton (xs := [4, 2]) h2_map.symm
        omega
      · rw [ho1] at h1_map; rw [hi2] at h2_map
        have ha : a.label = 6 := (List.cons.inj h1_map.symm).1
        have hb : b.label = 0 := last_of_append_singleton (xs := []) h2_map.symm
        omega
  | @cutTop P1 P2 d1 d2 a Γ2L Γ2R b h1 h2 hlab =>
      have hp1 := planarDeriv_numNodes_pos d1
      have hp2 := planarDeriv_numNodes_pos d2
      have hsum : P1.circuit.numNodes + P2.circuit.numNodes = 2 := hreal.1
      have hn1 : P1.circuit.numNodes = 1 := by omega
      have hn2 : P2.circuit.numNodes = 1 := by omega
      have ⟨_, h1_out⟩ := planarDeriv_one_node d1 hn1
      have ⟨h2_in, _⟩ := planarDeriv_one_node d2 hn2
      have h1_map := congrArg (List.map PortRef.label) h1
      have h2_map := congrArg (List.map PortRef.label) h2
      rw [h1_out, List.map_cons, List.map_nil] at h1_map
      rw [h2_in, List.map_append, List.map_cons] at h2_map
      rcases cut_two_comp_cases hn1 hn2 hreal with ⟨_, ho1, hi2, _⟩ | ⟨_, ho1, hi2, _⟩
      · rw [ho1] at h1_map
        have hlen := congrArg List.length h1_map
        simp only [List.length_cons, List.length_nil] at hlen; omega
      · rw [ho1] at h1_map; rw [hi2] at h2_map
        have ha : a.label = 6 := (List.cons.inj h1_map.symm).1
        have hmem : b.label ∈ ([0] : List Nat) := by
          rw [h2_map]; exact List.mem_append_right _ List.mem_cons_self
        rcases List.mem_cons.mp hmem with hb | hnil
        · omega
        · cases hnil
  | @cutBot P1 P2 d1 d2 Δ1L Δ1R a b h1 h2 hlab =>
      have hp1 := planarDeriv_numNodes_pos d1
      have hp2 := planarDeriv_numNodes_pos d2
      have hsum : P1.circuit.numNodes + P2.circuit.numNodes = 2 := hreal.1
      have hn1 : P1.circuit.numNodes = 1 := by omega
      have hn2 : P2.circuit.numNodes = 1 := by omega
      have ⟨_, h1_out⟩ := planarDeriv_one_node d1 hn1
      have ⟨h2_in, _⟩ := planarDeriv_one_node d2 hn2
      have h1_map := congrArg (List.map PortRef.label) h1
      have h2_map := congrArg (List.map PortRef.label) h2
      rw [h1_out, List.map_append, List.map_cons] at h1_map
      rw [h2_in, List.map_cons, List.map_nil] at h2_map
      rcases cut_two_comp_cases hn1 hn2 hreal with ⟨_, ho1, hi2, _⟩ | ⟨_, ho1, hi2, _⟩
      · rw [hi2] at h2_map
        have hlen := congrArg List.length h2_map
        simp only [List.length_cons, List.length_nil] at hlen; omega
      · rw [ho1] at h1_map; rw [hi2] at h2_map
        have hb : b.label = 0 := (List.cons.inj h2_map.symm).1
        have hmem : a.label ∈ ([6] : List Nat) := by
          rw [h1_map]; exact List.mem_append_right _ List.mem_cons_self
        rcases List.mem_cons.mp hmem with ha | hnil
        · omega
        · cases hnil

-- ============================================================================
-- Final Solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_426528.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact switchingEmpire_properties
  · exact empireWitness_strict_separation
  · intro P ⟨d⟩; exact ⟨planarToNonPlanar d⟩
  · intro P ⟨d⟩; exact (nonPlanarDeriv_sound d).1
  · refine ⟨(nonPlanarDeriv_sound planarCounterex_deriv).1,
            planarCounterex_realizes,
            ⟨planarCounterex_deriv⟩,
            no_planarDeriv_realizes⟩
