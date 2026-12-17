import OMAStatements.S_mo_351067

namespace OMA.P_mo_351067

open OMA.S_mo_351067

/-! ### 1. General Reidemeister sequence crossing and writhe bounds -/

private theorem rseq_bounds (ms : List RMove) (d1 d2 : DiagState) (h : RSeq ms d1 d2) :
    Int.natAbs (d2.writhe - d1.writhe) ≤ countR1 ms ∧
    Int.natAbs ((d2.crossings : Int) - d1.crossings) ≤ countR1 ms + 2 * countR2 ms ∧
    (countR1 ms = 0 →
      d1.writhe = d2.writhe ∧
      Int.natAbs ((d2.crossings : Int) - d1.crossings) ≤ 2 * countR2 ms) := by
  induction h with
  | nil d =>
    simp [countR1, countR2]
  | @cons m ms d1 d2 d3 hstep _ ih =>
    rcases ih with ⟨hw, hc, hreg⟩
    cases hstep with
    | r1PosAdd d =>
      simp only [countR1, countR2, DiagState.writhe, DiagState.crossings] at hw hc ⊢
      omega
    | r1PosDel d =>
      simp only [countR1, countR2, DiagState.writhe, DiagState.crossings] at hw hc ⊢
      omega
    | r1NegAdd d =>
      simp only [countR1, countR2, DiagState.writhe, DiagState.crossings] at hw hc ⊢
      omega
    | r1NegDel d =>
      simp only [countR1, countR2, DiagState.writhe, DiagState.crossings] at hw hc ⊢
      omega
    | r2Add d =>
      simp only [countR1, countR2, DiagState.writhe, DiagState.crossings] at hw hc hreg ⊢
      refine ⟨by omega, by omega, fun h0 => ?_⟩
      rcases hreg h0 with ⟨hweq, hcreg⟩
      exact ⟨by omega, by omega⟩
    | r2Del d =>
      simp only [countR1, countR2, DiagState.writhe, DiagState.crossings] at hw hc hreg ⊢
      refine ⟨by omega, by omega, fun h0 => ?_⟩
      rcases hreg h0 with ⟨hweq, hcreg⟩
      exact ⟨by omega, by omega⟩
    | r3 d =>
      simp only [countR1, countR2] at hw hc hreg ⊢
      exact ⟨hw, hc, hreg⟩

/-! ### 2. Unconditional `Ω₂` lower bound for 2-component links -/

private theorem linkseq_bounds (ms : List LinkMove) (L1 L2 : LinkState) (h : LinkSeq ms L1 L2) :
    L1.twiceLk = L2.twiceLk ∧
    L1.mixed % 2 = L2.mixed % 2 ∧
    Int.natAbs ((L2.mixed : Int) - L1.mixed) ≤ 2 * countLinkR2 ms := by
  induction h with
  | nil L =>
    simp [countLinkR2]
  | @cons m ms L1 L2 L3 hstep _ ih =>
    rcases ih with ⟨hlk, hpar, hmix⟩
    cases hstep with
    | r1SelfPosAdd L =>
      simp only [countLinkR2, LinkState.twiceLk, LinkState.mixed] at hlk hpar hmix ⊢
      exact ⟨hlk, hpar, hmix⟩
    | r1SelfPosDel L =>
      simp only [countLinkR2, LinkState.twiceLk, LinkState.mixed] at hlk hpar hmix ⊢
      exact ⟨hlk, hpar, hmix⟩
    | r1SelfNegAdd L =>
      simp only [countLinkR2, LinkState.twiceLk, LinkState.mixed] at hlk hpar hmix ⊢
      exact ⟨hlk, hpar, hmix⟩
    | r1SelfNegDel L =>
      simp only [countLinkR2, LinkState.twiceLk, LinkState.mixed] at hlk hpar hmix ⊢
      exact ⟨hlk, hpar, hmix⟩
    | r2SelfAdd L =>
      simp only [countLinkR2, LinkState.twiceLk, LinkState.mixed] at hlk hpar hmix ⊢
      exact ⟨hlk, hpar, by omega⟩
    | r2SelfDel L =>
      simp only [countLinkR2, LinkState.twiceLk, LinkState.mixed] at hlk hpar hmix ⊢
      exact ⟨hlk, hpar, by omega⟩
    | r2MixedAdd L =>
      simp only [countLinkR2, LinkState.twiceLk, LinkState.mixed] at hlk hpar hmix ⊢
      exact ⟨by omega, by omega, by omega⟩
    | r2MixedDel L =>
      simp only [countLinkR2, LinkState.twiceLk, LinkState.mixed] at hlk hpar hmix ⊢
      exact ⟨by omega, by omega, by omega⟩
    | r3 L =>
      simp only [countLinkR2] at hlk hpar hmix ⊢
      exact ⟨hlk, hpar, hmix⟩

/-! ### 3. Linear upper bound and optimality for `Ω₂` moves on braid words -/

private theorem r2Step_symm {w1 w2 : BraidWord} (h : R2Step w1 w2) : R2Step w2 w1 := by
  cases h with
  | add u v i b => exact R2Step.del u v i b
  | del u v i b => exact R2Step.add u v i b

private theorem r2Step_cons_left (a : BraidLetter) {w1 w2 : BraidWord} (h : R2Step w1 w2) :
    R2Step (a :: w1) (a :: w2) := by
  cases h with
  | add u v i b => exact R2Step.add (a :: u) v i b
  | del u v i b => exact R2Step.del (a :: u) v i b

private theorem r2Path_trans {k1 k2 : Nat} {w1 w2 w3 : BraidWord}
    (p1 : R2Path k1 w1 w2) (p2 : R2Path k2 w2 w3) : R2Path (k1 + k2) w1 w3 := by
  induction p1 with
  | nil _ =>
    rw [Nat.zero_add]
    exact p2
  | @cons k w1 w2 w3 hstep _ ih =>
    rw [Nat.succ_add]
    exact R2Path.cons hstep (ih p2)

private theorem r2Path_symm {k : Nat} {w1 w2 : BraidWord} (p : R2Path k w1 w2) :
    R2Path k w2 w1 := by
  induction p with
  | nil w => exact R2Path.nil w
  | @cons k w1 w2 w3 hstep _ ih =>
    exact r2Path_trans ih (R2Path.cons (r2Step_symm hstep) (R2Path.nil w1))

private theorem r2Path_cons_left (a : BraidLetter) {k : Nat} {w1 w2 : BraidWord}
    (p : R2Path k w1 w2) : R2Path k (a :: w1) (a :: w2) := by
  induction p with
  | nil w => exact R2Path.nil (a :: w)
  | cons hstep _ ih => exact R2Path.cons (r2Step_cons_left a hstep) ih

private theorem to_freeRed (w : BraidWord) :
    ∃ k : Nat, R2Path k w (freeRed w) ∧ 2 * k + (freeRed w).length = w.length := by
  induction w with
  | nil =>
    exact ⟨0, R2Path.nil [], rfl⟩
  | cons a w ih =>
    rcases a with ⟨i, b⟩
    rcases ih with ⟨k, hp, hlen⟩
    have hp' : R2Path k ((i, b) :: w) ((i, b) :: freeRed w) := r2Path_cons_left (i, b) hp
    unfold freeRed
    cases hr : freeRed w with
    | nil =>
      rw [hr] at hp' hlen
      refine ⟨k, hp', ?_⟩
      simp at hlen ⊢
      omega
    | cons head rest =>
      rcases head with ⟨j, c⟩
      rw [hr] at hp' hlen
      rcases (inferInstance : Decidable (i = j ∧ b = !c)) with hinv | hinv
      · refine ⟨k, ?_, ?_⟩
        · simp [hinv, hp']
        · simp [hinv] at hlen ⊢
          omega
      · rcases hinv with ⟨rfl, rfl⟩
        have hstep : R2Step ((i, !c) :: (i, c) :: rest) rest := by
          have h := R2Step.del [] rest i (!c)
          simpa [Bool.not_not] using h
        have hp2 : R2Path (k + 1) ((i, !c) :: w) rest :=
          r2Path_trans hp' (R2Path.cons hstep (R2Path.nil rest))
        refine ⟨k + 1, ?_, ?_⟩
        · simp [hp2]
        · simp at hlen ⊢
          omega

private def IsReduced : BraidWord → Prop
  | [] => True
  | [_] => True
  | (i, b) :: (j, c) :: rest => ¬(i = j ∧ b = !c) ∧ IsReduced ((j, c) :: rest)

private theorem isReduced_freeRed (w : BraidWord) : IsReduced (freeRed w) := by
  induction w with
  | nil =>
    unfold freeRed IsReduced
    trivial
  | cons a w ih =>
    rcases a with ⟨i, b⟩
    unfold freeRed
    cases hr : freeRed w with
    | nil =>
      unfold IsReduced
      trivial
    | cons head rest =>
      rcases head with ⟨j, c⟩
      rw [hr] at ih
      rcases (inferInstance : Decidable (i = j ∧ b = !c)) with hinv | hinv
      · simp only [hinv, ↓reduceIte]
        exact ⟨hinv, ih⟩
      · simp only [hinv, and_self, ↓reduceIte]
        cases rest with
        | nil => unfold IsReduced; trivial
        | cons _ _ => exact ih.2

private def redCons (a : BraidLetter) (r : BraidWord) : BraidWord :=
  match r with
  | (j, c) :: rest => if a.1 = j ∧ a.2 = !c then rest else a :: (j, c) :: rest
  | [] => [a]

private theorem freeRed_cons (a : BraidLetter) (w : BraidWord) :
    freeRed (a :: w) = redCons a (freeRed w) := by
  rcases a with ⟨i, b⟩
  rfl

private theorem redCons_cancel (i : Nat) (b : Bool) (r : BraidWord) (hr : IsReduced r) :
    redCons (i, b) (redCons (i, !b) r) = r := by
  cases r with
  | nil =>
    unfold redCons
    simp
  | cons head rest =>
    rcases head with ⟨j, c⟩
    unfold redCons
    dsimp only
    rcases (inferInstance : Decidable (i = j ∧ (!b) = !c)) with h1 | h1
    · rw [if_neg h1]
      simp
    · rcases h1 with ⟨rfl, hbc⟩
      have hcb : b = c := by cases b <;> cases c <;> simp_all
      subst hcb
      simp only [and_self, ↓reduceIte]
      cases rest with
      | nil => rfl
      | cons head2 rest2 =>
        rcases head2 with ⟨j2, c2⟩
        have hnot : ¬(i = j2 ∧ b = !c2) := hr.1
        simp [hnot]

private theorem freeRed_insert_inv (u v : BraidWord) (i : Nat) (b : Bool) :
    freeRed (u ++ (i, b) :: (i, !b) :: v) = freeRed (u ++ v) := by
  induction u with
  | nil =>
    simp only [List.nil_append]
    rw [freeRed_cons, freeRed_cons]
    exact redCons_cancel i b (freeRed v) (isReduced_freeRed v)
  | cons a u ih =>
    simp only [List.cons_append]
    rw [freeRed_cons, freeRed_cons, ih]

private theorem r2Step_props {w1 w2 : BraidWord} (h : R2Step w1 w2) :
    freeRed w1 = freeRed w2 ∧ Int.natAbs ((w2.length : Int) - w1.length) ≤ 2 := by
  cases h with
  | add u v i b =>
    refine ⟨(freeRed_insert_inv u v i b).symm, ?_⟩
    simp only [List.length_append, List.length_cons]
    omega
  | del u v i b =>
    refine ⟨freeRed_insert_inv u v i b, ?_⟩
    simp only [List.length_append, List.length_cons]
    omega

private theorem r2Path_props {k : Nat} {w1 w2 : BraidWord} (p : R2Path k w1 w2) :
    freeRed w1 = freeRed w2 ∧ Int.natAbs ((w2.length : Int) - w1.length) ≤ 2 * k := by
  induction p with
  | nil w =>
    simp
  | @cons k w1 w2 w3 hstep _ ih =>
    rcases r2Step_props hstep with ⟨hf1, hl1⟩
    rcases ih with ⟨hf2, hl2⟩
    exact ⟨hf1.trans hf2, by omega⟩

private theorem r2_braid_bounds (w1 w2 : BraidWord) :
    (freeRed w1 = freeRed w2 →
      ∃ k : Nat, R2Path k w1 w2 ∧
        2 * k + 2 * (freeRed w1).length = w1.length + w2.length) ∧
    (∀ k : Nat, R2Path k w1 w2 →
      freeRed w1 = freeRed w2 ∧
      Int.natAbs ((w2.length : Int) - w1.length) ≤ 2 * k) := by
  refine ⟨fun heq => ?_, fun k p => r2Path_props p⟩
  rcases to_freeRed w1 with ⟨k1, p1, hlen1⟩
  rcases to_freeRed w2 with ⟨k2, p2, hlen2⟩
  rw [← heq] at p2 hlen2
  refine ⟨k1 + k2, r2Path_trans p1 (r2Path_symm p2), ?_⟩
  omega

/-! ### 4. Zero-`Ω₂` invariance under `Ω₃` moves -/

private theorem braidWrithe_append (u v : BraidWord) :
    braidWrithe (u ++ v) = braidWrithe u + braidWrithe v := by
  induction u with
  | nil =>
    simp [braidWrithe]
  | cons a u ih =>
    rcases a with ⟨i, b⟩
    cases b <;> simp [braidWrithe, ih] <;> omega

private theorem r3Step_invariants {w1 w2 : BraidWord} (h : R3Step w1 w2) :
    w1.length = w2.length ∧
    braidWrithe w1 = braidWrithe w2 ∧
    (IsPositive w1 ↔ IsPositive w2) := by
  cases h with
  | braid u v i b =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
    · rw [braidWrithe_append, braidWrithe_append]
      cases b <;> simp [braidWrithe]
    · unfold IsPositive
      constructor
      · intro hp l hl
        simp only [List.mem_append, List.mem_cons] at hl
        rcases hl with hu | rfl | rfl | rfl | hv
        · exact hp l (by simp [hu])
        · exact hp (i, b) (by simp)
        · exact hp (i, b) (by simp)
        · exact hp (i, b) (by simp)
        · exact hp l (by simp [hv])
      · intro hp l hl
        simp only [List.mem_append, List.mem_cons] at hl
        rcases hl with hu | rfl | rfl | rfl | hv
        · exact hp l (by simp [hu])
        · exact hp (i, b) (by simp)
        · exact hp (i, b) (by simp)
        · exact hp (i, b) (by simp)
        · exact hp l (by simp [hv])
  | comm u v i j bi bj _ =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
    · rw [braidWrithe_append, braidWrithe_append]
      cases bi <;> cases bj <;> simp [braidWrithe]
    · unfold IsPositive
      constructor
      · intro hp l hl
        simp only [List.mem_append, List.mem_cons] at hl
        rcases hl with hu | rfl | rfl | hv
        · exact hp l (by simp [hu])
        · exact hp (j, bj) (by simp)
        · exact hp (i, bi) (by simp)
        · exact hp l (by simp [hv])
      · intro hp l hl
        simp only [List.mem_append, List.mem_cons] at hl
        rcases hl with hu | rfl | rfl | hv
        · exact hp l (by simp [hu])
        · exact hp (i, bi) (by simp)
        · exact hp (j, bj) (by simp)
        · exact hp l (by simp [hv])

private theorem r3Path_invariants (w1 w2 : BraidWord) (p : R3Path w1 w2) :
    w1.length = w2.length ∧
    braidWrithe w1 = braidWrithe w2 ∧
    (IsPositive w1 ↔ IsPositive w2) := by
  induction p with
  | nil w =>
    exact ⟨rfl, rfl, Iff.rfl⟩
  | cons hstep _ ih =>
    rcases r3Step_invariants hstep with ⟨hl1, hw1, hp1⟩
    rcases ih with ⟨hl2, hw2, hp2⟩
    exact ⟨hl1.trans hl2, hw1.trans hw2, hp1.trans hp2⟩

end OMA.P_mo_351067

theorem OMA.solution : type_of% @OMA.S_mo_351067.main :=
  ⟨OMA.P_mo_351067.rseq_bounds,
   OMA.P_mo_351067.linkseq_bounds,
   OMA.P_mo_351067.r2_braid_bounds,
   OMA.P_mo_351067.r3Path_invariants⟩
