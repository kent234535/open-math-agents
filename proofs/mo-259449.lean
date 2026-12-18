import OMAStatements.S_mo_259449

open OMA.S_mo_259449

/-!
# Proof of mo-259449: Paris-Wilkie Translation and Bounded Hilbert Provability

Purely constructive, axiom-free proof of all parts of `OMA.S_mo_259449.main`:
1. Exact semantic preservation `evalProp R (pwTrans env φ) = evalBForm R env φ`.
2. Soundness of the Hilbert propositional proof system and reflection for
   Paris-Wilkie translations.
3. Simultaneous structural completeness of Hilbert proofs for atom-free formulas
   with explicit linear size bound `≤ 16 * propSize φ`, yielding the exact equivalence
   between truth and bounded Hilbert provability for `R`-free bounded formulas.
4. Oracle separation: explicit linear-size proofs (`≤ 8 * n + 1`) for
   `∀ x < n, R(x) → R(x)` and unprovability of `∀ x < n, R(x)` for `n ≥ 1`.
-/

private lemma boolAll_congr {n : Nat} {f g : Nat → Bool}
    (h : ∀ i, f i = g i) : boolAll n f = boolAll n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boolAll, ih, h n]

private lemma boolAny_congr {n : Nat} {f g : Nat → Bool}
    (h : ∀ i, f i = g i) : boolAny n f = boolAny n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [boolAny, ih, h n]

private lemma evalProp_bigAnd {k : Nat} (R : (Fin k → Nat) → Bool)
    (n : Nat) (f : Nat → PropForm k) :
    evalProp R (bigAnd n f) = boolAll n (fun i => evalProp R (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bigAnd, evalProp, boolAll, ih]

private lemma evalProp_bigOr {k : Nat} (R : (Fin k → Nat) → Bool)
    (n : Nat) (f : Nat → PropForm k) :
    evalProp R (bigOr n f) = boolAny n (fun i => evalProp R (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bigOr, evalProp, boolAny, ih]

private lemma part1_pw_semantic (k : Nat) (R : (Fin k → Nat) → Bool)
    (env : Nat → Nat) (φ : BForm k) :
    evalProp R (pwTrans env φ) = evalBForm R env φ := by
  induction φ generalizing env with
  | eq s t =>
    simp only [pwTrans, evalBForm]
    split <;> rename_i h
    · simp [evalProp, h]
    · simp [evalProp, h]
  | lt s t =>
    simp only [pwTrans, evalBForm]
    split <;> rename_i h
    · simp [evalProp, h]
    · simp [evalProp, h]
  | rel args =>
    rfl
  | and φ ψ ih1 ih2 =>
    simp only [pwTrans, evalBForm, evalProp, ih1, ih2]
  | or φ ψ ih1 ih2 =>
    simp only [pwTrans, evalBForm, evalProp, ih1, ih2]
  | imp φ ψ ih1 ih2 =>
    simp only [pwTrans, evalBForm, evalProp, ih1, ih2]
  | ball x b body ih =>
    simp only [pwTrans, evalBForm, evalProp_bigAnd]
    exact boolAll_congr (fun i => ih (updateEnv env x i))
  | bex x b body ih =>
    simp only [pwTrans, evalBForm, evalProp_bigOr]
    exact boolAny_congr (fun i => ih (updateEnv env x i))

private lemma hilbert_sound {k : Nat} {φ : PropForm k}
    (π : HilbertProof φ) (R : (Fin k → Nat) → Bool) :
    evalProp R φ = true := by
  induction π with
  | axK A B =>
    simp only [evalProp]
    cases evalProp R A <;> cases evalProp R B <;> rfl
  | axS A B C =>
    simp only [evalProp]
    cases evalProp R A <;> cases evalProp R B <;> cases evalProp R C <;> rfl
  | axTop =>
    rfl
  | axBot A =>
    simp only [evalProp]
    cases evalProp R A <;> rfl
  | axAndI A B =>
    simp only [evalProp]
    cases evalProp R A <;> cases evalProp R B <;> rfl
  | axAndEL A B =>
    simp only [evalProp]
    cases evalProp R A <;> cases evalProp R B <;> rfl
  | axAndER A B =>
    simp only [evalProp]
    cases evalProp R A <;> cases evalProp R B <;> rfl
  | axOrIL A B =>
    simp only [evalProp]
    cases evalProp R A <;> cases evalProp R B <;> rfl
  | axOrIR A B =>
    simp only [evalProp]
    cases evalProp R A <;> cases evalProp R B <;> rfl
  | axOrE A B C =>
    simp only [evalProp]
    cases evalProp R A <;> cases evalProp R B <;> cases evalProp R C <;> rfl
  | axDNE A =>
    simp only [evalProp]
    cases evalProp R A <;> rfl
  | mp _ _ ih1 ih2 =>
    simp only [evalProp, ih2] at ih1
    exact ih1

private lemma part2_hilbert_sound (k : Nat) (φ : PropForm k)
    (h : ∃ B : Nat, ProvableIn B φ) (R : (Fin k → Nat) → Bool) :
    evalProp R φ = true := by
  rcases h with ⟨_, π, _⟩
  exact hilbert_sound π R

private lemma part2_pw_reflect (k : Nat) (env : Nat → Nat) (φ : BForm k)
    (h : ∃ B : Nat, ProvableIn B (pwTrans env φ)) (R : (Fin k → Nat) → Bool) :
    evalBForm R env φ = true := by
  rw [← part1_pw_semantic k R env φ]
  exact part2_hilbert_sound k (pwTrans env φ) h R

private def IsAtomFree {k : Nat} : PropForm k → Prop
  | .top => True
  | .bot => True
  | .atom _ => False
  | .and φ ψ => IsAtomFree φ ∧ IsAtomFree ψ
  | .or φ ψ => IsAtomFree φ ∧ IsAtomFree ψ
  | .imp φ ψ => IsAtomFree φ ∧ IsAtomFree ψ

private lemma isAtomFree_bigAnd {k : Nat} (n : Nat) (f : Nat → PropForm k)
    (h : ∀ i, IsAtomFree (f i)) : IsAtomFree (bigAnd n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, h n⟩

private lemma isAtomFree_bigOr {k : Nat} (n : Nat) (f : Nat → PropForm k)
    (h : ∀ i, IsAtomFree (f i)) : IsAtomFree (bigOr n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, h n⟩

private lemma isAtomFree_pwTrans {k : Nat} (env : Nat → Nat) (φ : BForm k)
    (h : IsRFree φ) : IsAtomFree (pwTrans env φ) := by
  induction φ generalizing env with
  | eq s t =>
    simp only [pwTrans]
    split <;> trivial
  | lt s t =>
    simp only [pwTrans]
    split <;> trivial
  | rel _ =>
    exact False.elim h
  | and φ ψ ih1 ih2 =>
    exact ⟨ih1 env h.1, ih2 env h.2⟩
  | or φ ψ ih1 ih2 =>
    exact ⟨ih1 env h.1, ih2 env h.2⟩
  | imp φ ψ ih1 ih2 =>
    exact ⟨ih1 env h.1, ih2 env h.2⟩
  | ball x b body ih =>
    exact isAtomFree_bigAnd (evalTerm env b) _ (fun i => ih (updateEnv env x i) h)
  | bex x b body ih =>
    exact isAtomFree_bigOr (evalTerm env b) _ (fun i => ih (updateEnv env x i) h)

private def idProof {k : Nat} (A : PropForm k) : HilbertProof (.imp A A) :=
  .mp (.mp (.axS A (.imp A A) A) (.axK A (.imp A A))) (.axK A A)

private lemma proofSize_idProof {k : Nat} (A : PropForm k) :
    proofSize (idProof A) = 5 := rfl

private def compProof {k : Nat} {A B C : PropForm k}
    (π1 : HilbertProof (.imp A B)) (π2 : HilbertProof (.imp B C)) :
    HilbertProof (.imp A C) :=
  .mp (.mp (.axS A B C) (.mp (.axK (.imp B C) A) π2)) π1

private lemma proofSize_compProof {k : Nat} {A B C : PropForm k}
    (π1 : HilbertProof (.imp A B)) (π2 : HilbertProof (.imp B C)) :
    proofSize (compProof π1 π2) = proofSize π1 + proofSize π2 + 5 := by
  simp only [compProof, proofSize]
  omega

private def refuteImpProof {k : Nat} {A B : PropForm k}
    (πA : HilbertProof A) (πB : HilbertProof (.imp B .bot)) :
    HilbertProof (.imp (.imp A B) .bot) :=
  let evalAtA : HilbertProof (.imp (.imp A B) B) :=
    .mp (.mp (.axS (.imp A B) A B) (idProof (.imp A B))) (.mp (.axK A (.imp A B)) πA)
  compProof evalAtA πB

private lemma proofSize_refuteImpProof {k : Nat} {A B : PropForm k}
    (πA : HilbertProof A) (πB : HilbertProof (.imp B .bot)) :
    proofSize (refuteImpProof πA πB) = proofSize πA + proofSize πB + 15 := by
  simp only [refuteImpProof, proofSize_compProof, proofSize, proofSize_idProof]
  omega

private lemma propSize_pos {k : Nat} (φ : PropForm k) : 1 ≤ propSize φ := by
  cases φ <;> simp only [propSize] <;> omega

private lemma atomFree_complete {k : Nat} (R : (Fin k → Nat) → Bool) (φ : PropForm k)
    (haf : IsAtomFree φ) :
    (evalProp R φ = true → ∃ π : HilbertProof φ, proofSize π ≤ 16 * propSize φ - 15) ∧
    (evalProp R φ = false → ∃ π : HilbertProof (.imp φ .bot), proofSize π ≤ 16 * propSize φ - 15) := by
  induction φ with
  | top =>
    refine ⟨fun _ => ⟨.axTop, by simp [proofSize, propSize]⟩, fun h => by simp [evalProp] at h⟩
  | bot =>
    refine ⟨fun h => by simp [evalProp] at h,
      fun _ => ⟨.axBot .bot, by simp [proofSize, propSize]⟩⟩
  | atom _ =>
    exact False.elim haf
  | and A B ihA ihB =>
    have hA := ihA haf.1
    have hB := ihB haf.2
    have hsA := propSize_pos A
    have hsB := propSize_pos B
    constructor
    · intro h
      simp only [evalProp, Bool.and_eq_true] at h
      rcases hA.1 h.1 with ⟨πA, hπA⟩
      rcases hB.1 h.2 with ⟨πB, hπB⟩
      refine ⟨.mp (.mp (.axAndI A B) πA) πB, ?_⟩
      simp only [proofSize, propSize]
      omega
    · intro h
      simp only [evalProp, Bool.and_eq_false_iff] at h
      rcases h with hAf | hBf
      · rcases hA.2 hAf with ⟨πA, hπA⟩
        refine ⟨compProof (.axAndEL A B) πA, ?_⟩
        rw [proofSize_compProof]
        simp only [proofSize, propSize]
        omega
      · rcases hB.2 hBf with ⟨πB, hπB⟩
        refine ⟨compProof (.axAndER A B) πB, ?_⟩
        rw [proofSize_compProof]
        simp only [proofSize, propSize]
        omega
  | or A B ihA ihB =>
    have hA := ihA haf.1
    have hB := ihB haf.2
    have hsA := propSize_pos A
    have hsB := propSize_pos B
    constructor
    · intro h
      simp only [evalProp, Bool.or_eq_true] at h
      rcases h with hAt | hBt
      · rcases hA.1 hAt with ⟨πA, hπA⟩
        refine ⟨.mp (.axOrIL A B) πA, ?_⟩
        simp only [proofSize, propSize]
        omega
      · rcases hB.1 hBt with ⟨πB, hπB⟩
        refine ⟨.mp (.axOrIR A B) πB, ?_⟩
        simp only [proofSize, propSize]
        omega
    · intro h
      simp only [evalProp, Bool.or_eq_false_iff] at h
      rcases hA.2 h.1 with ⟨πA, hπA⟩
      rcases hB.2 h.2 with ⟨πB, hπB⟩
      refine ⟨.mp (.mp (.axOrE A B .bot) πA) πB, ?_⟩
      simp only [proofSize, propSize]
      omega
  | imp A B ihA ihB =>
    have hA := ihA haf.1
    have hB := ihB haf.2
    have hsA := propSize_pos A
    have hsB := propSize_pos B
    constructor
    · intro h
      simp only [evalProp, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h with hAf | hBt
      · rcases hA.2 hAf with ⟨πA, hπA⟩
        refine ⟨compProof πA (.axBot B), ?_⟩
        rw [proofSize_compProof]
        simp only [proofSize, propSize]
        omega
      · rcases hB.1 hBt with ⟨πB, hπB⟩
        refine ⟨.mp (.axK B A) πB, ?_⟩
        simp only [proofSize, propSize]
        omega
    · intro h
      simp only [evalProp, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      rcases hA.1 h.1 with ⟨πA, hπA⟩
      rcases hB.2 h.2 with ⟨πB, hπB⟩
      refine ⟨refuteImpProof πA πB, ?_⟩
      rw [proofSize_refuteImpProof]
      simp only [propSize]
      omega

private lemma part3_rfree_equiv (k : Nat) (R : (Fin k → Nat) → Bool)
    (env : Nat → Nat) (φ : BForm k) (hrf : IsRFree φ) :
    evalBForm R env φ = true ↔
      ProvableIn (16 * propSize (pwTrans env φ) + 1) (pwTrans env φ) := by
  constructor
  · intro htrue
    have heval : evalProp R (pwTrans env φ) = true := by
      rw [part1_pw_semantic k R env φ]
      exact htrue
    have haf : IsAtomFree (pwTrans env φ) := isAtomFree_pwTrans env φ hrf
    rcases (atomFree_complete R (pwTrans env φ) haf).1 heval with ⟨π, hπ⟩
    exact ⟨π, by omega⟩
  · intro hprov
    exact part2_pw_reflect k env φ ⟨16 * propSize (pwTrans env φ) + 1, hprov⟩ R

private def bigAndIdProof (n : Nat) :
    HilbertProof (bigAnd n (fun i =>
      PropForm.imp (PropForm.atom (k := 1) (fun _ => i))
        (PropForm.atom (k := 1) (fun _ => i)))) :=
  match n with
  | 0 => .axTop
  | m + 1 =>
    .mp (.mp (.axAndI _ _) (bigAndIdProof m))
      (idProof (PropForm.atom (k := 1) (fun _ => m)))

private lemma proofSize_bigAndIdProof (n : Nat) :
    proofSize (bigAndIdProof n) = 8 * n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [bigAndIdProof, proofSize, proofSize_idProof, ih]
    omega

private lemma boolAll_false_of_pos {n : Nat} (hn : 1 ≤ n) :
    boolAll n (fun _ => false) = false := by
  cases n with
  | zero => omega
  | succ m => simp [boolAll]

private lemma part4_oracle_separation (env : Nat → Nat) :
    let φTaut : BForm 1 :=
      .ball 0 (.var 1) (.imp (.rel (fun _ => .var 0)) (.rel (fun _ => .var 0)))
    let φNon : BForm 1 :=
      .ball 0 (.var 1) (.rel (fun _ => .var 0))
    ProvableIn (8 * env 1 + 1) (pwTrans env φTaut) ∧
    (1 ≤ env 1 → ¬ ∃ B : Nat, ProvableIn B (pwTrans env φNon)) := by
  dsimp only
  constructor
  · have heq : pwTrans env
        (.ball 0 (.var 1) (.imp (.rel (fun _ => .var 0)) (.rel (fun _ => .var 0)))) =
        bigAnd (env 1) (fun i =>
          PropForm.imp (PropForm.atom (k := 1) (fun _ => i))
            (PropForm.atom (k := 1) (fun _ => i))) := rfl
    rw [heq]
    exact ⟨bigAndIdProof (env 1), by rw [proofSize_bigAndIdProof]; exact Nat.le_refl _⟩
  · intro hn hprov
    have htrue := part2_pw_reflect 1 env (.ball 0 (.var 1) (.rel (fun _ => .var 0))) hprov
      (fun _ => false)
    have hfalse : evalBForm (k := 1) (fun _ => false) env (.ball 0 (.var 1) (.rel (fun _ => .var 0))) =
        false := by
      simp only [evalBForm, evalTerm]
      exact boolAll_false_of_pos hn
    rw [hfalse] at htrue
    cases htrue

theorem OMA.solution : type_of% @OMA.S_mo_259449.main :=
  ⟨part1_pw_semantic, part2_hilbert_sound, part2_pw_reflect,
    part3_rfree_equiv, part4_oracle_separation⟩
