import OMAStatements.S_mo_245559

open OMA.S_mo_245559

namespace OMA.P_mo_245559

/-! ## Section 1: Basic `altSign`, `finSum`, and Local-System Linearity Lemmas -/

private lemma altSign_zero {M : Type} [AddCommGroup M] (i : Nat) :
    altSign i (0 : M) = 0 := by
  unfold altSign
  split
  · rfl
  · exact neg_zero

private lemma altSign_add {M : Type} [AddCommGroup M] (i : Nat) (x y : M) :
    altSign i (x + y) = altSign i x + altSign i y := by
  unfold altSign
  split
  · rfl
  · exact neg_add x y

private lemma altSign_neg {M : Type} [AddCommGroup M] (i : Nat) (x : M) :
    altSign i (-x) = -altSign i x := by
  unfold altSign
  split
  · rfl
  · rfl

private lemma altSign_sub {M : Type} [AddCommGroup M] (i : Nat) (x y : M) :
    altSign i (x - y) = altSign i x - altSign i y := by
  rw [sub_eq_add_neg, altSign_add, altSign_neg, ← sub_eq_add_neg]

private lemma altSign_succ {M : Type} [AddCommGroup M] (i : Nat) (x : M) :
    altSign (i + 1) x = -altSign i x := by
  unfold altSign
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, neg_neg]

private lemma altSign_invol {M : Type} [AddCommGroup M] (i : Nat) (x : M) :
    altSign i (altSign i x) = x := by
  unfold altSign
  split
  · rfl
  · exact neg_neg x

private lemma finSum_congr {M : Type} [AddCommGroup M] {n : Nat} {f g : Fin n → M}
    (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih (fun i => h i.castSucc), h (Fin.last n)]

private lemma finSum_zero {M : Type} [AddCommGroup M] {n : Nat} {f : Fin n → M}
    (h : ∀ i, f i = 0) : finSum f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih (fun i => h i.castSucc), h (Fin.last n), add_zero]

private lemma finSum_add {M : Type} [AddCommGroup M] {n : Nat} (f g : Fin n → M) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc, add_assoc, add_left_comm (f (Fin.last n))]

private lemma finSum_neg {M : Type} [AddCommGroup M] {n : Nat} (f : Fin n → M) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => exact neg_zero.symm
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.castSucc), neg_add]

private lemma finSum_sub {M : Type} [AddCommGroup M] {n : Nat} (f g : Fin n → M) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => exact (sub_zero 0).symm
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
      add_assoc, add_assoc, add_left_comm (f (Fin.last n))]

private lemma finSum_altSign {M : Type} [AddCommGroup M] {n : Nat} (k : Nat) (f : Fin n → M) :
    altSign k (finSum f) = finSum (fun i => altSign k (f i)) := by
  induction n with
  | zero => exact altSign_zero k
  | succ n ih =>
    simp only [finSum, altSign_add, ih (fun i => f i.castSucc)]

private lemma finSum_succ_first {M : Type} [AddCommGroup M] {n : Nat} (f : Fin (n + 1) → M) :
    finSum f = f 0 + finSum (fun i : Fin n => f i.succ) := by
  induction n with
  | zero =>
    change (0 + f 0) = f 0 + 0
    rw [zero_add, add_zero]
  | succ n ih =>
    have h1 : finSum f = finSum (fun i : Fin (n + 1) => f i.castSucc) + f (Fin.last (n + 1)) := rfl
    rw [h1, ih (fun i => f i.castSucc), add_assoc]
    rfl

private lemma transport_zero {B : DeltaSet} (L : LocalSystem B) (e : B.simplex 1) :
    L.transport e (@OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0) =
      @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0 := by
  let := L.instGroup
  have h := L.transport_add e 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun z => z - L.transport e 0) h
  simp only [add_sub_cancel_right, sub_self] at h2
  exact h2.symm

private lemma transport_neg {B : DeltaSet} (L : LocalSystem B) (e : B.simplex 1) (x : L.Fiber) :
    L.transport e (@Neg.neg _ L.instGroup.toNeg x) =
      @Neg.neg _ L.instGroup.toNeg (L.transport e x) := by
  let := L.instGroup
  have h := L.transport_add e (-x) x
  rw [neg_add_cancel, transport_zero L e] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma transport_sub {B : DeltaSet} (L : LocalSystem B) (e : B.simplex 1) (x y : L.Fiber) :
    L.transport e (@HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) x y) =
      @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) (L.transport e x) (L.transport e y) := by
  let := L.instGroup
  show L.transport e (x - y) = L.transport e x - L.transport e y
  rw [sub_eq_add_neg, L.transport_add, transport_neg L e y, ← sub_eq_add_neg]

private lemma transport_altSign {B : DeltaSet} (L : LocalSystem B) (e : B.simplex 1)
    (i : Nat) (x : L.Fiber) :
    L.transport e (@altSign _ L.instGroup i x) = @altSign _ L.instGroup i (L.transport e x) := by
  let := L.instGroup
  unfold altSign
  split
  · rfl
  · exact transport_neg L e x

private lemma transport_finSum {B : DeltaSet} (L : LocalSystem B) (e : B.simplex 1)
    {n : Nat} (f : Fin n → L.Fiber) :
    L.transport e (@finSum _ L.instGroup n f) =
      @finSum _ L.instGroup n (fun i => L.transport e (f i)) := by
  let := L.instGroup
  induction n with
  | zero => exact transport_zero L e
  | succ n ih =>
    simp only [finSum, L.transport_add, ih (fun i => f i.castSucc)]

private lemma localHom_zero {B : DeltaSet} {L₁ L₂ : LocalSystem B} (φ : LocalSystemHom L₁ L₂) :
    φ.toFun (@OfNat.ofNat _ 0 L₁.instGroup.toZero.toOfNat0) =
      @OfNat.ofNat _ 0 L₂.instGroup.toZero.toOfNat0 := by
  let := L₁.instGroup
  let := L₂.instGroup
  have h := φ.map_add 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun z => z - φ.toFun 0) h
  simp only [add_sub_cancel_right, sub_self] at h2
  exact h2.symm

private lemma localHom_neg {B : DeltaSet} {L₁ L₂ : LocalSystem B} (φ : LocalSystemHom L₁ L₂)
    (x : L₁.Fiber) :
    φ.toFun (@Neg.neg _ L₁.instGroup.toNeg x) =
      @Neg.neg _ L₂.instGroup.toNeg (φ.toFun x) := by
  let := L₁.instGroup
  let := L₂.instGroup
  have h := φ.map_add (-x) x
  rw [neg_add_cancel, localHom_zero φ] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma localHom_altSign {B : DeltaSet} {L₁ L₂ : LocalSystem B} (φ : LocalSystemHom L₁ L₂)
    (i : Nat) (x : L₁.Fiber) :
    φ.toFun (@altSign _ L₁.instGroup i x) = @altSign _ L₂.instGroup i (φ.toFun x) := by
  let := L₁.instGroup
  let := L₂.instGroup
  unfold altSign
  split
  · rfl
  · exact localHom_neg φ x

/-! ## Section 2: Leading Edge/Triangle Identities and `δ² = 0` -/

private def leadTri (B : DeltaSet) : {k : Nat} → B.simplex (k + 2) → B.simplex 2
  | 0, x => x
  | k + 1, x => leadTri B (B.face (Fin.last (k + 3)) x)

private lemma leadEdge_face_ge2 (B : DeltaSet) :
    ∀ {k : Nat} (j : Fin (k + 3)), 2 ≤ j.val → ∀ (x : B.simplex (k + 2)),
      leadEdge B (B.face j x) = leadEdge B x
  | 0, j, hj, x => by
    have hjl : j = Fin.last 2 := Fin.ext (by simp [Fin.last]; omega)
    rw [hjl]
    rfl
  | k + 1, j, hj, x => by
    by_cases hlast : j.val = k + 3
    · have hjl : j = Fin.last (k + 3) := Fin.ext hlast
      rw [hjl]
      rfl
    · let j' : Fin (k + 3) := ⟨j.val, by omega⟩
      have hj_eq : j = j'.castSucc := Fin.ext rfl
      rw [hj_eq]
      change leadEdge B (B.face (Fin.last (k + 2)) (B.face j'.castSucc x)) =
        leadEdge B (B.face (Fin.last (k + 3)) x)
      have hcomm : B.face j' (B.face (Fin.last (k + 2)).succ x) =
          B.face (Fin.last (k + 2)) (B.face j'.castSucc x) :=
        B.face_face j' (Fin.last (k + 2)) (by simp [Fin.last]; omega) x
      have hsucc : (Fin.last (k + 2)).succ = Fin.last (k + 3) := Fin.ext rfl
      rw [hsucc] at hcomm
      rw [← hcomm]
      exact leadEdge_face_ge2 B j' hj (B.face (Fin.last (k + 3)) x)

private lemma face2_leadTri (B : DeltaSet) :
    ∀ {k : Nat} (x : B.simplex (k + 2)),
      B.face ⟨2, by omega⟩ (leadTri B x) = leadEdge B x
  | 0, _ => rfl
  | k + 1, x => face2_leadTri B (B.face (Fin.last (k + 3)) x)

private lemma face0_leadTri (B : DeltaSet) :
    ∀ {k : Nat} (x : B.simplex (k + 2)),
      B.face ⟨0, by omega⟩ (leadTri B x) = leadEdge B (B.face 0 x)
  | 0, _ => rfl
  | k + 1, x => by
    change B.face ⟨0, by omega⟩ (leadTri B (B.face (Fin.last (k + 3)) x)) =
      leadEdge B (B.face (Fin.last (k + 2)) (B.face 0 x))
    rw [face0_leadTri B (B.face (Fin.last (k + 3)) x)]
    have hcomm : B.face (0 : Fin (k + 3)) (B.face (Fin.last (k + 2)).succ x) =
        B.face (Fin.last (k + 2)) (B.face (0 : Fin (k + 3)).castSucc x) :=
      B.face_face 0 (Fin.last (k + 2)) (Nat.zero_le _) x
    have hsucc : (Fin.last (k + 2)).succ = Fin.last (k + 3) := Fin.ext rfl
    have hcast : (0 : Fin (k + 3)).castSucc = (0 : Fin (k + 4)) := Fin.ext rfl
    rw [hsucc, hcast] at hcomm
    rw [hcomm]

private lemma face1_leadTri (B : DeltaSet) :
    ∀ {k : Nat} (x : B.simplex (k + 2)),
      B.face ⟨1, by omega⟩ (leadTri B x) = leadEdge B (B.face ⟨1, by omega⟩ x)
  | 0, _ => rfl
  | k + 1, x => by
    change B.face ⟨1, by omega⟩ (leadTri B (B.face (Fin.last (k + 3)) x)) =
      leadEdge B (B.face (Fin.last (k + 2)) (B.face ⟨1, by omega⟩ x))
    rw [face1_leadTri B (B.face (Fin.last (k + 3)) x)]
    have hcomm : B.face ⟨1, by omega⟩ (B.face (Fin.last (k + 2)).succ x) =
        B.face (Fin.last (k + 2)) (B.face (⟨1, by omega⟩ : Fin (k + 3)).castSucc x) :=
      B.face_face ⟨1, by omega⟩ (Fin.last (k + 2)) (by simp [Fin.last]) x
    have hsucc : (Fin.last (k + 2)).succ = Fin.last (k + 3) := Fin.ext rfl
    have hcast : (⟨1, by omega⟩ : Fin (k + 3)).castSucc = (⟨1, by omega⟩ : Fin (k + 4)) := Fin.ext rfl
    rw [hsucc, hcast] at hcomm
    rw [hcomm]

private lemma finSum_double_cancel {M : Type} [AddCommGroup M] :
    ∀ {n : Nat} (a : Fin (n + 1) → Fin n → M),
      (∀ (i : Fin (n + 1)) (j : Fin n), j.val < i.val →
        a i j = a ⟨j.val, by have := j.isLt; omega⟩ ⟨i.val - 1, by have := i.isLt; have := j.isLt; omega⟩) →
      finSum (fun i : Fin (n + 1) =>
        altSign (i.val + 1) (finSum (fun j : Fin n => altSign (j.val + 1) (a i j)))) = 0
  | 0, _, _ => by
    change 0 + altSign 1 0 = 0
    rw [altSign_zero, add_zero]
  | n + 1, a, hsym => by
    -- Peel off last row (i = Fin.last (n + 1))
    change finSum (fun i : Fin (n + 1) =>
        altSign (i.val + 1) (finSum (fun j : Fin (n + 1) => altSign (j.val + 1) (a i.castSucc j)))) +
      altSign (n + 2) (finSum (fun j : Fin (n + 1) => altSign (j.val + 1) (a (Fin.last (n + 1)) j))) = 0
    -- Split each inner sum in the first (n + 1) rows into first n columns + last column
    have hsplit :
        (fun i : Fin (n + 1) =>
          altSign (i.val + 1) (finSum (fun j : Fin (n + 1) => altSign (j.val + 1) (a i.castSucc j)))) =
        fun i : Fin (n + 1) =>
          altSign (i.val + 1) (finSum (fun j : Fin n => altSign (j.val + 1) (a i.castSucc j.castSucc))) +
          altSign (i.val + 1) (altSign (n + 1) (a i.castSucc (Fin.last n))) := by
      funext i
      rw [← altSign_add]
      rfl
    rw [hsplit, finSum_add]
    -- The (n+1) × n block vanishes by IH
    have hih : finSum (fun i : Fin (n + 1) =>
        altSign (i.val + 1) (finSum (fun j : Fin n => altSign (j.val + 1) (a i.castSucc j.castSucc)))) = 0 := by
      apply finSum_double_cancel (fun i j => a i.castSucc j.castSucc)
      intro i j hji
      exact hsym i.castSucc j.castSucc hji
    rw [hih, zero_add]
    -- The last column cancels the last row term-by-term
    rw [finSum_altSign, ← finSum_add]
    apply finSum_zero
    intro j
    have hlt : j.val < (Fin.last (n + 1)).val := by simp [Fin.last]
    have heq := hsym (Fin.last (n + 1)) j hlt
    have hidx1 : (⟨j.val, by omega⟩ : Fin (n + 2)) = j.castSucc := Fin.ext rfl
    have hidx2 : (⟨(Fin.last (n + 1)).val - 1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp [Fin.last])
    rw [hidx1, hidx2] at heq
    rw [heq, altSign_succ (n + 1)]
    have hcomm : ∀ (p q : Nat) (x : M), altSign p (altSign q x) = altSign q (altSign p x) := by
      intro p q x
      unfold altSign
      split <;> split <;> rfl
    rw [hcomm (n + 1) (j.val + 1), add_neg_cancel]

private theorem part1_coboundary_sq
    (B : DeltaSet) (L : LocalSystem B) (k : Nat) (c : B.simplex k → L.Fiber)
    (τ : B.simplex (k + 2)) :
    coboundary L (coboundary L c) τ = @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0 := by
  let := L.instGroup
  change coboundary L (coboundary L c) τ = 0
  unfold coboundary faceBoundarySum
  dsimp only
  rw [L.transport_add, transport_finSum]
  -- Split the outer sum into j = 0 (face 1) and j = succ i (face i + 2)
  have hsplit_outer := finSum_succ_first (fun i : Fin (k + 2) =>
    altSign (i.val + 1)
      (L.transport (leadEdge B (B.face i.succ τ)) (c (B.face 0 (B.face i.succ τ))) +
        finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ τ))))))
  rw [hsplit_outer]
  -- Expand the outer sum's tail into transport part + inner sum part
  have htail :
      (fun i : Fin (k + 1) =>
        altSign (i.val + 2) (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ))) +
          finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ.succ τ)))))) =
      fun i : Fin (k + 1) =>
        altSign (i.val + 2) (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ)))) +
        altSign (i.val + 2) (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ.succ τ))))) := by
    funext i
    exact altSign_add _ _ _
  have hfirst_add :
      altSign 1 (L.transport (leadEdge B (B.face (0 : Fin (k + 2)).succ τ)) (c (B.face 0 (B.face (0 : Fin (k + 2)).succ τ))) +
        finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face (0 : Fin (k + 2)).succ τ))))) =
      altSign 1 (L.transport (leadEdge B (B.face (0 : Fin (k + 2)).succ τ)) (c (B.face 0 (B.face (0 : Fin (k + 2)).succ τ)))) +
      altSign 1 (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face (0 : Fin (k + 2)).succ τ))))) :=
    altSign_add _ _ _
  -- Reassociate cleanly into the 3 cancelling groups
  have hcancel1 :
      L.transport (leadEdge B τ) (L.transport (leadEdge B (B.face 0 τ)) (c (B.face 0 (B.face 0 τ)))) +
        altSign 1 (L.transport (leadEdge B (B.face (0 : Fin (k + 2)).succ τ)) (c (B.face 0 (B.face (0 : Fin (k + 2)).succ τ)))) = 0 := by
    have h01 : B.face (0 : Fin (k + 2)) (B.face (0 : Fin (k + 2)).succ τ) =
        B.face (0 : Fin (k + 2)) (B.face 0 τ) := by
      have h := B.face_face (0 : Fin (k + 2)) (0 : Fin (k + 2)) (Nat.le_refl 0) τ
      exact h
    have h1eq : (0 : Fin (k + 2)).succ = (⟨1, by omega⟩ : Fin (k + 3)) := Fin.ext rfl
    rw [h01, h1eq, ← face2_leadTri B τ, ← face0_leadTri B τ, ← face1_leadTri B τ,
      L.transport_cocycle (leadTri B τ)]
    unfold altSign
    simp only [Nat.one_mod, Nat.one_ne_zero, ↓reduceIte, add_neg_cancel]
  have hcancel2 :
      finSum (fun j : Fin (k + 1) => L.transport (leadEdge B τ) (altSign (j.val + 1) (c (B.face j.succ (B.face 0 τ))))) +
        finSum (fun i : Fin (k + 1) =>
          altSign (i.val + 2) (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ))))) = 0 := by
    rw [← finSum_add]
    apply finSum_zero
    intro i
    have hedge : leadEdge B (B.face i.succ.succ τ) = leadEdge B τ :=
      leadEdge_face_ge2 B i.succ.succ (by simp [Fin.succ]) τ
    have hface : B.face (0 : Fin (k + 2)) (B.face i.succ.succ τ) =
        B.face i.succ (B.face 0 τ) := by
      have h := B.face_face (0 : Fin (k + 2)) i.succ (Nat.zero_le _) τ
      have hcast : (0 : Fin (k + 2)).castSucc = (0 : Fin (k + 3)) := Fin.ext rfl
      rw [hcast] at h
      exact h
    rw [hedge, hface, transport_altSign, altSign_succ (i.val + 1), add_neg_cancel]
  have hcancel3 :
      altSign 1 (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face (0 : Fin (k + 2)).succ τ))))) +
        finSum (fun i : Fin (k + 1) =>
          altSign (i.val + 2) (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ.succ τ)))))) = 0 := by
    have hcombine :
        altSign 1 (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face (0 : Fin (k + 2)).succ τ))))) +
          finSum (fun i : Fin (k + 1) =>
            altSign (i.val + 2) (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ.succ τ)))))) =
        finSum (fun i : Fin (k + 2) =>
          altSign (i.val + 1) (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ τ)))))) := by
      exact (finSum_succ_first (fun i : Fin (k + 2) =>
        altSign (i.val + 1) (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ τ))))))).symm
    rw [hcombine]
    apply finSum_double_cancel (fun i j => c (B.face j.succ (B.face i.succ τ)))
    intro i j hji
    have hcomm := B.face_face j.succ i (by simp [Fin.succ]; omega) τ
    have hidx1 : (⟨j.val, by omega⟩ : Fin (k + 2)).succ = j.succ.castSucc := Fin.ext rfl
    have hidx2 : (⟨i.val - 1, by omega⟩ : Fin (k + 1)).succ = i := Fin.ext (by simp [Fin.succ]; omega)
    rw [hidx1, hidx2]
    exact congrArg c hcomm
  -- Combine all 3 cancellations
  have hrew :
      (L.transport (leadEdge B τ) (L.transport (leadEdge B (B.face 0 τ)) (c (B.face 0 (B.face 0 τ)))) +
        finSum (fun j : Fin (k + 1) => L.transport (leadEdge B τ) (altSign (j.val + 1) (c (B.face j.succ (B.face 0 τ)))))) +
      (altSign ((0 : Fin (k + 2)).val + 1)
          (L.transport (leadEdge B (B.face (0 : Fin (k + 2)).succ τ)) (c (B.face 0 (B.face (0 : Fin (k + 2)).succ τ))) +
            finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face (0 : Fin (k + 2)).succ τ))))) +
        finSum (fun i : Fin (k + 1) =>
          altSign (i.succ.val + 1)
            (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ))) +
              finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ.succ τ))))))) =
      (L.transport (leadEdge B τ) (L.transport (leadEdge B (B.face 0 τ)) (c (B.face 0 (B.face 0 τ)))) +
        altSign 1 (L.transport (leadEdge B (B.face (0 : Fin (k + 2)).succ τ)) (c (B.face 0 (B.face (0 : Fin (k + 2)).succ τ))))) +
      ((finSum (fun j : Fin (k + 1) => L.transport (leadEdge B τ) (altSign (j.val + 1) (c (B.face j.succ (B.face 0 τ))))) +
        finSum (fun i : Fin (k + 1) =>
          altSign (i.val + 2) (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ)))))) +
       (altSign 1 (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face (0 : Fin (k + 2)).succ τ))))) +
        finSum (fun i : Fin (k + 1) =>
          altSign (i.val + 2) (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ.succ τ)))))))) := by
    have htail' :
        finSum (fun i : Fin (k + 1) =>
          altSign (i.succ.val + 1)
            (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ))) +
              finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ.succ τ)))))) =
        finSum (fun i : Fin (k + 1) =>
          altSign (i.val + 2) (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ))))) +
        finSum (fun i : Fin (k + 1) =>
          altSign (i.val + 2) (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ.succ τ)))))) := by
      rw [← finSum_add]
      exact finSum_congr fun i => altSign_add (i.val + 2) _ _
    rw [htail']
    change ( _ + _ ) + (altSign 1 (_ + _) + (_ + _)) = _
    rw [hfirst_add]
    generalize L.transport (leadEdge B τ) (L.transport (leadEdge B (B.face 0 τ)) (c (B.face 0 (B.face 0 τ)))) = A1
    generalize finSum (fun j : Fin (k + 1) => L.transport (leadEdge B τ) (altSign (j.val + 1) (c (B.face j.succ (B.face 0 τ))))) = B1
    generalize altSign 1 (L.transport (leadEdge B (B.face (0 : Fin (k + 2)).succ τ)) (c (B.face 0 (B.face (0 : Fin (k + 2)).succ τ)))) = A2
    generalize altSign 1 (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face (0 : Fin (k + 2)).succ τ))))) = C1
    generalize finSum (fun i : Fin (k + 1) => altSign (i.val + 2) (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ))))) = B2
    generalize finSum (fun i : Fin (k + 1) => altSign (i.val + 2) (finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ.succ τ)))))) = C2
    ac_rfl
  rw [hrew, hcancel1, hcancel2, hcancel3, add_zero, add_zero]

/-! ## Section 3: Difference Cochains, Section Independence, and Extension Theorem -/

private lemma coboundary_sub {B : DeltaSet} (L : LocalSystem B) {k : Nat}
    (c₁ c₂ : B.simplex k → L.Fiber) (σ : B.simplex (k + 1)) :
    coboundary L (fun α => @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) (c₁ α) (c₂ α)) σ =
      @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) (coboundary L c₁ σ) (coboundary L c₂ σ) := by
  let := L.instGroup
  show coboundary L (fun α => c₁ α - c₂ α) σ = coboundary L c₁ σ - coboundary L c₂ σ
  unfold coboundary faceBoundarySum
  rw [transport_sub]
  have hf : (fun i : Fin (k + 1) => altSign (i.val + 1) (c₁ (B.face i.succ σ) - c₂ (B.face i.succ σ))) =
      fun i : Fin (k + 1) => altSign (i.val + 1) (c₁ (B.face i.succ σ)) - altSign (i.val + 1) (c₂ (B.face i.succ σ)) := by
    funext i
    exact altSign_sub _ _ _
  rw [hf, finSum_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
    add_assoc, add_assoc, add_left_comm (-L.transport (leadEdge B σ) (c₂ (B.face 0 σ)))]

private lemma coboundary_neg {B : DeltaSet} (L : LocalSystem B) {k : Nat}
    (c : B.simplex k → L.Fiber) (σ : B.simplex (k + 1)) :
    coboundary L (fun α => @Neg.neg _ L.instGroup.toNeg (c α)) σ =
      @Neg.neg _ L.instGroup.toNeg (coboundary L c σ) := by
  let := L.instGroup
  show coboundary L (fun α => -c α) σ = -coboundary L c σ
  unfold coboundary faceBoundarySum
  rw [transport_neg]
  have hf : (fun i : Fin (k + 1) => altSign (i.val + 1) (-c (B.face i.succ σ))) =
      fun i : Fin (k + 1) => -altSign (i.val + 1) (c (B.face i.succ σ)) := by
    funext i
    exact altSign_neg _ _
  rw [hf, finSum_neg, neg_add]

private theorem part2_difference_and_independence
    (B : DeltaSet) (L : LocalSystem B) (q : Nat) (E : TwistedFibration B L q)
    (hsq : ∀ (c : B.simplex q → L.Fiber) (τ : B.simplex (q + 2)),
      coboundary L (coboundary L c) τ = @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0)
    (s₀ s₁ : SectionQ E) :
    (∀ σ : B.simplex (q + 1),
      @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub)
        ((obstructionCocycle E s₁ hsq).val σ) ((obstructionCocycle E s₀ hsq).val σ) =
        coboundary L (fun α => @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) (s₀.sec α) (s₁.sec α)) σ) ∧
    Quotient.mk (cohomSetoid L q) (obstructionCocycle E s₀ hsq) = primaryObstruction E ∧
    Quotient.mk (cohomSetoid L q) (obstructionCocycle E (zeroSection E) hsq) = primaryObstruction E := by
  let := L.instGroup
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    change (E.twist.val σ - coboundary L s₁.sec σ) - (E.twist.val σ - coboundary L s₀.sec σ) =
      coboundary L (fun α => s₀.sec α - s₁.sec α) σ
    rw [coboundary_sub L s₀.sec s₁.sec σ, sub_sub_sub_cancel_left]
  · apply Quotient.sound
    refine ⟨fun α => -s₀.sec α, fun σ => ?_⟩
    change (E.twist.val σ - coboundary L s₀.sec σ) - E.twist.val σ =
      coboundary L (fun α => -s₀.sec α) σ
    rw [coboundary_neg L s₀.sec σ, sub_sub_cancel_left]
  · apply Quotient.sound
    refine ⟨fun α => -(zeroSection E).sec α, fun σ => ?_⟩
    change (E.twist.val σ - coboundary L (zeroSection E).sec σ) - E.twist.val σ =
      coboundary L (fun α => -(zeroSection E).sec α) σ
    rw [coboundary_neg L (zeroSection E).sec σ, sub_sub_cancel_left]

private theorem part3_extension_iff
    (B : DeltaSet) (L : LocalSystem B) (q : Nat) (E : TwistedFibration B L q) :
    Nonempty (SectionQ1 E) ↔ primaryObstruction E = zeroCohomology L q := by
  let := L.instGroup
  constructor
  · rintro ⟨S⟩
    apply Quotient.sound
    refine ⟨S.sec, fun σ => ?_⟩
    change E.twist.val σ - 0 = coboundary L S.sec σ
    rw [sub_zero]
    have hfill := (S.lift σ).filling
    have hfaces : (S.lift σ).faces = fun i => S.sec (B.face i σ) := by
      funext i
      exact S.lift_face σ i
    rw [hfaces] at hfill
    exact hfill.symm
  · intro heq
    rcases Quotient.exact heq with ⟨d, hd⟩
    refine ⟨{ sec := d
              lift := fun σ =>
                { faces := fun i => d (B.face i σ)
                  filling := by
                    have h := hd σ
                    change E.twist.val σ - 0 = coboundary L d σ at h
                    rw [sub_zero] at h
                    exact h.symm }
              lift_face := fun _ _ => rfl }⟩

/-! ## Section 4: General Naturality `g^* o(p) = f_* o(p')` from Face-Map Commutation -/

private lemma map_leadEdge {B' B : DeltaSet} (g : DeltaMap B' B) :
    ∀ {k : Nat} (x : B'.simplex (k + 1)), g.map (leadEdge B' x) = leadEdge B (g.map x)
  | 0, _ => rfl
  | k + 1, x => by
    simp only [leadEdge, map_leadEdge g (B'.face (Fin.last (k + 2)) x), g.map_face]

private lemma finSum_single_last {M : Type} [AddCommGroup M] {n : Nat} (f : Fin (n + 1) → M)
    (hinit : ∀ i : Fin n, f i.castSucc = 0) :
    finSum f = f (Fin.last n) := by
  change finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) = f (Fin.last n)
  rw [finSum_zero hinit, zero_add]

private theorem part4_general_naturality
    (B' B : DeltaSet) (L' : LocalSystem B') (L : LocalSystem B) (q : Nat)
    (g : DeltaMap B' B) (E' : TwistedFibration B' L' q) (E : TwistedFibration B L q)
    (f : FiberPreservingMap E' E g) :
    pullbackCohom g L (primaryObstruction E) =
      pushforwardCohom f.fiberHom (primaryObstruction E') := by
  let := L'.instGroup
  let := L.instGroup
  apply Quotient.sound
  refine ⟨fun α => f.mapQ α 0, fun σ' => ?_⟩
  -- Build the canonical (q+1)-simplex x₀ in E' over σ' supported on the last face
  let x₀ : TotalSimplexQ1 E' σ' :=
    { faces := fun i => if i = Fin.last (q + 1) then altSign (q + 1) (E'.twist.val σ') else 0
      filling := by
        unfold faceBoundarySum
        have h0ne : (0 : Fin (q + 2)) ≠ Fin.last (q + 1) := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.last] at hv
        dsimp only
        rw [if_neg h0ne, transport_zero L', zero_add]
        rw [finSum_single_last]
        · have hlast : (Fin.last q).succ = Fin.last (q + 1) := Fin.ext rfl
          rw [hlast, if_pos rfl]
          have hval : (Fin.last q).val + 1 = q + 1 := by simp [Fin.last]
          rw [hval, altSign_invol]
        · intro i
          have hne : i.castSucc.succ ≠ Fin.last (q + 1) := by
            intro h
            have hv := congrArg Fin.val h
            simp [Fin.last] at hv
            omega
          rw [if_neg hne, altSign_zero] }
  -- Map x₀ into E over g(σ') using f.mapQ1 and extract the coboundary relation
  let φ : L'.Fiber → L.Fiber := f.fiberHom.toFun
  let y : TotalSimplexQ1 E (g.map σ') := f.mapQ1 σ' x₀
  have hfill : faceBoundarySum L (g.map σ') y.faces = E.twist.val (g.map σ') := y.filling
  have hy_eq : ∀ i : Fin (q + 2), y.faces i =
      f.mapQ (B'.face i σ') 0 + φ (x₀.faces i) := by
    intro i
    rw [f.face_comm σ' x₀ i]
    have heq := f.fiber_equivariant (B'.face i σ') (x₀.faces i)
    change f.mapQ (B'.face i σ') (x₀.faces i) - f.mapQ (B'.face i σ') 0 =
      φ (x₀.faces i) at heq
    rw [← heq, add_sub_cancel]
  have hφ_zero : φ 0 = 0 := localHom_zero f.fiberHom
  have hφ_alt : ∀ (k : Nat) (m : L'.Fiber), φ (altSign k m) = altSign k (φ m) :=
    fun k m => localHom_altSign f.fiberHom k m
  have hy0 : y.faces 0 = f.mapQ (B'.face 0 σ') 0 := by
    rw [hy_eq 0]
    have h0ne : (0 : Fin (q + 2)) ≠ Fin.last (q + 1) := by
      intro h
      have hv := congrArg Fin.val h
      simp [Fin.last] at hv
    have hx0 : x₀.faces 0 = 0 := by
      change (if (0 : Fin (q + 2)) = Fin.last (q + 1) then altSign (q + 1) (E'.twist.val σ') else 0) = 0
      exact if_neg h0ne
    rw [hx0, hφ_zero, add_zero]
  have hy_succ : ∀ i : Fin (q + 1),
      altSign (i.val + 1) (y.faces i.succ) =
        altSign (i.val + 1) (f.mapQ (B'.face i.succ σ') 0) +
        altSign (i.val + 1) (φ (x₀.faces i.succ)) := by
    intro i
    rw [hy_eq i.succ, altSign_add]
  have hsum_extra :
      finSum (fun i : Fin (q + 1) => altSign (i.val + 1) (φ (x₀.faces i.succ))) =
      φ (E'.twist.val σ') := by
    rw [finSum_single_last]
    · have hlast : (Fin.last q).succ = Fin.last (q + 1) := Fin.ext rfl
      have hxlast : x₀.faces (Fin.last q).succ = altSign (q + 1) (E'.twist.val σ') := by
        rw [hlast]; exact if_pos rfl
      have hval : (Fin.last q).val + 1 = q + 1 := by simp [Fin.last]
      rw [hxlast, hval, hφ_alt, altSign_invol]
    · intro i
      have hne : i.castSucc.succ ≠ Fin.last (q + 1) := by
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.last] at hv
        omega
      have hx0 : x₀.faces i.castSucc.succ = 0 := if_neg hne
      rw [hx0, hφ_zero, altSign_zero]
  unfold faceBoundarySum at hfill
  rw [hy0, ← map_leadEdge g σ'] at hfill
  have hsum_split :
      finSum (fun i : Fin (q + 1) => altSign (i.val + 1) (y.faces i.succ)) =
      finSum (fun i : Fin (q + 1) => altSign (i.val + 1) (f.mapQ (B'.face i.succ σ') 0)) +
      φ (E'.twist.val σ') := by
    rw [← hsum_extra, ← finSum_add]
    exact finSum_congr hy_succ
  rw [hsum_split, ← add_assoc] at hfill
  change E.twist.val (g.map σ') - φ (E'.twist.val σ') =
    coboundary (pullbackLocalSystem g L) (fun α => f.mapQ α 0) σ'
  rw [← hfill, add_sub_cancel_right]
  rfl

/-! ## Section 5: Same-Base Naturality, Pullback Fibration, and Section Pushforward -/

private theorem part5_same_base_naturality
    (B : DeltaSet) (L' L : LocalSystem B) (q : Nat)
    (E' : TwistedFibration B L' q) (E : TwistedFibration B L q)
    (f : FiberPreservingMap E' E (DeltaMap.id B)) :
    primaryObstruction E =
      pushforwardCohom f.fiberHom (primaryObstruction E') :=
  part4_general_naturality B B L' L q (DeltaMap.id B) E' E f

private theorem part6_pullback_fibration
    (B' B : DeltaSet) (L : LocalSystem B) (q : Nat)
    (g : DeltaMap B' B) (E : TwistedFibration B L q) :
    primaryObstruction (pullbackFibration g E) = pullbackCohom g L (primaryObstruction E) :=
  rfl

private theorem part7_section_pushforward_general
    (B' B : DeltaSet) (L' : LocalSystem B') (L : LocalSystem B) (q : Nat)
    (g : DeltaMap B' B) (E' : TwistedFibration B' L' q) (E : TwistedFibration B L q)
    (f : FiberPreservingMap E' E g) (hsec : Nonempty (SectionQ1 E')) :
    pullbackCohom g L (primaryObstruction E) = zeroCohomology (pullbackLocalSystem g L) q := by
  rw [part4_general_naturality B' B L' L q g E' E f]
  rw [(part3_extension_iff B' L' q E').mp hsec]
  let := (pullbackLocalSystem g L).instGroup
  apply Quotient.sound
  refine ⟨fun _ => 0, fun σ' => ?_⟩
  change f.fiberHom.toFun (@OfNat.ofNat _ 0 L'.instGroup.toZero.toOfNat0) - 0 =
    coboundary (pullbackLocalSystem g L) (fun _ => 0) σ'
  rw [localHom_zero f.fiberHom, sub_zero]
  unfold coboundary faceBoundarySum
  rw [transport_zero (pullbackLocalSystem g L), finSum_zero (fun _ => altSign_zero _), add_zero]

private theorem part8_section_pushforward_same_base
    (B : DeltaSet) (L' L : LocalSystem B) (q : Nat)
    (E' : TwistedFibration B L' q) (E : TwistedFibration B L q)
    (f : FiberPreservingMap E' E (DeltaMap.id B)) (hsec : Nonempty (SectionQ1 E')) :
    Nonempty (SectionQ1 E) := by
  rw [part3_extension_iff B L q E]
  exact part7_section_pushforward_general B B L' L q (DeltaMap.id B) E' E f hsec

end OMA.P_mo_245559

theorem OMA.solution : type_of% @OMA.S_mo_245559.main :=
  ⟨OMA.P_mo_245559.part1_coboundary_sq,
   OMA.P_mo_245559.part2_difference_and_independence,
   OMA.P_mo_245559.part3_extension_iff,
   OMA.P_mo_245559.part4_general_naturality,
   OMA.P_mo_245559.part5_same_base_naturality,
   OMA.P_mo_245559.part6_pullback_fibration,
   OMA.P_mo_245559.part7_section_pushforward_general,
   OMA.P_mo_245559.part8_section_pushforward_same_base⟩
