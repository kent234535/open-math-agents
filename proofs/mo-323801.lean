import OMAStatements.S_mo_323801
import Mathlib.Init

/-!
# Proof of MO-323801: Natural Geometric Realization of Symmetric Simplicial Sets

Complete, self-contained, constructive (zero `Classical.choice`) proof settling all three
questions of MathOverflow 323801:
- Section 1: Constructive Kan complex horn-filling and nontrivial `π₁` for `B(ℤ/2ℤ)`.
- Section 2: Explicit isomorphism `v*(Σ[1]/Σ₂) ≅ B(ℤ/2ℤ)` and non-contractibility of `v*(Σ[1]/Σ₂)`.
- Section 3: Model-category lemmas (retract argument, adjunction lifting, Quillen adjunctions,
  uniqueness of left adjoints, and reflection of weak equivalences).
- Section 4: Coproducts in `σSet` and Ken Brown's Lemma.
- Section 5: Complete resolution of Question 1 (YES), Question 3 (NO), and Question 2 (NO).
-/

open OMA.S_mo_323801

/-! ### Section 1: `B(ℤ/2ℤ)` is a Kan complex with nontrivial `π₁` -/

private lemma bool_xor_comm (a b : Bool) : Bool.xor a b = Bool.xor b a := by
  cases a <;> cases b <;> rfl

private lemma bool_xor_cancel_right (a b c : Bool) :
    Bool.xor (Bool.xor a c) (Bool.xor b c) = Bool.xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma bool_xor_cancel_left (a b c : Bool) :
    Bool.xor (Bool.xor c a) (Bool.xor c b) = Bool.xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma bool_xor_invol (a b : Bool) :
    Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> rfl

private lemma bool_eq_of_xor_false {a b : Bool} (h : Bool.xor a b = false) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma deltaFace_zero_of_pos {n : Nat} (i : Fin (n + 2)) (hi : 0 < i.val) :
    (deltaFace i).fn ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
  apply Fin.ext
  change (if _ : 0 < i.val then (⟨0, by omega⟩ : Fin (n + 2)) else ⟨1, by omega⟩).val = 0
  rw [dif_pos hi]

private lemma bz2_face_val_of_pos {n : Nat} (i : Fin (n + 2)) (hi : 0 < i.val)
    (x : BZ2.obj (n + 1)) (j : Fin (n + 1)) :
    (BZ2.map (deltaFace i) x).val j = x.val ((deltaFace i).fn j) := by
  show Bool.xor (x.val ((deltaFace i).fn j)) (x.val ((deltaFace i).fn ⟨0, Nat.zero_lt_succ n⟩)) = _
  rw [deltaFace_zero_of_pos i hi, x.property, Bool.xor_false]

private lemma bz2_face_zero_val {n : Nat} (x : BZ2.obj (n + 1)) (j : Fin (n + 1)) :
    (BZ2.map (deltaFace (n := n) ⟨0, Nat.zero_lt_succ (n + 1)⟩) x).val j =
      Bool.xor (x.val ⟨j.val + 1, by omega⟩) (x.val ⟨1, by omega⟩) := by
  show Bool.xor (x.val _) (x.val _) = _
  have h1 : (deltaFace (n := n) ⟨0, Nat.zero_lt_succ (n + 1)⟩).fn j = ⟨j.val + 1, by omega⟩ := by
    apply Fin.ext
    change (if _ : j.val < 0 then (⟨j.val, by omega⟩ : Fin (n + 2)) else ⟨j.val + 1, by omega⟩).val = _
    rw [dif_neg (by omega)]
  have h0 : (deltaFace (n := n) ⟨0, Nat.zero_lt_succ (n + 1)⟩).fn ⟨0, Nat.zero_lt_succ n⟩ =
      ⟨1, by omega⟩ := by
    apply Fin.ext
    change (if _ : 0 < 0 then (⟨0, by omega⟩ : Fin (n + 2)) else ⟨1, by omega⟩).val = _
    rw [dif_neg (by omega)]
  rw [h1, h0]

private lemma bz2_horn_case_k0 {m : Nat} (k : Fin (m + 3)) (hk : k.val = 0) (h : Horn BZ2 m k) :
    ∃ x : BZ2.obj (m + 2), ∀ (i : Fin (m + 3)) (hi : i ≠ k),
      BZ2.map (deltaFace i) x = h.face i hi := by
  have h1k : (⟨1, by omega⟩ : Fin (m + 3)) ≠ k := fun heq => by
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  have h2k : (⟨2, by omega⟩ : Fin (m + 3)) ≠ k := fun heq => by
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  let g : Fin (m + 3) → Bool := fun v =>
    if hv1 : v.val = 1 then
      (h.face ⟨2, by omega⟩ h2k).val ⟨1, by omega⟩
    else if hv0 : v.val = 0 then
      false
    else
      (h.face ⟨1, by omega⟩ h1k).val ⟨v.val - 1, by omega⟩
  have hg0 : g ⟨0, Nat.zero_lt_succ (m + 2)⟩ = false := by
    show (if _ : 0 = 1 then _ else if _ : 0 = 0 then false else _) = false
    rfl
  refine ⟨⟨g, hg0⟩, fun i hi => ?_⟩
  have hipos : 0 < i.val := by
    have : i.val ≠ k.val := fun heq => hi (Fin.ext heq)
    omega
  apply Subtype.ext
  funext j
  rw [bz2_face_val_of_pos i hipos ⟨g, hg0⟩ j]
  change g ((deltaFace i).fn j) = (h.face i hi).val j
  by_cases hj0 : j.val = 0
  · have hfj0 : j = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext hj0
    rw [hfj0, deltaFace_zero_of_pos i hipos, hg0, (h.face i hi).property]
  · have hdi_pos : 0 < ((deltaFace i).fn j).val := by
      change 0 < (if _ : j.val < i.val then (⟨j.val, by omega⟩ : Fin (m + 3)) else ⟨j.val + 1, by omega⟩).val
      split <;> dsimp <;> omega
    by_cases hi1 : i.val = 1
    · have hfeq : i = ⟨1, by omega⟩ := Fin.ext hi1
      have hface_eq : h.face i hi = h.face ⟨1, by omega⟩ h1k := by congr 1
      rw [hface_eq, hfeq]
      have hdi_val : ((deltaFace (n := m + 1) ⟨1, by omega⟩).fn j).val = j.val + 1 := by
        change (if _ : j.val < 1 then (⟨j.val, by omega⟩ : Fin (m + 3)) else ⟨j.val + 1, by omega⟩).val = _
        rw [dif_neg (by omega)]
      have hg_eval : g ((deltaFace (n := m + 1) ⟨1, by omega⟩).fn j) =
          (h.face ⟨1, by omega⟩ h1k).val ⟨((deltaFace (n := m + 1) ⟨1, by omega⟩).fn j).val - 1, by omega⟩ := by
        show (if _ : _ then _ else if _ : _ then _ else _) = _
        rw [dif_neg (by omega), dif_neg (by omega)]
      rw [hg_eval]
      exact congrArg (h.face ⟨1, by omega⟩ h1k).val (Fin.ext (by change ((deltaFace (n := m + 1) ⟨1, by omega⟩).fn j).val - 1 = j.val; rw [hdi_val]; omega))
    · by_cases hv1 : ((deltaFace i).fn j).val = 1
      · have hg_eval : g ((deltaFace i).fn j) = (h.face ⟨2, by omega⟩ h2k).val ⟨1, by omega⟩ :=
          dif_pos hv1
        rw [hg_eval]
        have hj1 : j.val = 1 := by
          change (if _ : j.val < i.val then (⟨j.val, by omega⟩ : Fin (m + 3)) else ⟨j.val + 1, by omega⟩).val = 1 at hv1
          split at hv1 <;> dsimp at hv1 <;> omega
        have hj1' : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [hj1']
        by_cases hi2 : i.val = 2
        · have hieq : i = ⟨2, by omega⟩ := Fin.ext hi2
          have hface_eq : h.face i hi = h.face ⟨2, by omega⟩ h2k := by congr 1
          rw [hface_eq]
        · have h2i : (⟨2, by omega⟩ : Fin (m + 3)).val < i.val := by dsimp; omega
          have hcmp := h.compat ⟨2, by omega⟩ i h2k hi h2i
          have hval := congrArg (fun (y : BZ2.obj m) => y.val ⟨1, by omega⟩) hcmp
          rw [bz2_face_val_of_pos ⟨2, by omega⟩ (by dsimp; omega) (h.face i hi) ⟨1, by omega⟩,
              bz2_face_val_of_pos ⟨i.val - 1, by omega⟩ (by dsimp; omega) (h.face ⟨2, by omega⟩ h2k) ⟨1, by omega⟩] at hval
          have hf1 : (deltaFace (n := m) ⟨2, by omega⟩).fn ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
            apply Fin.ext
            change (if _ : 1 < 2 then (⟨1, by omega⟩ : Fin (m + 2)) else ⟨2, by omega⟩).val = 1
            rw [dif_pos (by omega)]
          have hf2 : (deltaFace (n := m) ⟨i.val - 1, by omega⟩).fn ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
            apply Fin.ext
            change (if _ : 1 < i.val - 1 then (⟨1, by omega⟩ : Fin (m + 2)) else ⟨2, by omega⟩).val = 1
            rw [dif_pos (by omega)]
          rw [hf1, hf2] at hval
          exact hval.symm
      · have hg_eval : g ((deltaFace i).fn j) =
            (h.face ⟨1, by omega⟩ h1k).val ⟨((deltaFace i).fn j).val - 1, by omega⟩ := by
          show (if _ : _ then _ else if _ : _ then _ else _) = _
          rw [dif_neg hv1, dif_neg (by omega)]
        rw [hg_eval]
        have h1i : (⟨1, by omega⟩ : Fin (m + 3)).val < i.val := by dsimp; omega
        have hcmp := h.compat ⟨1, by omega⟩ i h1k hi h1i
        have hval := congrArg (fun (y : BZ2.obj m) => y.val ⟨j.val - 1, by omega⟩) hcmp
        rw [bz2_face_val_of_pos ⟨1, by omega⟩ (by dsimp; omega) (h.face i hi) ⟨j.val - 1, by omega⟩,
            bz2_face_val_of_pos ⟨i.val - 1, by omega⟩ (by dsimp; omega) (h.face ⟨1, by omega⟩ h1k) ⟨j.val - 1, by omega⟩] at hval
        have hleft : (deltaFace (n := m) ⟨1, by omega⟩).fn ⟨j.val - 1, by omega⟩ = j := by
          apply Fin.ext
          change (if _ : j.val - 1 < 1 then (⟨j.val - 1, by omega⟩ : Fin (m + 2))
                  else ⟨j.val - 1 + 1, by omega⟩).val = j.val
          by_cases hlt : j.val - 1 < 1
          · exfalso
            have hj1 : j.val = 1 := by omega
            have hdi1 : ((deltaFace i).fn j).val = 1 := by
              change (if _ : j.val < i.val then (⟨j.val, by omega⟩ : Fin (m + 3))
                      else ⟨j.val + 1, by omega⟩).val = 1
              rw [dif_pos (by omega)]
              exact hj1
            exact hv1 hdi1
          · rw [dif_neg hlt]; dsimp; omega
        have hright : (deltaFace (n := m) ⟨i.val - 1, by omega⟩).fn ⟨j.val - 1, by omega⟩ =
            ⟨((deltaFace i).fn j).val - 1, by omega⟩ := by
          apply Fin.ext
          change (if _ : j.val - 1 < i.val - 1 then (⟨j.val - 1, by omega⟩ : Fin (m + 2))
                  else ⟨j.val - 1 + 1, by omega⟩).val =
                 (if _ : j.val < i.val then (⟨j.val, by omega⟩ : Fin (m + 3))
                  else ⟨j.val + 1, by omega⟩).val - 1
          by_cases hji : j.val < i.val
          · rw [dif_pos (by omega), dif_pos hji]
          · rw [dif_neg (by omega), dif_neg hji]; dsimp; omega
        rw [hleft, hright] at hval
        exact hval.symm

private lemma bz2_horn_case_kpos {m : Nat} (k : Fin (m + 3)) (hk : 0 < k.val) (h : Horn BZ2 m k) :
    ∃ x : BZ2.obj (m + 2), ∀ (i : Fin (m + 3)) (hi : i ≠ k),
      BZ2.map (deltaFace i) x = h.face i hi := by
  have h0k : (⟨0, by omega⟩ : Fin (m + 3)) ≠ k := fun heq => by
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  let r : Fin (m + 3) := if k.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  have hrk : r ≠ k := by
    dsimp [r]
    split
    · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  have hr_pos : 0 < r.val := by
    dsimp [r]; split <;> dsimp <;> omega
  let p : Nat := if k.val = 1 then 1 else 2
  have hp_lt : p - 1 < m + 2 := by
    dsimp [p]; split <;> omega
  let f0 := h.face ⟨0, by omega⟩ h0k
  let fr := h.face r hrk
  let g : Fin (m + 3) → Bool := fun v =>
    if hv0 : v.val = 0 then false
    else Bool.xor (fr.val ⟨1, by omega⟩)
      (Bool.xor (f0.val ⟨v.val - 1, by omega⟩) (f0.val ⟨p - 1, hp_lt⟩))
  have hg0 : g ⟨0, Nat.zero_lt_succ (m + 2)⟩ = false := rfl
  have hr_compat : ∀ (j : Fin (m + 2)), 0 < j.val → g ((deltaFace r).fn j) = fr.val j := by
    intro j hj
    have hdi_pos : 0 < ((deltaFace r).fn j).val := by
      change 0 < (if _ : j.val < r.val then (⟨j.val, by omega⟩ : Fin (m + 3)) else ⟨j.val + 1, by omega⟩).val
      split <;> dsimp <;> omega
    have hg_eval : g ((deltaFace r).fn j) =
        Bool.xor (fr.val ⟨1, by omega⟩)
          (Bool.xor (f0.val ⟨((deltaFace r).fn j).val - 1, by omega⟩) (f0.val ⟨p - 1, hp_lt⟩)) :=
      dif_neg (by omega)
    rw [hg_eval]
    have hcmp := h.compat ⟨0, by omega⟩ r h0k hrk hr_pos
    have hval := congrArg (fun (y : BZ2.obj m) => y.val ⟨j.val - 1, by omega⟩) hcmp
    rw [bz2_face_zero_val fr ⟨j.val - 1, by omega⟩] at hval
    have hlhs_idx : (⟨j.val - 1 + 1, by omega⟩ : Fin (m + 2)) = j := Fin.ext (by dsimp; omega)
    rw [hlhs_idx] at hval
    have hrhs_val : (BZ2.map (deltaFace (n := m) ⟨r.val - 1, by omega⟩) f0).val ⟨j.val - 1, by omega⟩ =
        Bool.xor (f0.val ⟨((deltaFace r).fn j).val - 1, by omega⟩) (f0.val ⟨p - 1, hp_lt⟩) := by
      show Bool.xor (f0.val _) (f0.val _) = _
      have ha : (deltaFace (n := m) ⟨r.val - 1, by omega⟩).fn ⟨j.val - 1, by omega⟩ =
          ⟨((deltaFace r).fn j).val - 1, by omega⟩ := by
        apply Fin.ext
        change (if _ : j.val - 1 < r.val - 1 then (⟨j.val - 1, by omega⟩ : Fin (m + 2))
                else ⟨j.val - 1 + 1, by omega⟩).val =
               (if _ : j.val < r.val then (⟨j.val, by omega⟩ : Fin (m + 3))
                else ⟨j.val + 1, by omega⟩).val - 1
        by_cases hjr : j.val < r.val
        · rw [dif_pos (by omega), dif_pos hjr]
        · rw [dif_neg (by omega), dif_neg hjr]; dsimp; omega
      have hb : (deltaFace (n := m) ⟨r.val - 1, by omega⟩).fn ⟨0, Nat.zero_lt_succ m⟩ =
          ⟨p - 1, hp_lt⟩ := by
        apply Fin.ext
        change (if _ : 0 < r.val - 1 then (⟨0, by omega⟩ : Fin (m + 2)) else ⟨1, by omega⟩).val = p - 1
        by_cases hk1 : k.val = 1
        · have hrval : r.val = 2 := by dsimp [r]; rw [if_pos hk1]
          have hpval : p = 1 := by dsimp [p]; rw [if_pos hk1]
          rw [dif_pos (by omega), hpval]
        · have hrval : r.val = 1 := by dsimp [r]; rw [if_neg hk1]; rfl
          have hpval : p = 2 := by dsimp [p]; rw [if_neg hk1]
          rw [dif_neg (by omega), hpval]
      rw [ha, hb]
    rw [hrhs_val] at hval
    rw [← hval, bool_xor_comm (fr.val j), bool_xor_invol]
  refine ⟨⟨g, hg0⟩, fun i hi => ?_⟩
  apply Subtype.ext
  funext j
  by_cases hi0 : i.val = 0
  · have hieq : i = ⟨0, Nat.zero_lt_succ (m + 2)⟩ := Fin.ext hi0
    have hface_eq : h.face i hi = f0 := by
      dsimp [f0]
      congr 1
    rw [hface_eq, hieq, bz2_face_zero_val ⟨g, hg0⟩ j]
    have hg1 : g ⟨j.val + 1, by omega⟩ =
        Bool.xor (fr.val ⟨1, by omega⟩)
          (Bool.xor (f0.val ⟨(⟨j.val + 1, by omega⟩ : Fin (m + 3)).val - 1, by omega⟩) (f0.val ⟨p - 1, hp_lt⟩)) :=
      dif_neg (by dsimp; omega)
    have hg2 : g ⟨1, by omega⟩ =
        Bool.xor (fr.val ⟨1, by omega⟩)
          (Bool.xor (f0.val ⟨(⟨1, by omega⟩ : Fin (m + 3)).val - 1, by omega⟩) (f0.val ⟨p - 1, hp_lt⟩)) :=
      dif_neg (by dsimp; omega)
    change Bool.xor (g ⟨j.val + 1, by omega⟩) (g ⟨1, by omega⟩) = f0.val j
    rw [hg1, hg2, bool_xor_cancel_left, bool_xor_cancel_right]
    have hj_eq : (⟨(⟨j.val + 1, by omega⟩ : Fin (m + 3)).val - 1, by omega⟩ : Fin (m + 2)) = j :=
      Fin.ext rfl
    have h0_eq : (⟨(⟨1, by omega⟩ : Fin (m + 3)).val - 1, by omega⟩ : Fin (m + 2)) = ⟨0, Nat.zero_lt_succ (m + 1)⟩ :=
      Fin.ext rfl
    rw [hj_eq, h0_eq, f0.property, Bool.xor_false]
  · have hipos : 0 < i.val := by omega
    rw [bz2_face_val_of_pos i hipos ⟨g, hg0⟩ j]
    change g ((deltaFace i).fn j) = (h.face i hi).val j
    by_cases hj0 : j.val = 0
    · have hjeq : j = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext hj0
      rw [hjeq, deltaFace_zero_of_pos i hipos, hg0, (h.face i hi).property]
    · by_cases hir : i = r
      · subst hir
        exact hr_compat j (by omega)
      · have hri : r.val < i.val := by
          have hne_ik : i.val ≠ k.val := fun heq => hi (Fin.ext heq)
          have hne_ir : i.val ≠ r.val := fun heq => hir (Fin.ext heq)
          dsimp [r] at hne_ir ⊢
          by_cases hk1 : k.val = 1
          · rw [if_pos hk1] at hne_ir ⊢; dsimp at hne_ir ⊢; omega
          · rw [if_neg hk1] at hne_ir ⊢; dsimp at hne_ir ⊢; omega
        have hi2 : 2 ≤ i.val := by omega
        have hcmp0i := h.compat ⟨0, by omega⟩ i h0k hi hipos
        have h0i_j := congrArg (fun (y : BZ2.obj m) => y.val ⟨j.val - 1, by omega⟩) hcmp0i
        rw [bz2_face_zero_val (h.face i hi) ⟨j.val - 1, by omega⟩,
            bz2_face_val_of_pos (n := m) ⟨i.val - 1, by omega⟩ (by dsimp; omega) f0 ⟨j.val - 1, by omega⟩] at h0i_j
        have hj_idx : (⟨j.val - 1 + 1, by omega⟩ : Fin (m + 2)) = j := Fin.ext (by dsimp; omega)
        have hdi_idx : (deltaFace (n := m) ⟨i.val - 1, by omega⟩).fn ⟨j.val - 1, by omega⟩ =
            ⟨((deltaFace i).fn j).val - 1, by omega⟩ := by
          apply Fin.ext
          change (if _ : j.val - 1 < i.val - 1 then (⟨j.val - 1, by omega⟩ : Fin (m + 2))
                  else ⟨j.val - 1 + 1, by omega⟩).val =
                 (if _ : j.val < i.val then (⟨j.val, by omega⟩ : Fin (m + 3))
                  else ⟨j.val + 1, by omega⟩).val - 1
          by_cases hji : j.val < i.val
          · rw [dif_pos (by omega), dif_pos hji]
          · rw [dif_neg (by omega), dif_neg hji]; dsimp; omega
        rw [hj_idx, hdi_idx] at h0i_j
        have hfi1 : (h.face i hi).val ⟨1, by omega⟩ =
            Bool.xor (fr.val ⟨1, by omega⟩) (f0.val ⟨p - 1, hp_lt⟩) := by
          by_cases hk1 : k.val = 1
          · have hr2 : r = ⟨2, by omega⟩ := Fin.ext (by dsimp [r]; rw [if_pos hk1])
            have hp1 : p - 1 = 0 := by dsimp [p]; rw [if_pos hk1]
            have hf0p : f0.val ⟨p - 1, hp_lt⟩ = false := by
              have : (⟨p - 1, hp_lt⟩ : Fin (m + 2)) = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext hp1
              rw [this]; exact f0.property
            rw [hf0p, Bool.xor_false]
            have hi_lt : i.val < m + 3 := i.isLt
            have hr_lt : r.val < m + 2 := by omega
            have hm1 : 1 ≤ m := by rw [hr2] at hri; dsimp at hri; omega
            have hcmpri := h.compat r i hrk hi hri
            have hri_1 := congrArg (fun (y : BZ2.obj m) => y.val ⟨1, by omega⟩) hcmpri
            rw [bz2_face_val_of_pos (n := m) ⟨r.val, hr_lt⟩ hr_pos (h.face i hi) ⟨1, by omega⟩,
                bz2_face_val_of_pos (n := m) ⟨i.val - 1, by omega⟩ (by dsimp; omega) fr ⟨1, by omega⟩] at hri_1
            have ha1 : (deltaFace (n := m) ⟨r.val, by omega⟩).fn ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
              apply Fin.ext
              change (if _ : 1 < r.val then (⟨1, by omega⟩ : Fin (m + 2)) else ⟨2, by omega⟩).val = 1
              rw [dif_pos (by rw [hr2]; dsimp; omega)]
            have hb1 : (deltaFace (n := m) ⟨i.val - 1, by omega⟩).fn ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
              apply Fin.ext
              change (if _ : 1 < i.val - 1 then (⟨1, by omega⟩ : Fin (m + 2)) else ⟨2, by omega⟩).val = 1
              rw [dif_pos (by rw [hr2] at hri; dsimp at hri; omega)]
            rw [ha1, hb1] at hri_1
            exact hri_1
          · have hr1 : r = ⟨1, by omega⟩ := Fin.ext (by dsimp [r]; rw [if_neg hk1]; rfl)
            have hp2 : p - 1 = 1 := by dsimp [p]; rw [if_neg hk1]
            have hm1 : 1 ≤ m := by
              have hne_ik : i.val ≠ k.val := fun heq => hi (Fin.ext heq)
              rw [hr1] at hri
              omega
            have h0i_1 := congrArg (fun (y : BZ2.obj m) => y.val ⟨1, by omega⟩) hcmp0i
            rw [bz2_face_zero_val (h.face i hi) ⟨1, by omega⟩,
                bz2_face_val_of_pos (n := m) ⟨i.val - 1, by omega⟩ (by dsimp; omega) f0 ⟨1, by omega⟩] at h0i_1
            have hi_lt : i.val < m + 3 := i.isLt
            have hr_lt : r.val < m + 2 := by omega
            have hcmpri := h.compat r i hrk hi hri
            have hri_1 := congrArg (fun (y : BZ2.obj m) => y.val ⟨1, by omega⟩) hcmpri
            rw [bz2_face_val_of_pos (n := m) ⟨r.val, hr_lt⟩ hr_pos (h.face i hi) ⟨1, by omega⟩,
                bz2_face_val_of_pos (n := m) ⟨i.val - 1, by omega⟩ (by dsimp; omega) fr ⟨1, by omega⟩] at hri_1
            have ha1 : (deltaFace (n := m) ⟨r.val, by omega⟩).fn ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
              apply Fin.ext
              change (if _ : 1 < r.val then (⟨1, by omega⟩ : Fin (m + 2)) else ⟨2, by omega⟩).val = 2
              rw [dif_neg (by rw [hr1]; dsimp; omega)]
            rw [ha1] at hri_1
            let w : Fin (m + 2) := (deltaFace (n := m) ⟨i.val - 1, by omega⟩).fn ⟨1, by omega⟩
            have hw_pos : 0 < w.val := by
              change 0 < (if _ : 1 < i.val - 1 then (⟨1, by omega⟩ : Fin (m + 2)) else ⟨2, by omega⟩).val
              split <;> dsimp <;> omega
            have hcmp0r := h.compat ⟨0, by omega⟩ r h0k hrk hr_pos
            have h0r_w := congrArg (fun (y : BZ2.obj m) => y.val ⟨w.val - 1, by omega⟩) hcmp0r
            rw [bz2_face_zero_val fr ⟨w.val - 1, by omega⟩] at h0r_w
            have hw_eq : (⟨w.val - 1 + 1, by omega⟩ : Fin (m + 2)) = w := Fin.ext (by dsimp; omega)
            rw [hw_eq] at h0r_w
            have h0r_rhs : (BZ2.map (deltaFace (n := m) ⟨r.val - 1, by omega⟩) f0).val ⟨w.val - 1, by omega⟩ =
                Bool.xor (f0.val w) (f0.val ⟨p - 1, hp_lt⟩) := by
              show Bool.xor (f0.val _) (f0.val _) = _
              have hx1 : (deltaFace (n := m) ⟨r.val - 1, by omega⟩).fn ⟨w.val - 1, by omega⟩ = w := by
                apply Fin.ext
                change (if _ : w.val - 1 < r.val - 1 then (⟨w.val - 1, by omega⟩ : Fin (m + 2))
                        else ⟨w.val - 1 + 1, by omega⟩).val = w.val
                rw [dif_neg (by rw [hr1]; dsimp; omega)]
                dsimp; omega
              have hx0 : (deltaFace (n := m) ⟨r.val - 1, by omega⟩).fn ⟨0, Nat.zero_lt_succ m⟩ =
                  ⟨p - 1, hp_lt⟩ := by
                apply Fin.ext
                change (if _ : 0 < r.val - 1 then (⟨0, by omega⟩ : Fin (m + 2)) else ⟨1, by omega⟩).val = p - 1
                rw [dif_neg (by rw [hr1]; dsimp; omega)]
                exact hp2.symm
              rw [hx1, hx0]
            rw [h0r_rhs] at h0r_w
            have hstep1 : (h.face i hi).val ⟨1, by omega⟩ =
                Bool.xor ((h.face i hi).val ⟨2, by omega⟩) (f0.val w) := by
              rw [← h0i_1, bool_xor_invol]
            rw [hstep1, hri_1]
            have hstep2 : fr.val w =
                Bool.xor (fr.val ⟨1, by omega⟩) (Bool.xor (f0.val w) (f0.val ⟨p - 1, hp_lt⟩)) := by
              rw [← h0r_w, bool_xor_comm (fr.val w), bool_xor_invol]
            rw [hstep2]
            cases fr.val ⟨1, by omega⟩ <;> cases f0.val w <;> cases f0.val ⟨p - 1, hp_lt⟩ <;> rfl
        have hdi_pos : 0 < ((deltaFace i).fn j).val := by
          change 0 < (if _ : j.val < i.val then (⟨j.val, by omega⟩ : Fin (m + 3))
                      else ⟨j.val + 1, by omega⟩).val
          split <;> dsimp <;> omega
        have hg_eval : g ((deltaFace i).fn j) =
            Bool.xor (fr.val ⟨1, by omega⟩)
              (Bool.xor (f0.val ⟨((deltaFace i).fn j).val - 1, by omega⟩) (f0.val ⟨p - 1, hp_lt⟩)) :=
          dif_neg (by omega)
        rw [hg_eval]
        have hstep : (h.face i hi).val j =
            Bool.xor ((h.face i hi).val ⟨1, by omega⟩) (f0.val ⟨((deltaFace i).fn j).val - 1, by omega⟩) := by
          rw [← h0i_j, bool_xor_comm ((h.face i hi).val j), bool_xor_invol]
        rw [hstep, hfi1]
        cases fr.val ⟨1, by omega⟩ <;>
        cases f0.val ⟨((deltaFace i).fn j).val - 1, by omega⟩ <;>
        cases f0.val ⟨p - 1, hp_lt⟩ <;> rfl

private theorem bz2_isKanComplex : IsKanComplex BZ2 := by
  constructor
  · intro _ x
    refine ⟨⟨fun _ => false, rfl⟩, fun _ _ => ?_⟩
    apply Subtype.ext
    funext j
    have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hj, x.property]
    rfl
  · intro m k h
    by_cases hk0 : k.val = 0
    · exact bz2_horn_case_k0 k hk0 h
    · exact bz2_horn_case_kpos k (by omega) h

private def bz2LoopParity (e : KanLoop BZ2 BZ2.basepoint) : Bool :=
  e.val.val ⟨1, by omega⟩

private def bz2Pi1Parity : KanPi1 BZ2 BZ2.basepoint → Bool :=
  Quot.lift bz2LoopParity (fun e₁ e₂ ⟨σ, h₂, h₁, h₀⟩ => by
    have h0v := congrArg (fun (y : BZ2.obj 1) => y.val ⟨1, by omega⟩) h₀
    have h1v := congrArg (fun (y : BZ2.obj 1) => y.val ⟨1, by omega⟩) h₁
    have h2v := congrArg (fun (y : BZ2.obj 1) => y.val ⟨1, by omega⟩) h₂
    rw [bz2_face_zero_val σ ⟨1, by omega⟩] at h0v
    rw [bz2_face_val_of_pos (n := 1) ⟨1, by omega⟩ (by decide) σ ⟨1, by omega⟩] at h1v
    rw [bz2_face_val_of_pos (n := 1) ⟨2, by omega⟩ (by decide) σ ⟨1, by omega⟩] at h2v
    have hs0 : (BZ2.map (sigmaDegen ⟨0, by omega⟩) BZ2.basepoint).val ⟨1, by omega⟩ = false := rfl
    rw [hs0] at h0v
    have h21 : σ.val ⟨2, by omega⟩ = σ.val ⟨1, by omega⟩ := bool_eq_of_xor_false h0v
    have hd1 : (deltaFace (n := 1) ⟨1, by omega⟩).fn ⟨1, by omega⟩ = ⟨2, by omega⟩ := rfl
    have hd2 : (deltaFace (n := 1) ⟨2, by omega⟩).fn ⟨1, by omega⟩ = ⟨1, by omega⟩ := rfl
    rw [hd1] at h1v
    rw [hd2] at h2v
    show e₁.val.val ⟨1, by omega⟩ = e₂.val.val ⟨1, by omega⟩
    rw [← h2v, ← h1v, h21])

private def bz2LoopFalse : KanLoop BZ2 BZ2.basepoint :=
  ⟨⟨fun _ => false, rfl⟩,
    ⟨Subtype.ext (funext fun j => by
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [hj]; rfl),
     Subtype.ext (funext fun j => by
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [hj]; rfl)⟩⟩

private def bz2LoopTrue : KanLoop BZ2 BZ2.basepoint :=
  ⟨⟨fun i => if i.val = 0 then false else true, rfl⟩,
    ⟨Subtype.ext (funext fun j => by
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [hj]; rfl),
     Subtype.ext (funext fun j => by
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [hj]; rfl)⟩⟩

private theorem bz2_pi1_nontrivial : ∃ a b : KanPi1 BZ2 BZ2.basepoint, a ≠ b := by
  refine ⟨Quot.mk _ bz2LoopFalse, Quot.mk _ bz2LoopTrue, fun heq => ?_⟩
  have h := congrArg bz2Pi1Parity heq
  exact Bool.false_ne_true h

/-! ### Section 2: Isomorphism `v*(Σ[1]/Σ₂) ≅ B(ℤ/2ℤ)` and non-contractibility -/

private lemma fin2_eq_one_swap (x : Fin 2) :
    (swapFin2 x == ⟨1, by omega⟩) = !(x == ⟨1, by omega⟩) := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl

private lemma bool_xor_not_both (a b : Bool) : Bool.xor (!a) (!b) = Bool.xor a b := by
  cases a <;> cases b <;> rfl

private def vStarSigma1ToBZ2 : SSetHom (vStar Sigma1ModSwap) BZ2 where
  app := fun n =>
    Quot.lift
      (fun f => ⟨fun i => Bool.xor (f i == ⟨1, by omega⟩) (f ⟨0, Nat.zero_lt_succ n⟩ == ⟨1, by omega⟩),
        Bool.xor_self _⟩)
      (fun f g h => by
        apply Subtype.ext
        funext i
        rw [h]
        show Bool.xor (f i == ⟨1, by omega⟩) (f ⟨0, Nat.zero_lt_succ n⟩ == ⟨1, by omega⟩) =
             Bool.xor (swapFin2 (f i) == ⟨1, by omega⟩)
                      (swapFin2 (f ⟨0, Nat.zero_lt_succ n⟩) == ⟨1, by omega⟩)
        rw [fin2_eq_one_swap, fin2_eq_one_swap, bool_xor_not_both])
  natural := fun {m _} α x => by
    induction x using Quot.ind with
    | _ f =>
      apply Subtype.ext
      funext i
      show Bool.xor (f (α.fn i) == ⟨1, by omega⟩)
                    (f (α.fn ⟨0, Nat.zero_lt_succ m⟩) == ⟨1, by omega⟩) =
           Bool.xor (Bool.xor (f (α.fn i) == ⟨1, by omega⟩) (f ⟨0, _⟩ == ⟨1, by omega⟩))
                    (Bool.xor (f (α.fn ⟨0, Nat.zero_lt_succ m⟩) == ⟨1, by omega⟩) (f ⟨0, _⟩ == ⟨1, by omega⟩))
      rw [bool_xor_cancel_right]

private def bz2ToVStarSigma1 : SSetHom BZ2 (vStar Sigma1ModSwap) where
  app := fun _ g =>
    Quot.mk _ (fun i => if g.val i then ⟨1, by omega⟩ else ⟨0, by omega⟩)
  natural := fun {m _} α g => by
    show Quot.mk _ (fun i => if Bool.xor (g.val (α.fn i)) (g.val (α.fn ⟨0, Nat.zero_lt_succ m⟩))
                             then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) =
         Quot.mk _ (fun i => if g.val (α.fn i) then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩)
    cases h0 : g.val (α.fn ⟨0, Nat.zero_lt_succ m⟩)
    · congr 1
      funext i
      rw [Bool.xor_false]
    · apply Eq.symm
      apply Quot.sound
      change (fun i => if Bool.xor (g.val (α.fn i)) true then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) =
             fun i => swapFin2 (if g.val (α.fn i) then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      funext i
      cases g.val (α.fn i) <;> rfl

private lemma bz2_iso_left :
    SSetHom.comp bz2ToVStarSigma1 vStarSigma1ToBZ2 = SSetHom.id BZ2 := by
  have h : (SSetHom.comp bz2ToVStarSigma1 vStarSigma1ToBZ2).app = (SSetHom.id BZ2).app := by
    funext n g
    apply Subtype.ext
    funext i
    show Bool.xor ((if g.val i then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) == ⟨1, by omega⟩)
                  ((if g.val ⟨0, Nat.zero_lt_succ n⟩ then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) ==
                    ⟨1, by omega⟩) = g.val i
    rw [g.property]
    cases g.val i <;> rfl
  exact (SSetHom.mk.injEq _ _ _ _).mpr h

private lemma bz2_iso_right :
    SSetHom.comp vStarSigma1ToBZ2 bz2ToVStarSigma1 = SSetHom.id (vStar Sigma1ModSwap) := by
  have h : (SSetHom.comp vStarSigma1ToBZ2 bz2ToVStarSigma1).app =
      (SSetHom.id (vStar Sigma1ModSwap)).app := by
    funext n x
    induction x using Quot.ind with
    | _ f =>
      show Quot.mk _ (fun i =>
        if Bool.xor (f i == ⟨1, by omega⟩) (f ⟨0, Nat.zero_lt_succ n⟩ == ⟨1, by omega⟩)
        then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) = Quot.mk _ f
      rcases hf0 : f ⟨0, Nat.zero_lt_succ n⟩ with ⟨v0, hv0⟩
      match v0, hv0 with
      | 0, _ =>
        congr 1
        funext i
        rcases hfi : f i with ⟨vi, hvi⟩
        match vi, hvi with
        | 0, _ => rfl
        | 1, _ => rfl
      | 1, _ =>
        apply Eq.symm
        apply Quot.sound
        change (fun i => if Bool.xor (f i == ⟨1, by omega⟩) (⟨1, by omega⟩ == (⟨1, by omega⟩ : Fin 2))
                         then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) =
               fun i => swapFin2 (f i)
        funext i
        rcases hfi : f i with ⟨vi, hvi⟩
        match vi, hvi with
        | 0, _ => rfl
        | 1, _ => rfl
  exact (SSetHom.mk.injEq _ _ _ _).mpr h

private lemma vStarSigma0_isKanComplex : IsKanComplex (vStar Sigma0) := by
  constructor
  · intro _ _; exact ⟨(), fun _ _ => rfl⟩
  · intro _ _ _; exact ⟨(), fun _ _ => rfl⟩

private lemma vStarSigma0_pi1_subsingleton (a b : KanPi1 (vStar Sigma0) ()) : a = b := by
  induction a using Quot.ind with
  | _ e₁ =>
    induction b using Quot.ind with
    | _ e₂ =>
      congr 1
      apply Subtype.ext
      rfl

/-! ### Section 3: General Model Category & Adjunction Lemmas -/

private lemma weq_of_iso {C : Cat} (M : ModelCategory C) {X Y : C.Obj}
    (f : C.Hom X Y) (g : C.Hom Y X)
    (hfg : C.comp f g = C.id X) (hgf : C.comp g f = C.id Y) : M.weq f := by
  apply M.weq_retract (g := C.id X)
  · exact ⟨C.id X, C.id X, g, f, C.id_comp _, hgf,
      by rw [C.id_comp]; exact hfg, by rw [C.id_comp]⟩
  · exact M.weq_id X

private lemma fib_of_iso_morph {C : Cat} (M : ModelCategory C) {A B X Y : C.Obj}
    (f : C.Hom A B) (g : C.Hom X Y)
    (i₁ : C.Hom A X) (r₁ : C.Hom X A) (i₂ : C.Hom B Y) (r₂ : C.Hom Y B)
    (h1 : C.comp i₁ r₁ = C.id A) (h2 : C.comp i₂ r₂ = C.id B)
    (hsq1 : C.comp f i₂ = C.comp i₁ g) (hsq2 : C.comp g r₂ = C.comp r₁ f)
    (hg : M.fib g) : M.fib f :=
  M.fib_retract ⟨i₁, r₁, i₂, r₂, h1, h2, hsq1, hsq2⟩ hg

private lemma weq_of_iso_morph {C : Cat} (M : ModelCategory C) {A B X Y : C.Obj}
    (f : C.Hom A B) (g : C.Hom X Y)
    (i₁ : C.Hom A X) (r₁ : C.Hom X A) (i₂ : C.Hom B Y) (r₂ : C.Hom Y B)
    (h1 : C.comp i₁ r₁ = C.id A) (h2 : C.comp i₂ r₂ = C.id B)
    (hsq1 : C.comp f i₂ = C.comp i₁ g) (hsq2 : C.comp g r₂ = C.comp r₁ f)
    (hg : M.weq g) : M.weq f :=
  M.weq_retract ⟨i₁, r₁, i₂, r₂, h1, h2, hsq1, hsq2⟩ hg

private lemma fib_of_rlp {C : Cat} (M : ModelCategory C) {X Y : C.Obj} (p : C.Hom X Y)
    (hrlp : ∀ {A B : C.Obj} (i : C.Hom A B), M.cof i → M.weq i → HasLLP C i p) :
    M.fib p := by
  rcases M.factor_acycCof_fib p with ⟨Z, j, q, hjc, hjw, hqf, hjq⟩
  have hsq : C.comp (C.id X) p = C.comp j q := by rw [C.id_comp, hjq]
  rcases hrlp j hjc hjw (C.id X) q hsq with ⟨r, hrj, hrp⟩
  exact M.fib_retract ⟨j, r, C.id Y, C.id Y, hrj, C.id_comp _,
    by rw [C.comp_id, hjq], by rw [C.comp_id, hrp]⟩ hqf

private lemma acycFib_of_rlp {C : Cat} (M : ModelCategory C) {X Y : C.Obj} (p : C.Hom X Y)
    (hrlp : ∀ {A B : C.Obj} (i : C.Hom A B), M.cof i → HasLLP C i p) :
    M.fib p ∧ M.weq p := by
  rcases M.factor_cof_acycFib p with ⟨Z, j, q, hjc, hqf, hqw, hjq⟩
  have hsq : C.comp (C.id X) p = C.comp j q := by rw [C.id_comp, hjq]
  rcases hrlp j hjc (C.id X) q hsq with ⟨r, hrj, hrp⟩
  have hret : IsRetract C p q :=
    ⟨j, r, C.id Y, C.id Y, hrj, C.id_comp _,
      by rw [C.comp_id, hjq], by rw [C.comp_id, hrp]⟩
  exact ⟨M.fib_retract hret hqf, M.weq_retract hret hqw⟩

private def adjToLeft {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) :
    D.Hom (L.obj X) Y :=
  D.comp (L.map g) (adj.counit Y)

private lemma adj_toRight_toLeft {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (g : C.Hom X (R.obj Y)) :
    adj.toRight (adjToLeft adj g) = g := by
  dsimp [Adjunction.toRight, adjToLeft]
  rw [R.map_comp, ← C.comp_assoc, ← adj.unit_nat g, C.comp_assoc, adj.right_triangle Y, C.comp_id]

private lemma adj_toLeft_toRight {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) :
    adjToLeft adj (adj.toRight f) = f := by
  dsimp [adjToLeft, Adjunction.toRight]
  rw [L.map_comp, D.comp_assoc, adj.counit_nat f, ← D.comp_assoc, adj.left_triangle X, D.id_comp]

private lemma adj_toRight_comp {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X₁ X₂ : C.Obj} {Y₁ Y₂ : D.Obj}
    (a : C.Hom X₁ X₂) (f : D.Hom (L.obj X₂) Y₁) (b : D.Hom Y₁ Y₂) :
    adj.toRight (D.comp (D.comp (L.map a) f) b) = C.comp (C.comp a (adj.toRight f)) (R.map b) := by
  dsimp [Adjunction.toRight]
  rw [R.map_comp, R.map_comp, ← C.comp_assoc, ← C.comp_assoc, ← adj.unit_nat a,
      C.comp_assoc, C.comp_assoc, ← C.comp_assoc a, ← C.comp_assoc, C.comp_assoc a]

private lemma adj_toLeft_comp {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X₁ X₂ : C.Obj} {Y₁ Y₂ : D.Obj}
    (a : C.Hom X₁ X₂) (g : C.Hom X₂ (R.obj Y₁)) (b : D.Hom Y₁ Y₂) :
    adjToLeft adj (C.comp (C.comp a g) (R.map b)) = D.comp (D.comp (L.map a) (adjToLeft adj g)) b := by
  dsimp [adjToLeft]
  rw [L.map_comp, L.map_comp, D.comp_assoc, D.comp_assoc, adj.counit_nat b,
      ← D.comp_assoc (L.map a), ← D.comp_assoc (D.comp (L.map a) (L.map g)), D.comp_assoc (L.map a)]

private lemma adj_llp_iff {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {A B : C.Obj} {X Y : D.Obj}
    (i : C.Hom A B) (p : D.Hom X Y) :
    HasLLP D (L.map i) p ↔ HasLLP C i (R.map p) := by
  constructor
  · intro hL u v hsq
    have hsqD : D.comp (adjToLeft adj u) p = D.comp (L.map i) (adjToLeft adj v) := by
      have h1 := adj_toLeft_comp adj (C.id A) u p
      have h2 := adj_toLeft_comp adj i v (D.id Y)
      rw [C.id_comp, L.map_id, D.id_comp] at h1
      rw [R.map_id, C.comp_id, D.comp_id] at h2
      rw [← h1, ← h2, hsq]
    rcases hL (adjToLeft adj u) (adjToLeft adj v) hsqD with ⟨h, hhi, hhp⟩
    refine ⟨adj.toRight h, ?_, ?_⟩
    · have hc := adj_toRight_comp adj i h (D.id X)
      rw [D.comp_id, R.map_id, C.comp_id] at hc
      rw [← hc, hhi, adj_toRight_toLeft]
    · have hc := adj_toRight_comp adj (C.id B) h p
      rw [L.map_id, D.id_comp, C.id_comp] at hc
      rw [← hc, hhp, adj_toRight_toLeft]
  · intro hR u v hsq
    have hsqC : C.comp (adj.toRight u) (R.map p) = C.comp i (adj.toRight v) := by
      have h1 := adj_toRight_comp adj (C.id A) u p
      have h2 := adj_toRight_comp adj i v (D.id Y)
      rw [L.map_id, D.id_comp, C.id_comp] at h1
      rw [D.comp_id, R.map_id, C.comp_id] at h2
      rw [← h1, ← h2, hsq]
    rcases hR (adj.toRight u) (adj.toRight v) hsqC with ⟨h, hhi, hhp⟩
    refine ⟨adjToLeft adj h, ?_, ?_⟩
    · have hc := adj_toLeft_comp adj i h (D.id X)
      rw [R.map_id, C.comp_id, D.comp_id] at hc
      rw [← hc, hhi, adj_toLeft_toRight]
    · have hc := adj_toLeft_comp adj (C.id B) h p
      rw [C.id_comp, L.map_id, D.id_comp] at hc
      rw [← hc, hhp, adj_toLeft_toRight]

private lemma rightQuillen_of_leftQuillen {C D : Cat} (M : ModelCategory C) (N : ModelCategory D)
    {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    (hLQ : IsLeftQuillen M N L R adj) :
    (∀ {X Y : D.Obj} (p : D.Hom X Y), N.fib p → M.fib (R.map p)) ∧
    (∀ {X Y : D.Obj} (p : D.Hom X Y), N.fib p → N.weq p → M.fib (R.map p) ∧ M.weq (R.map p)) := by
  constructor
  · intro X Y p hpf
    apply fib_of_rlp M
    intro A B i hic hiw
    rw [← adj_llp_iff adj]
    have hL := hLQ.2 i hic hiw
    exact N.llp_acycCof_fib hL.1 hL.2 hpf
  · intro X Y p hpf hpw
    apply acycFib_of_rlp M
    intro A B i hic
    rw [← adj_llp_iff adj]
    exact N.llp_cof_acycFib (hLQ.1 i hic) hpf hpw

private lemma leftQuillen_of_rightQuillen {C D : Cat} (M : ModelCategory C) (N : ModelCategory D)
    {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    (hRfib : ∀ {X Y : D.Obj} (p : D.Hom X Y), N.fib p → M.fib (R.map p))
    (hRacyc : ∀ {X Y : D.Obj} (p : D.Hom X Y), N.fib p → N.weq p → M.fib (R.map p) ∧ M.weq (R.map p)) :
    IsLeftQuillen M N L R adj := by
  constructor
  · intro X Y f hfc
    apply N.cof_of_llp
    intro A B p hpf hpw
    rw [adj_llp_iff adj]
    have hR := hRacyc p hpf hpw
    exact M.llp_cof_acycFib hfc hR.1 hR.2
  · intro X Y f hfc hfw
    apply N.acycCof_of_llp
    intro A B p hpf
    rw [adj_llp_iff adj]
    exact M.llp_acycCof_fib hfc hfw (hRfib p hpf)

private def compAdjunction {C D E : Cat}
    {L₁ : Functor C D} {R₁ : Functor D C} (adj₁ : Adjunction L₁ R₁)
    {L₂ : Functor D E} {R₂ : Functor E D} (adj₂ : Adjunction L₂ R₂) :
    Adjunction (compFunctor L₁ L₂) (compFunctor R₂ R₁) where
  unit := fun X => C.comp (adj₁.unit X) (R₁.map (adj₂.unit (L₁.obj X)))
  counit := fun Z => E.comp (L₂.map (adj₁.counit (R₂.obj Z))) (adj₂.counit Z)
  unit_nat := fun f => by
    dsimp [compFunctor]
    rw [← C.comp_assoc, adj₁.unit_nat f, C.comp_assoc, C.comp_assoc,
        ← R₁.map_comp, adj₂.unit_nat (L₁.map f), R₁.map_comp]
  counit_nat := fun g => by
    dsimp [compFunctor]
    rw [← E.comp_assoc, ← L₂.map_comp, adj₁.counit_nat (R₂.map g), L₂.map_comp,
        E.comp_assoc, adj₂.counit_nat g, ← E.comp_assoc]
  left_triangle := fun X => by
    dsimp [compFunctor]
    rw [L₁.map_comp, L₂.map_comp, E.comp_assoc, ← E.comp_assoc (L₂.map (L₁.map (R₁.map _))),
        ← L₂.map_comp, adj₁.counit_nat (adj₂.unit (L₁.obj X)),
        ← E.comp_assoc (L₂.map (L₁.map (adj₁.unit X))), L₂.map_comp,
        ← E.comp_assoc (L₂.map (L₁.map (adj₁.unit X))), ← L₂.map_comp, adj₁.left_triangle X,
        L₂.map_id, E.id_comp, adj₂.left_triangle (L₁.obj X)]
  right_triangle := fun Z => by
    dsimp [compFunctor]
    rw [R₂.map_comp, R₁.map_comp, C.comp_assoc, ← C.comp_assoc (R₁.map (adj₂.unit (L₁.obj (R₁.obj (R₂.obj Z))))),
        ← R₁.map_comp, ← adj₂.unit_nat (adj₁.counit (R₂.obj Z)), R₁.map_comp,
        ← C.comp_assoc (adj₁.unit _), ← C.comp_assoc (adj₁.unit _), adj₁.right_triangle (R₂.obj Z),
        C.id_comp, ← R₁.map_comp, adj₂.right_triangle Z, R₁.map_id]

private lemma natIso_inv_natural {C D : Cat} {F G : Functor C D} (α : NatIso F G)
    {X Y : C.Obj} (f : C.Hom X Y) :
    D.comp (α.inv X) (F.map f) = D.comp (G.map f) (α.inv Y) := by
  have h1 : D.comp (α.inv X) (D.comp (F.map f) (D.comp (α.hom Y) (α.inv Y))) =
      D.comp (α.inv X) (F.map f) := by
    rw [α.hom_inv Y, D.comp_id]
  have h2 : D.comp (α.inv X) (D.comp (F.map f) (D.comp (α.hom Y) (α.inv Y))) =
      D.comp (G.map f) (α.inv Y) := by
    rw [← D.comp_assoc (F.map f), α.natural f, D.comp_assoc (α.hom X),
        ← D.comp_assoc (α.inv X), α.inv_hom X, D.id_comp]
  exact h1.symm.trans h2

private def leftAdjointIso {C D : Cat}
    {L₁ L₂ : Functor C D} {R₁ R₂ : Functor D C}
    (adj₁ : Adjunction L₁ R₁) (adj₂ : Adjunction L₂ R₂)
    (α : NatIso R₁ R₂) : NatIso L₁ L₂ where
  hom := fun X => adjToLeft adj₁ (C.comp (adj₂.unit X) (α.inv (L₂.obj X)))
  inv := fun X => adjToLeft adj₂ (C.comp (adj₁.unit X) (α.hom (L₁.obj X)))
  hom_inv := fun X => by
    have h1 : adj₁.toRight (D.comp (adjToLeft adj₁ (C.comp (adj₂.unit X) (α.inv (L₂.obj X))))
        (adjToLeft adj₂ (C.comp (adj₁.unit X) (α.hom (L₁.obj X))))) =
        adj₁.toRight (D.id (L₁.obj X)) := by
      have hL : D.comp (adjToLeft adj₁ (C.comp (adj₂.unit X) (α.inv (L₂.obj X))))
          (adjToLeft adj₂ (C.comp (adj₁.unit X) (α.hom (L₁.obj X)))) =
          adjToLeft adj₁ (C.comp (C.comp (adj₂.unit X) (α.inv (L₂.obj X)))
            (R₁.map (adjToLeft adj₂ (C.comp (adj₁.unit X) (α.hom (L₁.obj X)))))) := by
        have hc := adj_toLeft_comp adj₁ (C.id X) (C.comp (adj₂.unit X) (α.inv (L₂.obj X)))
          (adjToLeft adj₂ (C.comp (adj₁.unit X) (α.hom (L₁.obj X))))
        rw [C.id_comp, L₁.map_id, D.id_comp] at hc
        exact hc.symm
      rw [hL, adj_toRight_toLeft]
      have hnat_inv : C.comp (α.inv (L₂.obj X))
          (R₁.map (adjToLeft adj₂ (C.comp (adj₁.unit X) (α.hom (L₁.obj X))))) =
          C.comp (R₂.map (adjToLeft adj₂ (C.comp (adj₁.unit X) (α.hom (L₁.obj X)))))
            (α.inv (L₁.obj X)) :=
        natIso_inv_natural α (adjToLeft adj₂ (C.comp (adj₁.unit X) (α.hom (L₁.obj X))))
      rw [C.comp_assoc, hnat_inv, ← C.comp_assoc]
      have htr : C.comp (adj₂.unit X)
          (R₂.map (adjToLeft adj₂ (C.comp (adj₁.unit X) (α.hom (L₁.obj X))))) =
          C.comp (adj₁.unit X) (α.hom (L₁.obj X)) := adj_toRight_toLeft adj₂ _
      rw [htr, C.comp_assoc, α.hom_inv, C.comp_id]
      dsimp [Adjunction.toRight]
      rw [R₁.map_id, C.comp_id]
    have h2 := congrArg (adjToLeft adj₁) h1
    rw [adj_toLeft_toRight, adj_toLeft_toRight] at h2
    exact h2
  inv_hom := fun X => by
    have h1 : adj₂.toRight (D.comp (adjToLeft adj₂ (C.comp (adj₁.unit X) (α.hom (L₁.obj X))))
        (adjToLeft adj₁ (C.comp (adj₂.unit X) (α.inv (L₂.obj X))))) =
        adj₂.toRight (D.id (L₂.obj X)) := by
      have hL : D.comp (adjToLeft adj₂ (C.comp (adj₁.unit X) (α.hom (L₁.obj X))))
          (adjToLeft adj₁ (C.comp (adj₂.unit X) (α.inv (L₂.obj X)))) =
          adjToLeft adj₂ (C.comp (C.comp (adj₁.unit X) (α.hom (L₁.obj X)))
            (R₂.map (adjToLeft adj₁ (C.comp (adj₂.unit X) (α.inv (L₂.obj X)))))) := by
        have hc := adj_toLeft_comp adj₂ (C.id X) (C.comp (adj₁.unit X) (α.hom (L₁.obj X)))
          (adjToLeft adj₁ (C.comp (adj₂.unit X) (α.inv (L₂.obj X))))
        rw [C.id_comp, L₂.map_id, D.id_comp] at hc
        exact hc.symm
      rw [hL, adj_toRight_toLeft]
      rw [C.comp_assoc, ← α.natural, ← C.comp_assoc]
      have htr : C.comp (adj₁.unit X)
          (R₁.map (adjToLeft adj₁ (C.comp (adj₂.unit X) (α.inv (L₂.obj X))))) =
          C.comp (adj₂.unit X) (α.inv (L₂.obj X)) := adj_toRight_toLeft adj₁ _
      rw [htr, C.comp_assoc, α.inv_hom, C.comp_id]
      dsimp [Adjunction.toRight]
      rw [R₂.map_id, C.comp_id]
    have h2 := congrArg (adjToLeft adj₂) h1
    rw [adj_toLeft_toRight, adj_toLeft_toRight] at h2
    exact h2
  natural := fun {X Y} f => by
    have h1 : adj₁.toRight (D.comp (L₁.map f) (adjToLeft adj₁ (C.comp (adj₂.unit Y) (α.inv (L₂.obj Y))))) =
        adj₁.toRight (D.comp (adjToLeft adj₁ (C.comp (adj₂.unit X) (α.inv (L₂.obj X)))) (L₂.map f)) := by
      have hL1 := adj_toRight_comp adj₁ f (adjToLeft adj₁ (C.comp (adj₂.unit Y) (α.inv (L₂.obj Y)))) (D.id (L₂.obj Y))
      rw [D.comp_id, R₁.map_id, C.comp_id, adj_toRight_toLeft] at hL1
      have hL2 := adj_toRight_comp adj₁ (C.id X) (adjToLeft adj₁ (C.comp (adj₂.unit X) (α.inv (L₂.obj X)))) (L₂.map f)
      rw [L₁.map_id, D.id_comp, C.id_comp, adj_toRight_toLeft] at hL2
      rw [hL1, hL2]
      have hnat_inv : C.comp (α.inv (L₂.obj X)) (R₁.map (L₂.map f)) =
          C.comp (R₂.map (L₂.map f)) (α.inv (L₂.obj Y)) :=
        natIso_inv_natural α (L₂.map f)
      rw [C.comp_assoc, hnat_inv, ← C.comp_assoc, adj₂.unit_nat f, C.comp_assoc]
    have h2 := congrArg (adjToLeft adj₁) h1
    rw [adj_toLeft_toRight, adj_toLeft_toRight] at h2
    exact h2

private lemma leftQuillenEquiv_reflects_weq {C D : Cat} (M : ModelCategory C) (N : ModelCategory D)
    {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    (hQE : IsQuillenEquivalence M N L R adj)
    {X Y : C.Obj} (hXc : IsCofibrant M X) (hYc : IsCofibrant M Y)
    (f : C.Hom X Y) (hLf : N.weq (L.map f)) : M.weq f := by
  rcases N.factor_acycCof_fib (N.toTerm (L.obj Y)) with ⟨Z, j, q, _, hjw, hqf, _⟩
  have hZf : IsFibrant N Z := by
    show N.fib (N.toTerm Z)
    rw [← N.toTerm_uniq Z q]
    exact hqf
  have hj_adj : M.weq (adj.toRight j) := (hQE.2 Y Z hYc hZf j).mp hjw
  have hcomp_w : N.weq (D.comp (L.map f) j) := N.weq_comp hLf hjw
  have hcomp_adj : M.weq (adj.toRight (D.comp (L.map f) j)) :=
    (hQE.2 X Z hXc hZf (D.comp (L.map f) j)).mp hcomp_w
  have hrel : adj.toRight (D.comp (L.map f) j) = C.comp f (adj.toRight j) := by
    have hc := adj_toRight_comp adj f j (D.id Z)
    rw [D.comp_id, R.map_id, C.comp_id] at hc
    exact hc
  rw [hrel] at hcomp_adj
  exact M.weq_of_comp_left hcomp_adj hj_adj

/-! ### Section 4: Coproducts in `σSet` and Ken Brown's Lemma -/

private def sigmaCoprod (X Y : SigmaSet) : SigmaSet where
  obj := fun n => Sum (X.obj n) (Y.obj n)
  map := fun α => Sum.map (X.map α) (Y.map α)
  map_id := fun s => by
    cases s with
    | inl x => exact congrArg Sum.inl (X.map_id x)
    | inr y => exact congrArg Sum.inr (Y.map_id y)
  map_comp := fun f g s => by
    cases s with
    | inl x => exact congrArg Sum.inl (X.map_comp f g x)
    | inr y => exact congrArg Sum.inr (Y.map_comp f g y)

private def sigmaInl (X Y : SigmaSet) : SigmaSetHom X (sigmaCoprod X Y) where
  app := fun _ => Sum.inl
  natural := fun _ _ => rfl

private def sigmaInr (X Y : SigmaSet) : SigmaSetHom Y (sigmaCoprod X Y) where
  app := fun _ => Sum.inr
  natural := fun _ _ => rfl

private def sigmaCoprodDesc {X Y Z : SigmaSet} (f : SigmaSetHom X Z) (g : SigmaSetHom Y Z) :
    SigmaSetHom (sigmaCoprod X Y) Z where
  app := fun n => Sum.elim (f.app n) (g.app n)
  natural := fun α s => by
    cases s with
    | inl x => exact f.natural α x
    | inr y => exact g.natural α y

private lemma sigmaInl_cof (M : ModelCategory sigmaSetCat) {X Y : SigmaSet}
    (hYc : IsCofibrant M Y) : M.cof (sigmaInl X Y) := by
  apply M.cof_of_llp
  intro E B p hpf hpw u v hsq
  have hsqY : sigmaSetCat.comp (M.fromInit E) p =
      sigmaSetCat.comp (M.fromInit Y) (sigmaSetCat.comp (sigmaInr X Y) v) := by
    rw [M.fromInit_uniq B (sigmaSetCat.comp (M.fromInit E) p),
        M.fromInit_uniq B (sigmaSetCat.comp (M.fromInit Y) _)]
  rcases M.llp_cof_acycFib hYc hpf hpw (M.fromInit E) (sigmaSetCat.comp (sigmaInr X Y) v) hsqY with
    ⟨h₂, _, h₂p⟩
  refine ⟨sigmaCoprodDesc u h₂, rfl, ?_⟩
  have hfun : (SigmaSetHom.comp (sigmaCoprodDesc u h₂) p).app = v.app := by
    funext n s
    cases s with
    | inl x => exact congrArg (fun (k : SigmaSetHom X B) => k.app n x) hsq
    | inr y => exact congrArg (fun (k : SigmaSetHom Y B) => k.app n y) h₂p
  exact (SigmaSetHom.mk.injEq _ _ _ _).mpr hfun

private lemma sigmaInr_cof (M : ModelCategory sigmaSetCat) {X Y : SigmaSet}
    (hXc : IsCofibrant M X) : M.cof (sigmaInr X Y) := by
  apply M.cof_of_llp
  intro E B p hpf hpw u v hsq
  have hsqX : sigmaSetCat.comp (M.fromInit E) p =
      sigmaSetCat.comp (M.fromInit X) (sigmaSetCat.comp (sigmaInl X Y) v) := by
    rw [M.fromInit_uniq B (sigmaSetCat.comp (M.fromInit E) p),
        M.fromInit_uniq B (sigmaSetCat.comp (M.fromInit X) _)]
  rcases M.llp_cof_acycFib hXc hpf hpw (M.fromInit E) (sigmaSetCat.comp (sigmaInl X Y) v) hsqX with
    ⟨h₁, _, h₁p⟩
  refine ⟨sigmaCoprodDesc h₁ u, rfl, ?_⟩
  have hfun : (SigmaSetHom.comp (sigmaCoprodDesc h₁ u) p).app = v.app := by
    funext n s
    cases s with
    | inl x => exact congrArg (fun (k : SigmaSetHom X B) => k.app n x) h₁p
    | inr y => exact congrArg (fun (k : SigmaSetHom Y B) => k.app n y) hsq
  exact (SigmaSetHom.mk.injEq _ _ _ _).mpr hfun

private lemma ken_brown_sigma {D : Cat} (M : ModelCategory sigmaSetCat) (N : ModelCategory D)
    (F : Functor sigmaSetCat D)
    (hacyc : ∀ {A B : SigmaSet} (i : SigmaSetHom A B), M.cof i → M.weq i → N.weq (F.map i))
    {A B : SigmaSet} (hAc : IsCofibrant M A) (hBc : IsCofibrant M B)
    (f : SigmaSetHom A B) (hfw : M.weq f) : N.weq (F.map f) := by
  rcases M.factor_cof_acycFib (sigmaCoprodDesc f (SigmaSetHom.id B)) with
    ⟨C, q, p, hqc, _, hpw, hqp⟩
  have hqA_eq : sigmaSetCat.comp (sigmaSetCat.comp (sigmaInl A B) q) p = f :=
    congrArg (sigmaSetCat.comp (sigmaInl A B)) hqp
  have hqB_eq : sigmaSetCat.comp (sigmaSetCat.comp (sigmaInr A B) q) p = sigmaSetCat.id B :=
    congrArg (sigmaSetCat.comp (sigmaInr A B)) hqp
  have hqA_cof : M.cof (sigmaSetCat.comp (sigmaInl A B) q) :=
    M.cof_comp (sigmaInl_cof M hBc) hqc
  have hqB_cof : M.cof (sigmaSetCat.comp (sigmaInr A B) q) :=
    M.cof_comp (sigmaInr_cof M hAc) hqc
  have hqA_weq : M.weq (sigmaSetCat.comp (sigmaInl A B) q) :=
    M.weq_of_comp_left (by rw [hqA_eq]; exact hfw) hpw
  have hqB_weq : M.weq (sigmaSetCat.comp (sigmaInr A B) q) :=
    M.weq_of_comp_left (by rw [hqB_eq]; exact M.weq_id B) hpw
  have hFqA : N.weq (F.map (sigmaSetCat.comp (sigmaInl A B) q)) := hacyc _ hqA_cof hqA_weq
  have hFqB : N.weq (F.map (sigmaSetCat.comp (sigmaInr A B) q)) := hacyc _ hqB_cof hqB_weq
  have hFp_comp_B : D.comp (F.map (sigmaSetCat.comp (sigmaInr A B) q)) (F.map p) = D.id (F.obj B) :=
    (F.map_comp (sigmaSetCat.comp (sigmaInr A B) q) p).symm.trans
      ((congrArg F.map hqB_eq).trans (F.map_id B))
  have hFp : N.weq (F.map p) :=
    N.weq_of_comp_right (hFp_comp_B.symm ▸ N.weq_id (F.obj B)) hFqB
  have hFf_eq : D.comp (F.map (sigmaSetCat.comp (sigmaInl A B) q)) (F.map p) = F.map f :=
    (F.map_comp (sigmaSetCat.comp (sigmaInl A B) q) p).symm.trans (congrArg F.map hqA_eq)
  exact hFf_eq ▸ N.weq_comp hFqA hFp

/-! ### Section 5: Proof of Questions 1, 3, and 2 of MO-323801 -/

private lemma vUnit_weq (kq : KanQuillenStructure) (can : CanonicalSigmaStructure kq) (A : SSet) :
    kq.model.weq (vUnit A) := by
  rcases can.model.factor_acycCof_fib (can.model.toTerm (vShriek A)) with ⟨Z, r, q, _, hrw, hqf, _⟩
  have hZf : IsFibrant can.model Z := by
    show can.model.fib (can.model.toTerm Z)
    rw [← can.model.toTerm_uniq Z q]
    exact hqf
  have hvr : kq.model.weq (vStarMap r) := (can.weq_iff r).mp hrw
  have hadj : kq.model.weq (vAdjunction.toRight r) :=
    (can.v_quillen_equiv.2 A Z (kq.all_cofibrant A) hZf r).mp hrw
  exact kq.model.weq_of_comp_left hadj hvr

private lemma vCounit_weq (kq : KanQuillenStructure) (can : CanonicalSigmaStructure kq)
    (X : SigmaSet) : can.model.weq (vCounit X) := by
  rw [can.weq_iff]
  have htri : sSetCat.comp (vUnit (vStar X)) (vStarMap (vCounit X)) = sSetCat.id (vStar X) :=
    vAdjunction.right_triangle X
  have hcomp : kq.model.weq (sSetCat.comp (vUnit (vStar X)) (vStarMap (vCounit X))) :=
    htri.symm ▸ kq.model.weq_id (vStar X)
  exact kq.model.weq_of_comp_right hcomp (vUnit_weq kq can (vStar X))

private lemma natReal_leftQuillen (kq : KanQuillenStructure) (can : CanonicalSigmaStructure kq)
    (setup : NaturalRealizationSetup kq) :
    IsLeftQuillen can.model setup.serre setup.natReal setup.symSing setup.natAdj := by
  have hSingRQ := rightQuillen_of_leftQuillen kq.model setup.serre setup.classicalAdj setup.classicalQE.1
  apply leftQuillen_of_rightQuillen can.model setup.serre setup.natAdj
  · intro X Y p hpf
    have hsf := hSingRQ.1 p hpf
    have hnat_inv : sSetCat.comp (setup.classicalSing.map p) (setup.singCompat.inv Y) =
        sSetCat.comp (setup.singCompat.inv X) (vStarMap (setup.symSing.map p)) :=
      (natIso_inv_natural setup.singCompat p).symm
    exact (can.fib_iff (setup.symSing.map p)).mpr
      (fib_of_iso_morph kq.model (vStarMap (setup.symSing.map p)) (setup.classicalSing.map p)
        (setup.singCompat.hom X) (setup.singCompat.inv X)
        (setup.singCompat.hom Y) (setup.singCompat.inv Y)
        (setup.singCompat.hom_inv X) (setup.singCompat.hom_inv Y)
        (setup.singCompat.natural p) hnat_inv hsf)
  · intro X Y p hpf hpw
    have hsf := hSingRQ.2 p hpf hpw
    have hnat_inv : sSetCat.comp (setup.classicalSing.map p) (setup.singCompat.inv Y) =
        sSetCat.comp (setup.singCompat.inv X) (vStarMap (setup.symSing.map p)) :=
      (natIso_inv_natural setup.singCompat p).symm
    exact ⟨(can.fib_iff (setup.symSing.map p)).mpr
        (fib_of_iso_morph kq.model _ _ (setup.singCompat.hom X) (setup.singCompat.inv X)
          (setup.singCompat.hom Y) (setup.singCompat.inv Y)
          (setup.singCompat.hom_inv X) (setup.singCompat.hom_inv Y)
          (setup.singCompat.natural p) hnat_inv hsf.1),
      (can.weq_iff (setup.symSing.map p)).mpr
        (weq_of_iso_morph kq.model _ _ (setup.singCompat.hom X) (setup.singCompat.inv X)
          (setup.singCompat.hom Y) (setup.singCompat.inv Y)
          (setup.singCompat.hom_inv X) (setup.singCompat.hom_inv Y)
          (setup.singCompat.natural p) hnat_inv hsf.2)⟩

private lemma vShriek_init_empty (kq : KanQuillenStructure) :
    ∀ (n : Nat), (vShriek kq.model.init).obj n → False := by
  let emptyS : SSet :=
    { obj := fun _ => PEmpty
      map := fun _ e => nomatch e
      map_id := fun e => nomatch e
      map_comp := fun _ _ e => nomatch e }
  intro n z
  induction z using Quot.ind with
  | _ g =>
    exact PEmpty.elim ((kq.model.fromInit emptyS).app g.deg g.val)

private lemma question1_yes (kq : KanQuillenStructure) (can : CanonicalSigmaStructure kq)
    (setup : NaturalRealizationSetup kq) :
    IsQuillenEquivalence can.model setup.serre setup.natReal setup.symSing setup.natAdj := by
  have hLQ := natReal_leftQuillen kq can setup
  refine ⟨hLQ, fun X Y hXc hYf f => ?_⟩
  let compAdj := compAdjunction vAdjunction setup.natAdj
  let θ : NatIso (compFunctor vShriekFunctor setup.natReal) setup.classicalReal :=
    leftAdjointIso compAdj setup.classicalAdj setup.singCompat
  have hvInit_cof : IsCofibrant can.model (vShriek kq.model.init) := by
    apply can.model.cof_of_llp
    intro E B p _ _ u v _
    let h : SigmaSetHom (vShriek kq.model.init) E :=
      { app := fun n z => False.elim (vShriek_init_empty kq n z)
        natural := fun _ z => False.elim (vShriek_init_empty kq _ z) }
    refine ⟨h, ?_, ?_⟩
    · exact can.model.fromInit_uniq E (sigmaSetCat.comp (can.model.fromInit _) h) |>.trans
        (can.model.fromInit_uniq E u).symm
    · have hfun : (SigmaSetHom.comp h p).app = v.app := by
        funext n z; exact False.elim (vShriek_init_empty kq n z)
      exact (SigmaSetHom.mk.injEq _ _ _ _).mpr hfun
  have hvX_cof : IsCofibrant can.model (vShriek (vStar X)) := by
    have hc := can.v_quillen_equiv.1.1 (kq.model.fromInit (vStar X)) (kq.all_cofibrant (vStar X))
    have hcomp := can.model.cof_comp hvInit_cof hc
    have heq := can.model.fromInit_uniq (vShriek (vStar X)) (sigmaSetCat.comp (can.model.fromInit (vShriek kq.model.init)) (vShriekFunctor.map (kq.model.fromInit (vStar X))))
    show can.model.cof (can.model.fromInit (vShriek (vStar X)))
    exact heq ▸ hcomp
  have hEpsW : setup.serre.weq (setup.natReal.map (vCounit X)) :=
    ken_brown_sigma can.model setup.serre setup.natReal
      (fun i hic hiw => (hLQ.2 i hic hiw).2) hvX_cof hXc (vCounit X) (vCounit_weq kq can X)
  have hThetaW : setup.serre.weq (θ.inv (vStar X)) :=
    weq_of_iso setup.serre (θ.inv (vStar X)) (θ.hom (vStar X)) (θ.inv_hom (vStar X)) (θ.hom_inv (vStar X))
  let h : setup.topCat.Hom (setup.natReal.obj (vShriek (vStar X))) Y :=
    setup.topCat.comp (setup.natReal.map (vCounit X)) f
  let g : setup.topCat.Hom (setup.classicalReal.obj (vStar X)) Y :=
    setup.topCat.comp (θ.inv (vStar X)) h
  have hAdjEq : setup.classicalAdj.toRight g =
      sSetCat.comp (vStarMap (setup.natAdj.toRight f)) (setup.singCompat.hom Y) := by
    have hstep1 : setup.classicalAdj.toRight g =
        sSetCat.comp (compAdj.toRight h) (setup.singCompat.hom Y) := by
      have hc1 : setup.classicalAdj.toRight g =
          sSetCat.comp (setup.classicalAdj.toRight (θ.inv (vStar X))) (setup.classicalSing.map h) := by
        have hc := adj_toRight_comp setup.classicalAdj (sSetCat.id (vStar X)) (θ.inv (vStar X)) h
        have hmid := setup.classicalReal.map_id (vStar X)
        rw [hmid, setup.topCat.id_comp] at hc
        exact hc
      have hθ : setup.classicalAdj.toRight (θ.inv (vStar X)) =
          sSetCat.comp (compAdj.unit (vStar X)) (setup.singCompat.hom (setup.natReal.obj (vShriek (vStar X)))) :=
        adj_toRight_toLeft setup.classicalAdj _
      have hnat : sSetCat.comp (vStarMap (setup.symSing.map h)) (setup.singCompat.hom Y) =
          sSetCat.comp (setup.singCompat.hom (setup.natReal.obj (vShriek (vStar X)))) (setup.classicalSing.map h) :=
        setup.singCompat.natural h
      exact hc1.trans ((congrArg (fun k => sSetCat.comp k (setup.classicalSing.map h)) hθ).trans
        (congrArg (fun k => sSetCat.comp (compAdj.unit (vStar X)) k) hnat.symm))
    have hstep2 : compAdj.toRight h = vStarMap (setup.natAdj.toRight f) := by
      have hc : setup.natAdj.toRight h = sigmaSetCat.comp (vCounit X) (setup.natAdj.toRight f) := by
        have hc0 := adj_toRight_comp setup.natAdj (vCounit X) f (setup.topCat.id Y)
        rw [setup.topCat.comp_id, setup.symSing.map_id] at hc0
        exact hc0
      have htri : sSetCat.comp (vUnit (vStar X)) (vStarMap (vCounit X)) = sSetCat.id (vStar X) :=
        vAdjunction.right_triangle X
      change sSetCat.comp (vUnit (vStar X)) (vStarMap (setup.natAdj.toRight h)) =
             vStarMap (setup.natAdj.toRight f)
      exact (congrArg (fun k => sSetCat.comp (vUnit (vStar X)) (vStarMap k)) hc).trans
        (congrArg (fun k => sSetCat.comp k (vStarMap (setup.natAdj.toRight f))) htri)
    exact hstep1.trans (congrArg (fun k => sSetCat.comp k (setup.singCompat.hom Y)) hstep2)
  have hSingIsoW : kq.model.weq (setup.singCompat.hom Y) :=
    weq_of_iso kq.model (setup.singCompat.hom Y) (setup.singCompat.inv Y) (setup.singCompat.hom_inv Y) (setup.singCompat.inv_hom Y)
  constructor
  · intro hfw
    have hhw : setup.serre.weq h := setup.serre.weq_comp hEpsW hfw
    have hgw : setup.serre.weq g := setup.serre.weq_comp hThetaW hhw
    have hgwR : kq.model.weq (setup.classicalAdj.toRight g) :=
      (setup.classicalQE.2 (vStar X) Y (kq.all_cofibrant (vStar X)) hYf g).mp hgw
    rw [hAdjEq] at hgwR
    exact (can.weq_iff (setup.natAdj.toRight f)).mpr (kq.model.weq_of_comp_left hgwR hSingIsoW)
  · intro hRfW
    have hRfW' : kq.model.weq (vStarMap (setup.natAdj.toRight f)) :=
      (can.weq_iff (setup.natAdj.toRight f)).mp hRfW
    have hgwR : kq.model.weq (setup.classicalAdj.toRight g) := by
      rw [hAdjEq]
      exact kq.model.weq_comp hRfW' hSingIsoW
    have hgw : setup.serre.weq g :=
      (setup.classicalQE.2 (vStar X) Y (kq.all_cofibrant (vStar X)) hYf g).mpr hgwR
    have hhw : setup.serre.weq h := setup.serre.weq_of_comp_right hgw hThetaW
    exact setup.serre.weq_of_comp_right hhw hEpsW

private def vCounitSigma0Inv : SigmaSetHom Sigma0 (vShriek (vStar Sigma0)) where
  app := fun _ _ => Quot.mk _ ⟨0, fun _ => ⟨0, Nat.zero_lt_succ 0⟩, ()⟩
  natural := fun _ _ => rfl

private lemma vCounitSigma0_iso :
    SigmaSetHom.comp (vCounit Sigma0) vCounitSigma0Inv = SigmaSetHom.id (vShriek (vStar Sigma0)) := by
  have h : (SigmaSetHom.comp (vCounit Sigma0) vCounitSigma0Inv).app =
      (SigmaSetHom.id (vShriek (vStar Sigma0))).app := by
    funext n x
    induction x using Quot.ind with
    | _ g =>
      show Quot.mk (KanRel (vStar Sigma0) n) ⟨0, fun _ => ⟨0, Nat.zero_lt_succ 0⟩, ()⟩ =
           Quot.mk (KanRel (vStar Sigma0) n) g
      let const0 : DeltaHom g.deg 0 :=
        { fn := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
          mono := fun _ _ _ => Fin.le_def.mpr (Nat.le_refl 0) }
      have hcomp : SigmaHom.comp g.hom (vMap const0) = fun _ => ⟨0, Nat.zero_lt_succ 0⟩ := rfl
      have hstep := KanRel.step (A := vStar Sigma0) (n := n) g.hom const0 ()
      rw [hcomp] at hstep
      exact Quot.sound hstep
  exact (SigmaSetHom.mk.injEq _ _ _ _).mpr h

private lemma question3_no (kq : KanQuillenStructure) (can : CanonicalSigmaStructure kq)
    (setup : NaturalRealizationSetup kq) :
    can.model.weq (vCounit Sigma1ModSwap) ∧
    ¬ setup.serre.weq (setup.natReal.map (vCounit Sigma1ModSwap)) := by
  refine ⟨vCounit_weq kq can Sigma1ModSwap, fun hEpsTop => ?_⟩
  -- 1. Compose ‖ε_{Σ[1]/Σ₂}‖ with ‖Σ[1]/Σ₂ → Σ[0]‖ (both weak equivalences in Top)
  have hCompTop : setup.serre.weq
      (setup.topCat.comp (setup.natReal.map (vCounit Sigma1ModSwap))
        (setup.natReal.map (sigmaToTerm Sigma1ModSwap))) :=
    setup.serre.weq_comp hEpsTop setup.quotSimplexContractible
  have hMap1 := setup.natReal.map_comp (vCounit Sigma1ModSwap) (sigmaToTerm Sigma1ModSwap)
  have hNatC : sigmaSetCat.comp (vShriekMap (vStarMap (sigmaToTerm Sigma1ModSwap))) (vCounit Sigma0) =
      sigmaSetCat.comp (vCounit Sigma1ModSwap) (sigmaToTerm Sigma1ModSwap) :=
    vAdjunction.counit_nat (sigmaToTerm Sigma1ModSwap)
  have hMap2 := setup.natReal.map_comp (vShriekMap (vStarMap (sigmaToTerm Sigma1ModSwap))) (vCounit Sigma0)
  have hCompEq : setup.topCat.comp (setup.natReal.map (vCounit Sigma1ModSwap))
      (setup.natReal.map (sigmaToTerm Sigma1ModSwap)) =
      setup.topCat.comp (setup.natReal.map (vShriekMap (vStarMap (sigmaToTerm Sigma1ModSwap))))
        (setup.natReal.map (vCounit Sigma0)) :=
    hMap1.symm.trans ((congrArg setup.natReal.map hNatC.symm).trans hMap2)
  have hComp1 : setup.serre.weq
      (setup.topCat.comp (setup.natReal.map (vShriekMap (vStarMap (sigmaToTerm Sigma1ModSwap))))
        (setup.natReal.map (vCounit Sigma0))) :=
    hCompEq ▸ hCompTop
  -- 3. ‖ε_{Σ[0]}‖ is an isomorphism, hence a weak equivalence in Top
  have hEps0W : setup.serre.weq (setup.natReal.map (vCounit Sigma0)) :=
    weq_of_iso setup.serre (setup.natReal.map (vCounit Sigma0))
      (setup.natReal.map vCounitSigma0Inv)
      ((setup.natReal.map_comp (vCounit Sigma0) vCounitSigma0Inv).symm.trans
        ((congrArg setup.natReal.map vCounitSigma0_iso).trans
          (setup.natReal.map_id (vShriek (vStar Sigma0)))))
      ((setup.natReal.map_comp vCounitSigma0Inv (vCounit Sigma0)).symm.trans
        (setup.natReal.map_id Sigma0))
  have hShriekTop : setup.serre.weq
      (setup.natReal.map (vShriekMap (vStarMap (sigmaToTerm Sigma1ModSwap)))) :=
    setup.serre.weq_of_comp_left hComp1 hEps0W
  -- 4. Transfer along θ : ‖v!(-)‖ ≅ |-| to get |v*(t)| is a weak equivalence in Top
  let compAdj := compAdjunction vAdjunction setup.natAdj
  let θ : NatIso (compFunctor vShriekFunctor setup.natReal) setup.classicalReal :=
    leftAdjointIso compAdj setup.classicalAdj setup.singCompat
  have hClassTop : setup.serre.weq (setup.classicalReal.map (vStarMap (sigmaToTerm Sigma1ModSwap))) := by
    have hnat : setup.topCat.comp (setup.natReal.map (vShriekMap (vStarMap (sigmaToTerm Sigma1ModSwap))))
        (θ.hom (vStar Sigma0)) =
        setup.topCat.comp (θ.hom (vStar Sigma1ModSwap))
          (setup.classicalReal.map (vStarMap (sigmaToTerm Sigma1ModSwap))) :=
      θ.natural (vStarMap (sigmaToTerm Sigma1ModSwap))
    have h1 := weq_of_iso setup.serre (θ.hom (vStar Sigma1ModSwap)) (θ.inv (vStar Sigma1ModSwap))
      (θ.hom_inv (vStar Sigma1ModSwap)) (θ.inv_hom (vStar Sigma1ModSwap))
    have h2 := weq_of_iso setup.serre (θ.hom (vStar Sigma0)) (θ.inv (vStar Sigma0))
      (θ.hom_inv (vStar Sigma0)) (θ.inv_hom (vStar Sigma0))
    have hL : setup.serre.weq
        (setup.topCat.comp (setup.natReal.map (vShriekMap (vStarMap (sigmaToTerm Sigma1ModSwap))))
          (θ.hom (vStar Sigma0))) := setup.serre.weq_comp hShriekTop h2
    have hL' : setup.serre.weq
        (setup.topCat.comp (θ.hom (vStar Sigma1ModSwap))
          (setup.classicalReal.map (vStarMap (sigmaToTerm Sigma1ModSwap)))) :=
      hnat ▸ hL
    exact setup.serre.weq_of_comp_right hL' h1
  -- 5. Reflect weak equivalence along classical Quillen equivalence |-| ⊣ Sing
  have hVStarW : kq.model.weq (vStarMap (sigmaToTerm Sigma1ModSwap)) :=
    leftQuillenEquiv_reflects_weq kq.model setup.serre setup.classicalAdj setup.classicalQE
      (kq.all_cofibrant _) (kq.all_cofibrant _) _ hClassTop
  -- 6. Compose with isomorphism BZ2 ≅ v*(Σ[1]/Σ₂) to get a weak equivalence BZ2 → v*(Σ[0])
  have hIsoW : kq.model.weq bz2ToVStarSigma1 :=
    weq_of_iso kq.model bz2ToVStarSigma1 vStarSigma1ToBZ2 bz2_iso_left bz2_iso_right
  have hBZ2W : kq.model.weq (sSetCat.comp bz2ToVStarSigma1 (vStarMap (sigmaToTerm Sigma1ModSwap))) :=
    kq.model.weq_comp hIsoW hVStarW
  -- 7. Contradiction with nontrivial π₁(BZ2) vs trivial π₁(v*(Σ[0]))
  rcases bz2_pi1_nontrivial with ⟨a, b, hab⟩
  have heq := kq.weq_kan_pi1_inj _ bz2_isKanComplex vStarSigma0_isKanComplex hBZ2W BZ2.basepoint a b
    (vStarSigma0_pi1_subsingleton _ _)
  exact hab heq

private lemma cisinski_all_cofibrant (kq : KanQuillenStructure)
    (cis : CisinskiSigmaStructure kq) (X : SigmaSet) : IsCofibrant cis.model X := by
  let emptySig : SigmaSet :=
    { obj := fun _ => PEmpty
      map := fun _ e => nomatch e
      map_id := fun e => nomatch e
      map_comp := fun _ _ e => nomatch e }
  exact (cis.cof_iff (cis.model.fromInit X)).mpr (fun n x₁ _ _ =>
    PEmpty.elim ((cis.model.fromInit emptySig).app n x₁))

private lemma question2_no (kq : KanQuillenStructure) (can : CanonicalSigmaStructure kq)
    (cis : CisinskiSigmaStructure kq) (setup : NaturalRealizationSetup kq) :
    ¬ IsLeftQuillen cis.model setup.serre setup.natReal setup.symSing setup.natAdj := by
  intro hLQ
  have hQ3 := question3_no kq can setup
  have hWeqCis : cis.model.weq (vCounit Sigma1ModSwap) := by
    rw [cis.weq_iff, ← can.weq_iff]
    exact hQ3.1
  have hTopW : setup.serre.weq (setup.natReal.map (vCounit Sigma1ModSwap)) :=
    ken_brown_sigma cis.model setup.serre setup.natReal
      (fun i hic hiw => (hLQ.2 i hic hiw).2)
      (cisinski_all_cofibrant kq cis _)
      (cisinski_all_cofibrant kq cis _)
      (vCounit Sigma1ModSwap) hWeqCis
  exact hQ3.2 hTopW

/-- Complete proof of MO-323801 settling Questions 1, 2, and 3. -/
theorem OMA.solution : type_of% @OMA.S_mo_323801.main := by
  refine ⟨⟨bz2_isKanComplex, bz2_pi1_nontrivial⟩, fun kq can cis setup => ?_⟩
  have h1 := question1_yes kq can setup
  have h3 := question3_no kq can setup
  have h2 := question2_no kq can cis setup
  exact ⟨h1, h3, fun hall => h3.2 (hall _ _ (vCounit Sigma1ModSwap) h3.1), h2, fun hqe => h2 hqe.1⟩
