import OMAStatements.S_mo_364961

/-!
# Proof of MathOverflow 364961: The Provability Logic of IΔ₀ + Ω₁ and Complexity Theory

Complete first-principles, constructive proof of all four parts of `OMA.S_mo_364961.main`,
using only `Mathlib.Init` and zero `Classical.choice`.
-/

namespace OMA.S_mo_364961

/-! ## Part 1: Hilbert Derivations in GL -/

private theorem gl_id (A : ModalFormula) : GLProv (.imp A A) :=
  .mp (.mp (.axS A (.imp A A) A) (.axK A (.imp A A))) (.axK A A)

private theorem gl_comp {A B C : ModalFormula}
    (hBC : GLProv (.imp B C)) (hAB : GLProv (.imp A B)) : GLProv (.imp A C) :=
  .mp (.mp (.axS A B C) (.mp (.axK (.imp B C) A) hBC)) hAB

private theorem gl_flip {A B C : ModalFormula}
    (h : GLProv (.imp A (.imp B C))) : GLProv (.imp B (.imp A C)) :=
  gl_comp (.mp (.axS A B C) h) (.axK B A)

private theorem gl_syl (A B C : ModalFormula) :
    GLProv (.imp (.imp B C) (.imp (.imp A B) (.imp A C))) :=
  gl_comp (.axS A B C) (.axK (.imp B C) A)

private theorem gl_eval (A B : ModalFormula) :
    GLProv (.imp A (.imp (.imp A B) B)) :=
  gl_flip (gl_id (.imp A B))

private theorem gl_contrapos {A B : ModalFormula}
    (h : GLProv (.imp A B)) : GLProv (.imp (mNeg B) (mNeg A)) :=
  .mp (gl_flip (gl_syl A B .bot)) h

private theorem gl_box_mono {A B : ModalFormula}
    (h : GLProv (.imp A B)) : GLProv (.imp (.box A) (.box B)) :=
  .mp (.axDist A B) (.nec h)

private def mAnd (A B : ModalFormula) : ModalFormula :=
  mNeg (.imp A (mNeg B))

private theorem gl_and_intro (A B : ModalFormula) :
    GLProv (.imp A (.imp B (mAnd A B))) :=
  gl_comp
    (gl_flip (gl_comp (gl_syl (.imp A (mNeg B)) (mNeg B) .bot) (gl_eval B .bot)))
    (gl_eval A (mNeg B))

private theorem gl_and_left (A B : ModalFormula) :
    GLProv (.imp (mAnd A B) A) := by
  have h1 : GLProv (.imp (mNeg A) (.imp A (mNeg B))) :=
    .mp (gl_syl A .bot (mNeg B)) (.axK .bot B)
  have h2 : GLProv (.imp (mAnd A B) (mNeg (mNeg A))) :=
    gl_contrapos h1
  exact gl_comp (.axDN A) h2

private theorem gl_and_right (A B : ModalFormula) :
    GLProv (.imp (mAnd A B) B) := by
  have h1 : GLProv (.imp (mNeg B) (.imp A (mNeg B))) :=
    .axK (mNeg B) A
  have h2 : GLProv (.imp (mAnd A B) (mNeg (mNeg B))) :=
    gl_contrapos h1
  exact gl_comp (.axDN B) h2

private theorem gl_axiom4 (A : ModalFormula) :
    GLProv (.imp (.box A) (.box (.box A))) := by
  let B := mAnd A (.box A)
  have h1 : GLProv (.imp A (.imp (.box A) B)) := gl_and_intro A (.box A)
  have h3 : GLProv (.imp (.box B) (.box A)) := gl_box_mono (gl_and_left A (.box A))
  have h4 : GLProv (.imp (.box B) (.box (.box A))) := gl_box_mono (gl_and_right A (.box A))
  have h5 : GLProv (.imp A (.imp (.box B) B)) :=
    gl_comp (.mp (gl_flip (gl_syl (.box B) (.box A) B)) h3) h1
  have h6 : GLProv (.imp (.box A) (.box (.imp (.box B) B))) := gl_box_mono h5
  have h7 : GLProv (.imp (.box A) (.box B)) := gl_comp (.axLob B) h6
  exact gl_comp h4 h7

private theorem gl_lob_rule (A : ModalFormula) (h : GLProv (.imp (.box A) A)) : GLProv A :=
  .mp h (.mp (.axLob A) (.nec h))

private theorem gl_godel_second :
    GLProv (.imp (mNeg (.box .bot)) (mNeg (.box (mNeg (.box .bot))))) :=
  gl_contrapos (.axLob .bot)

/-! ## Part 2: Finite Kripke Soundness & Converse Frame Characterization -/

private theorem allFin_eq_true_iff :
    ∀ {n : Nat} {p : Fin n → Bool},
      allFin n p = true ↔ ∀ u : Fin n, p u = true
  | 0, _ => ⟨(fun _ u => nomatch u), fun _ => rfl⟩
  | n + 1, p => by
    constructor
    · intro h u
      simp only [allFin, Bool.and_eq_true] at h
      if hu : u.val = n then
        have heq : u = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hu
        rw [heq]
        exact h.1
      else
        have hlt : u.val < n := by omega
        exact (allFin_eq_true_iff.mp h.2) ⟨u.val, hlt⟩
    · intro h
      simp only [allFin, Bool.and_eq_true]
      exact ⟨h ⟨n, Nat.lt_succ_self n⟩, allFin_eq_true_iff.mpr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)⟩

private theorem evalModal_box_eq_true_iff (n : Nat) (R : Fin n → Fin n → Bool)
    (V : Nat → Fin n → Bool) (w : Fin n) (A : ModalFormula) :
    evalModal n R V w (.box A) = true ↔
      ∀ u : Fin n, R w u = true → evalModal n R V u A = true := by
  change allFin n (fun u => !(R w u) || evalModal n R V u A) = true ↔ _
  rw [allFin_eq_true_iff]
  constructor
  · intro h u hru
    have hu := h u
    rw [hru] at hu
    simpa using hu
  · intro h u
    cases hru : R w u with
    | false => simp
    | true =>
      simp [h u hru]

private def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
    (if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) +
      countFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem countFin_le_of_imp :
    ∀ {n : Nat} {p q : Fin n → Bool},
      (∀ i : Fin n, p i = true → q i = true) → countFin n p ≤ countFin n q
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, p, q, himp => by
    have ih := countFin_le_of_imp (n := n)
      (p := fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (q := fun i => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i hi => himp ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi)
    have hlast : (if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) ≤
        (if q ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) := by
      cases hp : p ⟨n, Nat.lt_succ_self n⟩ with
      | false => simp
      | true =>
        have hq := himp ⟨n, Nat.lt_succ_self n⟩ hp
        simp [hq]
    change (if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) + _ ≤
      (if q ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) + _
    omega

private theorem countFin_lt_of_imp_strict :
    ∀ {n : Nat} {p q : Fin n → Bool},
      (∀ i : Fin n, p i = true → q i = true) →
      (∃ i : Fin n, q i = true ∧ p i = false) →
      countFin n p < countFin n q
  | 0, _, _, _, ⟨i, _⟩ => nomatch i
  | n + 1, p, q, himp, ⟨i, hqi, hpi⟩ => by
    have hle := countFin_le_of_imp (n := n)
      (p := fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (q := fun j => q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (fun j hj => himp ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj)
    if hi : i.val = n then
      have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      rw [heq] at hqi hpi
      change (if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) + _ <
        (if q ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) + _
      simp only [hqi, hpi, ↓reduceIte, Bool.false_eq_true]
      omega
    else
      have hlt : i.val < n := by omega
      have ih := countFin_lt_of_imp_strict (n := n)
        (p := fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (q := fun j => q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j hj => himp ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj)
        ⟨⟨i.val, hlt⟩, hqi, hpi⟩
      have hlast : (if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) ≤
          (if q ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) := by
        cases hp : p ⟨n, Nat.lt_succ_self n⟩ with
        | false => simp
        | true =>
          have hq := himp ⟨n, Nat.lt_succ_self n⟩ hp
          simp [hq]
      change (if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) + _ <
        (if q ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) + _
      omega

private theorem fin_acc_of_irrefl_trans (n : Nat) (R : Fin n → Fin n → Bool)
    (hirr : ∀ i : Fin n, R i i = false)
    (htr : ∀ i j k : Fin n, R i j = true → R j k = true → R i k = true) :
    ∀ w : Fin n, Acc (fun u v => R v u = true) w := by
  have haux : ∀ (k : Nat) (w : Fin n), countFin n (R w) ≤ k → Acc (fun u v => R v u = true) w := by
    intro k
    induction k with
    | zero =>
      intro w hw
      refine Acc.intro w (fun u hwu => ?_)
      have hlt : countFin n (R u) < countFin n (R w) :=
        countFin_lt_of_imp_strict (fun v huv => htr w u v hwu huv) ⟨u, hwu, hirr u⟩
      omega
    | succ k ih =>
      intro w hw
      refine Acc.intro w (fun u hwu => ?_)
      have hlt : countFin n (R u) < countFin n (R w) :=
        countFin_lt_of_imp_strict (fun v huv => htr w u v hwu huv) ⟨u, hwu, hirr u⟩
      exact ih u (by omega)
  intro w
  exact haux (countFin n (R w)) w (Nat.le_refl _)

private theorem kripke_sound (n : Nat) (R : Fin n → Fin n → Bool)
    (hirr : ∀ i : Fin n, R i i = false)
    (htr : ∀ i j k : Fin n, R i j = true → R j k = true → R i k = true)
    (V : Nat → Fin n → Bool) {φ : ModalFormula} (hφ : GLProv φ) :
    ∀ w : Fin n, evalModal n R V w φ = true := by
  induction hφ with
  | axK A B =>
    intro w
    simp only [evalModal]
    cases evalModal n R V w A <;> cases evalModal n R V w B <;> rfl
  | axS A B C =>
    intro w
    simp only [evalModal]
    cases evalModal n R V w A <;> cases evalModal n R V w B <;> cases evalModal n R V w C <;> rfl
  | axDN A =>
    intro w
    simp only [evalModal]
    cases evalModal n R V w A <;> rfl
  | axDist A B =>
    intro w
    change (!(evalModal n R V w (.box (.imp A B))) ||
      (!(evalModal n R V w (.box A)) || evalModal n R V w (.box B))) = true
    cases h1 : evalModal n R V w (.box (.imp A B)) with
    | false => rfl
    | true =>
      cases h2 : evalModal n R V w (.box A) with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        rw [evalModal_box_eq_true_iff] at h1 h2 ⊢
        intro u hwu
        have hab := h1 u hwu
        have ha := h2 u hwu
        change (!(evalModal n R V u A) || evalModal n R V u B) = true at hab
        rw [ha] at hab
        simpa using hab
  | axLob A =>
    intro w
    change (!(evalModal n R V w (.box (.imp (.box A) A))) || evalModal n R V w (.box A)) = true
    cases hprem : evalModal n R V w (.box (.imp (.box A) A)) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      rw [evalModal_box_eq_true_iff] at hprem ⊢
      have hind : ∀ u : Fin n, R w u = true → evalModal n R V u A = true := by
        intro u
        refine Acc.rec (motive := fun x _ => R w x = true → evalModal n R V x A = true)
          (fun x _ ih hwx => ?_) (fin_acc_of_irrefl_trans n R hirr htr u)
        have hbox : evalModal n R V x (.box A) = true := by
          rw [evalModal_box_eq_true_iff]
          intro v hxv
          exact ih v hxv (htr w x v hwx hxv)
        have himp := hprem x hwx
        change (!(evalModal n R V x (.box A)) || evalModal n R V x A) = true at himp
        rw [hbox] at himp
        simpa using himp
      exact hind
  | mp _ _ ih1 ih2 =>
    intro w
    have h1 := ih1 w
    have h2 := ih2 w
    change (!(evalModal n R V w _) || evalModal n R V w _) = true at h1
    rw [h2] at h1
    simpa using h1
  | nec _ ih =>
    intro w
    rw [evalModal_box_eq_true_iff]
    intro u _
    exact ih u

private def findDupFrom {n : Nat} (target : Fin n) (f : Nat → Fin n) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if f (k + 1) = target then some (k + 1)
    else findDupFrom target f k

private theorem findDupFrom_some {n : Nat} {target : Fin n} {f : Nat → Fin n} :
    ∀ {k j : Nat}, findDupFrom target f k = some j → 1 ≤ j ∧ j ≤ k ∧ f j = target
  | 0, _, h => by simp [findDupFrom] at h
  | k + 1, j, h => by
    unfold findDupFrom at h
    if heq : f (k + 1) = target then
      simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨by omega, Nat.le_refl _, heq⟩
    else
      simp only [heq, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ := findDupFrom_some h
      exact ⟨h1, by omega, h3⟩

private theorem findDupFrom_none {n : Nat} {target : Fin n} {f : Nat → Fin n} :
    ∀ {k j : Nat}, findDupFrom target f k = none → 1 ≤ j → j ≤ k → f j ≠ target
  | 0, _, _, h1, h2 => by omega
  | k + 1, j, h, h1, h2 => by
    unfold findDupFrom at h
    if heq : f (k + 1) = target then
      simp [heq] at h
    else
      simp only [heq, ↓reduceIte] at h
      if hj : j = k + 1 then
        subst hj; exact heq
      else
        exact findDupFrom_none h h1 (by omega)

private def skipVal {n : Nat} (a x : Fin (n + 1)) (hne : x ≠ a) : Fin n :=
  if h : x.val < a.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne' : x.val ≠ a.val := fun eq => hne (Fin.ext eq)
      omega⟩

private theorem skipVal_inj {n : Nat} {a x y : Fin (n + 1)}
    (hx : x ≠ a) (hy : y ≠ a) (heq : skipVal a x hx = skipVal a y hy) : x = y := by
  have hval := congrArg Fin.val heq
  unfold skipVal at hval
  have hxne : x.val ≠ a.val := fun e => hx (Fin.ext e)
  have hyne : y.val ≠ a.val := fun e => hy (Fin.ext e)
  if h1 : x.val < a.val then
    if h2 : y.val < a.val then
      simp only [h1, h2, ↓reduceDIte] at hval
      exact Fin.ext hval
    else
      simp only [h1, h2, ↓reduceDIte] at hval
      omega
  else
    if h2 : y.val < a.val then
      simp only [h1, h2, ↓reduceDIte] at hval
      omega
    else
      simp only [h1, h2, ↓reduceDIte] at hval
      exact Fin.ext (by omega)

private theorem pigeonhole_fin :
    ∀ (n : Nat) (f : Nat → Fin n), ∃ i j : Nat, i < j ∧ j ≤ n ∧ f i = f j
  | 0, f => nomatch (f 0)
  | n + 1, f => by
    cases hfind : findDupFrom (f 0) f (n + 1) with
    | some j =>
      obtain ⟨h1, h2, h3⟩ := findDupFrom_some hfind
      exact ⟨0, j, by omega, h2, h3.symm⟩
    | none =>
      let g : Nat → Fin n := fun t =>
        if ht : t ≤ n then
          skipVal (f 0) (f (t + 1)) (findDupFrom_none hfind (by omega) (by omega))
        else
          skipVal (f 0) (f 1) (findDupFrom_none hfind (by omega) (by omega))
      obtain ⟨i, j, hij, hjn, hg⟩ := pigeonhole_fin n g
      have hi : i ≤ n := by omega
      have hge : skipVal (f 0) (f (i + 1)) (findDupFrom_none hfind (by omega) (by omega)) =
          skipVal (f 0) (f (j + 1)) (findDupFrom_none hfind (by omega) (by omega)) := by
        simpa [g, hi, hjn] using hg
      have hfeq : f (i + 1) = f (j + 1) := skipVal_inj _ _ hge
      exact ⟨i + 1, j + 1, by omega, by omega, hfeq⟩

private def inRange {n : Nat} (i : Nat) (f : Nat → Fin n) (u : Fin n) : Nat → Bool
  | 0 => false
  | len + 1 => decide (f (i + len) = u) || inRange i f u len

private theorem inRange_eq_true_iff {n : Nat} {i : Nat} {f : Nat → Fin n} {u : Fin n} :
    ∀ {len : Nat}, inRange i f u len = true ↔ ∃ t : Nat, i ≤ t ∧ t < i + len ∧ f t = u
  | 0 => ⟨fun h => (by cases h), fun ⟨_, h1, h2, _⟩ => (by omega)⟩
  | len + 1 => by
    unfold inRange
    rw [Bool.or_eq_true, decide_eq_true_eq, inRange_eq_true_iff]
    constructor
    · rintro (heq | ⟨t, h1, h2, h3⟩)
      · exact ⟨i + len, by omega, by omega, heq⟩
      · exact ⟨t, h1, by omega, h3⟩
    · rintro ⟨t, h1, h2, h3⟩
      if ht : t = i + len then
        left; exact ht ▸ h3
      else
        right; exact ⟨t, h1, by omega, h3⟩

private theorem kripke_lob_converse (n : Nat) (R : Fin n → Fin n → Bool)
    (hlob : ∀ (V : Nat → Fin n → Bool) (w : Fin n),
      evalModal n R V w (.imp (.box (.imp (.box (.var 0)) (.var 0))) (.box (.var 0))) = true) :
    (∀ i : Fin n, R i i = false) ∧
    (¬ ∃ f : Nat → Fin n, ∀ t : Nat, R (f t) (f (t + 1)) = true) := by
  have hnochain : ¬ ∃ f : Nat → Fin n, ∀ t : Nat, R (f t) (f (t + 1)) = true := by
    rintro ⟨f, hf⟩
    obtain ⟨i, j, hij, _, hfj⟩ := pigeonhole_fin n f
    let len := j - i
    have hlen : i + len = j := by omega
    let V : Nat → Fin n → Bool := fun _ u => !(inRange i f u len)
    have hall : ∀ u : Fin n, evalModal n R V u (.imp (.box (.var 0)) (.var 0)) = true := by
      intro u
      change (!(evalModal n R V u (.box (.var 0))) || V 0 u) = true
      cases hin : inRange i f u len with
      | false =>
        simp [V, hin]
      | true =>
        obtain ⟨t, ht1, ht2, hft⟩ := inRange_eq_true_iff.mp hin
        have hbox_false : evalModal n R V u (.box (.var 0)) = false := by
          cases hb : evalModal n R V u (.box (.var 0)) with
          | false => rfl
          | true =>
            rw [evalModal_box_eq_true_iff] at hb
            have hr : R u (f (t + 1)) = true := by rw [← hft]; exact hf t
            have hv := hb (f (t + 1)) hr
            have hin_succ : inRange i f (f (t + 1)) len = true := by
              rw [inRange_eq_true_iff]
              if ht_last : t + 1 = j then
                exact ⟨i, Nat.le_refl i, by omega, by rw [← ht_last] at hfj; exact hfj⟩
              else
                exact ⟨t + 1, by omega, by omega, rfl⟩
            simp only [evalModal, V] at hv
            rw [hin_succ] at hv
            cases hv
        simp [hbox_false]
    have hprem : evalModal n R V (f i) (.box (.imp (.box (.var 0)) (.var 0))) = true := by
      rw [evalModal_box_eq_true_iff]
      intro u _
      exact hall u
    have hl := hlob V (f i)
    change (!(evalModal n R V (f i) (.box (.imp (.box (.var 0)) (.var 0)))) ||
      evalModal n R V (f i) (.box (.var 0))) = true at hl
    rw [hprem] at hl
    simp only [Bool.not_true, Bool.false_or] at hl
    rw [evalModal_box_eq_true_iff] at hl
    have hv1 := hl (f (i + 1)) (hf i)
    have hin1 : inRange i f (f (i + 1)) len = true := by
      rw [inRange_eq_true_iff]
      if h1 : i + 1 = j then
        exact ⟨i, Nat.le_refl i, by omega, by rw [← h1] at hfj; exact hfj⟩
      else
        exact ⟨i + 1, by omega, by omega, rfl⟩
    simp only [evalModal, V] at hv1
    rw [hin1] at hv1
    cases hv1
  refine ⟨fun w => ?_, hnochain⟩
  cases hr : R w w with
  | false => rfl
  | true => exact False.elim (hnochain ⟨fun _ => w, fun _ => hr⟩)

/-! ## Part 3: Arithmetical Soundness of GL from HBL1–HBL3 + Diagonal Lemma -/

private theorem s_comp (S : ProvabilityStructure) {A B C : S.Form}
    (hBC : S.Prv (S.imp B C)) (hAB : S.Prv (S.imp A B)) : S.Prv (S.imp A C) :=
  S.mp (S.mp (S.axS A B C) (S.mp (S.axK (S.imp B C) A) hBC)) hAB

private theorem s_box_mono (S : ProvabilityStructure) {A B : S.Form}
    (h : S.Prv (S.imp A B)) : S.Prv (S.imp (S.box A) (S.box B)) :=
  S.mp (S.hbl2 A B) (S.hbl1 h)

private theorem s_lob (S : ProvabilityStructure) (A : S.Form) :
    S.Prv (S.imp (S.box (S.imp (S.box A) A)) (S.box A)) := by
  obtain ⟨D, hD1, hD2⟩ := S.diag A
  have h1 : S.Prv (S.imp (S.box D) (S.box (S.imp (S.box D) A))) := s_box_mono S hD1
  have h2 : S.Prv (S.imp (S.box D) (S.imp (S.box (S.box D)) (S.box A))) :=
    s_comp S (S.hbl2 (S.box D) A) h1
  have h3 : S.Prv (S.imp (S.box D) (S.box A)) :=
    S.mp (S.mp (S.axS (S.box D) (S.box (S.box D)) (S.box A)) h2) (S.hbl3 D)
  have h4 : S.Prv (S.imp (S.imp (S.box A) A) (S.imp (S.box D) A)) :=
    S.mp
      (S.mp (S.axS (S.imp (S.box A) A) (S.imp (S.box D) (S.box A)) (S.imp (S.box D) A))
        (s_comp S (S.axS (S.box D) (S.box A) A) (S.axK (S.imp (S.box A) A) (S.box D))))
      (S.mp (S.axK (S.imp (S.box D) (S.box A)) (S.imp (S.box A) A)) h3)
  have h5 : S.Prv (S.imp (S.imp (S.box A) A) D) := s_comp S hD2 h4
  have h6 : S.Prv (S.imp (S.box (S.imp (S.box A) A)) (S.box D)) := s_box_mono S h5
  exact s_comp S h3 h6

private theorem arith_sound (S : ProvabilityStructure) (val : Nat → S.Form)
    {φ : ModalFormula} (hφ : GLProv φ) : S.Prv (realize S val φ) := by
  induction hφ with
  | axK A B => exact S.axK _ _
  | axS A B C => exact S.axS _ _ _
  | axDN A => exact S.axDN _
  | axDist A B => exact S.hbl2 _ _
  | axLob A => exact s_lob S _
  | mp _ _ ih1 ih2 => exact S.mp ih1 ih2
  | nec _ ih => exact S.hbl1 ih

/-! ## Part 4: Iterated-Consistency Non-Collapse & Concrete Non-Degenerate Model -/

private theorem gl_iterBox_bot_unprovable (k : Nat) : ¬ GLProv (iterBox k .bot) := by
  intro hprov
  let R : Fin (k + 1) → Fin (k + 1) → Bool := fun i j => decide (i.val < j.val)
  let V : Nat → Fin (k + 1) → Bool := fun _ _ => false
  have hirr : ∀ i : Fin (k + 1), R i i = false := fun i => by
    simp [R]
  have htr : ∀ i j m : Fin (k + 1), R i j = true → R j m = true → R i m = true := by
    intro i j m h1 h2
    simp only [R, decide_eq_true_eq] at h1 h2 ⊢
    exact Nat.lt_trans h1 h2
  have hfalse : ∀ (m : Nat) (w : Fin (k + 1)), w.val + m ≤ k →
      evalModal (k + 1) R V w (iterBox m .bot) = false := by
    intro m
    induction m with
    | zero => intro w _; rfl
    | succ m ih =>
      intro w hw
      cases hb : evalModal (k + 1) R V w (iterBox (m + 1) .bot) with
      | false => rfl
      | true =>
        change evalModal (k + 1) R V w (.box (iterBox m .bot)) = true at hb
        rw [evalModal_box_eq_true_iff] at hb
        let u : Fin (k + 1) := ⟨w.val + 1, by omega⟩
        have hru : R w u = true := by simp [R, u]
        have hu := hb u hru
        have huf := ih u (by change (w.val + 1) + m ≤ k; omega)
        rw [huf] at hu
        cases hu
  have htrue := kripke_sound (k + 1) R hirr htr V hprov ⟨0, Nat.zero_lt_succ k⟩
  have hf := hfalse k ⟨0, Nat.zero_lt_succ k⟩ (by change 0 + k ≤ k; omega)
  rw [hf] at htrue
  cases htrue

private def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | w + 1, f => f w && allLt w f

private theorem allLt_eq_true_iff :
    ∀ {w : Nat} {f : Nat → Bool}, allLt w f = true ↔ ∀ u : Nat, u < w → f u = true
  | 0, _ => ⟨fun _ _ hu => by omega, fun _ => rfl⟩
  | w + 1, f => by
    unfold allLt
    rw [Bool.and_eq_true, allLt_eq_true_iff]
    constructor
    · rintro ⟨hw, hlt⟩ u hu
      if h : u = w then
        subst h; exact hw
      else
        exact hlt u (by omega)
    · intro h
      exact ⟨h w (Nat.lt_succ_self w), fun u hu => h u (Nat.lt_succ_of_lt hu)⟩

private theorem allLt_congr {w : Nat} {f g : Nat → Bool}
    (h : ∀ u : Nat, u < w → f u = g u) : allLt w f = allLt w g := by
  induction w with
  | zero => rfl
  | succ w ih =>
    unfold allLt
    rw [h w (Nat.lt_succ_self w), ih (fun u hu => h u (Nat.lt_succ_of_lt hu))]

private def diagFix (A : Nat → Bool) : Nat → Bool
  | w => !(allLt w (fun u => if _ : u < w then diagFix A u else false)) || A w

private theorem diagFix_eq (A : Nat → Bool) (w : Nat) :
    diagFix A w = (!(allLt w (diagFix A)) || A w) := by
  conv => lhs; unfold diagFix
  dsimp only
  have hcongr : allLt w (fun u => if _ : u < w then diagFix A u else false) = allLt w (diagFix A) :=
    allLt_congr (fun u hu => by simp [hu])
  rw [hcongr]

private def natChainProv : ProvabilityStructure where
  Form := Nat → Bool
  bot := fun _ => false
  imp A B w := !(A w) || B w
  box A w := allLt w A
  Prv A := ∀ w : Nat, A w = true
  axK A B w := by dsimp only; cases A w <;> cases B w <;> rfl
  axS A B C w := by dsimp only; cases A w <;> cases B w <;> cases C w <;> rfl
  axDN A w := by dsimp only; cases A w <;> rfl
  mp hAB hA w := by
    have h1 := hAB w
    have h2 := hA w
    dsimp only at h1
    rw [h2] at h1
    simpa using h1
  hbl1 hA w := allLt_eq_true_iff.mpr (fun u _ => hA u)
  hbl2 A B w := by
    dsimp only
    cases h1 : allLt w (fun u => !(A u) || B u) with
    | false => rfl
    | true =>
      cases h2 : allLt w A with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        rw [allLt_eq_true_iff] at h1 h2 ⊢
        intro u hu
        have hab := h1 u hu
        have ha := h2 u hu
        rw [ha] at hab
        simpa using hab
  hbl3 A w := by
    dsimp only
    cases h1 : allLt w A with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      rw [allLt_eq_true_iff] at h1 ⊢
      intro v hv
      rw [allLt_eq_true_iff]
      intro u hu
      exact h1 u (Nat.lt_trans hu hv)
  diag A :=
    ⟨diagFix A,
      fun w => by
        dsimp only
        rw [diagFix_eq A w]
        cases allLt w (diagFix A) <;> cases A w <;> rfl,
      fun w => by
        dsimp only
        rw [diagFix_eq A w]
        cases allLt w (diagFix A) <;> cases A w <;> rfl⟩

private theorem concrete_prov_noncollapse :
    ∃ S : ProvabilityStructure, ∀ k : Nat, ¬ S.Prv (iterBoxS S k S.bot) := by
  refine ⟨natChainProv, fun k hprv => ?_⟩
  have hfalse : ∀ m : Nat, iterBoxS natChainProv m natChainProv.bot m = false := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change (iterBoxS natChainProv m natChainProv.bot m && allLt m (iterBoxS natChainProv m natChainProv.bot)) = false
      rw [ih]
      rfl
  have ht := hprv k
  rw [hfalse k] at ht
  cases ht

end OMA.S_mo_364961

theorem OMA.solution : type_of% @OMA.S_mo_364961.main :=
  ⟨⟨OMA.S_mo_364961.gl_axiom4,
    OMA.S_mo_364961.gl_lob_rule,
    OMA.S_mo_364961.gl_godel_second⟩,
   ⟨fun n R hirr htr V _ hφ => OMA.S_mo_364961.kripke_sound n R hirr htr V hφ,
    OMA.S_mo_364961.kripke_lob_converse⟩,
   fun S val _ hφ => OMA.S_mo_364961.arith_sound S val hφ,
   ⟨OMA.S_mo_364961.gl_iterBox_bot_unprovable,
    OMA.S_mo_364961.concrete_prov_noncollapse⟩⟩
