import OMAStatements.S_mo_273793

open OMA.S_mo_273793

/-!
# Proof of MathOverflow 273793: Constructible Koszul Complex and Derived Intersection

All helper definitions and lemmas are `private` and pure `Mathlib.Init`
with zero `Classical.choice`.
-/

/-! ## Section 1: Elementary Combinatorial and Sum Identities -/

private def eraseBit {k : Nat} (I : Fin k → Bool) (r : Fin k) : Fin k → Bool :=
  fun i => if i = r then false else I i

private theorem eraseBit_insertBit {k : Nat} (I : Fin k → Bool) (r : Fin k) (hr : I r = false) :
    eraseBit (insertBit I r) r = I := by
  funext i
  dsimp [eraseBit, insertBit]
  by_cases h : i = r
  · subst h
    simp only [ite_true, hr]
  · simp only [h, ite_false]

private theorem insertBit_eraseBit {k : Nat} (I : Fin k → Bool) (r : Fin k) (hr : I r = true) :
    insertBit (eraseBit I r) r = I := by
  funext i
  dsimp [eraseBit, insertBit]
  by_cases h : i = r
  · subst h
    simp only [ite_true, hr]
  · simp only [h, ite_false]

private theorem insertBit_comm {k : Nat} (I : Fin k → Bool) (r s : Fin k) :
    insertBit (insertBit I r) s = insertBit (insertBit I s) r := by
  funext i
  dsimp [insertBit]
  by_cases hir : i = r
  · by_cases his : i = s
    · rw [if_pos his, if_pos hir]
    · rw [if_neg his, if_pos hir, if_pos hir]
  · by_cases his : i = s
    · rw [if_pos his, if_neg hir, if_pos his]
    · rw [if_neg his, if_neg hir, if_neg hir, if_neg his]

private theorem eraseBit_insertBit_comm {k : Nat} (I : Fin k → Bool) (r s : Fin k) (hrs : r ≠ s) :
    eraseBit (insertBit I r) s = insertBit (eraseBit I s) r := by
  funext i
  dsimp [eraseBit, insertBit]
  by_cases his : i = s
  · subst his
    rw [if_pos rfl, if_neg hrs.symm, if_pos rfl]
  · by_cases hir : i = r
    · subst hir
      rw [if_neg his, if_pos rfl, if_pos rfl]
    · rw [if_neg his, if_neg hir, if_neg hir, if_neg his]

private theorem countLt_empty {k : Nat} (m : Nat) : countLt m (emptyBit (k := k)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [countLt, emptyBit]
    split
    · rw [ih]
    · rw [ih]

private theorem countLt_eq_zero_imp {k : Nat} (m : Nat) (I : Fin k → Bool)
    (h0 : countLt m I = 0) : ∀ i : Fin k, i.val < m → I i = false := by
  induction m with
  | zero =>
    intro i hi
    exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    dsimp [countLt] at h0
    have hm0 : countLt m I = 0 := by omega
    by_cases hlt : i.val < m
    · exact ih hm0 i hlt
    · have heq : i.val = m := by omega
      have hmk : m < k := by omega
      have hbit : (if h : m < k then (if I ⟨m, h⟩ then 1 else 0) else 0) = 0 := by omega
      rw [dif_pos hmk] at hbit
      have him : I ⟨m, hmk⟩ = false := by
        cases hval : I ⟨m, hmk⟩
        · rfl
        · rw [hval] at hbit
          simp only [ite_true] at hbit
          omega
      have hfin : i = ⟨m, hmk⟩ := Fin.ext heq
      rw [hfin]
      exact him

private theorem countLt_eq_zero_iff_empty {k : Nat} (I : Fin k → Bool) :
    countLt k I = 0 ↔ I = emptyBit := by
  constructor
  · intro h0
    funext i
    exact countLt_eq_zero_imp k I h0 i i.isLt
  · intro h
    rw [h]
    exact countLt_empty k

private theorem countLt_insertBit_le {k : Nat} (m : Nat) (I : Fin k → Bool) (r : Fin k)
    (hm : m ≤ r.val) : countLt m (insertBit I r) = countLt m I := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [countLt]
    rw [ih (by omega)]
    congr 1
    split
    · rename_i hmk
      have hne : (⟨m, hmk⟩ : Fin k) ≠ r := by
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      have hbit : insertBit I r ⟨m, hmk⟩ = I ⟨m, hmk⟩ := by
        dsimp [insertBit]; rw [if_neg hne]
      simp only [hbit]
    · rfl

private theorem countLt_insertBit_gt {k : Nat} (m : Nat) (I : Fin k → Bool) (r : Fin k)
    (hr : I r = false) (hm : r.val < m) : countLt m (insertBit I r) = countLt m I + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    dsimp [countLt]
    by_cases hlt : r.val < m
    · rw [ih hlt]
      have hne_val : m ≠ r.val := by omega
      split
      · rename_i hmk
        have hne : (⟨m, hmk⟩ : Fin k) ≠ r := fun h => hne_val (congrArg Fin.val h)
        have hbit : insertBit I r ⟨m, hmk⟩ = I ⟨m, hmk⟩ := by
          dsimp [insertBit]; rw [if_neg hne]
        simp only [hbit]
        omega
      · omega
    · have heq : m = r.val := by omega
      rw [countLt_insertBit_le m I r (by omega)]
      have hmk : m < k := by omega
      rw [dif_pos hmk, dif_pos hmk]
      have hfin : (⟨m, hmk⟩ : Fin k) = r := Fin.ext heq
      rw [hfin]
      have hbit : insertBit I r r = true := by dsimp [insertBit]; rw [if_pos rfl]
      simp only [hbit, hr, ite_true, Bool.false_eq_true, ite_false]

private theorem countLt_eraseBit_le {k : Nat} (m : Nat) (I : Fin k → Bool) (r : Fin k)
    (hm : m ≤ r.val) : countLt m (eraseBit I r) = countLt m I := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [countLt]
    rw [ih (by omega)]
    congr 1
    split
    · rename_i hmk
      have hne : (⟨m, hmk⟩ : Fin k) ≠ r := by
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      have hbit : eraseBit I r ⟨m, hmk⟩ = I ⟨m, hmk⟩ := by
        dsimp [eraseBit]; rw [if_neg hne]
      simp only [hbit]
    · rfl

private theorem countLt_eraseBit_gt {k : Nat} (m : Nat) (I : Fin k → Bool) (r : Fin k)
    (hr : I r = true) (hm : r.val < m) : countLt m (eraseBit I r) + 1 = countLt m I := by
  have h1 := countLt_insertBit_gt m (eraseBit I r) r (by dsimp [eraseBit]; rw [if_pos rfl]) hm
  rw [insertBit_eraseBit I r hr] at h1
  exact h1.symm

private theorem signBit_add_one (n : Nat) : signBit (n + 1) = - signBit n := by
  dsimp [signBit]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    rfl

private theorem signBit_mul_self (n : Nat) : signBit n * signBit n = 1 := by
  dsimp [signBit]
  by_cases h : n % 2 = 0
  · rw [if_pos h]; rfl
  · rw [if_neg h]; rfl

private theorem sumLt_zero (m : Nat) (f : Nat → Int) (hf : ∀ r, r < m → f r = 0) :
    sumLt m f = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [sumLt]
    rw [ih (fun r hr => hf r (by omega)), hf m (by omega)]
    rfl

private theorem sumLt_congr (m : Nat) (f g : Nat → Int) (h : ∀ r, r < m → f r = g r) :
    sumLt m f = sumLt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [sumLt]
    rw [ih (fun r hr => h r (by omega)), h m (by omega)]

private theorem sumLt_add (m : Nat) (f g : Nat → Int) :
    sumLt m (fun r => f r + g r) = sumLt m f + sumLt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [sumLt]
    rw [ih]
    omega

private theorem sumLt_mul_left (m : Nat) (a : Int) (f : Nat → Int) :
    a * sumLt m f = sumLt m (fun r => a * f r) := by
  induction m with
  | zero =>
    dsimp [sumLt]
    exact Int.mul_zero a
  | succ m ih =>
    dsimp [sumLt]
    rw [Int.mul_add, ih]

private theorem sumLt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumLt m (fun r => sumLt n (fun s => f r s)) =
    sumLt n (fun s => sumLt m (fun r => f r s)) := by
  induction m with
  | zero =>
    dsimp [sumLt]
    symm
    exact sumLt_zero n (fun _ => 0) (fun _ _ => rfl)
  | succ m ih =>
    dsimp [sumLt]
    rw [ih, ← sumLt_add]

private theorem sumLt_skew_zero (m : Nat) (f : Nat → Nat → Int)
    (hskew : ∀ r s, r < m → s < m → f r s + f s r = 0) :
    sumLt m (fun r => sumLt m (fun s => f r s)) = 0 := by
  let S := sumLt m (fun r => sumLt m (fun s => f r s))
  have h1 : S + S = 0 := by
    calc S + S
      _ = sumLt m (fun r => sumLt m (fun s => f r s)) +
          sumLt m (fun r => sumLt m (fun s => f s r)) := by
            dsimp [S]
            congr 1
            exact sumLt_swap m m f
      _ = sumLt m (fun r => sumLt m (fun s => f r s) + sumLt m (fun s => f s r)) := by
            rw [← sumLt_add]
      _ = sumLt m (fun r => sumLt m (fun s => f r s + f s r)) := by
            apply sumLt_congr
            intro r _
            rw [← sumLt_add]
      _ = 0 := by
            apply sumLt_zero
            intro r hr
            exact sumLt_zero m (fun s => f r s + f s r) (fun s hs => hskew r s hr hs)
  omega

private theorem sumLt_single (m r0 : Nat) (f : Nat → Int) (hr0 : r0 < m)
    (hzero : ∀ r, r < m → r ≠ r0 → f r = 0) :
    sumLt m f = f r0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    dsimp [sumLt]
    by_cases heq : r0 = m
    · subst heq
      rw [sumLt_zero r0 f (fun r hr => hzero r (by omega) (by omega))]
      omega
    · have hlt : r0 < m := by omega
      rw [ih hlt (fun r hr hne => hzero r (by omega) hne), hzero m (by omega) (by omega)]
      omega

private theorem sumLt_ne_zero_exists (m : Nat) (f : Nat → Int) (h : sumLt m f ≠ 0) :
    ∃ r : Nat, r < m ∧ f r ≠ 0 := by
  induction m with
  | zero => exact absurd rfl h
  | succ m ih =>
    dsimp [sumLt] at h
    by_cases hm : f m = 0
    · rw [hm] at h
      have h1 : sumLt m f ≠ 0 := by omega
      rcases ih h1 with ⟨r, hr, hfr⟩
      exact ⟨r, by omega, hfr⟩
    · exact ⟨m, by omega, hm⟩

/-! ## Section 2: Well-Definedness and d^2 = 0 of the Constructible Koszul Complex -/

private theorem part1a :
    ∀ (X : Type) (k : Nat) (Y : Fin k → X → Prop) (x : X) (p : Nat) (c : (Fin k → Bool) → Int),
      SupportOk Y x (p + 1) c → SupportOk Y x p (koszulDiff c) := by
  intro X k Y x p c hsupp J hne
  dsimp [koszulDiff] at hne
  rcases sumLt_ne_zero_exists k _ hne with ⟨r, hrk, hterm⟩
  rw [dif_pos hrk] at hterm
  have hJr : J ⟨r, hrk⟩ = false := by
    cases hval : J ⟨r, hrk⟩
    · rfl
    · rw [hval] at hterm
      simp only [ite_true] at hterm
      exact absurd rfl hterm
  rw [hJr] at hterm
  simp only [Bool.false_eq_true, ite_false] at hterm
  have hcne : c (insertBit J ⟨r, hrk⟩) ≠ 0 := by
    intro hc0
    rw [hc0, Int.mul_zero] at hterm
    exact hterm rfl
  rcases hsupp (insertBit J ⟨r, hrk⟩) hcne with ⟨hcard, hU⟩
  constructor
  · have hstep := countLt_insertBit_gt k J ⟨r, hrk⟩ hJr hrk
    omega
  · intro i hi
    apply hU i
    dsimp [insertBit]
    by_cases hir : i = ⟨r, hrk⟩
    · rw [if_pos hir]
    · rw [if_neg hir]
      exact hi

private theorem part1b :
    ∀ (k : Nat) (c : (Fin k → Bool) → Int) (I : Fin k → Bool),
      koszulDiff (koszulDiff c) I = 0 := by
  intro k c I
  dsimp [koszulDiff]
  have hpush :
      sumLt k (fun r =>
        if hr : r < k then
          if I ⟨r, hr⟩ then 0
          else signBit (countLt r I) *
            sumLt k (fun s =>
              if hs : s < k then
                if insertBit I ⟨r, hr⟩ ⟨s, hs⟩ then 0
                else signBit (countLt s (insertBit I ⟨r, hr⟩)) *
                  c (insertBit (insertBit I ⟨r, hr⟩) ⟨s, hs⟩)
              else 0)
        else 0) =
      sumLt k (fun r =>
        sumLt k (fun s =>
          if hr : r < k then
            if hs : s < k then
              if I ⟨r, hr⟩ then 0
              else if insertBit I ⟨r, hr⟩ ⟨s, hs⟩ then 0
              else signBit (countLt r I) * signBit (countLt s (insertBit I ⟨r, hr⟩)) *
                c (insertBit (insertBit I ⟨r, hr⟩) ⟨s, hs⟩)
            else 0
          else 0)) := by
    apply sumLt_congr
    intro r hrk
    rw [dif_pos hrk]
    by_cases hIr : I ⟨r, hrk⟩ = true
    · rw [if_pos hIr]
      symm
      apply sumLt_zero
      intro s hsk
      rw [dif_pos hrk, dif_pos hsk, if_pos hIr]
    · rw [if_neg hIr, sumLt_mul_left]
      apply sumLt_congr
      intro s hsk
      rw [dif_pos hrk, dif_pos hsk, dif_pos hsk, if_neg hIr]
      by_cases hIs : insertBit I ⟨r, hrk⟩ ⟨s, hsk⟩ = true
      · rw [if_pos hIs, if_pos hIs, Int.mul_zero]
      · rw [if_neg hIs, if_neg hIs, Int.mul_assoc]
  rw [hpush]
  apply sumLt_skew_zero
  intro r s hrk hsk
  rw [dif_pos hrk, dif_pos hsk, dif_pos hsk, dif_pos hrk]
  by_cases hrs : r = s
  · subst hrs
    by_cases hIr : I ⟨r, hrk⟩ = true
    · rw [if_pos hIr]; rfl
    · rw [if_neg hIr]
      have hins : insertBit I ⟨r, hrk⟩ ⟨r, hrk⟩ = true := by
        dsimp [insertBit]; rw [if_pos rfl]
      rw [if_pos hins]; rfl
  · by_cases hIr : I ⟨r, hrk⟩ = true
    · rw [if_pos hIr]
      by_cases hIs : I ⟨s, hsk⟩ = true
      · rw [if_pos hIs]; rfl
      · rw [if_neg hIs]
        have hne : (⟨r, hrk⟩ : Fin k) ≠ ⟨s, hsk⟩ := fun h => hrs (congrArg Fin.val h)
        have hins : insertBit I ⟨s, hsk⟩ ⟨r, hrk⟩ = true := by
          dsimp [insertBit]; rw [if_neg hne]; exact hIr
        rw [if_pos hins]; rfl
    · by_cases hIs : I ⟨s, hsk⟩ = true
      · rw [if_neg hIr, if_pos hIs]
        have hne : (⟨s, hsk⟩ : Fin k) ≠ ⟨r, hrk⟩ := fun h => hrs (congrArg Fin.val h).symm
        have hins : insertBit I ⟨r, hrk⟩ ⟨s, hsk⟩ = true := by
          dsimp [insertBit]; rw [if_neg hne]; exact hIs
        rw [if_pos hins]; rfl
      · have hIrF : I ⟨r, hrk⟩ = false := by
          cases hval : I ⟨r, hrk⟩
          · rfl
          · exact absurd hval hIr
        have hIsF : I ⟨s, hsk⟩ = false := by
          cases hval : I ⟨s, hsk⟩
          · rfl
          · exact absurd hval hIs
        have hne1 : (⟨s, hsk⟩ : Fin k) ≠ ⟨r, hrk⟩ := fun h => hrs (congrArg Fin.val h).symm
        have hne2 : (⟨r, hrk⟩ : Fin k) ≠ ⟨s, hsk⟩ := fun h => hrs (congrArg Fin.val h)
        have hins1 : insertBit I ⟨r, hrk⟩ ⟨s, hsk⟩ = false := by
          dsimp [insertBit]; rw [if_neg hne1]; exact hIsF
        have hins2 : insertBit I ⟨s, hsk⟩ ⟨r, hrk⟩ = false := by
          dsimp [insertBit]; rw [if_neg hne2]; exact hIrF
        rw [if_neg hIr, if_neg hIs, hins1, hins2]
        simp only [Bool.false_eq_true, ite_false]
        rw [insertBit_comm I ⟨s, hsk⟩ ⟨r, hrk⟩]
        by_cases hlt : r < s
        · rw [countLt_insertBit_gt s I ⟨r, hrk⟩ hIrF hlt,
              countLt_insertBit_le r I ⟨s, hsk⟩ (Nat.le_of_lt hlt),
              signBit_add_one]
          have hmul : signBit (countLt r I) * -signBit (countLt s I) =
              -(signBit (countLt s I) * signBit (countLt r I)) := by
            rw [Int.mul_neg, Int.mul_comm]
          rw [hmul, Int.neg_mul, Int.add_left_neg]
        · have hgt : s < r := by omega
          rw [countLt_insertBit_le s I ⟨r, hrk⟩ (Nat.le_of_lt hgt),
              countLt_insertBit_gt r I ⟨s, hsk⟩ hIsF hgt,
              signBit_add_one]
          have hmul : signBit (countLt s I) * -signBit (countLt r I) =
              -(signBit (countLt r I) * signBit (countLt s I)) := by
            rw [Int.mul_neg, Int.mul_comm]
          rw [hmul, Int.neg_mul, Int.add_right_neg]

/-! ## Section 3: Simplicial Cone Contracting Homotopy and Acyclicity -/

private def coneHomotopy {k : Nat} (r0 : Fin k) (c : (Fin k → Bool) → Int)
    (I : Fin k → Bool) : Int :=
  if I r0 then signBit (countLt r0.val I) * c (eraseBit I r0) else 0

private theorem coneHomotopy_support {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X)
    (r0 : Fin k) (hr0 : ¬ Y r0 x) (p : Nat) (c : (Fin k → Bool) → Int)
    (hsupp : SupportOk Y x p c) :
    SupportOk Y x (p + 1) (coneHomotopy r0 c) := by
  intro I hne
  dsimp [coneHomotopy] at hne
  have hIr0 : I r0 = true := by
    cases hval : I r0
    · rw [hval] at hne
      exact absurd rfl hne
    · rfl
  rw [if_pos hIr0] at hne
  have hcne : c (eraseBit I r0) ≠ 0 := by
    intro hc0
    rw [hc0, Int.mul_zero] at hne
    exact hne rfl
  rcases hsupp (eraseBit I r0) hcne with ⟨hcard, hU⟩
  constructor
  · have hstep := countLt_eraseBit_gt k I r0 hIr0 r0.isLt
    omega
  · intro i hi
    by_cases hir0 : i = r0
    · subst hir0
      exact hr0
    · apply hU i
      dsimp [eraseBit]
      rw [if_neg hir0]
      exact hi

private theorem coneHomotopy_identity {k : Nat} (r0 : Fin k) (c : (Fin k → Bool) → Int)
    (I : Fin k → Bool) :
    koszulDiff (coneHomotopy r0 c) I + coneHomotopy r0 (koszulDiff c) I = c I := by
  by_cases hIr0 : I r0 = true
  · let I' := eraseBit I r0
    have h1 : koszulDiff (coneHomotopy r0 c) I =
        sumLt k (fun r =>
          if hr : r < k then
            if I ⟨r, hr⟩ then 0
            else signBit (countLt r I) * signBit (countLt r0.val (insertBit I ⟨r, hr⟩)) *
              c (eraseBit (insertBit I ⟨r, hr⟩) r0)
          else 0) := by
      dsimp [koszulDiff, coneHomotopy]
      apply sumLt_congr
      intro r hrk
      rw [dif_pos hrk, dif_pos hrk]
      by_cases hIr : I ⟨r, hrk⟩ = true
      · rw [if_pos hIr, if_pos hIr]
      · rw [if_neg hIr, if_neg hIr]
        have hins : insertBit I ⟨r, hrk⟩ r0 = true := by
          dsimp [insertBit]
          by_cases heq : r0 = ⟨r, hrk⟩
          · rw [if_pos heq]
          · rw [if_neg heq]; exact hIr0
        rw [if_pos hins, Int.mul_assoc]
    have h2 : coneHomotopy r0 (koszulDiff c) I =
        sumLt k (fun r =>
          if hr : r < k then
            if I' ⟨r, hr⟩ then 0
            else signBit (countLt r0.val I) * signBit (countLt r I') *
              c (insertBit I' ⟨r, hr⟩)
          else 0) := by
      dsimp [coneHomotopy, koszulDiff]
      rw [if_pos hIr0, sumLt_mul_left]
      apply sumLt_congr
      intro r hrk
      rw [dif_pos hrk, dif_pos hrk]
      by_cases hI'r : I' ⟨r, hrk⟩ = true
      · rw [if_pos hI'r, if_pos hI'r, Int.mul_zero]
      · rw [if_neg hI'r, if_neg hI'r, Int.mul_assoc]
    rw [h1, h2, ← sumLt_add]
    have hsingle := sumLt_single k r0.val
      (fun r =>
        (if hr : r < k then
          if I ⟨r, hr⟩ then 0
          else signBit (countLt r I) * signBit (countLt r0.val (insertBit I ⟨r, hr⟩)) *
            c (eraseBit (insertBit I ⟨r, hr⟩) r0)
        else 0) +
        (if hr : r < k then
          if I' ⟨r, hr⟩ then 0
          else signBit (countLt r0.val I) * signBit (countLt r I') *
            c (insertBit I' ⟨r, hr⟩)
        else 0)) r0.isLt
    rw [hsingle]
    · rw [dif_pos r0.isLt, dif_pos r0.isLt, if_pos hIr0]
      have hI'r0 : I' r0 = false := by
        dsimp [I', eraseBit]; rw [if_pos rfl]
      rw [hI'r0]
      simp only [Bool.false_eq_true, ite_false]
      have hins : insertBit I' r0 = I := insertBit_eraseBit I r0 hIr0
      have hcnt : countLt r0.val I' = countLt r0.val I :=
        countLt_eraseBit_le r0.val I r0 (Nat.le_refl _)
      rw [hins, hcnt, signBit_mul_self, Int.one_mul, Int.zero_add]
    · intro r hrk hne
      rw [dif_pos hrk, dif_pos hrk]
      have hfin_ne : (⟨r, hrk⟩ : Fin k) ≠ r0 := fun h => hne (congrArg Fin.val h)
      have hI'eq : I' ⟨r, hrk⟩ = I ⟨r, hrk⟩ := by
        dsimp [I', eraseBit]; rw [if_neg hfin_ne]
      rw [hI'eq]
      by_cases hIr : I ⟨r, hrk⟩ = true
      · rw [if_pos hIr, if_pos hIr]; rfl
      · have hIrF : I ⟨r, hrk⟩ = false := by
          cases hval : I ⟨r, hrk⟩
          · rfl
          · exact absurd hval hIr
        rw [if_neg hIr, if_neg hIr, eraseBit_insertBit_comm I ⟨r, hrk⟩ r0 hfin_ne]
        by_cases hlt : r < r0.val
        · rw [countLt_insertBit_gt r0.val I ⟨r, hrk⟩ hIrF hlt,
              countLt_eraseBit_le r I r0 (Nat.le_of_lt hlt),
              signBit_add_one]
          have hmul : signBit (countLt r I) * -signBit (countLt r0.val I) =
              -(signBit (countLt r0.val I) * signBit (countLt r I)) := by
            rw [Int.mul_neg, Int.mul_comm]
          rw [hmul, Int.neg_mul, Int.add_left_neg]
        · have hgt : r0.val < r := by omega
          rw [countLt_insertBit_le r0.val I ⟨r, hrk⟩ (Nat.le_of_lt hgt)]
          have hcnt := countLt_eraseBit_gt r I r0 hIr0 hgt
          rw [← hcnt, signBit_add_one]
          have hmul : -signBit (countLt r I') * signBit (countLt r0.val I) =
              -(signBit (countLt r0.val I) * signBit (countLt r I')) := by
            rw [Int.neg_mul, Int.mul_comm]
          rw [hmul, Int.neg_mul, Int.add_left_neg]
  · have hIr0F : I r0 = false := by
      cases hval : I r0
      · rfl
      · exact absurd hval hIr0
    have h2 : coneHomotopy r0 (koszulDiff c) I = 0 := by
      dsimp [coneHomotopy]; rw [hIr0F]; rfl
    rw [h2, Int.add_zero]
    dsimp [koszulDiff]
    rw [sumLt_single k r0.val _ r0.isLt]
    · rw [dif_pos r0.isLt, hIr0F]
      simp only [Bool.false_eq_true, ite_false]
      dsimp [coneHomotopy]
      have hins : insertBit I r0 r0 = true := by
        dsimp [insertBit]; rw [if_pos rfl]
      rw [if_pos hins, eraseBit_insertBit I r0 hIr0F,
          countLt_insertBit_le r0.val I r0 (Nat.le_refl _),
          ← Int.mul_assoc, signBit_mul_self, Int.one_mul]
    · intro r hrk hne
      rw [dif_pos hrk]
      by_cases hIr : I ⟨r, hrk⟩ = true
      · rw [if_pos hIr]
      · rw [if_neg hIr]
        dsimp [coneHomotopy]
        have hfin_ne : r0 ≠ ⟨r, hrk⟩ := fun h => hne (congrArg Fin.val h).symm
        have hins : insertBit I ⟨r, hrk⟩ r0 = false := by
          dsimp [insertBit]; rw [if_neg hfin_ne]; exact hIr0F
        rw [hins]
        simp only [Bool.false_eq_true, ite_false, Int.mul_zero]

/-! ## Section 4: Constructive Decidability Helpers for Intersections -/

private theorem exists_not_Y_aux {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X) (m : Nat)
    (hm : m ≤ k) (hdec : ∀ i : Fin k, Y i x ∨ ¬ Y i x) :
    (∀ i : Fin k, i.val < m → Y i x) ∨ (∃ r0 : Fin k, r0.val < m ∧ ¬ Y r0 x) := by
  induction m with
  | zero =>
    exact Or.inl (fun i hi => absurd hi (Nat.not_lt_zero _))
  | succ m ih =>
    rcases ih (by omega) with hall | ⟨r0, hr0, hnot⟩
    · have hmk : m < k := by omega
      rcases hdec ⟨m, hmk⟩ with hY | hnotY
      · left
        intro i hi
        by_cases hlt : i.val < m
        · exact hall i hlt
        · have heq : i = ⟨m, hmk⟩ := Fin.ext (show i.val = m by omega)
          rw [heq]; exact hY
      · exact Or.inr ⟨⟨m, hmk⟩, Nat.lt_succ_self m, hnotY⟩
    · exact Or.inr ⟨r0, by omega, hnot⟩

private theorem inInter_or_exists_not {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X)
    (hdec : ∀ i : Fin k, Y i x ∨ ¬ Y i x) :
    inInter Y x ∨ ∃ r0 : Fin k, ¬ Y r0 x := by
  rcases exists_not_Y_aux Y x k (Nat.le_refl k) hdec with hall | ⟨r0, _, hnot⟩
  · exact Or.inl (fun i => hall i i.isLt)
  · exact Or.inr ⟨r0, hnot⟩

/-! ## Section 5: Proofs of Parts 2, 3, 4, and 5 -/

private theorem part2 :
    ∀ (X : Type) (k : Nat) (Y : Fin k → X → Prop) (x : X),
      (∀ i : Fin k, Y i x ∨ ¬ Y i x) →
      ∀ (p : Nat) (c : (Fin k → Bool) → Int),
        1 ≤ p → SupportOk Y x p c → (∀ I : Fin k → Bool, koszulDiff c I = 0) →
        ∃ b : (Fin k → Bool) → Int,
          SupportOk Y x (p + 1) b ∧ ∀ I : Fin k → Bool, koszulDiff b I = c I := by
  intro X k Y x hdec p c hp hsupp hcyc
  rcases inInter_or_exists_not Y x hdec with hIn | ⟨r0, hr0⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro I hne; exact absurd rfl hne
    · intro I
      have hzero : koszulDiff (fun _ : Fin k → Bool => (0 : Int)) I = 0 := by
        dsimp [koszulDiff]
        apply sumLt_zero
        intro r hrk
        rw [dif_pos hrk]
        by_cases hIr : I ⟨r, hrk⟩ = true
        · rw [if_pos hIr]
        · rw [if_neg hIr, Int.mul_zero]
      rw [hzero]
      symm
      by_cases hcI : c I = 0
      · exact hcI
      · rcases hsupp I hcI with ⟨hcard, hU⟩
        have hne_empty : I ≠ emptyBit := by
          intro hE
          rw [hE, countLt_empty] at hcard
          omega
        have hex : ∃ i : Fin k, I i = true := by
          by_cases h0 : countLt k I = 0
          · exact absurd ((countLt_eq_zero_iff_empty I).mp h0) hne_empty
          · rcases exists_not_Y_aux (fun i _ => I i = false) x k (Nat.le_refl k)
              (fun i => by cases hval : I i; exact Or.inl rfl; exact Or.inr (fun h => by cases h)) with
              hall | ⟨i, _, hnotF⟩
            · have hE : I = emptyBit := by funext j; exact hall j j.isLt
              exact absurd hE hne_empty
            · refine ⟨i, ?_⟩
              cases hval : I i
              · exact absurd hval hnotF
              · rfl
        rcases hex with ⟨i, hi⟩
        exact absurd (hIn i) (hU i hi)
  · refine ⟨coneHomotopy r0 c, coneHomotopy_support Y x r0 hr0 p c hsupp, ?_⟩
    intro I
    have hid := coneHomotopy_identity r0 c I
    have hkill : coneHomotopy r0 (koszulDiff c) I = 0 := by
      dsimp [coneHomotopy]
      by_cases hIr0 : I r0 = true
      · rw [if_pos hIr0, hcyc (eraseBit I r0), Int.mul_zero]
      · rw [if_neg hIr0]
    rw [hkill, Int.add_zero] at hid
    exact hid

private def deg0Chain {k : Nat} (v : Int) (I : Fin k → Bool) : Int :=
  if countLt k I = 0 then v else 0

private theorem deg0Chain_support {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X) (v : Int) :
    SupportOk Y x 0 (deg0Chain v) := by
  intro I hne
  dsimp [deg0Chain] at hne
  by_cases h0 : countLt k I = 0
  · refine ⟨h0, ?_⟩
    intro i hi
    have hF := countLt_eq_zero_imp k I h0 i i.isLt
    rw [hF] at hi
    cases hi
  · rw [if_neg h0] at hne
    exact absurd rfl hne

private theorem deg0Chain_empty {k : Nat} (v : Int) : deg0Chain (k := k) v emptyBit = v := by
  dsimp [deg0Chain]
  rw [countLt_empty, if_pos rfl]

private theorem deg0Chain_unique {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X) (v : Int)
    (c' : (Fin k → Bool) → Int) (hsupp : SupportOk Y x 0 c') (hemp : c' emptyBit = v) :
    ∀ I : Fin k → Bool, c' I = deg0Chain v I := by
  intro I
  dsimp [deg0Chain]
  by_cases h0 : countLt k I = 0
  · rw [if_pos h0, (countLt_eq_zero_iff_empty I).mp h0, hemp]
  · rw [if_neg h0]
    by_cases hc : c' I = 0
    · exact hc
    · exact absurd (hsupp I hc).1 h0

private theorem koszulDiff_empty_eq_phi1 {k : Nat} (c : (Fin k → Bool) → Int) :
    koszulDiff c emptyBit = phi1 c := by
  dsimp [koszulDiff, phi1]
  apply sumLt_congr
  intro r hrk
  rw [dif_pos hrk, dif_pos hrk]
  have hf : emptyBit (k := k) ⟨r, hrk⟩ = false := rfl
  rw [if_neg (by rw [hf]; decide), countLt_empty]
  exact Int.one_mul _

private theorem phi1_zero_of_inInter {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X)
    (hIn : inInter Y x) (b : (Fin k → Bool) → Int) (hb : SupportOk Y x 1 b) :
    phi1 b = 0 := by
  dsimp [phi1]
  apply sumLt_zero
  intro r hrk
  rw [dif_pos hrk]
  by_cases hbr : b (insertBit emptyBit ⟨r, hrk⟩) = 0
  · exact hbr
  · have hU := (hb (insertBit emptyBit ⟨r, hrk⟩) hbr).2 ⟨r, hrk⟩ (by dsimp [insertBit]; rw [if_pos rfl])
    exact absurd (hIn ⟨r, hrk⟩) hU

private theorem part3_not_inInter {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X)
    (hdec : ∀ i : Fin k, Y i x ∨ ¬ Y i x) (hnot : ¬ inInter Y x)
    (c : (Fin k → Bool) → Int) (hc : SupportOk Y x 0 c) :
    ∃ b : (Fin k → Bool) → Int,
      SupportOk Y x 1 b ∧ ∀ I : Fin k → Bool, koszulDiff b I = c I := by
  rcases inInter_or_exists_not Y x hdec with hIn | ⟨r0, hr0⟩
  · exact absurd hIn hnot
  · refine ⟨coneHomotopy r0 c, coneHomotopy_support Y x r0 hr0 0 c hc, ?_⟩
    intro I
    have hid := coneHomotopy_identity r0 c I
    have hkill : coneHomotopy r0 (koszulDiff c) I = 0 := by
      dsimp [coneHomotopy]
      by_cases hIr0 : I r0 = true
      · rw [if_pos hIr0]
        have hdc : koszulDiff c (eraseBit I r0) = 0 := by
          dsimp [koszulDiff]
          apply sumLt_zero
          intro r hrk
          rw [dif_pos hrk]
          by_cases hEr : eraseBit I r0 ⟨r, hrk⟩ = true
          · rw [if_pos hEr]
          · rw [if_neg hEr]
            have hErF : eraseBit I r0 ⟨r, hrk⟩ = false := by
              cases hval : eraseBit I r0 ⟨r, hrk⟩
              · rfl
              · exact absurd hval hEr
            have hc0 : c (insertBit (eraseBit I r0) ⟨r, hrk⟩) = 0 := by
              by_cases hne : c (insertBit (eraseBit I r0) ⟨r, hrk⟩) = 0
              · exact hne
              · have hcard := (hc _ hne).1
                have hgt := countLt_insertBit_gt k (eraseBit I r0) ⟨r, hrk⟩ hErF hrk
                omega
            rw [hc0, Int.mul_zero]
        rw [hdc, Int.mul_zero]
      · rw [if_neg hIr0]
    rw [hkill, Int.add_zero] at hid
    exact hid

private theorem part3 :
    ∀ (X : Type) (k : Nat) (Y : Fin k → X → Prop) (x : X),
      (∀ i : Fin k, Y i x ∨ ¬ Y i x) →
      (inInter Y x →
        (∀ b : (Fin k → Bool) → Int, SupportOk Y x 1 b → koszulDiff b emptyBit = 0) ∧
        (∀ v : Int, ∃ c : (Fin k → Bool) → Int,
          SupportOk Y x 0 c ∧ c emptyBit = v ∧
          ∀ c' : (Fin k → Bool) → Int, SupportOk Y x 0 c' → c' emptyBit = v →
            ∀ I : Fin k → Bool, c' I = c I)) ∧
      (¬ inInter Y x →
        ∀ c : (Fin k → Bool) → Int, SupportOk Y x 0 c →
          ∃ b : (Fin k → Bool) → Int,
            SupportOk Y x 1 b ∧ ∀ I : Fin k → Bool, koszulDiff b I = c I) := by
  intro X k Y x hdec
  constructor
  · intro hIn
    constructor
    · intro b hb
      rw [koszulDiff_empty_eq_phi1]
      exact phi1_zero_of_inInter Y x hIn b hb
    · intro v
      exact ⟨deg0Chain v, deg0Chain_support Y x v, deg0Chain_empty v,
             deg0Chain_unique Y x v⟩
  · exact part3_not_inInter Y x hdec

private theorem part4 :
    ∀ (X : Type) (k : Nat) (Y : Fin k → X → Prop) (x : X),
      (∀ i : Fin k, Y i x ∨ ¬ Y i x) →
      (∀ c : (Fin k → Bool) → Int, SupportOk Y x 1 c →
        StalkZ (fun z => ¬ inInter Y z) x (phi1 c)) ∧
      (∀ c : (Fin k → Bool) → Int, koszulDiff c emptyBit = phi1 c) ∧
      (∀ c : (Fin k → Bool) → Int, SupportOk Y x 0 c →
        ((∃ v : Int, StalkZ (fun z => ¬ inInter Y z) x v ∧ v = c emptyBit) ↔
         (∃ b : (Fin k → Bool) → Int,
            SupportOk Y x 1 b ∧ ∀ I : Fin k → Bool, koszulDiff b I = c I))) ∧
      (∀ v : Int, ∃ c : (Fin k → Bool) → Int, SupportOk Y x 0 c ∧ c emptyBit = v) := by
  intro X k Y x hdec
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hne hIn
    exact hne (phi1_zero_of_inInter Y x hIn c hc)
  · intro c
    exact koszulDiff_empty_eq_phi1 c
  · intro c hc
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases inInter_or_exists_not Y x hdec with hIn | ⟨r0, hr0⟩
      · have h0 : c emptyBit = 0 := by
          by_cases hne : c emptyBit = 0
          · exact hne
          · exact absurd hIn (hv hne)
        refine ⟨fun _ => 0, ?_, ?_⟩
        · intro I hne; exact absurd rfl hne
        · intro I
          have hdz : koszulDiff (fun _ : Fin k → Bool => (0 : Int)) I = 0 := by
            dsimp [koszulDiff]
            apply sumLt_zero
            intro r hrk
            rw [dif_pos hrk]
            by_cases hIr : I ⟨r, hrk⟩ = true
            · rw [if_pos hIr]
            · rw [if_neg hIr, Int.mul_zero]
          rw [hdz]
          have huniq := deg0Chain_unique Y x 0 c hc h0 I
          rw [huniq]
          dsimp [deg0Chain]
          split <;> rfl
      · exact part3_not_inInter Y x hdec (fun hIn => hr0 (hIn r0)) c hc
    · rintro ⟨b, hb, hdb⟩
      refine ⟨c emptyBit, ?_, rfl⟩
      intro hne hIn
      have h1 : koszulDiff b emptyBit = 0 := by
        rw [koszulDiff_empty_eq_phi1]
        exact phi1_zero_of_inInter Y x hIn b hb
      rw [hdb emptyBit] at h1
      exact hne h1
  · intro v
    exact ⟨deg0Chain v, deg0Chain_support Y x v, deg0Chain_empty v⟩

private theorem part5 :
    (∀ f1 f2 z : Int, algKoszulD1 f1 f2 (algKoszulD2 f1 f2 z) = 0) ∧
    (∀ f : Int, f ≠ 0 → f ≠ 1 → f ≠ -1 →
      ∃ p : Int × Int, algKoszulD1 f f p = 0 ∧ ∀ z : Int, algKoszulD2 f f z ≠ p) ∧
    (∀ (X : Type) (Z : X → Prop) (x : X),
      (Z x ∨ ¬ Z x) →
      ∀ c : (Fin 2 → Bool) → Int,
        SupportOk (fun (_ : Fin 2) => Z) x 1 c → (∀ I : Fin 2 → Bool, koszulDiff c I = 0) →
        ∃ b : (Fin 2 → Bool) → Int,
          SupportOk (fun (_ : Fin 2) => Z) x 2 b ∧ ∀ I : Fin 2 → Bool, koszulDiff b I = c I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f1 f2 z
    dsimp [algKoszulD1, algKoszulD2]
    rw [Int.neg_mul, Int.mul_neg, Int.mul_left_comm, Int.add_left_neg]
  · intro f hf0 hf1 hfm1
    refine ⟨(1, -1), ?_, ?_⟩
    · dsimp [algKoszulD1]
      omega
    · intro z h
      dsimp [algKoszulD2] at h
      have h2 : f * z = -1 := congrArg Prod.snd h
      have hnat : f.natAbs * z.natAbs = 1 := by
        have hna := congrArg Int.natAbs h2
        rw [Int.natAbs_mul] at hna
        exact hna
      have hf_abs : f.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hnat
      omega
  · intro X Z x hZ c hc hcyc
    exact part2 X 2 (fun (_ : Fin 2) => Z) x (fun _ => hZ) 1 c (Nat.le_refl 1) hc hcyc

/-! ## Main Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_273793.main :=
  ⟨part1a, part1b, part2, part3, part4, part5⟩
