import OMAStatements.S_mo_477709

open OMA.S_mo_477709

/-! ### 1. Finite sums over `Fin m` and `Nat` -/

private lemma sumFin_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    sumFin m f = sumFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private lemma sumFin_zero (m : Nat) : sumFin m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumFin, ih, Int.add_zero]

private lemma sumFin_add {m : Nat} (f g : Fin m → Int) :
    sumFin m (fun i => f i + g i) = sumFin m f + sumFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma sumFin_neg {m : Nat} (f : Fin m → Int) :
    sumFin m (fun i => -f i) = -sumFin m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc)]
    omega

private lemma sumFin_smul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    sumFin m (fun i => c * f i) = c * sumFin m f := by
  induction m with
  | zero => simp only [sumFin, Int.mul_zero]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private lemma sumFin_swap {m k : Nat} (f : Fin m → Fin k → Int) :
    sumFin m (fun i => sumFin k (fun j => f i j)) =
      sumFin k (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero k).symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

private lemma sumFin_ite_eq {m : Nat} (j : Fin m) (v : Int) :
    sumFin m (fun i => if i = j then v else 0) = v := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [sumFin]
    by_cases hjm : j.val = m
    · have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
      subst hj
      have h0 : sumFin m (fun i : Fin m => if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then v else 0) = 0 := by
        apply Eq.trans _ (sumFin_zero m)
        apply sumFin_congr
        intro i
        have hne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
          intro heq
          have hv : i.val = m := congrArg Fin.val heq
          exact Nat.ne_of_lt i.isLt hv
        rw [if_neg hne]
      rw [h0, Int.zero_add, if_pos rfl]
    · have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjm
      let j' : Fin m := ⟨j.val, hlt⟩
      have hj : j = j'.castSucc := Fin.ext rfl
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := by
        intro heq
        exact hjm (congrArg Fin.val heq).symm
      rw [if_neg hne, Int.add_zero]
      have heq : sumFin m (fun i : Fin m => if i.castSucc = j then v else 0) =
          sumFin m (fun i : Fin m => if i = j' then v else 0) := by
        apply sumFin_congr
        intro i
        have hiff : i.castSucc = j ↔ i = j' := by
          rw [hj]
          constructor
          · intro h
            have hv : i.val = j'.val := congrArg (fun x : Fin (m + 1) => x.val) h
            exact Fin.ext hv
          · intro h; rw [h]
        by_cases hi : i = j'
        · rw [if_pos (hiff.mpr hi), if_pos hi]
        · rw [if_neg (fun h => hi (hiff.mp h)), if_neg hi]
      rw [heq, ih j']

private lemma sumFinNat_congr {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    sumFinNat m f = sumFinNat m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private lemma sumFinNat_le_of_mem {m : Nat} (f : Fin m → Nat) (j : Fin m) :
    f j ≤ sumFinNat m f := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [sumFinNat]
    by_cases hjm : j.val = m
    · have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
      rw [hj]
      omega
    · have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjm
      have h1 := ih (fun i => f i.castSucc) ⟨j.val, hlt⟩
      have hj : (⟨j.val, hlt⟩ : Fin m).castSucc = j := Fin.ext rfl
      rw [hj] at h1
      omega

private lemma sumFinNat_ext_zero {r R : Nat} (hr : r ≤ R) (f : Fin R → Nat)
    (hzero : ∀ j : Fin R, j.val ≥ r → f j = 0) :
    sumFinNat R f = sumFinNat r (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩) := by
  induction R with
  | zero =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    rfl
  | succ R ih =>
    by_cases hlt : r ≤ R
    · simp only [sumFinNat]
      have htop : f ⟨R, Nat.lt_succ_self R⟩ = 0 := hzero ⟨R, Nat.lt_succ_self R⟩ hlt
      rw [htop, Nat.add_zero]
      exact ih hlt (fun i => f i.castSucc) (fun j hj => hzero j.castSucc hj)
    · have heq : r = R + 1 := by omega
      subst heq
      apply sumFinNat_congr
      intro i
      rfl

private lemma sumNatRange_congr {k : Nat} {f g : Nat → Int} (h : ∀ a, a ≤ k → f a = g a) :
    sumNatRange k f = sumNatRange k g := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumNatRange]
    rw [ih (fun a ha => h a (Nat.le_succ_of_le ha)), h (k + 1) (Nat.le_refl (k + 1))]

private lemma sumNatRange_sub (k : Nat) (f g : Nat → Int) :
    sumNatRange k (fun a => f a - g a) = sumNatRange k f - sumNatRange k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumNatRange, ih]
    omega

private lemma sumNatRange_zero (k : Nat) : sumNatRange k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumNatRange, ih, Int.add_zero]

private lemma sumNatRange_split_le (k e : Nat) (f : Nat → Int) (hzero : ∀ a, a < e → f a = 0) :
    sumNatRange k f = if k ≥ e then sumNatRange (k - e) (fun a => f (a + e)) else 0 := by
  induction k with
  | zero =>
    simp only [sumNatRange]
    by_cases he : 0 ≥ e
    · have he0 : e = 0 := by omega
      subst he0
      rw [if_pos (Nat.le_refl 0)]
      rfl
    · rw [if_neg he]
      exact hzero 0 (by omega)
  | succ k ih =>
    change sumNatRange k f + f (k + 1) = _
    rw [ih]
    by_cases hk : k ≥ e
    · have hk1 : k + 1 ≥ e := by omega
      rw [if_pos hk, if_pos hk1]
      have hsub : k + 1 - e = (k - e) + 1 := by omega
      rw [hsub]
      simp only [sumNatRange]
      have hadd : k - e + 1 + e = k + 1 := by omega
      rw [hadd]
    · by_cases hk1 : k + 1 ≥ e
      · rw [if_neg hk, if_pos hk1, Int.zero_add]
        have hsub : k + 1 - e = 0 := by omega
        have heq : 0 + e = k + 1 := by omega
        rw [hsub, sumNatRange, heq]
      · rw [if_neg hk, if_neg hk1, Int.zero_add]
        exact hzero (k + 1) (by omega)

/-! ### 2. Koszul sign laws and index manipulation -/

private lemma koszulCount_zero_of_lt {m : Nat} (S : Fin m → Bool) (bound : Nat)
    (h : ∀ j : Fin m, j.val < bound → S j = false) :
    koszulCount m S bound = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [koszulCount]
    rw [ih (fun i => S i.castSucc) (fun j hj => h j.castSucc hj)]
    by_cases hmb : m < bound
    · have hs : S ⟨m, Nat.lt_succ_self m⟩ = false := h ⟨m, Nat.lt_succ_self m⟩ hmb
      simp only [hs, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [hmb, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private lemma koszulCount_setExt_ge {m : Nat} (i : Fin m) (b : Bool) (S : Fin m → Bool)
    (bound : Nat) (hge : bound ≤ i.val) :
    koszulCount m (setExt i b S) bound = koszulCount m S bound := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [koszulCount]
    by_cases him : i.val = m
    · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
      subst hi
      have hcongr : (fun j : Fin m => setExt ⟨m, Nat.lt_succ_self m⟩ b S j.castSucc) =
          (fun j : Fin m => S j.castSucc) := by
        funext j
        have hne : j.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
          intro heq
          exact Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
        simp only [setExt, hne, ↓reduceIte]
      have hnotlt : ¬ (m < bound) := by omega
      simp only [hcongr, hnotlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) him
      let i' : Fin m := ⟨i.val, hlt⟩
      have hi : i = i'.castSucc := Fin.ext rfl
      have hcongr : (fun j : Fin m => setExt i b S j.castSucc) =
          setExt i' b (fun j : Fin m => S j.castSucc) := by
        funext j
        simp only [setExt]
        by_cases hji : j = i'
        · have hji2 : j.castSucc = i := by rw [hji, hi]
          rw [if_pos hji2, if_pos hji]
        · have hji2 : j.castSucc ≠ i := by
            intro heq
            have hv : j.val = i'.val := congrArg (fun x : Fin (m + 1) => x.val) heq
            exact hji (Fin.ext hv)
          rw [if_neg hji2, if_neg hji]
      have htop : setExt i b S ⟨m, Nat.lt_succ_self m⟩ = S ⟨m, Nat.lt_succ_self m⟩ := by
        have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i := by
          intro heq; exact him (congrArg Fin.val heq).symm
        simp only [setExt, hne, ↓reduceIte]
      rw [hcongr, htop, ih i' (fun j => S j.castSucc) hge]

private lemma koszulCount_setExt_lt_true {m : Nat} (i : Fin m) (S : Fin m → Bool)
    (bound : Nat) (hlt : i.val < bound) (hfalse : S i = false) :
    koszulCount m (setExt i true S) bound = koszulCount m S bound + 1 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [koszulCount]
    by_cases him : i.val = m
    · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
      subst hi
      have hcongr : (fun j : Fin m => setExt ⟨m, Nat.lt_succ_self m⟩ true S j.castSucc) =
          (fun j : Fin m => S j.castSucc) := by
        funext j
        have hne : j.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
          intro heq
          exact Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
        simp only [setExt, hne, ↓reduceIte]
      have htop1 : setExt ⟨m, Nat.lt_succ_self m⟩ true S ⟨m, Nat.lt_succ_self m⟩ = true := by
        simp only [setExt, ↓reduceIte]
      rw [hcongr, htop1, hfalse]
      have hmb : m < bound := hlt
      simp only [hmb, decide_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
    · have himlt : i.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) him
      let i' : Fin m := ⟨i.val, himlt⟩
      have hi : i = i'.castSucc := Fin.ext rfl
      have hcongr : (fun j : Fin m => setExt i true S j.castSucc) =
          setExt i' true (fun j : Fin m => S j.castSucc) := by
        funext j
        simp only [setExt]
        by_cases hji : j = i'
        · have hji2 : j.castSucc = i := by rw [hji, hi]
          rw [if_pos hji2, if_pos hji]
        · have hji2 : j.castSucc ≠ i := by
            intro heq
            have hv : j.val = i'.val := congrArg (fun x : Fin (m + 1) => x.val) heq
            exact hji (Fin.ext hv)
          rw [if_neg hji2, if_neg hji]
      have htop : setExt i true S ⟨m, Nat.lt_succ_self m⟩ = S ⟨m, Nat.lt_succ_self m⟩ := by
        have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i := by
          intro heq; exact him (congrArg Fin.val heq).symm
        simp only [setExt, hne, ↓reduceIte]
      rw [hcongr, htop, ih i' (fun j => S j.castSucc) hlt hfalse]
      omega

private lemma koszulSign_eq_one_of_lt_false {r : Nat} (i : Fin r) (S : ExtIdx r)
    (h : ∀ j : Fin r, j.val < i.val → S j = false) :
    koszulSign i S = 1 := by
  simp only [koszulSign, koszulCount_zero_of_lt S i.val h]
  rfl

private lemma koszulSign_setExt_ge {r : Nat} (i j : Fin r) (b : Bool) (S : ExtIdx r)
    (hge : j.val ≤ i.val) :
    koszulSign j (setExt i b S) = koszulSign j S := by
  simp only [koszulSign, koszulCount_setExt_ge i b S j.val hge]

private lemma koszulSign_setExt_lt_true {r : Nat} (i j : Fin r) (S : ExtIdx r)
    (hlt : i.val < j.val) (hfalse : S i = false) :
    koszulSign j (setExt i true S) = -koszulSign j S := by
  simp only [koszulSign, koszulCount_setExt_lt_true i S j.val hlt hfalse]
  by_cases hmod : koszulCount r S j.val % 2 = 0
  · have h1 : (koszulCount r S j.val + 1) % 2 ≠ 0 := by omega
    rw [if_neg h1, if_pos hmod]
  · have h1 : (koszulCount r S j.val + 1) % 2 = 0 := by omega
    rw [if_pos h1, if_neg hmod]
    rfl

private lemma koszulSign_setExt_lt_false {r : Nat} (i j : Fin r) (S : ExtIdx r)
    (hlt : i.val < j.val) (htrue : S i = true) :
    koszulSign j (setExt i false S) = -koszulSign j S := by
  have hback : setExt i true (setExt i false S) = S := by
    funext k
    simp only [setExt]
    by_cases hki : k = i
    · subst hki; rw [if_pos rfl, htrue]
    · rw [if_neg hki, if_neg hki]
  have hf : setExt i false S i = false := by simp only [setExt, ↓reduceIte]
  have h1 := koszulSign_setExt_lt_true i j (setExt i false S) hlt hf
  rw [hback] at h1
  omega

private lemma koszulSign_anticomm {r : Nat} (i j : Fin r) (S : ExtIdx r)
    (hne : i ≠ j) (hi : S i = false) (hj : S j = false) :
    koszulSign i S * koszulSign j (setExt i true S) =
      -(koszulSign j S * koszulSign i (setExt j true S)) := by
  by_cases hlt : i.val < j.val
  · rw [koszulSign_setExt_lt_true i j S hlt hi,
        koszulSign_setExt_ge j i true S (Nat.le_of_lt hlt),
        Int.mul_neg, Int.mul_comm]
  · have hjlt : j.val < i.val := by
      have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    rw [koszulSign_setExt_ge i j true S (Nat.le_of_lt hjlt),
        koszulSign_setExt_lt_true j i S hjlt hj,
        Int.mul_neg, Int.neg_neg, Int.mul_comm]

private lemma decPoly_comm {r : Nat} (i j : Fin r) (α : PolyIdx r) :
    decPoly j (decPoly i α) = decPoly i (decPoly j α) := by
  funext k
  simp only [decPoly]
  by_cases hki : k = i
  · subst hki
    by_cases hkj : k = j
    · subst hkj; rfl
    · rw [if_neg hkj, if_pos rfl, if_pos rfl, if_neg hkj]
  · by_cases hkj : k = j
    · subst hkj; rw [if_pos rfl, if_neg hki, if_neg hki, if_pos rfl]
    · rw [if_neg hkj, if_neg hki, if_neg hki, if_neg hkj]

private lemma setExt_comm {r : Nat} (i j : Fin r) (b1 b2 : Bool) (S : ExtIdx r) (hne : i ≠ j) :
    setExt j b2 (setExt i b1 S) = setExt i b1 (setExt j b2 S) := by
  funext k
  simp only [setExt]
  by_cases hki : k = i
  · subst hki; rw [if_neg hne, if_pos rfl, if_pos rfl]
  · by_cases hkj : k = j
    · subst hkj; rw [if_pos rfl, if_neg hki, if_pos rfl]
    · rw [if_neg hkj, if_neg hki, if_neg hki, if_neg hkj]

private lemma decPoly_incPoly_comm {r : Nat} (i j : Fin r) (α : PolyIdx r) (hne : i ≠ j) :
    decPoly j (incPoly i α) = incPoly i (decPoly j α) := by
  funext k
  simp only [decPoly, incPoly]
  by_cases hki : k = i
  · subst hki; rw [if_neg hne, if_pos rfl, if_pos rfl, if_neg hne]
  · by_cases hkj : k = j
    · subst hkj; rw [if_pos rfl, if_neg hki, if_neg hki, if_pos rfl]
    · rw [if_neg hkj, if_neg hki, if_neg hki, if_neg hkj]

/-! ### 3. `d^2 = 0` and exact integral contracting homotopy `dh + hd = id - π_0` -/

private lemma borelDiff_sq {r : Nat} (c : BKChain r) :
    borelDiff (borelDiff c) = bkZero := by
  funext α S
  simp only [borelDiff, bkZero]
  have hexpand : ∀ i : Fin r,
      (if (!S i && decide (α i ≥ 1)) = true then
        koszulSign i S * sumFin r (fun j =>
          if (!(setExt i true S j) && decide (decPoly i α j ≥ 1)) = true then
            koszulSign j (setExt i true S) *
              c (decPoly j (decPoly i α)) (setExt j true (setExt i true S))
          else 0)
      else 0) =
      sumFin r (fun j =>
        if (!S i && decide (α i ≥ 1) && !S j && decide (α j ≥ 1) && decide (i ≠ j)) = true then
          koszulSign i S * koszulSign j (setExt i true S) *
            c (decPoly j (decPoly i α)) (setExt j true (setExt i true S))
        else 0) := by
    intro i
    by_cases hi : (!S i && decide (α i ≥ 1)) = true
    · rw [if_pos hi, ← sumFin_smul_left]
      apply sumFin_congr
      intro j
      by_cases hij : i = j
      · subst hij
        have hst : setExt i true S i = true := by simp only [setExt, ↓reduceIte]
        have hne : decide (i ≠ i) = false := decide_eq_false (fun h => h rfl)
        simp only [hst, hne, Bool.not_true, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      · have hji : j ≠ i := fun h => hij h.symm
        have hst : setExt i true S j = S j := by simp only [setExt, hji, ↓reduceIte]
        have hdc : decPoly i α j = α j := by simp only [decPoly, hji, ↓reduceIte]
        rw [hst, hdc]
        by_cases hj : (!S j && decide (α j ≥ 1)) = true
        · have hcond : (!S i && decide (α i ≥ 1) && !S j && decide (α j ≥ 1) && decide (i ≠ j)) = true := by
            simp only [Bool.and_eq_true] at hi hj ⊢
            exact ⟨⟨⟨hi, hj.1⟩, hj.2⟩, decide_eq_true hij⟩
          rw [if_pos hj, if_pos hcond, Int.mul_assoc]
        · have hcond : (!S i && decide (α i ≥ 1) && !S j && decide (α j ≥ 1) && decide (i ≠ j)) = false := by
            cases h1 : !S j <;> cases h2 : decide (α j ≥ 1)
            · simp only [Bool.and_false, Bool.false_and]
            · simp only [Bool.and_false, Bool.false_and]
            · simp only [Bool.and_false, Bool.false_and]
            · exfalso; apply hj; simp only [h1, h2, Bool.and_true]
          rw [if_neg hj, hcond, if_neg Bool.false_ne_true, Int.mul_zero]
    · rw [if_neg hi]
      apply Eq.trans (sumFin_zero r).symm
      apply sumFin_congr
      intro j
      have hfalse : (!S i && decide (α i ≥ 1)) = false := by
        cases hb : (!S i && decide (α i ≥ 1)) with
        | false => rfl
        | true => exact absurd hb hi
      simp only [hfalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [sumFin_congr hexpand]
  have hneg :
      sumFin r (fun i => sumFin r (fun j =>
        if (!S i && decide (α i ≥ 1) && !S j && decide (α j ≥ 1) && decide (i ≠ j)) = true then
          koszulSign i S * koszulSign j (setExt i true S) *
            c (decPoly j (decPoly i α)) (setExt j true (setExt i true S))
        else 0)) =
      -sumFin r (fun i => sumFin r (fun j =>
        if (!S i && decide (α i ≥ 1) && !S j && decide (α j ≥ 1) && decide (i ≠ j)) = true then
          koszulSign i S * koszulSign j (setExt i true S) *
            c (decPoly j (decPoly i α)) (setExt j true (setExt i true S))
        else 0)) := by
    have hstep : ∀ j : Fin r,
        sumFin r (fun i =>
          if (!S i && decide (α i ≥ 1) && !S j && decide (α j ≥ 1) && decide (i ≠ j)) = true then
            koszulSign i S * koszulSign j (setExt i true S) *
              c (decPoly j (decPoly i α)) (setExt j true (setExt i true S))
          else 0) =
        -sumFin r (fun i =>
          if (!S j && decide (α j ≥ 1) && !S i && decide (α i ≥ 1) && decide (j ≠ i)) = true then
            koszulSign j S * koszulSign i (setExt j true S) *
              c (decPoly i (decPoly j α)) (setExt i true (setExt j true S))
          else 0) := by
      intro j
      rw [← sumFin_neg]
      apply sumFin_congr
      intro i
      by_cases hc : (!S i && decide (α i ≥ 1) && !S j && decide (α j ≥ 1) && decide (i ≠ j)) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        rcases hc with ⟨⟨⟨⟨hsi, hai⟩, hsj⟩, haj⟩, hne⟩
        have hne' : j ≠ i := fun h => hne h.symm
        have hc1 : (!S i && decide (α i ≥ 1) && !S j && decide (α j ≥ 1) && decide (i ≠ j)) = true := by
          simp only [hsi, hsj, Bool.not_false, Bool.and_true, decide_eq_true hai,
            decide_eq_true haj, decide_eq_true hne]
        have hc2 : (!S j && decide (α j ≥ 1) && !S i && decide (α i ≥ 1) && decide (j ≠ i)) = true := by
          simp only [hsi, hsj, Bool.not_false, Bool.and_true, decide_eq_true hai,
            decide_eq_true haj, decide_eq_true hne']
        rw [if_pos hc1, if_pos hc2, koszulSign_anticomm i j S hne hsi hsj,
            decPoly_comm i j α, setExt_comm i j true true S hne, Int.neg_mul]
      · have hc2 : ¬ ((!S j && decide (α j ≥ 1) && !S i && decide (α i ≥ 1) && decide (j ≠ i)) = true) := by
          intro h2
          apply hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2 ⊢
          rcases h2 with ⟨⟨⟨⟨hsj, haj⟩, hsi⟩, hai⟩, hne'⟩
          exact ⟨⟨⟨⟨hsi, hai⟩, hsj⟩, haj⟩, fun h => hne' h.symm⟩
        rw [if_neg hc, if_neg hc2]
        rfl
    exact Eq.trans (sumFin_swap _) (Eq.trans (sumFin_congr hstep) (sumFin_neg _))
  omega

private lemma firstActiveAux_none_iff {r : Nat} (α : PolyIdx r) (S : ExtIdx r)
    (m : Nat) (hm : m ≤ r) :
    firstActiveAux α S m hm = none ↔
      ∀ j : Fin r, j.val < m → α j = 0 ∧ S j = false := by
  induction m with
  | zero =>
    simp only [firstActiveAux, true_iff]
    intro j hj
    exact absurd hj (Nat.not_lt_zero j.val)
  | succ m ih =>
    simp only [firstActiveAux]
    cases hprev : firstActiveAux α S m (Nat.le_of_succ_le hm) with
    | some j0 =>
      constructor
      · intro h; exact absurd h (by intro hc; cases hc)
      · intro hall
        have hnone := (ih (Nat.le_of_succ_le hm)).mpr (fun j hj => hall j (Nat.lt_succ_of_lt hj))
        rw [hprev] at hnone
        cases hnone
    | none =>
      have hprev_all := (ih (Nat.le_of_succ_le hm)).mp hprev
      by_cases hact : (decide (α ⟨m, hm⟩ > 0) || S ⟨m, hm⟩) = true
      · rw [if_pos hact]
        constructor
        · intro h; cases h
        · intro hall
          have hjm := hall ⟨m, hm⟩ (Nat.lt_succ_self m)
          simp only [hjm.1, hjm.2, Bool.or_false] at hact
          cases hact
      · rw [if_neg hact]
        constructor
        · intro _ j hj
          by_cases hjm : j.val < m
          · exact hprev_all j hjm
          · have hjeq : j = ⟨m, hm⟩ := Fin.ext (show j.val = m by omega)
            rw [hjeq]
            cases hs : S ⟨m, hm⟩ with
            | true =>
              exfalso; apply hact; simp only [hs, Bool.or_true]
            | false =>
              by_cases ha : α ⟨m, hm⟩ > 0
              · exfalso; apply hact; simp only [decide_eq_true ha, Bool.true_or]
              · exact ⟨by omega, rfl⟩
        · intro _; rfl

private lemma firstActiveAux_some_spec {r : Nat} (α : PolyIdx r) (S : ExtIdx r)
    (m : Nat) (hm : m ≤ r) (i0 : Fin r) (h : firstActiveAux α S m hm = some i0) :
    i0.val < m ∧
    (α i0 > 0 ∨ S i0 = true) ∧
    (∀ j : Fin r, j.val < i0.val → α j = 0 ∧ S j = false) := by
  induction m with
  | zero => simp only [firstActiveAux] at h; cases h
  | succ m ih =>
    simp only [firstActiveAux] at h
    cases hprev : firstActiveAux α S m (Nat.le_of_succ_le hm) with
    | some j0 =>
      rw [hprev] at h
      have heq : j0 = i0 := Option.some.inj h
      subst heq
      rcases ih (Nat.le_of_succ_le hm) hprev with ⟨hlt, hact, hmin⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hact, hmin⟩
    | none =>
      rw [hprev] at h
      have hprev_all := (firstActiveAux_none_iff α S m (Nat.le_of_succ_le hm)).mp hprev
      by_cases hact : (decide (α ⟨m, hm⟩ > 0) || S ⟨m, hm⟩) = true
      · rw [if_pos hact] at h
        have heq : (⟨m, hm⟩ : Fin r) = i0 := Option.some.inj h
        subst heq
        refine ⟨Nat.lt_succ_self m, ?_, hprev_all⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hact
        exact hact
      · rw [if_neg hact] at h
        cases h

private lemma firstActive_none_iff {r : Nat} (α : PolyIdx r) (S : ExtIdx r) :
    firstActive r α S = none ↔ isZeroBasis α S := by
  rw [firstActive, firstActiveAux_none_iff]
  constructor
  · intro h
    exact ⟨fun i => (h i i.isLt).1, fun i => (h i i.isLt).2⟩
  · intro ⟨h1, h2⟩ j _
    exact ⟨h1 j, h2 j⟩

private lemma firstActive_eq_some_of_spec {r : Nat} (α : PolyIdx r) (S : ExtIdx r) (i0 : Fin r)
    (hact : α i0 > 0 ∨ S i0 = true)
    (hmin : ∀ j : Fin r, j.val < i0.val → α j = 0 ∧ S j = false) :
    firstActive r α S = some i0 := by
  cases h : firstActive r α S with
  | none =>
    have hz := (firstActive_none_iff α S).mp h
    rcases hact with ha | hs
    · have := hz.1 i0; omega
    · have := hz.2 i0; rw [this] at hs; cases hs
  | some j0 =>
    rcases firstActiveAux_some_spec α S r (Nat.le_refl r) j0 h with ⟨_, hact_j, hmin_j⟩
    by_cases hlt : j0.val < i0.val
    · have := hmin j0 hlt
      rcases hact_j with ha | hs
      · omega
      · rw [this.2] at hs; cases hs
    · by_cases hgt : i0.val < j0.val
      · have := hmin_j i0 hgt
        rcases hact with ha | hs
        · omega
        · rw [this.2] at hs; cases hs
      · have heq : j0 = i0 := Fin.ext (by omega)
        rw [heq]

private lemma borel_contracting_homotopy {r : Nat} (c : BKChain r) (α : PolyIdx r) (S : ExtIdx r) :
    (isZeroBasis α S →
      bkAdd (borelDiff (borelHomotopy c)) (borelHomotopy (borelDiff c)) α S = 0) ∧
    (¬ isZeroBasis α S →
      bkAdd (borelDiff (borelHomotopy c)) (borelHomotopy (borelDiff c)) α S = c α S) := by
  constructor
  · intro hz
    simp only [bkAdd, borelDiff, borelHomotopy]
    have hfa : firstActive r α S = none := (firstActive_none_iff α S).mpr hz
    rw [hfa, Int.add_zero]
    apply Eq.trans _ (sumFin_zero r)
    apply sumFin_congr
    intro i
    have hai : α i = 0 := hz.1 i
    have h0 : ¬ (α i ≥ 1) := by omega
    rw [if_neg (by simp only [decide_eq_false h0, Bool.and_false]; exact Bool.false_ne_true)]
  · intro hnz
    cases hfa : firstActive r α S with
    | none => exact absurd ((firstActive_none_iff α S).mp hfa) hnz
    | some i0 =>
      rcases firstActiveAux_some_spec α S r (Nat.le_refl r) i0 hfa with ⟨_, hact0, hmin0⟩
      simp only [bkAdd, borelDiff, borelHomotopy]
      rw [hfa]
      dsimp only
      cases hs0 : S i0 with
      | false =>
        have ha0 : α i0 ≥ 1 := by
          rcases hact0 with ha | hs
          · omega
          · rw [hs0] at hs; cases hs
        rw [if_neg Bool.false_ne_true, Int.add_zero]
        have hterm : ∀ i : Fin r,
            (if (!S i && decide (α i ≥ 1)) = true then
              koszulSign i S *
                (match firstActive r (decPoly i α) (setExt i true S) with
                | none => 0
                | some j0 =>
                  if setExt i true S j0 = true then
                    c (incPoly j0 (decPoly i α)) (setExt j0 false (setExt i true S))
                  else 0)
            else 0) =
            if i = i0 then c α S else 0 := by
          intro i
          by_cases hii0 : i = i0
          · subst hii0
            have hcond : (!S i && decide (α i ≥ 1)) = true := by
              simp only [hs0, Bool.not_false, Bool.true_and, decide_eq_true ha0]
            rw [if_pos hcond, if_pos rfl]
            have hfa1 : firstActive r (decPoly i α) (setExt i true S) = some i := by
              apply firstActive_eq_some_of_spec
              · right; simp only [setExt, ↓reduceIte]
              · intro j hj
                have hji : j ≠ i := fun h => Nat.ne_of_lt hj (congrArg Fin.val h)
                simp only [decPoly, setExt, hji, ↓reduceIte]
                exact hmin0 j hj
            rw [hfa1]
            dsimp only
            have hst : setExt i true S i = true := by simp only [setExt, ↓reduceIte]
            rw [if_pos hst]
            have hks : koszulSign i S = 1 :=
              koszulSign_eq_one_of_lt_false i S (fun j hj => (hmin0 j hj).2)
            have hpoly : incPoly i (decPoly i α) = α := by
              funext k; simp only [incPoly, decPoly]
              by_cases hki : k = i
              · subst hki; rw [if_pos rfl, if_pos rfl]; omega
              · rw [if_neg hki, if_neg hki]
            have hext : setExt i false (setExt i true S) = S := by
              funext k; simp only [setExt]
              by_cases hki : k = i
              · subst hki; rw [if_pos rfl, hs0]
              · rw [if_neg hki, if_neg hki]
            rw [hks, hpoly, hext, Int.one_mul]
          · rw [if_neg hii0]
            by_cases hlt : i.val < i0.val
            · have hai : α i = 0 := (hmin0 i hlt).1
              have h0 : ¬ (α i ≥ 1) := by omega
              rw [if_neg (by simp only [decide_eq_false h0, Bool.and_false]; exact Bool.false_ne_true)]
            · have hgt : i0.val < i.val := by
                have hne_val : i.val ≠ i0.val := fun h => hii0 (Fin.ext h)
                omega
              by_cases hcond : (!S i && decide (α i ≥ 1)) = true
              · rw [if_pos hcond]
                have hfa1 : firstActive r (decPoly i α) (setExt i true S) = some i0 := by
                  apply firstActive_eq_some_of_spec
                  · left
                    have hne : i0 ≠ i := fun h => hii0 h.symm
                    simp only [decPoly, hne, ↓reduceIte]; omega
                  · intro j hj
                    have hji : j ≠ i := fun h => Nat.ne_of_lt (Nat.lt_trans hj hgt) (congrArg Fin.val h)
                    simp only [decPoly, setExt, hji, ↓reduceIte]
                    exact hmin0 j hj
                rw [hfa1]
                dsimp only
                have hne : i0 ≠ i := fun h => hii0 h.symm
                have hst : setExt i true S i0 = false := by simp only [setExt, hne, ↓reduceIte, hs0]
                rw [hst, if_neg Bool.false_ne_true, Int.mul_zero]
              · rw [if_neg hcond]
        exact Eq.trans (sumFin_congr hterm) (sumFin_ite_eq i0 (c α S))
      | true =>
        rw [if_pos rfl, ← sumFin_add]
        have hterm : ∀ i : Fin r,
            (if (!S i && decide (α i ≥ 1)) = true then
              koszulSign i S *
                (match firstActive r (decPoly i α) (setExt i true S) with
                | none => 0
                | some j0 =>
                  if setExt i true S j0 = true then
                    c (incPoly j0 (decPoly i α)) (setExt j0 false (setExt i true S))
                  else 0)
            else 0) +
            (if (!(setExt i0 false S i) && decide (incPoly i0 α i ≥ 1)) = true then
              koszulSign i (setExt i0 false S) *
                c (decPoly i (incPoly i0 α)) (setExt i true (setExt i0 false S))
            else 0) =
            if i = i0 then c α S else 0 := by
          intro i
          by_cases hii0 : i = i0
          · subst hii0
            have hc1 : (!S i && decide (α i ≥ 1)) = false := by
              simp only [hs0, Bool.not_true, Bool.false_and]
            have hc2 : (!(setExt i false S i) && decide (incPoly i α i ≥ 1)) = true := by
              simp only [setExt, incPoly, ↓reduceIte, Bool.not_false, Bool.true_and]
              exact decide_eq_true (Nat.succ_le_succ (Nat.zero_le (α i)))
            rw [hc1, if_neg Bool.false_ne_true, if_pos hc2, if_pos rfl, Int.zero_add]
            have hks : koszulSign i (setExt i false S) = 1 := by
              apply koszulSign_eq_one_of_lt_false
              intro j hj
              have hji : j ≠ i := fun h => Nat.ne_of_lt hj (congrArg Fin.val h)
              simp only [setExt, hji, ↓reduceIte]
              exact (hmin0 j hj).2
            have hpoly : decPoly i (incPoly i α) = α := by
              funext k; simp only [decPoly, incPoly]
              by_cases hki : k = i
              · subst hki; rw [if_pos rfl, if_pos rfl]; omega
              · rw [if_neg hki, if_neg hki]
            have hext : setExt i true (setExt i false S) = S := by
              funext k; simp only [setExt]
              by_cases hki : k = i
              · subst hki; rw [if_pos rfl, hs0]
              · rw [if_neg hki, if_neg hki]
            rw [hks, hpoly, hext, Int.one_mul]
          · rw [if_neg hii0]
            have hst_i : setExt i0 false S i = S i := by simp only [setExt, hii0, ↓reduceIte]
            have hinc_i : incPoly i0 α i = α i := by simp only [incPoly, hii0, ↓reduceIte]
            rw [hst_i, hinc_i]
            by_cases hlt : i.val < i0.val
            · have hai : α i = 0 := (hmin0 i hlt).1
              have h0 : ¬ (α i ≥ 1) := by omega
              have hc : (!S i && decide (α i ≥ 1)) = false := by simp only [decide_eq_false h0, Bool.and_false]
              rw [hc, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Int.add_zero]
            · have hgt : i0.val < i.val := by
                have hne_val : i.val ≠ i0.val := fun h => hii0 (Fin.ext h)
                omega
              by_cases hcond : (!S i && decide (α i ≥ 1)) = true
              · rw [if_pos hcond, if_pos hcond]
                have hfa1 : firstActive r (decPoly i α) (setExt i true S) = some i0 := by
                  apply firstActive_eq_some_of_spec
                  · right
                    have hne : i0 ≠ i := fun h => hii0 h.symm
                    simp only [setExt, hne, ↓reduceIte, hs0]
                  · intro j hj
                    have hji : j ≠ i := fun h => Nat.ne_of_lt (Nat.lt_trans hj hgt) (congrArg Fin.val h)
                    simp only [decPoly, setExt, hji, ↓reduceIte]
                    exact hmin0 j hj
                rw [hfa1]
                dsimp only
                have hne : i0 ≠ i := fun h => hii0 h.symm
                have hst0 : setExt i true S i0 = true := by simp only [setExt, hne, ↓reduceIte, hs0]
                rw [if_pos hst0, koszulSign_setExt_lt_false i0 i S hgt hs0,
                    decPoly_incPoly_comm i0 i α hne, setExt_comm i0 i false true S hne, Int.neg_mul]
                omega
              · rw [if_neg hcond, if_neg hcond, Int.add_zero]
        exact Eq.trans (sumFin_congr hterm) (sumFin_ite_eq i0 (c α S))

/-! ### 4. Universal Borel–Hilbert–Poincaré reciprocity -/

private lemma polyBettiStep_recurrence (d : Nat) (prev : Nat → Nat) (p : Nat) :
    (polyBettiStep d prev p : Int) -
      (if p ≥ d + 1 then (polyBettiStep d prev (p - (d + 1)) : Int) else 0) =
    (prev p : Int) := by
  cases p with
  | zero =>
    have hnot : ¬ (0 ≥ d + 1) := by omega
    simp only [polyBettiStep, hnot, ↓reduceIte, Int.sub_zero]
  | succ p =>
    simp only [polyBettiStep]
    by_cases hge : p + 1 ≥ d + 1
    · rw [if_pos hge, if_pos hge]
      have hsub : p + 1 - (d + 1) = p - d := Nat.succ_sub_succ p d
      rw [hsub]
      omega
    · rw [if_neg hge, if_neg hge]
      omega

private lemma borelConv_eq_delta (m : Nat) (deg : Fin m → Nat) (w : Nat) :
    borelConv m deg w = if w = 0 then 1 else 0 := by
  induction m generalizing w with
  | zero =>
    simp only [borelConv]
    cases w with
    | zero =>
      simp only [sumNatRange, polyBetti, extEulerCoeff, ↓reduceIte, Int.mul_one]
      rfl
    | succ w =>
      rw [if_neg (Nat.succ_ne_zero w)]
      apply Eq.trans _ (sumNatRange_zero (w + 1))
      apply sumNatRange_congr
      intro a ha
      simp only [polyBetti, extEulerCoeff]
      by_cases ha0 : a = 0
      · subst ha0
        have hne : w + 1 - 0 ≠ 0 := Nat.succ_ne_zero w
        rw [if_pos rfl, if_neg hne, Int.mul_zero]
      · rw [if_neg ha0, Int.ofNat_zero, Int.zero_mul]
  | succ m ih =>
    simp only [borelConv, polyBetti, extEulerCoeff]
    let d := deg ⟨m, Nat.lt_succ_self m⟩
    let prevDeg : Fin m → Nat := fun i => deg i.castSucc
    have hsplit : ∀ a, a ≤ w →
        (polyBettiStep d (polyBetti m prevDeg) a : Int) *
          (extEulerCoeff m prevDeg (w - a) -
            if w - a ≥ d + 1 then extEulerCoeff m prevDeg (w - a - (d + 1)) else 0) =
        (polyBettiStep d (polyBetti m prevDeg) a : Int) * extEulerCoeff m prevDeg (w - a) -
        (if w - a ≥ d + 1 then
          (polyBettiStep d (polyBetti m prevDeg) a : Int) * extEulerCoeff m prevDeg (w - a - (d + 1))
        else 0) := by
      intro a _
      rw [Int.mul_sub]
      by_cases hge : w - a ≥ d + 1
      · rw [if_pos hge, if_pos hge]
      · rw [if_neg hge, if_neg hge, Int.mul_zero]
    rw [sumNatRange_congr hsplit, sumNatRange_sub]
    have hshift :
        sumNatRange w (fun a =>
          if w - a ≥ d + 1 then
            (polyBettiStep d (polyBetti m prevDeg) a : Int) * extEulerCoeff m prevDeg (w - a - (d + 1))
          else 0) =
        sumNatRange w (fun a =>
          if a ≥ d + 1 then
            (polyBettiStep d (polyBetti m prevDeg) (a - (d + 1)) : Int) * extEulerCoeff m prevDeg (w - a)
          else 0) := by
      have h1 :
          sumNatRange w (fun a =>
            if a ≥ d + 1 then
              (polyBettiStep d (polyBetti m prevDeg) (a - (d + 1)) : Int) * extEulerCoeff m prevDeg (w - a)
            else 0) =
          if w ≥ d + 1 then
            sumNatRange (w - (d + 1)) (fun a =>
              (polyBettiStep d (polyBetti m prevDeg) a : Int) * extEulerCoeff m prevDeg (w - (a + (d + 1))))
          else 0 := by
        rw [sumNatRange_split_le w (d + 1)]
        · by_cases hw : w ≥ d + 1
          · rw [if_pos hw, if_pos hw]
            apply sumNatRange_congr
            intro a _
            have hge : a + (d + 1) ≥ d + 1 := by omega
            have hsub : a + (d + 1) - (d + 1) = a := by omega
            rw [if_pos hge, hsub]
          · rw [if_neg hw, if_neg hw]
        · intro a ha
          have hnot : ¬ (a ≥ d + 1) := by omega
          rw [if_neg hnot]
      rw [h1]
      by_cases hw : w ≥ d + 1
      · rw [if_pos hw]
        have htail : ∀ k, k ≤ w → k ≥ w - (d + 1) →
            sumNatRange k (fun a =>
              if w - a ≥ d + 1 then
                (polyBettiStep d (polyBetti m prevDeg) a : Int) * extEulerCoeff m prevDeg (w - a - (d + 1))
              else 0) =
            sumNatRange (w - (d + 1)) (fun a =>
              (polyBettiStep d (polyBetti m prevDeg) a : Int) * extEulerCoeff m prevDeg (w - (a + (d + 1)))) := by
          intro k hkw hkge
          induction k with
          | zero =>
            have h0 : w - (d + 1) = 0 := by omega
            rw [h0]
            simp only [sumNatRange]
            have hge0 : w - 0 ≥ d + 1 := by omega
            rw [if_pos hge0]
            have heq : w - 0 - (d + 1) = w - (0 + (d + 1)) := by omega
            rw [heq]
          | succ k ihk =>
            by_cases hk : k ≥ w - (d + 1)
            · change sumNatRange k _ + _ = _
              rw [ihk (Nat.le_of_succ_le hkw) hk]
              have hnot : ¬ (w - (k + 1) ≥ d + 1) := by omega
              dsimp only
              rw [if_neg hnot, Int.add_zero]
            · have hkeq : k + 1 = w - (d + 1) := by omega
              rw [hkeq]
              apply sumNatRange_congr
              intro a ha
              have hge : w - a ≥ d + 1 := by omega
              rw [if_pos hge]
              have heq : w - a - (d + 1) = w - (a + (d + 1)) := by omega
              rw [heq]
        exact htail w (Nat.le_refl w) (Nat.sub_le w (d + 1))
      · rw [if_neg hw]
        apply Eq.trans _ (sumNatRange_zero w)
        apply sumNatRange_congr
        intro a _
        have hnot : ¬ (w - a ≥ d + 1) := by omega
        rw [if_neg hnot]
    rw [hshift, ← sumNatRange_sub]
    have hcomb : ∀ a, a ≤ w →
        (polyBettiStep d (polyBetti m prevDeg) a : Int) * extEulerCoeff m prevDeg (w - a) -
          (if a ≥ d + 1 then
            (polyBettiStep d (polyBetti m prevDeg) (a - (d + 1)) : Int) * extEulerCoeff m prevDeg (w - a)
          else 0) =
        (polyBetti m prevDeg a : Int) * extEulerCoeff m prevDeg (w - a) := by
      intro a _
      have hrec := polyBettiStep_recurrence d (polyBetti m prevDeg) a
      by_cases hge : a ≥ d + 1
      · rw [if_pos hge] at hrec ⊢
        rw [← Int.sub_mul, hrec]
      · rw [if_neg hge] at hrec ⊢
        rw [Int.sub_zero] at hrec ⊢
        rw [hrec]
    rw [sumNatRange_congr hcomb]
    exact ih prevDeg w

/-! ### 5. Range-`N` Mimura–Toda stabilization theorem & concrete families -/

private lemma polyBettiStep_ge (d : Nat) (prev : Nat → Nat) (p : Nat) :
    prev p ≤ polyBettiStep d prev p := by
  cases p with
  | zero => simp only [polyBettiStep]; exact Nat.le_refl (prev 0)
  | succ p =>
    simp only [polyBettiStep]
    by_cases hge : p + 1 ≥ d + 1
    · rw [if_pos hge]; omega
    · rw [if_neg hge]; exact Nat.le_refl _

private lemma polyBettiStep_eq_of_lt (d : Nat) (prev : Nat → Nat) (p : Nat) (hlt : p ≤ d) :
    polyBettiStep d prev p = prev p := by
  cases p with
  | zero => simp only [polyBettiStep]
  | succ p =>
    simp only [polyBettiStep]
    have hnot : ¬ (p + 1 ≥ d + 1) := by omega
    rw [if_neg hnot]

private lemma extBetti_le_ext {r R : Nat} (hr : r ≤ R) (deg : Fin r → Nat) (deg' : Fin R → Nat)
    (hagree : ∀ i : Fin r, deg' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ = deg i) :
    ∀ q : Nat, extBetti r deg q ≤ extBetti R deg' q := by
  induction R with
  | zero =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    intro q
    exact Nat.le_refl _
  | succ R ih =>
    by_cases hlt : r ≤ R
    · intro q
      simp only [extBetti]
      have h1 := ih hlt (fun i => deg' i.castSucc) (fun i => hagree i) q
      omega
    · have heq : r = R + 1 := by omega
      subst heq
      have hdeg : deg' = deg := funext (fun i => hagree i)
      rw [hdeg]
      intro q
      exact Nat.le_refl _

private lemma extBetti_eq_range {r R N : Nat} (hr : r ≤ R) (deg : Fin r → Nat) (deg' : Fin R → Nat)
    (hagree : ∀ i : Fin r, deg' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ = deg i)
    (hhi : ∀ j : Fin R, j.val ≥ r → deg' j > N) :
    ∀ q : Nat, q ≤ N → extBetti R deg' q = extBetti r deg q := by
  induction R with
  | zero =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    intro q _; rfl
  | succ R ih =>
    by_cases hlt : r ≤ R
    · intro q hq
      simp only [extBetti]
      have htop : deg' ⟨R, Nat.lt_succ_self R⟩ > N := hhi ⟨R, Nat.lt_succ_self R⟩ hlt
      have hnot : ¬ (q ≥ deg' ⟨R, Nat.lt_succ_self R⟩) := by omega
      rw [if_neg hnot, Nat.add_zero]
      exact ih hlt (fun i => deg' i.castSucc) (fun i => hagree i)
        (fun j hj => hhi j.castSucc hj) q hq
    · have heq : r = R + 1 := by omega
      subst heq
      have hdeg : deg' = deg := funext (fun i => hagree i)
      rw [hdeg]
      intro _ _; rfl

private lemma polyBetti_le_ext {r R : Nat} (hr : r ≤ R) (deg : Fin r → Nat) (deg' : Fin R → Nat)
    (hagree : ∀ i : Fin r, deg' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ = deg i) :
    ∀ p : Nat, polyBetti r deg p ≤ polyBetti R deg' p := by
  induction R with
  | zero =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    intro p; exact Nat.le_refl _
  | succ R ih =>
    by_cases hlt : r ≤ R
    · intro p
      simp only [polyBetti]
      have h1 := ih hlt (fun i => deg' i.castSucc) (fun i => hagree i) p
      have h2 := polyBettiStep_ge (deg' ⟨R, Nat.lt_succ_self R⟩) (polyBetti R (fun i => deg' i.castSucc)) p
      exact Nat.le_trans h1 h2
    · have heq : r = R + 1 := by omega
      subst heq
      have hdeg : deg' = deg := funext (fun i => hagree i)
      rw [hdeg]
      intro p; exact Nat.le_refl _

private lemma polyBetti_eq_range {r R N : Nat} (hr : r ≤ R) (deg : Fin r → Nat) (deg' : Fin R → Nat)
    (hagree : ∀ i : Fin r, deg' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ = deg i)
    (hhi : ∀ j : Fin R, j.val ≥ r → deg' j > N) :
    ∀ p : Nat, p ≤ N + 1 → polyBetti R deg' p = polyBetti r deg p := by
  induction R with
  | zero =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    intro p _; rfl
  | succ R ih =>
    by_cases hlt : r ≤ R
    · intro p hp
      simp only [polyBetti]
      have htop : deg' ⟨R, Nat.lt_succ_self R⟩ > N := hhi ⟨R, Nat.lt_succ_self R⟩ hlt
      rw [polyBettiStep_eq_of_lt _ _ p (by omega)]
      exact ih hlt (fun i => deg' i.castSucc) (fun i => hagree i)
        (fun j hj => hhi j.castSucc hj) p hp
    · have heq : r = R + 1 := by omega
      subst heq
      have hdeg : deg' = deg := funext (fun i => hagree i)
      rw [hdeg]
      intro _ _; rfl

private lemma borel_range_N_theorem {r R N : Nat} (hr : r ≤ R) (deg : Fin r → Nat) (deg' : Fin R → Nat)
    (hagree : ∀ i : Fin r, deg' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ = deg i)
    (hhi : ∀ j : Fin R, j.val ≥ r → deg' j > N) :
    (∀ S1 S2 : ExtIdx r, inclExt (R := R) S1 = inclExt (R := R) S2 → S1 = S2) ∧
    (∀ S : ExtIdx r, extDeg deg' (inclExt (R := R) S) = extDeg deg S) ∧
    (∀ S' : ExtIdx R, extDeg deg' S' ≤ N →
      ∃ S : ExtIdx r, inclExt (R := R) S = S') ∧
    (∀ α1 α2 : PolyIdx r, inclPoly (R := R) α1 = inclPoly (R := R) α2 → α1 = α2) ∧
    (∀ α : PolyIdx r, polyDeg deg' (inclPoly (R := R) α) = polyDeg deg α) ∧
    (∀ α' : PolyIdx R, polyDeg deg' α' ≤ N + 1 →
      ∃ α : PolyIdx r, inclPoly (R := R) α = α') ∧
    (∀ q : Nat, extBetti r deg q ≤ extBetti R deg' q) ∧
    (∀ q : Nat, q ≤ N → extBetti R deg' q = extBetti r deg q) ∧
    (∀ p : Nat, polyBetti r deg p ≤ polyBetti R deg' p) ∧
    (∀ p : Nat, p ≤ N + 1 → polyBetti R deg' p = polyBetti r deg p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, extBetti_le_ext hr deg deg' hagree,
          extBetti_eq_range hr deg deg' hagree hhi,
          polyBetti_le_ext hr deg deg' hagree,
          polyBetti_eq_range hr deg deg' hagree hhi⟩
  · intro S1 S2 h
    funext i
    have hi := congrFun h ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩
    simp only [inclExt, i.isLt, ↓reduceDIte] at hi
    exact hi
  · intro S
    simp only [extDeg]
    rw [sumFinNat_ext_zero hr]
    · apply sumFinNat_congr
      intro i
      simp only [inclExt, i.isLt, ↓reduceDIte, hagree i]
    · intro j hj
      have hnot : ¬ (j.val < r) := by omega
      simp only [inclExt, hnot, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  · intro S' hdeg
    refine ⟨fun i => S' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩, ?_⟩
    funext j
    simp only [inclExt]
    by_cases hlt : j.val < r
    · simp only [hlt, ↓reduceDIte]
    · simp only [hlt, ↓reduceDIte]
      cases hs : S' j with
      | false => rfl
      | true =>
        exfalso
        have hmem := sumFinNat_le_of_mem (fun k => if S' k then deg' k else 0) j
        simp only [hs, ↓reduceIte] at hmem
        have hgt := hhi j (by omega)
        simp only [extDeg] at hdeg
        omega
  · intro α1 α2 h
    funext i
    have hi := congrFun h ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩
    simp only [inclPoly, i.isLt, ↓reduceDIte] at hi
    exact hi
  · intro α
    simp only [polyDeg]
    rw [sumFinNat_ext_zero hr]
    · apply sumFinNat_congr
      intro i
      simp only [inclPoly, i.isLt, ↓reduceDIte, hagree i]
    · intro j hj
      have hnot : ¬ (j.val < r) := by omega
      simp only [inclPoly, hnot, ↓reduceDIte, Nat.zero_mul]
  · intro α' hdeg
    refine ⟨fun i => α' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩, ?_⟩
    funext j
    simp only [inclPoly]
    by_cases hlt : j.val < r
    · simp only [hlt, ↓reduceDIte]
    · simp only [hlt, ↓reduceDIte]
      by_cases h0 : α' j = 0
      · exact h0.symm
      · exfalso
        have hmem := sumFinNat_le_of_mem (fun k => α' k * (deg' k + 1)) j
        have hgt := hhi j (by omega)
        have hmul : α' j * (deg' j + 1) ≥ 1 * (deg' j + 1) :=
          Nat.mul_le_mul_right (deg' j + 1) (Nat.pos_of_ne_zero h0)
        simp only [polyDeg] at hdeg
        omega

theorem OMA.solution : type_of% @OMA.S_mo_477709.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c
    exact borelDiff_sq c
  · intro r c α S
    exact borel_contracting_homotopy c α S
  · intro r c hdc α S hnz
    have h := (borel_contracting_homotopy c α S).2 hnz
    rw [hdc] at h
    have h0 : borelHomotopy (bkZero (r := r)) α S = 0 := by
      simp only [borelHomotopy, bkZero]
      cases firstActive r α S with
      | none => rfl
      | some i0 => dsimp only; cases S i0 <;> rfl
    simp only [bkAdd, h0, Int.add_zero] at h
    exact h
  · intro m deg w
    exact borelConv_eq_delta m deg w
  · intro r R N hr deg deg' hagree hhi
    exact borel_range_N_theorem hr deg deg' hagree hhi
  · intro r R N hr hN
    have hagree : ∀ i : Fin r,
        unitaryDeg R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ = unitaryDeg r i :=
      fun _ => rfl
    have hhi : ∀ j : Fin R, j.val ≥ r → unitaryDeg R j > N := by
      intro j hj; simp only [unitaryDeg]; omega
    exact ⟨extBetti_eq_range hr (unitaryDeg r) (unitaryDeg R) hagree hhi,
           polyBetti_eq_range hr (unitaryDeg r) (unitaryDeg R) hagree hhi⟩
  · intro r R N hr hN
    have hagree : ∀ i : Fin r,
        symplecticDeg R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ = symplecticDeg r i :=
      fun _ => rfl
    have hhi : ∀ j : Fin R, j.val ≥ r → symplecticDeg R j > N := by
      intro j hj; simp only [symplecticDeg]; omega
    exact ⟨extBetti_eq_range hr (symplecticDeg r) (symplecticDeg R) hagree hhi,
           polyBetti_eq_range hr (symplecticDeg r) (symplecticDeg R) hagree hhi⟩
  · intro r R N hr m m' hagree hhi
    have hdeg_agree : ∀ i : Fin r,
        emDeg R m' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ = emDeg r m i := by
      intro i; simp only [emDeg, hagree i]
    exact ⟨extBetti_eq_range hr (emDeg r m) (emDeg R m') hdeg_agree hhi,
           polyBetti_eq_range hr (emDeg r m) (emDeg R m') hdeg_agree hhi⟩
  · exact ⟨rfl, rfl, by simp [polyBetti, polyBettiStep, unitaryDeg], by simp [polyBetti, polyBettiStep, unitaryDeg], rfl, by simp [polyBetti, polyBettiStep, symplecticDeg], by simp [polyBetti, polyBettiStep, symplecticDeg]⟩
