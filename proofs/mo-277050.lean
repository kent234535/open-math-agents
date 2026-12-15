import OMAStatements.S_mo_277050

open OMA.S_mo_277050

/-! ### 1. Finite sums over `Fin m`, `Nat`, and boxes -/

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

private lemma sumFin_sub {m : Nat} (f g : Fin m → Int) :
    sumFin m (fun i => f i - g i) = sumFin m f - sumFin m g := by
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

private lemma sumFin_smul_right {m : Nat} (f : Fin m → Int) (c : Int) :
    sumFin m (fun i => f i * c) = sumFin m f * c := by
  induction m with
  | zero => simp only [sumFin, Int.zero_mul]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private lemma sumFin_const (m : Nat) (c : Int) :
    sumFin m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero => simp only [sumFin, Int.ofNat_zero, Int.zero_mul]
  | succ m ih =>
    simp only [sumFin, ih]
    have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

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
        simp only [hne, ↓reduceIte]
      rw [h0, Int.zero_add]
      simp only [↓reduceIte]
    · have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjm
      let j' : Fin m := ⟨j.val, hlt⟩
      have hj : j = j'.castSucc := Fin.ext rfl
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := by
        intro heq
        exact hjm (congrArg Fin.val heq).symm
      simp only [hne, ↓reduceIte, Int.add_zero]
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
        · have hi2 : i.castSucc = j := hiff.mpr hi
          rw [if_pos hi2, if_pos hi]
        · have hi2 : i.castSucc ≠ j := fun h => hi (hiff.mp h)
          rw [if_neg hi2, if_neg hi]
      rw [heq, ih j']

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

private lemma sumFinNat_congr {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    sumFinNat m f = sumFinNat m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private lemma sumFinNat_zero (m : Nat) : sumFinNat m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumFinNat, ih]

private lemma sumFinNat_add {m : Nat} (f g : Fin m → Nat) :
    sumFinNat m (fun i => f i + g i) = sumFinNat m f + sumFinNat m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma sumFinNat_ite_eq {m : Nat} (j : Fin m) (v : Nat) :
    sumFinNat m (fun i => if i = j then v else 0) = v := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [sumFinNat]
    by_cases hjm : j.val = m
    · have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
      subst hj
      have h0 : sumFinNat m (fun i : Fin m => if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then v else 0) = 0 := by
        apply Eq.trans _ (sumFinNat_zero m)
        apply sumFinNat_congr
        intro i
        have hne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
          intro heq
          have hv : i.val = m := congrArg Fin.val heq
          exact Nat.ne_of_lt i.isLt hv
        simp only [hne, ↓reduceIte]
      rw [h0, Nat.zero_add]
      simp only [↓reduceIte]
    · have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjm
      let j' : Fin m := ⟨j.val, hlt⟩
      have hj : j = j'.castSucc := Fin.ext rfl
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := by
        intro heq
        exact hjm (congrArg Fin.val heq).symm
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have heq : sumFinNat m (fun i : Fin m => if i.castSucc = j then v else 0) =
          sumFinNat m (fun i : Fin m => if i = j' then v else 0) := by
        apply sumFinNat_congr
        intro i
        have hiff : i.castSucc = j ↔ i = j' := by
          rw [hj]
          constructor
          · intro h
            have hv : i.val = j'.val := congrArg (fun x : Fin (m + 1) => x.val) h
            exact Fin.ext hv
          · intro h; rw [h]
        by_cases hi : i = j'
        · have hi2 : i.castSucc = j := hiff.mpr hi
          rw [if_pos hi2, if_pos hi]
        · have hi2 : i.castSucc ≠ j := fun h => hi (hiff.mp h)
          rw [if_neg hi2, if_neg hi]
      rw [heq, ih j']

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

private lemma sumFin_natCast {m : Nat} (f : Fin m → Nat) :
    sumFin m (fun i => (f i : Int)) = (sumFinNat m f : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin, sumFinNat]
    rw [ih (fun i => f i.castSucc)]
    omega

private lemma sumNatRange_congr {k : Nat} {f g : Nat → Int} (h : ∀ a, a ≤ k → f a = g a) :
    sumNatRange k f = sumNatRange k g := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumNatRange]
    rw [ih (fun a ha => h a (Nat.le_succ_of_le ha)), h (k + 1) (Nat.le_refl (k + 1))]

private lemma sumNatRange_zero (k : Nat) : sumNatRange k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumNatRange, ih, Int.add_zero]

private lemma sumNatRange_add (k : Nat) (f g : Nat → Int) :
    sumNatRange k (fun a => f a + g a) = sumNatRange k f + sumNatRange k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumNatRange, ih]
    omega

private lemma sumNatRange_sub (k : Nat) (f g : Nat → Int) :
    sumNatRange k (fun a => f a - g a) = sumNatRange k f - sumNatRange k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumNatRange, ih]
    omega

private lemma sumNatRange_smul_left (k : Nat) (c : Int) (f : Nat → Int) :
    sumNatRange k (fun a => c * f a) = c * sumNatRange k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumNatRange, ih, Int.mul_add]

private lemma sumNatRange_rev (k : Nat) (f : Nat → Int) :
    sumNatRange k (fun a => f (k - a)) = sumNatRange k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have hsplit : ∀ (m : Nat) (g : Nat → Int),
        sumNatRange (m + 1) g = g 0 + sumNatRange m (fun a => g (a + 1)) := by
      intro m g
      induction m with
      | zero => rfl
      | succ m ihm =>
        change sumNatRange (m + 1) g + g (m + 1 + 1) =
          g 0 + (sumNatRange m (fun a => g (a + 1)) + g (m + 1 + 1))
        rw [ihm]
        omega
    rw [hsplit k (fun a => f (k + 1 - a))]
    have h0 : k + 1 - 0 = k + 1 := rfl
    rw [h0]
    have hshift : sumNatRange k (fun a => f (k + 1 - (a + 1))) = sumNatRange k (fun a => f (k - a)) := by
      apply sumNatRange_congr
      intro a _
      have : k + 1 - (a + 1) = k - a := Nat.succ_sub_succ k a
      rw [this]
    rw [hshift, ih f]
    simp only [sumNatRange]
    omega

private lemma sumNatRange_ite_eq (k b : Nat) (v : Int) :
    sumNatRange k (fun a => if a = b then v else 0) = if b ≤ k then v else 0 := by
  induction k with
  | zero =>
    simp only [sumNatRange]
    by_cases hb : b = 0
    · subst hb; simp only [Nat.le_refl, ↓reduceIte]
    · have h1 : ¬ (0 = b) := fun h => hb h.symm
      have h2 : ¬ (b ≤ 0) := by omega
      simp only [h1, h2, ↓reduceIte]
  | succ k ih =>
    simp only [sumNatRange, ih]
    by_cases hbk : b ≤ k
    · have hne : ¬ (k + 1 = b) := by omega
      have hle : b ≤ k + 1 := Nat.le_succ_of_le hbk
      simp only [hbk, hne, hle, ↓reduceIte, Int.add_zero]
    · by_cases hbe : b = k + 1
      · subst hbe
        have h1 : ¬ (k + 1 ≤ k) := by omega
        simp only [h1, Nat.le_refl, ↓reduceIte, Int.zero_add]
      · have h1 : ¬ (k + 1 = b) := fun h => hbe h.symm
        have h2 : ¬ (b ≤ k + 1) := by omega
        simp only [hbk, h1, h2, ↓reduceIte, Int.add_zero]

private lemma sumNatRange_shift_zero (k : Nat) (f : Nat → Int) :
    sumNatRange (k + 1) (fun a => if a = 0 then 0 else f (a - 1)) = sumNatRange k f := by
  induction k with
  | zero => simp only [sumNatRange, ↓reduceIte, Int.zero_add]; rfl
  | succ k ih =>
    change sumNatRange (k + 1) (fun a => if a = 0 then 0 else f (a - 1)) +
      (if k + 1 + 1 = 0 then 0 else f (k + 1 + 1 - 1)) = sumNatRange k f + f (k + 1)
    rw [ih]
    have hne : k + 1 + 1 ≠ 0 := Nat.succ_ne_zero (k + 1)
    rw [if_neg hne]
    rfl

private lemma sumBox_congr {k : Nat} {γ : Fin k → Nat} {f g : (Fin k → Nat) → Int}
    (h : ∀ α, (∀ i, α i ≤ γ i) → f α = g α) :
    sumBox k γ f = sumBox k γ g := by
  induction k with
  | zero =>
    simp only [sumBox]
    exact h Fin.elim0 (fun i => Fin.elim0 i)
  | succ k ih =>
    simp only [sumBox]
    apply sumNatRange_congr
    intro a ha
    apply ih
    intro β hβ
    apply h
    intro i
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte]
      exact hβ ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]
      have hilt := i.isLt
      have hi' : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.val = k by omega)
      rw [hi']
      exact ha

private lemma sumBox_zero (k : Nat) (γ : Fin k → Nat) :
    sumBox k γ (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumBox]
    apply Eq.trans _ (sumNatRange_zero (γ ⟨k, Nat.lt_succ_self k⟩))
    apply sumNatRange_congr
    intro _ _
    exact ih (fun i => γ i.castSucc)

private lemma sumBox_add (k : Nat) (γ : Fin k → Nat) (f g : (Fin k → Nat) → Int) :
    sumBox k γ (fun α => f α + g α) = sumBox k γ f + sumBox k γ g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumBox]
    rw [← sumNatRange_add]
    apply sumNatRange_congr
    intro a _
    exact ih (fun i => γ i.castSucc) _ _

private lemma sumBox_sub (k : Nat) (γ : Fin k → Nat) (f g : (Fin k → Nat) → Int) :
    sumBox k γ (fun α => f α - g α) = sumBox k γ f - sumBox k γ g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumBox]
    rw [← sumNatRange_sub]
    apply sumNatRange_congr
    intro a _
    exact ih (fun i => γ i.castSucc) _ _

private lemma sumBox_smul_left (k : Nat) (γ : Fin k → Nat) (c : Int) (f : (Fin k → Nat) → Int) :
    sumBox k γ (fun α => c * f α) = c * sumBox k γ f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumBox]
    rw [← sumNatRange_smul_left]
    apply sumNatRange_congr
    intro a _
    exact ih (fun i => γ i.castSucc) _

private lemma sumBox_sumFin (k m : Nat) (γ : Fin k → Nat) (f : Fin m → (Fin k → Nat) → Int) :
    sumBox k γ (fun α => sumFin m (fun r => f r α)) =
      sumFin m (fun r => sumBox k γ (fun α => f r α)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact sumBox_zero k γ
  | succ m ih =>
    simp only [sumFin]
    rw [sumBox_add, ih (fun r => f r.castSucc)]

private lemma sumBox_rev (k : Nat) (γ : Fin k → Nat) (f : (Fin k → Nat) → Int) :
    sumBox k γ (fun α => f (fun i => γ i - α i)) = sumBox k γ f := by
  induction k with
  | zero =>
    simp only [sumBox]
    have hfun : (fun i : Fin 0 => γ i - Fin.elim0 i) = Fin.elim0 := by
      funext i; exact Fin.elim0 i
    rw [hfun]
  | succ k ih =>
    simp only [sumBox]
    have hstep :
        sumNatRange (γ ⟨k, Nat.lt_succ_self k⟩)
          (fun a => sumBox k (fun i => γ i.castSucc) (fun β =>
            f (fun i => γ i - if h : i.val < k then β ⟨i.val, h⟩ else a))) =
        sumNatRange (γ ⟨k, Nat.lt_succ_self k⟩)
          (fun a => sumBox k (fun i => γ i.castSucc) (fun β =>
            f (fun i => if h : i.val < k then β ⟨i.val, h⟩ else γ ⟨k, Nat.lt_succ_self k⟩ - a))) := by
      apply sumNatRange_congr
      intro a _
      rw [← ih (fun i => γ i.castSucc) (fun β =>
        f (fun i => if h : i.val < k then β ⟨i.val, h⟩ else γ ⟨k, Nat.lt_succ_self k⟩ - a))]
      apply sumBox_congr
      intro β _
      congr 1
      funext i
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        rfl
      · simp only [hi, ↓reduceDIte]
        have hilt := i.isLt
        have hi' : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.val = k by omega)
        rw [hi']
    rw [hstep]
    exact sumNatRange_rev (γ ⟨k, Nat.lt_succ_self k⟩) (fun a =>
      sumBox k (fun i => γ i.castSucc) (fun β =>
        f (fun i => if h : i.val < k then β ⟨i.val, h⟩ else a)))

private lemma beqFinNat_true_iff (m : Nat) (α β : Fin m → Nat) :
    beqFinNat m α β = true ↔ ∀ i : Fin m, α i = β i := by
  induction m with
  | zero =>
    simp only [beqFinNat, true_iff]
    intro i; exact Fin.elim0 i
  | succ m ih =>
    simp only [beqFinNat, Bool.and_eq_true, beq_iff_eq]
    rw [ih]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i.val < m
      · exact h1 ⟨i.val, hi⟩
      · have hilt := i.isLt
        have hi' : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
        rw [hi']
        exact h2
    · intro h
      exact ⟨fun i => h i.castSucc, h ⟨m, Nat.lt_succ_self m⟩⟩

private lemma sumBox_ite_beq {k : Nat} (γ α : Fin k → Nat) (v : (Fin k → Nat) → Int) :
    sumBox k γ (fun β => if beqFinNat k β α then v β else 0) =
      if beqFinNat k (fun i => α i - γ i) (fun _ => 0) then v α else 0 := by
  induction k with
  | zero =>
    simp only [sumBox, beqFinNat, ↓reduceIte]
    have hfun : Fin.elim0 = α := by funext i; exact Fin.elim0 i
    rw [hfun]
  | succ k ih =>
    simp only [sumBox]
    have hinner : ∀ a, a ≤ γ ⟨k, Nat.lt_succ_self k⟩ →
        sumBox k (fun i => γ i.castSucc) (fun β =>
          if beqFinNat (k + 1) (fun i => if h : i.val < k then β ⟨i.val, h⟩ else a) α then
            v (fun i => if h : i.val < k then β ⟨i.val, h⟩ else a)
          else 0) =
        if a = α ⟨k, Nat.lt_succ_self k⟩ then
          if beqFinNat k (fun i => α i.castSucc - γ i.castSucc) (fun _ => 0) then v α else 0
        else 0 := by
      intro a _
      by_cases ha : a = α ⟨k, Nat.lt_succ_self k⟩
      · simp only [ha, ↓reduceIte]
        have hcongr :
            sumBox k (fun i => γ i.castSucc) (fun β =>
              if beqFinNat (k + 1) (fun i => if h : i.val < k then β ⟨i.val, h⟩ else α ⟨k, Nat.lt_succ_self k⟩) α then
                v (fun i => if h : i.val < k then β ⟨i.val, h⟩ else α ⟨k, Nat.lt_succ_self k⟩)
              else 0) =
            sumBox k (fun i => γ i.castSucc) (fun β =>
              if beqFinNat k β (fun i => α i.castSucc) then
                v (fun i => if h : i.val < k then β ⟨i.val, h⟩ else α ⟨k, Nat.lt_succ_self k⟩)
              else 0) := by
          apply sumBox_congr
          intro β _
          have hbeq :
              beqFinNat (k + 1) (fun i => if h : i.val < k then β ⟨i.val, h⟩ else α ⟨k, Nat.lt_succ_self k⟩) α =
              beqFinNat k β (fun i => α i.castSucc) := by
            simp only [beqFinNat]
            have h1 : (fun i : Fin k => if h : i.castSucc.val < k then β ⟨i.castSucc.val, h⟩ else α ⟨k, Nat.lt_succ_self k⟩) = β := by
              funext i
              simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
            have h2 : ¬ (k < k) := Nat.lt_irrefl k
            simp only [h1, h2, ↓reduceDIte, beq_self_eq_true, Bool.and_true]
          rw [hbeq]
        rw [hcongr, ih (fun i => γ i.castSucc) (fun i => α i.castSucc)
          (fun β => v (fun i => if h : i.val < k then β ⟨i.val, h⟩ else α ⟨k, Nat.lt_succ_self k⟩))]
        have hfun : (fun i : Fin (k + 1) => if h : i.val < k then α (⟨i.val, h⟩ : Fin k).castSucc else α ⟨k, Nat.lt_succ_self k⟩) = α := by
          funext i
          by_cases hi : i.val < k
          · simp only [hi, ↓reduceDIte]; rfl
          · simp only [hi, ↓reduceDIte]
            have hilt := i.isLt
            have hi' : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.val = k by omega)
            rw [hi']
        rw [hfun]
      · simp only [ha, ↓reduceIte]
        apply Eq.trans _ (sumBox_zero k (fun i => γ i.castSucc))
        apply sumBox_congr
        intro β _
        have hfalse : beqFinNat (k + 1) (fun i => if h : i.val < k then β ⟨i.val, h⟩ else a) α = false := by
          simp only [beqFinNat]
          have h2 : ¬ (k < k) := Nat.lt_irrefl k
          simp only [h2, ↓reduceDIte]
          have hne : (a == α ⟨k, Nat.lt_succ_self k⟩) = false := beq_false_of_ne ha
          rw [hne, Bool.and_false]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [sumNatRange_congr hinner, sumNatRange_ite_eq]
    simp only [beqFinNat]
    by_cases hle : α ⟨k, Nat.lt_succ_self k⟩ ≤ γ ⟨k, Nat.lt_succ_self k⟩
    · have hsub : (α ⟨k, Nat.lt_succ_self k⟩ - γ ⟨k, Nat.lt_succ_self k⟩ == 0) = true := by
        rw [beq_iff_eq]; omega
      simp only [hle, hsub, Bool.and_true, ↓reduceIte]
    · have hsub : (α ⟨k, Nat.lt_succ_self k⟩ - γ ⟨k, Nat.lt_succ_self k⟩ == 0) = false := by
        rw [beq_eq_false_iff_ne]; omega
      simp only [hle, hsub, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! ### 2. Polynomial algebra & differential calculus -/

private lemma polyMul_comm {n : Nat} (P Q : Poly n) :
    polyMul P Q = polyMul Q P := by
  funext γ
  simp only [polyMul]
  rw [← sumBox_rev (n + 1) γ (fun α => Q α * P (fun i => γ i - α i))]
  apply sumBox_congr
  intro α hα
  rw [Int.mul_comm]
  congr 2
  funext i
  dsimp only
  have hi := hα i
  omega

private lemma polyMul_add_left {n : Nat} (P Q R : Poly n) :
    polyMul (polyAdd P Q) R = polyAdd (polyMul P R) (polyMul Q R) := by
  funext γ
  simp only [polyMul, polyAdd]
  rw [← sumBox_add]
  apply sumBox_congr
  intro α _
  exact Int.add_mul (P α) (Q α) (R (fun i => γ i - α i))

private lemma polyMul_sub_right {n : Nat} (P Q R : Poly n) :
    polyMul P (polySub Q R) = polySub (polyMul P Q) (polyMul P R) := by
  funext γ
  simp only [polyMul, polySub]
  rw [← sumBox_sub]
  apply sumBox_congr
  intro α _
  exact Int.mul_sub (P α) (Q (fun i => γ i - α i)) (R (fun i => γ i - α i))

private lemma polyMul_smul_left {n : Nat} (c : Int) (P Q : Poly n) :
    polyMul (polySmul c P) Q = polySmul c (polyMul P Q) := by
  funext γ
  simp only [polyMul, polySmul]
  rw [← sumBox_smul_left]
  apply sumBox_congr
  intro α _
  exact Int.mul_assoc c (P α) (Q (fun i => γ i - α i))

private lemma polyMul_smul_right {n : Nat} (c : Int) (P Q : Poly n) :
    polyMul P (polySmul c Q) = polySmul c (polyMul P Q) := by
  rw [polyMul_comm, polyMul_smul_left, polyMul_comm Q P]

private lemma polyMul_sumFin_right {n m : Nat} (P : Poly n) (f : Fin m → Poly n) (γ : MultiIdx n) :
    polyMul P (fun α => sumFin m (fun r => f r α)) γ =
      sumFin m (fun r => polyMul P (f r) γ) := by
  simp only [polyMul]
  rw [← sumBox_sumFin]
  apply sumBox_congr
  intro α _
  exact (sumFin_smul_left (P α) (fun r => f r (fun i => γ i - α i))).symm

private lemma polyMul_sumFin_left {n m : Nat} (f : Fin m → Poly n) (Q : Poly n) (γ : MultiIdx n) :
    polyMul (fun α => sumFin m (fun r => f r α)) Q γ =
      sumFin m (fun r => polyMul (f r) Q γ) := by
  rw [polyMul_comm]
  have h1 := polyMul_sumFin_right Q f γ
  rw [h1]
  apply sumFin_congr
  intro r
  rw [polyMul_comm]

private lemma polyMul_polyMono_left {n : Nat} (α : MultiIdx n) (Q : Poly n) (γ : MultiIdx n) :
    polyMul (polyMono α) Q γ =
      if beqFinNat (n + 1) (fun i => α i - γ i) (fun _ => 0) then
        Q (fun i => γ i - α i)
      else 0 := by
  simp only [polyMul, polyMono]
  have h1 : sumBox (n + 1) γ (fun β => (if beqFinNat (n + 1) β α then 1 else 0) * Q (fun i => γ i - β i)) =
      sumBox (n + 1) γ (fun β => if beqFinNat (n + 1) β α then Q (fun i => γ i - β i) else 0) := by
    apply sumBox_congr
    intro β _
    by_cases h : beqFinNat (n + 1) β α = true
    · rw [if_pos h, if_pos h, Int.one_mul]
    · rw [if_neg h, if_neg h, Int.zero_mul]
  rw [h1]
  exact sumBox_ite_beq γ α (fun β => Q (fun i => γ i - β i))

private lemma polyMul_one_left {n : Nat} (Q : Poly n) :
    polyMul polyOne Q = Q := by
  funext γ
  have hone : (polyOne (n := n)) = polyMono zeroIdx := rfl
  rw [hone, polyMul_polyMono_left]
  have hzero : beqFinNat (n + 1) (fun i => zeroIdx i - γ i) (fun _ => 0) = true := by
    rw [beqFinNat_true_iff]
    intro i; simp only [zeroIdx, Nat.zero_sub]
  rw [if_pos hzero]
  congr 1

private lemma mulVar_polyOne_eq {n : Nat} (j : Fin (n + 1)) :
    mulVar j (polyOne (n := n)) = polyMono (singleIdx j 1) := by
  funext α
  simp only [mulVar, polyOne, polyMono]
  by_cases h0 : α j = 0
  · rw [if_pos h0]
    have hne : beqFinNat (n + 1) α (singleIdx j 1) = false := by
      cases hb : beqFinNat (n + 1) α (singleIdx j 1) with
      | false => rfl
      | true =>
        have hall := (beqFinNat_true_iff (n + 1) α (singleIdx j 1)).mp hb j
        simp only [singleIdx, ↓reduceIte] at hall
        omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  · rw [if_neg h0]
    have hiff : beqFinNat (n + 1) (decIdx j α) zeroIdx = true ↔
        beqFinNat (n + 1) α (singleIdx j 1) = true := by
      rw [beqFinNat_true_iff, beqFinNat_true_iff]
      constructor
      · intro h i
        have hi := h i
        simp only [decIdx, zeroIdx, singleIdx] at hi ⊢
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at hi ⊢; omega
        · simp only [hij, ↓reduceIte] at hi ⊢; exact hi
      · intro h i
        have hi := h i
        simp only [decIdx, zeroIdx, singleIdx] at hi ⊢
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at hi ⊢; omega
        · simp only [hij, ↓reduceIte] at hi ⊢; exact hi
    by_cases h1 : beqFinNat (n + 1) (decIdx j α) zeroIdx = true
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]

private lemma polyMul_mulVar_polyOne_left {n : Nat} (j : Fin (n + 1)) (Q : Poly n) :
    polyMul (mulVar j polyOne) Q = mulVar j Q := by
  funext γ
  rw [mulVar_polyOne_eq, polyMul_polyMono_left]
  simp only [mulVar]
  by_cases h0 : γ j = 0
  · rw [if_pos h0]
    have hfalse : beqFinNat (n + 1) (fun i => singleIdx j 1 i - γ i) (fun _ => 0) = false := by
      cases hb : beqFinNat (n + 1) (fun i => singleIdx j 1 i - γ i) (fun _ => 0) with
      | false => rfl
      | true =>
        have hj := (beqFinNat_true_iff (n + 1) _ _).mp hb j
        simp only [singleIdx, ↓reduceIte, h0] at hj
        omega
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  · rw [if_neg h0]
    have htrue : beqFinNat (n + 1) (fun i => singleIdx j 1 i - γ i) (fun _ => 0) = true := by
      rw [beqFinNat_true_iff]
      intro i
      simp only [singleIdx]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; omega
      · simp only [hij, ↓reduceIte, Nat.zero_sub]
    rw [if_pos htrue]
    congr 1
    funext i
    simp only [decIdx, singleIdx]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
    · simp only [hij, ↓reduceIte, Nat.sub_zero]

private lemma polyMul_mulVar_polyOne_right {n : Nat} (P : Poly n) (j : Fin (n + 1)) :
    polyMul P (mulVar j polyOne) = mulVar j P := by
  rw [polyMul_comm, polyMul_mulVar_polyOne_left]

private lemma sumBox_mulVar_shift {k : Nat} (j : Fin k) (γ : Fin k → Nat) (f : (Fin k → Nat) → Int) :
    sumBox k γ (fun α => if α j = 0 then 0 else f (fun i => if i = j then α i - 1 else α i)) =
      if γ j = 0 then 0
      else sumBox k (fun i => if i = j then γ i - 1 else γ i) f := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [sumBox]
    by_cases hjk : j.val = k
    · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      subst hj
      cases hval : γ ⟨k, Nat.lt_succ_self k⟩ with
      | zero =>
        simp only [sumNatRange, ↓reduceIte]
        have h0 : ¬ (k < k) := Nat.lt_irrefl k
        apply Eq.trans _ (sumBox_zero k (fun i => γ i.castSucc))
        apply sumBox_congr
        intro β _
        simp only [h0, ↓reduceDIte, ↓reduceIte]
      | succ g =>
        have hne : g + 1 ≠ 0 := Nat.succ_ne_zero g
        simp only [hne, ↓reduceIte]
        have hcast : (fun i : Fin k => if i.castSucc = ⟨k, Nat.lt_succ_self k⟩ then γ i.castSucc - 1 else γ i.castSucc) =
            (fun i : Fin k => γ i.castSucc) := by
          funext i
          have hne' : i.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro h; exact Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp only [hne', ↓reduceIte]
        have hsub : g + 1 - 1 = g := rfl
        rw [hcast, hsub]
        have hinner : ∀ a, a ≤ g + 1 →
            sumBox k (fun i => γ i.castSucc) (fun β =>
              if (if h : k < k then β ⟨k, h⟩ else a) = 0 then 0
              else f (fun i => if i = ⟨k, Nat.lt_succ_self k⟩ then
                (if h : i.val < k then β ⟨i.val, h⟩ else a) - 1
                else if h : i.val < k then β ⟨i.val, h⟩ else a)) =
            if a = 0 then 0
            else sumBox k (fun i => γ i.castSucc) (fun β =>
              f (fun i => if h : i.val < k then β ⟨i.val, h⟩ else a - 1)) := by
          intro a _
          have h0 : ¬ (k < k) := Nat.lt_irrefl k
          by_cases ha : a = 0
          · simp only [h0, ↓reduceDIte, ha, ↓reduceIte]
            exact sumBox_zero k (fun i => γ i.castSucc)
          · simp only [h0, ↓reduceDIte, ha, ↓reduceIte]
            apply sumBox_congr
            intro β _
            congr 1
            funext i
            by_cases hi : i.val < k
            · have hne' : i ≠ ⟨k, Nat.lt_succ_self k⟩ := by
                intro h; exact Nat.ne_of_lt hi (congrArg Fin.val h)
              simp only [hne', hi, ↓reduceIte, ↓reduceDIte]
            · have hilt := i.isLt
              have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by omega)
              simp only [heq, h0, ↓reduceIte, ↓reduceDIte]
        rw [sumNatRange_congr hinner]
        exact sumNatRange_shift_zero g (fun a =>
          sumBox k (fun i => γ i.castSucc) (fun β =>
            f (fun i => if h : i.val < k then β ⟨i.val, h⟩ else a)))
    · have hlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjk
      let j' : Fin k := ⟨j.val, hlt⟩
      have hj : j = j'.castSucc := Fin.ext rfl
      have hne_top : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro h; exact hjk (congrArg Fin.val h).symm
      have htop : (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j then γ ⟨k, Nat.lt_succ_self k⟩ - 1 else γ ⟨k, Nat.lt_succ_self k⟩) =
          γ ⟨k, Nat.lt_succ_self k⟩ := by
        rw [if_neg hne_top]
      have hinner : ∀ a, a ≤ γ ⟨k, Nat.lt_succ_self k⟩ →
          sumBox k (fun i => γ i.castSucc) (fun β =>
            if (if h : j.val < k then β ⟨j.val, h⟩ else a) = 0 then 0
            else f (fun i => if i = j then (if h : i.val < k then β ⟨i.val, h⟩ else a) - 1
              else if h : i.val < k then β ⟨i.val, h⟩ else a)) =
          if γ j = 0 then 0
          else sumBox k (fun i => if i = j' then γ i.castSucc - 1 else γ i.castSucc) (fun β =>
            f (fun i => if h : i.val < k then β ⟨i.val, h⟩ else a)) := by
        intro a _
        have hstep := ih j' (fun i => γ i.castSucc) (fun β =>
          f (fun i => if h : i.val < k then β ⟨i.val, h⟩ else a))
        have hgam : γ j'.castSucc = γ j := by rw [hj]
        rw [hgam] at hstep
        rw [← hstep]
        apply sumBox_congr
        intro β _
        simp only [hlt, ↓reduceDIte]
        change (if β j' = 0 then 0
          else f (fun i => if i = j then (if h : i.val < k then β ⟨i.val, h⟩ else a) - 1
            else if h : i.val < k then β ⟨i.val, h⟩ else a)) =
          (if β j' = 0 then 0
          else f (fun i => if h : i.val < k then (if (⟨i.val, h⟩ : Fin k) = j' then β ⟨i.val, h⟩ - 1 else β ⟨i.val, h⟩) else a))
        by_cases hβ : β j' = 0
        · rw [if_pos hβ, if_pos hβ]
        · rw [if_neg hβ, if_neg hβ]
          congr 1
          funext i
          by_cases hi : i.val < k
          · simp only [hi, ↓reduceDIte]
            by_cases hij : i = j
            · have hv : i.val = j'.val := congrArg (fun x : Fin (k + 1) => x.val) hij
              have hij' : (⟨i.val, hi⟩ : Fin k) = j' := Fin.ext hv
              rw [if_pos hij, if_pos hij']
            · have hij' : (⟨i.val, hi⟩ : Fin k) ≠ j' := by
                intro h
                have hv : i.val = j.val := congrArg (fun x : Fin k => x.val) h
                exact hij (Fin.ext hv)
              rw [if_neg hij, if_neg hij']
          · have hij : i ≠ j := by intro h; rw [h] at hi; exact hi hlt
            simp only [hi, ↓reduceDIte]
            rw [if_neg hij]
      rw [sumNatRange_congr hinner]
      by_cases hg : γ j = 0
      · simp only [hg, ↓reduceIte]
        exact sumNatRange_zero (γ ⟨k, Nat.lt_succ_self k⟩)
      · simp only [hg, ↓reduceIte, htop]
        apply sumNatRange_congr
        intro a _
        congr 1
        funext i
        by_cases hij' : i = j'
        · have hij : i.castSucc = j := by rw [hij', hj]
          rw [if_pos hij', if_pos hij]
        · have hij : i.castSucc ≠ j := by
            intro h
            have hv : i.val = j'.val := congrArg (fun x : Fin (k + 1) => x.val) h
            exact hij' (Fin.ext hv)
          rw [if_neg hij', if_neg hij]

private lemma polyMul_mulVar_left {n : Nat} (j : Fin (n + 1)) (P Q : Poly n) :
    polyMul (mulVar j P) Q = mulVar j (polyMul P Q) := by
  funext γ
  simp only [polyMul, mulVar]
  have h1 : sumBox (n + 1) γ (fun α => (if α j = 0 then 0 else P (decIdx j α)) * Q (fun i => γ i - α i)) =
      sumBox (n + 1) γ (fun α => if α j = 0 then 0 else
        P (fun i => if i = j then α i - 1 else α i) *
        Q (fun i => (if i = j then γ i - 1 else γ i) - (if i = j then α i - 1 else α i))) := by
    apply sumBox_congr
    intro α _
    by_cases h0 : α j = 0
    · rw [if_pos h0, if_pos h0, Int.zero_mul]
    · rw [if_neg h0, if_neg h0]
      congr 2
      funext i
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; omega
      · simp only [hij, ↓reduceIte]
  rw [h1]
  have h2 := sumBox_mulVar_shift j γ (fun α => P α * Q (fun i => (if i = j then γ i - 1 else γ i) - α i))
  rw [h2]
  by_cases hg : γ j = 0
  · rw [if_pos hg, if_pos hg]
  · rw [if_neg hg, if_neg hg]
    rfl

private lemma polyMul_mulVar_right {n : Nat} (j : Fin (n + 1)) (P Q : Poly n) :
    polyMul P (mulVar j Q) = mulVar j (polyMul P Q) := by
  rw [polyMul_comm, polyMul_mulVar_left, polyMul_comm Q P]

private lemma pderiv_mulVar {n : Nat} (r j : Fin (n + 1)) (P : Poly n) :
    pderiv r (mulVar j P) =
      if r = j then polyAdd P (mulVar j (pderiv r P)) else mulVar j (pderiv r P) := by
  funext α
  by_cases hrj : r = j
  · subst hrj
    rw [if_pos rfl]
    simp only [pderiv, mulVar, polyAdd]
    have hne : incIdx r α r ≠ 0 := by
      simp only [incIdx, ↓reduceIte]
      exact Nat.succ_ne_zero (α r)
    rw [if_neg hne]
    have hdec : decIdx r (incIdx r α) = α := by
      funext i
      simp only [decIdx, incIdx]
      by_cases hir : i = r
      · subst hir; simp only [↓reduceIte]; omega
      · simp only [hir, ↓reduceIte]
    rw [hdec]
    by_cases h0 : α r = 0
    · rw [if_pos h0, Int.add_zero]
      have h1 : ((α r + 1 : Nat) : Int) = 1 := by omega
      rw [h1, Int.one_mul]
    · rw [if_neg h0]
      have hinc : incIdx r (decIdx r α) = α := by
        funext i
        simp only [incIdx, decIdx]
        by_cases hir : i = r
        · subst hir; simp only [↓reduceIte]; omega
        · simp only [hir, ↓reduceIte]
      rw [hinc]
      have hdec_val : decIdx r α r = α r - 1 := by simp only [decIdx, ↓reduceIte]
      rw [hdec_val]
      have hcoe : ((α r + 1 : Nat) : Int) = 1 + ((α r - 1 + 1 : Nat) : Int) := by omega
      rw [hcoe, Int.add_mul, Int.one_mul]
  · rw [if_neg hrj]
    simp only [pderiv, mulVar]
    have hne : j ≠ r := fun h => hrj h.symm
    have hinc_j : incIdx r α j = α j := by simp only [incIdx, hne, ↓reduceIte]
    rw [hinc_j]
    by_cases h0 : α j = 0
    · rw [if_pos h0, if_pos h0, Int.mul_zero]
    · rw [if_neg h0, if_neg h0]
      have hdec_r : decIdx j α r = α r := by simp only [decIdx, hrj, ↓reduceIte]
      rw [hdec_r]
      have hswap : decIdx j (incIdx r α) = incIdx r (decIdx j α) := by
        funext i
        simp only [decIdx, incIdx]
        by_cases hij : i = j
        · subst hij; simp only [hne, ↓reduceIte]
        · by_cases hir : i = r
          · subst hir; simp only [hrj, ↓reduceIte]
          · simp only [hij, hir, ↓reduceIte]
      rw [hswap]

private lemma pderiv_comm {n : Nat} (i j : Fin (n + 1)) (P : Poly n) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  funext α
  simp only [pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := fun h => hij h.symm
    have h1 : incIdx i α j = α j := by simp only [incIdx, hji, ↓reduceIte]
    have h2 : incIdx j α i = α i := by simp only [incIdx, hij, ↓reduceIte]
    rw [h1, h2]
    have hswap : incIdx j (incIdx i α) = incIdx i (incIdx j α) := by
      funext k
      simp only [incIdx]
      by_cases hki : k = i
      · subst hki; simp only [hij, ↓reduceIte]
      · by_cases hkj : k = j
        · subst hkj; simp only [hji, ↓reduceIte]
        · simp only [hki, hkj, ↓reduceIte]
    rw [hswap, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm ((α i + 1 : Nat) : Int)]

private lemma pderiv_neg {n : Nat} (j : Fin (n + 1)) (P : Poly n) :
    pderiv j (polyNeg P) = polyNeg (pderiv j P) := by
  funext α
  simp only [pderiv, polyNeg, Int.mul_neg]

private lemma pderiv_zero {n : Nat} (j : Fin (n + 1)) :
    pderiv j (polyZero (n := n)) = polyZero := by
  funext α
  simp only [pderiv, polyZero, Int.mul_zero]

private lemma pderiv_sub {n : Nat} (j : Fin (n + 1)) (P Q : Poly n) :
    pderiv j (polySub P Q) = polySub (pderiv j P) (pderiv j Q) := by
  funext α
  simp only [pderiv, polySub, Int.mul_sub]

private lemma pderiv_mulVar_polyOne {n : Nat} (j : Fin (n + 1)) :
    pderiv j (mulVar j (polyOne (n := n))) = polyOne := by
  rw [pderiv_mulVar, if_pos rfl]
  funext α
  simp only [polyAdd, mulVar, pderiv, polyOne]
  by_cases h0 : α j = 0
  · rw [if_pos h0, Int.add_zero]
  · rw [if_neg h0]
    have hfalse : beqFinNat (n + 1) (incIdx j (decIdx j α)) zeroIdx = false := by
      cases hb : beqFinNat (n + 1) (incIdx j (decIdx j α)) zeroIdx with
      | false => rfl
      | true =>
        have hj := (beqFinNat_true_iff (n + 1) _ _).mp hb j
        simp only [incIdx, decIdx, ↓reduceIte, zeroIdx] at hj
        omega
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero]

/-! ### 3. Euler's theorem, exterior calculus (`d^2 = 0`, Cartan's magic formula), and Griffiths–Dwork -/

private lemma eulerOp_of_isHomog {n m : Nat} {P : Poly n} (hP : isHomog m P) :
    eulerOp P = polySmul (m : Int) P := by
  funext α
  simp only [eulerOp, polySmul]
  have hterm : ∀ j : Fin (n + 1), mulVar j (pderiv j P) α = (α j : Int) * P α := by
    intro j
    simp only [mulVar, pderiv]
    by_cases h0 : α j = 0
    · rw [if_pos h0, h0, Int.ofNat_zero, Int.zero_mul]
    · rw [if_neg h0]
      have hfix : incIdx j (decIdx j α) = α := by
        funext i
        simp only [incIdx, decIdx]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; omega
        · simp only [hij, ↓reduceIte]
      have hdec : decIdx j α j = α j - 1 := by simp only [decIdx, ↓reduceIte]
      rw [hfix, hdec]
      have hcoe : ((α j - 1 + 1 : Nat) : Int) = (α j : Int) := by omega
      rw [hcoe]
  rw [sumFin_congr hterm, sumFin_smul_right, sumFin_natCast]
  by_cases hPa : P α = 0
  · simp only [hPa, Int.mul_zero]
  · have hdeg : mdeg α = m := hP α hPa
    simp only [mdeg] at hdeg
    rw [hdeg]

private lemma extDerivN_extDerivNM1 {n : Nat} {B : NM1Form n} (hB : isSkewNM1 B) :
    extDerivN (extDerivNM1 B) = polyZero := by
  funext α
  simp only [extDerivN, polyZero]
  have h1 : ∀ m : Fin (n + 1),
      pderiv m (extDerivNM1 B m) α =
      sumFin (n + 1) (fun r => pderiv m (pderiv r (B r m)) α) := by
    intro m
    simp only [pderiv, extDerivNM1]
    rw [← sumFin_smul_left]
  rw [sumFin_congr h1]
  have hneg :
      sumFin (n + 1) (fun m => sumFin (n + 1) (fun r => pderiv m (pderiv r (B r m)) α)) =
      -sumFin (n + 1) (fun m => sumFin (n + 1) (fun r => pderiv m (pderiv r (B r m)) α)) := by
    have hstep : ∀ r : Fin (n + 1),
        sumFin (n + 1) (fun m => pderiv m (pderiv r (B r m)) α) =
        -sumFin (n + 1) (fun m => pderiv r (pderiv m (B m r)) α) := by
      intro r
      rw [← sumFin_neg]
      apply sumFin_congr
      intro m
      rw [pderiv_comm, hB.2 m r, pderiv_neg, pderiv_neg]
      rfl
    exact Eq.trans (sumFin_swap _) (Eq.trans (sumFin_congr hstep) (sumFin_neg _))
  omega

private lemma extDerivNM1_iotaEuler {n : Nat} (A : NForm n) (m : Fin (n + 1)) :
    extDerivNM1 (iotaEuler A) m =
      polySub (polyAdd (eulerOp (A m)) (polySmul (n : Int) (A m)))
        (mulVar m (extDerivN A)) := by
  funext α
  simp only [extDerivNM1, iotaEuler, polySub, polyAdd, eulerOp, polySmul]
  have h1 : ∀ r : Fin (n + 1),
      pderiv r (polySub (mulVar r (A m)) (mulVar m (A r))) α =
      (A m α + mulVar r (pderiv r (A m)) α) -
      ((if r = m then A r α else 0) + mulVar m (pderiv r (A r)) α) := by
    intro r
    rw [pderiv_sub, polySub, pderiv_mulVar, pderiv_mulVar, if_pos rfl]
    simp only [polyAdd]
    by_cases hrm : r = m
    · subst hrm; rw [if_pos rfl, if_pos rfl]; rfl
    · rw [if_neg hrm, if_neg hrm, Int.zero_add]
  rw [sumFin_congr h1, sumFin_sub, sumFin_add, sumFin_add, sumFin_const]
  have hite : sumFin (n + 1) (fun r => if r = m then A r α else 0) = A m α := by
    have hcongr : sumFin (n + 1) (fun r => if r = m then A r α else 0) =
        sumFin (n + 1) (fun r => if r = m then A m α else 0) := by
      apply sumFin_congr
      intro r
      by_cases hrm : r = m
      · subst hrm; rw [if_pos rfl]
      · rw [if_neg hrm, if_neg hrm]
    rw [hcongr, sumFin_ite_eq]
  have hmul : sumFin (n + 1) (fun r => mulVar m (pderiv r (A r)) α) =
      mulVar m (extDerivN A) α := by
    simp only [mulVar, extDerivN]
    by_cases h0 : α m = 0
    · simp only [h0, ↓reduceIte]; exact sumFin_zero (n + 1)
    · simp only [h0, ↓reduceIte]
  rw [hite, hmul]
  have hcoe : ((n + 1 : Nat) : Int) * A m α = (n : Int) * A m α + A m α := by
    have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]
  omega

private lemma griffiths_dwork {n d k : Nat} {F : Poly n} {A : NForm n}
    (hn : n ≤ (k - 1) * d) (hF : isHomog d F) (hA : ∀ m, isHomog ((k - 1) * d - n) (A m)) :
    ratExtDerivNM1 F k (iotaEuler A) =
      scaleNForm
        (polySub (polySmul ((k - 1 : Nat) : Int) (jacComb F A))
          (polyMul F (extDerivN A)))
        eulerForm := by
  funext m α
  simp only [ratExtDerivNM1, scaleNForm, eulerForm]
  rw [polyMul_mulVar_polyOne_right]
  have hsub :
      sumFin (n + 1) (fun r =>
        polySub (polyMul F (pderiv r (iotaEuler A r m)))
          (polySmul ((k - 1 : Nat) : Int) (polyMul (pderiv r F) (iotaEuler A r m))) α) =
      sumFin (n + 1) (fun r => polyMul F (pderiv r (iotaEuler A r m)) α) -
      ((k - 1 : Nat) : Int) * sumFin (n + 1) (fun r => polyMul (pderiv r F) (iotaEuler A r m) α) := by
    simp only [polySub, polySmul]
    rw [sumFin_sub, sumFin_smul_left]
  rw [hsub]
  have hpart1 :
      sumFin (n + 1) (fun r => polyMul F (pderiv r (iotaEuler A r m)) α) =
      (((k - 1) * d : Nat) : Int) * polyMul F (A m) α - mulVar m (polyMul F (extDerivN A)) α := by
    rw [← polyMul_sumFin_right F (fun r => pderiv r (iotaEuler A r m)) α]
    have hder : (fun β => sumFin (n + 1) (fun r => pderiv r (iotaEuler A r m) β)) =
        extDerivNM1 (iotaEuler A) m := rfl
    rw [hder, extDerivNM1_iotaEuler, eulerOp_of_isHomog (hA m)]
    have hcomb : polyAdd (polySmul (((k - 1) * d - n : Nat) : Int) (A m)) (polySmul (n : Int) (A m)) =
        polySmul (((k - 1) * d : Nat) : Int) (A m) := by
      funext β
      simp only [polyAdd, polySmul]
      rw [← Int.add_mul]
      have hcoe : (((k - 1) * d - n : Nat) : Int) + (n : Int) = (((k - 1) * d : Nat) : Int) := by omega
      rw [hcoe]
    rw [hcomb, polyMul_sub_right, polyMul_smul_right, polyMul_mulVar_right]
    rfl
  have hpart2 :
      sumFin (n + 1) (fun r => polyMul (pderiv r F) (iotaEuler A r m) α) =
      (d : Int) * polyMul F (A m) α - mulVar m (jacComb F A) α := by
    have hterm : ∀ r : Fin (n + 1),
        polyMul (pderiv r F) (iotaEuler A r m) α =
        polyMul (mulVar r (pderiv r F)) (A m) α -
        mulVar m (polyMul (A r) (pderiv r F)) α := by
      intro r
      simp only [iotaEuler]
      rw [polyMul_sub_right, polyMul_mulVar_right, ← polyMul_mulVar_left,
          polyMul_mulVar_right, polyMul_comm (pderiv r F) (A r)]
      rfl
    rw [sumFin_congr hterm, sumFin_sub, ← polyMul_sumFin_left (fun r => mulVar r (pderiv r F)) (A m) α]
    have heul : (fun β => sumFin (n + 1) (fun r => mulVar r (pderiv r F) β)) = eulerOp F := rfl
    rw [heul, eulerOp_of_isHomog hF, polyMul_smul_left]
    have hmul : sumFin (n + 1) (fun r => mulVar m (polyMul (A r) (pderiv r F)) α) =
        mulVar m (jacComb F A) α := by
      simp only [mulVar, jacComb]
      by_cases h0 : α m = 0
      · simp only [h0, ↓reduceIte]; exact sumFin_zero (n + 1)
      · simp only [h0, ↓reduceIte]
    rw [hmul]
    rfl
  rw [hpart1, hpart2]
  have hcoe : (((k - 1) * d : Nat) : Int) = ((k - 1 : Nat) : Int) * (d : Int) :=
    Int.natCast_mul (k - 1) d
  rw [hcoe, Int.mul_sub, Int.mul_assoc]
  have hrhs : mulVar m (polySub (polySmul ((k - 1 : Nat) : Int) (jacComb F A)) (polyMul F (extDerivN A))) α =
      ((k - 1 : Nat) : Int) * mulVar m (jacComb F A) α - mulVar m (polyMul F (extDerivN A)) α := by
    simp only [mulVar, polySub, polySmul]
    by_cases h0 : α m = 0
    · rw [if_pos h0, if_pos h0, if_pos h0, Int.mul_zero, Int.sub_zero]
    · rw [if_neg h0, if_neg h0, if_neg h0]
  rw [hrhs]
  omega

/-! ### 4. Fermat hypersurface derivatives and Griffiths–Dwork step -/

private lemma pderiv_polyMono {n : Nat} (j : Fin (n + 1)) (α : MultiIdx n) :
    pderiv j (polyMono α) = polySmul (α j : Int) (polyMono (decIdx j α)) := by
  funext β
  simp only [pderiv, polyMono, polySmul]
  by_cases h0 : α j = 0
  · simp only [h0, Int.ofNat_zero, Int.zero_mul]
    have hfalse : beqFinNat (n + 1) (incIdx j β) α = false := by
      cases hb : beqFinNat (n + 1) (incIdx j β) α with
      | false => rfl
      | true =>
        have hj := (beqFinNat_true_iff (n + 1) _ _).mp hb j
        simp only [incIdx, ↓reduceIte, h0] at hj
        omega
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
  · have hiff : beqFinNat (n + 1) (incIdx j β) α = true ↔
        beqFinNat (n + 1) β (decIdx j α) = true := by
      rw [beqFinNat_true_iff, beqFinNat_true_iff]
      constructor
      · intro h i
        have hi := h i
        simp only [incIdx, decIdx] at hi ⊢
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at hi ⊢; omega
        · simp only [hij, ↓reduceIte] at hi ⊢; exact hi
      · intro h i
        have hi := h i
        simp only [incIdx, decIdx] at hi ⊢
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at hi ⊢; omega
        · simp only [hij, ↓reduceIte] at hi ⊢; exact hi
    by_cases h1 : beqFinNat (n + 1) (incIdx j β) α = true
    · have h2 := hiff.mp h1
      have hbj : β j + 1 = α j := by
        have hj := (beqFinNat_true_iff (n + 1) _ _).mp h1 j
        simp only [incIdx, ↓reduceIte] at hj
        exact hj
      rw [if_pos h1, if_pos h2, Int.mul_one, Int.mul_one, hbj]
    · have h2 : ¬ (beqFinNat (n + 1) β (decIdx j α) = true) := fun h => h1 (hiff.mpr h)
      rw [if_neg h1, if_neg h2, Int.mul_zero, Int.mul_zero]

private lemma pderiv_fermatPoly {n d : Nat} (r : Fin (n + 1)) :
    pderiv r (fermatPoly n d) = polySmul (d : Int) (polyMono (singleIdx r (d - 1))) := by
  funext β
  simp only [pderiv, fermatPoly]
  rw [← sumFin_smul_left]
  have hterm : ∀ j : Fin (n + 1),
      ((β r + 1 : Nat) : Int) * polyMono (singleIdx j d) (incIdx r β) =
      if j = r then polySmul (d : Int) (polyMono (singleIdx r (d - 1))) β else 0 := by
    intro j
    have hpd : ((β r + 1 : Nat) : Int) * polyMono (singleIdx j d) (incIdx r β) =
        pderiv r (polyMono (singleIdx j d)) β := rfl
    rw [hpd, pderiv_polyMono]
    by_cases hjr : j = r
    · subst hjr
      rw [if_pos rfl]
      simp only [singleIdx, polySmul, ↓reduceIte]
      have hdec : decIdx j (singleIdx j d) = singleIdx j (d - 1) := by
        funext i
        simp only [decIdx, singleIdx]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
        · simp only [hij, ↓reduceIte]
      rw [hdec]
    · have hrj : r ≠ j := fun h => hjr h.symm
      rw [if_neg hjr]
      simp only [polySmul, singleIdx, hrj, ↓reduceIte, Int.ofNat_zero, Int.zero_mul]
  rw [sumFin_congr hterm, sumFin_ite_eq]

private lemma isHomog_polyMono {n : Nat} (α : MultiIdx n) :
    isHomog (mdeg α) (polyMono α) := by
  intro β hβ
  simp only [polyMono] at hβ
  cases hb : beqFinNat (n + 1) β α with
  | false => simp only [hb, Bool.false_eq_true, ↓reduceIte] at hβ; exact absurd rfl hβ
  | true =>
    have heq : β = α := funext ((beqFinNat_true_iff (n + 1) β α).mp hb)
    rw [heq]

private lemma isHomog_fermatPoly {n d : Nat} :
    isHomog d (fermatPoly n d) := by
  intro α hα
  simp only [fermatPoly] at hα
  by_cases hex : ∃ j : Fin (n + 1), α = singleIdx j d
  · rcases hex with ⟨j, rfl⟩
    simp only [mdeg]
    exact sumFinNat_ite_eq j d
  · exfalso
    apply hα
    apply Eq.trans _ (sumFin_zero (n + 1))
    apply sumFin_congr
    intro j
    simp only [polyMono]
    have hfalse : beqFinNat (n + 1) α (singleIdx j d) = false := by
      cases hb : beqFinNat (n + 1) α (singleIdx j d) with
      | false => rfl
      | true =>
        exact absurd (funext ((beqFinNat_true_iff (n + 1) _ _).mp hb)) (fun h => hex ⟨j, h⟩)
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte]

private lemma mdeg_subAtIdx {n : Nat} (j : Fin (n + 1)) (s : Nat) (α : MultiIdx n) (hs : s ≤ α j) :
    mdeg (subAtIdx j s α) + s = mdeg α := by
  have hadd : ∀ i : Fin (n + 1), subAtIdx j s α i + (if i = j then s else 0) = α i := by
    intro i
    simp only [subAtIdx]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]; omega
    · rw [if_neg hij, if_neg hij, Nat.add_zero]
  have hsum : sumFinNat (n + 1) (subAtIdx j s α) + sumFinNat (n + 1) (fun i => if i = j then s else 0) =
      sumFinNat (n + 1) α := by
    rw [← sumFinNat_add]
    exact sumFinNat_congr hadd
  rw [sumFinNat_ite_eq j s] at hsum
  exact hsum

private lemma polyMul_polyMono_mono {n : Nat} (α β : MultiIdx n) :
    polyMul (polyMono α) (polyMono β) = polyMono (fun i => α i + β i) := by
  funext γ
  rw [polyMul_polyMono_left]
  simp only [polyMono]
  by_cases hle : beqFinNat (n + 1) (fun i => α i - γ i) (fun _ => 0) = true
  · rw [if_pos hle]
    have hle' := (beqFinNat_true_iff (n + 1) _ _).mp hle
    have hiff : beqFinNat (n + 1) (fun i => γ i - α i) β = true ↔
        beqFinNat (n + 1) γ (fun i => α i + β i) = true := by
      rw [beqFinNat_true_iff, beqFinNat_true_iff]
      constructor
      · intro h i; have hi := h i; have hl := hle' i; omega
      · intro h i; have hi := h i; omega
    by_cases h1 : beqFinNat (n + 1) (fun i => γ i - α i) β = true
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
  · rw [if_neg hle]
    have hfalse : beqFinNat (n + 1) γ (fun i => α i + β i) = false := by
      cases hb : beqFinNat (n + 1) γ (fun i => α i + β i) with
      | false => rfl
      | true =>
        exfalso; apply hle
        rw [beqFinNat_true_iff]
        intro i
        have hi := (beqFinNat_true_iff (n + 1) _ _).mp hb i
        omega
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte]

private lemma fermat_step_coboundary {n d k : Nat} {α : MultiIdx n} {j : Fin (n + 1)}
    (hd : d ≥ 1) (hdeg : mdeg α + (n + 1) = k * d) (haj : α j ≥ d - 1) :
    ratExtDerivNM1 (fermatPoly n d) k (iotaEuler (fermatStepForm d j α)) =
      scaleNForm
        (polySub
          (polySmul (((k - 1) * d : Nat) : Int) (polyMono α))
          (polyMul (fermatPoly n d)
            (polySmul ((α j - (d - 1) : Nat) : Int)
              (polyMono (subAtIdx j d α)))))
        eulerForm := by
  have hmd : mdeg α ≥ d - 1 := Nat.le_trans haj (sumFinNat_le_of_mem α j)
  have hkd : k * d ≥ d + n := by omega
  have hk1 : k ≥ 1 := by
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.zero_mul] at hkd; omega
    · omega
  have hnd : n ≤ (k - 1) * d := by
    have h1 : (k - 1) * d + d = k * d := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv => rhs; rw [hk_eq]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hA : ∀ m, isHomog ((k - 1) * d - n) (fermatStepForm d j α m) := by
    intro m β hβ
    simp only [fermatStepForm] at hβ
    by_cases hmj : m = j
    · subst hmj
      rw [if_pos rfl] at hβ
      have h1 := isHomog_polyMono (subAtIdx m (d - 1) α) β hβ
      have h2 := mdeg_subAtIdx m (d - 1) α haj
      have h3 : (k - 1) * d + d = k * d := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv => rhs; rw [hk_eq]
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [if_neg hmj] at hβ
      exact absurd rfl hβ
  rw [griffiths_dwork hnd isHomog_fermatPoly hA]
  congr 1
  have hjac : jacComb (fermatPoly n d) (fermatStepForm d j α) = polySmul (d : Int) (polyMono α) := by
    funext β
    simp only [jacComb]
    have hterm : ∀ r : Fin (n + 1),
        polyMul (fermatStepForm d j α r) (pderiv r (fermatPoly n d)) β =
        if r = j then polySmul (d : Int) (polyMono α) β else 0 := by
      intro r
      simp only [fermatStepForm]
      by_cases hrj : r = j
      · subst hrj
        rw [if_pos rfl, if_pos rfl, pderiv_fermatPoly r, polyMul_smul_right, polyMul_polyMono_mono]
        have heq : (fun i => subAtIdx r (d - 1) α i + singleIdx r (d - 1) i) = α := by
          funext i
          simp only [subAtIdx, singleIdx]
          by_cases hir : i = r
          · subst hir; rw [if_pos rfl, if_pos rfl]; omega
          · rw [if_neg hir, if_neg hir, Nat.add_zero]
        rw [heq]
      · rw [if_neg hrj, if_neg hrj]
        simp only [polyMul, polyZero]
        apply Eq.trans _ (sumBox_zero (n + 1) β)
        apply sumBox_congr
        intro _ _
        exact Int.zero_mul _
    rw [sumFin_congr hterm, sumFin_ite_eq]
  have hext : extDerivN (fermatStepForm d j α) =
      polySmul ((α j - (d - 1) : Nat) : Int) (polyMono (subAtIdx j d α)) := by
    funext β
    simp only [extDerivN]
    have hterm : ∀ m : Fin (n + 1),
        pderiv m (fermatStepForm d j α m) β =
        if m = j then polySmul ((α j - (d - 1) : Nat) : Int) (polyMono (subAtIdx j d α)) β else 0 := by
      intro m
      simp only [fermatStepForm]
      by_cases hmj : m = j
      · subst hmj
        rw [if_pos rfl, if_pos rfl, pderiv_polyMono]
        simp only [polySmul]
        have hval : subAtIdx m (d - 1) α m = α m - (d - 1) := by simp only [subAtIdx, ↓reduceIte]
        have hdec : decIdx m (subAtIdx m (d - 1) α) = subAtIdx m d α := by
          funext i
          simp only [decIdx, subAtIdx]
          by_cases him : i = m
          · subst him; simp only [↓reduceIte]; omega
          · simp only [him, ↓reduceIte]
        rw [hval, hdec]
      · rw [if_neg hmj, if_neg hmj, pderiv_zero]
        rfl
    rw [sumFin_congr hterm, sumFin_ite_eq]
  rw [hjac, hext]
  funext β
  simp only [polySub, polySmul]
  rw [← Int.mul_assoc, ← Int.natCast_mul]

/-! ### 5. Exactness, termination, and closed form of `fermatReduce` -/

private lemma pochhammer_pos (b d q : Nat) : pochhammer b d q > 0 := by
  induction q with
  | zero => simp only [pochhammer]; omega
  | succ q ih =>
    simp only [pochhammer]
    have h2 : ((b + q * d + 1 : Nat) : Int) > 0 := by omega
    exact Int.mul_pos ih h2

private lemma prodPochhammer_pos (m d : Nat) (α : Fin m → Nat) :
    prodPochhammer m d α > 0 := by
  induction m with
  | zero => simp only [prodPochhammer]; omega
  | succ m ih =>
    simp only [prodPochhammer]
    exact Int.mul_pos (ih (fun i => α i.castSucc)) (pochhammer_pos _ d _)

private lemma fallingFact_add (m q1 q2 : Nat) :
    fallingFact m (q1 + q2) = fallingFact m q1 * fallingFact (m - q1) q2 := by
  induction q2 with
  | zero => simp only [Nat.add_zero, fallingFact, Nat.mul_one]
  | succ q2 ih =>
    rw [← Nat.add_assoc, fallingFact, ih, fallingFact, Nat.mul_assoc]
    have hsub : m - (q1 + q2) = m - q1 - q2 := by omega
    rw [hsub]

private lemma fallingFact_pos {m q : Nat} (hq : q ≤ m) :
    fallingFact m q > 0 := by
  induction q with
  | zero => simp only [fallingFact]; omega
  | succ q ih =>
    simp only [fallingFact]
    have h1 := ih (Nat.le_of_succ_le hq)
    have h2 : m - q > 0 := by omega
    exact Nat.mul_pos h1 h2

private lemma pochhammer_mul_step (b d q : Nat) :
    ((b + q * d + 1 : Nat) : Int) * pochhammer b d q = pochhammer b d (q + 1) := by
  simp only [pochhammer, Int.mul_comm]

private lemma reduceOneCoord_exact {n : Nat} (d : Nat) (j : Fin (n + 1))
    (fuel : Nat) (num : Int) (den k : Nat) (α : MultiIdx n)
    (hn : n ≥ 1) (hd : d ≥ 2) (hdeg : mdeg α + (n + 1) = k * d)
    (hrem : α j % d = d - 1) (hfuel : fuel ≥ α j / d + 1) :
    (reduceOneCoord d j fuel num den k α).1 = (0, 1) := by
  induction fuel generalizing num den k α with
  | zero =>
    have h0 : 0 ≤ α j / d := Nat.zero_le _
    omega
  | succ fuel ih =>
    simp only [reduceOneCoord]
    have hmod : α j = (α j / d) * d + (d - 1) := by
      have hdm := Nat.div_add_mod (α j) d
      rw [hrem] at hdm
      have hmul : d * (α j / d) = (α j / d) * d := Nat.mul_comm d (α j / d)
      omega
    have haj_ge : α j ≥ d - 1 := by omega
    have hmd : mdeg α ≥ d - 1 := Nat.le_trans haj_ge (sumFinNat_le_of_mem α j)
    have hkd : k * d ≥ d + 1 := by omega
    have hk2 : ¬ (k < 2) := by
      intro hlt
      have : k ≤ 1 := by omega
      have : k * d ≤ 1 * d := Nat.mul_le_mul_right d this
      omega
    have hlt_a : ¬ (α j < d - 1) := by omega
    simp only [hk2, hlt_a, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : α j = d - 1
    · rw [if_pos heq]
    · rw [if_neg heq]
      have hq_pos : α j / d ≥ 1 := by
        by_cases hq0 : α j / d = 0
        · rw [hq0, Nat.zero_mul, Nat.zero_add] at hmod
          exact absurd hmod heq
        · have h0 : 0 ≤ α j / d := Nat.zero_le _
          omega
      have haj_ge_d : α j ≥ d := by
        have h1 : (α j / d) * d ≥ 1 * d := Nat.mul_le_mul_right d hq_pos
        omega
      have hdeg' : mdeg (subAtIdx j d α) + (n + 1) = (k - 1) * d := by
        have hs := mdeg_subAtIdx j d α haj_ge_d
        have hkm : (k - 1) * d + d = k * d := by
          have hk_eq : k = (k - 1) + 1 := by omega
          conv => rhs; rw [hk_eq]
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hsub_val : subAtIdx j d α j = α j - d := by simp only [subAtIdx, ↓reduceIte]
      have hdiv' : (α j - d) / d = α j / d - 1 := by
        have h1 : α j - d = (α j / d - 1) * d + (d - 1) := by
          have : (α j / d - 1) * d + d = (α j / d) * d := by
            have hq_eq : α j / d = (α j / d - 1) + 1 := by omega
            conv => rhs; rw [hq_eq]
            rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [h1, Nat.mul_comm, Nat.mul_add_div (by omega : 0 < d)]
        have : (d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
        omega
      have hrem' : subAtIdx j d α j % d = d - 1 := by
        rw [hsub_val]
        have h1 : α j - d = (α j / d - 1) * d + (d - 1) := by
          have : (α j / d - 1) * d + d = (α j / d) * d := by
            have hq_eq : α j / d = (α j / d - 1) + 1 := by omega
            conv => rhs; rw [hq_eq]
            rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [h1, Nat.mul_comm, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have hfuel' : fuel ≥ subAtIdx j d α j / d + 1 := by
        rw [hsub_val, hdiv']; omega
      exact ih _ _ (k - 1) (subAtIdx j d α) hdeg' hrem' hfuel'

private lemma reduceOneCoord_nonexact {n : Nat} (d : Nat) (j : Fin (n + 1))
    (fuel : Nat) (num : Int) (den k : Nat) (α : MultiIdx n)
    (hd : d ≥ 2) (hdeg : mdeg α + (n + 1) = k * d)
    (hrem : α j % d ≠ d - 1) (hfuel : fuel ≥ α j / d) :
    let res := reduceOneCoord d j fuel num den k α
    let q := α j / d
    let b := α j % d
    res.1.1 = num * pochhammer b d q ∧
    res.1.2 = den * (d ^ q * fallingFact (k - 1) q) ∧
    res.2.1 + q = k ∧
    res.2.1 ≥ 1 ∧
    mdeg res.2.2 + (n + 1) = res.2.1 * d ∧
    (∀ i, res.2.2 i = if i = j then b else α i) := by
  induction fuel generalizing num den k α with
  | zero =>
    have hq0 : α j / d = 0 := Nat.eq_zero_of_le_zero hfuel
    have hb : α j % d = α j := Nat.mod_eq_of_lt (by
      have hdm := Nat.div_add_mod (α j) d
      rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
      have hlt := Nat.mod_lt (α j) (by omega : 0 < d)
      omega)
    have hk1 : k ≥ 1 := by
      by_cases hk0 : k = 0
      · subst hk0; simp only [Nat.zero_mul] at hdeg; omega
      · omega
    dsimp only
    simp only [reduceOneCoord, hq0, pochhammer, Int.mul_one, Nat.pow_zero, fallingFact,
      Nat.mul_one, Nat.add_zero]
    refine ⟨trivial, trivial, trivial, hk1, hdeg, fun i => ?_⟩
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, hb]
    · rw [if_neg hij]
  | succ fuel ih =>
    dsimp only
    simp only [reduceOneCoord]
    by_cases hq0 : α j / d = 0
    · have hmod := Nat.div_add_mod (α j) d
      rw [hq0, Nat.mul_zero, Nat.zero_add] at hmod
      have hlt_d : α j < d := by
        rw [← hmod]; exact Nat.mod_lt (α j) (by omega)
      have hlt_dm1 : α j < d - 1 := by omega
      have hk1 : k ≥ 1 := by
        by_cases hk0 : k = 0
        · subst hk0; simp only [Nat.zero_mul] at hdeg; omega
        · omega
      simp only [hlt_dm1, decide_true, Bool.or_true, ↓reduceIte, hq0, pochhammer,
        Int.mul_one, Nat.pow_zero, fallingFact, Nat.mul_one, Nat.add_zero]
      refine ⟨trivial, trivial, trivial, hk1, hdeg, fun i => ?_⟩
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, hmod]
      · rw [if_neg hij]
    · have hq_pos : α j / d ≥ 1 := Nat.pos_of_ne_zero hq0
      have hdiv_mod := Nat.div_add_mod (α j) d
      have haj_ge_d : α j ≥ d := by
        have h1 : d * (α j / d) ≥ d * 1 := Nat.mul_le_mul_left d hq_pos
        omega
      have hmd : mdeg α ≥ d := Nat.le_trans haj_ge_d (sumFinNat_le_of_mem α j)
      have hkd : k * d ≥ d + 1 := by omega
      have hk2 : ¬ (k < 2) := by
        intro hlt
        have : k ≤ 1 := by omega
        have : k * d ≤ 1 * d := Nat.mul_le_mul_right d this
        omega
      have hlt_a : ¬ (α j < d - 1) := by omega
      have hne_a : α j ≠ d - 1 := by omega
      simp only [hk2, hlt_a, decide_false, Bool.or_self, Bool.false_eq_true, hne_a, ↓reduceIte]
      have hdeg' : mdeg (subAtIdx j d α) + (n + 1) = (k - 1) * d := by
        have hs := mdeg_subAtIdx j d α haj_ge_d
        have hkm : (k - 1) * d + d = k * d := by
          have hk_eq : k = (k - 1) + 1 := by omega
          conv => rhs; rw [hk_eq]
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hsub_val : subAtIdx j d α j = α j - d := by simp only [subAtIdx, ↓reduceIte]
      have hdiv' : (α j - d) / d = α j / d - 1 := by
        have h1 : α j - d = d * (α j / d - 1) + α j % d := by
          have : d * (α j / d - 1) + d = d * (α j / d) := by
            have hq_eq : α j / d = (α j / d - 1) + 1 := by omega
            conv => rhs; rw [hq_eq]
            rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [h1, Nat.mul_add_div (by omega : 0 < d)]
        have : α j % d / d = 0 := Nat.div_eq_of_lt (Nat.mod_lt (α j) (by omega))
        omega
      have hrem_eq : (α j - d) % d = α j % d := by
        have h1 : α j - d = d * (α j / d - 1) + α j % d := by
          have : d * (α j / d - 1) + d = d * (α j / d) := by
            have hq_eq : α j / d = (α j / d - 1) + 1 := by omega
            conv => rhs; rw [hq_eq]
            rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt (α j) (by omega))]
      have hrem' : subAtIdx j d α j % d ≠ d - 1 := by rw [hsub_val, hrem_eq]; exact hrem
      have hfuel' : fuel ≥ subAtIdx j d α j / d := by rw [hsub_val, hdiv']; omega
      have hrec := ih (num * ((α j - d + 1 : Nat) : Int)) (den * (d * (k - 1))) (k - 1)
        (subAtIdx j d α) hdeg' hrem' hfuel'
      dsimp only at hrec
      rw [hsub_val, hdiv', hrem_eq] at hrec
      rcases hrec with ⟨hnum, hden, hk_eq, hk_ge1, hdeg_out, hout⟩
      have hq_succ : α j / d = (α j / d - 1) + 1 := by omega
      refine ⟨?_, ?_, ?_, hk_ge1, hdeg_out, ?_⟩
      · rw [hnum, Int.mul_assoc]
        congr 1
        have hstep_val : α j - d + 1 = α j % d + (α j / d - 1) * d + 1 := by
          have : (α j / d - 1) * d + d = d * (α j / d) := by
            rw [Nat.mul_comm d (α j / d)]
            conv => rhs; rw [hq_succ]
            rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hstep_val]
        conv => rhs; rw [hq_succ]
        exact pochhammer_mul_step (α j % d) d (α j / d - 1)
      · rw [hden, Nat.mul_assoc]
        congr 1
        have hff : (k - 1) * fallingFact (k - 1 - 1) (α j / d - 1) =
            fallingFact (k - 1) (α j / d) := by
          have h1 := fallingFact_add (k - 1) 1 (α j / d - 1)
          have hsum : 1 + (α j / d - 1) = α j / d := by omega
          rw [hsum] at h1
          rw [h1]
          simp only [fallingFact, Nat.one_mul, Nat.sub_zero]
        have hpow : d * d ^ (α j / d - 1) = d ^ (α j / d) := by
          conv => rhs; rw [hq_succ]
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [← hff, ← hpow]
        rw [Nat.mul_assoc, ← Nat.mul_assoc (k - 1), Nat.mul_comm (k - 1) (d ^ (α j / d - 1)),
            Nat.mul_assoc (d ^ (α j / d - 1)), ← Nat.mul_assoc d]
      · omega
      · intro i
        rw [hout i]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hij, if_neg hij]; simp only [subAtIdx, hij, ↓reduceIte]

private lemma reduceUpTo_spec {n : Nat} (d : Nat) (m : Nat) (hm : m ≤ n + 1)
    (k : Nat) (α : MultiIdx n)
    (hn : n ≥ 1) (hd : d ≥ 2) (hdeg : mdeg α + (n + 1) = k * d) :
    let res := reduceUpTo d m hm 1 1 k α
    res.1.2 > 0 ∧
    (res.1.1 = 0 ↔ ∃ j : Fin m, α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ % d = d - 1) ∧
    ((∀ j : Fin m, α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ % d ≠ d - 1) →
      (∀ i : Fin (n + 1), res.2.2 i = if i.val < m then α i % d else α i) ∧
      res.2.1 + sumFinNat m (fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ / d) = k ∧
      res.2.1 ≥ 1 ∧
      mdeg res.2.2 + (n + 1) = res.2.1 * d ∧
      res.1.1 = prodPochhammer m d (fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) ∧
      res.1.2 = d ^ sumFinNat m (fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ / d) *
        fallingFact (k - 1) (sumFinNat m (fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ / d))) := by
  induction m with
  | zero =>
    have hk1 : k ≥ 1 := by
      by_cases hk0 : k = 0
      · subst hk0; simp only [Nat.zero_mul] at hdeg; omega
      · omega
    dsimp only
    simp only [reduceUpTo, sumFinNat, prodPochhammer, Nat.pow_zero, fallingFact,
      Nat.mul_one, Nat.add_zero]
    refine ⟨by omega, ⟨fun h => by omega, fun ⟨j, _⟩ => Fin.elim0 j⟩, fun _ => ?_⟩
    refine ⟨fun i => ?_, trivial, hk1, hdeg, trivial, trivial⟩
    have hnot : ¬ (i.val < 0) := Nat.not_lt_zero i.val
    rw [if_neg hnot]
  | succ m ih =>
    have hprev := ih (Nat.le_of_succ_le hm)
    dsimp only at hprev
    rcases hprev with ⟨hden_p, hzero_p, hnon_p⟩
    dsimp only
    simp only [reduceUpTo]
    let res0 := reduceUpTo d m (Nat.le_of_succ_le hm) 1 1 k α
    let jlast : Fin (n + 1) := ⟨m, hm⟩
    by_cases h0 : res0.1.1 = 0
    · change (if res0.1.1 = 0 then ((0, 1), res0.2.1, res0.2.2)
        else reduceOneCoord d jlast (res0.2.2 jlast) res0.1.1 res0.1.2 res0.2.1 res0.2.2).1.2 > 0 ∧ _
      rw [if_pos h0]
      have hex_p : ∃ j : Fin m, α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ % d = d - 1 :=
        hzero_p.mp h0
      rcases hex_p with ⟨j0, hj0⟩
      refine ⟨by dsimp only; omega, ⟨fun _ => ⟨j0.castSucc, hj0⟩, fun _ => rfl⟩, fun hall => ?_⟩
      exact absurd hj0 (hall j0.castSucc)
    · change (if res0.1.1 = 0 then ((0, 1), res0.2.1, res0.2.2)
        else reduceOneCoord d jlast (res0.2.2 jlast) res0.1.1 res0.1.2 res0.2.1 res0.2.2).1.2 > 0 ∧ _
      rw [if_neg h0]
      have hno_p : ∀ j : Fin m, α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ % d ≠ d - 1 := by
        intro j hj
        exact h0 (hzero_p.mpr ⟨j, hj⟩)
      rcases hnon_p hno_p with ⟨hout_p, hk_p, hk1_p, hdeg_p, hnum_p, hden_eq_p⟩
      have halast : res0.2.2 jlast = α jlast := by
        have := hout_p jlast
        have hnot : ¬ (m < m) := Nat.lt_irrefl m
        simp only [jlast, hnot, ↓reduceIte] at this
        exact this
      by_cases hlast : α jlast % d = d - 1
      · have hfuel : res0.2.2 jlast ≥ res0.2.2 jlast / d + 1 := by
          rw [halast]
          have hmod := Nat.div_add_mod (α jlast) d
          rw [hlast] at hmod
          have h2 : d * (α jlast / d) ≥ 2 * (α jlast / d) := Nat.mul_le_mul_right (α jlast / d) hd
          omega
        have hexact := reduceOneCoord_exact d jlast (res0.2.2 jlast) res0.1.1 res0.1.2
          res0.2.1 res0.2.2 hn hd hdeg_p (by rw [halast]; exact hlast) hfuel
        have h1 : (reduceOneCoord d jlast (res0.2.2 jlast) res0.1.1 res0.1.2 res0.2.1 res0.2.2).1.1 = 0 := by
          rw [hexact]
        have h2 : (reduceOneCoord d jlast (res0.2.2 jlast) res0.1.1 res0.1.2 res0.2.1 res0.2.2).1.2 = 1 := by
          rw [hexact]
        refine ⟨by rw [h2]; omega, ⟨fun _ => ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩, fun _ => h1⟩, fun hall => ?_⟩
        exact absurd hlast (hall ⟨m, Nat.lt_succ_self m⟩)
      · have hfuel : res0.2.2 jlast ≥ res0.2.2 jlast / d := Nat.div_le_self (res0.2.2 jlast) d
        have hstep := reduceOneCoord_nonexact d jlast (res0.2.2 jlast) res0.1.1 res0.1.2
          res0.2.1 res0.2.2 hd hdeg_p (by rw [halast]; exact hlast) hfuel
        dsimp only at hstep
        rcases hstep with ⟨hnum_s, hden_s, hk_s, hk1_s, hdeg_s, hout_s⟩
        have hnum_eq : (reduceOneCoord d jlast (res0.2.2 jlast) res0.1.1 res0.1.2 res0.2.1 res0.2.2).1.1 =
            res0.1.1 * pochhammer (α jlast % d) d (α jlast / d) := by
          rw [hnum_s, halast]
        have hden_eq : (reduceOneCoord d jlast (res0.2.2 jlast) res0.1.1 res0.1.2 res0.2.1 res0.2.2).1.2 =
            res0.1.2 * (d ^ (α jlast / d) * fallingFact (res0.2.1 - 1) (α jlast / d)) := by
          rw [hden_s, halast]
        have hk_eq : (reduceOneCoord d jlast (res0.2.2 jlast) res0.1.1 res0.1.2 res0.2.1 res0.2.2).2.1 + α jlast / d =
            res0.2.1 := by
          rw [← halast]; exact hk_s
        have hnum_pos : (reduceOneCoord d jlast (res0.2.2 jlast) res0.1.1 res0.1.2 res0.2.1 res0.2.2).1.1 > 0 := by
          rw [hnum_eq, hnum_p]
          exact Int.mul_pos (prodPochhammer_pos m d _) (pochhammer_pos _ d _)
        have hq_total :
            sumFinNat (m + 1) (fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ / d) =
            sumFinNat m (fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ / d) +
            α jlast / d := rfl
        have hden_pos : (reduceOneCoord d jlast (res0.2.2 jlast) res0.1.1 res0.1.2 res0.2.1 res0.2.2).1.2 > 0 := by
          rw [hden_eq]
          apply Nat.mul_pos hden_p
          apply Nat.mul_pos (Nat.pow_pos (by omega : 0 < d))
          exact fallingFact_pos (by omega)
        have hno_all : ¬ (∃ j : Fin (m + 1), α ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ % d = d - 1) := by
          rintro ⟨j, hj⟩
          by_cases hjm : j.val < m
          · exact hno_p ⟨j.val, hjm⟩ hj
          · have hjlt := j.isLt
            have heq : j.val = m := by omega
            have hjeq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ : Fin (n + 1)) = jlast := Fin.ext heq
            rw [hjeq] at hj
            exact hlast hj
        refine ⟨hden_pos, ⟨fun h => absurd h (Int.ne_of_gt hnum_pos), fun h => absurd h hno_all⟩, fun _ => ?_⟩
        refine ⟨?_, ?_, hk1_s, hdeg_s, ?_, ?_⟩
        · intro i
          rw [hout_s i, halast]
          by_cases hij : i = jlast
          · subst hij
            have hlt : m < m + 1 := Nat.lt_succ_self m
            rw [if_pos rfl, if_pos hlt]
          · rw [if_neg hij, hout_p i]
            have hne : i.val ≠ m := fun h => hij (Fin.ext h)
            by_cases hlt : i.val < m
            · have hlt2 : i.val < m + 1 := Nat.lt_succ_of_lt hlt
              rw [if_pos hlt, if_pos hlt2]
            · have hlt2 : ¬ (i.val < m + 1) := by omega
              rw [if_neg hlt, if_neg hlt2]
        · rw [hq_total]
          have h1 : res0.2.1 + sumFinNat m (fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ / d) = k := hk_p
          omega
        · rw [hnum_eq, hnum_p]
          rfl
        · rw [hden_eq, hden_eq_p, hq_total, Nat.pow_add, fallingFact_add]
          have hsub : k - 1 - sumFinNat m (fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ / d) =
              res0.2.1 - 1 := by
            have h1 : res0.2.1 + sumFinNat m (fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ / d) = k := hk_p
            omega
          rw [hsub]
          generalize d ^ sumFinNat m (fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ / d) = p1
          generalize fallingFact (k - 1) (sumFinNat m (fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ / d)) = f1
          generalize d ^ (α jlast / d) = p2
          generalize fallingFact (res0.2.1 - 1) (α jlast / d) = f2
          rw [Nat.mul_assoc p1 f1 (p2 * f2), ← Nat.mul_assoc f1 p2 f2, Nat.mul_comm f1 p2,
              Nat.mul_assoc p2 f1 f2, ← Nat.mul_assoc p1 p2 (f1 * f2)]

private lemma fermatReduce_spec {n d k : Nat} {α : MultiIdx n}
    (hn : n ≥ 1) (hd : d ≥ 2) (hdeg : mdeg α + (n + 1) = k * d) :
    let res := fermatReduce n d k α
    res.1.2 > 0 ∧
    (res.1.1 = 0 ↔ ∃ j : Fin (n + 1), α j % d = d - 1) ∧
    ((∀ j : Fin (n + 1), α j % d ≠ d - 1) →
      (∀ j : Fin (n + 1), res.2.2 j = α j % d ∧ res.2.2 j ≤ d - 2) ∧
      res.2.1 + fermatReductionSteps d α = k ∧
      res.2.1 ≥ 1 ∧
      mdeg res.2.2 + (n + 1) = res.2.1 * d ∧
      res.1.1 = prodPochhammer (n + 1) d α ∧
      res.1.2 = d ^ fermatReductionSteps d α *
        fallingFact (k - 1) (fermatReductionSteps d α)) := by
  have h := reduceUpTo_spec d (n + 1) (Nat.le_refl (n + 1)) k α hn hd hdeg
  dsimp only at h
  rcases h with ⟨hden, hzero, hnon⟩
  refine ⟨hden, hzero, fun hall => ?_⟩
  rcases hnon hall with ⟨hout, hk, hk1, hdeg_out, hnum, hden_eq⟩
  refine ⟨fun j => ?_, hk, hk1, hdeg_out, hnum, hden_eq⟩
  have hj := hout j
  rw [if_pos j.isLt] at hj
  have hlt := Nat.mod_lt (α j) (by omega : 0 < d)
  have hne := hall j
  refine ⟨hj, ?_⟩
  change (reduceUpTo d (n + 1) (Nat.le_refl (n + 1)) 1 1 k α).2.2 j ≤ d - 2
  rw [hj]
  omega

private lemma prodPochhammer_zero (m d : Nat) :
    prodPochhammer m d (fun _ => 0) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prodPochhammer, ih, Nat.zero_div, pochhammer, Int.one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_277050.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m P hP
    exact eulerOp_of_isHomog hP
  · intro n B hB
    exact extDerivN_extDerivNM1 hB
  · intro n A m
    exact extDerivNM1_iotaEuler A m
  · intro n A B hAB
    funext α
    simp only [restrict0, polyZero]
    by_cases h0 : α ⟨0, Nat.zero_lt_succ n⟩ = 0
    · rw [if_pos h0]
      have hα := congrFun hAB α
      simp only [polyAdd, mulVar, h0, ↓reduceIte, Int.add_zero, polyZero] at hα
      exact hα
    · rw [if_neg h0]
  · intro n U A
    dsimp only
    rw [polyMul_mulVar_polyOne_right, pderiv_mulVar, if_pos rfl,
        polyMul_add_left, polyMul_mulVar_left]
  · intro n k R
    dsimp only
    rw [polyMul_mulVar_polyOne_left, pderiv_mulVar_polyOne, polyMul_one_left]
  · intro n d k F A hn hF hA
    exact griffiths_dwork hn hF hA
  · intro n d k α j hd hdeg haj
    exact fermat_step_coboundary hd hdeg haj
  · intro n d k α hn hd hdeg
    exact fermatReduce_spec hn hd hdeg
  · intro n hn
    have hdeg0 : mdeg (zeroIdx (n := n)) + (n + 1) = 1 * (n + 1) := by
      have hz : sumFinNat (n + 1) (zeroIdx (n := n)) = 0 := sumFinNat_zero (n + 1)
      simp only [mdeg, hz, Nat.zero_add, Nat.one_mul]
    have hspec := fermatReduce_spec (n := n) (d := n + 1) (k := 1) (α := zeroIdx) hn (by omega) hdeg0
    have hno : ∀ j : Fin (n + 1), zeroIdx j % (n + 1) ≠ n + 1 - 1 := by
      intro j
      simp only [zeroIdx, Nat.zero_mod]
      omega
    rcases hspec.2.2 hno with ⟨hout, hk, _, _, hnum, hden⟩
    have hsteps : fermatReductionSteps (n + 1) (zeroIdx (n := n)) = 0 := by
      simp only [fermatReductionSteps, zeroIdx, Nat.zero_div, sumFinNat_zero]
    have hnum1 : (fermatReduce n (n + 1) 1 zeroIdx).1.1 = 1 := by
      rw [hnum]
      exact prodPochhammer_zero (n + 1) (n + 1)
    have hden1 : (fermatReduce n (n + 1) 1 zeroIdx).1.2 = 1 := by
      rw [hden, hsteps]
      rfl
    have hp1 : (fermatReduce n (n + 1) 1 zeroIdx).1 = (1, 1) :=
      Prod.ext hnum1 hden1
    have hk1 : (fermatReduce n (n + 1) 1 zeroIdx).2.1 = 1 := by
      rw [hsteps, Nat.add_zero] at hk
      exact hk
    refine ⟨hdeg0, hp1, hk1, fun j => ?_, fun r => pderiv_fermatPoly r⟩
    have hj := (hout j).1
    simp only [zeroIdx, Nat.zero_mod] at hj
    exact hj
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

