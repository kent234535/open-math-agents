import OMAStatements.S_mo_243480

open OMA.S_mo_243480

private def advance (η : ℝ) (b : Bool) (x : ℝ) : ℝ :=
  (1+η)*x + if b then η else -η

private lemma advanceRight (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) (b : Bool) :
    x ≤ advance η b x := by
  have h := mul_nonneg hη.le (sub_nonneg.mpr hx)
  cases b <;> simp [advance] <;> nlinarith

private lemma advanceAbs (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ |x|) (b : Bool) :
    |x| ≤ |advance η b x| := by
  by_cases hsign : 0 ≤ x
  · rw [abs_of_nonneg hsign] at hx ⊢
    exact (advanceRight η hη x hx b).trans (le_abs_self _)
  · have hneg : x < 0 := lt_of_not_ge hsign
    rw [abs_of_neg hneg] at hx ⊢
    have h := advanceRight η hη (-x) hx (!b)
    have heq : advance η (!b) (-x) = -advance η b x := by
      cases b <;> simp [advance] <;> ring
    rw [heq] at h
    exact h.trans (neg_le_abs _)

private lemma alreadyOutside (η : ℝ) (hη : 0 < η) (q : ℝ → Prop)
    (hq : ∀ x, q x → 1 ≤ |x|) (bs : List Bool) :
    hasHit q η bs → 1 ≤ |endpt η bs| := by
  induction bs with
  | nil => exact hq 0
  | cons b bs ih =>
    rintro (hnow | hbefore)
    · exact hq _ hnow
    · exact (ih hbefore).trans (advanceAbs η hη _ (ih hbefore) b)

private lemma hitNow (η : ℝ) (q : ℝ → Prop) (bs : List Bool) :
    q (endpt η bs) → hasHit q η bs := by
  cases bs with
  | nil => exact id
  | cons b bs => exact Or.inl

private lemma boundaryTransitions (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ |x|) :
    indicator (|advance η true x|=1) + indicator (|advance η false x|=1) =
      indicator (|x|=1) := by
  by_cases h : |x| = 1
  · have hx' : x = 1 ∨ x = -1 := by
      by_cases hs : 0 ≤ x
      · left; rwa [abs_of_nonneg hs] at h
      · right
        rw [abs_of_neg (lt_of_not_ge hs)] at h
        linarith
    have hbig : |1+2*η| ≠ 1 := by
      rw [abs_of_pos (by linarith : 0 < 1+2*η)]
      linarith
    rcases hx' with rfl | rfl
    · have hp : advance η true 1 = 1+2*η := by simp [advance] <;> ring
      have hm : advance η false 1 = 1 := by simp [advance] <;> ring
      simp [hp, hm, hbig, indicator]
    · have hp : advance η true (-1) = -1 := by simp [advance] <;> ring
      have hm : advance η false (-1) = -(1+2*η) := by simp [advance] <;> ring
      have hne : |advance η false (-1)| ≠ 1 := by
        rwa [hm, abs_neg]
      simp [hp, hne, indicator]
  · have hstep (b : Bool) : |advance η b x| ≠ 1 := fun h' =>
      h (le_antisymm (h' ▸ advanceAbs η hη x hx b) hx)
    simp [indicator, h, hstep]

private lemma avgSubHalf (n : ℕ) (F G : List Bool → ℝ) :
    avg n (fun bs => F bs - G bs / 2) = avg n F - avg n G / 2 := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    have hfun :
        (fun bs => ((F (true::bs) - G (true::bs)/2) +
          (F (false::bs) - G (false::bs)/2))/2) =
          (fun bs => (F (true::bs) + F (false::bs))/2 -
            ((G (true::bs) + G (false::bs))/2)/2) := by
      funext bs
      ring
    rw [hfun, ih]

private lemma firstHitPair (η : ℝ) (hη : 0 < η) (bs : List Bool) :
    (indicator (|endpt η (true::bs)| = 1 ∧ ¬ hasHit (fun x => |x|=1) η bs) +
      indicator (|endpt η (false::bs)| = 1 ∧ ¬ hasHit (fun x => |x|=1) η bs))/2 =
    (indicator (|endpt η (true::bs)| = 1) + indicator (|endpt η (false::bs)| = 1))/2 -
      indicator (|endpt η bs| = 1)/2 := by
  by_cases h : hasHit (fun x => |x|=1) η bs
  · have hprev := alreadyOutside η hη (fun x => |x|=1) (fun _ h => h.ge) bs h
    have hs : indicator (|endpt η (true::bs)|=1) + indicator (|endpt η (false::bs)|=1) =
        indicator (|endpt η bs|=1) := boundaryTransitions η hη _ hprev
    rw [hs]
    simp [h, indicator]
  · have hunhit : |endpt η bs| ≠ 1 := fun he => h (hitNow η (fun x => |x|=1) bs he)
    simp [h, hunhit, indicator]

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := by
  intro η hη n
  constructor
  · simp only [avg, boundary, List.tail_cons]
    rw [← avgSubHalf]
    exact congrArg (avg n) (funext (firstHitPair η hη))
  · apply congrArg (avg n)
    funext bs
    have h : hasHit (fun x => 1 ≤ |x|) η bs ↔ 1 ≤ |endpt η bs| :=
      ⟨alreadyOutside η hη (fun x => 1 ≤ |x|) (fun _ h => h) bs,
        hitNow η (fun x => 1 ≤ |x|) bs⟩
    simp [h]
