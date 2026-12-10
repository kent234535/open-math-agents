import OMAStatements.S_mo_474196

namespace OMA.S_mo_474196

private def idT {α : Ty} : TTerm (Ty.arr α α) :=
  TTerm.app (TTerm.app TTerm.sComb TTerm.kComb) (@TTerm.kComb α α)

private def compT {α β γ : Ty} :
    TTerm (Ty.arr (Ty.arr β γ) (Ty.arr (Ty.arr α β) (Ty.arr α γ))) :=
  TTerm.app (TTerm.app TTerm.sComb (TTerm.app TTerm.kComb TTerm.sComb)) TTerm.kComb

private def app2T {α β γ δ : Ty}
    (f : TTerm (Ty.arr β (Ty.arr γ δ)))
    (g : TTerm (Ty.arr α β))
    (h : TTerm (Ty.arr α γ)) : TTerm (Ty.arr α δ) :=
  TTerm.app (TTerm.app TTerm.sComb (TTerm.app (TTerm.app compT f) g)) h

private def flipT {α β γ : Ty} (f : TTerm (Ty.arr α (Ty.arr β γ))) :
    TTerm (Ty.arr β (Ty.arr α γ)) :=
  app2T TTerm.sComb (TTerm.app TTerm.kComb f) TTerm.kComb

private def addT : TTerm (Ty.arr Ty.nat (Ty.arr Ty.nat Ty.nat)) :=
  app2T TTerm.natRec idT (TTerm.app TTerm.kComb (TTerm.app TTerm.kComb TTerm.succ))

private theorem denote_addT (x y : Nat) : denoteT addT x y = x + y := by
  induction y with
  | zero => rfl
  | succ y ih => exact congrArg Nat.succ ih

private def mulT : TTerm (Ty.arr Ty.nat (Ty.arr Ty.nat Ty.nat)) :=
  TTerm.app (TTerm.app compT (TTerm.app TTerm.natRec TTerm.zero))
    (TTerm.app (TTerm.app compT TTerm.kComb) addT)

private theorem denote_mulT (x y : Nat) : denoteT mulT x y = x * y := by
  induction y with
  | zero => rfl
  | succ y ih =>
      change denoteT addT x (denoteT mulT x y) = x * (y + 1)
      rw [denote_addT, ih, Nat.mul_succ, Nat.add_comm]

private def pow2T : TTerm (Ty.arr Ty.nat Ty.nat) :=
  TTerm.app (TTerm.app TTerm.natRec (TTerm.app TTerm.succ TTerm.zero))
    (TTerm.app TTerm.kComb (app2T addT idT idT))

private theorem denote_pow2T (x : Nat) : denoteT pow2T x = 2 ^ x := by
  induction x with
  | zero => rfl
  | succ x ih =>
      change denoteT addT (denoteT pow2T x) (denoteT pow2T x) = 2 ^ (x + 1)
      rw [denote_addT, ih, Nat.pow_succ, Nat.mul_two]

private def predT : TTerm (Ty.arr Ty.nat Ty.nat) :=
  TTerm.app (TTerm.app TTerm.natRec TTerm.zero) TTerm.kComb

private theorem denote_predT (x : Nat) : denoteT predT x = x - 1 := by
  cases x <;> rfl

private def subT : TTerm (Ty.arr Ty.nat (Ty.arr Ty.nat Ty.nat)) :=
  app2T TTerm.natRec idT (TTerm.app TTerm.kComb (TTerm.app TTerm.kComb predT))

private theorem denote_subT (x y : Nat) : denoteT subT x y = x - y := by
  induction y with
  | zero => rfl
  | succ y ih =>
      change denoteT predT (denoteT subT x y) = x - (y + 1)
      rw [denote_predT, ih, ← Nat.sub_add_eq]

private def minT : TTerm (Ty.arr Ty.nat (Ty.arr Ty.nat Ty.nat)) :=
  app2T compT subT subT

private theorem denote_minT (a b : Nat) : denoteT minT a b = min a b := by
  change denoteT subT a (denoteT subT a b) = min a b
  rw [denote_subT, denote_subT]
  rcases Nat.lt_or_ge a b with h | h
  · rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.sub_eq_zero_of_le (Nat.le_of_lt h), Nat.sub_zero]
  · rw [Nat.min_eq_right h, Nat.sub_sub_self h]

private def embedElem : ElemTerm → TTerm (Ty.arr Ty.nat Ty.nat)
  | .var0 => idT
  | .zero => TTerm.app TTerm.kComb TTerm.zero
  | .succ t => TTerm.app (TTerm.app compT TTerm.succ) (embedElem t)
  | .add t₁ t₂ => app2T addT (embedElem t₁) (embedElem t₂)
  | .mul t₁ t₂ => app2T mulT (embedElem t₁) (embedElem t₂)
  | .pow2 t => TTerm.app (TTerm.app compT pow2T) (embedElem t)
  | .bRec base step bound n =>
      let bT := embedElem base
      let sT := embedElem step
      let bdT := embedElem bound
      let nT := embedElem n
      let initT := app2T minT bT bdT
      let stepFn := TTerm.app (TTerm.app compT TTerm.kComb)
        (TTerm.app (TTerm.app compT (flipT (TTerm.app (TTerm.app compT minT) sT))) bdT)
      TTerm.app (TTerm.app TTerm.sComb (app2T TTerm.natRec initT stepFn)) nT

private theorem embedElem_correct (t : ElemTerm) :
    ∀ x : Nat, denoteT (embedElem t) x = evalElem t x := by
  induction t with
  | var0 => intro x; rfl
  | zero => intro x; rfl
  | succ t ih =>
      intro x
      change denoteT (embedElem t) x + 1 = evalElem t x + 1
      rw [ih x]
  | add t₁ t₂ ih₁ ih₂ =>
      intro x
      change denoteT addT (denoteT (embedElem t₁) x) (denoteT (embedElem t₂) x) =
        evalElem t₁ x + evalElem t₂ x
      rw [denote_addT, ih₁ x, ih₂ x]
  | mul t₁ t₂ ih₁ ih₂ =>
      intro x
      change denoteT mulT (denoteT (embedElem t₁) x) (denoteT (embedElem t₂) x) =
        evalElem t₁ x * evalElem t₂ x
      rw [denote_mulT, ih₁ x, ih₂ x]
  | pow2 t ih =>
      intro x
      change denoteT pow2T (denoteT (embedElem t) x) = 2 ^ evalElem t x
      rw [denote_pow2T, ih x]
  | bRec base step bound n ihb ihs ihbd ihn =>
      intro x
      change Nat.rec
        (denoteT minT (denoteT (embedElem base) x) (denoteT (embedElem bound) x))
        (fun _ acc => denoteT minT (denoteT (embedElem step) acc) (denoteT (embedElem bound) x))
        (denoteT (embedElem n) x) =
        boundedRec (evalElem base x) (fun _ acc => evalElem step acc) (evalElem bound x) (evalElem n x)
      rw [ihb x, ihbd x, ihn x]
      induction evalElem n x with
      | zero => exact denote_minT (evalElem base x) (evalElem bound x)
      | succ k ihk =>
          dsimp [boundedRec]
          rw [← ihk, denote_minT, ihs]

private theorem two_mul_le_pow2 : ∀ m : Nat, 2 * m ≤ 2 ^ m
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
      have ih := two_mul_le_pow2 (m + 1)
      rw [Nat.pow_succ]
      omega

private theorem le_pow2 (m : Nat) : m ≤ 2 ^ m :=
  Nat.le_trans (by omega) (two_mul_le_pow2 m)

private theorem tower_mono_arg (k : Nat) {a b : Nat} (h : a ≤ b) :
    tower k a ≤ tower k b := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right (by decide) ih

private theorem tower_step_height (k x : Nat) : tower k x ≤ tower (k + 1) x :=
  le_pow2 (tower k x)

private theorem tower_mono_height {k₁ k₂ : Nat} (h : k₁ ≤ k₂) (x : Nat) :
    tower k₁ x ≤ tower k₂ x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (tower_step_height _ x)

private theorem tower_add_one_le : ∀ k x : Nat, tower k x + 1 ≤ tower k (x + 1)
  | 0, x => Nat.le_refl _
  | k + 1, x => by
      have ih := tower_add_one_le k x
      have h1 : 1 ≤ 2 ^ tower k x := Nat.one_le_pow _ 2 (by decide)
      have h2 : 2 ^ tower k x + 1 ≤ 2 ^ (tower k x + 1) := by
        rw [Nat.pow_succ]
        omega
      exact Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) ih)

private theorem boundedRec_le (base : Nat) (step : Nat → Nat → Nat) (bound : Nat) :
    ∀ n : Nat, boundedRec base step bound n ≤ bound
  | 0 => Nat.min_le_right _ _
  | _ + 1 => Nat.min_le_right _ _

private theorem elem_tower_bound (t : ElemTerm) :
    ∃ k c : Nat, ∀ x : Nat, evalElem t x ≤ tower k (x + c) := by
  induction t with
  | var0 => exact ⟨0, 0, fun x => Nat.le_refl x⟩
  | zero => exact ⟨0, 0, fun _ => Nat.zero_le _⟩
  | succ t ih =>
      rcases ih with ⟨k, c, hc⟩
      refine ⟨k, c + 1, fun x => ?_⟩
      have h1 := Nat.succ_le_succ (hc x)
      have h2 := tower_add_one_le k (x + c)
      rw [← Nat.add_assoc]
      exact Nat.le_trans h1 h2
  | add t₁ t₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨k₁, c₁, hc₁⟩
      rcases ih₂ with ⟨k₂, c₂, hc₂⟩
      refine ⟨max k₁ k₂ + 1, max c₁ c₂, fun x => ?_⟩
      have h1 := Nat.le_trans (hc₁ x)
        (Nat.le_trans (tower_mono_height (Nat.le_max_left k₁ k₂) _)
          (tower_mono_arg _ (Nat.add_le_add_left (Nat.le_max_left c₁ c₂) x)))
      have h2 := Nat.le_trans (hc₂ x)
        (Nat.le_trans (tower_mono_height (Nat.le_max_right k₁ k₂) _)
          (tower_mono_arg _ (Nat.add_le_add_left (Nat.le_max_right c₁ c₂) x)))
      have hsum : evalElem t₁ x + evalElem t₂ x ≤ 2 * tower (max k₁ k₂) (x + max c₁ c₂) := by
        omega
      exact Nat.le_trans hsum (two_mul_le_pow2 _)
  | mul t₁ t₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨k₁, c₁, hc₁⟩
      rcases ih₂ with ⟨k₂, c₂, hc₂⟩
      refine ⟨max k₁ k₂ + 2, max c₁ c₂, fun x => ?_⟩
      let M := tower (max k₁ k₂) (x + max c₁ c₂)
      have h1 : evalElem t₁ x ≤ M := Nat.le_trans (hc₁ x)
        (Nat.le_trans (tower_mono_height (Nat.le_max_left k₁ k₂) _)
          (tower_mono_arg _ (Nat.add_le_add_left (Nat.le_max_left c₁ c₂) x)))
      have h2 : evalElem t₂ x ≤ M := Nat.le_trans (hc₂ x)
        (Nat.le_trans (tower_mono_height (Nat.le_max_right k₁ k₂) _)
          (tower_mono_arg _ (Nat.add_le_add_left (Nat.le_max_right c₁ c₂) x)))
      have hmul : evalElem t₁ x * evalElem t₂ x ≤ M * M := Nat.mul_le_mul h1 h2
      have hpow : M * M ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul (le_pow2 M) (le_pow2 M)
      have hcomb : 2 ^ M * 2 ^ M = 2 ^ (2 * M) := by
        rw [← Nat.pow_add, Nat.two_mul]
      have hfin : 2 ^ (2 * M) ≤ 2 ^ (2 ^ M) :=
        Nat.pow_le_pow_right (by decide) (two_mul_le_pow2 M)
      exact Nat.le_trans hmul (Nat.le_trans hpow (by rw [hcomb]; exact hfin))
  | pow2 t ih =>
      rcases ih with ⟨k, c, hc⟩
      exact ⟨k + 1, c, fun x => Nat.pow_le_pow_right (by decide) (hc x)⟩
  | bRec base step bound n _ _ ihbd _ =>
      rcases ihbd with ⟨k, c, hc⟩
      refine ⟨k, c, fun x => ?_⟩
      exact Nat.le_trans (boundedRec_le _ _ _ _) (hc x)

private def ackStepT :
    TTerm (Ty.arr Ty.nat (Ty.arr (Ty.arr Ty.nat Ty.nat) (Ty.arr Ty.nat Ty.nat))) :=
  TTerm.app TTerm.kComb
    (TTerm.app
      (TTerm.app TTerm.sComb
        (TTerm.app (TTerm.app compT TTerm.natRec)
          (TTerm.app (TTerm.app TTerm.sComb idT)
            (TTerm.app TTerm.kComb (TTerm.app TTerm.succ TTerm.zero)))))
      TTerm.kComb)

private def ackTerm : TTerm (Ty.arr Ty.nat (Ty.arr Ty.nat Ty.nat)) :=
  TTerm.app (TTerm.app TTerm.natRec TTerm.succ) ackStepT

private def ackDiagTerm : TTerm (Ty.arr Ty.nat Ty.nat) :=
  TTerm.app (TTerm.app TTerm.sComb ackTerm) idT

private theorem ack_step_eq (x : Nat) :
    ∀ y : Nat, ack (x + 1) y = @Nat.rec (fun _ => Nat) (ack x 1) (fun _ acc => ack x acc) y
  | 0 => by rw [ack]; rfl
  | y + 1 => by
      have ih := ack_step_eq x y
      rw [ack, ih]

private theorem denote_ackTerm_step (x : Nat) (ih : ∀ y, denoteT ackTerm x y = ack x y) :
    ∀ y : Nat,
      @Nat.rec (fun _ => Nat) (denoteT ackTerm x 1) (fun _ acc => denoteT ackTerm x acc) y =
      @Nat.rec (fun _ => Nat) (ack x 1) (fun _ acc => ack x acc) y
  | 0 => ih 1
  | y + 1 =>
      Eq.trans
        (congrArg (denoteT ackTerm x) (denote_ackTerm_step x ih y))
        (ih (@Nat.rec (fun _ => Nat) (ack x 1) (fun _ acc => ack x acc) y))

private theorem denote_ackTerm_aux (x : Nat) :
    ∀ y : Nat, denoteT ackTerm x y = ack x y := by
  induction x with
  | zero =>
      intro y
      rw [ack]
      rfl
  | succ x ih =>
      intro y
      rw [ack_step_eq]
      exact denote_ackTerm_step x ih y

private theorem denote_ackDiagTerm (x : Nat) : denoteT ackDiagTerm x = ack x x :=
  denote_ackTerm_aux x x

private theorem ack_gt_right : ∀ x y : Nat, y < ack x y
  | 0, y => by
      rw [ack]
      exact Nat.lt_succ_self y
  | x + 1, 0 => by
      rw [ack]
      exact Nat.lt_trans Nat.zero_lt_one (ack_gt_right x 1)
  | x + 1, y + 1 => by
      rw [ack]
      have h1 : y + 1 ≤ ack (x + 1) y := ack_gt_right (x + 1) y
      have h2 : ack (x + 1) y < ack x (ack (x + 1) y) := ack_gt_right x (ack (x + 1) y)
      exact Nat.lt_of_le_of_lt h1 h2

private theorem ack_succ_right (x y : Nat) : ack x y < ack x (y + 1) := by
  cases x with
  | zero =>
      simp only [ack]
      exact Nat.lt_succ_self (y + 1)
  | succ x =>
      rw [ack]
      exact ack_gt_right x (ack (x + 1) y)

private theorem ack_mono_right (x : Nat) {y₁ y₂ : Nat} (h : y₁ ≤ y₂) :
    ack x y₁ ≤ ack x y₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (ack_succ_right x _))

private theorem ack_succ_left (x y : Nat) : ack x y ≤ ack (x + 1) y := by
  induction y with
  | zero =>
      rw [ack]
      exact ack_mono_right x (by decide)
  | succ y _ =>
      rw [ack]
      have h1 : y + 1 ≤ ack (x + 1) y := ack_gt_right (x + 1) y
      exact ack_mono_right x h1

private theorem ack_mono_left {x₁ x₂ : Nat} (h : x₁ ≤ x₂) (y : Nat) :
    ack x₁ y ≤ ack x₂ y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (ack_succ_left _ y)

private theorem ack_one (z : Nat) : ack 1 z = z + 2 := by
  induction z with
  | zero => simp only [ack]
  | succ z ihz =>
      rw [ack, ihz, ack]

private theorem ack_two (y : Nat) : ack 2 y = 2 * y + 3 := by
  induction y with
  | zero =>
      rw [ack, ack_one]
  | succ y ih =>
      rw [ack, ack_one, ih]
      omega

private theorem pow2_lt_ack_three : ∀ y : Nat, 2 ^ y < ack 3 y
  | 0 => by
      rw [ack, ack_two]
      decide
  | y + 1 => by
      have ih := pow2_lt_ack_three y
      have hstep : ack 3 (y + 1) = ack 2 (ack 3 y) := by rw [ack]
      rw [hstep, ack_two, Nat.pow_succ]
      omega

private theorem tower_lt_ack_four : ∀ k m : Nat, tower k m < ack 4 (k + m)
  | 0, m => by
      rw [Nat.zero_add]
      exact ack_gt_right 4 m
  | k + 1, m => by
      have ih := tower_lt_ack_four k m
      have hpow : 2 ^ tower k m < 2 ^ ack 4 (k + m) :=
        Nat.pow_lt_pow_right (by decide) ih
      have h3 : 2 ^ ack 4 (k + m) < ack 3 (ack 4 (k + m)) :=
        pow2_lt_ack_three (ack 4 (k + m))
      change 2 ^ tower k m < ack 4 (k + 1 + m)
      have heq : k + 1 + m = (k + m) + 1 := by omega
      rw [heq, ack]
      exact Nat.lt_trans hpow h3

private theorem ack_five_succ (m : Nat) : ack 5 (m + 1) = ack 4 (ack 5 m) := by
  rw [ack]

private theorem ack_dominates_tower (k c : Nat) :
    ∃ n : Nat, tower k (n + c) < ack n n := by
  let m := k + c + 4
  let n := m + 1
  refine ⟨n, ?_⟩
  have h1 : tower k (n + c) < ack 4 (k + (n + c)) := tower_lt_ack_four k (n + c)
  have h2_bound : k + (n + c) ≤ ack 5 m := by
    have h2n : k + (n + c) ≤ 2 * m + 3 := by omega
    have h2ack : 2 * m + 3 = ack 2 m := (ack_two m).symm
    have h25 : ack 2 m ≤ ack 5 m := ack_mono_left (by decide) m
    omega
  have h3 : ack 4 (k + (n + c)) ≤ ack 4 (ack 5 m) := ack_mono_right 4 h2_bound
  have h4 : ack 4 (ack 5 m) = ack 5 n := (ack_five_succ m).symm
  have h5 : ack 5 n ≤ ack n n := ack_mono_left (by omega) n
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h3 (Nat.le_trans (Nat.le_of_eq h4) h5))

private theorem proof_part1 : part1_efa_vs_systemT :=
  ⟨elem_tower_bound,
   fun t => ⟨embedElem t, embedElem_correct t⟩,
   ⟨ackDiagTerm, denote_ackDiagTerm⟩,
   ack_dominates_tower⟩

private theorem proof_part2 : part2_witnesses := by
  refine ⟨⟨embedElem elemDoubleExp, fun x => ⟨embedElem_correct elemDoubleExp x, rfl⟩⟩, ?_⟩
  intro ⟨t, ht⟩
  rcases elem_tower_bound t with ⟨k, c, hc⟩
  rcases ack_dominates_tower k c with ⟨n, hn⟩
  have h1 := hc n
  rw [ht n] at h1
  exact Nat.not_lt_of_ge h1 hn

end OMA.S_mo_474196

theorem OMA.solution : type_of% @OMA.S_mo_474196.main :=
  ⟨OMA.S_mo_474196.proof_part1, OMA.S_mo_474196.proof_part2⟩
