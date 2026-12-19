import OMAStatements.S_mo_331117

open OMA.S_mo_331117

/-! ### Private Proof Helpers: Finite Sums & Graded Chow Ring `A*(ℙⁿ)` -/

private theorem finSum_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_zero (k : Nat) : finSum (fun _ : Fin k => (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

private theorem finSum_add {k : Nat} (f g : Fin k → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction k with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

private theorem finSum_mul_left {k : Nat} (c : Int) (f : Fin k → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction k with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.mul_add]

private theorem finSum_mul_right {k : Nat} (f : Fin k → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction k with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.add_mul]

private theorem finSum_succ_first {k : Nat} (f : Fin (k + 1) → Int) :
    finSum f = f ⟨0, Nat.succ_pos k⟩ + finSum (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction k with
  | zero =>
    simp only [finSum]
    omega
  | succ k ih =>
    have hl :
        finSum f =
        finSum (fun i : Fin (k + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
    have hr :
        finSum (fun i : Fin (k + 1) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        finSum (fun i : Fin k => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) +
        f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
    rw [hl, hr, ih (fun i : Fin (k + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    dsimp only
    omega

private theorem finSum_rev {k : Nat} (f : Fin k → Int) :
    finSum (fun i : Fin k => f ⟨k - 1 - i.val, by omega⟩) = finSum f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl :
        finSum (fun i : Fin (k + 1) => f ⟨k + 1 - 1 - i.val, by omega⟩) =
        finSum (fun i : Fin k => f ⟨k + 1 - 1 - i.val, by omega⟩) +
        f ⟨k + 1 - 1 - k, by omega⟩ := rfl
    rw [hl]
    have htail :
        finSum (fun i : Fin k => f ⟨k + 1 - 1 - i.val, by omega⟩) =
        finSum (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      have h1 := ih (fun j : Fin k => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      rw [← h1]
      apply finSum_congr
      intro i
      congr 1
      apply Fin.ext
      dsimp
      omega
    have h0 : f ⟨k + 1 - 1 - k, by omega⟩ = f ⟨0, Nat.succ_pos k⟩ := by
      congr 1
      apply Fin.ext
      dsimp
      omega
    rw [htail, h0, finSum_succ_first f]
    omega

private theorem finSum_swap {m n : Nat} (G : Fin m → Fin n → Int) :
    finSum (fun i : Fin m => finSum (fun j : Fin n => G i j)) =
    finSum (fun j : Fin n => finSum (fun i : Fin m => G i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => G ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    rw [← finSum_add]

private theorem finSum_tri_swap (m : Nat) (F : (i j : Nat) → i + j ≤ m → Int) :
    finSum (fun j : Fin (m + 1) =>
      finSum (fun i : Fin (j.val + 1) => F i.val (j.val - i.val) (by omega))) =
    finSum (fun i : Fin (m + 1) =>
      finSum (fun l : Fin (m - i.val + 1) => F i.val l.val (by omega))) := by
  induction m with
  | zero =>
    simp only [finSum]
  | succ m ih =>
    have hlhs :
        finSum (fun j : Fin (m + 2) =>
          finSum (fun i : Fin (j.val + 1) => F i.val (j.val - i.val) (by omega))) =
        finSum (fun j : Fin (m + 1) =>
          finSum (fun i : Fin (j.val + 1) => F i.val (j.val - i.val) (by omega))) +
        finSum (fun i : Fin (m + 2) => F i.val (m + 1 - i.val) (by omega)) := rfl
    rw [hlhs]
    rw [ih (fun i j h => F i j (Nat.le_succ_of_le h))]
    have hlast :
        finSum (fun i : Fin (m + 2) => F i.val (m + 1 - i.val) (by omega)) =
        finSum (fun i : Fin (m + 1) => F i.val (m + 1 - i.val) (by omega)) +
        F (m + 1) 0 (by omega) := by
      simp only [finSum]
      have h0 : F (m + 1) (m + 1 - (m + 1)) (by omega) = F (m + 1) 0 (by omega) := by
        congr 1; omega
      rw [h0]
    rw [hlast, ← Int.add_assoc, ← finSum_add]
    have hrhs :
        finSum (fun i : Fin (m + 2) =>
          finSum (fun l : Fin (m + 1 - i.val + 1) => F i.val l.val (by omega))) =
        finSum (fun i : Fin (m + 1) =>
          finSum (fun l : Fin (m + 1 - i.val + 1) => F i.val l.val (by omega))) +
        finSum (fun l : Fin (m + 1 - (m + 1) + 1) => F (m + 1) l.val (by omega)) := rfl
    rw [hrhs]
    have htail :
        finSum (fun l : Fin (m + 1 - (m + 1) + 1) => F (m + 1) l.val (by omega)) =
        F (m + 1) 0 (by omega) := by
      have hsub : m + 1 - (m + 1) = 0 := Nat.sub_self (m + 1)
      have hgen : ∀ (q : Nat) (hq : q = 0) (hF : ∀ l ≤ q, m + 1 + l ≤ m + 1),
          finSum (fun l : Fin (q + 1) => F (m + 1) l.val (hF l.val (Nat.le_of_lt_succ l.isLt))) =
          F (m + 1) 0 (by omega) := by
        intro q hq hF
        subst hq
        simp only [finSum]
        omega
      exact hgen (m + 1 - (m + 1)) hsub (fun l hl => by omega)
    rw [htail]
    congr 1
    apply finSum_congr
    intro i
    have hstep : m + 1 - i.val = (m - i.val) + 1 := by omega
    have hinner :
        ∀ (q : Nat) (hq : q = m - i.val + 1) (hF : ∀ l ≤ q, i.val + l ≤ m + 1),
          finSum (fun l : Fin (q + 1) => F i.val l.val (hF l.val (Nat.le_of_lt_succ l.isLt))) =
          finSum (fun l : Fin (m - i.val + 1) => F i.val l.val (by omega)) +
            F i.val (m + 1 - i.val) (by omega) := by
      intro q hq hF
      subst hq
      simp only [finSum]
      have heq : F i.val (m - i.val + 1) (hF (m - i.val + 1) (Nat.le_refl _)) =
                 F i.val (m + 1 - i.val) (by omega) := by
        congr 1; omega
      rw [heq]
    exact (hinner (m + 1 - i.val) hstep (fun l hl => by omega)).symm

private theorem finSum_telescope (m : Nat) (g : Nat → Int) :
    finSum (fun i : Fin m => g i.val - g (i.val + 1)) = g 0 - g m := by
  induction m with
  | zero =>
    simp only [finSum]
    omega
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    omega

private theorem chowMul_comm {n : Nat} (a b : ChowPn n) :
    chowMul a b = chowMul b a := by
  funext k
  simp only [chowMul]
  rw [← finSum_rev (fun j : Fin (k.val + 1) =>
    b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)⟩ *
    a ⟨k.val - j.val, by omega⟩)]
  apply finSum_congr
  intro j
  rw [Int.mul_comm]
  congr 1
  · congr 1
    apply Fin.ext
    dsimp
    omega

private theorem chowMul_assoc {n : Nat} (a b c : ChowPn n) :
    chowMul (chowMul a b) c = chowMul a (chowMul b c) := by
  funext k
  simp only [chowMul]
  have hl :
      finSum (fun j : Fin (k.val + 1) =>
        finSum (fun i : Fin (j.val + 1) =>
          a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)))⟩ *
          b ⟨j.val - i.val, by omega⟩) *
        c ⟨k.val - j.val, by omega⟩) =
      finSum (fun j : Fin (k.val + 1) =>
        finSum (fun i : Fin (j.val + 1) =>
          a ⟨i.val, by omega⟩ * b ⟨j.val - i.val, by omega⟩ * c ⟨k.val - j.val, by omega⟩)) := by
    apply finSum_congr
    intro j
    rw [← finSum_mul_right]
  rw [hl]
  have hr :
      finSum (fun i : Fin (k.val + 1) =>
        a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)⟩ *
        finSum (fun l : Fin (k.val - i.val + 1) =>
          b ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.succ_le_of_lt (by omega : k.val - i.val < n + 1))⟩ *
          c ⟨k.val - i.val - l.val, by omega⟩)) =
      finSum (fun i : Fin (k.val + 1) =>
        finSum (fun l : Fin (k.val - i.val + 1) =>
          a ⟨i.val, by omega⟩ * b ⟨l.val, by omega⟩ * c ⟨k.val - (i.val + l.val), by omega⟩)) := by
    apply finSum_congr
    intro i
    rw [← finSum_mul_left]
    apply finSum_congr
    intro l
    rw [← Int.mul_assoc]
    congr 1
    congr 1
    apply Fin.ext
    dsimp
    omega
  rw [hr]
  have hswap := finSum_tri_swap k.val (fun i l h =>
    a ⟨i, by omega⟩ * b ⟨l, by omega⟩ * c ⟨k.val - (i + l), by omega⟩)
  rw [← hswap]
  apply finSum_congr
  intro j
  apply finSum_congr
  intro i
  congr 1
  congr 1
  apply Fin.ext
  dsimp
  omega

private theorem chowMul_one_left {n : Nat} (a : ChowPn n) :
    chowMul (chowOne n) a = a := by
  funext k
  simp only [chowMul, chowOne]
  rw [finSum_succ_first]
  have h0 : (if (0 : Nat) = 0 then (1 : Int) else 0) * a ⟨k.val - 0, by omega⟩ = a k := by
    have hk : (⟨k.val - 0, by omega⟩ : Fin (n + 1)) = k := Fin.ext (Nat.sub_zero k.val)
    rw [hk]
    simp
  have htail :
      finSum (fun i : Fin k.val =>
        (if i.val + 1 = 0 then (1 : Int) else 0) * a ⟨k.val - (i.val + 1), by omega⟩) = 0 :=
    Eq.trans
      (finSum_congr (fun i => by simp only [Nat.succ_ne_zero, ↓reduceIte, Int.zero_mul]))
      (finSum_zero k.val)
  rw [h0, htail]
  omega

private theorem chowMul_add_right {n : Nat} (a b c : ChowPn n) :
    chowMul a (chowAdd b c) = chowAdd (chowMul a b) (chowMul a c) := by
  funext k
  simp only [chowMul, chowAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro j
  exact Int.mul_add _ _ _

private theorem chowMul_add_left {n : Nat} (a b c : ChowPn n) :
    chowMul (chowAdd a b) c = chowAdd (chowMul a c) (chowMul b c) := by
  rw [chowMul_comm, chowMul_add_right, chowMul_comm c a, chowMul_comm c b]

private theorem chowMul_neg_left {n : Nat} (a b : ChowPn n) :
    chowMul (chowNeg a) b = chowNeg (chowMul a b) := by
  funext k
  simp only [chowMul, chowNeg]
  have hneg : ∀ (m : Nat) (f : Fin m → Int), finSum (fun i => -f i) = -finSum f := by
    intro m f
    induction m with
    | zero => simp [finSum]
    | succ m ih =>
      simp only [finSum]
      rw [ih]
      omega
  rw [← hneg]
  apply finSum_congr
  intro j
  exact Int.neg_mul _ _

private theorem chowNeg_neg {n : Nat} (a : ChowPn n) :
    chowNeg (chowNeg a) = a := by
  funext k
  simp only [chowNeg]
  omega

private theorem chowPow_vanish_below {n : Nat} :
    ∀ (m : Nat) (b : ChowPn n),
      b ⟨0, Nat.succ_pos n⟩ = 0 →
      ∀ (k : Fin (n + 1)), k.val < m → chowPow b m k = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ _ k hk
    omega
  | succ m ih =>
    intro b hb k hk
    simp only [chowPow, chowMul]
    rw [← finSum_zero (k.val + 1)]
    apply finSum_congr
    intro j
    rcases Decidable.em (j.val < k.val) with hj | hj
    · have hlt : j.val < m := by omega
      have hz := ih b hb ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)⟩ hlt
      rw [hz, Int.zero_mul]
    · have heq : k.val - j.val = 0 := by omega
      have hidx : (⟨k.val - j.val, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := Fin.ext heq
      rw [hidx, hb, Int.mul_zero]

private theorem chowMul_inv_one_plus {n : Nat} (a : ChowPn n) (ha : a ⟨0, Nat.succ_pos n⟩ = 0) :
    chowMul (chowAdd (chowOne n) a) (chowInvOnePlus a) = chowOne n := by
  rw [chowMul_add_left, chowMul_one_left]
  let b := chowNeg a
  have hb0 : b ⟨0, Nat.succ_pos n⟩ = 0 := by
    simp only [b, chowNeg]
    omega
  have ha_eq : a = chowNeg b := (chowNeg_neg a).symm
  funext k
  simp only [chowAdd, chowInvOnePlus]
  have hmul :
      chowMul a (chowInvOnePlus a) k =
      finSum (fun m : Fin (n + 1) => -(chowPow b (m.val + 1) k)) := by
    simp only [chowMul, chowInvOnePlus]
    have h1 :
        finSum (fun j : Fin (k.val + 1) =>
          a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)⟩ *
          finSum (fun m : Fin (n + 1) => chowPow b m.val ⟨k.val - j.val, by omega⟩)) =
        finSum (fun j : Fin (k.val + 1) =>
          finSum (fun m : Fin (n + 1) =>
            a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)⟩ *
            chowPow b m.val ⟨k.val - j.val, by omega⟩)) := by
      apply finSum_congr
      intro j
      exact (finSum_mul_left _ _).symm
    rw [h1, finSum_swap]
    apply finSum_congr
    intro m
    have hterm :
        finSum (fun j : Fin (k.val + 1) =>
          a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt k.isLt)⟩ *
          chowPow b m.val ⟨k.val - j.val, by omega⟩) =
        chowMul a (chowPow b m.val) k := rfl
    rw [hterm, ha_eq, chowMul_neg_left, chowMul_comm b (chowPow b m.val)]
    rfl
  rw [hmul, ← finSum_add]
  have hsub :
      finSum (fun m : Fin (n + 1) => chowPow b m.val k + -chowPow b (m.val + 1) k) =
      finSum (fun m : Fin (n + 1) => chowPow b m.val k - chowPow b (m.val + 1) k) := by
    apply finSum_congr
    intro m
    omega
  rw [hsub, finSum_telescope (n + 1) (fun m => chowPow b m k)]
  have hvan : chowPow b (n + 1) k = 0 := chowPow_vanish_below (n + 1) b hb0 k k.isLt
  rw [hvan]
  simp only [chowPow]
  omega

/-! ### Private Proof Helpers: Explicit Chern–Fulton Formulas on `ℙ²` and `ℙ³` -/

private theorem chernTPn_2_eval :
    chernTPn 2 ⟨0, by decide⟩ = 1 ∧
    chernTPn 2 ⟨1, by decide⟩ = 3 ∧
    chernTPn 2 ⟨2, by decide⟩ = 3 := by
  decide

private theorem chernTPn_3_eval :
    chernTPn 3 ⟨0, by decide⟩ = 1 ∧
    chernTPn 3 ⟨1, by decide⟩ = 4 ∧
    chernTPn 3 ⟨2, by decide⟩ = 6 ∧
    chernTPn 3 ⟨3, by decide⟩ = 4 := by
  decide

private theorem chowMul_dH_eval {n : Nat} (a : ChowPn n) (d : Int) :
    chowMul a (chowSmul d (chowH n)) ⟨0, Nat.succ_pos n⟩ = 0 ∧
    (∀ (k : Fin (n + 1)) (hk : 1 ≤ k.val),
      chowMul a (chowSmul d (chowH n)) k = a ⟨k.val - 1, by omega⟩ * d) := by
  constructor
  · simp [chowMul, chowSmul, chowH, finSum]
  · intro k hk
    simp only [chowMul, chowSmul, chowH]
    have hsplit :
        ∀ (m : Nat) (f : Fin (m + 1) → Int) (hm : 1 ≤ m),
          (∀ j : Fin (m + 1), j.val ≠ m - 1 → f j = 0) →
          finSum f = f ⟨m - 1, by omega⟩ := by
      intro m f hm hf
      cases m with
      | zero => omega
      | succ m' =>
        have hlast : f ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ = 0 :=
          hf ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ (by dsimp; omega)
        have hzero : finSum (fun i : Fin m' => f ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩) = 0 :=
          Eq.trans
            (finSum_congr (fun i => hf ⟨i.val, by omega⟩ (by dsimp; omega)))
            (finSum_zero m')
        have hstep :
            finSum f =
            (finSum (fun i : Fin m' => f ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩) +
              f ⟨m', Nat.lt_succ_of_lt (Nat.lt_succ_self m')⟩) +
            f ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩ := rfl
        rw [hstep, hzero, hlast, Int.zero_add, Int.add_zero]
        congr 1
    rw [hsplit k.val _ hk]
    · have hsub : k.val - (k.val - 1) = 1 := by omega
      simp only [hsub, ↓reduceIte, Int.mul_one]
    · intro j hj
      have hne : k.val - j.val ≠ 1 := by omega
      simp only [hne, ↓reduceIte, Int.mul_zero]

private theorem chowPow_neg_dH_eval {n : Nat} (d : Int) :
    ∀ (m : Nat) (k : Fin (n + 1)),
      chowPow (chowNeg (chowSmul d (chowH n))) m k =
        if k.val = m then (-d) ^ m else 0 := by
  intro m
  induction m with
  | zero =>
    intro k
    simp only [chowPow, chowOne, Int.pow_zero]
  | succ m ih =>
    intro k
    simp only [chowPow]
    have heq : chowNeg (chowSmul d (chowH n)) = chowSmul (-d) (chowH n) := by
      funext i
      simp only [chowNeg, chowSmul, Int.neg_mul]
    rw [heq]
    rcases Decidable.em (k.val = 0) with hk0 | hk0
    · have hk : k = ⟨0, Nat.succ_pos n⟩ := Fin.ext hk0
      rw [hk, (chowMul_dH_eval _ (-d)).1]
      simp
    · have hk1 : 1 ≤ k.val := by omega
      rw [(chowMul_dH_eval _ (-d)).2 k hk1, ← heq, ih ⟨k.val - 1, by omega⟩]
      rcases Decidable.em (k.val = m + 1) with hkm | hkm
      · have h1 : k.val - 1 = m := by omega
        dsimp only
        rw [if_pos h1, if_pos hkm, Int.pow_succ]
      · have h1 : k.val - 1 ≠ m := by omega
        simp only [h1, hkm, ↓reduceIte, Int.zero_mul]

private theorem chowInvOnePlus_dH_eval {n : Nat} (d : Int) (k : Fin (n + 1)) :
    chowInvOnePlus (chowSmul d (chowH n)) k = (-d) ^ k.val := by
  simp only [chowInvOnePlus]
  have hcongr :
      finSum (fun m : Fin (n + 1) => chowPow (chowNeg (chowSmul d (chowH n))) m.val k) =
      finSum (fun m : Fin (n + 1) => if k.val = m.val then (-d) ^ m.val else 0) := by
    apply finSum_congr
    intro m
    exact chowPow_neg_dH_eval d m.val k
  rw [hcongr]
  have hdelta : ∀ (N : Nat) (j : Nat) (hj : j < N) (val : Nat → Int),
      finSum (fun m : Fin N => if j = m.val then val m.val else 0) = val j := by
    intro N j hj val
    induction N with
    | zero => omega
    | succ N ih =>
      simp only [finSum]
      rcases Decidable.em (j = N) with hjm | hjm
      · subst hjm
        have hz : finSum (fun i : Fin j => if j = i.val then val i.val else 0) = 0 :=
          Eq.trans
            (finSum_congr (fun i => by
              have hne : j ≠ i.val := by omega
              simp only [hne, ↓reduceIte]))
            (finSum_zero j)
        rw [hz, Int.zero_add]
        simp
      · have hlt : j < N := by omega
        rw [ih hlt]
        simp only [hjm, ↓reduceIte, Int.add_zero]
  exact hdelta (n + 1) k.val k.isLt (fun m => (-d) ^ m)

private theorem chernFulton_P2_eval (d : Int) :
    chernFultonHypersurface 2 d ⟨0, by decide⟩ = 0 ∧
    chernFultonHypersurface 2 d ⟨1, by decide⟩ = d ∧
    chernFultonHypersurface 2 d ⟨2, by decide⟩ = d * (3 - d) := by
  have ⟨t0, t1, _⟩ := chernTPn_2_eval
  have h0 : chernFultonHypersurface 2 d ⟨0, by decide⟩ = 0 := by
    exact (chowMul_dH_eval _ d).1
  have h1 : chernFultonHypersurface 2 d ⟨1, by decide⟩ = d := by
    simp only [chernFultonHypersurface]
    rw [(chowMul_dH_eval _ d).2 ⟨1, by decide⟩ (by decide)]
    simp only [chowMul, finSum, Nat.reduceSub, Int.zero_add]
    rw [t0, chowInvOnePlus_dH_eval d ⟨0, by decide⟩]
    simp
  have h2 : chernFultonHypersurface 2 d ⟨2, by decide⟩ = d * (3 - d) := by
    simp only [chernFultonHypersurface]
    rw [(chowMul_dH_eval _ d).2 ⟨2, by decide⟩ (by decide)]
    simp only [chowMul, finSum, Nat.reduceSub, Int.zero_add]
    rw [t0, t1, chowInvOnePlus_dH_eval d ⟨1, by decide⟩, chowInvOnePlus_dH_eval d ⟨0, by decide⟩]
    simp only [Int.pow_zero, Int.pow_succ, Int.one_mul, Int.mul_one]
    rw [Int.add_mul, Int.mul_sub, Int.neg_mul, Int.mul_comm 3 d]
    omega
  exact ⟨h0, h1, h2⟩

private theorem chernFulton_P3_eval (d : Int) :
    chernFultonHypersurface 3 d ⟨0, by decide⟩ = 0 ∧
    chernFultonHypersurface 3 d ⟨1, by decide⟩ = d ∧
    chernFultonHypersurface 3 d ⟨2, by decide⟩ = d * (4 - d) ∧
    chernFultonHypersurface 3 d ⟨3, by decide⟩ = d * (d * d - 4 * d + 6) := by
  have ⟨t0, t1, t2, _⟩ := chernTPn_3_eval
  have h0 : chernFultonHypersurface 3 d ⟨0, by decide⟩ = 0 := by
    exact (chowMul_dH_eval _ d).1
  have h1 : chernFultonHypersurface 3 d ⟨1, by decide⟩ = d := by
    simp only [chernFultonHypersurface]
    rw [(chowMul_dH_eval _ d).2 ⟨1, by decide⟩ (by decide)]
    simp only [chowMul, finSum, Nat.reduceSub, Int.zero_add]
    rw [t0, chowInvOnePlus_dH_eval d ⟨0, by decide⟩]
    simp
  have h2 : chernFultonHypersurface 3 d ⟨2, by decide⟩ = d * (4 - d) := by
    simp only [chernFultonHypersurface]
    rw [(chowMul_dH_eval _ d).2 ⟨2, by decide⟩ (by decide)]
    simp only [chowMul, finSum, Nat.reduceSub, Int.zero_add]
    rw [t0, t1, chowInvOnePlus_dH_eval d ⟨1, by decide⟩, chowInvOnePlus_dH_eval d ⟨0, by decide⟩]
    simp only [Int.pow_zero, Int.pow_succ, Int.one_mul, Int.mul_one]
    rw [Int.add_mul, Int.mul_sub, Int.neg_mul, Int.mul_comm 4 d]
    omega
  have h3 : chernFultonHypersurface 3 d ⟨3, by decide⟩ = d * (d * d - 4 * d + 6) := by
    simp only [chernFultonHypersurface]
    rw [(chowMul_dH_eval _ d).2 ⟨3, by decide⟩ (by decide)]
    simp only [chowMul, finSum, Nat.reduceSub, Int.zero_add]
    rw [t0, t1, t2,
        chowInvOnePlus_dH_eval d ⟨2, by decide⟩,
        chowInvOnePlus_dH_eval d ⟨1, by decide⟩,
        chowInvOnePlus_dH_eval d ⟨0, by decide⟩]
    simp only [Int.pow_zero, Int.pow_succ, Int.one_mul, Int.mul_one,
      Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.add_mul, Int.mul_add, Int.mul_sub]
    have hc1 : 6 * d = d * 6 := Int.mul_comm 6 d
    have hc2 : 4 * d * d = d * (4 * d) := Int.mul_comm (4 * d) d
    have hc3 : d * d * d = d * (d * d) := Int.mul_assoc d d d
    omega
  exact ⟨h0, h1, h2, h3⟩

/-! ### Private Proof Helpers: Pillar 3 (`A*(Bl_p(ℙ²))` & Projection Formula) -/

private theorem blMul_assoc (x y z : ChowBlP2) :
    blMul (blMul x y) z = blMul x (blMul y z) := by
  rcases x with ⟨x0, xH, xE, xpt⟩
  rcases y with ⟨y0, yH, yE, ypt⟩
  rcases z with ⟨z0, zH, zE, zpt⟩
  simp only [blMul, ChowBlP2.mk.injEq]
  refine ⟨Int.mul_assoc _ _ _, ?_, ?_, ?_⟩
  · simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    omega
  · simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    omega
  · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have h1 : xpt * y0 * z0 = xpt * (y0 * z0) := Int.mul_assoc xpt y0 z0
    have h2 : xH * yH * z0 = xH * (yH * z0) := Int.mul_assoc xH yH z0
    have h3 : xE * yE * z0 = xE * (yE * z0) := Int.mul_assoc xE yE z0
    have h4 : xH * y0 * zH = xH * (y0 * zH) := Int.mul_assoc xH y0 zH
    have h5 : xE * y0 * zE = xE * (y0 * zE) := Int.mul_assoc xE y0 zE
    omega

private theorem blMul_comm (x y : ChowBlP2) :
    blMul x y = blMul y x := by
  rcases x with ⟨x0, xH, xE, xpt⟩
  rcases y with ⟨y0, yH, yE, ypt⟩
  simp only [blMul, ChowBlP2.mk.injEq]
  refine ⟨Int.mul_comm _ _, ?_, ?_, ?_⟩
  · rw [Int.mul_comm x0 yH, Int.mul_comm xH y0]; omega
  · rw [Int.mul_comm x0 yE, Int.mul_comm xE y0]; omega
  · rw [Int.mul_comm x0 ypt, Int.mul_comm xpt y0, Int.mul_comm xH yH, Int.mul_comm xE yE]; omega

private theorem blMul_add_right (x y z : ChowBlP2) :
    blMul x (blAdd y z) = blAdd (blMul x y) (blMul x z) := by
  rcases x with ⟨x0, xH, xE, xpt⟩
  rcases y with ⟨y0, yH, yE, ypt⟩
  rcases z with ⟨z0, zH, zE, zpt⟩
  simp only [blMul, blAdd, ChowBlP2.mk.injEq, Int.mul_add]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> omega

private theorem blMul_inv_one_plus (x : ChowBlP2) (hx : x.c0 = 0) :
    blMul (blAdd blOne x) (blInvOnePlus x) = blOne := by
  rcases x with ⟨x0, xH, xE, xpt⟩
  dsimp at hx
  subst hx
  simp only [blInvOnePlus, blAdd, blSub, blMul, blOne, ChowBlP2.mk.injEq,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one, Int.one_mul,
    Int.sub_zero, Int.zero_sub, Int.mul_neg]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> omega

private theorem blPullback_mul (a b : ChowPn 2) :
    blPullback (chowMul a b) = blMul (blPullback a) (blPullback b) := by
  simp only [blPullback, blMul, chowMul, finSum, ChowBlP2.mk.injEq,
    Nat.reduceSub, Int.zero_add, Int.mul_zero, Int.zero_mul, Int.sub_zero]
  refine ⟨trivial, trivial, trivial, ?_⟩
  omega

private theorem blPushforward_proj (a : ChowPn 2) (x : ChowBlP2) :
    blPushforward (blMul (blPullback a) x) = chowMul a (blPushforward x) := by
  rcases x with ⟨x0, xH, xE, xpt⟩
  funext i
  rcases i with ⟨v, hv⟩
  match v with
  | 0 =>
    simp [blPushforward, blMul, blPullback, chowMul, finSum]
  | 1 =>
    simp only [blPushforward, blMul, blPullback, chowMul, finSum, Int.zero_add]
  | 2 =>
    simp only [blPushforward, blMul, blPullback, chowMul, finSum,
      Nat.reduceSub, Int.zero_add, Int.zero_mul, Int.sub_zero]
    omega

/-! ### Private Proof Helpers: Pillar 4 (Question 2 — Exact Push-Forward Discrepancy) -/

private theorem chernFulton_reducedTotalTransform (d r : Int) :
    chernFultonDivBlP2 (reducedTotalTransform d r) =
      ⟨0, d, -(r - 1), d * (3 - d) + (r - 1) * (r - 2)⟩ := by
  simp only [chernFultonDivBlP2, reducedTotalTransform, chernTBlP2, blInvOnePlus,
    blAdd, blSub, blMul, blOne, ChowBlP2.mk.injEq,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one, Int.one_mul,
    Int.sub_zero, Int.zero_sub, Int.neg_neg]
  refine ⟨trivial, trivial, trivial, ?_⟩
  have h1 : (-d + 3) * d = d * (3 - d) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_comm 3 d, Int.neg_mul]
    omega
  have h2 : (r - 1 + -1) * -(r - 1) = -((r - 1) * (r - 2)) := by
    have ha : r - 1 + -1 = r - 2 := by omega
    rw [ha, Int.mul_neg, Int.mul_comm (r - 2) (r - 1)]
  rw [h1, h2]
  omega

private theorem pushforward_curve_diff (d r : Int) :
    chowSub (blPushforward (chernFultonDivBlP2 (reducedTotalTransform d r)))
      (chernFultonHypersurface 2 d) = ptClassP2 ((r - 1) * (r - 2)) := by
  rw [chernFulton_reducedTotalTransform]
  have ⟨h0, h1, h2⟩ := chernFulton_P2_eval d
  funext i
  rcases i with ⟨v, hv⟩
  match v with
  | 0 =>
    simp only [chowSub, blPushforward, ptClassP2]
    rw [h0]
    simp
  | 1 =>
    simp only [chowSub, blPushforward, ptClassP2]
    rw [h1]
    simp
  | 2 =>
    simp only [chowSub, blPushforward, ptClassP2]
    rw [h2]
    simp only [↓reduceIte]
    omega

private theorem pushforward_open_diff (d r : Int) :
    chowSub
      (blPushforward (blSub chernTBlP2 (chernFultonDivBlP2 (reducedTotalTransform d r))))
      (chowSub (chernTPn 2) (chernFultonHypersurface 2 d)) =
      ptClassP2 (1 - (r - 1) * (r - 2)) := by
  rw [chernFulton_reducedTotalTransform]
  have ⟨h0, h1, h2⟩ := chernFulton_P2_eval d
  have ⟨t0, t1, t2⟩ := chernTPn_2_eval
  funext i
  rcases i with ⟨v, hv⟩
  match v with
  | 0 =>
    simp only [chowSub, blPushforward, blSub, chernTBlP2, ptClassP2]
    rw [t0, h0]
    simp
  | 1 =>
    simp only [chowSub, blPushforward, blSub, chernTBlP2, ptClassP2]
    rw [t1, h1]
    simp
  | 2 =>
    simp only [chowSub, blPushforward, blSub, chernTBlP2, ptClassP2]
    rw [t2, h2]
    simp only [↓reduceIte]
    omega

private theorem consec_prod_ne_one (r : Int) : (r - 1) * (r - 2) ≠ 1 := by
  intro h
  rcases Decidable.em (3 ≤ r) with hge | hge
  · have hmul : 2 * 1 ≤ (r - 1) * (r - 2) := by
      have h1 : 0 ≤ (r - 1) - 2 := by omega
      have h2 : 0 ≤ (r - 2) - 1 := by omega
      have h3 : 0 ≤ ((r - 1) - 2) * ((r - 2) - 1) := Int.mul_nonneg h1 h2
      have hexp : ((r - 1) - 2) * ((r - 2) - 1) = (r - 1) * (r - 2) - (r - 1) - 2 * (r - 2) + 2 := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_one]
        omega
      omega
    omega
  · rcases Decidable.em (r ≤ 0) with hle | hle
    · have h1 : 0 ≤ -r := by omega
      have h2 : 0 ≤ -(r - 1) := by omega
      have h3 : 0 ≤ (-r) * (-(r - 1)) := Int.mul_nonneg h1 h2
      have hexp : (-r) * (-(r - 1)) = (r - 1) * (r - 2) - 2 + 2 * r := by
        simp only [Int.neg_mul, Int.mul_neg, Int.sub_mul, Int.mul_sub, Int.mul_one]
        have hc : r * 2 = 2 * r := Int.mul_comm r 2
        omega
      omega
    · have hcases : r = 1 ∨ r = 2 := by omega
      rcases hcases with rfl | rfl <;> omega

private theorem plane_point_product (a : ChowPn 2) (ha : a ⟨0, by decide⟩ = 1) :
    chowMul a (chowMul (chowH 2) (chowH 2)) = ptClassP2 1 := by
  funext i
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => simp [chowMul, chowH, ptClassP2, finSum]
  | 1 => simp [chowMul, chowH, ptClassP2, finSum]
  | 2 => simp [chowMul, chowH, ptClassP2, finSum]; exact ha

private theorem plane_point_class : chernFultonPoint = ptClassP2 1 := by
  apply plane_point_product
  decide

theorem OMA.solution : type_of% @OMA.S_mo_331117.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a b c
    refine ⟨?_, ?_, ?_, ?_, chowMul_assoc a b c, chowMul_comm a b,
      chowMul_one_left a, chowMul_add_right a b c, chowMul_inv_one_plus a⟩
    · funext i; simp only [chowAdd]; omega
    · funext i; simp only [chowAdd]; omega
    · funext i; simp only [chowAdd, chowZero]; omega
    · funext i; simp only [chowAdd, chowNeg, chowZero]; omega
  · intro d
    have ⟨h20, h21, h22⟩ := chernFulton_P2_eval d
    have ⟨h30, h31, h32, h33⟩ := chernFulton_P3_eval d
    exact ⟨h20, h21, h22, h30, h31, h32, h33⟩
  · refine ⟨plane_point_class, ?_⟩
    rw [plane_point_class]
    intro h
    have h2 := congrFun h ⟨2, by decide⟩
    revert h2
    decide
  · intro x y z a b
    refine ⟨?_, ?_, ?_, ?_, blMul_assoc x y z, blMul_comm x y, ?_, blMul_add_right x y z,
      blMul_inv_one_plus x, ?_, blPullback_mul a b, ?_, blPushforward_proj a x⟩
    · rcases x with ⟨x0, xH, xE, xpt⟩; rcases y with ⟨y0, yH, yE, ypt⟩; rcases z with ⟨z0, zH, zE, zpt⟩
      simp only [blAdd, ChowBlP2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · rcases x with ⟨x0, xH, xE, xpt⟩; rcases y with ⟨y0, yH, yE, ypt⟩
      simp only [blAdd, ChowBlP2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · rcases x with ⟨x0, xH, xE, xpt⟩
      simp only [blAdd, blZero, ChowBlP2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · rcases x with ⟨x0, xH, xE, xpt⟩
      simp only [blAdd, blNeg, blZero, ChowBlP2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · rcases x with ⟨x0, xH, xE, xpt⟩
      simp only [blMul, blOne, Int.one_mul, Int.zero_mul, Int.add_zero, Int.sub_zero]
    · simp only [blPullback, blAdd, chowAdd, Int.add_zero]
    · funext i; rcases i with ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl
  · refine ⟨rfl, ?_, ?_⟩
    · funext i; rcases i with ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl
    · intro h
      have h2 := congrFun h ⟨2, by decide⟩
      revert h2
      decide
  · intro d r
    have hdiff := pushforward_curve_diff d r
    have hiff :
        blPushforward (chernFultonDivBlP2 (reducedTotalTransform d r)) =
          chernFultonHypersurface 2 d ↔ r = 1 ∨ r = 2 := by
      constructor
      · intro heq
        have h2 := congrFun hdiff ⟨2, by decide⟩
        rw [heq] at h2
        simp only [chowSub, ptClassP2, ↓reduceIte] at h2
        have hprod : (r - 1) * (r - 2) = 0 := by omega
        rcases Int.mul_eq_zero.mp hprod with h1 | h2
        · left; omega
        · right; omega
      · intro hr
        have hprod : (r - 1) * (r - 2) = 0 := by
          rcases hr with rfl | rfl <;> decide
        funext i
        have hi := congrFun hdiff i
        rw [hprod] at hi
        simp only [chowSub, ptClassP2] at hi
        rcases Decidable.em (i.val = 2) with h2 | h2
        · simp only [h2, ↓reduceIte] at hi; omega
        · simp only [h2, ↓reduceIte] at hi; omega
    have hge3 :
        3 ≤ r →
          blPushforward (chernFultonDivBlP2 (reducedTotalTransform d r)) ≠
            chernFultonHypersurface 2 d := by
      intro hr heq
      have h12 := hiff.mp heq
      omega
    have hopen := pushforward_open_diff d r
    have hopen_ne :
        blPushforward (blSub chernTBlP2 (chernFultonDivBlP2 (reducedTotalTransform d r))) ≠
          chowSub (chernTPn 2) (chernFultonHypersurface 2 d) := by
      intro heq
      have h2 := congrFun hopen ⟨2, by decide⟩
      rw [heq] at h2
      simp only [chowSub, ptClassP2, ↓reduceIte] at h2
      have h1 : (r - 1) * (r - 2) = 1 := by omega
      exact consec_prod_ne_one r h1
    exact ⟨hdiff, hiff, hge3, hopen, hopen_ne⟩

