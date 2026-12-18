import OMAStatements.S_mo_106717

/-!
# Proof of mo-106717
*Sarkar's Maslov index formula*

Pure `Mathlib.Init` (`[propext, Classical.choice, Quot.sound]`).
-/

namespace OMA.S_mo_106717

private theorem dec_em (P : Prop) [Decidable P] : P ∨ ¬ P :=
  if h : P then Or.inl h else Or.inr h

/-! ### Section 1: Part 1 — 4-Direction Perturbation Pairing -/

private theorem fourShiftSum_eq (c : LocalCrossing) :
    c.fourShiftSum = c.s * (c.aL + c.aR) * (c.bB + c.bT) := by
  unfold LocalCrossing.fourShiftSum LocalCrossing.shift4
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
  omega

private theorem fourShiftSum_swap (c : LocalCrossing) :
    c.swap.fourShiftSum = -c.fourShiftSum := by
  rw [fourShiftSum_eq, fourShiftSum_eq]
  unfold LocalCrossing.swap
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (c.bB + c.bT) (c.aL + c.aR)]

private theorem fourShiftSum_interior (s a b : Int) :
    (⟨s, a, a, b, b⟩ : LocalCrossing).fourShiftSum = 4 * (s * a * b) := by
  rw [fourShiftSum_eq]
  dsimp only
  have ha : a + a = 2 * a := by omega
  have hb : b + b = 2 * b := by omega
  rw [ha, hb]
  calc
    s * (2 * a) * (2 * b) = (2 * (s * a)) * (2 * b) := by
      rw [← Int.mul_assoc s 2 a, Int.mul_comm s 2, Int.mul_assoc 2 s a]
    _ = 2 * ((2 * (s * a)) * b) := by
      rw [← Int.mul_assoc (2 * (s * a)) 2 b, Int.mul_comm (2 * (s * a)) 2, Int.mul_assoc]
    _ = (2 * 2) * (s * a * b) := by
      rw [Int.mul_assoc 2 (s * a) b, ← Int.mul_assoc 2 2 (s * a * b)]
    _ = 4 * (s * a * b) := rfl

private theorem fourShiftSum_corner (s : Int) (hs : s = 1 ∨ s = -1) :
    (⟨s, 1, 0, 0, 1⟩ : LocalCrossing).fourShiftSum = s ∧
    (⟨s, 1, 0, 0, 1⟩ : LocalCrossing).fourShiftSum ≠ 0 := by
  rw [fourShiftSum_eq]
  dsimp only
  have h : s * (1 + 0) * (0 + 1) = s := by
    rw [Int.add_zero, Int.zero_add, Int.mul_one, Int.mul_one]
  rw [h]
  exact ⟨rfl, by rcases hs with rfl | rfl <;> omega⟩

private theorem part1_proof : Part1FourShiftPairing :=
  ⟨fourShiftSum_eq, fourShiftSum_swap, fourShiftSum_interior, fourShiftSum_corner⟩

/-! ### Section 2: Part 2 — Exact Telescoping Stokes Identity -/

private theorem strip_partial_sum {m : Nat} (hm : 1 ≤ m) (D : StripDomain m) :
    ∀ (k : Nat) (hk : k < m),
      sumFin (k + 1) (fun i =>
        (D.crossingAt ⟨i.val, Nat.lt_trans i.isLt (Nat.succ_lt_succ hk)⟩).fourShiftSum) =
      (D.mTop ⟨0, Nat.zero_lt_succ (m + 1)⟩ + D.mBot ⟨0, Nat.zero_lt_succ (m + 1)⟩) +
      (D.mTop ⟨1, by omega⟩ + D.mBot ⟨1, by omega⟩) -
      2 * (D.mTop ⟨k + 1, by omega⟩ + D.mBot ⟨k + 1, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [sumFin, Int.zero_add]
    rw [fourShiftSum_eq]
    unfold StripDomain.crossingAt
    dsimp only
    have h0m : ¬ (0 = m) := by omega
    simp only [↓reduceIte, h0m, Int.zero_add, Int.one_mul, Nat.zero_add]
    omega
  | succ j ih =>
    intro hk
    have hj : j < m := Nat.lt_of_succ_lt hk
    change sumFin (j + 1) (fun i =>
        (D.crossingAt ⟨i.val, Nat.lt_trans i.isLt (Nat.succ_lt_succ hj)⟩).fourShiftSum) +
      (D.crossingAt ⟨j + 1, Nat.lt_trans hk (Nat.lt_succ_self m)⟩).fourShiftSum = _
    rw [ih hj, fourShiftSum_eq]
    unfold StripDomain.crossingAt
    dsimp only
    have hne0 : ¬ (j + 1 = 0) := by omega
    have hnem : ¬ (j + 1 = m) := by omega
    simp only [hne0, hnem, ↓reduceIte, Int.one_mul]
    have h2 : (1 : Int) + 1 = 2 := rfl
    rw [h2, Int.mul_add]
    omega

private theorem part2_proof : Part2TelescopingStokes := by
  intro m hm D
  unfold StripDomain.chainPairing4 StripDomain.pointMeasure4
  cases m with
  | zero => omega
  | succ m' =>
    change sumFin (m' + 1) (fun i =>
        (D.crossingAt ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (m' + 1))⟩).fourShiftSum) +
      (D.crossingAt ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩).fourShiftSum = _
    have hpre := strip_partial_sum hm D m' (Nat.lt_succ_self m')
    rw [hpre, fourShiftSum_eq]
    unfold StripDomain.crossingAt
    dsimp only
    have hne0 : ¬ (m' + 1 = 0) := by omega
    simp only [hne0, ↓reduceIte, Int.add_zero, Int.one_mul, Nat.zero_add]
    omega

/-! ### Section 3: Part 3 — Cyclic Invariance of Sarkar's Maslov Index Formula -/

private theorem sumFin_congr : ∀ {k : Nat} {f g : Fin k → Int},
    (∀ i : Fin k, f i = g i) → sumFin k f = sumFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [sumFin]
    have h1 := sumFin_congr (k := k)
      (f := fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)
      (g := fun i => g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)
      (fun i => h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)
    rw [h1, h ⟨k, Nat.lt_succ_self k⟩]

private theorem sumFin_add : ∀ {k : Nat} (f g : Fin k → Int),
    sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add (k := k)]
    omega

private theorem sumFin_neg : ∀ {k : Nat} (f : Fin k → Int),
    sumFin k (fun i => -f i) = -sumFin k f
  | 0, _ => rfl
  | k + 1, f => by
    simp only [sumFin]
    rw [sumFin_neg (k := k)]
    omega

private theorem sumFin_zero : ∀ {k : Nat}, sumFin k (fun _ => 0) = 0
  | 0 => rfl
  | k + 1 => by
    simp only [sumFin]
    rw [sumFin_zero (k := k)]
    rfl

private theorem sumFin_const : ∀ (k : Nat) (c : Int),
    sumFin k (fun _ => c) = (k : Int) * c
  | 0, c => by
    simp only [sumFin]
    exact (Int.zero_mul c).symm
  | k + 1, c => by
    simp only [sumFin]
    rw [sumFin_const k c]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk, Int.add_mul, Int.one_mul]

private theorem sumFin_eq_of_eq {k1 k2 : Nat} (h : k1 = k2)
    (f1 : Fin k1 → Int) (f2 : Fin k2 → Int)
    (hf : ∀ (i : Nat) (h1 : i < k1) (h2 : i < k2), f1 ⟨i, h1⟩ = f2 ⟨i, h2⟩) :
    sumFin k1 f1 = sumFin k2 f2 := by
  cases h
  exact sumFin_congr (fun i => hf i.val i.isLt i.isLt)

private theorem sumFin_succ_left : ∀ (k : Nat) (f : Fin (k + 1) → Int),
    sumFin (k + 1) f =
      f ⟨0, Nat.zero_lt_succ k⟩ +
      sumFin k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  | 0, f => by
    simp only [sumFin]
    omega
  | k + 1, f => by
    have hL : sumFin (k + 2) f =
        sumFin (k + 1) (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (k + 1))⟩) +
        f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
    rw [hL, sumFin_succ_left k (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (k + 1))⟩)]
    have hR : sumFin (k + 1) (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        sumFin k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_trans i.isLt (Nat.lt_succ_self k))⟩) +
        f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
    rw [hR]
    dsimp only
    omega

private theorem cycAdd_zero (n : Nat) (hn : 0 < n) (r : Fin n) :
    cycAdd n hn r 0 = r := by
  apply Fin.ext
  simp only [cycAdd, Nat.add_zero, Nat.mod_eq_of_lt r.isLt]

private theorem cycAdd_add (n : Nat) (hn : 0 < n) (r : Fin n) (a b : Nat) :
    cycAdd n hn (cycAdd n hn r a) b = cycAdd n hn r (a + b) := by
  apply Fin.ext
  simp only [cycAdd]
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem cycAdd_n (n : Nat) (hn : 0 < n) (r : Fin n) :
    cycAdd n hn r n = r := by
  apply Fin.ext
  simp only [cycAdd, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]

private theorem cycPrev_cycNext (n : Nat) (hn : 0 < n) (r : Fin n) :
    cycPrev n hn (cycNext n hn r) = r := by
  unfold cycPrev cycNext
  rw [cycAdd_add]
  have h1 : 1 + (n - 1) = n := by omega
  rw [h1, cycAdd_n]

private theorem sumFin_cycNext (n : Nat) (hn : 0 < n) (f : Fin n → Int) :
    sumFin n (fun j => f (cycNext n hn j)) = sumFin n f := by
  cases n with
  | zero => omega
  | succ m =>
    have hR := sumFin_succ_left m f
    rw [hR]
    simp only [sumFin]
    have hlast : cycNext (m + 1) hn ⟨m, Nat.lt_succ_self m⟩ = ⟨0, Nat.zero_lt_succ m⟩ := by
      apply Fin.ext
      simp only [cycNext, cycAdd, Nat.mod_self]
    rw [hlast]
    have hbody :
        sumFin m (fun i => f (cycNext (m + 1) hn ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩)) =
        sumFin m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      apply sumFin_congr
      intro i
      have heq : cycNext (m + 1) hn ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩ =
          ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
        apply Fin.ext
        simp only [cycNext, cycAdd, Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
      rw [heq]
    rw [hbody]
    omega

private theorem sumFin_cycShift (n : Nat) (hn : 0 < n) (k : Nat) (f : Fin n → Int) :
    sumFin n (fun j => f (cycAdd n hn j k)) = sumFin n f := by
  induction k with
  | zero =>
    apply sumFin_congr
    intro j
    rw [cycAdd_zero]
  | succ k ih =>
    have hstep : sumFin n (fun j => f (cycAdd n hn j (k + 1))) =
        sumFin n (fun j => f (cycAdd n hn (cycNext n hn j) k)) := by
      apply sumFin_congr
      intro j
      unfold cycNext
      rw [cycAdd_add, Nat.add_comm 1 k]
    rw [hstep, sumFin_cycNext n hn (fun j => f (cycAdd n hn j k)), ih]

private theorem sumFin_cycFrom (n : Nat) (hn : 0 < n) (r : Fin n) (f : Fin n → Int) :
    sumFin n (fun j => f (cycAdd n hn r j.val)) = sumFin n f := by
  have hcomm : sumFin n (fun j => f (cycAdd n hn r j.val)) =
      sumFin n (fun j => f (cycAdd n hn j r.val)) := by
    apply sumFin_congr
    intro j
    have heq : cycAdd n hn r j.val = cycAdd n hn j r.val := by
      apply Fin.ext
      simp only [cycAdd, Nat.add_comm]
    rw [heq]
  rw [hcomm, sumFin_cycShift]

private theorem pair4_diag_zero {n : Nat} {hn : 0 < n} {D : NGonBoundaryData n}
    (hV : D.Valid hn) (i : Fin n) : D.pair4 i i = 0 := by
  have h := hV.1 i i
  omega

private theorem orderedPairSum4_split_first {n : Nat} (hn : 2 ≤ n) (D : NGonBoundaryData n)
    (r : Fin n) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
    let m : Nat := n - 2
    D.orderedPairSum4 h0 r =
      sumFin m (fun b => D.pair4 (cycAdd n h0 r (b.val + 2)) (cycAdd n h0 r 1)) +
      sumFin m (fun a =>
        sumFin m (fun b =>
          if a.val < b.val then
            D.pair4 (cycAdd n h0 r (b.val + 2)) (cycAdd n h0 r (a.val + 2))
          else 0)) := by
  intro h0 m
  unfold NGonBoundaryData.orderedPairSum4
  have hnm : n - 1 = m + 1 := by omega
  rw [sumFin_eq_of_eq hnm _ (fun a =>
    sumFin (m + 1) (fun b =>
      if a.val < b.val then
        D.pair4 (cycAdd n h0 r (b.val + 1)) (cycAdd n h0 r (a.val + 1))
      else 0)) (fun i h1 h2 =>
        sumFin_eq_of_eq hnm _ _ (fun j _ _ => rfl))]
  rw [sumFin_succ_left]
  have hfirst :
      sumFin (m + 1) (fun b =>
        if (0 : Nat) < b.val then
          D.pair4 (cycAdd n h0 r (b.val + 1)) (cycAdd n h0 r (0 + 1))
        else 0) =
      sumFin m (fun b => D.pair4 (cycAdd n h0 r (b.val + 2)) (cycAdd n h0 r 1)) := by
    rw [sumFin_succ_left]
    simp only [Nat.lt_irrefl, ↓reduceIte, Int.zero_add]
    apply sumFin_congr
    intro b
    have hb : 0 < b.val + 1 := Nat.zero_lt_succ b.val
    simp only [hb, ↓reduceIte]
  have hrest :
      sumFin m (fun a =>
        sumFin (m + 1) (fun b =>
          if a.val + 1 < b.val then
            D.pair4 (cycAdd n h0 r (b.val + 1)) (cycAdd n h0 r (a.val + 1 + 1))
          else 0)) =
      sumFin m (fun a =>
        sumFin m (fun b =>
          if a.val < b.val then
            D.pair4 (cycAdd n h0 r (b.val + 2)) (cycAdd n h0 r (a.val + 2))
          else 0)) := by
    apply sumFin_congr
    intro a
    rw [sumFin_succ_left]
    have ha0 : ¬ (a.val + 1 < 0) := by omega
    simp only [ha0, ↓reduceIte, Int.zero_add]
    apply sumFin_congr
    intro b
    have hiff : (a.val + 1 < b.val + 1) ↔ (a.val < b.val) := by omega
    rcases dec_em (a.val < b.val) with h | h
    · have h' : a.val + 1 < b.val + 1 := hiff.mpr h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ (a.val + 1 < b.val + 1) := fun hc => h (hiff.mp hc)
      simp only [h, h', ↓reduceIte]
  rw [hfirst, hrest]

private theorem orderedPairSum4_split_last {n : Nat} (hn : 2 ≤ n) (D : NGonBoundaryData n)
    (r : Fin n) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
    let m : Nat := n - 2
    D.orderedPairSum4 h0 (cycNext n h0 r) =
      sumFin m (fun a =>
        sumFin m (fun b =>
          if a.val < b.val then
            D.pair4 (cycAdd n h0 r (b.val + 2)) (cycAdd n h0 r (a.val + 2))
          else 0)) +
      sumFin m (fun a => D.pair4 r (cycAdd n h0 r (a.val + 2))) := by
  intro h0 m
  unfold NGonBoundaryData.orderedPairSum4
  have hnm : n - 1 = m + 1 := by omega
  rw [sumFin_eq_of_eq hnm _ (fun a =>
    sumFin (m + 1) (fun b =>
      if a.val < b.val then
        D.pair4 (cycAdd n h0 (cycNext n h0 r) (b.val + 1))
          (cycAdd n h0 (cycNext n h0 r) (a.val + 1))
      else 0)) (fun i h1 h2 =>
        sumFin_eq_of_eq hnm _ _ (fun j _ _ => rfl))]
  change sumFin m (fun a =>
      sumFin (m + 1) (fun b =>
        if a.val < b.val then
          D.pair4 (cycAdd n h0 (cycNext n h0 r) (b.val + 1))
            (cycAdd n h0 (cycNext n h0 r) (a.val + 1))
        else 0)) +
    sumFin (m + 1) (fun b =>
      if m < b.val then
        D.pair4 (cycAdd n h0 (cycNext n h0 r) (b.val + 1))
          (cycAdd n h0 (cycNext n h0 r) (m + 1))
      else 0) = _
  have hlast_zero :
      sumFin (m + 1) (fun b =>
        if m < b.val then
          D.pair4 (cycAdd n h0 (cycNext n h0 r) (b.val + 1))
            (cycAdd n h0 (cycNext n h0 r) (m + 1))
        else 0) = 0 := by
    refine (sumFin_congr fun b => ?_).trans sumFin_zero
    have hb : ¬ (m < b.val) := by omega
    simp only [hb, ↓reduceIte]
  rw [hlast_zero, Int.add_zero]
  have hinner :
      sumFin m (fun a =>
        sumFin (m + 1) (fun b =>
          if a.val < b.val then
            D.pair4 (cycAdd n h0 (cycNext n h0 r) (b.val + 1))
              (cycAdd n h0 (cycNext n h0 r) (a.val + 1))
          else 0)) =
      sumFin m (fun a =>
        sumFin m (fun b =>
          if a.val < b.val then
            D.pair4 (cycAdd n h0 r (b.val + 2)) (cycAdd n h0 r (a.val + 2))
          else 0) +
        D.pair4 r (cycAdd n h0 r (a.val + 2))) := by
    apply sumFin_congr
    intro a
    simp only [sumFin]
    have ham : a.val < m := a.isLt
    simp only [ham, ↓reduceIte]
    have hshift : ∀ k : Nat, cycAdd n h0 (cycNext n h0 r) (k + 1) = cycAdd n h0 r (k + 2) := by
      intro k
      unfold cycNext
      rw [cycAdd_add]
      have hk : 1 + (k + 1) = k + 2 := by omega
      rw [hk]
    have hwrap : cycAdd n h0 (cycNext n h0 r) (m + 1) = r := by
      unfold cycNext
      rw [cycAdd_add]
      have hmn : 1 + (m + 1) = n := by omega
      rw [hmn, cycAdd_n]
    rw [hwrap, hshift a.val]
    have hbody :
        sumFin m (fun b =>
          if a.val < b.val then
            D.pair4 (cycAdd n h0 (cycNext n h0 r) (b.val + 1))
              (cycAdd n h0 r (a.val + 2))
          else 0) =
        sumFin m (fun b =>
          if a.val < b.val then
            D.pair4 (cycAdd n h0 r (b.val + 2)) (cycAdd n h0 r (a.val + 2))
          else 0) := by
      apply sumFin_congr
      intro b
      rw [hshift b.val]
    rw [hbody]
  rw [hinner, sumFin_add]

private theorem sumFin_tail_from2 {n : Nat} (hn : 2 ≤ n) (r : Fin n) (f : Fin n → Int) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
    sumFin n f = f r + f (cycAdd n h0 r 1) +
      sumFin (n - 2) (fun k => f (cycAdd n h0 r (k.val + 2))) := by
  intro h0
  rw [← sumFin_cycFrom n h0 r f]
  have hsplit : n = (n - 2) + 2 := by omega
  generalize hm : n - 2 = m
  have hn' : n = m + 2 := by omega
  have h1 : sumFin n (fun j => f (cycAdd n h0 r j.val)) =
      sumFin (m + 2) (fun j => f (cycAdd n h0 r j.val)) :=
    sumFin_eq_of_eq hn' _ _ (fun _ _ _ => rfl)
  rw [h1]
  rw [sumFin_succ_left (m + 1), sumFin_succ_left m]
  simp only [cycAdd_zero, Nat.zero_add]
  have h2 : sumFin m (fun i => f (cycAdd n h0 r (i.val + 1 + 1))) =
      sumFin m (fun k => f (cycAdd n h0 r (k.val + 2))) := rfl
  rw [h2]
  omega

private theorem sarkar_cycNext_inv (n : Nat) (hn : 2 ≤ n) (D : NGonBoundaryData n)
    (hV : D.Valid (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)) (r : Fin n) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
    D.sarkarMaslov4 h0 (cycNext n h0 r) = D.sarkarMaslov4 h0 r := by
  intro h0
  unfold NGonBoundaryData.sarkarMaslov4
  rw [cycPrev_cycNext]
  have h1 := orderedPairSum4_split_first hn D r
  have h2 := orderedPairSum4_split_last hn D r
  dsimp only at h1 h2
  have hSt0 := hV.2 r
  have hSt1 := hV.2 (cycNext n h0 r)
  rw [cycPrev_cycNext] at hSt1
  have hTail0 := sumFin_tail_from2 hn r (fun j => D.pair4 r j)
  have hTail1 := sumFin_tail_from2 hn r (fun j => D.pair4 (cycNext n h0 r) j)
  dsimp only at hTail0 hTail1
  have hd0 : D.pair4 r r = 0 := pair4_diag_zero hV r
  have hd1 : D.pair4 (cycNext n h0 r) (cycAdd n h0 r 1) = 0 := pair4_diag_zero hV (cycNext n h0 r)
  have hskew01 : D.pair4 (cycNext n h0 r) r = -D.pair4 r (cycAdd n h0 r 1) := hV.1 (cycNext n h0 r) r
  have hnegTail :
      sumFin (n - 2) (fun b => D.pair4 (cycAdd n h0 r (b.val + 2)) (cycAdd n h0 r 1)) =
      -sumFin (n - 2) (fun b => D.pair4 (cycNext n h0 r) (cycAdd n h0 r (b.val + 2))) := by
    rw [← sumFin_neg]
    apply sumFin_congr
    intro b
    have hsk := hV.1 (cycAdd n h0 r (b.val + 2)) (cycNext n h0 r)
    exact hsk
  omega

private theorem sarkar_cycAdd_inv (n : Nat) (hn : 2 ≤ n) (D : NGonBoundaryData n)
    (hV : D.Valid (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)) (r : Fin n) (k : Nat) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
    D.sarkarMaslov4 h0 (cycAdd n h0 r k) = D.sarkarMaslov4 h0 r := by
  intro h0
  induction k with
  | zero => rw [cycAdd_zero]
  | succ k ih =>
    have hnext : cycAdd n h0 r (k + 1) = cycNext n h0 (cycAdd n h0 r k) := by
      unfold cycNext
      rw [cycAdd_add]
    rw [hnext, sarkar_cycNext_inv n hn D hV, ih]

private theorem sarkar_full_cyc_inv (n : Nat) (hn : 2 ≤ n) (D : NGonBoundaryData n)
    (hV : D.Valid (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)) (r1 r2 : Fin n) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
    D.sarkarMaslov4 h0 r1 = D.sarkarMaslov4 h0 r2 := by
  intro h0
  have h1 : cycAdd n h0 ⟨0, h0⟩ r1.val = r1 := by
    apply Fin.ext; simp only [cycAdd, Nat.zero_add, Nat.mod_eq_of_lt r1.isLt]
  have h2 : cycAdd n h0 ⟨0, h0⟩ r2.val = r2 := by
    apply Fin.ext; simp only [cycAdd, Nat.zero_add, Nat.mod_eq_of_lt r2.isLt]
  rw [← h1, ← h2, sarkar_cycAdd_inv n hn D hV, sarkar_cycAdd_inv n hn D hV]

private theorem sarkar_avg_identity (n : Nat) (hn : 2 ≤ n) (D : NGonBoundaryData n)
    (hV : D.Valid (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn)) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
    (n : Int) * D.sarkarMaslov4 h0 ⟨0, h0⟩ =
      sumFin n (fun r => D.sarkarMaslov4 h0 r) := by
  intro h0
  rw [← sumFin_const n (D.sarkarMaslov4 h0 ⟨0, h0⟩)]
  apply sumFin_congr
  intro r
  exact sarkar_full_cyc_inv n hn D hV ⟨0, h0⟩ r

private theorem sarkar_bigon_lipshitz (D : NGonBoundaryData 2) :
    D.sarkarMaslov4 (by decide : 0 < 2) ⟨0, by decide⟩ =
      D.muPt4 ⟨0, by decide⟩ + D.muPt4 ⟨1, by decide⟩ + D.euler4 := by
  unfold NGonBoundaryData.sarkarMaslov4 NGonBoundaryData.orderedPairSum4
  have hp : cycPrev 2 (by decide) ⟨0, by decide⟩ = ⟨1, by decide⟩ := rfl
  rw [hp]
  simp only [sumFin, Nat.lt_irrefl, ↓reduceIte]
  omega

private theorem part3_proof : Part3CyclicInvariance :=
  ⟨sarkar_cycNext_inv, sarkar_full_cyc_inv, sarkar_avg_identity, sarkar_bigon_lipshitz⟩

/-! ### Section 4: Part 4 — Euler Measure Reconciliation & Convex `n`-Gons -/

private theorem euler_elementary_agree (n : Nat) :
    (⟨1, n, 0⟩ : PolygonDomain).lipshitzEuler4 = sarkarEuler4 n := by
  unfold PolygonDomain.lipshitzEuler4 sarkarEuler4
  dsimp only
  omega

private theorem euler_edge_gluing (n1 n2 : Nat) (h1 : 2 ≤ n1) (h2 : 2 ≤ n2) :
    (⟨1, n1 + n2 - 4, 0⟩ : PolygonDomain).lipshitzEuler4 =
      (⟨1, n1, 0⟩ : PolygonDomain).lipshitzEuler4 +
      (⟨1, n2, 0⟩ : PolygonDomain).lipshitzEuler4 := by
  unfold PolygonDomain.lipshitzEuler4
  dsimp only
  omega

private theorem euler_L_shape_witness :
    (⟨1, 5, 1⟩ : PolygonDomain).lipshitzEuler4 =
      3 * (⟨1, 4, 0⟩ : PolygonDomain).lipshitzEuler4 ∧
    sarkarEuler4 (5 + 1) ≠ 3 * (⟨1, 4, 0⟩ : PolygonDomain).lipshitzEuler4 := by
  unfold PolygonDomain.lipshitzEuler4 sarkarEuler4
  dsimp only
  omega

private theorem cycNext_ne_self {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
    cycNext n h0 i ≠ i := by
  intro h0 heq
  have hv := congrArg Fin.val heq
  simp only [cycNext, cycAdd] at hv
  have hi := i.isLt
  rcases dec_em (i.val + 1 < n) with hlast | hlast
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have hEq : i.val + 1 = n := by omega
    rw [hEq, Nat.mod_self] at hv; omega

private theorem cycNext_not_invol {n : Nat} (hn : 3 ≤ n) (i j : Fin n) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 3) hn
    j = cycNext n h0 i → i = cycNext n h0 j → False := by
  intro h0 hj hi
  rw [hj] at hi
  unfold cycNext at hi
  rw [cycAdd_add] at hi
  have hv := congrArg Fin.val hi
  simp only [cycAdd] at hv
  have hilt := i.isLt
  rcases dec_em (i.val + 2 < n) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have h2 : (i.val + 2) % n = i.val + 2 - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2] at hv; omega

private theorem sumFin_single {k : Nat} (idx : Fin k) (v : Int) (f : Fin k → Int)
    (hAt : f idx = v) (hOther : ∀ j : Fin k, j ≠ idx → f j = 0) :
    sumFin k f = v := by
  induction k with
  | zero => exact absurd idx.isLt (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [sumFin]
    rcases dec_em (idx.val = k) with hlast | hlast
    · have hidx : idx = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
      rw [← hidx, hAt]
      have hzero : sumFin k (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) = 0 := by
        rw [← sumFin_zero (k := k)]
        apply sumFin_congr
        intro i
        apply hOther
        intro hc
        have := congrArg Fin.val hc
        dsimp only at this
        omega
      rw [hzero, Int.zero_add]
    · have hlt : idx.val < k := by omega
      have hlast0 : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by
        apply hOther
        intro hc
        have := congrArg Fin.val hc
        dsimp only at this
        omega
      rw [hlast0, Int.add_zero]
      exact ih ⟨idx.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)
        hAt (fun j hj => hOther ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩
          (fun hc => hj (Fin.ext (show j.val = idx.val from congrArg Fin.val hc))))

private theorem convexNGon_valid (n : Nat) (hn : 2 ≤ n) :
    (convexNGonData n hn).Valid (Nat.lt_of_lt_of_le (by decide : 0 < 2) hn) := by
  let h0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  constructor
  · intro i j
    unfold convexNGonData
    dsimp only
    rcases dec_em (n = 2) with hn2 | hn2
    · simp only [hn2, ↓reduceIte]; rfl
    · have hn3 : 3 ≤ n := by omega
      simp only [hn2, ↓reduceIte]
      rcases dec_em (i = cycNext n h0 j) with h1 | h1
      · have h2 : ¬ (j = cycNext n h0 i) := fun hc => cycNext_not_invol hn3 i j hc h1
        rw [if_pos h1, if_neg h2, if_pos h1]
      · rcases dec_em (j = cycNext n h0 i) with h2 | h2
        · rw [if_neg h1, if_pos h2, if_pos h2]; rfl
        · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]; rfl
  · intro k
    have hmu : (convexNGonData n hn).muPt4 (cycPrev n h0 k) - (convexNGonData n hn).muPt4 k = 0 := by
      unfold convexNGonData; dsimp only; omega
    rw [hmu]
    rcases dec_em (n = 2) with hn2 | hn2
    · rw [← sumFin_zero (k := n)]
      apply sumFin_congr
      intro j
      unfold convexNGonData; dsimp only
      simp only [hn2, ↓reduceIte]
    · have hn3 : 3 ≤ n := by omega
      rw [← sumFin_cycFrom n h0 k (fun j => (convexNGonData n hn).pair4 k j)]
      have hTail := sumFin_tail_from2 hn k (fun j => (convexNGonData n hn).pair4 k j)
      dsimp only at hTail
      rw [sumFin_cycFrom n h0 k (fun j => (convexNGonData n hn).pair4 k j), hTail]
      have hp0 : (convexNGonData n hn).pair4 k k = 0 := by
        unfold convexNGonData; dsimp only
        have hne := cycNext_ne_self hn k
        simp only [hn2, ↓reduceIte, hne.symm]
      have hp1 : (convexNGonData n hn).pair4 k (cycAdd n h0 k 1) = 1 := by
        unfold convexNGonData; dsimp only
        have hself : cycAdd n h0 k 1 = cycNext n h0 k := rfl
        have hnot : ¬ (k = cycNext n h0 (cycNext n h0 k)) :=
          fun hc => cycNext_not_invol hn3 k (cycNext n h0 k) rfl hc
        simp only [hn2, ↓reduceIte, hself, hnot]
      have hrest :
          sumFin (n - 2) (fun j => (convexNGonData n hn).pair4 k (cycAdd n h0 k (j.val + 2))) = -1 := by
        have hmpos : 0 < n - 2 := by omega
        let lastIdx : Fin (n - 2) := ⟨n - 3, by omega⟩
        apply sumFin_single lastIdx (-1)
        · unfold convexNGonData; dsimp only
          have hwrap : cycNext n h0 (cycAdd n h0 k (lastIdx.val + 2)) = k := by
            unfold cycNext
            rw [cycAdd_add]
            have hsum : lastIdx.val + 2 + 1 = n := by dsimp only [lastIdx]; omega
            rw [hsum, cycAdd_n]
          rw [if_neg hn2, if_pos hwrap.symm]
        · intro j hj
          unfold convexNGonData; dsimp only
          have hjlt : j.val < n - 3 := by
            have := j.isLt
            have hne : j.val ≠ n - 3 := fun hc => hj (Fin.ext hc)
            omega
          have hc1 : ¬ (k = cycNext n h0 (cycAdd n h0 k (j.val + 2))) := by
            intro hc
            unfold cycNext at hc
            rw [cycAdd_add] at hc
            have hmod : (k.val + (j.val + 3)) % n = k.val := by
              have hv := congrArg Fin.val hc
              simp only [cycAdd] at hv
              exact hv.symm
            have hklt := k.isLt
            rcases dec_em (k.val + (j.val + 3) < n) with hsum | hsum
            · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
            · have hsub : (k.val + (j.val + 3)) % n = k.val + (j.val + 3) - n := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at hmod; omega
          have hc2 : ¬ (cycAdd n h0 k (j.val + 2) = cycNext n h0 k) := by
            intro hc
            unfold cycNext at hc
            have hv := congrArg Fin.val hc
            simp only [cycAdd] at hv
            have hklt := k.isLt
            rcases dec_em (k.val + (j.val + 2) < n) with h1 | h1
            · rw [Nat.mod_eq_of_lt h1] at hv
              rcases dec_em (k.val + 1 < n) with h2 | h2
              · rw [Nat.mod_eq_of_lt h2] at hv; omega
              · have h2e : k.val + 1 = n := by omega
                rw [h2e, Nat.mod_self] at hv; omega
            · have h1s : (k.val + (j.val + 2)) % n = k.val + (j.val + 2) - n := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [h1s] at hv
              rcases dec_em (k.val + 1 < n) with h2 | h2
              · rw [Nat.mod_eq_of_lt h2] at hv; omega
              · have h2e : k.val + 1 = n := by omega
                rw [h2e, Nat.mod_self] at hv; omega
          simp only [hn2, ↓reduceIte, hc1, hc2]
      rw [hp0, hp1, hrest]
      omega

private theorem convexNGon_maslov4 (n : Nat) (hn : 2 ≤ n) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
    ∀ r : Fin n, (convexNGonData n hn).sarkarMaslov4 h0 r = 4 * (3 - (n : Int)) := by
  intro h0 r
  rw [sarkar_full_cyc_inv n hn (convexNGonData n hn) (convexNGon_valid n hn) r ⟨0, h0⟩]
  unfold NGonBoundaryData.sarkarMaslov4
  rcases dec_em (n = 2) with hn2 | hn2
  · cases hn2
    unfold NGonBoundaryData.orderedPairSum4 convexNGonData sarkarEuler4
    simp only [sumFin, Nat.lt_irrefl, ↓reduceIte]
    omega
  · have hn3 : 3 ≤ n := by omega
    have hop : (convexNGonData n hn).orderedPairSum4 h0 ⟨0, h0⟩ = -((n - 2 : Nat) : Int) := by
      unfold NGonBoundaryData.orderedPairSum4
      have hnm : n - 1 = (n - 2) + 1 := by omega
      have hcast :
          sumFin (n - 1) (fun a =>
            sumFin (n - 1) (fun b =>
              if a.val < b.val then
                (convexNGonData n hn).pair4 (cycAdd n h0 ⟨0, h0⟩ (b.val + 1))
                  (cycAdd n h0 ⟨0, h0⟩ (a.val + 1))
              else 0)) =
          sumFin ((n - 2) + 1) (fun a =>
            sumFin (n - 1) (fun b =>
              if a.val < b.val then
                (convexNGonData n hn).pair4 (cycAdd n h0 ⟨0, h0⟩ (b.val + 1))
                  (cycAdd n h0 ⟨0, h0⟩ (a.val + 1))
              else 0)) :=
        sumFin_eq_of_eq hnm _ _ (fun _ _ _ => rfl)
      rw [hcast]
      simp only [sumFin]
      have hlast0 :
          sumFin (n - 1) (fun b =>
            if n - 2 < b.val then
              (convexNGonData n hn).pair4 (cycAdd n h0 ⟨0, h0⟩ (b.val + 1))
                (cycAdd n h0 ⟨0, h0⟩ (n - 2 + 1))
            else 0) = 0 := by
        refine (sumFin_congr fun b => ?_).trans sumFin_zero
        have hb : ¬ (n - 2 < b.val) := by omega
        simp only [hb, ↓reduceIte]
      rw [hlast0, Int.add_zero]
      have hconst :
          sumFin (n - 2) (fun a =>
            sumFin (n - 1) (fun b =>
              if a.val < b.val then
                (convexNGonData n hn).pair4 (cycAdd n h0 ⟨0, h0⟩ (b.val + 1))
                  (cycAdd n h0 ⟨0, h0⟩ (a.val + 1))
              else 0)) =
          sumFin (n - 2) (fun _ => (-1 : Int)) := by
        apply sumFin_congr
        intro a
        let bNext : Fin (n - 1) := ⟨a.val + 1, by omega⟩
        apply sumFin_single bNext (-1)
        · have hlt : a.val < bNext.val := by dsimp only [bNext]; omega
          simp only [hlt, ↓reduceIte]
          unfold convexNGonData; dsimp only
          have hnext : cycAdd n h0 ⟨0, h0⟩ (bNext.val + 1) =
              cycNext n h0 (cycAdd n h0 ⟨0, h0⟩ (a.val + 1)) := by
            unfold cycNext
            rw [cycAdd_add]
          rw [if_neg hn2, if_pos hnext]
        · intro b hb
          rcases dec_em (a.val < b.val) with hlt | hlt
          · simp only [hlt, ↓reduceIte]
            unfold convexNGonData; dsimp only
            have hblt : b.val < n - 1 := b.isLt
            have hne1 : b.val ≠ a.val + 1 := fun hc => hb (Fin.ext hc)
            have hc1 : ¬ (cycAdd n h0 ⟨0, h0⟩ (b.val + 1) =
                cycNext n h0 (cycAdd n h0 ⟨0, h0⟩ (a.val + 1))) := by
              intro hc
              unfold cycNext at hc
              rw [cycAdd_add] at hc
              have hv := congrArg Fin.val hc
              simp only [cycAdd, Nat.zero_add] at hv
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
              omega
            have hc2 : ¬ (cycAdd n h0 ⟨0, h0⟩ (a.val + 1) =
                cycNext n h0 (cycAdd n h0 ⟨0, h0⟩ (b.val + 1))) := by
              intro hc
              unfold cycNext at hc
              rw [cycAdd_add] at hc
              have hv := congrArg Fin.val hc
              simp only [cycAdd, Nat.zero_add] at hv
              rw [Nat.mod_eq_of_lt (by omega)] at hv
              rcases dec_em (b.val + 2 < n) with hbn | hbn
              · rw [Nat.mod_eq_of_lt hbn] at hv; omega
              · have hbe : b.val + 2 = n := by omega
                rw [hbe, Nat.mod_self] at hv; omega
            simp only [hn2, ↓reduceIte, hc1, hc2]
          · simp only [hlt, ↓reduceIte]
      rw [hconst, sumFin_const]
      omega
    rw [hop]
    unfold convexNGonData sarkarEuler4
    dsimp only
    omega

private theorem part4_proof : Part4EulerAndConvexNGons :=
  ⟨euler_elementary_agree, euler_edge_gluing, euler_L_shape_witness,
   fun n hn => ⟨convexNGon_valid n hn, convexNGon_maslov4 n hn⟩⟩

end OMA.S_mo_106717

theorem OMA.solution : type_of% @OMA.S_mo_106717.main :=
  ⟨OMA.S_mo_106717.part1_proof,
   OMA.S_mo_106717.part2_proof,
   OMA.S_mo_106717.part3_proof,
   OMA.S_mo_106717.part4_proof⟩
