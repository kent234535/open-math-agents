import OMAStatements.S_mo_420416

/-!
# Constructive First-Principles Proof of MO 420416

Complete, zero-`Classical.choice` proof of `OMA.S_mo_420416.main`:
1. Linear independence of dominant Weyl numerators via constructive signed-insertion sorting.
2. Spin ⊗ Spin fusion rule for all ranks $n \ge 1$.
3. Exterior ⊗ Spin fusion rule for all ranks $n \ge 1$ and $0 \le i \le n$.
4. Exterior ⊗ Exterior fusion rule for all ranks $n \ge 1$ and $0 \le i \le j \le n$,
   via the two-step generating-function factorization and telescoping identity, plus
   dominance and multiplicity-freeness (pairwise distinctness).
5. Non-fundamental summands in every rank.
-/

open OMA.S_mo_420416

/-! ## Section 1: Basic Weight, Chain, and Sum Algebra -/

private theorem wtAdd_assoc {n : Nat} (u v w : Wt n) :
    wtAdd (wtAdd u v) w = wtAdd u (wtAdd v w) := by
  funext i
  exact Int.add_assoc (u i) (v i) (w i)

private theorem wtAdd_comm {n : Nat} (u v : Wt n) :
    wtAdd u v = wtAdd v u := by
  funext i
  exact Int.add_comm (u i) (v i)

private theorem wtAdd_zero_left {n : Nat} (u : Wt n) :
    wtAdd (wtZero n) u = u := by
  funext i
  exact Int.zero_add (u i)

private theorem rho2_val (n : Nat) (i : Fin n) :
    rho2 n i = 2 * ((n - i.val : Nat) : Int) - 1 := rfl

private theorem evalWtChain_append {n : Nat} (F : Wt n → Int) (c1 c2 : WtChain n) :
    evalWtChain F (c1 ++ c2) = evalWtChain F c1 + evalWtChain F c2 := by
  induction c1 with
  | nil => simp [evalWtChain]
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    simp only [List.cons_append, evalWtChain, ih]
    omega

private theorem evalWtChain_shift {n : Nat} (F : Wt n → Int) (v : Wt n) (c : WtChain n) :
    evalWtChain F (shiftChain v c) = evalWtChain (fun u => F (wtAdd u v)) c := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    simp only [shiftChain] at ih
    simp only [shiftChain, List.map_cons, evalWtChain, ih]

private theorem evalWtChain_congr {n : Nat} {F G : Wt n → Int}
    (h : ∀ u, F u = G u) (c : WtChain n) :
    evalWtChain F c = evalWtChain G c := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    simp only [evalWtChain, h u, ih]

private theorem evalWtChain_add {n : Nat} (F1 F2 : Wt n → Int) (c : WtChain n) :
    evalWtChain (fun u => F1 u + F2 u) c = evalWtChain F1 c + evalWtChain F2 c := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    simp only [evalWtChain, ih, Int.mul_add]
    omega

private theorem evalWtChain_zero {n : Nat} (c : WtChain n) :
    evalWtChain (fun _ => 0) c = 0 := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    simp [evalWtChain, ih]

private theorem swapAdj_eq_self {n : Nat} (k : Nat) (hk : k + 1 < n) (u : Wt n)
    (heq : u ⟨k, Nat.lt_of_succ_lt hk⟩ = u ⟨k + 1, hk⟩) :
    swapAdj k hk u = u := by
  funext i
  unfold swapAdj
  by_cases h1 : i.val = k
  · have hi : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext h1
    simp only [h1, ↓reduceIte]
    rw [hi, heq]
  · by_cases h2 : i.val = k + 1
    · have hi : i = ⟨k + 1, hk⟩ := Fin.ext h2
      have hne : k + 1 ≠ k := by omega
      simp only [h2, hne, ↓reduceIte]
      rw [hi, ← heq]
    · simp only [h1, h2, ↓reduceIte]

private theorem negLast_eq_self {n : Nat} (hn : 0 < n) (u : Wt n)
    (hzero : u ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩ = 0) :
    negLast u = u := by
  funext i
  unfold negLast
  by_cases h1 : i.val + 1 = n
  · have hval : i.val = n - 1 := by omega
    have hi : i = ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩ := Fin.ext hval
    simp only [h1, ↓reduceIte]
    rw [hi, hzero]
    rfl
  · simp only [h1, ↓reduceIte]

private theorem swapAdj_wtAdd_wtBasis_disjoint {n : Nat} (k : Nat) (hk : k + 1 < n)
    (r : Fin n) (c : Int) (u : Wt n) (h1 : r.val ≠ k) (h2 : r.val ≠ k + 1) :
    wtAdd (swapAdj k hk u) (wtBasis r c) = swapAdj k hk (wtAdd u (wtBasis r c)) := by
  funext i
  unfold wtAdd swapAdj wtBasis
  by_cases hik : i.val = k
  · have hir : i ≠ r := fun h => h1 (by rw [← h, hik])
    have hrk1 : (⟨k + 1, hk⟩ : Fin n) ≠ r := fun h => h2 (congrArg Fin.val h).symm
    simp only [hik, hir, hrk1, ↓reduceIte]
  · by_cases hik1 : i.val = k + 1
    · have hir : i ≠ r := fun h => h2 (by rw [← h, hik1])
      have hrk : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≠ r := fun h => h1 (congrArg Fin.val h).symm
      have hne : k + 1 ≠ k := by omega
      simp only [hik1, hne, hir, hrk, ↓reduceIte]
    · simp only [hik, hik1, ↓reduceIte]

private theorem negLast_wtAdd_wtBasis_disjoint {n : Nat} (r : Fin n) (c : Int) (u : Wt n)
    (hr : r.val + 1 ≠ n) :
    wtAdd (negLast u) (wtBasis r c) = negLast (wtAdd u (wtBasis r c)) := by
  funext i
  unfold wtAdd negLast wtBasis
  by_cases hi : i.val + 1 = n
  · have hir : i ≠ r := fun h => hr (by rw [← h, hi])
    simp only [hi, hir, ↓reduceIte]
    omega
  · simp only [hi, ↓reduceIte]

private theorem swapAdj_wtAdd_wtBasis_left {n : Nat} (k : Nat) (hk : k + 1 < n)
    (c : Int) (u : Wt n) :
    wtAdd (swapAdj k hk u) (wtBasis ⟨k, Nat.lt_of_succ_lt hk⟩ c) =
      swapAdj k hk (wtAdd u (wtBasis ⟨k + 1, hk⟩ c)) := by
  funext i
  unfold wtAdd swapAdj wtBasis
  by_cases hik : i.val = k
  · have hi1 : i = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext hik
    simp only [hi1, ↓reduceIte]
  · by_cases hik1 : i.val = k + 1
    · have hi1 : i ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := fun h => hik (congrArg Fin.val h)
      have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := by
        intro h; have hv : k = k + 1 := congrArg Fin.val h; omega
      have hkn : k + 1 ≠ k := by omega
      simp only [hik1, hkn, hi1, hne, ↓reduceIte]
    · have hi1 : i ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := fun h => hik (congrArg Fin.val h)
      have hi2 : i ≠ ⟨k + 1, hk⟩ := fun h => hik1 (congrArg Fin.val h)
      simp only [hik, hik1, hi1, hi2, ↓reduceIte]

private theorem swapAdj_wtAdd_wtBasis_right {n : Nat} (k : Nat) (hk : k + 1 < n)
    (c : Int) (u : Wt n) :
    wtAdd (swapAdj k hk u) (wtBasis ⟨k + 1, hk⟩ c) =
      swapAdj k hk (wtAdd u (wtBasis ⟨k, Nat.lt_of_succ_lt hk⟩ c)) := by
  funext i
  unfold wtAdd swapAdj wtBasis
  by_cases hik : i.val = k
  · have hi2 : i ≠ ⟨k + 1, hk⟩ := by
      intro h; have hv : i.val = k + 1 := congrArg Fin.val h; omega
    have hne : (⟨k + 1, hk⟩ : Fin n) ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      intro h; have hv : k + 1 = k := congrArg Fin.val h; omega
    simp only [hik, hi2, hne, ↓reduceIte]
  · by_cases hik1 : i.val = k + 1
    · have hi2 : i = ⟨k + 1, hk⟩ := Fin.ext hik1
      have hkn : k + 1 ≠ k := by omega
      simp only [hi2, hkn, ↓reduceIte]
    · have hi1 : i ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := fun h => hik (congrArg Fin.val h)
      have hi2 : i ≠ ⟨k + 1, hk⟩ := fun h => hik1 (congrArg Fin.val h)
      simp only [hik, hik1, hi1, hi2, ↓reduceIte]

private def sumRange (lo : Nat) : Nat → (Nat → Int) → Int
  | 0, f => f lo
  | len + 1, f => sumRange lo len f + f (lo + len + 1)

private theorem sumRange_succ (lo len : Nat) (f : Nat → Int) :
    sumRange lo (len + 1) f = sumRange lo len f + f (lo + len + 1) := rfl

private theorem sumRange_shift (lo len : Nat) (f : Nat → Int) :
    sumRange lo (len + 1) f = f lo + sumRange (lo + 1) len f := by
  induction len with
  | zero => rfl
  | succ l ih =>
    rw [sumRange_succ lo (l + 1), ih, sumRange_succ (lo + 1) l]
    have hidx : lo + (l + 1) + 1 = lo + 1 + l + 1 := by omega
    rw [hidx]
    omega

private theorem sumRange_congr (lo len : Nat) (f g : Nat → Int)
    (h : ∀ k, lo ≤ k → k ≤ lo + len → f k = g k) :
    sumRange lo len f = sumRange lo len g := by
  induction len with
  | zero => exact h lo (Nat.le_refl lo) (Nat.le_refl lo)
  | succ l ih =>
    rw [sumRange_succ, sumRange_succ,
      ih (fun k h1 h2 => h k h1 (by omega)), h (lo + l + 1) (by omega) (by omega)]

private theorem sumRange_add (lo len : Nat) (f g : Nat → Int) :
    sumRange lo len (fun k => f k + g k) = sumRange lo len f + sumRange lo len g := by
  induction len with
  | zero => rfl
  | succ l ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    omega

private theorem sumRange_zero (lo len : Nat) (f : Nat → Int)
    (h : ∀ k, lo ≤ k → k ≤ lo + len → f k = 0) :
    sumRange lo len f = 0 := by
  induction len with
  | zero => exact h lo (Nat.le_refl lo) (Nat.le_refl lo)
  | succ l ih =>
    rw [sumRange_succ, ih (fun k h1 h2 => h k h1 (by omega)), h (lo + l + 1) (by omega) (by omega)]
    rfl

private theorem sumRange_mul_right (lo len : Nat) (f : Nat → Int) (c : Int) :
    sumRange lo len f * c = sumRange lo len (fun k => f k * c) := by
  induction len with
  | zero => rfl
  | succ l ih =>
    rw [sumRange_succ, sumRange_succ, Int.add_mul, ih]

private theorem sumRange_comm (lo1 len1 lo2 len2 : Nat) (f : Nat → Nat → Int) :
    sumRange lo1 len1 (fun a => sumRange lo2 len2 (fun b => f a b)) =
      sumRange lo2 len2 (fun b => sumRange lo1 len1 (fun a => f a b)) := by
  induction len1 with
  | zero => rfl
  | succ l1 ih =>
    rw [sumRange_succ, ih, ← sumRange_add]
    rfl

private theorem sumRange_split (lo a b : Nat) (f : Nat → Int) :
    sumRange lo (a + b + 1) f =
      sumRange lo a f + sumRange (lo + a + 1) b f := by
  induction b with
  | zero =>
    rw [Nat.add_zero, sumRange_succ]
    rfl
  | succ b ih =>
    have h1 : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
    rw [h1, sumRange_succ lo (a + b + 1), ih, sumRange_succ (lo + a + 1) b]
    have h2 : lo + (a + b + 1) + 1 = lo + a + 1 + b + 1 := by omega
    rw [h2]
    omega

private theorem sumRange_single (lo len target : Nat) (f : Nat → Int)
    (h1 : lo ≤ target) (h2 : target ≤ lo + len)
    (hzero : ∀ k, lo ≤ k → k ≤ lo + len → k ≠ target → f k = 0) :
    sumRange lo len f = f target := by
  induction len with
  | zero =>
    have heq : target = lo := by omega
    subst heq; rfl
  | succ l ih =>
    rw [sumRange_succ]
    by_cases ht : target = lo + l + 1
    · subst ht
      rw [sumRange_zero lo l f (fun k hk1 hk2 => hzero k hk1 (by omega) (by omega))]
      omega
    · rw [hzero (lo + l + 1) (by omega) (by omega) (fun h => ht h.symm),
        ih (by omega) (fun k hk1 hk2 hne => hzero k hk1 (by omega) hne)]
      omega

private theorem sumRange_telescope (lo len : Nat) (f : Nat → Int) :
    sumRange lo len (fun k => f k - f (k + 1)) = f lo - f (lo + len + 1) := by
  induction len with
  | zero => simp [sumRange]
  | succ l ih =>
    rw [sumRange_succ, ih]
    have h1 : lo + (l + 1) + 1 = lo + l + 1 + 1 := by omega
    rw [h1]
    omega

/-! ## Section 2: Part 1 — Linear Independence of Dominant Weyl Numerators -/

private def flipSign (p : List Int × Int) : List Int × Int := (p.1, -p.2)

private def insertDesc (x : Int) : List Int → Int → List Int × Int
  | [], s => if s = 0 then ([], 0) else ([x], s)
  | y :: ys, s =>
    if s = 0 then ([], 0)
    else if x = y then ([], 0)
    else if y < x then (x :: y :: ys, s)
    else
      let r := insertDesc x ys (-s)
      if r.2 = 0 then ([], 0) else (y :: r.1, r.2)

private theorem insertDesc_zero (x : Int) (xs : List Int) :
    insertDesc x xs 0 = ([], 0) := by
  cases xs <;> simp [insertDesc]

private theorem insertDesc_nil_ne (x s : Int) (hs : s ≠ 0) :
    insertDesc x [] s = ([x], s) := by
  unfold insertDesc; simp [hs]

private theorem insertDesc_cons_eq (x : Int) (ys : List Int) (s : Int) :
    insertDesc x (x :: ys) s = ([], 0) := by
  unfold insertDesc
  by_cases hs : s = 0 <;> simp [hs]

private theorem insertDesc_cons_gt (x y : Int) (ys : List Int) (s : Int)
    (hs : s ≠ 0) (hyx : y < x) :
    insertDesc x (y :: ys) s = (x :: y :: ys, s) := by
  unfold insertDesc
  have hne : x ≠ y := by omega
  simp [hs, hne, hyx]

private theorem insertDesc_cons_lt (x y : Int) (ys : List Int) (s : Int)
    (hs : s ≠ 0) (hxy : x < y) :
    insertDesc x (y :: ys) s =
      if (insertDesc x ys (-s)).2 = 0 then ([], 0)
      else (y :: (insertDesc x ys (-s)).1, (insertDesc x ys (-s)).2) := by
  conv => lhs; unfold insertDesc
  have hne : x ≠ y := by omega
  have hgt : ¬(y < x) := by omega
  simp [hs, hne, hgt]

private theorem insertDesc_flip (x : Int) : ∀ (xs : List Int) (s : Int),
    insertDesc x xs (-s) = flipSign (insertDesc x xs s)
  | [], s => by
    by_cases hs : s = 0
    · subst hs; simp [insertDesc_zero, flipSign]
    · have hns : -s ≠ 0 := by omega
      rw [insertDesc_nil_ne x (-s) hns, insertDesc_nil_ne x s hs]
      rfl
  | y :: ys, s => by
    by_cases hs : s = 0
    · subst hs; simp [insertDesc_zero, flipSign]
    · have hns : -s ≠ 0 := by omega
      by_cases hxy : x = y
      · subst hxy; rw [insertDesc_cons_eq, insertDesc_cons_eq]; rfl
      · by_cases hyx : y < x
        · rw [insertDesc_cons_gt x y ys (-s) hns hyx, insertDesc_cons_gt x y ys s hs hyx]; rfl
        · have hlt : x < y := by omega
          rw [insertDesc_cons_lt x y ys (-s) hns hlt, insertDesc_cons_lt x y ys s hs hlt, Int.neg_neg]
          have ih := insertDesc_flip x ys (-s)
          rw [Int.neg_neg] at ih
          rw [ih]
          cases insertDesc x ys (-s) with
          | mk l t =>
            simp only [flipSign]
            by_cases ht : t = 0
            · subst ht; simp
            · have hnt : -t ≠ 0 := by omega
              simp [ht, hnt]

private def insertDescP (x : Int) (p : List Int × Int) : List Int × Int :=
  insertDesc x p.1 p.2

private theorem insertDescP_zero (x : Int) (l : List Int) :
    insertDescP x (l, 0) = ([], 0) :=
  insertDesc_zero x l

private theorem insertDescP_flip (x : Int) (p : List Int × Int) :
    insertDescP x (flipSign p) = flipSign (insertDescP x p) :=
  insertDesc_flip x p.1 p.2

private theorem insertDesc_swap (x y : Int) : ∀ (xs : List Int) (s : Int),
    insertDescP x (insertDesc y xs s) = flipSign (insertDescP y (insertDesc x xs s))
  | [], s => by
    by_cases hs : s = 0
    · subst hs; simp [insertDesc_zero, insertDescP_zero, flipSign]
    · rw [insertDesc_nil_ne y s hs, insertDesc_nil_ne x s hs]
      unfold insertDescP
      by_cases hxy : x = y
      · subst hxy; rw [insertDesc_cons_eq]; rfl
      · by_cases hyx : y < x
        · rw [insertDesc_cons_gt x y [] s hs hyx, insertDesc_cons_lt y x [] s hs hyx,
            insertDesc_nil_ne y (-s) (by omega)]
          have hns : -s ≠ 0 := by omega
          simp [hns, flipSign]
        · have hlt : x < y := by omega
          rw [insertDesc_cons_lt x y [] s hs hlt, insertDesc_cons_gt y x [] s hs hlt,
            insertDesc_nil_ne x (-s) (by omega)]
          have hns : -s ≠ 0 := by omega
          simp [hns, flipSign]
  | z :: zs, s => by
    by_cases hs : s = 0
    · subst hs; simp [insertDesc_zero, insertDescP_zero, flipSign]
    · by_cases hxy : x = y
      · subst hxy
        suffices hself : insertDescP x (insertDesc x (z :: zs) s) = ([], 0) by
          rw [hself]; rfl
        by_cases hxz : x = z
        · subst hxz; rw [insertDesc_cons_eq, insertDescP_zero]
        · by_cases hzx : z < x
          · rw [insertDesc_cons_gt x z zs s hs hzx]
            exact insertDesc_cons_eq x (z :: zs) s
          · have hlt : x < z := by omega
            rw [insertDesc_cons_lt x z zs s hs hlt]
            have ih := insertDesc_swap x x zs (-s)
            cases hr : insertDesc x zs (-s) with
            | mk l t =>
              by_cases ht : t = 0
              · simp [ht, insertDescP_zero]
              · simp only [ht, ↓reduceIte]
                unfold insertDescP
                rw [insertDesc_cons_lt x z l t ht hlt]
                rw [hr] at ih
                unfold insertDescP at ih
                have ht0 : (insertDesc x l (-t)).2 = 0 := by
                  rw [insertDesc_flip x l t]
                  have h2 := congrArg Prod.snd ih
                  simp only [flipSign] at h2 ⊢
                  omega
                simp [ht0]
      · by_cases hxz : x = z
        · subst hxz
          have hR : insertDescP y (insertDesc x (x :: zs) s) = ([], 0) := by
            rw [insertDesc_cons_eq, insertDescP_zero]
          have hL : insertDescP x (insertDesc y (x :: zs) s) = ([], 0) := by
            by_cases hxy' : x < y
            · rw [insertDesc_cons_gt y x zs s hs hxy']
              unfold insertDescP
              rw [insertDesc_cons_lt x y (x :: zs) s hs hxy', insertDesc_cons_eq]
              simp
            · have hlt : y < x := by omega
              rw [insertDesc_cons_lt y x zs s hs hlt]
              cases insertDesc y zs (-s) with
              | mk l t =>
                by_cases ht : t = 0
                · simp [ht, insertDescP_zero]
                · simp only [ht, ↓reduceIte]
                  exact insertDesc_cons_eq x l t
          rw [hL, hR]; rfl
        · by_cases hyz : y = z
          · subst hyz
            have hL : insertDescP x (insertDesc y (y :: zs) s) = ([], 0) := by
              rw [insertDesc_cons_eq, insertDescP_zero]
            have hR : insertDescP y (insertDesc x (y :: zs) s) = ([], 0) := by
              by_cases hyx : y < x
              · rw [insertDesc_cons_gt x y zs s hs hyx]
                unfold insertDescP
                rw [insertDesc_cons_lt y x (y :: zs) s hs hyx, insertDesc_cons_eq]
                simp
              · have hlt : x < y := by omega
                rw [insertDesc_cons_lt x y zs s hs hlt]
                cases insertDesc x zs (-s) with
                | mk l t =>
                  by_cases ht : t = 0
                  · simp [ht, insertDescP_zero]
                  · simp only [ht, ↓reduceIte]
                    exact insertDesc_cons_eq y l t
            rw [hL, hR]; rfl
          · by_cases hzx : z < x <;> by_cases hzy : z < y
            · rw [insertDesc_cons_gt y z zs s hs hzy, insertDesc_cons_gt x z zs s hs hzx]
              unfold insertDescP
              by_cases hyx : y < x
              · rw [insertDesc_cons_gt x y (z :: zs) s hs hyx,
                  insertDesc_cons_lt y x (z :: zs) s hs hyx,
                  insertDesc_cons_gt y z zs (-s) (by omega) hzy]
                have hns : -s ≠ 0 := by omega
                simp [hns, flipSign]
              · have hlt : x < y := by omega
                rw [insertDesc_cons_lt x y (z :: zs) s hs hlt,
                  insertDesc_cons_gt y x (z :: zs) s hs hlt,
                  insertDesc_cons_gt x z zs (-s) (by omega) hzx]
                have hns : -s ≠ 0 := by omega
                simp [hns, flipSign]
            · have hy_lt_z : y < z := by omega
              have hy_lt_x : y < x := by omega
              rw [insertDesc_cons_lt y z zs s hs hy_lt_z, insertDesc_cons_gt x z zs s hs hzx]
              unfold insertDescP
              rw [insertDesc_cons_lt y x (z :: zs) s hs hy_lt_x,
                insertDesc_cons_lt y z zs (-s) (by omega) hy_lt_z, Int.neg_neg]
              have hfl := insertDesc_flip y zs (-s)
              rw [Int.neg_neg] at hfl
              rw [hfl]
              cases insertDesc y zs (-s) with
              | mk l t =>
                simp only [flipSign]
                by_cases ht : t = 0
                · subst ht; simp [insertDesc_zero]
                · have hnt : -t ≠ 0 := by omega
                  simp only [ht, hnt, ↓reduceIte]
                  rw [insertDesc_cons_gt x z l t ht hzx]
                  simp [Int.neg_neg]
            · have hx_lt_z : x < z := by omega
              have hx_lt_y : x < y := by omega
              rw [insertDesc_cons_gt y z zs s hs hzy, insertDesc_cons_lt x z zs s hs hx_lt_z]
              unfold insertDescP
              rw [insertDesc_cons_lt x y (z :: zs) s hs hx_lt_y,
                insertDesc_cons_lt x z zs (-s) (by omega) hx_lt_z, Int.neg_neg]
              have hfl := insertDesc_flip x zs (-s)
              rw [Int.neg_neg] at hfl
              rw [hfl]
              cases insertDesc x zs (-s) with
              | mk l t =>
                simp only [flipSign]
                by_cases ht : t = 0
                · subst ht; simp [insertDesc_zero]
                · have hnt : -t ≠ 0 := by omega
                  simp only [ht, hnt, ↓reduceIte]
                  rw [insertDesc_cons_gt y z l t ht hzy]
            · have hx_lt_z : x < z := by omega
              have hy_lt_z : y < z := by omega
              rw [insertDesc_cons_lt y z zs s hs hy_lt_z, insertDesc_cons_lt x z zs s hs hx_lt_z]
              have ih' := insertDesc_swap x y zs (-s)
              cases hr1 : insertDesc y zs (-s) with
              | mk l1 t1 =>
                cases hr2 : insertDesc x zs (-s) with
                | mk l2 t2 =>
                  rw [hr1, hr2] at ih'
                  unfold insertDescP at ih'
                  have hfl1 := insertDesc_flip x l1 t1
                  have hfl2 := insertDesc_flip y l2 t2
                  by_cases ht1 : t1 = 0 <;> by_cases ht2 : t2 = 0
                  · subst ht1; subst ht2; simp [insertDescP_zero, flipSign]
                  · subst ht1
                    simp only [↓reduceIte, insertDescP_zero, ht2]
                    rw [insertDesc_zero] at ih'
                    have h0' : (insertDesc y l2 t2).2 = 0 := by
                      have := congrArg Prod.snd ih'
                      simp [flipSign] at this; omega
                    have h0'' : (insertDesc y l2 (-t2)).2 = 0 := by
                      rw [hfl2]; simp [flipSign, h0']
                    unfold insertDescP
                    rw [insertDesc_cons_lt y z l2 t2 ht2 hy_lt_z]
                    simp [h0'', flipSign]
                  · subst ht2
                    simp only [↓reduceIte, insertDescP_zero, ht1]
                    rw [insertDesc_zero] at ih'
                    have h0' : (insertDesc x l1 t1).2 = 0 := by
                      have := congrArg Prod.snd ih'
                      simp [flipSign] at this; exact this
                    have h0'' : (insertDesc x l1 (-t1)).2 = 0 := by
                      rw [hfl1]; simp [flipSign, h0']
                    unfold insertDescP
                    rw [insertDesc_cons_lt x z l1 t1 ht1 hx_lt_z]
                    simp [h0'', flipSign]
                  · simp only [ht1, ht2, ↓reduceIte]
                    unfold insertDescP
                    rw [insertDesc_cons_lt x z l1 t1 ht1 hx_lt_z,
                      insertDesc_cons_lt y z l2 t2 ht2 hy_lt_z,
                      hfl1, hfl2, ih']
                    cases insertDesc y l2 t2 with
                    | mk lr tr =>
                      simp only [flipSign, Int.neg_neg]
                      by_cases htr : tr = 0
                      · subst htr; simp
                      · have hntr : -tr ≠ 0 := by omega
                        simp [htr, hntr]

private def sortDescList : List Int → List Int × Int
  | [] => ([], 1)
  | x :: xs => insertDescP x (sortDescList xs)

private def listSwapAdj : Nat → List Int → List Int
  | 0, x :: y :: rest => y :: x :: rest
  | k + 1, x :: rest => x :: listSwapAdj k rest
  | _, xs => xs

private theorem sortDescList_swapAdj : ∀ (k : Nat) (xs : List Int),
    k + 1 < xs.length →
    sortDescList (listSwapAdj k xs) = flipSign (sortDescList xs)
  | 0, x :: y :: rest, _ => by
    simp only [listSwapAdj, sortDescList]
    cases sortDescList rest with
    | mk l s => exact insertDesc_swap y x l s
  | k + 1, x :: rest, hk => by
    simp only [listSwapAdj, sortDescList]
    have hk' : k + 1 < rest.length := by simp only [List.length] at hk; omega
    rw [sortDescList_swapAdj k rest hk']
    exact insertDescP_flip x (sortDescList rest)
  | 0, [], hk => by simp at hk
  | 0, [_], hk => by simp at hk
  | _ + 1, [], hk => by simp at hk

private def wtToAbsListAux {n : Nat} (u : Wt n) : (m : Nat) → m ≤ n → List Int × Int
  | 0, _ => ([], 1)
  | m + 1, hm =>
    let r := wtToAbsListAux u m (Nat.le_of_lt hm)
    let v := u ⟨m, hm⟩
    if v = 0 then (r.1 ++ [0], 0)
    else if 0 < v then (r.1 ++ [v], r.2)
    else (r.1 ++ [-v], -r.2)

private theorem wtToAbsListAux_succ {n : Nat} (u : Wt n) (m : Nat) (hm : m + 1 ≤ n) :
    wtToAbsListAux u (m + 1) hm =
      let r := wtToAbsListAux u m (Nat.le_of_lt hm)
      let v := u ⟨m, hm⟩
      if v = 0 then (r.1 ++ [0], 0)
      else if 0 < v then (r.1 ++ [v], r.2)
      else (r.1 ++ [-v], -r.2) := rfl

private def wtToAbsList {n : Nat} (u : Wt n) : List Int × Int :=
  wtToAbsListAux u n (Nat.le_refl n)

private theorem wtToAbsListAux_len {n : Nat} (u : Wt n) :
    ∀ (m : Nat) (hm : m ≤ n), (wtToAbsListAux u m hm).1.length = m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [wtToAbsListAux_succ]
    dsimp only
    have ih := wtToAbsListAux_len u m (Nat.le_of_lt hm)
    by_cases h1 : u ⟨m, hm⟩ = 0
    · simp [h1, ih]
    · by_cases h2 : 0 < u ⟨m, hm⟩ <;> simp [h1, h2, ih]

private theorem wtToAbsListAux_congr {n : Nat} (u v : Wt n) :
    ∀ (m : Nat) (hm : m ≤ n),
      (∀ (i : Fin n), i.val < m → u i = v i) →
      wtToAbsListAux u m hm = wtToAbsListAux v m hm
  | 0, _, _ => rfl
  | m + 1, hm, h => by
    rw [wtToAbsListAux_succ, wtToAbsListAux_succ]
    have h1 := wtToAbsListAux_congr u v m (Nat.le_of_lt hm) (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : u ⟨m, hm⟩ = v ⟨m, hm⟩ := h ⟨m, hm⟩ (Nat.lt_succ_self m)
    rw [h1, h2]

private theorem listSwapAdj_append_left (k : Nat) (xs ys : List Int) (hk : k + 1 < xs.length) :
    listSwapAdj k (xs ++ ys) = listSwapAdj k xs ++ ys := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hk
    | cons x xs' =>
      cases xs' with
      | nil => simp at hk
      | cons y rest => rfl
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons x xs' =>
      simp only [List.cons_append, listSwapAdj]
      have hk' : k + 1 < xs'.length := by simp at hk; omega
      rw [ih xs' hk']

private theorem listSwapAdj_last_two (xs : List Int) (a b : Int) :
    listSwapAdj xs.length (xs ++ [a, b]) = xs ++ [b, a] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length, List.cons_append, listSwapAdj]
    rw [ih]

private theorem wtToAbsListAux_swapAdj {n : Nat} (k : Nat) (hk : k + 1 < n) (u : Wt n) :
    ∀ (m : Nat) (hm : m ≤ n), k + 1 < m →
      (wtToAbsListAux (swapAdj k hk u) m hm).1 = listSwapAdj k (wtToAbsListAux u m hm).1 ∧
      (wtToAbsListAux (swapAdj k hk u) m hm).2 = (wtToAbsListAux u m hm).2 := by
  intro m hm hkm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases heq : m = k + 1
    · subst heq
      have hkm1 : k < n := Nat.lt_of_succ_lt hk
      have hpre : wtToAbsListAux (swapAdj k hk u) k (Nat.le_of_lt hkm1) =
          wtToAbsListAux u k (Nat.le_of_lt hkm1) := by
        apply wtToAbsListAux_congr
        intro i hi
        unfold swapAdj
        have h1 : i.val ≠ k := by omega
        have h2 : i.val ≠ k + 1 := by omega
        simp [h1, h2]
      have hlen : (wtToAbsListAux u k (Nat.le_of_lt hkm1)).1.length = k :=
        wtToAbsListAux_len u k (Nat.le_of_lt hkm1)
      have hv1 : swapAdj k hk u ⟨k, hkm1⟩ = u ⟨k + 1, hk⟩ := by
        unfold swapAdj; simp
      have hv2 : swapAdj k hk u ⟨k + 1, hk⟩ = u ⟨k, hkm1⟩ := by
        unfold swapAdj
        simp
      rw [wtToAbsListAux_succ (swapAdj k hk u) (k + 1) hm,
        wtToAbsListAux_succ (swapAdj k hk u) k (Nat.le_of_lt hk),
        wtToAbsListAux_succ u (k + 1) hm,
        wtToAbsListAux_succ u k (Nat.le_of_lt hk)]
      dsimp only
      rw [hpre, hv1, hv2]
      cases hp : wtToAbsListAux u k (Nat.le_of_lt hkm1) with
      | mk l s =>
        rw [hp] at hlen
        have hswap := listSwapAdj_last_two l
        rw [hlen] at hswap
        generalize u ⟨k, hkm1⟩ = a
        generalize u ⟨k + 1, hk⟩ = b
        by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
        · simp [ha0, hb0, List.append_assoc, hswap]
        · by_cases hbp : 0 < b <;> simp [ha0, hb0, hbp, List.append_assoc, hswap]
        · by_cases hap : 0 < a <;> simp [ha0, hb0, hap, List.append_assoc, hswap]
        · by_cases hap : 0 < a <;> by_cases hbp : 0 < b <;>
            simp [ha0, hb0, hap, hbp, List.append_assoc, hswap]
    · have hkm' : k + 1 < m := by omega
      have hprev := ih (Nat.le_of_lt hm) hkm'
      have hlen : (wtToAbsListAux u m (Nat.le_of_lt hm)).1.length = m :=
        wtToAbsListAux_len u m (Nat.le_of_lt hm)
      have hvm : swapAdj k hk u ⟨m, hm⟩ = u ⟨m, hm⟩ := by
        unfold swapAdj
        have h1 : m ≠ k := by omega
        have h2 : m ≠ k + 1 := by omega
        simp [h1, h2]
      rw [wtToAbsListAux_succ (swapAdj k hk u) m hm, wtToAbsListAux_succ u m hm]
      dsimp only
      rw [hvm]
      have h1 := hprev.1
      have h2 := hprev.2
      have hsw : ∀ x, listSwapAdj k ((wtToAbsListAux u m (Nat.le_of_lt hm)).1 ++ [x]) =
          listSwapAdj k (wtToAbsListAux u m (Nat.le_of_lt hm)).1 ++ [x] :=
        fun x => listSwapAdj_append_left k _ [x] (by rw [hlen]; exact hkm')
      by_cases hv0 : u ⟨m, hm⟩ = 0
      · simp [hv0, h1, hsw]
      · by_cases hvp : 0 < u ⟨m, hm⟩
        · simp [hv0, hvp, h1, h2, hsw]
        · simp [hv0, hvp, h1, h2, hsw]

private theorem wtToAbsList_negLast {n : Nat} (hn : 0 < n) (u : Wt n) :
    (wtToAbsList (negLast u)).1 = (wtToAbsList u).1 ∧
    (wtToAbsList (negLast u)).2 = -(wtToAbsList u).2 := by
  unfold wtToAbsList
  cases n with
  | zero => omega
  | succ m =>
    rw [wtToAbsListAux_succ (negLast u) m (Nat.le_refl _),
      wtToAbsListAux_succ u m (Nat.le_refl _)]
    dsimp only
    have hpre : wtToAbsListAux (negLast u) m (Nat.le_succ m) =
        wtToAbsListAux u m (Nat.le_succ m) := by
      apply wtToAbsListAux_congr
      intro i hi
      unfold negLast
      have hne : i.val ≠ m := by omega
      simp [hne]
    have hlast : negLast u ⟨m, Nat.lt_succ_self m⟩ = -u ⟨m, Nat.lt_succ_self m⟩ := by
      unfold negLast; simp
    rw [hpre, hlast]
    generalize u ⟨m, Nat.lt_succ_self m⟩ = v
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hnv0 : -v ≠ 0 := by omega
      by_cases hvp : 0 < v
      · have hvlt : ¬(v < 0) := by omega
        simp [hv0, hnv0, hvp, hvlt]
      · have hvlt : v < 0 := by omega
        simp [hv0, hnv0, hvp, hvlt]

private def domIndicator (n : Nat) (target : List Int) (u : Wt n) : Int :=
  let p := wtToAbsList u
  let q := sortDescList p.1
  if q.1 = target then p.2 * q.2 else 0

private theorem domIndicator_isWeylAlt (n : Nat) (target : List Int) :
    IsWeylAlt n (domIndicator n target) := by
  constructor
  · intro k hk u
    dsimp only [domIndicator]
    have hsw := wtToAbsListAux_swapAdj k hk u n (Nat.le_refl n) hk
    have hlen : (wtToAbsList u).1.length = n := wtToAbsListAux_len u n (Nat.le_refl n)
    have h1 : (wtToAbsList (swapAdj k hk u)).1 = listSwapAdj k (wtToAbsList u).1 := hsw.1
    have h2 : (wtToAbsList (swapAdj k hk u)).2 = (wtToAbsList u).2 := hsw.2
    rw [h1, h2, sortDescList_swapAdj k (wtToAbsList u).1 (by rw [hlen]; exact hk)]
    simp only [flipSign]
    by_cases ht : (sortDescList (wtToAbsList u).1).1 = target
    · simp only [ht, ↓reduceIte, Int.mul_neg]
    · simp only [ht, ↓reduceIte]; rfl
  · intro hn u
    dsimp only [domIndicator]
    have hneg := wtToAbsList_negLast hn u
    rw [hneg.1, hneg.2]
    by_cases ht : (sortDescList (wtToAbsList u).1).1 = target
    · simp only [ht, ↓reduceIte, Int.neg_mul]
    · simp only [ht, ↓reduceIte]; rfl

private def IsStrictDesc : List Int → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → y < x) ∧ IsStrictDesc xs

private theorem isStrictDesc_append_singleton : ∀ (l : List Int) (v : Int),
    IsStrictDesc l → (∀ y, y ∈ l → v < y) → IsStrictDesc (l ++ [v])
  | [], v, _, _ => by
      change (∀ y, y ∈ ([] : List Int) → y < v) ∧ True
      exact ⟨(fun _ h => nomatch h), trivial⟩
  | a :: rest, v, ⟨hgt, hrest⟩, hlt => by
    refine ⟨?_, isStrictDesc_append_singleton rest v hrest (fun y hy => hlt y (List.Mem.tail a hy))⟩
    intro y hy
    change y ∈ rest ++ [v] at hy
    rw [List.mem_append] at hy
    rcases hy with hy1 | hy2
    · exact hgt y hy1
    · simp only [List.mem_singleton] at hy2
      rw [hy2]
      exact hlt a (List.Mem.head rest)

private theorem sortDescList_of_strictDesc : ∀ (l : List Int),
    IsStrictDesc l → sortDescList l = (l, 1)
  | [], _ => rfl
  | x :: xs, ⟨hgt, hxs⟩ => by
    simp only [sortDescList, sortDescList_of_strictDesc xs hxs, insertDescP]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hyx : y < x := hgt y (List.Mem.head ys)
      exact insertDesc_cons_gt x y ys 1 (by omega) hyx

private theorem wtToAbsListAux_strict_pos {n : Nat} (u : Wt n)
    (hpos : ∀ i : Fin n, 0 < u i)
    (hdec : ∀ (i j : Fin n), i.val < j.val → u j < u i) :
    ∀ (m : Nat) (hm : m ≤ n),
      (wtToAbsListAux u m hm).2 = 1 ∧
      (∀ x, x ∈ (wtToAbsListAux u m hm).1 → ∃ i : Fin n, i.val < m ∧ u i = x) ∧
      IsStrictDesc (wtToAbsListAux u m hm).1 := by
  intro m hm
  induction m with
  | zero =>
      refine ⟨rfl, ?_, trivial⟩
      intro _ h
      exact nomatch h
  | succ m ih =>
    have hih := ih (Nat.le_of_lt hm)
    have hvm : 0 < u ⟨m, hm⟩ := hpos ⟨m, hm⟩
    have hvne : u ⟨m, hm⟩ ≠ 0 := by omega
    have hstep : wtToAbsListAux u (m + 1) hm =
        ((wtToAbsListAux u m (Nat.le_of_lt hm)).1 ++ [u ⟨m, hm⟩], 1) := by
      rw [wtToAbsListAux_succ]
      dsimp only
      simp [hvne, hvm, hih.1]
    rw [hstep]
    refine ⟨rfl, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · rcases hih.2.1 x hx1 with ⟨i, hi, rfl⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · simp only [List.mem_singleton] at hx2
        exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hx2.symm⟩
    · apply isStrictDesc_append_singleton _ _ hih.2.2
      intro y hy
      rcases hih.2.1 y hy with ⟨i, hi, rfl⟩
      exact hdec i ⟨m, hm⟩ hi

private theorem wtToAbsListAux_pos_inj {n : Nat} (u v : Wt n)
    (hu : ∀ i : Fin n, 0 < u i) (hv : ∀ i : Fin n, 0 < v i) :
    ∀ (m : Nat) (hm : m ≤ n),
      (wtToAbsListAux u m hm).1 = (wtToAbsListAux v m hm).1 →
      ∀ (i : Fin n), i.val < m → u i = v i := by
  intro m hm heq
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    have hum : 0 < u ⟨m, hm⟩ := hu ⟨m, hm⟩
    have hvm : 0 < v ⟨m, hm⟩ := hv ⟨m, hm⟩
    have hune : u ⟨m, hm⟩ ≠ 0 := by omega
    have hvne : v ⟨m, hm⟩ ≠ 0 := by omega
    have hstepU : (wtToAbsListAux u (m + 1) hm).1 =
        (wtToAbsListAux u m (Nat.le_of_lt hm)).1 ++ [u ⟨m, hm⟩] := by
      rw [wtToAbsListAux_succ]; dsimp only; simp [hune, hum]
    have hstepV : (wtToAbsListAux v (m + 1) hm).1 =
        (wtToAbsListAux v m (Nat.le_of_lt hm)).1 ++ [v ⟨m, hm⟩] := by
      rw [wtToAbsListAux_succ]; dsimp only; simp [hvne, hvm]
    rw [hstepU, hstepV] at heq
    have hlenEq : (wtToAbsListAux u m (Nat.le_of_lt hm)).1.length =
        (wtToAbsListAux v m (Nat.le_of_lt hm)).1.length := by
      rw [wtToAbsListAux_len, wtToAbsListAux_len]
    have hinj := List.append_inj heq hlenEq
    have htail : u ⟨m, hm⟩ = v ⟨m, hm⟩ := (List.cons.inj hinj.2).1
    intro i hi
    by_cases him : i.val = m
    · have hfin : i = ⟨m, hm⟩ := Fin.ext him
      rw [hfin]; exact htail
    · exact ih (Nat.le_of_lt hm) hinj.1 i (by omega)

private theorem dom_add_rho2_pos {n : Nat} (lam : Wt n) (hdom : IsDomWt lam) :
    ∀ i : Fin n, 0 < wtAdd lam (rho2 n) i := by
  intro i
  have h1 := hdom.1 i
  unfold wtAdd
  rw [rho2_val]
  have hi : i.val < n := i.isLt
  omega

private theorem dom_add_rho2_dec {n : Nat} (lam : Wt n) (hdom : IsDomWt lam) :
    ∀ (i j : Fin n), i.val < j.val → wtAdd lam (rho2 n) j < wtAdd lam (rho2 n) i := by
  intro i j hij
  have h1 := hdom.2 i j hij
  unfold wtAdd
  rw [rho2_val, rho2_val]
  have hj : j.val < n := j.isLt
  omega

private theorem part1_linear_independence (n : Nat) (lam : Wt n) (hlam : IsDomWt lam) :
    ∃ F : Wt n → Int,
      IsWeylAlt n F ∧
      F (wtAdd lam (rho2 n)) = 1 ∧
      (∀ mu : Wt n, IsDomWt mu → mu ≠ lam → F (wtAdd mu (rho2 n)) = 0) := by
  let target := (wtToAbsList (wtAdd lam (rho2 n))).1
  refine ⟨domIndicator n target, domIndicator_isWeylAlt n target, ?_, ?_⟩
  · have hsp := wtToAbsListAux_strict_pos (wtAdd lam (rho2 n))
      (dom_add_rho2_pos lam hlam) (dom_add_rho2_dec lam hlam) n (Nat.le_refl n)
    dsimp only [domIndicator]
    have hsort : sortDescList target = (target, 1) := sortDescList_of_strictDesc target hsp.2.2
    have h2 : (wtToAbsList (wtAdd lam (rho2 n))).2 = 1 := hsp.1
    change (if (sortDescList target).1 = target
      then (wtToAbsList (wtAdd lam (rho2 n))).2 * (sortDescList target).2 else 0) = 1
    rw [hsort, h2]
    simp
  · intro mu hmu hne
    have hsp := wtToAbsListAux_strict_pos (wtAdd mu (rho2 n))
      (dom_add_rho2_pos mu hmu) (dom_add_rho2_dec mu hmu) n (Nat.le_refl n)
    dsimp only [domIndicator]
    have hsort : sortDescList (wtToAbsList (wtAdd mu (rho2 n))).1 =
        ((wtToAbsList (wtAdd mu (rho2 n))).1, 1) :=
      sortDescList_of_strictDesc _ hsp.2.2
    rw [hsort]
    have hneL : (wtToAbsList (wtAdd mu (rho2 n))).1 ≠ target := by
      intro heq
      apply hne
      funext i
      have hi := wtToAbsListAux_pos_inj (wtAdd mu (rho2 n)) (wtAdd lam (rho2 n))
        (dom_add_rho2_pos mu hmu) (dom_add_rho2_pos lam hlam) n (Nat.le_refl n) heq i i.isLt
      unfold wtAdd at hi
      omega
    simp [hneL]

/-! ## Section 3: Parts 2 & 3 — Spin ⊗ Spin and Exterior ⊗ Spin Fusion Rules -/

private def spinEval {n : Nat} (F : Wt n → Int) : (m : Nat) → m ≤ n → Wt n → Int
  | 0, _, u => F u
  | m + 1, hm, u =>
    spinEval F m (Nat.le_of_lt hm) (wtAdd u (wtBasis ⟨m, hm⟩ 1)) +
    spinEval F m (Nat.le_of_lt hm) (wtAdd u (wtBasis ⟨m, hm⟩ (-1)))

private theorem spinEval_succ {n : Nat} (F : Wt n → Int) (m : Nat) (hm : m + 1 ≤ n) (u : Wt n) :
    spinEval F (m + 1) hm u =
      spinEval F m (Nat.le_of_lt hm) (wtAdd u (wtBasis ⟨m, hm⟩ 1)) +
      spinEval F m (Nat.le_of_lt hm) (wtAdd u (wtBasis ⟨m, hm⟩ (-1))) := rfl

private theorem spinEval_congr_idx {n : Nat} (F : Wt n → Int) {m1 m2 : Nat}
    (h1 : m1 ≤ n) (h2 : m2 ≤ n) (hm : m1 = m2) (u : Wt n) :
    spinEval F m1 h1 u = spinEval F m2 h2 u := by
  subst hm; rfl

private theorem evalWtChain_shift_spinCharAux {n : Nat} (F : Wt n → Int) :
    ∀ (m : Nat) (hm : m ≤ n) (u : Wt n),
      evalWtChain F (shiftChain u (spinCharAux n m hm)) = spinEval F m hm u
  | 0, _, u => by
    simp only [spinCharAux, shiftChain, List.map_cons, List.map_nil, evalWtChain,
      wtAdd_zero_left, spinEval]
    omega
  | m + 1, hm, u => by
    simp only [spinCharAux, spinStep, shiftChain, List.map_append, List.map_map,
      evalWtChain_append, spinEval_succ]
    have h1 : evalWtChain F ((spinCharAux n m (Nat.le_of_lt hm)).map
        ((fun t => (t.1, wtAdd t.2 u)) ∘ (fun t => (t.1, wtAdd t.2 (wtBasis ⟨m, hm⟩ 1))))) =
        evalWtChain F (shiftChain (wtAdd u (wtBasis ⟨m, hm⟩ 1)) (spinCharAux n m (Nat.le_of_lt hm))) := by
      have hmap : ((spinCharAux n m (Nat.le_of_lt hm)).map
          ((fun t => (t.1, wtAdd t.2 u)) ∘ (fun t => (t.1, wtAdd t.2 (wtBasis ⟨m, hm⟩ 1))))) =
          shiftChain (wtAdd u (wtBasis ⟨m, hm⟩ 1)) (spinCharAux n m (Nat.le_of_lt hm)) := by
        unfold shiftChain
        apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply, wtAdd_assoc, wtAdd_comm (wtBasis ⟨m, hm⟩ 1) u]
      rw [hmap]
    have h2 : evalWtChain F ((spinCharAux n m (Nat.le_of_lt hm)).map
        ((fun t => (t.1, wtAdd t.2 u)) ∘ (fun t => (t.1, wtAdd t.2 (wtBasis ⟨m, hm⟩ (-1)))))) =
        evalWtChain F (shiftChain (wtAdd u (wtBasis ⟨m, hm⟩ (-1))) (spinCharAux n m (Nat.le_of_lt hm))) := by
      have hmap : ((spinCharAux n m (Nat.le_of_lt hm)).map
          ((fun t => (t.1, wtAdd t.2 u)) ∘ (fun t => (t.1, wtAdd t.2 (wtBasis ⟨m, hm⟩ (-1)))))) =
          shiftChain (wtAdd u (wtBasis ⟨m, hm⟩ (-1))) (spinCharAux n m (Nat.le_of_lt hm)) := by
        unfold shiftChain
        apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply, wtAdd_assoc, wtAdd_comm (wtBasis ⟨m, hm⟩ (-1)) u]
      rw [hmap]
    rw [h1, h2, evalWtChain_shift_spinCharAux F m (Nat.le_of_lt hm),
      evalWtChain_shift_spinCharAux F m (Nat.le_of_lt hm)]

private theorem spinEval_swapAdj {n : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (k : Nat) (hk : k + 1 < n) :
    ∀ (m : Nat) (hm : m ≤ n), m ≤ k → ∀ u : Wt n,
      spinEval F m hm (swapAdj k hk u) = -spinEval F m hm u
  | 0, _, _, u => hF.1 k hk u
  | m + 1, hm, hmk, u => by
    rw [spinEval_succ, spinEval_succ]
    have h1 : m ≠ k := by omega
    have h2 : m ≠ k + 1 := by omega
    rw [swapAdj_wtAdd_wtBasis_disjoint k hk ⟨m, hm⟩ 1 u h1 h2,
      swapAdj_wtAdd_wtBasis_disjoint k hk ⟨m, hm⟩ (-1) u h1 h2,
      spinEval_swapAdj hF k hk m (Nat.le_of_lt hm) (by omega),
      spinEval_swapAdj hF k hk m (Nat.le_of_lt hm) (by omega)]
    omega

private theorem spinEval_adj_zero {n : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (m : Nat) (hm : m ≤ n) (k : Nat) (hk : k + 1 < n) (hmk : m ≤ k) (u : Wt n)
    (heq : u ⟨k, Nat.lt_of_succ_lt hk⟩ = u ⟨k + 1, hk⟩) :
    spinEval F m hm u = 0 := by
  have h1 := spinEval_swapAdj hF k hk m hm hmk u
  rw [swapAdj_eq_self k hk u heq] at h1
  omega

private theorem spinEval_negLast {n : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (hn : 0 < n) :
    ∀ (m : Nat) (hm : m ≤ n), m < n → ∀ u : Wt n,
      spinEval F m hm (negLast u) = -spinEval F m hm u
  | 0, _, _, u => hF.2 hn u
  | m + 1, hm, hmn, u => by
    rw [spinEval_succ, spinEval_succ]
    have hr : m + 1 ≠ n := by omega
    rw [negLast_wtAdd_wtBasis_disjoint ⟨m, hm⟩ 1 u hr,
      negLast_wtAdd_wtBasis_disjoint ⟨m, hm⟩ (-1) u hr,
      spinEval_negLast hF hn m (Nat.le_of_lt hm) (by omega),
      spinEval_negLast hF hn m (Nat.le_of_lt hm) (by omega)]
    omega

private theorem spinEval_last_zero {n : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (hn : 0 < n) (m : Nat) (hm : m ≤ n) (hmn : m < n) (u : Wt n)
    (hzero : u ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩ = 0) :
    spinEval F m hm u = 0 := by
  have h1 := spinEval_negLast hF hn m hm hmn u
  rw [negLast_eq_self hn u hzero] at h1
  omega

private def spinBlockWt {n : Nat} (base : Wt n) (m k hi : Nat) : Wt n :=
  fun r =>
    if m ≤ r.val ∧ r.val < hi then
      if r.val < k then base r + 1 else base r - 1
    else base r

private theorem spinEval_block_reduce {n : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (base : Wt n) (hi : Nat) (hhi : hi ≤ n)
    (hstep2 : ∀ (k : Nat) (hk : k + 1 < hi),
      base ⟨k, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hk) hhi⟩ =
        base ⟨k + 1, Nat.lt_of_lt_of_le hk hhi⟩ + 2) :
    ∀ (d : Nat) (hd : d ≤ hi),
      spinEval F hi hhi base =
        sumRange (hi - d) d (fun k =>
          spinEval F (hi - d) (by omega) (spinBlockWt base (hi - d) k hi)) := by
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero, sumRange]
    have hEq : spinBlockWt base hi hi hi = base := by
      funext r; unfold spinBlockWt
      have hnot : ¬(hi ≤ r.val ∧ r.val < hi) := by omega
      simp [hnot]
    rw [hEq]
  | succ d ih =>
    rw [ih (by omega)]
    let m := hi - (d + 1)
    have hm1 : hi - d = m + 1 := by omega
    have hm_lt : m < n := by omega
    have hEqSum : sumRange (hi - d) d (fun k =>
        spinEval F (hi - d) (by omega) (spinBlockWt base (hi - d) k hi)) =
      sumRange (m + 1) d (fun k =>
        spinEval F (m + 1) (by omega) (spinBlockWt base (m + 1) k hi)) := by
      have hlo : ∀ {a b : Nat} (h : a = b) (f : Nat → Int), sumRange a d f = sumRange b d f := by
        intro a b h f; subst h; rfl
      rw [hlo hm1]
      apply sumRange_congr (m + 1) d
      intro k _ _
      rw [spinEval_congr_idx F (by omega) (by omega) hm1, hm1]
    rw [hEqSum]
    have hsplit : sumRange (m + 1) d (fun k =>
        spinEval F (m + 1) (by omega) (spinBlockWt base (m + 1) k hi)) =
      spinEval F (m + 1) (by omega) (spinBlockWt base (m + 1) (m + 1) hi) +
        (if d = 0 then 0 else
          sumRange (m + 2) (d - 1) (fun k =>
            spinEval F (m + 1) (by omega) (spinBlockWt base (m + 1) k hi))) := by
      cases d with
      | zero => simp [sumRange]
      | succ d' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact sumRange_shift (m + 1) d' _
    have hstep_first :
        spinEval F (m + 1) (by omega) (spinBlockWt base (m + 1) (m + 1) hi) =
        spinEval F m (by omega) (spinBlockWt base m m hi) +
        spinEval F m (by omega) (spinBlockWt base m (m + 1) hi) := by
      rw [spinEval_succ]
      have hplus : wtAdd (spinBlockWt base (m + 1) (m + 1) hi) (wtBasis ⟨m, hm_lt⟩ 1) =
          spinBlockWt base m (m + 1) hi := by
        funext r; unfold wtAdd spinBlockWt wtBasis
        by_cases hr : r.val = m
        · have hfin : r = ⟨m, hm_lt⟩ := Fin.ext hr
          have hc1 : ¬(m + 1 ≤ m) := by omega
          have hc2 : m < hi := by omega
          rw [hfin]
          simp [hc1, hc2]
        · have hfin : r ≠ ⟨m, hm_lt⟩ := fun h => hr (congrArg Fin.val h)
          by_cases hcond : m + 1 ≤ r.val ∧ r.val < hi
          · have hcond2 : m ≤ r.val ∧ r.val < hi := by omega
            have hcond3 : ¬(r.val < m + 1) := by omega
            simp [hfin, hcond, hcond2, hcond3]
          · have hcond2 : ¬(m ≤ r.val ∧ r.val < hi) := by omega
            simp [hfin, hcond, hcond2]
      have hminus : wtAdd (spinBlockWt base (m + 1) (m + 1) hi) (wtBasis ⟨m, hm_lt⟩ (-1)) =
          spinBlockWt base m m hi := by
        funext r; unfold wtAdd spinBlockWt wtBasis
        by_cases hr : r.val = m
        · have hfin : r = ⟨m, hm_lt⟩ := Fin.ext hr
          have hc1 : ¬(m + 1 ≤ m) := by omega
          have hc2 : m < hi := by omega
          rw [hfin]
          dsimp only
          simp [hc1, hc2]
          omega
        · have hfin : r ≠ ⟨m, hm_lt⟩ := fun h => hr (congrArg Fin.val h)
          by_cases hcond : m + 1 ≤ r.val ∧ r.val < hi
          · have hcond2 : m ≤ r.val ∧ r.val < hi := by omega
            have hcond3 : ¬(r.val < m + 1) := by omega
            have hcond4 : ¬(r.val < m) := by omega
            simp [hfin, hcond, hcond2, hcond3, hcond4]
          · have hcond2 : ¬(m ≤ r.val ∧ r.val < hi) := by omega
            simp [hfin, hcond, hcond2]
      rw [hplus, hminus]
      omega
    have hstep_rest : ∀ k, m + 2 ≤ k → k ≤ hi →
        spinEval F (m + 1) (by omega) (spinBlockWt base (m + 1) k hi) =
        spinEval F m (by omega) (spinBlockWt base m k hi) := by
      intro k hk1 hk2
      rw [spinEval_succ]
      have hplus : wtAdd (spinBlockWt base (m + 1) k hi) (wtBasis ⟨m, hm_lt⟩ 1) =
          spinBlockWt base m k hi := by
        funext r; unfold wtAdd spinBlockWt wtBasis
        by_cases hr : r.val = m
        · have hfin : r = ⟨m, hm_lt⟩ := Fin.ext hr
          have hc1 : ¬(m + 1 ≤ m) := by omega
          have hc2 : m < hi := by omega
          have hc3 : m < k := by omega
          rw [hfin]
          simp [hc1, hc2, hc3]
        · have hfin : r ≠ ⟨m, hm_lt⟩ := fun h => hr (congrArg Fin.val h)
          by_cases hcond : m + 1 ≤ r.val ∧ r.val < hi
          · have hcond2 : m ≤ r.val ∧ r.val < hi := by omega
            simp [hfin, hcond, hcond2]
          · have hcond2 : ¬(m ≤ r.val ∧ r.val < hi) := by omega
            simp [hfin, hcond, hcond2]
      have hzero : spinEval F m (by omega)
          (wtAdd (spinBlockWt base (m + 1) k hi) (wtBasis ⟨m, hm_lt⟩ (-1))) = 0 := by
        apply spinEval_adj_zero hF m (by omega) m (by omega) (Nat.le_refl m)
        have hbase := hstep2 m (by omega)
        unfold wtAdd spinBlockWt wtBasis
        have hne : (⟨m + 1, by omega⟩ : Fin n) ≠ ⟨m, hm_lt⟩ := by
          intro h; have hv : m + 1 = m := congrArg Fin.val h; omega
        have hc1 : ¬(m + 1 ≤ m ∧ m < hi) := by omega
        have hc2 : m + 1 ≤ m + 1 ∧ m + 1 < hi := by omega
        have hc3 : m + 1 < k := by omega
        simp [hne, hc1, hc2, hc3]
        omega
      rw [hplus, hzero]
      omega
    rw [hsplit, hstep_first]
    cases d with
    | zero =>
      simp only [↓reduceIte, Int.add_zero]
      change spinEval F m (by omega) (spinBlockWt base m m hi) +
        spinEval F m (by omega) (spinBlockWt base m (m + 1) hi) =
        sumRange m 1 (fun k => spinEval F m (by omega) (spinBlockWt base m k hi))
      rfl
    | succ d' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hcongr : sumRange (m + 2) d' (fun k =>
          spinEval F (m + 1) (by omega) (spinBlockWt base (m + 1) k hi)) =
        sumRange (m + 2) d' (fun k =>
          spinEval F m (by omega) (spinBlockWt base m k hi)) :=
        sumRange_congr (m + 2) d' _ _ (fun k hk1 hk2 => hstep_rest k hk1 (by omega))
      rw [hcongr]
      have hR : sumRange m (d' + 2) (fun k =>
          spinEval F m (by omega) (spinBlockWt base m k hi)) =
        spinEval F m (by omega) (spinBlockWt base m m hi) +
        (spinEval F m (by omega) (spinBlockWt base m (m + 1) hi) +
          sumRange (m + 2) d' (fun k =>
            spinEval F m (by omega) (spinBlockWt base m k hi))) := by
        rw [sumRange_shift m (d' + 1), sumRange_shift (m + 1) d']
      change _ = sumRange m (d' + 2) (fun k =>
        spinEval F m (by omega) (spinBlockWt base m k hi))
      rw [hR]
      omega

private theorem evalWtChain_spinSpinRHSAux {n : Nat} (F : Wt n → Int) (m : Nat) :
    evalWtChain F (spinSpinRHSAux n m) = sumRange 0 m (fun k => F (wtAdd (extWt n k) (rho2 n))) := by
  induction m with
  | zero => simp [spinSpinRHSAux, evalWtChain, sumRange]
  | succ m ih =>
    simp only [spinSpinRHSAux, evalWtChain_append, evalWtChain, sumRange_succ, ih, Nat.zero_add]
    omega

private theorem part2_spin_spin (n : Nat) (_hn : 1 ≤ n) :
    AltEq n (shiftChain (wtAdd (spinWt n) (rho2 n)) (spinChar n)) (spinSpinRHS n) := by
  intro F hF
  unfold spinChar spinSpinRHS
  rw [evalWtChain_shift_spinCharAux F n (Nat.le_refl n), evalWtChain_spinSpinRHSAux]
  have hstep2 : ∀ (k : Nat) (hk : k + 1 < n),
      wtAdd (spinWt n) (rho2 n) ⟨k, Nat.lt_of_succ_lt hk⟩ =
        wtAdd (spinWt n) (rho2 n) ⟨k + 1, hk⟩ + 2 := by
    intro k hk
    unfold wtAdd spinWt
    rw [rho2_val, rho2_val]
    dsimp only
    omega
  have hred := spinEval_block_reduce hF (wtAdd (spinWt n) (rho2 n)) n (Nat.le_refl n) hstep2 n (Nat.le_refl n)
  rw [hred]
  simp only [Nat.sub_self]
  apply sumRange_congr 0 n
  intro k _ _
  unfold spinEval
  congr 1
  funext r
  unfold spinBlockWt wtAdd spinWt extWt
  have hr : 0 ≤ r.val ∧ r.val < n := ⟨Nat.zero_le _, r.isLt⟩
  by_cases hrk : r.val < k <;> (simp [hr, hrk]; omega)

private def extSpinTailWt (n i m : Nat) : Wt n :=
  fun r =>
    if m ≤ r.val then wtAdd (extWt n i) (rho2 n) r + 1
    else wtAdd (extWt n i) (rho2 n) r

private theorem extSpin_block2_reduce {n i : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (hn : 1 ≤ n) (hi : i ≤ n) :
    ∀ (d : Nat), d ≤ n - i →
      spinEval F n (Nat.le_refl n) (wtAdd (extWt n i) (rho2 n)) =
        spinEval F (n - d) (by omega) (extSpinTailWt n i (n - d)) := by
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    congr 1
    funext r; unfold extSpinTailWt
    have hnot : ¬(n ≤ r.val) := by omega
    simp [hnot]
  | succ d ih =>
    rw [ih (by omega)]
    let m := n - (d + 1)
    have hm1 : n - d = m + 1 := by omega
    have hm_lt : m < n := by omega
    have hEq : spinEval F (n - d) (by omega) (extSpinTailWt n i (n - d)) =
        spinEval F (m + 1) (by omega) (extSpinTailWt n i (m + 1)) := by
      rw [spinEval_congr_idx F (by omega) (by omega) hm1, hm1]
    rw [hEq, spinEval_succ]
    have hplus : wtAdd (extSpinTailWt n i (m + 1)) (wtBasis ⟨m, hm_lt⟩ 1) =
        extSpinTailWt n i m := by
      funext r; unfold wtAdd extSpinTailWt wtBasis
      by_cases hr : r.val = m
      · have hfin : r = ⟨m, hm_lt⟩ := Fin.ext hr
        have h1 : ¬(m + 1 ≤ m) := by omega
        rw [hfin]; simp [h1]
      · have hfin : r ≠ ⟨m, hm_lt⟩ := fun h => hr (congrArg Fin.val h)
        by_cases h1 : m + 1 ≤ r.val
        · have h2 : m ≤ r.val := by omega
          simp [hfin, h1, h2]
        · have h2 : ¬(m ≤ r.val) := by omega
          simp [hfin, h1, h2]
    have hzero : spinEval F m (by omega)
        (wtAdd (extSpinTailWt n i (m + 1)) (wtBasis ⟨m, hm_lt⟩ (-1))) = 0 := by
      cases d with
      | zero =>
        apply spinEval_last_zero hF hn m (by omega) (by omega)
        have hval : n - 1 = m := by omega
        have hfin : (⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩ : Fin n) = ⟨m, hm_lt⟩ := Fin.ext hval
        rw [hfin]
        unfold wtAdd extSpinTailWt wtBasis
        unfold wtAdd extWt
        rw [rho2_val]
        have hc1 : ¬(m + 1 ≤ m) := by omega
        have hc2 : ¬(m < i) := by omega
        dsimp only
        simp only [hc1, hc2, ↓reduceIte]
        omega
      | succ d' =>
        apply spinEval_adj_zero hF m (by omega) m (by omega) (Nat.le_refl m)
        unfold wtAdd extSpinTailWt wtBasis
        unfold wtAdd extWt
        rw [rho2_val, rho2_val]
        have hne : (⟨m + 1, by omega⟩ : Fin n) ≠ ⟨m, hm_lt⟩ := by
          intro h; have hv : m + 1 = m := congrArg Fin.val h; omega
        have hc1 : ¬(m + 1 ≤ m) := by omega
        have hc2 : m + 1 ≤ m + 1 := Nat.le_refl _
        have hc3 : ¬(m < i) := by omega
        have hc4 : ¬(m + 1 < i) := by omega
        dsimp only
        simp only [hne, hc1, hc2, hc3, hc4, ↓reduceIte]
        omega
    rw [hplus, hzero]
    dsimp only [m]
    omega

private theorem evalWtChain_extSpinRHSAux {n : Nat} (F : Wt n → Int) (m : Nat) :
    evalWtChain F (extSpinRHSAux n m) =
      sumRange 0 m (fun k => F (wtAdd (wtAdd (extWt n k) (spinWt n)) (rho2 n))) := by
  induction m with
  | zero => simp [extSpinRHSAux, evalWtChain, sumRange]
  | succ m ih =>
    simp only [extSpinRHSAux, evalWtChain_append, evalWtChain, sumRange_succ, ih, Nat.zero_add]
    omega

private theorem part3_ext_spin (n i : Nat) (hn : 1 ≤ n) (hi : i ≤ n) :
    AltEq n (shiftChain (wtAdd (extWt n i) (rho2 n)) (spinChar n)) (extSpinRHS n i) := by
  intro F hF
  unfold spinChar extSpinRHS
  rw [evalWtChain_shift_spinCharAux F n (Nat.le_refl n), evalWtChain_extSpinRHSAux]
  have hb2 := extSpin_block2_reduce hF hn hi (n - i) (Nat.le_refl _)
  have hni : n - (n - i) = i := by omega
  have hb2' : spinEval F n (Nat.le_refl n) (wtAdd (extWt n i) (rho2 n)) =
      spinEval F i hi (extSpinTailWt n i i) := by
    rw [hb2]
    rw [spinEval_congr_idx F (by omega) hi hni, hni]
  rw [hb2']
  have hstep2 : ∀ (k : Nat) (hk : k + 1 < i),
      extSpinTailWt n i i ⟨k, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hk) hi⟩ =
        extSpinTailWt n i i ⟨k + 1, Nat.lt_of_lt_of_le hk hi⟩ + 2 := by
    intro k hk
    unfold extSpinTailWt wtAdd extWt
    rw [rho2_val, rho2_val]
    have h1 : ¬(i ≤ k) := by omega
    have h2 : ¬(i ≤ k + 1) := by omega
    have h3 : k < i := by omega
    simp only [h1, h2, h3, hk, ↓reduceIte]
    omega
  rw [spinEval_block_reduce hF (extSpinTailWt n i i) i hi hstep2 i (Nat.le_refl i)]
  simp only [Nat.sub_self]
  apply sumRange_congr 0 i
  intro k _ hk2
  unfold spinEval
  congr 1
  funext r
  unfold spinBlockWt extSpinTailWt wtAdd extWt spinWt
  by_cases hri : r.val < i
  · have hc1 : 0 ≤ r.val ∧ r.val < i := ⟨Nat.zero_le _, hri⟩
    have hc2 : ¬(i ≤ r.val) := by omega
    by_cases hrk : r.val < k <;> (simp [hc1, hc2, hrk]; omega)
  · have hc2 : i ≤ r.val := by omega
    have hrk : ¬(r.val < k) := by omega
    simp [hc2, hri, hrk]
    omega

/-! ## Section 4: Part 4 — Exterior ⊗ Exterior Fusion Rule, Dominance, and Distinctness -/

private def evalOnePlusT {n : Nat} (F : Wt n → Int) (d : Nat) (u : Wt n) : Int :=
  if d = 0 ∨ d = 1 then F u else 0

private def shiftStepOp {n : Nat} (r : Fin n) (c : Int) (G : Nat → Wt n → Int)
    (d : Nat) (u : Wt n) : Int :=
  G d u + (if d = 0 then 0 else G (d - 1) (wtAdd u (wtBasis r c)))

private theorem shiftStepOp_comm {n : Nat} (r1 r2 : Fin n) (c1 c2 : Int)
    (G : Nat → Wt n → Int) (d : Nat) (u : Wt n) :
    shiftStepOp r1 c1 (shiftStepOp r2 c2 G) d u =
      shiftStepOp r2 c2 (shiftStepOp r1 c1 G) d u := by
  unfold shiftStepOp
  cases d with
  | zero => simp
  | succ d =>
    cases d with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      omega
    | succ d' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hcomm : wtAdd (wtAdd u (wtBasis r1 c1)) (wtBasis r2 c2) =
          wtAdd (wtAdd u (wtBasis r2 c2)) (wtBasis r1 c1) := by
        rw [wtAdd_assoc, wtAdd_assoc, wtAdd_comm (wtBasis r1 c1)]
      rw [hcomm]
      omega

private theorem shiftStepOp_congr {n : Nat} (r : Fin n) (c : Int) {G1 G2 : Nat → Wt n → Int}
    (h : ∀ d u, G1 d u = G2 d u) (d : Nat) (u : Wt n) :
    shiftStepOp r c G1 d u = shiftStepOp r c G2 d u := by
  unfold shiftStepOp
  rw [h d u]
  by_cases hd : d = 0
  · simp [hd]
  · simp [hd, h (d - 1)]

private theorem shiftStepOp_shift {n : Nat} (r : Fin n) (c : Int) (G : Nat → Wt n → Int)
    (v : Wt n) (d : Nat) (u : Wt n) :
    shiftStepOp r c (fun k w => G k (wtAdd w v)) d u = shiftStepOp r c G d (wtAdd u v) := by
  unfold shiftStepOp
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    have hcomm : wtAdd (wtAdd u (wtBasis r c)) v = wtAdd (wtAdd u v) (wtBasis r c) := by
      rw [wtAdd_assoc, wtAdd_assoc, wtAdd_comm (wtBasis r c) v]
    rw [hcomm]

private def evalPoly {n : Nat} (G : Nat → Wt n → Int) (P : PolyChain n) (d : Nat) : Int :=
  sumRange 0 d (fun k => evalWtChain (G (d - k)) (P k))

private theorem evalPoly_congr {n : Nat} {G1 G2 : Nat → Wt n → Int}
    (h : ∀ d u, G1 d u = G2 d u) (P : PolyChain n) (d : Nat) :
    evalPoly G1 P d = evalPoly G2 P d := by
  unfold evalPoly
  apply sumRange_congr 0 d
  intro k _ _
  exact evalWtChain_congr (h (d - k)) (P k)

private theorem evalPoly_onePlusT {n : Nat} (F : Wt n → Int) (P : PolyChain n) (d : Nat) :
    evalWtChain F (onePlusTPoly P d) = evalPoly (evalOnePlusT F) P d := by
  cases d with
  | zero =>
    unfold onePlusTPoly evalPoly sumRange
    exact (evalWtChain_congr (fun _ => rfl) (P 0)).symm
  | succ d =>
    unfold evalPoly
    simp only [onePlusTPoly, evalWtChain_append]
    cases d with
    | zero =>
      rw [sumRange_succ]
      simp only [sumRange, Nat.zero_add]
      have h0 : evalWtChain (evalOnePlusT F (1 - 0)) (P 0) = evalWtChain F (P 0) :=
        evalWtChain_congr (fun _ => rfl) (P 0)
      have h1 : evalWtChain (evalOnePlusT F (1 - 1)) (P 1) = evalWtChain F (P 1) :=
        evalWtChain_congr (fun _ => rfl) (P 1)
      rw [h0, h1]
      omega
    | succ d' =>
      rw [sumRange_succ, sumRange_succ]
      simp only [Nat.zero_add]
      have hpre : sumRange 0 d' (fun k => evalWtChain (evalOnePlusT F (d' + 2 - k)) (P k)) = 0 := by
        apply sumRange_zero
        intro k _ hk
        have hcond : ¬(d' + 2 - k = 0 ∨ d' + 2 - k = 1) := by omega
        rw [evalWtChain_congr (G := fun _ => 0) (fun u => by simp [evalOnePlusT, hcond]) (P k),
          evalWtChain_zero]
      rw [hpre]
      have h1 : evalWtChain (evalOnePlusT F (d' + 2 - (d' + 1))) (P (d' + 1)) =
          evalWtChain F (P (d' + 1)) :=
        evalWtChain_congr (fun u => by
          have hc : d' + 2 - (d' + 1) = 1 := by omega
          simp [evalOnePlusT, hc]) _
      have h2 : evalWtChain (evalOnePlusT F (d' + 2 - (d' + 2))) (P (d' + 2)) =
          evalWtChain F (P (d' + 2)) :=
        evalWtChain_congr (fun u => by
          have hc : d' + 2 - (d' + 2) = 0 := by omega
          simp [evalOnePlusT, hc]) _
      have hidx : d' + 1 + 1 = d' + 2 := rfl
      rw [hidx, h1, h2]
      omega

private theorem evalPoly_step_aux {n : Nat} (G : Nat → Wt n → Int) (r : Fin n) (c : Int)
    (P : PolyChain n) (d : Nat) :
    evalPoly G (fun k => match k with | 0 => P 0 | k' + 1 => P (k' + 1) ++ shiftChain (wtBasis r c) (P k')) d =
      evalPoly (shiftStepOp r c G) P d := by
  unfold evalPoly shiftStepOp
  cases d with
  | zero => simp [sumRange]
  | succ d =>
    have hL : sumRange 0 (d + 1) (fun k => evalWtChain (G (d + 1 - k))
        (match k with | 0 => P 0 | k' + 1 => P (k' + 1) ++ shiftChain (wtBasis r c) (P k'))) =
        evalWtChain (G (d + 1)) (P 0) +
        sumRange 1 d (fun k =>
          evalWtChain (G (d + 1 - k)) (P k) +
          evalWtChain (fun u => G (d + 1 - k) (wtAdd u (wtBasis r c))) (P (k - 1))) := by
      rw [sumRange_shift 0 d]
      congr 1
      apply sumRange_congr 1 d
      intro k hk1 _
      cases k with
      | zero => omega
      | succ k' => simp [evalWtChain_append, evalWtChain_shift]
    have hR : sumRange 0 (d + 1) (fun k =>
        evalWtChain (fun u => G (d + 1 - k) u +
          (if d + 1 - k = 0 then 0 else G (d + 1 - k - 1) (wtAdd u (wtBasis r c)))) (P k)) =
      sumRange 0 (d + 1) (fun k => evalWtChain (G (d + 1 - k)) (P k)) +
      sumRange 0 (d + 1) (fun k =>
        if d + 1 - k = 0 then 0 else
          evalWtChain (fun u => G (d + 1 - k - 1) (wtAdd u (wtBasis r c))) (P k)) := by
      rw [← sumRange_add]
      apply sumRange_congr 0 (d + 1)
      intro k _ _
      by_cases h0 : d + 1 - k = 0
      · simp only [h0, ↓reduceIte, Int.add_zero]
      · simp only [h0, ↓reduceIte]
        exact evalWtChain_add _ _ _
    rw [hL, sumRange_add, hR]
    have hfirst : evalWtChain (G (d + 1)) (P 0) +
        sumRange 1 d (fun k => evalWtChain (G (d + 1 - k)) (P k)) =
        sumRange 0 (d + 1) (fun k => evalWtChain (G (d + 1 - k)) (P k)) :=
      (sumRange_shift 0 d (fun k => evalWtChain (G (d + 1 - k)) (P k))).symm
    have hsecond : sumRange 0 (d + 1) (fun k =>
        if d + 1 - k = 0 then 0 else
          evalWtChain (fun u => G (d + 1 - k - 1) (wtAdd u (wtBasis r c))) (P k)) =
      sumRange 1 d (fun k =>
        evalWtChain (fun u => G (d + 1 - k) (wtAdd u (wtBasis r c))) (P (k - 1))) := by
      rw [sumRange_succ 0 d]
      simp only [Nat.zero_add, Nat.sub_self, ↓reduceIte, Int.add_zero]
      have hshift : ∀ m : Nat, m ≤ d →
          sumRange 0 m (fun k =>
            if d + 1 - k = 0 then 0 else
              evalWtChain (fun u => G (d + 1 - k - 1) (wtAdd u (wtBasis r c))) (P k)) =
          sumRange 1 m (fun k =>
            evalWtChain (fun u => G (d + 1 - k) (wtAdd u (wtBasis r c))) (P (k - 1))) := by
        intro m hm
        induction m with
        | zero =>
          simp only [sumRange, Nat.sub_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        | succ m ih =>
          rw [sumRange_succ 0 m, sumRange_succ 1 m, ih (by omega)]
          have hne : d + 1 - (0 + m + 1) ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          have h1 : d + 1 - (0 + m + 1) - 1 = d + 1 - (1 + m + 1) := by omega
          have h2 : 0 + m + 1 = 1 + m + 1 - 1 := by omega
          rw [h1, h2]
      exact hshift d (Nat.le_refl d)
    rw [← hfirst, hsecond]
    omega

private def negEval {n : Nat} (F : Wt n → Int) : (m : Nat) → m ≤ n → Nat → Wt n → Int
  | 0, _, d, u => evalOnePlusT F d u
  | m + 1, hm, d, u =>
    shiftStepOp ⟨n - (m + 1), Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hm) (Nat.succ_pos m)⟩ (-2)
      (negEval F m (Nat.le_of_lt hm)) d u

private theorem negEval_succ {n : Nat} (F : Wt n → Int) (m : Nat) (hm : m + 1 ≤ n)
    (d : Nat) (u : Wt n) :
    negEval F (m + 1) hm d u =
      shiftStepOp ⟨n - (m + 1), Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hm) (Nat.succ_pos m)⟩ (-2)
        (negEval F m (Nat.le_of_lt hm)) d u := rfl

private theorem negEval_congr_idx {n : Nat} (F : Wt n → Int) {m1 m2 : Nat}
    (h1 : m1 ≤ n) (h2 : m2 ≤ n) (hm : m1 = m2) (d : Nat) (u : Wt n) :
    negEval F m1 h1 d u = negEval F m2 h2 d u := by
  subst hm; rfl

private theorem negEval_shift {n : Nat} (F : Wt n → Int) (v : Wt n) :
    ∀ (m : Nat) (hm : m ≤ n) (d : Nat) (u : Wt n),
      negEval (fun w => F (wtAdd w v)) m hm d u = negEval F m hm d (wtAdd u v)
  | 0, _, d, u => by unfold negEval evalOnePlusT; rfl
  | m + 1, hm, d, u => by
    rw [negEval_succ, negEval_succ]
    rw [shiftStepOp_congr _ _ (fun k w => negEval_shift F v m (Nat.le_of_lt hm) k w)]
    exact shiftStepOp_shift _ _ (negEval F m (Nat.le_of_lt hm)) v d u

private def posEval {n : Nat} (G : Nat → Wt n → Int) : (m : Nat) → m ≤ n → Nat → Wt n → Int
  | 0, _, d, u => G d u
  | m + 1, hm, d, u =>
    shiftStepOp ⟨m, hm⟩ 2 (posEval G m (Nat.le_of_lt hm)) d u

private theorem posEval_succ {n : Nat} (G : Nat → Wt n → Int) (m : Nat) (hm : m + 1 ≤ n)
    (d : Nat) (u : Wt n) :
    posEval G (m + 1) hm d u = shiftStepOp ⟨m, hm⟩ 2 (posEval G m (Nat.le_of_lt hm)) d u := rfl

private theorem posEval_congr_idx {n : Nat} (G : Nat → Wt n → Int) {m1 m2 : Nat}
    (h1 : m1 ≤ n) (h2 : m2 ≤ n) (hm : m1 = m2) (d : Nat) (u : Wt n) :
    posEval G m1 h1 d u = posEval G m2 h2 d u := by
  subst hm; rfl

private theorem posEval_congr_fn {n : Nat} {G1 G2 : Nat → Wt n → Int}
    (h : ∀ d u, G1 d u = G2 d u) :
    ∀ (m : Nat) (hm : m ≤ n) (d : Nat) (u : Wt n),
      posEval G1 m hm d u = posEval G2 m hm d u
  | 0, _, d, u => h d u
  | m + 1, hm, d, u => by
    rw [posEval_succ, posEval_succ]
    exact shiftStepOp_congr _ _ (fun k w => posEval_congr_fn h m (Nat.le_of_lt hm) k w) d u

private theorem posEval_shift {n : Nat} (G : Nat → Wt n → Int) (v : Wt n) :
    ∀ (m : Nat) (hm : m ≤ n) (d : Nat) (u : Wt n),
      posEval (fun k w => G k (wtAdd w v)) m hm d u = posEval G m hm d (wtAdd u v)
  | 0, _, _, _ => rfl
  | m + 1, hm, d, u => by
    rw [posEval_succ, posEval_succ]
    rw [shiftStepOp_congr _ _ (fun k w => posEval_shift G v m (Nat.le_of_lt hm) k w)]
    exact shiftStepOp_shift _ _ (posEval G m (Nat.le_of_lt hm)) v d u

private def applyNegOp {n : Nat} (G : Nat → Wt n → Int) : (m : Nat) → m ≤ n → Nat → Wt n → Int
  | 0, _, d, u => G d u
  | m + 1, hm, d, u =>
    shiftStepOp ⟨n - (m + 1), Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hm) (Nat.succ_pos m)⟩ (-2)
      (applyNegOp G m (Nat.le_of_lt hm)) d u

private theorem applyNegOp_succ {n : Nat} (G : Nat → Wt n → Int) (m : Nat) (hm : m + 1 ≤ n)
    (d : Nat) (u : Wt n) :
    applyNegOp G (m + 1) hm d u =
      shiftStepOp ⟨n - (m + 1), Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hm) (Nat.succ_pos m)⟩ (-2)
        (applyNegOp G m (Nat.le_of_lt hm)) d u := rfl

private theorem applyNegOp_comm_step {n : Nat} (r : Fin n) (c : Int) (G : Nat → Wt n → Int) :
    ∀ (m : Nat) (hm : m ≤ n) (d : Nat) (u : Wt n),
      applyNegOp (shiftStepOp r c G) m hm d u = shiftStepOp r c (applyNegOp G m hm) d u
  | 0, _, _, _ => rfl
  | m + 1, hm, d, u => by
    rw [applyNegOp_succ,
      shiftStepOp_congr _ _ (fun k w => applyNegOp_comm_step r c G m (Nat.le_of_lt hm) k w),
      shiftStepOp_comm]
    exact shiftStepOp_congr r c (fun k w => (applyNegOp_succ G m hm k w).symm) d u

private theorem evalPoly_applyNegSteps {n : Nat} (G : Nat → Wt n → Int) (P : PolyChain n) :
    ∀ (m : Nat) (hm : m ≤ n) (d : Nat),
      evalPoly G (applyNegSteps n P m hm) d = evalPoly (applyNegOp G m hm) P d
  | 0, _, _ => rfl
  | m + 1, hm, d => by
    unfold applyNegSteps
    have hstep : evalPoly G (negPolyStep ⟨n - (m + 1),
        Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hm) (Nat.succ_pos m)⟩
        (applyNegSteps n P m (Nat.le_of_lt hm))) d =
      evalPoly (shiftStepOp ⟨n - (m + 1),
        Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hm) (Nat.succ_pos m)⟩ (-2) G)
        (applyNegSteps n P m (Nat.le_of_lt hm)) d :=
      evalPoly_step_aux G _ (-2) _ d
    rw [hstep, evalPoly_applyNegSteps _ P m (Nat.le_of_lt hm) d]
    exact evalPoly_congr (fun k w => applyNegOp_comm_step _ (-2) G m (Nat.le_of_lt hm) k w) P d

private theorem posEval_comm_step {n : Nat} (r : Fin n) (c : Int) (G : Nat → Wt n → Int) :
    ∀ (m : Nat) (hm : m ≤ n) (d : Nat) (u : Wt n),
      posEval (shiftStepOp r c G) m hm d u = shiftStepOp r c (posEval G m hm) d u
  | 0, _, _, _ => rfl
  | m + 1, hm, d, u => by
    rw [posEval_succ,
      shiftStepOp_congr _ _ (fun k w => posEval_comm_step r c G m (Nat.le_of_lt hm) k w),
      shiftStepOp_comm]
    exact shiftStepOp_congr r c (fun k w => (posEval_succ G m hm k w).symm) d u

private theorem evalPoly_applyPosSteps {n : Nat} (G : Nat → Wt n → Int) (P : PolyChain n) :
    ∀ (m : Nat) (hm : m ≤ n) (d : Nat),
      evalPoly G (applyPosSteps n P m hm) d = evalPoly (posEval G m hm) P d
  | 0, _, _ => rfl
  | m + 1, hm, d => by
    unfold applyPosSteps
    have hstep : evalPoly G (posPolyStep ⟨m, hm⟩ (applyPosSteps n P m (Nat.le_of_lt hm))) d =
      evalPoly (shiftStepOp ⟨m, hm⟩ 2 G) (applyPosSteps n P m (Nat.le_of_lt hm)) d :=
      evalPoly_step_aux G ⟨m, hm⟩ 2 _ d
    rw [hstep, evalPoly_applyPosSteps _ P m (Nat.le_of_lt hm) d]
    exact evalPoly_congr (fun k w => posEval_comm_step ⟨m, hm⟩ 2 G m (Nat.le_of_lt hm) k w) P d

private theorem applyNegOp_evalOnePlusT {n : Nat} (F : Wt n → Int) :
    ∀ (m : Nat) (hm : m ≤ n) (d : Nat) (u : Wt n),
      applyNegOp (evalOnePlusT F) m hm d u = negEval F m hm d u
  | 0, _, _, _ => rfl
  | m + 1, hm, d, u => by
    unfold applyNegOp
    rw [negEval_succ]
    exact shiftStepOp_congr _ _ (fun k w => applyNegOp_evalOnePlusT F m (Nat.le_of_lt hm) k w) d u

private theorem evalWtChain_shift_extChar {n : Nat} (F : Wt n → Int) (v : Wt n) (i : Nat) :
    evalWtChain F (shiftChain v (extChar n i)) =
      posEval (negEval F n (Nat.le_refl n)) n (Nat.le_refl n) i v := by
  unfold extChar extPoly
  rw [evalWtChain_shift, evalPoly_onePlusT, evalPoly_applyNegSteps, evalPoly_applyPosSteps]
  have hunit : evalPoly (posEval (applyNegOp (evalOnePlusT (fun u => F (wtAdd u v))) n (Nat.le_refl n)) n (Nat.le_refl n))
      (fun d => if d = 0 then [(1, wtZero n)] else []) i =
      posEval (applyNegOp (evalOnePlusT (fun u => F (wtAdd u v))) n (Nat.le_refl n)) n (Nat.le_refl n) i (wtZero n) := by
    unfold evalPoly
    rw [sumRange_single 0 i 0 _ (Nat.zero_le 0) (Nat.zero_le _)]
    · simp [evalWtChain]
    · intro k _ _ hk
      simp [hk, evalWtChain]
  rw [hunit]
  rw [posEval_congr_fn (fun d u => applyNegOp_evalOnePlusT _ n (Nat.le_refl n) d u)]
  rw [posEval_congr_fn (fun d u => negEval_shift F v n (Nat.le_refl n) d u)]
  rw [posEval_shift, wtAdd_zero_left]

/-! ### Section 4a: $S_n$-Alternation of `negEval` and `posEval` -/

private theorem shiftStepOp_swapAdj_disjoint {n : Nat} (k : Nat) (hk : k + 1 < n)
    (r : Fin n) (c : Int) (G : Nat → Wt n → Int)
    (hG : ∀ d u, G d (swapAdj k hk u) = -G d u)
    (hr1 : r.val ≠ k) (hr2 : r.val ≠ k + 1) (d : Nat) (u : Wt n) :
    shiftStepOp r c G d (swapAdj k hk u) = -shiftStepOp r c G d u := by
  unfold shiftStepOp
  rw [hG d u]
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    rw [swapAdj_wtAdd_wtBasis_disjoint k hk r c u hr1 hr2, hG (d - 1)]
    omega

private theorem shiftStepOp_swapAdj_pair {n : Nat} (k : Nat) (hk : k + 1 < n)
    (c : Int) (G : Nat → Wt n → Int)
    (hG : ∀ d u, G d (swapAdj k hk u) = -G d u) (d : Nat) (u : Wt n) :
    shiftStepOp ⟨k, Nat.lt_of_succ_lt hk⟩ c (shiftStepOp ⟨k + 1, hk⟩ c G) d (swapAdj k hk u) =
      -shiftStepOp ⟨k, Nat.lt_of_succ_lt hk⟩ c (shiftStepOp ⟨k + 1, hk⟩ c G) d u := by
  unfold shiftStepOp
  cases d with
  | zero =>
    simp only [↓reduceIte, Int.add_zero]
    exact hG 0 u
  | succ d =>
    cases d with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Int.add_zero]
      have h1 : (0 + 1 : Nat) = 1 := rfl
      rw [h1, hG 1 u, swapAdj_wtAdd_wtBasis_left k hk c u, swapAdj_wtAdd_wtBasis_right k hk c u,
        hG 0, hG 0]
      omega
    | succ d' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h2 : d' + 1 + 1 = d' + 2 := rfl
      have hboth : wtAdd (wtAdd (swapAdj k hk u) (wtBasis ⟨k, Nat.lt_of_succ_lt hk⟩ c)) (wtBasis ⟨k + 1, hk⟩ c) =
          swapAdj k hk (wtAdd (wtAdd u (wtBasis ⟨k, Nat.lt_of_succ_lt hk⟩ c)) (wtBasis ⟨k + 1, hk⟩ c)) := by
        rw [swapAdj_wtAdd_wtBasis_left k hk c u, swapAdj_wtAdd_wtBasis_right k hk c,
          wtAdd_assoc, wtAdd_assoc, wtAdd_comm (wtBasis ⟨k + 1, hk⟩ c)]
      rw [h2, hboth, hG (d' + 2) u, swapAdj_wtAdd_wtBasis_left k hk c u, swapAdj_wtAdd_wtBasis_right k hk c u,
        hG (d' + 1), hG (d' + 1), hG d']
      omega

private theorem negEval_swapAdj_below {n : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (k : Nat) (hk : k + 1 < n) :
    ∀ (m : Nat) (hm : m ≤ n), m ≤ n - (k + 2) → ∀ (d : Nat) (u : Wt n),
      negEval F m hm d (swapAdj k hk u) = -negEval F m hm d u
  | 0, _, _, d, u => by
    unfold negEval evalOnePlusT
    by_cases hd : d = 0 ∨ d = 1
    · simp [hd, hF.1 k hk u]
    · simp [hd]
  | m + 1, hm, hmb, d, u => by
    rw [negEval_succ, negEval_succ]
    apply shiftStepOp_swapAdj_disjoint k hk _ (-2) _
      (negEval_swapAdj_below hF k hk m (Nat.le_of_lt hm) (by omega))
    · dsimp only; omega
    · dsimp only; omega

private theorem negEval_swapAdj_above {n : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (k : Nat) (hk : k + 1 < n) :
    ∀ (s : Nat) (hs : n - k + s ≤ n) (d : Nat) (u : Wt n),
      negEval F (n - k + s) hs d (swapAdj k hk u) = -negEval F (n - k + s) hs d u
  | 0, hs, d, u => by
    have h0 : n - k + 0 = (n - (k + 2)) + 2 := by omega
    rw [negEval_congr_idx F hs (by omega) h0, negEval_congr_idx F hs (by omega) h0]
    rw [negEval_succ, negEval_succ]
    have hr1 : (⟨n - (n - (k + 2) + 2), by omega⟩ : Fin n) = ⟨k, Nat.lt_of_succ_lt hk⟩ :=
      Fin.ext (by dsimp only; omega)
    have hr2 : (⟨n - (n - (k + 2) + 1), by omega⟩ : Fin n) = ⟨k + 1, hk⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hr1]
    rw [shiftStepOp_congr _ _ (fun d' w => negEval_succ F (n - (k + 2)) (by omega) d' w),
      shiftStepOp_congr _ _ (fun d' w => negEval_succ F (n - (k + 2)) (by omega) d' w), hr2]
    exact shiftStepOp_swapAdj_pair k hk (-2) (negEval F (n - (k + 2)) (by omega))
      (negEval_swapAdj_below hF k hk (n - (k + 2)) (by omega) (Nat.le_refl _)) d u
  | s + 1, hs, d, u => by
    have h1 : n - k + (s + 1) = (n - k + s) + 1 := by omega
    rw [negEval_congr_idx F hs (by omega) h1, negEval_congr_idx F hs (by omega) h1]
    rw [negEval_succ, negEval_succ]
    apply shiftStepOp_swapAdj_disjoint k hk _ (-2) _
      (negEval_swapAdj_above hF k hk s (by omega))
    · dsimp only; omega
    · dsimp only; omega

private theorem negEval_full_swapAdj {n : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (k : Nat) (hk : k + 1 < n) (d : Nat) (u : Wt n) :
    negEval F n (Nat.le_refl n) d (swapAdj k hk u) = -negEval F n (Nat.le_refl n) d u := by
  have heq : n = n - k + k := by omega
  rw [negEval_congr_idx F (Nat.le_refl n) (by omega) heq,
    negEval_congr_idx F (Nat.le_refl n) (by omega) heq]
  exact negEval_swapAdj_above hF k hk k (by omega) d u

private theorem negEval_adj_zero {n : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (m : Nat) (hm : m ≤ n) (k : Nat) (hk : k + 1 < n) (hmk : m ≤ n - (k + 2))
    (d : Nat) (u : Wt n) (heq : u ⟨k, Nat.lt_of_succ_lt hk⟩ = u ⟨k + 1, hk⟩) :
    negEval F m hm d u = 0 := by
  have h1 := negEval_swapAdj_below hF k hk m hm hmk d u
  rw [swapAdj_eq_self k hk u heq] at h1
  omega

private theorem posEval_swapAdj {n : Nat} {G : Nat → Wt n → Int}
    (k : Nat) (hk : k + 1 < n) (hG : ∀ d u, G d (swapAdj k hk u) = -G d u) :
    ∀ (m : Nat) (hm : m ≤ n), m ≤ k → ∀ (d : Nat) (u : Wt n),
      posEval G m hm d (swapAdj k hk u) = -posEval G m hm d u
  | 0, _, _, d, u => hG d u
  | m + 1, hm, hmk, d, u => by
    rw [posEval_succ, posEval_succ]
    exact shiftStepOp_swapAdj_disjoint k hk ⟨m, hm⟩ 2 _
      (posEval_swapAdj k hk hG m (Nat.le_of_lt hm) (by omega)) (by dsimp only; omega) (by dsimp only; omega) d u

private theorem posEval_adj_zero {n : Nat} {G : Nat → Wt n → Int}
    (k : Nat) (hk : k + 1 < n) (hG : ∀ d u, G d (swapAdj k hk u) = -G d u)
    (m : Nat) (hm : m ≤ n) (hmk : m ≤ k) (d : Nat) (u : Wt n)
    (heq : u ⟨k, Nat.lt_of_succ_lt hk⟩ = u ⟨k + 1, hk⟩) :
    posEval G m hm d u = 0 := by
  have h1 := posEval_swapAdj k hk hG m hm hmk d u
  rw [swapAdj_eq_self k hk u heq] at h1
  omega

/-! ### Section 4b: Step 1 — Positive Block Reduction for `posEval` -/

private def posBlockWt {n : Nat} (base : Wt n) (lo k : Nat) : Wt n :=
  fun r => if lo ≤ r.val ∧ r.val < k then base r + 2 else base r

private theorem posEval_block_reduce {n : Nat} {G : Nat → Wt n → Int}
    (hG : ∀ (k : Nat) (hk : k + 1 < n) (d : Nat) (u : Wt n), G d (swapAdj k hk u) = -G d u)
    (base : Wt n) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (hstep2 : ∀ (k : Nat), lo ≤ k → ∀ (hk2 : k + 1 < hi),
      base ⟨k, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hk2) hhi⟩ =
        base ⟨k + 1, Nat.lt_of_lt_of_le hk2 hhi⟩ + 2) :
    ∀ (s : Nat), s ≤ hi - lo → ∀ (d : Nat),
      posEval G hi hhi d base =
        sumRange (hi - s) s (fun k =>
          if k - (hi - s) ≤ d then
            posEval G (hi - s) (by omega) (d - (k - (hi - s))) (posBlockWt base (hi - s) k)
          else 0) := by
  intro s hs d
  induction s with
  | zero =>
    simp only [Nat.sub_zero, sumRange, Nat.sub_self, Nat.zero_le, ↓reduceIte]
    congr 1
    funext r; unfold posBlockWt
    have hnot : ¬(hi ≤ r.val ∧ r.val < hi) := by omega
    simp [hnot]
  | succ s ih =>
    rw [ih (by omega)]
    let m := hi - (s + 1)
    have hm1 : hi - s = m + 1 := by omega
    have hm_lt : m < n := by omega
    have hEqSum : sumRange (hi - s) s (fun k =>
        if k - (hi - s) ≤ d then
          posEval G (hi - s) (by omega) (d - (k - (hi - s))) (posBlockWt base (hi - s) k)
        else 0) =
      sumRange (m + 1) s (fun k =>
        if k - (m + 1) ≤ d then
          posEval G (m + 1) (by omega) (d - (k - (m + 1))) (posBlockWt base (m + 1) k)
        else 0) := by
      have hlo : ∀ {a b : Nat} (h : a = b) (f : Nat → Int), sumRange a s f = sumRange b s f := by
        intro a b h f; subst h; rfl
      rw [hlo hm1]
      apply sumRange_congr (m + 1) s
      intro k _ _
      by_cases hc : k - (hi - s) ≤ d
      · have hc' : k - (m + 1) ≤ d := by omega
        simp only [hc, hc', ↓reduceIte]
        rw [posEval_congr_idx G (by omega) (by omega) hm1, hm1]
      · have hc' : ¬(k - (m + 1) ≤ d) := by omega
        simp [hc, hc']
    rw [hEqSum]
    have hsplit : sumRange (m + 1) s (fun k =>
        if k - (m + 1) ≤ d then
          posEval G (m + 1) (by omega) (d - (k - (m + 1))) (posBlockWt base (m + 1) k)
        else 0) =
      posEval G (m + 1) (by omega) d (posBlockWt base (m + 1) (m + 1)) +
        (if s = 0 then 0 else
          sumRange (m + 2) (s - 1) (fun k =>
            if k - (m + 1) ≤ d then
              posEval G (m + 1) (by omega) (d - (k - (m + 1))) (posBlockWt base (m + 1) k)
            else 0)) := by
      cases s with
      | zero => simp [sumRange]
      | succ s' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [sumRange_shift (m + 1) s']
        simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have hfirst : posEval G (m + 1) (by omega) d (posBlockWt base (m + 1) (m + 1)) =
        posEval G m (by omega) d (posBlockWt base m m) +
        (if 1 ≤ d then posEval G m (by omega) (d - 1) (posBlockWt base m (m + 1)) else 0) := by
      rw [posEval_succ]
      unfold shiftStepOp
      have h0 : posBlockWt base (m + 1) (m + 1) = posBlockWt base m m := by
        funext r; unfold posBlockWt
        have h1 : ¬(m + 1 ≤ r.val ∧ r.val < m + 1) := by omega
        have h2 : ¬(m ≤ r.val ∧ r.val < m) := by omega
        simp [h1, h2]
      have h1 : wtAdd (posBlockWt base (m + 1) (m + 1)) (wtBasis ⟨m, hm_lt⟩ 2) =
          posBlockWt base m (m + 1) := by
        funext r; unfold wtAdd posBlockWt wtBasis
        by_cases hr : r.val = m
        · have hfin : r = ⟨m, hm_lt⟩ := Fin.ext hr
          have hc1 : ¬(m + 1 ≤ m) := by omega
          rw [hfin]; simp [hc1]
        · have hfin : r ≠ ⟨m, hm_lt⟩ := fun h => hr (congrArg Fin.val h)
          have hc1 : ¬(m + 1 ≤ r.val ∧ r.val < m + 1) := by omega
          have hc2 : ¬(m ≤ r.val ∧ r.val < m + 1) := by omega
          simp [hfin, hc1, hc2]
      rw [h0, ← h0, h1]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hd1 : 1 ≤ d := by omega
        simp [hd0, hd1]
    have hrest : ∀ k, m + 2 ≤ k → k ≤ hi →
        (if k - (m + 1) ≤ d then
          posEval G (m + 1) (by omega) (d - (k - (m + 1))) (posBlockWt base (m + 1) k)
        else 0) =
        (if k - m ≤ d then
          posEval G m (by omega) (d - (k - m)) (posBlockWt base m k)
        else 0) := by
      intro k hk1 hk2
      by_cases hc : k - (m + 1) ≤ d
      · simp only [hc, ↓reduceIte]
        rw [posEval_succ]
        unfold shiftStepOp
        have hzero : posEval G m (by omega) (d - (k - (m + 1))) (posBlockWt base (m + 1) k) = 0 := by
          apply posEval_adj_zero m (by omega) (hG m (by omega)) m (by omega) (Nat.le_refl m)
          have hbase := hstep2 m (by omega) (by omega)
          unfold posBlockWt
          have hc1 : ¬(m + 1 ≤ m ∧ m < k) := by omega
          have hc2 : m + 1 ≤ m + 1 ∧ m + 1 < k := by omega
          simp only [hc1, hc2, ↓reduceIte]
          exact hbase
        rw [hzero, Int.zero_add]
        have hplus : wtAdd (posBlockWt base (m + 1) k) (wtBasis ⟨m, hm_lt⟩ 2) =
            posBlockWt base m k := by
          funext r; unfold wtAdd posBlockWt wtBasis
          by_cases hr : r.val = m
          · have hfin : r = ⟨m, hm_lt⟩ := Fin.ext hr
            have hc1 : ¬(m + 1 ≤ m) := by omega
            have hc2 : m < k := by omega
            rw [hfin]; simp [hc1, hc2]
          · have hfin : r ≠ ⟨m, hm_lt⟩ := fun h => hr (congrArg Fin.val h)
            by_cases hcond : m + 1 ≤ r.val ∧ r.val < k
            · have hcond2 : m ≤ r.val ∧ r.val < k := by omega
              simp [hfin, hcond, hcond2]
            · have hcond2 : ¬(m ≤ r.val ∧ r.val < k) := by omega
              simp [hfin, hcond, hcond2]
        rw [hplus]
        by_cases hkm : k - m ≤ d
        · have hne : d - (k - (m + 1)) ≠ 0 := by omega
          have hsub : d - (k - (m + 1)) - 1 = d - (k - m) := by omega
          simp [hkm, hne, hsub]
        · have heq0 : d - (k - (m + 1)) = 0 := by omega
          simp [hkm, heq0]
      · have hkm : ¬(k - m ≤ d) := by omega
        simp [hc, hkm]
    rw [hsplit, hfirst]
    cases s with
    | zero =>
      simp only [↓reduceIte, Int.add_zero]
      change posEval G m (by omega) d (posBlockWt base m m) +
        (if 1 ≤ d then posEval G m (by omega) (d - 1) (posBlockWt base m (m + 1)) else 0) =
        sumRange m 1 (fun k =>
          if k - m ≤ d then posEval G m (by omega) (d - (k - m)) (posBlockWt base m k) else 0)
      rw [sumRange_succ]
      simp only [sumRange, Nat.add_zero, Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel_left]
    | succ s' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hcongr : sumRange (m + 2) s' (fun k =>
          if k - (m + 1) ≤ d then
            posEval G (m + 1) (by omega) (d - (k - (m + 1))) (posBlockWt base (m + 1) k)
          else 0) =
        sumRange (m + 2) s' (fun k =>
          if k - m ≤ d then
            posEval G m (by omega) (d - (k - m)) (posBlockWt base m k)
          else 0) :=
        sumRange_congr (m + 2) s' _ _ (fun k hk1 hk2 => hrest k hk1 (by omega))
      rw [hcongr]
      have hR : sumRange m (s' + 2) (fun k =>
          if k - m ≤ d then
            posEval G m (by omega) (d - (k - m)) (posBlockWt base m k)
          else 0) =
        posEval G m (by omega) d (posBlockWt base m m) +
        ((if 1 ≤ d then posEval G m (by omega) (d - 1) (posBlockWt base m (m + 1)) else 0) +
          sumRange (m + 2) s' (fun k =>
            if k - m ≤ d then
              posEval G m (by omega) (d - (k - m)) (posBlockWt base m k)
            else 0)) := by
        rw [sumRange_shift m (s' + 1), sumRange_shift (m + 1) s']
        simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel_left]
      change _ = sumRange m (s' + 2) (fun k =>
        if k - m ≤ d then posEval G m (by omega) (d - (k - m)) (posBlockWt base m k) else 0)
      rw [hR]
      omega

/-! ### Section 4c: Step 2 — Negative Block Reduction for `negEval` and Tail Factor -/

private def negBlockWt {n : Nat} (base : Wt n) (k hi : Nat) : Wt n :=
  fun r => if k ≤ r.val ∧ r.val < hi then base r - 2 else base r

private theorem negEval_block_reduce {n : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (base : Wt n) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (hstep2 : ∀ (k : Nat), lo ≤ k → ∀ (hk2 : k + 1 < hi),
      base ⟨k, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hk2) hhi⟩ =
        base ⟨k + 1, Nat.lt_of_lt_of_le hk2 hhi⟩ + 2) :
    ∀ (s : Nat), s ≤ hi - lo → ∀ (d : Nat),
      negEval F (n - lo) (by omega) d base =
        sumRange lo s (fun k =>
          if lo + s - k ≤ d then
            negEval F (n - (lo + s)) (by omega) (d - (lo + s - k)) (negBlockWt base k (lo + s))
          else 0) := by
  intro s hs d
  induction s with
  | zero =>
    simp only [Nat.add_zero, sumRange, Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    congr 1
    funext r; unfold negBlockWt
    have hnot : ¬(lo ≤ r.val ∧ r.val < lo) := by omega
    simp [hnot]
  | succ s ih =>
    rw [ih (by omega)]
    let r := lo + s
    have hr_lt : r < n := by omega
    have hnr : n - r = (n - (r + 1)) + 1 := by omega
    have hidx_r : (⟨n - ((n - (r + 1)) + 1), by omega⟩ : Fin n) = ⟨r, hr_lt⟩ :=
      Fin.ext (by dsimp only; omega)
    have hstep_last :
        negEval F (n - r) (by omega) d (negBlockWt base r r) =
        negEval F (n - (r + 1)) (by omega) d (negBlockWt base (r + 1) (r + 1)) +
        (if 1 ≤ d then
          negEval F (n - (r + 1)) (by omega) (d - 1) (negBlockWt base r (r + 1))
        else 0) := by
      rw [negEval_congr_idx F (by omega) (by omega) hnr, negEval_succ, hidx_r]
      unfold shiftStepOp
      have h0 : negBlockWt base r r = negBlockWt base (r + 1) (r + 1) := by
        funext x; unfold negBlockWt
        have h1 : ¬(r ≤ x.val ∧ x.val < r) := by omega
        have h2 : ¬(r + 1 ≤ x.val ∧ x.val < r + 1) := by omega
        simp [h1, h2]
      have h1 : wtAdd (negBlockWt base r r) (wtBasis ⟨r, hr_lt⟩ (-2)) =
          negBlockWt base r (r + 1) := by
        funext x; unfold wtAdd negBlockWt wtBasis
        by_cases hx : x.val = r
        · have hfin : x = ⟨r, hr_lt⟩ := Fin.ext hx
          have hc1 : ¬(r < r) := by omega
          have hc2 : r < r + 1 := by omega
          rw [hfin]; dsimp only; simp [hc1, hc2]; omega
        · have hfin : x ≠ ⟨r, hr_lt⟩ := fun h => hx (congrArg Fin.val h)
          have hc1 : ¬(r ≤ x.val ∧ x.val < r) := by omega
          have hc2 : ¬(r ≤ x.val ∧ x.val < r + 1) := by omega
          simp [hfin, hc1, hc2]
      rw [h1, h0]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hd1 : 1 ≤ d := by omega
        simp [hd0, hd1]
    have hstep_prev : ∀ k, lo ≤ k → k < r →
        (if r - k ≤ d then
          negEval F (n - r) (by omega) (d - (r - k)) (negBlockWt base k r)
        else 0) =
        (if r + 1 - k ≤ d then
          negEval F (n - (r + 1)) (by omega) (d - (r + 1 - k)) (negBlockWt base k (r + 1))
        else 0) := by
      intro k hk1 hk2
      by_cases hc : r - k ≤ d
      · simp only [hc, ↓reduceIte]
        rw [negEval_congr_idx F (by omega) (by omega) hnr, negEval_succ, hidx_r]
        unfold shiftStepOp
        have hzero : negEval F (n - (r + 1)) (by omega) (d - (r - k)) (negBlockWt base k r) = 0 := by
          apply negEval_adj_zero hF (n - (r + 1)) (by omega) (r - 1) (by omega) (by omega)
          have hbase := hstep2 (r - 1) (by omega) (by omega)
          have hr1 : r - 1 + 1 = r := by omega
          have hfin : (⟨r - 1 + 1, by omega⟩ : Fin n) = ⟨r, hr_lt⟩ := Fin.ext hr1
          rw [hfin] at hbase ⊢
          unfold negBlockWt
          have hc1 : k ≤ r - 1 ∧ r - 1 < r := by omega
          simp [hc1]
          omega
        rw [hzero, Int.zero_add]
        have hminus : wtAdd (negBlockWt base k r) (wtBasis ⟨r, hr_lt⟩ (-2)) =
            negBlockWt base k (r + 1) := by
          funext x; unfold wtAdd negBlockWt wtBasis
          by_cases hx : x.val = r
          · have hfin : x = ⟨r, hr_lt⟩ := Fin.ext hx
            have hc1 : ¬(r < r) := by omega
            have hc2 : k ≤ r ∧ r < r + 1 := by omega
            rw [hfin]; dsimp only; simp [hc1, hc2]; omega
          · have hfin : x ≠ ⟨r, hr_lt⟩ := fun h => hx (congrArg Fin.val h)
            by_cases hcond : k ≤ x.val ∧ x.val < r
            · have hcond2 : k ≤ x.val ∧ x.val < r + 1 := by omega
              simp [hfin, hcond, hcond2]
            · have hcond2 : ¬(k ≤ x.val ∧ x.val < r + 1) := by omega
              simp [hfin, hcond, hcond2]
        rw [hminus]
        by_cases hkr1 : r + 1 - k ≤ d
        · have hne : d - (r - k) ≠ 0 := by omega
          have hsub : d - (r - k) - 1 = d - (r + 1 - k) := by omega
          simp [hkr1, hne, hsub]
        · have heq0 : d - (r - k) = 0 := by omega
          simp [hkr1, heq0]
      · have hkr1 : ¬(r + 1 - k ≤ d) := by omega
        simp [hc, hkr1]
    cases s with
    | zero =>
      dsimp only [r] at hstep_last
      simp only [Nat.add_zero] at hstep_last
      simp only [Nat.add_zero, sumRange, Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      have hR : sumRange lo 1 (fun k =>
          if lo + 1 - k ≤ d then
            negEval F (n - (lo + 1)) (by omega) (d - (lo + 1 - k)) (negBlockWt base k (lo + 1))
          else 0) =
        (if 1 ≤ d then
          negEval F (n - (lo + 1)) (by omega) (d - 1) (negBlockWt base lo (lo + 1))
        else 0) +
        negEval F (n - (lo + 1)) (by omega) d (negBlockWt base (lo + 1) (lo + 1)) := by
        rw [sumRange_succ]
        simp only [sumRange, Nat.add_zero, Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      have hgoal : (if lo + 1 - lo ≤ d then
            negEval F (n - (lo + 1)) (by omega) (d - (lo + 1 - lo)) (negBlockWt base lo (lo + 1))
          else 0) +
          negEval F (n - (lo + 1)) (by omega) d (negBlockWt base (lo + 1) (lo + 1)) =
          negEval F (n - (lo + 1)) (by omega) d (negBlockWt base (lo + 1) (lo + 1)) +
          (if 1 ≤ d then
            negEval F (n - (lo + 1)) (by omega) (d - 1) (negBlockWt base lo (lo + 1))
          else 0) := by
        simp only [Nat.add_sub_cancel_left]
        omega
      rw [hstep_last]
      exact hgoal.symm
    | succ s' =>
      rw [sumRange_succ lo s']
      have hidx1 : lo + s' + 1 = r := rfl
      rw [hidx1]
      change (sumRange lo s' (fun k =>
          if r - k ≤ d then
            negEval F (n - r) (by omega) (d - (r - k)) (negBlockWt base k r)
          else 0)) +
        (if r - r ≤ d then
          negEval F (n - r) (by omega) (d - (r - r)) (negBlockWt base r r)
        else 0) = _
      simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      have hcongr : sumRange lo s' (fun k =>
          if r - k ≤ d then
            negEval F (n - r) (by omega) (d - (r - k)) (negBlockWt base k r)
          else 0) =
        sumRange lo s' (fun k =>
          if r + 1 - k ≤ d then
            negEval F (n - (r + 1)) (by omega) (d - (r + 1 - k)) (negBlockWt base k (r + 1))
          else 0) :=
        sumRange_congr lo s' _ _ (fun k hk1 hk2 => hstep_prev k hk1 (by omega))
      rw [hcongr, hstep_last]
      have hR : sumRange lo (s' + 2) (fun k =>
          if lo + (s' + 2) - k ≤ d then
            negEval F (n - (lo + (s' + 2))) (by omega) (d - (lo + (s' + 2) - k)) (negBlockWt base k (lo + (s' + 2)))
          else 0) =
        sumRange lo s' (fun k =>
          if r + 1 - k ≤ d then
            negEval F (n - (r + 1)) (by omega) (d - (r + 1 - k)) (negBlockWt base k (r + 1))
          else 0) +
        (if 1 ≤ d then
          negEval F (n - (r + 1)) (by omega) (d - 1) (negBlockWt base r (r + 1))
        else 0) +
        negEval F (n - (r + 1)) (by omega) d (negBlockWt base (r + 1) (r + 1)) := by
        rw [sumRange_succ lo (s' + 1), sumRange_succ lo s']
        have h1 : lo + (s' + 1) + 1 = r + 1 := by omega
        have h2 : lo + (s' + 2) = r + 1 := by omega
        have h3 : lo + s' + 1 = r := by omega
        have h4 : r + 1 - r = 1 := by omega
        simp only [h1, h2, h3, h4, Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      change _ = sumRange lo (s' + 2) (fun k =>
        if lo + (s' + 2) - k ≤ d then
          negEval F (n - (lo + (s' + 2))) (by omega) (d - (lo + (s' + 2) - k)) (negBlockWt base k (lo + (s' + 2)))
        else 0)
      rw [hR]
      omega

private def tailCoeff (n q1 d : Nat) : Int :=
  if q1 = n then
    if d = 0 ∨ d = 1 then 1 else 0
  else
    if d = 0 then 1 else if d = 2 then -1 else 0

private theorem negEval_tail_reduce {n p q q1 : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (hn : 1 ≤ n) (hp : p ≤ q1) (hq : q ≤ q1) (hq1 : q1 ≤ n) (d : Nat) :
    negEval F (n - q1) (by omega) d (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n)) =
      tailCoeff n q1 d * F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n)) := by
  let u := wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n)
  by_cases hqn : q1 = n
  · subst q1
    have h0 : n - n = 0 := Nat.sub_self n
    rw [negEval_congr_idx F (by omega) (Nat.zero_le n) h0]
    unfold negEval evalOnePlusT tailCoeff
    by_cases hd : d = 0 ∨ d = 1 <;> simp [hd]
  · have hqlt : q1 < n := by omega
    have hstep2 : ∀ (k : Nat) (hk1 : q1 ≤ k) (hk2 : k + 1 < n),
        u ⟨k, Nat.lt_of_succ_lt hk2⟩ = u ⟨k + 1, hk2⟩ + 2 := by
      intro k hk1 hk2
      show wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n) ⟨k, _⟩ =
        wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n) ⟨k + 1, _⟩ + 2
      unfold wtAdd extWt
      rw [rho2_val, rho2_val]
      have h1 : ¬(k < p) := by omega
      have h2 : ¬(k < q) := by omega
      have h3 : ¬(k + 1 < p) := by omega
      have h4 : ¬(k + 1 < q) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
      omega
    have hred := negEval_block_reduce hF u q1 n hq1 (Nat.le_refl n) hstep2 (n - q1) (Nat.le_refl _) d
    rw [hred]
    have hqn_add : q1 + (n - q1) = n := by omega
    have hsum_eq : sumRange q1 (n - q1) (fun k =>
        if q1 + (n - q1) - k ≤ d then
          negEval F (n - (q1 + (n - q1))) (by omega) (d - (q1 + (n - q1) - k))
            (negBlockWt u k (q1 + (n - q1)))
        else 0) =
      sumRange q1 (n - q1) (fun k =>
        if n - k ≤ d then evalOnePlusT F (d - (n - k)) (negBlockWt u k n) else 0) := by
      apply sumRange_congr q1 (n - q1)
      intro k _ _
      have hk_eq : q1 + (n - q1) - k = n - k := by omega
      by_cases hc : n - k ≤ d
      · have hc' : q1 + (n - q1) - k ≤ d := by omega
        simp only [hc, hc', ↓reduceIte]
        rw [negEval_congr_idx F (by omega) (Nat.zero_le n) (by omega), hk_eq, hqn_add]
        rfl
      · have hc' : ¬(q1 + (n - q1) - k ≤ d) := by omega
        simp [hc, hc']
    rw [hsum_eq]
    have hzero_early : ∀ k, q1 ≤ k → k + 2 ≤ n → F (negBlockWt u k n) = 0 := by
      intro k hk1 hk2
      have hneg := hF.2 (by omega) (negBlockWt u k n)
      have hswap := hF.1 (n - 2) (by omega) (negLast (negBlockWt u k n))
      have heq : swapAdj (n - 2) (by omega) (negLast (negBlockWt u k n)) = negLast (negBlockWt u k n) := by
        apply swapAdj_eq_self (n - 2) (by omega)
        unfold negLast negBlockWt
        have h1 : ¬((n - 2) + 1 = n) := by omega
        have h2 : (n - 2 + 1) + 1 = n := by omega
        have hc1 : k ≤ n - 2 ∧ n - 2 < n := by omega
        have hc2 : k ≤ n - 2 + 1 ∧ n - 2 + 1 < n := by omega
        simp only [h1, h2, hc1, hc2, ↓reduceIte]
        show wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n) ⟨n - 2, _⟩ - 2 =
          -(wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n) ⟨n - 2 + 1, _⟩ - 2)
        unfold wtAdd extWt
        rw [rho2_val, rho2_val]
        have ha : ¬(n - 2 < p) := by omega
        have hb : ¬(n - 2 < q) := by omega
        have hc : ¬(n - 2 + 1 < p) := by omega
        have hd' : ¬(n - 2 + 1 < q) := by omega
        simp only [ha, hb, hc, hd', ↓reduceIte]
        omega
      rw [heq] at hswap
      omega
    have hlast_neg : negBlockWt u (n - 1) n = negLast u := by
      funext r; unfold negBlockWt negLast
      by_cases hr : r.val + 1 = n
      · have hc : n - 1 ≤ r.val ∧ r.val < n := by omega
        simp only [hc, hr, ↓reduceIte]
        show wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n) r - 2 =
          -wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n) r
        unfold wtAdd extWt
        rw [rho2_val]
        have h1 : ¬(r.val < p) := by omega
        have h2 : ¬(r.val < q) := by omega
        simp only [h1, h2, ↓reduceIte]
        omega
      · have hc : ¬(n - 1 ≤ r.val) := by omega
        simp [hc, hr]
    have hlast_id : negBlockWt u n n = u := by
      funext r; unfold negBlockWt
      have hc : ¬(n ≤ r.val) := by omega
      simp [hc]
    have hsum_tail : sumRange q1 (n - q1) (fun k =>
        if n - k ≤ d then evalOnePlusT F (d - (n - k)) (negBlockWt u k n) else 0) =
      (if 1 ≤ d then evalOnePlusT F (d - 1) (negBlockWt u (n - 1) n) else 0) +
      evalOnePlusT F d (negBlockWt u n n) := by
      have hlen : n - q1 = (n - 1 - q1) + 1 := by omega
      rw [hlen, sumRange_succ q1 (n - 1 - q1)]
      have hidx_n : q1 + (n - 1 - q1) + 1 = n := by omega
      rw [hidx_n]
      simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      congr 1
      rw [sumRange_single q1 (n - 1 - q1) (n - 1) _ (by omega) (by omega)]
      · have h1 : n - (n - 1) = 1 := by omega
        rw [h1]
      · intro k hk1 hk2 hne
        by_cases hc : n - k ≤ d
        · simp only [hc, ↓reduceIte]
          unfold evalOnePlusT
          by_cases hd' : d - (n - k) = 0 ∨ d - (n - k) = 1
          · simp [hd', hzero_early k hk1 (by omega)]
          · simp [hd']
        · simp [hc]
    rw [hsum_tail, hlast_neg, hlast_id]
    unfold evalOnePlusT tailCoeff
    have hFneg : F (negLast u) = -F u := hF.2 (by omega) u
    rw [hFneg]
    simp only [hqn, ↓reduceIte]
    cases d with
    | zero => simp; rfl
    | succ d =>
      cases d with
      | zero => simp; omega
      | succ d =>
        cases d with
        | zero => simp; rfl
        | succ d => simp

/-! ### Section 4d: Step 3 — Combined Expansion, Telescoping, and Matching `extExtRHS` -/

private theorem negEval_two_blocks {n p1 q1 : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (hn : 1 ≤ n) (hp1 : p1 ≤ q1) (hq1 : q1 ≤ n) (d : Nat) :
    negEval F n (Nat.le_refl n) d (wtAdd (wtAdd (extWt n p1) (extWt n q1)) (rho2 n)) =
      sumRange 0 p1 (fun p =>
        sumRange p1 (q1 - p1) (fun q =>
          if (p1 - p) + (q1 - q) ≤ d then
            tailCoeff n q1 (d - (p1 - p) - (q1 - q)) *
              F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
          else 0)) := by
  have hstep1 : ∀ (k : Nat) (_hk1 : 0 ≤ k) (hk2 : k + 1 < p1),
      wtAdd (wtAdd (extWt n p1) (extWt n q1)) (rho2 n) ⟨k, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hk2) (by omega)⟩ =
        wtAdd (wtAdd (extWt n p1) (extWt n q1)) (rho2 n) ⟨k + 1, Nat.lt_of_lt_of_le hk2 (by omega)⟩ + 2 := by
    intro k _ hk2
    unfold wtAdd extWt
    rw [rho2_val, rho2_val]
    have h1 : k < p1 := by omega
    have h2 : k < q1 := by omega
    have h3 : k + 1 < q1 := by omega
    simp only [h1, h2, h3, hk2, ↓reduceIte]
    omega
  have hred1 := negEval_block_reduce hF (wtAdd (wtAdd (extWt n p1) (extWt n q1)) (rho2 n))
    0 p1 (Nat.zero_le p1) (by omega) hstep1 p1 (by omega) d
  have h0n : n - 0 = n := Nat.sub_zero n
  rw [← negEval_congr_idx F (by omega) (Nat.le_refl n) h0n, hred1]
  apply sumRange_congr 0 p1
  intro p _ hp2
  simp only [Nat.zero_add]
  have hwt1 : negBlockWt (wtAdd (wtAdd (extWt n p1) (extWt n q1)) (rho2 n)) p p1 =
      wtAdd (wtAdd (extWt n p) (extWt n q1)) (rho2 n) := by
    funext r; unfold negBlockWt wtAdd extWt
    by_cases hc : p ≤ r.val ∧ r.val < p1
    · have h2 : ¬(r.val < p) := by omega
      simp [hc, h2]; omega
    · by_cases hrp : r.val < p
      · have h1 : r.val < p1 := by omega
        have hnp : ¬(p ≤ r.val) := by omega
        simp [hnp, hrp, h1]
      · have h1 : ¬(r.val < p1) := by omega
        simp [hrp, h1]
  by_cases hdp : p1 - p ≤ d
  · simp only [hdp, ↓reduceIte]
    rw [hwt1]
    have hstep2 : ∀ (k : Nat) (hk1 : p1 ≤ k) (hk2 : k + 1 < q1),
        wtAdd (wtAdd (extWt n p) (extWt n q1)) (rho2 n) ⟨k, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hk2) hq1⟩ =
          wtAdd (wtAdd (extWt n p) (extWt n q1)) (rho2 n) ⟨k + 1, Nat.lt_of_lt_of_le hk2 hq1⟩ + 2 := by
      intro k hk1 hk2
      unfold wtAdd extWt
      rw [rho2_val, rho2_val]
      have h1 : ¬(k < p) := by omega
      have h2 : k < q1 := by omega
      have h3 : ¬(k + 1 < p) := by omega
      simp only [h1, h2, h3, hk2, ↓reduceIte]
      omega
    have hred2 := negEval_block_reduce hF (wtAdd (wtAdd (extWt n p) (extWt n q1)) (rho2 n))
      p1 q1 hp1 hq1 hstep2 (q1 - p1) (Nat.le_refl _) (d - (p1 - p))
    rw [hred2]
    apply sumRange_congr p1 (q1 - p1)
    intro q hq_lo hq_hi
    have hpq1 : p1 + (q1 - p1) = q1 := by omega
    have hwt2 : negBlockWt (wtAdd (wtAdd (extWt n p) (extWt n q1)) (rho2 n)) q (p1 + (q1 - p1)) =
        wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n) := by
      rw [hpq1]
      funext r; unfold negBlockWt wtAdd extWt
      by_cases hc : q ≤ r.val ∧ r.val < q1
      · have h2 : ¬(r.val < q) := by omega
        simp [hc, h2]; omega
      · by_cases hrq : r.val < q
        · have h1 : r.val < q1 := by omega
          have hnq : ¬(q ≤ r.val) := by omega
          simp [hnq, hrq, h1]
        · have h1 : ¬(r.val < q1) := by omega
          simp [hrq, h1]
    by_cases hdq : p1 + (q1 - p1) - q ≤ d - (p1 - p)
    · have hboth : (p1 - p) + (q1 - q) ≤ d := by omega
      simp only [hdq, hboth, ↓reduceIte]
      have hsub_n : n - (p1 + (q1 - p1)) = n - q1 := by omega
      rw [hwt2, negEval_congr_idx F (by omega) (by omega) hsub_n, hpq1]
      exact negEval_tail_reduce hF hn (by omega) (by omega) hq1 (d - (p1 - p) - (q1 - q))
    · have hnboth : ¬((p1 - p) + (q1 - q) ≤ d) := by omega
      simp [hdq, hnboth]
  · simp only [hdp, ↓reduceIte]
    symm
    apply sumRange_zero
    intro q _ _
    have hnboth : ¬((p1 - p) + (q1 - q) ≤ d) := by omega
    simp [hnboth]

private theorem posEval_two_blocks {n i j : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F)
    (hj : j ≤ n) :
    posEval (negEval F n (Nat.le_refl n)) n (Nat.le_refl n) i (wtAdd (extWt n j) (rho2 n)) =
      sumRange j (n - j) (fun q1 =>
        sumRange 0 j (fun p1 =>
          if (q1 - j) + p1 ≤ i then
            negEval F n (Nat.le_refl n) (i - (q1 - j) - p1)
              (wtAdd (wtAdd (extWt n p1) (extWt n q1)) (rho2 n))
          else 0)) := by
  have hG : ∀ (k : Nat) (hk : k + 1 < n) (d : Nat) (u : Wt n),
      negEval F n (Nat.le_refl n) d (swapAdj k hk u) = -negEval F n (Nat.le_refl n) d u :=
    fun k hk d u => negEval_full_swapAdj hF k hk d u
  have hstep1 : ∀ (k : Nat) (hk1 : j ≤ k) (hk2 : k + 1 < n),
      wtAdd (extWt n j) (rho2 n) ⟨k, Nat.lt_of_succ_lt hk2⟩ =
        wtAdd (extWt n j) (rho2 n) ⟨k + 1, hk2⟩ + 2 := by
    intro k hk1 hk2
    unfold wtAdd extWt
    rw [rho2_val, rho2_val]
    have h1 : ¬(k < j) := by omega
    have h2 : ¬(k + 1 < j) := by omega
    simp only [h1, h2, ↓reduceIte]
    omega
  have hred1 := posEval_block_reduce hG (wtAdd (extWt n j) (rho2 n))
    j n hj (Nat.le_refl n) hstep1 (n - j) (Nat.le_refl _) i
  rw [hred1]
  have hnj : n - (n - j) = j := by omega
  have hred1' : sumRange (n - (n - j)) (n - j) (fun k =>
      if k - (n - (n - j)) ≤ i then
        posEval (negEval F n (Nat.le_refl n)) (n - (n - j)) (by omega) (i - (k - (n - (n - j))))
          (posBlockWt (wtAdd (extWt n j) (rho2 n)) (n - (n - j)) k)
      else 0) =
    sumRange j (n - j) (fun q1 =>
      if q1 - j ≤ i then
        posEval (negEval F n (Nat.le_refl n)) j hj (i - (q1 - j))
          (posBlockWt (wtAdd (extWt n j) (rho2 n)) j q1)
      else 0) := by
    have hcongr_lo : ∀ {a b : Nat} (h : a = b) (f : Nat → Int), sumRange a (n - j) f = sumRange b (n - j) f := by
      intro a b h f; subst h; rfl
    rw [hcongr_lo hnj]
    apply sumRange_congr j (n - j)
    intro q1 _ _
    by_cases hdi : q1 - (n - (n - j)) ≤ i
    · have hdi' : q1 - j ≤ i := by omega
      simp only [hdi, hdi', ↓reduceIte]
      rw [posEval_congr_idx _ (by omega) hj hnj, hnj]
    · have hdi' : ¬(q1 - j ≤ i) := by omega
      simp [hdi, hdi']
  rw [hred1']
  apply sumRange_congr j (n - j)
  intro q1 hq1_lo hq1_hi
  have hwt1 : posBlockWt (wtAdd (extWt n j) (rho2 n)) j q1 = wtAdd (extWt n q1) (rho2 n) := by
    funext r; unfold posBlockWt wtAdd extWt
    by_cases hc : j ≤ r.val ∧ r.val < q1
    · have h1 : ¬(r.val < j) := by omega
      simp [hc, h1]; omega
    · by_cases hrj : r.val < j
      · have h2 : r.val < q1 := by omega
        have hnj' : ¬(j ≤ r.val) := by omega
        simp [hnj', hrj, h2]
      · have h2 : ¬(r.val < q1) := by omega
        simp [hrj, h2]
  by_cases hdi : q1 - j ≤ i
  · simp only [hdi, ↓reduceIte]
    rw [posEval_congr_idx _ (by omega) hj rfl, hwt1]
    have hstep2 : ∀ (k : Nat) (_hk1 : 0 ≤ k) (hk2 : k + 1 < j),
        wtAdd (extWt n q1) (rho2 n) ⟨k, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hk2) hj⟩ =
          wtAdd (extWt n q1) (rho2 n) ⟨k + 1, Nat.lt_of_lt_of_le hk2 hj⟩ + 2 := by
      intro k _ hk2
      unfold wtAdd extWt
      rw [rho2_val, rho2_val]
      have h1 : k < q1 := by omega
      have h2 : k + 1 < q1 := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
    have hred2 := posEval_block_reduce hG (wtAdd (extWt n q1) (rho2 n))
      0 j (Nat.zero_le j) hj hstep2 j (by omega) (i - (q1 - j))
    rw [hred2]
    simp only [Nat.sub_self, Nat.sub_zero]
    apply sumRange_congr 0 j
    intro p1 _ hp1_hi
    have hwt2 : posBlockWt (wtAdd (extWt n q1) (rho2 n)) 0 p1 =
        wtAdd (wtAdd (extWt n p1) (extWt n q1)) (rho2 n) := by
      funext r; unfold posBlockWt wtAdd extWt
      by_cases hr : r.val < p1
      · simp [hr]; omega
      · simp [hr]
    by_cases hdp : p1 ≤ i - (q1 - j)
    · have hboth : (q1 - j) + p1 ≤ i := by omega
      simp only [hdp, hboth, ↓reduceIte]
      rw [hwt2]
      rfl
    · have hnboth : ¬((q1 - j) + p1 ≤ i) := by omega
      simp [hdp, hnboth]
  · simp only [hdi, ↓reduceIte]
    symm
    apply sumRange_zero
    intro p1 _ _
    have hnboth : ¬((q1 - j) + p1 ≤ i) := by omega
    simp [hnboth]

private def q1SumCoeff (n j q rem : Nat) : Int :=
  sumRange j (n - j) (fun q1 =>
    if q ≤ q1 ∧ 2 * q1 - j - q ≤ rem then
      tailCoeff n q1 (rem - (2 * q1 - j - q))
    else 0)

private theorem q1SumCoeff_eval (n j q rem : Nat) (hj : j ≤ n) (hq : q ≤ n) :
    q1SumCoeff n j q rem =
      (if (if q ≤ j then j - q else q - j) = rem then 1 else 0) +
      (if 2 * n + 1 - j - q = rem then 1 else 0) := by
  unfold q1SumCoeff
  let q0 := if q ≤ j then j else q
  have hq0_ge_j : j ≤ q0 := by dsimp only [q0]; split <;> omega
  have hq0_ge_q : q ≤ q0 := by dsimp only [q0]; split <;> omega
  have hq0_le_n : q0 ≤ n := by dsimp only [q0]; split <;> omega
  have hq0_val : 2 * q0 - j - q = if q ≤ j then j - q else q - j := by
    dsimp only [q0]; split <;> omega
  have htrim : sumRange j (n - j) (fun q1 =>
      if q ≤ q1 ∧ 2 * q1 - j - q ≤ rem then tailCoeff n q1 (rem - (2 * q1 - j - q)) else 0) =
    sumRange q0 (n - q0) (fun q1 =>
      if 2 * q1 - j - q ≤ rem then tailCoeff n q1 (rem - (2 * q1 - j - q)) else 0) := by
    by_cases hqj : q ≤ j
    · have heq : q0 = j := by dsimp only [q0]; simp [hqj]
      rw [heq]
      apply sumRange_congr j (n - j)
      intro q1 h1 _
      have hqq1 : q ≤ q1 := by omega
      simp [hqq1]
    · have heq : q0 = q := by dsimp only [q0]; simp [hqj]
      rw [heq]
      have hsplit_len : n - j = (q - 1 - j) + (n - q) + 1 := by omega
      rw [hsplit_len, sumRange_split j (q - 1 - j) (n - q)]
      have hleft : sumRange j (q - 1 - j) (fun q1 =>
          if q ≤ q1 ∧ 2 * q1 - j - q ≤ rem then tailCoeff n q1 (rem - (2 * q1 - j - q)) else 0) = 0 := by
        apply sumRange_zero
        intro q1 _ h2
        have hnot : ¬(q ≤ q1) := by omega
        simp [hnot]
      have hidx : j + (q - 1 - j) + 1 = q := by omega
      rw [hleft, Int.zero_add, hidx]
      apply sumRange_congr q (n - q)
      intro q1 h1 _
      simp [h1]
  rw [htrim]
  let g : Nat → Int := fun k => if 2 * k - j - q = rem then 1 else 0
  have hlast : (if 2 * n - j - q ≤ rem then tailCoeff n n (rem - (2 * n - j - q)) else 0) =
      g n + (if 2 * n + 1 - j - q = rem then 1 else 0) := by
    unfold tailCoeff
    dsimp only [g]
    simp only [↓reduceIte]
    by_cases h1 : 2 * n - j - q = rem
    · have hne : 2 * n + 1 - j - q ≠ rem := by omega
      simp [h1, hne]
    · by_cases h2 : 2 * n + 1 - j - q = rem
      · have hle : 2 * n - j - q ≤ rem := by omega
        have hsub : rem - (2 * n - j - q) = 1 := by omega
        simp [h1, h2, hle, hsub]
      · by_cases hle : 2 * n - j - q ≤ rem
        · have hne0 : rem - (2 * n - j - q) ≠ 0 := by omega
          have hne1 : rem - (2 * n - j - q) ≠ 1 := by omega
          simp [h1, h2, hle, hne0, hne1]
        · simp [h1, h2, hle]
  by_cases hq0n : q0 = n
  · rw [hq0n, Nat.sub_self]
    simp only [sumRange]
    rw [hlast]
    dsimp only [g]
    rw [← hq0n, hq0_val]
  · have hlen : n - q0 = (n - 1 - q0) + 1 := by omega
    rw [hlen, sumRange_succ q0 (n - 1 - q0)]
    have hidx : q0 + (n - 1 - q0) + 1 = n := by omega
    rw [hidx, hlast]
    have htele : sumRange q0 (n - 1 - q0) (fun q1 =>
        if 2 * q1 - j - q ≤ rem then tailCoeff n q1 (rem - (2 * q1 - j - q)) else 0) =
      sumRange q0 (n - 1 - q0) (fun q1 => g q1 - g (q1 + 1)) := by
      apply sumRange_congr q0 (n - 1 - q0)
      intro q1 h1 h2
      have hne_n : q1 ≠ n := by omega
      unfold tailCoeff
      dsimp only [g]
      simp only [hne_n, ↓reduceIte]
      have hstep : 2 * (q1 + 1) - j - q = (2 * q1 - j - q) + 2 := by omega
      rw [hstep]
      by_cases heq1 : 2 * q1 - j - q = rem
      · simp [heq1]
      · by_cases heq2 : 2 * q1 - j - q + 2 = rem
        · have hle : 2 * q1 - j - q ≤ rem := by omega
          have hsub : rem - (2 * q1 - j - q) = 2 := by omega
          simp [heq1, heq2, hle, hsub]
        · by_cases hle : 2 * q1 - j - q ≤ rem
          · have hne0 : rem - (2 * q1 - j - q) ≠ 0 := by omega
            have hne2 : rem - (2 * q1 - j - q) ≠ 2 := by omega
            simp [heq1, heq2, hle, hne0, hne2]
          · simp [heq1, heq2, hle]
    rw [htele, sumRange_telescope q0 (n - 1 - q0) g, hidx]
    dsimp only [g]
    rw [hq0_val]
    omega

private theorem p1_sum_matches_fold (n i j p q : Nat)
    (hij : i ≤ j) (hj : j ≤ n) (hp : p ≤ i) (hq : q ≤ n) :
    sumRange 0 j (fun p1 =>
      if p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p ≤ i then
        q1SumCoeff n j q (i - (2 * p1 - p))
      else 0) =
    sumRange 0 (i - p) (fun t => if q = foldIdx n (j - i + p + 2 * t) then 1 else 0) := by
  have hLHS : sumRange 0 j (fun p1 =>
      if p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p ≤ i then
        q1SumCoeff n j q (i - (2 * p1 - p))
      else 0) =
    sumRange 0 j (fun p1 =>
      if p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (if q ≤ j then j - q else q - j) = i then 1 else 0) +
    sumRange 0 j (fun p1 =>
      if p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (2 * n + 1 - j - q) = i then 1 else 0) := by
    rw [← sumRange_add]
    apply sumRange_congr 0 j
    intro p1 _ _
    by_cases hcond : p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p ≤ i
    · rw [if_pos hcond, q1SumCoeff_eval n j q (i - (2 * p1 - p)) hj hq]
      have hA : ((if q ≤ j then j - q else q - j) = i - (2 * p1 - p)) ↔
          (p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (if q ≤ j then j - q else q - j) = i) := by
        split <;> omega
      have hB : (2 * n + 1 - j - q = i - (2 * p1 - p)) ↔
          (p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (2 * n + 1 - j - q) = i) := by
        omega
      by_cases ha : (if q ≤ j then j - q else q - j) = i - (2 * p1 - p) <;>
        by_cases hb : 2 * n + 1 - j - q = i - (2 * p1 - p)
      · rw [if_pos ha, if_pos hb, if_pos (hA.mp ha), if_pos (hB.mp hb)]
      · rw [if_pos ha, if_neg hb, if_pos (hA.mp ha), if_neg (fun h => hb (hB.mpr h))]
      · rw [if_neg ha, if_pos hb, if_neg (fun h => ha (hA.mpr h)), if_pos (hB.mp hb)]
      · rw [if_neg ha, if_neg hb, if_neg (fun h => ha (hA.mpr h)), if_neg (fun h => hb (hB.mpr h))]
    · simp only [hcond, ↓reduceIte]
      have h1 : ¬(p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (if q ≤ j then j - q else q - j) = i) := by
        intro h; exact hcond ⟨h.1, h.2.1, by omega⟩
      have h2 : ¬(p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (2 * n + 1 - j - q) = i) := by
        intro h; exact hcond ⟨h.1, h.2.1, by omega⟩
      simp [h1, h2]
  rw [hLHS]
  -- Case split on whether q = foldIdx n (j - i + p + 2 * t) has a solution t in [0, i - p]
  by_cases hA : j - i + p ≤ q ∧ q ≤ j + i - p ∧ (q - (j - i + p)) % 2 = 0
  · -- Direct (unfolded) hit: q = j - i + p + 2 * t0 with t0 <= i - p
    let t0 := (q - (j - i + p)) / 2
    have ht0_le : t0 ≤ i - p := by omega
    have hq_eq : j - i + p + 2 * t0 = q := by omega
    have hfold_t0 : foldIdx n (j - i + p + 2 * t0) = q := by
      unfold foldIdx; rw [hq_eq]; simp [hq]
    have hRHS : sumRange 0 (i - p) (fun t => if q = foldIdx n (j - i + p + 2 * t) then 1 else 0) = 1 := by
      rw [sumRange_single 0 (i - p) t0 _ (Nat.zero_le _) (by omega)]
      · simp [hfold_t0]
      · intro t _ ht_hi hne
        have hneq : q ≠ foldIdx n (j - i + p + 2 * t) := by
          unfold foldIdx
          by_cases hle : j - i + p + 2 * t ≤ n
          · simp only [hle, ↓reduceIte]; omega
          · simp only [hle, ↓reduceIte]; omega
        simp [hneq]
    have hB0 : sumRange 0 j (fun p1 =>
        if p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (2 * n + 1 - j - q) = i then 1 else 0) = 0 := by
      apply sumRange_zero
      intro p1 _ _
      have hnot : ¬(p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (2 * n + 1 - j - q) = i) := by omega
      simp [hnot]
    let p10 := if q ≤ j then (i + p + q - j) / 2 else (i + j + p - q) / 2
    have hA1 : sumRange 0 j (fun p1 =>
        if p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (if q ≤ j then j - q else q - j) = i then 1 else 0) = 1 := by
      rw [sumRange_single 0 j p10 _ (Nat.zero_le _) (by dsimp only [p10]; split <;> omega)]
      · have hok : p ≤ p10 ∧ p10 ≤ q ∧ 2 * p10 - p + (if q ≤ j then j - q else q - j) = i := by
          dsimp only [p10]; split <;> omega
        simp [hok]
      · intro p1 _ _ hne
        have hnot : ¬(p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (if q ≤ j then j - q else q - j) = i) := by
          dsimp only [p10] at hne; split at hne <;> split <;> omega
        simp [hnot]
    rw [hA1, hB0, hRHS]
    rfl
  · by_cases hB : 2 * n + 1 - q ≤ j + i - p ∧ (2 * n + 1 - q - (j - i + p)) % 2 = 0
    · -- Folded hit: 2 * n + 1 - q = j - i + p + 2 * t0 with t0 <= i - p
      let q' := 2 * n + 1 - q
      let t0 := (q' - (j - i + p)) / 2
      have hq'_gt : n < q' := by omega
      have hq'_ge : j - i + p ≤ q' := by omega
      have ht0_le : t0 ≤ i - p := by omega
      have hq'_eq : j - i + p + 2 * t0 = q' := by omega
      have hfold_t0 : foldIdx n (j - i + p + 2 * t0) = q := by
        unfold foldIdx; rw [hq'_eq]
        have hnot : ¬(q' ≤ n) := by omega
        simp only [hnot, ↓reduceIte]; omega
      have hRHS : sumRange 0 (i - p) (fun t => if q = foldIdx n (j - i + p + 2 * t) then 1 else 0) = 1 := by
        rw [sumRange_single 0 (i - p) t0 _ (Nat.zero_le _) (by omega)]
        · simp [hfold_t0]
        · intro t _ ht_hi hne
          have hneq : q ≠ foldIdx n (j - i + p + 2 * t) := by
            unfold foldIdx
            by_cases hle : j - i + p + 2 * t ≤ n
            · simp only [hle, ↓reduceIte]; omega
            · simp only [hle, ↓reduceIte]; omega
          simp [hneq]
      have hA0 : sumRange 0 j (fun p1 =>
          if p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (if q ≤ j then j - q else q - j) = i then 1 else 0) = 0 := by
        apply sumRange_zero
        intro p1 _ _
        have hnot : ¬(p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (if q ≤ j then j - q else q - j) = i) := by
          split <;> omega
        simp [hnot]
      let p10 := (i + j + p - q') / 2
      have hB1 : sumRange 0 j (fun p1 =>
          if p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (2 * n + 1 - j - q) = i then 1 else 0) = 1 := by
        rw [sumRange_single 0 j p10 _ (Nat.zero_le _) (by omega)]
        · have hok : p ≤ p10 ∧ p10 ≤ q ∧ 2 * p10 - p + (2 * n + 1 - j - q) = i := by omega
          simp [hok]
        · intro p1 _ _ hne
          have hnot : ¬(p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (2 * n + 1 - j - q) = i) := by omega
          simp [hnot]
      rw [hA0, hB1, hRHS]
      rfl
    · -- No hit: both sums are 0
      have hA0 : sumRange 0 j (fun p1 =>
          if p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (if q ≤ j then j - q else q - j) = i then 1 else 0) = 0 := by
        apply sumRange_zero
        intro p1 _ _
        have hnot : ¬(p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (if q ≤ j then j - q else q - j) = i) := by
          split <;> omega
        simp [hnot]
      have hB0 : sumRange 0 j (fun p1 =>
          if p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (2 * n + 1 - j - q) = i then 1 else 0) = 0 := by
        apply sumRange_zero
        intro p1 _ _
        have hnot : ¬(p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p + (2 * n + 1 - j - q) = i) := by omega
        simp [hnot]
      have hRHS0 : sumRange 0 (i - p) (fun t => if q = foldIdx n (j - i + p + 2 * t) then 1 else 0) = 0 := by
        apply sumRange_zero
        intro t _ ht_hi
        have hneq : q ≠ foldIdx n (j - i + p + 2 * t) := by
          unfold foldIdx
          by_cases hle : j - i + p + 2 * t ≤ n
          · simp only [hle, ↓reduceIte]; omega
          · simp only [hle, ↓reduceIte]; omega
        simp [hneq]
      rw [hA0, hB0, hRHS0]
      rfl

private theorem evalWtChain_extExtRow {n i j p : Nat} (F : Wt n → Int) (m : Nat) :
    evalWtChain F (extExtRow n i j p m) =
      sumRange 0 m (fun t => F (wtAdd (extExtWt n i j p t) (rho2 n))) := by
  induction m with
  | zero => simp [extExtRow, evalWtChain, sumRange]
  | succ m ih =>
    simp only [extExtRow, evalWtChain_append, evalWtChain, sumRange_succ, ih, Nat.zero_add]
    omega

private theorem evalWtChain_extExtRHSAux {n i j : Nat} (F : Wt n → Int) (m : Nat) :
    evalWtChain F (extExtRHSAux n i j m) =
      sumRange 0 m (fun p => sumRange 0 (i - p) (fun t => F (wtAdd (extExtWt n i j p t) (rho2 n)))) := by
  induction m with
  | zero =>
    simp only [extExtRHSAux, sumRange, Nat.sub_zero]
    exact evalWtChain_extExtRow F i
  | succ m ih =>
    simp only [extExtRHSAux, evalWtChain_append, sumRange_succ, ih, Nat.zero_add]
    rw [evalWtChain_extExtRow]

private theorem part4_ext_ext_altEq (n i j : Nat) (hn : 1 ≤ n) (hij : i ≤ j) (hj : j ≤ n) :
    AltEq n (shiftChain (wtAdd (extWt n j) (rho2 n)) (extChar n i)) (extExtRHS n i j) := by
  intro F hF
  unfold extExtRHS
  rw [evalWtChain_shift_extChar, evalWtChain_extExtRHSAux, posEval_two_blocks hF hj]
  -- Expand negEval inside and pad inner sums to fixed ranges p in [0, j], q in [0, n]
  have hpad : sumRange j (n - j) (fun q1 =>
      sumRange 0 j (fun p1 =>
        if (q1 - j) + p1 ≤ i then
          negEval F n (Nat.le_refl n) (i - (q1 - j) - p1)
            (wtAdd (wtAdd (extWt n p1) (extWt n q1)) (rho2 n))
        else 0)) =
    sumRange j (n - j) (fun q1 =>
      sumRange 0 j (fun p1 =>
        sumRange 0 j (fun p =>
          sumRange 0 n (fun q =>
            if p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i then
              tailCoeff n q1 (i - (2 * p1 - p) - (2 * q1 - j - q)) *
                F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
            else 0)))) := by
    apply sumRange_congr j (n - j)
    intro q1 hq1_lo hq1_hi
    apply sumRange_congr 0 j
    intro p1 _ hp1_hi
    have hp1q1 : p1 ≤ q1 := by omega
    have hq1n : q1 ≤ n := by omega
    by_cases hcond : (q1 - j) + p1 ≤ i
    · simp only [hcond, ↓reduceIte]
      rw [negEval_two_blocks hF hn hp1q1 hq1n (i - (q1 - j) - p1)]
      -- Pad p from [0, p1] to [0, j]
      have hpad_p : ∀ (f : Nat → Int),
          sumRange 0 p1 f = sumRange 0 j (fun p => if p ≤ p1 then f p else 0) := by
        intro f
        by_cases heq : p1 = j
        · subst heq
          apply sumRange_congr 0 p1
          intro p _ hp2
          have hle : p ≤ p1 := by omega
          simp [hle]
        · have hlen : j = p1 + (j - 1 - p1) + 1 := by omega
          conv => rhs; rw [hlen, sumRange_split 0 p1 (j - 1 - p1)]
          have hright : sumRange (0 + p1 + 1) (j - 1 - p1) (fun p => if p ≤ p1 then f p else 0) = 0 := by
            apply sumRange_zero
            intro p hp1 _
            rw [if_neg (by omega)]
          rw [hright, Int.add_zero]
          apply sumRange_congr 0 p1
          intro p _ hp2
          rw [if_pos (by omega)]
      rw [hpad_p]
      apply sumRange_congr 0 j
      intro p _ _
      by_cases hpp1 : p ≤ p1
      · simp only [hpp1, ↓reduceIte]
        -- Pad q from [p1, q1] to [0, n]
        have hpad_q : ∀ (g : Nat → Int),
            sumRange p1 (q1 - p1) g = sumRange 0 n (fun q => if p1 ≤ q ∧ q ≤ q1 then g q else 0) := by
          intro g
          have h1 : sumRange 0 q1 (fun q => if p1 ≤ q ∧ q ≤ q1 then g q else 0) =
              sumRange p1 (q1 - p1) g := by
            by_cases hp0 : p1 = 0
            · subst hp0
              simp only [Nat.sub_zero]
              apply sumRange_congr 0 q1
              intro q _ hq2
              rw [if_pos ⟨Nat.zero_le q, by omega⟩]
            · have hlen : q1 = (p1 - 1) + (q1 - p1) + 1 := by omega
              have hsplit_q : sumRange 0 q1 (fun q => if p1 ≤ q ∧ q ≤ q1 then g q else 0) =
                  sumRange 0 (p1 - 1) (fun q => if p1 ≤ q ∧ q ≤ q1 then g q else 0) +
                  sumRange (0 + (p1 - 1) + 1) (q1 - p1) (fun q => if p1 ≤ q ∧ q ≤ q1 then g q else 0) := by
                have hcongr_len : ∀ {a b : Nat} (h : a = b) (fn : Nat → Int), sumRange 0 a fn = sumRange 0 b fn := by
                  intro a b h fn; subst h; rfl
                rw [hcongr_len hlen, sumRange_split 0 (p1 - 1) (q1 - p1)]
              rw [hsplit_q]
              have hleft : sumRange 0 (p1 - 1) (fun q => if p1 ≤ q ∧ q ≤ q1 then g q else 0) = 0 := by
                apply sumRange_zero
                intro q _ hq2
                rw [if_neg (by omega)]
              have hidx : 0 + (p1 - 1) + 1 = p1 := by omega
              rw [hleft, Int.zero_add, hidx]
              apply sumRange_congr p1 (q1 - p1)
              intro q h1 h2
              rw [if_pos ⟨h1, by omega⟩]
          by_cases hqn : q1 = n
          · rw [← hqn, h1]
          · have hlen : n = q1 + (n - 1 - q1) + 1 := by omega
            have hsplit_n : sumRange 0 n (fun q => if p1 ≤ q ∧ q ≤ q1 then g q else 0) =
                sumRange 0 q1 (fun q => if p1 ≤ q ∧ q ≤ q1 then g q else 0) +
                sumRange (0 + q1 + 1) (n - 1 - q1) (fun q => if p1 ≤ q ∧ q ≤ q1 then g q else 0) := by
              have hcongr_len : ∀ {a b : Nat} (h : a = b) (fn : Nat → Int), sumRange 0 a fn = sumRange 0 b fn := by
                intro a b h fn; subst h; rfl
              rw [hcongr_len hlen, sumRange_split 0 q1 (n - 1 - q1)]
            rw [hsplit_n]
            have hright : sumRange (0 + q1 + 1) (n - 1 - q1) (fun q => if p1 ≤ q ∧ q ≤ q1 then g q else 0) = 0 := by
              apply sumRange_zero
              intro q hq1' _
              rw [if_neg (by omega)]
            rw [hright, Int.add_zero, h1]
        rw [hpad_q]
        apply sumRange_congr 0 n
        intro q _ _
        by_cases hqq : p1 ≤ q ∧ q ≤ q1
        · simp only [hqq, true_and, ↓reduceIte]
          have hcost : ((p1 - p) + (q1 - q) ≤ i - (q1 - j) - p1) ↔
              (2 * p1 - p + (2 * q1 - j - q) ≤ i) := by omega
          by_cases hc : (p1 - p) + (q1 - q) ≤ i - (q1 - j) - p1
          · have hc' := hcost.mp hc
            have hsub : i - (q1 - j) - p1 - (p1 - p) - (q1 - q) =
                i - (2 * p1 - p) - (2 * q1 - j - q) := by omega
            simp [hc, hc', hsub]
          · have hc' : ¬(2 * p1 - p + (2 * q1 - j - q) ≤ i) := fun h => hc (hcost.mpr h)
            simp [hc, hc']
        · have hnot : ¬(True ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i) := by
            intro h; exact hqq ⟨h.2.1, h.2.2.1⟩
          rw [if_neg hqq, if_neg hnot]
      · simp only [hpp1, ↓reduceIte]
        symm
        apply sumRange_zero
        intro q _ _; simp
    · simp only [hcond, ↓reduceIte]
      symm
      apply sumRange_zero
      intro p _ _
      apply sumRange_zero
      intro q _ _
      have hnot : ¬(p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i) := by omega
      simp [hnot]
  rw [hpad]
  -- Reorder sums: move (p, q) outside and (p1, q1) inside
  have hswap1 : sumRange j (n - j) (fun q1 =>
      sumRange 0 j (fun p1 =>
        sumRange 0 j (fun p =>
          sumRange 0 n (fun q =>
            if p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i then
              tailCoeff n q1 (i - (2 * p1 - p) - (2 * q1 - j - q)) *
                F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
            else 0)))) =
    sumRange 0 j (fun p =>
      sumRange 0 n (fun q =>
        sumRange 0 j (fun p1 =>
          sumRange j (n - j) (fun q1 =>
            if p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i then
              tailCoeff n q1 (i - (2 * p1 - p) - (2 * q1 - j - q)) *
                F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
            else 0)))) := by
    rw [sumRange_comm j (n - j) 0 j]
    have h1 : (sumRange 0 j (fun p1 => sumRange j (n - j) (fun q1 => sumRange 0 j (fun p => sumRange 0 n (fun q =>
        if p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i then
          tailCoeff n q1 (i - (2 * p1 - p) - (2 * q1 - j - q)) *
            F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
        else 0))))) =
      (sumRange 0 j (fun p1 => sumRange 0 j (fun p => sumRange j (n - j) (fun q1 => sumRange 0 n (fun q =>
        if p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i then
          tailCoeff n q1 (i - (2 * p1 - p) - (2 * q1 - j - q)) *
            F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
        else 0))))) :=
      sumRange_congr 0 j _ _ (fun p1 _ _ => sumRange_comm j (n - j) 0 j _)
    rw [h1, sumRange_comm 0 j 0 j]
    apply sumRange_congr 0 j
    intro p _ _
    have h2 : (sumRange 0 j (fun p1 => sumRange j (n - j) (fun q1 => sumRange 0 n (fun q =>
        if p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i then
          tailCoeff n q1 (i - (2 * p1 - p) - (2 * q1 - j - q)) *
            F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
        else 0)))) =
      (sumRange 0 j (fun p1 => sumRange 0 n (fun q => sumRange j (n - j) (fun q1 =>
        if p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i then
          tailCoeff n q1 (i - (2 * p1 - p) - (2 * q1 - j - q)) *
            F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
        else 0)))) :=
      sumRange_congr 0 j _ _ (fun p1 _ _ => sumRange_comm j (n - j) 0 n _)
    rw [h2]
    exact sumRange_comm 0 j 0 n _
  rw [hswap1]
  -- Trim p from [0, j] to [0, i]
  have htrim_p : sumRange 0 j (fun p =>
      sumRange 0 n (fun q =>
        sumRange 0 j (fun p1 =>
          sumRange j (n - j) (fun q1 =>
            if p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i then
              tailCoeff n q1 (i - (2 * p1 - p) - (2 * q1 - j - q)) *
                F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
            else 0)))) =
    sumRange 0 i (fun p =>
      sumRange 0 n (fun q =>
        sumRange 0 j (fun p1 =>
          sumRange j (n - j) (fun q1 =>
            if p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i then
              tailCoeff n q1 (i - (2 * p1 - p) - (2 * q1 - j - q)) *
                F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
            else 0)))) := by
    by_cases heq : i = j
    · rw [heq]
    · have hlen : j = i + (j - 1 - i) + 1 := by omega
      have hcongr_len : ∀ {a b : Nat} (h : a = b) (fn : Nat → Int), sumRange 0 a fn = sumRange 0 b fn := by
        intro a b h fn; subst h; rfl
      rw [hcongr_len hlen, sumRange_split 0 i (j - 1 - i)]
      have hright : sumRange (0 + i + 1) (j - 1 - i) (fun p =>
          sumRange 0 n (fun q =>
            sumRange 0 j (fun p1 =>
              sumRange j (n - j) (fun q1 =>
                if p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i then
                  tailCoeff n q1 (i - (2 * p1 - p) - (2 * q1 - j - q)) *
                    F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
                else 0)))) = 0 := by
        apply sumRange_zero
        intro p hp1 _
        apply sumRange_zero; intro q _ _
        apply sumRange_zero; intro p1 _ _
        apply sumRange_zero; intro q1 _ _
        have hnot : ¬(p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i) := by omega
        simp [hnot]
      rw [hright, Int.add_zero]
  rw [htrim_p]
  apply sumRange_congr 0 i
  intro p _ hp_le
  -- Factor out F(extWt n p + extWt n q + rho2 n) and apply p1_sum_matches_fold
  have hfactor : sumRange 0 n (fun q =>
      sumRange 0 j (fun p1 =>
        sumRange j (n - j) (fun q1 =>
          if p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i then
            tailCoeff n q1 (i - (2 * p1 - p) - (2 * q1 - j - q)) *
              F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n))
          else 0))) =
    sumRange 0 n (fun q =>
      sumRange 0 (i - p) (fun t =>
        (if q = foldIdx n (j - i + p + 2 * t) then 1 else 0) *
          F (wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n)))) := by
    apply sumRange_congr 0 n
    intro q _ hq_le
    rw [← sumRange_mul_right, ← p1_sum_matches_fold n i j p q hij hj (by omega) (by omega), sumRange_mul_right]
    apply sumRange_congr 0 j
    intro p1 _ _
    by_cases hcond : p ≤ p1 ∧ p1 ≤ q ∧ 2 * p1 - p ≤ i
    · simp only [hcond, true_and, ↓reduceIte]
      unfold q1SumCoeff
      rw [sumRange_mul_right]
      apply sumRange_congr j (n - j)
      intro q1 _ _
      by_cases hqcond : q ≤ q1 ∧ 2 * q1 - j - q ≤ i - (2 * p1 - p)
      · have hall : p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i :=
          ⟨hcond.1, hcond.2.1, hqcond.1, by omega⟩
        simp [hqcond, hall]
      · have hnot : ¬(q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i) := by
          intro h; exact hqcond ⟨h.1, by omega⟩
        rw [if_neg hnot, if_neg hqcond, Int.zero_mul]
    · simp only [hcond, ↓reduceIte, Int.zero_mul]
      apply sumRange_zero
      intro q1 _ _
      have hnot : ¬(p ≤ p1 ∧ p1 ≤ q ∧ q ≤ q1 ∧ 2 * p1 - p + (2 * q1 - j - q) ≤ i) := by
        intro h; exact hcond ⟨h.1, h.2.1, by omega⟩
      simp [hnot]
  rw [hfactor, sumRange_comm 0 n 0 (i - p)]
  apply sumRange_congr 0 (i - p)
  intro t _ ht_le
  have hfold_le : foldIdx n (j - i + p + 2 * t) ≤ n := by
    unfold foldIdx
    by_cases hle : j - i + p + 2 * t ≤ n
    · simp [hle]
    · simp only [hle, ↓reduceIte]; omega
  rw [sumRange_single 0 n (foldIdx n (j - i + p + 2 * t)) _ (Nat.zero_le _) (by omega)]
  · simp [extExtWt]
  · intro q _ _ hne
    simp [hne]

/-! ### Section 4e: Dominance and Multiplicity-Freeness (Injectivity) -/

private theorem extWt_isDomWt (n k : Nat) : IsDomWt (extWt n k) := by
  constructor
  · intro r; unfold extWt; split <;> omega
  · intro r1 r2 hr; unfold extWt; split <;> split <;> omega

private theorem wtAdd_isDomWt {n : Nat} {u v : Wt n} (hu : IsDomWt u) (hv : IsDomWt v) :
    IsDomWt (wtAdd u v) := by
  constructor
  · intro r; unfold wtAdd; have h1 := hu.1 r; have h2 := hv.1 r; omega
  · intro r1 r2 hr; unfold wtAdd; have h1 := hu.2 r1 r2 hr; have h2 := hv.2 r1 r2 hr; omega

private theorem part4_ext_ext_dom (n i j p t : Nat) :
    IsDomWt (extExtWt n i j p t) :=
  wtAdd_isDomWt (extWt_isDomWt n p) (extWt_isDomWt n (foldIdx n (j - i + p + 2 * t)))

private theorem part4_ext_ext_inj (n i j : Nat) (hij : i ≤ j) (hj : j ≤ n)
    (p1 t1 p2 t2 : Nat)
    (hp1 : p1 ≤ i) (ht1 : t1 ≤ i - p1) (hp2 : p2 ≤ i) (ht2 : t2 ≤ i - p2)
    (heq : extExtWt n i j p1 t1 = extExtWt n i j p2 t2) :
    p1 = p2 ∧ t1 = t2 := by
  let qf1 := foldIdx n (j - i + p1 + 2 * t1)
  let qf2 := foldIdx n (j - i + p2 + 2 * t2)
  have hqf1_bounds : p1 ≤ qf1 ∧ qf1 ≤ n := by
    dsimp only [qf1]; unfold foldIdx
    by_cases h : j - i + p1 + 2 * t1 ≤ n
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  have hqf2_bounds : p2 ≤ qf2 ∧ qf2 ≤ n := by
    dsimp only [qf2]; unfold foldIdx
    by_cases h : j - i + p2 + 2 * t2 ≤ n
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  have hp_eq : p1 = p2 := by
    by_cases h1 : p1 < p2
    · have hv := congrFun heq ⟨p1, by omega⟩
      unfold extExtWt wtAdd extWt at hv
      have ha : ¬(p1 < p1) := by omega
      have hb : p1 < p2 := h1
      have hc : p1 < foldIdx n (j - i + p2 + 2 * t2) := by omega
      simp only [ha, hb, hc, ↓reduceIte] at hv
      split at hv <;> omega
    · by_cases h2 : p2 < p1
      · have hv := congrFun heq ⟨p2, by omega⟩
        unfold extExtWt wtAdd extWt at hv
        have ha : ¬(p2 < p2) := by omega
        have hb : p2 < p1 := h2
        have hc : p2 < foldIdx n (j - i + p1 + 2 * t1) := by omega
        simp only [ha, hb, hc, ↓reduceIte] at hv
        split at hv <;> omega
      · omega
  subst hp_eq
  have hqf_eq : qf1 = qf2 := by
    by_cases h1 : qf1 < qf2
    · have hv := congrFun heq ⟨qf1, by omega⟩
      unfold extExtWt wtAdd extWt at hv
      have ha : ¬(qf1 < p1) := by omega
      have hb : ¬(qf1 < foldIdx n (j - i + p1 + 2 * t1)) := by omega
      have hc : qf1 < foldIdx n (j - i + p1 + 2 * t2) := h1
      simp only [ha, hb, hc, ↓reduceIte] at hv
      omega
    · by_cases h2 : qf2 < qf1
      · have hv := congrFun heq ⟨qf2, by omega⟩
        unfold extExtWt wtAdd extWt at hv
        have ha : ¬(qf2 < p1) := by omega
        have hb : ¬(qf2 < foldIdx n (j - i + p1 + 2 * t2)) := by omega
        have hc : qf2 < foldIdx n (j - i + p1 + 2 * t1) := h2
        simp only [ha, hb, hc, ↓reduceIte] at hv
        omega
      · omega
  have ht_eq : t1 = t2 := by
    dsimp only [qf1, qf2] at hqf_eq
    unfold foldIdx at hqf_eq
    by_cases h1 : j - i + p1 + 2 * t1 ≤ n <;> by_cases h2 : j - i + p1 + 2 * t2 ≤ n
    · simp only [h1, h2, ↓reduceIte] at hqf_eq; omega
    · simp only [h1, h2, ↓reduceIte] at hqf_eq; omega
    · simp only [h1, h2, ↓reduceIte] at hqf_eq; omega
    · simp only [h1, h2, ↓reduceIte] at hqf_eq; omega
  exact ⟨rfl, ht_eq⟩

/-! ## Section 5: Part 5 — Non-Fundamental Summands in Every Rank -/

private theorem part5_non_fundamental :
    ((∀ n : Nat, 1 ≤ n →
        wtAdd (spinWt n) (spinWt n) = extWt n n ∧
        wtAdd (spinWt n) (spinWt n) ≠ wtZero n ∧
        (∀ k : Nat, 1 ≤ k → k ≤ n → wtAdd (spinWt n) (spinWt n) ≠ fundWt n k)) ∧
     (∀ (n i : Nat), 2 ≤ n → 1 ≤ i → i < n →
        wtAdd (fundWt n i) (fundWt n n) ≠ wtZero n ∧
        (∀ k : Nat, 1 ≤ k → k ≤ n → wtAdd (fundWt n i) (fundWt n n) ≠ fundWt n k)) ∧
     (∀ n : Nat, 2 ≤ n →
        wtAdd (fundWt n 1) (fundWt n 1) ≠ wtZero n ∧
        (∀ k : Nat, 1 ≤ k → k ≤ n → wtAdd (fundWt n 1) (fundWt n 1) ≠ fundWt n k))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · funext r; unfold wtAdd spinWt extWt; simp [r.isLt]
    · intro h
      have hv := congrFun h ⟨0, hn⟩
      unfold wtAdd spinWt wtZero at hv
      omega
    · intro k hk1 hkn h
      by_cases hkn' : k = n
      · subst hkn'
        have hv := congrFun h ⟨0, hn⟩
        unfold wtAdd fundWt spinWt at hv
        simp only [↓reduceIte] at hv
        omega
      · have hv := congrFun h ⟨n - 1, by omega⟩
        unfold wtAdd spinWt fundWt extWt at hv
        have hnot : ¬(n - 1 < k) := by omega
        simp only [hkn', hnot, ↓reduceIte] at hv
        omega
  · intro n i hn hi1 hin
    have hne_i : i ≠ n := by omega
    refine ⟨?_, ?_⟩
    · intro h
      have hv := congrFun h ⟨0, by omega⟩
      unfold wtAdd fundWt spinWt extWt wtZero at hv
      have h0i : 0 < i := by omega
      simp only [hne_i, h0i, ↓reduceIte] at hv
      omega
    · intro k hk1 hkn h
      have hv := congrFun h ⟨0, by omega⟩
      unfold wtAdd fundWt spinWt extWt at hv
      have h0i : 0 < i := by omega
      have h0k : 0 < k := by omega
      by_cases hkn' : k = n
      · simp only [hne_i, h0i, hkn', ↓reduceIte] at hv; omega
      · simp only [hne_i, h0i, hkn', h0k, ↓reduceIte] at hv; omega
  · intro n hn
    have h1n : 1 ≠ n := by omega
    refine ⟨?_, ?_⟩
    · intro h
      have hv := congrFun h ⟨0, by omega⟩
      unfold wtAdd fundWt extWt wtZero at hv
      have h01 : 0 < 1 := by omega
      simp only [h1n, h01, ↓reduceIte] at hv
      omega
    · intro k hk1 hkn h
      have hv := congrFun h ⟨0, by omega⟩
      unfold wtAdd fundWt spinWt extWt at hv
      have h01 : 0 < 1 := by omega
      have h0k : 0 < k := by omega
      by_cases hkn' : k = n
      · simp only [h1n, h01, hkn', ↓reduceIte] at hv; omega
      · simp only [h1n, h01, hkn', h0k, ↓reduceIte] at hv; omega

/-! ## Section 6: Final Assembly (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_420416.main :=
  ⟨part1_linear_independence,
   part2_spin_spin,
   part3_ext_spin,
   fun n i j hn hij hj =>
     ⟨part4_ext_ext_altEq n i j hn hij hj,
      fun p t _ _ => part4_ext_ext_dom n i j p t,
      fun p1 t1 p2 t2 hp1 ht1 hp2 ht2 heq =>
        part4_ext_ext_inj n i j hij hj p1 t1 p2 t2 hp1 ht1 hp2 ht2 heq⟩,
   part5_non_fundamental⟩
