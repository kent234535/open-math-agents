import OMAStatements.S_mo_348267
import Mathlib.Logic.Basic

namespace OMA.S_mo_348267

/-! ## Part 1: Sorting, Multiset Counting & General Lusztig Symbol Theory -/

private def IsNonDec : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≤ y ∧ IsNonDec (y :: rest)

private theorem listSum_append (l1 l2 : List Nat) :
    listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih]; omega

private theorem listSum_map_succ (l : List Nat) :
    listSum (l.map (· + 1)) = listSum l + l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]; omega

private theorem listSum_map_mul (d : Nat) (l : List Nat) :
    listSum (l.map (d * ·)) = d * listSum l := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.mul_add]

private theorem listCount_append (k : Nat) (l1 l2 : List Nat) :
    listCount k (l1 ++ l2) = listCount k l1 + listCount k l2 := by
  induction l1 with
  | nil => simp [listCount]
  | cons x xs ih => simp [listCount, ih]; omega

private theorem insertAsc_length (x : Nat) (l : List Nat) :
    (insertAsc x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold insertAsc
    split <;> simp [ih]

private theorem sortAsc_length (l : List Nat) :
    (sortAsc l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortAsc, insertAsc_length, ih]

private theorem insertAsc_sum (x : Nat) (l : List Nat) :
    listSum (insertAsc x l) = x + listSum l := by
  induction l with
  | nil => simp [insertAsc, listSum]
  | cons y ys ih =>
    unfold insertAsc
    split
    · simp [listSum]
    · simp [listSum, ih]; omega

private theorem sortAsc_sum (l : List Nat) :
    listSum (sortAsc l) = listSum l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortAsc, insertAsc_sum, listSum, ih]

private theorem insertAsc_count (k x : Nat) (l : List Nat) :
    listCount k (insertAsc x l) = (if x == k then 1 else 0) + listCount k l := by
  induction l with
  | nil => simp [insertAsc, listCount]
  | cons y ys ih =>
    unfold insertAsc
    split
    · simp [listCount]
    · simp [listCount, ih]; omega

private theorem sortAsc_count (k : Nat) (l : List Nat) :
    listCount k (sortAsc l) = listCount k l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortAsc, insertAsc_count, listCount, ih]

private theorem isNonDec_insertAsc (x : Nat) (l : List Nat) (hl : IsNonDec l) :
    IsNonDec (insertAsc x l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    unfold insertAsc
    split
    · next hxy => exact ⟨hxy, hl⟩
    · next hxy =>
      cases ys with
      | nil =>
        refine ⟨by omega, trivial⟩
      | cons z zs =>
        have hle : y ≤ z := hl.1
        have hzs : IsNonDec (z :: zs) := hl.2
        have hrec := ih hzs
        unfold insertAsc at hrec ⊢
        by_cases hxz : x ≤ z
        · simp only [hxz, ↓reduceIte]; exact ⟨by omega, hxz, hzs⟩
        · simp only [hxz, ↓reduceIte] at hrec ⊢; exact ⟨hle, hrec⟩

private theorem sortAsc_isNonDec (l : List Nat) : IsNonDec (sortAsc l) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact isNonDec_insertAsc x (sortAsc xs) ih

private theorem isNonDec_head_le_all {x : Nat} {xs : List Nat} (h : IsNonDec (x :: xs)) :
    ∀ y, 0 < listCount y xs → x ≤ y := by
  induction xs generalizing x with
  | nil => intro y hy; simp [listCount] at hy
  | cons z zs ih =>
    intro y hy
    simp only [listCount] at hy
    by_cases hzy : z == y
    · have heq : z = y := eq_of_beq hzy
      subst heq; exact h.1
    · simp only [hzy, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hy
      exact Nat.le_trans h.1 (ih h.2 y hy)

private theorem isNonDec_eq_of_count (l1 l2 : List Nat)
    (h1 : IsNonDec l1) (h2 : IsNonDec l2)
    (hc : ∀ k, listCount k l1 = listCount k l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      have h := hc y
      simp [listCount] at h; omega
  | cons x xs ih =>
    cases l2 with
    | nil =>
      have h := hc x
      simp [listCount] at h
    | cons y ys =>
      have hx : 0 < listCount x (y :: ys) := by
        rw [← hc x]; simp [listCount]; omega
      have hy : 0 < listCount y (x :: xs) := by
        rw [hc y]; simp [listCount]; omega
      have hxy : x ≤ y := by
        by_cases h : x == y
        · exact Nat.le_of_eq (eq_of_beq h)
        · simp only [listCount, h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hy
          exact isNonDec_head_le_all h1 y hy
      have hyx : y ≤ x := by
        by_cases h : y == x
        · exact Nat.le_of_eq (eq_of_beq h)
        · simp only [listCount, h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hx
          exact isNonDec_head_le_all h2 x hx
      have heq : x = y := Nat.le_antisymm hxy hyx
      subst heq
      congr 1
      apply ih
      · cases xs with | nil => trivial | cons _ _ => exact h1.2
      · cases ys with | nil => trivial | cons _ _ => exact h2.2
      · intro k
        have hk := hc k
        simp only [listCount] at hk
        omega

private theorem insertAsc_map_succ (x : Nat) (l : List Nat) :
    insertAsc (x + 1) (l.map (· + 1)) = (insertAsc x l).map (· + 1) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map, insertAsc]
    by_cases h : x ≤ y
    · have h' : x + 1 ≤ y + 1 := Nat.add_le_add_right h 1
      simp [h, h']
    · have h' : ¬ (x + 1 ≤ y + 1) := by omega
      simp [h, h', ih]

private theorem sortAsc_map_succ (l : List Nat) :
    sortAsc (l.map (· + 1)) = (sortAsc l).map (· + 1) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortAsc, ih, insertAsc_map_succ]

private theorem sortAsc_shift_append (A B : List Nat) :
    sortAsc ((0 :: A.map (· + 1)) ++ (0 :: B.map (· + 1))) =
      0 :: 0 :: (sortAsc (A ++ B)).map (· + 1) := by
  have h1 : IsNonDec (0 :: 0 :: (sortAsc (A ++ B)).map (· + 1)) := by
    have hnd : IsNonDec ((sortAsc (A ++ B)).map (· + 1)) := by
      rw [← sortAsc_map_succ]; exact sortAsc_isNonDec _
    cases h : (sortAsc (A ++ B)).map (· + 1) with
    | nil => exact ⟨Nat.le_refl 0, trivial⟩
    | cons z zs =>
      rw [h] at hnd
      exact ⟨Nat.le_refl 0, Nat.zero_le z, hnd⟩
  apply isNonDec_eq_of_count _ _ (sortAsc_isNonDec _) h1
  intro k
  rw [sortAsc_count, listCount_append]
  have hmap_cnt : ∀ (l : List Nat),
      listCount k (l.map (· + 1)) = if k == 0 then 0 else listCount (k - 1) l := by
    intro l
    induction l with
    | nil => simp [listCount]
    | cons x xs ih =>
      simp only [List.map, listCount, ih]
      cases k with
      | zero => simp
      | succ m =>
        have hbeq : (x + 1 == m + 1) = (x == m) := by
          by_cases hxm : x = m <;> simp [hxm]
        simp [hbeq]
  rw [listCount, listCount, listCount, listCount, hmap_cnt, hmap_cnt, hmap_cnt, sortAsc_count, listCount_append]
  cases k with
  | zero => simp
  | succ m =>
    have hne : ((0 : Nat) == m + 1) = false := rfl
    have hne' : ((m + 1 : Nat) == 0) = false := rfl
    simp only [hne, hne', Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    omega

private theorem pairMinSum_zero_cons (l : List Nat) :
    pairMinSum (0 :: l) = pairMinSum l := by
  have hz : listSum (l.map (fun y => min 0 y)) = 0 := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map, listSum, Nat.zero_min, Nat.zero_add]
      exact ih
  change listSum (l.map (fun y => min 0 y)) + pairMinSum l = pairMinSum l
  rw [hz, Nat.zero_add]

private theorem pairMinSum_map_succ (l : List Nat) :
    pairMinSum (l.map (· + 1)) = pairMinSum l + l.length * (l.length - 1) / 2 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map, pairMinSum, List.map_map, ih, List.length]
    have hmin : listSum (xs.map (fun y => min (x + 1) (y + 1))) =
        listSum (xs.map (fun y => min x y)) + xs.length := by
      clear ih
      induction xs with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.map, listSum, List.length]
        rw [ihy]
        have hm : min (x + 1) (y + 1) = min x y + 1 := by omega
        omega
    have htri : (xs.length + 1) * xs.length / 2 = xs.length + xs.length * (xs.length - 1) / 2 := by
      cases xs with
      | nil => rfl
      | cons z zs =>
        simp only [List.length, Nat.add_sub_cancel]
        have h2 : (zs.length + 1 + 1) * (zs.length + 1) =
            2 * (zs.length + 1) + (zs.length + 1) * zs.length := by
          have h1 : (zs.length + 1 + 1) * (zs.length + 1) = (zs.length + 1) * (2 + zs.length) := by
            rw [Nat.mul_comm]; congr 1; omega
          rw [h1, Nat.mul_add, Nat.mul_comm (zs.length + 1) 2]
        rw [h2]; omega
    have hsub : xs.length + 1 - 1 = xs.length := Nat.add_sub_cancel _ 1
    rw [hsub, htri]
    have hcomp : ((fun y => min (x + 1) y) ∘ (· + 1)) = (fun y => min (x + 1) (y + 1)) := rfl
    rw [hcomp, hmin]
    omega

private theorem isStrictInc_map_succ (l : List Nat) (h : IsStrictInc l) :
    IsStrictInc (l.map (· + 1)) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      exact ⟨Nat.add_lt_add_right h.1 1, ih h.2⟩

private theorem isStrictInc_zero_map_succ (l : List Nat) (h : IsStrictInc l) :
    IsStrictInc (0 :: l.map (· + 1)) := by
  cases l with
  | nil => trivial
  | cons x xs =>
    exact ⟨Nat.zero_lt_succ x, isStrictInc_map_succ (x :: xs) h⟩

private theorem symShift_spec (S : SymB) (hS : IsValidSymB S) :
    IsValidSymB (symShift S) ∧
    symRank (symShift S) = symRank S ∧
    symA (symShift S) = symA S := by
  rcases hS with ⟨htop, hbot, hlt, hodd⟩
  have hm_odd : (S.top.length + S.bot.length) % 2 = 1 := by omega
  let k := (S.top.length + S.bot.length - 1) / 2
  have hm_eq : S.top.length + S.bot.length = 2 * k + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨isStrictInc_zero_map_succ _ htop, isStrictInc_zero_map_succ _ hbot, ?_, ?_⟩
    · simp [symShift]; omega
    · simp [symShift]; omega
  · unfold symRank symShift
    simp only [List.length_cons, List.length_map, listSum, listSum_map_succ]
    have hk1 : (S.top.length + 1 + (S.bot.length + 1) - 1) / 2 = k + 1 := by omega
    have hk0 : (S.top.length + S.bot.length - 1) / 2 = k := rfl
    rw [hk1, hk0]
    have hsq : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [hsq]
    omega
  · unfold symA symShift
    simp only [List.length_cons, List.length_map]
    have hk1 : (S.top.length + 1 + (S.bot.length + 1) - 1) / 2 = k + 1 := by omega
    have hk0 : (S.top.length + S.bot.length - 1) / 2 = k := rfl
    rw [hk1, hk0, sortAsc_shift_append, pairMinSum_zero_cons, pairMinSum_zero_cons, pairMinSum_map_succ]
    rw [sortAsc_length, List.length_append, hm_eq]
    have hdiv : (2 * k + 1) * (2 * k + 1 - 1) / 2 = k * (2 * k + 1) := by
      have h1 : 2 * k + 1 - 1 = 2 * k := by omega
      rw [h1]
      have h2 : (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) := by
        rw [Nat.mul_comm (2 * k + 1) (2 * k), Nat.mul_assoc, Nat.mul_comm k (2 * k + 1)]
      rw [h2, Nat.mul_div_right _ (by omega)]
    rw [hdiv]
    have hbase : basePairMinSum (k + 1) = basePairMinSum k + k * (2 * k + 1) := rfl
    rw [hbase]
    omega

private theorem symA_sameFamily (S1 S2 : SymB) (h : SameFamily S1 S2) :
    symA S1 = symA S2 := by
  unfold symA
  have hlen : S1.top.length + S1.bot.length = S2.top.length + S2.bot.length := by
    have h1 := sortAsc_length (S1.top ++ S1.bot)
    have h2 := sortAsc_length (S2.top ++ S2.bot)
    rw [h] at h1
    simp only [List.length_append] at h1 h2
    omega
  rw [h, hlen]

private theorem evenElems_oddElems_length (L : List Nat) :
    (evenElems L).length + (oddElems L).length = L.length ∧
    (L.length % 2 = 1 → (evenElems L).length = (oddElems L).length + 1) := by
  match L with
  | [] => simp [evenElems, oddElems]
  | [_] => simp [evenElems, oddElems]
  | x :: y :: rest =>
    have ih := evenElems_oddElems_length rest
    simp only [evenElems, oddElems, List.length_cons]
    constructor
    · omega
    · intro hodd
      have hodd' : rest.length % 2 = 1 := by omega
      have := ih.2 hodd'
      omega

private theorem evenElems_oddElems_count (k : Nat) (L : List Nat) :
    listCount k (evenElems L ++ oddElems L) = listCount k L := by
  match L with
  | [] => rfl
  | [x] => simp [evenElems, oddElems, listCount]
  | x :: y :: rest =>
    have ih := evenElems_oddElems_count k rest
    simp only [evenElems, oddElems, List.cons_append, listCount_append, listCount] at ih ⊢
    omega

private theorem evenElems_oddElems_interleaved (L : List Nat)
    (hnd : IsNonDec L) (hodd : L.length % 2 = 1) :
    IsInterleaved (evenElems L) (oddElems L) := by
  match L with
  | [] => simp at hodd
  | [_] => trivial
  | [_, _] => simp at hodd
  | x :: y :: z :: rest =>
    have hnd' : IsNonDec (z :: rest) := hnd.2.2
    have hodd' : (z :: rest).length % 2 = 1 := by simp at hodd ⊢; omega
    have ih := evenElems_oddElems_interleaved (z :: rest) hnd' hodd'
    cases rest with
    | nil =>
      exact ⟨hnd.1, hnd.2.1, trivial⟩
    | cons w ws =>
      exact ⟨hnd.1, hnd.2.1, ih⟩

private theorem isStrictInc_count_le_one (L : List Nat) (h : IsStrictInc L) (k : Nat) :
    listCount k L ≤ 1 := by
  induction L with
  | nil => simp [listCount]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [listCount]
      split <;> omega
    | cons y ys =>
      have hlt : x < y := h.1
      have hxs : IsStrictInc (y :: ys) := h.2
      have hnd : IsNonDec (y :: ys) := by
        clear ih h hlt
        induction ys generalizing y with
        | nil => trivial
        | cons z zs ihy => exact ⟨Nat.le_of_lt hxs.1, ihy z hxs.2⟩
      by_cases hxk : x == k
      · have heq : x = k := eq_of_beq hxk
        subst heq
        have hzero : listCount x (y :: ys) = 0 := Classical.byContradiction (fun hne => by
          have hpos : 0 < listCount x (y :: ys) := Nat.pos_of_ne_zero hne
          simp only [listCount] at hpos
          by_cases hyx : y == x
          · have := eq_of_beq hyx; omega
          · simp only [hyx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
            have := isNonDec_head_le_all hnd x hpos
            omega)
        change (if x == x then 1 else 0) + listCount x (y :: ys) ≤ 1
        rw [hzero]; simp
      · simp only [listCount, hxk, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih hxs

private theorem isStrictInc_even_odd_of_count_le_two (L : List Nat)
    (hnd : IsNonDec L) (hc : ∀ k, listCount k L ≤ 2) :
    IsStrictInc (evenElems L) ∧ IsStrictInc (oddElems L) := by
  match L with
  | [] => exact ⟨trivial, trivial⟩
  | [_] => exact ⟨trivial, trivial⟩
  | [_, _] => exact ⟨trivial, trivial⟩
  | x :: y :: z :: rest =>
    have hnd1 : IsNonDec (y :: z :: rest) := hnd.2
    have hnd2 : IsNonDec (z :: rest) := hnd1.2
    have hc2 : ∀ k, listCount k (z :: rest) ≤ 2 := fun k => by
      have hk := hc k
      change (if x == k then 1 else 0) + ((if y == k then 1 else 0) + listCount k (z :: rest)) ≤ 2 at hk
      omega
    have ih2 := isStrictInc_even_odd_of_count_le_two (z :: rest) hnd2 hc2
    have hxz : x < z := Classical.byContradiction (fun hnot => by
      have h1 := hnd.1; have h2 := hnd1.1
      have heq : x = z := by omega
      have hxy : x = y := by omega
      subst hxy; subst heq
      have hk := hc x
      simp only [listCount, beq_self_eq_true, ↓reduceIte] at hk
      omega)
    have heven : IsStrictInc (evenElems (x :: y :: z :: rest)) := by
      cases rest with
      | nil => exact ⟨hxz, trivial⟩
      | cons w ws =>
        exact ⟨hxz, ih2.1⟩
    have hodd : IsStrictInc (oddElems (x :: y :: z :: rest)) := by
      cases rest with
      | nil => trivial
      | cons w ws =>
        have hyw : y < w := Classical.byContradiction (fun hnot => by
          have h1 := hnd1.1; have h2 := hnd2.1
          have heq : y = w := by omega
          have hyz : y = z := by omega
          subst hyz; subst heq
          have hk := hc y
          simp only [listCount, beq_self_eq_true, ↓reduceIte] at hk
          omega)
        cases ws with
        | nil => exact ⟨hyw, trivial⟩
        | cons u us =>
          have ih3 := isStrictInc_even_odd_of_count_le_two (z :: w :: u :: us) hnd2 hc2
          exact ⟨hyw, ih3.2⟩
    exact ⟨heven, hodd⟩

private theorem specializeSym_spec (S : SymB) (hS : IsValidSymB S) :
    IsSpecialSymB (specializeSym S) ∧
    SameFamily S (specializeSym S) ∧
    symRank (specializeSym S) = symRank S ∧
    symA (specializeSym S) = symA S := by
  let L := sortAsc (S.top ++ S.bot)
  have hnd : IsNonDec L := sortAsc_isNonDec _
  have hodd : L.length % 2 = 1 := by
    have hl : L.length = S.top.length + S.bot.length := by
      rw [sortAsc_length, List.length_append]
    rcases hS with ⟨_, _, hlt, ho⟩
    omega
  have hc2 : ∀ k, listCount k L ≤ 2 := fun k => by
    rw [sortAsc_count, listCount_append]
    have h1 := isStrictInc_count_le_one S.top hS.1 k
    have h2 := isStrictInc_count_le_one S.bot hS.2.1 k
    omega
  have hlen := evenElems_oddElems_length L
  have hinc := isStrictInc_even_odd_of_count_le_two L hnd hc2
  have hinter := evenElems_oddElems_interleaved L hnd hodd
  have hfam : SameFamily S (specializeSym S) := by
    unfold SameFamily specializeSym
    dsimp only
    apply isNonDec_eq_of_count _ _ (sortAsc_isNonDec _) (sortAsc_isNonDec _)
    intro k
    rw [sortAsc_count, sortAsc_count, evenElems_oddElems_count, sortAsc_count]
  have hsp : IsSpecialSymB (specializeSym S) := by
    have hlen' : (evenElems L).length = (oddElems L).length + 1 := hlen.2 hodd
    refine ⟨⟨hinc.1, hinc.2, ?_, ?_⟩, hlen', hinter⟩
    · dsimp only [specializeSym, L] at hlen' ⊢; omega
    · dsimp only [specializeSym, L] at hlen' ⊢; omega
  have hrk : symRank (specializeSym S) = symRank S := by
    unfold symRank
    have hlen_eq : (specializeSym S).top.length + (specializeSym S).bot.length =
        S.top.length + S.bot.length := by
      have h1 := sortAsc_length (S.top ++ S.bot)
      have h2 := sortAsc_length ((specializeSym S).top ++ (specializeSym S).bot)
      rw [hfam] at h1
      simp only [List.length_append] at h1 h2
      omega
    have hsum_eq : listSum (specializeSym S).top + listSum (specializeSym S).bot =
        listSum S.top + listSum S.bot := by
      have h1 := sortAsc_sum (S.top ++ S.bot)
      have h2 := sortAsc_sum ((specializeSym S).top ++ (specializeSym S).bot)
      rw [hfam] at h1
      simp only [listSum_append] at h1 h2
      omega
    rw [hlen_eq, hsum_eq]
  exact ⟨hsp, hfam, hrk, (symA_sameFamily S (specializeSym S) hfam).symm⟩

/-! ## Part 2: Symplectic Unipotent Support & Verification on C_1, C_2, C_3, C_4 -/

private theorem symToSpUnipSupport_sameFamily (S1 S2 : SymB) (h : SameFamily S1 S2) :
    symToSpUnipSupport S1 = symToSpUnipSupport S2 := by
  unfold symToSpUnipSupport specializeSym
  rw [h]

private theorem listCount_zero_of_gt (mu : List Nat) (k : Nat) (hk : listMax mu < k) :
    listCount k mu = 0 := by
  induction mu with
  | nil => rfl
  | cons x xs ih =>
    unfold listMax at hk
    have hx : x < k := by omega
    have hxs : listMax xs < k := by omega
    have hne : (x == k) = false := by
      cases h : (x == k)
      · rfl
      · have := eq_of_beq h; omega
    simp [listCount, hne, ih hxs]

private theorem isSpPartition_of_fin (n : Nat) (mu : List Nat)
    (hp : IsPartition mu) (hs : listSum mu = 2 * n)
    (hodd : ∀ k : Fin (listMax mu + 1), k.val % 2 = 1 → listCount k.val mu % 2 = 0) :
    IsSpPartition n mu := by
  refine ⟨hp, hs, fun k hk => ?_⟩
  by_cases hle : k < listMax mu + 1
  · exact hodd ⟨k, hle⟩ hk
  · rw [listCount_zero_of_gt mu k (by omega)]

private def decIsStrictInc : (L : List Nat) → Decidable (IsStrictInc L)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | x :: y :: rest =>
    haveI := decIsStrictInc (y :: rest)
    inferInstanceAs (Decidable (x < y ∧ IsStrictInc (y :: rest)))

private instance (L : List Nat) : Decidable (IsStrictInc L) := decIsStrictInc L

private def decIsInterleaved : (A B : List Nat) → Decidable (IsInterleaved A B)
  | [_], [] => isTrue trivial
  | a0 :: a1 :: as, b0 :: bs =>
    haveI := decIsInterleaved (a1 :: as) bs
    inferInstanceAs (Decidable (a0 ≤ b0 ∧ b0 ≤ a1 ∧ IsInterleaved (a1 :: as) bs))
  | [], _ => isFalse (fun h => h)
  | [_], _ :: _ => isFalse (fun h => h)
  | _ :: _ :: _, [] => isFalse (fun h => h)

private instance (A B : List Nat) : Decidable (IsInterleaved A B) := decIsInterleaved A B

private instance (S : SymB) : Decidable (IsValidSymB S) :=
  inferInstanceAs (Decidable (IsStrictInc S.top ∧ IsStrictInc S.bot ∧
    S.bot.length < S.top.length ∧ (S.top.length - S.bot.length) % 2 = 1))

private instance (S : SymB) : Decidable (IsSpecialSymB S) :=
  inferInstanceAs (Decidable (IsValidSymB S ∧ S.top.length = S.bot.length + 1 ∧
    IsInterleaved S.top S.bot))

private def decIsPartition : (L : List Nat) → Decidable (IsPartition L)
  | [] => isTrue trivial
  | [x] => inferInstanceAs (Decidable (0 < x))
  | x :: y :: rest =>
    haveI := decIsPartition (y :: rest)
    inferInstanceAs (Decidable (y ≤ x ∧ 0 < x ∧ IsPartition (y :: rest)))

private instance (L : List Nat) : Decidable (IsPartition L) := decIsPartition L

private def checkSpPart (n : Nat) (mu : List Nat) : Prop :=
  IsPartition mu ∧ listSum mu = 2 * n ∧
  ∀ k : Fin (listMax mu + 1), k.val % 2 = 1 → listCount k.val mu % 2 = 0

private instance (n : Nat) (mu : List Nat) : Decidable (checkSpPart n mu) :=
  inferInstanceAs (Decidable (IsPartition mu ∧ listSum mu = 2 * n ∧
    ∀ k : Fin (listMax mu + 1), k.val % 2 = 1 → listCount k.val mu % 2 = 0))

private theorem sp1_check :
    ∀ S ∈ sp1SpecialSymbols,
      IsSpecialSymB S ∧ symRank S = 1 ∧ IsSpPartition 1 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ symDual (symDual S) = S := by
  have h : ∀ S ∈ sp1SpecialSymbols,
      IsSpecialSymB S ∧ symRank S = 1 ∧ checkSpPart 1 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ symDual (symDual S) = S := by decide
  intro S hS
  rcases h S hS with ⟨h1, h2, ⟨hp, hs, ho⟩, h4, h5⟩
  exact ⟨h1, h2, isSpPartition_of_fin 1 _ hp hs ho, h4, h5⟩

private theorem sp2_all_check :
    ∀ S ∈ sp2AllUnipSymbols,
      IsValidSymB S ∧ symRank S = 2 ∧ IsSpPartition 2 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ spUnipURank 2 S ≠ 1 := by
  have h : ∀ S ∈ sp2AllUnipSymbols,
      IsValidSymB S ∧ symRank S = 2 ∧ checkSpPart 2 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ spUnipURank 2 S ≠ 1 := by decide
  intro S hS
  rcases h S hS with ⟨h1, h2, ⟨hp, hs, ho⟩, h4, h5⟩
  exact ⟨h1, h2, isSpPartition_of_fin 2 _ hp hs ho, h4, h5⟩

private theorem sp2_spec_check :
    ∀ S ∈ sp2SpecialSymbols, IsSpecialSymB S ∧ symDual (symDual S) = S := by decide

private theorem sp3_all_check :
    ∀ S ∈ sp3AllUnipSymbols,
      IsValidSymB S ∧ symRank S = 3 ∧ IsSpPartition 3 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ spUnipURank 3 S ≠ 1 := by
  have h : ∀ S ∈ sp3AllUnipSymbols,
      IsValidSymB S ∧ symRank S = 3 ∧ checkSpPart 3 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ spUnipURank 3 S ≠ 1 := by decide
  intro S hS
  rcases h S hS with ⟨h1, h2, ⟨hp, hs, ho⟩, h4, h5⟩
  exact ⟨h1, h2, isSpPartition_of_fin 3 _ hp hs ho, h4, h5⟩

private theorem sp3_spec_check :
    ∀ S ∈ sp3SpecialSymbols, IsSpecialSymB S ∧ symDual (symDual S) = S := by decide

private theorem sp4_spec_check :
    ∀ S ∈ sp4SpecialSymbols,
      IsSpecialSymB S ∧ symRank S = 4 ∧ IsSpPartition 4 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ symDual (symDual S) = S ∧
      spUnipURank 4 S ≠ 1 := by
  have h : ∀ S ∈ sp4SpecialSymbols,
      IsSpecialSymB S ∧ symRank S = 4 ∧ checkSpPart 4 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ symDual (symDual S) = S ∧
      spUnipURank 4 S ≠ 1 := by decide
  intro S hS
  rcases h S hS with ⟨h1, h2, ⟨hp, hs, ho⟩, h4, h5, h6⟩
  exact ⟨h1, h2, isSpPartition_of_fin 4 _ hp hs ho, h4, h5, h6⟩

/-! ## Part 3: First-Principles Siegel Unipotent Subgroup U_n ⊂ Sp_{2n} & Weil Rank -/

private theorem finSum_eq_foldl_add (n : Nat) (f : Fin n → Int) (init : Int) :
    Fin.foldl n (fun acc i => acc + f i) init = init + Fin.foldl n (fun acc i => acc + f i) 0 := by
  induction n generalizing init with
  | zero => simp [Fin.foldl, Fin.foldl.loop]
  | succ k ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, Int.zero_add,
        ih (fun i => f i.succ) (init + f 0), ih (fun i => f i.succ) (f 0)]
    omega

private theorem finSum_succ (n : Nat) (f : Fin (n + 1) → Int) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f i.succ) := by
  unfold finSum
  rw [Fin.foldl_succ, Int.zero_add, finSum_eq_foldl_add]

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum_succ, finSum_succ, h 0, ih (fun i => h i.succ)]

private theorem finSum_const_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum_succ, ih]; omega

private theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum_succ, finSum_succ, finSum_succ, ih]; omega

private theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum, Fin.foldl, Fin.foldl.loop]
  | succ k ih => rw [finSum_succ, finSum_succ, ih, Int.mul_add]

private theorem finSum_ite_eq {n : Nat} (k : Fin n) (f : Fin n → Int) :
    finSum n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rw [finSum_succ]
    refine Fin.cases ?_ ?_ k
    · have h0 : finSum m (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then f i.succ else 0) =
          finSum m (fun _ => 0) :=
        finSum_congr (fun i => by simp [Fin.succ_ne_zero])
      rw [h0, finSum_const_zero]; simp
    · intro j
      have h0 : (if (0 : Fin (m + 1)) = j.succ then f 0 else 0) = 0 :=
        if_neg (Fin.succ_ne_zero j).symm
      rw [h0, Int.zero_add]
      have h1 : finSum m (fun i : Fin m => if i.succ = j.succ then f i.succ else 0) =
          finSum m (fun i : Fin m => if i = j then f i.succ else 0) :=
        finSum_congr (fun i => by
          by_cases h : i = j
          · subst h; simp
          · have hs : i.succ ≠ j.succ := fun he => h (Fin.succ_inj.mp he)
            simp [h, hs])
      rw [h1, ih j (fun i => f i.succ)]

private theorem finSum_ite_eq_right {n : Nat} (k : Fin n) (f : Fin n → Int) :
    finSum n (fun i => if k = i then f i else 0) = f k := by
  have h1 : finSum n (fun i => if k = i then f i else 0) =
      finSum n (fun i => if i = k then f i else 0) :=
    finSum_congr (fun i => by
      by_cases h : i = k
      · subst h; simp
      · have h' : k ≠ i := fun he => h he.symm
        rw [if_neg h', if_neg h])
  rw [h1]; exact finSum_ite_eq k f

private theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → Int) :
    finSum m f = finSum n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem finSum_add_split (a b : Nat) (f : Fin (a + b) → Int) :
    finSum (a + b) f =
      finSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      finSum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction a with
  | zero =>
    rw [finSum_cast (Nat.zero_add b)]
    have h0 : finSum 0 (fun i : Fin 0 => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 0 b)⟩) = 0 := rfl
    rw [h0, Int.zero_add]
    exact finSum_congr (fun j => by congr 1; apply Fin.ext; simp)
  | succ k ih =>
    have heq : k + 1 + b = (k + b) + 1 := by omega
    rw [finSum_cast heq, finSum_succ, finSum_succ, ih (fun r => f ⟨r.succ.val, by omega⟩)]
    have h1 : finSum k (fun i : Fin k => f ⟨(⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k b)⟩ : Fin (k + b)).succ.val, by omega⟩) =
        finSum k (fun i : Fin k => f ⟨i.succ.val, by omega⟩) :=
      finSum_congr (fun _ => rfl)
    have h2 : finSum b (fun j : Fin b => f ⟨(⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ : Fin (k + b)).succ.val, by omega⟩) =
        finSum b (fun j : Fin b => f ⟨k + 1 + j.val, by omega⟩) :=
      finSum_congr (fun j => by congr 1; apply Fin.ext; dsimp; omega)
    rw [h1, h2]
    have h0 : (⟨(0 : Fin ((k + b) + 1)).val, by omega⟩ : Fin (k + 1 + b)) =
        ⟨(0 : Fin (k + 1)).val, by omega⟩ := Fin.ext rfl
    rw [h0]; omega

private theorem finSum_two_mul (n : Nat) (f : Fin (2 * n) → Int) :
    finSum (2 * n) f =
      finSum n (fun i => f ⟨i.val, by omega⟩) +
      finSum n (fun j => f ⟨n + j.val, by omega⟩) := by
  have h2 : 2 * n = n + n := by omega
  rw [finSum_cast h2, finSum_add_split]

private theorem matMul_id_left {m n : Nat} (A : RectMat m n) :
    matEq (matMul (matId m) A) A := by
  intro i j; unfold matMul matId
  have h1 : finSum m (fun r => (if i = r then (1 : Int) else 0) * A r j) =
      finSum m (fun r => if i = r then A r j else 0) :=
    finSum_congr (fun r => by by_cases h : i = r <;> simp [h])
  rw [h1]; exact finSum_ite_eq_right i (fun r => A r j)

private theorem siegelUnip_eval_lo_lo {n : Nat} (B : Mat n) (i j : Fin n) :
    siegelUnip B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = if i = j then 1 else 0 := by
  unfold siegelUnip
  by_cases h : i = j
  · subst h; simp
  · have hne : (⟨i.val, by omega⟩ : Fin (2 * n)) ≠ ⟨j.val, by omega⟩ := fun he => by
      have hv : i.val = j.val := congrArg (Fin.val : Fin (2 * n) → Nat) he
      exact h (Fin.ext hv)
    have h1 : i.val < n := i.isLt
    have h2 : ¬ (n ≤ j.val) := by omega
    simp [hne, h1, h2, h]

private theorem siegelUnip_eval_lo_hi {n : Nat} (B : Mat n) (i j : Fin n) :
    siegelUnip B ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩ = B i j := by
  unfold siegelUnip
  have hne : (⟨i.val, by omega⟩ : Fin (2 * n)) ≠ ⟨n + j.val, by omega⟩ := fun he => by
    have hv : i.val = n + j.val := congrArg Fin.val he; omega
  have h1 : i.val < n := i.isLt
  have h2 : n ≤ n + j.val := by omega
  simp only [hne, ↓reduceIte, h1, ↓reduceDIte, h2]
  congr 1; apply Fin.ext; simp

private theorem siegelUnip_eval_hi_lo {n : Nat} (B : Mat n) (i j : Fin n) :
    siegelUnip B ⟨n + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
  unfold siegelUnip
  have hne : (⟨n + i.val, by omega⟩ : Fin (2 * n)) ≠ ⟨j.val, by omega⟩ := fun he => by
    have hv : n + i.val = j.val := congrArg Fin.val he; omega
  have h1 : ¬ (n + i.val < n) := by omega
  simp [hne, h1]

private theorem siegelUnip_eval_hi_hi {n : Nat} (B : Mat n) (i j : Fin n) :
    siegelUnip B ⟨n + i.val, by omega⟩ ⟨n + j.val, by omega⟩ = if i = j then 1 else 0 := by
  unfold siegelUnip
  by_cases h : i = j
  · subst h; simp
  · have hne : (⟨n + i.val, by omega⟩ : Fin (2 * n)) ≠ ⟨n + j.val, by omega⟩ := fun he => by
      have hv : n + i.val = n + j.val := congrArg Fin.val he
      exact h (Fin.ext (by omega))
    have h1 : ¬ (n + i.val < n) := by omega
    simp [hne, h1, h]

private theorem sympForm_lo_lo {n : Nat} (i j : Fin n) :
    sympForm n ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
  unfold sympForm; dsimp only
  rw [if_neg (by omega), if_neg (by omega)]

private theorem sympForm_lo_hi {n : Nat} (i j : Fin n) :
    sympForm n ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩ = if i = j then 1 else 0 := by
  unfold sympForm; dsimp only
  by_cases h : i = j
  · subst h; rw [if_pos ⟨i.isLt, by omega⟩, if_pos rfl]
  · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
    rw [if_neg (by omega), if_neg (by omega), if_neg h]

private theorem sympForm_hi_lo {n : Nat} (i j : Fin n) :
    sympForm n ⟨n + i.val, by omega⟩ ⟨j.val, by omega⟩ = if i = j then -1 else 0 := by
  unfold sympForm; dsimp only
  by_cases h : i = j
  · subst h; rw [if_neg (by omega), if_pos ⟨i.isLt, by omega⟩, if_pos rfl]
  · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
    rw [if_neg (by omega), if_neg (by omega), if_neg h]

private theorem sympForm_hi_hi {n : Nat} (i j : Fin n) :
    sympForm n ⟨n + i.val, by omega⟩ ⟨n + j.val, by omega⟩ = 0 := by
  unfold sympForm
  have h1 : ¬ (n + i.val < n ∧ n + j.val = n + i.val + n) := by omega
  have h2 : ¬ (n + j.val < n ∧ n + i.val = n + j.val + n) := by omega
  simp [h1, h2]

private theorem fin2n_cases {n : Nat} (P : Fin (2 * n) → Prop)
    (hlo : ∀ i : Fin n, P ⟨i.val, by omega⟩)
    (hhi : ∀ i : Fin n, P ⟨n + i.val, by omega⟩)
    (p : Fin (2 * n)) : P p := by
  by_cases h : p.val < n
  · exact hlo ⟨p.val, h⟩
  · have heq : (⟨n + (p.val - n), by omega⟩ : Fin (2 * n)) = p := Fin.ext (by dsimp; omega)
    rw [← heq]
    exact hhi ⟨p.val - n, by omega⟩

private theorem siegelUnip_symp_entry {n : Nat} (B : Mat n) :
    ∀ p q : Fin (2 * n),
      matMul (matTrans (siegelUnip B)) (matMul (sympForm n) (siegelUnip B)) p q =
        sympForm n p q +
        (if hp : n ≤ p.val then
          if hq : n ≤ q.val then
            B ⟨q.val - n, by omega⟩ ⟨p.val - n, by omega⟩ -
            B ⟨p.val - n, by omega⟩ ⟨q.val - n, by omega⟩
          else 0
        else 0) := by
  -- First compute M = sympForm n * siegelUnip B on the 4 blocks
  have hM_ll : ∀ i j : Fin n, matMul (sympForm n) (siegelUnip B) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
    intro i j; unfold matMul; rw [finSum_two_mul]
    have h1 : finSum n (fun r : Fin n => sympForm n ⟨i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelUnip B ⟨r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [sympForm_lo_lo, Int.zero_mul]), finSum_const_zero]
    have h2 : finSum n (fun r : Fin n => sympForm n ⟨i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelUnip B ⟨n + r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_lo, Int.mul_zero]), finSum_const_zero]
    rw [h1, h2]; rfl
  have hM_lh : ∀ i j : Fin n, matMul (sympForm n) (siegelUnip B) ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩ = if i = j then 1 else 0 := by
    intro i j; unfold matMul; rw [finSum_two_mul]
    have h1 : finSum n (fun r : Fin n => sympForm n ⟨i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelUnip B ⟨r.val, by omega⟩ ⟨n + j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [sympForm_lo_lo, Int.zero_mul]), finSum_const_zero]
    have h2 : finSum n (fun r : Fin n => sympForm n ⟨i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelUnip B ⟨n + r.val, by omega⟩ ⟨n + j.val, by omega⟩) = if i = j then 1 else 0 := by
      rw [finSum_congr (fun r => by rw [sympForm_lo_hi, siegelUnip_eval_hi_hi])]
      have h3 : finSum n (fun r : Fin n => (if i = r then (1 : Int) else 0) * (if r = j then 1 else 0)) =
          finSum n (fun r : Fin n => if i = r then (if r = j then (1 : Int) else 0) else 0) :=
        finSum_congr (fun r => by by_cases h : i = r <;> simp [h])
      rw [h3, finSum_ite_eq_right]
    rw [h1, h2, Int.zero_add]
  have hM_hl : ∀ i j : Fin n, matMul (sympForm n) (siegelUnip B) ⟨n + i.val, by omega⟩ ⟨j.val, by omega⟩ = if i = j then -1 else 0 := by
    intro i j; unfold matMul; rw [finSum_two_mul]
    have h1 : finSum n (fun r : Fin n => sympForm n ⟨n + i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelUnip B ⟨r.val, by omega⟩ ⟨j.val, by omega⟩) = if i = j then -1 else 0 := by
      rw [finSum_congr (fun r => by rw [sympForm_hi_lo, siegelUnip_eval_lo_lo])]
      have h3 : finSum n (fun r : Fin n => (if i = r then (-1 : Int) else 0) * (if r = j then 1 else 0)) =
          finSum n (fun r : Fin n => if i = r then (if r = j then (-1 : Int) else 0) else 0) :=
        finSum_congr (fun r => by by_cases h : i = r <;> by_cases hj : r = j <;> simp [h, hj])
      rw [h3, finSum_ite_eq_right]
    have h2 : finSum n (fun r : Fin n => sympForm n ⟨n + i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelUnip B ⟨n + r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [sympForm_hi_hi, Int.zero_mul]), finSum_const_zero]
    rw [h1, h2, Int.add_zero]
  have hM_hh : ∀ i j : Fin n, matMul (sympForm n) (siegelUnip B) ⟨n + i.val, by omega⟩ ⟨n + j.val, by omega⟩ = - B i j := by
    intro i j; unfold matMul; rw [finSum_two_mul]
    have h1 : finSum n (fun r : Fin n => sympForm n ⟨n + i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelUnip B ⟨r.val, by omega⟩ ⟨n + j.val, by omega⟩) = - B i j := by
      rw [finSum_congr (fun r => by rw [sympForm_hi_lo, siegelUnip_eval_lo_hi])]
      have h3 : finSum n (fun r : Fin n => (if i = r then (-1 : Int) else 0) * B r j) =
          finSum n (fun r : Fin n => if i = r then - B r j else 0) :=
        finSum_congr (fun r => by by_cases h : i = r <;> simp [h])
      rw [h3, finSum_ite_eq_right]
    have h2 : finSum n (fun r : Fin n => sympForm n ⟨n + i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelUnip B ⟨n + r.val, by omega⟩ ⟨n + j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [sympForm_hi_hi, Int.zero_mul]), finSum_const_zero]
    rw [h1, h2, Int.add_zero]
  refine fin2n_cases _ (fun i => fin2n_cases _ (fun j => ?_) (fun j => ?_))
    (fun i => fin2n_cases _ (fun j => ?_) (fun j => ?_))
  · -- (lo, lo)
    change finSum (2 * n) (fun r => siegelUnip B r ⟨i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) r ⟨j.val, by omega⟩) = _
    rw [finSum_two_mul, sympForm_lo_lo]
    have h1 : finSum n (fun r : Fin n => siegelUnip B ⟨r.val, by omega⟩ ⟨i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) ⟨r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [hM_ll, Int.mul_zero]), finSum_const_zero]
    have h2 : finSum n (fun r : Fin n => siegelUnip B ⟨n + r.val, by omega⟩ ⟨i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) ⟨n + r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_lo, Int.zero_mul]), finSum_const_zero]
    have hni : ¬ (n ≤ i.val) := by omega
    rw [h1, h2]; simp [hni]
  · -- (lo, hi)
    change finSum (2 * n) (fun r => siegelUnip B r ⟨i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) r ⟨n + j.val, by omega⟩) = _
    rw [finSum_two_mul, sympForm_lo_hi]
    have h1 : finSum n (fun r : Fin n => siegelUnip B ⟨r.val, by omega⟩ ⟨i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) ⟨r.val, by omega⟩ ⟨n + j.val, by omega⟩) = if i = j then 1 else 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_lo_lo, hM_lh])]
      have h3 : finSum n (fun r : Fin n => (if r = i then (1 : Int) else 0) * (if r = j then 1 else 0)) =
          finSum n (fun r : Fin n => if r = i then (if r = j then (1 : Int) else 0) else 0) :=
        finSum_congr (fun r => by by_cases h : r = i <;> simp [h])
      rw [h3, finSum_ite_eq]
    have h2 : finSum n (fun r : Fin n => siegelUnip B ⟨n + r.val, by omega⟩ ⟨i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) ⟨n + r.val, by omega⟩ ⟨n + j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_lo, Int.zero_mul]), finSum_const_zero]
    have hni : ¬ (n ≤ i.val) := by omega
    rw [h1, h2]; simp [hni]
  · -- (hi, lo)
    change finSum (2 * n) (fun r => siegelUnip B r ⟨n + i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) r ⟨j.val, by omega⟩) = _
    rw [finSum_two_mul, sympForm_hi_lo]
    have h1 : finSum n (fun r : Fin n => siegelUnip B ⟨r.val, by omega⟩ ⟨n + i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) ⟨r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [hM_ll, Int.mul_zero]), finSum_const_zero]
    have h2 : finSum n (fun r : Fin n => siegelUnip B ⟨n + r.val, by omega⟩ ⟨n + i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) ⟨n + r.val, by omega⟩ ⟨j.val, by omega⟩) = if i = j then -1 else 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_hi, hM_hl])]
      have h3 : finSum n (fun r : Fin n => (if r = i then (1 : Int) else 0) * (if r = j then (-1 : Int) else 0)) =
          finSum n (fun r : Fin n => if r = i then (if r = j then (-1 : Int) else 0) else 0) :=
        finSum_congr (fun r => by by_cases h : r = i <;> simp [h])
      rw [h3, finSum_ite_eq]
    have hhi : n ≤ n + i.val := by omega
    have hnj : ¬ (n ≤ j.val) := by omega
    rw [h1, h2]; simp [hhi, hnj]
  · -- (hi, hi)
    change finSum (2 * n) (fun r => siegelUnip B r ⟨n + i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) r ⟨n + j.val, by omega⟩) = _
    rw [finSum_two_mul, sympForm_hi_hi]
    have h1 : finSum n (fun r : Fin n => siegelUnip B ⟨r.val, by omega⟩ ⟨n + i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) ⟨r.val, by omega⟩ ⟨n + j.val, by omega⟩) = B j i := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_lo_hi, hM_lh])]
      have h3 : finSum n (fun r : Fin n => B r i * (if r = j then (1 : Int) else 0)) =
          finSum n (fun r : Fin n => if r = j then B r i else 0) :=
        finSum_congr (fun r => by by_cases h : r = j <;> simp [h])
      rw [h3, finSum_ite_eq]
    have h2 : finSum n (fun r : Fin n => siegelUnip B ⟨n + r.val, by omega⟩ ⟨n + i.val, by omega⟩ * matMul (sympForm n) (siegelUnip B) ⟨n + r.val, by omega⟩ ⟨n + j.val, by omega⟩) = - B i j := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_hi, hM_hh])]
      have h3 : finSum n (fun r : Fin n => (if r = i then (1 : Int) else 0) * - B r j) =
          finSum n (fun r : Fin n => if r = i then - B r j else 0) :=
        finSum_congr (fun r => by by_cases h : r = i <;> simp [h])
      rw [h3, finSum_ite_eq]
    have hhi : n ≤ n + i.val := by omega
    have hhj : n ≤ n + j.val := by omega
    rw [h1, h2]
    simp only [hhi, hhj, ↓reduceDIte, Int.zero_add]
    have hi' : (⟨n + i.val - n, by omega⟩ : Fin n) = i := Fin.ext (by simp)
    have hj' : (⟨n + j.val - n, by omega⟩ : Fin n) = j := Fin.ext (by simp)
    rw [hi', hj']; omega

private theorem siegelUnip_symp_iff (n : Nat) (B : Mat n) :
    IsSymMat B ↔
    matEq (matMul (matTrans (siegelUnip B)) (matMul (sympForm n) (siegelUnip B))) (sympForm n) := by
  constructor
  · intro hsym p q
    rw [siegelUnip_symp_entry]
    split
    · split
      · have h := hsym ⟨p.val - n, by omega⟩ ⟨q.val - n, by omega⟩
        unfold matTrans at h; omega
      · omega
    · omega
  · intro hsp i j
    have h := hsp ⟨n + i.val, by omega⟩ ⟨n + j.val, by omega⟩
    rw [siegelUnip_symp_entry] at h
    have hhi : n ≤ n + i.val := by omega
    have hhj : n ≤ n + j.val := by omega
    simp only [hhi, hhj, ↓reduceDIte] at h
    have hi' : (⟨n + i.val - n, by omega⟩ : Fin n) = i := Fin.ext (by simp)
    have hj' : (⟨n + j.val - n, by omega⟩ : Fin n) = j := Fin.ext (by simp)
    rw [hi', hj'] at h
    unfold matTrans; omega

private theorem siegelUnip_mul (n : Nat) (B1 B2 : Mat n) :
    matEq (matMul (siegelUnip B1) (siegelUnip B2)) (siegelUnip (matAdd B1 B2)) := by
  refine fin2n_cases _ (fun i => fin2n_cases _ (fun j => ?_) (fun j => ?_))
    (fun i => fin2n_cases _ (fun j => ?_) (fun j => ?_))
  · unfold matMul; rw [finSum_two_mul, siegelUnip_eval_lo_lo]
    have h1 : finSum n (fun r : Fin n => siegelUnip B1 ⟨i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelUnip B2 ⟨r.val, by omega⟩ ⟨j.val, by omega⟩) = if i = j then 1 else 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_lo_lo, siegelUnip_eval_lo_lo])]
      have h3 : finSum n (fun r : Fin n => (if i = r then (1 : Int) else 0) * (if r = j then 1 else 0)) =
          finSum n (fun r : Fin n => if i = r then (if r = j then (1 : Int) else 0) else 0) :=
        finSum_congr (fun r => by by_cases h : i = r <;> simp [h])
      rw [h3, finSum_ite_eq_right]
    have h2 : finSum n (fun r : Fin n => siegelUnip B1 ⟨i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelUnip B2 ⟨n + r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_lo, Int.mul_zero]), finSum_const_zero]
    rw [h1, h2, Int.add_zero]
  · unfold matMul; rw [finSum_two_mul, siegelUnip_eval_lo_hi]
    have h1 : finSum n (fun r : Fin n => siegelUnip B1 ⟨i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelUnip B2 ⟨r.val, by omega⟩ ⟨n + j.val, by omega⟩) = B2 i j := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_lo_lo, siegelUnip_eval_lo_hi])]
      have h3 : finSum n (fun r : Fin n => (if i = r then (1 : Int) else 0) * B2 r j) =
          finSum n (fun r : Fin n => if i = r then B2 r j else 0) :=
        finSum_congr (fun r => by by_cases h : i = r <;> simp [h])
      rw [h3, finSum_ite_eq_right]
    have h2 : finSum n (fun r : Fin n => siegelUnip B1 ⟨i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelUnip B2 ⟨n + r.val, by omega⟩ ⟨n + j.val, by omega⟩) = B1 i j := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_lo_hi, siegelUnip_eval_hi_hi])]
      have h3 : finSum n (fun r : Fin n => B1 i r * (if r = j then (1 : Int) else 0)) =
          finSum n (fun r : Fin n => if r = j then B1 i r else 0) :=
        finSum_congr (fun r => by by_cases h : r = j <;> simp [h])
      rw [h3, finSum_ite_eq]
    rw [h1, h2]; unfold matAdd; omega
  · unfold matMul; rw [finSum_two_mul, siegelUnip_eval_hi_lo]
    have h1 : finSum n (fun r : Fin n => siegelUnip B1 ⟨n + i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelUnip B2 ⟨r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_lo, Int.zero_mul]), finSum_const_zero]
    have h2 : finSum n (fun r : Fin n => siegelUnip B1 ⟨n + i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelUnip B2 ⟨n + r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_lo, Int.mul_zero]), finSum_const_zero]
    rw [h1, h2]; rfl
  · unfold matMul; rw [finSum_two_mul, siegelUnip_eval_hi_hi]
    have h1 : finSum n (fun r : Fin n => siegelUnip B1 ⟨n + i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelUnip B2 ⟨r.val, by omega⟩ ⟨n + j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_lo, Int.zero_mul]), finSum_const_zero]
    have h2 : finSum n (fun r : Fin n => siegelUnip B1 ⟨n + i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelUnip B2 ⟨n + r.val, by omega⟩ ⟨n + j.val, by omega⟩) = if i = j then 1 else 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_hi, siegelUnip_eval_hi_hi])]
      have h3 : finSum n (fun r : Fin n => (if i = r then (1 : Int) else 0) * (if r = j then 1 else 0)) =
          finSum n (fun r : Fin n => if i = r then (if r = j then (1 : Int) else 0) else 0) :=
        finSum_congr (fun r => by by_cases h : i = r <;> simp [h])
      rw [h3, finSum_ite_eq_right]
    rw [h1, h2, Int.zero_add]

private theorem siegelLevi_ll {n : Nat} (g gInv : Mat n) (i j : Fin n) :
    siegelLevi g gInv ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = g i j := by
  unfold siegelLevi; simp [i.isLt, j.isLt]

private theorem siegelLevi_lh {n : Nat} (g gInv : Mat n) (i j : Fin n) :
    siegelLevi g gInv ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩ = 0 := by
  unfold siegelLevi
  have hj : ¬ (n + j.val < n) := by omega
  simp [i.isLt, hj]

private theorem siegelLevi_hl {n : Nat} (g gInv : Mat n) (i j : Fin n) :
    siegelLevi g gInv ⟨n + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
  unfold siegelLevi
  have hi : ¬ (n + i.val < n) := by omega
  have hj : ¬ (n ≤ j.val) := by omega
  simp [hi, hj]

private theorem siegelLevi_hh {n : Nat} (g gInv : Mat n) (i j : Fin n) :
    siegelLevi g gInv ⟨n + i.val, by omega⟩ ⟨n + j.val, by omega⟩ = gInv j i := by
  unfold siegelLevi
  have hi : ¬ (n + i.val < n) := by omega
  have hj : n ≤ n + j.val := by omega
  simp only [hi, ↓reduceDIte, hj]
  congr 1 <;> apply Fin.ext <;> simp

private theorem siegelLevi_conj (n : Nat) (g gInv B : Mat n)
    (h1 : matEq (matMul g gInv) (matId n)) :
    matEq (matMul (siegelLevi g gInv) (matMul (siegelUnip B) (siegelLevi gInv g)))
      (siegelUnip (matMul g (matMul B (matTrans g)))) := by
  -- First compute R = siegelUnip B * siegelLevi gInv g on the 4 blocks
  have hR_ll : ∀ i j : Fin n, matMul (siegelUnip B) (siegelLevi gInv g) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = gInv i j := by
    intro i j; unfold matMul; rw [finSum_two_mul]
    have ha : finSum n (fun r : Fin n => siegelUnip B ⟨i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelLevi gInv g ⟨r.val, by omega⟩ ⟨j.val, by omega⟩) = gInv i j := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_lo_lo, siegelLevi_ll])]
      have h3 : finSum n (fun r : Fin n => (if i = r then (1 : Int) else 0) * gInv r j) =
          finSum n (fun r : Fin n => if i = r then gInv r j else 0) :=
        finSum_congr (fun r => by by_cases h : i = r <;> simp [h])
      rw [h3, finSum_ite_eq_right]
    have hb : finSum n (fun r : Fin n => siegelUnip B ⟨i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelLevi gInv g ⟨n + r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelLevi_hl, Int.mul_zero]), finSum_const_zero]
    rw [ha, hb, Int.add_zero]
  have hR_lh : ∀ i j : Fin n, matMul (siegelUnip B) (siegelLevi gInv g) ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩ = matMul B (matTrans g) i j := by
    intro i j; unfold matMul; rw [finSum_two_mul]
    have ha : finSum n (fun r : Fin n => siegelUnip B ⟨i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelLevi gInv g ⟨r.val, by omega⟩ ⟨n + j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelLevi_lh, Int.mul_zero]), finSum_const_zero]
    have hb : finSum n (fun r : Fin n => siegelUnip B ⟨i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelLevi gInv g ⟨n + r.val, by omega⟩ ⟨n + j.val, by omega⟩) = finSum n (fun r => B i r * matTrans g r j) := by
      exact finSum_congr (fun r => by rw [siegelUnip_eval_lo_hi, siegelLevi_hh]; rfl)
    rw [ha, hb, Int.zero_add]
  have hR_hl : ∀ i j : Fin n, matMul (siegelUnip B) (siegelLevi gInv g) ⟨n + i.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
    intro i j; unfold matMul; rw [finSum_two_mul]
    have ha : finSum n (fun r : Fin n => siegelUnip B ⟨n + i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelLevi gInv g ⟨r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_lo, Int.zero_mul]), finSum_const_zero]
    have hb : finSum n (fun r : Fin n => siegelUnip B ⟨n + i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelLevi gInv g ⟨n + r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelLevi_hl, Int.mul_zero]), finSum_const_zero]
    rw [ha, hb]; rfl
  have hR_hh : ∀ i j : Fin n, matMul (siegelUnip B) (siegelLevi gInv g) ⟨n + i.val, by omega⟩ ⟨n + j.val, by omega⟩ = g j i := by
    intro i j; unfold matMul; rw [finSum_two_mul]
    have ha : finSum n (fun r : Fin n => siegelUnip B ⟨n + i.val, by omega⟩ ⟨r.val, by omega⟩ * siegelLevi gInv g ⟨r.val, by omega⟩ ⟨n + j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_lo, Int.zero_mul]), finSum_const_zero]
    have hb : finSum n (fun r : Fin n => siegelUnip B ⟨n + i.val, by omega⟩ ⟨n + r.val, by omega⟩ * siegelLevi gInv g ⟨n + r.val, by omega⟩ ⟨n + j.val, by omega⟩) = g j i := by
      rw [finSum_congr (fun r => by rw [siegelUnip_eval_hi_hi, siegelLevi_hh])]
      have h3 : finSum n (fun r : Fin n => (if i = r then (1 : Int) else 0) * g j r) =
          finSum n (fun r : Fin n => if i = r then g j r else 0) :=
        finSum_congr (fun r => by by_cases h : i = r <;> simp [h])
      rw [h3, finSum_ite_eq_right]
    rw [ha, hb, Int.zero_add]
  refine fin2n_cases _ (fun i => fin2n_cases _ (fun j => ?_) (fun j => ?_))
    (fun i => fin2n_cases _ (fun j => ?_) (fun j => ?_))
  · change finSum (2 * n) (fun r => siegelLevi g gInv ⟨i.val, by omega⟩ r * matMul (siegelUnip B) (siegelLevi gInv g) r ⟨j.val, by omega⟩) = _
    rw [finSum_two_mul, siegelUnip_eval_lo_lo]
    have ha : finSum n (fun r : Fin n => siegelLevi g gInv ⟨i.val, by omega⟩ ⟨r.val, by omega⟩ * matMul (siegelUnip B) (siegelLevi gInv g) ⟨r.val, by omega⟩ ⟨j.val, by omega⟩) = matMul g gInv i j :=
      finSum_congr (fun r => by rw [siegelLevi_ll, hR_ll])
    have hb : finSum n (fun r : Fin n => siegelLevi g gInv ⟨i.val, by omega⟩ ⟨n + r.val, by omega⟩ * matMul (siegelUnip B) (siegelLevi gInv g) ⟨n + r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelLevi_lh, Int.zero_mul]), finSum_const_zero]
    rw [ha, hb, Int.add_zero, h1 i j]; rfl
  · change finSum (2 * n) (fun r => siegelLevi g gInv ⟨i.val, by omega⟩ r * matMul (siegelUnip B) (siegelLevi gInv g) r ⟨n + j.val, by omega⟩) = _
    rw [finSum_two_mul, siegelUnip_eval_lo_hi]
    have ha : finSum n (fun r : Fin n => siegelLevi g gInv ⟨i.val, by omega⟩ ⟨r.val, by omega⟩ * matMul (siegelUnip B) (siegelLevi gInv g) ⟨r.val, by omega⟩ ⟨n + j.val, by omega⟩) = finSum n (fun r => g i r * matMul B (matTrans g) r j) :=
      finSum_congr (fun r => by rw [siegelLevi_ll, hR_lh])
    have hb : finSum n (fun r : Fin n => siegelLevi g gInv ⟨i.val, by omega⟩ ⟨n + r.val, by omega⟩ * matMul (siegelUnip B) (siegelLevi gInv g) ⟨n + r.val, by omega⟩ ⟨n + j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelLevi_lh, Int.zero_mul]), finSum_const_zero]
    rw [ha, hb, Int.add_zero]; rfl
  · change finSum (2 * n) (fun r => siegelLevi g gInv ⟨n + i.val, by omega⟩ r * matMul (siegelUnip B) (siegelLevi gInv g) r ⟨j.val, by omega⟩) = _
    rw [finSum_two_mul, siegelUnip_eval_hi_lo]
    have ha : finSum n (fun r : Fin n => siegelLevi g gInv ⟨n + i.val, by omega⟩ ⟨r.val, by omega⟩ * matMul (siegelUnip B) (siegelLevi gInv g) ⟨r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelLevi_hl, Int.zero_mul]), finSum_const_zero]
    have hb : finSum n (fun r : Fin n => siegelLevi g gInv ⟨n + i.val, by omega⟩ ⟨n + r.val, by omega⟩ * matMul (siegelUnip B) (siegelLevi gInv g) ⟨n + r.val, by omega⟩ ⟨j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [hR_hl, Int.mul_zero]), finSum_const_zero]
    rw [ha, hb]; rfl
  · change finSum (2 * n) (fun r => siegelLevi g gInv ⟨n + i.val, by omega⟩ r * matMul (siegelUnip B) (siegelLevi gInv g) r ⟨n + j.val, by omega⟩) = _
    rw [finSum_two_mul, siegelUnip_eval_hi_hi]
    have ha : finSum n (fun r : Fin n => siegelLevi g gInv ⟨n + i.val, by omega⟩ ⟨r.val, by omega⟩ * matMul (siegelUnip B) (siegelLevi gInv g) ⟨r.val, by omega⟩ ⟨n + j.val, by omega⟩) = 0 := by
      rw [finSum_congr (fun r => by rw [siegelLevi_hl, Int.zero_mul]), finSum_const_zero]
    have hb : finSum n (fun r : Fin n => siegelLevi g gInv ⟨n + i.val, by omega⟩ ⟨n + r.val, by omega⟩ * matMul (siegelUnip B) (siegelLevi gInv g) ⟨n + r.val, by omega⟩ ⟨n + j.val, by omega⟩) = matMul g gInv j i :=
      finSum_congr (fun r => by rw [siegelLevi_hh, hR_hh, Int.mul_comm])
    rw [ha, hb, Int.zero_add, h1 j i]
    unfold matId
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun he => h he.symm
      simp [h, h']

private theorem gramMat_props (n k : Nat) (X : RectMat n k) :
    IsSymMat (gramMat X) ∧ HasRankLe (gramMat X) k ∧ HasRankLe (gramMat X) n := by
  refine ⟨?_, ⟨X, matTrans X, fun _ _ => rfl⟩, ⟨matId n, gramMat X, fun i j => (matMul_id_left (gramMat X) i j).symm⟩⟩
  intro i j
  unfold matTrans gramMat matMul
  exact finSum_congr (fun r => Int.mul_comm _ _)

private def skipIdx {k : Nat} (i0 : Fin (k + 1)) (a : Fin k) : Fin (k + 1) :=
  if a.val < i0.val then ⟨a.val, by omega⟩ else ⟨a.val + 1, by omega⟩

private theorem skipIdx_ne {k : Nat} (i0 : Fin (k + 1)) (a : Fin k) : skipIdx i0 a ≠ i0 := by
  unfold skipIdx
  by_cases h : a.val < i0.val
  · simp only [h, ↓reduceIte]; intro he; have hv := congrArg Fin.val he; dsimp at hv; omega
  · simp only [h, ↓reduceIte]; intro he; have hv := congrArg Fin.val he; dsimp at hv; omega

private theorem skipIdx_inj {k : Nat} (i0 : Fin (k + 1)) {a c : Fin k}
    (h : skipIdx i0 a = skipIdx i0 c) : a = c := by
  unfold skipIdx at h
  by_cases ha : a.val < i0.val <;> by_cases hc : c.val < i0.val
  · simp only [ha, hc, ↓reduceIte] at h; exact Fin.ext (congrArg (Fin.val : Fin (k + 1) → Nat) h)
  · simp only [ha, hc, ↓reduceIte] at h; have hv := congrArg Fin.val h; dsimp at hv; omega
  · simp only [ha, hc, ↓reduceIte] at h; have hv := congrArg Fin.val h; dsimp at hv; omega
  · simp only [ha, hc, ↓reduceIte] at h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

/-- Pure-integer Gaussian elimination proof that no `k × r` times `r × k` product can equal `d · I_k`
    when `r < k` and `d ≠ 0`. -/
private theorem no_low_rank_scaled_id :
    ∀ (r k : Nat), r < k → ∀ (d : Int), d ≠ 0 →
      ∀ (U : RectMat k r) (V : RectMat r k),
        ¬ matEq (matMul U V) (fun i j => if i = j then d else 0) := by
  intro r
  induction r with
  | zero =>
    intro k hk d hd U V heq
    have h0 := heq ⟨0, hk⟩ ⟨0, hk⟩
    have hmul : matMul U V ⟨0, hk⟩ ⟨0, hk⟩ = 0 := rfl
    simp [hmul] at h0
    exact hd h0.symm
  | succ r ih =>
    intro k hk d hd U V heq
    cases k with
    | zero => omega
    | succ k' =>
      have hrk' : r < k' := by omega
      -- Find a row `i0` with `U i0 0 ≠ 0`, or else column 0 of `U` is identically zero.
      by_cases hall0 : ∀ i : Fin (k' + 1), U i 0 = 0
      · -- Drop column 0 of U and row 0 of V, then restrict to top-left `k' × k'`
        let U' : RectMat k' r := fun a b => U a.castSucc b.succ
        let V' : RectMat r k' := fun b c => V b.succ c.castSucc
        apply ih k' hrk' d hd U' V'
        intro a c
        have h := heq a.castSucc c.castSucc
        unfold matMul at h ⊢
        rw [finSum_succ, hall0 a.castSucc, Int.zero_mul, Int.zero_add] at h
        have hif : (if a.castSucc = c.castSucc then d else 0) = (if a = c then d else 0) := by
          by_cases hac : a = c
          · subst hac; simp
          · have hne : a.castSucc ≠ c.castSucc := fun he => hac (Fin.castSucc_inj.mp he)
            simp [hac, hne]
        dsimp only at h ⊢
        rw [hif] at h
        exact h
      · -- There exists a pivot row `i0` with `c0 := U i0 0 ≠ 0`
        have hex : ∃ i0 : Fin (k' + 1), U i0 0 ≠ 0 := Classical.byContradiction (fun hnone =>
          hall0 (fun i => Classical.byContradiction (fun hne => hnone ⟨i, hne⟩)))
        rcases hex with ⟨i0, hi0⟩
        -- Map `Fin k'` injectively into `Fin (k' + 1) \ {i0}` via `i0.succAbove`
        let c0 : Int := U i0 0
        let U' : RectMat k' r := fun a b =>
          c0 * U (skipIdx i0 a) b.succ - U (skipIdx i0 a) 0 * U i0 b.succ
        let V' : RectMat r k' := fun b c => V b.succ (skipIdx i0 c)
        have hcd : c0 * d ≠ 0 := Int.mul_ne_zero hi0 hd
        apply ih k' hrk' (c0 * d) hcd U' V'
        intro a c
        have ha_ne : skipIdx i0 a ≠ i0 := skipIdx_ne i0 a
        have hc_ne : i0 ≠ skipIdx i0 c := (skipIdx_ne i0 c).symm
        have h1 := heq (skipIdx i0 a) (skipIdx i0 c)
        have h2 := heq i0 (skipIdx i0 c)
        simp only [hc_ne, ↓reduceIte] at h2
        unfold matMul at h1 h2 ⊢
        rw [finSum_succ] at h1 h2
        have hmul_eq : finSum r (fun b => U' a b * V' b c) =
            c0 * finSum r (fun b => U (skipIdx i0 a) b.succ * V b.succ (skipIdx i0 c)) -
            U (skipIdx i0 a) 0 * finSum r (fun b => U i0 b.succ * V b.succ (skipIdx i0 c)) := by
          rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_sub]
          refine finSum_congr (fun b => ?_)
          dsimp only [U', V']
          rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
        rw [hmul_eq]
        have hcomb : c0 * (U (skipIdx i0 a) 0 * V 0 (skipIdx i0 c) +
              finSum r (fun b => U (skipIdx i0 a) b.succ * V b.succ (skipIdx i0 c))) -
            U (skipIdx i0 a) 0 * (c0 * V 0 (skipIdx i0 c) +
              finSum r (fun b => U i0 b.succ * V b.succ (skipIdx i0 c))) =
            c0 * finSum r (fun b => U (skipIdx i0 a) b.succ * V b.succ (skipIdx i0 c)) -
            U (skipIdx i0 a) 0 * finSum r (fun b => U i0 b.succ * V b.succ (skipIdx i0 c)) := by
          rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc c0, Int.mul_comm c0 (U (skipIdx i0 a) 0),
              Int.mul_assoc (U (skipIdx i0 a) 0)]
          omega
        rw [← hcomb, h1, h2, Int.mul_zero, Int.sub_zero]
        by_cases hac : a = c
        · subst hac; simp
        · have hne : skipIdx i0 a ≠ skipIdx i0 c := fun he => hac (skipIdx_inj i0 he)
          simp [hac, hne]

private theorem stdRankWitness_rank_tight (n k r : Nat) (hkn : k ≤ n) (hrk : r < k) :
    ¬ HasRankLe (gramMat (stdRankWitness n k)) r := by
  rintro ⟨U, V, heq⟩
  let U' : RectMat k r := fun i b => U ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩ b
  let V' : RectMat r k := fun b j => V b ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩
  apply no_low_rank_scaled_id r k hrk 1 (by omega) U' V'
  intro i j
  have h := heq ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩
  have hgram : gramMat (stdRankWitness n k) ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ = if i = j then 1 else 0 := by
    unfold gramMat matMul matTrans stdRankWitness
    have h1 : finSum k (fun s : Fin k => (if i.val = s.val then (1 : Int) else 0) *
        (if j.val = s.val then 1 else 0)) =
        finSum k (fun s : Fin k => if s = i then (if s = j then (1 : Int) else 0) else 0) :=
      finSum_congr (fun s => by
        by_cases hi : s = i
        · subst hi
          by_cases hj : s = j
          · subst hj; simp
          · have hne : j.val ≠ s.val := fun he => hj (Fin.ext he.symm)
            simp [hj, hne]
        · have hne : i.val ≠ s.val := fun he => hi (Fin.ext he.symm)
          simp [hi, hne])
    rw [h1, finSum_ite_eq]
  exact h.symm.trans hgram

/-! ## Part 4: Lusztig Jordan Decomposition Reduction for GL_n(F_q) and Sp_{2n}(F_q) -/

private theorem aGLAux_succ (idx : Nat) (lam : List Nat) :
    aGLAux (idx + 1) lam = listSum lam + aGLAux idx lam := by
  induction lam generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    unfold aGLAux listSum
    rw [ih (idx + 1), Nat.add_mul, Nat.one_mul]
    omega

private theorem countP_le_sum (t : List Nat) (h : Nat) (hle : listMax t ≤ h) :
    listSum (partConjAux t h) = listSum t := by
  induction t with
  | nil =>
    have hz : ∀ m, listSum (partConjAux [] m) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ j ihj =>
        simp only [partConjAux, listSum_append, listSum, List.countP_nil, ihj]
    exact hz h
  | cons x xs ih =>
    unfold listMax at hle
    have hx : x ≤ h := by omega
    have hxs : listMax xs ≤ h := by omega
    have hstep : ∀ m, listSum (partConjAux (x :: xs) m) =
        min x m + listSum (partConjAux xs m) := by
      intro m
      induction m with
      | zero => simp [partConjAux, listSum]
      | succ j ihm =>
        simp only [partConjAux, listSum_append, listSum, List.countP_cons, ihm]
        by_cases hjx : j + 1 ≤ x
        · simp only [decide_eq_true hjx, ↓reduceIte]
          omega
        · simp only [decide_eq_false hjx, Bool.false_eq_true, ↓reduceIte]
          omega
    rw [hstep h, ih hxs]
    have hm : min x h = x := by omega
    rw [hm]; rfl

private theorem listMax_le_of_isPartition {h : Nat} {t : List Nat} (hp : IsPartition (h :: t)) :
    listMax t ≤ h := by
  induction t generalizing h with
  | nil => exact Nat.zero_le h
  | cons y ys ih =>
    unfold listMax
    have h1 : y ≤ h := hp.1
    have h2 : listMax ys ≤ y := ih hp.2.2
    omega

private theorem dimBGL_aux_step (h : Nat) (t : List Nat) (m : Nat) :
    listSum ((partConjAux (h :: t) m).map (fun c => c * (c - 1) / 2)) =
      listSum ((partConjAux t m).map (fun c => c * (c - 1) / 2)) +
      listSum (partConjAux t (min h m)) := by
  induction m with
  | zero => simp [partConjAux, listSum]
  | succ j ih =>
    simp only [partConjAux, List.map_append, listSum_append, List.map, listSum, List.countP_cons, ih]
    by_cases hj : j + 1 ≤ h
    · have hmin : min h (j + 1) = j + 1 := by omega
      have hmin' : min h j = j := by omega
      rw [hmin, hmin']
      simp only [partConjAux, listSum_append, listSum, decide_eq_true hj, ↓reduceIte]
      let c := t.countP (fun x => decide (j + 1 ≤ x))
      have htri : (c + 1) * (c + 1 - 1) / 2 = c * (c - 1) / 2 + c := by
        cases c with
        | zero => rfl
        | succ k =>
          simp only [Nat.add_sub_cancel]
          have h2 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          rw [h2]; omega
      change listSum (List.map (fun c => c * (c - 1) / 2) (partConjAux t j)) +
          listSum (partConjAux t j) + ((c + 1) * (c + 1 - 1) / 2 + 0) =
        listSum (List.map (fun c => c * (c - 1) / 2) (partConjAux t j)) +
          (c * (c - 1) / 2 + 0) + (listSum (partConjAux t j) + (c + 0))
      rw [htri]; omega
    · have hmin : min h (j + 1) = min h j := by omega
      rw [hmin]
      simp only [decide_eq_false hj, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega

private theorem countP_zero_of_max_lt (t : List Nat) (j : Nat) (hle : listMax t ≤ j) :
    t.countP (fun x => decide (j + 1 ≤ x)) = 0 := by
  induction t with
  | nil => rfl
  | cons z zs ih =>
    unfold listMax at hle
    have hz : ¬ (j + 1 ≤ z) := by omega
    rw [List.countP_cons, decide_eq_false hz, ih (by omega)]
    rfl

private theorem dimBGL_eq_aGL (lam : List Nat) (hp : IsPartition lam) :
    dimBGL lam = aGL lam := by
  induction lam with
  | nil => rfl
  | cons h t ih =>
    have ht_part : IsPartition t := by
      cases t with
      | nil => trivial
      | cons _ _ => exact hp.2.2
    have hmax_le : listMax t ≤ h := listMax_le_of_isPartition hp
    have hmax_eq : listMax (h :: t) = h := by
      unfold listMax; omega
    unfold dimBGL partConj
    rw [hmax_eq, dimBGL_aux_step h t h]
    have hmin_hh : min h h = h := Nat.min_self h
    rw [hmin_hh, countP_le_sum t h hmax_le]
    have htail_eq : listSum ((partConjAux t h).map (fun c => c * (c - 1) / 2)) = dimBGL t := by
      unfold dimBGL partConj
      have hpad : ∀ k, listMax t ≤ k →
          listSum ((partConjAux t k).map (fun c => c * (c - 1) / 2)) =
          listSum ((partConjAux t (listMax t)).map (fun c => c * (c - 1) / 2)) := by
        intro k hk
        induction k with
        | zero =>
          have h0 : listMax t = 0 := by omega
          rw [h0]
        | succ j ihj =>
          by_cases heq : listMax t = j + 1
          · rw [heq]
          · have hle : listMax t ≤ j := by omega
            simp only [partConjAux, List.map_append, listSum_append, List.map, listSum, ihj hle,
                       countP_zero_of_max_lt t j hle]
            omega
      exact hpad h hmax_le
    rw [htail_eq, ih ht_part]
    change aGL t + listSum t = 0 * h + aGLAux 1 t
    rw [Nat.zero_mul, Nat.zero_add, aGLAux_succ]
    unfold aGL; omega

private theorem aGLAux_partAdd (idx : Nat) (l1 l2 : List Nat) :
    aGLAux idx (partAdd l1 l2) = aGLAux idx l1 + aGLAux idx l2 := by
  induction l1 generalizing idx l2 with
  | nil => simp [partAdd, aGLAux]
  | cons x xs ih =>
    cases l2 with
    | nil => simp [partAdd, aGLAux]
    | cons y ys =>
      simp only [partAdd, aGLAux, ih (idx + 1) ys, Nat.mul_add]
      omega

private theorem aGL_partAdd (l1 l2 : List Nat) :
    aGL (partAdd l1 l2) = aGL l1 + aGL l2 :=
  aGLAux_partAdd 0 l1 l2

private theorem aGLAux_partScale (idx d : Nat) (lam : List Nat) :
    aGLAux idx (partScale d lam) = d * aGLAux idx lam := by
  induction lam generalizing idx with
  | nil => simp [partScale, aGLAux]
  | cons x xs ih =>
    change idx * (d * x) + aGLAux (idx + 1) (partScale d xs) = d * (idx * x + aGLAux (idx + 1) xs)
    rw [ih (idx + 1), Nat.mul_add]
    have hcomm : idx * (d * x) = d * (idx * x) := by
      rw [← Nat.mul_assoc, Nat.mul_comm idx d, Nat.mul_assoc]
    rw [hcomm]

private theorem listSum_partAdd (l1 l2 : List Nat) :
    listSum (partAdd l1 l2) = listSum l1 + listSum l2 := by
  induction l1 generalizing l2 with
  | nil => simp [partAdd, listSum]
  | cons x xs ih =>
    cases l2 with
    | nil => simp [partAdd, listSum]
    | cons y ys => simp [partAdd, listSum, ih ys]; omega

private theorem glUnipSupport_rank_and_a (P : GLParam) :
    listSum (glUnipSupport P) = paramRank P ∧
    aGL (glUnipSupport P) = paramUnipA P := by
  induction P with
  | nil => exact ⟨rfl, rfl⟩
  | cons hd rest ih =>
    rcases hd with ⟨d, lam⟩
    simp only [glUnipSupport, paramRank, paramUnipA, listSum_partAdd, aGL_partAdd, ih]
    constructor
    · rw [partScale, listSum_map_mul]
    · rw [aGL, aGLAux_partScale]; rfl

private theorem headD_le_listSum (lam : List Nat) :
    lam.headD 0 ≤ listSum lam := by
  cases lam with
  | nil => simp [listSum]
  | cons x xs => simp [listSum]

private theorem glLevel_reduction (lam : List Nat) (rest : GLParam) :
    glLevel ((1, lam) :: rest) ≤ glBlockTrueLevel lam rest ∧
    (maxDeg1Head rest ≤ lam.headD 0 →
      glLevel ((1, lam) :: rest) = glBlockTrueLevel lam rest) := by
  have hle : lam.headD 0 ≤ listSum lam := headD_le_listSum lam
  have h1 : glLevel ((1, lam) :: rest) =
      (listSum lam + paramRank rest) - max (lam.headD 0) (maxDeg1Head rest) := by
    simp [glLevel, paramRank, maxDeg1Head]
  have h2 : glBlockTrueLevel lam rest =
      ((listSum lam + paramRank rest) - listSum lam) + (listSum lam - lam.headD 0) := by
    simp [glBlockTrueLevel, paramRank, unipTrueLevel]
  rw [h1, h2]
  constructor
  · omega
  · intro hmax
    have hm : max (lam.headD 0) (maxDeg1Head rest) = lam.headD 0 := by omega
    rw [hm]; omega

private theorem odd_pow_odd (q n : Nat) (hq : q % 2 = 1) : (q ^ n) % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hq]

private theorem sp_weil_deg_id (n q : Nat) (hq1 : 1 ≤ q) (hq : q % 2 = 1) :
    2 * (q ^ n - 1) * ((q ^ n + 1) / 2) = q ^ (2 * n) - 1 ∧
    2 * (q ^ n + 1) * ((q ^ n - 1) / 2) = q ^ (2 * n) - 1 := by
  have hodd : (q ^ n) % 2 = 1 := odd_pow_odd q n hq
  have hpos : 1 ≤ q ^ n := Nat.one_le_pow n q hq1
  let m := (q ^ n - 1) / 2
  have hqn : q ^ n = 2 * m + 1 := by omega
  have hsq : q ^ (2 * n) = q ^ n * q ^ n := by
    rw [Nat.mul_comm 2 n, Nat.pow_mul, Nat.pow_two]
  have h1 : (q ^ n + 1) / 2 = m + 1 := by omega
  have h2 : (q ^ n - 1) / 2 = m := rfl
  rw [hsq, h1, h2, hqn]
  have h2m : 2 * m * (2 * m) = 4 * m * m := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 * m) 2, ← Nat.mul_assoc]
  have hcalc : (2 * m + 1) * (2 * m + 1) = 4 * m * m + 4 * m + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h2m]; omega
  have hl1 : 2 * (2 * m + 1 - 1) * (m + 1) = 4 * m * m + 4 * m := by
    have ha : 2 * (2 * m + 1 - 1) = 4 * m := by omega
    rw [ha, Nat.mul_add]; omega
  have hl2 : 2 * (2 * m + 1 + 1) * m = 4 * m * m + 4 * m := by
    have ha : 2 * (2 * m + 1 + 1) = 4 * m + 4 := by omega
    rw [ha, Nat.add_mul]
  rw [hcalc, hl1, hl2]
  omega

end OMA.S_mo_348267

theorem OMA.solution : type_of% @OMA.S_mo_348267.main :=
  ⟨OMA.S_mo_348267.symShift_spec,
   OMA.S_mo_348267.symA_sameFamily,
   OMA.S_mo_348267.specializeSym_spec,
   OMA.S_mo_348267.symToSpUnipSupport_sameFamily,
   OMA.S_mo_348267.sp1_check,
   OMA.S_mo_348267.sp2_all_check,
   OMA.S_mo_348267.sp2_spec_check,
   OMA.S_mo_348267.sp3_all_check,
   OMA.S_mo_348267.sp3_spec_check,
   OMA.S_mo_348267.sp4_spec_check,
   OMA.S_mo_348267.siegelUnip_symp_iff,
   OMA.S_mo_348267.siegelUnip_mul,
   OMA.S_mo_348267.siegelLevi_conj,
   OMA.S_mo_348267.gramMat_props,
   OMA.S_mo_348267.stdRankWitness_rank_tight,
   OMA.S_mo_348267.dimBGL_eq_aGL,
   OMA.S_mo_348267.aGL_partAdd,
   OMA.S_mo_348267.glUnipSupport_rank_and_a,
   OMA.S_mo_348267.glLevel_reduction,
   OMA.S_mo_348267.sp_weil_deg_id⟩
