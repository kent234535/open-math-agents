import OMAStatements.S_mo_313951

namespace OMA.P_mo_313951

open OMA.S_mo_313951

section Helpers

private theorem finSumInt_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    finSumInt m f = finSumInt m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold finSumInt
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSumInt_zero {m : Nat} {f : Fin m → Int} (h : ∀ i, f i = 0) :
    finSumInt m f = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold finSumInt
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]
    omega

private theorem finSumInt_add {m : Nat} (f g : Fin m → Int) :
    finSumInt m (fun i => f i + g i) = finSumInt m f + finSumInt m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold finSumInt
    dsimp only
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSumInt_mul_right {m : Nat} (f : Fin m → Int) (c : Int) :
    finSumInt m (fun i => f i * c) = finSumInt m f * c := by
  induction m with
  | zero => simp [finSumInt]
  | succ k ih =>
    unfold finSumInt
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private theorem listSumInt_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x, x ∈ L → f x = g x) : listSumInt L f = listSumInt L g := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    unfold listSumInt
    rw [h a (List.Mem.head xs), ih (fun x hx => h x (List.Mem.tail a hx))]

private theorem listSumInt_zero {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x, x ∈ L → f x = 0) : listSumInt L f = 0 := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    unfold listSumInt
    rw [h a (List.Mem.head xs), ih (fun x hx => h x (List.Mem.tail a hx))]
    omega

private theorem listSumInt_add {α : Type} (L : List α) (f g : α → Int) :
    listSumInt L (fun x => f x + g x) = listSumInt L f + listSumInt L g := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    unfold listSumInt
    dsimp only
    rw [ih]
    omega

private theorem listSumInt_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    c * listSumInt L f = listSumInt L (fun x => c * f x) := by
  induction L with
  | nil => simp [listSumInt]
  | cons a xs ih =>
    unfold listSumInt
    rw [Int.mul_add, ih]

private theorem listSumInt_mul_right {α : Type} (L : List α) (f : α → Int) (c : Int) :
    listSumInt L f * c = listSumInt L (fun x => f x * c) := by
  induction L with
  | nil => simp [listSumInt]
  | cons a xs ih =>
    unfold listSumInt
    rw [Int.add_mul, ih]

private theorem listSumInt_swap {α β : Type} (L1 : List α) (L2 : List β) (F : α → β → Int) :
    listSumInt L1 (fun x => listSumInt L2 (fun y => F x y)) =
      listSumInt L2 (fun y => listSumInt L1 (fun x => F x y)) := by
  induction L1 with
  | nil =>
    symm
    exact listSumInt_zero (fun _ _ => rfl)
  | cons a xs ih =>
    change listSumInt L2 (fun y => F a y) + listSumInt xs (fun x => listSumInt L2 (fun y => F x y)) =
      listSumInt L2 (fun y => F a y + listSumInt xs (fun x => F x y))
    rw [ih, ← listSumInt_add]

private theorem listSumInt_finSumInt {α : Type} (L : List α) (m : Nat) (F : α → Fin m → Int) :
    listSumInt L (fun x => finSumInt m (fun i => F x i)) =
      finSumInt m (fun i => listSumInt L (fun x => F x i)) := by
  induction m with
  | zero => exact listSumInt_zero (fun _ _ => rfl)
  | succ k ih =>
    unfold finSumInt
    rw [listSumInt_add, ih (fun x i => F x i.castSucc)]

private theorem finAll_eq_true {m : Nat} {p : Fin m → Bool} :
    finAll m p = true ↔ ∀ i : Fin m, p i = true := by
  induction m with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    unfold finAll
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i.val = k
      · have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
        rw [hieq]; exact h2
      · have hilt : i.val < k := by have := i.isLt; omega
        have hcast : (⟨i.val, hilt⟩ : Fin k).castSucc = i := Fin.ext rfl
        rw [← hcast]; exact h1 ⟨i.val, hilt⟩
    · intro h
      exact ⟨fun i => h i.castSucc, h ⟨k, Nat.lt_succ_self k⟩⟩

private theorem permEqB_eq_true {N : Nat} {u v : Fin N → Fin N} :
    permEqB N u v = true ↔ u = v := by
  unfold permEqB
  rw [finAll_eq_true]
  constructor
  · intro h
    funext x
    exact of_decide_eq_true (h x)
  · intro h x
    rw [h]
    exact decide_eq_true rfl

private theorem permEqB_refl {N : Nat} (u : Fin N → Fin N) : permEqB N u u = true :=
  permEqB_eq_true.mpr rfl

private theorem memPerm_iff_mem {N : Nat} {u : Fin N → Fin N} {L : List (Fin N → Fin N)} :
    memPerm N u L ↔ u ∈ L := by
  induction L with
  | nil =>
    constructor
    · intro h; exact False.elim h
    · intro h; cases h
  | cons a xs ih =>
    unfold memPerm
    rw [permEqB_eq_true, ih]
    constructor
    · rintro (rfl | h)
      · exact List.Mem.head xs
      · exact List.Mem.tail a h
    · intro h
      cases h with
      | head => exact Or.inl rfl
      | tail _ h' => exact Or.inr h'

private theorem listSumInt_delta_right {N : Nat} {L : List (Fin N → Fin N)}
    (hnd : noDupPerm N L) {v : Fin N → Fin N} (hv : memPerm N v L)
    (f : (Fin N → Fin N) → Int) :
    listSumInt L (fun u => f u * (if permEqB N v u then 1 else 0)) = f v := by
  induction L with
  | nil => exact False.elim hv
  | cons a xs ih =>
    unfold listSumInt
    dsimp only
    rcases hnd with ⟨hnot, hnd'⟩
    rcases hv with heq | hmem
    · have hva : v = a := permEqB_eq_true.mp heq
      subst hva
      rw [permEqB_refl, if_pos rfl, Int.mul_one]
      have hrest : listSumInt xs (fun u => f u * (if permEqB N v u then 1 else 0)) = 0 := by
        apply listSumInt_zero
        intro u hu
        have hne : permEqB N v u = false := by
          cases hb : permEqB N v u
          · rfl
          · exfalso
            apply hnot
            rw [memPerm_iff_mem, permEqB_eq_true.mp hb]
            exact hu
        simp [hne]
      rw [hrest]; omega
    · have hne : permEqB N v a = false := by
        cases hb : permEqB N v a
        · rfl
        · exfalso
          apply hnot
          rw [← permEqB_eq_true.mp hb]
          exact hmem
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
      exact ih hnd' hmem

private theorem listSumInt_delta_left {N : Nat} {L : List (Fin N → Fin N)}
    (hnd : noDupPerm N L) {v : Fin N → Fin N} (hv : memPerm N v L)
    (f : (Fin N → Fin N) → Int) :
    listSumInt L (fun u => (if permEqB N v u then 1 else 0) * f u) = f v := by
  have h := listSumInt_delta_right hnd hv f
  rw [← h]
  apply listSumInt_congr
  intro u _
  exact Int.mul_comm _ _

private theorem compSwap_invol {N : Nat} (u : Fin N → Fin N) (a b : Fin N) :
    compSwap (compSwap u a b) a b = u := by
  funext x
  unfold compSwap
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : b = x
    · subst hab; simp
    · simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

end Helpers

section Part1RootSpace

private theorem part1_add (N : Nat) (a b c k : Fin N) :
    rootVec N a b k + rootVec N b c k = rootVec N a c k := by
  unfold rootVec
  omega

private theorem part1_telescope (N : Nat) (a b k : Fin N) :
    ∀ (t : Nat) (ht : t ≤ N - 1),
      finSumInt t (fun r =>
        if a.val ≤ r.val ∧ r.val < b.val then
          rootVec N ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ k
        else 0) =
      if a.val < min t b.val then
        (if k.val = a.val then (1 : Int) else 0) - (if k.val = min t b.val then (1 : Int) else 0)
      else 0
  | 0, _ => by
    unfold finSumInt
    simp
  | t + 1, ht => by
    unfold finSumInt
    dsimp only
    simp only [Fin.val_castSucc]
    rw [part1_telescope N a b k t (Nat.le_of_succ_le ht)]
    unfold rootVec
    have hkeq1 : (k = ⟨t, by omega⟩) ↔ (k.val = t) := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    have hkeq2 : (k = ⟨t + 1, by omega⟩) ↔ (k.val = t + 1) := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    by_cases h1 : a.val ≤ t ∧ t < b.val
    · rw [if_pos h1]
      have hm1 : min (t + 1) b.val = t + 1 := by omega
      have hm0 : min t b.val = t := by omega
      have hat1 : a.val < t + 1 := by omega
      rw [hm1, hm0]
      by_cases hta : a.val < t
      · rw [if_pos hta, if_pos hat1]
        simp only [hkeq1, hkeq2]
        by_cases hkt : k.val = t <;> by_cases hkt1 : k.val = t + 1 <;>
          simp only [hkt, hkt1, ↓reduceIte] <;> omega
      · have heq : t = a.val := by omega
        rw [if_neg hta, if_pos hat1]
        simp only [hkeq1, hkeq2]
        rw [← heq]
        by_cases hkt : k.val = t <;> by_cases hkt1 : k.val = t + 1 <;>
          simp only [hkt, hkt1, ↓reduceIte] <;> omega
    · rw [if_neg h1]
      by_cases htb : t < b.val
      · have hta : t < a.val := by omega
        have hn1 : ¬ a.val < min (t + 1) b.val := by omega
        have hn0 : ¬ a.val < min t b.val := by omega
        simp [hn1, hn0]
      · have hm1 : min (t + 1) b.val = b.val := by omega
        have hm0 : min t b.val = b.val := by omega
        rw [hm1, hm0]
        omega

private theorem part1_basis (N : Nat) (a b k : Fin N) (hab : a.val < b.val) :
    rootVec N a b k =
      finSumInt (N - 1) (fun r =>
        if a.val ≤ r.val ∧ r.val < b.val then
          rootVec N ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ k
        else 0) := by
  rw [part1_telescope N a b k (N - 1) (Nat.le_refl _)]
  have hm : min (N - 1) b.val = b.val := by have := b.isLt; omega
  rw [hm, if_pos hab]
  unfold rootVec
  have hka : (k = a) ↔ (k.val = a.val) := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have hkb : (k = b) ↔ (k.val = b.val) := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  by_cases h1 : k.val = a.val <;> by_cases h2 : k.val = b.val <;> simp [hka, hkb, h1, h2]

end Part1RootSpace

section Part2Monk

private theorem monkApply_zero (N : Nat) (r : Fin (N - 1)) (w : Fin N → Fin N) :
    monkApply N r (fun _ => 0) w = 0 := by
  unfold monkApply
  apply finSumInt_zero
  intro a
  apply finSumInt_zero
  intro b
  split <;> rfl

private theorem monkApply_add (N : Nat) (r : Fin (N - 1))
    (f g : (Fin N → Fin N) → Int) (w : Fin N → Fin N) :
    monkApply N r (fun x => f x + g x) w = monkApply N r f w + monkApply N r g w := by
  unfold monkApply
  rw [← finSumInt_add]
  apply finSumInt_congr
  intro a
  rw [← finSumInt_add]
  apply finSumInt_congr
  intro b
  dsimp only
  split <;> omega

private theorem monkIter_zero (N : Nat) :
    ∀ (m : Nat) (r : Fin m → Fin (N - 1)) (w : Fin N → Fin N),
      monkIter N m r (fun _ => 0) w = 0
  | 0, _, _ => rfl
  | m + 1, r, w => by
    unfold monkIter
    have h0 : monkApply N (r ⟨0, Nat.zero_lt_succ m⟩) (fun _ => 0) = fun _ => 0 := by
      funext x; exact monkApply_zero N _ x
    rw [h0]
    exact monkIter_zero N m (fun i => r i.succ) w

private theorem monkIter_add (N : Nat) :
    ∀ (m : Nat) (r : Fin m → Fin (N - 1)) (f g : (Fin N → Fin N) → Int) (w : Fin N → Fin N),
      monkIter N m r (fun x => f x + g x) w = monkIter N m r f w + monkIter N m r g w
  | 0, _, _, _, _ => rfl
  | m + 1, r, f, g, w => by
    unfold monkIter
    have hadd : monkApply N (r ⟨0, Nat.zero_lt_succ m⟩) (fun x => f x + g x) =
        fun x => monkApply N (r ⟨0, Nat.zero_lt_succ m⟩) f x +
                 monkApply N (r ⟨0, Nat.zero_lt_succ m⟩) g x := by
      funext x; exact monkApply_add N _ f g x
    rw [hadd]
    exact monkIter_add N m (fun i => r i.succ) _ _ w

private theorem monkIter_finSumInt (N : Nat) (m : Nat) (r : Fin m → Fin (N - 1)) :
    ∀ (k : Nat) (F : Fin k → (Fin N → Fin N) → Int) (w : Fin N → Fin N),
      monkIter N m r (fun x => finSumInt k (fun j => F j x)) w =
        finSumInt k (fun j => monkIter N m r (F j) w)
  | 0, _, w => monkIter_zero N m r w
  | k + 1, F, w => by
    unfold finSumInt
    rw [monkIter_add N m r (fun x => finSumInt k (fun j => F j.castSucc x))
        (fun x => F ⟨k, Nat.lt_succ_self k⟩ x) w]
    rw [monkIter_finSumInt N m r k (fun j => F j.castSucc) w]

private theorem monkApply_delta (N : Nat) (r : Fin (N - 1)) (u w : Fin N → Fin N) :
    monkApply N r (deltaPerm N u) w =
      finSumInt N (fun a =>
        finSumInt N (fun b =>
          if a.val < b.val ∧ a.val ≤ r.val ∧ r.val < b.val ∧
             invCount N (compSwap u a b) = invCount N u + 1 then
            deltaPerm N (compSwap u a b) w
          else 0)) := by
  unfold monkApply
  apply finSumInt_congr
  intro a
  apply finSumInt_congr
  intro b
  by_cases h1 : a.val < b.val ∧ a.val ≤ r.val ∧ r.val < b.val
  · cases hpeq : permEqB N (compSwap u a b) w
    · have hne : compSwap u a b ≠ w := fun heq => by
        rw [permEqB_eq_true.mpr heq] at hpeq
        exact Bool.noConfusion hpeq
      have hne2 : permEqB N u (compSwap w a b) = false := by
        cases hb : permEqB N u (compSwap w a b)
        · rfl
        · exfalso
          apply hne
          have h := permEqB_eq_true.mp hb
          rw [h, compSwap_invol]
      unfold deltaPerm
      simp [hpeq, hne2]
    · have heq : compSwap u a b = w := permEqB_eq_true.mp hpeq
      have heq' : u = compSwap w a b := by
        rw [← heq, compSwap_invol]
      have hlen : (invCount N (compSwap w a b) + 1 = invCount N w) ↔
          (invCount N (compSwap u a b) = invCount N u + 1) := by
        rw [← heq', ← heq]
        exact ⟨Eq.symm, Eq.symm⟩
      by_cases hl : invCount N (compSwap u a b) = invCount N u + 1
      · have hl' : invCount N (compSwap w a b) + 1 = invCount N w := hlen.mpr hl
        rw [if_pos ⟨h1.1, h1.2.1, h1.2.2, hl'⟩, if_pos ⟨h1.1, h1.2.1, h1.2.2, hl⟩]
        unfold deltaPerm
        rw [permEqB_eq_true.mpr heq', permEqB_eq_true.mpr heq]
      · have hl' : ¬ (invCount N (compSwap w a b) + 1 = invCount N w) := fun h => hl (hlen.mp h)
        rw [if_neg (fun h => hl' h.2.2.2), if_neg (fun h => hl h.2.2.2)]
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩), if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩)]

private theorem part2_monk_iter (N : Nat) :
    ∀ (m : Nat) (u w : Fin N → Fin N) (r : Fin m → Fin (N - 1)),
      monkIter N m r (deltaPerm N u) w = T_skew N u w m r
  | 0, _, _, _ => rfl
  | m + 1, u, w, r => by
    unfold monkIter T_skew
    have hstep : monkApply N (r ⟨0, Nat.zero_lt_succ m⟩) (deltaPerm N u) =
        fun x => finSumInt N (fun a =>
          finSumInt N (fun b =>
            if a.val < b.val ∧ a.val ≤ (r ⟨0, Nat.zero_lt_succ m⟩).val ∧
               (r ⟨0, Nat.zero_lt_succ m⟩).val < b.val ∧
               invCount N (compSwap u a b) = invCount N u + 1 then
              deltaPerm N (compSwap u a b) x
            else 0)) := by
      funext x; exact monkApply_delta N (r ⟨0, Nat.zero_lt_succ m⟩) u x
    rw [hstep, monkIter_finSumInt]
    apply finSumInt_congr
    intro a
    rw [monkIter_finSumInt]
    apply finSumInt_congr
    intro b
    by_cases hc : a.val < b.val ∧ a.val ≤ (r ⟨0, Nat.zero_lt_succ m⟩).val ∧
        (r ⟨0, Nat.zero_lt_succ m⟩).val < b.val ∧
        invCount N (compSwap u a b) = invCount N u + 1
    · simp only [if_pos hc]
      exact part2_monk_iter N m (compSwap u a b) w (fun i => r i.succ)
    · simp only [if_neg hc]
      exact monkIter_zero N m (fun i => r i.succ) w

end Part2Monk

section Part3Cohomology

private def wordCoeff (N : Nat) (basis : List (Fin N → Fin N))
    (c : (Fin N → Fin N) → (Fin N → Fin N) → (Fin N → Fin N) → Int) :
    (m : Nat) → (Fin m → Fin (N - 1)) → (Fin N → Fin N) → (Fin N → Fin N) → Int
  | 0, _, u, w => if permEqB N u w then 1 else 0
  | m + 1, r, u, w =>
    let r0 := r ⟨0, Nat.zero_lt_succ m⟩
    listSumInt basis (fun y =>
      c u (swapPerm N ⟨r0.val, by omega⟩ ⟨r0.val + 1, by omega⟩) y *
        wordCoeff N basis c m (fun i => r i.succ) y w)

private theorem wordCoeff_eq_T_skew (N : Nat) (basis : List (Fin N → Fin N))
    (c : (Fin N → Fin N) → (Fin N → Fin N) → (Fin N → Fin N) → Int)
    (hnd : noDupPerm N basis)
    (hclosed : ∀ u, memPerm N u basis → ∀ a b : Fin N, a.val < b.val →
      memPerm N (compSwap u a b) basis)
    (hmonk : ∀ u w, memPerm N u basis → memPerm N w basis → ∀ r : Fin (N - 1),
      c u (swapPerm N ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) w =
        T_skew N u w 1 (fun _ => r)) :
    ∀ (m : Nat) (r : Fin m → Fin (N - 1)) (u w : Fin N → Fin N),
      memPerm N u basis → memPerm N w basis →
      wordCoeff N basis c m r u w = T_skew N u w m r
  | 0, _, _, _, _, _ => rfl
  | m + 1, r, u, w, hu, hw => by
    unfold wordCoeff T_skew
    have hrew : listSumInt basis (fun y =>
        c u (swapPerm N ⟨(r ⟨0, Nat.zero_lt_succ m⟩).val, by omega⟩
              ⟨(r ⟨0, Nat.zero_lt_succ m⟩).val + 1, by omega⟩) y *
          wordCoeff N basis c m (fun i => r i.succ) y w) =
        listSumInt basis (fun y =>
          finSumInt N (fun a =>
            finSumInt N (fun b =>
              if a.val < b.val ∧ a.val ≤ (r ⟨0, Nat.zero_lt_succ m⟩).val ∧
                 (r ⟨0, Nat.zero_lt_succ m⟩).val < b.val ∧
                 invCount N (compSwap u a b) = invCount N u + 1 then
                (if permEqB N (compSwap u a b) y then 1 else 0) *
                  wordCoeff N basis c m (fun i => r i.succ) y w
              else 0))) := by
      apply listSumInt_congr
      intro y hy
      rw [hmonk u y hu (memPerm_iff_mem.mpr hy) (r ⟨0, Nat.zero_lt_succ m⟩)]
      unfold T_skew
      rw [← finSumInt_mul_right]
      apply finSumInt_congr
      intro a
      rw [← finSumInt_mul_right]
      apply finSumInt_congr
      intro b
      split
      · rfl
      · simp
    rw [hrew, listSumInt_finSumInt]
    apply finSumInt_congr
    intro a
    rw [listSumInt_finSumInt]
    apply finSumInt_congr
    intro b
    by_cases hc : a.val < b.val ∧ a.val ≤ (r ⟨0, Nat.zero_lt_succ m⟩).val ∧
        (r ⟨0, Nat.zero_lt_succ m⟩).val < b.val ∧
        invCount N (compSwap u a b) = invCount N u + 1
    · simp only [if_pos hc]
      have hmem : memPerm N (compSwap u a b) basis := hclosed u hu a b hc.1
      rw [listSumInt_delta_left hnd hmem]
      exact wordCoeff_eq_T_skew N basis c hnd hclosed hmonk m (fun i => r i.succ)
        (compSwap u a b) w hmem hw
    · simp only [if_neg hc]
      exact listSumInt_zero (fun _ _ => rfl)

private theorem wordCoeff_factor (N : Nat) (basis : List (Fin N → Fin N))
    (c : (Fin N → Fin N) → (Fin N → Fin N) → (Fin N → Fin N) → Int)
    (hnd : noDupPerm N basis)
    (hid : memPerm N (idPerm N) basis)
    (hclosed : ∀ u, memPerm N u basis → ∀ a b : Fin N, a.val < b.val →
      memPerm N (compSwap u a b) basis)
    (hlunit : ∀ v w, memPerm N v basis → memPerm N w basis →
      c (idPerm N) v w = if permEqB N v w then 1 else 0)
    (hrunit : ∀ u w, memPerm N u basis → memPerm N w basis →
      c u (idPerm N) w = if permEqB N u w then 1 else 0)
    (hassoc : ∀ u v x w, memPerm N u basis → memPerm N v basis →
      memPerm N x basis → memPerm N w basis →
      listSumInt basis (fun y => c u v y * c y x w) =
        listSumInt basis (fun y => c v x y * c u y w)) :
    ∀ (m : Nat) (r : Fin m → Fin (N - 1)) (u w : Fin N → Fin N),
      memPerm N u basis → memPerm N w basis →
      wordCoeff N basis c m r u w =
        listSumInt basis (fun v => c u v w * wordCoeff N basis c m r (idPerm N) v)
  | 0, _, u, w, hu, hw => by
    unfold wordCoeff
    rw [listSumInt_delta_right hnd hid (fun v => c u v w)]
    exact (hrunit u w hu hw).symm
  | m + 1, r, u, w, hu, hw => by
    let r0 := r ⟨0, Nat.zero_lt_succ m⟩
    let s0 := swapPerm N ⟨r0.val, by omega⟩ ⟨r0.val + 1, by omega⟩
    have hs0 : memPerm N s0 basis := hclosed (idPerm N) hid ⟨r0.val, by omega⟩ ⟨r0.val + 1, by omega⟩ (Nat.lt_succ_self r0.val)
    have hL : wordCoeff N basis c (m + 1) r u w =
        listSumInt basis (fun y =>
          c u s0 y * listSumInt basis (fun v =>
            c y v w * wordCoeff N basis c m (fun i => r i.succ) (idPerm N) v)) := by
      change listSumInt basis (fun y =>
        c u s0 y * wordCoeff N basis c m (fun i => r i.succ) y w) = _
      apply listSumInt_congr
      intro y hy
      rw [wordCoeff_factor N basis c hnd hid hclosed hlunit hrunit hassoc m
          (fun i => r i.succ) y w (memPerm_iff_mem.mpr hy) hw]
    rw [hL]
    have hpush1 : listSumInt basis (fun y =>
        c u s0 y * listSumInt basis (fun v =>
          c y v w * wordCoeff N basis c m (fun i => r i.succ) (idPerm N) v)) =
        listSumInt basis (fun v =>
          listSumInt basis (fun y => c u s0 y * c y v w) *
            wordCoeff N basis c m (fun i => r i.succ) (idPerm N) v) := by
      have h1 : listSumInt basis (fun y =>
          c u s0 y * listSumInt basis (fun v =>
            c y v w * wordCoeff N basis c m (fun i => r i.succ) (idPerm N) v)) =
          listSumInt basis (fun y =>
            listSumInt basis (fun v =>
              (c u s0 y * c y v w) * wordCoeff N basis c m (fun i => r i.succ) (idPerm N) v)) := by
        apply listSumInt_congr
        intro y _
        rw [listSumInt_mul_left]
        apply listSumInt_congr
        intro v _
        exact (Int.mul_assoc _ _ _).symm
      rw [h1, listSumInt_swap]
      apply listSumInt_congr
      intro v _
      exact (listSumInt_mul_right _ _ _).symm
    rw [hpush1]
    have hass : listSumInt basis (fun v =>
        listSumInt basis (fun y => c u s0 y * c y v w) *
          wordCoeff N basis c m (fun i => r i.succ) (idPerm N) v) =
        listSumInt basis (fun v =>
          listSumInt basis (fun y => c s0 v y * c u y w) *
            wordCoeff N basis c m (fun i => r i.succ) (idPerm N) v) := by
      apply listSumInt_congr
      intro v hv
      rw [hassoc u s0 v w hu hs0 (memPerm_iff_mem.mpr hv) hw]
    rw [hass]
    have hpush2 : listSumInt basis (fun v =>
        listSumInt basis (fun y => c s0 v y * c u y w) *
          wordCoeff N basis c m (fun i => r i.succ) (idPerm N) v) =
        listSumInt basis (fun y =>
          c u y w * listSumInt basis (fun v =>
            c s0 v y * wordCoeff N basis c m (fun i => r i.succ) (idPerm N) v)) := by
      have h1 : listSumInt basis (fun v =>
          listSumInt basis (fun y => c s0 v y * c u y w) *
            wordCoeff N basis c m (fun i => r i.succ) (idPerm N) v) =
          listSumInt basis (fun v =>
            listSumInt basis (fun y =>
              c u y w * (c s0 v y * wordCoeff N basis c m (fun i => r i.succ) (idPerm N) v))) := by
        apply listSumInt_congr
        intro v _
        rw [listSumInt_mul_right]
        apply listSumInt_congr
        intro y _
        rw [Int.mul_comm (c s0 v y) (c u y w), Int.mul_assoc]
      rw [h1, listSumInt_swap]
      apply listSumInt_congr
      intro y _
      exact (listSumInt_mul_left _ _ _).symm
    rw [hpush2]
    apply listSumInt_congr
    intro y hy
    have hy' : memPerm N y basis := memPerm_iff_mem.mpr hy
    rw [← wordCoeff_factor N basis c hnd hid hclosed hlunit hrunit hassoc m
        (fun i => r i.succ) s0 y hs0 hy']
    apply congrArg (fun x => c u y w * x)
    symm
    change listSumInt basis (fun z =>
      c (idPerm N) s0 z * wordCoeff N basis c m (fun i => r i.succ) z y) =
      wordCoeff N basis c m (fun i => r i.succ) s0 y
    have h1 : listSumInt basis (fun z =>
        c (idPerm N) s0 z * wordCoeff N basis c m (fun i => r i.succ) z y) =
        listSumInt basis (fun z =>
          (if permEqB N s0 z then 1 else 0) *
            wordCoeff N basis c m (fun i => r i.succ) z y) := by
      apply listSumInt_congr
      intro z hz
      rw [hlunit s0 z hs0 (memPerm_iff_mem.mpr hz)]
    rw [h1]
    exact listSumInt_delta_left hnd hs0 (fun z => wordCoeff N basis c m (fun i => r i.succ) z y)

private theorem part3_main (N : Nat) (basis : List (Fin N → Fin N))
    (c : (Fin N → Fin N) → (Fin N → Fin N) → (Fin N → Fin N) → Int)
    (hnd : noDupPerm N basis)
    (hid : memPerm N (idPerm N) basis)
    (hclosed : ∀ u, memPerm N u basis → ∀ a b : Fin N, a.val < b.val →
      memPerm N (compSwap u a b) basis)
    (hlunit : ∀ v w, memPerm N v basis → memPerm N w basis →
      c (idPerm N) v w = if permEqB N v w then 1 else 0)
    (hrunit : ∀ u w, memPerm N u basis → memPerm N w basis →
      c u (idPerm N) w = if permEqB N u w then 1 else 0)
    (hassoc : ∀ u v x w, memPerm N u basis → memPerm N v basis →
      memPerm N x basis → memPerm N w basis →
      listSumInt basis (fun y => c u v y * c y x w) =
        listSumInt basis (fun y => c v x y * c u y w))
    (hmonk : ∀ u w, memPerm N u basis → memPerm N w basis → ∀ r : Fin (N - 1),
      c u (swapPerm N ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) w =
        T_skew N u w 1 (fun _ => r)) :
    (∀ u w, memPerm N u basis → memPerm N w basis →
      ∀ (m : Nat) (r : Fin m → Fin (N - 1)),
        T_skew N u w m r = listSumInt basis (fun v => c u v w * T_perm N v m r)) ∧
    (∀ (m : Nat) (coeff : (Fin N → Fin N) → Int),
      (∀ r : Fin m → Fin (N - 1),
        listSumInt basis (fun v => coeff v * T_perm N v m r) = 0) →
      (∀ v, memPerm N v basis → invCount N v = m →
        ∃ words : List (Int × (Fin m → Fin (N - 1))),
          ∀ u, memPerm N u basis →
            listSumInt words (fun p => p.1 * T_perm N u m p.2) =
              if permEqB N v u then 1 else 0) →
      ∀ v, memPerm N v basis → invCount N v = m → coeff v = 0) := by
  constructor
  · intro u w hu hw m r
    rw [← wordCoeff_eq_T_skew N basis c hnd hclosed hmonk m r u w hu hw]
    rw [wordCoeff_factor N basis c hnd hid hclosed hlunit hrunit hassoc m r u w hu hw]
    apply listSumInt_congr
    intro v hv
    rw [wordCoeff_eq_T_skew N basis c hnd hclosed hmonk m r (idPerm N) v hid (memPerm_iff_mem.mpr hv)]
    rfl
  · intro m coeff hlin hwords v hv hlen
    rcases hwords v hv hlen with ⟨words, hw⟩
    have h0 : listSumInt words (fun p => p.1 * listSumInt basis (fun u => coeff u * T_perm N u m p.2)) = 0 := by
      apply listSumInt_zero
      intro p _
      rw [hlin p.2, Int.mul_zero]
    have hswap : listSumInt words (fun p => p.1 * listSumInt basis (fun u => coeff u * T_perm N u m p.2)) =
        listSumInt basis (fun u => coeff u * listSumInt words (fun p => p.1 * T_perm N u m p.2)) := by
      have h1 : listSumInt words (fun p => p.1 * listSumInt basis (fun u => coeff u * T_perm N u m p.2)) =
          listSumInt words (fun p => listSumInt basis (fun u => coeff u * (p.1 * T_perm N u m p.2))) := by
        apply listSumInt_congr
        intro p _
        rw [listSumInt_mul_left]
        apply listSumInt_congr
        intro u _
        rw [← Int.mul_assoc, Int.mul_comm p.1 (coeff u), Int.mul_assoc]
      rw [h1, listSumInt_swap]
      apply listSumInt_congr
      intro u _
      exact (listSumInt_mul_left _ _ _).symm
    rw [hswap] at h0
    have hdel : listSumInt basis (fun u => coeff u * listSumInt words (fun p => p.1 * T_perm N u m p.2)) =
        listSumInt basis (fun u => coeff u * (if permEqB N v u then 1 else 0)) := by
      apply listSumInt_congr
      intro u hu
      rw [hw u (memPerm_iff_mem.mpr hu)]
    rw [hdel, listSumInt_delta_right hnd hv coeff] at h0
    exact h0

end Part3Cohomology

section Part4Fl3

private theorem mem_basis3_cases {u : Fin 3 → Fin 3} (hu : memPerm 3 u basis3) :
    u = p123 ∨ u = p213 ∨ u = p132 ∨ u = p312 ∨ u = p231 ∨ u = p321 := by
  rcases hu with h | h | h | h | h | h | h
  · exact Or.inl (permEqB_eq_true.mp h)
  · exact Or.inr (Or.inl (permEqB_eq_true.mp h))
  · exact Or.inr (Or.inr (Or.inl (permEqB_eq_true.mp h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (permEqB_eq_true.mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (permEqB_eq_true.mp h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (permEqB_eq_true.mp h)))))
  · exact False.elim h

private theorem noDup_basis3 : noDupPerm 3 basis3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro (h | h | h | h | h | h) <;> first | exact Bool.noConfusion h | exact False.elim h
  · rintro (h | h | h | h | h) <;> first | exact Bool.noConfusion h | exact False.elim h
  · rintro (h | h | h | h) <;> first | exact Bool.noConfusion h | exact False.elim h
  · rintro (h | h | h) <;> first | exact Bool.noConfusion h | exact False.elim h
  · rintro (h | h) <;> first | exact Bool.noConfusion h | exact False.elim h
  · intro h; exact False.elim h

private theorem id_mem_basis3 : memPerm 3 (idPerm 3) basis3 :=
  Or.inl (by decide)

private theorem fin3_cases (x : Fin 3) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | n + 3 => omega

private theorem closed_basis3 :
    ∀ u, memPerm 3 u basis3 → ∀ a b : Fin 3, a.val < b.val →
      memPerm 3 (compSwap u a b) basis3 := by
  intro u hu a b hab
  rcases mem_basis3_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  first
  | omega
  | exact Or.inl (by decide)
  | exact Or.inr (Or.inl (by decide))
  | exact Or.inr (Or.inr (Or.inl (by decide)))
  | exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))

private theorem cFl3_lunit :
    ∀ v w, memPerm 3 v basis3 → memPerm 3 w basis3 →
      cFl3 (idPerm 3) v w = if permEqB 3 v w then 1 else 0 := by
  intro v w hv hw
  rcases mem_basis3_cases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases mem_basis3_cases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem cFl3_runit :
    ∀ u w, memPerm 3 u basis3 → memPerm 3 w basis3 →
      cFl3 u (idPerm 3) w = if permEqB 3 u w then 1 else 0 := by
  intro u w hu hw
  rcases mem_basis3_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases mem_basis3_cases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem cFl3_assoc :
    ∀ u v x w, memPerm 3 u basis3 → memPerm 3 v basis3 →
      memPerm 3 x basis3 → memPerm 3 w basis3 →
      listSumInt basis3 (fun y => cFl3 u v y * cFl3 y x w) =
        listSumInt basis3 (fun y => cFl3 v x y * cFl3 u y w) := by
  intro u v x w hu hv hx hw
  rcases mem_basis3_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases mem_basis3_cases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases mem_basis3_cases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases mem_basis3_cases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem fin2_cases (r : Fin 2) :
    r = ⟨0, by decide⟩ ∨ r = ⟨1, by decide⟩ := by
  rcases r with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | n + 2 => omega

private theorem cFl3_monk :
    ∀ u w, memPerm 3 u basis3 → memPerm 3 w basis3 → ∀ r : Fin 2,
      cFl3 u (swapPerm 3 ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) w =
        T_skew 3 u w 1 (fun _ => r) := by
  intro u w hu hw r
  rcases mem_basis3_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases mem_basis3_cases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin2_cases r with rfl | rfl <;> decide

private theorem part4_fl3 :
    (∀ u w, memPerm 3 u basis3 → memPerm 3 w basis3 →
      ∀ (m : Nat) (r : Fin m → Fin 2),
        T_skew 3 u w m r = listSumInt basis3 (fun v => cFl3 u v w * T_perm 3 v m r)) ∧
    (∀ (m : Nat) (coeff : (Fin 3 → Fin 3) → Int),
      (∀ r : Fin m → Fin 2,
        listSumInt basis3 (fun v => coeff v * T_perm 3 v m r) = 0) →
      ∀ v, memPerm 3 v basis3 → invCount 3 v = m → coeff v = 0) := by
  have h3 := part3_main 3 basis3 cFl3 noDup_basis3 id_mem_basis3 closed_basis3
    cFl3_lunit cFl3_runit cFl3_assoc cFl3_monk
  refine ⟨h3.1, ?_⟩
  intro m coeff hlin
  apply h3.2 m coeff hlin
  intro v hv hlen
  rcases mem_basis3_cases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · have hm : m = 0 := hlen.symm
    subst hm
    refine ⟨[(1, fun i => Fin.elim0 i)], ?_⟩
    intro u hu
    rcases mem_basis3_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hm : m = 1 := hlen.symm
    subst hm
    refine ⟨[(1, fun _ => ⟨0, by decide⟩)], ?_⟩
    intro u hu
    rcases mem_basis3_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hm : m = 1 := hlen.symm
    subst hm
    refine ⟨[(1, fun _ => ⟨1, by decide⟩)], ?_⟩
    intro u hu
    rcases mem_basis3_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hm : m = 2 := hlen.symm
    subst hm
    refine ⟨[(1, fun _ => ⟨0, by decide⟩)], ?_⟩
    intro u hu
    rcases mem_basis3_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hm : m = 2 := hlen.symm
    subst hm
    refine ⟨[(1, fun _ => ⟨1, by decide⟩)], ?_⟩
    intro u hu
    rcases mem_basis3_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hm : m = 3 := hlen.symm
    subst hm
    refine ⟨[(1, fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)], ?_⟩
    intro u hu
    rcases mem_basis3_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Part4Fl3

end OMA.P_mo_313951

theorem OMA.solution : type_of% @OMA.S_mo_313951.main :=
  ⟨⟨OMA.P_mo_313951.part1_add, OMA.P_mo_313951.part1_basis⟩,
   fun N u w m r => OMA.P_mo_313951.part2_monk_iter N m u w r,
   OMA.P_mo_313951.part3_main,
   OMA.P_mo_313951.part4_fl3⟩
