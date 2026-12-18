import OMAStatements.S_mo_346027

open OMA.S_mo_346027

/-!
# Proof of mo-346027: Computation of Lusztig's character sheaf $K_w^{\mathcal{L}}$ for $\mathrm{GL}_2$

Constructive, first-principles proof over an arbitrary finite field `F : FinField`
(using only `[propext, Quot.sound]`, zero `Classical.choice`).
-/

/-! ## Section 1: Field Arithmetic and List Summation Combinatorics -/

private lemma f_add_zero (F : FinField) (x : F.Carrier) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

private lemma f_add_right_neg (F : FinField) (x : F.Carrier) : F.add x (F.neg x) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private lemma f_neg_zero (F : FinField) : F.neg F.zero = F.zero := by
  have h := F.add_left_neg F.zero
  rw [f_add_zero] at h
  exact h

private lemma f_add_left_cancel (F : FinField) {a b c : F.Carrier}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private lemma f_add_right_cancel (F : FinField) {a b c : F.Carrier}
    (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact f_add_left_cancel F h

private lemma f_neg_neg (F : FinField) (x : F.Carrier) : F.neg (F.neg x) = x := by
  apply f_add_right_cancel F (c := F.neg x)
  rw [F.add_left_neg, f_add_right_neg]

private lemma f_neg_add (F : FinField) (x y : F.Carrier) :
    F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
  apply f_add_left_cancel F (a := F.add x y)
  rw [f_add_right_neg, F.add_assoc, ← F.add_assoc y, F.add_comm y (F.neg x),
      F.add_assoc (F.neg x), f_add_right_neg, f_add_zero, f_add_right_neg]

private lemma f_sub_eq_zero_iff (F : FinField) (x y : F.Carrier) :
    F.add x (F.neg y) = F.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun t => F.add t y) h
    rw [F.add_assoc, F.add_left_neg, f_add_zero, F.zero_add] at h1
    exact h1
  · intro h; rw [h, f_add_right_neg]

private lemma f_mul_zero (F : FinField) (x : F.Carrier) : F.mul x F.zero = F.zero := by
  have h := F.left_distrib x F.zero F.zero
  rw [F.zero_add] at h
  have h1 : F.add (F.mul x F.zero) F.zero = F.add (F.mul x F.zero) (F.mul x F.zero) := by
    rw [f_add_zero]; exact h
  exact (f_add_left_cancel F h1).symm

private lemma f_zero_mul (F : FinField) (x : F.Carrier) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private lemma f_mul_one (F : FinField) (x : F.Carrier) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

private lemma f_right_distrib (F : FinField) (a b c : F.Carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private lemma f_mul_neg (F : FinField) (x y : F.Carrier) :
    F.mul x (F.neg y) = F.neg (F.mul x y) := by
  apply f_add_left_cancel F (a := F.mul x y)
  rw [← F.left_distrib, f_add_right_neg, f_mul_zero, f_add_right_neg]

private lemma f_neg_mul (F : FinField) (x y : F.Carrier) :
    F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private lemma f_inv_mul_cancel (F : FinField) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private lemma f_mul_eq_zero (F : FinField) {a b : F.Carrier}
    (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  cases F.decEq a F.zero with
  | isTrue ha => exact Or.inl ha
  | isFalse ha =>
    right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, f_inv_mul_cancel F ha, F.one_mul, f_mul_zero] at h1
    exact h1

private lemma f_mul_ne_zero (F : FinField) {a b : F.Carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  cases f_mul_eq_zero F h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

private lemma f_inv_mul (F : FinField) {a b : F.Carrier} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  have hab := f_mul_ne_zero F ha hb
  have h1 : F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b)) = F.one := by
    rw [F.mul_assoc, ← F.mul_assoc b, F.mul_comm b (F.inv a), F.mul_assoc,
        F.mul_inv_cancel b hb, f_mul_one, F.mul_inv_cancel a ha]
  have h2 := congrArg (F.mul (F.inv (F.mul a b))) h1
  rw [← F.mul_assoc, f_inv_mul_cancel F hab, F.one_mul, f_mul_one] at h2
  exact h2.symm

private lemma f_mul_left_cancel (F : FinField) {a b c : F.Carrier} (ha : a ≠ F.zero)
    (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, f_inv_mul_cancel F ha, F.one_mul, F.one_mul] at h1
  exact h1

private lemma f_add_four (F : FinField) (a b c d : F.Carrier) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

private lemma f_q_ge_two (F : FinField) : 2 ≤ q F := by
  unfold q
  have h0 : F.zero ∈ F.elems := F.elems_complete F.zero
  have h1 : F.one ∈ F.elems := F.elems_complete F.one
  cases hl : F.elems with
  | nil => rw [hl] at h0; cases h0
  | cons x xs =>
    cases xs with
    | nil =>
      rw [hl] at h0 h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
      exact False.elim (F.zero_ne_one (h0.trans h1.symm))
    | cons y ys =>
      simp only [List.length_cons]
      omega

private def sumList {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

private lemma foldl_add_init {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + sumList l f := by
  induction l generalizing init with
  | nil => simp [sumList]
  | cons x xs ih =>
    change xs.foldl (fun acc y => acc + f y) (init + f x) = init + xs.foldl (fun acc y => acc + f y) (0 + f x)
    rw [ih (init + f x), ih (0 + f x)]
    omega

private lemma sumList_nil {α : Type} (f : α → Int) : sumList [] f = 0 := rfl

private lemma int_ofNat_add (m n : Nat) : Int.ofNat (m + n) = Int.ofNat m + Int.ofNat n := rfl

private lemma sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumList (x :: xs) f = f x + sumList xs f := by
  unfold sumList
  simp only [List.foldl_cons, Int.zero_add]
  exact foldl_add_init xs f (f x)

private lemma sumList_congr {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sumList_cons, sumList_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private lemma sumList_add {α : Type} (l : List α) (f g : α → Int) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [sumList_cons, sumList_cons, sumList_cons, ih]; omega

private lemma sumList_sub {α : Type} (l : List α) (f g : α → Int) :
    sumList l (fun x => f x - g x) = sumList l f - sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [sumList_cons, sumList_cons, sumList_cons, ih]; omega

private lemma sumList_const {α : Type} (l : List α) (c : Int) :
    sumList l (fun _ => c) = Int.ofNat l.length * c := by
  induction l with
  | nil => simp [sumList_nil]
  | cons x xs ih =>
    rw [sumList_cons, ih, List.length_cons]
    have h1 : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := int_ofNat_add xs.length 1
    rw [h1, Int.add_mul, Int.one_mul, Int.add_comm]

private lemma sumList_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList_nil]
  | cons x xs ih => rw [sumList_cons, sumList_cons, ih, Int.mul_add]

private lemma sumList_map {α β : Type} (l : List α) (e : α → β) (f : β → Int) :
    sumList (l.map e) f = sumList l (fun x => f (e x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList_cons, ih]

private lemma sumList_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumList l1 (fun x => sumList l2 (fun y => f x y)) =
    sumList l2 (fun y => sumList l1 (fun x => f x y)) := by
  induction l1 with
  | nil =>
    rw [sumList_nil]
    induction l2 with
    | nil => rfl
    | cons y ys ihy => rw [sumList_cons, sumList_nil, Int.zero_add, ihy]
  | cons x xs ih =>
    rw [sumList_cons, ih]
    have h1 : sumList l2 (fun y => sumList (x :: xs) (fun a => f a y)) =
        sumList l2 (fun y => f x y + sumList xs (fun a => f a y)) :=
      sumList_congr l2 (fun y _ => sumList_cons x xs (fun a => f a y))
    rw [h1, sumList_add]

private lemma sumList_filter_ind {α : Type} (l : List α) (p : α → Bool) :
    Int.ofNat (l.filter p).length = sumList l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sumList_cons]
    cases hp : p x with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      exact ih
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons]
      have h1 : Int.ofNat ((List.filter p xs).length + 1) = 1 + Int.ofNat (List.filter p xs).length := by
        rw [int_ofNat_add, Int.add_comm]; rfl
      rw [h1, ih]

private lemma filter_length_compl {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

private lemma sumList_perm_eq {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hn1 : l1.Nodup) (hn2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → Int) :
    sumList l1 f = sumList l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      have hy : y ∈ ([] : List α) := (hmem y).mpr (List.mem_cons_self ..)
      cases hy
  | cons x xs ih =>
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hn1).1
    have hn_xs : xs.Nodup := (List.nodup_cons.mp hn1).2
    have hx2 : x ∈ l2 := (hmem x).mp (List.mem_cons_self ..)
    have hsplit : ∀ (l : List α), x ∈ l → l.Nodup →
        sumList l f = f x + sumList (l.erase x) f := by
      intro l hx hnl
      induction l with
      | nil => cases hx
      | cons y ys ihy =>
        have hny := List.nodup_cons.mp hnl
        by_cases hxy : y = x
        · subst hxy
          simp only [List.erase_cons_head, sumList_cons]
        · have hxys : x ∈ ys := by
            rcases List.mem_cons.mp hx with rfl | h'
            · exact False.elim (hxy rfl)
            · exact h'
          have hbeq : (y == x) = false := beq_false_of_ne hxy
          simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, sumList_cons]
          rw [ihy hxys hny.2]
          omega
    rw [sumList_cons, hsplit l2 hx2 hn2]
    have hnot_mem_erase : ∀ (l : List α), l.Nodup → x ∉ l.erase x := by
      intro l hnl
      induction l with
      | nil => simp
      | cons y ys ihy =>
        have hny := List.nodup_cons.mp hnl
        by_cases hxy : y = x
        · subst hxy; simp only [List.erase_cons_head]; exact hny.1
        · have hbeq : (y == x) = false := beq_false_of_ne hxy
          simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          rintro (rfl | h')
          · exact hxy rfl
          · exact ihy hny.2 h'
    have hmem' : ∀ y, y ∈ xs ↔ y ∈ l2.erase x := by
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
        have hy2 : y ∈ l2 := (hmem y).mp (List.mem_cons_of_mem x hy)
        exact (List.mem_erase_of_ne hne).mpr hy2
      · intro hy
        have hne : y ≠ x := fun h => hnot_mem_erase l2 hn2 (h ▸ hy)
        have hy2 : y ∈ l2 := List.mem_of_mem_erase hy
        rcases List.mem_cons.mp ((hmem y).mpr hy2) with rfl | h'
        · exact False.elim (hne rfl)
        · exact h'
    rw [ih hn_xs (hn2.erase x) hmem']

private lemma length_perm_eq {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hn1 : l1.Nodup) (hn2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.length = l2.length := by
  have h := sumList_perm_eq hn1 hn2 hmem (fun _ => 1)
  rw [sumList_const, sumList_const, Int.mul_one, Int.mul_one] at h
  exact Int.ofNat.inj h

private lemma nodup_map_inj {α β : Type} {l : List α} {e : α → β}
    (hinj : ∀ a b, e a = e b → a = b) (hl : l.Nodup) : (l.map e).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨?_, ih hx.2⟩
    intro h
    rcases List.mem_map.mp h with ⟨y, hy, hey⟩
    exact hx.1 ((hinj y x hey) ▸ hy)

private lemma nodup_filter_of {α : Type} (p : α → Bool) {l : List α}
    (hl : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hl
    simp only [List.filter_cons]
    cases p x with
    | false => exact ih hx.2
    | true =>
      refine List.nodup_cons.mpr ⟨?_, ih hx.2⟩
      intro h
      exact hx.1 (List.mem_filter.mp h).1

private lemma sumList_bij {α β : Type} [DecidableEq β]
    (l1 : List α) (l2 : List β) (hn1 : l1.Nodup) (hn2 : l2.Nodup)
    (e : α → β) (eInv : β → α)
    (hleft : ∀ x, eInv (e x) = x) (hright : ∀ y, e (eInv y) = y)
    (h1 : ∀ x, x ∈ l1) (h2 : ∀ y, y ∈ l2) (f : β → Int) :
    sumList l1 (fun x => f (e x)) = sumList l2 f := by
  rw [← sumList_map l1 e f]
  have hnodup_map : (l1.map e).Nodup := by
    apply nodup_map_inj _ hn1
    intro a b hab
    have := congrArg eInv hab
    rw [hleft, hleft] at this
    exact this
  apply sumList_perm_eq hnodup_map hn2 _ f
  intro y
  constructor
  · intro _; exact h2 y
  · intro _
    rw [← hright y]
    exact List.mem_map_of_mem (h1 (eInv y))

private lemma sumList_single {α : Type} [DecidableEq α] (l : List α) (hn : l.Nodup)
    (x0 : α) (hx0 : x0 ∈ l) :
    sumList l (fun x => if x = x0 then (1 : Int) else 0) = 1 := by
  induction l with
  | nil => cases hx0
  | cons y ys ih =>
    have hny := List.nodup_cons.mp hn
    rw [sumList_cons]
    by_cases hy : y = x0
    · subst hy
      have hzero : sumList ys (fun x => if x = y then (1 : Int) else 0) = 0 := by
        have hc : sumList ys (fun x => if x = y then (1 : Int) else 0) = sumList ys (fun _ => 0) :=
          sumList_congr ys (fun x hx => if_neg (fun (heq : x = y) => hny.1 (heq ▸ hx)))
        rw [hc, sumList_const, Int.mul_zero]
      simp only [↓reduceIte, hzero, Int.add_zero]
    · have hxys : x0 ∈ ys := by
        rcases List.mem_cons.mp hx0 with rfl | h'
        · exact False.elim (hy rfl)
        · exact h'
      simp only [hy, ↓reduceIte, Int.zero_add]
      exact ih hny.2 hxys

/-! ## Section 2: Group Laws of $\mathrm{GL}_2(F)$, Enumeration, and Exact Order -/

private lemma gl2_ext {F : FinField} {g h : GL2 F}
    (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) (hd : g.d = h.d) : g = h := by
  cases g; cases h; cases ha; cases hb; cases hc; cases hd; rfl

private def gl2DecEq (F : FinField) : DecidableEq (GL2 F) := fun g h =>
  match F.decEq g.a h.a, F.decEq g.b h.b, F.decEq g.c h.c, F.decEq g.d h.d with
  | isTrue ha, isTrue hb, isTrue hc, isTrue hd => isTrue (gl2_ext ha hb hc hd)
  | isFalse ha, _, _, _ => isFalse (fun heq => ha (congrArg GL2.a heq))
  | _, isFalse hb, _, _ => isFalse (fun heq => hb (congrArg GL2.b heq))
  | _, _, isFalse hc, _ => isFalse (fun heq => hc (congrArg GL2.c heq))
  | _, _, _, isFalse hd => isFalse (fun heq => hd (congrArg GL2.d heq))

private lemma gl2Mul_one (F : FinField) (g : GL2 F) : gl2Mul F g (gl2One F) = g := by
  apply gl2_ext <;> dsimp only [gl2Mul, gl2One]
  · rw [f_mul_one, f_mul_zero, f_add_zero]
  · rw [f_mul_zero, f_mul_one, F.zero_add]
  · rw [f_mul_one, f_mul_zero, f_add_zero]
  · rw [f_mul_zero, f_mul_one, F.zero_add]

private lemma gl2One_mul (F : FinField) (g : GL2 F) : gl2Mul F (gl2One F) g = g := by
  apply gl2_ext <;> dsimp only [gl2Mul, gl2One] <;>
    rw [F.one_mul, f_zero_mul]
  · exact f_add_zero F g.a
  · exact f_add_zero F g.b
  · exact F.zero_add g.c
  · exact F.zero_add g.d

private lemma gl2Mul_assoc (F : FinField) (g h k : GL2 F) :
    gl2Mul F (gl2Mul F g h) k = gl2Mul F g (gl2Mul F h k) := by
  apply gl2_ext <;> dsimp only [gl2Mul] <;>
    simp only [F.left_distrib, f_right_distrib, F.mul_assoc] <;>
    exact f_add_four F _ _ _ _

private lemma gl2Mul_inv_left (F : FinField) (g : GL2 F) :
    gl2Mul F (gl2Inv F g) g = gl2One F := by
  let δ := det2 F g.a g.b g.c g.d
  let δi := F.inv δ
  apply gl2_ext <;> dsimp only [gl2Mul, gl2Inv, gl2One]
  · change F.add (F.mul (F.mul δi g.d) g.a) (F.mul (F.mul δi (F.neg g.b)) g.c) = F.one
    rw [F.mul_assoc, F.mul_assoc, F.mul_comm g.d g.a, f_neg_mul, f_mul_neg,
        ← f_mul_neg, ← F.left_distrib]
    exact f_inv_mul_cancel F g.det_ne_zero
  · change F.add (F.mul (F.mul δi g.d) g.b) (F.mul (F.mul δi (F.neg g.b)) g.d) = F.zero
    rw [F.mul_assoc, F.mul_assoc, f_neg_mul, f_mul_neg, F.mul_comm g.d g.b, f_add_right_neg]
  · change F.add (F.mul (F.mul δi (F.neg g.c)) g.a) (F.mul (F.mul δi g.a) g.c) = F.zero
    rw [F.mul_assoc, F.mul_assoc, f_neg_mul, f_mul_neg, F.mul_comm g.c g.a, F.add_left_neg]
  · change F.add (F.mul (F.mul δi (F.neg g.c)) g.b) (F.mul (F.mul δi g.a) g.d) = F.one
    rw [F.mul_assoc, F.mul_assoc, f_neg_mul, f_mul_neg, F.mul_comm g.c g.b,
        F.add_comm, ← f_mul_neg, ← F.left_distrib]
    exact f_inv_mul_cancel F g.det_ne_zero

private lemma gl2Mul_inv_right (F : FinField) (g : GL2 F) :
    gl2Mul F g (gl2Inv F g) = gl2One F := by
  let δ := det2 F g.a g.b g.c g.d
  let δi := F.inv δ
  apply gl2_ext <;> dsimp only [gl2Mul, gl2Inv, gl2One]
  · change F.add (F.mul g.a (F.mul δi g.d)) (F.mul g.b (F.mul δi (F.neg g.c))) = F.one
    have s1 : F.mul g.a (F.mul δi g.d) = F.mul δi (F.mul g.a g.d) := by rw [← F.mul_assoc, F.mul_comm g.a δi, F.mul_assoc]
    have s2 : F.mul g.b (F.mul δi (F.neg g.c)) = F.mul δi (F.neg (F.mul g.b g.c)) := by rw [← F.mul_assoc, F.mul_comm g.b δi, F.mul_assoc, f_mul_neg]
    rw [s1, s2, ← F.left_distrib]
    exact f_inv_mul_cancel F g.det_ne_zero
  · change F.add (F.mul g.a (F.mul δi (F.neg g.b))) (F.mul g.b (F.mul δi g.a)) = F.zero
    have s1 : F.mul g.a (F.mul δi (F.neg g.b)) = F.neg (F.mul δi (F.mul g.a g.b)) := by rw [← F.mul_assoc, F.mul_comm g.a δi, F.mul_assoc, f_mul_neg, f_mul_neg]
    have s2 : F.mul g.b (F.mul δi g.a) = F.mul δi (F.mul g.a g.b) := by rw [← F.mul_assoc, F.mul_comm g.b δi, F.mul_assoc, F.mul_comm g.b g.a]
    rw [s1, s2, F.add_left_neg]
  · change F.add (F.mul g.c (F.mul δi g.d)) (F.mul g.d (F.mul δi (F.neg g.c))) = F.zero
    have s1 : F.mul g.c (F.mul δi g.d) = F.mul δi (F.mul g.c g.d) := by rw [← F.mul_assoc, F.mul_comm g.c δi, F.mul_assoc]
    have s2 : F.mul g.d (F.mul δi (F.neg g.c)) = F.neg (F.mul δi (F.mul g.c g.d)) := by rw [← F.mul_assoc, F.mul_comm g.d δi, F.mul_assoc, f_mul_neg, f_mul_neg, F.mul_comm g.d g.c]
    rw [s1, s2, f_add_right_neg]
  · change F.add (F.mul g.c (F.mul δi (F.neg g.b))) (F.mul g.d (F.mul δi g.a)) = F.one
    have s1 : F.mul g.c (F.mul δi (F.neg g.b)) = F.mul δi (F.neg (F.mul g.b g.c)) := by rw [← F.mul_assoc, F.mul_comm g.c δi, F.mul_assoc, f_mul_neg, F.mul_comm g.c g.b]
    have s2 : F.mul g.d (F.mul δi g.a) = F.mul δi (F.mul g.a g.d) := by rw [← F.mul_assoc, F.mul_comm g.d δi, F.mul_assoc, F.mul_comm g.d g.a]
    rw [s1, s2, F.add_comm, ← F.left_distrib]
    exact f_inv_mul_cancel F g.det_ne_zero

private lemma gl2Inv_inv (F : FinField) (g : GL2 F) : gl2Inv F (gl2Inv F g) = g := by
  have h1 := congrArg (fun x => gl2Mul F x g) (gl2Mul_inv_left F (gl2Inv F g))
  rw [gl2Mul_assoc, gl2Mul_inv_left, gl2Mul_one, gl2One_mul] at h1
  exact h1

private lemma gl2Conj_inv (F : FinField) (h g : GL2 F) :
    gl2Conj F (gl2Inv F h) (gl2Conj F h g) = g := by
  unfold gl2Conj
  rw [gl2Inv_inv, ← gl2Mul_assoc, ← gl2Mul_assoc, gl2Mul_inv_left, gl2One_mul,
      gl2Mul_assoc, gl2Mul_inv_left, gl2Mul_one]

private lemma gl2Conj_inv_eq (F : FinField) (h g : GL2 F) :
    gl2Conj F h (gl2Conj F (gl2Inv F h) g) = g := by
  have := gl2Conj_inv F (gl2Inv F h) g
  rw [gl2Inv_inv] at this
  exact this

private lemma nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hl
    simp only [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨hf x (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih hx.2 (fun y hy => hf y (List.mem_cons_of_mem x hy))
        (fun y hy w hw hne => hdisj y (List.mem_cons_of_mem x hy) w (List.mem_cons_of_mem x hw) hne)
    · intro z hzx w hzw hEq
      subst hEq
      rcases List.mem_flatMap.mp hzw with ⟨y, hy, hzy'⟩
      have hne : x ≠ y := fun heq => hx.1 (heq ▸ hy)
      exact hdisj x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) hne z hzx hzy'

private lemma nodup_filterMap {α β : Type} {l : List α} {f : α → Option β}
    (hl : l.Nodup) (hinj : ∀ a b y, f a = some y → f b = some y → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hl
    simp only [List.filterMap_cons]
    cases hfx : f x with
    | none => exact ih hx.2
    | some y =>
      refine List.nodup_cons.mpr ⟨?_, ih hx.2⟩
      intro hy
      rcases List.mem_filterMap.mp hy with ⟨z, hz, hfz⟩
      exact hx.1 ((hinj x z y hfx hfz) ▸ hz)

private lemma gl2Elems_nodup (F : FinField) : (gl2Elems F).Nodup := by
  unfold gl2Elems
  refine nodup_flatMap F.elems_nodup (fun a _ => ?_) (fun a1 _ a2 _ hne g hg1 hg2 => ?_)
  · refine nodup_flatMap F.elems_nodup (fun b _ => ?_) (fun b1 _ b2 _ hne g hg1 hg2 => ?_)
    · refine nodup_flatMap F.elems_nodup (fun c _ => ?_) (fun c1 _ c2 _ hne g hg1 hg2 => ?_)
      · refine nodup_filterMap F.elems_nodup (fun d1 d2 g h1 h2 => ?_)
        cases hdec1 : F.decEq (det2 F a b c d1) F.zero <;> simp only [hdec1] at h1
        · cases hdec2 : F.decEq (det2 F a b c d2) F.zero <;> simp only [hdec2] at h2
          · injection h1 with hg1; injection h2 with hg2
            have := hg1.trans hg2.symm
            exact congrArg GL2.d this
          · cases h2
        · cases h1
      · rcases List.mem_filterMap.mp hg1 with ⟨d1, _, h1⟩
        rcases List.mem_filterMap.mp hg2 with ⟨d2, _, h2⟩
        cases hdec1 : F.decEq (det2 F a b c1 d1) F.zero <;> simp only [hdec1] at h1
        · cases hdec2 : F.decEq (det2 F a b c2 d2) F.zero <;> simp only [hdec2] at h2
          · injection h1 with hg1'; injection h2 with hg2'
            exact hne (congrArg GL2.c (hg1'.trans hg2'.symm))
          · cases h2
        · cases h1
    · rcases List.mem_flatMap.mp hg1 with ⟨c1, _, hc1⟩
      rcases List.mem_filterMap.mp hc1 with ⟨d1, _, h1⟩
      rcases List.mem_flatMap.mp hg2 with ⟨c2, _, hc2⟩
      rcases List.mem_filterMap.mp hc2 with ⟨d2, _, h2⟩
      cases hdec1 : F.decEq (det2 F a b1 c1 d1) F.zero <;> simp only [hdec1] at h1
      · cases hdec2 : F.decEq (det2 F a b2 c2 d2) F.zero <;> simp only [hdec2] at h2
        · injection h1 with hg1'; injection h2 with hg2'
          exact hne (congrArg GL2.b (hg1'.trans hg2'.symm))
        · cases h2
      · cases h1
  · rcases List.mem_flatMap.mp hg1 with ⟨b1, _, hb1⟩
    rcases List.mem_flatMap.mp hb1 with ⟨c1, _, hc1⟩
    rcases List.mem_filterMap.mp hc1 with ⟨d1, _, h1⟩
    rcases List.mem_flatMap.mp hg2 with ⟨b2, _, hb2⟩
    rcases List.mem_flatMap.mp hb2 with ⟨c2, _, hc2⟩
    rcases List.mem_filterMap.mp hc2 with ⟨d2, _, h2⟩
    cases hdec1 : F.decEq (det2 F a1 b1 c1 d1) F.zero <;> simp only [hdec1] at h1
    · cases hdec2 : F.decEq (det2 F a2 b2 c2 d2) F.zero <;> simp only [hdec2] at h2
      · injection h1 with hg1'; injection h2 with hg2'
        exact hne (congrArg GL2.a (hg1'.trans hg2'.symm))
      · cases h2
    · cases h1

private lemma gl2Elems_complete (F : FinField) (g : GL2 F) : g ∈ gl2Elems F := by
  unfold gl2Elems
  refine List.mem_flatMap.mpr ⟨g.a, F.elems_complete g.a, ?_⟩
  refine List.mem_flatMap.mpr ⟨g.b, F.elems_complete g.b, ?_⟩
  refine List.mem_flatMap.mpr ⟨g.c, F.elems_complete g.c, ?_⟩
  refine List.mem_filterMap.mpr ⟨g.d, F.elems_complete g.d, ?_⟩
  cases hdec : F.decEq (det2 F g.a g.b g.c g.d) F.zero with
  | isTrue h0 => exact False.elim (g.det_ne_zero h0)
  | isFalse _ => rfl

private lemma length_flatMap_eq_sum {α β : Type} (l : List α) (f : α → List β) :
    Int.ofNat (l.flatMap f).length = sumList l (fun x => Int.ofNat (f x).length) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, sumList_cons]
    have h1 : Int.ofNat ((f x).length + (xs.flatMap f).length) =
        Int.ofNat (f x).length + Int.ofNat (xs.flatMap f).length := int_ofNat_add _ _
    rw [h1, ih]

private lemma length_filterMap_det (F : FinField) (a b c : F.Carrier) :
    Int.ofNat (F.elems.filterMap fun d =>
      match F.decEq (det2 F a b c d) F.zero with
      | isTrue _ => none
      | isFalse hne => some (⟨a, b, c, d, hne⟩ : GL2 F)).length =
    sumList F.elems (fun d =>
      match F.decEq (det2 F a b c d) F.zero with
      | isTrue _ => (0 : Int)
      | isFalse _ => 1) := by
  have hgen : ∀ l : List F.Carrier,
      Int.ofNat (l.filterMap fun d =>
        match F.decEq (det2 F a b c d) F.zero with
        | isTrue _ => none
        | isFalse hne => some (⟨a, b, c, d, hne⟩ : GL2 F)).length =
      sumList l (fun d =>
        match F.decEq (det2 F a b c d) F.zero with
        | isTrue _ => (0 : Int)
        | isFalse _ => 1) := by
    intro l
    induction l with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.filterMap_cons, sumList_cons]
      cases hdec : F.decEq (det2 F a b c d) F.zero with
      | isTrue _ => simp only [Int.zero_add]; exact ih
      | isFalse _ =>
        simp only [List.length_cons]
        have h1 : ∀ n : Nat, Int.ofNat (n + 1) = 1 + Int.ofNat n := fun n => by
          rw [int_ofNat_add, Int.add_comm]; rfl
        rw [h1, ih]
  exact hgen F.elems

private lemma sum_ne_single (F : FinField) (x0 : F.Carrier) (f : F.Carrier → Int)
    (h0 : f x0 = 0) (hne : ∀ x, x ≠ x0 → f x = 1) :
    sumList F.elems f = Int.ofNat (q F) - 1 := by
  let _ : DecidableEq F.Carrier := F.decEq
  have h1 : sumList F.elems (fun x => f x + (if x = x0 then (1 : Int) else 0)) =
      sumList F.elems (fun _ => 1) :=
    sumList_congr F.elems (fun x _ => by
      cases F.decEq x x0 with
      | isTrue h => subst h; simp [h0]
      | isFalse h => simp [hne x h, h])
  rw [sumList_add, sumList_const, Int.mul_one] at h1
  have h2 : sumList F.elems (fun x => if x = x0 then (1 : Int) else 0) = 1 :=
    sumList_single F.elems F.elems_nodup x0 (F.elems_complete x0)
  rw [h2] at h1
  unfold q
  omega

private lemma gl2Order_formula (F : FinField) :
    gl2Order F = Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) + 1) := by
  unfold gl2Order gl2Elems
  rw [length_flatMap_eq_sum]
  have step1 : sumList F.elems (fun a => Int.ofNat (F.elems.flatMap fun b =>
      F.elems.flatMap fun c => F.elems.filterMap fun d =>
        match F.decEq (det2 F a b c d) F.zero with
        | isTrue _ => none
        | isFalse hne => some (⟨a, b, c, d, hne⟩ : GL2 F)).length) =
      sumList F.elems (fun a =>
        sumList F.elems (fun b =>
          sumList F.elems (fun c =>
            sumList F.elems (fun d =>
              match F.decEq (det2 F a b c d) F.zero with
              | isTrue _ => (0 : Int)
              | isFalse _ => 1)))) := by
    refine sumList_congr F.elems (fun a _ => ?_)
    rw [length_flatMap_eq_sum]
    refine sumList_congr F.elems (fun b _ => ?_)
    rw [length_flatMap_eq_sum]
    exact sumList_congr F.elems (fun c _ => length_filterMap_det F a b c)
  change sumList F.elems (fun a => Int.ofNat (F.elems.flatMap fun b =>
      F.elems.flatMap fun c => F.elems.filterMap fun d =>
        match F.decEq (det2 F a b c d) F.zero with
        | isTrue _ => none
        | isFalse hne => some (⟨a, b, c, d, hne⟩ : GL2 F)).length) = _
  rw [step1]
  have hinner_a_ne : ∀ a : F.Carrier, a ≠ F.zero →
      sumList F.elems (fun b => sumList F.elems (fun c => sumList F.elems (fun d =>
        match F.decEq (det2 F a b c d) F.zero with
        | isTrue _ => (0 : Int)
        | isFalse _ => 1))) = Int.ofNat (q F) * Int.ofNat (q F) * (Int.ofNat (q F) - 1) := by
    intro a ha
    have hbc : ∀ b c : F.Carrier,
        sumList F.elems (fun d =>
          match F.decEq (det2 F a b c d) F.zero with
          | isTrue _ => (0 : Int)
          | isFalse _ => 1) = Int.ofNat (q F) - 1 := by
      intro b c
      let d0 := F.mul (F.inv a) (F.mul b c)
      have heq : sumList F.elems (fun d =>
          match F.decEq (det2 F a b c d) F.zero with
          | isTrue _ => (0 : Int)
          | isFalse _ => 1) =
          sumList F.elems (fun d =>
            match F.decEq d d0 with
            | isTrue _ => (0 : Int)
            | isFalse _ => 1) := by
        refine sumList_congr F.elems (fun d _ => ?_)
        have hiff : det2 F a b c d = F.zero ↔ d = d0 := by
          unfold det2
          rw [f_sub_eq_zero_iff]
          constructor
          · intro h
            have h1 := congrArg (F.mul (F.inv a)) h
            rw [← F.mul_assoc, f_inv_mul_cancel F ha, F.one_mul] at h1
            exact h1
          · intro h
            rw [h]; dsimp only [d0]
            rw [← F.mul_assoc, F.mul_inv_cancel a ha, F.one_mul]
        cases h1 : F.decEq (det2 F a b c d) F.zero <;> cases h2 : F.decEq d d0
        · rfl
        · exact False.elim (by rename_i hne heq; exact hne (hiff.mpr heq))
        · exact False.elim (by rename_i heq hne; exact hne (hiff.mp heq))
        · rfl
      rw [heq]
      exact sum_ne_single F d0 _
        (by cases F.decEq d0 d0 with | isTrue _ => rfl | isFalse h => exact False.elim (h rfl))
        (fun d hd => by cases F.decEq d d0 with | isTrue h => exact False.elim (hd h) | isFalse _ => rfl)
    have hc1 := sumList_congr F.elems (fun b _ =>
      (sumList_congr F.elems (fun c _ => hbc b c)).trans (sumList_const F.elems (Int.ofNat (q F) - 1)))
    rw [hc1, sumList_const]
    unfold q
    rw [Int.mul_assoc]
  have hinner_a_zero :
      sumList F.elems (fun b => sumList F.elems (fun c => sumList F.elems (fun d =>
        match F.decEq (det2 F F.zero b c d) F.zero with
        | isTrue _ => (0 : Int)
        | isFalse _ => 1))) = (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * Int.ofNat (q F) := by
    have hdet0 : ∀ b c d, det2 F F.zero b c d = F.zero ↔ (b = F.zero ∨ c = F.zero) := by
      intro b c d
      unfold det2
      rw [f_zero_mul, F.zero_add]
      constructor
      · intro h
        have h1 : F.mul b c = F.zero := by
          have := congrArg F.neg h
          rw [f_neg_neg, f_neg_zero] at this
          exact this
        exact f_mul_eq_zero F h1
      · intro h
        cases h with
        | inl hb => rw [hb, f_zero_mul, f_neg_zero]
        | inr hc => rw [hc, f_mul_zero, f_neg_zero]
    have hstep : sumList F.elems (fun b => sumList F.elems (fun c => sumList F.elems (fun d =>
        match F.decEq (det2 F F.zero b c d) F.zero with
        | isTrue _ => (0 : Int)
        | isFalse _ => 1))) =
        sumList F.elems (fun b =>
          (match F.decEq b F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) *
          ((Int.ofNat (q F) - 1) * Int.ofNat (q F))) := by
      refine sumList_congr F.elems (fun b _ => ?_)
      cases hb : F.decEq b F.zero with
      | isTrue hb0 =>
        rw [Int.zero_mul]
        have hc0 : sumList F.elems (fun c => sumList F.elems (fun d =>
            match F.decEq (det2 F F.zero b c d) F.zero with
            | isTrue _ => (0 : Int)
            | isFalse _ => 1)) = sumList F.elems (fun _ => 0) := by
          refine sumList_congr F.elems (fun c _ => ?_)
          have hd0 : sumList F.elems (fun d =>
              match F.decEq (det2 F F.zero b c d) F.zero with
              | isTrue _ => (0 : Int)
              | isFalse _ => 1) = sumList F.elems (fun _ => 0) :=
            sumList_congr F.elems (fun d _ => by
              cases hdec : F.decEq (det2 F F.zero b c d) F.zero with
              | isTrue _ => rfl
              | isFalse hne => exact False.elim (hne ((hdet0 b c d).mpr (Or.inl hb0))))
          rw [hd0, sumList_const, Int.mul_zero]
        rw [hc0, sumList_const, Int.mul_zero]
      | isFalse hbne =>
        rw [Int.one_mul]
        have hc1 : sumList F.elems (fun c => sumList F.elems (fun d =>
            match F.decEq (det2 F F.zero b c d) F.zero with
            | isTrue _ => (0 : Int)
            | isFalse _ => 1)) =
            sumList F.elems (fun c =>
              (match F.decEq c F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) * Int.ofNat (q F)) := by
          refine sumList_congr F.elems (fun c _ => ?_)
          cases hc : F.decEq c F.zero with
          | isTrue hc0 =>
            rw [Int.zero_mul]
            have hd0 : sumList F.elems (fun d =>
                match F.decEq (det2 F F.zero b c d) F.zero with
                | isTrue _ => (0 : Int)
                | isFalse _ => 1) = sumList F.elems (fun _ => 0) :=
              sumList_congr F.elems (fun d _ => by
                cases hdec : F.decEq (det2 F F.zero b c d) F.zero with
                | isTrue _ => rfl
                | isFalse hne => exact False.elim (hne ((hdet0 b c d).mpr (Or.inr hc0))))
            rw [hd0, sumList_const, Int.mul_zero]
          | isFalse hcne =>
            rw [Int.one_mul]
            have hd1 : sumList F.elems (fun d =>
                match F.decEq (det2 F F.zero b c d) F.zero with
                | isTrue _ => (0 : Int)
                | isFalse _ => 1) = sumList F.elems (fun _ => 1) :=
              sumList_congr F.elems (fun d _ => by
                cases hdec : F.decEq (det2 F F.zero b c d) F.zero with
                | isTrue h0 =>
                  cases (hdet0 b c d).mp h0 with
                  | inl h => exact False.elim (hbne h)
                  | inr h => exact False.elim (hcne h)
                | isFalse _ => rfl)
            rw [hd1, sumList_const, Int.mul_one]; rfl
        rw [hc1]
        have hmul : sumList F.elems (fun c =>
            (match F.decEq c F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) * Int.ofNat (q F)) =
            Int.ofNat (q F) * sumList F.elems (fun c =>
              match F.decEq c F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) := by
          rw [← sumList_mul_left]
          exact sumList_congr F.elems (fun c _ => Int.mul_comm _ _)
        have hnz := sum_ne_single F F.zero
          (fun c => match F.decEq c F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1)
          (by cases F.decEq F.zero F.zero with | isTrue _ => rfl | isFalse h => exact False.elim (h rfl))
          (fun c hc => by cases F.decEq c F.zero with | isTrue h => exact False.elim (hc h) | isFalse _ => rfl)
        rw [hmul]
        rw [sumList_congr F.elems (fun c _ => by cases F.decEq c F.zero <;> rfl) |>.trans hnz, Int.mul_comm]
    rw [hstep]
    have hmul : sumList F.elems (fun b =>
        (match F.decEq b F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) *
        ((Int.ofNat (q F) - 1) * Int.ofNat (q F))) =
        ((Int.ofNat (q F) - 1) * Int.ofNat (q F)) *
        sumList F.elems (fun b => match F.decEq b F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) := by
      rw [← sumList_mul_left]
      exact sumList_congr F.elems (fun b _ => Int.mul_comm _ _)
    have hnz := sum_ne_single F F.zero
      (fun b => match F.decEq b F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1)
      (by cases F.decEq F.zero F.zero with | isTrue _ => rfl | isFalse h => exact False.elim (h rfl))
      (fun b hb => by cases F.decEq b F.zero with | isTrue h => exact False.elim (hb h) | isFalse _ => rfl)
    rw [hmul]
    rw [sumList_congr F.elems (fun b _ => by cases F.decEq b F.zero <;> rfl) |>.trans hnz]
    have hring : ∀ x : Int, (x - 1) * x * (x - 1) = (x - 1) * (x - 1) * x := fun x => by
      rw [Int.mul_assoc, Int.mul_comm x (x - 1), ← Int.mul_assoc]
    exact hring (Int.ofNat (q F))
  have houter : sumList F.elems (fun a => sumList F.elems (fun b => sumList F.elems (fun c => sumList F.elems (fun d =>
      match F.decEq (det2 F a b c d) F.zero with
      | isTrue _ => (0 : Int)
      | isFalse _ => 1)))) =
      sumList F.elems (fun a =>
        (match F.decEq a F.zero with | isTrue _ => (1 : Int) | isFalse _ => 0) *
          ((Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * Int.ofNat (q F)) +
        (match F.decEq a F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) *
          (Int.ofNat (q F) * Int.ofNat (q F) * (Int.ofNat (q F) - 1))) := by
    refine sumList_congr F.elems (fun a _ => ?_)
    cases ha : F.decEq a F.zero with
    | isTrue ha0 =>
      subst ha0
      simp only [Int.one_mul, Int.zero_mul, Int.add_zero]
      exact (sumList_congr F.elems fun b _ => sumList_congr F.elems fun c _ => sumList_congr F.elems fun d _ =>
        by cases F.decEq (det2 F F.zero b c d) F.zero <;> rfl).trans hinner_a_zero
    | isFalse hane =>
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add]
      exact hinner_a_ne a hane
  rw [houter, sumList_add]
  have hm1 : sumList F.elems (fun a =>
      (match F.decEq a F.zero with | isTrue _ => (1 : Int) | isFalse _ => 0) *
        ((Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * Int.ofNat (q F))) =
      ((Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * Int.ofNat (q F)) *
      sumList F.elems (fun a => match F.decEq a F.zero with | isTrue _ => (1 : Int) | isFalse _ => 0) := by
    rw [← sumList_mul_left]
    exact sumList_congr F.elems (fun a _ => Int.mul_comm _ _)
  have hm2 : sumList F.elems (fun a =>
      (match F.decEq a F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) *
        (Int.ofNat (q F) * Int.ofNat (q F) * (Int.ofNat (q F) - 1))) =
      (Int.ofNat (q F) * Int.ofNat (q F) * (Int.ofNat (q F) - 1)) *
      sumList F.elems (fun a => match F.decEq a F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) := by
    rw [← sumList_mul_left]
    exact sumList_congr F.elems (fun a _ => Int.mul_comm _ _)
  let _ : DecidableEq F.Carrier := F.decEq
  have h1s : ∀ f : F.Carrier → Int, f F.zero = 1 → (∀ a, a ≠ F.zero → f a = 0) → sumList F.elems f = 1 := by
    intro f h0 hne
    have hc : sumList F.elems f = sumList F.elems (fun a => if a = F.zero then (1 : Int) else 0) :=
      sumList_congr F.elems (fun a _ => by
        cases F.decEq a F.zero with
        | isTrue h => subst h; simp [h0]
        | isFalse h => simp [hne a h, h])
    rw [hc]
    exact sumList_single F.elems F.elems_nodup F.zero (F.elems_complete F.zero)
  rw [hm1, hm2]
  have heq1 : sumList F.elems (fun a => match F.decEq a F.zero with | isTrue _ => (1 : Int) | isFalse _ => 0) = 1 :=
    h1s _ (by cases F.decEq F.zero F.zero with | isTrue _ => rfl | isFalse h => exact False.elim (h rfl))
          (fun a ha => by cases F.decEq a F.zero with | isTrue h => exact False.elim (ha h) | isFalse _ => rfl)
  have heq2 : sumList F.elems (fun a => match F.decEq a F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) = Int.ofNat (q F) - 1 :=
    sum_ne_single F F.zero _
          (by cases F.decEq F.zero F.zero with | isTrue _ => rfl | isFalse h => exact False.elim (h rfl))
          (fun a ha => by cases F.decEq a F.zero with | isTrue h => exact False.elim (ha h) | isFalse _ => rfl)
  have hadd_eq : ∀ a1 a2 b1 b2 : Int, a1 = a2 → b1 = b2 → a1 + b1 = a2 + b2 := fun _ _ _ _ ha hb => by rw [ha, hb]
  refine (hadd_eq _ _ _ _
    (congrArg (((Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * Int.ofNat (q F)) * ·)
      ((sumList_congr F.elems (fun a _ => by cases F.decEq a F.zero <;> rfl)).trans heq1))
    (congrArg ((Int.ofNat (q F) * Int.ofNat (q F) * (Int.ofNat (q F) - 1)) * ·)
      ((sumList_congr F.elems (fun a _ => by cases F.decEq a F.zero <;> rfl)).trans heq2))).trans ?_
  rw [Int.mul_one]
  have halg : ∀ x : Int, (x - 1) * (x - 1) * x + x * x * (x - 1) * (x - 1) =
      x * (x - 1) * (x - 1) * (x + 1) := by
    intro x
    have e1 : (x - 1) * (x - 1) * x = x * (x - 1) * (x - 1) * 1 := by
      rw [Int.mul_one, Int.mul_comm ((x - 1) * (x - 1)) x, Int.mul_assoc]
    have e2 : x * x * (x - 1) * (x - 1) = x * (x - 1) * (x - 1) * x := by
      calc x * x * (x - 1) * (x - 1)
          = x * (x * (x - 1)) * (x - 1) := by rw [Int.mul_assoc x x (x - 1)]
        _ = x * ((x - 1) * x) * (x - 1) := by rw [Int.mul_comm x (x - 1)]
        _ = x * (x - 1) * x * (x - 1) := by rw [← Int.mul_assoc x (x - 1) x]
        _ = x * (x - 1) * (x * (x - 1)) := by rw [Int.mul_assoc (x * (x - 1)) x (x - 1)]
        _ = x * (x - 1) * ((x - 1) * x) := by rw [Int.mul_comm x (x - 1)]
        _ = x * (x - 1) * (x - 1) * x := by rw [← Int.mul_assoc (x * (x - 1)) (x - 1) x]
    rw [e1, e2, ← Int.mul_add, Int.add_comm 1 x]
  exact halg (Int.ofNat (q F))

private lemma gl2Order_pos (F : FinField) : 0 < gl2Order F := by
  rw [gl2Order_formula]
  have hq : (2 : Int) ≤ Int.ofNat (q F) := Int.ofNat_le.mpr (f_q_ge_two F)
  have h1 : (0 : Int) < Int.ofNat (q F) := by omega
  have h2 : (0 : Int) < Int.ofNat (q F) - 1 := by omega
  have h3 : (0 : Int) < Int.ofNat (q F) + 1 := by omega
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos h1 h2) h2) h3

/-! ## Section 3: Action on $\mathbb{P}^1(F)$ and Bruhat 2-Transitivity -/

private def vecOfP1 (F : FinField) : P1 F → F.Carrier × F.Carrier
  | P1.pt u => (u, F.one)
  | P1.inf => (F.one, F.zero)

private def projP1 (F : FinField) (v : F.Carrier × F.Carrier) : P1 F :=
  match F.decEq v.2 F.zero with
  | isTrue _ => P1.inf
  | isFalse _ => P1.pt (F.mul v.1 (F.inv v.2))

private def matVec (F : FinField) (g : GL2 F) (v : F.Carrier × F.Carrier) : F.Carrier × F.Carrier :=
  (F.add (F.mul g.a v.1) (F.mul g.b v.2), F.add (F.mul g.c v.1) (F.mul g.d v.2))

private def scaleVec (F : FinField) (s : F.Carrier) (v : F.Carrier × F.Carrier) : F.Carrier × F.Carrier :=
  (F.mul s v.1, F.mul s v.2)

private lemma gl2ActP1_eq_proj (F : FinField) (g : GL2 F) (L : P1 F) :
    gl2ActP1 F g L = projP1 F (matVec F g (vecOfP1 F L)) := by
  cases L with
  | inf =>
    dsimp only [gl2ActP1, projP1, matVec, vecOfP1]
    rw [f_mul_one, f_mul_zero, f_add_zero, f_mul_one, f_mul_zero, f_add_zero]
    cases F.decEq g.c F.zero <;> rfl
  | pt u =>
    dsimp only [gl2ActP1, projP1, matVec, vecOfP1]
    rw [f_mul_one, f_mul_one]
    cases F.decEq (F.add (F.mul g.c u) g.d) F.zero <;> rfl

private lemma matVec_one (F : FinField) (v : F.Carrier × F.Carrier) :
    matVec F (gl2One F) v = v := by
  cases v with | mk x y =>
  dsimp only [matVec, gl2One]
  rw [F.one_mul, f_zero_mul, f_add_zero, f_zero_mul, F.one_mul, F.zero_add]

private lemma matVec_mul (F : FinField) (g h : GL2 F) (v : F.Carrier × F.Carrier) :
    matVec F (gl2Mul F g h) v = matVec F g (matVec F h v) := by
  cases v with | mk x y =>
  dsimp only [matVec, gl2Mul]
  apply Prod.ext <;>
    simp only [F.left_distrib, f_right_distrib, F.mul_assoc] <;>
    exact f_add_four F _ _ _ _

private lemma matVec_scale_eq (F : FinField) (g : GL2 F) (s : F.Carrier) (v : F.Carrier × F.Carrier) :
    matVec F g (scaleVec F s v) = scaleVec F s (matVec F g v) := by
  cases v with | mk x y =>
  dsimp only [matVec, scaleVec]
  have sw : ∀ p q : F.Carrier, F.mul p (F.mul s q) = F.mul s (F.mul p q) := fun p q => by
    rw [← F.mul_assoc, F.mul_comm p s, F.mul_assoc]
  apply Prod.ext
  · dsimp only; rw [F.left_distrib, sw, sw]
  · dsimp only; rw [F.left_distrib, sw, sw]

private lemma projP1_scale (F : FinField) {s : F.Carrier} (hs : s ≠ F.zero)
    (v : F.Carrier × F.Carrier) :
    projP1 F (scaleVec F s v) = projP1 F v := by
  cases v with | mk x y =>
  dsimp only [projP1, scaleVec]
  cases hy : F.decEq y F.zero with
  | isTrue hy0 =>
    subst hy0
    rw [f_mul_zero]
    cases F.decEq F.zero F.zero with
    | isTrue _ => rfl
    | isFalse h => exact False.elim (h rfl)
  | isFalse hyne =>
    have hsy := f_mul_ne_zero F hs hyne
    cases h1 : F.decEq (F.mul s y) F.zero with
    | isTrue h => exact False.elim (hsy h)
    | isFalse _ =>
      rw [f_inv_mul F hs hyne, F.mul_assoc, ← F.mul_assoc x, F.mul_comm x (F.inv s),
          F.mul_assoc (F.inv s), ← F.mul_assoc s (F.inv s), F.mul_inv_cancel s hs, F.one_mul]

private lemma vecOfP1_ne_zero (F : FinField) (L : P1 F) :
    (vecOfP1 F L).1 ≠ F.zero ∨ (vecOfP1 F L).2 ≠ F.zero := by
  cases L with
  | inf => exact Or.inl F.zero_ne_one.symm
  | pt _ => exact Or.inr F.zero_ne_one.symm

private lemma matVec_ne_zero (F : FinField) (g : GL2 F) (v : F.Carrier × F.Carrier)
    (hv : v.1 ≠ F.zero ∨ v.2 ≠ F.zero) :
    (matVec F g v).1 ≠ F.zero ∨ (matVec F g v).2 ≠ F.zero := by
  cases F.decEq (matVec F g v).1 F.zero with
  | isFalse h1 => exact Or.inl h1
  | isTrue h1 =>
    cases F.decEq (matVec F g v).2 F.zero with
    | isFalse h2 => exact Or.inr h2
    | isTrue h2 =>
      have hmv : matVec F g v = (F.zero, F.zero) := Prod.ext h1 h2
      have hback : v = (F.zero, F.zero) := by
        have h3 := congrArg (matVec F (gl2Inv F g)) hmv
        rw [← matVec_mul, gl2Mul_inv_left, matVec_one] at h3
        dsimp only [matVec] at h3
        rw [f_mul_zero, f_mul_zero, F.zero_add, f_mul_zero, f_mul_zero, F.zero_add] at h3
        exact h3
      cases hv with
      | inl h => exact False.elim (h (congrArg Prod.fst hback))
      | inr h => exact False.elim (h (congrArg Prod.snd hback))

private lemma vecOfP1_projP1 (F : FinField) (v : F.Carrier × F.Carrier)
    (hv : v.1 ≠ F.zero ∨ v.2 ≠ F.zero) :
    ∃ s : F.Carrier, s ≠ F.zero ∧ v = scaleVec F s (vecOfP1 F (projP1 F v)) := by
  cases v with | mk x y =>
  dsimp only [projP1]
  cases hy : F.decEq y F.zero with
  | isTrue hy0 =>
    subst hy0
    have hx : x ≠ F.zero := by
      cases hv with
      | inl h => exact h
      | inr h => exact False.elim (h rfl)
    refine ⟨x, hx, ?_⟩
    dsimp only [vecOfP1, scaleVec]
    rw [f_mul_one, f_mul_zero]
  | isFalse hyne =>
    refine ⟨y, hyne, ?_⟩
    dsimp only [vecOfP1, scaleVec]
    rw [f_mul_one, ← F.mul_assoc, F.mul_comm y x, F.mul_assoc,
        F.mul_inv_cancel y hyne, f_mul_one]

private lemma gl2ActP1_one (F : FinField) (L : P1 F) :
    gl2ActP1 F (gl2One F) L = L := by
  rw [gl2ActP1_eq_proj, matVec_one]
  cases L with
  | inf =>
    dsimp only [projP1, vecOfP1]
    cases F.decEq F.zero F.zero with
    | isTrue _ => rfl
    | isFalse h => exact False.elim (h rfl)
  | pt u =>
    dsimp only [projP1, vecOfP1]
    cases h1 : F.decEq F.one F.zero with
    | isTrue h => exact False.elim (F.zero_ne_one h.symm)
    | isFalse _ =>
      have hinv1 : F.inv F.one = F.one := by
        have := F.mul_inv_cancel F.one F.zero_ne_one.symm
        rw [F.one_mul] at this
        exact this
      rw [hinv1, f_mul_one]

private lemma gl2ActP1_mul (F : FinField) (g h : GL2 F) (L : P1 F) :
    gl2ActP1 F (gl2Mul F g h) L = gl2ActP1 F g (gl2ActP1 F h L) := by
  rw [gl2ActP1_eq_proj, gl2ActP1_eq_proj, gl2ActP1_eq_proj, matVec_mul]
  have hne := matVec_ne_zero F h (vecOfP1 F L) (vecOfP1_ne_zero F L)
  rcases vecOfP1_projP1 F (matVec F h (vecOfP1 F L)) hne with ⟨s, hs, hsc⟩
  have h1 := congrArg (fun v => projP1 F (matVec F g v)) hsc
  rw [h1, matVec_scale_eq, projP1_scale F hs]

private lemma gl2ActP1_inv_left (F : FinField) (g : GL2 F) (L : P1 F) :
    gl2ActP1 F (gl2Inv F g) (gl2ActP1 F g L) = L := by
  rw [← gl2ActP1_mul, gl2Mul_inv_left, gl2ActP1_one]

private lemma gl2ActP1_inv_right (F : FinField) (g : GL2 F) (L : P1 F) :
    gl2ActP1 F g (gl2ActP1 F (gl2Inv F g) L) = L := by
  rw [← gl2ActP1_mul, gl2Mul_inv_right, gl2ActP1_one]

private lemma gl2ActP1_inj (F : FinField) (g : GL2 F) {L1 L2 : P1 F}
    (h : gl2ActP1 F g L1 = gl2ActP1 F g L2) : L1 = L2 := by
  have := congrArg (gl2ActP1 F (gl2Inv F g)) h
  rw [gl2ActP1_inv_left, gl2ActP1_inv_left] at this
  exact this

private lemma bruhat_from_std (F : FinField) (L1 L2 : P1 F) (hne : L1 ≠ L2) :
    ∃ g : GL2 F, gl2ActP1 F g P1.inf = L1 ∧ gl2ActP1 F g (P1.pt F.zero) = L2 := by
  let v1 := vecOfP1 F L1
  let v2 := vecOfP1 F L2
  have hdet : det2 F v1.1 v2.1 v1.2 v2.2 ≠ F.zero := by
    cases L1 with
    | inf =>
      cases L2 with
      | inf => exact False.elim (hne rfl)
      | pt u2 =>
        dsimp only [v1, v2, vecOfP1, det2]
        rw [F.one_mul, f_mul_zero, f_neg_zero, f_add_zero]
        exact F.zero_ne_one.symm
    | pt u1 =>
      cases L2 with
      | inf =>
        dsimp only [v1, v2, vecOfP1, det2]
        rw [f_mul_zero, F.zero_add, F.one_mul]
        intro h
        have h1 := congrArg F.neg h
        rw [f_neg_neg, f_neg_zero] at h1
        exact F.zero_ne_one h1.symm
      | pt u2 =>
        dsimp only [v1, v2, vecOfP1, det2]
        rw [f_mul_one, f_mul_one]
        intro h
        have hu : u1 = u2 := (f_sub_eq_zero_iff F u1 u2).mp h
        exact hne (congrArg P1.pt hu)
  let g : GL2 F := ⟨v1.1, v2.1, v1.2, v2.2, hdet⟩
  refine ⟨g, ?_, ?_⟩
  · rw [gl2ActP1_eq_proj]
    have hm : matVec F g (vecOfP1 F P1.inf) = v1 := by
      dsimp only [matVec, vecOfP1, g]
      rw [f_mul_one, f_mul_zero, f_add_zero, f_mul_one, f_mul_zero, f_add_zero]
    rw [hm]
    have := gl2ActP1_one F L1
    rw [gl2ActP1_eq_proj, matVec_one] at this
    exact this
  · rw [gl2ActP1_eq_proj]
    have hm : matVec F g (vecOfP1 F (P1.pt F.zero)) = v2 := by
      dsimp only [matVec, vecOfP1, g]
      rw [f_mul_zero, F.zero_add, f_mul_one, f_mul_zero, F.zero_add, f_mul_one]
    rw [hm]
    have := gl2ActP1_one F L2
    rw [gl2ActP1_eq_proj, matVec_one] at this
    exact this

private lemma bruhat_2trans (F : FinField) (L1 L2 M1 M2 : P1 F)
    (hL : inRelPos F WeylElt.s L1 L2) (hM : inRelPos F WeylElt.s M1 M2) :
    ∃ g : GL2 F, gl2ActP1 F g L1 = M1 ∧ gl2ActP1 F g L2 = M2 := by
  rcases bruhat_from_std F L1 L2 hL with ⟨g1, hg1a, hg1b⟩
  rcases bruhat_from_std F M1 M2 hM with ⟨g2, hg2a, hg2b⟩
  refine ⟨gl2Mul F g2 (gl2Inv F g1), ?_, ?_⟩
  · rw [gl2ActP1_mul, ← hg1a, gl2ActP1_inv_left, hg2a]
  · rw [gl2ActP1_mul, ← hg1b, gl2ActP1_inv_left, hg2b]

private lemma p1_exists_ne (F : FinField) (L : P1 F) : ∃ L' : P1 F, L ≠ L' := by
  cases L with
  | inf => exact ⟨P1.pt F.zero, by intro h; cases h⟩
  | pt _ => exact ⟨P1.inf, by intro h; cases h⟩

private lemma bruhat_1trans (F : FinField) (L1 L2 : P1 F) :
    ∃ g : GL2 F, gl2ActP1 F g L1 = L2 := by
  rcases p1_exists_ne F L1 with ⟨L1', h1⟩
  rcases p1_exists_ne F L2 with ⟨L2', h2⟩
  rcases bruhat_2trans F L1 L1' L2 L2' h1 h2 with ⟨g, hg, _⟩
  exact ⟨g, hg⟩

/-! ## Section 4: $\mathbb{P}^1(F)$ Enumeration, Steinberg Representation, and Trace Identity -/

private lemma p1Elems_nodup (F : FinField) : (p1Elems F).Nodup := by
  unfold p1Elems
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro h
    rcases List.mem_map.mp h with ⟨_, _, h2⟩
    cases h2
  · exact nodup_map_inj (fun _ _ h => by injection h) F.elems_nodup

private lemma p1Elems_complete (F : FinField) (L : P1 F) : L ∈ p1Elems F := by
  unfold p1Elems
  cases L with
  | inf => exact List.mem_cons_self ..
  | pt u => exact List.mem_cons_of_mem P1.inf (List.mem_map_of_mem (F.elems_complete u))

private lemma p1Elems_length (F : FinField) : (p1Elems F).length = q F + 1 := by
  unfold p1Elems q
  simp only [List.length_cons, List.length_map]

private lemma p1Sum_gl2ActFun (F : FinField) (g : GL2 F) (φ : P1 F → Int) :
    p1Sum F (gl2ActFun F g φ) = p1Sum F φ := by
  unfold p1Sum gl2ActFun
  let _ : DecidableEq (P1 F) := p1DecEq F
  exact sumList_bij (p1Elems F) (p1Elems F) (p1Elems_nodup F) (p1Elems_nodup F)
    (gl2ActP1 F (gl2Inv F g)) (gl2ActP1 F g)
    (gl2ActP1_inv_right F g) (gl2ActP1_inv_left F g)
    (p1Elems_complete F) (p1Elems_complete F) φ

private lemma p1Sum_steinbergBasis (F : FinField) (u : F.Carrier) :
    p1Sum F (steinbergBasis F u) = 0 := by
  unfold p1Sum p1Elems
  change sumList (P1.inf :: F.elems.map P1.pt) (steinbergBasis F u) = 0
  rw [sumList_cons, sumList_map]
  have hinf : steinbergBasis F u P1.inf = -1 := by
    unfold steinbergBasis
    simp only [p1DecEq]
    rfl
  rw [hinf]
  let _ : DecidableEq F.Carrier := F.decEq
  have hpts : sumList F.elems (fun v => steinbergBasis F u (P1.pt v)) = 1 := by
    have hc : sumList F.elems (fun v => steinbergBasis F u (P1.pt v)) =
        sumList F.elems (fun v => if v = u then (1 : Int) else 0) := by
      refine sumList_congr F.elems (fun v _ => ?_)
      unfold steinbergBasis
      simp only [p1DecEq]
      cases hvu : F.decEq v u with
      | isTrue h => simp [h]
      | isFalse h => simp [h]
    rw [hc]
    exact sumList_single F.elems F.elems_nodup u (F.elems_complete u)
  rw [hpts]
  rfl

private lemma lusztigFiberCount_id_eq_sum (F : FinField) (g : GL2 F) :
    lusztigFiberCount F WeylElt.id g =
    sumList (p1Elems F) (fun L => match p1DecEq F L (gl2ActP1 F g L) with | isTrue _ => 1 | isFalse _ => 0) := by
  unfold lusztigFiberCount
  rw [sumList_filter_ind]
  refine sumList_congr (p1Elems F) (fun L _ => ?_)
  cases h : p1DecEq F L (gl2ActP1 F g L) with
  | isTrue _ => simp [inRelPosDec, h]
  | isFalse _ => simp [inRelPosDec, h]

private lemma steinbergTrace_eq_chiSt (F : FinField) (g : GL2 F) :
    steinbergTrace F g = chiSt F g := by
  unfold steinbergTrace chiSt
  change sumList F.elems (fun u => gl2ActFun F g (steinbergBasis F u) (P1.pt u)) =
    lusztigFiberCount F WeylElt.id g - 1
  have hterm : ∀ u : F.Carrier,
      gl2ActFun F g (steinbergBasis F u) (P1.pt u) =
      (match p1DecEq F (P1.pt u) (gl2ActP1 F g (P1.pt u)) with | isTrue _ => (1 : Int) | isFalse _ => 0) -
      (match p1DecEq F (P1.pt u) (gl2ActP1 F g P1.inf) with | isTrue _ => (1 : Int) | isFalse _ => 0) := by
    intro u
    unfold gl2ActFun steinbergBasis
    have h1 : (gl2ActP1 F (gl2Inv F g) (P1.pt u) = P1.pt u) ↔ (P1.pt u = gl2ActP1 F g (P1.pt u)) := by
      constructor
      · intro h; have := congrArg (gl2ActP1 F g) h; rw [gl2ActP1_inv_right] at this; exact this
      · intro h; have := congrArg (gl2ActP1 F (gl2Inv F g)) h; rw [gl2ActP1_inv_left] at this; exact this
    have h2 : (gl2ActP1 F (gl2Inv F g) (P1.pt u) = P1.inf) ↔ (P1.pt u = gl2ActP1 F g P1.inf) := by
      constructor
      · intro h; have := congrArg (gl2ActP1 F g) h; rw [gl2ActP1_inv_right] at this; exact this
      · intro h; have := congrArg (gl2ActP1 F (gl2Inv F g)) h; rw [gl2ActP1_inv_left] at this; exact this
    congr 1
    · cases p1DecEq F (gl2ActP1 F (gl2Inv F g) (P1.pt u)) (P1.pt u) <;>
        cases p1DecEq F (P1.pt u) (gl2ActP1 F g (P1.pt u)) <;>
        first | rfl | (rename_i ha hb; exact False.elim (hb (h1.mp ha))) |
                (rename_i ha hb; exact False.elim (ha (h1.mpr hb)))
    · cases p1DecEq F (gl2ActP1 F (gl2Inv F g) (P1.pt u)) P1.inf <;>
        cases p1DecEq F (P1.pt u) (gl2ActP1 F g P1.inf) <;>
        first | rfl | (rename_i ha hb; exact False.elim (hb (h2.mp ha))) |
                (rename_i ha hb; exact False.elim (ha (h2.mpr hb)))
  rw [sumList_congr F.elems (fun u _ => hterm u), sumList_sub]
  rw [lusztigFiberCount_id_eq_sum]
  unfold p1Elems
  rw [sumList_cons, sumList_map]
  let _ : DecidableEq (P1 F) := p1DecEq F
  let _ : DecidableEq F.Carrier := F.decEq
  have haux : ∀ (pinf : P1 F) (fi : Int) (fp : F.Carrier → Int),
      fi = (if P1.inf = pinf then 1 else 0) →
      (∀ u, fp u = if P1.pt u = pinf then 1 else 0) →
      fi + sumList F.elems fp = 1 := by
    intro pinf fi fp hfi hfp
    cases pinf with
    | inf =>
      have h1 : fi = 1 := by rw [hfi, if_pos rfl]
      have h2 : sumList F.elems fp = 0 := by
        have hc : sumList F.elems fp = sumList F.elems (fun _ => 0) :=
          sumList_congr F.elems (fun u _ => by rw [hfp u, if_neg (fun h => by cases h)])
        rw [hc, sumList_const, Int.mul_zero]
      rw [h1, h2]; rfl
    | pt u0 =>
      have h1 : fi = 0 := by rw [hfi, if_neg (fun h => by cases h)]
      have h2 : sumList F.elems fp = 1 := by
        have hc : sumList F.elems fp = sumList F.elems (fun u => if u = u0 then (1 : Int) else 0) :=
          sumList_congr F.elems (fun u _ => by
            rw [hfp u]
            cases F.decEq u u0 with
            | isTrue hu => subst hu; rw [if_pos rfl, if_pos rfl]
            | isFalse hu =>
              have hne : P1.pt u ≠ P1.pt u0 := fun heq => hu (by injection heq)
              rw [if_neg hne, if_neg hu])
        rw [hc]
        exact sumList_single F.elems F.elems_nodup u0 (F.elems_complete u0)
      rw [h1, h2]; rfl
  have h1 := haux (gl2ActP1 F g P1.inf)
    (match p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with | isTrue _ => (1 : Int) | isFalse _ => 0)
    (fun u => match p1DecEq F (P1.pt u) (gl2ActP1 F g P1.inf) with | isTrue _ => (1 : Int) | isFalse _ => 0)
    (by cases p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with | isTrue h => rw [if_pos h] | isFalse h => rw [if_neg h])
    (fun u => by cases p1DecEq F (P1.pt u) (gl2ActP1 F g P1.inf) with | isTrue h => rw [if_pos h] | isFalse h => rw [if_neg h])
  have hsub : sumList F.elems (fun u => match p1DecEq F (P1.pt u) (gl2ActP1 F g (P1.pt u)) with | isTrue _ => (1 : Int) | isFalse _ => 0) -
      sumList F.elems (fun u => match p1DecEq F (P1.pt u) (gl2ActP1 F g P1.inf) with | isTrue _ => (1 : Int) | isFalse _ => 0) =
      (match p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with | isTrue _ => (1 : Int) | isFalse _ => 0) +
      sumList F.elems (fun u => match p1DecEq F (P1.pt u) (gl2ActP1 F g (P1.pt u)) with | isTrue _ => (1 : Int) | isFalse _ => 0) - 1 := by
    omega
  have hcongr_sub : ∀ a1 a2 b1 b2 : Int, a1 = a2 → b1 = b2 → a1 - b1 = a2 - b2 := fun _ _ _ _ ha hb => by rw [ha, hb]
  have hcongr_add : ∀ a1 a2 b1 b2 : Int, a1 = a2 → b1 = b2 → a1 + b1 = a2 + b2 := fun _ _ _ _ ha hb => by rw [ha, hb]
  refine (hcongr_sub _ _ _ _
    (sumList_congr F.elems (fun u _ => by cases p1DecEq F (P1.pt u) (gl2ActP1 F g (P1.pt u)) <;> rfl))
    (sumList_congr F.elems (fun u _ => by cases p1DecEq F (P1.pt u) (gl2ActP1 F g P1.inf) <;> rfl))).trans (hsub.trans ?_)
  exact hcongr_sub _ _ _ _
    (hcongr_add _ _ _ _
      (by cases p1DecEq F P1.inf (gl2ActP1 F g P1.inf) <;> rfl)
      (sumList_congr F.elems (fun u _ => by cases p1DecEq F (P1.pt u) (gl2ActP1 F g (P1.pt u)) <;> rfl)))
    rfl

/-! ## Section 5: Lusztig's $K_s = q[\mathrm{Triv}] - [\mathrm{St}]$, Excision, and Conjugacy Invariance -/

private lemma excision_identity (F : FinField) (g : GL2 F) :
    lusztigFiberCount F WeylElt.id g + lusztigFiberCount F WeylElt.s g =
    (Int.ofNat (q F) + 1) * chiTriv F g := by
  unfold lusztigFiberCount chiTriv
  rw [Int.mul_one]
  let p : P1 F → Bool := fun L =>
    match inRelPosDec F WeylElt.id L (gl2ActP1 F g L) with
    | isTrue _ => true
    | isFalse _ => false
  have hlen := filter_length_compl (p1Elems F) p
  rw [p1Elems_length] at hlen
  have hadd : Int.ofNat ((p1Elems F).filter p).length + Int.ofNat ((p1Elems F).filter (fun L => !(p L))).length =
      Int.ofNat (q F) + 1 := by
    rw [← int_ofNat_add, hlen, int_ofNat_add]; rfl
  have hadd_eq : ∀ a1 a2 b1 b2 : Int, a1 = a2 → b1 = b2 → a1 + b1 = a2 + b2 := fun _ _ _ _ ha hb => by rw [ha, hb]
  refine (hadd_eq _ _ _ _
    (congrArg Int.ofNat (congrArg List.length (congrArg (fun q => (p1Elems F).filter q) (funext fun L => by
      dsimp only [p]; cases inRelPosDec F WeylElt.id L (gl2ActP1 F g L) <;> rfl))))
    (congrArg Int.ofNat (congrArg List.length (congrArg (fun q => (p1Elems F).filter q) (funext fun L => by
      dsimp only [p, inRelPosDec]; cases p1DecEq F L (gl2ActP1 F g L) <;> rfl))))).trans hadd

private lemma lusztig_id_decomp (F : FinField) (g : GL2 F) :
    lusztigFiberCount F WeylElt.id g = chiTriv F g + chiSt F g := by
  unfold chiTriv chiSt
  omega

private lemma lusztig_s_decomp (F : FinField) (g : GL2 F) :
    lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) * chiTriv F g - chiSt F g := by
  have hexc := excision_identity F g
  have hid := lusztig_id_decomp F g
  unfold chiTriv at hexc hid ⊢
  omega

private lemma lusztigFiberCount_conj (F : FinField) (w : WeylElt) (h g : GL2 F) :
    lusztigFiberCount F w (gl2Conj F h g) = lusztigFiberCount F w g := by
  unfold lusztigFiberCount
  rw [sumList_filter_ind, sumList_filter_ind]
  let _ : DecidableEq (P1 F) := p1DecEq F
  let fConj : P1 F → Int := fun L =>
    if (match inRelPosDec F w L (gl2ActP1 F (gl2Conj F h g) L) with
        | isTrue _ => true | isFalse _ => false) = true then (1 : Int) else 0
  have hbij := sumList_bij (p1Elems F) (p1Elems F) (p1Elems_nodup F) (p1Elems_nodup F)
    (gl2ActP1 F h) (gl2ActP1 F (gl2Inv F h))
    (gl2ActP1_inv_left F h) (gl2ActP1_inv_right F h)
    (p1Elems_complete F) (p1Elems_complete F) fConj
  refine (sumList_congr (p1Elems F) (fun L _ => by
    dsimp only [fConj]; cases inRelPosDec F w L (gl2ActP1 F (gl2Conj F h g) L) <;> rfl)).trans (hbij.symm.trans ?_)
  refine sumList_congr (p1Elems F) (fun L _ => ?_)
  dsimp only [fConj]
  have hact : gl2ActP1 F (gl2Conj F h g) (gl2ActP1 F h L) = gl2ActP1 F h (gl2ActP1 F g L) := by
    unfold gl2Conj
    rw [gl2ActP1_mul, gl2ActP1_inv_left, gl2ActP1_mul]
  have hiff : inRelPos F w (gl2ActP1 F h L) (gl2ActP1 F (gl2Conj F h g) (gl2ActP1 F h L)) ↔
      inRelPos F w L (gl2ActP1 F g L) := by
    rw [hact]
    cases w with
    | id =>
      exact ⟨gl2ActP1_inj F h, fun heq => congrArg (gl2ActP1 F h) heq⟩
    | s =>
      exact ⟨fun hne heq => hne (congrArg (gl2ActP1 F h) heq),
             fun hne heq => hne (gl2ActP1_inj F h heq)⟩
  cases inRelPosDec F w (gl2ActP1 F h L) (gl2ActP1 F (gl2Conj F h g) (gl2ActP1 F h L)) <;>
    cases inRelPosDec F w L (gl2ActP1 F g L) <;>
    first | rfl | (rename_i ha hb; exact False.elim (hb (hiff.mp ha))) |
            (rename_i ha hb; exact False.elim (ha (hiff.mpr hb)))

private lemma chiSt_conj (F : FinField) (h g : GL2 F) :
    chiSt F (gl2Conj F h g) = chiSt F g := by
  unfold chiSt
  rw [lusztigFiberCount_conj]

/-! ## Section 6: Exhaustive 4-Type Conjugacy Class Table of $\mathrm{GL}_2(\mathbb{F}_q)$ -/

private lemma fix_iff_eigenvec (F : FinField) (g : GL2 F) (L : P1 F) :
    gl2ActP1 F g L = L ↔
    ∃ lam : F.Carrier, matVec F g (vecOfP1 F L) = scaleVec F lam (vecOfP1 F L) := by
  constructor
  · intro hfix
    rw [gl2ActP1_eq_proj] at hfix
    have hne := matVec_ne_zero F g (vecOfP1 F L) (vecOfP1_ne_zero F L)
    rcases vecOfP1_projP1 F (matVec F g (vecOfP1 F L)) hne with ⟨lam, _, hsc⟩
    rw [hfix] at hsc
    exact ⟨lam, hsc⟩
  · rintro ⟨lam, hsc⟩
    have hlam : lam ≠ F.zero := by
      intro h0
      subst h0
      have hmv : matVec F g (vecOfP1 F L) = (F.zero, F.zero) := by
        rw [hsc]; dsimp only [scaleVec]; rw [f_zero_mul, f_zero_mul]
      cases matVec_ne_zero F g (vecOfP1 F L) (vecOfP1_ne_zero F L) with
      | inl h => exact h (congrArg Prod.fst hmv)
      | inr h => exact h (congrArg Prod.snd hmv)
    rw [gl2ActP1_eq_proj, hsc, projP1_scale F hlam]
    have := gl2ActP1_one F L
    rw [gl2ActP1_eq_proj, matVec_one] at this
    exact this

private lemma eigenvec_gives_root (F : FinField) (g : GL2 F) (v : F.Carrier × F.Carrier)
    (hv : v.1 ≠ F.zero ∨ v.2 ≠ F.zero) (lam : F.Carrier)
    (heig : matVec F g v = scaleVec F lam v) :
    charPolyEval F g lam = F.zero := by
  cases v with | mk x y =>
  have h1 : F.add (F.mul g.a x) (F.mul g.b y) = F.mul lam x := congrArg Prod.fst heig
  have h2 : F.add (F.mul g.c x) (F.mul g.d y) = F.mul lam y := congrArg Prod.snd heig
  have e1 : F.add (F.mul (F.add g.a (F.neg lam)) x) (F.mul g.b y) = F.zero := by
    rw [f_right_distrib, f_neg_mul, F.add_assoc, F.add_comm (F.neg (F.mul lam x)),
        ← F.add_assoc, h1, f_add_right_neg]
  have e2 : F.add (F.mul g.c x) (F.mul (F.add g.d (F.neg lam)) y) = F.zero := by
    rw [f_right_distrib, f_neg_mul, F.add_comm (F.mul g.d y), ← F.add_assoc,
        F.add_comm (F.mul g.c x), F.add_assoc, h2, F.add_left_neg]
  have hcp : charPolyEval F g lam =
      F.add (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) (F.neg (F.mul g.b g.c)) := by
    unfold charPolyEval det2
    have h1 : F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam)) =
        F.add (F.add (F.mul g.a g.d) (F.neg (F.mul lam g.a))) (F.add (F.neg (F.mul lam g.d)) (F.mul lam lam)) := by
      rw [F.left_distrib, f_right_distrib, f_right_distrib, f_mul_neg, f_neg_mul, f_neg_mul, f_mul_neg, f_neg_neg, F.mul_comm g.a lam, f_add_four, F.add_comm (F.neg (F.mul lam g.d)), ← f_add_four]
    rw [h1, f_right_distrib, f_neg_add, F.mul_comm g.a lam, F.mul_comm g.d lam]
    have hperm : ∀ x1 x2 x3 x4 x5 : F.Carrier,
        F.add (F.add x4 (F.add x2 x3)) (F.add x1 x5) =
        F.add (F.add (F.add x1 x2) (F.add x3 x4)) x5 := by
      intro x1 x2 x3 x4 x5
      rw [F.add_comm (F.add x4 (F.add x2 x3)), F.add_assoc x1 x5, F.add_comm x5, ← F.add_assoc x1 _ x5]
      congr 1
      rw [F.add_comm x4 (F.add x2 x3), F.add_assoc x2 x3 x4, ← F.add_assoc x1 x2]
    exact hperm (F.mul g.a g.d) (F.neg (F.mul lam g.a)) (F.neg (F.mul lam g.d)) (F.mul lam lam) (F.neg (F.mul g.b g.c))
  rw [hcp]
  let A := F.add g.a (F.neg lam)
  let D := F.add g.d (F.neg lam)
  have hx0 : F.mul (F.add (F.mul A D) (F.neg (F.mul g.b g.c))) x = F.zero := by
    rw [f_right_distrib, f_neg_mul, F.mul_assoc, F.mul_comm D x, ← F.mul_assoc,
        F.mul_assoc g.b g.c x,
        (by
          have h := congrArg (F.mul D) e1
          rw [F.left_distrib, f_mul_zero] at h
          have h' := congrArg (F.mul g.b) e2
          rw [F.left_distrib, f_mul_zero] at h'
          have hd : F.mul D (F.mul A x) = F.neg (F.mul D (F.mul g.b y)) := by
            have := congrArg (fun t => F.add t (F.neg (F.mul D (F.mul g.b y)))) h
            rw [F.add_assoc, f_add_right_neg, f_add_zero, F.zero_add] at this
            exact this
          have hb : F.mul g.b (F.mul g.c x) = F.neg (F.mul g.b (F.mul D y)) := by
            have := congrArg (fun t => F.add t (F.neg (F.mul g.b (F.mul D y)))) h'
            rw [F.add_assoc, f_add_right_neg, f_add_zero, F.zero_add] at this
            exact this
          have hcm : F.mul D (F.mul g.b y) = F.mul g.b (F.mul D y) := by
            rw [← F.mul_assoc, F.mul_comm D g.b, F.mul_assoc]
          rw [F.mul_comm (F.mul A x) D, hd, hb, hcm, f_neg_neg, F.add_left_neg] :
          F.add (F.mul (F.mul A x) D) (F.neg (F.mul g.b (F.mul g.c x))) = F.zero)]
  have hy0 : F.mul (F.add (F.mul A D) (F.neg (F.mul g.b g.c))) y = F.zero := by
    rw [f_right_distrib, f_neg_mul, F.mul_assoc, F.mul_assoc g.b g.c y]
    have h := congrArg (F.mul A) e2
    rw [F.left_distrib, f_mul_zero] at h
    have h' := congrArg (F.mul g.c) e1
    rw [F.left_distrib, f_mul_zero] at h'
    have ha : F.mul A (F.mul D y) = F.neg (F.mul A (F.mul g.c x)) := by
      have := congrArg (fun t => F.add (F.neg (F.mul A (F.mul g.c x))) t) h
      rw [← F.add_assoc, F.add_left_neg, F.zero_add, f_add_zero] at this
      exact this
    have hc : F.mul g.c (F.mul g.b y) = F.neg (F.mul g.c (F.mul A x)) := by
      have := congrArg (fun t => F.add (F.neg (F.mul g.c (F.mul A x))) t) h'
      rw [← F.add_assoc, F.add_left_neg, F.zero_add, f_add_zero] at this
      exact this
    have hcm : F.mul A (F.mul g.c x) = F.mul g.c (F.mul A x) := by
      rw [← F.mul_assoc, F.mul_comm A g.c, F.mul_assoc]
    have hbc : F.mul g.b (F.mul g.c y) = F.mul g.c (F.mul g.b y) := by
      rw [← F.mul_assoc, F.mul_comm g.b g.c, F.mul_assoc]
    rw [ha, hbc, hc, hcm, f_neg_neg, F.add_left_neg]
  cases hv with
  | inl hx =>
    cases f_mul_eq_zero F hx0 with
    | inl h => exact h
    | inr h => exact False.elim (hx h)
  | inr hy =>
    cases f_mul_eq_zero F hy0 with
    | inl h => exact h
    | inr h => exact False.elim (hy h)

private lemma charPolyEval_factored (F : FinField) (g : GL2 F) (lam : F.Carrier) :
    charPolyEval F g lam =
    F.add (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) (F.neg (F.mul g.b g.c)) := by
  unfold charPolyEval det2
  have h1 : F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam)) =
      F.add (F.add (F.mul g.a g.d) (F.neg (F.mul lam g.a))) (F.add (F.neg (F.mul lam g.d)) (F.mul lam lam)) := by
    rw [F.left_distrib, f_right_distrib, f_right_distrib, f_mul_neg, f_neg_mul, f_neg_mul, f_mul_neg, f_neg_neg, F.mul_comm g.a lam, f_add_four, F.add_comm (F.neg (F.mul lam g.d)), ← f_add_four]
  rw [h1, f_right_distrib, f_neg_add, F.mul_comm g.a lam, F.mul_comm g.d lam]
  have hperm : ∀ x1 x2 x3 x4 x5 : F.Carrier,
      F.add (F.add x4 (F.add x2 x3)) (F.add x1 x5) =
      F.add (F.add (F.add x1 x2) (F.add x3 x4)) x5 := by
    intro x1 x2 x3 x4 x5
    rw [F.add_comm (F.add x4 (F.add x2 x3)), F.add_assoc x1 x5, F.add_comm x5, ← F.add_assoc x1 _ x5]
    congr 1
    rw [F.add_comm x4 (F.add x2 x3), F.add_assoc x2 x3 x4, ← F.add_assoc x1 x2]
  exact hperm (F.mul g.a g.d) (F.neg (F.mul lam g.a)) (F.neg (F.mul lam g.d)) (F.mul lam lam) (F.neg (F.mul g.b g.c))

private def eigenval_of_fix (F : FinField) (g : GL2 F) (L : P1 F) : F.Carrier :=
  match L with
  | P1.inf => g.a
  | P1.pt u => F.add (F.mul g.c u) g.d

private lemma fix_eigenval_spec (F : FinField) (g : GL2 F) (L : P1 F) (hfix : gl2ActP1 F g L = L) :
    matVec F g (vecOfP1 F L) = scaleVec F (eigenval_of_fix F g L) (vecOfP1 F L) ∧
    charPolyEval F g (eigenval_of_fix F g L) = F.zero := by
  rcases (fix_iff_eigenvec F g L).mp hfix with ⟨lam, hsc⟩
  have hlam : lam = eigenval_of_fix F g L := by
    cases L with
    | inf =>
      have h1 := congrArg Prod.fst hsc
      dsimp only [matVec, vecOfP1, scaleVec, eigenval_of_fix] at h1 ⊢
      rw [f_mul_one, f_mul_zero, f_add_zero, f_mul_one] at h1
      exact h1.symm
    | pt u =>
      have h2 := congrArg Prod.snd hsc
      dsimp only [matVec, vecOfP1, scaleVec, eigenval_of_fix] at h2 ⊢
      rw [f_mul_one, f_mul_one] at h2
      exact h2.symm
  subst hlam
  exact ⟨hsc, eigenvec_gives_root F g (vecOfP1 F L) (vecOfP1_ne_zero F L) _ hsc⟩

private lemma nonscalar_unique_eigenline (F : FinField) (g : GL2 F) (hns : ¬ isScalar F g)
    (lam : F.Carrier) (hroot : charPolyEval F g lam = F.zero) :
    ∃ L : P1 F, gl2ActP1 F g L = L ∧ eigenval_of_fix F g L = lam ∧
      ∀ L' : P1 F, gl2ActP1 F g L' = L' → eigenval_of_fix F g L' = lam → L' = L := by
  let A := F.add g.a (F.neg lam)
  let D := F.add g.d (F.neg lam)
  have hdet0 : F.add (F.mul A D) (F.neg (F.mul g.b g.c)) = F.zero := by
    rw [← charPolyEval_factored F g lam]; exact hroot
  have hAD : F.mul A D = F.mul g.b g.c := (f_sub_eq_zero_iff F _ _).mp hdet0
  have hnz : A ≠ F.zero ∨ g.b ≠ F.zero ∨ g.c ≠ F.zero ∨ D ≠ F.zero := by
    cases F.decEq g.b F.zero with
    | isFalse hb => exact Or.inr (Or.inl hb)
    | isTrue hb =>
      cases F.decEq g.c F.zero with
      | isFalse hc => exact Or.inr (Or.inr (Or.inl hc))
      | isTrue hc =>
        cases F.decEq A F.zero with
        | isFalse hA => exact Or.inl hA
        | isTrue hA =>
          cases F.decEq D F.zero with
          | isFalse hD => exact Or.inr (Or.inr (Or.inr hD))
          | isTrue hD =>
            have ha : g.a = lam := (f_sub_eq_zero_iff F g.a lam).mp hA
            have hd : g.d = lam := (f_sub_eq_zero_iff F g.d lam).mp hD
            exact False.elim (hns ⟨hb, hc, ha.trans hd.symm⟩)
  -- Construct a nonzero vector v0 in ker(g - lam*I)
  have hv0 : ∃ v : F.Carrier × F.Carrier, (v.1 ≠ F.zero ∨ v.2 ≠ F.zero) ∧
      matVec F g v = scaleVec F lam v := by
    have mk_eig : ∀ x y : F.Carrier,
        F.add (F.mul A x) (F.mul g.b y) = F.zero →
        F.add (F.mul g.c x) (F.mul D y) = F.zero →
        matVec F g (x, y) = scaleVec F lam (x, y) := by
      intro x y e1 e2
      apply Prod.ext
      · dsimp only [matVec, scaleVec]
        dsimp only [A] at e1
        rw [f_right_distrib, f_neg_mul, F.add_assoc, F.add_comm (F.neg (F.mul lam x)),
            ← F.add_assoc] at e1
        exact (f_sub_eq_zero_iff F _ _).mp e1
      · dsimp only [matVec, scaleVec]
        dsimp only [D] at e2
        rw [f_right_distrib, f_neg_mul, F.add_comm (F.mul g.d y), ← F.add_assoc,
            F.add_comm (F.mul g.c x), F.add_assoc] at e2
        rw [F.add_comm] at e2
        exact (f_sub_eq_zero_iff F _ _).mp e2
    cases hnz with
    | inl hA =>
      refine ⟨(F.neg g.b, A), Or.inr hA, mk_eig (F.neg g.b) A ?_ ?_⟩
      · rw [f_mul_neg, F.mul_comm g.b A, F.add_left_neg]
      · rw [f_mul_neg, F.mul_comm g.c g.b, F.mul_comm D A, hAD, F.add_left_neg]
    | inr h1 =>
      cases h1 with
      | inl hb =>
        refine ⟨(F.neg g.b, A), Or.inl (fun h => hb (by have := congrArg F.neg h; rw [f_neg_neg, f_neg_zero] at this; exact this)), mk_eig (F.neg g.b) A ?_ ?_⟩
        · rw [f_mul_neg, F.mul_comm g.b A, F.add_left_neg]
        · rw [f_mul_neg, F.mul_comm g.c g.b, F.mul_comm D A, hAD, F.add_left_neg]
      | inr h2 =>
        cases h2 with
        | inl hc =>
          refine ⟨(D, F.neg g.c), Or.inr (fun h => hc (by have := congrArg F.neg h; rw [f_neg_neg, f_neg_zero] at this; exact this)), mk_eig D (F.neg g.c) ?_ ?_⟩
          · rw [f_mul_neg, hAD, f_add_right_neg]
          · rw [f_mul_neg, F.mul_comm D g.c, f_add_right_neg]
        | inr hD =>
          refine ⟨(D, F.neg g.c), Or.inl hD, mk_eig D (F.neg g.c) ?_ ?_⟩
          · rw [f_mul_neg, hAD, f_add_right_neg]
          · rw [f_mul_neg, F.mul_comm D g.c, f_add_right_neg]
  rcases hv0 with ⟨v, hv_ne, hv_eig⟩
  rcases vecOfP1_projP1 F v hv_ne with ⟨s, hs, hsc⟩
  let L := projP1 F v
  have hL_eig : matVec F g (vecOfP1 F L) = scaleVec F lam (vecOfP1 F L) := by
    have h1 := hv_eig
    rw [hsc, matVec_scale_eq] at h1
    apply Prod.ext
    · apply f_mul_left_cancel F hs
      have hf := congrArg Prod.fst h1
      dsimp only [scaleVec] at hf ⊢
      rw [← F.mul_assoc, F.mul_comm lam s, F.mul_assoc] at hf
      exact hf
    · apply f_mul_left_cancel F hs
      have hf := congrArg Prod.snd h1
      dsimp only [scaleVec] at hf ⊢
      rw [← F.mul_assoc, F.mul_comm lam s, F.mul_assoc] at hf
      exact hf
  have hL_fix : gl2ActP1 F g L = L := (fix_iff_eigenvec F g L).mpr ⟨lam, hL_eig⟩
  have hL_val : eigenval_of_fix F g L = lam := by
    have h1 := (fix_eigenval_spec F g L hL_fix).1
    rw [hL_eig] at h1
    cases vecOfP1_ne_zero F L with
    | inl hx =>
      have hf := congrArg Prod.fst h1
      dsimp only [scaleVec] at hf
      rw [F.mul_comm lam, F.mul_comm (eigenval_of_fix F g L)] at hf
      exact (f_mul_left_cancel F hx hf).symm
    | inr hy =>
      have hf := congrArg Prod.snd h1
      dsimp only [scaleVec] at hf
      rw [F.mul_comm lam, F.mul_comm (eigenval_of_fix F g L)] at hf
      exact (f_mul_left_cancel F hy hf).symm
  refine ⟨L, hL_fix, hL_val, ?_⟩
  intro L' hfix' hval'
  have hL'_eig := (fix_eigenval_spec F g L' hfix').1
  rw [hval'] at hL'_eig
  -- Two vectors in ker(g - lam*I) with rank 1 must be proportional, so L' = L
  have hcol : ∀ u w : F.Carrier × F.Carrier,
      matVec F g u = scaleVec F lam u →
      matVec F g w = scaleVec F lam w →
      det2 F u.1 w.1 u.2 w.2 = F.zero := by
    intro u w hu hw
    cases u with | mk x1 y1 =>
    cases w with | mk x2 y2 =>
    have eu1 : F.add (F.mul A x1) (F.mul g.b y1) = F.zero := by
      have h := congrArg Prod.fst hu; dsimp only [matVec, scaleVec] at h
      dsimp only [A]; rw [f_right_distrib, f_neg_mul, F.add_assoc, F.add_comm (F.neg _), ← F.add_assoc, h, f_add_right_neg]
    have eu2 : F.add (F.mul g.c x1) (F.mul D y1) = F.zero := by
      have h := congrArg Prod.snd hu; dsimp only [matVec, scaleVec] at h
      dsimp only [D]; rw [f_right_distrib, f_neg_mul, F.add_comm (F.mul g.d y1), ← F.add_assoc, F.add_comm (F.mul g.c x1), F.add_assoc, h, F.add_left_neg]
    have ew1 : F.add (F.mul A x2) (F.mul g.b y2) = F.zero := by
      have h := congrArg Prod.fst hw; dsimp only [matVec, scaleVec] at h
      dsimp only [A]; rw [f_right_distrib, f_neg_mul, F.add_assoc, F.add_comm (F.neg _), ← F.add_assoc, h, f_add_right_neg]
    have ew2 : F.add (F.mul g.c x2) (F.mul D y2) = F.zero := by
      have h := congrArg Prod.snd hw; dsimp only [matVec, scaleVec] at h
      dsimp only [D]; rw [f_right_distrib, f_neg_mul, F.add_comm (F.mul g.d y2), ← F.add_assoc, F.add_comm (F.mul g.c x2), F.add_assoc, h, F.add_left_neg]
    have hkill : ∀ r s : F.Carrier,
        F.add (F.mul r x1) (F.mul s y1) = F.zero →
        F.add (F.mul r x2) (F.mul s y2) = F.zero →
        (r ≠ F.zero ∨ s ≠ F.zero) → det2 F x1 x2 y1 y2 = F.zero := by
      intro r s h1 h2 hrs
      have hr : F.mul r (det2 F x1 x2 y1 y2) = F.zero := by
        unfold det2
        have h1' : F.mul r x1 = F.neg (F.mul s y1) := by
          have := congrArg (fun t => F.add t (F.neg (F.mul s y1))) h1
          rw [F.add_assoc, f_add_right_neg, f_add_zero, F.zero_add] at this; exact this
        have h2' : F.mul r x2 = F.neg (F.mul s y2) := by
          have := congrArg (fun t => F.add t (F.neg (F.mul s y2))) h2
          rw [F.add_assoc, f_add_right_neg, f_add_zero, F.zero_add] at this; exact this
        have t1 : F.mul r (F.mul x1 y2) = F.neg (F.mul s (F.mul y1 y2)) := by
          rw [← F.mul_assoc, h1', f_neg_mul, F.mul_assoc]
        have t2 : F.mul r (F.mul x2 y1) = F.neg (F.mul s (F.mul y1 y2)) := by
          rw [← F.mul_assoc, h2', f_neg_mul, F.mul_assoc, F.mul_comm y2 y1]
        rw [F.left_distrib, f_mul_neg, t1, t2, f_neg_neg, F.add_left_neg]
      have hs' : F.mul s (det2 F x1 x2 y1 y2) = F.zero := by
        unfold det2
        have h1' : F.mul s y1 = F.neg (F.mul r x1) := by
          have := congrArg (fun t => F.add (F.neg (F.mul r x1)) t) h1
          rw [← F.add_assoc, F.add_left_neg, F.zero_add, f_add_zero] at this; exact this
        have h2' : F.mul s y2 = F.neg (F.mul r x2) := by
          have := congrArg (fun t => F.add (F.neg (F.mul r x2)) t) h2
          rw [← F.add_assoc, F.add_left_neg, F.zero_add, f_add_zero] at this; exact this
        have t1 : F.mul s (F.mul x1 y2) = F.neg (F.mul r (F.mul x1 x2)) := by
          rw [← F.mul_assoc, F.mul_comm s x1, F.mul_assoc, h2', f_mul_neg, ← F.mul_assoc, F.mul_comm x1 r, F.mul_assoc]
        have t2 : F.mul s (F.mul x2 y1) = F.neg (F.mul r (F.mul x1 x2)) := by
          rw [← F.mul_assoc, F.mul_comm s x2, F.mul_assoc, h1', f_mul_neg, ← F.mul_assoc, F.mul_comm x2 r, F.mul_assoc, F.mul_comm x2 x1]
        rw [F.left_distrib, f_mul_neg, t1, t2, f_neg_neg, F.add_left_neg]
      cases hrs with
      | inl hrne =>
        cases f_mul_eq_zero F hr with | inl h => exact False.elim (hrne h) | inr h => exact h
      | inr hsne =>
        cases f_mul_eq_zero F hs' with | inl h => exact False.elim (hsne h) | inr h => exact h
    cases hnz with
    | inl hA => exact hkill A g.b eu1 ew1 (Or.inl hA)
    | inr h1 =>
      cases h1 with
      | inl hb => exact hkill A g.b eu1 ew1 (Or.inr hb)
      | inr h2 =>
        cases h2 with
        | inl hc => exact hkill g.c D eu2 ew2 (Or.inl hc)
        | inr hD => exact hkill g.c D eu2 ew2 (Or.inr hD)
  have hd0 := hcol (vecOfP1 F L') (vecOfP1 F L) hL'_eig hL_eig
  cases p1DecEq F L' L with
  | isTrue h => exact h
  | isFalse hne =>
    have hcontra : ∀ A B : P1 F, A ≠ B → det2 F (vecOfP1 F A).1 (vecOfP1 F B).1 (vecOfP1 F A).2 (vecOfP1 F B).2 = F.zero → False := by
      intro A B hAB hd
      cases A with
      | inf =>
        cases B with
        | inf => exact hAB rfl
        | pt u =>
          dsimp only [vecOfP1, det2] at hd
          rw [F.one_mul, f_mul_zero, f_neg_zero, f_add_zero] at hd
          exact F.zero_ne_one hd.symm
      | pt u1 =>
        cases B with
        | inf =>
          dsimp only [vecOfP1, det2] at hd
          rw [f_mul_zero, F.zero_add, F.one_mul] at hd
          have h1 := congrArg F.neg hd
          rw [f_neg_neg, f_neg_zero] at h1
          exact F.zero_ne_one h1.symm
        | pt u2 =>
          dsimp only [vecOfP1, det2] at hd
          rw [f_mul_one, f_mul_one] at hd
          exact hAB (congrArg P1.pt ((f_sub_eq_zero_iff F u1 u2).mp hd))
    exact False.elim (hcontra L' L hne hd0)

private lemma quad_at_most_two_roots (F : FinField) (g : GL2 F)
    {r1 r2 r3 : F.Carrier} (hne : r1 ≠ r2)
    (h1 : charPolyEval F g r1 = F.zero) (h2 : charPolyEval F g r2 = F.zero)
    (h3 : charPolyEval F g r3 = F.zero) : r3 = r1 ∨ r3 = r2 := by
  -- Subtracting charPolyEval at r1 from r2 gives (r2 - r1)(r2 + r1 - (a+d)) = 0, so a+d = r1 + r2
  let tr := F.add g.a g.d
  let dt := det2 F g.a g.b g.c g.d
  have hdiff : ∀ x y, F.add (charPolyEval F g x) (F.neg (charPolyEval F g y)) =
      F.mul (F.add x (F.neg y)) (F.add (F.add x y) (F.neg tr)) := by
    intro x y
    unfold charPolyEval
    dsimp only [tr, dt]
    rw [f_neg_add, f_neg_add, f_neg_neg]
    have hrhs_gen : ∀ t : F.Carrier,
        F.mul (F.add x (F.neg y)) (F.add (F.add x y) (F.neg t)) =
        F.add (F.add (F.mul x x) (F.neg (F.mul t x))) (F.add (F.neg (F.mul y y)) (F.mul t y)) := by
      intro t
      rw [F.left_distrib, f_right_distrib, f_right_distrib, F.left_distrib,
          f_mul_neg, f_neg_mul, f_neg_mul, f_mul_neg, f_neg_neg,
          F.left_distrib, f_neg_add,
          F.mul_comm y x, F.mul_comm x t, F.mul_comm y t]
      rw [F.add_assoc (F.mul x x) (F.mul x y) (F.add (F.neg (F.mul x y)) (F.neg (F.mul y y))),
          ← F.add_assoc (F.mul x y) (F.neg (F.mul x y)), f_add_right_neg, F.zero_add,
          f_add_four]
    have hrhs := hrhs_gen tr
    rw [hrhs]
    change F.add (F.add (F.add (F.mul x x) (F.neg (F.mul tr x))) dt)
        (F.add (F.add (F.neg (F.mul y y)) (F.mul tr y)) (F.neg dt)) = _
    rw [f_add_four, f_add_right_neg, f_add_zero]
  have h12 := hdiff r2 r1
  rw [h2, h1, f_neg_zero, F.zero_add] at h12
  have hne21 : F.add r2 (F.neg r1) ≠ F.zero := fun h => hne ((f_sub_eq_zero_iff F r2 r1).mp h).symm
  have htr : F.add (F.add r2 r1) (F.neg tr) = F.zero := by
    cases f_mul_eq_zero F h12.symm with
    | inl h => exact False.elim (hne21 h)
    | inr h => exact h
  have htr_eq : tr = F.add r2 r1 := ((f_sub_eq_zero_iff F (F.add r2 r1) tr).mp htr).symm
  have h31 := hdiff r3 r1
  rw [h3, h1, f_neg_zero, F.zero_add, htr_eq, f_neg_add] at h31
  have hsimp : F.add (F.add r3 r1) (F.add (F.neg r2) (F.neg r1)) = F.add r3 (F.neg r2) := by
    rw [f_add_four, f_add_right_neg, f_add_zero]
  rw [hsimp] at h31
  cases f_mul_eq_zero F h31.symm with
  | inl h => exact Or.inl ((f_sub_eq_zero_iff F r3 r1).mp h)
  | inr h => exact Or.inr ((f_sub_eq_zero_iff F r3 r2).mp h)

private lemma four_types_exhaustive (F : FinField) (g : GL2 F) :
    isScalar F g ∨ isUnipotentType F g ∨ isSplitRegSS F g ∨ isEllipticRegSS F g := by
  let roots := F.elems.filter (fun lam =>
    match F.decEq (charPolyEval F g lam) F.zero with | isTrue _ => true | isFalse _ => false)
  have hmem_roots : ∀ lam, lam ∈ roots ↔ charPolyEval F g lam = F.zero := by
    intro lam
    simp only [roots, List.mem_filter]
    constructor
    · rintro ⟨_, h⟩
      cases hdec : F.decEq (charPolyEval F g lam) F.zero with
      | isTrue h0 => exact h0
      | isFalse _ => rw [hdec] at h; cases h
    · intro h0
      refine ⟨F.elems_complete lam, ?_⟩
      cases hdec : F.decEq (charPolyEval F g lam) F.zero with
      | isTrue _ => rfl
      | isFalse hne => exact False.elim (hne h0)
  have hdec_sc : Decidable (isScalar F g) := by
    unfold isScalar
    cases F.decEq g.b F.zero with
    | isFalse h => exact isFalse (fun hs => h hs.1)
    | isTrue hb =>
      cases F.decEq g.c F.zero with
      | isFalse h => exact isFalse (fun hs => h hs.2.1)
      | isTrue hc =>
        cases F.decEq g.a g.d with
        | isFalse h => exact isFalse (fun hs => h hs.2.2)
        | isTrue had => exact isTrue ⟨hb, hc, had⟩
  cases hdec_sc with
  | isTrue hsc => exact Or.inl hsc
  | isFalse hns =>
    cases hrl : roots with
    | nil =>
      refine Or.inr (Or.inr (Or.inr fun lam h0 => ?_))
      have hm := (hmem_roots lam).mpr h0
      rw [hrl] at hm
      cases hm
    | cons r1 rs =>
      have hr1 : charPolyEval F g r1 = F.zero := (hmem_roots r1).mp (by rw [hrl]; exact List.mem_cons_self ..)
      cases rs with
      | nil =>
        refine Or.inr (Or.inl ⟨hns, r1, hr1, fun mu hmu => ?_⟩)
        have hm := (hmem_roots mu).mpr hmu
        rw [hrl] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact hm
      | cons r2 rs' =>
        have hr2 : charPolyEval F g r2 = F.zero := (hmem_roots r2).mp (by rw [hrl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hnd : roots.Nodup := nodup_filter_of _ F.elems_nodup
        rw [hrl] at hnd
        have hne : r1 ≠ r2 := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self ..)
        exact Or.inr (Or.inr (Or.inl ⟨r1, r2, hne, hr1, hr2⟩))

private lemma table_scalar (F : FinField) (g : GL2 F) (hsc : isScalar F g) :
    lusztigFiberCount F WeylElt.s g = 0 ∧ chiSt F g = Int.ofNat (q F) := by
  have hfix : ∀ L : P1 F, gl2ActP1 F g L = L := by
    intro L
    refine (fix_iff_eigenvec F g L).mpr ⟨g.a, ?_⟩
    cases L with
    | inf =>
      dsimp only [matVec, vecOfP1, scaleVec]
      rw [hsc.1, hsc.2.1, f_mul_one, f_mul_zero, f_add_zero, f_mul_one, f_mul_zero, f_add_zero, f_mul_zero]
    | pt u =>
      dsimp only [matVec, vecOfP1, scaleVec]
      rw [hsc.1, hsc.2.1, ← hsc.2.2, f_zero_mul, f_add_zero, f_zero_mul, F.zero_add, f_mul_one]
  have hid : lusztigFiberCount F WeylElt.id g = Int.ofNat (q F) + 1 := by
    rw [lusztigFiberCount_id_eq_sum]
    have hc : sumList (p1Elems F) (fun L => match p1DecEq F L (gl2ActP1 F g L) with | isTrue _ => (1 : Int) | isFalse _ => 0) =
        sumList (p1Elems F) (fun _ => 1) :=
      sumList_congr (p1Elems F) (fun L _ => by
        cases hdec : p1DecEq F L (gl2ActP1 F g L) with
        | isTrue _ => rfl
        | isFalse h => exact False.elim (h (hfix L).symm))
    rw [hc, sumList_const, Int.mul_one, p1Elems_length, int_ofNat_add]; rfl
  have hs := excision_identity F g
  unfold chiTriv at hs; unfold chiSt
  omega

private lemma table_unipotent (F : FinField) (g : GL2 F) (hu : isUnipotentType F g) :
    lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) ∧ chiSt F g = 0 := by
  rcases hu with ⟨hns, lam, hroot, huniq⟩
  rcases nonscalar_unique_eigenline F g hns lam hroot with ⟨L0, hfix0, _, huniqL⟩
  have hid : lusztigFiberCount F WeylElt.id g = 1 := by
    rw [lusztigFiberCount_id_eq_sum]
    let _ : DecidableEq (P1 F) := p1DecEq F
    have hc : sumList (p1Elems F) (fun L => match p1DecEq F L (gl2ActP1 F g L) with | isTrue _ => (1 : Int) | isFalse _ => 0) =
        sumList (p1Elems F) (fun L => if L = L0 then (1 : Int) else 0) := by
      refine sumList_congr (p1Elems F) (fun L _ => ?_)
      cases hdec : p1DecEq F L (gl2ActP1 F g L) with
      | isTrue h =>
        have hspec := fix_eigenval_spec F g L h.symm
        have hL0 := huniqL L h.symm (huniq _ hspec.2)
        simp [hL0]
      | isFalse h =>
        have hne : L ≠ L0 := fun heq => h (heq ▸ hfix0.symm)
        simp [hne]
    rw [hc]
    exact sumList_single (p1Elems F) (p1Elems_nodup F) L0 (p1Elems_complete F L0)
  have hs := excision_identity F g
  unfold chiTriv at hs; unfold chiSt
  omega

private lemma table_splitRegSS (F : FinField) (g : GL2 F) (hsp : isSplitRegSS F g) :
    lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) - 1 ∧ chiSt F g = 1 := by
  rcases hsp with ⟨r1, r2, hne, hr1, hr2⟩
  have hns : ¬ isScalar F g := by
    intro hsc
    have hcp : ∀ r, charPolyEval F g r = F.mul (F.add g.a (F.neg r)) (F.add g.a (F.neg r)) := by
      intro r
      rw [charPolyEval_factored, hsc.1, hsc.2.1, ← hsc.2.2, f_mul_zero, f_neg_zero, f_add_zero]
    have heq1 : r1 = g.a := by
      rw [hcp] at hr1
      cases f_mul_eq_zero F hr1 with
      | inl h => exact ((f_sub_eq_zero_iff F g.a r1).mp h).symm
      | inr h => exact ((f_sub_eq_zero_iff F g.a r1).mp h).symm
    have heq2 : r2 = g.a := by
      rw [hcp] at hr2
      cases f_mul_eq_zero F hr2 with
      | inl h => exact ((f_sub_eq_zero_iff F g.a r2).mp h).symm
      | inr h => exact ((f_sub_eq_zero_iff F g.a r2).mp h).symm
    exact hne (heq1.trans heq2.symm)
  rcases nonscalar_unique_eigenline F g hns r1 hr1 with ⟨L1, hfix1, hval1, huniq1⟩
  rcases nonscalar_unique_eigenline F g hns r2 hr2 with ⟨L2, hfix2, hval2, huniq2⟩
  have hLne : L1 ≠ L2 := fun heq => hne (by rw [← hval1, ← hval2, heq])
  have hid : lusztigFiberCount F WeylElt.id g = 2 := by
    rw [lusztigFiberCount_id_eq_sum]
    let _ : DecidableEq (P1 F) := p1DecEq F
    have hc : sumList (p1Elems F) (fun L => match p1DecEq F L (gl2ActP1 F g L) with | isTrue _ => (1 : Int) | isFalse _ => 0) =
        sumList (p1Elems F) (fun L => (if L = L1 then (1 : Int) else 0) + (if L = L2 then (1 : Int) else 0)) := by
      refine sumList_congr (p1Elems F) (fun L _ => ?_)
      cases hdec : p1DecEq F L (gl2ActP1 F g L) with
      | isTrue h =>
        have hspec := fix_eigenval_spec F g L h.symm
        cases quad_at_most_two_roots F g hne hr1 hr2 hspec.2 with
        | inl h1 =>
          have hL1 := huniq1 L h.symm h1
          subst hL1
          simp [hLne]
        | inr h2 =>
          have hL2 := huniq2 L h.symm h2
          subst hL2
          simp [hLne.symm]
      | isFalse h =>
        have hne1 : L ≠ L1 := fun heq => h (heq ▸ hfix1.symm)
        have hne2 : L ≠ L2 := fun heq => h (heq ▸ hfix2.symm)
        simp [hne1, hne2]
    rw [hc, sumList_add,
        sumList_single (p1Elems F) (p1Elems_nodup F) L1 (p1Elems_complete F L1),
        sumList_single (p1Elems F) (p1Elems_nodup F) L2 (p1Elems_complete F L2)]
    rfl
  have hs := excision_identity F g
  unfold chiTriv at hs; unfold chiSt
  omega

private lemma table_ellipticRegSS (F : FinField) (g : GL2 F) (hell : isEllipticRegSS F g) :
    lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) + 1 ∧ chiSt F g = -1 := by
  have hid : lusztigFiberCount F WeylElt.id g = 0 := by
    rw [lusztigFiberCount_id_eq_sum]
    have hc : sumList (p1Elems F) (fun L => match p1DecEq F L (gl2ActP1 F g L) with | isTrue _ => (1 : Int) | isFalse _ => 0) =
        sumList (p1Elems F) (fun _ => 0) :=
      sumList_congr (p1Elems F) (fun L _ => by
        cases hdec : p1DecEq F L (gl2ActP1 F g L) with
        | isTrue h => exact False.elim (hell _ (fix_eigenval_spec F g L h.symm).2)
        | isFalse _ => rfl)
    rw [hc, sumList_const, Int.mul_zero]
  have hs := excision_identity F g
  unfold chiTriv at hs; unfold chiSt
  omega

/-! ## Section 7: Burnside Double Counting, Schur Orthogonality, and Deligne–Lusztig Orthogonality -/

private lemma stab_inf_count (F : FinField) :
    sumList (gl2Elems F) (fun g =>
      match p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with | isTrue _ => (1 : Int) | isFalse _ => 0) =
    Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) := by
  -- Bijection between {g ∈ GL2 F | g·inf = inf} (i.e. c = 0, a ≠ 0, d ≠ 0) and F* × F × F*
  have hiff : ∀ g : GL2 F, P1.inf = gl2ActP1 F g P1.inf ↔ g.c = F.zero := by
    intro g
    dsimp only [gl2ActP1]
    cases hc : F.decEq g.c F.zero with
    | isTrue hc0 => exact ⟨fun _ => hc0, fun _ => rfl⟩
    | isFalse hcne => exact ⟨fun h => (by cases h), fun h => False.elim (hcne h)⟩
  let nz := F.elems.filter (fun x => match F.decEq x F.zero with | isTrue _ => false | isFalse _ => true)
  have hnz_len : Int.ofNat nz.length = Int.ofNat (q F) - 1 := by
    rw [sumList_filter_ind]
    change sumList F.elems (fun x => if (match F.decEq x F.zero with | isTrue _ => false | isFalse _ => true) = true then (1 : Int) else 0) = _
    have hc : sumList F.elems (fun x => if (match F.decEq x F.zero with | isTrue _ => false | isFalse _ => true) = true then (1 : Int) else 0) =
        sumList F.elems (fun x => match F.decEq x F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) :=
      sumList_congr F.elems (fun x _ => by cases F.decEq x F.zero <;> rfl)
    rw [hc]
    exact sum_ne_single F F.zero _
      (by cases F.decEq F.zero F.zero with | isTrue _ => rfl | isFalse h => exact False.elim (h rfl))
      (fun x hx => by cases F.decEq x F.zero with | isTrue h => exact False.elim (hx h) | isFalse _ => rfl)
  have hnz_mem : ∀ x, x ∈ nz ↔ x ≠ F.zero := by
    intro x
    simp only [nz, List.mem_filter]
    constructor
    · rintro ⟨_, h⟩
      cases hdec : F.decEq x F.zero with
      | isTrue _ => rw [hdec] at h; cases h
      | isFalse hne => exact hne
    · intro hne
      refine ⟨F.elems_complete x, ?_⟩
      cases hdec : F.decEq x F.zero with
      | isTrue h => exact False.elim (hne h)
      | isFalse _ => rfl
  let Blist : List (GL2 F) :=
    nz.flatMap fun a =>
      F.elems.flatMap fun b =>
        nz.filterMap fun d =>
          match F.decEq (det2 F a b F.zero d) F.zero with
          | isTrue _ => none
          | isFalse hne => some ⟨a, b, F.zero, d, hne⟩
  have hB_nodup : Blist.Nodup := by
    refine nodup_flatMap (nodup_filter_of _ F.elems_nodup) (fun a _ => ?_) (fun a1 _ a2 _ hne g hg1 hg2 => ?_)
    · refine nodup_flatMap F.elems_nodup (fun b _ => ?_) (fun b1 _ b2 _ hne g hg1 hg2 => ?_)
      · refine nodup_filterMap (nodup_filter_of _ F.elems_nodup) (fun d1 d2 g h1 h2 => ?_)
        cases hdec1 : F.decEq (det2 F a b F.zero d1) F.zero <;> simp only [hdec1] at h1
        · cases hdec2 : F.decEq (det2 F a b F.zero d2) F.zero <;> simp only [hdec2] at h2
          · injection h1 with hg1; injection h2 with hg2; exact congrArg GL2.d (hg1.trans hg2.symm)
          · cases h2
        · cases h1
      · rcases List.mem_filterMap.mp hg1 with ⟨d1, _, h1⟩
        rcases List.mem_filterMap.mp hg2 with ⟨d2, _, h2⟩
        cases hdec1 : F.decEq (det2 F a b1 F.zero d1) F.zero <;> simp only [hdec1] at h1
        · cases hdec2 : F.decEq (det2 F a b2 F.zero d2) F.zero <;> simp only [hdec2] at h2
          · injection h1 with hg1'; injection h2 with hg2'; exact hne (congrArg GL2.b (hg1'.trans hg2'.symm))
          · cases h2
        · cases h1
    · rcases List.mem_flatMap.mp hg1 with ⟨b1, _, hb1⟩
      rcases List.mem_filterMap.mp hb1 with ⟨d1, _, h1⟩
      rcases List.mem_flatMap.mp hg2 with ⟨b2, _, hb2⟩
      rcases List.mem_filterMap.mp hb2 with ⟨d2, _, h2⟩
      cases hdec1 : F.decEq (det2 F a1 b1 F.zero d1) F.zero <;> simp only [hdec1] at h1
      · cases hdec2 : F.decEq (det2 F a2 b2 F.zero d2) F.zero <;> simp only [hdec2] at h2
        · injection h1 with hg1'; injection h2 with hg2'; exact hne (congrArg GL2.a (hg1'.trans hg2'.symm))
        · cases h2
      · cases h1
  let Bfilt := (gl2Elems F).filter (fun g => match p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with | isTrue _ => true | isFalse _ => false)
  have hB_mem : ∀ g, g ∈ Bfilt ↔ g ∈ Blist := by
    intro g
    simp only [Bfilt, List.mem_filter]
    constructor
    · rintro ⟨_, h⟩
      have hc0 : g.c = F.zero := by
        cases hdec : p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with
        | isTrue heq => exact (hiff g).mp heq
        | isFalse _ => rw [hdec] at h; cases h
      have had_ne : F.mul g.a g.d ≠ F.zero := by
        have hd := g.det_ne_zero
        unfold det2 at hd
        rw [hc0, f_mul_zero, f_neg_zero, f_add_zero] at hd
        exact hd
      have ha_ne : g.a ≠ F.zero := fun h => had_ne (by rw [h, f_zero_mul])
      have hd_ne : g.d ≠ F.zero := fun h => had_ne (by rw [h, f_mul_zero])
      refine List.mem_flatMap.mpr ⟨g.a, (hnz_mem g.a).mpr ha_ne, ?_⟩
      refine List.mem_flatMap.mpr ⟨g.b, F.elems_complete g.b, ?_⟩
      refine List.mem_filterMap.mpr ⟨g.d, (hnz_mem g.d).mpr hd_ne, ?_⟩
      cases hdec : F.decEq (det2 F g.a g.b F.zero g.d) F.zero with
      | isTrue h0 => exact False.elim (g.det_ne_zero (by rw [hc0]; exact h0))
      | isFalse _ => exact congrArg some (gl2_ext rfl rfl hc0.symm rfl)
    · intro h
      refine ⟨gl2Elems_complete F g, ?_⟩
      rcases List.mem_flatMap.mp h with ⟨a, _, ha⟩
      rcases List.mem_flatMap.mp ha with ⟨b, _, hb⟩
      rcases List.mem_filterMap.mp hb with ⟨d, _, hd⟩
      cases hdec : F.decEq (det2 F a b F.zero d) F.zero <;> simp only [hdec] at hd
      · injection hd with hgeq
        have hc0 : g.c = F.zero := (congrArg GL2.c hgeq).symm
        cases h2 : p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with
        | isTrue _ => rfl
        | isFalse hne => exact False.elim (hne ((hiff g).mpr hc0))
      · cases hd
  let _ : DecidableEq (GL2 F) := gl2DecEq F
  have hlen_eq : Bfilt.length = Blist.length :=
    length_perm_eq (nodup_filter_of _ (gl2Elems_nodup F)) hB_nodup hB_mem
  have hBfilt_sum : sumList (gl2Elems F) (fun g =>
      match p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with | isTrue _ => (1 : Int) | isFalse _ => 0) =
      Int.ofNat Bfilt.length := by
    rw [sumList_filter_ind]
    refine sumList_congr (gl2Elems F) (fun g _ => ?_)
    cases p1DecEq F P1.inf (gl2ActP1 F g P1.inf) <;> rfl
  rw [hBfilt_sum, hlen_eq]
  dsimp only [Blist]
  rw [length_flatMap_eq_sum]
  have hB_count : sumList nz (fun a => Int.ofNat (F.elems.flatMap fun b => nz.filterMap fun d =>
      match F.decEq (det2 F a b F.zero d) F.zero with
      | isTrue _ => none
      | isFalse hne => some (⟨a, b, F.zero, d, hne⟩ : GL2 F)).length) =
      sumList nz (fun _ => Int.ofNat (q F) * (Int.ofNat (q F) - 1)) := by
    refine sumList_congr nz (fun a ha => ?_)
    have ha_ne : a ≠ F.zero := (hnz_mem a).mp ha
    rw [length_flatMap_eq_sum]
    have hb_count : sumList F.elems (fun b => Int.ofNat (nz.filterMap fun d =>
        match F.decEq (det2 F a b F.zero d) F.zero with
        | isTrue _ => none
        | isFalse hne => some (⟨a, b, F.zero, d, hne⟩ : GL2 F)).length) =
        sumList F.elems (fun _ => Int.ofNat (q F) - 1) := by
      refine sumList_congr F.elems (fun b _ => ?_)
      have hfm : ∀ l : List F.Carrier, (∀ d ∈ l, d ≠ F.zero) →
          (l.filterMap fun d =>
            match F.decEq (det2 F a b F.zero d) F.zero with
            | isTrue _ => none
            | isFalse hne => some (⟨a, b, F.zero, d, hne⟩ : GL2 F)).length = l.length := by
        intro l hl
        induction l with
        | nil => rfl
        | cons d ds ih =>
          have hd_ne : d ≠ F.zero := hl d (List.mem_cons_self ..)
          have hdet_ne : det2 F a b F.zero d ≠ F.zero := by
            unfold det2; rw [f_mul_zero, f_neg_zero, f_add_zero]; exact f_mul_ne_zero F ha_ne hd_ne
          simp only [List.filterMap_cons]
          cases hdec : F.decEq (det2 F a b F.zero d) F.zero with
          | isTrue h0 => exact False.elim (hdet_ne h0)
          | isFalse _ => simp only [List.length_cons, ih (fun x hx => hl x (List.mem_cons_of_mem d hx))]
      rw [hfm nz (fun d hd => (hnz_mem d).mp hd), hnz_len]
    rw [hb_count, sumList_const]; rfl
  rw [hB_count, sumList_const, hnz_len]
  rw [Int.mul_comm (Int.ofNat (q F) - 1)]

private lemma stab_pair_std_count (F : FinField) :
    sumList (gl2Elems F) (fun g =>
      (match p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with | isTrue _ => (1 : Int) | isFalse _ => 0) *
      (match p1DecEq F (P1.pt F.zero) (gl2ActP1 F g (P1.pt F.zero)) with | isTrue _ => (1 : Int) | isFalse _ => 0)) =
    (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) := by
  have hiff : ∀ g : GL2 F,
      (P1.inf = gl2ActP1 F g P1.inf ∧ P1.pt F.zero = gl2ActP1 F g (P1.pt F.zero)) ↔
      (g.b = F.zero ∧ g.c = F.zero) := by
    intro g
    constructor
    · rintro ⟨h1, h2⟩
      have hc0 : g.c = F.zero := by
        dsimp only [gl2ActP1] at h1
        cases hc : F.decEq g.c F.zero with
        | isTrue h => exact h
        | isFalse _ => rw [hc] at h1; cases h1
      have hd_ne : g.d ≠ F.zero := by
        intro hd0
        have hd := g.det_ne_zero
        unfold det2 at hd
        rw [hd0, hc0, f_mul_zero, f_mul_zero, f_neg_zero, F.zero_add] at hd
        exact hd rfl
      have hb0 : g.b = F.zero := by
        dsimp only [gl2ActP1] at h2
        rw [f_mul_zero, F.zero_add, f_mul_zero, F.zero_add] at h2
        cases hdec : F.decEq g.d F.zero with
        | isTrue h => exact False.elim (hd_ne h)
        | isFalse _ =>
          rw [hdec] at h2
          injection h2 with hbi
          have h3 := congrArg (fun t => F.mul t g.d) hbi.symm
          rw [F.mul_assoc, f_inv_mul_cancel F hd_ne, f_mul_one, f_zero_mul] at h3
          exact h3
      exact ⟨hb0, hc0⟩
    · rintro ⟨hb0, hc0⟩
      have hd_ne : g.d ≠ F.zero := by
        intro hd0
        have hd := g.det_ne_zero
        unfold det2 at hd
        rw [hd0, hc0, f_mul_zero, f_mul_zero, f_neg_zero, F.zero_add] at hd
        exact hd rfl
      constructor
      · dsimp only [gl2ActP1]
        cases hdec : F.decEq g.c F.zero with
        | isTrue _ => rfl
        | isFalse hne => exact False.elim (hne hc0)
      · dsimp only [gl2ActP1]
        rw [f_mul_zero, F.zero_add, f_mul_zero, F.zero_add, hb0]
        cases hdec : F.decEq g.d F.zero with
        | isTrue h => exact False.elim (hd_ne h)
        | isFalse _ => rw [f_zero_mul]
  let nz := F.elems.filter (fun x => match F.decEq x F.zero with | isTrue _ => false | isFalse _ => true)
  have hnz_len : Int.ofNat nz.length = Int.ofNat (q F) - 1 := by
    rw [sumList_filter_ind]
    change sumList F.elems (fun x => if (match F.decEq x F.zero with | isTrue _ => false | isFalse _ => true) = true then (1 : Int) else 0) = _
    have hc : sumList F.elems (fun x => if (match F.decEq x F.zero with | isTrue _ => false | isFalse _ => true) = true then (1 : Int) else 0) =
        sumList F.elems (fun x => match F.decEq x F.zero with | isTrue _ => (0 : Int) | isFalse _ => 1) :=
      sumList_congr F.elems (fun x _ => by cases F.decEq x F.zero <;> rfl)
    rw [hc]
    exact sum_ne_single F F.zero _
      (by cases F.decEq F.zero F.zero with | isTrue _ => rfl | isFalse h => exact False.elim (h rfl))
      (fun x hx => by cases F.decEq x F.zero with | isTrue h => exact False.elim (hx h) | isFalse _ => rfl)
  have hnz_mem : ∀ x, x ∈ nz ↔ x ≠ F.zero := by
    intro x
    simp only [nz, List.mem_filter]
    constructor
    · rintro ⟨_, h⟩
      cases hdec : F.decEq x F.zero with
      | isTrue _ => rw [hdec] at h; cases h
      | isFalse hne => exact hne
    · intro hne
      refine ⟨F.elems_complete x, ?_⟩
      cases hdec : F.decEq x F.zero with
      | isTrue h => exact False.elim (hne h)
      | isFalse _ => rfl
  let Tlist : List (GL2 F) :=
    nz.flatMap fun a =>
      nz.filterMap fun d =>
        match F.decEq (det2 F a F.zero F.zero d) F.zero with
        | isTrue _ => none
        | isFalse hne => some ⟨a, F.zero, F.zero, d, hne⟩
  have hT_nodup : Tlist.Nodup := by
    refine nodup_flatMap (nodup_filter_of _ F.elems_nodup) (fun a _ => ?_) (fun a1 _ a2 _ hne g hg1 hg2 => ?_)
    · refine nodup_filterMap (nodup_filter_of _ F.elems_nodup) (fun d1 d2 g h1 h2 => ?_)
      cases hdec1 : F.decEq (det2 F a F.zero F.zero d1) F.zero <;> simp only [hdec1] at h1
      · cases hdec2 : F.decEq (det2 F a F.zero F.zero d2) F.zero <;> simp only [hdec2] at h2
        · injection h1 with hg1; injection h2 with hg2; exact congrArg GL2.d (hg1.trans hg2.symm)
        · cases h2
      · cases h1
    · rcases List.mem_filterMap.mp hg1 with ⟨d1, _, h1⟩
      rcases List.mem_filterMap.mp hg2 with ⟨d2, _, h2⟩
      cases hdec1 : F.decEq (det2 F a1 F.zero F.zero d1) F.zero <;> simp only [hdec1] at h1
      · cases hdec2 : F.decEq (det2 F a2 F.zero F.zero d2) F.zero <;> simp only [hdec2] at h2
        · injection h1 with hg1'; injection h2 with hg2'; exact hne (congrArg GL2.a (hg1'.trans hg2'.symm))
        · cases h2
      · cases h1
  let Tfilt := (gl2Elems F).filter (fun g =>
    (match p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with | isTrue _ => true | isFalse _ => false) &&
    (match p1DecEq F (P1.pt F.zero) (gl2ActP1 F g (P1.pt F.zero)) with | isTrue _ => true | isFalse _ => false))
  have hT_mem : ∀ g, g ∈ Tfilt ↔ g ∈ Tlist := by
    intro g
    simp only [Tfilt, List.mem_filter, Bool.and_eq_true]
    constructor
    · rintro ⟨_, h1, h2⟩
      have hbc : g.b = F.zero ∧ g.c = F.zero := by
        apply (hiff g).mp
        constructor
        · cases hdec : p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with
          | isTrue heq => exact heq
          | isFalse _ => rw [hdec] at h1; cases h1
        · cases hdec : p1DecEq F (P1.pt F.zero) (gl2ActP1 F g (P1.pt F.zero)) with
          | isTrue heq => exact heq
          | isFalse _ => rw [hdec] at h2; cases h2
      have had_ne : F.mul g.a g.d ≠ F.zero := by
        have hd := g.det_ne_zero
        unfold det2 at hd
        rw [hbc.2, f_mul_zero, f_neg_zero, f_add_zero] at hd
        exact hd
      have ha_ne : g.a ≠ F.zero := fun h => had_ne (by rw [h, f_zero_mul])
      have hd_ne : g.d ≠ F.zero := fun h => had_ne (by rw [h, f_mul_zero])
      refine List.mem_flatMap.mpr ⟨g.a, (hnz_mem g.a).mpr ha_ne, ?_⟩
      refine List.mem_filterMap.mpr ⟨g.d, (hnz_mem g.d).mpr hd_ne, ?_⟩
      cases hdec : F.decEq (det2 F g.a F.zero F.zero g.d) F.zero with
      | isTrue h0 => exact False.elim (g.det_ne_zero (by rw [hbc.1, hbc.2]; exact h0))
      | isFalse _ => exact congrArg some (gl2_ext rfl hbc.1.symm hbc.2.symm rfl)
    · intro h
      refine ⟨gl2Elems_complete F g, ?_⟩
      rcases List.mem_flatMap.mp h with ⟨a, _, ha⟩
      rcases List.mem_filterMap.mp ha with ⟨d, _, hd⟩
      cases hdec : F.decEq (det2 F a F.zero F.zero d) F.zero <;> simp only [hdec] at hd
      · injection hd with hgeq
        have hbc : g.b = F.zero ∧ g.c = F.zero :=
          ⟨(congrArg GL2.b hgeq).symm, (congrArg GL2.c hgeq).symm⟩
        have hfix := (hiff g).mpr hbc
        constructor
        · cases h1 : p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with
          | isTrue _ => rfl
          | isFalse hne => exact False.elim (hne hfix.1)
        · cases h2 : p1DecEq F (P1.pt F.zero) (gl2ActP1 F g (P1.pt F.zero)) with
          | isTrue _ => rfl
          | isFalse hne => exact False.elim (hne hfix.2)
      · cases hd
  let _ : DecidableEq (GL2 F) := gl2DecEq F
  have hlen_eq : Tfilt.length = Tlist.length :=
    length_perm_eq (nodup_filter_of _ (gl2Elems_nodup F)) hT_nodup hT_mem
  have hTfilt_sum : sumList (gl2Elems F) (fun g =>
      (match p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with | isTrue _ => (1 : Int) | isFalse _ => 0) *
      (match p1DecEq F (P1.pt F.zero) (gl2ActP1 F g (P1.pt F.zero)) with | isTrue _ => (1 : Int) | isFalse _ => 0)) =
      Int.ofNat Tfilt.length := by
    rw [sumList_filter_ind]
    refine sumList_congr (gl2Elems F) (fun g _ => ?_)
    cases p1DecEq F P1.inf (gl2ActP1 F g P1.inf) <;>
      cases p1DecEq F (P1.pt F.zero) (gl2ActP1 F g (P1.pt F.zero)) <;> rfl
  rw [hTfilt_sum, hlen_eq]
  dsimp only [Tlist]
  rw [length_flatMap_eq_sum]
  have hT_count : sumList nz (fun a => Int.ofNat (nz.filterMap fun d =>
      match F.decEq (det2 F a F.zero F.zero d) F.zero with
      | isTrue _ => none
      | isFalse hne => some (⟨a, F.zero, F.zero, d, hne⟩ : GL2 F)).length) =
      sumList nz (fun _ => Int.ofNat (q F) - 1) := by
    refine sumList_congr nz (fun a ha => ?_)
    have ha_ne : a ≠ F.zero := (hnz_mem a).mp ha
    have hfm : ∀ l : List F.Carrier, (∀ d ∈ l, d ≠ F.zero) →
        (l.filterMap fun d =>
          match F.decEq (det2 F a F.zero F.zero d) F.zero with
          | isTrue _ => none
          | isFalse hne => some (⟨a, F.zero, F.zero, d, hne⟩ : GL2 F)).length = l.length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons d ds ih =>
        have hd_ne : d ≠ F.zero := hl d (List.mem_cons_self ..)
        have hdet_ne : det2 F a F.zero F.zero d ≠ F.zero := by
          unfold det2; rw [f_mul_zero, f_neg_zero, f_add_zero]; exact f_mul_ne_zero F ha_ne hd_ne
        simp only [List.filterMap_cons]
        cases hdec : F.decEq (det2 F a F.zero F.zero d) F.zero with
        | isTrue h0 => exact False.elim (hdet_ne h0)
        | isFalse _ => simp only [List.length_cons, ih (fun x hx => hl x (List.mem_cons_of_mem d hx))]
    rw [hfm nz (fun d hd => (hnz_mem d).mp hd), hnz_len]
  rw [hT_count, sumList_const, hnz_len]

private lemma stab_any_count (F : FinField) (L : P1 F) :
    sumList (gl2Elems F) (fun g =>
      match p1DecEq F L (gl2ActP1 F g L) with | isTrue _ => (1 : Int) | isFalse _ => 0) =
    Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) := by
  rcases bruhat_1trans F P1.inf L with ⟨h, hh⟩
  let _ : DecidableEq (GL2 F) := gl2DecEq F
  have hbij := sumList_bij (gl2Elems F) (gl2Elems F) (gl2Elems_nodup F) (gl2Elems_nodup F)
    (gl2Conj F h) (gl2Conj F (gl2Inv F h))
    (gl2Conj_inv F h) (gl2Conj_inv_eq F h)
    (gl2Elems_complete F) (gl2Elems_complete F)
    (fun g => match p1DecEq F L (gl2ActP1 F g L) with | isTrue _ => (1 : Int) | isFalse _ => 0)
  rw [← hbij, ← stab_inf_count F]
  refine sumList_congr (gl2Elems F) (fun g _ => ?_)
  have hiff : L = gl2ActP1 F (gl2Conj F h g) L ↔ P1.inf = gl2ActP1 F g P1.inf := by
    rw [← hh]
    unfold gl2Conj
    rw [gl2ActP1_mul, gl2ActP1_inv_left, gl2ActP1_mul]
    exact ⟨gl2ActP1_inj F h, fun heq => congrArg (gl2ActP1 F h) heq⟩
  cases h1 : p1DecEq F L (gl2ActP1 F (gl2Conj F h g) L) <;>
    cases h2 : p1DecEq F P1.inf (gl2ActP1 F g P1.inf) <;>
    first | rfl | (rename_i ha hb; exact False.elim (hb (hiff.mp ha))) |
            (rename_i ha hb; exact False.elim (ha (hiff.mpr hb)))

private lemma stab_pair_ne_count (F : FinField) (L1 L2 : P1 F) (hne : L1 ≠ L2) :
    sumList (gl2Elems F) (fun g =>
      (match p1DecEq F L1 (gl2ActP1 F g L1) with | isTrue _ => (1 : Int) | isFalse _ => 0) *
      (match p1DecEq F L2 (gl2ActP1 F g L2) with | isTrue _ => (1 : Int) | isFalse _ => 0)) =
    (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) := by
  rcases bruhat_from_std F L1 L2 hne with ⟨h, hh1, hh2⟩
  let _ : DecidableEq (GL2 F) := gl2DecEq F
  have hbij := sumList_bij (gl2Elems F) (gl2Elems F) (gl2Elems_nodup F) (gl2Elems_nodup F)
    (gl2Conj F h) (gl2Conj F (gl2Inv F h))
    (gl2Conj_inv F h) (gl2Conj_inv_eq F h)
    (gl2Elems_complete F) (gl2Elems_complete F)
    (fun g =>
      (match p1DecEq F L1 (gl2ActP1 F g L1) with | isTrue _ => (1 : Int) | isFalse _ => 0) *
      (match p1DecEq F L2 (gl2ActP1 F g L2) with | isTrue _ => (1 : Int) | isFalse _ => 0))
  rw [← hbij, ← stab_pair_std_count F]
  refine sumList_congr (gl2Elems F) (fun g _ => ?_)
  have hiff1 : L1 = gl2ActP1 F (gl2Conj F h g) L1 ↔ P1.inf = gl2ActP1 F g P1.inf := by
    rw [← hh1]; unfold gl2Conj; rw [gl2ActP1_mul, gl2ActP1_inv_left, gl2ActP1_mul]
    exact ⟨gl2ActP1_inj F h, fun heq => congrArg (gl2ActP1 F h) heq⟩
  have hiff2 : L2 = gl2ActP1 F (gl2Conj F h g) L2 ↔ P1.pt F.zero = gl2ActP1 F g (P1.pt F.zero) := by
    rw [← hh2]; unfold gl2Conj; rw [gl2ActP1_mul, gl2ActP1_inv_left, gl2ActP1_mul]
    exact ⟨gl2ActP1_inj F h, fun heq => congrArg (gl2ActP1 F h) heq⟩
  congr 1
  · cases p1DecEq F L1 (gl2ActP1 F (gl2Conj F h g) L1) <;>
      cases p1DecEq F P1.inf (gl2ActP1 F g P1.inf) <;>
      first | rfl | (rename_i ha hb; exact False.elim (hb (hiff1.mp ha))) |
              (rename_i ha hb; exact False.elim (ha (hiff1.mpr hb)))
  · cases p1DecEq F L2 (gl2ActP1 F (gl2Conj F h g) L2) <;>
      cases p1DecEq F (P1.pt F.zero) (gl2ActP1 F g (P1.pt F.zero)) <;>
      first | rfl | (rename_i ha hb; exact False.elim (hb (hiff2.mp ha))) |
              (rename_i ha hb; exact False.elim (ha (hiff2.mpr hb)))

private lemma sum_fix_eq_order (F : FinField) :
    sumList (gl2Elems F) (fun g => lusztigFiberCount F WeylElt.id g) = gl2Order F := by
  have hc : sumList (gl2Elems F) (fun g => lusztigFiberCount F WeylElt.id g) =
      sumList (gl2Elems F) (fun g => sumList (p1Elems F) (fun L =>
        match p1DecEq F L (gl2ActP1 F g L) with | isTrue _ => (1 : Int) | isFalse _ => 0)) :=
    sumList_congr (gl2Elems F) (fun g _ => lusztigFiberCount_id_eq_sum F g)
  rw [hc, sumList_swap]
  refine (sumList_congr (p1Elems F) (fun L _ =>
    (sumList_congr (gl2Elems F) (fun g _ => by cases p1DecEq F L (gl2ActP1 F g L) <;> rfl)).trans (stab_any_count F L))).trans ?_
  rw [sumList_const, p1Elems_length, gl2Order_formula]
  have hq1 : Int.ofNat (q F + 1) = Int.ofNat (q F) + 1 := int_ofNat_add (q F) 1
  rw [hq1, Int.mul_comm]

private lemma sum_fix_sq_eq_two_order (F : FinField) :
    sumList (gl2Elems F) (fun g => lusztigFiberCount F WeylElt.id g * lusztigFiberCount F WeylElt.id g) =
    2 * gl2Order F := by
  have hsq : ∀ g : GL2 F, lusztigFiberCount F WeylElt.id g * lusztigFiberCount F WeylElt.id g =
      sumList (p1Elems F) (fun L1 => sumList (p1Elems F) (fun L2 =>
        (match p1DecEq F L1 (gl2ActP1 F g L1) with | isTrue _ => (1 : Int) | isFalse _ => 0) *
        (match p1DecEq F L2 (gl2ActP1 F g L2) with | isTrue _ => (1 : Int) | isFalse _ => 0))) := by
    intro g
    rw [lusztigFiberCount_id_eq_sum]
    have hmul : ∀ l : List (P1 F), ∀ c : Int, ∀ f : P1 F → Int,
        sumList l (fun x => f x * c) = sumList l f * c := by
      intro l c f
      rw [Int.mul_comm, ← sumList_mul_left]
      exact sumList_congr l (fun x _ => Int.mul_comm _ _)
    have h1 := sumList_congr (p1Elems F) (fun L1 _ =>
      sumList_mul_left (p1Elems F) (match p1DecEq F L1 (gl2ActP1 F g L1) with | isTrue _ => (1 : Int) | isFalse _ => 0)
        (fun L2 => match p1DecEq F L2 (gl2ActP1 F g L2) with | isTrue _ => (1 : Int) | isFalse _ => 0))
    rw [h1, hmul]
  rw [sumList_congr (gl2Elems F) (fun g _ => hsq g), sumList_swap]
  rw [sumList_congr (p1Elems F) (fun L1 _ => sumList_swap (gl2Elems F) (p1Elems F) _)]
  have hinner : ∀ L1 : P1 F,
      sumList (p1Elems F) (fun L2 => sumList (gl2Elems F) (fun g =>
        (match p1DecEq F L1 (gl2ActP1 F g L1) with | isTrue _ => (1 : Int) | isFalse _ => 0) *
        (match p1DecEq F L2 (gl2ActP1 F g L2) with | isTrue _ => (1 : Int) | isFalse _ => 0))) =
      2 * (Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1)) := by
    intro L1
    let _ : DecidableEq (P1 F) := p1DecEq F
    have hsplit : sumList (p1Elems F) (fun L2 => sumList (gl2Elems F) (fun g =>
        (match p1DecEq F L1 (gl2ActP1 F g L1) with | isTrue _ => (1 : Int) | isFalse _ => 0) *
        (match p1DecEq F L2 (gl2ActP1 F g L2) with | isTrue _ => (1 : Int) | isFalse _ => 0))) =
        sumList (p1Elems F) (fun L2 =>
          (if L2 = L1 then (1 : Int) else 0) * (Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1)) +
          (if L2 = L1 then (0 : Int) else 1) * ((Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1))) := by
      refine sumList_congr (p1Elems F) (fun L2 _ => ?_)
      cases p1DecEq F L2 L1 with
      | isTrue heq =>
        subst heq
        simp only [↓reduceIte, Int.one_mul, Int.zero_mul, Int.add_zero]
        have hdiag : sumList (gl2Elems F) (fun g =>
            (match p1DecEq F L2 (gl2ActP1 F g L2) with | isTrue _ => (1 : Int) | isFalse _ => 0) *
            (match p1DecEq F L2 (gl2ActP1 F g L2) with | isTrue _ => (1 : Int) | isFalse _ => 0)) =
            sumList (gl2Elems F) (fun g =>
              match p1DecEq F L2 (gl2ActP1 F g L2) with | isTrue _ => (1 : Int) | isFalse _ => 0) :=
          sumList_congr (gl2Elems F) (fun g _ => by cases p1DecEq F L2 (gl2ActP1 F g L2) <;> rfl)
        rw [hdiag]
        exact stab_any_count F L2
      | isFalse hne =>
        simp only [hne, ↓reduceIte, Int.zero_mul, Int.one_mul, Int.zero_add]
        exact stab_pair_ne_count F L1 L2 (fun h => hne h.symm)
    rw [hsplit, sumList_add]
    have hm1 : sumList (p1Elems F) (fun L2 => (if L2 = L1 then (1 : Int) else 0) *
        (Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1))) =
        (Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1)) *
        sumList (p1Elems F) (fun L2 => if L2 = L1 then (1 : Int) else 0) := by
      rw [← sumList_mul_left]; exact sumList_congr (p1Elems F) (fun _ _ => Int.mul_comm _ _)
    have hm2 : sumList (p1Elems F) (fun L2 => (if L2 = L1 then (0 : Int) else 1) *
        ((Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1))) =
        ((Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1)) *
        sumList (p1Elems F) (fun L2 => if L2 = L1 then (0 : Int) else 1) := by
      rw [← sumList_mul_left]; exact sumList_congr (p1Elems F) (fun _ _ => Int.mul_comm _ _)
    rw [hm1, hm2, sumList_single (p1Elems F) (p1Elems_nodup F) L1 (p1Elems_complete F L1), Int.mul_one]
    have hne_sum : sumList (p1Elems F) (fun L2 => if L2 = L1 then (0 : Int) else 1) = Int.ofNat (q F) := by
      have htot : sumList (p1Elems F) (fun L2 => (if L2 = L1 then (1 : Int) else 0) + (if L2 = L1 then (0 : Int) else 1)) =
          sumList (p1Elems F) (fun _ => 1) :=
        sumList_congr (p1Elems F) (fun L2 _ => by by_cases h : L2 = L1 <;> simp [h])
      rw [sumList_add, sumList_single (p1Elems F) (p1Elems_nodup F) L1 (p1Elems_complete F L1),
          sumList_const, Int.mul_one, p1Elems_length, int_ofNat_add] at htot
      have h1 : Int.ofNat 1 = 1 := rfl
      rw [h1] at htot
      omega
    rw [hne_sum]
    have hcomb : ∀ x y : Int, x * y + y * x = 2 * (x * y) := by
      intro x y; rw [Int.mul_comm y x]; omega
    have hrw : (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * Int.ofNat (q F) =
        Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) := by
      rw [Int.mul_comm _ (Int.ofNat (q F)), Int.mul_assoc]
    rw [hrw]
    omega
  refine (sumList_congr (p1Elems F) (fun L1 _ =>
    (sumList_congr (p1Elems F) (fun L2 _ => sumList_congr (gl2Elems F) (fun g _ => by
      cases p1DecEq F L1 (gl2ActP1 F g L1) <;> cases p1DecEq F L2 (gl2ActP1 F g L2) <;> rfl))).trans (hinner L1))).trans ?_
  rw [sumList_const, p1Elems_length, gl2Order_formula]
  have hq1 : Int.ofNat (q F + 1) = Int.ofNat (q F) + 1 := int_ofNat_add (q F) 1
  rw [hq1, ← Int.mul_assoc, Int.mul_comm (Int.ofNat (q F) + 1) 2, Int.mul_assoc,
      Int.mul_comm (Int.ofNat (q F) + 1)]

private lemma classInner_triv_triv (F : FinField) :
    classInner F (chiTriv F) (chiTriv F) = gl2Order F := by
  unfold classInner chiTriv gl2Order
  change sumList (gl2Elems F) (fun _ => 1 * 1) = Int.ofNat (gl2Elems F).length
  rw [sumList_const]
  omega

private lemma classInner_triv_st (F : FinField) :
    classInner F (chiTriv F) (chiSt F) = 0 := by
  unfold classInner chiTriv chiSt
  change sumList (gl2Elems F) (fun g => 1 * (lusztigFiberCount F WeylElt.id g - 1)) = 0
  have hc : sumList (gl2Elems F) (fun g => 1 * (lusztigFiberCount F WeylElt.id g - 1)) =
      sumList (gl2Elems F) (fun g => lusztigFiberCount F WeylElt.id g - 1) :=
    sumList_congr (gl2Elems F) (fun g _ => Int.one_mul _)
  rw [hc, sumList_sub, sum_fix_eq_order, sumList_const, Int.mul_one]
  unfold gl2Order
  omega

private lemma classInner_st_st (F : FinField) :
    classInner F (chiSt F) (chiSt F) = gl2Order F := by
  unfold classInner chiSt
  change sumList (gl2Elems F) (fun g => (lusztigFiberCount F WeylElt.id g - 1) * (lusztigFiberCount F WeylElt.id g - 1)) =
    gl2Order F
  have hc : sumList (gl2Elems F) (fun g => (lusztigFiberCount F WeylElt.id g - 1) * (lusztigFiberCount F WeylElt.id g - 1)) =
      sumList (gl2Elems F) (fun g =>
        (lusztigFiberCount F WeylElt.id g * lusztigFiberCount F WeylElt.id g -
         2 * lusztigFiberCount F WeylElt.id g) + 1) := by
    refine sumList_congr (gl2Elems F) (fun g _ => ?_)
    have h : ∀ x : Int, (x - 1) * (x - 1) = (x * x - 2 * x) + 1 := fun x => by
      rw [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    exact h _
  rw [hc, sumList_add, sumList_sub, sumList_mul_left, sum_fix_sq_eq_two_order, sum_fix_eq_order,
      sumList_const, Int.mul_one]
  unfold gl2Order
  omega

private lemma classInner_lin_comb (F : FinField) (a1 b1 a2 b2 : Int) :
    classInner F (fun g => a1 * chiTriv F g + b1 * chiSt F g)
                 (fun g => a2 * chiTriv F g + b2 * chiSt F g) =
    (a1 * a2 + b1 * b2) * gl2Order F := by
  unfold classInner
  change sumList (gl2Elems F) (fun g => (a1 * chiTriv F g + b1 * chiSt F g) * (a2 * chiTriv F g + b2 * chiSt F g)) = _
  have hc : sumList (gl2Elems F) (fun g => (a1 * chiTriv F g + b1 * chiSt F g) * (a2 * chiTriv F g + b2 * chiSt F g)) =
      sumList (gl2Elems F) (fun g =>
        ((a1 * a2) * (chiTriv F g * chiTriv F g) + (b1 * b2) * (chiSt F g * chiSt F g)) +
        (a1 * b2 + b1 * a2) * (chiTriv F g * chiSt F g)) := by
    refine sumList_congr (gl2Elems F) (fun g _ => ?_)
    have h1 : ∀ u v x y : Int, (a1 * u + b1 * v) * (a2 * x + b2 * y) =
        ((a1 * a2) * (u * x) + (b1 * b2) * (v * y)) + (a1 * b2 * (u * y) + b1 * a2 * (v * x)) := by
      intro u v x y
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have m1 : a1 * u * (a2 * x) = a1 * a2 * (u * x) := by
        rw [Int.mul_assoc, ← Int.mul_assoc u a2 x, Int.mul_comm u a2, Int.mul_assoc a2 u x, ← Int.mul_assoc]
      have m2 : b1 * v * (b2 * y) = b1 * b2 * (v * y) := by
        rw [Int.mul_assoc, ← Int.mul_assoc v b2 y, Int.mul_comm v b2, Int.mul_assoc b2 v y, ← Int.mul_assoc]
      have m3 : a1 * u * (b2 * y) = a1 * b2 * (u * y) := by
        rw [Int.mul_assoc, ← Int.mul_assoc u b2 y, Int.mul_comm u b2, Int.mul_assoc b2 u y, ← Int.mul_assoc]
      have m4 : b1 * v * (a2 * x) = b1 * a2 * (v * x) := by
        rw [Int.mul_assoc, ← Int.mul_assoc v a2 x, Int.mul_comm v a2, Int.mul_assoc a2 v x, ← Int.mul_assoc]
      rw [m1, m2, m3, m4]; omega
    rw [h1 (chiTriv F g) (chiSt F g) (chiTriv F g) (chiSt F g),
        Int.mul_comm (chiSt F g) (chiTriv F g), ← Int.add_mul]
  rw [hc, sumList_add, sumList_add, sumList_mul_left, sumList_mul_left, sumList_mul_left]
  change (a1 * a2) * classInner F (chiTriv F) (chiTriv F) +
         (b1 * b2) * classInner F (chiSt F) (chiSt F) +
         (a1 * b2 + b1 * a2) * classInner F (chiTriv F) (chiSt F) = _
  rw [classInner_triv_triv, classInner_st_st, classInner_triv_st, Int.mul_zero, Int.add_zero, ← Int.add_mul]

private lemma classInner_congr_left (F : FinField) {f1 f2 h : GL2 F → Int}
    (heq : ∀ g, f1 g = f2 g) : classInner F f1 h = classInner F f2 h :=
  sumList_congr (gl2Elems F) (fun g _ => by rw [heq g])

private lemma classInner_congr_right (F : FinField) {f h1 h2 : GL2 F → Int}
    (heq : ∀ g, h1 g = h2 g) : classInner F f h1 = classInner F f h2 :=
  sumList_congr (gl2Elems F) (fun g _ => by rw [heq g])

/-! ## Section 8: Main Theorem `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_346027.main := by
  intro F
  have hks : ∀ g : GL2 F, lusztigFiberCount F WeylElt.s g =
      Int.ofNat (q F) * chiTriv F g + (-1) * chiSt F g := by
    intro g; rw [lusztig_s_decomp]; omega
  have htriv_lin : ∀ g : GL2 F, chiTriv F g = 1 * chiTriv F g + 0 * chiSt F g := fun _ => by omega
  have hst_lin : ∀ g : GL2 F, chiSt F g = 0 * chiTriv F g + 1 * chiSt F g := fun _ => by omega
  have hinner_ks_triv : classInner F (lusztigFiberCount F WeylElt.s) (chiTriv F) =
      Int.ofNat (q F) * gl2Order F := by
    rw [classInner_congr_left F hks, classInner_congr_right F htriv_lin, classInner_lin_comb,
        Int.mul_one, Int.mul_zero, Int.add_zero]
  have hinner_ks_st : classInner F (lusztigFiberCount F WeylElt.s) (chiSt F) = - gl2Order F := by
    rw [classInner_congr_left F hks, classInner_congr_right F hst_lin, classInner_lin_comb]
    omega
  have hinner_ks_ks : classInner F (lusztigFiberCount F WeylElt.s) (lusztigFiberCount F WeylElt.s) =
      (Int.ofNat (q F) * Int.ofNat (q F) + 1) * gl2Order F := by
    rw [classInner_congr_left F hks, classInner_congr_right F hks, classInner_lin_comb]
    have hneg : (-1 : Int) * (-1) = 1 := rfl
    rw [hneg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Group action, exact order, and Bruhat 2-transitivity
    exact ⟨gl2ActP1_one F, gl2ActP1_mul F,
           ⟨gl2Elems_nodup F, gl2Elems_complete F, gl2Order_formula F⟩,
           bruhat_1trans F, bruhat_2trans F⟩
  · -- Part 2: Steinberg representation and trace identity
    refine ⟨?_, p1Sum_steinbergBasis F, steinbergTrace_eq_chiSt F⟩
    intro g φ
    rw [p1Sum_gl2ActFun, φ.2]
  · -- Part 3: Lusztig's K_s = q[Triv] - [St], excision, and conjugacy invariance
    exact ⟨lusztig_id_decomp F, lusztig_s_decomp F, excision_identity F,
           lusztigFiberCount_conj F, chiSt_conj F⟩
  · -- Part 4: Exhaustive 4-type conjugacy class table
    exact ⟨four_types_exhaustive F, table_scalar F, table_unipotent F,
           table_splitRegSS F, table_ellipticRegSS F⟩
  · -- Part 5: Schur orthogonality, irreducibility of St, and uniqueness of (q, -1)
    refine ⟨classInner_triv_triv F, classInner_triv_st F, classInner_st_st F,
            hinner_ks_triv, hinner_ks_st, hinner_ks_ks, ?_⟩
    intro c1 c2 hrep
    have hpos := gl2Order_pos F
    have h1 : classInner F (lusztigFiberCount F WeylElt.s) (chiTriv F) = c1 * gl2Order F := by
      rw [classInner_congr_left F hrep, classInner_congr_right F htriv_lin, classInner_lin_comb,
          Int.mul_one, Int.mul_zero, Int.add_zero]
    have h2 : classInner F (lusztigFiberCount F WeylElt.s) (chiSt F) = c2 * gl2Order F := by
      rw [classInner_congr_left F hrep, classInner_congr_right F hst_lin, classInner_lin_comb,
          Int.mul_zero, Int.mul_one, Int.zero_add]
    rw [hinner_ks_triv] at h1
    rw [hinner_ks_st] at h2
    have hpos_ne : gl2Order F ≠ 0 := by omega
    constructor
    · exact (Int.mul_eq_mul_right_iff hpos_ne).mp h1.symm
    · have h2' : (-1) * gl2Order F = c2 * gl2Order F := by omega
      exact (Int.mul_eq_mul_right_iff hpos_ne).mp h2'.symm
  · -- Part 6: Deligne-Lusztig character relation and orthogonality
    have hdl1 : ∀ g : GL2 F, dlSplit F g = 1 * chiTriv F g + 1 * chiSt F g := by
      intro g; unfold dlSplit; omega
    have hdls : ∀ g : GL2 F, dlElliptic F g = 1 * chiTriv F g + (-1) * chiSt F g := by
      intro g; unfold dlElliptic; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g
      rw [lusztig_s_decomp]; unfold dlElliptic chiTriv; omega
    · rw [classInner_congr_left F hdl1, classInner_congr_right F hdl1, classInner_lin_comb]; omega
    · rw [classInner_congr_left F hdls, classInner_congr_right F hdls, classInner_lin_comb]; omega
    · rw [classInner_congr_left F hdl1, classInner_congr_right F hdls, classInner_lin_comb]; omega
