import OMAStatements.S_mo_228409

namespace OMA.P_mo_228409

open OMA.S_mo_228409

/-! ### Section 1: `CRing` and `finSum` Helpers -/

private theorem cr_right_distrib {R : Type} (cr : CRing R) (a b c : R) :
    cr.mul (cr.add a b) c = cr.add (cr.mul a c) (cr.mul b c) := by
  rw [cr.mul_comm, cr.left_distrib, cr.mul_comm c a, cr.mul_comm c b]

private theorem cr_mul_zero {R : Type} (cr : CRing R) (a : R) :
    cr.mul a cr.zero = cr.zero := by
  have h : cr.add (cr.mul a cr.zero) (cr.mul a cr.zero) = cr.mul a cr.zero := by
    rw [← cr.left_distrib, cr.zero_add]
  have h2 := congrArg (fun z => cr.add z (cr.neg (cr.mul a cr.zero))) h
  rw [cr.add_assoc, cr.add_neg, cr.add_comm _ cr.zero, cr.zero_add] at h2
  exact h2

private theorem cr_zero_mul {R : Type} (cr : CRing R) (a : R) :
    cr.mul cr.zero a = cr.zero := by
  rw [cr.mul_comm, cr_mul_zero]

private theorem cr_add_zero {R : Type} (cr : CRing R) (a : R) :
    cr.add a cr.zero = a := by
  rw [cr.add_comm, cr.zero_add]

private theorem cr_neg_add_cancel {R : Type} (cr : CRing R) (a : R) :
    cr.add (cr.neg a) a = cr.zero := by
  rw [cr.add_comm, cr.add_neg]

private theorem cr_neg_mul {R : Type} (cr : CRing R) (a b : R) :
    cr.mul (cr.neg a) b = cr.neg (cr.mul a b) := by
  have h : cr.add (cr.mul a b) (cr.mul (cr.neg a) b) = cr.zero := by
    rw [← cr_right_distrib, cr.add_neg, cr_zero_mul]
  have h2 := congrArg (fun z => cr.add (cr.neg (cr.mul a b)) z) h
  rw [← cr.add_assoc, cr_neg_add_cancel, cr.zero_add, cr_add_zero] at h2
  exact h2

private theorem cr_mul_neg {R : Type} (cr : CRing R) (a b : R) :
    cr.mul a (cr.neg b) = cr.neg (cr.mul a b) := by
  rw [cr.mul_comm, cr_neg_mul, cr.mul_comm]

private theorem cr_neg_neg {R : Type} (cr : CRing R) (a : R) :
    cr.neg (cr.neg a) = a := by
  have h : cr.add (cr.neg a) (cr.neg (cr.neg a)) = cr.zero := cr.add_neg (cr.neg a)
  have h2 := congrArg (fun z => cr.add a z) h
  rw [← cr.add_assoc, cr.add_neg, cr.zero_add, cr_add_zero] at h2
  exact h2

private theorem cr_neg_mul_neg {R : Type} (cr : CRing R) (a b : R) :
    cr.mul (cr.neg a) (cr.neg b) = cr.mul a b := by
  rw [cr_neg_mul, cr_mul_neg, cr_neg_neg]

private theorem foldl_add_shift {R : Type} (cr : CRing R) {α : Type}
    (f : α → R) (l : List α) (acc : R) :
    l.foldl (fun s x => cr.add s (f x)) acc =
      cr.add acc (l.foldl (fun s x => cr.add s (f x)) cr.zero) := by
  induction l generalizing acc with
  | nil => simp only [List.foldl_nil, cr_add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, cr.zero_add]
    rw [ih (cr.add acc (f x)), ih (f x), cr.add_assoc]

private theorem finSum_add_gen {R : Type} (cr : CRing R) {α : Type} (l : List α) (f g : α → R) :
    l.foldl (fun s x => cr.add s (cr.add (f x) (g x))) cr.zero =
      cr.add (l.foldl (fun s x => cr.add s (f x)) cr.zero)
        (l.foldl (fun s x => cr.add s (g x)) cr.zero) := by
  induction l with
  | nil => simp only [List.foldl_nil, cr.zero_add]
  | cons x xs ih =>
    simp only [List.foldl_cons, cr.zero_add]
    rw [foldl_add_shift cr (fun y => cr.add (f y) (g y)) xs,
      foldl_add_shift cr f xs, foldl_add_shift cr g xs, ih]
    rw [cr.add_assoc (f x) (g x),
      ← cr.add_assoc (g x) (xs.foldl (fun s y => cr.add s (f y)) cr.zero),
      cr.add_comm (g x) (xs.foldl (fun s y => cr.add s (f y)) cr.zero),
      cr.add_assoc (xs.foldl (fun s y => cr.add s (f y)) cr.zero) (g x),
      ← cr.add_assoc (f x)]

private theorem finSum_ext_add {R : Type} (cr : CRing R) {m : Nat} (f g : Fin m → R) :
    finSum cr (fun i => cr.add (f i) (g i)) = cr.add (finSum cr f) (finSum cr g) :=
  finSum_add_gen cr (List.finRange m) f g

private theorem finSum_zero {R : Type} (cr : CRing R) {m : Nat} :
    finSum cr (fun _ : Fin m => cr.zero) = cr.zero := by
  unfold finSum
  have hz : ∀ l : List (Fin m), l.foldl (fun s _ => cr.add s cr.zero) cr.zero = cr.zero := by
    intro l
    induction l with
    | nil => rfl
    | cons _ xs ih =>
      simp only [List.foldl_cons, cr.zero_add]
      exact ih
  exact hz (List.finRange m)

private theorem finSum_neg {R : Type} (cr : CRing R) {m : Nat} (f : Fin m → R) :
    finSum cr (fun i => cr.neg (f i)) = cr.neg (finSum cr f) := by
  have h : cr.add (finSum cr f) (finSum cr (fun i => cr.neg (f i))) = cr.zero := by
    rw [← finSum_ext_add]
    have h0 : (fun i => cr.add (f i) (cr.neg (f i))) = (fun _ => cr.zero) :=
      funext fun i => cr.add_neg (f i)
    rw [h0, finSum_zero]
  have h2 := congrArg (fun z => cr.add (cr.neg (finSum cr f)) z) h
  rw [← cr.add_assoc, cr_neg_add_cancel, cr.zero_add, cr_add_zero] at h2
  exact h2

private theorem finSum_split {R : Type} (cr : CRing R) (a b : Nat) (f : Fin (a + b) → R) :
    finSum cr f =
      cr.add (finSum cr (fun i : Fin a => f ⟨i.1, by omega⟩))
        (finSum cr (fun j : Fin b => f ⟨a + j.1, by omega⟩)) := by
  unfold finSum
  have hrange : List.finRange (a + b) =
      (List.finRange a).map (fun i : Fin a => (⟨i.1, by omega⟩ : Fin (a + b))) ++
      (List.finRange b).map (fun j : Fin b => (⟨a + j.1, by omega⟩ : Fin (a + b))) := by
    apply List.ext_getElem
    · simp [List.length_finRange]
    · intro n hn1 hn2
      simp only [List.getElem_finRange, List.getElem_append, List.length_map,
        List.length_finRange, List.getElem_map]
      split
      · rfl
      · simp [Fin.ext_iff]; omega
  rw [hrange, List.foldl_append, foldl_add_shift cr f _]
  have hmap1 : ∀ (l : List (Fin a)) (g : Fin a → Fin (a + b)),
      (l.map g).foldl (fun s x => cr.add s (f x)) cr.zero =
        l.foldl (fun s x => cr.add s (f (g x))) cr.zero := by
    intro l g
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, cr.zero_add]
      rw [foldl_add_shift cr f (xs.map g), foldl_add_shift cr (fun y => f (g y)) xs, ih]
  have hmap2 : ∀ (l : List (Fin b)) (g : Fin b → Fin (a + b)),
      (l.map g).foldl (fun s x => cr.add s (f x)) cr.zero =
        l.foldl (fun s x => cr.add s (f (g x))) cr.zero := by
    intro l g
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, cr.zero_add]
      rw [foldl_add_shift cr f (xs.map g), foldl_add_shift cr (fun y => f (g y)) xs, ih]
  rw [hmap1, hmap2]

private theorem finSum_3 {R : Type} (cr : CRing R) (f : Fin 3 → R) :
    finSum cr f = cr.add (cr.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩) := by
  unfold finSum
  change cr.add (cr.add (cr.add cr.zero (f ⟨0, by omega⟩)) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩) = _
  rw [cr.zero_add]

/-! ### Section 2: Part 1 (Peskine–Szpiro Dual Mapping Cone) and Part 2 (Linkage) -/

theorem part1_dual_cone :
    ∀ (R : Type) (cr : CRing R) (b1 b2 t : Nat) (x1 x2 x3 : R)
      (F : FreeComplex3 cr b1 b2 t) (M : KoszulChainMap3 x1 x2 x3 F),
      ∃ C : FreeComplex3 cr (t + 3) (b2 + 3) b1,
        (∀ k : Fin t, C.d1 ⟨k.1, by omega⟩ = M.a3 k ⟨0, by omega⟩) ∧
        C.d1 ⟨t, by omega⟩ = x3 ∧
        C.d1 ⟨t + 1, by omega⟩ = cr.neg x2 ∧
        C.d1 ⟨t + 2, by omega⟩ = x1 := by
  intro R cr b1 b2 t x1 x2 x3 F M
  let d1' : Fin (t + 3) → R := fun k =>
    if hk : k.1 < t then M.a3 ⟨k.1, hk⟩ ⟨0, by omega⟩
    else koszulD3 cr x1 x2 x3 ⟨k.1 - t, by omega⟩ ⟨0, by omega⟩
  let d2' : Fin (t + 3) → Fin (b2 + 3) → R := fun k j =>
    if hk : k.1 < t then
      if hj : j.1 < b2 then F.d3 ⟨j.1, hj⟩ ⟨k.1, hk⟩ else cr.zero
    else
      if hj : j.1 < b2 then cr.neg (M.a2 ⟨j.1, hj⟩ ⟨k.1 - t, by omega⟩)
      else koszulD2 cr x1 x2 x3 ⟨j.1 - b2, by omega⟩ ⟨k.1 - t, by omega⟩
  let d3' : Fin (b2 + 3) → Fin b1 → R := fun j i =>
    if hj : j.1 < b2 then F.d2 i ⟨j.1, hj⟩
    else M.a1 i ⟨j.1 - b2, by omega⟩
  have hd1_d2 : ∀ j : Fin (b2 + 3), finSum cr (fun k => cr.mul (d1' k) (d2' k j)) = cr.zero := by
    intro j
    rw [finSum_split cr t 3]
    by_cases hj : j.1 < b2
    · have hleft : finSum cr (fun k : Fin t => cr.mul (d1' ⟨k.1, by omega⟩) (d2' ⟨k.1, by omega⟩ j)) =
          finSum cr (fun k : Fin t => cr.mul (F.d3 ⟨j.1, hj⟩ k) (M.a3 k ⟨0, by omega⟩)) := by
        congr 1; funext k
        simp only [d1', d2', k.isLt, ↓reduceDIte, hj, cr.mul_comm]
      have hright : finSum cr (fun s : Fin 3 => cr.mul (d1' ⟨t + s.1, by omega⟩) (d2' ⟨t + s.1, by omega⟩ j)) =
          cr.neg (finSum cr (fun s : Fin 3 => cr.mul (M.a2 ⟨j.1, hj⟩ s) (koszulD3 cr x1 x2 x3 s ⟨0, by omega⟩))) := by
        rw [← finSum_neg]
        congr 1; funext s
        have hnt : ¬ (t + s.1 < t) := by omega
        simp only [d1', d2', hnt, ↓reduceDIte, hj, Nat.add_sub_cancel_left]
        rw [cr_mul_neg, cr.mul_comm]
      rw [hleft, hright, M.comm3 ⟨j.1, hj⟩ ⟨0, by omega⟩, cr.add_neg]
    · have hleft : finSum cr (fun k : Fin t => cr.mul (d1' ⟨k.1, by omega⟩) (d2' ⟨k.1, by omega⟩ j)) = cr.zero := by
        have hz : (fun k : Fin t => cr.mul (d1' ⟨k.1, by omega⟩) (d2' ⟨k.1, by omega⟩ j)) =
            (fun _ => cr.zero) := by
          funext k
          simp only [d1', d2', k.isLt, ↓reduceDIte, hj, cr_mul_zero]
        rw [hz, finSum_zero]
      have hright : finSum cr (fun s : Fin 3 => cr.mul (d1' ⟨t + s.1, by omega⟩) (d2' ⟨t + s.1, by omega⟩ j)) = cr.zero := by
        rw [finSum_3]
        have hnt0 : ¬ (t + 0 < t) := by omega
        have hnt1 : ¬ (t + 1 < t) := by omega
        have hnt2 : ¬ (t + 2 < t) := by omega
        simp only [d1', d2', hnt0, hnt1, hnt2, hj, ↓reduceDIte, Nat.add_sub_cancel_left]
        rcases j with ⟨jj, hjj⟩
        have hsub : jj - b2 = 0 ∨ jj - b2 = 1 ∨ jj - b2 = 2 := by omega
        rcases hsub with hs | hs | hs <;> simp only [hs, koszulD3, koszulD2]
        · rw [cr_mul_zero, cr_add_zero, cr_mul_neg, cr_neg_mul_neg, cr.mul_comm x3 x2, cr_neg_add_cancel]
        · rw [cr_mul_zero, cr.mul_comm x3 x1, cr_mul_neg, cr.add_assoc, cr.zero_add, cr.add_neg]
        · rw [cr_mul_zero, cr.zero_add, cr_neg_mul, cr.mul_comm x2 x1, cr_neg_add_cancel]
      rw [hleft, hright, cr.zero_add]
  have hd2_d3 : ∀ k : Fin (t + 3), ∀ i : Fin b1,
      finSum cr (fun j => cr.mul (d2' k j) (d3' j i)) = cr.zero := by
    intro k i
    rw [finSum_split cr b2 3]
    by_cases hk : k.1 < t
    · have hleft : finSum cr (fun j : Fin b2 => cr.mul (d2' k ⟨j.1, by omega⟩) (d3' ⟨j.1, by omega⟩ i)) =
          finSum cr (fun j : Fin b2 => cr.mul (F.d2 i j) (F.d3 j ⟨k.1, hk⟩)) := by
        congr 1; funext j
        simp only [d2', d3', hk, j.isLt, ↓reduceDIte, cr.mul_comm]
      have hright : finSum cr (fun u : Fin 3 => cr.mul (d2' k ⟨b2 + u.1, by omega⟩) (d3' ⟨b2 + u.1, by omega⟩ i)) =
          cr.zero := by
        have hz : (fun u : Fin 3 => cr.mul (d2' k ⟨b2 + u.1, by omega⟩) (d3' ⟨b2 + u.1, by omega⟩ i)) =
            (fun _ => cr.zero) := by
          funext u
          have hnb : ¬ (b2 + u.1 < b2) := by omega
          simp only [d2', hk, hnb, ↓reduceDIte, cr_zero_mul]
        rw [hz, finSum_zero]
      rw [hleft, hright, F.d2_d3 i ⟨k.1, hk⟩, cr.zero_add]
    · have hleft : finSum cr (fun j : Fin b2 => cr.mul (d2' k ⟨j.1, by omega⟩) (d3' ⟨j.1, by omega⟩ i)) =
          cr.neg (finSum cr (fun j : Fin b2 => cr.mul (F.d2 i j) (M.a2 j ⟨k.1 - t, by omega⟩))) := by
        rw [← finSum_neg]
        congr 1; funext j
        simp only [d2', d3', hk, j.isLt, ↓reduceDIte]
        rw [cr_neg_mul, cr.mul_comm]
      have hright : finSum cr (fun u : Fin 3 => cr.mul (d2' k ⟨b2 + u.1, by omega⟩) (d3' ⟨b2 + u.1, by omega⟩ i)) =
          finSum cr (fun u : Fin 3 => cr.mul (M.a1 i u) (koszulD2 cr x1 x2 x3 u ⟨k.1 - t, by omega⟩)) := by
        congr 1; funext u
        have hnb : ¬ (b2 + u.1 < b2) := by omega
        simp only [d2', d3', hk, hnb, ↓reduceDIte, Nat.add_sub_cancel_left, cr.mul_comm]
      rw [hleft, hright, M.comm2 i ⟨k.1 - t, by omega⟩, cr_neg_add_cancel]
  refine ⟨⟨d1', d2', d3', hd1_d2, hd2_d3⟩, ?_, ?_, ?_, ?_⟩
  · intro k; simp only [d1', k.isLt, ↓reduceDIte]
  · have hnt : ¬ (t < t) := by omega
    simp only [d1', hnt, ↓reduceDIte, Nat.sub_self, koszulD3]
  · have hnt : ¬ (t + 1 < t) := by omega
    simp only [d1', hnt, ↓reduceDIte, Nat.add_sub_cancel_left, koszulD3]
  · have hnt : ¬ (t + 2 < t) := by omega
    simp only [d1', hnt, ↓reduceDIte, Nat.add_sub_cancel_left, koszulD3]

theorem part2_linkage_symm :
    ∀ (R : Type) (cr : CRing R) (x1 x2 x3 : R) (I J : Ideal cr),
      DirectlyLinked cr x1 x2 x3 I J → DirectlyLinked cr x1 x2 x3 J I := by
  intro R cr x1 x2 x3 I J ⟨hreg, hsubI, hsubJ, hcolJ, hcolI⟩
  exact ⟨hreg, hsubJ, hsubI, hcolI, hcolJ⟩

theorem part2_colon_mono :
    ∀ (R : Type) (cr : CRing R) (K I I' : Ideal cr),
      idealSub I I' → ∀ r, colonMem K I' r → colonMem K I r := by
  intro R cr K I I' hsub r hr j hj
  exact hr j (hsub j hj)

/-! ### Section 3: Concrete Ring `Poly3` (`ℤ[[x, y, z]]`) and Regular Sequence `(x², y², z²)` -/

private theorem int_foldl_add_shift {α : Type} (f : α → Int) (l : List α) (acc : Int) :
    l.foldl (fun s x => s + f x) acc = acc + l.foldl (fun s x => s + f x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (acc + f x), ih (f x), Int.add_assoc]

private theorem int_foldl_ext {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun s x => s + f x) 0 = l.foldl (fun s x => s + g x) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [int_foldl_add_shift f xs, int_foldl_add_shift g xs,
      h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem int_foldl_zero {α : Type} (l : List α) :
    l.foldl (fun s (_ : α) => s + (0 : Int)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih =>
    simp only [List.foldl_cons]
    rw [int_foldl_add_shift (fun _ => (0 : Int)) xs, Int.zero_add, Int.zero_add]
    exact ih

private theorem int_foldl_add {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun s x => s + (f x + g x)) 0 =
      l.foldl (fun s x => s + f x) 0 + l.foldl (fun s x => s + g x) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [int_foldl_add_shift (fun y => f y + g y) xs,
      int_foldl_add_shift f xs, int_foldl_add_shift g xs, ih]
    omega

private theorem int_foldl_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    l.foldl (fun s x => s + c * f x) 0 = c * l.foldl (fun s x => s + f x) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [int_foldl_add_shift (fun y => c * f y) xs, int_foldl_add_shift f xs, ih, Int.mul_add]

private theorem int_foldl_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    l.foldl (fun s x => s + f x * c) 0 = l.foldl (fun s x => s + f x) 0 * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [int_foldl_add_shift (fun y => f y * c) xs, int_foldl_add_shift f xs, ih, Int.add_mul]

private theorem int_foldl_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    la.foldl (fun s a => s + lb.foldl (fun t b => t + f a b) 0) 0 =
      lb.foldl (fun t b => t + la.foldl (fun s a => s + f a b) 0) 0 := by
  induction la with
  | nil =>
    simp only [List.foldl_nil]
    have hz : lb.foldl (fun t (_ : β) => t + (0 : Int)) 0 = 0 := int_foldl_zero lb
    exact hz.symm
  | cons a as ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [int_foldl_add_shift _ as, ih, ← int_foldl_add lb]
    apply int_foldl_ext
    intro b _
    rw [int_foldl_add_shift (fun x => f x b) as (f a b)]

private theorem int_foldl_range_rev (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl (fun s i => s + f i) 0 =
      (List.range (n + 1)).foldl (fun s i => s + f (n - i)) 0 := by
  have hrev : (List.range (n + 1)).reverse = (List.range (n + 1)).map (fun i => n - i) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_reverse, List.length_range, List.getElem_range, List.getElem_map]
      omega
  have hfold_rev : ∀ (l : List Nat),
      l.foldl (fun s i => s + f i) 0 = l.reverse.foldl (fun s i => s + f i) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil, Int.zero_add]
      rw [int_foldl_add_shift f xs, ih, Int.add_comm]
  rw [hfold_rev, hrev]
  have hmap : ∀ (l : List Nat) (g : Nat → Nat),
      (l.map g).foldl (fun s i => s + f i) 0 = l.foldl (fun s i => s + f (g i)) 0 := by
    intro l g
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, Int.zero_add]
      rw [int_foldl_add_shift f (xs.map g), int_foldl_add_shift (fun y => f (g y)) xs, ih]
  exact hmap (List.range (n + 1)) (fun i => n - i)

private theorem int_foldl_range_tri (n : Nat) (F : Nat → Nat → Nat → Int) :
    (List.range (n + 1)).foldl (fun s i =>
      s + (List.range (i + 1)).foldl (fun t u => t + F u (i - u) (n - i)) 0) 0 =
    (List.range (n + 1)).foldl (fun s u =>
      s + (List.range (n - u + 1)).foldl (fun t v => t + F u v (n - u - v)) 0) 0 := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have hr : List.range (n + 2) = List.range (n + 1) ++ [n + 1] := List.range_succ
    have hsplit_lhs :
        (List.range (n + 1)).foldl (fun s i =>
          s + (List.range (i + 1)).foldl (fun t u => t + F u (i - u) (n + 1 - i)) 0) 0 =
        (List.range (n + 1)).foldl (fun s u =>
          s + (List.range (n - u + 1)).foldl (fun t v => t + F u v (n + 1 - u - v)) 0) 0 := by
      have ih' := ih (fun u v w => F u v (w + 1))
      have h1 : (List.range (n + 1)).foldl (fun s i =>
          s + (List.range (i + 1)).foldl (fun t u => t + F u (i - u) (n + 1 - i)) 0) 0 =
        (List.range (n + 1)).foldl (fun s i =>
          s + (List.range (i + 1)).foldl (fun t u => t + F u (i - u) (n - i + 1)) 0) 0 := by
        apply int_foldl_ext
        intro i hi
        apply int_foldl_ext
        intro u _
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
        have heq : n + 1 - i = n - i + 1 := by omega
        rw [heq]
      rw [h1, ih']
      apply int_foldl_ext
      intro u hu
      apply int_foldl_ext
      intro v hv
      have hu' : u ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hu)
      have hv' : v ≤ n - u := Nat.lt_succ_iff.mp (List.mem_range.mp hv)
      have heq : n - u - v + 1 = n + 1 - u - v := by omega
      rw [heq]
    have hsplit_last :
        (List.range (n + 2)).foldl (fun t u => t + F u (n + 1 - u) 0) 0 =
        (List.range (n + 1)).foldl (fun t u => t + F u (n + 1 - u) 0) 0 + F (n + 1) 0 0 := by
      rw [hr, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.sub_self]
    have hrhs :
        (List.range (n + 2)).foldl (fun s u =>
          s + (List.range (n + 1 - u + 1)).foldl (fun t v => t + F u v (n + 1 - u - v)) 0) 0 =
        (List.range (n + 1)).foldl (fun s u =>
          s + (List.range (n + 1 - u + 1)).foldl (fun t v => t + F u v (n + 1 - u - v)) 0) 0 +
          F (n + 1) 0 0 := by
      rw [hr, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.sub_self]
      have hr1 : List.range (0 + 1) = [0] := rfl
      rw [hr1, List.foldl_cons, List.foldl_nil, Int.zero_add, Nat.sub_zero]
    have hrhs_in :
        (List.range (n + 1)).foldl (fun s u =>
          s + (List.range (n + 1 - u + 1)).foldl (fun t v => t + F u v (n + 1 - u - v)) 0) 0 =
        (List.range (n + 1)).foldl (fun s u =>
          s + ((List.range (n - u + 1)).foldl (fun t v => t + F u v (n + 1 - u - v)) 0 +
            F u (n + 1 - u) 0)) 0 := by
      apply int_foldl_ext
      intro u hu
      have hu' : u ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hu)
      have hru : n + 1 - u = n - u + 1 := by omega
      rw [hru, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hru, Nat.sub_self]
    have hlhs_main :
        (List.range (n + 2)).foldl (fun s i =>
          s + (List.range (i + 1)).foldl (fun t u => t + F u (i - u) (n + 1 - i)) 0) 0 =
        (List.range (n + 1)).foldl (fun s i =>
          s + (List.range (i + 1)).foldl (fun t u => t + F u (i - u) (n + 1 - i)) 0) 0 +
          (List.range (n + 2)).foldl (fun t u => t + F u (n + 1 - u) 0) 0 := by
      rw [hr, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.sub_self, ← hr]
    change (List.range (n + 2)).foldl (fun s i =>
        s + (List.range (i + 1)).foldl (fun t u => t + F u (i - u) (n + 1 - i)) 0) 0 =
      (List.range (n + 2)).foldl (fun s u =>
        s + (List.range (n + 1 - u + 1)).foldl (fun t v => t + F u v (n + 1 - u - v)) 0) 0
    rw [hlhs_main, hsplit_lhs, hsplit_last, hrhs, hrhs_in, int_foldl_add]
    omega

private theorem poly3Mul_comm (f g : Poly3) : poly3Mul f g = poly3Mul g f := by
  funext a b c
  unfold poly3Mul
  rw [int_foldl_range_rev a]
  apply int_foldl_ext; intro i hi
  rw [int_foldl_range_rev b]
  apply int_foldl_ext; intro j hj
  rw [int_foldl_range_rev c]
  apply int_foldl_ext; intro k hk
  have hi' : i ≤ a := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  have hj' : j ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  have hk' : k ≤ c := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  have ha : a - (a - i) = i := by omega
  have hb : b - (b - j) = j := by omega
  have hc : c - (c - k) = k := by omega
  rw [ha, hb, hc, Int.mul_comm]

private theorem range_succ_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    cases i with
    | zero => simp
    | succ i => simp

private theorem poly3_one_mul (f : Poly3) : poly3Mul (mon3 0 0 0) f = f := by
  funext a b c
  unfold poly3Mul mon3
  have h1 : (List.range (a + 1)).foldl (fun acc i =>
      acc + (List.range (b + 1)).foldl (fun acc2 j =>
        acc2 + (List.range (c + 1)).foldl (fun acc3 k =>
          acc3 + (if i = 0 ∧ j = 0 ∧ k = 0 then (1 : Int) else 0) * f (a - i) (b - j) (c - k)) 0) 0) 0 =
      (List.range (a + 1)).foldl (fun acc i =>
        acc + (if i = 0 then f (a - i) b c else 0)) 0 := by
    apply int_foldl_ext; intro i _
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, true_and]
      have h2 : (List.range (b + 1)).foldl (fun acc2 j =>
          acc2 + (List.range (c + 1)).foldl (fun acc3 k =>
            acc3 + (if j = 0 ∧ k = 0 then (1 : Int) else 0) * f (a - 0) (b - j) (c - k)) 0) 0 =
          (List.range (b + 1)).foldl (fun acc2 j =>
            acc2 + (if j = 0 then f (a - 0) (b - j) c else 0)) 0 := by
        apply int_foldl_ext; intro j _
        by_cases hj : j = 0
        · subst hj; simp only [true_and]
          have h3 : (List.range (c + 1)).foldl (fun acc3 k =>
              acc3 + (if k = 0 then (1 : Int) else 0) * f (a - 0) (b - 0) (c - k)) 0 =
              f (a - 0) (b - 0) c := by
            have hc := range_succ_cons c
            rw [hc, List.foldl_cons, Int.zero_add]
            have hz : ((List.range c).map (· + 1)).foldl (fun acc3 k =>
                acc3 + (if k = 0 then (1 : Int) else 0) * f (a - 0) (b - 0) (c - k))
                ((if (0 : Nat) = 0 then (1 : Int) else 0) * f (a - 0) (b - 0) (c - 0)) =
                (if (0 : Nat) = 0 then (1 : Int) else 0) * f (a - 0) (b - 0) (c - 0) := by
              rw [int_foldl_add_shift]
              have hz2 : ((List.range c).map (· + 1)).foldl (fun acc3 k =>
                  acc3 + (if k = 0 then (1 : Int) else 0) * f (a - 0) (b - 0) (c - k)) 0 = 0 := by
                have heq : ((List.range c).map (· + 1)).foldl (fun acc3 k =>
                    acc3 + (if k = 0 then (1 : Int) else 0) * f (a - 0) (b - 0) (c - k)) 0 =
                  ((List.range c).map (· + 1)).foldl (fun acc3 _ => acc3 + (0 : Int)) 0 := by
                  apply int_foldl_ext; intro k hk
                  simp only [List.mem_map] at hk
                  rcases hk with ⟨m, _, rfl⟩
                  simp
                rw [heq, int_foldl_zero]
              rw [hz2, Int.add_zero]
            rw [hz]; simp
          rw [h3]; simp
        · have hz : (List.range (c + 1)).foldl (fun acc3 k =>
              acc3 + (if j = 0 ∧ k = 0 then (1 : Int) else 0) * f (a - 0) (b - j) (c - k)) 0 = 0 := by
            have heq : (List.range (c + 1)).foldl (fun acc3 k =>
                acc3 + (if j = 0 ∧ k = 0 then (1 : Int) else 0) * f (a - 0) (b - j) (c - k)) 0 =
              (List.range (c + 1)).foldl (fun acc3 _ => acc3 + (0 : Int)) 0 := by
              apply int_foldl_ext; intro k _; simp [hj]
            rw [heq, int_foldl_zero]
          rw [hz]; simp [hj]
      rw [h2]
      have hb := range_succ_cons b
      rw [hb, List.foldl_cons, Int.zero_add, int_foldl_add_shift]
      have hzb : ((List.range b).map (· + 1)).foldl (fun acc2 j =>
          acc2 + (if j = 0 then f (a - 0) (b - j) c else 0)) 0 = 0 := by
        have heq : ((List.range b).map (· + 1)).foldl (fun acc2 j =>
            acc2 + (if j = 0 then f (a - 0) (b - j) c else 0)) 0 =
          ((List.range b).map (· + 1)).foldl (fun acc2 _ => acc2 + (0 : Int)) 0 := by
          apply int_foldl_ext; intro j hj
          simp only [List.mem_map] at hj
          rcases hj with ⟨m, _, rfl⟩
          simp
        rw [heq, int_foldl_zero]
      rw [hzb, Int.add_zero]; simp
    · have hzb : (List.range (b + 1)).foldl (fun acc2 j =>
          acc2 + (List.range (c + 1)).foldl (fun acc3 k =>
            acc3 + (if i = 0 ∧ j = 0 ∧ k = 0 then (1 : Int) else 0) * f (a - i) (b - j) (c - k)) 0) 0 = 0 := by
        have heq : (List.range (b + 1)).foldl (fun acc2 j =>
            acc2 + (List.range (c + 1)).foldl (fun acc3 k =>
              acc3 + (if i = 0 ∧ j = 0 ∧ k = 0 then (1 : Int) else 0) * f (a - i) (b - j) (c - k)) 0) 0 =
          (List.range (b + 1)).foldl (fun acc2 _ => acc2 + (0 : Int)) 0 := by
          apply int_foldl_ext; intro j _
          have heqc : (List.range (c + 1)).foldl (fun acc3 k =>
              acc3 + (if i = 0 ∧ j = 0 ∧ k = 0 then (1 : Int) else 0) * f (a - i) (b - j) (c - k)) 0 =
            (List.range (c + 1)).foldl (fun acc3 _ => acc3 + (0 : Int)) 0 := by
            apply int_foldl_ext; intro k _; simp [hi]
          rw [heqc, int_foldl_zero]
        rw [heq, int_foldl_zero]
      rw [hzb]; simp [hi]
  rw [h1]
  have ha := range_succ_cons a
  rw [ha, List.foldl_cons, Int.zero_add, int_foldl_add_shift]
  have hza : ((List.range a).map (· + 1)).foldl (fun acc i =>
      acc + (if i = 0 then f (a - i) b c else 0)) 0 = 0 := by
    have heq : ((List.range a).map (· + 1)).foldl (fun acc i =>
        acc + (if i = 0 then f (a - i) b c else 0)) 0 =
      ((List.range a).map (· + 1)).foldl (fun acc _ => acc + (0 : Int)) 0 := by
      apply int_foldl_ext; intro i hi
      simp only [List.mem_map] at hi
      rcases hi with ⟨m, _, rfl⟩
      simp
    rw [heq, int_foldl_zero]
  rw [hza, Int.add_zero]; simp

private theorem poly3_left_distrib (f g h : Poly3) :
    poly3Mul f (fun a b c => g a b c + h a b c) =
      fun a b c => poly3Mul f g a b c + poly3Mul f h a b c := by
  funext a b c
  unfold poly3Mul
  have h1 : (List.range (a + 1)).foldl (fun acc i =>
      acc + (List.range (b + 1)).foldl (fun acc2 j =>
        acc2 + (List.range (c + 1)).foldl (fun acc3 k =>
          acc3 + f i j k * (g (a - i) (b - j) (c - k) + h (a - i) (b - j) (c - k))) 0) 0) 0 =
      (List.range (a + 1)).foldl (fun acc i =>
        acc + ((List.range (b + 1)).foldl (fun acc2 j =>
            acc2 + (List.range (c + 1)).foldl (fun acc3 k =>
              acc3 + f i j k * g (a - i) (b - j) (c - k)) 0) 0 +
          (List.range (b + 1)).foldl (fun acc2 j =>
            acc2 + (List.range (c + 1)).foldl (fun acc3 k =>
              acc3 + f i j k * h (a - i) (b - j) (c - k)) 0) 0)) 0 := by
    apply int_foldl_ext; intro i _
    rw [← int_foldl_add]
    apply int_foldl_ext; intro j _
    rw [← int_foldl_add]
    apply int_foldl_ext; intro k _
    exact Int.mul_add _ _ _
  rw [h1, int_foldl_add]

private theorem poly3Mul_assoc (f g h : Poly3) :
    poly3Mul (poly3Mul f g) h = poly3Mul f (poly3Mul g h) := by
  funext a b c
  unfold poly3Mul
  have step1 :
      (List.range (a + 1)).foldl (fun acc i =>
        acc + (List.range (b + 1)).foldl (fun acc2 j =>
          acc2 + (List.range (c + 1)).foldl (fun acc3 k =>
            acc3 + (List.range (i + 1)).foldl (fun a1 i1 =>
              a1 + (List.range (j + 1)).foldl (fun a2 j1 =>
                a2 + (List.range (k + 1)).foldl (fun a3 k1 =>
                  a3 + f i1 j1 k1 * g (i - i1) (j - j1) (k - k1)) 0) 0) 0 *
              h (a - i) (b - j) (c - k)) 0) 0) 0 =
      (List.range (a + 1)).foldl (fun acc i =>
        acc + (List.range (i + 1)).foldl (fun a1 i1 =>
          a1 + (List.range (b + 1)).foldl (fun acc2 j =>
            acc2 + (List.range (j + 1)).foldl (fun a2 j1 =>
              a2 + (List.range (c + 1)).foldl (fun acc3 k =>
                acc3 + (List.range (k + 1)).foldl (fun a3 k1 =>
                  a3 + f i1 j1 k1 * (g (i - i1) (j - j1) (k - k1) * h (a - i) (b - j) (c - k))) 0) 0) 0) 0) 0) 0 := by
    apply int_foldl_ext; intro i _
    have hswap1 :
        (List.range (b + 1)).foldl (fun acc2 j =>
          acc2 + (List.range (c + 1)).foldl (fun acc3 k =>
            acc3 + (List.range (i + 1)).foldl (fun a1 i1 =>
              a1 + (List.range (j + 1)).foldl (fun a2 j1 =>
                a2 + (List.range (k + 1)).foldl (fun a3 k1 =>
                  a3 + f i1 j1 k1 * g (i - i1) (j - j1) (k - k1)) 0) 0) 0 *
              h (a - i) (b - j) (c - k)) 0) 0 =
        (List.range (b + 1)).foldl (fun acc2 j =>
          acc2 + (List.range (i + 1)).foldl (fun a1 i1 =>
            a1 + (List.range (c + 1)).foldl (fun acc3 k =>
              acc3 + (List.range (j + 1)).foldl (fun a2 j1 =>
                a2 + (List.range (k + 1)).foldl (fun a3 k1 =>
                  a3 + f i1 j1 k1 * (g (i - i1) (j - j1) (k - k1) * h (a - i) (b - j) (c - k))) 0) 0) 0) 0) 0 := by
      apply int_foldl_ext; intro j _
      have hmul :
          (List.range (c + 1)).foldl (fun acc3 k =>
            acc3 + (List.range (i + 1)).foldl (fun a1 i1 =>
              a1 + (List.range (j + 1)).foldl (fun a2 j1 =>
                a2 + (List.range (k + 1)).foldl (fun a3 k1 =>
                  a3 + f i1 j1 k1 * g (i - i1) (j - j1) (k - k1)) 0) 0) 0 *
              h (a - i) (b - j) (c - k)) 0 =
          (List.range (c + 1)).foldl (fun acc3 k =>
            acc3 + (List.range (i + 1)).foldl (fun a1 i1 =>
              a1 + (List.range (j + 1)).foldl (fun a2 j1 =>
                a2 + (List.range (k + 1)).foldl (fun a3 k1 =>
                  a3 + f i1 j1 k1 * (g (i - i1) (j - j1) (k - k1) * h (a - i) (b - j) (c - k))) 0) 0) 0) 0 := by
        apply int_foldl_ext; intro k _
        rw [← int_foldl_mul_right]
        apply int_foldl_ext; intro i1 _
        rw [← int_foldl_mul_right]
        apply int_foldl_ext; intro j1 _
        rw [← int_foldl_mul_right]
        apply int_foldl_ext; intro k1 _
        exact Int.mul_assoc _ _ _
      rw [hmul, int_foldl_swap (List.range (c + 1)) (List.range (i + 1))]
    rw [hswap1, int_foldl_swap (List.range (b + 1)) (List.range (i + 1))]
    apply int_foldl_ext; intro i1 _
    apply int_foldl_ext; intro j _
    rw [int_foldl_swap (List.range (c + 1)) (List.range (j + 1))]
  rw [step1]
  rw [int_foldl_range_tri a (fun i1 i2 i3 =>
    (List.range (b + 1)).foldl (fun acc2 j =>
      acc2 + (List.range (j + 1)).foldl (fun a2 j1 =>
        a2 + (List.range (c + 1)).foldl (fun acc3 k =>
          acc3 + (List.range (k + 1)).foldl (fun a3 k1 =>
            a3 + f i1 j1 k1 * (g i2 (j - j1) (k - k1) * h i3 (b - j) (c - k))) 0) 0) 0) 0)]
  apply int_foldl_ext; intro i1 _
  rw [int_foldl_swap (List.range (a - i1 + 1)) (List.range (b + 1))]
  have hswap_j1 :
      (List.range (b + 1)).foldl (fun t j =>
        t + (List.range (a - i1 + 1)).foldl (fun s i2 =>
          s + (List.range (j + 1)).foldl (fun a2 j1 =>
            a2 + (List.range (c + 1)).foldl (fun acc3 k =>
              acc3 + (List.range (k + 1)).foldl (fun a3 k1 =>
                a3 + f i1 j1 k1 * (g i2 (j - j1) (k - k1) * h (a - i1 - i2) (b - j) (c - k))) 0) 0) 0) 0) 0 =
      (List.range (b + 1)).foldl (fun t j =>
        t + (List.range (j + 1)).foldl (fun a2 j1 =>
          a2 + (List.range (a - i1 + 1)).foldl (fun s i2 =>
            s + (List.range (c + 1)).foldl (fun acc3 k =>
              acc3 + (List.range (k + 1)).foldl (fun a3 k1 =>
                a3 + f i1 j1 k1 * (g i2 (j - j1) (k - k1) * h (a - i1 - i2) (b - j) (c - k))) 0) 0) 0) 0) 0 := by
    apply int_foldl_ext; intro j _
    rw [int_foldl_swap (List.range (a - i1 + 1)) (List.range (j + 1))]
  rw [hswap_j1]
  rw [int_foldl_range_tri b (fun j1 j2 j3 =>
    (List.range (a - i1 + 1)).foldl (fun s i2 =>
      s + (List.range (c + 1)).foldl (fun acc3 k =>
        acc3 + (List.range (k + 1)).foldl (fun a3 k1 =>
          a3 + f i1 j1 k1 * (g i2 j2 (k - k1) * h (a - i1 - i2) j3 (c - k))) 0) 0) 0)]
  apply int_foldl_ext; intro j1 _
  have hswap_kc :
      (List.range (b - j1 + 1)).foldl (fun t j2 =>
        t + (List.range (a - i1 + 1)).foldl (fun s i2 =>
          s + (List.range (c + 1)).foldl (fun acc3 k =>
            acc3 + (List.range (k + 1)).foldl (fun a3 k1 =>
              a3 + f i1 j1 k1 * (g i2 j2 (k - k1) * h (a - i1 - i2) (b - j1 - j2) (c - k))) 0) 0) 0) 0 =
      (List.range (c + 1)).foldl (fun acc3 k =>
        acc3 + (List.range (k + 1)).foldl (fun a3 k1 =>
          a3 + (List.range (a - i1 + 1)).foldl (fun s i2 =>
            s + (List.range (b - j1 + 1)).foldl (fun t j2 =>
              t + f i1 j1 k1 * (g i2 j2 (k - k1) * h (a - i1 - i2) (b - j1 - j2) (c - k))) 0) 0) 0) 0 := by
    rw [int_foldl_swap (List.range (b - j1 + 1)) (List.range (a - i1 + 1))]
    have h0 : (List.range (a - i1 + 1)).foldl (fun s i2 =>
        s + (List.range (b - j1 + 1)).foldl (fun t j2 =>
          t + (List.range (c + 1)).foldl (fun acc3 k =>
            acc3 + (List.range (k + 1)).foldl (fun a3 k1 =>
              a3 + f i1 j1 k1 * (g i2 j2 (k - k1) * h (a - i1 - i2) (b - j1 - j2) (c - k))) 0) 0) 0) 0 =
        (List.range (a - i1 + 1)).foldl (fun s i2 =>
          s + (List.range (c + 1)).foldl (fun acc3 k =>
            acc3 + (List.range (b - j1 + 1)).foldl (fun t j2 =>
              t + (List.range (k + 1)).foldl (fun a3 k1 =>
                a3 + f i1 j1 k1 * (g i2 j2 (k - k1) * h (a - i1 - i2) (b - j1 - j2) (c - k))) 0) 0) 0) 0 := by
      apply int_foldl_ext; intro i2 _
      rw [int_foldl_swap (List.range (b - j1 + 1)) (List.range (c + 1))]
    rw [h0, int_foldl_swap (List.range (a - i1 + 1)) (List.range (c + 1))]
    apply int_foldl_ext; intro k _
    have h1 : (List.range (a - i1 + 1)).foldl (fun s i2 =>
        s + (List.range (b - j1 + 1)).foldl (fun t j2 =>
          t + (List.range (k + 1)).foldl (fun a3 k1 =>
            a3 + f i1 j1 k1 * (g i2 j2 (k - k1) * h (a - i1 - i2) (b - j1 - j2) (c - k))) 0) 0) 0 =
        (List.range (a - i1 + 1)).foldl (fun s i2 =>
          s + (List.range (k + 1)).foldl (fun a3 k1 =>
            a3 + (List.range (b - j1 + 1)).foldl (fun t j2 =>
              t + f i1 j1 k1 * (g i2 j2 (k - k1) * h (a - i1 - i2) (b - j1 - j2) (c - k))) 0) 0) 0 := by
      apply int_foldl_ext; intro i2 _
      rw [int_foldl_swap (List.range (b - j1 + 1)) (List.range (k + 1))]
    rw [h1, int_foldl_swap (List.range (a - i1 + 1)) (List.range (k + 1))]
  rw [hswap_kc]
  rw [int_foldl_range_tri c (fun k1 k2 k3 =>
    (List.range (a - i1 + 1)).foldl (fun s i2 =>
      s + (List.range (b - j1 + 1)).foldl (fun t j2 =>
        t + f i1 j1 k1 * (g i2 j2 k2 * h (a - i1 - i2) (b - j1 - j2) k3)) 0) 0)]
  apply int_foldl_ext; intro k1 _
  rw [int_foldl_swap (List.range (c - k1 + 1)) (List.range (a - i1 + 1))]
  have hinner :
      (List.range (a - i1 + 1)).foldl (fun s i2 =>
        s + (List.range (c - k1 + 1)).foldl (fun t k2 =>
          t + (List.range (b - j1 + 1)).foldl (fun u j2 =>
            u + f i1 j1 k1 * (g i2 j2 k2 * h (a - i1 - i2) (b - j1 - j2) (c - k1 - k2))) 0) 0) 0 =
      (List.range (a - i1 + 1)).foldl (fun s i2 =>
        s + f i1 j1 k1 * (List.range (b - j1 + 1)).foldl (fun u j2 =>
          u + (List.range (c - k1 + 1)).foldl (fun t k2 =>
            t + g i2 j2 k2 * h (a - i1 - i2) (b - j1 - j2) (c - k1 - k2)) 0) 0) 0 := by
    apply int_foldl_ext; intro i2 _
    rw [int_foldl_swap (List.range (c - k1 + 1)) (List.range (b - j1 + 1))]
    have hinner2 :
        (List.range (b - j1 + 1)).foldl (fun u j2 =>
          u + (List.range (c - k1 + 1)).foldl (fun t k2 =>
            t + f i1 j1 k1 * (g i2 j2 k2 * h (a - i1 - i2) (b - j1 - j2) (c - k1 - k2))) 0) 0 =
        (List.range (b - j1 + 1)).foldl (fun u j2 =>
          u + f i1 j1 k1 * (List.range (c - k1 + 1)).foldl (fun t k2 =>
            t + g i2 j2 k2 * h (a - i1 - i2) (b - j1 - j2) (c - k1 - k2)) 0) 0 := by
      apply int_foldl_ext; intro j2 _
      rw [← int_foldl_mul_left]
    rw [hinner2]
    rw [← int_foldl_mul_left]
  rw [hinner]
  rw [← int_foldl_mul_left]

private def poly3CRing : CRing Poly3 where
  zero := fun _ _ _ => 0
  one := mon3 0 0 0
  add := fun f g a b c => f a b c + g a b c
  neg := fun f a b c => -(f a b c)
  mul := poly3Mul
  add_assoc := fun f g h => by funext a b c; exact Int.add_assoc _ _ _
  add_comm := fun f g => by funext a b c; exact Int.add_comm _ _
  zero_add := fun f => by funext a b c; exact Int.zero_add _
  add_neg := fun f => by funext a b c; exact Int.add_right_neg _
  mul_assoc := poly3Mul_assoc
  mul_comm := poly3Mul_comm
  one_mul := poly3_one_mul
  left_distrib := poly3_left_distrib

/-! ### Section 4: `poly3Mul_mon3`, Regular Sequence `(x², y², z²)`, and `3×4` Annihilator -/

private theorem foldl_range_single (n p : Nat) (hp : p ≤ n) (g : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc i => acc + (if i = p then g i else 0)) 0 = g p := by
  induction n with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0; simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hpn : p = n + 1
    · subst hpn
      have hz : (List.range (n + 1)).foldl (fun acc i => acc + (if i = n + 1 then g i else 0)) 0 = 0 := by
        have heq : (List.range (n + 1)).foldl (fun acc i => acc + (if i = n + 1 then g i else 0)) 0 =
            (List.range (n + 1)).foldl (fun acc _ => acc + (0 : Int)) 0 := by
          apply int_foldl_ext; intro i hi
          have hi' : i ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
          have hne : i ≠ n + 1 := by omega
          simp [hne]
        rw [heq, int_foldl_zero]
      rw [hz, Int.zero_add]; simp
    · have hp' : p ≤ n := by omega
      rw [ih hp']
      have hnp : ¬ (n + 1 = p) := Ne.symm hpn
      simp [hnp]

private theorem foldl_range_single_zero (n p : Nat) (hp : ¬ (p ≤ n)) (g : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc i => acc + (if i = p then g i else 0)) 0 = 0 := by
  have heq : (List.range (n + 1)).foldl (fun acc i => acc + (if i = p then g i else 0)) 0 =
      (List.range (n + 1)).foldl (fun acc _ => acc + (0 : Int)) 0 := by
    apply int_foldl_ext; intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    have hne : i ≠ p := by omega
    simp [hne]
  rw [heq, int_foldl_zero]

private theorem poly3Mul_mon3 (f : Poly3) (p q r a b c : Nat) :
    poly3Mul f (mon3 p q r) a b c =
      if p ≤ a ∧ q ≤ b ∧ r ≤ c then f (a - p) (b - q) (c - r) else 0 := by
  rw [poly3Mul_comm]
  unfold poly3Mul mon3
  have h1 : (List.range (a + 1)).foldl (fun acc i =>
      acc + (List.range (b + 1)).foldl (fun acc2 j =>
        acc2 + (List.range (c + 1)).foldl (fun acc3 k =>
          acc3 + (if i = p ∧ j = q ∧ k = r then (1 : Int) else 0) * f (a - i) (b - j) (c - k)) 0) 0) 0 =
      (List.range (a + 1)).foldl (fun acc i =>
        acc + (if i = p then
          (if q ≤ b ∧ r ≤ c then f (a - i) (b - q) (c - r) else 0) else 0)) 0 := by
    apply int_foldl_ext; intro i _
    by_cases hi : i = p
    · subst hi; simp only [↓reduceIte, true_and]
      have h2 : (List.range (b + 1)).foldl (fun acc2 j =>
          acc2 + (List.range (c + 1)).foldl (fun acc3 k =>
            acc3 + (if j = q ∧ k = r then (1 : Int) else 0) * f (a - i) (b - j) (c - k)) 0) 0 =
          (List.range (b + 1)).foldl (fun acc2 j =>
            acc2 + (if j = q then (if r ≤ c then f (a - i) (b - j) (c - r) else 0) else 0)) 0 := by
        apply int_foldl_ext; intro j _
        by_cases hj : j = q
        · subst hj; simp only [↓reduceIte, true_and]
          have h3 : (List.range (c + 1)).foldl (fun acc3 k =>
              acc3 + (if k = r then (1 : Int) else 0) * f (a - i) (b - j) (c - k)) 0 =
              (List.range (c + 1)).foldl (fun acc3 k =>
                acc3 + (if k = r then f (a - i) (b - j) (c - k) else 0)) 0 := by
            apply int_foldl_ext; intro k _
            by_cases hk : k = r <;> simp [hk]
          rw [h3]
          by_cases hr : r ≤ c
          · simp only [hr, ↓reduceIte]
            exact foldl_range_single c r hr (fun k => f (a - i) (b - j) (c - k))
          · simp only [hr, ↓reduceIte]
            exact foldl_range_single_zero c r hr (fun k => f (a - i) (b - j) (c - k))
        · simp only [hj, ↓reduceIte, false_and, Int.zero_mul]
          have hz : (List.range (c + 1)).foldl (fun acc3 k => acc3 + (0 : Int)) 0 = 0 := int_foldl_zero _
          exact hz
      rw [h2]
      by_cases hq : q ≤ b
      · by_cases hr : r ≤ c
        · simp only [hq, hr, ↓reduceIte, and_self]
          have hres := foldl_range_single b q hq (fun j => if r ≤ c then f (a - i) (b - j) (c - r) else 0)
          simpa [hr] using hres
        · simp only [hq, hr, ↓reduceIte, and_false]
          have hres := foldl_range_single b q hq (fun j => if r ≤ c then f (a - i) (b - j) (c - r) else 0)
          simpa [hr] using hres
      · have hqr : ¬ (q ≤ b ∧ r ≤ c) := fun h => hq h.1
        simp only [hqr, ↓reduceIte]
        exact foldl_range_single_zero b q hq _
    · simp only [hi, ↓reduceIte, false_and, Int.zero_mul]
      have heq : (List.range (b + 1)).foldl (fun acc2 j =>
          acc2 + (List.range (c + 1)).foldl (fun acc3 k => acc3 + (0 : Int)) 0) 0 =
          (List.range (b + 1)).foldl (fun acc2 _ => acc2 + (0 : Int)) 0 := by
        apply int_foldl_ext; intro j _; exact int_foldl_zero _
      rw [heq, int_foldl_zero]
  rw [h1]
  by_cases hp : p ≤ a
  · by_cases hqr : q ≤ b ∧ r ≤ c
    · simp only [hp, hqr.1, hqr.2, ↓reduceIte, and_self]
      have hres := foldl_range_single a p hp (fun i => if q ≤ b ∧ r ≤ c then f (a - i) (b - q) (c - r) else 0)
      simpa [hqr] using hres
    · have hpqr : ¬ (p ≤ a ∧ q ≤ b ∧ r ≤ c) := fun h => hqr ⟨h.2.1, h.2.2⟩
      simp only [hpqr, ↓reduceIte]
      have hres := foldl_range_single a p hp (fun i => if q ≤ b ∧ r ≤ c then f (a - i) (b - q) (c - r) else 0)
      simpa [hqr] using hres
  · have hpqr : ¬ (p ≤ a ∧ q ≤ b ∧ r ≤ c) := fun h => hp h.1
    simp only [hpqr, ↓reduceIte]
    exact foldl_range_single_zero a p hp _

private theorem ideal3_poly3_char (f : Poly3) :
    ideal3Mem poly3CRing (mon3 2 0 0) (mon3 0 2 0) (mon3 0 0 2) f ↔
      (∀ a b c, a < 2 → b < 2 → c < 2 → f a b c = 0) := by
  constructor
  · rintro ⟨p, q, r, hf⟩ a b c ha hb hc
    rw [hf]
    change poly3Mul p (mon3 2 0 0) a b c +
      (poly3Mul q (mon3 0 2 0) a b c + poly3Mul r (mon3 0 0 2) a b c) = 0
    rw [poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3]
    have ha' : ¬ (2 ≤ a) := by omega
    have hb' : ¬ (2 ≤ b) := by omega
    have hc' : ¬ (2 ≤ c) := by omega
    simp [ha', hb', hc']
  · intro hf
    let p : Poly3 := fun a b c => f (a + 2) b c
    let q : Poly3 := fun a b c => if a < 2 then f a (b + 2) c else 0
    let r : Poly3 := fun a b c => if a < 2 ∧ b < 2 then f a b (c + 2) else 0
    refine ⟨p, q, r, ?_⟩
    funext a b c
    change f a b c = poly3Mul p (mon3 2 0 0) a b c +
      (poly3Mul q (mon3 0 2 0) a b c + poly3Mul r (mon3 0 0 2) a b c)
    rw [poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3]
    by_cases ha : 2 ≤ a
    · have ha0 : ¬ (a < 2) := by omega
      dsimp only [p, q, r]; simp [ha, ha0, show a - 2 + 2 = a by omega]
    · by_cases hb : 2 ≤ b
      · have ha' : a < 2 := by omega
        have hb0 : ¬ (b < 2) := by omega
        dsimp only [p, q, r]; simp [ha, ha', hb, hb0, show b - 2 + 2 = b by omega]
      · by_cases hc : 2 ≤ c
        · have ha' : a < 2 := by omega
          have hb' : b < 2 := by omega
          dsimp only [p, q, r]; simp [ha, ha', hb, hb', hc, show c - 2 + 2 = c by omega]
        · have ha' : a < 2 := by omega
          have hb' : b < 2 := by omega
          have hc' : c < 2 := by omega
          dsimp only [p, q, r]; simp [ha, hb, hc, hf a b c ha' hb' hc']

private theorem poly3_reg_seq3 :
    IsRegularSeq3 poly3CRing (mon3 2 0 0) (mon3 0 2 0) (mon3 0 0 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    funext a b c
    have h := congrFun (congrFun (congrFun hr (a + 2)) b) c
    change poly3Mul r (mon3 2 0 0) (a + 2) b c = 0 at h
    rw [poly3Mul_mon3] at h
    simp only [Nat.le_add_left, Nat.zero_le, and_self, ↓reduceIte, Nat.add_sub_cancel] at h
    exact h
  · intro r ⟨a, ha⟩
    let q : Poly3 := fun x y z => r (x + 2) y z
    refine ⟨q, ?_⟩
    funext x y z
    change r x y z = poly3Mul q (mon3 2 0 0) x y z
    rw [poly3Mul_mon3]
    by_cases hx : 2 ≤ x
    · dsimp only [q]; simp [hx, show x - 2 + 2 = x by omega]
    · simp only [hx, false_and, ↓reduceIte]
      have h := congrFun (congrFun (congrFun ha x) (y + 2)) z
      change poly3Mul r (mon3 0 2 0) x (y + 2) z = poly3Mul a (mon3 2 0 0) x (y + 2) z at h
      rw [poly3Mul_mon3, poly3Mul_mon3] at h
      simp only [hx, Nat.zero_le, Nat.le_add_left, and_self, ↓reduceIte, false_and,
        Nat.add_sub_cancel] at h
      exact h
  · intro r ⟨a, b, hab⟩
    let q1 : Poly3 := fun x y z => r (x + 2) y z
    let q2 : Poly3 := fun x y z => if x < 2 then r x (y + 2) z else 0
    refine ⟨q1, q2, ?_⟩
    funext x y z
    change r x y z = poly3Mul q1 (mon3 2 0 0) x y z +
      poly3Mul q2 (mon3 0 2 0) x y z
    rw [poly3Mul_mon3, poly3Mul_mon3]
    by_cases hx : 2 ≤ x
    · have hx0 : ¬ (x < 2) := by omega
      dsimp only [q1, q2]; simp [hx, hx0, show x - 2 + 2 = x by omega]
    · by_cases hy : 2 ≤ y
      · have hx' : x < 2 := by omega
        dsimp only [q1, q2]; simp [hx, hx', hy, show y - 2 + 2 = y by omega]
      · dsimp only [q1, q2]; simp only [hx, hy, false_and, ↓reduceIte]
        have h := congrFun (congrFun (congrFun hab x) y) (z + 2)
        change poly3Mul r (mon3 0 0 2) x y (z + 2) =
          poly3Mul a (mon3 2 0 0) x y (z + 2) + poly3Mul b (mon3 0 2 0) x y (z + 2) at h
        rw [poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3] at h
        simp only [hx, hy, Nat.zero_le, Nat.le_add_left, and_self, ↓reduceIte, false_and,
          Nat.add_sub_cancel] at h
        exact h
  · rw [ideal3_poly3_char]
    intro h
    have h0 := h 0 0 0 (by omega) (by omega) (by omega)
    change (if (0 : Nat) = 0 ∧ 0 = 0 ∧ 0 = 0 then (1 : Int) else 0) = 0 at h0
    simp at h0

-- Section 5: Linear-algebraic annihilators in Int^4

private theorem int_cross_orth1 (a1 a2 a3 b1 b2 b3 : Int) :
    a1 * (a2 * b3 - a3 * b2) + a2 * (a3 * b1 - a1 * b3) + a3 * (a1 * b2 - a2 * b1) = 0 := by
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
  rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
  rw [Int.mul_comm a1 a2, Int.mul_comm a1 a3, Int.mul_comm a2 a3]
  omega

private theorem int_cross_orth2 (a1 a2 a3 b1 b2 b3 : Int) :
    b1 * (a2 * b3 - a3 * b2) + b2 * (a3 * b1 - a1 * b3) + b3 * (a1 * b2 - a2 * b1) = 0 := by
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have e1 : b1 * (a2 * b3) = a2 * (b1 * b3) := Int.mul_left_comm b1 a2 b3
  have e2 : b1 * (a3 * b2) = a3 * (b1 * b2) := Int.mul_left_comm b1 a3 b2
  have e3 : b2 * (a3 * b1) = a3 * (b1 * b2) := by rw [Int.mul_left_comm b2 a3 b1, Int.mul_comm b2 b1]
  have e4 : b2 * (a1 * b3) = a1 * (b2 * b3) := Int.mul_left_comm b2 a1 b3
  have e5 : b3 * (a1 * b2) = a1 * (b2 * b3) := by rw [Int.mul_left_comm b3 a1 b2, Int.mul_comm b3 b2]
  have e6 : b3 * (a2 * b1) = a2 * (b1 * b3) := by rw [Int.mul_left_comm b3 a2 b1, Int.mul_comm b3 b1]
  rw [e1, e2, e3, e4, e5, e6]
  omega

private theorem int_2x4_annihilator (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    ∃ w1 w2 w3 w4 : Int, (w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0 ∨ w4 ≠ 0) ∧
      a1 * w1 + a2 * w2 + a3 * w3 + a4 * w4 = 0 ∧
      b1 * w1 + b2 * w2 + b3 * w3 + b4 * w4 = 0 := by
  let w1 := a2 * b3 - a3 * b2
  let w2 := a3 * b1 - a1 * b3
  let w3 := a1 * b2 - a2 * b1
  by_cases hw : w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0
  · refine ⟨w1, w2, w3, 0, ?_, ?_, ?_⟩
    · rcases hw with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rw [Int.mul_zero, Int.add_zero]; exact int_cross_orth1 a1 a2 a3 b1 b2 b3
    · rw [Int.mul_zero, Int.add_zero]; exact int_cross_orth2 a1 a2 a3 b1 b2 b3
  · have hw1 : a2 * b3 = a3 * b2 := by
      have h : ¬ w1 ≠ 0 := fun h => hw (Or.inl h)
      dsimp only [w1] at h; omega
    have hw2 : a3 * b1 = a1 * b3 := by
      have h : ¬ w2 ≠ 0 := fun h => hw (Or.inr (Or.inl h))
      dsimp only [w2] at h; omega
    have hw3 : a1 * b2 = a2 * b1 := by
      have h : ¬ w3 ≠ 0 := fun h => hw (Or.inr (Or.inr h))
      dsimp only [w3] at h; omega
    by_cases ha1 : a1 ≠ 0
    · refine ⟨-a2, a1, 0, 0, Or.inr (Or.inl ha1), ?_, ?_⟩
      · simp [Int.mul_neg]; rw [Int.mul_comm a1 a2]; omega
      · simp [Int.mul_neg]; rw [Int.mul_comm b1 a2, Int.mul_comm b2 a1]; omega
    · by_cases ha2 : a2 ≠ 0
      · refine ⟨-a2, a1, 0, 0, Or.inl (by omega), ?_, ?_⟩
        · simp [Int.mul_neg]; rw [Int.mul_comm a1 a2]; omega
        · simp [Int.mul_neg]; rw [Int.mul_comm b1 a2, Int.mul_comm b2 a1]; omega
      · by_cases ha3 : a3 ≠ 0
        · refine ⟨-a3, 0, a1, 0, Or.inl (by omega), ?_, ?_⟩
          · simp [Int.mul_neg]; rw [Int.mul_comm a1 a3]; omega
          · simp [Int.mul_neg]; rw [Int.mul_comm b1 a3, Int.mul_comm b3 a1]; omega
        · have ha1z : a1 = 0 := by omega
          have ha2z : a2 = 0 := by omega
          have ha3z : a3 = 0 := by omega
          by_cases hb1 : b1 = 0
          · refine ⟨1, 0, 0, 0, Or.inl (by omega), ?_, ?_⟩
            · simp [ha1z, ha2z, ha3z]
            · simp [hb1]
          · refine ⟨-b2, b1, 0, 0, Or.inr (Or.inl hb1), ?_, ?_⟩
            · simp [ha1z, ha2z, ha3z]
            · simp [Int.mul_neg]; rw [Int.mul_comm b1 b2]; omega

private def det3 (x1 x2 x3 y1 y2 y3 z1 z2 z3 : Int) : Int :=
  x1 * (y2 * z3 - y3 * z2) - x2 * (y1 * z3 - y3 * z1) + x3 * (y1 * z2 - y2 * z1)

private theorem det3_swap12 (x1 x2 x3 y1 y2 y3 z1 z2 z3 : Int) :
    det3 x1 x2 x3 y1 y2 y3 z1 z2 z3 = - det3 y1 y2 y3 x1 x2 x3 z1 z2 z3 := by
  unfold det3
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_left_comm y1 x2 z3, Int.mul_left_comm y1 x3 z2]
  rw [Int.mul_left_comm y2 x1 z3, Int.mul_left_comm y2 x3 z1]
  rw [Int.mul_left_comm y3 x1 z2, Int.mul_left_comm y3 x2 z1]
  omega

private theorem det3_swap23 (x1 x2 x3 y1 y2 y3 z1 z2 z3 : Int) :
    det3 x1 x2 x3 y1 y2 y3 z1 z2 z3 = - det3 x1 x2 x3 z1 z2 z3 y1 y2 y3 := by
  unfold det3
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_comm z2 y3, Int.mul_comm z3 y2, Int.mul_comm z1 y3, Int.mul_comm z3 y1,
    Int.mul_comm z1 y2, Int.mul_comm z2 y1]
  omega

private theorem det4_repeat1 (x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 : Int) :
    x1 * (- det3 x2 x3 x4 y2 y3 y4 z2 z3 z4) +
    x2 * (  det3 x1 x3 x4 y1 y3 y4 z1 z3 z4) +
    x3 * (- det3 x1 x2 x4 y1 y2 y4 z1 z2 z4) +
    x4 * (  det3 x1 x2 x3 y1 y2 y3 z1 z2 z3) = 0 := by
  unfold det3
  simp only [Int.mul_neg, Int.mul_add, Int.mul_sub]
  repeat rw [Int.mul_left_comm x2 x1]
  repeat rw [Int.mul_left_comm x3 x1]
  repeat rw [Int.mul_left_comm x4 x1]
  repeat rw [Int.mul_left_comm x3 x2]
  repeat rw [Int.mul_left_comm x4 x2]
  repeat rw [Int.mul_left_comm x4 x3]
  omega

private theorem det4_repeat2 (x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 : Int) :
    y1 * (- det3 x2 x3 x4 y2 y3 y4 z2 z3 z4) +
    y2 * (  det3 x1 x3 x4 y1 y3 y4 z1 z3 z4) +
    y3 * (- det3 x1 x2 x4 y1 y2 y4 z1 z2 z4) +
    y4 * (  det3 x1 x2 x3 y1 y2 y3 z1 z2 z3) = 0 := by
  rw [det3_swap12 x2 x3 x4 y2 y3 y4 z2 z3 z4,
      det3_swap12 x1 x3 x4 y1 y3 y4 z1 z3 z4,
      det3_swap12 x1 x2 x4 y1 y2 y4 z1 z2 z4,
      det3_swap12 x1 x2 x3 y1 y2 y3 z1 z2 z3]
  have h := det4_repeat1 y1 y2 y3 y4 x1 x2 x3 x4 z1 z2 z3 z4
  simp only [Int.neg_neg, Int.mul_neg] at *
  omega

private theorem det4_repeat3 (x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 : Int) :
    z1 * (- det3 x2 x3 x4 y2 y3 y4 z2 z3 z4) +
    z2 * (  det3 x1 x3 x4 y1 y3 y4 z1 z3 z4) +
    z3 * (- det3 x1 x2 x4 y1 y2 y4 z1 z2 z4) +
    z4 * (  det3 x1 x2 x3 y1 y2 y3 z1 z2 z3) = 0 := by
  rw [det3_swap23 x2 x3 x4 y2 y3 y4 z2 z3 z4,
      det3_swap23 x1 x3 x4 y1 y3 y4 z1 z3 z4,
      det3_swap23 x1 x2 x4 y1 y2 y4 z1 z2 z4,
      det3_swap23 x1 x2 x3 y1 y2 y3 z1 z2 z3]
  have h2 := det4_repeat2 x1 x2 x3 x4 z1 z2 z3 z4 y1 y2 y3 y4
  simp only [Int.neg_neg, Int.mul_neg] at *
  omega

private theorem det3_col_swap12 (x1 x2 x3 y1 y2 y3 z1 z2 z3 : Int) :
    det3 x2 x1 x3 y2 y1 y3 z2 z1 z3 = - det3 x1 x2 x3 y1 y2 y3 z1 z2 z3 := by
  unfold det3
  simp only [Int.mul_sub]
  omega

private theorem det3_col_swap23 (x1 x2 x3 y1 y2 y3 z1 z2 z3 : Int) :
    det3 x1 x3 x2 y1 y3 y2 z1 z3 z2 = - det3 x1 x2 x3 y1 y2 y3 z1 z2 z3 := by
  unfold det3
  simp only [Int.mul_sub]
  omega

private theorem int_minor2_elim
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Int)
    (hm : a1 * b2 - a2 * b1 ≠ 0)
    (hd3 : det3 a1 a2 a4 b1 b2 b4 c1 c2 c4 = 0)
    (hd4 : det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 = 0)
    (w1 w2 w3 w4 : Int)
    (ha : a1 * w1 + a2 * w2 + a3 * w3 + a4 * w4 = 0)
    (hb : b1 * w1 + b2 * w2 + b3 * w3 + b4 * w4 = 0) :
    c1 * w1 + c2 * w2 + c3 * w3 + c4 * w4 = 0 := by
  let m := a1 * b2 - a2 * b1
  let α := c1 * b2 - c2 * b1
  let β := a1 * c2 - a2 * c1
  have hc1 : m * c1 = α * a1 + β * b1 := by
    dsimp only [m, α, β]
    simp only [Int.sub_mul, Int.mul_assoc]
    rw [Int.mul_comm c1 (b2 * a1), Int.mul_comm b2 a1, Int.mul_assoc,
        Int.mul_comm c2 (b1 * a1), Int.mul_comm b1 a1, Int.mul_assoc,
        Int.mul_comm c2 b1, Int.mul_comm c1 b1]
    omega
  have hc2 : m * c2 = α * a2 + β * b2 := by
    dsimp only [m, α, β]
    simp only [Int.sub_mul, Int.mul_assoc]
    rw [Int.mul_comm c1 (b2 * a2), Int.mul_comm b2 a2, Int.mul_assoc,
        Int.mul_comm c2 (b1 * a2), Int.mul_comm b1 a2, Int.mul_assoc,
        Int.mul_comm c2 b2, Int.mul_comm c1 b2]
    omega
  have hc3 : m * c3 = α * a3 + β * b3 := by
    unfold det3 at hd4
    dsimp only [m, α, β]
    simp only [Int.mul_sub] at hd4
    simp only [Int.sub_mul, Int.mul_assoc]
    rw [Int.mul_comm c1 (b2 * a3), Int.mul_comm b2 a3, Int.mul_assoc,
        Int.mul_comm c2 (b1 * a3), Int.mul_comm b1 a3, Int.mul_assoc,
        Int.mul_comm c2 b3, Int.mul_comm c1 b3]
    omega
  have hc4 : m * c4 = α * a4 + β * b4 := by
    unfold det3 at hd3
    dsimp only [m, α, β]
    simp only [Int.mul_sub] at hd3
    simp only [Int.sub_mul, Int.mul_assoc]
    rw [Int.mul_comm c1 (b2 * a4), Int.mul_comm b2 a4, Int.mul_assoc,
        Int.mul_comm c2 (b1 * a4), Int.mul_comm b1 a4, Int.mul_assoc,
        Int.mul_comm c2 b4, Int.mul_comm c1 b4]
    omega
  have hmul : m * (c1 * w1 + c2 * w2 + c3 * w3 + c4 * w4) = 0 := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
    rw [hc1, hc2, hc3, hc4]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.mul_assoc α a1 w1, Int.mul_assoc α a2 w2, Int.mul_assoc α a3 w3, Int.mul_assoc α a4 w4,
      Int.mul_assoc β b1 w1, Int.mul_assoc β b2 w2, Int.mul_assoc β b3 w3, Int.mul_assoc β b4 w4]
    have hsum : α * (a1 * w1 + a2 * w2 + a3 * w3 + a4 * w4) +
        β * (b1 * w1 + b2 * w2 + b3 * w3 + b4 * w4) = 0 := by rw [ha, hb]; simp
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add] at hsum
    omega
  rcases Int.mul_eq_zero.mp hmul with h | h
  · exact absurd h hm
  · exact h

private theorem int_3x4_annihilator
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Int) :
    ∃ w1 w2 w3 w4 : Int, (w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0 ∨ w4 ≠ 0) ∧
      a1 * w1 + a2 * w2 + a3 * w3 + a4 * w4 = 0 ∧
      b1 * w1 + b2 * w2 + b3 * w3 + b4 * w4 = 0 ∧
      c1 * w1 + c2 * w2 + c3 * w3 + c4 * w4 = 0 := by
  let d1 := - det3 a2 a3 a4 b2 b3 b4 c2 c3 c4
  let d2 :=   det3 a1 a3 a4 b1 b3 b4 c1 c3 c4
  let d3 := - det3 a1 a2 a4 b1 b2 b4 c1 c2 c4
  let d4 :=   det3 a1 a2 a3 b1 b2 b3 c1 c2 c3
  by_cases hd : d1 ≠ 0 ∨ d2 ≠ 0 ∨ d3 ≠ 0 ∨ d4 ≠ 0
  · exact ⟨d1, d2, d3, d4, hd,
      det4_repeat1 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4,
      det4_repeat2 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4,
      det4_repeat3 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4⟩
  · have hd1 : det3 a2 a3 a4 b2 b3 b4 c2 c3 c4 = 0 := by
      have h : ¬ d1 ≠ 0 := fun h => hd (Or.inl h)
      dsimp only [d1] at h; omega
    have hd2 : det3 a1 a3 a4 b1 b3 b4 c1 c3 c4 = 0 := by
      have h : ¬ d2 ≠ 0 := fun h => hd (Or.inr (Or.inl h))
      dsimp only [d2] at h; omega
    have hd3 : det3 a1 a2 a4 b1 b2 b4 c1 c2 c4 = 0 := by
      have h : ¬ d3 ≠ 0 := fun h => hd (Or.inr (Or.inr (Or.inl h)))
      dsimp only [d3] at h; omega
    have hd4 : det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 = 0 := by
      have h : ¬ d4 ≠ 0 := fun h => hd (Or.inr (Or.inr (Or.inr h)))
      dsimp only [d4] at h; omega
    obtain ⟨w1, w2, w3, w4, hw, ha, hb⟩ := int_2x4_annihilator a1 a2 a3 a4 b1 b2 b3 b4
    by_cases hm12 : a1 * b2 - a2 * b1 ≠ 0
    · exact ⟨w1, w2, w3, w4, hw, ha, hb,
        int_minor2_elim a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 hm12 hd3 hd4 w1 w2 w3 w4 ha hb⟩
    · by_cases hm13 : a1 * b3 - a3 * b1 ≠ 0
      · have hd4' : det3 a1 a3 a2 b1 b3 b2 c1 c3 c2 = 0 := by
          rw [det3_col_swap23, hd4]; simp
        exact ⟨w1, w2, w3, w4, hw, ha, hb,
          by have hc' := int_minor2_elim a1 a3 a2 a4 b1 b3 b2 b4 c1 c3 c2 c4 hm13 hd2 hd4'
              w1 w3 w2 w4 (by omega) (by omega); omega⟩
      · by_cases hm14 : a1 * b4 - a4 * b1 ≠ 0
        · have hd2' : det3 a1 a4 a3 b1 b4 b3 c1 c4 c3 = 0 := by
            rw [det3_col_swap23, hd2]; simp
          have hd3' : det3 a1 a4 a2 b1 b4 b2 c1 c4 c2 = 0 := by
            rw [det3_col_swap23, hd3]; simp
          exact ⟨w1, w2, w3, w4, hw, ha, hb,
            by have hc' := int_minor2_elim a1 a4 a2 a3 b1 b4 b2 b3 c1 c4 c2 c3 hm14 hd2' hd3'
                w1 w4 w2 w3 (by omega) (by omega); omega⟩
        · by_cases hm23 : a2 * b3 - a3 * b2 ≠ 0
          · have hd4' : det3 a2 a3 a1 b2 b3 b1 c2 c3 c1 = 0 := by
              rw [det3_col_swap23, det3_col_swap12, hd4]; simp
            exact ⟨w1, w2, w3, w4, hw, ha, hb,
              by have hc' := int_minor2_elim a2 a3 a1 a4 b2 b3 b1 b4 c2 c3 c1 c4 hm23 hd1 hd4'
                  w2 w3 w1 w4 (by omega) (by omega); omega⟩
          · by_cases hm24 : a2 * b4 - a4 * b2 ≠ 0
            · have hd1' : det3 a2 a4 a3 b2 b4 b3 c2 c4 c3 = 0 := by
                rw [det3_col_swap23, hd1]; simp
              have hd3' : det3 a2 a4 a1 b2 b4 b1 c2 c4 c1 = 0 := by
                rw [det3_col_swap23, det3_col_swap12, hd3]; simp
              exact ⟨w1, w2, w3, w4, hw, ha, hb,
                by have hc' := int_minor2_elim a2 a4 a1 a3 b2 b4 b1 b3 c2 c4 c1 c3 hm24 hd1' hd3'
                    w2 w4 w1 w3 (by omega) (by omega); omega⟩
            · by_cases hm34 : a3 * b4 - a4 * b3 ≠ 0
              · have hd1' : det3 a3 a4 a2 b3 b4 b2 c3 c4 c2 = 0 := by
                  rw [det3_col_swap23, det3_col_swap12, hd1]; simp
                have hd2' : det3 a3 a4 a1 b3 b4 b1 c3 c4 c1 = 0 := by
                  rw [det3_col_swap23, det3_col_swap12, hd2]; simp
                exact ⟨w1, w2, w3, w4, hw, ha, hb,
                  by have hc' := int_minor2_elim a3 a4 a1 a2 b3 b4 b1 b2 c3 c4 c1 c2 hm34 hd1' hd2'
                      w3 w4 w1 w2 (by omega) (by omega); omega⟩
              · -- All 2x2 minors of (a, b) vanish
                have e12 : a1 * b2 = a2 * b1 := by omega
                have e13 : a1 * b3 = a3 * b1 := by omega
                have e14 : a1 * b4 = a4 * b1 := by omega
                have e23 : a2 * b3 = a3 * b2 := by omega
                have e24 : a2 * b4 = a4 * b2 := by omega
                have e34 : a3 * b4 = a4 * b3 := by omega
                by_cases ha1 : a1 ≠ 0
                · obtain ⟨u1, u2, u3, u4, hu, hua, huc⟩ := int_2x4_annihilator a1 a2 a3 a4 c1 c2 c3 c4
                  have hub : b1 * u1 + b2 * u2 + b3 * u3 + b4 * u4 = 0 := by
                    have hmul : a1 * (b1 * u1 + b2 * u2 + b3 * u3 + b4 * u4) = 0 := by
                      rw [Int.mul_add, Int.mul_add, Int.mul_add,
                        ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
                        Int.mul_comm a1 b1, e12, e13, e14]
                      have hba : b1 * (a1 * u1 + a2 * u2 + a3 * u3 + a4 * u4) = 0 := by rw [hua]; simp
                      rw [Int.mul_add, Int.mul_add, Int.mul_add,
                        ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
                        Int.mul_comm b1 a2, Int.mul_comm b1 a3, Int.mul_comm b1 a4] at hba
                      exact hba
                    rcases Int.mul_eq_zero.mp hmul with h | h
                    · exact absurd h ha1
                    · exact h
                  exact ⟨u1, u2, u3, u4, hu, hua, hub, huc⟩
                · by_cases ha2 : a2 ≠ 0
                  · obtain ⟨u1, u2, u3, u4, hu, hua, huc⟩ := int_2x4_annihilator a1 a2 a3 a4 c1 c2 c3 c4
                    have hub : b1 * u1 + b2 * u2 + b3 * u3 + b4 * u4 = 0 := by
                      have hmul : a2 * (b1 * u1 + b2 * u2 + b3 * u3 + b4 * u4) = 0 := by
                        rw [Int.mul_add, Int.mul_add, Int.mul_add,
                          ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
                          ← e12, Int.mul_comm a2 b2, e23, e24]
                        have hba : b2 * (a1 * u1 + a2 * u2 + a3 * u3 + a4 * u4) = 0 := by rw [hua]; simp
                        rw [Int.mul_add, Int.mul_add, Int.mul_add,
                          ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
                          Int.mul_comm b2 a1, Int.mul_comm b2 a3, Int.mul_comm b2 a4] at hba
                        exact hba
                      rcases Int.mul_eq_zero.mp hmul with h | h
                      · exact absurd h ha2
                      · exact h
                    exact ⟨u1, u2, u3, u4, hu, hua, hub, huc⟩
                  · by_cases ha3 : a3 ≠ 0
                    · obtain ⟨u1, u2, u3, u4, hu, hua, huc⟩ := int_2x4_annihilator a1 a2 a3 a4 c1 c2 c3 c4
                      have hub : b1 * u1 + b2 * u2 + b3 * u3 + b4 * u4 = 0 := by
                        have hmul : a3 * (b1 * u1 + b2 * u2 + b3 * u3 + b4 * u4) = 0 := by
                          rw [Int.mul_add, Int.mul_add, Int.mul_add,
                            ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
                            ← e13, ← e23, Int.mul_comm a3 b3, e34]
                          have hba : b3 * (a1 * u1 + a2 * u2 + a3 * u3 + a4 * u4) = 0 := by rw [hua]; simp
                          rw [Int.mul_add, Int.mul_add, Int.mul_add,
                            ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
                            Int.mul_comm b3 a1, Int.mul_comm b3 a2, Int.mul_comm b3 a4] at hba
                          exact hba
                        rcases Int.mul_eq_zero.mp hmul with h | h
                        · exact absurd h ha3
                        · exact h
                      exact ⟨u1, u2, u3, u4, hu, hua, hub, huc⟩
                    · by_cases ha4 : a4 ≠ 0
                      · obtain ⟨u1, u2, u3, u4, hu, hua, huc⟩ := int_2x4_annihilator a1 a2 a3 a4 c1 c2 c3 c4
                        have hub : b1 * u1 + b2 * u2 + b3 * u3 + b4 * u4 = 0 := by
                          have hmul : a4 * (b1 * u1 + b2 * u2 + b3 * u3 + b4 * u4) = 0 := by
                            rw [Int.mul_add, Int.mul_add, Int.mul_add,
                              ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
                              ← e14, ← e24, ← e34, Int.mul_comm a4 b4]
                            have hba : b4 * (a1 * u1 + a2 * u2 + a3 * u3 + a4 * u4) = 0 := by rw [hua]; simp
                            rw [Int.mul_add, Int.mul_add, Int.mul_add,
                              ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
                              Int.mul_comm b4 a1, Int.mul_comm b4 a2, Int.mul_comm b4 a3] at hba
                            exact hba
                          rcases Int.mul_eq_zero.mp hmul with h | h
                          · exact absurd h ha4
                          · exact h
                        exact ⟨u1, u2, u3, u4, hu, hua, hub, huc⟩
                      · obtain ⟨u1, u2, u3, u4, hu, hub, huc⟩ := int_2x4_annihilator b1 b2 b3 b4 c1 c2 c3 c4
                        have ha1z : a1 = 0 := by omega
                        have ha2z : a2 = 0 := by omega
                        have ha3z : a3 = 0 := by omega
                        have ha4z : a4 = 0 := by omega
                        exact ⟨u1, u2, u3, u4, hu, by simp [ha1z, ha2z, ha3z, ha4z], hub, huc⟩

-- Section 6: Part 3 (I2 = (x^2, y^2, z^2, xy, xz) ~ J2 = (x, y^2, yz, z^2))

private def I2Ideal : Ideal poly3CRing where
  mem f := f 0 0 0 = 0 ∧ f 1 0 0 = 0 ∧ f 0 1 0 = 0 ∧ f 0 0 1 = 0 ∧ f 0 1 1 = 0
  zero_mem := ⟨rfl, rfl, rfl, rfl, rfl⟩
  add_mem := by
    intro a b ha hb
    change a 0 0 0 + b 0 0 0 = 0 ∧ a 1 0 0 + b 1 0 0 = 0 ∧
      a 0 1 0 + b 0 1 0 = 0 ∧ a 0 0 1 + b 0 0 1 = 0 ∧ a 0 1 1 + b 0 1 1 = 0
    omega
  mul_mem_left := by
    intro r a ha
    change poly3Mul r a 0 0 0 = 0 ∧ poly3Mul r a 1 0 0 = 0 ∧
      poly3Mul r a 0 1 0 = 0 ∧ poly3Mul r a 0 0 1 = 0 ∧ poly3Mul r a 0 1 1 = 0
    unfold poly3Mul
    simp [List.range_succ, List.range_zero, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2]

private def J2Ideal : Ideal poly3CRing where
  mem f := f 0 0 0 = 0 ∧ f 0 1 0 = 0 ∧ f 0 0 1 = 0
  zero_mem := ⟨rfl, rfl, rfl⟩
  add_mem := by
    intro a b ha hb
    change a 0 0 0 + b 0 0 0 = 0 ∧ a 0 1 0 + b 0 1 0 = 0 ∧ a 0 0 1 + b 0 0 1 = 0
    omega
  mul_mem_left := by
    intro r a ha
    change poly3Mul r a 0 0 0 = 0 ∧ poly3Mul r a 0 1 0 = 0 ∧ poly3Mul r a 0 0 1 = 0
    unfold poly3Mul
    simp [List.range_succ, List.range_zero, ha.1, ha.2.1, ha.2.2]

private theorem poly3_finSum3_eval (f : Fin 3 → Poly3) (a b c : Nat) :
    finSum poly3CRing f a b c = f 0 a b c + f 1 a b c + f 2 a b c := by
  unfold finSum
  have h : List.finRange 3 = [0, 1, 2] := rfl
  rw [h, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  change (0 + f 0 a b c) + f 1 a b c + f 2 a b c = _
  omega

private theorem poly3_finSum4_eval (f : Fin 4 → Poly3) (a b c : Nat) :
    finSum poly3CRing f a b c = f 0 a b c + f 1 a b c + f 2 a b c + f 3 a b c := by
  unfold finSum
  have h : List.finRange 4 = [0, 1, 2, 3] := rfl
  rw [h, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  change (0 + f 0 a b c) + f 1 a b c + f 2 a b c + f 3 a b c = _
  omega

private theorem poly3_finSum5_eval (f : Fin 5 → Poly3) (a b c : Nat) :
    finSum poly3CRing f a b c = f 0 a b c + f 1 a b c + f 2 a b c + f 3 a b c + f 4 a b c := by
  unfold finSum
  have h : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
  rw [h, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  change (0 + f 0 a b c) + f 1 a b c + f 2 a b c + f 3 a b c + f 4 a b c = _
  omega

private theorem J2_not_3_gen :
    ¬ (∃ g : Fin 3 → Poly3, ∀ x, J2Ideal.mem x ↔ finGenMem poly3CRing g x) := by
  rintro ⟨g, hg⟩
  have hg_mem : ∀ r : Fin 3, J2Ideal.mem (g r) := by
    intro r
    rw [hg]
    refine ⟨fun i => if i = r then mon3 0 0 0 else fun _ _ _ => 0, ?_⟩
    funext a b c
    rw [poly3_finSum3_eval]
    change g r a b c =
      poly3Mul (if (0 : Fin 3) = r then mon3 0 0 0 else fun _ _ _ => 0) (g 0) a b c +
      poly3Mul (if (1 : Fin 3) = r then mon3 0 0 0 else fun _ _ _ => 0) (g 1) a b c +
      poly3Mul (if (2 : Fin 3) = r then mon3 0 0 0 else fun _ _ _ => 0) (g 2) a b c
    have hzm : ∀ (f : Poly3) a b c, poly3Mul (fun _ _ _ => 0) f a b c = 0 := by
      intro f a b c; exact congrFun (congrFun (congrFun (cr_zero_mul poly3CRing f) a) b) c
    rcases r with ⟨r, hr⟩
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
      simp [poly3_one_mul, hzm]
  obtain ⟨w1, w2, w3, w4, hw, ho0, ho1, ho2⟩ :=
    int_3x4_annihilator
      (g 0 1 0 0) (g 0 0 2 0) (g 0 0 1 1) (g 0 0 0 2)
      (g 1 1 0 0) (g 1 0 2 0) (g 1 0 1 1) (g 1 0 0 2)
      (g 2 1 0 0) (g 2 0 2 0) (g 2 0 1 1) (g 2 0 0 2)
  have hmul_eval : ∀ (c h : Poly3), J2Ideal.mem h →
      poly3Mul c h 1 0 0 = c 0 0 0 * h 1 0 0 ∧
      poly3Mul c h 0 2 0 = c 0 0 0 * h 0 2 0 ∧
      poly3Mul c h 0 1 1 = c 0 0 0 * h 0 1 1 ∧
      poly3Mul c h 0 0 2 = c 0 0 0 * h 0 0 2 := by
    intro c h hh
    unfold poly3Mul
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [List.range_succ, List.range_zero, hh.1]
    · simp [List.range_succ, List.range_zero, hh.1, hh.2.1]
    · simp [List.range_succ, List.range_zero, hh.1, hh.2.1, hh.2.2]
    · simp [List.range_succ, List.range_zero, hh.1, hh.2.2]
  have hall : ∀ x, J2Ideal.mem x →
      w1 * x 1 0 0 + w2 * x 0 2 0 + w3 * x 0 1 1 + w4 * x 0 0 2 = 0 := by
    intro x hx
    obtain ⟨c, rfl⟩ := (hg x).mp hx
    rw [poly3_finSum3_eval, poly3_finSum3_eval, poly3_finSum3_eval, poly3_finSum3_eval]
    have e0 := hmul_eval (c 0) (g 0) (hg_mem 0)
    have e1 := hmul_eval (c 1) (g 1) (hg_mem 1)
    have e2 := hmul_eval (c 2) (g 2) (hg_mem 2)
    change w1 * (poly3Mul (c 0) (g 0) 1 0 0 + poly3Mul (c 1) (g 1) 1 0 0 + poly3Mul (c 2) (g 2) 1 0 0) +
      w2 * (poly3Mul (c 0) (g 0) 0 2 0 + poly3Mul (c 1) (g 1) 0 2 0 + poly3Mul (c 2) (g 2) 0 2 0) +
      w3 * (poly3Mul (c 0) (g 0) 0 1 1 + poly3Mul (c 1) (g 1) 0 1 1 + poly3Mul (c 2) (g 2) 0 1 1) +
      w4 * (poly3Mul (c 0) (g 0) 0 0 2 + poly3Mul (c 1) (g 1) 0 0 2 + poly3Mul (c 2) (g 2) 0 0 2) = 0
    rw [e0.1, e0.2.1, e0.2.2.1, e0.2.2.2,
        e1.1, e1.2.1, e1.2.2.1, e1.2.2.2,
        e2.1, e2.2.1, e2.2.2.1, e2.2.2.2]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.mul_left_comm w1 (c 0 0 0 0), Int.mul_left_comm w1 (c 1 0 0 0), Int.mul_left_comm w1 (c 2 0 0 0),
        Int.mul_left_comm w2 (c 0 0 0 0), Int.mul_left_comm w2 (c 1 0 0 0), Int.mul_left_comm w2 (c 2 0 0 0),
        Int.mul_left_comm w3 (c 0 0 0 0), Int.mul_left_comm w3 (c 1 0 0 0), Int.mul_left_comm w3 (c 2 0 0 0),
        Int.mul_left_comm w4 (c 0 0 0 0), Int.mul_left_comm w4 (c 1 0 0 0), Int.mul_left_comm w4 (c 2 0 0 0)]
    have h00 : c 0 0 0 0 * (g 0 1 0 0 * w1 + g 0 0 2 0 * w2 + g 0 0 1 1 * w3 + g 0 0 0 2 * w4) = 0 := by
      rw [ho0]; simp
    have h11 : c 1 0 0 0 * (g 1 1 0 0 * w1 + g 1 0 2 0 * w2 + g 1 0 1 1 * w3 + g 1 0 0 2 * w4) = 0 := by
      rw [ho1]; simp
    have h22 : c 2 0 0 0 * (g 2 1 0 0 * w1 + g 2 0 2 0 * w2 + g 2 0 1 1 * w3 + g 2 0 0 2 * w4) = 0 := by
      rw [ho2]; simp
    rw [Int.mul_add, Int.mul_add, Int.mul_add] at h00 h11 h22
    rw [Int.mul_comm (g 0 1 0 0) w1, Int.mul_comm (g 0 0 2 0) w2, Int.mul_comm (g 0 0 1 1) w3, Int.mul_comm (g 0 0 0 2) w4] at h00
    rw [Int.mul_comm (g 1 1 0 0) w1, Int.mul_comm (g 1 0 2 0) w2, Int.mul_comm (g 1 0 1 1) w3, Int.mul_comm (g 1 0 0 2) w4] at h11
    rw [Int.mul_comm (g 2 1 0 0) w1, Int.mul_comm (g 2 0 2 0) w2, Int.mul_comm (g 2 0 1 1) w3, Int.mul_comm (g 2 0 0 2) w4] at h22
    omega
  have hw1 : w1 = 0 := by
    have h := hall (mon3 1 0 0) (by simp [J2Ideal, mon3])
    simpa [mon3] using h
  have hw2 : w2 = 0 := by
    have h := hall (mon3 0 2 0) (by simp [J2Ideal, mon3])
    simpa [mon3] using h
  have hw3 : w3 = 0 := by
    have h := hall (mon3 0 1 1) (by simp [J2Ideal, mon3])
    simpa [mon3] using h
  have hw4 : w4 = 0 := by
    have h := hall (mon3 0 0 2) (by simp [J2Ideal, mon3])
    simpa [mon3] using h
  rcases hw with h | h | h | h <;> exact h (by assumption)

private theorem part3_type2_aci :
    ∃ (cr : CRing Poly3) (I2 J2 : Ideal cr),
      cr.mul = poly3Mul ∧
      cr.one = mon3 0 0 0 ∧
      DirectlyLinked cr (mon3 2 0 0) (mon3 0 2 0) (mon3 0 0 2) I2 J2 ∧
      (∀ x, I2.mem x ↔ finGenMem cr
        (fun i : Fin 5 => match i.1 with
          | 0 => mon3 2 0 0 | 1 => mon3 0 2 0 | 2 => mon3 0 0 2
          | 3 => mon3 1 1 0 | _ => mon3 1 0 1) x) ∧
      (∀ x, J2.mem x ↔ finGenMem cr
        (fun i : Fin 4 => match i.1 with
          | 0 => mon3 1 0 0 | 1 => mon3 0 2 0 | 2 => mon3 0 1 1 | _ => mon3 0 0 2) x) ∧
      ¬ (∃ g : Fin 3 → Poly3, ∀ x, J2.mem x ↔ finGenMem cr g x) := by
  refine ⟨poly3CRing, I2Ideal, J2Ideal, rfl, rfl, ?_, ?_, ?_, J2_not_3_gen⟩
  · refine ⟨poly3_reg_seq3, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [ideal3_poly3_char] at hx
      exact ⟨hx 0 0 0 (by omega) (by omega) (by omega),
             hx 1 0 0 (by omega) (by omega) (by omega),
             hx 0 1 0 (by omega) (by omega) (by omega),
             hx 0 0 1 (by omega) (by omega) (by omega),
             hx 0 1 1 (by omega) (by omega) (by omega)⟩
    · intro x hx
      rw [ideal3_poly3_char] at hx
      exact ⟨hx 0 0 0 (by omega) (by omega) (by omega),
             hx 0 1 0 (by omega) (by omega) (by omega),
             hx 0 0 1 (by omega) (by omega) (by omega)⟩
    · intro r
      constructor
      · intro hr j hj
        change ideal3Mem poly3CRing (mon3 2 0 0) (mon3 0 2 0) (mon3 0 0 2) (poly3Mul r j)
        rw [ideal3_poly3_char]
        intro a b c ha hb hc
        unfold poly3Mul
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
        rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
          simp [List.range_succ, List.range_zero, hr.1, hr.2.1, hr.2.2,
            hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2]
      · intro hr
        have hm111 : I2Ideal.mem (mon3 1 1 1) := by simp [I2Ideal, mon3]
        have hm101 : I2Ideal.mem (mon3 1 0 1) := by simp [I2Ideal, mon3]
        have hm110 : I2Ideal.mem (mon3 1 1 0) := by simp [I2Ideal, mon3]
        have h1 := (ideal3_poly3_char _).mp (hr _ hm111) 1 1 1 (by omega) (by omega) (by omega)
        have h2 := (ideal3_poly3_char _).mp (hr _ hm101) 1 1 1 (by omega) (by omega) (by omega)
        have h3 := (ideal3_poly3_char _).mp (hr _ hm110) 1 1 1 (by omega) (by omega) (by omega)
        change poly3Mul r (mon3 1 1 1) 1 1 1 = 0 at h1
        change poly3Mul r (mon3 1 0 1) 1 1 1 = 0 at h2
        change poly3Mul r (mon3 1 1 0) 1 1 1 = 0 at h3
        rw [poly3Mul_mon3] at h1 h2 h3
        simp only [Nat.le_refl, and_self, ↓reduceIte, Nat.sub_self] at h1 h2 h3
        exact ⟨h1, h2, h3⟩
    · intro r
      constructor
      · intro hr j hj
        change ideal3Mem poly3CRing (mon3 2 0 0) (mon3 0 2 0) (mon3 0 0 2) (poly3Mul r j)
        rw [ideal3_poly3_char]
        intro a b c ha hb hc
        unfold poly3Mul
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
        rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
          simp [List.range_succ, List.range_zero, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
            hr.2.2.2.2, hj.1, hj.2.1, hj.2.2]
      · intro hr
        have hm100 : J2Ideal.mem (mon3 1 0 0) := by simp [J2Ideal, mon3]
        have hm011 : J2Ideal.mem (mon3 0 1 1) := by simp [J2Ideal, mon3]
        have h000 := (ideal3_poly3_char _).mp (hr _ hm100) 1 0 0 (by omega) (by omega) (by omega)
        have h010 := (ideal3_poly3_char _).mp (hr _ hm100) 1 1 0 (by omega) (by omega) (by omega)
        have h001 := (ideal3_poly3_char _).mp (hr _ hm100) 1 0 1 (by omega) (by omega) (by omega)
        have h011 := (ideal3_poly3_char _).mp (hr _ hm100) 1 1 1 (by omega) (by omega) (by omega)
        have h100 := (ideal3_poly3_char _).mp (hr _ hm011) 1 1 1 (by omega) (by omega) (by omega)
        change poly3Mul r (mon3 1 0 0) 1 0 0 = 0 at h000
        change poly3Mul r (mon3 1 0 0) 1 1 0 = 0 at h010
        change poly3Mul r (mon3 1 0 0) 1 0 1 = 0 at h001
        change poly3Mul r (mon3 1 0 0) 1 1 1 = 0 at h011
        change poly3Mul r (mon3 0 1 1) 1 1 1 = 0 at h100
        rw [poly3Mul_mon3] at h000 h010 h001 h011 h100
        simp only [Nat.zero_le, Nat.le_refl, and_self, ↓reduceIte, Nat.sub_zero, Nat.sub_self] at h000 h010 h001 h011 h100
        exact ⟨h000, h100, h010, h001, h011⟩
  · intro x
    constructor
    · intro hx
      let c0 : Poly3 := fun a b c => x (a + 2) b c
      let c1 : Poly3 := fun a b c => if a < 2 then x a (b + 2) c else 0
      let c2 : Poly3 := fun a b c => if a < 2 ∧ b < 2 then x a b (c + 2) else 0
      let c3 : Poly3 := fun a b c => if a = 0 ∧ b = 0 ∧ c < 2 then x 1 1 c else 0
      let c4 : Poly3 := fun a b c => if a = 0 ∧ b = 0 ∧ c = 0 then x 1 0 1 else 0
      refine ⟨fun i => match i.1 with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4, ?_⟩
      funext a b c_deg
      rw [poly3_finSum5_eval]
      change x a b c_deg =
        poly3Mul c0 (mon3 2 0 0) a b c_deg +
        poly3Mul c1 (mon3 0 2 0) a b c_deg +
        poly3Mul c2 (mon3 0 0 2) a b c_deg +
        poly3Mul c3 (mon3 1 1 0) a b c_deg +
        poly3Mul c4 (mon3 1 0 1) a b c_deg
      rw [poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3]
      by_cases ha : 2 ≤ a
      · have ha0 : ¬ (a < 2) := by omega
        have ha1 : a - 1 ≠ 0 := by omega
        dsimp only [c0, c1, c2, c3, c4]; simp [ha, ha0, ha1, show a - 2 + 2 = a by omega]
      · by_cases hb : 2 ≤ b
        · have ha' : a < 2 := by omega
          have hb0 : ¬ (b < 2) := by omega
          have hb1 : b - 1 ≠ 0 := by omega
          have hb0' : b ≠ 0 := by omega
          dsimp only [c0, c1, c2, c3, c4]; simp [ha, ha', hb, hb0, hb1, hb0', show b - 2 + 2 = b by omega]
        · by_cases hc : 2 ≤ c_deg
          · have ha' : a < 2 := by omega
            have hb' : b < 2 := by omega
            have hc1 : c_deg - 1 ≠ 0 := by omega
            have hc0 : ¬ (c_deg < 2) := by omega
            dsimp only [c0, c1, c2, c3, c4]; simp [ha, ha', hb, hb', hc, hc1, hc0, show c_deg - 2 + 2 = c_deg by omega]
          · dsimp only [c0, c1, c2, c3, c4]
            rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
            rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
            rcases (by omega : c_deg = 0 ∨ c_deg = 1) with rfl | rfl <;>
            simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
    · rintro ⟨c, rfl⟩
      refine I2Ideal.add_mem (I2Ideal.add_mem (I2Ideal.add_mem (I2Ideal.add_mem (I2Ideal.add_mem I2Ideal.zero_mem ?_) ?_) ?_) ?_) ?_
      all_goals apply I2Ideal.mul_mem_left
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro x
    constructor
    · intro hx
      let c0 : Poly3 := fun a b c => x (a + 1) b c
      let c1 : Poly3 := fun a b c => if a = 0 then x 0 (b + 2) c else 0
      let c2 : Poly3 := fun a b c => if a = 0 ∧ b = 0 ∧ c = 0 then x 0 1 1 else 0
      let c3 : Poly3 := fun a b c => if a = 0 ∧ b < 2 then x 0 b (c + 2) else 0
      refine ⟨fun i => match i.1 with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3, ?_⟩
      funext a b c_deg
      rw [poly3_finSum4_eval]
      change x a b c_deg =
        poly3Mul c0 (mon3 1 0 0) a b c_deg +
        poly3Mul c1 (mon3 0 2 0) a b c_deg +
        poly3Mul c2 (mon3 0 1 1) a b c_deg +
        poly3Mul c3 (mon3 0 0 2) a b c_deg
      rw [poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3]
      by_cases ha : 1 ≤ a
      · have ha0 : a ≠ 0 := by omega
        dsimp only [c0, c1, c2, c3]; simp [ha, ha0, show a - 1 + 1 = a by omega]
      · have haz : a = 0 := by omega
        subst haz
        by_cases hb : 2 ≤ b
        · have hb0 : ¬ (b < 2) := by omega
          have hb1 : b - 1 ≠ 0 := by omega
          dsimp only [c0, c1, c2, c3]; simp [hb, hb0, hb1, show b - 2 + 2 = b by omega]
        · by_cases hc : 2 ≤ c_deg
          · have hb' : b < 2 := by omega
            have hc1 : c_deg - 1 ≠ 0 := by omega
            dsimp only [c0, c1, c2, c3]; simp [hb, hb', hc, hc1, show c_deg - 2 + 2 = c_deg by omega]
          · dsimp only [c0, c1, c2, c3]
            rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
            rcases (by omega : c_deg = 0 ∨ c_deg = 1) with rfl | rfl <;>
            simp [hx.1, hx.2.1, hx.2.2]
    · rintro ⟨c, rfl⟩
      refine J2Ideal.add_mem (J2Ideal.add_mem (J2Ideal.add_mem (J2Ideal.add_mem J2Ideal.zero_mem ?_) ?_) ?_) ?_
      all_goals apply J2Ideal.mul_mem_left
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩

-- Section 7: Part 4 (I3 = (x, y^3, y^2 z, y z^2, z^3) ~ J2 via (x, y^3, z^3))

private def I3Ideal : Ideal poly3CRing where
  mem f := f 0 0 0 = 0 ∧ f 0 1 0 = 0 ∧ f 0 2 0 = 0 ∧
           f 0 0 1 = 0 ∧ f 0 1 1 = 0 ∧ f 0 0 2 = 0
  zero_mem := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  add_mem := by
    intro a b ha hb
    change a 0 0 0 + b 0 0 0 = 0 ∧ a 0 1 0 + b 0 1 0 = 0 ∧ a 0 2 0 + b 0 2 0 = 0 ∧
      a 0 0 1 + b 0 0 1 = 0 ∧ a 0 1 1 + b 0 1 1 = 0 ∧ a 0 0 2 + b 0 0 2 = 0
    omega
  mul_mem_left := by
    intro r a ha
    change poly3Mul r a 0 0 0 = 0 ∧ poly3Mul r a 0 1 0 = 0 ∧ poly3Mul r a 0 2 0 = 0 ∧
      poly3Mul r a 0 0 1 = 0 ∧ poly3Mul r a 0 1 1 = 0 ∧ poly3Mul r a 0 0 2 = 0
    unfold poly3Mul
    simp [List.range_succ, List.range_zero,
      ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2]

private theorem ideal3_poly3_133_char (f : Poly3) :
    ideal3Mem poly3CRing (mon3 1 0 0) (mon3 0 3 0) (mon3 0 0 3) f ↔
      (∀ a b c, a < 1 → b < 3 → c < 3 → f a b c = 0) := by
  constructor
  · rintro ⟨p, q, r, hf⟩ a b c ha hb hc
    rw [hf]
    change poly3Mul p (mon3 1 0 0) a b c +
      (poly3Mul q (mon3 0 3 0) a b c + poly3Mul r (mon3 0 0 3) a b c) = 0
    rw [poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3]
    have ha' : ¬ (1 ≤ a) := by omega
    have hb' : ¬ (3 ≤ b) := by omega
    have hc' : ¬ (3 ≤ c) := by omega
    simp [ha', hb', hc']
  · intro hf
    let p : Poly3 := fun a b c => f (a + 1) b c
    let q : Poly3 := fun a b c => if a < 1 then f a (b + 3) c else 0
    let r : Poly3 := fun a b c => if a < 1 ∧ b < 3 then f a b (c + 3) else 0
    refine ⟨p, q, r, ?_⟩
    funext a b c
    change f a b c = poly3Mul p (mon3 1 0 0) a b c +
      (poly3Mul q (mon3 0 3 0) a b c + poly3Mul r (mon3 0 0 3) a b c)
    rw [poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3]
    by_cases ha : 1 ≤ a
    · have ha0 : ¬ (a < 1) := by omega
      dsimp only [p, q, r]
      simp [ha, ha0, show a - 1 + 1 = a by omega]
    · by_cases hb : 3 ≤ b
      · have ha' : a < 1 := by omega
        have hb0 : ¬ (b < 3) := by omega
        dsimp only [p, q, r]
        simp [ha, ha', hb, hb0, show b - 3 + 3 = b by omega]
      · by_cases hc : 3 ≤ c
        · have ha' : a < 1 := by omega
          have hb' : b < 3 := by omega
          dsimp only [p, q, r]
          simp [ha, ha', hb, hb', hc, show c - 3 + 3 = c by omega]
        · have ha' : a < 1 := by omega
          have hb' : b < 3 := by omega
          have hc' : c < 3 := by omega
          dsimp only [p, q, r]
          simp [ha, hb, hc, hf a b c ha' hb' hc']

private theorem poly3_reg_seq133 :
    IsRegularSeq3 poly3CRing (mon3 1 0 0) (mon3 0 3 0) (mon3 0 0 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    funext a b c
    have h := congrFun (congrFun (congrFun hr (a + 1)) b) c
    change poly3Mul r (mon3 1 0 0) (a + 1) b c = 0 at h
    rw [poly3Mul_mon3] at h
    simp only [Nat.le_add_left, Nat.zero_le, and_self, ↓reduceIte, Nat.add_sub_cancel] at h
    exact h
  · intro r ⟨a, ha⟩
    let q : Poly3 := fun x y z => r (x + 1) y z
    refine ⟨q, ?_⟩
    funext x y z
    change r x y z = poly3Mul q (mon3 1 0 0) x y z
    rw [poly3Mul_mon3]
    by_cases hx : 1 ≤ x
    · dsimp only [q]; simp [hx, show x - 1 + 1 = x by omega]
    · simp only [hx, false_and, ↓reduceIte]
      have h := congrFun (congrFun (congrFun ha x) (y + 3)) z
      change poly3Mul r (mon3 0 3 0) x (y + 3) z = poly3Mul a (mon3 1 0 0) x (y + 3) z at h
      rw [poly3Mul_mon3, poly3Mul_mon3] at h
      simp only [hx, Nat.zero_le, Nat.le_add_left, and_self, ↓reduceIte, false_and,
        Nat.add_sub_cancel] at h
      exact h
  · intro r ⟨a, b, hab⟩
    let q1 : Poly3 := fun x y z => r (x + 1) y z
    let q2 : Poly3 := fun x y z => if x < 1 then r x (y + 3) z else 0
    refine ⟨q1, q2, ?_⟩
    funext x y z
    change r x y z = poly3Mul q1 (mon3 1 0 0) x y z +
      poly3Mul q2 (mon3 0 3 0) x y z
    rw [poly3Mul_mon3, poly3Mul_mon3]
    by_cases hx : 1 ≤ x
    · have hx0 : ¬ (x < 1) := by omega
      dsimp only [q1, q2]
      simp [hx, hx0, show x - 1 + 1 = x by omega]
    · by_cases hy : 3 ≤ y
      · have hx' : x < 1 := by omega
        dsimp only [q1, q2]
        simp [hx, hx', hy, show y - 3 + 3 = y by omega]
      · dsimp only [q1, q2]
        simp only [hx, hy, false_and, ↓reduceIte]
        have h := congrFun (congrFun (congrFun hab x) y) (z + 3)
        change poly3Mul r (mon3 0 0 3) x y (z + 3) =
          poly3Mul a (mon3 1 0 0) x y (z + 3) + poly3Mul b (mon3 0 3 0) x y (z + 3) at h
        rw [poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3] at h
        simp only [hx, hy, Nat.zero_le, Nat.le_add_left, and_self, ↓reduceIte, false_and,
          Nat.add_sub_cancel] at h
        exact h
  · rw [ideal3_poly3_133_char]
    intro h
    have h0 := h 0 0 0 (by omega) (by omega) (by omega)
    change (if (0 : Nat) = 0 ∧ 0 = 0 ∧ 0 = 0 then (1 : Int) else 0) = 0 at h0
    simp at h0

private def F3_d1' : Nat → Poly3
  | 0 => mon3 1 0 0
  | 1 => mon3 0 3 0
  | 2 => mon3 0 2 1
  | 3 => mon3 0 1 2
  | _ => mon3 0 0 3

private def F3_d1 : Fin 5 → Poly3 := fun i => F3_d1' i.1

private def F3_d2' : Nat → Nat → Poly3
  | 0, 0 => poly3CRing.neg (mon3 0 3 0)
  | 0, 1 => poly3CRing.neg (mon3 0 2 1)
  | 0, 2 => poly3CRing.neg (mon3 0 1 2)
  | 0, 3 => poly3CRing.neg (mon3 0 0 3)
  | 1, 0 => mon3 1 0 0
  | 1, 4 => mon3 0 0 1
  | 2, 1 => mon3 1 0 0
  | 2, 4 => poly3CRing.neg (mon3 0 1 0)
  | 2, 5 => mon3 0 0 1
  | 3, 2 => mon3 1 0 0
  | 3, 5 => poly3CRing.neg (mon3 0 1 0)
  | 3, 6 => mon3 0 0 1
  | 4, 3 => mon3 1 0 0
  | 4, 6 => poly3CRing.neg (mon3 0 1 0)
  | _, _ => poly3CRing.zero

private def F3_d2 : Fin 5 → Fin 7 → Poly3 := fun i j => F3_d2' i.1 j.1

private def F3_d3' : Nat → Nat → Poly3
  | 0, 0 => mon3 0 0 1
  | 1, 0 => poly3CRing.neg (mon3 0 1 0)
  | 1, 1 => mon3 0 0 1
  | 2, 1 => poly3CRing.neg (mon3 0 1 0)
  | 2, 2 => mon3 0 0 1
  | 3, 2 => poly3CRing.neg (mon3 0 1 0)
  | 4, 0 => poly3CRing.neg (mon3 1 0 0)
  | 5, 1 => poly3CRing.neg (mon3 1 0 0)
  | 6, 2 => poly3CRing.neg (mon3 1 0 0)
  | _, _ => poly3CRing.zero

private def F3_d3 : Fin 7 → Fin 3 → Poly3 := fun j k => F3_d3' j.1 k.1

private theorem poly3_finSum7_eval (f : Fin 7 → Poly3) (a b c : Nat) :
    finSum poly3CRing f a b c =
      f 0 a b c + f 1 a b c + f 2 a b c + f 3 a b c + f 4 a b c + f 5 a b c + f 6 a b c := by
  unfold finSum
  have h : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  rw [h, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons,
    List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  change (0 + f 0 a b c) + f 1 a b c + f 2 a b c + f 3 a b c + f 4 a b c + f 5 a b c + f 6 a b c = _
  omega

private theorem poly3_neg_mul_r (a b : Poly3) :
    poly3CRing.mul a (poly3CRing.neg b) = poly3CRing.neg (poly3CRing.mul a b) := by
  have h : poly3CRing.add (poly3CRing.mul a b) (poly3CRing.mul a (poly3CRing.neg b)) = poly3CRing.zero := by
    rw [← poly3CRing.left_distrib, poly3CRing.add_neg, cr_mul_zero]
  have h2 := congrArg (fun z => poly3CRing.add (poly3CRing.neg (poly3CRing.mul a b)) z) h
  rw [← poly3CRing.add_assoc, poly3CRing.add_comm (poly3CRing.neg _), poly3CRing.add_neg,
    poly3CRing.zero_add, poly3CRing.add_comm _ poly3CRing.zero, poly3CRing.zero_add] at h2
  exact h2

private theorem poly3_neg_mul_l (a b : Poly3) :
    poly3CRing.mul (poly3CRing.neg a) b = poly3CRing.neg (poly3CRing.mul a b) := by
  rw [poly3CRing.mul_comm, poly3_neg_mul_r, poly3CRing.mul_comm]

private theorem poly3_mon3_mul (a1 b1 c1 a2 b2 c2 : Nat) :
    poly3Mul (mon3 a1 b1 c1) (mon3 a2 b2 c2) = mon3 (a1 + a2) (b1 + b2) (c1 + c2) := by
  funext a b c
  rw [poly3Mul_mon3]
  unfold mon3
  by_cases h1 : a2 ≤ a ∧ b2 ≤ b ∧ c2 ≤ c
  · simp only [h1]
    have heq : (a - a2 = a1 ∧ b - b2 = b1 ∧ c - c2 = c1) ↔
        (a = a1 + a2 ∧ b = b1 + b2 ∧ c = c1 + c2) := by omega
    simp [heq]
  · simp only [h1]
    have hne : ¬ (a = a1 + a2 ∧ b = b1 + b2 ∧ c = c1 + c2) := by omega
    simp [hne]

private def F3Complex : FreeComplex3 poly3CRing 5 7 3 where
  d1 := F3_d1
  d2 := F3_d2
  d3 := F3_d3
  d1_d2 := by
    intro j
    funext a b c
    rw [poly3_finSum5_eval]
    change (poly3CRing.mul (F3_d1' 0) (F3_d2' 0 j.1) a b c +
      poly3CRing.mul (F3_d1' 1) (F3_d2' 1 j.1) a b c +
      poly3CRing.mul (F3_d1' 2) (F3_d2' 2 j.1) a b c +
      poly3CRing.mul (F3_d1' 3) (F3_d2' 3 j.1) a b c +
      poly3CRing.mul (F3_d1' 4) (F3_d2' 4 j.1) a b c) = 0
    rcases j with ⟨j, hj⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [F3_d1', F3_d2', cr_mul_zero, poly3_neg_mul_r]; simp [poly3CRing, poly3_mon3_mul]; try omega)
  d2_d3 := by
    intro i k
    funext a b c
    rw [poly3_finSum7_eval]
    change (poly3CRing.mul (F3_d2' i.1 0) (F3_d3' 0 k.1) a b c +
      poly3CRing.mul (F3_d2' i.1 1) (F3_d3' 1 k.1) a b c +
      poly3CRing.mul (F3_d2' i.1 2) (F3_d3' 2 k.1) a b c +
      poly3CRing.mul (F3_d2' i.1 3) (F3_d3' 3 k.1) a b c +
      poly3CRing.mul (F3_d2' i.1 4) (F3_d3' 4 k.1) a b c +
      poly3CRing.mul (F3_d2' i.1 5) (F3_d3' 5 k.1) a b c +
      poly3CRing.mul (F3_d2' i.1 6) (F3_d3' 6 k.1) a b c) = 0
    rcases i with ⟨i, hi⟩; rcases k with ⟨k, hk⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      (simp only [F3_d2', F3_d3', cr_mul_zero, cr_zero_mul, poly3_neg_mul_r, poly3_neg_mul_l]; simp [poly3CRing, poly3_mon3_mul]; try omega)

private theorem part4_type3_aci :
    ∃ (cr : CRing Poly3) (I3 J3 : Ideal cr) (F3 : FreeComplex3 cr 5 7 3),
      cr.mul = poly3Mul ∧
      cr.one = mon3 0 0 0 ∧
      (∀ x, I3.mem x ↔ finGenMem cr F3.d1 x) ∧
      DirectlyLinked cr (mon3 1 0 0) (mon3 0 3 0) (mon3 0 0 3) I3 J3 ∧
      (∀ x, J3.mem x ↔ finGenMem cr
        (fun i : Fin 4 => match i.1 with
          | 0 => mon3 1 0 0 | 1 => mon3 0 2 0 | 2 => mon3 0 1 1 | _ => mon3 0 0 2) x) ∧
      ¬ (∃ g : Fin 3 → Poly3, ∀ x, J3.mem x ↔ finGenMem cr g x) := by
  refine ⟨poly3CRing, I3Ideal, J2Ideal, F3Complex, rfl, rfl, ?_, ?_, ?_, J2_not_3_gen⟩
  · intro x
    constructor
    · intro hx
      let c0 : Poly3 := fun a b c => x (a + 1) b c
      let c1 : Poly3 := fun a b c => if a = 0 then x 0 (b + 3) c else 0
      let c2 : Poly3 := fun a b c => if a = 0 ∧ b = 0 ∧ c ≤ 1 then x 0 2 (c + 1) else 0
      let c3 : Poly3 := fun a b c => if a = 0 ∧ b = 0 ∧ c = 0 then x 0 1 2 else 0
      let c4 : Poly3 := fun a b c => if a = 0 ∧ b < 3 then x 0 b (c + 3) else 0
      refine ⟨fun i => match i.1 with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => c4, ?_⟩
      funext a b c_deg
      rw [poly3_finSum5_eval]
      change x a b c_deg =
        poly3Mul c0 (mon3 1 0 0) a b c_deg +
        poly3Mul c1 (mon3 0 3 0) a b c_deg +
        poly3Mul c2 (mon3 0 2 1) a b c_deg +
        poly3Mul c3 (mon3 0 1 2) a b c_deg +
        poly3Mul c4 (mon3 0 0 3) a b c_deg
      rw [poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3]
      by_cases ha : 1 ≤ a
      · have ha0 : a ≠ 0 := by omega
        dsimp only [c0, c1, c2, c3, c4]
        simp [ha, ha0, show a - 1 + 1 = a by omega]
      · have haz : a = 0 := by omega
        subst haz
        by_cases hb : 3 ≤ b
        · have hb0 : ¬ (b < 3) := by omega
          have hb1 : b - 1 ≠ 0 := by omega
          have hb2 : b - 2 ≠ 0 := by omega
          dsimp only [c0, c1, c2, c3, c4]
          simp [hb, hb0, hb1, hb2, show b - 3 + 3 = b by omega]
        · by_cases hc : 3 ≤ c_deg
          · have hb' : b < 3 := by omega
            have hc1 : ¬ (c_deg - 1 ≤ 1) := by omega
            have hc2 : c_deg - 2 ≠ 0 := by omega
            dsimp only [c0, c1, c2, c3, c4]
            simp [hb, hb', hc, hc1, hc2, show c_deg - 3 + 3 = c_deg by omega]
          · dsimp only [c0, c1, c2, c3, c4]
            rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
            rcases (by omega : c_deg = 0 ∨ c_deg = 1 ∨ c_deg = 2) with rfl | rfl | rfl <;>
              simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]
    · rintro ⟨c, rfl⟩
      refine I3Ideal.add_mem (I3Ideal.add_mem (I3Ideal.add_mem (I3Ideal.add_mem (I3Ideal.add_mem I3Ideal.zero_mem ?_) ?_) ?_) ?_) ?_
      all_goals apply I3Ideal.mul_mem_left
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨poly3_reg_seq133, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [ideal3_poly3_133_char] at hx
      exact ⟨hx 0 0 0 (by omega) (by omega) (by omega),
             hx 0 1 0 (by omega) (by omega) (by omega),
             hx 0 2 0 (by omega) (by omega) (by omega),
             hx 0 0 1 (by omega) (by omega) (by omega),
             hx 0 1 1 (by omega) (by omega) (by omega),
             hx 0 0 2 (by omega) (by omega) (by omega)⟩
    · intro x hx
      rw [ideal3_poly3_133_char] at hx
      exact ⟨hx 0 0 0 (by omega) (by omega) (by omega),
             hx 0 1 0 (by omega) (by omega) (by omega),
             hx 0 0 1 (by omega) (by omega) (by omega)⟩
    · intro r
      constructor
      · intro hr j hj
        change ideal3Mem poly3CRing (mon3 1 0 0) (mon3 0 3 0) (mon3 0 0 3) (poly3Mul r j)
        rw [ideal3_poly3_133_char]
        intro a b c ha hb hc
        unfold poly3Mul
        have haz : a = 0 := by omega
        subst haz
        rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
        rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
          simp [List.range_succ, List.range_zero, hr.1, hr.2.1, hr.2.2,
            hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2]
      · intro hr
        have hm021 : I3Ideal.mem (mon3 0 2 1) := by simp [I3Ideal, mon3]
        have hm022 : I3Ideal.mem (mon3 0 2 2) := by simp [I3Ideal, mon3]
        have h000 := (ideal3_poly3_133_char _).mp (hr _ hm022) 0 2 2 (by omega) (by omega) (by omega)
        have h010 := (ideal3_poly3_133_char _).mp (hr _ hm021) 0 2 2 (by omega) (by omega) (by omega)
        have hm012 : I3Ideal.mem (mon3 0 1 2) := by simp [I3Ideal, mon3]
        have h001 := (ideal3_poly3_133_char _).mp (hr _ hm012) 0 2 2 (by omega) (by omega) (by omega)
        change poly3Mul r (mon3 0 2 2) 0 2 2 = 0 at h000
        change poly3Mul r (mon3 0 2 1) 0 2 2 = 0 at h010
        change poly3Mul r (mon3 0 1 2) 0 2 2 = 0 at h001
        rw [poly3Mul_mon3] at h000 h010 h001
        simp only [Nat.le_refl, and_self, ↓reduceIte, Nat.sub_self] at h000 h010 h001
        have h1 : (2 : Nat) - 1 = 1 := rfl
        rw [h1] at h010 h001
        exact ⟨h000, h001, h010⟩
    · intro r
      constructor
      · intro hr j hj
        change ideal3Mem poly3CRing (mon3 1 0 0) (mon3 0 3 0) (mon3 0 0 3) (poly3Mul r j)
        rw [ideal3_poly3_133_char]
        intro a b c ha hb hc
        unfold poly3Mul
        have haz : a = 0 := by omega
        subst haz
        rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
        rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
          simp [List.range_succ, List.range_zero, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
            hr.2.2.2.2.1, hr.2.2.2.2.2, hj.1, hj.2.1, hj.2.2]
      · intro hr
        have hm020 : J2Ideal.mem (mon3 0 2 0) := by simp [J2Ideal, mon3]
        have hm011 : J2Ideal.mem (mon3 0 1 1) := by simp [J2Ideal, mon3]
        have hm002 : J2Ideal.mem (mon3 0 0 2) := by simp [J2Ideal, mon3]
        have h000 := (ideal3_poly3_133_char _).mp (hr _ hm020) 0 2 0 (by omega) (by omega) (by omega)
        have h010 := (ideal3_poly3_133_char _).mp (hr _ hm011) 0 2 1 (by omega) (by omega) (by omega)
        have h020 := (ideal3_poly3_133_char _).mp (hr _ hm002) 0 2 2 (by omega) (by omega) (by omega)
        have h001 := (ideal3_poly3_133_char _).mp (hr _ hm020) 0 2 1 (by omega) (by omega) (by omega)
        have h011 := (ideal3_poly3_133_char _).mp (hr _ hm011) 0 2 2 (by omega) (by omega) (by omega)
        have h002 := (ideal3_poly3_133_char _).mp (hr _ hm020) 0 2 2 (by omega) (by omega) (by omega)
        change poly3Mul r (mon3 0 2 0) 0 2 0 = 0 at h000
        change poly3Mul r (mon3 0 1 1) 0 2 1 = 0 at h010
        change poly3Mul r (mon3 0 0 2) 0 2 2 = 0 at h020
        change poly3Mul r (mon3 0 2 0) 0 2 1 = 0 at h001
        change poly3Mul r (mon3 0 1 1) 0 2 2 = 0 at h011
        change poly3Mul r (mon3 0 2 0) 0 2 2 = 0 at h002
        rw [poly3Mul_mon3] at h000 h010 h020 h001 h011 h002
        simp only [Nat.zero_le, Nat.le_refl, and_self, ↓reduceIte, Nat.sub_zero, Nat.sub_self] at h000 h010 h020 h001 h011 h002
        exact ⟨h000, h010, h020, h001, h011, h002⟩
  · intro x
    constructor
    · intro hx
      let c0 : Poly3 := fun a b c => x (a + 1) b c
      let c1 : Poly3 := fun a b c => if a = 0 then x 0 (b + 2) c else 0
      let c2 : Poly3 := fun a b c => if a = 0 ∧ b = 0 ∧ c = 0 then x 0 1 1 else 0
      let c3 : Poly3 := fun a b c => if a = 0 ∧ b < 2 then x 0 b (c + 2) else 0
      refine ⟨fun i => match i.1 with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3, ?_⟩
      funext a b c_deg
      rw [poly3_finSum4_eval]
      change x a b c_deg =
        poly3Mul c0 (mon3 1 0 0) a b c_deg +
        poly3Mul c1 (mon3 0 2 0) a b c_deg +
        poly3Mul c2 (mon3 0 1 1) a b c_deg +
        poly3Mul c3 (mon3 0 0 2) a b c_deg
      rw [poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3, poly3Mul_mon3]
      by_cases ha : 1 ≤ a
      · have ha0 : a ≠ 0 := by omega
        dsimp only [c0, c1, c2, c3]; simp [ha, ha0, show a - 1 + 1 = a by omega]
      · have haz : a = 0 := by omega
        subst haz
        by_cases hb : 2 ≤ b
        · have hb0 : ¬ (b < 2) := by omega
          have hb1 : b - 1 ≠ 0 := by omega
          dsimp only [c0, c1, c2, c3]; simp [hb, hb0, hb1, show b - 2 + 2 = b by omega]
        · by_cases hc : 2 ≤ c_deg
          · have hb' : b < 2 := by omega
            have hc1 : c_deg - 1 ≠ 0 := by omega
            dsimp only [c0, c1, c2, c3]; simp [hb, hb', hc, hc1, show c_deg - 2 + 2 = c_deg by omega]
          · dsimp only [c0, c1, c2, c3]
            rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
            rcases (by omega : c_deg = 0 ∨ c_deg = 1) with rfl | rfl <;>
            simp [hx.1, hx.2.1, hx.2.2]
    · rintro ⟨c, rfl⟩
      refine J2Ideal.add_mem (J2Ideal.add_mem (J2Ideal.add_mem (J2Ideal.add_mem J2Ideal.zero_mem ?_) ?_) ?_) ?_
      all_goals apply J2Ideal.mul_mem_left
      · simp [J2Ideal, mon3]
      · simp [J2Ideal, mon3]
      · simp [J2Ideal, mon3]
      · simp [J2Ideal, mon3]

end OMA.P_mo_228409

theorem OMA.solution : type_of% @OMA.S_mo_228409.main :=
  ⟨OMA.P_mo_228409.part1_dual_cone,
   OMA.P_mo_228409.part2_linkage_symm,
   OMA.P_mo_228409.part2_colon_mono,
   OMA.P_mo_228409.part3_type2_aci,
   OMA.P_mo_228409.part4_type3_aci⟩
