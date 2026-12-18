import OMAStatements.S_mo_488125

/-!
# Proof of MO 488125: Thickening a 2-Complex to a 3-Manifold

We prove `OMA.S_mo_488125.main` completely from first principles using only `Mathlib.Init`:
1. Every finite graph (2-complex with `numFaces = 0`) admits an orientable 3-thickening.
2. Vertex-orientation gauge transformations preserve 3-thickenings (using orbit-bijection
   invariance of `cycleCount` under inversion and conjugation, plus telescoping of vertex
   signs around closed 2-cell boundaries) and characterize orientability.
3. Euler's edge bound `E + 6 ≤ 3 * V` holds for every connected simple graph with
   `0 < E` and minimum degree ≥ 2 admitting a planar rotation system; consequently,
   `K_5` admits no planar rotation system and `coneK5` admits no 3-thickening.
4. Whitney's uniqueness for `K_4` (all 16 rotation systems checked, exactly 2 planar),
   and the three explicit `K_4`-link 2-complexes `complexObs` (planar link, non-thickenable),
   `complexOri` (orientably thickenable), and `complexNonOri` (non-orientably thickenable
   only).
-/

open OMA.S_mo_488125

namespace OMA.P_mo_488125

/-! ### Section 1: Basic Algebra of `Sign`, `FinPerm`, `iterateN`, and `cycleCount` -/

private theorem sign_mul_pos_r (s : Sign) : s.mul .pos = s := by
  cases s <;> rfl

private theorem sign_mul_comm (a b : Sign) : a.mul b = b.mul a := by
  cases a <;> cases b <;> rfl

private theorem sign_mul_assoc (a b c : Sign) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem sign_mul_self (a : Sign) : a.mul a = .pos := by
  cases a <;> rfl

private def permId (n : Nat) : FinPerm n where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def permInv {n : Nat} (π : FinPerm n) : FinPerm n where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv

private theorem iterateN_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iterateN f (a + b) x = iterateN f a (iterateN f b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact congrArg f ih

private theorem iterateN_shift {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterateN f (k + 1) x = iterateN f k (f x) := by
  exact iterateN_add f k 1 x

private theorem iterateN_inj {n : Nat} (π : FinPerm n) (k : Nat) (x y : Fin n)
    (h : iterateN π.toFun k x = iterateN π.toFun k y) : x = y := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    have h1 := congrArg π.invFun h
    dsimp only [iterateN] at h1
    rw [π.left_inv, π.left_inv] at h1
    exact h1

private theorem iterateN_inv_cancel {n : Nat} (π : FinPerm n) (k : Nat) (x : Fin n) :
    iterateN π.invFun k (iterateN π.toFun k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterateN_shift π.invFun k]
    show iterateN π.invFun k (π.invFun (π.toFun (iterateN π.toFun k x))) = x
    rw [π.left_inv]
    exact ih

private theorem iterateN_to_cancel {n : Nat} (π : FinPerm n) (k : Nat) (x : Fin n) :
    iterateN π.toFun k (iterateN π.invFun k x) = x :=
  iterateN_inv_cancel (permInv π) k x

/-- List length bound: if every element of `l₁` is in `l₂` and `l₁` has no duplicates,
    then `l₁.length ≤ l₂.length`. -/
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro l₂ hnd hsub
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_l2 : a ∈ l₂ := hsub a (List.Mem.head _)
    have hle : t.length ≤ (l₂.erase a).length := by
      apply ih (l₂.erase a) ht_nd
      intro x hx
      have hne : x ≠ a := fun heq => ha_not_t (heq ▸ hx)
      have hx2 : x ∈ l₂ := hsub x (List.Mem.tail _ hx)
      exact (List.mem_erase_of_ne hne).mpr hx2
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha_l2]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha_l2
      omega
    dsimp only [List.length_cons]
    omega

/-- Any `Nodup` list of elements of `Fin n` has length at most `n`. -/
private theorem nodup_fin_length_le {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) :
    l.length ≤ n := by
  have h := nodup_length_le_of_subset l (List.finRange n) hnd (fun x _ => List.mem_finRange x)
  rw [List.length_finRange] at h
  exact h

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a t ih =>
    intro hnd
    have ha : a ∉ t := (List.nodup_cons.mp hnd).1
    have ht : t.Nodup := (List.nodup_cons.mp hnd).2
    dsimp only [List.filter]
    cases p a
    · exact ih ht
    · apply List.nodup_cons.mpr
      refine ⟨fun hm => ha (List.mem_filter.mp hm).1, ih ht⟩

/-- If a list `l` is not `Nodup`, there exist two distinct indices with equal elements. -/
private theorem not_nodup_exists_dup {α : Type} [DecidableEq α] :
    ∀ (l : List α), ¬ l.Nodup →
      ∃ (i j : Fin l.length), i.val < j.val ∧ l[i.val]'i.isLt = l[j.val]'j.isLt := by
  intro l
  induction l with
  | nil => intro h; exact False.elim (h List.nodup_nil)
  | cons a t ih =>
    intro hnd
    match (inferInstance : Decidable (a ∈ t)) with
    | isTrue ham =>
      obtain ⟨j, hjt, hj⟩ := List.getElem_of_mem ham
      exact ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨j + 1, Nat.succ_lt_succ hjt⟩, Nat.zero_lt_succ _, hj.symm⟩
    | isFalse hna =>
      have ht_not_nd : ¬ t.Nodup := fun ht => hnd (List.nodup_cons.mpr ⟨hna, ht⟩)
      obtain ⟨i, j, hij, heq⟩ := ih ht_not_nd
      exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩,
        Nat.succ_lt_succ hij, heq⟩

/-- Every element `x : Fin n` has a positive period `1 ≤ p ≤ n` under any `π : FinPerm n`. -/
private theorem perm_has_period {n : Nat} (π : FinPerm n) (x : Fin n) :
    ∃ p : Nat, 0 < p ∧ p ≤ n ∧ iterateN π.toFun p x = x := by
  let L : List (Fin n) := (List.finRange (n + 1)).map fun k => iterateN π.toFun k.val x
  have hlen : L.length = n + 1 := by
    show ((List.finRange (n + 1)).map _).length = n + 1
    rw [List.length_map, List.length_finRange]
  have hnotnd : ¬ L.Nodup := by
    intro hnd
    have hle := nodup_fin_length_le L hnd
    omega
  obtain ⟨i, j, hij, heq⟩ := not_nodup_exists_dup L hnotnd
  have hi_lt : i.val < n + 1 := by omega
  have hj_lt : j.val < n + 1 := by omega
  have hget : ∀ (idx : Fin L.length) (hlt : idx.val < n + 1),
      L[idx.val]'idx.isLt = iterateN π.toFun idx.val x := by
    intro idx hlt
    show ((List.finRange (n + 1)).map fun k => iterateN π.toFun k.val x)[idx.val]'idx.isLt = _
    rw [List.getElem_map]
    simp only [List.getElem_finRange, Fin.val_cast]
  rw [hget i hi_lt, hget j hj_lt] at heq
  have hdiff : j.val = i.val + (j.val - i.val) := by omega
  rw [hdiff, iterateN_add] at heq
  have hper : iterateN π.toFun (j.val - i.val) x = x :=
    iterateN_inj π i.val _ _ heq.symm
  exact ⟨j.val - i.val, by omega, by omega, hper⟩

/-- Periodicity implies `π^(m * p) x = x`. -/
private theorem iterateN_period_mul {α : Type} (f : α → α) (p : Nat) (x : α)
    (hp : iterateN f p x = x) : ∀ q : Nat, iterateN f (q * p) x = x := by
  intro q
  induction q with
  | zero => rw [Nat.zero_mul]; rfl
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_comm, iterateN_add, ih, hp]

/-- Any iterate `π^m x` is achieved in strictly fewer than `n` steps. -/
private theorem exists_iter_lt_n {n : Nat} (π : FinPerm n) (x : Fin n) (m : Nat) :
    ∃ k : Fin n, iterateN π.toFun k.val x = iterateN π.toFun m x := by
  obtain ⟨p, hp_pos, hp_le, hper⟩ := perm_has_period π x
  have hmod_lt : m % p < n := Nat.lt_of_lt_of_le (Nat.mod_lt m hp_pos) hp_le
  refine ⟨⟨m % p, hmod_lt⟩, ?_⟩
  have hdiv : m = m % p + (m / p) * p := by
    have := Nat.div_add_mod m p
    rw [Nat.mul_comm] at this
    omega
  conv => rhs; rw [hdiv]
  rw [iterateN_add, iterateN_period_mul π.toFun p x hper (m / p)]

/-- `y` is in the `π`-orbit of `x` iff `y` is in the `π⁻¹`-orbit of `x`. -/
private theorem orbit_inv_iff {n : Nat} (π : FinPerm n) (x y : Fin n) :
    (∃ k : Nat, iterateN π.toFun k x = y) ↔ (∃ k : Nat, iterateN π.invFun k x = y) := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨p, hp_pos, _, hper⟩ := perm_has_period π x
    let r := k % p
    have hr_le : r ≤ p := Nat.le_of_lt (Nat.mod_lt k hp_pos)
    have hmod_eq : iterateN π.toFun r x = iterateN π.toFun k x := by
      have hdiv : k = r + (k / p) * p := by
        have := Nat.div_add_mod k p
        rw [Nat.mul_comm] at this
        omega
      conv => rhs; rw [hdiv]
      rw [iterateN_add, iterateN_period_mul π.toFun p x hper (k / p)]
    refine ⟨p - r, ?_⟩
    rw [← hmod_eq]
    have hp_split : p = (p - r) + r := by omega
    have h1 : iterateN π.toFun (p - r) (iterateN π.toFun r x) = x := by
      rw [← iterateN_add, ← hp_split]; exact hper
    have h2 := congrArg (iterateN π.invFun (p - r)) h1
    rw [iterateN_inv_cancel] at h2
    exact h2.symm
  · rintro ⟨k, rfl⟩
    obtain ⟨p, hp_pos, _, hper⟩ := perm_has_period (permInv π) x
    let r := k % p
    have hr_le : r ≤ p := Nat.le_of_lt (Nat.mod_lt k hp_pos)
    have hmod_eq : iterateN π.invFun r x = iterateN π.invFun k x := by
      have hdiv : k = r + (k / p) * p := by
        have := Nat.div_add_mod k p
        rw [Nat.mul_comm] at this
        omega
      conv => rhs; rw [hdiv]
      rw [iterateN_add, iterateN_period_mul π.invFun p x hper (k / p)]
    refine ⟨p - r, ?_⟩
    rw [← hmod_eq]
    have hp_split : p = (p - r) + r := by omega
    have h1 : iterateN π.invFun (p - r) (iterateN π.invFun r x) = x := by
      rw [← iterateN_add, ← hp_split]; exact hper
    have h2 := congrArg (iterateN π.toFun (p - r)) h1
    rw [iterateN_to_cancel] at h2
    exact h2.symm

/-- `isOrbitMin π.toFun x = true` iff `x.val ≤ y.val` for every `y` in the `π`-orbit of `x`. -/
private theorem isOrbitMin_iff {n : Nat} (π : FinPerm n) (x : Fin n) :
    isOrbitMin π.toFun x = true ↔ ∀ m : Nat, x.val ≤ (iterateN π.toFun m x).val := by
  unfold isOrbitMin
  rw [List.all_eq_true]
  constructor
  · intro h m
    obtain ⟨k, hk⟩ := exists_iter_lt_n π x m
    rw [← hk]
    exact of_decide_eq_true (h k (List.mem_finRange k))
  · intro h k _
    exact decide_eq_true (h k.val)

/-- Minimum of a non-empty list of `Fin n` by `.val`. -/
private def listMinFin {n : Nat} : List (Fin n) → Fin n → Fin n
  | [], acc => acc
  | a :: t, acc => listMinFin t (if a.val < acc.val then a else acc)

private theorem listMinFin_mem {n : Nat} :
    ∀ (l : List (Fin n)) (acc : Fin n), listMinFin l acc = acc ∨ listMinFin l acc ∈ l := by
  intro l
  induction l with
  | nil => intro acc; exact Or.inl rfl
  | cons a t ih =>
    intro acc
    dsimp only [listMinFin]
    split
    · cases ih a with
      | inl h => rw [h]; exact Or.inr (List.Mem.head _)
      | inr h => exact Or.inr (List.Mem.tail _ h)
    · cases ih acc with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (List.Mem.tail _ h)

private theorem listMinFin_le_acc {n : Nat} :
    ∀ (l : List (Fin n)) (acc : Fin n), (listMinFin l acc).val ≤ acc.val := by
  intro l
  induction l with
  | nil => intro acc; exact Nat.le_refl _
  | cons a t ih =>
    intro acc
    dsimp only [listMinFin]
    split
    · next hlt => exact Nat.le_trans (ih a) (Nat.le_of_lt hlt)
    · exact ih acc

private theorem listMinFin_le_mem {n : Nat} :
    ∀ (l : List (Fin n)) (acc x : Fin n), x ∈ l → (listMinFin l acc).val ≤ x.val := by
  intro l
  induction l with
  | nil => intro _ _ hx; cases hx
  | cons a t ih =>
    intro acc x hx
    dsimp only [listMinFin]
    cases hx with
    | head =>
      split
      · exact listMinFin_le_acc t a
      · next hge => exact Nat.le_trans (listMinFin_le_acc t acc) (Nat.le_of_not_lt hge)
    | tail _ hxt =>
      split
      · exact ih a x hxt
      · exact ih acc x hxt

/-- The canonical minimum element in the `π`-orbit of `x`. -/
private def minOfOrbit {n : Nat} (π : FinPerm n) (x : Fin n) : Fin n :=
  listMinFin ((List.finRange n).map fun k => iterateN π.toFun k.val x) x

private theorem minOfOrbit_in_orbit {n : Nat} (π : FinPerm n) (x : Fin n) :
    ∃ k : Nat, iterateN π.toFun k x = minOfOrbit π x := by
  unfold minOfOrbit
  cases listMinFin_mem ((List.finRange n).map fun k => iterateN π.toFun k.val x) x with
  | inl h => exact ⟨0, h.symm⟩
  | inr h =>
    obtain ⟨k, _, hk⟩ := List.mem_map.mp h
    exact ⟨k.val, hk⟩

private theorem minOfOrbit_le_orbit {n : Nat} (π : FinPerm n) (x : Fin n) (m : Nat) :
    (minOfOrbit π x).val ≤ (iterateN π.toFun m x).val := by
  obtain ⟨k, hk⟩ := exists_iter_lt_n π x m
  rw [← hk]
  apply listMinFin_le_mem
  exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩

private theorem isOrbitMin_minOfOrbit {n : Nat} (π : FinPerm n) (x : Fin n) :
    isOrbitMin π.toFun (minOfOrbit π x) = true := by
  rw [isOrbitMin_iff]
  intro m
  obtain ⟨k, hk⟩ := minOfOrbit_in_orbit π x
  have hle := minOfOrbit_le_orbit π x (m + k)
  rw [iterateN_add, hk] at hle
  exact hle

private theorem minOfOrbit_eq_of_orbit {n : Nat} (π : FinPerm n) (x y : Fin n)
    (hxy : ∃ k : Nat, iterateN π.toFun k x = y) :
    minOfOrbit π y = minOfOrbit π x := by
  have hyx : ∃ k : Nat, iterateN π.toFun k y = x := by
    obtain ⟨k, hk⟩ := hxy
    have h1 : iterateN π.invFun k y = x := by rw [← hk, iterateN_inv_cancel]
    exact (orbit_inv_iff π y x).mpr ⟨k, h1⟩
  obtain ⟨a, ha⟩ := hxy
  obtain ⟨b, hb⟩ := hyx
  obtain ⟨c, hc⟩ := minOfOrbit_in_orbit π y
  obtain ⟨d, hd⟩ := minOfOrbit_in_orbit π x
  have hle1 : (minOfOrbit π x).val ≤ (minOfOrbit π y).val := by
    rw [← hc, ← ha, ← iterateN_add]
    exact minOfOrbit_le_orbit π x (c + a)
  have hle2 : (minOfOrbit π y).val ≤ (minOfOrbit π x).val := by
    rw [← hd, ← hb, ← iterateN_add]
    exact minOfOrbit_le_orbit π y (d + b)
  exact Fin.ext (Nat.le_antisymm hle2 hle1)

private theorem minOfOrbit_of_isOrbitMin {n : Nat} (π : FinPerm n) (m : Fin n)
    (hm : isOrbitMin π.toFun m = true) : minOfOrbit π m = m := by
  obtain ⟨k, hk⟩ := minOfOrbit_in_orbit π m
  have h1 : m.val ≤ (minOfOrbit π m).val := by
    rw [← hk]
    exact (isOrbitMin_iff π m).mp hm k
  have h2 : (minOfOrbit π m).val ≤ m.val := minOfOrbit_le_orbit π m 0
  exact Fin.ext (Nat.le_antisymm h2 h1)

/-- Injective map between `Nodup` lists yields length inequality. -/
private theorem nodup_length_le_of_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (l₁ : List α) (l₂ : List β) (f : α → β)
    (hnd : l₁.Nodup)
    (hmap : ∀ x, x ∈ l₁ → f x ∈ l₂)
    (hinj : ∀ x y, x ∈ l₁ → y ∈ l₁ → f x = f y → x = y) :
    l₁.length ≤ l₂.length := by
  have hnd_map : (l₁.map f).Nodup := by
    clear hmap
    induction l₁ with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      have ha : a ∉ t := (List.nodup_cons.mp hnd).1
      have ht : t.Nodup := (List.nodup_cons.mp hnd).2
      apply List.nodup_cons.mpr
      refine ⟨?_, ih ht (fun x y hx hy => hinj x y (List.Mem.tail _ hx) (List.Mem.tail _ hy))⟩
      intro hmem
      obtain ⟨y, hyt, hfy⟩ := List.mem_map.mp hmem
      have hay := hinj a y (List.Mem.head _) (List.Mem.tail _ hyt) hfy.symm
      exact ha (hay ▸ hyt)
  have hle := nodup_length_le_of_subset (l₁.map f) l₂ hnd_map (by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact hmap a ha)
  rw [List.length_map] at hle
  exact hle

/-- `cycleCount` is invariant under inverting a permutation. -/
private theorem cycleCount_inv {n : Nat} (π : FinPerm n) :
    cycleCount π.invFun = cycleCount π.toFun := by
  unfold cycleCount
  have hfilt : isOrbitMin π.invFun = isOrbitMin π.toFun := by
    funext x
    match h1 : isOrbitMin π.invFun x, h2 : isOrbitMin π.toFun x with
    | true, true => rfl
    | false, false => rfl
    | true, false =>
      have hmin := (isOrbitMin_iff (permInv π) x).mp h1
      have htrue : isOrbitMin π.toFun x = true := by
        rw [isOrbitMin_iff]
        intro m
        obtain ⟨k, hk⟩ := (orbit_inv_iff π x (iterateN π.toFun m x)).mp ⟨m, rfl⟩
        rw [← hk]
        exact hmin k
      rw [htrue] at h2; cases h2
    | false, true =>
      have hmin := (isOrbitMin_iff π x).mp h2
      have htrue : isOrbitMin π.invFun x = true := by
        change isOrbitMin (permInv π).toFun x = true
        rw [isOrbitMin_iff (permInv π)]
        intro m
        obtain ⟨k, hk⟩ := (orbit_inv_iff π x (iterateN π.invFun m x)).mpr ⟨m, rfl⟩
        show x.val ≤ (iterateN π.invFun m x).val
        rw [← hk]
        exact hmin k
      rw [htrue] at h1; cases h1
  rw [hfilt]

/-- `cycleCount` is invariant under conjugation `g ∘ π ∘ g⁻¹`. -/
private theorem cycleCount_conj {n : Nat} (g π : FinPerm n) :
    cycleCount (g.comp (π.comp (permInv g))).toFun = cycleCount π.toFun := by
  let π' := g.comp (π.comp (permInv g))
  have hle_dir : ∀ (h g₁ g₂ : FinPerm n),
      (∀ x, h.toFun (g₁.toFun x) = g₁.toFun (g₂.toFun x)) →
      cycleCount g₂.toFun ≤ cycleCount h.toFun := by
    intro h g₁ g₂ hconj
    have hiter : ∀ k x, iterateN h.toFun k (g₁.toFun x) = g₁.toFun (iterateN g₂.toFun k x) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro x; show h.toFun (iterateN h.toFun k (g₁.toFun x)) = _; rw [ih, hconj]; rfl
    unfold cycleCount
    apply nodup_length_le_of_inj
      ((List.finRange n).filter (isOrbitMin g₂.toFun))
      ((List.finRange n).filter (isOrbitMin h.toFun))
      (fun x => minOfOrbit h (g₁.toFun x))
    · exact nodup_filter _ _ (List.nodup_finRange n)
    · intro x _
      exact List.mem_filter.mpr ⟨List.mem_finRange _, isOrbitMin_minOfOrbit h (g₁.toFun x)⟩
    · intro x y hx hy heq
      have hxm : isOrbitMin g₂.toFun x = true := (List.mem_filter.mp hx).2
      have hym : isOrbitMin g₂.toFun y = true := (List.mem_filter.mp hy).2
      obtain ⟨k₁, hk₁⟩ := minOfOrbit_in_orbit h (g₁.toFun x)
      obtain ⟨k₂, hk₂⟩ := minOfOrbit_in_orbit h (g₁.toFun y)
      rw [heq] at hk₁
      have hgx : iterateN h.toFun k₁ (g₁.toFun x) = iterateN h.toFun k₂ (g₁.toFun y) := hk₁.trans hk₂.symm
      rw [hiter k₁ x, hiter k₂ y] at hgx
      have hxy_it : iterateN g₂.toFun k₁ x = iterateN g₂.toFun k₂ y := by
        have := congrArg g₁.invFun hgx
        rw [g₁.left_inv, g₁.left_inv] at this
        exact this
      have horb : minOfOrbit g₂ x = minOfOrbit g₂ y := by
        have h1 : minOfOrbit g₂ (iterateN g₂.toFun k₁ x) = minOfOrbit g₂ x :=
          minOfOrbit_eq_of_orbit g₂ x _ ⟨k₁, rfl⟩
        have h2 : minOfOrbit g₂ (iterateN g₂.toFun k₂ y) = minOfOrbit g₂ y :=
          minOfOrbit_eq_of_orbit g₂ y _ ⟨k₂, rfl⟩
        rw [← h1, hxy_it, h2]
      rw [minOfOrbit_of_isOrbitMin g₂ x hxm, minOfOrbit_of_isOrbitMin g₂ y hym] at horb
      exact horb
  have h1 : cycleCount π.toFun ≤ cycleCount π'.toFun := by
    apply hle_dir π' g π
    intro x
    show g.toFun (π.toFun (g.invFun (g.toFun x))) = g.toFun (π.toFun x)
    rw [g.left_inv]
  have h2 : cycleCount π'.toFun ≤ cycleCount π.toFun := by
    apply hle_dir π (permInv g) π'
    intro x
    show π.toFun (g.invFun x) = g.invFun (g.toFun (π.toFun (g.invFun x)))
    rw [g.left_inv]
  exact Nat.le_antisymm h2 h1

/-- If a permutation `π : FinPerm n` has no fixed points and no 2-cycles, then `3 * cycleCount π ≤ n`. -/
private theorem three_mul_cycleCount_le {n : Nat} (π : FinPerm n)
    (h1 : ∀ x : Fin n, π.toFun x ≠ x)
    (h2 : ∀ x : Fin n, π.toFun (π.toFun x) ≠ x) :
    3 * cycleCount π.toFun ≤ n := by
  let mins := (List.finRange n).filter (isOrbitMin π.toFun)
  let pairs : List (Fin n × Fin 3) :=
    mins.flatMap fun m => [(m, ⟨0, by decide⟩), (m, ⟨1, by decide⟩), (m, ⟨2, by decide⟩)]
  have hlen : pairs.length = 3 * mins.length := by
    show (mins.flatMap _).length = 3 * mins.length
    induction mins with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      rw [ih]
      omega
  have hmins_nd : mins.Nodup := nodup_filter _ _ (List.nodup_finRange n)
  have hpairs_nd : pairs.Nodup := by
    show (mins.flatMap _).Nodup
    clear hlen
    generalize hml : mins = l at hmins_nd ⊢
    clear hml
    induction l with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      have ha : a ∉ t := (List.nodup_cons.mp hmins_nd).1
      have ht : t.Nodup := (List.nodup_cons.mp hmins_nd).2
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      have hnot_in_flat : ∀ (j : Fin 3), (a, j) ∉ t.flatMap (fun m => [(m, ⟨0, by decide⟩), (m, ⟨1, by decide⟩), (m, ⟨2, by decide⟩)]) := by
        intro j hmem
        obtain ⟨m, hmt, hmj⟩ := List.mem_flatMap.mp hmem
        have hma : a = m := by
          cases hmj with
          | head => rfl
          | tail _ hmj =>
            cases hmj with
            | head => rfl
            | tail _ hmj =>
              cases hmj with
              | head => rfl
              | tail _ hmj => cases hmj
        exact ha (hma ▸ hmt)
      apply List.nodup_cons.mpr
      refine ⟨?_, ?_⟩
      · intro hmem
        cases hmem with
        | tail _ hmem =>
          cases hmem with
          | tail _ hmem => exact hnot_in_flat _ hmem
      · apply List.nodup_cons.mpr
        refine ⟨?_, ?_⟩
        · intro hmem
          cases hmem with
          | tail _ hmem => exact hnot_in_flat _ hmem
        · apply List.nodup_cons.mpr
          exact ⟨hnot_in_flat _, ih ht⟩
  have hle : pairs.length ≤ (List.finRange n).length := by
    apply nodup_length_le_of_inj pairs (List.finRange n) (fun p => iterateN π.toFun p.2.val p.1)
      hpairs_nd (fun _ _ => List.mem_finRange _)
    intro p₁ p₂ hp₁ hp₂ heq
    have hmem_mins : ∀ p, p ∈ pairs → isOrbitMin π.toFun p.1 = true := by
      intro p hp
      obtain ⟨m, hm, hpm⟩ := List.mem_flatMap.mp hp
      have hpm1 : p.1 = m := by
        cases hpm with
        | head => rfl
        | tail _ hpm =>
          cases hpm with
          | head => rfl
          | tail _ hpm =>
            cases hpm with
            | head => rfl
            | tail _ hpm => cases hpm
      rw [hpm1]
      exact (List.mem_filter.mp hm).2
    have hm1 := hmem_mins p₁ hp₁
    have hm2 := hmem_mins p₂ hp₂
    have heq_m : p₁.1 = p₂.1 := by
      have h_a : minOfOrbit π (iterateN π.toFun p₁.2.val p₁.1) = p₁.1 :=
        (minOfOrbit_eq_of_orbit π p₁.1 _ ⟨p₁.2.val, rfl⟩).trans (minOfOrbit_of_isOrbitMin π p₁.1 hm1)
      have h_b : minOfOrbit π (iterateN π.toFun p₂.2.val p₂.1) = p₂.1 :=
        (minOfOrbit_eq_of_orbit π p₂.1 _ ⟨p₂.2.val, rfl⟩).trans (minOfOrbit_of_isOrbitMin π p₂.1 hm2)
      rw [← h_a, heq, h_b]
    rcases p₁ with ⟨m₁, ⟨i₁, hi₁⟩⟩
    rcases p₂ with ⟨m₂, ⟨i₂, hi₂⟩⟩
    dsimp only at heq_m heq
    subst heq_m
    have hi : i₁ = i₂ := by
      match i₁, i₂ with
      | 0, 0 => rfl
      | 1, 1 => rfl
      | 2, 2 => rfl
      | 0, 1 => exact False.elim (h1 m₁ heq.symm)
      | 1, 0 => exact False.elim (h1 m₁ heq)
      | 0, 2 => exact False.elim (h2 m₁ heq.symm)
      | 2, 0 => exact False.elim (h2 m₁ heq)
      | 1, 2 => exact False.elim (h1 m₁ (iterateN_inj π 1 _ _ heq.symm))
      | 2, 1 => exact False.elim (h1 m₁ (iterateN_inj π 1 _ _ heq))
      | n + 3, _ => omega
      | _, n + 3 => omega
    subst hi
    rfl
  rw [hlen, List.length_finRange] at hle
  exact hle

/-! ### Section 2: Reversing Rotation Systems, Graphs (Part 1), and Gauge Action (Part 2) -/

private def reverseRot {G : FinGraph} (ρ : RotationSystem G) : RotationSystem G where
  rot := permInv ρ.rot
  preserves_src := fun d => by
    have h := ρ.preserves_src (ρ.rot.invFun d)
    rw [ρ.rot.right_inv] at h
    exact h.symm
  star_transitive := fun d₁ d₂ hsrc => by
    obtain ⟨k, hk⟩ := ρ.star_transitive d₂ d₁ hsrc.symm
    refine ⟨k, ?_⟩
    have h1 := congrArg (iterateN ρ.rot.invFun k) hk
    rw [iterateN_inv_cancel] at h1
    exact h1.symm

private theorem reverseRot_numFaces {G : FinGraph} (ρ : RotationSystem G) :
    (reverseRot ρ).numFaces = ρ.numFaces := by
  unfold RotationSystem.numFaces RotationSystem.facePerm reverseRot
  dsimp only
  rw [← cycleCount_inv ((permInv ρ.rot).comp G.alpha)]
  have hinv_eq : (permInv ((permInv ρ.rot).comp G.alpha)).toFun =
      (G.alpha.comp ((ρ.rot.comp G.alpha).comp (permInv G.alpha))).toFun := by
    funext d
    show G.alpha.invFun (ρ.rot.toFun d) = G.alpha.toFun (ρ.rot.toFun (G.alpha.toFun (G.alpha.invFun d)))
    rw [G.alpha.right_inv]
    have hα : G.alpha.invFun = G.alpha.toFun := by
      funext x
      have h1 := G.alpha_invol (G.alpha.invFun x)
      rw [G.alpha.right_inv] at h1
      exact h1.symm
    rw [hα]
  change cycleCount (permInv ((permInv ρ.rot).comp G.alpha)).toFun = _
  rw [hinv_eq]
  exact cycleCount_conj G.alpha (ρ.rot.comp G.alpha)

private def reversePlanarRot {G : FinGraph} (ρ : PlanarRotationSystem G) : PlanarRotationSystem G where
  toRotationSystem := reverseRot ρ.toRotationSystem
  euler_planar := by
    rw [reverseRot_numFaces ρ.toRotationSystem]
    exact ρ.euler_planar

/-- Part 1: Every finite graph (`X.numFaces = 0`) admits an orientable 3-thickening. -/
private theorem graphs_always_thicken (X : CombinatorialTwoComplex) (hF : X.numFaces = 0) :
    ∃ T : ThreeThickening X, IsOrientableThickening T := by
  have hall : allFaceSteps X = [] := by
    unfold allFaceSteps
    apply List.flatMap_eq_nil_iff.mpr
    intro f _
    exact False.elim (Nat.not_lt_zero f.val (hF ▸ f.isLt))
  have hcorners : ∀ v : Fin X.numVerts, vertexCorners X v = [] := by
    intro v
    unfold vertexCorners
    rw [hall]
    rfl
  let rotV : ∀ v : Fin X.numVerts, PlanarRotationSystem (vertexLink X v) := fun v =>
    { rot := permId (2 * (vertexLink X v).numEdges)
      preserves_src := fun _ => rfl
      star_transitive := fun d₁ _ _ => by
        have h0 : (vertexLink X v).numEdges = 0 := by
          show (vertexCorners X v).length = 0; rw [hcorners v]; rfl
        have hd := d₁.isLt
        omega
      euler_planar := by
        have h0 : (vertexLink X v).numEdges = 0 := by
          show (vertexCorners X v).length = 0; rw [hcorners v]; rfl
        have hno_dart : ∀ u : Fin (vertexLink X v).numVerts, (vertexLink X v).isActive u = false := by
          intro u
          unfold FinGraph.isActive
          apply List.any_eq_false.mpr
          intro d _
          exact False.elim (by have := d.isLt; omega)
        have hactV : (vertexLink X v).numActiveVerts = 0 := by
          unfold FinGraph.numActiveVerts
          have hnil : (List.finRange (vertexLink X v).numVerts).filter (vertexLink X v).isActive = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro u _; rw [hno_dart u]; intro h; cases h
          rw [hnil]; rfl
        have hactC : (vertexLink X v).numActiveComps = 0 := by
          unfold FinGraph.numActiveComps
          have hnil : (List.finRange (vertexLink X v).numVerts).filter (vertexLink X v).isActiveCompMin = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro u _
            unfold FinGraph.isActiveCompMin
            rw [hno_dart u]; intro h; cases h
          rw [hnil]; rfl
        have hnf : cycleCount (FinPerm.comp (permId (2 * (vertexLink X v).numEdges)) (vertexLink X v).alpha).toFun = 0 := by
          unfold cycleCount
          have hnil : (List.finRange (2 * (vertexLink X v).numEdges)).filter
              (isOrbitMin (FinPerm.comp (permId (2 * (vertexLink X v).numEdges)) (vertexLink X v).alpha).toFun) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro d _; exact False.elim (by have := d.isLt; omega)
          rw [hnil]; rfl
        show (vertexLink X v).numActiveVerts +
          cycleCount (FinPerm.comp (permId (2 * (vertexLink X v).numEdges)) (vertexLink X v).alpha).toFun =
          (vertexLink X v).numEdges + 2 * (vertexLink X v).numActiveComps
        rw [hactV, hactC, hnf, h0] }
  refine ⟨{
    vertRot := rotV
    edgeSign := fun _ => .pos
    cocycle := fun f => False.elim (Nat.not_lt_zero f.val (hF ▸ f.isLt))
    edge_compat := fun e d₁ => by
      have h0 : (vertexCorners X (X.src e)).length = 0 := by rw [hcorners]; rfl
      have hd := d₁.isLt; omega },
    ⟨fun _ => .pos, fun _ => rfl⟩⟩

/-- Telescoping of a coboundary `ε(src e) * ε(tgt e)` along a chain of steps. -/
private theorem foldl_coboundary_chain (X : CombinatorialTwoComplex)
    (w : Fin X.numEdges → Sign) (ε : Fin X.numVerts → Sign) :
    ∀ (steps : List (Fin X.numEdges × Sign)) (startV endV : Fin X.numVerts) (acc : Sign),
      (∀ (h : 0 < steps.length), edgeEnd X.src X.tgt (steps[0]'h).1 (steps[0]'h).2 = startV) →
      (∀ (h : 0 < steps.length),
        edgeEnd X.src X.tgt (steps[steps.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).1
          (steps[steps.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).2.flip = endV) →
      (steps = [] → startV = endV) →
      (∀ (i : Nat) (h : i + 1 < steps.length),
        edgeEnd X.src X.tgt (steps[i]'(Nat.lt_of_succ_lt h)).1 (steps[i]'(Nat.lt_of_succ_lt h)).2.flip =
        edgeEnd X.src X.tgt (steps[i + 1]'h).1 (steps[i + 1]'h).2) →
      steps.foldl (fun a st => a.mul (((ε (X.src st.1)).mul (w st.1)).mul (ε (X.tgt st.1)))) acc =
        ((steps.foldl (fun a st => a.mul (w st.1)) acc).mul (ε startV)).mul (ε endV) := by
  intro steps
  induction steps with
  | nil =>
    intro startV endV acc _ _ hnil _
    rw [hnil rfl]
    dsimp only [List.foldl]
    rw [sign_mul_assoc, sign_mul_self, sign_mul_pos_r]
  | cons hd tl ih =>
    intro startV endV acc hstart hend _ hchain
    have hhd_start : edgeEnd X.src X.tgt hd.1 hd.2 = startV := hstart (Nat.zero_lt_succ _)
    let midV := edgeEnd X.src X.tgt hd.1 hd.2.flip
    have hpair : (ε (X.src hd.1)).mul (ε (X.tgt hd.1)) = (ε startV).mul (ε midV) := by
      rw [← hhd_start]
      show (ε (X.src hd.1)).mul (ε (X.tgt hd.1)) =
        (ε (edgeEnd X.src X.tgt hd.1 hd.2)).mul (ε (edgeEnd X.src X.tgt hd.1 hd.2.flip))
      cases hd.2
      · rfl
      · exact sign_mul_comm _ _
    have hstep_val : ((ε (X.src hd.1)).mul (w hd.1)).mul (ε (X.tgt hd.1)) =
        ((w hd.1).mul (ε startV)).mul (ε midV) := by
      rw [sign_mul_comm (ε (X.src hd.1)) (w hd.1), sign_mul_assoc, hpair, ← sign_mul_assoc]
    dsimp only [List.foldl]
    rw [hstep_val]
    have hfold_mul : ∀ (l : List (Fin X.numEdges × Sign)) (a c : Sign),
        l.foldl (fun x st => x.mul (w st.1)) (a.mul c) =
        (l.foldl (fun x st => x.mul (w st.1)) a).mul c := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons x xs ihx =>
        intro a c
        dsimp only [List.foldl]
        rw [sign_mul_assoc, sign_mul_comm c (w x.1), ← sign_mul_assoc]
        exact ihx _ c
    have hmid_start : ∀ h : 0 < tl.length, edgeEnd X.src X.tgt (tl[0]'h).1 (tl[0]'h).2 = midV := by
      intro h
      exact (hchain 0 (Nat.succ_lt_succ h)).symm
    have htl_end : ∀ h : 0 < tl.length,
        edgeEnd X.src X.tgt (tl[tl.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).1
          (tl[tl.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).2.flip = endV := by
      intro h
      have he := hend (Nat.zero_lt_succ _)
      have hidx : (hd :: tl).length - 1 = tl.length := rfl
      have hget : (hd :: tl)[(hd :: tl).length - 1]'(Nat.sub_lt (Nat.zero_lt_succ _) Nat.zero_lt_one) =
          tl[tl.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) := by
        cases tl with
        | nil => cases h
        | cons b bs => rfl
      rw [hget] at he
      exact he
    have htl_nil : tl = [] → midV = endV := by
      intro hnil
      subst hnil
      exact hend (Nat.zero_lt_succ _)
    have htl_chain : ∀ (i : Nat) (h : i + 1 < tl.length),
        edgeEnd X.src X.tgt (tl[i]'(Nat.lt_of_succ_lt h)).1 (tl[i]'(Nat.lt_of_succ_lt h)).2.flip =
        edgeEnd X.src X.tgt (tl[i + 1]'h).1 (tl[i + 1]'h).2 := by
      intro i h
      exact hchain (i + 1) (Nat.succ_lt_succ h)
    rw [ih midV endV _ hmid_start htl_end htl_nil htl_chain]
    have hacc : acc.mul (((w hd.1).mul (ε startV)).mul (ε midV)) =
        (acc.mul (w hd.1)).mul ((ε startV).mul (ε midV)) := by
      rw [← sign_mul_assoc, ← sign_mul_assoc, sign_mul_assoc (acc.mul (w hd.1))]
    rw [hacc, hfold_mul tl (acc.mul (w hd.1)) ((ε startV).mul (ε midV))]
    generalize List.foldl (fun x st => x.mul (w st.1)) (acc.mul (w hd.1)) tl = F
    cases F <;> cases ε startV <;> cases ε midV <;> cases ε endV <;> rfl

/-- Part 2a: Vertex-orientation gauge transformations preserve 3-thickenings. -/
private theorem gauge_transform (X : CombinatorialTwoComplex)
    (T : ThreeThickening X) (ε : Fin X.numVerts → Sign) :
    ∃ T' : ThreeThickening X,
      (∀ e, T'.edgeSign e = ((ε (X.src e)).mul (T.edgeSign e)).mul (ε (X.tgt e))) ∧
      (∀ v, (T'.vertRot v).rot.toFun =
        match ε v with
        | .pos => (T.vertRot v).rot.toFun
        | .neg => (T.vertRot v).rot.invFun) := by
  let rot' : ∀ v : Fin X.numVerts, PlanarRotationSystem (vertexLink X v) := fun v =>
    match ε v with
    | .pos => T.vertRot v
    | .neg => reversePlanarRot (T.vertRot v)
  let w' : Fin X.numEdges → Sign := fun e =>
    ((ε (X.src e)).mul (T.edgeSign e)).mul (ε (X.tgt e))
  have hcoc : ∀ f : Fin X.numFaces, faceSignProd X w' f = .pos := by
    intro f
    unfold faceSignProd
    let steps := X.faceSteps f
    have hpos : 0 < steps.length := X.face_nonempty f
    let v0 := edgeEnd X.src X.tgt (steps[0]'hpos).1 (steps[0]'hpos).2
    have hend : ∀ h : 0 < steps.length,
        edgeEnd X.src X.tgt (steps[steps.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).1
          (steps[steps.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).2.flip = v0 := by
      intro h
      have hcl := X.face_closed f ⟨steps.length - 1, Nat.sub_lt h Nat.zero_lt_one⟩
      dsimp only at hcl
      have hmod : (steps.length - 1 + 1) % steps.length = 0 := by
        have : steps.length - 1 + 1 = steps.length := Nat.sub_add_cancel h
        rw [this, Nat.mod_self]
      have hget0 : steps[(steps.length - 1 + 1) % steps.length]'(Nat.mod_lt _ h) = steps[0]'hpos := by
        simp only [hmod]
      rw [hget0] at hcl
      exact hcl
    have hchain : ∀ (i : Nat) (h : i + 1 < steps.length),
        edgeEnd X.src X.tgt (steps[i]'(Nat.lt_of_succ_lt h)).1 (steps[i]'(Nat.lt_of_succ_lt h)).2.flip =
        edgeEnd X.src X.tgt (steps[i + 1]'h).1 (steps[i + 1]'h).2 := by
      intro i h
      have hcl := X.face_closed f ⟨i, Nat.lt_of_succ_lt h⟩
      dsimp only at hcl
      have hmod : (i + 1) % steps.length = i + 1 := Nat.mod_eq_of_lt h
      have hget : steps[(i + 1) % steps.length]'(Nat.mod_lt _ hpos) = steps[i + 1]'h := by
        simp only [hmod]
      rw [hget] at hcl
      exact hcl
    have hfold := foldl_coboundary_chain X T.edgeSign ε steps v0 v0 .pos
      (fun _ => rfl) hend (fun _ => rfl) hchain
    rw [hfold, sign_mul_assoc, sign_mul_self, sign_mul_pos_r]
    exact T.cocycle f
  have hcompat : ∀ (e : Fin X.numEdges)
      (d₁ d₂ : Fin (2 * (vertexCorners X (X.src e)).length))
      (t₁ t₂ : Fin (2 * (vertexCorners X (X.tgt e)).length)),
      linkDartOfFin X (X.src e) d₁ = ⟨(linkDartOfFin X (X.tgt e) t₁).step, .pos⟩ →
      linkDartOfFin X (X.tgt e) t₁ = ⟨(linkDartOfFin X (X.tgt e) t₁).step, .neg⟩ →
      (linkDartOfFin X (X.tgt e) t₁).step.entry.1 = e →
      linkDartOfFin X (X.src e) d₂ = ⟨(linkDartOfFin X (X.tgt e) t₂).step, .pos⟩ →
      linkDartOfFin X (X.tgt e) t₂ = ⟨(linkDartOfFin X (X.tgt e) t₂).step, .neg⟩ →
      (linkDartOfFin X (X.tgt e) t₂).step.entry.1 = e →
      (rot' (X.src e)).rot.toFun d₁ = d₂ →
      match w' e with
      | .pos => (rot' (X.tgt e)).rot.toFun t₂ = t₁
      | .neg => (rot' (X.tgt e)).rot.toFun t₁ = t₂ := by
    intro e d₁ d₂ t₁ t₂ hd1 ht1 he1 hd2 ht2 he2 hrot
    dsimp only [rot', w'] at hrot ⊢
    cases hs : ε (X.src e) <;> cases ht : ε (X.tgt e) <;> cases hw : T.edgeSign e
    · -- pos, pos, pos
      rw [hs] at hrot
      have hc := T.edge_compat e d₁ d₂ t₁ t₂ hd1 ht1 he1 hd2 ht2 he2 hrot
      rw [hw] at hc; exact hc
    · -- pos, pos, neg
      rw [hs] at hrot
      have hc := T.edge_compat e d₁ d₂ t₁ t₂ hd1 ht1 he1 hd2 ht2 he2 hrot
      rw [hw] at hc; exact hc
    · -- pos, neg, pos -> w' = neg, rot'(tgt) = inv
      rw [hs] at hrot
      have hc : (T.vertRot (X.tgt e)).rot.toFun t₂ = t₁ := by
        have h := T.edge_compat e d₁ d₂ t₁ t₂ hd1 ht1 he1 hd2 ht2 he2 hrot
        rw [hw] at h; exact h
      exact (congrArg (T.vertRot (X.tgt e)).rot.invFun hc.symm).trans ((T.vertRot (X.tgt e)).rot.left_inv t₂)
    · -- pos, neg, neg -> w' = pos, rot'(tgt) = inv
      rw [hs] at hrot
      have hc : (T.vertRot (X.tgt e)).rot.toFun t₁ = t₂ := by
        have h := T.edge_compat e d₁ d₂ t₁ t₂ hd1 ht1 he1 hd2 ht2 he2 hrot
        rw [hw] at h; exact h
      exact (congrArg (T.vertRot (X.tgt e)).rot.invFun hc.symm).trans ((T.vertRot (X.tgt e)).rot.left_inv t₁)
    · -- neg, pos, pos -> w' = neg, rot'(src) = inv
      rw [hs] at hrot
      have hrot' : (T.vertRot (X.src e)).rot.invFun d₁ = d₂ := hrot
      have hrev : (T.vertRot (X.src e)).rot.toFun d₂ = d₁ :=
        (congrArg (T.vertRot (X.src e)).rot.toFun hrot'.symm).trans ((T.vertRot (X.src e)).rot.right_inv d₁)
      have hc := T.edge_compat e d₂ d₁ t₂ t₁ hd2 ht2 he2 hd1 ht1 he1 hrev
      rw [hw] at hc; exact hc
    · -- neg, pos, neg -> w' = pos, rot'(src) = inv
      rw [hs] at hrot
      have hrot' : (T.vertRot (X.src e)).rot.invFun d₁ = d₂ := hrot
      have hrev : (T.vertRot (X.src e)).rot.toFun d₂ = d₁ :=
        (congrArg (T.vertRot (X.src e)).rot.toFun hrot'.symm).trans ((T.vertRot (X.src e)).rot.right_inv d₁)
      have hc := T.edge_compat e d₂ d₁ t₂ t₁ hd2 ht2 he2 hd1 ht1 he1 hrev
      rw [hw] at hc; exact hc
    · -- neg, neg, pos -> w' = pos, both inv
      rw [hs] at hrot
      have hrot' : (T.vertRot (X.src e)).rot.invFun d₁ = d₂ := hrot
      have hrev : (T.vertRot (X.src e)).rot.toFun d₂ = d₁ :=
        (congrArg (T.vertRot (X.src e)).rot.toFun hrot'.symm).trans ((T.vertRot (X.src e)).rot.right_inv d₁)
      have hc : (T.vertRot (X.tgt e)).rot.toFun t₁ = t₂ := by
        have h := T.edge_compat e d₂ d₁ t₂ t₁ hd2 ht2 he2 hd1 ht1 he1 hrev
        rw [hw] at h; exact h
      exact (congrArg (T.vertRot (X.tgt e)).rot.invFun hc.symm).trans ((T.vertRot (X.tgt e)).rot.left_inv t₁)
    · -- neg, neg, neg -> w' = neg, both inv
      rw [hs] at hrot
      have hrot' : (T.vertRot (X.src e)).rot.invFun d₁ = d₂ := hrot
      have hrev : (T.vertRot (X.src e)).rot.toFun d₂ = d₁ :=
        (congrArg (T.vertRot (X.src e)).rot.toFun hrot'.symm).trans ((T.vertRot (X.src e)).rot.right_inv d₁)
      have hc : (T.vertRot (X.tgt e)).rot.toFun t₂ = t₁ := by
        have h := T.edge_compat e d₂ d₁ t₂ t₁ hd2 ht2 he2 hd1 ht1 he1 hrev
        rw [hw] at h; exact h
      exact (congrArg (T.vertRot (X.tgt e)).rot.invFun hc.symm).trans ((T.vertRot (X.tgt e)).rot.left_inv t₂)
  refine ⟨{ vertRot := rot', edgeSign := w', cocycle := hcoc, edge_compat := hcompat },
    fun _ => rfl, fun v => ?_⟩
  dsimp only [rot']
  cases ε v <;> rfl

/-- Part 2b: A 3-thickening is orientable iff it is gauge-equivalent to one with `edgeSign ≡ .pos`. -/
private theorem orientable_iff_gauge_pos (X : CombinatorialTwoComplex) (T : ThreeThickening X) :
    IsOrientableThickening T ↔
      ∃ T' : ThreeThickening X, GaugeEquivalent T T' ∧ ∀ e, T'.edgeSign e = .pos := by
  constructor
  · rintro ⟨ε, hε⟩
    obtain ⟨T', hw', hrot'⟩ := gauge_transform X T ε
    refine ⟨T', ⟨ε, hw', hrot'⟩, fun e => ?_⟩
    rw [hw' e, hε e, ← sign_mul_assoc, sign_mul_self]
    exact sign_mul_self (ε (X.tgt e))
  · rintro ⟨T', ⟨ε, hw', _⟩, hpos⟩
    refine ⟨ε, fun e => ?_⟩
    have h := hw' e
    rw [hpos e] at h
    have h1 := congrArg (fun s => ((ε (X.src e)).mul s).mul (ε (X.tgt e))) h.symm
    rw [sign_mul_pos_r] at h1
    rw [← h1]
    rw [← sign_mul_assoc (ε (X.src e)) ((ε (X.src e)).mul (T.edgeSign e)),
      ← sign_mul_assoc (ε (X.src e)) (ε (X.src e)) (T.edgeSign e),
      sign_mul_self]
    change T.edgeSign e = ((T.edgeSign e).mul (ε (X.tgt e))).mul (ε (X.tgt e))
    rw [sign_mul_assoc, sign_mul_self, sign_mul_pos_r]

/-! ### Section 3: Euler's Bound, Non-Planarity of `K_5`, and `coneK5` (Part 3) -/

/-- A simple connected graph with `0 < numEdges` has `numActiveComps = 1` and `numActiveVerts ≤ numVerts`. -/
private theorem connected_nonempty_active_comps (G : FinGraph)
    (hconn : G.IsConnected) (he : 0 < G.numEdges) :
    G.numActiveVerts ≤ G.numVerts ∧ G.numActiveComps = 1 := by
  have hleV : G.numActiveVerts ≤ G.numVerts := by
    unfold FinGraph.numActiveVerts
    have h := List.length_filter_le G.isActive (List.finRange G.numVerts)
    rw [List.length_finRange] at h
    exact h
  have hzero_lt : 0 < G.numVerts := hconn.1
  have hreach_all : ∀ u v : Fin G.numVerts, G.reachable u v = true := hconn.2
  have hzero_min : ∀ u : Fin G.numVerts,
      G.isActiveCompMin u = true ↔ (G.isActive u = true ∧ u.val = 0) := by
    intro u
    unfold FinGraph.isActiveCompMin
    rw [Bool.and_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨hact, hall⟩
      refine ⟨hact, ?_⟩
      have h0 := hall ⟨0, hzero_lt⟩ (List.mem_finRange _)
      rw [hreach_all u ⟨0, hzero_lt⟩] at h0
      have hle : u.val ≤ 0 := of_decide_eq_true h0
      omega
    · rintro ⟨hact, h0⟩
      refine ⟨hact, fun v _ => ?_⟩
      rw [hreach_all u v]
      exact decide_eq_true (by omega)
  -- Vertex `0` must be active because `G` is connected and has at least one edge.
  have hreach_active : ∀ (k : Nat) (u v : Fin G.numVerts),
      G.reachIn k u v = true → u ≠ v → G.isActive u = true := by
    intro k
    induction k with
    | zero =>
      intro u v hr hne
      exact False.elim (hne (of_decide_eq_true hr))
    | succ k ih =>
      intro u v hr hne
      obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hr
      rw [Bool.and_eq_true] at hw
      match (inferInstance : Decidable (u = w)) with
      | isTrue huw =>
        subst huw
        have hstep := hw.2
        unfold FinGraph.adjStep at hstep
        rw [Bool.or_eq_true] at hstep
        cases hstep with
        | inl heq => exact False.elim (hne (of_decide_eq_true heq))
        | inr hany =>
          obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hany
          have hsrc : G.src d = u := (of_decide_eq_true hd).1
          unfold FinGraph.isActive
          exact List.any_eq_true.mpr ⟨d, List.mem_finRange d, decide_eq_true hsrc⟩
      | isFalse huw =>
        exact ih u w hw.1 huw
  have h0_act : G.isActive ⟨0, hzero_lt⟩ = true := by
    let d0 : Fin (2 * G.numEdges) := ⟨0, by omega⟩
    let u0 := G.src d0
    match (inferInstance : Decidable ((⟨0, hzero_lt⟩ : Fin G.numVerts) = u0)) with
    | isTrue heq =>
      rw [heq]
      unfold FinGraph.isActive
      exact List.any_eq_true.mpr ⟨d0, List.mem_finRange d0, decide_eq_true rfl⟩
    | isFalse hne =>
      exact hreach_active G.numVerts ⟨0, hzero_lt⟩ u0 (hreach_all _ _) hne
  have hfilt : (List.finRange G.numVerts).filter G.isActiveCompMin = [⟨0, hzero_lt⟩] := by
    have hpred : ∀ u : Fin G.numVerts, G.isActiveCompMin u = decide (u = ⟨0, hzero_lt⟩) := by
      intro u
      match h : G.isActiveCompMin u with
      | true =>
        have hval := ((hzero_min u).mp h).2
        exact (decide_eq_true (Fin.ext hval)).symm
      | false =>
        match (inferInstance : Decidable (u = ⟨0, hzero_lt⟩)) with
        | isTrue heq =>
          subst heq
          have ht : G.isActiveCompMin ⟨0, hzero_lt⟩ = true := (hzero_min _).mpr ⟨h0_act, rfl⟩
          rw [ht] at h; cases h
        | isFalse hne =>
          exact (decide_eq_false hne).symm
    have hfun : G.isActiveCompMin = fun u => decide (u = ⟨0, hzero_lt⟩) := funext hpred
    rw [hfun]
    -- Show filter of `finRange n` by `decide (u = 0)` is `[0]`.
    have hlen1 : ((List.finRange G.numVerts).filter fun u => decide (u = ⟨0, hzero_lt⟩)).length = 1 := by
      have hnd := nodup_filter (fun u => decide (u = ⟨0, hzero_lt⟩)) _ (List.nodup_finRange G.numVerts)
      have hmem : (⟨0, hzero_lt⟩ : Fin G.numVerts) ∈
          (List.finRange G.numVerts).filter (fun u => decide (u = ⟨0, hzero_lt⟩)) :=
        List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true rfl⟩
      have hsub : ∀ x, x ∈ (List.finRange G.numVerts).filter (fun u => decide (u = ⟨0, hzero_lt⟩)) →
          x ∈ [⟨0, hzero_lt⟩] := by
        intro x hx
        have heq : x = ⟨0, hzero_lt⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
        rw [heq]; exact List.Mem.head _
      have hle := nodup_length_le_of_subset _ [⟨0, hzero_lt⟩] hnd hsub
      have hge := List.length_pos_of_mem hmem
      dsimp only [List.length_cons, List.length_nil] at hle
      omega
    cases hfl : (List.finRange G.numVerts).filter (fun u => decide (u = ⟨0, hzero_lt⟩)) with
    | nil => rw [hfl] at hlen1; cases hlen1
    | cons a t =>
      rw [hfl] at hlen1
      cases t with
      | nil =>
        have ha : a ∈ (List.finRange G.numVerts).filter (fun u => decide (u = ⟨0, hzero_lt⟩)) := by
          rw [hfl]; exact List.Mem.head _
        have ha0 : a = ⟨0, hzero_lt⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
        rw [ha0]
      | cons _ _ =>
        dsimp only [List.length_cons] at hlen1
        omega
  refine ⟨hleV, ?_⟩
  unfold FinGraph.numActiveComps
  rw [hfilt]
  rfl

/-- Part 3a: Euler's bound `E + 6 ≤ 3 * V` for any connected simple graph with `0 < E`
    and minimum degree ≥ 2 admitting a planar rotation system. -/
private theorem planar_simple_euler_bound (G : FinGraph) (ρ : PlanarRotationSystem G)
    (hsimp : G.IsSimple) (hconn : G.IsConnected) (he : 0 < G.numEdges)
    (hdeg2 : ∀ d : Fin (2 * G.numEdges), ρ.rot.toFun d ≠ d) :
    G.numEdges + 6 ≤ 3 * G.numVerts := by
  have hno1 : ∀ d : Fin (2 * G.numEdges), ρ.facePerm.toFun d ≠ d := by
    intro d hfix
    have hsrc : G.src (ρ.rot.toFun (G.alpha.toFun d)) = G.src d := congrArg G.src hfix
    rw [ρ.preserves_src] at hsrc
    exact hsimp.1 d hsrc.symm
  have hno2 : ∀ d : Fin (2 * G.numEdges), ρ.facePerm.toFun (ρ.facePerm.toFun d) ≠ d := by
    intro d hfix
    let d₁ := G.alpha.toFun d
    let d₂ := ρ.rot.toFun d₁
    let d₃ := G.alpha.toFun d₂
    have hrot3 : ρ.rot.toFun d₃ = d := hfix
    have hsrc_eq : G.src d₂ = G.src d₁ := ρ.preserves_src d₁
    have htgt_eq : G.tgt d₂ = G.tgt d₁ := by
      unfold FinGraph.tgt
      have h1 : G.src d₃ = G.src d := by
        have := ρ.preserves_src d₃
        rw [hrot3] at this
        exact this.symm
      show G.src d₃ = G.src (G.alpha.toFun d₁)
      rw [G.alpha_invol d]
      exact h1
    have hd21 : d₂ = d₁ := hsimp.2 d₂ d₁ hsrc_eq htgt_eq
    exact hdeg2 d₁ hd21
  have h3f : 3 * ρ.numFaces ≤ 2 * G.numEdges :=
    three_mul_cycleCount_le ρ.facePerm hno1 hno2
  obtain ⟨hleV, hcomp1⟩ := connected_nonempty_active_comps G hconn he
  have heuler := ρ.euler_planar
  rw [hcomp1] at heuler
  omega

/-- Helper: if every vertex star has at least two distinct darts, any rotation system has no fixed darts. -/
private theorem no_fixed_dart_of_deg2 (G : FinGraph) (ρ : RotationSystem G)
    (hdeg : ∀ d : Fin (2 * G.numEdges), ∃ d' : Fin (2 * G.numEdges), d' ≠ d ∧ G.src d' = G.src d) :
    ∀ d : Fin (2 * G.numEdges), ρ.rot.toFun d ≠ d := by
  intro d hfix
  obtain ⟨d', hne, hsrc⟩ := hdeg d
  obtain ⟨k, hk⟩ := ρ.star_transitive d d' hsrc.symm
  have hconst : ∀ m : Nat, iterateN ρ.rot.toFun m d = d := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => show ρ.rot.toFun (iterateN ρ.rot.toFun m d) = d; rw [ihm, hfix]
  rw [hconst k] at hk
  exact hne hk.symm

/-- Part 3b: `K_5` admits no planar rotation system. -/
private theorem k5_not_planar : ¬ Nonempty (PlanarRotationSystem graphK5) := by
  rintro ⟨ρ⟩
  have hsimp : graphK5.IsSimple := by
    refine ⟨by decide, by decide⟩
  have hconn : graphK5.IsConnected := ⟨by decide, by decide⟩
  have hdeg : ∀ d : Fin (2 * graphK5.numEdges), ∃ d' : Fin (2 * graphK5.numEdges),
      d' ≠ d ∧ graphK5.src d' = graphK5.src d := by decide
  have hbound := planar_simple_euler_bound graphK5 ρ hsimp hconn (by decide)
    (no_fixed_dart_of_deg2 graphK5 ρ.toRotationSystem hdeg)
  change 10 + 6 ≤ 3 * 5 at hbound
  omega

/-- Part 3c: `coneK5` admits no 3-thickening (its apex link is `K_5`). -/
private theorem coneK5_not_thickenable : ¬ Nonempty (ThreeThickening coneK5) := by
  rintro ⟨T⟩
  let G := vertexLink coneK5 ⟨5, by decide⟩
  let ρ := T.vertRot ⟨5, by decide⟩
  have hV : G.numVerts = 5 := by decide
  have hE : G.numEdges = 10 := by decide
  have hsimp : G.IsSimple := ⟨by decide, by decide⟩
  have hconn : G.IsConnected := ⟨by decide, by decide⟩
  have hdeg : ∀ d : Fin (2 * G.numEdges), ∃ d' : Fin (2 * G.numEdges),
      d' ≠ d ∧ G.src d' = G.src d := by decide
  have hbound := planar_simple_euler_bound G ρ hsimp hconn (by omega)
    (no_fixed_dart_of_deg2 G ρ.toRotationSystem hdeg)
  omega

/-! ### Section 4: Whitney Uniqueness of `K_4` and the Three `K_4`-Link 2-Complexes (Part 4) -/

/-- Construct a 12-dart rotation function from four 3-element stars and 4 orientation bits. -/
private def rotFromStars (s0 s1 s2 s3 : Fin 12 × Fin 12 × Fin 12)
    (b0 b1 b2 b3 : Bool) (d : Fin 12) : Fin 12 :=
  let stepStar (s : Fin 12 × Fin 12 × Fin 12) (b : Bool) : Option (Fin 12) :=
    let (a, x, c) := s
    if d = a then some (if b then c else x)
    else if d = x then some (if b then a else c)
    else if d = c then some (if b then x else a)
    else none
  match stepStar s0 b0 with
  | some y => y
  | none =>
    match stepStar s1 b1 with
    | some y => y
    | none =>
      match stepStar s2 b2 with
      | some y => y
      | none =>
        match stepStar s3 b3 with
        | some y => y
        | none => d

/-- Any permutation acting transitively on a 3-element set `{a, b, c}` is one of the two 3-cycles. -/
private theorem three_cycle_dichotomy {n : Nat} (π : FinPerm n) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hclosed : ∀ x, (x = a ∨ x = b ∨ x = c) → (π.toFun x = a ∨ π.toFun x = b ∨ π.toFun x = c))
    (htrans : ∀ x y, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      ∃ k : Nat, iterateN π.toFun k x = y) :
    (π.toFun a = b ∧ π.toFun b = c ∧ π.toFun c = a) ∨
    (π.toFun a = c ∧ π.toFun c = b ∧ π.toFun b = a) := by
  have hno_fix : ∀ x, (x = a ∨ x = b ∨ x = c) → π.toFun x ≠ x := by
    intro x hx hfix
    have hconst : ∀ m, iterateN π.toFun m x = x := by
      intro m; induction m with | zero => rfl | succ m ih => show π.toFun _ = x; rw [ih, hfix]
    have hother : ∃ y, (y = a ∨ y = b ∨ y = c) ∧ y ≠ x := by
      rcases hx with rfl | rfl | rfl
      · exact ⟨b, Or.inr (Or.inl rfl), hab.symm⟩
      · exact ⟨a, Or.inl rfl, hab⟩
      · exact ⟨a, Or.inl rfl, hac⟩
    obtain ⟨y, hy, hne⟩ := hother
    obtain ⟨k, hk⟩ := htrans x y hx hy
    rw [hconst k] at hk
    exact hne hk.symm
  have hinj : ∀ x y, π.toFun x = π.toFun y → x = y := fun x y h => by
    have := congrArg π.invFun h; rw [π.left_inv, π.left_inv] at this; exact this
  rcases hclosed a (Or.inl rfl) with haa | hab' | hac'
  · exact False.elim (hno_fix a (Or.inl rfl) haa)
  · left
    rcases hclosed b (Or.inr (Or.inl rfl)) with hba | hbb | hbc'
    · -- 2-cycle {a, b} cannot reach c
      have h2 : ∀ m, iterateN π.toFun m a = a ∨ iterateN π.toFun m a = b := by
        intro m
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rcases ih with hm | hm
          · right; show π.toFun _ = b; rw [hm, hab']
          · left; show π.toFun _ = a; rw [hm, hba]
      obtain ⟨k, hk⟩ := htrans a c (Or.inl rfl) (Or.inr (Or.inr rfl))
      rcases h2 k with hk1 | hk2
      · exact False.elim (hac (hk1.symm.trans hk))
      · exact False.elim (hbc (hk2.symm.trans hk))
    · exact False.elim (hno_fix b (Or.inr (Or.inl rfl)) hbb)
    · rcases hclosed c (Or.inr (Or.inr rfl)) with hca | hcb | hcc
      · exact ⟨hab', hbc', hca⟩
      · exact False.elim (hac (hinj a c (hab'.trans hcb.symm)))
      · exact False.elim (hno_fix c (Or.inr (Or.inr rfl)) hcc)
  · right
    rcases hclosed c (Or.inr (Or.inr rfl)) with hca | hcb | hcc
    · -- 2-cycle {a, c} cannot reach b
      have h2 : ∀ m, iterateN π.toFun m a = a ∨ iterateN π.toFun m a = c := by
        intro m
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rcases ih with hm | hm
          · right; show π.toFun _ = c; rw [hm, hac']
          · left; show π.toFun _ = a; rw [hm, hca]
      obtain ⟨k, hk⟩ := htrans a b (Or.inl rfl) (Or.inr (Or.inl rfl))
      rcases h2 k with hk1 | hk2
      · exact False.elim (hab (hk1.symm.trans hk))
      · exact False.elim (hbc (hk.symm.trans hk2))
    · rcases hclosed b (Or.inr (Or.inl rfl)) with hba | hbb | hbc'
      · exact ⟨hac', hcb, hba⟩
      · exact False.elim (hno_fix b (Or.inr (Or.inl rfl)) hbb)
      · exact False.elim (hab (hinj a b (hac'.trans hbc'.symm)))
    · exact False.elim (hno_fix c (Or.inr (Or.inr rfl)) hcc)

/-- Classification of any rotation system on a 4-vertex, 6-edge, 3-regular `FinGraph`
    into 16 explicit bit-tuples `(b0, b1, b2, b3)`. -/
private theorem rot_eq_rotFromStars (G : FinGraph) (hE : G.numEdges = 6) (hV : G.numVerts = 4)
    (s0 s1 s2 s3 : Fin 12 × Fin 12 × Fin 12)
    (hstar0 : ∀ d : Fin (2 * G.numEdges),
      (G.src d).val = 0 ↔ (d.val = s0.1.val ∨ d.val = s0.2.1.val ∨ d.val = s0.2.2.val))
    (hstar1 : ∀ d : Fin (2 * G.numEdges),
      (G.src d).val = 1 ↔ (d.val = s1.1.val ∨ d.val = s1.2.1.val ∨ d.val = s1.2.2.val))
    (hstar2 : ∀ d : Fin (2 * G.numEdges),
      (G.src d).val = 2 ↔ (d.val = s2.1.val ∨ d.val = s2.2.1.val ∨ d.val = s2.2.2.val))
    (hstar3 : ∀ d : Fin (2 * G.numEdges),
      (G.src d).val = 3 ↔ (d.val = s3.1.val ∨ d.val = s3.2.1.val ∨ d.val = s3.2.2.val))
    (hdist :
      s0.1 ≠ s0.2.1 ∧ s0.1 ≠ s0.2.2 ∧ s0.2.1 ≠ s0.2.2 ∧
      s1.1 ≠ s1.2.1 ∧ s1.1 ≠ s1.2.2 ∧ s1.2.1 ≠ s1.2.2 ∧
      s2.1 ≠ s2.2.1 ∧ s2.1 ≠ s2.2.2 ∧ s2.2.1 ≠ s2.2.2 ∧
      s3.1 ≠ s3.2.1 ∧ s3.1 ≠ s3.2.2 ∧ s3.2.1 ≠ s3.2.2)
    (hdisj : ∀ d : Fin 12,
      (d = s0.1 ∨ d = s0.2.1 ∨ d = s0.2.2) →
      (d ≠ s1.1 ∧ d ≠ s1.2.1 ∧ d ≠ s1.2.2 ∧
       d ≠ s2.1 ∧ d ≠ s2.2.1 ∧ d ≠ s2.2.2 ∧
       d ≠ s3.1 ∧ d ≠ s3.2.1 ∧ d ≠ s3.2.2))
    (hdisj1 : ∀ d : Fin 12,
      (d = s1.1 ∨ d = s1.2.1 ∨ d = s1.2.2) →
      (d ≠ s2.1 ∧ d ≠ s2.2.1 ∧ d ≠ s2.2.2 ∧
       d ≠ s3.1 ∧ d ≠ s3.2.1 ∧ d ≠ s3.2.2))
    (hdisj2 : ∀ d : Fin 12,
      (d = s2.1 ∨ d = s2.2.1 ∨ d = s2.2.2) →
      (d ≠ s3.1 ∧ d ≠ s3.2.1 ∧ d ≠ s3.2.2))
    (ρ : RotationSystem G) :
    ∃ b0 b1 b2 b3 : Bool,
      ∀ d : Fin (2 * G.numEdges),
        (ρ.rot.toFun d).val = (rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 ⟨d.val, by omega⟩).val := by
  have h12 : 2 * G.numEdges = 12 := by omega
  let castTo12 : Fin (2 * G.numEdges) → Fin 12 := fun d => ⟨d.val, by omega⟩
  let castFrom12 : Fin 12 → Fin (2 * G.numEdges) := fun d => ⟨d.val, by omega⟩
  let π : FinPerm 12 :=
    { toFun := fun d => castTo12 (ρ.rot.toFun (castFrom12 d))
      invFun := fun d => castTo12 (ρ.rot.invFun (castFrom12 d))
      left_inv := fun d => by
        apply Fin.ext; dsimp only [castTo12, castFrom12]
        exact congrArg Fin.val (ρ.rot.left_inv (castFrom12 d))
      right_inv := fun d => by
        apply Fin.ext; dsimp only [castTo12, castFrom12]
        exact congrArg Fin.val (ρ.rot.right_inv (castFrom12 d)) }
  have hiter_π : ∀ k (x : Fin 12),
      iterateN π.toFun k x = castTo12 (iterateN ρ.rot.toFun k (castFrom12 x)) := by
    intro k
    induction k with
    | zero => intro x; exact Fin.ext rfl
    | succ k ih =>
      intro x
      show castTo12 (ρ.rot.toFun (castFrom12 (iterateN π.toFun k x))) = _
      rw [ih x]
      rfl
  have star_bits : ∀ (k : Nat) (s : Fin 12 × Fin 12 × Fin 12),
      (∀ d : Fin (2 * G.numEdges),
        (G.src d).val = k ↔ (d.val = s.1.val ∨ d.val = s.2.1.val ∨ d.val = s.2.2.val)) →
      s.1 ≠ s.2.1 → s.1 ≠ s.2.2 → s.2.1 ≠ s.2.2 →
      ∃ b : Bool,
        π.toFun s.1 = (if b then s.2.2 else s.2.1) ∧
        π.toFun s.2.1 = (if b then s.1 else s.2.2) ∧
        π.toFun s.2.2 = (if b then s.2.1 else s.1) := by
    intro k s hstar h12' h13' h23'
    have hcl : ∀ x : Fin 12, (x = s.1 ∨ x = s.2.1 ∨ x = s.2.2) →
        (π.toFun x = s.1 ∨ π.toFun x = s.2.1 ∨ π.toFun x = s.2.2) := by
      intro x hx
      have hsrc : (G.src (castFrom12 x)).val = k := (hstar _).mpr (by
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
      have hsrc' : (G.src (ρ.rot.toFun (castFrom12 x))).val = k := by
        rw [ρ.preserves_src]; exact hsrc
      rcases (hstar _).mp hsrc' with h1 | h2 | h3
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr (Fin.ext h3))
    have htr : ∀ x y : Fin 12, (x = s.1 ∨ x = s.2.1 ∨ x = s.2.2) →
        (y = s.1 ∨ y = s.2.1 ∨ y = s.2.2) → ∃ m : Nat, iterateN π.toFun m x = y := by
      intro x y hx hy
      have hsx : (G.src (castFrom12 x)).val = k := (hstar _).mpr (by
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
      have hsy : (G.src (castFrom12 y)).val = k := (hstar _).mpr (by
        rcases hy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
      obtain ⟨m, hm⟩ := ρ.star_transitive (castFrom12 x) (castFrom12 y) (Fin.ext (hsx.trans hsy.symm))
      refine ⟨m, ?_⟩
      rw [hiter_π m x, hm]
    rcases three_cycle_dichotomy π s.1 s.2.1 s.2.2 h12' h13' h23' hcl htr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨false, h1, h2, h3⟩
    · exact ⟨true, h1, h3, h2⟩
  obtain ⟨b0, hb0_1, hb0_2, hb0_3⟩ := star_bits 0 s0 hstar0 hdist.1 hdist.2.1 hdist.2.2.1
  obtain ⟨b1, hb1_1, hb1_2, hb1_3⟩ := star_bits 1 s1 hstar1 hdist.2.2.2.1 hdist.2.2.2.2.1 hdist.2.2.2.2.2.1
  obtain ⟨b2, hb2_1, hb2_2, hb2_3⟩ := star_bits 2 s2 hstar2 hdist.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.1
  obtain ⟨b3, hb3_1, hb3_2, hb3_3⟩ := star_bits 3 s3 hstar3 hdist.2.2.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨b0, b1, b2, b3, fun d => ?_⟩
  have hlt : (G.src d).val < 4 := by have := (G.src d).isLt; omega
  have hsrc_cases : (G.src d).val = 0 ∨ (G.src d).val = 1 ∨ (G.src d).val = 2 ∨ (G.src d).val = 3 := by omega
  let x : Fin 12 := castTo12 d
  change (π.toFun x).val = (rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 x).val
  rcases hsrc_cases with h0 | h1 | h2 | h3
  · rcases (hstar0 d).mp h0 with hx | hx | hx
    · have hxeq : x = s0.1 := Fin.ext hx
      rw [hxeq, hb0_1]; unfold rotFromStars; simp
    · have hxeq : x = s0.2.1 := Fin.ext hx
      rw [hxeq, hb0_2]; unfold rotFromStars; simp [hdist.1.symm]
    · have hxeq : x = s0.2.2 := Fin.ext hx
      rw [hxeq, hb0_3]; unfold rotFromStars; simp [hdist.2.1.symm, hdist.2.2.1.symm]
  · rcases (hstar1 d).mp h1 with hx | hx | hx
    · have hxeq : x = s1.1 := Fin.ext hx
      have hne0 := hdisj s0.1 (Or.inl rfl)
      have hne1 := hdisj s0.2.1 (Or.inr (Or.inl rfl))
      have hne2 := hdisj s0.2.2 (Or.inr (Or.inr rfl))
      rw [hxeq, hb1_1]; unfold rotFromStars
      simp [hne0.1.symm, hne1.1.symm, hne2.1.symm]
    · have hxeq : x = s1.2.1 := Fin.ext hx
      have hne0 := hdisj s0.1 (Or.inl rfl)
      have hne1 := hdisj s0.2.1 (Or.inr (Or.inl rfl))
      have hne2 := hdisj s0.2.2 (Or.inr (Or.inr rfl))
      rw [hxeq, hb1_2]; unfold rotFromStars
      simp [hne0.2.1.symm, hne1.2.1.symm, hne2.2.1.symm, hdist.2.2.2.1.symm]
    · have hxeq : x = s1.2.2 := Fin.ext hx
      have hne0 := hdisj s0.1 (Or.inl rfl)
      have hne1 := hdisj s0.2.1 (Or.inr (Or.inl rfl))
      have hne2 := hdisj s0.2.2 (Or.inr (Or.inr rfl))
      rw [hxeq, hb1_3]; unfold rotFromStars
      simp [hne0.2.2.1.symm, hne1.2.2.1.symm, hne2.2.2.1.symm, hdist.2.2.2.2.1.symm, hdist.2.2.2.2.2.1.symm]
  · rcases (hstar2 d).mp h2 with hx | hx | hx
    · have hxeq : x = s2.1 := Fin.ext hx
      have hne0 := hdisj s0.1 (Or.inl rfl)
      have hne1 := hdisj s0.2.1 (Or.inr (Or.inl rfl))
      have hne2 := hdisj s0.2.2 (Or.inr (Or.inr rfl))
      have h10 := hdisj1 s1.1 (Or.inl rfl)
      have h11 := hdisj1 s1.2.1 (Or.inr (Or.inl rfl))
      have h12 := hdisj1 s1.2.2 (Or.inr (Or.inr rfl))
      rw [hxeq, hb2_1]; unfold rotFromStars
      simp [hne0.2.2.2.1.symm, hne1.2.2.2.1.symm, hne2.2.2.2.1.symm,
            h10.1.symm, h11.1.symm, h12.1.symm]
    · have hxeq : x = s2.2.1 := Fin.ext hx
      have hne0 := hdisj s0.1 (Or.inl rfl)
      have hne1 := hdisj s0.2.1 (Or.inr (Or.inl rfl))
      have hne2 := hdisj s0.2.2 (Or.inr (Or.inr rfl))
      have h10 := hdisj1 s1.1 (Or.inl rfl)
      have h11 := hdisj1 s1.2.1 (Or.inr (Or.inl rfl))
      have h12 := hdisj1 s1.2.2 (Or.inr (Or.inr rfl))
      rw [hxeq, hb2_2]; unfold rotFromStars
      simp [hne0.2.2.2.2.1.symm, hne1.2.2.2.2.1.symm, hne2.2.2.2.2.1.symm,
            h10.2.1.symm, h11.2.1.symm, h12.2.1.symm, hdist.2.2.2.2.2.2.1.symm]
    · have hxeq : x = s2.2.2 := Fin.ext hx
      have hne0 := hdisj s0.1 (Or.inl rfl)
      have hne1 := hdisj s0.2.1 (Or.inr (Or.inl rfl))
      have hne2 := hdisj s0.2.2 (Or.inr (Or.inr rfl))
      have h10 := hdisj1 s1.1 (Or.inl rfl)
      have h11 := hdisj1 s1.2.1 (Or.inr (Or.inl rfl))
      have h12 := hdisj1 s1.2.2 (Or.inr (Or.inr rfl))
      rw [hxeq, hb2_3]; unfold rotFromStars
      simp [hne0.2.2.2.2.2.1.symm, hne1.2.2.2.2.2.1.symm, hne2.2.2.2.2.2.1.symm,
            h10.2.2.1.symm, h11.2.2.1.symm, h12.2.2.1.symm,
            hdist.2.2.2.2.2.2.2.1.symm, hdist.2.2.2.2.2.2.2.2.1.symm]
  · rcases (hstar3 d).mp h3 with hx | hx | hx
    · have hxeq : x = s3.1 := Fin.ext hx
      have hne0 := hdisj s0.1 (Or.inl rfl)
      have hne1 := hdisj s0.2.1 (Or.inr (Or.inl rfl))
      have hne2 := hdisj s0.2.2 (Or.inr (Or.inr rfl))
      have h10 := hdisj1 s1.1 (Or.inl rfl)
      have h11 := hdisj1 s1.2.1 (Or.inr (Or.inl rfl))
      have h12 := hdisj1 s1.2.2 (Or.inr (Or.inr rfl))
      have h20 := hdisj2 s2.1 (Or.inl rfl)
      have h21 := hdisj2 s2.2.1 (Or.inr (Or.inl rfl))
      have h22 := hdisj2 s2.2.2 (Or.inr (Or.inr rfl))
      rw [hxeq, hb3_1]; unfold rotFromStars
      simp [hne0.2.2.2.2.2.2.1.symm, hne1.2.2.2.2.2.2.1.symm, hne2.2.2.2.2.2.2.1.symm,
            h10.2.2.2.1.symm, h11.2.2.2.1.symm, h12.2.2.2.1.symm,
            h20.1.symm, h21.1.symm, h22.1.symm]
    · have hxeq : x = s3.2.1 := Fin.ext hx
      have hne0 := hdisj s0.1 (Or.inl rfl)
      have hne1 := hdisj s0.2.1 (Or.inr (Or.inl rfl))
      have hne2 := hdisj s0.2.2 (Or.inr (Or.inr rfl))
      have h10 := hdisj1 s1.1 (Or.inl rfl)
      have h11 := hdisj1 s1.2.1 (Or.inr (Or.inl rfl))
      have h12 := hdisj1 s1.2.2 (Or.inr (Or.inr rfl))
      have h20 := hdisj2 s2.1 (Or.inl rfl)
      have h21 := hdisj2 s2.2.1 (Or.inr (Or.inl rfl))
      have h22 := hdisj2 s2.2.2 (Or.inr (Or.inr rfl))
      rw [hxeq, hb3_2]; unfold rotFromStars
      simp [hne0.2.2.2.2.2.2.2.1.symm, hne1.2.2.2.2.2.2.2.1.symm, hne2.2.2.2.2.2.2.2.1.symm,
            h10.2.2.2.2.1.symm, h11.2.2.2.2.1.symm, h12.2.2.2.2.1.symm,
            h20.2.1.symm, h21.2.1.symm, h22.2.1.symm, hdist.2.2.2.2.2.2.2.2.2.1.symm]
    · have hxeq : x = s3.2.2 := Fin.ext hx
      have hne0 := hdisj s0.1 (Or.inl rfl)
      have hne1 := hdisj s0.2.1 (Or.inr (Or.inl rfl))
      have hne2 := hdisj s0.2.2 (Or.inr (Or.inr rfl))
      have h10 := hdisj1 s1.1 (Or.inl rfl)
      have h11 := hdisj1 s1.2.1 (Or.inr (Or.inl rfl))
      have h12 := hdisj1 s1.2.2 (Or.inr (Or.inr rfl))
      have h20 := hdisj2 s2.1 (Or.inl rfl)
      have h21 := hdisj2 s2.2.1 (Or.inr (Or.inl rfl))
      have h22 := hdisj2 s2.2.2 (Or.inr (Or.inr rfl))
      rw [hxeq, hb3_3]; unfold rotFromStars
      simp [hne0.2.2.2.2.2.2.2.2.symm, hne1.2.2.2.2.2.2.2.2.symm, hne2.2.2.2.2.2.2.2.2.symm,
            h10.2.2.2.2.2.symm, h11.2.2.2.2.2.symm, h12.2.2.2.2.2.symm,
            h20.2.2.symm, h21.2.2.symm, h22.2.2.symm,
            hdist.2.2.2.2.2.2.2.2.2.2.1.symm, hdist.2.2.2.2.2.2.2.2.2.2.2.symm]

/-- Part 4a: Whitney's uniqueness for `K_4` (exactly two planar rotation systems). -/
private theorem whitney_k4_unique :
    ∃ ρ₁ ρ₂ : PlanarRotationSystem graphK4,
      ρ₁.rot.toFun = k4RotPosFun ∧ ρ₂.rot.toFun = k4RotNegFun ∧
      ∀ ρ : PlanarRotationSystem graphK4,
        ρ.rot.toFun = k4RotPosFun ∨ ρ.rot.toFun = k4RotNegFun := by
  let ρ₁ : PlanarRotationSystem graphK4 :=
    { rot :=
        { toFun := k4RotPosFun
          invFun := k4RotNegFun
          left_inv := fun d => match d with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl
          right_inv := fun d => match d with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl }
      preserves_src := fun d => match d with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl
      star_transitive := fun d₁ d₂ hsrc => by
        have h : ∀ a b : Fin (2 * graphK4.numEdges), (graphK4.src a).val = (graphK4.src b).val →
            a.val = b.val ∨ (k4RotPosFun a).val = b.val ∨ (k4RotPosFun (k4RotPosFun a)).val = b.val := by decide
        rcases h d₁ d₂ (congrArg Fin.val hsrc) with h0 | h1 | h2
        · exact ⟨0, Fin.ext h0⟩
        · exact ⟨1, Fin.ext h1⟩
        · exact ⟨2, Fin.ext h2⟩
      euler_planar := by decide }
  let ρ₂ : PlanarRotationSystem graphK4 :=
    { rot :=
        { toFun := k4RotNegFun
          invFun := k4RotPosFun
          left_inv := fun d => match d with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl
          right_inv := fun d => match d with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl }
      preserves_src := fun d => match d with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl | ⟨10, _⟩ => rfl | ⟨11, _⟩ => rfl
      star_transitive := fun d₁ d₂ hsrc => by
        have h : ∀ a b : Fin (2 * graphK4.numEdges), (graphK4.src a).val = (graphK4.src b).val →
            a.val = b.val ∨ (k4RotNegFun a).val = b.val ∨ (k4RotNegFun (k4RotNegFun a)).val = b.val := by decide
        rcases h d₁ d₂ (congrArg Fin.val hsrc) with h0 | h1 | h2
        · exact ⟨0, Fin.ext h0⟩
        · exact ⟨1, Fin.ext h1⟩
        · exact ⟨2, Fin.ext h2⟩
      euler_planar := by decide }
  refine ⟨ρ₁, ρ₂, rfl, rfl, fun ρ => ?_⟩
  let s0 : Fin 12 × Fin 12 × Fin 12 := (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩)
  let s1 : Fin 12 × Fin 12 × Fin 12 := (⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩)
  let s2 : Fin 12 × Fin 12 × Fin 12 := (⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩)
  let s3 : Fin 12 × Fin 12 × Fin 12 := (⟨8, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩)
  obtain ⟨b0, b1, b2, b3, hrot⟩ := rot_eq_rotFromStars graphK4 rfl rfl s0 s1 s2 s3
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ρ.toRotationSystem
  have hfun : ρ.rot.toFun = rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 :=
    funext fun d => Fin.ext (hrot d)
  have heul := ρ.euler_planar
  unfold RotationSystem.numFaces RotationSystem.facePerm FinPerm.comp at heul
  dsimp only at heul
  rw [hfun] at heul
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 false false false false (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 false false false true (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 false false true false (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 false false true true (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 false true false false (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · left; rw [hfun]; funext d; revert d; decide
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 false true true false (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 false true true true (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 true false false false (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 true false false true (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · right; rw [hfun]; funext d; revert d; decide
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 true false true true (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 true true false false (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 true true false true (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 true true true false (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)
  · exact False.elim ((by decide : ¬ (graphK4.numActiveVerts + cycleCount (fun x => rotFromStars s0 s1 s2 s3 true true true true (graphK4.alpha.toFun x)) = graphK4.numEdges + 2 * graphK4.numActiveComps)) heul)

/-- Helper to build a `PlanarRotationSystem` on a 12-dart `vertexLink` from a planar bit-tuple. -/
private def mkPlanarFromBits (G : FinGraph) (hE : 2 * G.numEdges = 12)
    (s0 s1 s2 s3 : Fin 12 × Fin 12 × Fin 12) (b0 b1 b2 b3 : Bool)
    (hleft : ∀ d : Fin 12,
      rotFromStars s0 s1 s2 s3 (!b0) (!b1) (!b2) (!b3) (rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 d) = d)
    (hright : ∀ d : Fin 12,
      rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 (rotFromStars s0 s1 s2 s3 (!b0) (!b1) (!b2) (!b3) d) = d)
    (hsrc : ∀ d : Fin (2 * G.numEdges),
      G.src ⟨(rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 ⟨d.val, by omega⟩).val, by omega⟩ = G.src d)
    (htr : ∀ a b : Fin (2 * G.numEdges), G.src a = G.src b →
      a = b ∨
      (⟨(rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 ⟨a.val, by omega⟩).val, by omega⟩ : Fin (2 * G.numEdges)) = b ∨
      (⟨(rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 (rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 ⟨a.val, by omega⟩)).val, by omega⟩ : Fin (2 * G.numEdges)) = b)
    (heul : G.numActiveVerts +
      cycleCount (fun x : Fin (2 * G.numEdges) =>
        (⟨(rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 ⟨(G.alpha.toFun x).val, by omega⟩).val, by omega⟩ : Fin (2 * G.numEdges))) =
      G.numEdges + 2 * G.numActiveComps) :
    PlanarRotationSystem G where
  rot :=
    { toFun := fun d => ⟨(rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 ⟨d.val, by omega⟩).val, by omega⟩
      invFun := fun d => ⟨(rotFromStars s0 s1 s2 s3 (!b0) (!b1) (!b2) (!b3) ⟨d.val, by omega⟩).val, by omega⟩
      left_inv := fun d => by
        have h := congrArg Fin.val (hleft ⟨d.val, by omega⟩)
        exact Fin.ext h
      right_inv := fun d => by
        have h := congrArg Fin.val (hright ⟨d.val, by omega⟩)
        exact Fin.ext h }
  preserves_src := hsrc
  star_transitive := fun a b hab => by
    rcases htr a b hab with h0 | h1 | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  euler_planar := heul

/-- Part 4b: `complexObs` has a planar vertex link `K_4`, yet admits no 3-thickening. -/
private theorem complexObs_planar_but_not_thickenable :
    Nonempty (PlanarRotationSystem (vertexLink complexObs ⟨0, Nat.zero_lt_one⟩)) ∧
    ¬ Nonempty (ThreeThickening complexObs) := by
  let G := vertexLink complexObs ⟨0, Nat.zero_lt_one⟩
  let s0 : Fin 12 × Fin 12 × Fin 12 := (⟨6, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩)
  let s1 : Fin 12 × Fin 12 × Fin 12 := (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩)
  let s2 : Fin 12 × Fin 12 × Fin 12 := (⟨3, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩)
  let s3 : Fin 12 × Fin 12 × Fin 12 := (⟨1, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩)
  constructor
  · refine ⟨mkPlanarFromBits G (by decide) s0 s1 s2 s3 false false true true
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · rintro ⟨T⟩
    have hw0 : T.edgeSign ⟨0, by decide⟩ = .pos := by
      have hc := T.cocycle ⟨0, by decide⟩
      exact hc
    let ρ := T.vertRot ⟨0, Nat.zero_lt_one⟩
    obtain ⟨b0, b1, b2, b3, hrot⟩ := rot_eq_rotFromStars G (by decide) (by decide) s0 s1 s2 s3
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ρ.toRotationSystem
    have hfun : ρ.rot.toFun = fun d =>
        ⟨(rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 ⟨d.val, d.isLt⟩).val,
          by exact (rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 ⟨d.val, d.isLt⟩).isLt⟩ :=
      funext fun d => Fin.ext (hrot d)
    have heul := ρ.euler_planar
    unfold RotationSystem.numFaces RotationSystem.facePerm FinPerm.comp at heul
    dsimp only at heul
    rw [hfun] at heul
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false false false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false false false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false false false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false false false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false false true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false false true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · -- planar case (false, false, true, true): d1=6 -> d2=9, t1=0, t2=2, rot(2)=4 ≠ 0
      have hc := T.edge_compat ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨9, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by change ρ.rot.toFun ⟨6, by decide⟩ = ⟨9, by decide⟩; rw [hfun]; decide)
      rw [hw0] at hc
      change ρ.rot.toFun ⟨2, by decide⟩ = ⟨0, by decide⟩ at hc
      rw [hfun] at hc
      exact absurd (congrArg Fin.val hc) (by decide)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false true false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false true false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false true false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false true false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false true true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false true true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false true true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false true true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true false false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true false false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true false false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true false false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true false true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true false true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true false true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true false true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · -- planar case (true, true, false, false): d1=6 -> d2=11, t1=0, t2=4, rot(4)=2 ≠ 0
      have hc := T.edge_compat ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨11, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by change ρ.rot.toFun ⟨6, by decide⟩ = ⟨11, by decide⟩; rw [hfun]; decide)
      rw [hw0] at hc
      change ρ.rot.toFun ⟨4, by decide⟩ = ⟨0, by decide⟩ at hc
      rw [hfun] at hc
      exact absurd (congrArg Fin.val hc) (by decide)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true true false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true true false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true true true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true true true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true true true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true true true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)

/-- Part 4c: `complexOri` admits an orientable 3-thickening. -/
private theorem complexOri_orientably_thickenable :
    ∃ T : ThreeThickening complexOri, IsOrientableThickening T := by
  let G := vertexLink complexOri ⟨0, Nat.zero_lt_one⟩
  let s0 : Fin 12 × Fin 12 × Fin 12 := (⟨4, by decide⟩, ⟨6, by decide⟩, ⟨11, by decide⟩)
  let s1 : Fin 12 × Fin 12 × Fin 12 := (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩)
  let s2 : Fin 12 × Fin 12 × Fin 12 := (⟨5, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩)
  let s3 : Fin 12 × Fin 12 × Fin 12 := (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨10, by decide⟩)
  let ρ0 : PlanarRotationSystem G :=
    mkPlanarFromBits G (by decide) s0 s1 s2 s3 false true true false
      (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨{
    vertRot := fun v =>
      match v with
      | ⟨0, _⟩ => ρ0
    edgeSign := fun _ => .pos
    cocycle := by decide
    edge_compat := fun e d₁ d₂ t₁ t₂ hd1 ht1 he1 hd2 ht2 he2 hrot => by
      subst hrot
      have hall : ∀ (e : Fin complexOri.numEdges) (d₁ t₁ t₂ : Fin (2 * G.numEdges)),
          (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ d₁).step.face.val = (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t₁).step.face.val →
          (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ d₁).step.pos.val = (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t₁).step.pos.val →
          (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ d₁).dir = .pos →
          (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t₁).dir = .neg →
          (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t₁).step.entry.1.val = e.val →
          (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ (ρ0.rot.toFun d₁)).step.face.val = (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t₂).step.face.val →
          (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ (ρ0.rot.toFun d₁)).step.pos.val = (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t₂).step.pos.val →
          (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ (ρ0.rot.toFun d₁)).dir = .pos →
          (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t₂).dir = .neg →
          (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t₂).step.entry.1.val = e.val →
          (ρ0.rot.toFun t₂).val = t₁.val := by decide
      exact Fin.ext (hall e d₁ t₁ t₂
        (congrArg (fun x => x.step.face.val) hd1)
        (congrArg (fun x => x.step.pos.val) hd1)
        (congrArg LinkDart.dir hd1)
        (congrArg LinkDart.dir ht1)
        (congrArg Fin.val he1)
        (congrArg (fun x => x.step.face.val) hd2)
        (congrArg (fun x => x.step.pos.val) hd2)
        (congrArg LinkDart.dir hd2)
        (congrArg LinkDart.dir ht2)
        (congrArg Fin.val he2)) },
    ⟨fun _ => .pos, fun _ => rfl⟩⟩

/-- Part 4d: `complexNonOri` admits a 3-thickening, yet no orientable 3-thickening. -/
private theorem complexNonOri_only_nonorientable :
    Nonempty (ThreeThickening complexNonOri) ∧
    ∀ T : ThreeThickening complexNonOri, ¬ IsOrientableThickening T := by
  let G := vertexLink complexNonOri ⟨0, Nat.zero_lt_one⟩
  let s0 : Fin 12 × Fin 12 × Fin 12 := (⟨0, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩)
  let s1 : Fin 12 × Fin 12 × Fin 12 := (⟨2, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩)
  let s2 : Fin 12 × Fin 12 × Fin 12 := (⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩)
  let s3 : Fin 12 × Fin 12 × Fin 12 := (⟨1, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩)
  constructor
  · let ρ0 : PlanarRotationSystem G :=
      mkPlanarFromBits G (by decide) s0 s1 s2 s3 false true false false
        (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨{
      vertRot := fun v =>
        match v with
        | ⟨0, _⟩ => ρ0
      edgeSign := fun _ => .neg
      cocycle := by decide
      edge_compat := fun e d₁ d₂ t₁ t₂ hd1 ht1 he1 hd2 ht2 he2 hrot => by
        subst hrot
        have hall : ∀ (e : Fin complexNonOri.numEdges) (d₁ t₁ t₂ : Fin (2 * G.numEdges)),
            (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ d₁).step.face.val = (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t₁).step.face.val →
            (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ d₁).step.pos.val = (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t₁).step.pos.val →
            (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ d₁).dir = .pos →
            (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t₁).dir = .neg →
            (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t₁).step.entry.1.val = e.val →
            (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ (ρ0.rot.toFun d₁)).step.face.val = (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t₂).step.face.val →
            (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ (ρ0.rot.toFun d₁)).step.pos.val = (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t₂).step.pos.val →
            (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ (ρ0.rot.toFun d₁)).dir = .pos →
            (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t₂).dir = .neg →
            (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t₂).step.entry.1.val = e.val →
            (ρ0.rot.toFun t₁).val = t₂.val := by decide
        exact Fin.ext (hall e d₁ t₁ t₂
          (congrArg (fun x => x.step.face.val) hd1)
          (congrArg (fun x => x.step.pos.val) hd1)
          (congrArg LinkDart.dir hd1)
          (congrArg LinkDart.dir ht1)
          (congrArg Fin.val he1)
          (congrArg (fun x => x.step.face.val) hd2)
          (congrArg (fun x => x.step.pos.val) hd2)
          (congrArg LinkDart.dir hd2)
          (congrArg LinkDart.dir ht2)
          (congrArg Fin.val he2)) }⟩
  · intro T ⟨ε, hε⟩
    have hw0 : T.edgeSign ⟨0, by decide⟩ = .pos := by
      have h := hε ⟨0, by decide⟩
      rw [h]
      exact sign_mul_self (ε ⟨0, Nat.zero_lt_one⟩)
    let ρ := T.vertRot ⟨0, Nat.zero_lt_one⟩
    obtain ⟨b0, b1, b2, b3, hrot⟩ := rot_eq_rotFromStars G (by decide) (by decide) s0 s1 s2 s3
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) ρ.toRotationSystem
    have hfun : ρ.rot.toFun = fun d =>
        ⟨(rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 ⟨d.val, d.isLt⟩).val,
          by exact (rotFromStars s0 s1 s2 s3 b0 b1 b2 b3 ⟨d.val, d.isLt⟩).isLt⟩ :=
      funext fun d => Fin.ext (hrot d)
    have heul := ρ.euler_planar
    unfold RotationSystem.numFaces RotationSystem.facePerm FinPerm.comp at heul
    dsimp only at heul
    rw [hfun] at heul
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false false false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false false false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false false false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false false false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false false true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false false true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false false true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false false true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · -- planar case (false, true, false, false): d1=0 -> d2=5, t1=11, t2=10, rot(10)=2 ≠ 11
      have hc := T.edge_compat ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨11, by decide⟩ ⟨10, by decide⟩
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by change ρ.rot.toFun ⟨0, by decide⟩ = ⟨5, by decide⟩; rw [hfun]; decide)
      rw [hw0] at hc
      change ρ.rot.toFun ⟨10, by decide⟩ = ⟨11, by decide⟩ at hc
      rw [hfun] at hc
      exact absurd (congrArg Fin.val hc) (by decide)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false true false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false true false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false true true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false true true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 false true true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 false true true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true false false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true false false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true false false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true false false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true false true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true false true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · -- planar case (true, false, true, true): d1=0 -> d2=7, t1=11, t2=2, rot(2)=10 ≠ 11
      have hc := T.edge_compat ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨11, by decide⟩ ⟨2, by decide⟩
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by change ρ.rot.toFun ⟨0, by decide⟩ = ⟨7, by decide⟩; rw [hfun]; decide)
      rw [hw0] at hc
      change ρ.rot.toFun ⟨2, by decide⟩ = ⟨11, by decide⟩ at hc
      rw [hfun] at hc
      exact absurd (congrArg Fin.val hc) (by decide)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true true false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true true false false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true true false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true true false true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true true true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true true true false ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)
    · exact False.elim ((by decide : ¬ (G.numActiveVerts + cycleCount (fun x : Fin (2 * G.numEdges) => (⟨(rotFromStars s0 s1 s2 s3 true true true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).val, (rotFromStars s0 s1 s2 s3 true true true true ⟨(G.alpha.toFun x).val, (G.alpha.toFun x).isLt⟩).isLt⟩ : Fin (2 * G.numEdges))) = G.numEdges + 2 * G.numActiveComps)) heul)

end OMA.P_mo_488125

theorem OMA.solution : type_of% @OMA.S_mo_488125.main :=
  ⟨OMA.P_mo_488125.graphs_always_thicken,
   OMA.P_mo_488125.gauge_transform,
   OMA.P_mo_488125.orientable_iff_gauge_pos,
   OMA.P_mo_488125.planar_simple_euler_bound,
   OMA.P_mo_488125.k5_not_planar,
   OMA.P_mo_488125.coneK5_not_thickenable,
   OMA.P_mo_488125.whitney_k4_unique,
   OMA.P_mo_488125.complexObs_planar_but_not_thickenable,
   OMA.P_mo_488125.complexOri_orientably_thickenable,
   OMA.P_mo_488125.complexNonOri_only_nonorientable⟩
