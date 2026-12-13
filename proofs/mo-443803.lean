import OMAStatements.S_mo_443803

namespace OMA.S_mo_443803

-- ============================================================================
-- Section A: Basic Commutative Ring, finSum, finProd, and listSum Lemmas
-- ============================================================================

private theorem add_right_neg (R : CRing) (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem add_left_cancel (R : CRing) {a b c : R.carrier} (h : R.add a b = R.add a c) :
    b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem add_left_comm (R : CRing) (a b c : R.carrier) :
    R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

private theorem mul_left_comm (R : CRing) (a b c : R.carrier) :
    R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]

private theorem mul_zero (R : CRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  apply add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.add_zero, R.add_zero]

private theorem zero_mul (R : CRing) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero]

private theorem neg_eq_of_add_eq_zero (R : CRing) {a b : R.carrier} (h : R.add a b = R.zero) :
    b = R.neg a := by
  apply add_left_cancel R (a := a)
  rw [h, add_right_neg]

private theorem neg_zero (R : CRing) : R.neg R.zero = R.zero :=
  (neg_eq_of_add_eq_zero R (R.add_zero R.zero)).symm

private theorem neg_neg (R : CRing) (a : R.carrier) : R.neg (R.neg a) = a :=
  (neg_eq_of_add_eq_zero R (R.add_left_neg a)).symm

private theorem mul_neg (R : CRing) (a b : R.carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply neg_eq_of_add_eq_zero R
  rw [← R.left_distrib, add_right_neg, mul_zero]

private theorem neg_mul (R : CRing) (a b : R.carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

private theorem neg_one_mul_neg_one (R : CRing) : R.mul (R.neg R.one) (R.neg R.one) = R.one := by
  rw [neg_mul, mul_neg, R.one_mul, neg_neg]

private theorem neg_add (R : CRing) (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply neg_eq_of_add_eq_zero R
  rw [R.add_assoc, add_left_comm R b (R.neg a) (R.neg b), ← R.add_assoc,
      add_right_neg, R.zero_add, add_right_neg]

private theorem eq_of_one_eq_zero (R : CRing) (h : R.one = R.zero) (x y : R.carrier) : x = y := by
  have hx : x = R.zero := by rw [← R.mul_one x, h, mul_zero]
  have hy : y = R.zero := by rw [← R.mul_one y, h, mul_zero]
  rw [hx, hy]

private theorem finSum_congr (R : CRing) {n : Nat} {f g : Fin n → R.carrier}
    (h : ∀ i, f i = g i) : finSum R f = finSum R g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum_zero (R : CRing) (n : Nat) :
    finSum R (fun _ : Fin n => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, R.add_zero]

private theorem finSum_add (R : CRing) {n : Nat} (f g : Fin n → R.carrier) :
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  induction n with
  | zero => simp only [finSum, R.add_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [add_left_comm]

private theorem finSum_mul_left (R : CRing) {n : Nat} (c : R.carrier) (f : Fin n → R.carrier) :
    finSum R (fun i => R.mul c (f i)) = R.mul c (finSum R f) := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum, R.left_distrib]
    rw [ih (fun i => f i.castSucc)]

private theorem finSum_mul_right (R : CRing) {n : Nat} (f : Fin n → R.carrier) (c : R.carrier) :
    finSum R (fun i => R.mul (f i) c) = R.mul (finSum R f) c := by
  have h1 : finSum R (fun i => R.mul (f i) c) = finSum R (fun i => R.mul c (f i)) :=
    finSum_congr R (fun i => R.mul_comm _ _)
  rw [h1, finSum_mul_left, R.mul_comm]

private theorem finSum_swap (R : CRing) {m n : Nat} (f : Fin m → Fin n → R.carrier) :
    finSum R (fun i => finSum R (fun j => f i j)) =
    finSum R (fun j => finSum R (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private theorem finSum_single (R : CRing) {n : Nat} (a : Fin n) (v : R.carrier) :
    finSum R (fun i => if i = a then v else R.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSum]
    by_cases ha : a = Fin.last n
    · subst ha
      have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i h => by
        have := congrArg Fin.val h; simp [Fin.last] at this; omega
      have hz : finSum R (fun i : Fin n => if i.castSucc = Fin.last n then v else R.zero) = R.zero := by
        rw [finSum_congr R (fun i => if_neg (hne i)), finSum_zero]
      rw [hz, if_pos rfl, R.zero_add]
    · have hlt : a.val < n := by
        have := a.isLt
        have : a.val ≠ n := fun h => ha (Fin.ext h)
        omega
      let a' : Fin n := ⟨a.val, hlt⟩
      have ha' : a'.castSucc = a := Fin.ext rfl
      have h1 : finSum R (fun i : Fin n => if i.castSucc = a then v else R.zero) =
          finSum R (fun i : Fin n => if i = a' then v else R.zero) := by
        apply finSum_congr R
        intro i
        have : (i.castSucc = a) ↔ (i = a') := by
          constructor
          · intro h; apply Fin.ext; exact congrArg (@Fin.val (n + 1)) h
          · intro h; subst h; exact ha'
        by_cases hi : i = a'
        · rw [if_pos (this.mpr hi), if_pos hi]
        · rw [if_neg (fun h => hi (this.mp h)), if_neg hi]
      rw [h1, ih a', if_neg (Ne.symm ha), R.add_zero]

private theorem map_finSum {R S : CRing} (φ : CRingHom R S) {n : Nat} (f : Fin n → R.carrier) :
    φ.toFun (finSum R f) = finSum S (fun i => φ.toFun (f i)) := by
  induction n with
  | zero => exact φ.map_zero
  | succ n ih =>
    simp only [finSum, φ.map_add]
    rw [ih (fun i => f i.castSucc)]

private theorem finProd_congr (R : CRing) {n : Nat} {f g : Fin n → R.carrier}
    (h : ∀ i, f i = g i) : finProd R f = finProd R g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finProd]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finProd_one (R : CRing) (n : Nat) :
    finProd R (fun _ : Fin n => R.one) = R.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finProd, ih, R.one_mul]

private theorem finProd_mul (R : CRing) {n : Nat} (f g : Fin n → R.carrier) :
    finProd R (fun i => R.mul (f i) (g i)) = R.mul (finProd R f) (finProd R g) := by
  induction n with
  | zero => simp only [finProd, R.one_mul]
  | succ n ih =>
    simp only [finProd]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [R.mul_assoc, R.mul_assoc]
    congr 1
    rw [mul_left_comm]

private theorem finProd_zero_of_exists (R : CRing) {n : Nat} (f : Fin n → R.carrier)
    (k : Fin n) (hk : f k = R.zero) : finProd R f = R.zero := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finProd]
    by_cases h : k = Fin.last n
    · subst h; rw [hk, mul_zero]
    · have hlt : k.val < n := by
        have := k.isLt; have : k.val ≠ n := fun heq => h (Fin.ext heq); omega
      have h0 : finProd R (fun i : Fin n => f i.castSucc) = R.zero :=
        ih (fun i => f i.castSucc) ⟨k.val, hlt⟩ (by exact hk)
      rw [h0, zero_mul]

private theorem listSum_append (R : CRing) (l₁ l₂ : List R.carrier) :
    listSum R (l₁ ++ l₂) = R.add (listSum R l₁) (listSum R l₂) := by
  induction l₁ with
  | nil => simp only [List.nil_append, listSum, R.zero_add]
  | cons x xs ih => simp only [List.cons_append, listSum, ih, R.add_assoc]

private theorem listSum_map_add (R : CRing) {α : Type} (l : List α) (f g : α → R.carrier) :
    listSum R (l.map (fun x => R.add (f x) (g x))) =
    R.add (listSum R (l.map f)) (listSum R (l.map g)) := by
  induction l with
  | nil => simp only [List.map_nil, listSum, R.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, ih]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [add_left_comm]

private theorem listSum_map_mul_left (R : CRing) {α : Type} (l : List α) (c : R.carrier)
    (f : α → R.carrier) :
    listSum R (l.map (fun x => R.mul c (f x))) = R.mul c (listSum R (l.map f)) := by
  induction l with
  | nil => simp only [List.map_nil, listSum, mul_zero]
  | cons x xs ih => simp only [List.map_cons, listSum, ih, R.left_distrib]

private theorem listSum_map_mul_right (R : CRing) {α : Type} (l : List α) (f : α → R.carrier)
    (c : R.carrier) :
    listSum R (l.map (fun x => R.mul (f x) c)) = R.mul (listSum R (l.map f)) c := by
  induction l with
  | nil => simp only [List.map_nil, listSum, zero_mul]
  | cons x xs ih => simp only [List.map_cons, listSum, ih, R.right_distrib]

private theorem listSum_map_neg (R : CRing) {α : Type} (l : List α) (f : α → R.carrier) :
    listSum R (l.map (fun x => R.neg (f x))) = R.neg (listSum R (l.map f)) := by
  induction l with
  | nil => simp only [List.map_nil, listSum, neg_zero]
  | cons x xs ih => simp only [List.map_cons, listSum, ih, neg_add]

private theorem listSum_map_zero (R : CRing) {α : Type} (l : List α) (f : α → R.carrier)
    (hf : ∀ x ∈ l, f x = R.zero) : listSum R (l.map f) = R.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum]
    rw [hf x (List.Mem.head _), ih (fun y hy => hf y (List.Mem.tail _ hy)), R.add_zero]

private theorem listSum_map_congr (R : CRing) {α : Type} (l : List α) {f g : α → R.carrier}
    (h : ∀ x ∈ l, f x = g x) : listSum R (l.map f) = listSum R (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem listSum_perm (R : CRing) {l₁ l₂ : List R.carrier} (h : l₁.Perm l₂) :
    listSum R l₁ = listSum R l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [listSum, ih]
  | swap x y l => simp only [listSum]; rw [add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem listSum_flatMap (R : CRing) {α β : Type} (l : List α) (g : α → List β)
    (f : β → R.carrier) :
    listSum R ((l.flatMap g).map f) = listSum R (l.map (fun a => listSum R ((g a).map f))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, listSum_append, List.map_cons, listSum, ih]

private theorem listSum_single (R : CRing) {α : Type} (l : List α) (a : α) (f : α → R.carrier)
    (hnd : l.Nodup) (hmem : a ∈ l) (hzero : ∀ x ∈ l, x ≠ a → f x = R.zero) :
    listSum R (l.map f) = f a := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    have hnd_parts := List.nodup_cons.mp hnd
    simp only [List.map_cons, listSum]
    cases hmem with
    | head =>
      have hz : listSum R (xs.map f) = R.zero :=
        listSum_map_zero R xs f (fun y hy =>
          hzero y (List.Mem.tail _ hy) (fun heq => hnd_parts.1 (heq ▸ hy)))
      rw [hz, R.add_zero]
    | tail _ hmem_xs =>
      have hne : x ≠ a := fun heq => hnd_parts.1 (heq ▸ hmem_xs)
      rw [hzero x (List.Mem.head _) hne, R.zero_add]
      exact ih hnd_parts.2 hmem_xs (fun y hy => hzero y (List.Mem.tail _ hy))

private theorem listSum_filter_partition (R : CRing) {α : Type} (l : List α)
    (p : α → Bool) (f : α → R.carrier) :
    listSum R (l.map f) =
    R.add (listSum R ((l.filter p).map f)) (listSum R ((l.filter (fun x => !p x)).map f)) := by
  induction l with
  | nil => simp only [List.filter_nil, List.map_nil, listSum, R.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, List.filter_cons]
    cases hp : p x
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum]
      rw [ih, add_left_comm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum]
      rw [ih, R.add_assoc]

-- ============================================================================
-- Section B: Permutations, allFin, allPerms, Parity, and Sign
-- ============================================================================

private theorem Perm.ext {n : Nat} {σ τ : Perm n} (h : ∀ i, σ.toFun i = τ.toFun i) : σ = τ := by
  cases σ with | mk f g hfg hgf =>
  cases τ with | mk f' g' hf'g' hg'f' =>
  have hf : f = f' := funext h
  subst hf
  have hg : g = g' := funext (fun j => by
    have := congrArg g (hg'f' j)
    rw [hfg] at this
    exact this.symm)
  subst hg
  rfl

private def Perm.symm {n : Nat} (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

private theorem Perm.comp_symm {n : Nat} (σ : Perm n) : Perm.comp σ σ.symm = Perm.id n :=
  Perm.ext (fun i => σ.right_inv i)

private theorem Perm.symm_comp {n : Nat} (σ : Perm n) : Perm.comp σ.symm σ = Perm.id n :=
  Perm.ext (fun i => σ.left_inv i)

private theorem Perm.comp_assoc {n : Nat} (σ τ ρ : Perm n) :
    Perm.comp (Perm.comp σ τ) ρ = Perm.comp σ (Perm.comp τ ρ) :=
  Perm.ext (fun _ => rfl)

private theorem Perm.toFun_inj {n : Nat} (σ : Perm n) {i j : Fin n}
    (h : σ.toFun i = σ.toFun j) : i = j := by
  have := congrArg σ.invFun h
  rw [σ.left_inv, σ.left_inv] at this
  exact this

private theorem allFin_mem (n : Nat) (i : Fin n) : i ∈ allFin n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [allFin, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases h : i.val < n
    · left
      exact ⟨⟨i.val, h⟩, ih ⟨i.val, h⟩, Fin.ext rfl⟩
    · right
      apply Fin.ext
      simp only [Fin.last]
      omega

private theorem nodup_singleton {α : Type} (a : α) : ([a] : List α).Nodup :=
  List.pairwise_singleton _ _

private theorem nodup_map_inj {α β : Type} {l : List α} {f : α → β}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hp := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hp.2 (fun a ha b hb h => hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb) h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hyx⟩
    have := hinj y (List.Mem.tail _ hy) x (List.Mem.head _) hyx
    exact hp.1 (this ▸ hy)

private theorem allFin_nodup (n : Nat) : (allFin n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    simp only [allFin]
    rw [List.nodup_append]
    refine ⟨?_, nodup_singleton _, ?_⟩
    · exact nodup_map_inj ih (fun a _ b _ h => Fin.ext (congrArg (@Fin.val (n + 1)) h))
    · intro x hx y hy heq
      rw [List.mem_singleton] at hy
      subst hy
      rw [List.mem_map] at hx
      rcases hx with ⟨a, _, rfl⟩
      have hval := congrArg Fin.val heq
      simp only [Fin.val_castSucc, Fin.last] at hval
      omega

private theorem perm_bijection_perm {α : Type} {l₁ l₂ : List α}
    (hnd1 : l₁.Nodup) (hnd2 : l₂.Nodup) (hsub1 : ∀ x ∈ l₁, x ∈ l₂) (hsub2 : ∀ x ∈ l₂, x ∈ l₁) :
    l₁.Perm l₂ := by
  exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun x => ⟨hsub1 x, hsub2 x⟩)

private theorem insertAt_last {n : Nat} (pos : Fin (n + 1)) (σ : Perm n) :
    (insertAt pos σ).toFun (Fin.last n) = pos := by
  simp [insertAt, Fin.last]

private def removeLast {n : Nat} (π : Perm (n + 1)) : Perm n where
  toFun := fun i =>
    let v := π.toFun i.castSucc
    let p := π.toFun (Fin.last n)
    have hne : v ≠ p := fun h => by
      have := π.toFun_inj h
      have hv := congrArg Fin.val this
      simp [Fin.last] at hv
      omega
    if h : v.val < p.val then ⟨v.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩
    else ⟨v.val - 1, by
      have hvne : v.val ≠ p.val := fun heq => hne (Fin.ext heq)
      omega⟩
  invFun := fun j =>
    let p := π.toFun (Fin.last n)
    let j' : Fin (n + 1) :=
      if h : j.val < p.val then ⟨j.val, Nat.lt_trans h p.isLt⟩
      else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hj'ne : j' ≠ p := by
      intro heq
      by_cases h : j.val < p.val
      · simp only [j', h, ↓reduceDIte] at heq
        have := congrArg Fin.val heq; dsimp only at this; omega
      · simp only [j', h, ↓reduceDIte] at heq
        have := congrArg Fin.val heq; dsimp only at this; omega
    let u := π.invFun j'
    have hune : u ≠ Fin.last n := fun hu => by
      have := congrArg π.toFun hu
      rw [π.right_inv] at this
      exact hj'ne this
    ⟨u.val, by
      have := u.isLt
      have : u.val ≠ n := fun heq => hune (Fin.ext heq)
      omega⟩
  left_inv := fun i => by
    apply Fin.ext
    dsimp only
    by_cases h : (π.toFun i.castSucc).val < (π.toFun (Fin.last n)).val
    · simp only [h, ↓reduceDIte]
      have hcast : (⟨(π.toFun i.castSucc).val, Nat.lt_trans h (π.toFun (Fin.last n)).isLt⟩ : Fin (n + 1)) =
          π.toFun i.castSucc := Fin.ext rfl
      rw [hcast, π.left_inv]
      rfl
    · simp only [h, ↓reduceDIte]
      have hne : (π.toFun i.castSucc).val ≠ (π.toFun (Fin.last n)).val := fun heq => by
        have := π.toFun_inj (Fin.ext heq)
        have := congrArg Fin.val this
        simp [Fin.last] at this
        omega
      have hlt : ¬((π.toFun i.castSucc).val - 1 < (π.toFun (Fin.last n)).val) := by omega
      simp only [hlt, ↓reduceDIte]
      have hcast : (⟨(π.toFun i.castSucc).val - 1 + 1, by omega⟩ : Fin (n + 1)) =
          π.toFun i.castSucc := Fin.ext (by dsimp only; omega)
      rw [hcast, π.left_inv]
      rfl
  right_inv := fun j => by
    apply Fin.ext
    dsimp only
    by_cases h : j.val < (π.toFun (Fin.last n)).val
    · simp only [h, ↓reduceDIte]
      have hcast : (⟨(π.invFun ⟨j.val, Nat.lt_trans h (π.toFun (Fin.last n)).isLt⟩).val, by
          have hne : π.invFun ⟨j.val, Nat.lt_trans h (π.toFun (Fin.last n)).isLt⟩ ≠ Fin.last n := by
            intro hu
            have := congrArg π.toFun hu
            rw [π.right_inv] at this
            have := congrArg Fin.val this
            dsimp only at this
            omega
          have := (π.invFun ⟨j.val, Nat.lt_trans h (π.toFun (Fin.last n)).isLt⟩).isLt
          have : (π.invFun ⟨j.val, Nat.lt_trans h (π.toFun (Fin.last n)).isLt⟩).val ≠ n :=
            fun heq => hne (Fin.ext heq)
          omega⟩ : Fin n).castSucc = π.invFun ⟨j.val, Nat.lt_trans h (π.toFun (Fin.last n)).isLt⟩ :=
        Fin.ext rfl
      simp only [hcast, π.right_inv, h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hcast : (⟨(π.invFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val, by
          have hne : π.invFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ≠ Fin.last n := by
            intro hu
            have := congrArg π.toFun hu
            rw [π.right_inv] at this
            have := congrArg Fin.val this
            dsimp only at this
            omega
          have := (π.invFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).isLt
          have : (π.invFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val ≠ n :=
            fun heq => hne (Fin.ext heq)
          omega⟩ : Fin n).castSucc = π.invFun ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ :=
        Fin.ext rfl
      simp only [hcast, π.right_inv]
      have hlt : ¬(j.val + 1 < (π.toFun (Fin.last n)).val) := by omega
      simp only [hlt, ↓reduceDIte]
      omega

private theorem insertAt_removeLast {n : Nat} (π : Perm (n + 1)) :
    insertAt (π.toFun (Fin.last n)) (removeLast π) = π := by
  apply Perm.ext
  intro i
  apply Fin.ext
  by_cases hi : i.val < n
  · have hcast : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
    simp only [insertAt, hi, ↓reduceDIte]
    have hrem : (removeLast π).toFun ⟨i.val, hi⟩ =
        if h : (π.toFun i).val < (π.toFun (Fin.last n)).val then
          ⟨(π.toFun i).val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ (π.toFun (Fin.last n)).isLt)⟩
        else
          ⟨(π.toFun i).val - 1, by
            have hne : (π.toFun i).val ≠ (π.toFun (Fin.last n)).val := fun heq => by
              have := congrArg Fin.val (π.toFun_inj (Fin.ext heq))
              simp [Fin.last] at this; omega
            omega⟩ := by
      apply Fin.ext
      simp only [removeLast, hcast]
    simp only [hrem]
    by_cases hv : (π.toFun i).val < (π.toFun (Fin.last n)).val
    · simp only [hv, ↓reduceDIte]
    · simp only [hv, ↓reduceDIte]
      have hne : (π.toFun i).val ≠ (π.toFun (Fin.last n)).val := fun heq => by
        have := congrArg Fin.val (π.toFun_inj (Fin.ext heq))
        simp [Fin.last] at this; omega
      have hlt : ¬((π.toFun i).val - 1 < (π.toFun (Fin.last n)).val) := by omega
      simp only [hlt, ↓reduceDIte]
      omega
  · simp only [insertAt, hi, ↓reduceDIte]
    have hi_last : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
    rw [hi_last]

private theorem insertAt_inj {n : Nat} {pos₁ pos₂ : Fin (n + 1)} {σ₁ σ₂ : Perm n}
    (h : insertAt pos₁ σ₁ = insertAt pos₂ σ₂) : pos₁ = pos₂ ∧ σ₁ = σ₂ := by
  have hpos : pos₁ = pos₂ := by
    have := congrArg (fun π => π.toFun (Fin.last n)) h
    rw [insertAt_last, insertAt_last] at this
    exact this
  subst hpos
  refine ⟨rfl, Perm.ext (fun i => ?_)⟩
  have hi := congrArg (fun π => π.toFun i.castSucc) h
  have hlt : i.castSucc.val < n := i.isLt
  simp only [insertAt, hlt, ↓reduceDIte] at hi
  have hval := congrArg Fin.val hi
  have hi1 : (⟨i.castSucc.val, hlt⟩ : Fin n) = i := Fin.ext rfl
  simp only [hi1] at hval
  by_cases h1 : (σ₁.toFun i).val < pos₁.val <;> by_cases h2 : (σ₂.toFun i).val < pos₁.val
  · simp only [h1, h2, ↓reduceDIte] at hval; exact Fin.ext hval
  · simp only [h1, h2, ↓reduceDIte] at hval; omega
  · simp only [h1, h2, ↓reduceDIte] at hval; omega
  · simp only [h1, h2, ↓reduceDIte] at hval; exact Fin.ext (by omega)

private theorem allPerms_mem (n : Nat) (σ : Perm n) : σ ∈ allPerms n := by
  induction n with
  | zero =>
    simp only [allPerms, List.mem_singleton]
    exact Perm.ext (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [allPerms, List.mem_flatMap, List.mem_map]
    exact ⟨σ.toFun (Fin.last n), allFin_mem (n + 1) _,
      removeLast σ, ih (removeLast σ), insertAt_removeLast σ⟩

private theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have hparts := List.nodup_cons.mp hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a (List.Mem.head _),
      ih hparts.2 (fun x hx => hf x (List.Mem.tail _ hx))
        (fun x hx y hy hxy => hdisj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy),
      ?_⟩
    intro b hb1 b2 hb2 heq
    subst heq
    rw [List.mem_flatMap] at hb2
    rcases hb2 with ⟨a2, ha2, hb2⟩
    have hne : a ≠ a2 := fun h => hparts.1 (h ▸ ha2)
    exact hdisj a (List.Mem.head _) a2 (List.Mem.tail _ ha2) hne b hb1 hb2

private theorem allPerms_nodup (n : Nat) : (allPerms n).Nodup := by
  induction n with
  | zero => exact nodup_singleton _
  | succ n ih =>
    simp only [allPerms]
    apply nodup_flatMap (allFin_nodup (n + 1))
    · intro pos _
      exact nodup_map_inj ih (fun _ _ _ _ h => (insertAt_inj h).2)
    · intro p1 _ p2 _ hne π h1 h2
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨σ1, _, rfl⟩
      rcases h2 with ⟨σ2, _, heq⟩
      exact hne (insertAt_inj heq).1.symm

-- Product invariance under permutation
private theorem finProd_insertAt (R : CRing) {n : Nat} (pos : Fin (n + 1)) (σ : Perm n)
    (f : Fin (n + 1) → R.carrier) :
    finProd R (fun i => f ((insertAt pos σ).toFun i)) =
    R.mul (finProd R (fun i : Fin n => f ((insertAt pos σ).toFun i.castSucc))) (f pos) := by
  simp only [finProd, insertAt_last]

private theorem finProd_removePos (R : CRing) {n : Nat} (pos : Fin (n + 1))
    (f : Fin (n + 1) → R.carrier) :
    finProd R f =
    R.mul (finProd R (fun i : Fin n =>
      f (if h : i.val < pos.val then ⟨i.val, Nat.lt_trans h pos.isLt⟩
         else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) (f pos) := by
  induction n with
  | zero =>
    have hp : pos = Fin.last 0 := Fin.ext (by omega)
    subst hp
    simp only [finProd, R.one_mul]
  | succ n ih =>
    by_cases hlast : pos = Fin.last (n + 1)
    · subst hlast
      change R.mul (finProd R (fun i : Fin (n + 1) => f i.castSucc)) (f (Fin.last (n + 1))) = _
      congr 1
      apply finProd_congr R
      intro i
      have hlt : i.val < (Fin.last (n + 1)).val := i.isLt
      simp only [hlt, ↓reduceDIte]
      rfl
    · have hlt : pos.val < n + 1 := by
        have := pos.isLt
        have : pos.val ≠ n + 1 := fun h => hlast (Fin.ext h)
        omega
      let pos' : Fin (n + 1) := ⟨pos.val, hlt⟩
      have ih_eq := ih pos' (fun i : Fin (n + 1) => f i.castSucc)
      change R.mul (finProd R (fun i : Fin (n + 1) => f i.castSucc)) (f (Fin.last (n + 1))) =
        R.mul (R.mul (finProd R (fun i : Fin n =>
          f (if h : i.castSucc.val < pos.val then ⟨i.castSucc.val, Nat.lt_trans h pos.isLt⟩
             else ⟨i.castSucc.val + 1, Nat.succ_lt_succ i.castSucc.isLt⟩)))
          (f (if h : (Fin.last n).val < pos.val then ⟨(Fin.last n).val, Nat.lt_trans h pos.isLt⟩
              else ⟨(Fin.last n).val + 1, Nat.succ_lt_succ (Fin.last n).isLt⟩))) (f pos)
      rw [ih_eq, R.mul_assoc, R.mul_comm (f pos'.castSucc), ← R.mul_assoc]
      have hpos' : pos'.castSucc = pos := Fin.ext rfl
      rw [hpos']
      congr 1
      congr 1
      · apply finProd_congr R
        intro i
        by_cases h : i.val < pos.val
        · simp only [pos', Fin.val_castSucc, h, ↓reduceDIte]; rfl
        · simp only [pos', Fin.val_castSucc, h, ↓reduceDIte]; rfl
      · have hnot : ¬(n < pos.val) := by omega
        change f (Fin.last (n + 1)) = f (if h : n < pos.val then ⟨n, Nat.lt_trans h pos.isLt⟩ else ⟨n + 1, Nat.succ_lt_succ (Fin.last n).isLt⟩)
        simp only [hnot, ↓reduceDIte]
        rfl

private theorem finProd_perm (R : CRing) {n : Nat} (σ : Perm n) (f : Fin n → R.carrier) :
    finProd R (fun i => f (σ.toFun i)) = finProd R f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let pos := σ.toFun (Fin.last n)
    let τ := removeLast σ
    have hdecomp : σ = insertAt pos τ := (insertAt_removeLast σ).symm
    rw [hdecomp, finProd_insertAt R pos τ f, finProd_removePos R pos f]
    congr 1
    let g : Fin n → R.carrier := fun j =>
      f (if h : j.val < pos.val then ⟨j.val, Nat.lt_trans h pos.isLt⟩
         else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    have heq : (fun i : Fin n => f ((insertAt pos τ).toFun i.castSucc)) =
        (fun i : Fin n => g (τ.toFun i)) := by
      funext i
      have hlt : i.castSucc.val < n := i.isLt
      simp only [insertAt, hlt, ↓reduceDIte, g]
      rfl
    rw [heq]
    exact ih τ g

-- Parity XOR helpers
private theorem foldl_xor_init {α : Type} (l : List α) (p : α → Bool) (b : Bool) :
    l.foldl (fun acc x => if p x then !acc else acc) b =
    xor b (l.foldl (fun acc x => if p x then !acc else acc) false) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (if p x then !false else false)]
    cases p x <;> cases b <;> cases xs.foldl (fun acc y => if p y then !acc else acc) false <;> rfl

private def xorList {α : Type} (l : List α) (p : α → Bool) : Bool :=
  l.foldl (fun acc x => if p x then !acc else acc) false

private theorem xorList_nil {α : Type} (p : α → Bool) : xorList ([] : List α) p = false := rfl

private theorem xorList_cons {α : Type} (x : α) (xs : List α) (p : α → Bool) :
    xorList (x :: xs) p = xor (p x) (xorList xs p) := by
  simp only [xorList, List.foldl_cons]
  rw [foldl_xor_init]
  cases p x <;> cases xs.foldl (fun acc y => if p y then !acc else acc) false <;> rfl

private theorem xorList_append {α : Type} (l₁ l₂ : List α) (p : α → Bool) :
    xorList (l₁ ++ l₂) p = xor (xorList l₁ p) (xorList l₂ p) := by
  induction l₁ with
  | nil => simp [xorList_nil]
  | cons x xs ih =>
    simp only [List.cons_append, xorList_cons, ih]
    cases p x <;> cases xorList xs p <;> cases xorList l₂ p <;> rfl

private theorem xorList_perm {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) (p : α → Bool) :
    xorList l₁ p = xorList l₂ p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [xorList_cons, ih]
  | swap x y l =>
    simp only [xorList_cons]
    cases p x <;> cases p y <;> cases xorList l p <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem xorList_xor {α : Type} (l : List α) (p q : α → Bool) :
    xorList l (fun x => xor (p x) (q x)) = xor (xorList l p) (xorList l q) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorList_cons, ih]
    cases p x <;> cases q x <;> cases xorList xs p <;> cases xorList xs q <;> rfl

private theorem xorList_congr {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : xorList l p = xorList l q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorList_cons]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem xorList_false {α : Type} (l : List α) : xorList l (fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [xorList_cons, ih]

private theorem xorList_flatMap {α β : Type} (l : List α) (g : α → List β) (p : β → Bool) :
    xorList (l.flatMap g) p = xorList l (fun a => xorList (g a) p) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, xorList_append, xorList_cons, ih]

private def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (allFin n).flatMap (fun i => (allFin n).map (fun j => (i, j)))

private theorem allPairs_mem (n : Nat) (p : Fin n × Fin n) : p ∈ allPairs n := by
  simp only [allPairs, List.mem_flatMap, List.mem_map]
  exact ⟨p.1, allFin_mem n p.1, p.2, allFin_mem n p.2, rfl⟩

private theorem allPairs_nodup (n : Nat) : (allPairs n).Nodup := by
  apply nodup_flatMap (allFin_nodup n)
  · intro i _; exact nodup_map_inj (allFin_nodup n) (fun _ _ _ _ h => (Prod.mk.inj h).2)
  · intro i1 _ i2 _ hne p h1 h2
    rw [List.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private theorem permParity_eq_xorList {n : Nat} (σ : Perm n) :
    permParity σ = xorList (allPairs n) (fun p => decide (p.1.val < p.2.val) && decide (σ.toFun p.2 < σ.toFun p.1)) := by
  unfold permParity allPairs
  rw [xorList_flatMap]
  have hstep : ∀ (l : List (Fin n)) (b : Bool),
      l.foldl (fun acc i =>
        (allFin n).foldl (fun acc2 j =>
          if i.val < j.val && σ.toFun j < σ.toFun i then !acc2 else acc2) acc) b =
      xor b (xorList l (fun a => xorList ((allFin n).map (fun j => (a, j)))
        (fun p => decide (p.1.val < p.2.val) && decide (σ.toFun p.2 < σ.toFun p.1)))) := by
    intro l
    induction l with
    | nil => intro b; simp [xorList_nil]
    | cons x xs ih =>
      intro b
      simp only [List.foldl_cons, xorList_cons]
      rw [ih]
      have hinner : (allFin n).foldl (fun acc2 j =>
          if x.val < j.val && σ.toFun j < σ.toFun x then !acc2 else acc2) b =
        xor b (xorList ((allFin n).map (fun j => (x, j)))
          (fun p => decide (p.1.val < p.2.val) && decide (σ.toFun p.2 < σ.toFun p.1))) := by
        rw [foldl_xor_init]
        congr 1
        have hmap : ∀ (m : List (Fin n)),
            m.foldl (fun acc2 j => if x.val < j.val && σ.toFun j < σ.toFun x then !acc2 else acc2) false =
            xorList (m.map (fun j => (x, j)))
              (fun p => decide (p.1.val < p.2.val) && decide (σ.toFun p.2 < σ.toFun p.1)) := by
          intro m
          induction m with
          | nil => rfl
          | cons y ys ihy =>
            simp only [List.foldl_cons, List.map_cons, xorList_cons]
            rw [foldl_xor_init, ihy]
            cases decide (x.val < y.val) <;> cases decide (σ.toFun y < σ.toFun x) <;>
              cases xorList (ys.map (fun j => (x, j))) _ <;> rfl
        exact hmap (allFin n)
      rw [hinner]
      cases b <;> cases xorList ((allFin n).map (fun j => (x, j))) _ <;>
        cases xorList xs _ <;> rfl
  rw [hstep (allFin n) false]
  simp

private theorem permParity_id (n : Nat) : permParity (Perm.id n) = false := by
  rw [permParity_eq_xorList]
  have hcongr : xorList (allPairs n)
      (fun p => decide (p.1.val < p.2.val) && decide ((Perm.id n).toFun p.2 < (Perm.id n).toFun p.1)) =
      xorList (allPairs n) (fun _ => false) := by
    apply xorList_congr
    intro p _
    simp only [Perm.id]
    by_cases h : p.1.val < p.2.val
    · have h2 : ¬(p.2 < p.1) := by intro hlt; exact Nat.lt_asymm h hlt
      simp [h, h2]
    · simp [h]
  rw [hcongr, xorList_false]

private theorem permSign_id (R : CRing) (n : Nat) : permSign R (Perm.id n) = R.one := by
  simp [permSign, permParity_id]

-- Ordered pairs {(i, j) | i < j}
private def orderedPairs (n : Nat) : List (Fin n × Fin n) :=
  (allPairs n).filter (fun p => decide (p.1.val < p.2.val))

private theorem permParity_eq_orderedPairs {n : Nat} (σ : Perm n) :
    permParity σ = xorList (orderedPairs n) (fun p => decide (σ.toFun p.2 < σ.toFun p.1)) := by
  rw [permParity_eq_xorList]
  unfold orderedPairs
  have hfilt : ∀ (l : List (Fin n × Fin n)),
      xorList l (fun p => decide (p.1.val < p.2.val) && decide (σ.toFun p.2 < σ.toFun p.1)) =
      xorList (l.filter (fun p => decide (p.1.val < p.2.val)))
        (fun p => decide (σ.toFun p.2 < σ.toFun p.1)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [xorList_cons, List.filter_cons]
      cases h : decide (x.1.val < x.2.val)
      · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [Bool.true_and, ↓reduceIte, xorList_cons, ih]
  exact hfilt (allPairs n)

private def mapOrderedPair {n : Nat} (τ : Perm n) (p : Fin n × Fin n) : Fin n × Fin n :=
  if τ.toFun p.1 < τ.toFun p.2 then (τ.toFun p.1, τ.toFun p.2)
  else (τ.toFun p.2, τ.toFun p.1)

private theorem mapOrderedPair_mem {n : Nat} (τ : Perm n) {p : Fin n × Fin n}
    (hp : p ∈ orderedPairs n) : mapOrderedPair τ p ∈ orderedPairs n := by
  simp only [orderedPairs, List.mem_filter, decide_eq_true_eq] at hp ⊢
  refine ⟨allPairs_mem n _, ?_⟩
  unfold mapOrderedPair
  have hne : τ.toFun p.1 ≠ τ.toFun p.2 := fun h => by
    have := τ.toFun_inj h
    have := congrArg Fin.val this
    omega
  by_cases h : τ.toFun p.1 < τ.toFun p.2
  · simp only [h, ↓reduceIte]; exact h
  · simp only [h, ↓reduceIte]
    have hval : (τ.toFun p.1).val ≠ (τ.toFun p.2).val := fun heq => hne (Fin.ext heq)
    have hnot : ¬((τ.toFun p.1).val < (τ.toFun p.2).val) := h
    omega

private theorem mapOrderedPair_invol {n : Nat} (τ : Perm n) {p : Fin n × Fin n}
    (hp : p ∈ orderedPairs n) : mapOrderedPair τ.symm (mapOrderedPair τ p) = p := by
  simp only [orderedPairs, List.mem_filter, decide_eq_true_eq] at hp
  unfold mapOrderedPair
  by_cases h : τ.toFun p.1 < τ.toFun p.2
  · simp only [h, ↓reduceIte, Perm.symm, τ.left_inv]
    have hlt : p.1 < p.2 := hp.2
    simp only [hlt, ↓reduceIte]
  · simp only [h, ↓reduceIte, Perm.symm, τ.left_inv]
    have hlt : ¬(p.2 < p.1) := fun h2 => Nat.lt_asymm hp.2 h2
    simp only [hlt, ↓reduceIte]

private theorem orderedPairs_map_perm {n : Nat} (τ : Perm n) :
    ((orderedPairs n).map (mapOrderedPair τ)).Perm (orderedPairs n) := by
  have hnd : (orderedPairs n).Nodup := (allPairs_nodup n).filter _
  apply perm_bijection_perm
  · apply nodup_map_inj hnd
    intro p1 hp1 p2 hp2 heq
    have := congrArg (mapOrderedPair τ.symm) heq
    rw [mapOrderedPair_invol τ hp1, mapOrderedPair_invol τ hp2] at this
    exact this
  · exact hnd
  · intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    exact mapOrderedPair_mem τ hp
  · intro q hq
    rw [List.mem_map]
    refine ⟨mapOrderedPair τ.symm q, mapOrderedPair_mem τ.symm hq, ?_⟩
    have := mapOrderedPair_invol τ.symm hq
    exact this

private theorem xorList_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    xorList (l.map f) p = xorList l (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, xorList_cons, ih]

private theorem permParity_comp {n : Nat} (σ τ : Perm n) :
    permParity (Perm.comp σ τ) = xor (permParity σ) (permParity τ) := by
  rw [permParity_eq_orderedPairs (Perm.comp σ τ),
      permParity_eq_orderedPairs σ, permParity_eq_orderedPairs τ]
  have hreidx : xorList (orderedPairs n) (fun p => decide (σ.toFun p.2 < σ.toFun p.1)) =
      xorList (orderedPairs n) (fun p => decide (σ.toFun (mapOrderedPair τ p).2 < σ.toFun (mapOrderedPair τ p).1)) := by
    rw [← xorList_map (orderedPairs n) (mapOrderedPair τ) (fun p => decide (σ.toFun p.2 < σ.toFun p.1))]
    exact (xorList_perm (orderedPairs_map_perm τ) _).symm
  rw [hreidx, ← xorList_xor]
  apply xorList_congr
  intro p hp
  simp only [orderedPairs, List.mem_filter, decide_eq_true_eq] at hp
  have hne : τ.toFun p.1 ≠ τ.toFun p.2 := fun h => by
    have := congrArg Fin.val (τ.toFun_inj h); omega
  have hne2 : σ.toFun (τ.toFun p.1) ≠ σ.toFun (τ.toFun p.2) := fun h => hne (σ.toFun_inj h)
  simp only [Perm.comp, mapOrderedPair]
  by_cases h1 : τ.toFun p.1 < τ.toFun p.2
  · have hnot : ¬(τ.toFun p.2 < τ.toFun p.1) := fun h => Nat.lt_asymm h1 h
    simp only [h1, hnot, ↓reduceIte, decide_false, Bool.xor_false]; rfl
  · have h2 : τ.toFun p.2 < τ.toFun p.1 := by
      have hv : (τ.toFun p.1).val ≠ (τ.toFun p.2).val := fun heq => hne (Fin.ext heq)
      have hnot : ¬((τ.toFun p.1).val < (τ.toFun p.2).val) := h1
      change (τ.toFun p.2).val < (τ.toFun p.1).val
      omega
    simp only [h1, h2, ↓reduceIte, decide_true, Bool.xor_true]
    by_cases hs : σ.toFun (τ.toFun p.2) < σ.toFun (τ.toFun p.1)
    · have hns : ¬(σ.toFun (τ.toFun p.1) < σ.toFun (τ.toFun p.2)) := fun h => Nat.lt_asymm hs h
      simp [hs, hns]
    · have hs2 : σ.toFun (τ.toFun p.1) < σ.toFun (τ.toFun p.2) := by
        have hv : (σ.toFun (τ.toFun p.1)).val ≠ (σ.toFun (τ.toFun p.2)).val :=
          fun heq => hne2 (Fin.ext heq)
        have hnot : ¬((σ.toFun (τ.toFun p.2)).val < (σ.toFun (τ.toFun p.1)).val) := hs
        change (σ.toFun (τ.toFun p.1)).val < (σ.toFun (τ.toFun p.2)).val
        omega
      simp [hs, hs2]

private theorem permSign_comp (R : CRing) {n : Nat} (σ τ : Perm n) :
    permSign R (Perm.comp σ τ) = R.mul (permSign R σ) (permSign R τ) := by
  simp only [permSign, permParity_comp]
  cases permParity σ <;> cases permParity τ
  · simp [R.one_mul]
  · simp [R.one_mul]
  · simp [R.mul_one]
  · simp [neg_one_mul_neg_one]

private theorem permParity_symm {n : Nat} (σ : Perm n) : permParity σ.symm = permParity σ := by
  have h := permParity_comp σ σ.symm
  rw [Perm.comp_symm, permParity_id] at h
  cases h1 : permParity σ <;> cases h2 : permParity σ.symm <;> simp_all

private theorem permSign_symm (R : CRing) {n : Nat} (σ : Perm n) :
    permSign R σ.symm = permSign R σ := by
  simp [permSign, permParity_symm]

private theorem permSign_mul_self (R : CRing) {n : Nat} (σ : Perm n) :
    R.mul (permSign R σ) (permSign R σ) = R.one := by
  simp only [permSign]
  cases permParity σ
  · exact R.one_mul R.one
  · exact neg_one_mul_neg_one R

-- Transposition swapPerm p q
private def swapPerm {n : Nat} (p q : Fin n) : Perm n where
  toFun := fun i => if i = p then q else if i = q then p else i
  invFun := fun i => if i = p then q else if i = q then p else i
  left_inv := fun i => by
    by_cases hp : i = p
    · rw [hp]; by_cases hqp : q = p <;> simp
    · by_cases hq : i = q
      · rw [hq]; simp
      · simp [hp, hq]
  right_inv := fun i => by
    by_cases hp : i = p
    · rw [hp]; by_cases hqp : q = p <;> simp
    · by_cases hq : i = q
      · rw [hq]; simp
      · simp [hp, hq]

private theorem permParity_swapPerm {n : Nat} {p q : Fin n} (hpq : p.val < q.val) :
    permParity (swapPerm p q) = true := by
  rw [permParity_eq_orderedPairs]
  -- Partition orderedPairs into: {(p,q)}, pairs {(p,k),(k,q)} for p<k<q, and all other pairs (which evaluate to false)
  let middle := (allFin n).filter (fun k => decide (p.val < k.val && k.val < q.val))
  let target : List (Fin n × Fin n) :=
    (p, q) :: (middle.map (fun k => (p, k)) ++ middle.map (fun k => (k, q)))
  have htarget_mem : ∀ x ∈ orderedPairs n,
      (decide ((swapPerm p q).toFun x.2 < (swapPerm p q).toFun x.1) = true) → x ∈ target := by
    intro ⟨a, b⟩ hab hinv
    simp only [orderedPairs, List.mem_filter, decide_eq_true_eq] at hab
    simp only [decide_eq_true_eq] at hinv
    have hne : p ≠ q := fun h => Nat.lt_irrefl _ (h ▸ hpq)
    simp only [target, List.mem_cons, List.mem_append, List.mem_map, middle, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq]
    by_cases hap : a = p
    · subst hap
      by_cases hbq : b = q
      · subst hbq; left; rfl
      · right; left
        refine ⟨b, ⟨allFin_mem n b, hab.2, ?_⟩, rfl⟩
        have hbp : b ≠ a := fun h => Nat.lt_irrefl _ (h ▸ hab.2)
        simp only [swapPerm, hbp, hbq, ↓reduceIte] at hinv
        exact hinv
    · by_cases haq : a = q
      · subst haq
        have hbp : b ≠ p := fun h => by subst h; exact Nat.lt_asymm hpq hab.2
        have hbq : b ≠ a := fun h => Nat.lt_irrefl _ (h ▸ hab.2)
        simp only [swapPerm, hne.symm, hbp, hbq, ↓reduceIte] at hinv
        exfalso; exact Nat.lt_asymm (Nat.lt_trans hpq hab.2) hinv
      · by_cases hbp : b = p
        · subst hbp
          simp only [swapPerm, hap, haq, ↓reduceIte] at hinv
          exfalso; exact Nat.lt_asymm (Nat.lt_trans hab.2 hpq) hinv
        · by_cases hbq : b = q
          · subst hbq
            simp only [swapPerm, hap, haq, hne.symm, ↓reduceIte] at hinv
            right; right
            exact ⟨a, ⟨allFin_mem n a, hinv, hab.2⟩, rfl⟩
          · simp only [swapPerm, hap, haq, hbp, hbq, ↓reduceIte] at hinv
            exfalso; exact Nat.lt_asymm hab.2 hinv
  have htarget_sub : ∀ x ∈ target, x ∈ orderedPairs n := by
    intro x hx
    simp only [orderedPairs, List.mem_filter, decide_eq_true_eq]
    refine ⟨allPairs_mem n x, ?_⟩
    simp only [target, List.mem_cons, List.mem_append, List.mem_map, middle, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with rfl | ⟨k, ⟨_, hpk, _⟩, rfl⟩ | ⟨k, ⟨_, _, hkq⟩, rfl⟩
    · exact hpq
    · exact hpk
    · exact hkq
  have htarget_nodup : target.Nodup := by
    have hmid_nd : middle.Nodup := (allFin_nodup n).filter _
    have h1_nd : (middle.map (fun k => (p, k))).Nodup :=
      nodup_map_inj hmid_nd (fun _ _ _ _ h => (Prod.mk.inj h).2)
    have h2_nd : (middle.map (fun k => (k, q))).Nodup :=
      nodup_map_inj hmid_nd (fun _ _ _ _ h => (Prod.mk.inj h).1)
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, middle, List.mem_filter,
        Bool.and_eq_true, decide_eq_true_eq]
      rintro (⟨k, ⟨_, _, hkq⟩, heq⟩ | ⟨k, ⟨_, hpk, _⟩, heq⟩)
      · have := (Prod.mk.inj heq).2; subst this; exact Nat.lt_irrefl _ hkq
      · have := (Prod.mk.inj heq).1; subst this; exact Nat.lt_irrefl _ hpk
    · rw [List.nodup_append]
      refine ⟨h1_nd, h2_nd, ?_⟩
      intro x hx y hy heq
      subst heq
      simp only [List.mem_map, middle, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx hy
      rcases hx with ⟨k1, ⟨_, hpk1, _⟩, rfl⟩
      rcases hy with ⟨k2, ⟨_, hpk2, _⟩, heq⟩
      have := (Prod.mk.inj heq).1; subst this; exact Nat.lt_irrefl _ hpk2
  -- Filter orderedPairs by membership in target (using decidable equality on Fin n × Fin n)
  let invP : Fin n × Fin n → Bool := fun x => decide ((swapPerm p q).toFun x.2 < (swapPerm p q).toFun x.1)
  have hperm : (orderedPairs n).Perm (target ++ (orderedPairs n).filter (fun x => !decide (x ∈ target))) := by
    have hnd_ord : (orderedPairs n).Nodup := (allPairs_nodup n).filter _
    apply perm_bijection_perm hnd_ord
    · rw [List.nodup_append]
      refine ⟨htarget_nodup, hnd_ord.filter _, ?_⟩
      intro x hx y hy heq; subst heq
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
      exact hy.2 hx
    · intro x hx
      rw [List.mem_append]
      by_cases hxt : x ∈ target
      · exact Or.inl hxt
      · right; simp [hx, hxt]
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hxt | hxf
      · exact htarget_sub x hxt
      · exact (List.mem_filter.mp hxf).1
  rw [xorList_perm hperm, xorList_append]
  have hrest : xorList ((orderedPairs n).filter (fun x => !decide (x ∈ target))) invP = false := by
    rw [xorList_congr _ (q := fun _ => false)]
    · exact xorList_false _
    · intro x hx
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
      cases hv : invP x
      · rfl
      · exfalso; exact hx.2 (htarget_mem x hx.1 hv)
  rw [hrest, Bool.xor_false]
  simp only [target, xorList_cons, xorList_append, xorList_map]
  have hpq_inv : invP (p, q) = true := by
    have hne : p ≠ q := fun h => Nat.lt_irrefl _ (h ▸ hpq)
    simp only [invP, swapPerm, hne.symm, ↓reduceIte, decide_eq_true_eq]
    exact hpq
  have hmid_eq : xorList middle (fun k => invP (p, k)) = xorList middle (fun k => invP (k, q)) := by
    apply xorList_congr
    intro k hk
    simp only [middle, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hkp : k ≠ p := fun h => Nat.lt_irrefl _ (h ▸ hk.2.1)
    have hkq : k ≠ q := fun h => Nat.lt_irrefl _ (h ▸ hk.2.2)
    have hne : p ≠ q := fun h => Nat.lt_irrefl _ (h ▸ hpq)
    simp only [invP, swapPerm, hkp, hkq, hne.symm, ↓reduceIte]
    have h1 : decide (k < q) = true := decide_eq_true hk.2.2
    have h2 : decide (p < k) = true := decide_eq_true hk.2.1
    rw [h1, h2]
  change xor (invP (p, q)) (xor (xorList middle (fun k => invP (p, k))) (xorList middle (fun k => invP (k, q)))) = true
  rw [hpq_inv, hmid_eq, Bool.xor_self, Bool.xor_false]

private theorem permSign_swapPerm (R : CRing) {n : Nat} {p q : Fin n} (hpq : p.val < q.val) :
    permSign R (swapPerm p q) = R.neg R.one := by
  simp [permSign, permParity_swapPerm hpq]

-- ============================================================================
-- Section C: Leibniz Determinant Multiplicativity & Monomial Matrices
-- ============================================================================

-- Generalize expansion of finProd (finSum) over functions Fin k -> Fin m
private def allMaps (m : Nat) : (k : Nat) → List (Fin k → Fin m)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
    (allMaps m k).flatMap (fun f =>
      (allFin m).map (fun v => fun i : Fin (k + 1) =>
        if h : i.val < k then f ⟨i.val, h⟩ else v))

private theorem finProd_finSum (R : CRing) {m k : Nat} (F : Fin k → Fin m → R.carrier) :
    finProd R (fun i : Fin k => finSum R (fun j : Fin m => F i j)) =
    listSum R ((allMaps m k).map (fun f => finProd R (fun i : Fin k => F i (f i)))) := by
  induction k with
  | zero =>
    simp only [finProd, allMaps, List.map_cons, List.map_nil, listSum, R.add_zero]
  | succ k ih =>
    simp only [finProd, allMaps]
    rw [ih (fun i j => F i.castSucc j)]
    rw [listSum_flatMap, ← listSum_map_mul_right]
    apply listSum_map_congr
    intro f _
    have hmap : ∀ (l : List (Fin m)),
        listSum R ((l.map (fun v => fun i : Fin (k + 1) =>
            if h : i.val < k then f ⟨i.val, h⟩ else v)).map
          (fun g => R.mul (finProd R (fun i : Fin k => F i.castSucc (g i.castSucc)))
                          (F (Fin.last k) (g (Fin.last k))))) =
        R.mul (finProd R (fun i : Fin k => F i.castSucc (f i)))
              (listSum R (l.map (fun v => F (Fin.last k) v))) := by
      intro l
      induction l with
      | nil => simp [listSum, mul_zero]
      | cons v vs ihv =>
        simp only [List.map_cons, listSum, ihv, R.left_distrib]
        congr 1
        congr 1
        · apply finProd_congr R
          intro i
          have hlt : i.castSucc.val < k := i.isLt
          simp only [hlt, ↓reduceDIte]
          have : (⟨i.castSucc.val, hlt⟩ : Fin k) = i := Fin.ext rfl
          rw [this]
        · simp only [Fin.last, Nat.lt_irrefl, ↓reduceDIte]
    rw [hmap (allFin m)]
    congr 1
    -- Show listSum ((allFin m).map g) = finSum g
    have hsum : ∀ (m' : Nat) (g : Fin m' → R.carrier),
        listSum R ((allFin m').map g) = finSum R g := by
      intro m'
      induction m' with
      | zero => intro _; rfl
      | succ m' ihm' =>
        intro g
        simp only [allFin, List.map_append, listSum_append, List.map_map,
          List.map_cons, List.map_nil, listSum, R.add_zero, finSum]
        rw [← ihm' (fun i => g i.castSucc)]
        rfl
    exact (hsum m (fun v => F (Fin.last k) v)).symm

private theorem allMaps_mem (m k : Nat) (f : Fin k → Fin m) : f ∈ allMaps m k := by
  induction k with
  | zero =>
    simp only [allMaps, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [allMaps, List.mem_flatMap, List.mem_map]
    refine ⟨fun i : Fin k => f i.castSucc, ih _, f (Fin.last k), allFin_mem m _, ?_⟩
    funext i
    by_cases h : i.val < k
    · simp only [h, ↓reduceDIte]
      have : (⟨i.val, h⟩ : Fin k).castSucc = i := Fin.ext rfl
      rw [this]
    · simp only [h, ↓reduceDIte]
      have : Fin.last k = i := Fin.ext (by simp [Fin.last]; omega)
      rw [this]

private theorem allMaps_nodup (m k : Nat) : (allMaps m k).Nodup := by
  induction k with
  | zero => exact nodup_singleton _
  | succ k ih =>
    simp only [allMaps]
    apply nodup_flatMap ih
    · intro f _
      apply nodup_map_inj (allFin_nodup m)
      intro v1 _ v2 _ heq
      have := congrFun heq (Fin.last k)
      simp only [Fin.last, Nat.lt_irrefl, ↓reduceDIte] at this
      exact this
    · intro f1 _ f2 _ hne g h1 h2
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨v1, _, rfl⟩
      rcases h2 with ⟨v2, _, heq⟩
      apply hne
      funext i
      have := congrFun heq i.castSucc
      have hlt : i.castSucc.val < k := i.isLt
      simp only [hlt, ↓reduceDIte] at this
      exact this.symm

-- Constructive decidable injectivity and inverse for f : Fin n -> Fin n
private def isInjFin {n : Nat} (f : Fin n → Fin n) : Bool :=
  (allPairs n).all (fun p => decide (p.1 = p.2) || !decide (f p.1 = f p.2))

private theorem isInjFin_eq_true {n : Nat} (f : Fin n → Fin n) :
    isInjFin f = true ↔ ∀ i j, f i = f j → i = j := by
  unfold isInjFin
  rw [List.all_eq_true]
  constructor
  · intro h i j hij
    have hp := h (i, j) (allPairs_mem n (i, j))
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    rcases hp with h1 | h2
    · exact h1
    · exfalso; exact h2 hij
  · intro h p _
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    by_cases heq : f p.1 = f p.2
    · exact Or.inl (h p.1 p.2 heq)
    · exact Or.inr heq

private theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hp := List.nodup_cons.mp hnd
    have hx : x ∈ l₂ := hsub x (List.Mem.head _)
    have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := by
      intro y hy
      have hyne : y ≠ x := fun heq => hp.1 (heq ▸ hy)
      exact (List.mem_erase_of_ne hyne).mpr (hsub y (List.Mem.tail _ hy))
    have hle := ih hp.2 hsub'
    have hlen : (l₂.erase x).length = l₂.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < l₂.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem fin_inj_surj {n : Nat} (f : Fin n → Fin n) (hinj : ∀ i j, f i = f j → i = j) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  -- Pigeonhole on allFin n: (allFin n).map f is nodup of length n, subset of allFin n
  have hnd_map : ((allFin n).map f).Nodup := nodup_map_inj (allFin_nodup n) (fun _ _ _ _ h => hinj _ _ h)
  have hlen : ((allFin n).map f).length = (allFin n).length := List.length_map _
  have hsub : ∀ z ∈ (allFin n).map f, z ∈ allFin n := fun z _ => allFin_mem n z
  -- If y ∉ map f, then y :: map f is nodup of length n+1 with all elements in allFin n, contradiction
  intro y
  by_cases hy : y ∈ (allFin n).map f
  · rw [List.mem_map] at hy
    rcases hy with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · exfalso
    have hnd2 : (y :: (allFin n).map f).Nodup := List.nodup_cons.mpr ⟨hy, hnd_map⟩
    have hsub2 : ∀ z ∈ y :: (allFin n).map f, z ∈ allFin n := by
      intro z hz
      cases hz with
      | head => exact allFin_mem n y
      | tail _ h => exact hsub z h
    have hle : (y :: (allFin n).map f).length ≤ (allFin n).length :=
      nodup_length_le_of_subset hnd2 hsub2
    simp only [List.length_cons, hlen] at hle
    omega

private theorem exists_collision_of_isInjFin_false {n : Nat} (f : Fin n → Fin n)
    (h : isInjFin f = false) : ∃ p q : Fin n, p.val < q.val ∧ f p = f q := by
  have hnot : ¬(∀ i j, f i = f j → i = j) := fun hall => by
    have ht := (isInjFin_eq_true f).mpr hall
    rw [ht] at h; cases h
  -- Find concrete pair in allPairs n violating the condition
  have hfind : ∃ x ∈ allPairs n,
      (decide (x.1 = x.2) || !decide (f x.1 = f x.2)) = false := by
    have hall : ∀ l : List (Fin n × Fin n), ∀ g : Fin n × Fin n → Bool,
        l.all g = false → ∃ x ∈ l, g x = false := by
      intro l g
      induction l with
      | nil => intro hl; simp at hl
      | cons a as ih =>
        intro hl
        simp only [List.all_cons, Bool.and_eq_false_iff] at hl
        rcases hl with ha | has
        · exact ⟨a, List.Mem.head _, ha⟩
        · rcases ih has with ⟨x, hx, hgx⟩
          exact ⟨x, List.Mem.tail _ hx, hgx⟩
    exact hall (allPairs n) _ h
  rcases hfind with ⟨⟨a, b⟩, _, hbad⟩
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false',
    decide_eq_true_eq] at hbad
  have hvne : a.val ≠ b.val := fun heq => hbad.1 (Fin.ext heq)
  by_cases hlt : a.val < b.val
  · exact ⟨a, b, hlt, hbad.2⟩
  · exact ⟨b, a, by omega, hbad.2.symm⟩

-- Non-injective inner sum vanishes
private theorem det_inner_noninj (R : CRing) {n : Nat} (B : Mat R n) (f : Fin n → Fin n)
    (p q : Fin n) (hpq : p.val < q.val) (hfpq : f p = f q) :
    listSum R ((allPerms n).map (fun π =>
      R.mul (permSign R π) (finProd R (fun i => B (f i) (π.toFun i))))) = R.zero := by
  let pred : Perm n → Bool := fun π => decide ((π.toFun p).val < (π.toFun q).val)
  let term : Perm n → R.carrier := fun π =>
    R.mul (permSign R π) (finProd R (fun i => B (f i) (π.toFun i)))
  rw [listSum_filter_partition R (allPerms n) pred term]
  let L1 := (allPerms n).filter pred
  let L2 := (allPerms n).filter (fun π => !pred π)
  let sw : Perm n → Perm n := fun π => Perm.comp π (swapPerm p q)
  have hne : p ≠ q := fun h => Nat.lt_irrefl _ (h ▸ hpq)
  have hsw_invol : ∀ π, sw (sw π) = π := fun π => by
    apply Perm.ext; intro i
    simp only [sw, Perm.comp, swapPerm]
    by_cases hip : i = p
    · subst hip; simp [hne.symm]
    · by_cases hiq : i = q
      · subst hiq; simp
      · simp [hip, hiq]
  have hsw_maps : ∀ π, π ∈ L1 → sw π ∈ L2 := by
    intro π hπ
    simp only [L1, L2, List.mem_filter, pred, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hπ ⊢
    refine ⟨allPerms_mem n _, ?_⟩
    simp only [sw, Perm.comp, swapPerm, hne.symm, ↓reduceIte]
    exact Nat.lt_asymm hπ.2
  have hsw_maps2 : ∀ π, π ∈ L2 → sw π ∈ L1 := by
    intro π hπ
    simp only [L1, L2, List.mem_filter, pred, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hπ ⊢
    refine ⟨allPerms_mem n _, ?_⟩
    simp only [sw, Perm.comp, swapPerm, hne.symm, ↓reduceIte]
    have hπne : (π.toFun p).val ≠ (π.toFun q).val := fun heq => hne (π.toFun_inj (Fin.ext heq))
    omega
  have hperm : (L1.map sw).Perm L2 := by
    have hnd1 : L1.Nodup := (allPerms_nodup n).filter _
    have hnd2 : L2.Nodup := (allPerms_nodup n).filter _
    apply perm_bijection_perm
    · exact nodup_map_inj hnd1 (fun a _ b _ h => by have := congrArg sw h; rw [hsw_invol, hsw_invol] at this; exact this)
    · exact hnd2
    · intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩; exact hsw_maps x hx
    · intro y hy; rw [List.mem_map]; exact ⟨sw y, hsw_maps2 y hy, hsw_invol y⟩
  have hterm_sw : ∀ π, term (sw π) = R.neg (term π) := by
    intro π
    simp only [term, sw]
    rw [permSign_comp, permSign_swapPerm R hpq, mul_neg, R.mul_one, neg_mul]
    congr 1
    have hprod : finProd R (fun i => B (f i) (π.toFun ((swapPerm p q).toFun i))) =
        finProd R (fun i => B (f ((swapPerm p q).toFun i)) (π.toFun ((swapPerm p q).toFun i))) := by
      apply finProd_congr R
      intro i
      by_cases hip : i = p
      · subst hip; simp [swapPerm, hfpq]
      · by_cases hiq : i = q
        · subst hiq; simp [swapPerm, hne.symm, hfpq]
        · simp [swapPerm, hip, hiq]
    change R.mul (permSign R π) (finProd R (fun i => B (f i) (π.toFun ((swapPerm p q).toFun i)))) = _
    rw [hprod]
    congr 1
    exact finProd_perm R (swapPerm p q) (fun j => B (f j) (π.toFun j))
  have hL2 : listSum R (L2.map term) = R.neg (listSum R (L1.map term)) := by
    rw [← listSum_perm R (hperm.map term), List.map_map]
    rw [listSum_map_congr R L1 (f := term ∘ sw) (g := fun π => R.neg (term π)) (fun π _ => hterm_sw π)]
    exact listSum_map_neg R L1 term
  rw [hL2, add_right_neg]

-- Injective (permutation) inner sum equals sgn(σ) * det(B)
private theorem det_inner_perm (R : CRing) {n : Nat} (B : Mat R n) (σ : Perm n) :
    listSum R ((allPerms n).map (fun π =>
      R.mul (permSign R π) (finProd R (fun i => B (σ.toFun i) (π.toFun i))))) =
    R.mul (permSign R σ) (leibnizDet R B) := by
  let reidx : Perm n → Perm n := fun τ => Perm.comp τ σ
  have hperm : ((allPerms n).map reidx).Perm (allPerms n) := by
    apply perm_bijection_perm
    · apply nodup_map_inj (allPerms_nodup n)
      intro a _ b _ h
      have := congrArg (fun x => Perm.comp x σ.symm) h
      simp only [reidx, Perm.comp_assoc, Perm.comp_symm] at this
      exact Perm.ext (fun i => congrArg (fun x => x.toFun i) this)
    · exact allPerms_nodup n
    · intro _ _; exact allPerms_mem n _
    · intro π _
      rw [List.mem_map]
      refine ⟨Perm.comp π σ.symm, allPerms_mem n _, ?_⟩
      simp only [reidx, Perm.comp_assoc, Perm.symm_comp]
      exact Perm.ext (fun _ => rfl)
  rw [← listSum_perm R (hperm.map _), List.map_map]
  unfold leibnizDet
  rw [← listSum_map_mul_left]
  apply listSum_map_congr
  intro τ _
  simp only [Function.comp_apply, reidx]
  rw [permSign_comp, R.mul_comm (permSign R τ) (permSign R σ), R.mul_assoc]
  congr 1
  congr 1
  exact finProd_perm R σ (fun j => B j (τ.toFun j))

private theorem allMaps_inj_perm (n : Nat) :
    ((allMaps n n).filter isInjFin).Perm ((allPerms n).map Perm.toFun) := by
  have hnd1 : ((allMaps n n).filter isInjFin).Nodup := (allMaps_nodup n n).filter _
  have hnd2 : ((allPerms n).map Perm.toFun).Nodup :=
    nodup_map_inj (allPerms_nodup n) (fun _ _ _ _ h => Perm.ext (congrFun h))
  apply perm_bijection_perm hnd1 hnd2
  · intro f hf
    simp only [List.mem_filter] at hf
    have hinj := (isInjFin_eq_true f).mp hf.2
    -- Construct inverse of f constructively via allFin n.find?
    have hsurj := fin_inj_surj f hinj
    -- Build Perm n from f using find? on allFin n
    let invF : Fin n → Fin n := fun y =>
      match (allFin n).find? (fun x => decide (f x = y)) with
      | some x => x
      | none => y
    have hright : ∀ y, f (invF y) = y := fun y => by
      simp only [invF]
      cases hfind : (allFin n).find? (fun x => decide (f x = y)) with
      | some x =>
        have hp := List.find?_some hfind; exact of_decide_eq_true hp
      | none =>
        rcases hsurj y with ⟨x, hx⟩
        have hfalse := List.find?_eq_none.mp hfind x (allFin_mem n x)
        simp [hx] at hfalse
    let σ : Perm n := {
      toFun := f
      invFun := invF
      left_inv := fun i => hinj _ _ (hright (f i))
      right_inv := hright
    }
    rw [List.mem_map]
    exact ⟨σ, allPerms_mem n σ, rfl⟩
  · intro f hf
    rw [List.mem_map] at hf
    rcases hf with ⟨σ, _, rfl⟩
    simp only [List.mem_filter]
    exact ⟨allMaps_mem n n σ.toFun, (isInjFin_eq_true σ.toFun).mpr (fun _ _ h => σ.toFun_inj h)⟩

private theorem listSum_swap_comm (R : CRing) {α β : Type} (l₁ : List α) (l₂ : List β)
    (f : α → β → R.carrier) :
    listSum R (l₁.map (fun a => listSum R (l₂.map (fun b => f a b)))) =
    listSum R (l₂.map (fun b => listSum R (l₁.map (fun a => f a b)))) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, listSum]
    exact (listSum_map_zero R l₂ _ (fun _ _ => rfl)).symm
  | cons a as ih =>
    simp only [List.map_cons, listSum, ih, ← listSum_map_add]

/-- Part (1a): Multiplicativity of the Leibniz determinant on Mat R n. -/
theorem leibnizDet_mul (n : Nat) (R : CRing) (A B : Mat R n) :
    leibnizDet R (matMul R A B) = R.mul (leibnizDet R A) (leibnizDet R B) := by
  unfold leibnizDet matMul
  have hexp : listSum R ((allPerms n).map (fun π =>
      R.mul (permSign R π) (finProd R (fun i => finSum R (fun k => R.mul (A i k) (B k (π.toFun i))))))) =
    listSum R ((allPerms n).map (fun π =>
      listSum R ((allMaps n n).map (fun f =>
        R.mul (finProd R (fun i => A i (f i)))
              (R.mul (permSign R π) (finProd R (fun i => B (f i) (π.toFun i)))))))) := by
    apply listSum_map_congr
    intro π _
    rw [finProd_finSum, ← listSum_map_mul_left]
    apply listSum_map_congr
    intro f _
    rw [finProd_mul, mul_left_comm]
  rw [hexp, listSum_swap_comm]
  have hfactor : listSum R ((allMaps n n).map (fun f =>
      listSum R ((allPerms n).map (fun π =>
        R.mul (finProd R (fun i => A i (f i)))
              (R.mul (permSign R π) (finProd R (fun i => B (f i) (π.toFun i)))))))) =
    listSum R ((allMaps n n).map (fun f =>
      R.mul (finProd R (fun i => A i (f i)))
            (listSum R ((allPerms n).map (fun π =>
              R.mul (permSign R π) (finProd R (fun i => B (f i) (π.toFun i)))))))) := by
    apply listSum_map_congr
    intro f _
    exact listSum_map_mul_left R (allPerms n) _ _
  rw [hfactor, listSum_filter_partition R (allMaps n n) isInjFin]
  have hnoninj : listSum R (((allMaps n n).filter (fun f => !isInjFin f)).map (fun f =>
      R.mul (finProd R (fun i => A i (f i)))
            (listSum R ((allPerms n).map (fun π =>
              R.mul (permSign R π) (finProd R (fun i => B (f i) (π.toFun i)))))))) = R.zero := by
    apply listSum_map_zero
    intro f hf
    simp only [List.mem_filter, Bool.not_eq_true'] at hf
    rcases exists_collision_of_isInjFin_false f hf.2 with ⟨p, q, hpq, hfpq⟩
    rw [det_inner_noninj R B f p q hpq hfpq, mul_zero]
  rw [hnoninj, R.add_zero]
  rw [listSum_perm R ((allMaps_inj_perm n).map _), List.map_map]
  rw [← listSum_map_mul_right]
  apply listSum_map_congr
  intro σ _
  simp only [Function.comp_apply]
  rw [det_inner_perm R B σ]
  rw [mul_left_comm, ← R.mul_assoc]
  rfl

/-- Part (1b): Exact determinant of a monomial matrix. -/
theorem leibnizDet_monomialMat (n : Nat) (R : CRing) (σ : Perm n) (t : Fin n → UnitElem R) :
    leibnizDet R (monomialMat R σ t) =
    R.mul (permSign R σ) (finProd R (fun i => (t i).val)) := by
  unfold leibnizDet
  rw [listSum_single R (allPerms n) σ.symm _ (allPerms_nodup n) (allPerms_mem n σ.symm)]
  · rw [permSign_symm]
    congr 1
    have hprod : finProd R (fun i => monomialMat R σ t i (σ.symm.toFun i)) =
        finProd R (fun i => (t (σ.symm.toFun i)).val) := by
      apply finProd_congr R
      intro i
      simp only [monomialMat, Perm.symm, σ.right_inv, ↓reduceIte]
    rw [hprod]
    exact finProd_perm R σ.symm (fun j => (t j).val)
  · intro π _ hne
    have hex : ∃ i : Fin n, i ≠ σ.toFun (π.toFun i) := by
      -- Since π ≠ σ.symm, there is some i with π.toFun i ≠ σ.invFun i
      have hnot : ¬(∀ i, π.toFun i = σ.invFun i) := fun h => hne (Perm.ext h)
      have hall : (allFin n).all (fun i => decide (π.toFun i = σ.invFun i)) = false := by
        cases h : (allFin n).all (fun i => decide (π.toFun i = σ.invFun i))
        · rfl
        · exfalso; apply hnot; intro i
          exact of_decide_eq_true (List.all_eq_true.mp h i (allFin_mem n i))
      have hfind : ∃ i ∈ allFin n, decide (π.toFun i = σ.invFun i) = false := by
        have aux : ∀ l : List (Fin n), ∀ g : Fin n → Bool, l.all g = false → ∃ x ∈ l, g x = false := by
          intro l g
          induction l with
          | nil => intro hl; simp at hl
          | cons a as ih =>
            intro hl; simp only [List.all_cons, Bool.and_eq_false_iff] at hl
            rcases hl with ha | has
            · exact ⟨a, List.Mem.head _, ha⟩
            · rcases ih has with ⟨x, hx, hgx⟩; exact ⟨x, List.Mem.tail _ hx, hgx⟩
        exact aux (allFin n) _ hall
      rcases hfind with ⟨i, _, hi⟩
      rw [decide_eq_false_iff_not] at hi
      refine ⟨i, fun heq => hi ?_⟩
      have := congrArg σ.invFun heq
      rw [σ.left_inv] at this
      exact this.symm
    rcases hex with ⟨i, hi⟩
    have hz : finProd R (fun j => monomialMat R σ t j (π.toFun j)) = R.zero :=
      finProd_zero_of_exists R _ i (by simp [monomialMat, hi])
    rw [hz, mul_zero]

/-- Multiplication of monomial matrices matches the semidirect product formula. -/
private theorem monomialMat_mul (n : Nat) (R : CRing)
    (σ τ : Perm n) (t s : Fin n → UnitElem R) :
    matMul R (monomialMat R σ t) (monomialMat R τ s) =
    monomialMat R (Perm.comp σ τ) (NTSL.mulDiag t τ s) := by
  funext i j
  simp only [matMul, monomialMat, Perm.comp, NTSL.mulDiag, UnitElem.mul]
  have hcongr : finSum R (fun k =>
      R.mul (if i = σ.toFun k then (t k).val else R.zero)
            (if k = τ.toFun j then (s j).val else R.zero)) =
    finSum R (fun k =>
      if k = τ.toFun j then
        (if i = σ.toFun (τ.toFun j) then R.mul (t (τ.toFun j)).val (s j).val else R.zero)
      else R.zero) := by
    apply finSum_congr R
    intro k
    by_cases hk : k = τ.toFun j
    · subst hk
      by_cases hi : i = σ.toFun (τ.toFun j)
      · simp [hi]
      · simp [hi, zero_mul]
    · simp [hk, mul_zero]
  rw [hcongr, finSum_single]; rfl

/-- Part (1c): Closure and semidirect product law for N_T(SL_n)(R). -/
theorem ntsl_mul_closed (n : Nat) (R : CRing) (x y : NTSL n R) :
    InNTSL n R (matMul R (monomialMat R x.perm x.diag) (monomialMat R y.perm y.diag)) ∧
    matMul R (monomialMat R x.perm x.diag) (monomialMat R y.perm y.diag) =
      monomialMat R (Perm.comp x.perm y.perm) (NTSL.mulDiag x.diag y.perm y.diag) := by
  have hmul := monomialMat_mul n R x.perm y.perm x.diag y.diag
  refine ⟨⟨{
    perm := Perm.comp x.perm y.perm
    diag := NTSL.mulDiag x.diag y.perm y.diag
    det_cond := by
      rw [permSign_comp]
      have hprod : finProd R (fun i => (NTSL.mulDiag x.diag y.perm y.diag i).val) =
          R.mul (finProd R (fun i => (x.diag i).val)) (finProd R (fun i => (y.diag i).val)) := by
        simp only [NTSL.mulDiag, UnitElem.mul]
        rw [finProd_mul, finProd_perm R y.perm (fun j => (x.diag j).val)]
      rw [hprod, R.mul_assoc, mul_left_comm R (permSign R y.perm), ← R.mul_assoc,
          x.det_cond, R.one_mul, y.det_cond]
  }, hmul⟩, hmul⟩

/-- Part (1d): Surjectivity of N_T(SL_n)(R) -> S_n for all n >= 1. -/
theorem ntsl_surj_perm (n : Nat) (hn : 0 < n) (R : CRing) (σ : Perm n) :
    ∃ x : NTSL n R, x.perm = σ := by
  let sgnUnit : UnitElem R := {
    val := permSign R σ
    inv := permSign R σ
    mul_inv := permSign_mul_self R σ
    inv_mul := permSign_mul_self R σ
  }
  let oneUnit : UnitElem R := {
    val := R.one
    inv := R.one
    mul_inv := R.one_mul R.one
    inv_mul := R.one_mul R.one
  }
  let t : Fin n → UnitElem R := fun i => if i.val = 0 then sgnUnit else oneUnit
  have hprod : finProd R (fun i => (t i).val) = permSign R σ := by
    have haux : ∀ (m : Nat) (hm : 0 < m) (c : R.carrier),
        finProd R (fun i : Fin m => if i.val = 0 then c else R.one) = c := by
      intro m
      induction m with
      | zero => intro hm; omega
      | succ m ih =>
        intro _ c
        cases m with
        | zero =>
          simp only [finProd, Fin.last, ↓reduceIte, R.one_mul]
        | succ m' =>
          simp only [finProd]
          have hlast : (Fin.last (m' + 1)).val ≠ 0 := by simp [Fin.last]
          rw [if_neg hlast, R.mul_one]
          exact ih (Nat.succ_pos m') c
    rw [finProd_congr R (g := fun i : Fin n => if i.val = 0 then permSign R σ else R.one)
        (fun i => by by_cases hi : i.val = 0 <;> simp [t, hi, sgnUnit, oneUnit])]
    exact haux n hn (permSign R σ)
  exact ⟨{
    perm := σ
    diag := t
    det_cond := by rw [hprod, permSign_mul_self]
  }, rfl⟩

-- ============================================================================
-- Section D: Cech Descent & Factorization Criteria (Parts 2, 3, 4)
-- ============================================================================

private def mapUnit {R S : CRing} (φ : CRingHom R S) (u : UnitElem R) : UnitElem S where
  val := φ.toFun u.val
  inv := φ.toFun u.inv
  mul_inv := by rw [← φ.map_mul, u.mul_inv, φ.map_one]
  inv_mul := by rw [← φ.map_mul, u.inv_mul, φ.map_one]

private theorem mapMat_monomialMat {R S : CRing} (φ : CRingHom R S) {n : Nat}
    (σ : Perm n) (t : Fin n → UnitElem R) :
    mapMat φ (monomialMat R σ t) = monomialMat S σ (fun a => mapUnit φ (t a)) := by
  funext i j
  simp only [mapMat, monomialMat, mapUnit]
  by_cases h : i = σ.toFun j
  · simp [h]
  · simp [h, φ.map_zero]

private theorem monomialMat_eq_perm_diag {n : Nat} (R : CRing) (h10 : R.one ≠ R.zero)
    {σ τ : Perm n} {t s : Fin n → UnitElem R}
    (heq : monomialMat R σ t = monomialMat R τ s) :
    (∀ a, σ.toFun a = τ.toFun a) ∧ (∀ a, (t a).val = (s a).val) := by
  have hperm : ∀ a, σ.toFun a = τ.toFun a := by
    intro a
    by_cases h : σ.toFun a = τ.toFun a
    · exact h
    · exfalso
      have hentry := congrFun (congrFun heq (σ.toFun a)) a
      simp only [monomialMat, ↓reduceIte, if_neg h] at hentry
      have hmul := congrArg (fun x => R.mul x (t a).inv) hentry
      rw [(t a).mul_inv, zero_mul] at hmul
      exact h10 hmul
  refine ⟨hperm, fun a => ?_⟩
  have hentry := congrFun (congrFun heq (σ.toFun a)) a
  simp only [monomialMat, hperm a, ↓reduceIte] at hentry
  exact hentry

private theorem monomialMat_eq_diag_always {n : Nat} (R : CRing)
    {σ τ : Perm n} {t s : Fin n → UnitElem R}
    (heq : monomialMat R σ t = monomialMat R τ s) (a : Fin n) :
    (t a).val = (s a).val := by
  by_cases h : σ.toFun a = τ.toFun a
  · have hentry := congrFun (congrFun heq (σ.toFun a)) a
    simp only [monomialMat, h, ↓reduceIte] at hentry
    exact hentry
  · have hentry := congrFun (congrFun heq (σ.toFun a)) a
    simp only [monomialMat, ↓reduceIte, if_neg h] at hentry
    have hmul := congrArg (fun x => R.mul x (t a).inv) hentry
    rw [(t a).mul_inv, zero_mul] at hmul
    exact eq_of_one_eq_zero R hmul _ _

private theorem matOne_eq_monomialMat (R : CRing) (n : Nat) :
    matOne R n = monomialMat R (Perm.id n) (fun _ => {
      val := R.one, inv := R.one, mul_inv := R.one_mul R.one, inv_mul := R.one_mul R.one
    }) := by
  funext i j
  by_cases h : i = j <;> simp [matOne, monomialMat, Perm.id, h]

private theorem diagMat_eq_monomialMat (R : CRing) {n : Nat} (t : Fin n → UnitElem R) :
    diagMat R (fun a => (t a).val) = monomialMat R (Perm.id n) t := by
  funext i j
  by_cases h : i = j <;> simp [diagMat, monomialMat, Perm.id, h]

/-- Part (2): Main factorization criterion for X -> B SL_n through B N_T(SL_n). -/
theorem factorization_BNTSL (C : CechCover) (n : Nat) (g : SLCocycle C n) :
    FactorsThroughBNTSL C n g ↔
      ∃ (E : EtaleCoverLineBundle C n),
        HasCompatibleOrientation C n E ∧
        ∃ g' : SLCocycle C n, SLCohomologous C n g g' ∧ IsPushforwardOf C n g' E := by
  constructor
  · rintro ⟨g', m, hcoh, hlift⟩
    let E : EtaleCoverLineBundle C n := {
      coverPerm := fun i j => (m i j).perm
      cover_cocycle := fun i j k h10 => by
        have hcoc := g'.cocycle i j k
        rw [hlift i j, hlift j k, hlift i k,
            mapMat_monomialMat, mapMat_monomialMat, mapMat_monomialMat,
            monomialMat_mul] at hcoc
        exact (monomialMat_eq_perm_diag (C.O3 i j k) h10 hcoc).1
      cover_diag := fun i h10 => by
        have hdiag := g'.diag_id i
        rw [hlift i i, mapMat_monomialMat, matOne_eq_monomialMat] at hdiag
        exact (monomialMat_eq_perm_diag (C.O1 i) h10 hdiag).1
      lineTrans := fun i j => (m i j).diag
      line_cocycle := fun i j k a => by
        have hcoc := g'.cocycle i j k
        rw [hlift i j, hlift j k, hlift i k,
            mapMat_monomialMat, mapMat_monomialMat, mapMat_monomialMat,
            monomialMat_mul] at hcoc
        exact monomialMat_eq_diag_always (C.O3 i j k) hcoc a
      line_diag := fun i a => by
        have hdiag := g'.diag_id i
        rw [hlift i i, mapMat_monomialMat, matOne_eq_monomialMat] at hdiag
        exact monomialMat_eq_diag_always (C.O1 i) hdiag a
    }
    exact ⟨E, fun i j => (m i j).det_cond, g', hcoh, hlift⟩
  · rintro ⟨E, hori, g', hcoh, hpush⟩
    exact ⟨g', fun i j => ⟨E.coverPerm i j, E.lineTrans i j, hori i j⟩, hcoh, hpush⟩

/-- Part (3): Torus specialization for X -> B T(SL_n). -/
theorem factorization_BTSL (C : CechCover) (n : Nat) (g : SLCocycle C n) :
    (FactorsThroughBTSL C n g ↔
      ∃ (E : EtaleCoverLineBundle C n),
        (∀ i j a, (E.coverPerm i j).toFun a = a) ∧
        HasCompatibleOrientation C n E ∧
        ∃ g' : SLCocycle C n, SLCohomologous C n g g' ∧ IsPushforwardOf C n g' E) ∧
    (FactorsThroughBTSL C n g → FactorsThroughBNTSL C n g) := by
  have hiff : FactorsThroughBTSL C n g ↔
      ∃ (E : EtaleCoverLineBundle C n),
        (∀ i j a, (E.coverPerm i j).toFun a = a) ∧
        HasCompatibleOrientation C n E ∧
        ∃ g' : SLCocycle C n, SLCohomologous C n g g' ∧ IsPushforwardOf C n g' E := by
    constructor
    · rintro ⟨g', t, hcoh, hlift⟩
      have hlift' : ∀ i j, (g'.trans i j).toGL.mat =
          monomialMat (C.O2 i j) (Perm.id n) (t i j).diag := fun i j => by
        rw [hlift i j, diagMat_eq_monomialMat]
      let E : EtaleCoverLineBundle C n := {
        coverPerm := fun _ _ => Perm.id n
        cover_cocycle := fun _ _ _ _ _ => rfl
        cover_diag := fun _ _ _ => rfl
        lineTrans := fun i j => (t i j).diag
        line_cocycle := fun i j k a => by
          have hcoc := g'.cocycle i j k
          rw [hlift' i j, hlift' j k, hlift' i k,
              mapMat_monomialMat, mapMat_monomialMat, mapMat_monomialMat,
              monomialMat_mul] at hcoc
          exact monomialMat_eq_diag_always (C.O3 i j k) hcoc a
        line_diag := fun i a => by
          have hdiag := g'.diag_id i
          rw [hlift' i i, mapMat_monomialMat, matOne_eq_monomialMat] at hdiag
          exact monomialMat_eq_diag_always (C.O1 i) hdiag a
      }
      refine ⟨E, fun _ _ _ => rfl, ?_, g', hcoh, hlift'⟩
      intro i j
      simp only [discriminantCocycle, normCocycle, E, permSign_id]
      rw [(C.O2 i j).one_mul]
      exact (t i j).det_cond
    · rintro ⟨E, htriv, hori, g', hcoh, hpush⟩
      have hperm_eq : ∀ i j, E.coverPerm i j = Perm.id n :=
        fun i j => Perm.ext (htriv i j)
      refine ⟨g', fun i j => {
        diag := E.lineTrans i j
        det_cond := by
          have h := hori i j
          simp only [discriminantCocycle, normCocycle, hperm_eq i j, permSign_id] at h
          rw [(C.O2 i j).one_mul] at h
          exact h
      }, hcoh, ?_⟩
      intro i j
      rw [hpush i j, hperm_eq i j, diagMat_eq_monomialMat]
  refine ⟨hiff, fun h => ?_⟩
  rcases hiff.mp h with ⟨E, _, hori, g', hcoh, hpush⟩
  exact (factorization_BNTSL C n g).mpr ⟨E, hori, g', hcoh, hpush⟩

-- ============================================================================
-- Section E: Strict Separation B T(SL_2) < B N_T(SL_2) < B SL_2 on S^1
-- ============================================================================

private theorem matMul_assoc (R : CRing) {n : Nat} (A B C : Mat R n) :
    matMul R (matMul R A B) C = matMul R A (matMul R B C) := by
  funext i j
  simp only [matMul]
  have h1 : finSum R (fun k => R.mul (finSum R (fun l => R.mul (A i l) (B l k))) (C k j)) =
      finSum R (fun k => finSum R (fun l => R.mul (R.mul (A i l) (B l k)) (C k j))) :=
    finSum_congr R (fun k => (finSum_mul_right R _ _).symm)
  have h2 : finSum R (fun l => R.mul (A i l) (finSum R (fun k => R.mul (B l k) (C k j)))) =
      finSum R (fun l => finSum R (fun k => R.mul (A i l) (R.mul (B l k) (C k j)))) :=
    finSum_congr R (fun l => (finSum_mul_left R _ _).symm)
  rw [h1, h2, finSum_swap]
  exact finSum_congr R (fun l => finSum_congr R (fun k => R.mul_assoc _ _ _))

private theorem matMul_one_left (R : CRing) {n : Nat} (A : Mat R n) :
    matMul R (matOne R n) A = A := by
  funext i j
  simp only [matMul, matOne]
  have hcongr : finSum R (fun k => R.mul (if i = k then R.one else R.zero) (A k j)) =
      finSum R (fun k => if k = i then A i j else R.zero) := by
    apply finSum_congr R
    intro k
    by_cases h : k = i
    · subst h; simp [R.one_mul]
    · have h' : i ≠ k := Ne.symm h
      simp [h, h', zero_mul]
  rw [hcongr, finSum_single]

private theorem matMul_one_right (R : CRing) {n : Nat} (A : Mat R n) :
    matMul R A (matOne R n) = A := by
  funext i j
  simp only [matMul, matOne]
  have hcongr : finSum R (fun k => R.mul (A i k) (if k = j then R.one else R.zero)) =
      finSum R (fun k => if k = j then A i j else R.zero) := by
    apply finSum_congr R
    intro k
    by_cases h : k = j
    · subst h; simp [R.mul_one]
    · simp [h, mul_zero]
  rw [hcongr, finSum_single]

private def matTrace (R : CRing) {n : Nat} (A : Mat R n) : R.carrier :=
  finSum R (fun i => A i i)

private theorem matTrace_mul_comm (R : CRing) {n : Nat} (A B : Mat R n) :
    matTrace R (matMul R A B) = matTrace R (matMul R B A) := by
  unfold matTrace matMul
  rw [finSum_swap]
  exact finSum_congr R (fun k => finSum_congr R (fun i => R.mul_comm _ _))

private theorem matTrace_conj (R : CRing) {n : Nat} (H : GL n R) (M : Mat R n) :
    matTrace R (matMul R (matMul R H.mat M) H.inv) = matTrace R M := by
  rw [matTrace_mul_comm, ← matMul_assoc, H.inv_mul, matMul_one_left]

private theorem leibnizDet_matOne (R : CRing) (n : Nat) :
    leibnizDet R (matOne R n) = R.one := by
  rw [matOne_eq_monomialMat, leibnizDet_monomialMat, permSign_id, finProd_one, R.one_mul]

private def slOne (n : Nat) (R : CRing) : SL n R where
  toGL := {
    mat := matOne R n
    inv := matOne R n
    mul_inv := matMul_one_left R (matOne R n)
    inv_mul := matMul_one_left R (matOne R n)
  }
  det_eq_one := leibnizDet_matOne R n

private def slInv {n : Nat} {R : CRing} (A : SL n R) : SL n R where
  toGL := {
    mat := A.toGL.inv
    inv := A.toGL.mat
    mul_inv := A.toGL.inv_mul
    inv_mul := A.toGL.mul_inv
  }
  det_eq_one := by
    have h := leibnizDet_mul n R A.toGL.mat A.toGL.inv
    rw [A.toGL.mul_inv, leibnizDet_matOne, A.det_eq_one, R.one_mul] at h
    exact h.symm

-- Helper for case analysis on Fin 2 and Fin 3
private theorem fin2_forall (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ i : Fin 2, P i := by
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | n + 2 => omega

private theorem fin3_forall (P : Fin 3 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i := by
  rintro ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | n + 3 => omega

-- Build an SL_2(Z) cocycle on circleCechCover with monodromy M on (0, 2)
private def circleTrans (M : SL 2 intRing) (i j : Fin 3) : SL 2 intRing :=
  if i.val = 0 ∧ j.val = 2 then M
  else if i.val = 2 ∧ j.val = 0 then slInv M
  else slOne 2 intRing

private def circleCocycleOf (M : SL 2 intRing) : SLCocycle circleCechCover 2 where
  trans := fun i j => circleTrans M i j
  cocycle := fun (i j k : Fin 3) => by
    by_cases h : i = j ∨ j = k ∨ i = k
    · have hbase : matMul intRing (circleTrans M i j).toGL.mat (circleTrans M j k).toGL.mat =
          (circleTrans M i k).toGL.mat := by
        rcases h with rfl | rfl | rfl
        · have h1 : ¬(i.val = 0 ∧ i.val = 2) := by omega
          have h2 : ¬(i.val = 2 ∧ i.val = 0) := by omega
          simp only [circleTrans, h1, h2, ↓reduceIte, slOne, matMul_one_left]
        · have h1 : ¬(j.val = 0 ∧ j.val = 2) := by omega
          have h2 : ¬(j.val = 2 ∧ j.val = 0) := by omega
          simp only [circleTrans, h1, h2, ↓reduceIte, slOne, matMul_one_right]
        · have h1 : ¬(i.val = 0 ∧ i.val = 2) := by omega
          have h2 : ¬(i.val = 2 ∧ i.val = 0) := by omega
          simp only [circleTrans, h1, h2, ↓reduceIte]
          by_cases hab : i.val = 0 ∧ j.val = 2
          · have hba : ¬(j.val = 0 ∧ i.val = 2) := by omega
            have hba2 : j.val = 2 ∧ i.val = 0 := ⟨hab.2, hab.1⟩
            simp only [if_pos hab, if_neg hba, if_pos hba2, slInv, slOne, M.toGL.mul_inv]
          · by_cases hab2 : i.val = 2 ∧ j.val = 0
            · have hba : j.val = 0 ∧ i.val = 2 := ⟨hab2.2, hab2.1⟩
              simp only [if_neg hab, if_pos hab2, if_pos hba, slInv, slOne, M.toGL.inv_mul]
            · have hba1 : ¬(j.val = 0 ∧ i.val = 2) := fun ⟨hj, hi⟩ => hab2 ⟨hi, hj⟩
              have hba2 : ¬(j.val = 2 ∧ i.val = 0) := fun ⟨hj, hi⟩ => hab ⟨hi, hj⟩
              simp only [hab, hab2, hba1, hba2, ↓reduceIte, slOne, matMul_one_left]
      have hcast : ∀ (P : Prop) [inst : Decidable P] (hp : P),
          matMul (if P then intRing else zeroRing)
            (mapMat (by rw [if_pos hp]; exact CRingHom.id intRing) (circleTrans M i j).toGL.mat)
            (mapMat (by rw [if_pos hp]; exact CRingHom.id intRing) (circleTrans M j k).toGL.mat) =
          mapMat (by rw [if_pos hp]; exact CRingHom.id intRing) (circleTrans M i k).toGL.mat := by
        intro P inst hp
        cases inst with
        | isFalse hnp => exact absurd hp hnp
        | isTrue _ => exact hbase
      simp only [circleCechCover, h, ↓reduceDIte]
      exact hcast (i = j ∨ j = k ∨ i = k) h
    · funext a b
      have ho3 : circleCechCover.O3 i j k = zeroRing := by simp [circleCechCover, h]
      exact eq_of_one_eq_zero (circleCechCover.O3 i j k) (by rw [ho3]; rfl) _ _
  diag_id := fun (i : Fin 3) => by
    have h1 : ¬(i.val = 0 ∧ i.val = 2) := by omega
    have h2 : ¬(i.val = 2 ∧ i.val = 0) := by omega
    funext a b
    simp only [circleCechCover, circleTrans, mapMat, CRingHom.id, h1, h2, ↓reduceIte, slOne]

private theorem circle_monodromy_conj (M : SL 2 intRing) (g' : SLCocycle circleCechCover 2)
    (hcoh : SLCohomologous circleCechCover 2 (circleCocycleOf M) g') :
    ∃ H : SL 2 intRing,
      matMul intRing (matMul intRing H.toGL.mat M.toGL.mat) H.toGL.inv =
      matMul intRing
        (matMul intRing (g'.trans (⟨0, by decide⟩ : circleCechCover.Idx) (⟨1, by decide⟩ : circleCechCover.Idx)).toGL.inv
                        (g'.trans (⟨0, by decide⟩ : circleCechCover.Idx) (⟨2, by decide⟩ : circleCechCover.Idx)).toGL.mat)
        (g'.trans (⟨1, by decide⟩ : circleCechCover.Idx) (⟨2, by decide⟩ : circleCechCover.Idx)).toGL.inv := by
  rcases hcoh with ⟨h, hh⟩
  let i0 : circleCechCover.Idx := (⟨0, by decide⟩ : Fin 3)
  let i1 : circleCechCover.Idx := (⟨1, by decide⟩ : Fin 3)
  let i2 : circleCechCover.Idx := (⟨2, by decide⟩ : Fin 3)
  let H0 : SL 2 intRing := h i0
  let H1 : SL 2 intRing := h i1
  let H2 : SL 2 intRing := h i2
  let G01 : SL 2 intRing := g'.trans i0 i1
  let G02 : SL 2 intRing := g'.trans i0 i2
  let G12 : SL 2 intRing := g'.trans i1 i2
  have h01 : H0.toGL.mat = matMul intRing G01.toGL.mat H1.toGL.mat := by
    have := hh i0 i1
    change matMul intRing H0.toGL.mat (matOne intRing 2) =
      matMul intRing G01.toGL.mat H1.toGL.mat at this
    rw [matMul_one_right] at this
    exact this
  have h12 : H1.toGL.mat = matMul intRing G12.toGL.mat H2.toGL.mat := by
    have := hh i1 i2
    change matMul intRing H1.toGL.mat (matOne intRing 2) =
      matMul intRing G12.toGL.mat H2.toGL.mat at this
    rw [matMul_one_right] at this
    exact this
  have h02 : matMul intRing H0.toGL.mat M.toGL.mat =
      matMul intRing G02.toGL.mat H2.toGL.mat := hh i0 i2
  have e01 : matMul intRing G01.toGL.inv H0.toGL.mat = H1.toGL.mat := by
    have := congrArg (matMul intRing G01.toGL.inv) h01
    rw [← matMul_assoc, G01.toGL.inv_mul, matMul_one_left] at this
    exact this
  have e12 : matMul intRing H2.toGL.mat H1.toGL.inv = G12.toGL.inv := by
    have step1 := congrArg (matMul intRing G12.toGL.inv) h12
    rw [← matMul_assoc, G12.toGL.inv_mul, matMul_one_left] at step1
    have step2 := congrArg (fun X => matMul intRing X H1.toGL.inv) step1
    rw [matMul_assoc, H1.toGL.mul_inv, matMul_one_right] at step2
    exact step2.symm
  refine ⟨H1, ?_⟩
  change matMul intRing (matMul intRing H1.toGL.mat M.toGL.mat) H1.toGL.inv =
    matMul intRing (matMul intRing G01.toGL.inv G02.toGL.mat) G12.toGL.inv
  rw [← e01, matMul_assoc, matMul_assoc, ← matMul_assoc intRing H0.toGL.mat,
      h02, matMul_assoc, e12, ← matMul_assoc]

-- Concrete 2x2 matrices J and U over intRing
private def mat2 (a b c d : Int) : Mat intRing 2 :=
  fun i j =>
    if i.val = 0 then (if j.val = 0 then a else b)
    else (if j.val = 0 then c else d)

private def asInt (x : intRing.carrier) : Int := x

private theorem leibnizDet_mat2 (a b c d : Int) :
    leibnizDet intRing (mat2 a b c d) = a * d - b * c := by
  have h : asInt (leibnizDet intRing (mat2 a b c d)) =
      (-1 : Int) * (1 * b * c) + (1 * (1 * a * d) + 0) := rfl
  change asInt (leibnizDet intRing (mat2 a b c d)) = a * d - b * c
  rw [h]
  simp only [Int.one_mul, Int.add_zero]
  omega

private def matJ : SL 2 intRing where
  toGL := {
    mat := mat2 0 (-1) 1 0
    inv := mat2 0 1 (-1) 0
    mul_inv := by
      funext i j
      exact fin2_forall (fun i => ∀ j, matMul intRing (mat2 0 (-1) 1 0) (mat2 0 1 (-1) 0) i j = matOne intRing 2 i j)
        (fin2_forall _ rfl rfl) (fin2_forall _ rfl rfl) i j
    inv_mul := by
      funext i j
      exact fin2_forall (fun i => ∀ j, matMul intRing (mat2 0 1 (-1) 0) (mat2 0 (-1) 1 0) i j = matOne intRing 2 i j)
        (fin2_forall _ rfl rfl) (fin2_forall _ rfl rfl) i j
  }
  det_eq_one := by
    rw [leibnizDet_mat2]; rfl

private def matU : SL 2 intRing where
  toGL := {
    mat := mat2 1 1 0 1
    inv := mat2 1 (-1) 0 1
    mul_inv := by
      funext i j
      exact fin2_forall (fun i => ∀ j, matMul intRing (mat2 1 1 0 1) (mat2 1 (-1) 0 1) i j = matOne intRing 2 i j)
        (fin2_forall _ rfl rfl) (fin2_forall _ rfl rfl) i j
    inv_mul := by
      funext i j
      exact fin2_forall (fun i => ∀ j, matMul intRing (mat2 1 (-1) 0 1) (mat2 1 1 0 1) i j = matOne intRing 2 i j)
        (fin2_forall _ rfl rfl) (fin2_forall _ rfl rfl) i j
  }
  det_eq_one := by
    rw [leibnizDet_mat2]; rfl

private theorem int_unit_cases (u : UnitElem intRing) : asInt u.val = 1 ∨ asInt u.val = -1 := by
  let a : Int := asInt u.val
  let b : Int := asInt u.inv
  have h : a * b = 1 := u.mul_inv
  have ha_ge : a ≥ -1 := by
    by_cases hlt : a ≤ -2
    · exfalso
      have hpos : -a ≥ 2 := by omega
      by_cases hb : -b ≤ 0
      · have : (-a) * (-b) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hb
        have heq : (-a) * (-b) = a * b := Int.neg_mul_neg a b
        omega
      · have hb1 : -b ≥ 1 := by omega
        have : (-a) * (-b) ≥ 2 * 1 := Int.mul_le_mul hpos hb1 (by omega) (by omega)
        have heq : (-a) * (-b) = a * b := Int.neg_mul_neg a b
        omega
    · omega
  have ha_le : a ≤ 1 := by
    by_cases hgt : a ≥ 2
    · exfalso
      by_cases hb : b ≤ 0
      · have : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hb
        omega
      · have hb1 : b ≥ 1 := by omega
        have : a * b ≥ 2 * 1 := Int.mul_le_mul hgt hb1 (by omega) (by omega)
        omega
    · omega
  have ha_ne0 : a ≠ 0 := fun hz => by rw [hz] at h; omega
  change a = 1 ∨ a = -1
  omega

private theorem slCohomologous_refl (C : CechCover) (n : Nat) (g : SLCocycle C n) :
    SLCohomologous C n g g := by
  refine ⟨fun i => slOne n (C.O1 i), fun i j => ?_⟩
  have hmapL : mapMat (C.resL i j) (matOne (C.O1 i) n) = matOne (C.O2 i j) n := by
    funext a b; simp only [mapMat, matOne]
    by_cases h : a = b
    · simp [h, (C.resL i j).map_one]
    · simp [h, (C.resL i j).map_zero]
  have hmapR : mapMat (C.resR i j) (matOne (C.O1 j) n) = matOne (C.O2 i j) n := by
    funext a b; simp only [mapMat, matOne]
    by_cases h : a = b
    · simp [h, (C.resR i j).map_one]
    · simp [h, (C.resR i j).map_zero]
  simp only [slOne]
  rw [hmapL, hmapR, matMul_one_left, matMul_one_right]

private theorem inv_of_monomialMat {n : Nat} {R : CRing} (A : GL n R) (σ : Perm n)
    (t : Fin n → UnitElem R) (hA : A.mat = monomialMat R σ t) :
    A.inv = monomialMat R σ.symm (fun i => {
      val := (t (σ.invFun i)).inv
      inv := (t (σ.invFun i)).val
      mul_inv := (t (σ.invFun i)).inv_mul
      inv_mul := (t (σ.invFun i)).mul_inv
    }) := by
  let B := monomialMat R σ.symm (fun i => {
    val := (t (σ.invFun i)).inv
    inv := (t (σ.invFun i)).val
    mul_inv := (t (σ.invFun i)).inv_mul
    inv_mul := (t (σ.invFun i)).mul_inv
  })
  have hAB : matMul R A.mat B = matOne R n := by
    rw [hA, monomialMat_mul]
    funext i j
    simp only [monomialMat, Perm.comp, Perm.symm, σ.right_inv, NTSL.mulDiag,
      UnitElem.mul, matOne]
    by_cases h : i = j
    · subst h; simp [(t _).mul_inv]
    · simp [h]
  have h1 := congrArg (matMul R A.inv) hAB
  rw [← matMul_assoc, A.inv_mul, matMul_one_left, matMul_one_right] at h1
  exact h1.symm

private theorem inv_of_diagMat {n : Nat} {R : CRing} (A : GL n R)
    (t : Fin n → UnitElem R) (hA : A.mat = diagMat R (fun i => (t i).val)) :
    A.inv = diagMat R (fun i => (t i).inv) := by
  rw [diagMat_eq_monomialMat] at hA
  have h := inv_of_monomialMat A (Perm.id n) t hA
  rw [h]
  funext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [monomialMat, diagMat, Perm.symm, Perm.id, hij]

private theorem diagMat_mul {n : Nat} (R : CRing) (t s : Fin n → UnitElem R) :
    matMul R (diagMat R (fun i => (t i).val)) (diagMat R (fun i => (s i).val)) =
    diagMat R (fun i => (UnitElem.mul (t i) (s i)).val) := by
  rw [diagMat_eq_monomialMat, diagMat_eq_monomialMat, monomialMat_mul, diagMat_eq_monomialMat]
  rfl

/-- Part (5a): J defines a bundle factoring through B N_T(SL_2) but not B T(SL_2). -/
theorem sep_BNTSL_not_BTSL :
    ∃ g_mon : SLCocycle circleCechCover 2,
      FactorsThroughBNTSL circleCechCover 2 g_mon ∧
      ¬ FactorsThroughBTSL circleCechCover 2 g_mon := by
  let g_mon := circleCocycleOf matJ
  refine ⟨g_mon, ?_, ?_⟩
  · let swap01 : Perm 2 := swapPerm ⟨0, by decide⟩ ⟨1, by decide⟩
    let u1 : UnitElem intRing := ⟨(1 : Int), (1 : Int), rfl, rfl⟩
    let um1 : UnitElem intRing := ⟨(-1 : Int), (-1 : Int), rfl, rfl⟩
    let ntslJ : NTSL 2 intRing := {
      perm := swap01
      diag := fun i => if i.val = 0 then u1 else um1
      det_cond := rfl
    }
    let ntslJinv : NTSL 2 intRing := {
      perm := swap01
      diag := fun i => if i.val = 0 then um1 else u1
      det_cond := rfl
    }
    let ntslOne : NTSL 2 intRing := {
      perm := Perm.id 2
      diag := fun _ => u1
      det_cond := rfl
    }
    let ntslMap : Fin 3 → Fin 3 → NTSL 2 intRing := fun i j =>
      if i.val = 0 ∧ j.val = 2 then ntslJ
      else if i.val = 2 ∧ j.val = 0 then ntslJinv
      else ntslOne
    refine ⟨g_mon, fun i j => ntslMap i j, slCohomologous_refl _ _ _, ?_⟩
    intro (i : Fin 3) (j : Fin 3)
    funext a b
    by_cases h1 : i.val = 0 ∧ j.val = 2
    · change (circleTrans matJ i j).toGL.mat a b =
        monomialMat intRing (ntslMap i j).perm (ntslMap i j).diag a b
      simp only [circleTrans, ntslMap, if_pos h1]
      exact fin2_forall (fun a => ∀ b, matJ.toGL.mat a b =
          monomialMat intRing ntslJ.perm ntslJ.diag a b)
        (fin2_forall _ rfl rfl) (fin2_forall _ rfl rfl) a b
    · by_cases h2 : i.val = 2 ∧ j.val = 0
      · change (circleTrans matJ i j).toGL.mat a b =
          monomialMat intRing (ntslMap i j).perm (ntslMap i j).diag a b
        simp only [circleTrans, ntslMap, if_neg h1, if_pos h2]
        exact fin2_forall (fun a => ∀ b, (slInv matJ).toGL.mat a b =
            monomialMat intRing ntslJinv.perm ntslJinv.diag a b)
          (fin2_forall _ rfl rfl) (fin2_forall _ rfl rfl) a b
      · change (circleTrans matJ i j).toGL.mat a b =
          monomialMat intRing (ntslMap i j).perm (ntslMap i j).diag a b
        simp only [circleTrans, ntslMap, if_neg h1, if_neg h2, slOne]
        exact fin2_forall (fun a => ∀ b, matOne intRing 2 a b =
            monomialMat intRing ntslOne.perm ntslOne.diag a b)
          (fin2_forall _ rfl rfl) (fin2_forall _ rfl rfl) a b
  · rintro ⟨g', t, hcoh, hlift⟩
    rcases circle_monodromy_conj matJ g' hcoh with ⟨H, hconj⟩
    have htr := congrArg (matTrace intRing) hconj
    rw [matTrace_conj intRing H.toGL matJ.toGL.mat] at htr
    have htrJ : matTrace intRing matJ.toGL.mat = (0 : Int) := rfl
    rw [htrJ] at htr
    let i0 : circleCechCover.Idx := (⟨0, by decide⟩ : Fin 3)
    let i1 : circleCechCover.Idx := (⟨1, by decide⟩ : Fin 3)
    let i2 : circleCechCover.Idx := (⟨2, by decide⟩ : Fin 3)
    let t01 : TSL 2 intRing := t i0 i1
    let t02 : TSL 2 intRing := t i0 i2
    let t12 : TSL 2 intRing := t i1 i2
    have h01_inv : (g'.trans i0 i1).toGL.inv = diagMat intRing (fun a => (t01.diag a).inv) :=
      inv_of_diagMat (R := intRing) (g'.trans i0 i1).toGL t01.diag (hlift i0 i1)
    have h12_inv : (g'.trans i1 i2).toGL.inv = diagMat intRing (fun a => (t12.diag a).inv) :=
      inv_of_diagMat (R := intRing) (g'.trans i1 i2).toGL t12.diag (hlift i1 i2)
    let u01 : Fin 2 → UnitElem intRing := fun a => {
      val := (t01.diag a).inv, inv := (t01.diag a).val
      mul_inv := (t01.diag a).inv_mul, inv_mul := (t01.diag a).mul_inv
    }
    let u12 : Fin 2 → UnitElem intRing := fun a => {
      val := (t12.diag a).inv, inv := (t12.diag a).val
      mul_inv := (t12.diag a).inv_mul, inv_mul := (t12.diag a).mul_inv
    }
    let uProd : Fin 2 → UnitElem intRing := fun a =>
      UnitElem.mul (UnitElem.mul (u01 a) (t02.diag a)) (u12 a)
    have hprod_mat : matMul intRing
        (matMul intRing (g'.trans i0 i1).toGL.inv (g'.trans i0 i2).toGL.mat)
        (g'.trans i1 i2).toGL.inv =
        diagMat intRing (fun a => (uProd a).val) := by
      have h02_mat : (g'.trans i0 i2).toGL.mat = diagMat intRing (fun a => (t02.diag a).val) := hlift i0 i2
      rw [h01_inv, h02_mat, h12_inv]
      change matMul intRing
        (matMul intRing (diagMat intRing (fun a => (u01 a).val))
                        (diagMat intRing (fun a => (t02.diag a).val)))
        (diagMat intRing (fun a => (u12 a).val)) = _
      rw [diagMat_mul, diagMat_mul]
    rw [hprod_mat] at htr
    have htr2 : asInt (uProd ⟨0, by decide⟩).val + asInt (uProd ⟨1, by decide⟩).val = 0 := by
      have h0 : (0 : Int) + asInt (uProd ⟨0, by decide⟩).val + asInt (uProd ⟨1, by decide⟩).val = 0 := htr.symm
      omega
    have hdet : leibnizDet intRing (diagMat intRing (fun a => (uProd a).val)) = (1 : Int) := by
      rw [← hprod_mat, ← hconj, leibnizDet_mul, leibnizDet_mul, H.det_eq_one, matJ.det_eq_one]
      have hHinv : leibnizDet intRing H.toGL.inv = (1 : Int) := (slInv H).det_eq_one
      rw [hHinv]; rfl
    rw [diagMat_eq_monomialMat, leibnizDet_monomialMat, permSign_id] at hdet
    have hdet2 : asInt (uProd ⟨0, by decide⟩).val * asInt (uProd ⟨1, by decide⟩).val = 1 := by
      have h0 : (1 : Int) * ((1 : Int) * asInt (uProd ⟨0, by decide⟩).val * asInt (uProd ⟨1, by decide⟩).val) = 1 := hdet
      simp only [Int.one_mul] at h0
      exact h0
    rcases int_unit_cases (uProd ⟨0, by decide⟩) with h1 | h1 <;>
    rcases int_unit_cases (uProd ⟨1, by decide⟩) with h2 | h2 <;>
    rw [h1, h2] at hdet2 htr2 <;> omega

/-- Part (5b): Unipotent U = [[1,1],[0,1]] does not factor through B N_T(SL_2). -/
theorem sep_SL2_not_BNTSL :
    ∃ g_unip : SLCocycle circleCechCover 2,
      ¬ FactorsThroughBNTSL circleCechCover 2 g_unip := by
  refine ⟨circleCocycleOf matU, ?_⟩
  rintro ⟨g', m, hcoh, hlift⟩
  rcases circle_monodromy_conj matU g' hcoh with ⟨H, hconj⟩
  let i0 : circleCechCover.Idx := (⟨0, by decide⟩ : Fin 3)
  let i1 : circleCechCover.Idx := (⟨1, by decide⟩ : Fin 3)
  let i2 : circleCechCover.Idx := (⟨2, by decide⟩ : Fin 3)
  let m01 : NTSL 2 intRing := m i0 i1
  let m02 : NTSL 2 intRing := m i0 i2
  let m12 : NTSL 2 intRing := m i1 i2
  have h01_inv : (g'.trans i0 i1).toGL.inv =
      monomialMat intRing m01.perm.symm (fun i => {
        val := (m01.diag (m01.perm.invFun i)).inv
        inv := (m01.diag (m01.perm.invFun i)).val
        mul_inv := (m01.diag _).inv_mul
        inv_mul := (m01.diag _).mul_inv }) :=
    inv_of_monomialMat (R := intRing) (g'.trans i0 i1).toGL m01.perm m01.diag (hlift i0 i1)
  have h12_inv : (g'.trans i1 i2).toGL.inv =
      monomialMat intRing m12.perm.symm (fun i => {
        val := (m12.diag (m12.perm.invFun i)).inv
        inv := (m12.diag (m12.perm.invFun i)).val
        mul_inv := (m12.diag _).inv_mul
        inv_mul := (m12.diag _).mul_inv }) :=
    inv_of_monomialMat (R := intRing) (g'.trans i1 i2).toGL m12.perm m12.diag (hlift i1 i2)
  have h02_mat : (g'.trans i0 i2).toGL.mat = monomialMat intRing m02.perm m02.diag := hlift i0 i2
  rw [h01_inv, h02_mat, h12_inv, monomialMat_mul, monomialMat_mul] at hconj
  let σ : Perm 2 := Perm.comp (Perm.comp m01.perm.symm m02.perm) m12.perm.symm
  let t : Fin 2 → UnitElem intRing := NTSL.mulDiag
    (NTSL.mulDiag (fun i => {
        val := (m01.diag (m01.perm.invFun i)).inv
        inv := (m01.diag (m01.perm.invFun i)).val
        mul_inv := (m01.diag _).inv_mul
        inv_mul := (m01.diag _).mul_inv })
      m02.perm m02.diag)
    m12.perm.symm
    (fun i => {
        val := (m12.diag (m12.perm.invFun i)).inv
        inv := (m12.diag (m12.perm.invFun i)).val
        mul_inv := (m12.diag _).inv_mul
        inv_mul := (m12.diag _).mul_inv })
  have hconj' : matMul intRing (matMul intRing H.toGL.mat matU.toGL.mat) H.toGL.inv =
      monomialMat intRing σ t := hconj
  have htr := congrArg (matTrace intRing) hconj'
  rw [matTrace_conj intRing H.toGL matU.toGL.mat] at htr
  have htrU : matTrace intRing matU.toGL.mat = (2 : Int) := rfl
  rw [htrU] at htr
  have h0_cases : σ.toFun ⟨0, by decide⟩ = ⟨0, by decide⟩ ∨ σ.toFun ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
    have hlt : (σ.toFun ⟨0, by decide⟩).val < 2 := (σ.toFun ⟨0, by decide⟩).isLt
    by_cases hz : (σ.toFun ⟨0, by decide⟩).val = 0
    · exact Or.inl (Fin.ext hz)
    · exact Or.inr (Fin.ext (show (σ.toFun ⟨0, by decide⟩).val = 1 by omega))
  rcases h0_cases with hσ0 | hσ0
  · have hσ1 : σ.toFun ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
      have hne : σ.toFun ⟨1, by decide⟩ ≠ σ.toFun ⟨0, by decide⟩ := fun h => by
        have := σ.toFun_inj h; exact absurd (congrArg Fin.val this) (by decide)
      rw [hσ0] at hne
      have hlt : (σ.toFun ⟨1, by decide⟩).val < 2 := (σ.toFun ⟨1, by decide⟩).isLt
      have hv : (σ.toFun ⟨1, by decide⟩).val ≠ 0 := fun hz => hne (Fin.ext hz)
      exact Fin.ext (show (σ.toFun ⟨1, by decide⟩).val = 1 by omega)
    have htr_diag : asInt (t ⟨0, by decide⟩).val + asInt (t ⟨1, by decide⟩).val = 2 := by
      have h0 : (0 : Int) +
        (if (⟨0, by decide⟩ : Fin 2) = σ.toFun ⟨0, by decide⟩ then asInt (t ⟨0, by decide⟩).val else 0) +
        (if (⟨1, by decide⟩ : Fin 2) = σ.toFun ⟨1, by decide⟩ then asInt (t ⟨1, by decide⟩).val else 0) = 2 := htr.symm
      rw [hσ0, hσ1] at h0
      simp only [↓reduceIte] at h0
      omega
    rcases int_unit_cases (t ⟨0, by decide⟩) with ht0 | ht0 <;>
    rcases int_unit_cases (t ⟨1, by decide⟩) with ht1 | ht1
    · have hmon_one : monomialMat intRing σ t = matOne intRing 2 := by
        funext a b
        have ht0' : (t ⟨0, by decide⟩).val = intRing.one := ht0
        have ht1' : (t ⟨1, by decide⟩).val = intRing.one := ht1
        exact fin2_forall (fun a => ∀ b, monomialMat intRing σ t a b = matOne intRing 2 a b)
          (fin2_forall _
            (by unfold monomialMat matOne; rw [hσ0, if_pos rfl, if_pos rfl, ht0'])
            (by unfold monomialMat matOne; rw [hσ1, if_neg (by decide), if_neg (by decide)]))
          (fin2_forall _
            (by unfold monomialMat matOne; rw [hσ0, if_neg (by decide), if_neg (by decide)])
            (by unfold monomialMat matOne; rw [hσ1, if_pos rfl, if_pos rfl, ht1'])) a b
      rw [hmon_one] at hconj'
      have hU_one : matU.toGL.mat = matOne intRing 2 := by
        have step1 := congrArg (matMul intRing H.toGL.inv) hconj'
        rw [← matMul_assoc, ← matMul_assoc, H.toGL.inv_mul, matMul_one_left, matMul_one_right] at step1
        have step2 := congrArg (fun X => matMul intRing X H.toGL.mat) step1
        rw [matMul_assoc, H.toGL.inv_mul, matMul_one_right] at step2
        exact step2
      have h01 : asInt (matU.toGL.mat ⟨0, by decide⟩ ⟨1, by decide⟩) =
                 asInt (matOne intRing 2 ⟨0, by decide⟩ ⟨1, by decide⟩) :=
        congrArg asInt (congrFun (congrFun hU_one ⟨0, by decide⟩) ⟨1, by decide⟩)
      have h10 : (1 : Int) = 0 := h01
      omega
    · rw [ht0, ht1] at htr_diag; omega
    · rw [ht0, ht1] at htr_diag; omega
    · rw [ht0, ht1] at htr_diag; omega
  · have hσ1 : σ.toFun ⟨1, by decide⟩ = ⟨0, by decide⟩ := by
      have hne : σ.toFun ⟨1, by decide⟩ ≠ σ.toFun ⟨0, by decide⟩ := fun h => by
        have := σ.toFun_inj h; exact absurd (congrArg Fin.val this) (by decide)
      rw [hσ0] at hne
      have hlt : (σ.toFun ⟨1, by decide⟩).val < 2 := (σ.toFun ⟨1, by decide⟩).isLt
      have hv : (σ.toFun ⟨1, by decide⟩).val ≠ 1 := fun hz => hne (Fin.ext hz)
      exact Fin.ext (show (σ.toFun ⟨1, by decide⟩).val = 0 by omega)
    have htr0 : asInt (matTrace intRing (monomialMat intRing σ t)) = 0 := by
      change (0 : Int) +
        (if (⟨0, by decide⟩ : Fin 2) = σ.toFun ⟨0, by decide⟩ then asInt (t ⟨0, by decide⟩).val else 0) +
        (if (⟨1, by decide⟩ : Fin 2) = σ.toFun ⟨1, by decide⟩ then asInt (t ⟨1, by decide⟩).val else 0) = 0
      rw [hσ0, hσ1, if_neg (by decide), if_neg (by decide)]
      rfl
    have htr' : (2 : Int) = asInt (matTrace intRing (monomialMat intRing σ t)) := htr
    rw [htr0] at htr'
    exact absurd htr' (by decide)

end OMA.S_mo_443803

theorem OMA.solution : type_of% @OMA.S_mo_443803.main :=
  ⟨OMA.S_mo_443803.leibnizDet_mul,
   OMA.S_mo_443803.leibnizDet_monomialMat,
   OMA.S_mo_443803.ntsl_mul_closed,
   OMA.S_mo_443803.ntsl_surj_perm,
   OMA.S_mo_443803.factorization_BNTSL,
   OMA.S_mo_443803.factorization_BTSL,
   fun C n E i j => OMA.S_mo_443803.leibnizDet_monomialMat n (C.O2 i j) (E.coverPerm i j) (E.lineTrans i j),
   OMA.S_mo_443803.sep_BNTSL_not_BTSL,
   OMA.S_mo_443803.sep_SL2_not_BNTSL⟩
