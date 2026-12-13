import OMAStatements.S_mo_310633

namespace OMA.P_mo_310633

open OMA.S_mo_310633

/-! ## Section 1: Constructive `Chain` Algebra and Simplicial Cancellation -/

private lemma evalCoeff_append {α : Type} [DecidableEq α] (c₁ c₂ : Chain α) (x : α) :
    evalCoeff (c₁ ++ c₂) x = evalCoeff c₁ x + evalCoeff c₂ x := by
  induction c₁ with
  | nil => simp only [List.nil_append, evalCoeff, Int.zero_add]
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    simp only [List.cons_append, evalCoeff, ih]
    omega

private lemma evalCoeff_map_scale {α : Type} [DecidableEq α] (m : Int) (c : Chain α) (x : α) :
    evalCoeff (c.map (fun p => (m * p.1, p.2))) x = m * evalCoeff c x := by
  induction c with
  | nil => simp only [List.map_nil, evalCoeff, Int.mul_zero]
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    simp only [List.map_cons, evalCoeff, ih, Int.mul_add]
    by_cases h : x = a
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, Int.mul_zero]

private lemma chainEquiv_refl {α : Type} [DecidableEq α] (c : Chain α) : ChainEquiv c c :=
  fun _ => rfl

private lemma chainEquiv_symm {α : Type} [DecidableEq α] {c₁ c₂ : Chain α}
    (h : ChainEquiv c₁ c₂) : ChainEquiv c₂ c₁ :=
  fun x => (h x).symm

private lemma chainEquiv_trans {α : Type} [DecidableEq α] {c₁ c₂ c₃ : Chain α}
    (h₁ : ChainEquiv c₁ c₂) (h₂ : ChainEquiv c₂ c₃) : ChainEquiv c₁ c₃ :=
  fun x => (h₁ x).trans (h₂ x)

private lemma chainEquiv_append {α : Type} [DecidableEq α] {a₁ a₂ b₁ b₂ : Chain α}
    (ha : ChainEquiv a₁ a₂) (hb : ChainEquiv b₁ b₂) : ChainEquiv (a₁ ++ b₁) (a₂ ++ b₂) := by
  intro x
  rw [evalCoeff_append, evalCoeff_append, ha x, hb x]

private lemma liftChain_append {α β : Type} (F : α → Chain β) (c₁ c₂ : Chain α) :
    liftChain F (c₁ ++ c₂) = liftChain F c₁ ++ liftChain F c₂ := by
  induction c₁ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    simp only [List.cons_append, liftChain, ih, List.append_assoc]

private lemma liftChain_map_scale {α β : Type} (F : α → Chain β) (m : Int) (c : Chain α) :
    liftChain F (c.map (fun p => (m * p.1, p.2))) =
    (liftChain F c).map (fun p => (m * p.1, p.2)) := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    simp only [List.map_cons, liftChain, List.map_append, List.map_map, ih]
    congr 1
    apply List.map_congr_left
    intro q _
    simp only [Function.comp_apply, Int.mul_assoc]

private lemma liftChain_comp {α β γ : Type} (G : β → Chain γ) (F : α → Chain β) (c : Chain α) :
    liftChain G (liftChain F c) = liftChain (fun a => liftChain G (F a)) c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    simp only [liftChain, liftChain_append, liftChain_map_scale, ih]

private lemma chainEquiv_liftChain_of_basis {α β : Type} [DecidableEq β]
    {F₁ F₂ : α → Chain β} (h : ∀ a, ChainEquiv (F₁ a) (F₂ a)) (c : Chain α) :
    ChainEquiv (liftChain F₁ c) (liftChain F₂ c) := by
  induction c with
  | nil => exact chainEquiv_refl []
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    intro x
    simp only [liftChain, evalCoeff_append, evalCoeff_map_scale, h a x, ih x]

private lemma chainEquiv_liftChain_zero {α β : Type} [DecidableEq β]
    {F : α → Chain β} (h : ∀ a, ChainEquiv (F a) []) (c : Chain α) :
    ChainEquiv (liftChain F c) [] := by
  induction c with
  | nil => exact chainEquiv_refl []
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    intro x
    simp only [liftChain, evalCoeff_append, evalCoeff_map_scale, h a x, ih x, evalCoeff,
      Int.mul_zero, Int.add_zero]

private lemma chainEquiv_liftChain_id {α : Type} [DecidableEq α]
    {F : α → Chain α} (h : ∀ a, ChainEquiv (F a) [(1, a)]) (c : Chain α) :
    ChainEquiv (liftChain F c) c := by
  induction c with
  | nil => exact chainEquiv_refl []
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    intro x
    simp only [liftChain, evalCoeff_append, evalCoeff_map_scale, h a x, ih x, evalCoeff,
      Int.add_zero]
    by_cases hx : x = a
    · simp only [hx, ↓reduceIte, Int.mul_one]
    · simp only [hx, ↓reduceIte, Int.mul_zero]

private lemma chainEquiv_liftChain_add {α β : Type} [DecidableEq β]
    {F₁ F₂ G : α → Chain β} (h : ∀ a, ChainEquiv (F₁ a ++ F₂ a) (G a)) (c : Chain α) :
    ChainEquiv (liftChain F₁ c ++ liftChain F₂ c) (liftChain G c) := by
  induction c with
  | nil => exact chainEquiv_refl []
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    intro x
    have ha := h a x
    rw [evalCoeff_append] at ha
    have ihr := ih x
    rw [evalCoeff_append] at ihr
    simp only [liftChain, evalCoeff_append, evalCoeff_map_scale]
    rw [← ha, Int.mul_add]
    omega

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest => if a ∈ rest then dedupList rest else a :: dedupList rest

private lemma mem_dedupList {α : Type} [DecidableEq α] (L : List α) (x : α) :
    x ∈ dedupList L ↔ x ∈ L := by
  induction L with
  | nil => simp only [dedupList, List.not_mem_nil]
  | cons a rest ih =>
    simp only [dedupList]
    by_cases h : a ∈ rest
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      exact ⟨fun hx => Or.inr hx, fun hx => hx.elim (fun h1 => h1 ▸ h) id⟩
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

private lemma nodup_dedupList {α : Type} [DecidableEq α] (L : List α) :
    (dedupList L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [dedupList]
    by_cases h : a ∈ rest
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun ha => h ((mem_dedupList rest a).mp ha), ih⟩

private lemma list_sum_map_ite {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (a : α) (ha : a ∈ L) (v : Int) :
    (L.map (fun x => if x = a then v else 0)).sum = v := by
  induction L with
  | nil => cases ha
  | cons b rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnb, hnd_rest⟩
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha_rest
    · have hzero : (rest.map (fun x => if x = a then v else 0)).sum = 0 := by
        clear hnd ha hnd_rest ih
        induction rest with
        | nil => rfl
        | cons y ys ihy =>
          have hya : y ≠ a := fun hy => hnb (hy ▸ List.mem_cons_self)
          have hna : a ∉ ys := fun h => hnb (List.mem_cons_of_mem y h)
          simp only [List.map_cons, List.sum_cons, if_neg hya, ihy hna, Int.zero_add]
      simp only [↓reduceIte, hzero, Int.add_zero]
    · have hba : b ≠ a := fun h => hnb (h ▸ ha_rest)
      simp only [hba, ↓reduceIte, ih hnd_rest ha_rest, Int.zero_add]

private lemma list_sum_map_add {α : Type} (L : List α) (f g : α → Int) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private lemma evalCoeff_liftChain_sum {α β : Type} [DecidableEq α] [DecidableEq β]
    (F : α → Chain β) (L : List α) (hnd : L.Nodup)
    (c : Chain α) (hsub : ∀ p ∈ c, p.2 ∈ L) (y : β) :
    evalCoeff (liftChain F c) y = (L.map (fun a => evalCoeff c a * evalCoeff (F a) y)).sum := by
  induction c with
  | nil =>
    have hzero : (L.map (fun a => evalCoeff ([] : Chain α) a * evalCoeff (F a) y)).sum = 0 := by
      clear hnd hsub
      induction L with
      | nil => rfl
      | cons a rest ih =>
        rw [List.map_cons, List.sum_cons, evalCoeff, Int.zero_mul, Int.zero_add]
        exact ih
    simpa only [liftChain, evalCoeff] using hzero.symm
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    have ha : a ∈ L := hsub (k, a) List.mem_cons_self
    have hsub_rest : ∀ q ∈ rest, q.2 ∈ L := fun q hq => hsub q (List.mem_cons_of_mem _ hq)
    simp only [liftChain, evalCoeff_append, evalCoeff_map_scale, ih hsub_rest]
    have hsum_eq : (L.map (fun x => evalCoeff ((k, a) :: rest) x * evalCoeff (F x) y)).sum =
        (L.map (fun x => (if x = a then k * evalCoeff (F a) y else 0) +
          evalCoeff rest x * evalCoeff (F x) y)).sum := by
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [evalCoeff, Int.add_mul]
      by_cases hx : x = a
      · subst hx; simp only [↓reduceIte]
      · simp only [hx, ↓reduceIte, Int.zero_mul]
    rw [hsum_eq, list_sum_map_add, list_sum_map_ite L hnd a ha (k * evalCoeff (F a) y)]

private lemma chainEquiv_liftChain_congr {α β : Type} [DecidableEq α] [DecidableEq β]
    (F : α → Chain β) {c₁ c₂ : Chain α} (h : ChainEquiv c₁ c₂) :
    ChainEquiv (liftChain F c₁) (liftChain F c₂) := by
  intro y
  let L := dedupList (c₁.map Prod.snd ++ c₂.map Prod.snd)
  have hnd : L.Nodup := nodup_dedupList _
  have hsub1 : ∀ p ∈ c₁, p.2 ∈ L := fun p hp =>
    (mem_dedupList _ _).mpr (List.mem_append_left _ (List.mem_map_of_mem hp))
  have hsub2 : ∀ p ∈ c₂, p.2 ∈ L := fun p hp =>
    (mem_dedupList _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
  rw [evalCoeff_liftChain_sum F L hnd c₁ hsub1 y, evalCoeff_liftChain_sum F L hnd c₂ hsub2 y]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [h a]

private lemma injectiveMod_of_left_inv {α β : Type} [DecidableEq α] [DecidableEq β]
    {F : α → Chain β} {G : β → Chain α}
    (hinv : ∀ a, ChainEquiv (liftChain G (F a)) [(1, a)]) :
    InjectiveMod (liftChain F) := by
  intro x₁ x₂ h
  have h1 : ChainEquiv (liftChain G (liftChain F x₁)) x₁ := by
    rw [liftChain_comp]; exact chainEquiv_liftChain_id hinv x₁
  have h2 : ChainEquiv (liftChain G (liftChain F x₂)) x₂ := by
    rw [liftChain_comp]; exact chainEquiv_liftChain_id hinv x₂
  exact chainEquiv_trans (chainEquiv_symm h1) (chainEquiv_trans (chainEquiv_liftChain_congr G h) h2)

private lemma surjectiveMod_of_right_inv {α β : Type} [DecidableEq β]
    {F : α → Chain β} {G : β → Chain α}
    (hinv : ∀ b, ChainEquiv (liftChain F (G b)) [(1, b)]) :
    SurjectiveMod (liftChain F) := by
  intro y
  refine ⟨liftChain G y, ?_⟩
  rw [liftChain_comp]
  exact chainEquiv_liftChain_id hinv y

private lemma signInt_succ (k : Nat) : signInt (k + 1) = -(signInt k) := by
  simp only [signInt]
  have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases h with h0 | h1
  · have h' : (k + 1) % 2 = 1 := by omega
    simp only [h0, h', ↓reduceIte, Nat.one_ne_zero]
  · have h' : (k + 1) % 2 = 0 := by omega
    simp only [h1, h', ↓reduceIte, Nat.one_ne_zero, Int.neg_neg]

private def finSumInt : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumInt (fun i => f i.succ)

private lemma finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt, h 0, ih (fun i => h i.succ)]

private lemma finSumInt_zero (n : Nat) : finSumInt (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumInt, ih, Int.add_zero]

private lemma finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt, ih]
    omega

private lemma finSumInt_neg {n : Nat} (f : Fin n → Int) :
    finSumInt (fun i => -(f i)) = -(finSumInt f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt, ih]
    omega

private lemma evalCoeff_finRange_map {α : Type} [DecidableEq α] {n : Nat}
    (s : Fin n → Int) (f : Fin n → α) (x : α) :
    evalCoeff ((List.finRange n).map (fun k => (s k, f k))) x =
    finSumInt (fun k => if x = f k then s k else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, evalCoeff, List.map_map]
    simp only [finSumInt]
    congr 1
    exact ih (fun k => s k.succ) (fun k => f k.succ)

private lemma evalCoeff_liftChain_finRange {α β : Type} [DecidableEq β] {n : Nat}
    (F : α → Chain β) (s : Fin n → Int) (f : Fin n → α) (x : β) :
    evalCoeff (liftChain F ((List.finRange n).map (fun k => (s k, f k)))) x =
    finSumInt (fun k => s k * evalCoeff (F (f k)) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, liftChain, evalCoeff_append, evalCoeff_map_scale,
      List.map_map]
    simp only [finSumInt]
    congr 1
    exact ih (fun k => s k.succ) (fun k => f k.succ)

private lemma finSumInt_ite_single {n : Nat} (a : Fin n) (v : Int) :
    finSumInt (fun i : Fin n => if i = a then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSumInt]
    by_cases h0 : a = 0
    · subst h0
      have hz : finSumInt (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then v else 0) = 0 :=
        Eq.trans (finSumInt_congr (fun i => if_neg (Fin.succ_ne_zero i))) (finSumInt_zero n)
      simp only [↓reduceIte, hz, Int.add_zero]
    · have ha : a ≠ 0 := h0
      have hne0 : (0 : Fin (n + 1)) ≠ a := Ne.symm ha
      have hsucc : a = (a.pred ha).succ := (Fin.succ_pred a ha).symm
      rw [if_neg hne0, Int.zero_add]
      refine Eq.trans (finSumInt_congr (fun i => ?_)) (ih (a.pred ha))
      have hiff : (i.succ = a) ↔ (i = a.pred ha) := by
        constructor
        · intro h; exact Fin.ext (by have hv := congrArg Fin.val (h.trans hsucc); simp only [Fin.val_succ] at hv; omega)
        · intro h; rw [h, ← hsucc]
      by_cases hi : i = a.pred ha
      · rw [if_pos (hiff.mpr hi), if_pos hi]
      · rw [if_neg (mt hiff.mp hi), if_neg hi]

private lemma finSumInt_double_lt_ge :
    ∀ (m : Nat) (A : Fin m → Fin (m + 1) → Int),
      (∀ (i : Fin m) (j : Fin (m + 1)), i.val < j.val →
        A i j = -(A ⟨j.val - 1, by have := i.isLt; have := j.isLt; omega⟩ ⟨i.val, by have := i.isLt; omega⟩)) →
      finSumInt (fun j : Fin (m + 1) => finSumInt (fun i : Fin m => A i j)) = 0
  | 0, _, _ => rfl
  | m + 1, A, hA => by
    change (A 0 0 + finSumInt (fun i : Fin m => A i.succ 0)) +
        finSumInt (fun j : Fin (m + 1) =>
          A 0 j.succ + finSumInt (fun i : Fin m => A i.succ j.succ)) = 0
    have hsplit : finSumInt (fun j : Fin (m + 1) =>
        A 0 j.succ + finSumInt (fun i : Fin m => A i.succ j.succ)) =
        finSumInt (fun j : Fin (m + 1) => A 0 j.succ) +
        finSumInt (fun j : Fin (m + 1) => finSumInt (fun i : Fin m => A i.succ j.succ)) :=
      finSumInt_add _ _
    rw [hsplit]
    -- The i = 0 row (j = 1..m+1) cancels with the j = 0 column (i = 0..m)
    have hcancel_row_col :
        finSumInt (fun j : Fin (m + 1) => A 0 j.succ) =
        -(finSumInt (fun i : Fin (m + 1) => A i 0)) := by
      rw [← finSumInt_neg]
      apply finSumInt_congr
      intro j
      have h := hA 0 j.succ (by simp only [Fin.val_zero, Fin.val_succ]; omega)
      have h0 : (⟨(0 : Fin (m + 1)).val, by omega⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
      simpa only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta, h0] using h
    -- The remaining (i.succ, j.succ) submatrix satisfies the same antisymmetry hypothesis
    have hsub : finSumInt (fun j : Fin (m + 1) =>
        finSumInt (fun i : Fin m => A i.succ j.succ)) = 0 := by
      apply finSumInt_double_lt_ge m (fun i j => A i.succ j.succ)
      intro i j hij
      have h := hA i.succ j.succ (by simp only [Fin.val_succ]; omega)
      have hi_eq : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = (⟨j.val - 1, by omega⟩ : Fin m).succ := by
        apply Fin.ext; simp only [Fin.val_succ]; omega
      have hj_eq : (⟨i.succ.val, by omega⟩ : Fin (m + 2)) = (⟨i.val, by omega⟩ : Fin (m + 1)).succ := by
        apply Fin.ext; simp only [Fin.val_succ]
      rw [hi_eq, hj_eq] at h
      exact h
    rw [hsub, Int.add_zero, hcancel_row_col]
    have h0 : A 0 0 + finSumInt (fun i : Fin m => A i.succ 0) =
        finSumInt (fun i : Fin (m + 1) => A i 0) := rfl
    rw [h0]
    omega

private lemma simplicial_d_sq_zero {α : Type} [DecidableEq α] {n : Nat}
    (f : Fin (n + 2) → Fin (n + 3) → α)
    (hsimp : ∀ (i : Fin (n + 2)) (j : Fin (n + 3)), i.val < j.val →
      f i j = f ⟨j.val - 1, by omega⟩ ⟨i.val, by omega⟩) :
    ChainEquiv
      (liftChain (fun j : Fin (n + 3) => (List.finRange (n + 2)).map (fun i => (signInt i.val, f i j)))
        ((List.finRange (n + 3)).map (fun j => (signInt j.val, j))))
      [] := by
  intro x
  rw [evalCoeff_liftChain_finRange]
  simp only [evalCoeff]
  have hrew : finSumInt (fun j : Fin (n + 3) =>
      signInt j.val * evalCoeff ((List.finRange (n + 2)).map (fun i => (signInt i.val, f i j))) x) =
      finSumInt (fun j : Fin (n + 3) => finSumInt (fun i : Fin (n + 2) =>
        signInt j.val * (if x = f i j then signInt i.val else 0))) := by
    apply finSumInt_congr; intro j
    rw [evalCoeff_finRange_map]
    -- distribute signInt j.val inside finSumInt
    have hmul : ∀ {m : Nat} (c : Int) (g : Fin m → Int),
        c * finSumInt g = finSumInt (fun i => c * g i) := by
      intro m c g
      induction m with
      | zero => simp only [finSumInt, Int.mul_zero]
      | succ m ih => simp only [finSumInt, Int.mul_add, ih]
    exact hmul _ _
  rw [hrew]
  apply finSumInt_double_lt_ge (n + 2)
  intro i j hij
  rw [hsimp i j hij]
  have hsign : signInt j.val * signInt i.val = -(signInt i.val * signInt (j.val - 1)) := by
    have hj : j.val = (j.val - 1) + 1 := by omega
    rw [hj, signInt_succ]
    simp only [signInt]
    split <;> split <;> omega
  by_cases hx : x = f ⟨j.val - 1, by omega⟩ ⟨i.val, by omega⟩
  · simp only [hx, ↓reduceIte, hsign]
  · simp only [hx, ↓reduceIte, Int.mul_zero, Int.neg_zero]

/-! ## Section 2: Part 1 — Unnormalized & Normalized Bar Resolutions -/

private lemma barFace_simplicial {G : Type} [Group G] {n : Nat}
    (e : BarElem G (n + 2)) (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val) :
    barFace i (barFace j e) = barFace ⟨j.val - 1, by omega⟩ (barFace ⟨i.val, by omega⟩ e) := by
  rcases e with ⟨g, f⟩
  by_cases hi0 : i.val = 0
  · by_cases hjlast : j.val = n + 2
    · have h1 : ¬ (n + 2 = 0) := by omega
      have h3 : n + 2 - 1 = n + 1 := by omega
      simp only [barFace, hi0, hjlast, h1, h3, Nat.add_one_ne_zero, ↓reduceDIte]
      rfl
    · by_cases hj1 : j.val = 1
      · have hjm1_0 : j.val - 1 = 0 := by omega
        have hj0 : j.val ≠ 0 := by omega
        simp only [barFace, hi0, hj0, hjlast, hjm1_0, ↓reduceDIte]
        apply Prod.ext
        · dsimp only [mergeTuple]
          have hlt : ¬ ((0 : Fin (n + 1)).val < 0) := by simp only [Fin.val_zero]; omega
          have heq : (0 : Fin (n + 1)).val = 0 := rfl
          rw [if_neg hlt, if_pos heq]
          have hf0 : f ⟨0, by omega⟩ = f 0 := rfl
          have hf1 : f ⟨0 + 1, by omega⟩ = f (Fin.succ 0) := rfl
          rw [hf0, hf1, mul_assoc]
        · funext k
          dsimp only [mergeTuple]
          have h1 : ¬ (k.succ.val < 0) := by omega
          have h2 : ¬ (k.succ.val = 0) := by simp only [Fin.val_succ]; omega
          rw [if_neg h1, if_neg h2]
          apply congrArg f; apply Fin.ext; simp only [Fin.val_succ]
      · have hj0 : j.val ≠ 0 := by omega
        have hjm1_0 : ¬ (j.val - 1 = 0) := by omega
        have hjm1_last : ¬ (j.val - 1 = n + 1) := by omega
        simp only [barFace, hi0, hj0, hjlast, hjm1_0, hjm1_last, ↓reduceDIte]
        apply Prod.ext
        · dsimp only [mergeTuple]
          have hlt : (0 : Fin (n + 1)).val < j.val - 1 := by simp only [Fin.val_zero]; omega
          rw [if_pos hlt]
          rfl
        · funext k
          dsimp only [mergeTuple]
          by_cases hk1 : k.val < j.val - 1 - 1
          · have ha : k.succ.val < j.val - 1 := by simp only [Fin.val_succ]; omega
            rw [if_pos ha, if_pos hk1]
            apply congrArg f; apply Fin.ext; simp only [Fin.val_succ]
          · by_cases hk2 : k.val = j.val - 1 - 1
            · have ha : ¬ (k.succ.val < j.val - 1) := by simp only [Fin.val_succ]; omega
              have hb : k.succ.val = j.val - 1 := by simp only [Fin.val_succ]; omega
              rw [if_neg ha, if_pos hb, if_neg hk1, if_pos hk2]
              congr 1 <;> (apply congrArg f; apply Fin.ext; simp only [Fin.val_succ]; omega)
            · have ha : ¬ (k.succ.val < j.val - 1) := by simp only [Fin.val_succ]; omega
              have hb : ¬ (k.succ.val = j.val - 1) := by simp only [Fin.val_succ]; omega
              rw [if_neg ha, if_neg hb, if_neg hk1, if_neg hk2]
              apply congrArg f; apply Fin.ext; simp only [Fin.val_succ]
  · by_cases hjlast : j.val = n + 2
    · have h1 : ¬ (n + 2 = 0) := by omega
      have h3 : n + 2 - 1 = n + 1 := by omega
      by_cases hilast' : i.val = n + 1
      · have h4 : ¬ (n + 1 = 0) := by omega
        have h5 : ¬ (n + 1 = n + 2) := by omega
        simp only [barFace, hjlast, hilast', h1, h3, h4, h5, ↓reduceDIte]
        apply Prod.ext
        · rfl
        · funext k
          dsimp only [mergeTuple]
          have hklt : k.val < n + 1 - 1 := by omega
          rw [if_pos hklt]
      · have hi_last : i.val ≠ n + 2 := by omega
        simp only [barFace, hi0, hjlast, hi_last, hilast', h1, h3, Nat.add_one_ne_zero, ↓reduceDIte]
        rfl
    · have hj0 : j.val ≠ 0 := by omega
      have hi_last : i.val ≠ n + 2 := by omega
      have hjm1_0 : j.val - 1 ≠ 0 := by omega
      have hjm1_last : j.val - 1 ≠ n + 1 := by omega
      have hilast' : i.val ≠ n + 1 := by omega
      simp only [barFace, hi0, hj0, hjlast, hi_last, hjm1_0, hjm1_last, hilast', ↓reduceDIte]
      apply Prod.ext
      · rfl
      · funext k
        dsimp only [mergeTuple]
        by_cases hji : j.val = i.val + 1
        · by_cases hk1 : k.val < i.val - 1
          · have hk_lt_j : k.val < j.val - 1 - 1 := by omega
            have hk_lt_jm1 : k.val < j.val - 1 := by omega
            rw [if_pos hk1, if_pos hk_lt_jm1, if_pos hk_lt_j, if_pos hk1]
          · by_cases hk2 : k.val = i.val - 1
            · have h1 : ¬ (k.val < j.val - 1 - 1) := by omega
              have h2 : k.val = j.val - 1 - 1 := by omega
              have h3 : i.val - 1 < j.val - 1 := by omega
              have h4 : ¬ (i.val - 1 + 1 < j.val - 1) := by omega
              have h5 : i.val - 1 + 1 = j.val - 1 := by omega
              have h6 : ¬ (j.val - 1 - 1 < i.val - 1) := by omega
              have h7 : j.val - 1 - 1 = i.val - 1 := by omega
              have h8 : ¬ (j.val - 1 - 1 + 1 < i.val - 1) := by omega
              have h9 : ¬ (j.val - 1 - 1 + 1 = i.val - 1) := by omega
              rw [if_neg hk1, if_pos hk2, if_pos h3, if_neg h4, if_pos h5,
                if_neg h1, if_pos h2, if_neg h6, if_pos h7, if_neg h8, if_neg h9]
              have hf1 : f ⟨j.val - 1, by omega⟩ = f ⟨i.val - 1 + 1, by omega⟩ :=
                congrArg f (Fin.ext (by dsimp only; omega))
              have hf2 : f ⟨j.val - 1 + 1, by omega⟩ = f ⟨j.val - 1 - 1 + 1 + 1, by omega⟩ :=
                congrArg f (Fin.ext (by dsimp only; omega))
              rw [hf1, hf2, mul_assoc]
            · have h1 : ¬ (k.val < j.val - 1 - 1) := by omega
              have h2 : ¬ (k.val = j.val - 1 - 1) := by omega
              have h3 : ¬ (k.val + 1 < j.val - 1) := by omega
              have h4 : ¬ (k.val + 1 = j.val - 1) := by omega
              have h5 : ¬ (k.val + 1 < i.val - 1) := by omega
              have h6 : ¬ (k.val + 1 = i.val - 1) := by omega
              rw [if_neg hk1, if_neg hk2, if_neg h3, if_neg h4,
                if_neg h1, if_neg h2, if_neg h5, if_neg h6]
        · by_cases hk1 : k.val < i.val - 1
          · have h1 : k.val < j.val - 1 := by omega
            have h2 : k.val < j.val - 1 - 1 := by omega
            rw [if_pos hk1, if_pos h1, if_pos h2, if_pos hk1]
          · by_cases hk2 : k.val = i.val - 1
            · have h1 : i.val - 1 < j.val - 1 := by omega
              have h2 : i.val - 1 + 1 < j.val - 1 := by omega
              have h3 : k.val < j.val - 1 - 1 := by omega
              rw [if_neg hk1, if_pos hk2, if_pos h1, if_pos h2, if_pos h3, if_neg hk1, if_pos hk2]
            · by_cases hk3 : k.val < j.val - 1 - 1
              · have h1 : k.val + 1 < j.val - 1 := by omega
                rw [if_neg hk1, if_neg hk2, if_pos h1, if_pos hk3, if_neg hk1, if_neg hk2]
              · by_cases hk4 : k.val = j.val - 1 - 1
                · have h1 : ¬ (k.val + 1 < j.val - 1) := by omega
                  have h2 : k.val + 1 = j.val - 1 := by omega
                  have h3 : ¬ (j.val - 1 - 1 < i.val - 1) := by omega
                  have h4 : ¬ (j.val - 1 - 1 = i.val - 1) := by omega
                  have h5 : ¬ (j.val - 1 - 1 + 1 < i.val - 1) := by omega
                  have h6 : ¬ (j.val - 1 - 1 + 1 = i.val - 1) := by omega
                  rw [if_neg hk1, if_neg hk2, if_neg h1, if_pos h2,
                    if_neg hk3, if_pos hk4, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
                  congr 1 <;> (apply congrArg f; apply Fin.ext; dsimp only; omega)
                · have h1 : ¬ (k.val + 1 < j.val - 1) := by omega
                  have h2 : ¬ (k.val + 1 = j.val - 1) := by omega
                  have h3 : ¬ (k.val + 1 < i.val - 1) := by omega
                  have h4 : ¬ (k.val + 1 = i.val - 1) := by omega
                  rw [if_neg hk1, if_neg hk2, if_neg h1, if_neg h2,
                    if_neg hk3, if_neg hk4, if_neg h3, if_neg h4]

private lemma barAug_barDiff {G : Type} [Group G] (x : Chain (BarElem G 1)) :
    ChainEquiv (barAug (barDiff 0 x)) [] := by
  simp only [barAug, barDiff, liftChain_comp]
  apply chainEquiv_liftChain_zero
  intro e u
  simp only [barDiffRaw, evalCoeff_liftChain_finRange, evalCoeff]
  have hsum2 : ∀ f : Fin 2 → Int, finSumInt f = f 0 + f 1 := fun f => by
    change f 0 + (f 1 + 0) = f 0 + f 1; omega
  rw [hsum2]
  have hs0 : signInt (0 : Fin 2).val = 1 := rfl
  have hs1 : signInt (1 : Fin 2).val = -1 := rfl
  rw [hs0, hs1]
  cases u; simp only [↓reduceIte]; omega

private lemma barDiff_barDiff {G : Type} [Group G] [DecidableEq G] (n : Nat)
    (x : Chain (BarElem G (n + 2))) :
    ChainEquiv (barDiff n (barDiff (n + 1) x)) [] := by
  simp only [barDiff, liftChain_comp]
  apply chainEquiv_liftChain_zero
  intro e
  have h := simplicial_d_sq_zero (fun (i : Fin (n + 2)) (j : Fin (n + 3)) => barFace i (barFace j e))
    (fun i j hij => barFace_simplicial e i j hij)
  intro y
  have hy := h y
  simp only [barDiffRaw, evalCoeff_liftChain_finRange] at hy ⊢
  exact hy

private lemma barFace_homotopy_zero {G : Type} [Group G] {n : Nat} (e : BarElem G n) :
    barFace 0 (1, consTuple e.1 e.2) = e := by
  rcases e with ⟨g, f⟩
  simp only [barFace, Fin.val_zero, ↓reduceDIte]
  apply Prod.ext
  · simp only [consTuple, Fin.val_zero, ↓reduceDIte, one_mul]
  · funext i
    simp only [consTuple, Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta]

private lemma barFace_homotopy_succ {G : Type} [Group G] {n : Nat}
    (k : Fin (n + 2)) (e : BarElem G (n + 1)) :
    barFace k.succ (1, consTuple e.1 e.2) = (1, consTuple (barFace k e).1 (barFace k e).2) := by
  rcases e with ⟨g, f⟩
  by_cases hk0 : k.val = 0
  · simp only [barFace, hk0, Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte]
    have hkl : ¬ (0 + 1 = n + 2) := by omega
    simp only [hkl, ↓reduceDIte]
    apply Prod.ext
    · rfl
    · funext i
      simp only [mergeTuple, consTuple]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte, ↓reduceIte, Nat.not_lt_zero, Nat.add_sub_cancel]
        rfl
      · have h1 : ¬ (i.val < 0) := by omega
        have h3 : ¬ (i.val + 1 = 0) := by omega
        simp only [hi0, h1, h3, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
        apply congrArg f; apply Fin.ext; simp only [Fin.val_succ]; omega
  · by_cases hklast : k.val = n + 1
    · simp only [barFace, hklast, Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        ↓reduceDIte]
      rfl
    · have hkl : ¬ (k.val + 1 = n + 2) := by omega
      simp only [barFace, hk0, hklast, hkl, Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ↓reduceDIte]
      apply Prod.ext
      · rfl
      · funext i
        dsimp only [mergeTuple, consTuple]
        by_cases hi0 : i.val = 0
        · have hlt : i.val < k.val + 1 - 1 := by omega
          rw [if_pos hlt, dif_pos hi0, dif_pos hi0]
        · by_cases h1 : i.val - 1 < k.val - 1
          · have ha : i.val < k.val + 1 - 1 := by omega
            rw [if_pos ha, dif_neg hi0, dif_neg hi0, if_pos h1]
          · by_cases h2 : i.val - 1 = k.val - 1
            · have ha : ¬ (i.val < k.val + 1 - 1) := by omega
              have hb : i.val = k.val + 1 - 1 := by omega
              have hc : ¬ (k.val + 1 - 1 = 0) := by omega
              have hd : ¬ (k.val + 1 - 1 + 1 = 0) := by omega
              rw [if_neg ha, if_pos hb, dif_neg hc, dif_neg hd, dif_neg hi0, if_neg h1, if_pos h2]
              congr 1 <;> (apply congrArg f; apply Fin.ext; dsimp only; omega)
            · have ha : ¬ (i.val < k.val + 1 - 1) := by omega
              have hb : ¬ (i.val = k.val + 1 - 1) := by omega
              have hc : ¬ (i.val + 1 = 0) := by omega
              rw [if_neg ha, if_neg hb, dif_neg hc, dif_neg hi0, if_neg h1, if_neg h2]
              apply congrArg f; apply Fin.ext; dsimp only; omega

private lemma map_one_mul_id {α : Type} (L : Chain α) :
    L.map (fun p => (1 * p.1, p.2)) = L := by
  induction L with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨k, a⟩; rw [List.map_cons, Int.one_mul, ih]

private lemma barHomotopy_zero_eq {G : Type} [Group G] [DecidableEq G]
    (x : Chain (BarElem G 0)) :
    ChainEquiv (barDiff 0 (barHomotopy 0 x) ++ barAugSec (barAug x)) x := by
  simp only [barDiff, barHomotopy, barAugSec, barAug, liftChain_comp]
  refine chainEquiv_trans (chainEquiv_liftChain_add (G := fun e => [(1, e)]) ?_ x)
    (chainEquiv_liftChain_id (fun _ => chainEquiv_refl _) x)
  intro e y
  rcases e with ⟨g, f⟩
  have hf : f = fun i => Fin.elim0 i := funext (fun i => Fin.elim0 i)
  subst hf
  simp only [liftChain, List.append_nil, map_one_mul_id, evalCoeff_append, barDiffRaw]
  rw [evalCoeff_finRange_map]
  have hsum2 : ∀ f : Fin 2 → Int, finSumInt f = f 0 + f 1 := fun f => by
    change f 0 + (f 1 + 0) = f 0 + f 1; omega
  rw [hsum2]
  have hb0 : barFace 0 (1, consTuple g (fun i => Fin.elim0 i)) = (g, fun i => Fin.elim0 i) :=
    barFace_homotopy_zero (g, fun i => Fin.elim0 i)
  have hb1 : barFace 1 (1, consTuple g (fun i => Fin.elim0 i)) = (1, fun i => Fin.elim0 i) := by
    simp only [barFace, Fin.val_one, Nat.one_ne_zero, ↓reduceDIte]
    apply Prod.ext
    · rfl
    · funext i; exact Fin.elim0 i
  have hs0 : signInt (0 : Fin 2).val = 1 := rfl
  have hs1 : signInt (1 : Fin 2).val = -1 := rfl
  rw [hb0, hb1, hs0, hs1]
  simp only [evalCoeff, Int.add_zero]
  by_cases h1 : y = (g, fun i => Fin.elim0 i)
  · by_cases h2 : y = (1, fun i => Fin.elim0 i)
    · simp only [if_pos h1, if_pos h2]; omega
    · simp only [if_pos h1, if_neg h2]; omega
  · by_cases h2 : y = (1, fun i => Fin.elim0 i)
    · simp only [if_neg h1, if_pos h2]; omega
    · simp only [if_neg h1, if_neg h2]; omega

private lemma barHomotopy_succ_eq {G : Type} [Group G] [DecidableEq G] (n : Nat)
    (x : Chain (BarElem G (n + 1))) :
    ChainEquiv (barDiff (n + 1) (barHomotopy (n + 1) x) ++ barHomotopy n (barDiff n x)) x := by
  simp only [barDiff, barHomotopy, liftChain_comp]
  refine chainEquiv_trans (chainEquiv_liftChain_add (G := fun e => [(1, e)]) ?_ x)
    (chainEquiv_liftChain_id (fun _ => chainEquiv_refl _) x)
  intro e y
  simp only [liftChain, List.append_nil, map_one_mul_id, evalCoeff_append, barDiffRaw]
  rw [List.finRange_succ, List.map_cons, evalCoeff, barFace_homotopy_zero, List.map_map]
  have hterm : evalCoeff (List.map ((fun k => (signInt k.val, barFace k (1, consTuple e.1 e.2))) ∘ Fin.succ)
      (List.finRange (n + 2))) y +
      evalCoeff (liftChain (fun e' => [(1, (1, consTuple e'.1 e'.2))])
        (List.map (fun k => (signInt k.val, barFace k e)) (List.finRange (n + 2)))) y = 0 := by
    rw [evalCoeff_liftChain_finRange]
    have hlhs : evalCoeff (List.map ((fun k => (signInt k.val, barFace k (1, consTuple e.1 e.2))) ∘ Fin.succ)
        (List.finRange (n + 2))) y =
        finSumInt (fun k : Fin (n + 2) =>
          if y = barFace k.succ (1, consTuple e.1 e.2) then signInt (k.val + 1) else 0) := by
      have hfn : ((fun k : Fin (n + 3) => (signInt k.val, barFace k (1, consTuple e.1 e.2))) ∘ Fin.succ) =
          (fun k : Fin (n + 2) => (signInt (k.val + 1), barFace k.succ (1, consTuple e.1 e.2))) :=
        funext fun _ => rfl
      rw [hfn]
      exact evalCoeff_finRange_map (fun k : Fin (n + 2) => signInt (k.val + 1))
        (fun k : Fin (n + 2) => barFace k.succ (1, consTuple e.1 e.2)) y
    rw [hlhs, ← finSumInt_add]
    refine Eq.trans (finSumInt_congr (fun k => ?_)) (finSumInt_zero (n + 2))
    rw [barFace_homotopy_succ k e, signInt_succ]
    simp only [evalCoeff, Int.add_zero]
    by_cases hy : y = (1, consTuple (barFace k e).1 (barFace k e).2)
    · simp only [hy, ↓reduceIte, Int.mul_one]; omega
    · simp only [hy, ↓reduceIte, Int.mul_zero, Int.add_zero]
  have hs0 : signInt (0 : Fin (n + 3)).val = 1 := rfl
  rw [hs0]
  simp only [evalCoeff, Int.add_zero]
  omega

private lemma evalCoeff_normProjRaw_eq {G : Type} [Group G] [DecidableEq G] {n : Nat}
    (e : BarElem G n) (y : NBarElem G n) :
    evalCoeff (normProjRaw e) y = if y.1 = e.1 ∧ y.2.1 = e.2 then 1 else 0 := by
  unfold normProjRaw
  split
  · rename_i h _
    simp only [evalCoeff, Int.add_zero]
    by_cases hy : y = (e.1, ⟨e.2, h⟩)
    · subst hy; simp only [↓reduceIte, and_self]
    · have hne : ¬ (y.1 = e.1 ∧ y.2.1 = e.2) := by
        intro ⟨h1, h2⟩; apply hy; apply Prod.ext h1; exact Subtype.ext h2
      simp only [hy, hne, ↓reduceIte]
  · rename_i h _
    simp only [evalCoeff]
    have hne : ¬ (y.1 = e.1 ∧ y.2.1 = e.2) := by
      intro ⟨_, h2⟩; apply h; rw [← h2]; exact y.2.2
    simp only [hne, ↓reduceIte]

private lemma normProj_barDiff_degen {G : Type} [Group G] [DecidableEq G] {n : Nat}
    (e : BarElem G (n + 1)) (m : Fin (n + 1)) (hm : e.2 m = 1) :
    ChainEquiv (normProj n (barDiffRaw e)) [] := by
  intro y
  simp only [normProj, barDiffRaw, evalCoeff_liftChain_finRange, evalCoeff]
  -- Pair faces k = m and k = m + 1; all other faces still have an entry equal to 1.
  have hface_eq : barFace ⟨m.val, by omega⟩ e = barFace ⟨m.val + 1, by omega⟩ e := by
    rcases e with ⟨g, f⟩
    dsimp only at hm
    by_cases hm0 : m.val = 0
    · have hm' : m = 0 := Fin.ext hm0
      subst hm'
      simp only [barFace, Fin.val_zero, ↓reduceDIte, Nat.zero_add, Nat.one_ne_zero]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [↓reduceDIte, hm, mul_one]
        apply Prod.ext
        · rfl
        · funext i; exact Fin.elim0 i
      · have hne : ¬ (1 = n + 1) := by omega
        simp only [hne, ↓reduceDIte, hm, mul_one]
        apply Prod.ext
        · rfl
        · funext i
          dsimp only [mergeTuple]
          by_cases hi0 : i.val = 0
          · have h1 : ¬ (i.val < 1 - 1) := by omega
            have h2 : i.val = 1 - 1 := by omega
            rw [if_neg h1, if_pos h2]
            have h0 : (⟨1 - 1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
            rw [h0, hm, one_mul]
            apply congrArg f; apply Fin.ext; dsimp only [Fin.val_succ]; omega
          · have h1 : ¬ (i.val < 1 - 1) := by omega
            have h2 : ¬ (i.val = 1 - 1) := by omega
            rw [if_neg h1, if_neg h2]
            rfl
    · by_cases hmlast : m.val = n
      · have hne1 : ¬ (m.val = n + 1) := by omega
        have heq3 : m.val + 1 = n + 1 := by omega
        simp only [barFace, hm0, hne1, heq3, Nat.add_one_ne_zero, ↓reduceDIte]
        apply Prod.ext
        · rfl
        · funext i
          dsimp only [mergeTuple]
          by_cases h1 : i.val < m.val - 1
          · rw [if_pos h1]
          · have h2 : i.val = m.val - 1 := by omega
            rw [if_neg h1, if_pos h2]
            have hm_eq : (⟨m.val - 1 + 1, by omega⟩ : Fin (n + 1)) = m := by apply Fin.ext; dsimp only; omega
            rw [hm_eq, hm, mul_one]
            apply congrArg f; apply Fin.ext; dsimp only; omega
      · have hne1 : ¬ (m.val = n + 1) := by omega
        have hne3 : ¬ (m.val + 1 = n + 1) := by omega
        simp only [barFace, hm0, hne1, hne3, Nat.add_one_ne_zero, ↓reduceDIte]
        apply Prod.ext
        · rfl
        · funext i
          dsimp only [mergeTuple]
          by_cases h1 : i.val < m.val - 1
          · have h1' : i.val < m.val + 1 - 1 := by omega
            rw [if_pos h1, if_pos h1']
          · by_cases h2 : i.val = m.val - 1
            · have h1' : i.val < m.val + 1 - 1 := by omega
              rw [if_neg h1, if_pos h2, if_pos h1']
              have hm_eq : (⟨m.val - 1 + 1, by omega⟩ : Fin (n + 1)) = m := by apply Fin.ext; dsimp only; omega
              rw [hm_eq, hm, mul_one]
              apply congrArg f; apply Fin.ext; dsimp only; omega
            · by_cases h3 : i.val = m.val
              · have h1' : ¬ (i.val < m.val + 1 - 1) := by omega
                have h2' : i.val = m.val + 1 - 1 := by omega
                rw [if_neg h1, if_neg h2, if_neg h1', if_pos h2']
                have hm_eq : (⟨m.val + 1 - 1, by omega⟩ : Fin (n + 1)) = m := by apply Fin.ext; dsimp only; omega
                rw [hm_eq, hm, one_mul]
                apply congrArg f; apply Fin.ext; dsimp only; omega
              · have h1' : ¬ (i.val < m.val + 1 - 1) := by omega
                have h2' : ¬ (i.val = m.val + 1 - 1) := by omega
                rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2']
  have hother : ∀ k : Fin (n + 2), k.val ≠ m.val → k.val ≠ m.val + 1 →
      evalCoeff (normProjRaw (barFace k e)) y = 0 := by
    intro k hkm hkm1
    rw [evalCoeff_normProjRaw_eq]
    have hnot : ¬ (y.1 = (barFace k e).1 ∧ y.2.1 = (barFace k e).2) := by
      intro ⟨_, h2⟩
      have hne1 : ∀ i : Fin n, (barFace k e).2 i ≠ 1 := fun i => h2 ▸ y.2.2 i
      rcases e with ⟨g, f⟩
      dsimp only at hm
      by_cases hk0 : k.val = 0
      · simp only [barFace, hk0, ↓reduceDIte] at hne1
        have hidx : (⟨m.val - 1, by omega⟩ : Fin n).succ = m := by apply Fin.ext; simp only [Fin.val_succ]; omega
        exact hne1 ⟨m.val - 1, by omega⟩ (by rw [hidx]; exact hm)
      · by_cases hklast : k.val = n + 1
        · simp only [barFace, hklast, Nat.add_one_ne_zero, ↓reduceDIte] at hne1
          have hidx : (⟨m.val, by omega⟩ : Fin (n + 1)) = m := Fin.ext rfl
          exact hne1 ⟨m.val, by omega⟩ (by rw [hidx]; exact hm)
        · simp only [barFace, hk0, hklast, ↓reduceDIte] at hne1
          by_cases hlt : m.val < k.val - 1
          · have h := hne1 ⟨m.val, by omega⟩
            simp only [mergeTuple, hlt, ↓reduceIte] at h
            exact h hm
          · have hm_pos : 1 ≤ m.val := by omega
            have hgt1 : ¬ (m.val - 1 < k.val - 1) := by omega
            have hgt2 : ¬ (m.val - 1 = k.val - 1) := by omega
            have h := hne1 ⟨m.val - 1, by omega⟩
            simp only [mergeTuple, hgt1, hgt2, ↓reduceIte] at h
            have hidx : (⟨m.val - 1 + 1, by omega⟩ : Fin (n + 1)) = m := by apply Fin.ext; dsimp only; omega
            rw [hidx] at h
            exact h hm
    simp only [hnot, ↓reduceIte]
  let a : Fin (n + 2) := ⟨m.val, by omega⟩
  let b : Fin (n + 2) := ⟨m.val + 1, by omega⟩
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [a, b] at this; omega
  let v : Int := signInt m.val * evalCoeff (normProjRaw (barFace a e)) y
  have hsum : finSumInt (fun k : Fin (n + 2) => signInt k.val * evalCoeff (normProjRaw (barFace k e)) y) =
      finSumInt (fun k : Fin (n + 2) => (if k = a then v else 0) + (if k = b then -v else 0)) := by
    apply finSumInt_congr; intro k
    by_cases hka : k = a
    · subst hka; simp only [hab, ↓reduceIte, Int.add_zero, v, a]
    · by_cases hkb : k = b
      · subst hkb
        have hba : b ≠ a := Ne.symm hab
        simp only [hba, ↓reduceIte, Int.zero_add, v, a, b]
        rw [← hface_eq, signInt_succ, Int.neg_mul]
      · have hkm : k.val ≠ m.val := fun h => hka (Fin.ext h)
        have hkm1 : k.val ≠ m.val + 1 := fun h => hkb (Fin.ext h)
        simp only [hka, hkb, ↓reduceIte, Int.add_zero, hother k hkm hkm1, Int.mul_zero]
  rw [hsum, finSumInt_add, finSumInt_ite_single a v, finSumInt_ite_single b (-v)]
  omega

private lemma nbarDiff_normProj {G : Type} [Group G] [DecidableEq G] (n : Nat)
    (x : Chain (BarElem G (n + 1))) :
    ChainEquiv (nbarDiff n (normProj (n + 1) x)) (normProj n (barDiff n x)) := by
  simp only [nbarDiff, normProj, barDiff, liftChain_comp]
  apply chainEquiv_liftChain_of_basis
  intro e
  unfold normProjRaw
  split
  · simp only [liftChain, List.append_nil, map_one_mul_id]
    exact chainEquiv_refl _
  · rename_i h _
    have hex : ∃ m : Fin (n + 1), e.2 m = 1 := by
      -- Constructively extract an index m with e.2 m = 1 using fin induction
      have hfind : ∀ {k : Nat} (f : Fin k → G), (¬ ∀ i, f i ≠ 1) → ∃ m : Fin k, f m = 1 := by
        intro k f hf
        induction k with
        | zero => exact absurd (fun i => Fin.elim0 i) hf
        | succ k ih =>
          by_cases h0 : f 0 = 1
          · exact ⟨0, h0⟩
          · have htail : ¬ ∀ i : Fin k, f i.succ ≠ 1 := fun ht =>
              hf (fun i => Fin.cases h0 ht i)
            obtain ⟨m, hm⟩ := ih (fun i => f i.succ) htail
            exact ⟨m.succ, hm⟩
      exact hfind e.2 h
    obtain ⟨m, hm⟩ := hex
    simp only [liftChain]
    exact chainEquiv_symm (normProj_barDiff_degen e m hm)

private lemma normProj_incl {G : Type} [Group G] [DecidableEq G] {n : Nat}
    (x : Chain (NBarElem G n)) :
    ChainEquiv (normProj n (liftChain (fun e : NBarElem G n => [(1, (e.1, e.2.1))]) x)) x := by
  simp only [normProj, liftChain_comp]
  apply chainEquiv_liftChain_id
  intro e y
  simp only [liftChain, List.append_nil, map_one_mul_id, evalCoeff_normProjRaw_eq,
    evalCoeff, Int.add_zero]
  by_cases hy : y = e
  · subst hy; simp only [↓reduceIte, and_self]
  · have hne : ¬ (y.1 = e.1 ∧ y.2.1 = e.2.1) := fun ⟨h1, h2⟩ => hy (Prod.ext h1 (Subtype.ext h2))
    simp only [hy, hne, ↓reduceIte]

private lemma nbarHomotopy_normProj {G : Type} [Group G] [DecidableEq G] (n : Nat)
    (x : Chain (BarElem G n)) :
    ChainEquiv (nbarHomotopy n (normProj n x)) (normProj (n + 1) (barHomotopy n x)) := by
  simp only [nbarHomotopy, normProj, barHomotopy, liftChain_comp]
  apply chainEquiv_liftChain_of_basis
  intro e y
  simp only [liftChain, List.append_nil, map_one_mul_id]
  unfold normProjRaw
  split
  · simp only [liftChain, List.append_nil, map_one_mul_id]
  · rename_i h _
    simp only [liftChain, evalCoeff]
    have hnot : ¬ ∀ i : Fin (n + 1), consTuple e.1 e.2 i ≠ 1 := by
      intro hall
      apply h
      intro i
      have hi := hall i.succ
      simpa only [consTuple, Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] using hi
    split
    · rename_i h' _; exact absurd h' hnot
    · rfl

private lemma nbarAug_normProj {G : Type} [Group G] [DecidableEq G]
    (x : Chain (BarElem G 0)) :
    ChainEquiv (nbarAug (normProj 0 x)) (barAug x) := by
  simp only [nbarAug, normProj, barAug, liftChain_comp]
  apply chainEquiv_liftChain_of_basis
  intro e u
  simp only [normProjRaw, decAllNeOne, liftChain, List.map_cons, List.map_nil, List.append_nil,
    Int.mul_one, evalCoeff]

private lemma normProj_barAugSec {G : Type} [Group G] [DecidableEq G]
    (x : Chain Unit) :
    ChainEquiv (normProj 0 (barAugSec (G := G) x)) (nbarAugSec (G := G) x) := by
  simp only [normProj, barAugSec, nbarAugSec, liftChain_comp]
  apply chainEquiv_liftChain_of_basis
  intro _ y
  simp only [liftChain, normProjRaw, decAllNeOne, List.map_cons, List.map_nil, List.append_nil,
    Int.mul_one, evalCoeff]

private lemma part1_bar_resolutions (G : Type) [Group G] [DecidableEq G] :
    (∀ x : Chain (BarElem G 1), ChainEquiv (barAug (barDiff 0 x)) []) ∧
    (∀ n (x : Chain (BarElem G (n + 2))), ChainEquiv (barDiff n (barDiff (n + 1) x)) []) ∧
    (∀ x : Chain (BarElem G 0), ChainEquiv (barDiff 0 (barHomotopy 0 x) ++ barAugSec (barAug x)) x) ∧
    (∀ n (x : Chain (BarElem G (n + 1))), ChainEquiv (barDiff (n + 1) (barHomotopy (n + 1) x) ++
        barHomotopy n (barDiff n x)) x) ∧
    (∀ n (x : Chain (BarElem G (n + 1))), ChainEquiv (nbarDiff n (normProj (n + 1) x)) (normProj n (barDiff n x))) ∧
    (∀ x : Chain (NBarElem G 1), ChainEquiv (nbarAug (nbarDiff 0 x)) []) ∧
    (∀ n (x : Chain (NBarElem G (n + 2))), ChainEquiv (nbarDiff n (nbarDiff (n + 1) x)) []) ∧
    (∀ x : Chain (NBarElem G 0), ChainEquiv (nbarDiff 0 (nbarHomotopy 0 x) ++ nbarAugSec (nbarAug x)) x) ∧
    (∀ n (x : Chain (NBarElem G (n + 1))), ChainEquiv (nbarDiff (n + 1) (nbarHomotopy (n + 1) x) ++
        nbarHomotopy n (nbarDiff n x)) x) := by
  refine ⟨barAug_barDiff, barDiff_barDiff, barHomotopy_zero_eq, barHomotopy_succ_eq,
    nbarDiff_normProj, ?_, ?_, ?_, ?_⟩
  · intro x
    let ix : Chain (BarElem G 1) := liftChain (fun e : NBarElem G 1 => [(1, (e.1, e.2.1))]) x
    have h1 : ChainEquiv (nbarDiff 0 (normProj 1 ix)) (nbarDiff 0 x) :=
      chainEquiv_liftChain_congr _ (normProj_incl x)
    have h2 : ChainEquiv (nbarAug (nbarDiff 0 x)) (nbarAug (normProj 0 (barDiff 0 ix))) :=
      chainEquiv_liftChain_congr _ (chainEquiv_trans (chainEquiv_symm h1) (nbarDiff_normProj 0 ix))
    exact chainEquiv_trans h2 (chainEquiv_trans (nbarAug_normProj _) (barAug_barDiff ix))
  · intro n x
    let ix : Chain (BarElem G (n + 2)) := liftChain (fun e : NBarElem G (n + 2) => [(1, (e.1, e.2.1))]) x
    have h1 : ChainEquiv (nbarDiff (n + 1) (normProj (n + 2) ix)) (nbarDiff (n + 1) x) :=
      chainEquiv_liftChain_congr _ (normProj_incl x)
    have h2 : ChainEquiv (nbarDiff n (nbarDiff (n + 1) x))
        (nbarDiff n (normProj (n + 1) (barDiff (n + 1) ix))) :=
      chainEquiv_liftChain_congr _ (chainEquiv_trans (chainEquiv_symm h1) (nbarDiff_normProj (n + 1) ix))
    have h3 : ChainEquiv (normProj n (barDiff n (barDiff (n + 1) ix))) [] :=
      chainEquiv_trans (chainEquiv_liftChain_congr _ (barDiff_barDiff n ix)) (chainEquiv_refl [])
    exact chainEquiv_trans h2 (chainEquiv_trans (nbarDiff_normProj n _) h3)
  · intro x
    let ix : Chain (BarElem G 0) := liftChain (fun e : NBarElem G 0 => [(1, (e.1, e.2.1))]) x
    have h1 : ChainEquiv (nbarDiff 0 (nbarHomotopy 0 x)) (normProj 0 (barDiff 0 (barHomotopy 0 ix))) :=
      chainEquiv_trans
        (chainEquiv_liftChain_congr _ (chainEquiv_liftChain_congr _ (chainEquiv_symm (normProj_incl x))))
        (chainEquiv_trans (chainEquiv_liftChain_congr _ (nbarHomotopy_normProj 0 ix))
          (nbarDiff_normProj 0 _))
    have h2 : ChainEquiv (nbarAugSec (nbarAug x)) (normProj 0 (barAugSec (barAug ix))) :=
      chainEquiv_trans
        (chainEquiv_liftChain_congr _
          (chainEquiv_trans (chainEquiv_liftChain_congr _ (chainEquiv_symm (normProj_incl x)))
            (nbarAug_normProj ix)))
        (chainEquiv_symm (normProj_barAugSec (G := G) _))
    have h3 : ChainEquiv (normProj 0 (barDiff 0 (barHomotopy 0 ix)) ++ normProj 0 (barAugSec (barAug ix)))
        (normProj 0 ix) := by
      have happ : normProj 0 (barDiff 0 (barHomotopy 0 ix) ++ barAugSec (barAug ix)) =
          normProj 0 (barDiff 0 (barHomotopy 0 ix)) ++ normProj 0 (barAugSec (barAug ix)) :=
        liftChain_append _ _ _
      rw [← happ]
      exact chainEquiv_liftChain_congr _ (barHomotopy_zero_eq ix)
    exact chainEquiv_trans (chainEquiv_append h1 h2) (chainEquiv_trans h3 (normProj_incl x))
  · intro n x
    let ix : Chain (BarElem G (n + 1)) := liftChain (fun e : NBarElem G (n + 1) => [(1, (e.1, e.2.1))]) x
    have h1 : ChainEquiv (nbarDiff (n + 1) (nbarHomotopy (n + 1) x))
        (normProj (n + 1) (barDiff (n + 1) (barHomotopy (n + 1) ix))) :=
      chainEquiv_trans
        (chainEquiv_liftChain_congr _ (chainEquiv_liftChain_congr _ (chainEquiv_symm (normProj_incl x))))
        (chainEquiv_trans (chainEquiv_liftChain_congr _ (nbarHomotopy_normProj (n + 1) ix))
          (nbarDiff_normProj (n + 1) _))
    have h2 : ChainEquiv (nbarHomotopy n (nbarDiff n x))
        (normProj (n + 1) (barHomotopy n (barDiff n ix))) :=
      chainEquiv_trans
        (chainEquiv_liftChain_congr _
          (chainEquiv_trans (chainEquiv_liftChain_congr _ (chainEquiv_symm (normProj_incl x)))
            (nbarDiff_normProj n ix)))
        (nbarHomotopy_normProj n _)
    have h3 : ChainEquiv (normProj (n + 1) (barDiff (n + 1) (barHomotopy (n + 1) ix)) ++
        normProj (n + 1) (barHomotopy n (barDiff n ix))) (normProj (n + 1) ix) := by
      have happ : normProj (n + 1) (barDiff (n + 1) (barHomotopy (n + 1) ix) ++ barHomotopy n (barDiff n ix)) =
          normProj (n + 1) (barDiff (n + 1) (barHomotopy (n + 1) ix)) ++
          normProj (n + 1) (barHomotopy n (barDiff n ix)) := liftChain_append _ _ _
      rw [← happ]
      exact chainEquiv_liftChain_congr _ (barHomotopy_succ_eq n ix)
    exact chainEquiv_trans (chainEquiv_append h1 h2) (chainEquiv_trans h3 (normProj_incl x))

/-! ## Section 3: Part 2 — Coinvariants `ℤ ⊗_{ℤ[G]} B̄_*(G) ≅ C_*^cell(BG)` -/

private lemma barFace_snd_eq_nerveFace {G : Type} [Group G] {n : Nat}
    (k : Fin (n + 2)) (g : G) (f : Fin (n + 1) → G) :
    (barFace k (g, f)).2 = nerveFace k f := by
  simp only [barFace, nerveFace]
  split
  · rfl
  · split <;> rfl

private lemma part2_coinvariants (G : Type) [Group G] [DecidableEq G] :
    (∀ n (x : Chain (NBarElem G (n + 1))),
      ChainEquiv (cellBGDiff n (coinvMap (n + 1) x)) (coinvMap n (nbarDiff n x))) ∧
    (∀ n (y : Chain (CellBG G n)), ChainEquiv (coinvMap n (coinvSec n y)) y) ∧
    (∀ n (h : G) (x : Chain (NBarElem G n)),
      ChainEquiv (coinvMap n (nbarAct n h x)) (coinvMap n x)) ∧
    (∀ n (y : Chain (CellBG G (n + 2))), ChainEquiv (cellBGDiff n (cellBGDiff (n + 1) y)) []) := by
  have hcomm : ∀ n (x : Chain (NBarElem G (n + 1))),
      ChainEquiv (cellBGDiff n (coinvMap (n + 1) x)) (coinvMap n (nbarDiff n x)) := by
    intro n x
    simp only [cellBGDiff, coinvMap, nbarDiff, liftChain_comp]
    apply chainEquiv_liftChain_of_basis
    intro e y
    simp only [liftChain, List.append_nil, map_one_mul_id, barDiffRaw,
      evalCoeff_liftChain_finRange]
    apply finSumInt_congr
    intro k
    congr 1
    rw [← barFace_snd_eq_nerveFace k e.1 e.2.1]
    unfold cellBGProjRaw normProjRaw
    cases decAllNeOne (barFace k (e.1, e.2.1)).2 <;>
      simp only [liftChain, List.append_nil, map_one_mul_id, evalCoeff]
  have hsec : ∀ n (y : Chain (CellBG G n)), ChainEquiv (coinvMap n (coinvSec n y)) y := by
    intro n y
    simp only [coinvMap, coinvSec, liftChain_comp]
    apply chainEquiv_liftChain_id
    intro c z
    simp only [liftChain, List.append_nil, map_one_mul_id]
  have hact : ∀ n (h : G) (x : Chain (NBarElem G n)),
      ChainEquiv (coinvMap n (nbarAct n h x)) (coinvMap n x) := by
    intro n h x
    simp only [coinvMap, nbarAct, liftChain_comp]
    apply chainEquiv_liftChain_of_basis
    intro e z
    simp only [liftChain, List.append_nil, map_one_mul_id]
  refine ⟨hcomm, hsec, hact, ?_⟩
  intro n y
  have h1 : ChainEquiv (cellBGDiff n (cellBGDiff (n + 1) y))
      (cellBGDiff n (cellBGDiff (n + 1) (coinvMap (n + 2) (coinvSec (n + 2) y)))) :=
    chainEquiv_liftChain_congr _ (chainEquiv_liftChain_congr _ (chainEquiv_symm (hsec (n + 2) y)))
  have h2 : ChainEquiv (cellBGDiff n (cellBGDiff (n + 1) (coinvMap (n + 2) (coinvSec (n + 2) y))))
      (coinvMap n (nbarDiff n (nbarDiff (n + 1) (coinvSec (n + 2) y)))) :=
    chainEquiv_trans (chainEquiv_liftChain_congr _ (hcomm (n + 1) _)) (hcomm n _)
  have h3 : ChainEquiv (coinvMap n (nbarDiff n (nbarDiff (n + 1) (coinvSec (n + 2) y)))) [] :=
    chainEquiv_trans (chainEquiv_liftChain_congr _ ((part1_bar_resolutions G).2.2.2.2.2.2.1 n _))
      (chainEquiv_refl [])
  exact chainEquiv_trans h1 (chainEquiv_trans h2 h3)

/-! ## Section 4: Part 3 — Strict 2-Group `𝔾` and Duskin Nerve `N𝔾` -/

private lemma duskin_bdry_inv (𝔾 : Strict2Group) (h : 𝔾.H) :
    𝔾.bdry h⁻¹ = (𝔾.bdry h)⁻¹ := by
  have hm : 𝔾.bdry h⁻¹ * 𝔾.bdry h = 1 := by
    rw [← 𝔾.bdry_mul, inv_mul_cancel, 𝔾.bdry_one]
  exact eq_inv_of_mul_eq_one_left hm

private lemma duskin_simplicial (𝔾 : Strict2Group) (t : Duskin3 𝔾) :
    duskinFace2 𝔾 0 (duskinFace3 𝔾 1 t) = duskinFace2 𝔾 0 (duskinFace3 𝔾 0 t) ∧
    duskinFace2 𝔾 0 (duskinFace3 𝔾 2 t) = duskinFace2 𝔾 1 (duskinFace3 𝔾 0 t) ∧
    duskinFace2 𝔾 0 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 0 t) ∧
    duskinFace2 𝔾 1 (duskinFace3 𝔾 2 t) = duskinFace2 𝔾 1 (duskinFace3 𝔾 1 t) ∧
    duskinFace2 𝔾 1 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 1 t) ∧
    duskinFace2 𝔾 2 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 2 t) := by
  rcases t with ⟨g₁, g₂, g₃, h₀₁₂, h₁₂₃, h₀₂₃⟩
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  change 𝔾.bdry (h₀₂₃ * h₀₁₂ * (𝔾.act g₁ h₁₂₃)⁻¹) * g₁ * (𝔾.bdry h₁₂₃ * g₂ * g₃) =
    𝔾.bdry h₀₂₃ * (𝔾.bdry h₀₁₂ * g₁ * g₂) * g₃
  rw [𝔾.bdry_mul, 𝔾.bdry_mul, duskin_bdry_inv, 𝔾.equivar]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

private lemma duskinDiff1_zero (𝔾 : Strict2Group) (x : Chain (DuskinCell1 𝔾)) :
    ChainEquiv (duskinDiff1 𝔾 x) [] := by
  apply chainEquiv_liftChain_zero
  intro _ u
  cases u
  simp only [evalCoeff, ↓reduceIte]; omega

private lemma duskinDiff2_proj_eq (𝔾 : Strict2Group) (t : Duskin2 𝔾) :
    ChainEquiv (duskinDiff2 𝔾 (duskinProj2Raw 𝔾 t))
      (liftChain (duskinProj1Raw 𝔾)
        ((List.finRange 3).map (fun k => (signInt k.val, duskinFace2 𝔾 k t)))) := by
  unfold duskinProj2Raw
  split
  · rename_i h
    intro y
    simp only [duskinDiff2, liftChain, List.append_nil]
    rw [evalCoeff_map_scale, Int.one_mul]
  · rename_i h
    have hdeg : (t.1 = 1 ∧ t.2.2 = 1) ∨ (t.2.1 = 1 ∧ t.2.2 = 1) := by
      by_cases h1 : t.1 = 1 ∧ t.2.2 = 1
      · exact Or.inl h1
      · by_cases h2 : t.2.1 = 1 ∧ t.2.2 = 1
        · exact Or.inr h2
        · exact absurd ⟨h1, h2⟩ h
    intro y
    simp only [duskinDiff2, liftChain, evalCoeff]
    rw [evalCoeff_liftChain_finRange]
    have hsum3 : ∀ f : Fin 3 → Int, finSumInt f = f 0 + f 1 + f 2 := fun f => by
      change f 0 + (f 1 + (f 2 + 0)) = f 0 + f 1 + f 2; omega
    rw [hsum3]
    have ht0 : signInt (0 : Fin 3).val = 1 := rfl
    have ht1 : signInt (1 : Fin 3).val = -1 := rfl
    have ht2 : signInt (2 : Fin 3).val = 1 := rfl
    rw [ht0, ht1, ht2]
    rcases t with ⟨g₁, g₂, h'⟩
    have h1 : evalCoeff (duskinProj1Raw 𝔾 1) y = 0 := by
      simp only [duskinProj1Raw, ne_eq, not_true_eq_false, ↓reduceDIte, evalCoeff]
    rcases hdeg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hf0 : duskinFace2 𝔾 0 (1, g₂, 1) = g₂ := rfl
      have hf1 : duskinFace2 𝔾 1 (1, g₂, 1) = g₂ := by
        change 𝔾.bdry 1 * 1 * g₂ = g₂; rw [𝔾.bdry_one, one_mul, one_mul]
      have hf2 : duskinFace2 𝔾 2 (1, g₂, 1) = 1 := rfl
      rw [hf0, hf1, hf2, h1]; omega
    · have hf0 : duskinFace2 𝔾 0 (g₁, 1, 1) = 1 := rfl
      have hf1 : duskinFace2 𝔾 1 (g₁, 1, 1) = g₁ := by
        change 𝔾.bdry 1 * g₁ * 1 = g₁; rw [𝔾.bdry_one, one_mul, mul_one]
      have hf2 : duskinFace2 𝔾 2 (g₁, 1, 1) = g₁ := rfl
      rw [hf0, hf1, hf2, h1]; omega

private lemma finSumInt_3 (f : Fin 3 → Int) : finSumInt f = f 0 + f 1 + f 2 := by
  change f 0 + (f 1 + (f 2 + 0)) = f 0 + f 1 + f 2; omega

private lemma finSumInt_4 (f : Fin 4 → Int) : finSumInt f = f 0 + f 1 + f 2 + f 3 := by
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = f 0 + f 1 + f 2 + f 3; omega

private lemma duskinDiff2_duskinDiff3 (𝔾 : Strict2Group) (x : Chain (DuskinCell3 𝔾)) :
    ChainEquiv (duskinDiff2 𝔾 (duskinDiff3 𝔾 x)) [] := by
  rw [duskinDiff2, duskinDiff3, liftChain_comp]
  apply chainEquiv_liftChain_zero
  intro c
  rw [liftChain_comp]
  have hstep : ChainEquiv
      (liftChain (fun t => duskinDiff2 𝔾 (duskinProj2Raw 𝔾 t))
        ((List.finRange 4).map (fun k => (signInt k.val, duskinFace3 𝔾 k c.1))))
      (liftChain (fun t => liftChain (duskinProj1Raw 𝔾)
          ((List.finRange 3).map (fun i => (signInt i.val, duskinFace2 𝔾 i t))))
        ((List.finRange 4).map (fun k => (signInt k.val, duskinFace3 𝔾 k c.1)))) :=
    chainEquiv_liftChain_of_basis (duskinDiff2_proj_eq 𝔾) _
  refine chainEquiv_trans hstep ?_
  intro y
  rw [evalCoeff_liftChain_finRange, finSumInt_4]
  simp only [evalCoeff, evalCoeff_liftChain_finRange, finSumInt_3]
  have hs0 : signInt (0 : Fin 4).val = 1 := rfl
  have hs1 : signInt (1 : Fin 4).val = -1 := rfl
  have hs2 : signInt (2 : Fin 4).val = 1 := rfl
  have hs3 : signInt (3 : Fin 4).val = -1 := rfl
  have ht0 : signInt (0 : Fin 3).val = 1 := rfl
  have ht1 : signInt (1 : Fin 3).val = -1 := rfl
  have ht2 : signInt (2 : Fin 3).val = 1 := rfl
  rw [hs0, hs1, hs2, hs3, ht0, ht1, ht2]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := duskin_simplicial 𝔾 c.1
  rw [e1, e2, e3, e4, e5, e6]
  omega

private lemma part3_strict2group (𝔾 : Strict2Group) :
    (∀ (t : Duskin3 𝔾),
      duskinFace2 𝔾 0 (duskinFace3 𝔾 1 t) = duskinFace2 𝔾 0 (duskinFace3 𝔾 0 t) ∧
      duskinFace2 𝔾 0 (duskinFace3 𝔾 2 t) = duskinFace2 𝔾 1 (duskinFace3 𝔾 0 t) ∧
      duskinFace2 𝔾 0 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 0 t) ∧
      duskinFace2 𝔾 1 (duskinFace3 𝔾 2 t) = duskinFace2 𝔾 1 (duskinFace3 𝔾 1 t) ∧
      duskinFace2 𝔾 1 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 1 t) ∧
      duskinFace2 𝔾 2 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 2 t)) ∧
    (∀ x, ChainEquiv (duskinDiff1 𝔾 x) []) ∧
    (∀ x, ChainEquiv (duskinDiff1 𝔾 (duskinDiff2 𝔾 x)) []) ∧
    (∀ x, ChainEquiv (duskinDiff2 𝔾 (duskinDiff3 𝔾 x)) []) :=
  ⟨duskin_simplicial 𝔾, duskinDiff1_zero 𝔾, fun _ => duskinDiff1_zero 𝔾 _, duskinDiff2_duskinDiff3 𝔾⟩

/-! ## Section 5: Part 4 — Reduction to `BG` (`H = 1`) and Fiber Sequence `B²G₂ → B𝔾 → BG₁` -/

private lemma fin1_eq (i : Fin 1) : i = 0 := Fin.ext (by omega)

private lemma part4a_ofGroup (G : Type) [Group G] [DecidableEq G] :
    (∀ x, ChainEquiv (groupToBG1 G (duskinDiff2 (Strict2Group.ofGroup G) x))
      (cellBGDiff 1 (groupToBG2 G x))) ∧
    (∀ x, ChainEquiv (groupToBG2 G (duskinDiff3 (Strict2Group.ofGroup G) x))
      (cellBGDiff 2 (groupToBG3 G x))) ∧
    (InjectiveMod (groupToBG1 G) ∧ SurjectiveMod (groupToBG1 G)) ∧
    (InjectiveMod (groupToBG2 G) ∧ SurjectiveMod (groupToBG2 G)) ∧
    (InjectiveMod (groupToBG3 G) ∧ SurjectiveMod (groupToBG3 G)) := by
  have h12 : ∀ x, ChainEquiv (groupToBG1 G (duskinDiff2 (Strict2Group.ofGroup G) x))
      (cellBGDiff 1 (groupToBG2 G x)) := by
    intro x
    simp only [groupToBG1, groupToBG2, duskinDiff2, cellBGDiff, liftChain_comp]
    apply chainEquiv_liftChain_of_basis
    intro c y
    simp only [liftChain, List.append_nil, map_one_mul_id, evalCoeff_liftChain_finRange]
    apply finSumInt_congr; intro k
    congr 1
    have hface : nerveFace k (fun i : Fin 2 => if i.val = 0 then c.1.1 else c.1.2.1) =
        fun _ : Fin 1 => duskinFace2 (Strict2Group.ofGroup G) k c.1 := by
      funext i
      rw [fin1_eq i]
      rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => rfl
      | 1 =>
        change c.1.1 * c.1.2.1 = 1 * c.1.1 * c.1.2.1
        rw [one_mul]
      | 2 => rfl
      | _ + 3 => omega
    refine Eq.trans ?_ (congrArg (fun f => evalCoeff (cellBGProjRaw f) y) hface.symm)
    unfold duskinProj1Raw cellBGProjRaw
    split
    · rename_i hg
      simp only [liftChain, List.append_nil, map_one_mul_id]
      split
      · rfl
      · rename_i hno _; exact absurd (fun _ => hg) hno
    · rename_i hg
      simp only [liftChain]
      split
      · rename_i hok _; exact absurd (hok 0) hg
      · rfl
  have h23 : ∀ x, ChainEquiv (groupToBG2 G (duskinDiff3 (Strict2Group.ofGroup G) x))
      (cellBGDiff 2 (groupToBG3 G x)) := by
    intro x
    simp only [groupToBG2, groupToBG3, duskinDiff3, cellBGDiff, liftChain_comp]
    apply chainEquiv_liftChain_of_basis
    intro c y
    simp only [liftChain, List.append_nil, map_one_mul_id, evalCoeff_liftChain_finRange]
    apply finSumInt_congr; intro k
    congr 1
    have hface : nerveFace k (fun i : Fin 3 =>
        if i.val = 0 then c.1.1 else if i.val = 1 then c.1.2.1 else c.1.2.2.1) =
        fun i : Fin 2 =>
          if i.val = 0 then (duskinFace3 (Strict2Group.ofGroup G) k c.1).1
          else (duskinFace3 (Strict2Group.ofGroup G) k c.1).2.1 := by
      rcases c with ⟨⟨g₁, g₂, g₃, h₁, h₂, h₃⟩, _⟩
      funext i
      rcases k with ⟨kv, hkv⟩
      rcases i with ⟨iv, hiv⟩
      match kv, iv with
      | 0, 0 => rfl
      | 0, 1 => rfl
      | 1, 0 => change g₁ * g₂ = 1 * g₁ * g₂; rw [one_mul]
      | 1, 1 => rfl
      | 2, 0 => rfl
      | 2, 1 => change g₂ * g₃ = 1 * g₂ * g₃; rw [one_mul]
      | 3, 0 => rfl
      | 3, 1 => rfl
      | _ + 4, _ | _, _ + 2 => omega
    refine Eq.trans ?_ (congrArg (fun f => evalCoeff (cellBGProjRaw f) y) hface.symm)
    unfold duskinProj2Raw cellBGProjRaw
    have hiff : (¬ ((duskinFace3 (Strict2Group.ofGroup G) k c.1).1 = 1 ∧
            (duskinFace3 (Strict2Group.ofGroup G) k c.1).2.2 = 1) ∧
        ¬ ((duskinFace3 (Strict2Group.ofGroup G) k c.1).2.1 = 1 ∧
            (duskinFace3 (Strict2Group.ofGroup G) k c.1).2.2 = 1)) ↔
        (∀ i : Fin 2, (if i.val = 0 then (duskinFace3 (Strict2Group.ofGroup G) k c.1).1
            else (duskinFace3 (Strict2Group.ofGroup G) k c.1).2.1) ≠ 1) := by
      constructor
      · intro ⟨h1, h2⟩ i
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => simp only [↓reduceIte]; intro heq; exact h1 ⟨heq, rfl⟩
        | 1 => simp only [Nat.one_ne_zero, ↓reduceIte]; intro heq; exact h2 ⟨heq, rfl⟩
        | _ + 2 => omega
      · intro hall
        exact ⟨fun ⟨heq, _⟩ => hall 0 heq, fun ⟨heq, _⟩ => hall 1 heq⟩
    split
    · rename_i hok
      simp only [liftChain, List.append_nil, map_one_mul_id]
      split
      · rfl
      · rename_i hno _; exact absurd (hiff.mp hok) hno
    · rename_i hok
      simp only [liftChain]
      split
      · rename_i hyes _; exact absurd (hiff.mpr hyes) hok
      · rfl
  let inv1 : CellBG G 1 → Chain (DuskinCell1 (Strict2Group.ofGroup G)) :=
    fun c => [(1, ⟨c.1 0, c.2 0⟩)]
  let inv2 : CellBG G 2 → Chain (DuskinCell2 (Strict2Group.ofGroup G)) := fun c =>
    [(1, ⟨(c.1 0, c.1 1, ()), fun h => c.2 0 h.1, fun h => c.2 1 h.1⟩)]
  let inv3 : CellBG G 3 → Chain (DuskinCell3 (Strict2Group.ofGroup G)) := fun c =>
    [(1, ⟨(c.1 0, c.1 1, c.1 2, (), (), ()),
      fun h => c.2 0 h.1, fun h => c.2 1 h.1, fun h => c.2 2 h.1⟩)]
  refine ⟨h12, h23,
    ⟨injectiveMod_of_left_inv (G := inv1) (fun a y => by
      simp only [liftChain, List.append_nil, map_one_mul_id, inv1]),
     surjectiveMod_of_right_inv (G := inv1) (fun b y => by
      have heq : (⟨fun _ : Fin 1 => b.1 0, fun _ => b.2 0⟩ : CellBG G 1) = b := by
        apply Subtype.ext; funext i; rw [fin1_eq i]
      simp only [liftChain, List.append_nil, map_one_mul_id, inv1, heq])⟩,
    ⟨injectiveMod_of_left_inv (G := inv2) (fun a y => by
      have heq : (⟨(a.1.1, a.1.2.1, ()), fun h => a.2.1 ⟨h.1, rfl⟩,
          fun h => a.2.2 ⟨h.1, rfl⟩⟩ : DuskinCell2 (Strict2Group.ofGroup G)) = a := by
        rcases a with ⟨⟨g₁, g₂, ⟨⟩⟩, ha⟩; rfl
      simp only [liftChain, List.append_nil, map_one_mul_id, inv2]
      exact congrArg (fun z => evalCoeff [(1, z)] y) heq),
     surjectiveMod_of_right_inv (G := inv2) (fun b y => by
      have heq : (⟨fun i : Fin 2 => if i.val = 0 then b.1 0 else b.1 1, fun i => by
          rcases i with ⟨iv, hiv⟩
          match iv with
          | 0 => exact b.2 0
          | 1 => exact b.2 1
          | _ + 2 => omega⟩ : CellBG G 2) = b := by
        apply Subtype.ext; funext i
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => omega
      simp only [liftChain, List.append_nil, map_one_mul_id, inv2, heq])⟩,
    ⟨injectiveMod_of_left_inv (G := inv3) (fun a y => by
      have heq : (⟨(a.1.1, a.1.2.1, a.1.2.2.1, (), (), ()),
          fun h => a.2.1 ⟨h.1, rfl, rfl⟩, fun h => a.2.2.1 ⟨h.1, rfl, rfl⟩,
          fun h => a.2.2.2 ⟨h.1, rfl, rfl⟩⟩ : DuskinCell3 (Strict2Group.ofGroup G)) = a := by
        rcases a with ⟨⟨g₁, g₂, g₃, ⟨⟩, ⟨⟩, ⟨⟩⟩, ha⟩; rfl
      simp only [liftChain, List.append_nil, map_one_mul_id, inv3]
      exact congrArg (fun z => evalCoeff [(1, z)] y) heq),
     surjectiveMod_of_right_inv (G := inv3) (fun b y => by
      have heq : (⟨fun i : Fin 3 => if i.val = 0 then b.1 0 else if i.val = 1 then b.1 1 else b.1 2,
          fun i => by
            rcases i with ⟨iv, hiv⟩
            match iv with
            | 0 => exact b.2 0
            | 1 => exact b.2 1
            | 2 => exact b.2 2
            | _ + 3 => omega⟩ : CellBG G 3) = b := by
        apply Subtype.ext; funext i
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | _ + 3 => omega
      simp only [liftChain, List.append_nil, map_one_mul_id, inv3, heq])⟩⟩

private lemma part4b_extension (G₁ G₂ : Type) [Group G₁] [CommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂]
    (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
    (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
    (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂) :
    (∀ x, ChainEquiv (extProj2 G₁ G₂ act h1 h2 h3
        (duskinDiff3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) x))
      (cellBGDiff 2 (extProj3 G₁ G₂ act h1 h2 h3 x))) ∧
    (∀ x, ChainEquiv (duskinDiff2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
        (extIncl2 G₁ G₂ act h1 h2 h3 x)) []) ∧
    (∀ x, ChainEquiv (duskinDiff3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
        (extIncl3 G₁ G₂ act h1 h2 h3 x))
      (extIncl2 G₁ G₂ act h1 h2 h3 (k2Diff3 G₂ x))) ∧
    (∀ x, ChainEquiv (extProj2 G₁ G₂ act h1 h2 h3 (extIncl2 G₁ G₂ act h1 h2 h3 x)) []) ∧
    (∀ x, ChainEquiv (extProj3 G₁ G₂ act h1 h2 h3 (extIncl3 G₁ G₂ act h1 h2 h3 x)) []) ∧
    SurjectiveMod (extProj2 G₁ G₂ act h1 h2 h3) ∧
    SurjectiveMod (extProj3 G₁ G₂ act h1 h2 h3) ∧
    InjectiveMod (extIncl2 G₁ G₂ act h1 h2 h3) ∧
    InjectiveMod (extIncl3 G₁ G₂ act h1 h2 h3) := by
  have hproj_comm : ∀ x, ChainEquiv (extProj2 G₁ G₂ act h1 h2 h3
        (duskinDiff3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) x))
      (cellBGDiff 2 (extProj3 G₁ G₂ act h1 h2 h3 x)) := by
    intro x
    simp only [extProj2, extProj3, duskinDiff3, cellBGDiff, liftChain_comp]
    apply chainEquiv_liftChain_of_basis
    intro c y
    rcases c with ⟨⟨g₁, g₂, g₃, h₁, h₂, h₃⟩, hc⟩
    let f3 : Fin 3 → G₁ := fun i => if i.val = 0 then g₁ else if i.val = 1 then g₂ else g₃
    have hface : ∀ k : Fin 4,
        (fun i : Fin 2 =>
          if i.val = 0 then (duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) k
            (g₁, g₂, g₃, h₁, h₂, h₃)).1
          else (duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) k
            (g₁, g₂, g₃, h₁, h₂, h₃)).2.1) = nerveFace k f3 := by
      intro k; funext i
      rcases k with ⟨kv, hkv⟩
      rcases i with ⟨iv, hiv⟩
      match kv, iv with
      | 0, 0 => rfl
      | 0, 1 => rfl
      | 1, 0 => change 1 * g₁ * g₂ = g₁ * g₂; rw [one_mul]
      | 1, 1 => rfl
      | 2, 0 => rfl
      | 2, 1 => change 1 * g₂ * g₃ = g₂ * g₃; rw [one_mul]
      | 3, 0 => rfl
      | 3, 1 => rfl
      | _ + 4, _ | _, _ + 2 => omega
    have hproj_step : ∀ k : Fin 4,
        evalCoeff (liftChain (fun d : DuskinCell2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) =>
            cellBGProjRaw (fun i : Fin 2 => if i.val = 0 then d.1.1 else d.1.2.1))
          (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
            (duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) k
              (g₁, g₂, g₃, h₁, h₂, h₃)))) y =
        evalCoeff (cellBGProjRaw (nerveFace k f3)) y := by
      intro k
      refine Eq.trans ?_ (congrArg (fun f => evalCoeff (cellBGProjRaw f) y) (hface k))
      unfold duskinProj2Raw cellBGProjRaw
      split
      · simp only [liftChain, List.append_nil, map_one_mul_id]
        rfl
      · rename_i hnd
        simp only [liftChain, evalCoeff]
        have hnot : ¬ ∀ i : Fin 2,
            (if i.val = 0 then (duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) k
              (g₁, g₂, g₃, h₁, h₂, h₃)).1
            else (duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) k
              (g₁, g₂, g₃, h₁, h₂, h₃)).2.1) ≠ 1 := by
          intro hall
          apply hnd
          exact ⟨fun ⟨heq, _⟩ => hall 0 heq, fun ⟨heq, _⟩ => hall 1 heq⟩
        split
        · rename_i hok _; exact absurd hok hnot
        · rfl
    simp only [evalCoeff_liftChain_finRange]
    refine Eq.trans (finSumInt_congr (fun k => congrArg (signInt k.val * ·) (hproj_step k))) ?_
    unfold cellBGProjRaw
    split
    · simp only [liftChain, List.append_nil, map_one_mul_id, evalCoeff_liftChain_finRange]
      rfl
    · rename_i hno _
      simp only [liftChain, evalCoeff]
      have hbar_degen : ChainEquiv (coinvMap 2 (normProj 2 (barDiffRaw (1, f3)))) [] := by
        have hfind : ∃ m : Fin 3, f3 m = 1 := by
          by_cases h0 : f3 0 = 1
          · exact ⟨0, h0⟩
          · by_cases h1' : f3 1 = 1
            · exact ⟨1, h1'⟩
            · by_cases h2' : f3 2 = 1
              · exact ⟨2, h2'⟩
              · exfalso; apply hno; intro i
                rcases i with ⟨iv, hiv⟩
                match iv with
                | 0 => exact h0
                | 1 => exact h1'
                | 2 => exact h2'
                | _ + 3 => omega
        obtain ⟨m, hm⟩ := hfind
        exact chainEquiv_trans (chainEquiv_liftChain_congr _ (normProj_barDiff_degen (1, f3) m hm))
          (chainEquiv_refl [])
      have hby := hbar_degen y
      simp only [coinvMap, normProj, barDiffRaw, liftChain_comp, evalCoeff_liftChain_finRange,
        evalCoeff] at hby
      rw [← hby]
      apply finSumInt_congr; intro k; congr 1
      rw [← barFace_snd_eq_nerveFace k (1 : G₁) f3]
      unfold normProjRaw
      cases decAllNeOne (barFace k (1, f3)).snd <;>
        simp only [liftChain, List.append_nil, map_one_mul_id, evalCoeff]
  have hincl2_diff : ∀ x, ChainEquiv (duskinDiff2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
      (extIncl2 G₁ G₂ act h1 h2 h3 x)) [] := by
    intro x
    simp only [duskinDiff2, extIncl2, liftChain_comp]
    apply chainEquiv_liftChain_zero
    intro c y
    simp only [liftChain, List.append_nil, map_one_mul_id, evalCoeff_liftChain_finRange, evalCoeff]
    refine Eq.trans (finSumInt_congr (fun k => ?_)) (finSumInt_zero 3)
    have h1' : duskinFace2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) k (1, 1, c.1) = 1 := by
      rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => rfl
      | 1 => change 1 * 1 * 1 = (1 : G₁); rw [one_mul, one_mul]
      | 2 => rfl
      | _ + 3 => omega
    rw [h1']
    unfold duskinProj1Raw; split
    · rename_i hne; exact absurd rfl hne
    · simp only [evalCoeff, Int.mul_zero]
  have hincl3_diff : ∀ x, ChainEquiv (duskinDiff3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
        (extIncl3 G₁ G₂ act h1 h2 h3 x))
      (extIncl2 G₁ G₂ act h1 h2 h3 (k2Diff3 G₂ x)) := by
    intro x
    simp only [duskinDiff3, extIncl3, extIncl2, k2Diff3, liftChain_comp]
    apply chainEquiv_liftChain_of_basis
    intro c y
    rcases c with ⟨⟨a, b⟩, ha, hb⟩
    simp only [liftChain, List.append_nil, map_one_mul_id]
    rw [evalCoeff_liftChain_finRange, finSumInt_4]
    have hs0 : signInt (0 : Fin 4).val = 1 := rfl
    have hs1 : signInt (1 : Fin 4).val = -1 := rfl
    have hs2 : signInt (2 : Fin 4).val = 1 := rfl
    have hs3 : signInt (3 : Fin 4).val = -1 := rfl
    rw [hs0, hs1, hs2, hs3]
    have hd1 : duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) 1
        (1, 1, 1, a, a * b, b) = ((1, 1, b) : Duskin2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)) := by
      have h11 : (1 : G₁) * 1 * 1 = 1 := by rw [one_mul, one_mul]
      exact Prod.ext h11 rfl
    have hd2 : duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) 2
        (1, 1, 1, a, a * b, b) = ((1, 1, 1) : Duskin2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)) := by
      have h11 : (1 : G₁) * 1 * 1 = 1 := by rw [one_mul, one_mul]
      have hh : b * a * (act 1 (a * b))⁻¹ = 1 := by rw [h1, mul_comm b a, mul_inv_cancel]
      exact Prod.ext rfl (Prod.ext h11 hh)
    have hp1 : evalCoeff (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
        (duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) 1
          (1, 1, 1, a, a * b, b))) y =
        if y = ⟨(1, 1, b), fun h => hb h.2, fun h => hb h.2⟩ then 1 else 0 := by
      rw [hd1]; unfold duskinProj2Raw; split
      · simp only [evalCoeff, Int.add_zero]
      · rename_i hno; exact absurd ⟨fun h => hb h.2, fun h => hb h.2⟩ hno
    have hp2 : evalCoeff (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
        (duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) 2
          (1, 1, 1, a, a * b, b))) y = 0 := by
      rw [hd2]; unfold duskinProj2Raw; split
      · rename_i hok; exact absurd ⟨rfl, rfl⟩ hok.1
      · rfl
    have hp3 : evalCoeff (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
        (duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) 3
          (1, 1, 1, a, a * b, b))) y =
        if y = ⟨(1, 1, a), fun h => ha h.2, fun h => ha h.2⟩ then 1 else 0 := by
      change evalCoeff (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) (1, 1, a)) y = _
      unfold duskinProj2Raw; split
      · simp only [evalCoeff, Int.add_zero]
      · rename_i hno; exact absurd ⟨fun h => ha h.2, fun h => ha h.2⟩ hno
    rw [hp1, hp2, hp3]
    by_cases hab : a * b ≠ 1
    · have hp0 : evalCoeff (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
          (duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) 0
            (1, 1, 1, a, a * b, b))) y =
          if y = ⟨(1, 1, a * b), fun h => hab h.2, fun h => hab h.2⟩ then 1 else 0 := by
        change evalCoeff (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) (1, 1, a * b)) y = _
        unfold duskinProj2Raw; split
        · simp only [evalCoeff, Int.add_zero]
        · rename_i hno; exact absurd ⟨fun h => hab h.2, fun h => hab h.2⟩ hno
      have hrhs : evalCoeff (liftChain (fun c : K2Cell2 G₂ =>
            ([(1, (⟨(1, 1, c.1), fun h => c.2 h.2, fun h => c.2 h.2⟩ :
              DuskinCell2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)))] :
              Chain (DuskinCell2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3))))
            ((if h : a * b ≠ 1 then [(1, ⟨a * b, h⟩)] else []) ++
              [(-1, ⟨b, hb⟩), (-1, ⟨a, ha⟩)])) y =
          (if y = ⟨(1, 1, a * b), fun h => hab h.2, fun h => hab h.2⟩ then 1 else 0) +
          (if y = ⟨(1, 1, b), fun h => hb h.2, fun h => hb h.2⟩ then -1 else 0) +
          (if y = ⟨(1, 1, a), fun h => ha h.2, fun h => ha h.2⟩ then -1 else 0) := by
        rw [dif_pos hab]
        simp only [List.cons_append, List.nil_append, liftChain, List.map_cons, List.map_nil,
          List.append_nil, evalCoeff, Int.mul_one]
        omega
      rw [hp0, hrhs]
      have hneg : ∀ (P : Prop) [Decidable P], (if P then (-1 : Int) else 0) = -(if P then 1 else 0) :=
        fun P _ => by split <;> rfl
      simp only [hneg]
      omega
    · have heq1 : a * b = 1 := by
        by_cases h : a * b = 1
        · exact h
        · exact absurd h hab
      have hp0 : evalCoeff (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
          (duskinFace3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) 0
            (1, 1, 1, a, a * b, b))) y = 0 := by
        change evalCoeff (duskinProj2Raw (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) (1, 1, a * b)) y = 0
        unfold duskinProj2Raw; split
        · rename_i hok; exact absurd ⟨rfl, heq1⟩ hok.1
        · rfl
      have hrhs : evalCoeff (liftChain (fun c : K2Cell2 G₂ =>
            ([(1, (⟨(1, 1, c.1), fun h => c.2 h.2, fun h => c.2 h.2⟩ :
              DuskinCell2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)))] :
              Chain (DuskinCell2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3))))
            ((if h : a * b ≠ 1 then [(1, ⟨a * b, h⟩)] else []) ++
              [(-1, ⟨b, hb⟩), (-1, ⟨a, ha⟩)])) y =
          (if y = ⟨(1, 1, b), fun h => hb h.2, fun h => hb h.2⟩ then -1 else 0) +
          (if y = ⟨(1, 1, a), fun h => ha h.2, fun h => ha h.2⟩ then -1 else 0) := by
        rw [dif_neg hab]
        simp only [List.nil_append, liftChain, List.map_cons, List.map_nil, List.append_nil,
          List.cons_append, evalCoeff, Int.mul_one]
        omega
      rw [hp0, hrhs]
      have hneg : ∀ (P : Prop) [Decidable P], (if P then (-1 : Int) else 0) = -(if P then 1 else 0) :=
        fun P _ => by split <;> rfl
      simp only [hneg]
      omega
  have hpi2 : ∀ x, ChainEquiv (extProj2 G₁ G₂ act h1 h2 h3 (extIncl2 G₁ G₂ act h1 h2 h3 x)) [] := by
    intro x
    simp only [extProj2, extIncl2, liftChain_comp]
    apply chainEquiv_liftChain_zero
    intro c y
    simp only [liftChain, List.append_nil, map_one_mul_id, cellBGProjRaw, evalCoeff]
    split
    · rename_i hok _; exact absurd rfl (hok 0)
    · rfl
  have hpi3 : ∀ x, ChainEquiv (extProj3 G₁ G₂ act h1 h2 h3 (extIncl3 G₁ G₂ act h1 h2 h3 x)) [] := by
    intro x
    simp only [extProj3, extIncl3, liftChain_comp]
    apply chainEquiv_liftChain_zero
    intro c y
    simp only [liftChain, List.append_nil, map_one_mul_id, cellBGProjRaw, evalCoeff]
    split
    · rename_i hok _; exact absurd rfl (hok 0)
    · rfl
  let sec2 : CellBG G₁ 2 → Chain (DuskinCell2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)) :=
    fun c => [(1, ⟨(c.1 0, c.1 1, 1), fun h => c.2 0 h.1, fun h => c.2 1 h.1⟩)]
  let sec3 : CellBG G₁ 3 → Chain (DuskinCell3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)) :=
    fun c => [(1, ⟨(c.1 0, c.1 1, c.1 2, 1, 1, 1),
      fun h => c.2 0 h.1, fun h => c.2 1 h.1, fun h => c.2 2 h.1⟩)]
  let ret2 : DuskinCell2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) → Chain (K2Cell2 G₂) :=
    fun c => if h : c.1.2.2 ≠ 1 then [(1, ⟨c.1.2.2, h⟩)] else []
  let ret3 : DuskinCell3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) → Chain (K2Cell3 G₂) :=
    fun c =>
      if h : c.1.2.2.2.1 ≠ 1 ∧ c.1.2.2.2.2.2 ≠ 1 then
        [(1, ⟨(c.1.2.2.2.1, c.1.2.2.2.2.2), h⟩)]
      else []
  refine ⟨hproj_comm, hincl2_diff, hincl3_diff, hpi2, hpi3, ?_, ?_, ?_, ?_⟩
  · exact surjectiveMod_of_right_inv (G := sec2) (fun b y => by
      have heq : (fun i : Fin 2 => if i.val = 0 then b.1 0 else b.1 1) = b.1 := by
        funext i
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => omega
      simp only [liftChain, List.append_nil, map_one_mul_id, sec2, cellBGProjRaw, heq]
      split
      · simp only [evalCoeff]
      · rename_i hno _; exact absurd (heq.symm ▸ b.2) hno)
  · exact surjectiveMod_of_right_inv (G := sec3) (fun b y => by
      have heq : (fun i : Fin 3 =>
          if i.val = 0 then b.1 0 else if i.val = 1 then b.1 1 else b.1 2) = b.1 := by
        funext i
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | _ + 3 => omega
      simp only [liftChain, List.append_nil, map_one_mul_id, sec3, cellBGProjRaw, heq]
      split
      · simp only [evalCoeff]
      · rename_i hno _; exact absurd (heq.symm ▸ b.2) hno)
  · exact injectiveMod_of_left_inv (G := ret2) (fun a y => by
      simp only [liftChain, List.append_nil, map_one_mul_id, ret2]
      split
      · rfl
      · rename_i hno; exact absurd a.2 hno)
  · exact injectiveMod_of_left_inv (G := ret3) (fun a y => by
      simp only [liftChain, List.append_nil, map_one_mul_id, ret3]
      split
      · rfl
      · rename_i hno; exact absurd a.2 hno)

private theorem main_proof :
    (∀ (G : Type) [Group G] [DecidableEq G],
      (∀ x : Chain (BarElem G 1), ChainEquiv (barAug (barDiff 0 x)) []) ∧
      (∀ n (x : Chain (BarElem G (n + 2))), ChainEquiv (barDiff n (barDiff (n + 1) x)) []) ∧
      (∀ x : Chain (BarElem G 0), ChainEquiv (barDiff 0 (barHomotopy 0 x) ++ barAugSec (barAug x)) x) ∧
      (∀ n (x : Chain (BarElem G (n + 1))), ChainEquiv (barDiff (n + 1) (barHomotopy (n + 1) x) ++
          barHomotopy n (barDiff n x)) x) ∧
      (∀ n (x : Chain (BarElem G (n + 1))), ChainEquiv (nbarDiff n (normProj (n + 1) x)) (normProj n (barDiff n x))) ∧
      (∀ x : Chain (NBarElem G 1), ChainEquiv (nbarAug (nbarDiff 0 x)) []) ∧
      (∀ n (x : Chain (NBarElem G (n + 2))), ChainEquiv (nbarDiff n (nbarDiff (n + 1) x)) []) ∧
      (∀ x : Chain (NBarElem G 0), ChainEquiv (nbarDiff 0 (nbarHomotopy 0 x) ++ nbarAugSec (nbarAug x)) x) ∧
      (∀ n (x : Chain (NBarElem G (n + 1))), ChainEquiv (nbarDiff (n + 1) (nbarHomotopy (n + 1) x) ++
          nbarHomotopy n (nbarDiff n x)) x)) ∧
    (∀ (G : Type) [Group G] [DecidableEq G],
      (∀ n (x : Chain (NBarElem G (n + 1))), ChainEquiv (cellBGDiff n (coinvMap (n + 1) x)) (coinvMap n (nbarDiff n x))) ∧
      (∀ n (y : Chain (CellBG G n)), ChainEquiv (coinvMap n (coinvSec n y)) y) ∧
      (∀ n (h : G) (x : Chain (NBarElem G n)), ChainEquiv (coinvMap n (nbarAct n h x)) (coinvMap n x)) ∧
      (∀ n (y : Chain (CellBG G (n + 2))), ChainEquiv (cellBGDiff n (cellBGDiff (n + 1) y)) [])) ∧
    (∀ (𝔾 : Strict2Group),
      (∀ (t : Duskin3 𝔾),
        duskinFace2 𝔾 0 (duskinFace3 𝔾 1 t) = duskinFace2 𝔾 0 (duskinFace3 𝔾 0 t) ∧
        duskinFace2 𝔾 0 (duskinFace3 𝔾 2 t) = duskinFace2 𝔾 1 (duskinFace3 𝔾 0 t) ∧
        duskinFace2 𝔾 0 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 0 t) ∧
        duskinFace2 𝔾 1 (duskinFace3 𝔾 2 t) = duskinFace2 𝔾 1 (duskinFace3 𝔾 1 t) ∧
        duskinFace2 𝔾 1 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 1 t) ∧
        duskinFace2 𝔾 2 (duskinFace3 𝔾 3 t) = duskinFace2 𝔾 2 (duskinFace3 𝔾 2 t)) ∧
      (∀ x, ChainEquiv (duskinDiff1 𝔾 x) []) ∧
      (∀ x, ChainEquiv (duskinDiff1 𝔾 (duskinDiff2 𝔾 x)) []) ∧
      (∀ x, ChainEquiv (duskinDiff2 𝔾 (duskinDiff3 𝔾 x)) [])) ∧
    ((∀ (G : Type) [Group G] [DecidableEq G],
      (∀ x, ChainEquiv (groupToBG1 G (duskinDiff2 (Strict2Group.ofGroup G) x))
        (cellBGDiff 1 (groupToBG2 G x))) ∧
      (∀ x, ChainEquiv (groupToBG2 G (duskinDiff3 (Strict2Group.ofGroup G) x))
        (cellBGDiff 2 (groupToBG3 G x))) ∧
      (InjectiveMod (groupToBG1 G) ∧ SurjectiveMod (groupToBG1 G)) ∧
      (InjectiveMod (groupToBG2 G) ∧ SurjectiveMod (groupToBG2 G)) ∧
      (InjectiveMod (groupToBG3 G) ∧ SurjectiveMod (groupToBG3 G))) ∧
    (∀ (G₁ G₂ : Type) [Group G₁] [CommGroup G₂] [DecidableEq G₁] [DecidableEq G₂]
      (act : G₁ → G₂ → G₂) (h1 : ∀ h, act 1 h = h)
      (h2 : ∀ g₁ g₂ h, act (g₁ * g₂) h = act g₁ (act g₂ h))
      (h3 : ∀ g h₁ h₂, act g (h₁ * h₂) = act g h₁ * act g h₂),
      (∀ x, ChainEquiv (extProj2 G₁ G₂ act h1 h2 h3
          (duskinDiff3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3) x))
        (cellBGDiff 2 (extProj3 G₁ G₂ act h1 h2 h3 x))) ∧
      (∀ x, ChainEquiv (duskinDiff2 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
          (extIncl2 G₁ G₂ act h1 h2 h3 x)) []) ∧
      (∀ x, ChainEquiv (duskinDiff3 (Strict2Group.ofExtension G₁ G₂ act h1 h2 h3)
          (extIncl3 G₁ G₂ act h1 h2 h3 x))
        (extIncl2 G₁ G₂ act h1 h2 h3 (k2Diff3 G₂ x))) ∧
      (∀ x, ChainEquiv (extProj2 G₁ G₂ act h1 h2 h3 (extIncl2 G₁ G₂ act h1 h2 h3 x)) []) ∧
      (∀ x, ChainEquiv (extProj3 G₁ G₂ act h1 h2 h3 (extIncl3 G₁ G₂ act h1 h2 h3 x)) []) ∧
      SurjectiveMod (extProj2 G₁ G₂ act h1 h2 h3) ∧
      SurjectiveMod (extProj3 G₁ G₂ act h1 h2 h3) ∧
      InjectiveMod (extIncl2 G₁ G₂ act h1 h2 h3) ∧
      InjectiveMod (extIncl3 G₁ G₂ act h1 h2 h3))) :=
  ⟨fun G _ _ => part1_bar_resolutions G,
   fun G _ _ => part2_coinvariants G,
   part3_strict2group,
   ⟨fun G _ _ => part4a_ofGroup G, fun G₁ G₂ _ _ _ _ act h1 h2 h3 => part4b_extension G₁ G₂ act h1 h2 h3⟩⟩

end OMA.P_mo_310633

theorem OMA.solution : type_of% @OMA.S_mo_310633.main :=
  OMA.P_mo_310633.main_proof
