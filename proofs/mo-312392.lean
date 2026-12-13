import OMAStatements.S_mo_312392

namespace OMA.P_mo_312392

open OMA.S_mo_312392

private theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hat, htnd⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih htnd (fun x hx y hy h => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hbt, hba⟩
    have := hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hbt) hba.symm
    exact hat (this ▸ hbt)

private theorem nodup_flatMap_of {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hinner : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∈ f b → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hat, htnd⟩
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hinner a List.mem_cons_self,
            ih htnd (fun b hb => hinner b (List.mem_cons_of_mem _ hb))
              (fun b hb c hc => hdisj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)), ?_⟩
    intro x hxa y hyt hxy
    subst hxy
    rcases List.mem_flatMap.mp hyt with ⟨b, hbt, hxb⟩
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hbt) (fun h => hat (h ▸ hbt)) x hxa hxb

private theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hat, htnd⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem _) hat
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem _) hat
      | succ j =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih htnd (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hat, htnd⟩
    have ha2 : a ∈ l₂ := hsub a List.mem_cons_self
    have hperm : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha2
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hxt
      have hx2 : x ∈ l₂ := hsub x (List.mem_cons_of_mem _ hxt)
      have hxa : x ≠ a := fun h => hat (h ▸ hxt)
      have hmem := hperm.mem_iff.mp hx2
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd h hxa
      · exact h
    have hle := ih htnd hsub'
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen ⊢
    omega

private theorem mem_erase_ne_of_nodup {α : Type} [DecidableEq α] {l : List α} {a x : α}
    (hnd : l.Nodup) (hx : x ∈ l.erase a) : x ≠ a := by
  by_cases ha : a ∈ l
  · have hperm : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have hnd2 := hperm.nodup_iff.mp hnd
    rcases List.nodup_cons.mp hnd2 with ⟨ha_not, _⟩
    exact fun h => ha_not (h ▸ hx)
  · intro h; subst h
    have hsub : l.erase x = l := List.erase_of_not_mem ha
    rw [hsub] at hx; exact ha hx

private theorem kSub_le_of_subset {n k : Nat} (X Y : KSub n k)
    (hsub : ∀ a : Fin k, ∃ b : Fin k, Y.fn b = X.fn a) :
    ∀ a : Fin k, (Y.fn a).val ≤ (X.fn a).val := by
  have hgen : ∀ (m : Nat) (hm : m < k), (Y.fn ⟨m, hm⟩).val ≤ (X.fn ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero =>
      intro hm
      rcases hsub ⟨0, hm⟩ with ⟨b, hb⟩
      have h0 : (Y.fn ⟨0, hm⟩).val ≤ (Y.fn b).val := by
        by_cases hb0 : b.val = 0
        · have : b = ⟨0, hm⟩ := Fin.ext hb0; subst this; exact Nat.le_refl _
        · exact Nat.le_of_lt (Y.strict ⟨0, hm⟩ b (Nat.pos_of_ne_zero hb0))
      rw [hb] at h0; exact h0
    | succ m ih =>
      intro hm
      have hm' : m < k := Nat.lt_of_succ_lt hm
      rcases hsub ⟨m + 1, hm⟩ with ⟨b, hb⟩
      have hlt : (Y.fn ⟨m, hm'⟩).val < (Y.fn b).val := by
        rw [hb]; exact Nat.lt_of_le_of_lt (ih hm') (X.strict ⟨m, hm'⟩ ⟨m + 1, hm⟩ (Nat.lt_succ_self _))
      have hmb : m < b.val := by
        by_contra hle'
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle') with heq' | hlt'
        · have : b = ⟨m, hm'⟩ := Fin.ext heq'; rw [this] at hlt; exact Nat.lt_irrefl _ hlt
        · have := Y.strict b ⟨m, hm'⟩ hlt'; omega
      have hle2 : (Y.fn ⟨m + 1, hm⟩).val ≤ (Y.fn b).val := by
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hmb) with heq' | hlt'
        · have : (⟨m + 1, hm⟩ : Fin k) = b := Fin.ext heq'; rw [this]; exact Nat.le_refl _
        · exact Nat.le_of_lt (Y.strict ⟨m + 1, hm⟩ b hlt')
      rw [hb] at hle2; exact hle2
  intro a
  exact hgen a.val a.isLt


/-! ## Section 1: Basic `Bool`, `boolSum`, `boolProd`, `Char2Field`, and `fieldSum` lemmas -/

private theorem xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_comm_b (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_self_b (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem and_xor_b (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_and_b (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem boolSum_congr {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : boolSum l f = boolSum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [boolSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem boolSum_zero {α : Type} {l : List α} {f : α → Bool}
    (h : ∀ x ∈ l, f x = false) : boolSum l f = false := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [boolSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem boolSum_append {α : Type} (l₁ l₂ : List α) (f : α → Bool) :
    boolSum (l₁ ++ l₂) f = xor (boolSum l₁ f) (boolSum l₂ f) := by
  induction l₁ with
  | nil => simp [boolSum]
  | cons a t ih => dsimp only [List.cons_append, boolSum]; rw [ih, xor_assoc_b]

private theorem boolSum_add {α : Type} (l : List α) (f g : α → Bool) :
    boolSum l (fun x => xor (f x) (g x)) = xor (boolSum l f) (boolSum l g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [boolSum]
    rw [ih, xor_assoc_b, xor_assoc_b]
    congr 1
    rw [← xor_assoc_b (g a), xor_comm_b (g a), xor_assoc_b]

private theorem boolSum_and_l {α : Type} (l : List α) (c : Bool) (f : α → Bool) :
    (c && boolSum l f) = boolSum l (fun x => c && f x) := by
  induction l with
  | nil => simp [boolSum]
  | cons a t ih => dsimp only [boolSum]; rw [and_xor_b, ih]

private theorem boolSum_and_r {α : Type} (l : List α) (f : α → Bool) (c : Bool) :
    (boolSum l f && c) = boolSum l (fun x => f x && c) := by
  induction l with
  | nil => rfl
  | cons a t ih => dsimp only [boolSum]; rw [xor_and_b, ih]

private theorem boolSum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Bool) :
    boolSum l₁ (fun a => boolSum l₂ (fun b => f a b)) =
    boolSum l₂ (fun b => boolSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    dsimp only [boolSum]
    symm
    exact boolSum_zero (fun _ _ => rfl)
  | cons a t ih =>
    dsimp only [boolSum]
    rw [ih, ← boolSum_add]

private theorem boolSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Bool) :
    boolSum (l.map g) f = boolSum l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => dsimp only [List.map, boolSum]; rw [ih]

private theorem boolSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Bool) :
    boolSum (l.flatMap g) f = boolSum l (fun a => boolSum (g a) f) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, boolSum_append, boolSum, ih]

private theorem boolSum_perm {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → Bool) :
    boolSum l₁ f = boolSum l₂ f := by
  induction h with
  | nil => rfl
  | cons a _ ih => dsimp only [boolSum]; rw [ih]
  | swap a b t =>
    dsimp only [boolSum]
    rw [← xor_assoc_b, xor_comm_b (f b) (f a), xor_assoc_b]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem boolSum_single {α : Type} {l : List α} {f : α → Bool} {a₀ : α}
    (hnd : l.Nodup) (hmem : a₀ ∈ l) (hz : ∀ x ∈ l, x ≠ a₀ → f x = false) :
    boolSum l f = f a₀ := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    dsimp only [boolSum]
    rw [List.nodup_cons] at hnd
    by_cases ha : a = a₀
    · subst ha
      rw [boolSum_zero (fun x hx => hz x (List.mem_cons_of_mem _ hx) (fun h => hnd.1 (h ▸ hx)))]
      exact Bool.xor_false _
    · rw [hz a List.mem_cons_self ha, Bool.false_xor]
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact absurd rfl ha
      · exact ih hnd.2 ht (fun x hx hne => hz x (List.mem_cons_of_mem _ hx) hne)

private theorem boolSum_filter_eq {α : Type} (l : List α) (p : α → Bool) (f : α → Bool)
    (hz : ∀ x ∈ l, p x = false → f x = false) :
    boolSum l f = boolSum (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [boolSum, List.filter]
    cases hp : p a
    · rw [hz a List.mem_cons_self hp, Bool.false_xor]
      exact ih (fun x hx => hz x (List.mem_cons_of_mem _ hx))
    · dsimp only [boolSum]
      rw [ih (fun x hx => hz x (List.mem_cons_of_mem _ hx))]

private theorem boolSum_bij {α β : Type} {l₁ : List α} {l₂ : List β}
    {f : α → Bool} {g : β → Bool} (φ : α → β)
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hmem : ∀ a ∈ l₁, φ a ∈ l₂)
    (hinj : ∀ a₁ ∈ l₁, ∀ a₂ ∈ l₁, φ a₁ = φ a₂ → a₁ = a₂)
    (hsurj : ∀ b ∈ l₂, ∃ a ∈ l₁, φ a = b)
    (heq : ∀ a ∈ l₁, f a = g (φ a)) :
    boolSum l₁ f = boolSum l₂ g := by
  have hperm : (l₁.map φ).Perm l₂ := by
    have hnd_map : (l₁.map φ).Nodup := nodup_map_of_inj_on hnd₁ hinj
    rw [List.perm_ext_iff_of_nodup hnd_map hnd₂]
    intro b
    constructor
    · intro hb
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact hmem a ha
    · intro hb
      rcases hsurj b hb with ⟨a, ha, rfl⟩
      exact List.mem_map_of_mem ha
  rw [← boolSum_perm hperm g, boolSum_map]
  exact boolSum_congr heq

private theorem boolSum_eq_false_of_involution {α : Type} [DecidableEq α]
    (l : List α) (f : α → Bool) (ι : α → α)
    (hnd : l.Nodup)
    (hmem : ∀ x ∈ l, ι x ∈ l)
    (hinv : ∀ x ∈ l, ι (ι x) = x)
    (hne : ∀ x ∈ l, ι x ≠ x)
    (hf : ∀ x ∈ l, f (ι x) = f x) :
    boolSum l f = false := by
  have hgen : ∀ (k : Nat) (s : List α), s.length ≤ k → s.Nodup →
      (∀ x ∈ s, ι x ∈ s) → (∀ x ∈ s, ι (ι x) = x) →
      (∀ x ∈ s, ι x ≠ x) → (∀ x ∈ s, f (ι x) = f x) →
      boolSum s f = false := by
    intro k
    induction k with
    | zero =>
      intro s hlen
      cases s with
      | nil => intro _ _ _ _ _; rfl
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro s hlen hsnd hsmem hsinv hsne hsf
      cases s with
      | nil => rfl
      | cons a t =>
        have hia_mem : ι a ∈ a :: t := hsmem a List.mem_cons_self
        have hia_ne : ι a ≠ a := hsne a List.mem_cons_self
        have hia_t : ι a ∈ t := by
          rcases List.mem_cons.mp hia_mem with h | h
          · exact absurd h hia_ne
          · exact h
        have hnd_at : a ∉ t ∧ t.Nodup := List.nodup_cons.mp hsnd
        let s' := t.erase (ι a)
        have hperm_t : t.Perm (ι a :: s') := List.perm_cons_erase hia_t
        have hperm_s : (a :: t).Perm (a :: ι a :: s') := List.Perm.cons a hperm_t
        rw [boolSum_perm hperm_s f]
        dsimp only [boolSum]
        rw [← xor_assoc_b, hsf a List.mem_cons_self, xor_self_b, Bool.false_xor]
        have hs'_nd : s'.Nodup := (List.nodup_cons.mp (hperm_t.nodup_iff.mp hnd_at.2)).2
        have hs'_len : s'.length ≤ k := by
          have h1 : t.length = s'.length + 1 := by
            have := hperm_t.length_eq
            simpa using this
          simp only [List.length_cons] at hlen
          omega
        have hs'_mem_iff : ∀ x, x ∈ s' ↔ x ∈ a :: t ∧ x ≠ a ∧ x ≠ ι a := by
          intro x
          have h1 : x ∈ t ↔ x = ι a ∨ x ∈ s' := by
            rw [hperm_t.mem_iff, List.mem_cons]
          constructor
          · intro hx
            have hxt : x ∈ t := h1.mpr (Or.inr hx)
            refine ⟨List.mem_cons_of_mem _ hxt, fun h => hnd_at.1 (h ▸ hxt), fun h => ?_⟩
            have h2 := List.nodup_cons.mp (hperm_t.nodup_iff.mp hnd_at.2)
            exact h2.1 (h ▸ hx)
          · rintro ⟨hxat, hxa, hxia⟩
            have hxt : x ∈ t := by
              rcases List.mem_cons.mp hxat with h | h
              · exact absurd h hxa
              · exact h
            rcases h1.mp hxt with h | h
            · exact absurd h hxia
            · exact h
        apply ih s' hs'_len hs'_nd
        · intro x hx
          rcases (hs'_mem_iff x).mp hx with ⟨hxat, hxa, hxia⟩
          apply (hs'_mem_iff (ι x)).mpr
          refine ⟨hsmem x hxat, ?_, ?_⟩
          · intro h
            have := congrArg ι h
            rw [hsinv x hxat] at this
            exact hxia this
          · intro h
            have := congrArg ι h
            rw [hsinv x hxat, hsinv a List.mem_cons_self] at this
            exact hxa this
        · intro x hx; exact hsinv x ((hs'_mem_iff x).mp hx).1
        · intro x hx; exact hsne x ((hs'_mem_iff x).mp hx).1
        · intro x hx; exact hsf x ((hs'_mem_iff x).mp hx).1
  exact hgen l.length l (Nat.le_refl _) hnd hmem hinv hne hf

private theorem boolProd_congr {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : boolProd l f = boolProd l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [boolProd]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem boolProd_true {α : Type} {l : List α} {f : α → Bool}
    (h : ∀ x ∈ l, f x = true) : boolProd l f = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [boolProd]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem boolProd_eq_false_of_mem {α : Type} {l : List α} {f : α → Bool}
    {a : α} (hmem : a ∈ l) (hf : f a = false) : boolProd l f = false := by
  induction l with
  | nil => cases hmem
  | cons x t ih =>
    dsimp only [boolProd]
    rcases List.mem_cons.mp hmem with rfl | ht
    · rw [hf, Bool.false_and]
    · rw [ih ht, Bool.and_false]

private theorem boolProd_and {α : Type} (l : List α) (f g : α → Bool) :
    boolProd l (fun x => f x && g x) = (boolProd l f && boolProd l g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [boolProd]
    rw [ih]
    cases f a <;> cases g a <;> cases boolProd t f <;> cases boolProd t g <;> rfl

private theorem boolProd_perm {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → Bool) :
    boolProd l₁ f = boolProd l₂ f := by
  induction h with
  | nil => rfl
  | cons a _ ih => dsimp only [boolProd]; rw [ih]
  | swap a b t =>
    dsimp only [boolProd]
    cases f a <;> cases f b <;> cases boolProd t f <;> rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem boolProd_map {α β : Type} (l : List α) (g : α → β) (f : β → Bool) :
    boolProd (l.map g) f = boolProd l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => dsimp only [List.map, boolProd]; rw [ih]

private theorem boolProd_bij {α β : Type} {l₁ : List α} {l₂ : List β}
    {f : α → Bool} {g : β → Bool} (φ : α → β)
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hmem : ∀ a ∈ l₁, φ a ∈ l₂)
    (hinj : ∀ a₁ ∈ l₁, ∀ a₂ ∈ l₁, φ a₁ = φ a₂ → a₁ = a₂)
    (hsurj : ∀ b ∈ l₂, ∃ a ∈ l₁, φ a = b)
    (heq : ∀ a ∈ l₁, f a = g (φ a)) :
    boolProd l₁ f = boolProd l₂ g := by
  have hperm : (l₁.map φ).Perm l₂ := by
    have hnd_map : (l₁.map φ).Nodup := nodup_map_of_inj_on hnd₁ hinj
    rw [List.perm_ext_iff_of_nodup hnd_map hnd₂]
    intro b
    constructor
    · intro hb; rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; exact hmem a ha
    · intro hb; rcases hsurj b hb with ⟨a, ha, rfl⟩; exact List.mem_map_of_mem ha
  rw [← boolProd_perm hperm g, boolProd_map]
  exact boolProd_congr heq

/-! ### `Char2Field` and `fieldSum` lemmas -/

private theorem field_add_zero (K : Char2Field) (x : K.carrier) : K.add x K.zero = x := by
  rw [K.add_comm, K.zero_add]

private theorem field_mul_one (K : Char2Field) (x : K.carrier) : K.mul x K.one = x := by
  rw [K.mul_comm, K.one_mul]

private theorem field_right_distrib (K : Char2Field) (x y z : K.carrier) :
    K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm z x, K.mul_comm z y]

private theorem field_mul_zero (K : Char2Field) (x : K.carrier) : K.mul x K.zero = K.zero := by
  have h1 : K.add (K.mul x K.zero) (K.mul x K.zero) = K.mul x K.zero := by
    rw [← K.left_distrib, K.zero_add]
  rw [K.add_self] at h1
  exact h1.symm

private theorem field_zero_mul (K : Char2Field) (x : K.carrier) : K.mul K.zero x = K.zero := by
  rw [K.mul_comm, field_mul_zero]

private theorem field_inv_mul_cancel (K : Char2Field) {x : K.carrier} (hx : x ≠ K.zero) :
    K.mul (K.inv x) x = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel hx]

private theorem field_add_eq_zero_iff (K : Char2Field) (x y : K.carrier) :
    K.add x y = K.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (K.add x) h
    rw [← K.add_assoc, K.add_self, K.zero_add, field_add_zero] at h1
    exact h1.symm
  · intro h; subst h; exact K.add_self x

private theorem field_mul_eq_zero_right (K : Char2Field) {a b : K.carrier}
    (ha : a ≠ K.zero) (hab : K.mul a b = K.zero) : b = K.zero := by
  have h1 := congrArg (K.mul (K.inv a)) hab
  rw [← K.mul_assoc, field_inv_mul_cancel K ha, K.one_mul, field_mul_zero] at h1
  exact h1

private theorem boolToK_xor (K : Char2Field) (a b : Bool) :
    boolToK K (xor a b) = K.add (boolToK K a) (boolToK K b) := by
  cases a <;> cases b <;> simp [boolToK, K.zero_add, field_add_zero, K.add_self]

private theorem boolToK_and (K : Char2Field) (a b : Bool) :
    boolToK K (a && b) = K.mul (boolToK K a) (boolToK K b) := by
  cases a <;> cases b <;> simp [boolToK, field_zero_mul, field_mul_zero, K.one_mul]

private theorem fieldSum_congr (K : Char2Field) {α : Type} {l : List α} {f g : α → K.carrier}
    (h : ∀ x ∈ l, f x = g x) : fieldSum K l f = fieldSum K l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [fieldSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem fieldSum_zero (K : Char2Field) {α : Type} {l : List α} {f : α → K.carrier}
    (h : ∀ x ∈ l, f x = K.zero) : fieldSum K l f = K.zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [fieldSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), K.zero_add]

private theorem fieldSum_add (K : Char2Field) {α : Type} (l : List α) (f g : α → K.carrier) :
    fieldSum K l (fun x => K.add (f x) (g x)) = K.add (fieldSum K l f) (fieldSum K l g) := by
  induction l with
  | nil => exact (K.zero_add K.zero).symm
  | cons a t ih =>
    dsimp only [fieldSum]
    rw [ih, K.add_assoc, K.add_assoc]
    congr 1
    rw [← K.add_assoc (g a), K.add_comm (g a), K.add_assoc]

private theorem fieldSum_mul_l (K : Char2Field) {α : Type} (l : List α) (c : K.carrier)
    (f : α → K.carrier) :
    K.mul c (fieldSum K l f) = fieldSum K l (fun x => K.mul c (f x)) := by
  induction l with
  | nil => exact field_mul_zero K c
  | cons a t ih => dsimp only [fieldSum]; rw [K.left_distrib, ih]

private theorem fieldSum_mul_r (K : Char2Field) {α : Type} (l : List α) (f : α → K.carrier)
    (c : K.carrier) :
    K.mul (fieldSum K l f) c = fieldSum K l (fun x => K.mul (f x) c) := by
  induction l with
  | nil => exact field_zero_mul K c
  | cons a t ih => dsimp only [fieldSum]; rw [field_right_distrib, ih]

private theorem fieldSum_swap (K : Char2Field) {α β : Type} (l₁ : List α) (l₂ : List β)
    (f : α → β → K.carrier) :
    fieldSum K l₁ (fun a => fieldSum K l₂ (fun b => f a b)) =
    fieldSum K l₂ (fun b => fieldSum K l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    dsimp only [fieldSum]
    symm
    exact fieldSum_zero K (fun _ _ => rfl)
  | cons a t ih =>
    dsimp only [fieldSum]
    rw [ih, ← fieldSum_add]

private theorem fieldSum_single (K : Char2Field) {α : Type} {l : List α} {f : α → K.carrier}
    {a₀ : α} (hnd : l.Nodup) (hmem : a₀ ∈ l) (hz : ∀ x ∈ l, x ≠ a₀ → f x = K.zero) :
    fieldSum K l f = f a₀ := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    dsimp only [fieldSum]
    rw [List.nodup_cons] at hnd
    by_cases ha : a = a₀
    · subst ha
      rw [fieldSum_zero K (fun x hx => hz x (List.mem_cons_of_mem _ hx) (fun h => hnd.1 (h ▸ hx)))]
      exact field_add_zero K _
    · rw [hz a List.mem_cons_self ha, K.zero_add]
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact absurd rfl ha
      · exact ih hnd.2 ht (fun x hx hne => hz x (List.mem_cons_of_mem _ hx) hne)

private theorem fieldSum_boolToK (K : Char2Field) {α : Type} (l : List α) (f : α → Bool) :
    fieldSum K l (fun x => boolToK K (f x)) = boolToK K (boolSum l f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [fieldSum, boolSum]
    rw [ih, ← boolToK_xor]

/-! ## Section 2: `Mat2`, `GL2`, Upper Unitriangular Subgroup, Transvections & Swaps -/

private theorem mat2Mul_assoc {n : Nat} (A B C : Mat2 n) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  funext i j
  dsimp only [mat2Mul]
  have hL : boolSum (List.finRange n) (fun k => boolSum (List.finRange n) (fun r => A i r && B r k) && C k j) =
      boolSum (List.finRange n) (fun k => boolSum (List.finRange n) (fun r => (A i r && B r k) && C k j)) :=
    boolSum_congr (fun k _ => boolSum_and_r _ _ _)
  have hR : boolSum (List.finRange n) (fun r => A i r && boolSum (List.finRange n) (fun k => B r k && C k j)) =
      boolSum (List.finRange n) (fun r => boolSum (List.finRange n) (fun k => A i r && (B r k && C k j))) :=
    boolSum_congr (fun r _ => boolSum_and_l _ _ _)
  rw [hL, hR, boolSum_swap]
  exact boolSum_congr (fun r _ => boolSum_congr (fun k _ => Bool.and_assoc _ _ _))

private theorem mat2Mul_one_left {n : Nat} (A : Mat2 n) : mat2Mul (mat2One n) A = A := by
  funext i j; dsimp only [mat2Mul, mat2One]
  rw [boolSum_single (List.nodup_finRange n) (List.mem_finRange i) (fun x _ hx => by
    rw [decide_eq_false (Ne.symm hx), Bool.false_and])]
  rw [decide_eq_true rfl, Bool.true_and]

private theorem mat2Mul_one_right {n : Nat} (A : Mat2 n) : mat2Mul A (mat2One n) = A := by
  funext i j; dsimp only [mat2Mul, mat2One]
  rw [boolSum_single (List.nodup_finRange n) (List.mem_finRange j) (fun x _ hx => by
    rw [decide_eq_false hx, Bool.and_false])]
  rw [decide_eq_true rfl, Bool.and_true]

private theorem gl2_ext {n : Nat} {A B : GL2 n} (h : A.mat = B.mat) : A = B := by
  have hinv : A.inv = B.inv := by
    calc A.inv = mat2Mul (mat2One n) A.inv := (mat2Mul_one_left _).symm
      _ = mat2Mul (mat2Mul B.inv B.mat) A.inv := by rw [B.inv_mul]
      _ = mat2Mul B.inv (mat2Mul A.mat A.inv) := by rw [mat2Mul_assoc, h]
      _ = mat2Mul B.inv (mat2One n) := by rw [A.mul_inv]
      _ = B.inv := mat2Mul_one_right _
  cases A; cases B; simp only [GL2.mk.injEq] at *; exact ⟨h, hinv⟩

private theorem gl2Mul_assoc {n : Nat} (A B C : GL2 n) :
    gl2Mul (gl2Mul A B) C = gl2Mul A (gl2Mul B C) :=
  gl2_ext (mat2Mul_assoc A.mat B.mat C.mat)

private theorem gl2Mul_one_left {n : Nat} (A : GL2 n) : gl2Mul (gl2One n) A = A :=
  gl2_ext (mat2Mul_one_left A.mat)

private theorem gl2Mul_one_right {n : Nat} (A : GL2 n) : gl2Mul A (gl2One n) = A :=
  gl2_ext (mat2Mul_one_right A.mat)

private theorem gl2Mul_inv_left {n : Nat} (A : GL2 n) : gl2Mul (gl2Inv A) A = gl2One n :=
  gl2_ext A.inv_mul

private theorem gl2Mul_inv_right {n : Nat} (A : GL2 n) : gl2Mul A (gl2Inv A) = gl2One n :=
  gl2_ext A.mul_inv

private theorem isUpperUnitriangular_one (n : Nat) : IsUpperUnitriangular (gl2One n) := by
  refine ⟨fun i => decide_eq_true rfl, fun i j hlt => ?_⟩
  exact decide_eq_false (fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt)

private theorem isUpperUnitriangular_mul {n : Nat} {A B : GL2 n}
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) :
    IsUpperUnitriangular (gl2Mul A B) := by
  constructor
  · intro i
    dsimp only [gl2Mul, mat2Mul]
    rw [boolSum_single (List.nodup_finRange n) (List.mem_finRange i) (fun k _ hk => by
      by_cases hki : k.val < i.val
      · rw [hA.2 i k hki, Bool.false_and]
      · have hik : i.val < k.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hki) (fun h => hk (Fin.ext h.symm))
        rw [hB.2 k i hik, Bool.and_false])]
    rw [hA.1 i, hB.1 i]; rfl
  · intro i j hji
    dsimp only [gl2Mul, mat2Mul]
    apply boolSum_zero
    intro k _
    by_cases hki : k.val < i.val
    · rw [hA.2 i k hki, Bool.false_and]
    · have hjk : j.val < k.val := Nat.lt_of_lt_of_le hji (Nat.le_of_not_lt hki)
      rw [hB.2 k j hjk, Bool.and_false]

private theorem isUpperUnitriangular_inv {n : Nat} {A : GL2 n}
    (hA : IsUpperUnitriangular A) : IsUpperUnitriangular (gl2Inv A) := by
  have hmain : ∀ d : Nat, ∀ i j : Fin n, n - i.val ≤ d → j.val ≤ i.val →
      A.inv i j = decide (i = j) := by
    intro d
    induction d with
    | zero => intro i _ hi; omega
    | succ d ih =>
      intro i j hid hji
      have hmul : mat2Mul A.mat A.inv i j = mat2One n i j :=
        congrFun (congrFun A.mul_inv i) j
      dsimp only [mat2Mul, mat2One] at hmul
      rw [boolSum_single (List.nodup_finRange n) (List.mem_finRange i) (fun k _ hk => by
        by_cases hki : k.val < i.val
        · rw [hA.2 i k hki, Bool.false_and]
        · have hik : i.val < k.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hki) (fun h => hk (Fin.ext h.symm))
          have hkd : n - k.val ≤ d := by omega
          have hjk : j.val ≤ k.val := Nat.le_trans hji (Nat.le_of_lt hik)
          rw [ih k j hkd hjk, decide_eq_false (fun h => by rw [h] at hik; omega), Bool.and_false])] at hmul
      rw [hA.1 i, Bool.true_and] at hmul
      exact hmul
  refine ⟨fun i => ?_, fun i j hlt => ?_⟩
  · dsimp only [gl2Inv]; rw [hmain n i i (Nat.sub_le n i.val) (Nat.le_refl _)]; exact decide_eq_true rfl
  · dsimp only [gl2Inv]
    rw [hmain n i j (Nat.sub_le n i.val) (Nat.le_of_lt hlt)]
    exact decide_eq_false (fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt)

private theorem mat2Transv_sq {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    mat2Mul (mat2Transv i j) (mat2Transv i j) = mat2One n := by
  funext r c
  dsimp only [mat2Mul, mat2Transv, mat2One]
  have hsplit : ∀ k : Fin n,
      (xor (decide (r = k)) (decide (r = i ∧ k = j)) &&
       xor (decide (k = c)) (decide (k = i ∧ c = j))) =
      xor (decide (r = k) && decide (k = c))
          (xor (decide (r = k) && decide (k = i ∧ c = j))
               (xor (decide (r = i ∧ k = j) && decide (k = c))
                    (decide (r = i ∧ k = j) && decide (k = i ∧ c = j)))) := by
    intro k
    rw [xor_and_b, and_xor_b, and_xor_b, xor_assoc_b]
  rw [boolSum_congr (fun k _ => hsplit k), boolSum_add, boolSum_add, boolSum_add]
  have h1 : boolSum (List.finRange n) (fun k => decide (r = k) && decide (k = c)) = decide (r = c) := by
    rw [boolSum_single (List.nodup_finRange n) (List.mem_finRange r) (fun k _ hk => by
      rw [decide_eq_false (Ne.symm hk), Bool.false_and])]
    rw [decide_eq_true rfl, Bool.true_and]
  have h2 : boolSum (List.finRange n) (fun k => decide (r = k) && decide (k = i ∧ c = j)) =
      decide (r = i ∧ c = j) := by
    rw [boolSum_single (List.nodup_finRange n) (List.mem_finRange r) (fun k _ hk => by
      rw [decide_eq_false (Ne.symm hk), Bool.false_and])]
    rw [decide_eq_true rfl, Bool.true_and]
  have h3 : boolSum (List.finRange n) (fun k => decide (r = i ∧ k = j) && decide (k = c)) =
      decide (r = i ∧ c = j) := by
    rw [boolSum_single (List.nodup_finRange n) (List.mem_finRange j) (fun k _ hk => by
      rw [decide_eq_false (fun h => hk h.2), Bool.false_and])]
    by_cases hri : r = i <;> by_cases hjc : j = c
    · subst hri; subst hjc; simp
    · subst hri; simp [hjc, Ne.symm hjc]
    · simp [hri]
    · simp [hri]
  have h4 : boolSum (List.finRange n) (fun k => decide (r = i ∧ k = j) && decide (k = i ∧ c = j)) = false := by
    apply boolSum_zero
    intro k _
    by_cases hkj : k = j
    · subst hkj
      have hfalse : decide (k = i ∧ c = k) = false := decide_eq_false (fun h => hij h.1.symm)
      rw [hfalse, Bool.and_false]
    · have hfalse : decide (r = i ∧ k = j) = false := decide_eq_false (fun h => hkj h.2)
      rw [hfalse, Bool.false_and]
  rw [h1, h2, h3, h4, Bool.xor_false, xor_self_b, Bool.xor_false]

private def gl2Transv {n : Nat} {i j : Fin n} (hij : i ≠ j) : GL2 n :=
  ⟨mat2Transv i j, mat2Transv i j, mat2Transv_sq hij, mat2Transv_sq hij⟩

private def swapFin {n : Nat} (i j x : Fin n) : Fin n :=
  if x = i then j else if x = j then i else x

private theorem swapFin_invol {n : Nat} (i j x : Fin n) : swapFin i j (swapFin i j x) = x := by
  dsimp only [swapFin]
  by_cases hxi : x = i
  · subst hxi
    by_cases hij : j = x
    · subst hij; simp
    · simp [hij]
  · by_cases hxj : x = j
    · subst hxj; simp [hxi]
    · simp [hxi, hxj]

private theorem mat2Swap_eq {n : Nat} (i j r c : Fin n) :
    mat2Swap i j r c = decide (c = swapFin i j r) := by
  dsimp only [mat2Swap, swapFin]
  by_cases hri : r = i
  · simp [hri]
  · by_cases hrj : r = j
    · subst hrj; simp [hri]
    · simp [hri, hrj, eq_comm]

private theorem mat2Swap_sq {n : Nat} (i j : Fin n) :
    mat2Mul (mat2Swap i j) (mat2Swap i j) = mat2One n := by
  funext r c
  dsimp only [mat2Mul, mat2One]
  rw [boolSum_congr (fun k _ => by rw [mat2Swap_eq, mat2Swap_eq])]
  rw [boolSum_single (List.nodup_finRange n) (List.mem_finRange (swapFin i j r)) (fun k _ hk => by
    rw [decide_eq_false hk, Bool.false_and])]
  rw [decide_eq_true rfl, Bool.true_and, swapFin_invol]
  by_cases hrc : r = c
  · subst hrc; simp
  · simp [hrc, Ne.symm hrc]

private def gl2Swap {n : Nat} (i j : Fin n) : GL2 n :=
  ⟨mat2Swap i j, mat2Swap i j, mat2Swap_sq i j, mat2Swap_sq i j⟩

/-! ## Section 3: Permutations, `detBool`, `allKSubs`, and Cauchy–Binet over `F_2` -/

private theorem mem_insertAt_iff {α : Type} (x : α) (l p : List α) :
    p ∈ insertAt x l ↔ ∃ l₁ l₂, l = l₁ ++ l₂ ∧ p = l₁ ++ x :: l₂ := by
  induction l generalizing p with
  | nil =>
    simp only [insertAt, List.mem_singleton]
    constructor
    · intro hp; exact ⟨[], [], rfl, hp⟩
    · rintro ⟨l₁, l₂, h1, h2⟩
      cases l₁ <;> cases l₂ <;> simp at h1 <;> simpa using h2
  | cons a t ih =>
    simp only [insertAt, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨[], a :: t, rfl, rfl⟩
      · rcases (ih q).mp hq with ⟨l₁, l₂, rfl, rfl⟩
        exact ⟨a :: l₁, l₂, rfl, rfl⟩
    · rintro ⟨l₁, l₂, h1, h2⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append] at h1 h2
        left; rw [h2, h1]
      | cons b r =>
        simp only [List.cons_append, List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        right
        exact ⟨r ++ x :: l₂, (ih _).mpr ⟨r, l₂, rfl, rfl⟩, by simpa using h2.symm⟩

private theorem perm_of_mem_insertAt {α : Type} {x : α} {l p : List α}
    (hp : p ∈ insertAt x l) : p.Perm (x :: l) := by
  rcases (mem_insertAt_iff x l p).mp hp with ⟨l₁, l₂, rfl, rfl⟩
  exact List.perm_middle

private theorem nodup_insertAt {α : Type} {x : α} {l : List α} (hx : x ∉ l) :
    (insertAt x l).Nodup := by
  induction l with
  | nil => simp [insertAt]
  | cons a t ih =>
    simp only [insertAt, List.nodup_cons, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, heq⟩
      have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
      have h1 := (List.cons.inj heq).1
      exact hxa h1.symm
    · exact nodup_map_of_inj_on (ih (fun hm => hx (List.mem_cons_of_mem _ hm))) (fun _ _ _ _ h => (List.cons.inj h).2)

private theorem mem_listPerms_iff {α : Type} {l p : List α} :
    p ∈ listPerms l ↔ p.Perm l := by
  induction l generalizing p with
  | nil => simp [listPerms, List.perm_nil]
  | cons a t ih =>
    simp only [listPerms, List.mem_flatMap, ih]
    constructor
    · rintro ⟨q, hqt, hpq⟩
      exact (perm_of_mem_insertAt hpq).trans (List.Perm.cons a hqt)
    · intro hpat
      have ha_mem : a ∈ p := hpat.mem_iff.mpr List.mem_cons_self
      rcases List.append_of_mem ha_mem with ⟨l₁, l₂, rfl⟩
      refine ⟨l₁ ++ l₂, ?_, (mem_insertAt_iff a (l₁ ++ l₂) _).mpr ⟨l₁, l₂, rfl, rfl⟩⟩
      have h1 : (a :: (l₁ ++ l₂)).Perm (a :: t) := List.perm_middle.symm.trans hpat
      exact (List.perm_cons a).mp h1

private theorem nodup_listPerms {α : Type} {l : List α} (hnd : l.Nodup) :
    (listPerms l).Nodup := by
  induction l with
  | nil => simp [listPerms]
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hat, htnd⟩
    dsimp only [listPerms]
    refine nodup_flatMap_of (ih htnd) (fun q hq => nodup_insertAt (fun haq => hat ((mem_listPerms_iff.mp hq).mem_iff.mp haq))) ?_
    intro q₁ hq₁ q₂ hq₂ hne p hp₁ hp₂
    rcases (mem_insertAt_iff a q₁ p).mp hp₁ with ⟨l₁, l₂, rfl, rfl⟩
    rcases (mem_insertAt_iff a q₂ _).mp hp₂ with ⟨r₁, r₂, rfl, heq⟩
    have h1 : l₁ ++ l₂ = r₁ ++ r₂ := by
      have hnot1 : a ∉ l₁ ++ l₂ := fun hm => hat ((mem_listPerms_iff.mp hq₁).mem_iff.mp hm)
      have hnot2 : a ∉ r₁ ++ r₂ := fun hm => hat ((mem_listPerms_iff.mp hq₂).mem_iff.mp hm)
      have hsplit : ∀ (u₁ u₂ v₁ v₂ : List α), a ∉ u₁ ++ u₂ → a ∉ v₁ ++ v₂ →
          u₁ ++ a :: u₂ = v₁ ++ a :: v₂ → u₁ ++ u₂ = v₁ ++ v₂ := by
        intro u₁
        induction u₁ with
        | nil =>
          intro u₂ v₁ v₂ hu hv h
          cases v₁ with
          | nil => exact (List.cons.inj h).2
          | cons b s =>
            have hba : a = b := (List.cons.inj h).1
            exact absurd (hba ▸ List.mem_cons_self) hv
        | cons b s ihu =>
          intro u₂ v₁ v₂ hu hv h
          cases v₁ with
          | nil =>
            have hba : b = a := (List.cons.inj h).1
            exact absurd (hba ▸ List.mem_cons_self) hu
          | cons c t =>
            have hbc : b = c := (List.cons.inj h).1
            have hst : s ++ a :: u₂ = t ++ a :: v₂ := (List.cons.inj h).2
            rw [hbc]
            exact congrArg (c :: ·) (ihu u₂ t v₂
              (fun hm => hu (List.mem_cons_of_mem _ hm))
              (fun hm => hv (List.mem_cons_of_mem _ hm)) hst)
      exact hsplit l₁ l₂ r₁ r₂ hnot1 hnot2 heq
    exact hne h1

private theorem listPerms_len {k : Nat} {p : List (Fin k)}
    (hp : p ∈ listPerms (List.finRange k)) : p.length = k := by
  have := (mem_listPerms_iff.mp hp).length_eq
  simpa using this

private theorem listPerms_nodup_elem {k : Nat} {p : List (Fin k)}
    (hp : p ∈ listPerms (List.finRange k)) : p.Nodup :=
  (mem_listPerms_iff.mp hp).nodup_iff.mpr (List.nodup_finRange k)

private def finListGet {α : Type} {k : Nat} (l : List α) (h : l.length = k) (r : Fin k) : α :=
  l[r.val]'(by omega)

private theorem detBool_eq_sum {k : Nat} (M : Mat2 k) :
    detBool M = boolSum (listPerms (List.finRange k)) (fun p =>
      boolProd (List.finRange k) (fun r =>
        match p[r.val]? with | some c => M r c | none => false)) := rfl

private theorem detBool_one (k : Nat) : detBool (mat2One k) = true := by
  dsimp only [detBool]
  rw [boolSum_single (nodup_listPerms (List.nodup_finRange k))
      (mem_listPerms_iff.mpr (List.Perm.refl _))]
  · apply boolProd_true
    intro r _
    rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
    exact decide_eq_true rfl
  · intro p hp hne
    have hlen : p.length = k := listPerms_len hp
    have hex : ∃ r : Fin k, p[r.val]'(by omega) ≠ r := by
      by_contra hall
      apply hne
      apply List.ext_getElem (by rw [hlen, List.length_finRange])
      intro i hi1 hi2
      have hnot : ¬ p[i]'hi1 ≠ ⟨i, by omega⟩ := fun h => hall ⟨⟨i, by omega⟩, h⟩
      have heq : p[i]'hi1 = ⟨i, by omega⟩ := Classical.byContradiction hnot
      rw [heq, List.getElem_finRange]; rfl
    rcases hex with ⟨r, hr⟩
    apply boolProd_eq_false_of_mem (List.mem_finRange r)
    rw [List.getElem?_eq_getElem (by omega)]
    exact decide_eq_false (Ne.symm hr)

private theorem detBool_eq_false_of_dup_row {k : Nat} (M : Mat2 k) {r₁ r₂ : Fin k}
    (hne : r₁ ≠ r₂) (hrow : ∀ c, M r₁ c = M r₂ c) : detBool M = false := by
  dsimp only [detBool]
  let ι : List (Fin k) → List (Fin k) := fun p =>
    if hlen : p.length = k then
      (List.finRange k).map (fun r => p[(swapFin r₁ r₂ r).val]'(by omega))
    else p
  apply boolSum_eq_false_of_involution _ _ ι (nodup_listPerms (List.nodup_finRange k))
  · intro p hp
    have hlen := listPerms_len hp
    have hpnd := listPerms_nodup_elem hp
    have hmemp : ∀ x : Fin k, x ∈ p := fun x =>
      (mem_listPerms_iff.mp hp).mem_iff.mpr (List.mem_finRange x)
    dsimp only [ι]; rw [dif_pos hlen]
    apply mem_listPerms_iff.mpr
    have hnd_map : ((List.finRange k).map (fun r => p[(swapFin r₁ r₂ r).val]'(by omega))).Nodup := by
      refine nodup_map_of_inj_on (List.nodup_finRange k) (fun a _ b _ hab => ?_)
      have hidx := nodup_getElem_inj hpnd _ _ hab
      have hsw : swapFin r₁ r₂ a = swapFin r₁ r₂ b := Fin.ext (by simpa using hidx)
      calc a = swapFin r₁ r₂ (swapFin r₁ r₂ a) := (swapFin_invol _ _ _).symm
        _ = swapFin r₁ r₂ (swapFin r₁ r₂ b) := by rw [hsw]
        _ = b := swapFin_invol _ _ _
    rw [List.perm_ext_iff_of_nodup hnd_map (List.nodup_finRange k)]
    intro x
    constructor
    · intro _; exact List.mem_finRange x
    · intro _
      rcases List.getElem_of_mem (hmemp x) with ⟨idx, hidx, rfl⟩
      exact List.mem_map.mpr ⟨swapFin r₁ r₂ ⟨idx, by omega⟩, List.mem_finRange _, by
        simp [swapFin_invol]⟩
  · intro p hp
    have hlen := listPerms_len hp
    dsimp only [ι]; rw [dif_pos hlen]
    have hlen2 : ((List.finRange k).map (fun r => p[(swapFin r₁ r₂ r).val]'(by omega))).length = k := by
      simp
    rw [dif_pos hlen2]
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp [swapFin_invol]
  · intro p hp heq
    have hlen := listPerms_len hp
    have hpnd := listPerms_nodup_elem hp
    dsimp only [ι] at heq; rw [dif_pos hlen] at heq
    have h1 := congrArg (fun l => l[r₁.val]?) heq
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by omega),
        List.getElem_map, List.getElem_finRange] at h1
    have h2 : p[(swapFin r₁ r₂ r₁).val]'(by omega) = p[r₁.val]'(by omega) := Option.some.inj h1
    have hsw : swapFin r₁ r₂ r₁ = r₂ := by simp [swapFin]
    simp only [hsw] at h2
    have h3 := nodup_getElem_inj hpnd _ _ h2
    exact hne (Fin.ext (by simpa using h3.symm))
  · intro p hp
    have hlen := listPerms_len hp
    dsimp only [ι]; rw [dif_pos hlen]
    apply boolProd_bij (swapFin r₁ r₂) (List.nodup_finRange k) (List.nodup_finRange k)
    · intro a _; exact List.mem_finRange _
    · intro a _ b _ hab
      calc a = swapFin r₁ r₂ (swapFin r₁ r₂ a) := (swapFin_invol _ _ _).symm
        _ = swapFin r₁ r₂ (swapFin r₁ r₂ b) := by rw [hab]
        _ = b := swapFin_invol _ _ _
    · intro b _; exact ⟨swapFin r₁ r₂ b, List.mem_finRange _, swapFin_invol _ _ _⟩
    · intro r _
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by omega),
          List.getElem_map, List.getElem_finRange]
      dsimp only [swapFin]
      by_cases hr1 : r = r₁
      · subst hr1; simp [hrow]
      · by_cases hr2 : r = r₂
        · subst hr2; simp [hr1, hrow]
        · simp [hr1, hr2]

private theorem detBool_perm_rows {k : Nat} (M : Mat2 k) (σ σinv : Fin k → Fin k)
    (hl : ∀ r, σinv (σ r) = r) (hr : ∀ r, σ (σinv r) = r) :
    detBool (fun r c => M (σ r) c) = detBool M := by
  dsimp only [detBool]
  let φ : List (Fin k) → List (Fin k) := fun p =>
    if hlen : p.length = k then
      (List.finRange k).map (fun r => p[(σinv r).val]'(by omega))
    else p
  apply boolSum_bij φ (nodup_listPerms (List.nodup_finRange k))
      (nodup_listPerms (List.nodup_finRange k))
  · intro p hp
    have hlen := listPerms_len hp
    have hpnd := listPerms_nodup_elem hp
    have hmemp : ∀ x : Fin k, x ∈ p := fun x =>
      (mem_listPerms_iff.mp hp).mem_iff.mpr (List.mem_finRange x)
    dsimp only [φ]; rw [dif_pos hlen]
    apply mem_listPerms_iff.mpr
    have hnd_map : ((List.finRange k).map (fun r => p[(σinv r).val]'(by omega))).Nodup := by
      refine nodup_map_of_inj_on (List.nodup_finRange k) (fun a _ b _ hab => ?_)
      have hidx := nodup_getElem_inj hpnd _ _ hab
      have hsi : σinv a = σinv b := Fin.ext (by simpa using hidx)
      calc a = σ (σinv a) := (hr a).symm
        _ = σ (σinv b) := by rw [hsi]
        _ = b := hr b
    rw [List.perm_ext_iff_of_nodup hnd_map (List.nodup_finRange k)]
    intro x
    constructor
    · intro _; exact List.mem_finRange x
    · intro _
      rcases List.getElem_of_mem (hmemp x) with ⟨idx, hidx, rfl⟩
      exact List.mem_map.mpr ⟨σ ⟨idx, by omega⟩, List.mem_finRange _, by simp [hl]⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hlen₁ := listPerms_len hp₁
    have hlen₂ := listPerms_len hp₂
    dsimp only [φ] at heq; rw [dif_pos hlen₁, dif_pos hlen₂] at heq
    apply List.ext_getElem (by rw [hlen₁, hlen₂])
    intro i hi1 hi2
    have h1 := congrArg (fun l => l[(σ ⟨i, by omega⟩).val]?) heq
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
        List.getElem_map, List.getElem_map, List.getElem_finRange] at h1
    have h2 := Option.some.inj h1
    simpa [hl] using h2
  · intro q hq
    have hlen := listPerms_len hq
    have hqnd := listPerms_nodup_elem hq
    have hmemq : ∀ x : Fin k, x ∈ q := fun x =>
      (mem_listPerms_iff.mp hq).mem_iff.mpr (List.mem_finRange x)
    let p := (List.finRange k).map (fun r => q[(σ r).val]'(by omega))
    have hp : p ∈ listPerms (List.finRange k) := by
      apply mem_listPerms_iff.mpr
      have hnd_map : p.Nodup := by
        refine nodup_map_of_inj_on (List.nodup_finRange k) (fun a _ b _ hab => ?_)
        have hidx := nodup_getElem_inj hqnd _ _ hab
        have hs : σ a = σ b := Fin.ext (by simpa using hidx)
        calc a = σinv (σ a) := (hl a).symm
          _ = σinv (σ b) := by rw [hs]
          _ = b := hl b
      rw [List.perm_ext_iff_of_nodup hnd_map (List.nodup_finRange k)]
      intro x
      constructor
      · intro _; exact List.mem_finRange x
      · intro _
        rcases List.getElem_of_mem (hmemq x) with ⟨idx, hidx, rfl⟩
        exact List.mem_map.mpr ⟨σinv ⟨idx, by omega⟩, List.mem_finRange _, by simp [hr]⟩
    refine ⟨p, hp, ?_⟩
    dsimp only [φ]; rw [dif_pos (by simp [p])]
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp [p, hr]
  · intro p hp
    have hlen := listPerms_len hp
    dsimp only [φ]; rw [dif_pos hlen]
    apply boolProd_bij σ (List.nodup_finRange k) (List.nodup_finRange k)
    · intro a _; exact List.mem_finRange _
    · intro a _ b _ hab
      calc a = σinv (σ a) := (hl a).symm
        _ = σinv (σ b) := by rw [hab]
        _ = b := hl b
    · intro b _; exact ⟨σinv b, List.mem_finRange _, hr b⟩
    · intro r _
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp),
          List.getElem_map, List.getElem_finRange]
      simp [hl]

private theorem detBool_eq_false_of_zero_row {k : Nat} (M : Mat2 k) (r₀ : Fin k)
    (hz : ∀ c, M r₀ c = false) : detBool M = false := by
  dsimp only [detBool]
  apply boolSum_zero
  intro p hp
  have hlen := listPerms_len hp
  apply boolProd_eq_false_of_mem (List.mem_finRange r₀)
  rw [List.getElem?_eq_getElem (by omega)]
  exact hz _

/-! ### `KSub`, `allKSubs`, and `allTuples` -/

private theorem kSub_ext {n k : Nat} {S T : KSub n k} (h : S.fn = T.fn) : S = T := by
  cases S; cases T; simp only [KSub.mk.injEq]; exact h

private theorem kSub_inj {n k : Nat} (S : KSub n k) {a b : Fin k} (h : S.fn a = S.fn b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
  · have := S.strict a b hlt; rw [h] at this; exact Nat.lt_irrefl _ this
  · have := S.strict b a hgt; rw [h] at this; exact Nat.lt_irrefl _ this

private def kSubEq {n k : Nat} (S T : KSub n k) : Bool :=
  (List.finRange k).all (fun a => decide (S.fn a = T.fn a))

private theorem kSubEq_eq_true {n k : Nat} (S T : KSub n k) :
    kSubEq S T = true ↔ S = T := by
  dsimp only [kSubEq]
  rw [List.all_eq_true]
  constructor
  · intro h; apply kSub_ext; funext a
    exact of_decide_eq_true (h a (List.mem_finRange a))
  · intro h; subst h; intro a _; exact decide_eq_true rfl

private instance instDecidableEqKSub {n k : Nat} : DecidableEq (KSub n k) := fun S T =>
  if h : kSubEq S T = true then isTrue ((kSubEq_eq_true S T).mp h)
  else isFalse (fun heq => h ((kSubEq_eq_true S T).mpr heq))

private theorem isInitSub_iff {n k : Nat} (hk : k ≤ n) (S : KSub n k) :
    isInitSub S = true ↔ S = initSub n k hk := by
  dsimp only [isInitSub]
  rw [List.all_eq_true]
  constructor
  · intro h; apply kSub_ext; funext a
    exact Fin.ext (of_decide_eq_true (h a (List.mem_finRange a)))
  · intro h; subst h; intro a _; exact decide_eq_true rfl

private theorem mem_kSubLists_iff {α : Type} :
    ∀ (k : Nat) (l s : List α),
      s ∈ kSubLists k l ↔ s.length = k ∧ s.Sublist l := by
  intro k l
  induction k generalizing l with
  | zero =>
    intro s
    cases l <;> simp [kSubLists, List.length_eq_zero_iff]
    rintro rfl; exact List.nil_sublist _
  | succ k ih =>
    induction l with
    | nil =>
      intro s; simp [kSubLists]; intro hlen hsub
      subst hsub; simp at hlen
    | cons a t ihl =>
      intro s
      simp only [kSubLists, List.mem_append, List.mem_map, ih, ihl]
      constructor
      · rintro (⟨s', ⟨hlen, hsub⟩, rfl⟩ | ⟨hlen, hsub⟩)
        · exact ⟨by simp [hlen], List.Sublist.cons_cons a hsub⟩
        · exact ⟨hlen, List.Sublist.cons a hsub⟩
      · rintro ⟨hlen, hsub⟩
        cases hsub with
        | cons _ hsub' => right; exact ⟨hlen, hsub'⟩
        | cons_cons _ hsub' =>
          rename_i s'
          left
          exact ⟨s', ⟨by simpa using hlen, hsub'⟩, rfl⟩

private theorem nodup_kSubLists {α : Type} :
    ∀ (k : Nat) (l : List α), l.Nodup → (kSubLists k l).Nodup := by
  intro k l
  induction k generalizing l with
  | zero => intro _; cases l <;> simp [kSubLists]
  | succ k ih =>
    induction l with
    | nil => intro _; simp [kSubLists]
    | cons a t ihl =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hat, htnd⟩
      dsimp only [kSubLists]
      rw [List.nodup_append]
      refine ⟨nodup_map_of_inj_on (ih t htnd) (fun _ _ _ _ h => (List.cons.inj h).2), ihl htnd, ?_⟩
      intro s₁ hs₁ s₂ hs₂ heq
      rcases List.mem_map.mp hs₁ with ⟨r, _, rfl⟩
      have hsub := ((mem_kSubLists_iff (k + 1) t s₂).mp hs₂).2
      have ha_mem : a ∈ s₂ := heq ▸ List.mem_cons_self
      exact hat (hsub.subset ha_mem)

private theorem sublist_finRange_of_strict {n k : Nat} (S : KSub n k) :
    ((List.finRange k).map S.fn).Sublist (List.finRange n) := by
  have hgen : ∀ (m : Nat) (l : List (Fin n)),
      (∀ x ∈ l, x.val < m) →
      (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → (l[i]'hi).val < (l[j]'hj).val) →
      l.Sublist ((List.finRange n).filter (fun x => decide (x.val < m))) := by
    intro m
    induction m with
    | zero =>
      intro l hlt _
      cases l with
      | nil => exact List.nil_sublist _
      | cons a _ => have := hlt a List.mem_cons_self; omega
    | succ m ihm =>
      intro l hlt hstr
      by_cases hm : m < n
      · have hfilt : (List.finRange n).filter (fun x => decide (x.val < m + 1)) =
            (List.finRange n).filter (fun x => decide (x.val < m)) ++ [⟨m, hm⟩] := by
          have hgen2 : ∀ (r : List (Fin n)),
              (∀ i j (hi : i < r.length) (hj : j < r.length), i < j → (r[i]'hi).val < (r[j]'hj).val) →
              ⟨m, hm⟩ ∈ r →
              r.filter (fun x => decide (x.val < m + 1)) =
              r.filter (fun x => decide (x.val < m)) ++ [⟨m, hm⟩] := by
            intro r hrstr hmem
            induction r with
            | nil => cases hmem
            | cons a t ihr =>
              have htstr : ∀ i j (hi : i < t.length) (hj : j < t.length), i < j →
                  (t[i]'hi).val < (t[j]'hj).val := fun i j hi hj hij => by
                have := hrstr (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
                simpa using this
              rcases List.mem_cons.mp hmem with rfl | ht
              · have hall : ∀ x ∈ t, ¬ x.val < m + 1 := by
                  intro x hx
                  rcases List.getElem_of_mem hx with ⟨idx, hidx, rfl⟩
                  have := hrstr 0 (idx + 1) (by simp) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ _)
                  simp at this; omega
                have hf1 : t.filter (fun x => decide (x.val < m + 1)) = [] :=
                  List.filter_eq_nil_iff.mpr (fun x hx => by simp [hall x hx])
                have hf2 : t.filter (fun x => decide (x.val < m)) = [] :=
                  List.filter_eq_nil_iff.mpr (fun x hx => by
                    have := hall x hx; simp; omega)
                simp [List.filter, hf1, hf2]
              · have ham : a.val < m := by
                  rcases List.getElem_of_mem ht with ⟨idx, hidx, heqx⟩
                  have := hrstr 0 (idx + 1) (by simp) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ _)
                  simp at this; rw [heqx] at this; exact this
                have h1 : decide (a.val < m + 1) = true := decide_eq_true (by omega)
                have h2 : decide (a.val < m) = true := decide_eq_true ham
                simp [List.filter, h1, h2, ihr htstr ht]
          exact hgen2 (List.finRange n) (fun i j hi hj hij => by simp [hij]) (List.mem_finRange _)
        rw [hfilt]
        by_cases hmem : (⟨m, hm⟩ : Fin n) ∈ l
        · rcases List.append_of_mem hmem with ⟨l₁, l₂, hl_eq⟩
          have hl2_nil : l₂ = [] := by
            cases l₂ with
            | nil => rfl
            | cons b r =>
              exfalso
              have hlen1 : l₁.length < l.length := by rw [hl_eq]; simp
              have hlen2 : l₁.length + 1 < l.length := by rw [hl_eq]; simp
              have h1 := hstr l₁.length (l₁.length + 1) hlen1 hlen2 (Nat.lt_succ_self _)
              have heq1 : l[l₁.length]'hlen1 = ⟨m, hm⟩ := by
                have := congrArg (fun z => z[l₁.length]?) hl_eq
                rw [List.getElem?_eq_getElem hlen1, List.getElem?_append_right (Nat.le_refl _)] at this
                simp at this; exact this
              have hb_mem : l[l₁.length + 1]'hlen2 ∈ l := List.getElem_mem _
              have h2 := hlt _ hb_mem
              rw [heq1] at h1; dsimp at h1; omega
          subst hl2_nil
          rw [hl_eq]
          apply List.Sublist.append _ (List.Sublist.refl _)
          apply ihm
          · intro x hx
            rcases List.getElem_of_mem hx with ⟨idx, hidx, rfl⟩
            have hidx_l : idx < l.length := by rw [hl_eq]; simp; omega
            have hlast_l : l₁.length < l.length := by rw [hl_eq]; simp
            have h1 := hstr idx l₁.length hidx_l hlast_l hidx
            have heq_idx : l[idx]'hidx_l = l₁[idx]'hidx := by
              have := congrArg (fun z => z[idx]?) hl_eq
              rw [List.getElem?_eq_getElem hidx_l, List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx] at this
              exact Option.some.inj this
            have heq_last : l[l₁.length]'hlast_l = ⟨m, hm⟩ := by
              have := congrArg (fun z => z[l₁.length]?) hl_eq
              rw [List.getElem?_eq_getElem hlast_l, List.getElem?_append_right (Nat.le_refl _)] at this
              simp at this; exact this
            rw [heq_idx, heq_last] at h1; exact h1
          · intro i j hi hj hij
            have hil : i < l.length := by rw [hl_eq]; simp; omega
            have hjl : j < l.length := by rw [hl_eq]; simp; omega
            have hi_eq : l[i]'hil = l₁[i]'hi := by
              have := congrArg (fun z => z[i]?) hl_eq
              rw [List.getElem?_eq_getElem hil, List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at this
              exact Option.some.inj this
            have hj_eq : l[j]'hjl = l₁[j]'hj := by
              have := congrArg (fun z => z[j]?) hl_eq
              rw [List.getElem?_eq_getElem hjl, List.getElem?_append_left hj, List.getElem?_eq_getElem hj] at this
              exact Option.some.inj this
            rw [← hi_eq, ← hj_eq]; exact hstr i j hil hjl hij
        · apply List.Sublist.trans (ihm l (fun x hx => by
            have h1 := hlt x hx
            have h2 : x.val ≠ m := fun h => hmem (by
              have hx_eq : x = ⟨m, hm⟩ := Fin.ext h
              exact hx_eq ▸ hx)
            omega) hstr)
          exact List.sublist_append_left _ _
      · have hfilt : (List.finRange n).filter (fun x => decide (x.val < m + 1)) =
            (List.finRange n).filter (fun x => decide (x.val < m)) := by
          apply List.filter_congr
          intro x _
          have hx := x.isLt
          have h1 : x.val < m + 1 ↔ x.val < m := by omega
          exact decide_eq_decide.mpr h1
        rw [hfilt]
        exact ihm l (fun x _ => by have := x.isLt; omega) hstr
  have h1 := hgen n ((List.finRange k).map S.fn) (fun x _ => x.isLt) (fun i j hi hj hij => by
    simp only [List.length_map, List.length_finRange] at hi hj
    simp only [List.getElem_map, List.getElem_finRange]
    exact S.strict ⟨i, hi⟩ ⟨j, hj⟩ hij)
  have h2 : (List.finRange n).filter (fun x => decide (x.val < n)) = List.finRange n :=
    List.filter_eq_self.mpr (fun x _ => decide_eq_true x.isLt)
  rw [h2] at h1
  exact h1

private theorem mem_allKSubs {n k : Nat} (S : KSub n k) : S ∈ allKSubs n k := by
  dsimp only [allKSubs]
  rw [List.mem_filterMap]
  refine ⟨(List.finRange k).map S.fn, (mem_kSubLists_iff k _ _).mpr ⟨by simp, sublist_finRange_of_strict S⟩, ?_⟩
  dsimp only [listToKSub]
  have hlen : ((List.finRange k).map S.fn).length = k := by simp
  rw [dif_pos hlen]
  have hstr : ∀ a b : Fin k, a.val < b.val →
      (((List.finRange k).map S.fn)[a.val]'(by omega)).val <
      (((List.finRange k).map S.fn)[b.val]'(by omega)).val := fun a b hab => by
    simp only [List.getElem_map, List.getElem_finRange]
    exact S.strict a b hab
  rw [dif_pos hstr]
  congr 1
  apply kSub_ext; funext a; simp

private theorem nodup_allKSubs (n k : Nat) : (allKSubs n k).Nodup := by
  dsimp only [allKSubs]
  have hnd : (kSubLists k (List.finRange n)).Nodup := nodup_kSubLists k _ (List.nodup_finRange n)
  have hgen : ∀ (L : List (List (Fin n))), L.Nodup → (L.filterMap (listToKSub n k)).Nodup := by
    intro L hL
    induction L with
    | nil => simp
    | cons a t ih =>
      rcases List.nodup_cons.mp hL with ⟨hat, htnd⟩
      dsimp only [List.filterMap]
      cases hopt : listToKSub n k a with
      | none => exact ih htnd
      | some S =>
        rw [List.nodup_cons]
        refine ⟨?_, ih htnd⟩
        intro hmem
        rcases List.mem_filterMap.mp hmem with ⟨b, hbt, hbopt⟩
        have hab : a = b := by
          dsimp only [listToKSub] at hopt hbopt
          by_cases hlena : a.length = k
          · rw [dif_pos hlena] at hopt
            by_cases hstra : ∀ x y : Fin k, x.val < y.val → (a[x.val]'(by omega)).val < (a[y.val]'(by omega)).val
            · rw [dif_pos hstra] at hopt
              by_cases hlenb : b.length = k
              · rw [dif_pos hlenb] at hbopt
                by_cases hstrb : ∀ x y : Fin k, x.val < y.val → (b[x.val]'(by omega)).val < (b[y.val]'(by omega)).val
                · rw [dif_pos hstrb] at hbopt
                  have hS : (⟨fun i => a[i.val]'(by omega), hstra⟩ : KSub n k) =
                            ⟨fun i => b[i.val]'(by omega), hstrb⟩ :=
                    (Option.some.inj hopt).trans (Option.some.inj hbopt).symm
                  apply List.ext_getElem (by omega)
                  intro i hi1 hi2
                  have := congrArg (fun (X : KSub n k) => X.fn ⟨i, by omega⟩) hS
                  simpa using this
                · rw [dif_neg hstrb] at hbopt; cases hbopt
              · rw [dif_neg hlenb] at hbopt; cases hbopt
            · rw [dif_neg hstra] at hopt; cases hopt
          · rw [dif_neg hlena] at hopt; cases hopt
        exact hat (hab ▸ hbt)
  exact hgen _ hnd

/-! ### `allTuples` and Cauchy–Binet over `F_2` -/

private def allTuples (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (List.finRange n).flatMap (fun x => (allTuples n k).map (fun t => x :: t))

private theorem mem_allTuples_iff (n : Nat) :
    ∀ (k : Nat) (t : List (Fin n)), t ∈ allTuples n k ↔ t.length = k := by
  intro k
  induction k with
  | zero => intro t; simp [allTuples, List.length_eq_zero_iff]
  | succ k ih =>
    intro t
    simp only [allTuples, List.mem_flatMap, List.mem_map, ih]
    constructor
    · rintro ⟨x, _, r, rfl, rfl⟩; rfl
    · intro hlen
      cases t with
      | nil => simp at hlen
      | cons x r => exact ⟨x, List.mem_finRange x, r, by simpa using hlen, rfl⟩

private theorem nodup_allTuples (n : Nat) : ∀ k : Nat, (allTuples n k).Nodup := by
  intro k
  induction k with
  | zero => simp [allTuples]
  | succ k ih =>
    dsimp only [allTuples]
    refine nodup_flatMap_of (List.nodup_finRange n) (fun x _ => nodup_map_of_inj_on ih (fun _ _ _ _ h => (List.cons.inj h).2)) ?_
    intro x _ y _ hxy p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨_, _, heq⟩
    exact hxy (List.cons.inj heq).1.symm

private theorem boolProd_boolSum {n : Nat} :
    ∀ (k : Nat) (f : Fin k → Fin n → Bool),
      boolProd (List.finRange k) (fun r => boolSum (List.finRange n) (fun x => f r x)) =
      boolSum (allTuples n k) (fun t =>
        boolProd (List.finRange k) (fun r =>
          match t[r.val]? with | some x => f r x | none => false)) := by
  intro k
  induction k with
  | zero =>
    intro f; simp [allTuples, List.finRange, boolProd, boolSum]
  | succ k ih =>
    intro f
    rw [List.finRange_succ, boolProd, boolProd_map]
    dsimp only [allTuples]
    rw [boolSum_flatMap, boolSum_and_r]
    apply boolSum_congr
    intro x _
    rw [boolSum_map, ih (fun r y => f r.succ y), boolSum_and_l]
    apply boolSum_congr
    intro t _
    rw [boolProd, boolProd_map]
    rfl

private theorem cauchy_binet {n k : Nat} (A B : Mat2 n) (S U : KSub n k) :
    detBool (fun r c => mat2Mul A B (S.fn r) (U.fn c)) =
    boolSum (allKSubs n k) (fun T =>
      detBool (fun r c => A (S.fn r) (T.fn c)) && detBool (fun r c => B (T.fn r) (U.fn c))) := by
  -- Step 1: expand detBool(A_S * B_U) into sum over allTuples n k
  have hstep1 : detBool (fun r c => mat2Mul A B (S.fn r) (U.fn c)) =
      boolSum (allTuples n k) (fun t =>
        boolProd (List.finRange k) (fun r =>
          match t[r.val]? with | some x => A (S.fn r) x | none => false) &&
        detBool (fun r c =>
          match t[r.val]? with | some x => B x (U.fn c) | none => false)) := by
    dsimp only [detBool, mat2Mul]
    have h1 : ∀ p ∈ listPerms (List.finRange k),
        boolProd (List.finRange k) (fun r =>
          match p[r.val]? with
          | some c => boolSum (List.finRange n) (fun x => A (S.fn r) x && B x (U.fn c))
          | none => false) =
        boolSum (allTuples n k) (fun t =>
          boolProd (List.finRange k) (fun r =>
            (match t[r.val]? with | some x => A (S.fn r) x | none => false) &&
            (match p[r.val]? with
             | some c => match t[r.val]? with | some x => B x (U.fn c) | none => false
             | none => false))) := by
      intro p hp
      have hlen := listPerms_len hp
      have heq1 : boolProd (List.finRange k) (fun r =>
            match p[r.val]? with
            | some c => boolSum (List.finRange n) (fun x => A (S.fn r) x && B x (U.fn c))
            | none => false) =
          boolProd (List.finRange k) (fun r =>
            boolSum (List.finRange n) (fun x => A (S.fn r) x && B x (U.fn (p[r.val]'(by omega))))) := by
        apply boolProd_congr; intro r _
        rw [List.getElem?_eq_getElem (by omega)]
      rw [heq1, boolProd_boolSum]
      apply boolSum_congr; intro t ht
      have htlen : t.length = k := (mem_allTuples_iff n k t).mp ht
      apply boolProd_congr; intro r _
      rw [List.getElem?_eq_getElem (show r.val < p.length by omega),
          List.getElem?_eq_getElem (show r.val < t.length by omega)]
    refine (boolSum_congr h1).trans ?_
    rw [boolSum_swap]
    apply boolSum_congr; intro t _
    rw [boolSum_and_l]
    apply boolSum_congr; intro p _
    exact boolProd_and _ _ _
  rw [hstep1]
  -- Step 2: filter allTuples n k to Nodup tuples (non-Nodup tuples have duplicate rows => detBool = false)
  let isNodupBool : List (Fin n) → Bool := fun t => decide t.Nodup
  rw [boolSum_filter_eq (allTuples n k) isNodupBool _ (fun t ht hdup => by
    have hnot : ¬ t.Nodup := of_decide_eq_false hdup
    have hlen : t.length = k := (mem_allTuples_iff n k t).mp ht
    have hex : ∃ r₁ r₂ : Fin k, r₁ ≠ r₂ ∧ t[r₁.val]'(by omega) = t[r₂.val]'(by omega) := by
      by_contra hall
      apply hnot
      have h1 : ∀ i j (hi : i < t.length) (hj : j < t.length), t[i]'hi = t[j]'hj → i = j := by
        intro i j hi hj heq
        by_contra hne
        exact hall ⟨⟨i, by omega⟩, ⟨j, by omega⟩, fun h => hne (congrArg Fin.val h), heq⟩
      clear hall hnot hlen ht hdup
      induction t with
      | nil => exact List.nodup_nil
      | cons a rest ih =>
        rw [List.nodup_cons]
        refine ⟨?_, ih (fun i j hi hj heq => Nat.succ.inj (h1 (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) heq))⟩
        intro hmem
        rcases List.getElem_of_mem hmem with ⟨idx, hidx, heq⟩
        have := h1 0 (idx + 1) (by simp) (Nat.succ_lt_succ hidx) heq.symm
        omega
    rcases hex with ⟨r₁, r₂, hne, heq⟩
    have hdet0 : detBool (fun r c => match t[r.val]? with | some x => B x (U.fn c) | none => false) = false := by
      apply detBool_eq_false_of_dup_row _ hne
      intro c
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), heq]
    rw [hdet0, Bool.and_false])]
  -- Step 3: bijection between (allKSubs n k) × (listPerms (List.finRange k)) and nodup tuples
  let pairs := (allKSubs n k).flatMap (fun T => (listPerms (List.finRange k)).map (fun q => (T, q)))
  have hpairs_nd : pairs.Nodup := by
    dsimp only [pairs]
    refine nodup_flatMap_of (nodup_allKSubs n k)
      (fun T _ => nodup_map_of_inj_on (nodup_listPerms (List.nodup_finRange k)) (fun _ _ _ _ h => (Prod.mk.inj h).2)) ?_
    intro T₁ _ T₂ _ hne x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hrhs : boolSum (allKSubs n k) (fun T =>
        detBool (fun r c => A (S.fn r) (T.fn c)) && detBool (fun r c => B (T.fn r) (U.fn c))) =
      boolSum pairs (fun ⟨T, q⟩ =>
        boolProd (List.finRange k) (fun r =>
          match q[r.val]? with | some c => A (S.fn r) (T.fn c) | none => false) &&
        detBool (fun r c => B (T.fn r) (U.fn c))) := by
    dsimp only [pairs]
    rw [boolSum_flatMap]
    apply boolSum_congr; intro T _
    rw [boolSum_map]
    dsimp only [detBool]
    rw [boolSum_and_r]
    rfl
  rw [hrhs]
  symm
  apply boolSum_bij (fun ⟨T, q⟩ => q.map T.fn) hpairs_nd ((nodup_allTuples n k).filter _)
  · intro ⟨T, q⟩ hmem
    rcases List.mem_flatMap.mp hmem with ⟨T', _, hq'⟩
    rcases List.mem_map.mp hq' with ⟨q', hqp, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [List.mem_filter]
    refine ⟨(mem_allTuples_iff n k _).mpr (by rw [List.length_map, listPerms_len hqp]), ?_⟩
    dsimp only [isNodupBool]
    exact decide_eq_true (nodup_map_of_inj_on (listPerms_nodup_elem hqp) (fun _ _ _ _ h => kSub_inj T' h))
  · intro ⟨T₁, q₁⟩ h₁ ⟨T₂, q₂⟩ h₂ hmap
    rcases List.mem_flatMap.mp h₁ with ⟨T₁', _, hq₁⟩
    rcases List.mem_map.mp hq₁ with ⟨q₁', hqp₁, heq₁⟩
    cases heq₁
    rcases List.mem_flatMap.mp h₂ with ⟨T₂', _, hq₂⟩
    rcases List.mem_map.mp hq₂ with ⟨q₂', hqp₂, heq₂⟩
    cases heq₂
    dsimp only at hmap
    have hT : T₁ = T₂ := by
      have hsame : ∀ x : Fin n, (∃ a, T₁.fn a = x) ↔ (∃ b, T₂.fn b = x) := by
        intro x
        have hm1 : x ∈ q₁.map T₁.fn ↔ ∃ a, T₁.fn a = x := by
          rw [List.mem_map]
          constructor
          · rintro ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
          · rintro ⟨a, rfl⟩; exact ⟨a, (mem_listPerms_iff.mp hqp₁).mem_iff.mpr (List.mem_finRange a), rfl⟩
        have hm2 : x ∈ q₂.map T₂.fn ↔ ∃ b, T₂.fn b = x := by
          rw [List.mem_map]
          constructor
          · rintro ⟨b, _, rfl⟩; exact ⟨b, rfl⟩
          · rintro ⟨b, rfl⟩; exact ⟨b, (mem_listPerms_iff.mp hqp₂).mem_iff.mpr (List.mem_finRange b), rfl⟩
        rw [← hm1, ← hm2, hmap]
      have hle := @kSub_le_of_subset n k
      apply kSub_ext; funext a
      have h1 := hle T₁ T₂ (fun b => (hsame (T₁.fn b)).mp ⟨b, rfl⟩) a
      have h2 := hle T₂ T₁ (fun b => (hsame (T₂.fn b)).mpr ⟨b, rfl⟩) a
      exact Fin.ext (Nat.le_antisymm h2 h1)
    subst hT
    have hq : q₁ = q₂ := by
      have hinj : ∀ l₁ l₂ : List (Fin k), l₁.map T₁.fn = l₂.map T₁.fn → l₁ = l₂ := by
        intro l₁; induction l₁ with
        | nil => intro l₂ h; cases l₂ with | nil => rfl | cons _ _ => cases h
        | cons a s ih =>
          intro l₂ h; cases l₂ with
          | nil => cases h
          | cons b t =>
            have h1 := List.cons.inj h
            rw [kSub_inj T₁ h1.1, ih t h1.2]
      exact hinj q₁ q₂ hmap
    subst hq; rfl
  · intro t ht
    rw [List.mem_filter] at ht
    have hlen : t.length = k := (mem_allTuples_iff n k t).mp ht.1
    have htnd : t.Nodup := of_decide_eq_true ht.2
    let s := (List.finRange n).filter (fun x => decide (x ∈ t))
    have hs_nd : s.Nodup := (List.nodup_finRange n).filter _
    have hs_perm : s.Perm t := by
      rw [List.perm_ext_iff_of_nodup hs_nd htnd]
      intro x; simp [s, List.mem_finRange]
    have hs_len : s.length = k := hs_perm.length_eq.trans hlen
    have hs_str : ∀ a b : Fin k, a.val < b.val →
        (s[a.val]'(by omega)).val < (s[b.val]'(by omega)).val := by
      have hgen : ∀ (r : List (Fin n)) (p : Fin n → Bool),
          (∀ i j (hi : i < r.length) (hj : j < r.length), i < j → (r[i]'hi).val < (r[j]'hj).val) →
          ∀ i j (hi : i < (r.filter p).length) (hj : j < (r.filter p).length),
            i < j → ((r.filter p)[i]'hi).val < ((r.filter p)[j]'hj).val := by
        intro r p hr
        induction r with
        | nil => intro i _ hi; simp at hi
        | cons x rest ih =>
          have hrest : ∀ i j (hi : i < rest.length) (hj : j < rest.length), i < j →
              (rest[i]'hi).val < (rest[j]'hj).val := fun i j hi hj hij => by
            have := hr (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
            simpa using this
          dsimp only [List.filter]
          cases hp : p x
          · exact ih hrest
          · intro i j hi hj hij
            cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                have hmem_rest : (rest.filter p)[j]'(by simpa using hj) ∈ rest :=
                  (List.mem_filter.mp (List.getElem_mem _)).1
                rcases List.getElem_of_mem hmem_rest with ⟨idx, hidx, heq⟩
                have := hr 0 (idx + 1) (by simp) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ _)
                simpa [heq] using this
            | succ i =>
              cases j with
              | zero => omega
              | succ j =>
                simp only [List.getElem_cons_succ]
                exact ih hrest i j (by simpa using hi) (by simpa using hj) (Nat.lt_of_succ_lt_succ hij)
      intro a b hab
      exact hgen (List.finRange n) _ (fun i j hi hj hij => by simp [hij]) a.val b.val (show a.val < s.length by omega) (show b.val < s.length by omega) hab
    let T : KSub n k := ⟨fun a => s[a.val]'(by omega), hs_str⟩
    have hidx_fn : ∀ x ∈ t, ∃ a : Fin k, T.fn a = x := by
      intro x hx
      have hxs : x ∈ s := hs_perm.mem_iff.mpr hx
      rcases List.getElem_of_mem hxs with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, by omega⟩, rfl⟩
    let q : List (Fin k) := (List.finRange k).map (fun r =>
      match (List.finRange k).find? (fun a => decide (T.fn a = t[r.val]'(by omega))) with
      | some a => a
      | none => r)
    have hq_get : ∀ r : Fin k, T.fn (q[r.val]'(by simp [q])) = t[r.val]'(by omega) := by
      intro r
      simp only [q, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rcases hidx_fn (t[r.val]'(by omega)) (List.getElem_mem _) with ⟨a₀, ha₀⟩
      cases hfind : (List.finRange k).find? (fun a => decide (T.fn a = t[r.val]'(by omega))) with
      | none =>
        have := List.find?_eq_none.mp hfind a₀ (List.mem_finRange a₀)
        simp [ha₀] at this
      | some a =>
        have hfs := List.find?_some hfind
        exact of_decide_eq_true hfs
    have hq_perm : q ∈ listPerms (List.finRange k) := by
      apply mem_listPerms_iff.mpr
      have hq_nd : q.Nodup := by
        refine nodup_map_of_inj_on (List.nodup_finRange k) (fun r₁ _ r₂ _ heq => ?_)
        have h1 : t[r₁.val]'(by omega) = t[r₂.val]'(by omega) := by
          have hg1 := hq_get r₁; have hg2 := hq_get r₂
          have hq_eq : q[r₁.val]'(by simp [q]) = q[r₂.val]'(by simp [q]) := by
            simp only [q, List.getElem_map, List.getElem_finRange]; exact heq
          rw [← hg1, ← hg2, hq_eq]
        exact Fin.ext (nodup_getElem_inj htnd _ _ h1)
      rw [List.perm_ext_iff_of_nodup hq_nd (List.nodup_finRange k)]
      intro a
      constructor
      · intro _; exact List.mem_finRange a
      · intro _
        have hTa_mem : T.fn a ∈ t := hs_perm.mem_iff.mp (List.getElem_mem _)
        rcases List.getElem_of_mem hTa_mem with ⟨idx, hidx, heq⟩
        have hq_eq : q[idx]'(by simp [q]; omega) = a :=
          kSub_inj T ((hq_get ⟨idx, by omega⟩).trans heq)
        rw [← hq_eq]
        exact List.getElem_mem _
    refine ⟨(T, q), ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨T, mem_allKSubs T, List.mem_map.mpr ⟨q, hq_perm, rfl⟩⟩
    · apply List.ext_getElem (by simp [q, hlen])
      intro i hi1 hi2
      simp only [List.getElem_map]
      exact hq_get ⟨i, by omega⟩
  · intro ⟨T, q⟩ hmem
    rcases List.mem_flatMap.mp hmem with ⟨T', _, hq'⟩
    rcases List.mem_map.mp hq' with ⟨q', hqp, heq⟩
    cases heq
    have hqlen := listPerms_len hqp
    have hqnd := listPerms_nodup_elem hqp
    dsimp only
    congr 1
    · apply boolProd_congr; intro r _
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp [hqlen]),
          List.getElem_map]
    · -- Permuting rows of B_{T, U} by q leaves detBool invariant
      let σ : Fin k → Fin k := fun r => q[r.val]'(by omega)
      have hσ_inj : ∀ a b, σ a = σ b → a = b := fun a b h => by
        exact Fin.ext (nodup_getElem_inj hqnd _ _ h)
      let σinv : Fin k → Fin k := fun c =>
        match (List.finRange k).find? (fun r => decide (σ r = c)) with
        | some r => r
        | none => c
      have hσ_surj : ∀ c : Fin k, ∃ r : Fin k, σ r = c := fun c => by
        have hcm : c ∈ q := (mem_listPerms_iff.mp hqp).mem_iff.mpr (List.mem_finRange c)
        rcases List.getElem_of_mem hcm with ⟨idx, hidx, rfl⟩
        exact ⟨⟨idx, by omega⟩, rfl⟩
      have hσ_r : ∀ c, σ (σinv c) = c := fun c => by
        dsimp only [σinv]
        rcases hσ_surj c with ⟨r₀, hr₀⟩
        cases hf : (List.finRange k).find? (fun r => decide (σ r = c)) with
        | none =>
          have := List.find?_eq_none.mp hf r₀ (List.mem_finRange r₀)
          simp [hr₀] at this
        | some r => dsimp only; have hfs := List.find?_some hf; exact of_decide_eq_true hfs
      have hσ_l : ∀ r, σinv (σ r) = r := fun r => hσ_inj _ _ (hσ_r (σ r))
      have hmat : (fun r c => match (q.map T.fn)[r.val]? with | some x => B x (U.fn c) | none => false) =
          (fun r c => B (T.fn (σ r)) (U.fn c)) := by
        funext r c
        rw [List.getElem?_eq_getElem (by simp [hqlen]), List.getElem_map]
      rw [hmat]
      exact (detBool_perm_rows (fun r c => B (T.fn r) (U.fn c)) σ σinv hσ_l hσ_r).symm

private theorem detBool_mul {n : Nat} (A B : Mat2 n) :
    detBool (mat2Mul A B) = (detBool A && detBool B) := by
  let I := initSub n n (Nat.le_refl n)
  have hall : allKSubs n n = [I] := by
    have hnd := nodup_allKSubs n n
    have hmem := mem_allKSubs I
    have huniq : ∀ T : KSub n n, T = I := by
      intro T
      have hle : ∀ a : Fin n, a.val ≤ (T.fn a).val :=
        kSub_le_of_subset T I (fun a => ⟨⟨(T.fn a).val, (T.fn a).isLt⟩, rfl⟩)
      have hge : ∀ d (a : Fin n), n - 1 - a.val ≤ d → (T.fn a).val ≤ a.val := by
        intro d
        induction d with
        | zero => intro a ha; have := (T.fn a).isLt; omega
        | succ d ih =>
          intro a ha
          by_cases hlast : a.val + 1 < n
          · have h1 := T.strict a ⟨a.val + 1, hlast⟩ (Nat.lt_succ_self _)
            have h2 := ih ⟨a.val + 1, hlast⟩ (by dsimp; omega)
            dsimp at h2; omega
          · have := (T.fn a).isLt; omega
      apply kSub_ext; funext a
      exact Fin.ext (Nat.le_antisymm (hge n a (by omega)) (hle a))
    cases h : allKSubs n n with
    | nil => rw [h] at hmem; cases hmem
    | cons T rest =>
      have hT : T = I := huniq T
      subst hT
      cases rest with
      | nil => rfl
      | cons T' _ =>
        rw [h, List.nodup_cons] at hnd
        have hT' : T' = I := huniq T'
        subst hT'
        exact absurd List.mem_cons_self hnd.1
  have hcb := cauchy_binet A B I I
  rw [hall] at hcb
  dsimp only [boolSum] at hcb
  rw [Bool.xor_false] at hcb
  have hI : ∀ X : Mat2 n, (fun r c => X (I.fn r) (I.fn c)) = X := by
    intro X; funext r c; rfl
  rw [hI, hI, hI] at hcb
  exact hcb

private theorem detBool_gl2 {n : Nat} (A : GL2 n) : detBool A.mat = true := by
  have h1 : detBool (mat2Mul A.mat A.inv) = true := by rw [A.mul_inv]; exact detBool_one n
  rw [detBool_mul] at h1
  cases hA : detBool A.mat
  · rw [hA, Bool.false_and] at h1; cases h1
  · rfl

/-! ## Section 4: Exterior-Power Representations `Lambda^k(K^n)` (Part 2) -/

private theorem extPowAct_one (K : Char2Field) {n k : Nat} (v : KSub n k → K.carrier) :
    extPowAct K (gl2One n) v = v := by
  funext S
  dsimp only [extPowAct, gl2One]
  rw [fieldSum_single K (nodup_allKSubs n k) (mem_allKSubs S)]
  · have h1 : (fun r c => mat2One n (S.fn r) (S.fn c)) = mat2One k := by
      funext r c; dsimp only [mat2One]
      exact decide_eq_decide.mpr ⟨kSub_inj S, fun h => h ▸ rfl⟩
    rw [h1, detBool_one, boolToK, if_pos rfl, K.one_mul]
  · intro T _ hne
    have hex : ∃ r : Fin k, ∀ c : Fin k, S.fn r ≠ T.fn c := by
      by_contra hall
      apply hne
      have hsub : ∀ r : Fin k, ∃ c : Fin k, T.fn c = S.fn r := fun r => by
        by_contra hn
        exact hall ⟨r, fun c h => hn ⟨c, h.symm⟩⟩
      have hle : ∀ a : Fin k, (T.fn a).val ≤ (S.fn a).val := kSub_le_of_subset S T hsub
      have hsurj : ∀ c : Fin k, ∃ r : Fin k, S.fn r = T.fn c := by
        -- pigeonhole on Fin k: injection f : Fin k → Fin k is surjective
        let f : Fin k → Fin k := fun r =>
          match (List.finRange k).find? (fun c => decide (T.fn c = S.fn r)) with
          | some c => c
          | none => r
        have hf : ∀ r, T.fn (f r) = S.fn r := fun r => by
          dsimp only [f]
          rcases hsub r with ⟨c₀, hc₀⟩
          cases hfind : (List.finRange k).find? (fun c => decide (T.fn c = S.fn r)) with
          | none =>
            have := List.find?_eq_none.mp hfind c₀ (List.mem_finRange c₀)
            simp [hc₀] at this
          | some c => dsimp only; have hfs := List.find?_some hfind; exact of_decide_eq_true hfs
        have hfinj : ∀ r₁ r₂, f r₁ = f r₂ → r₁ = r₂ := fun r₁ r₂ h => by
          apply kSub_inj S; rw [← hf r₁, ← hf r₂, h]
        have hnd_img : ((List.finRange k).map f).Nodup :=
          nodup_map_of_inj_on (List.nodup_finRange k) (fun _ _ _ _ h => hfinj _ _ h)
        have hlen_img : ((List.finRange k).map f).length = k := by simp
        intro c
        by_contra hc_not
        have hsub_erase : ((List.finRange k).map f).Sublist ((List.finRange k).erase c) ∨
            ((List.finRange k).map f).length ≤ ((List.finRange k).erase c).length := by
          right
          have hsub_set : ∀ x ∈ (List.finRange k).map f, x ∈ (List.finRange k).erase c := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
            exact List.mem_erase_of_ne (fun h => hc_not ⟨r, by rw [← hf r, h]⟩) |>.mpr (List.mem_finRange _)
          exact nodup_length_le_of_subset hnd_img hsub_set
        have her_len : ((List.finRange k).erase c).length < k := by
          have := List.length_erase_of_mem (List.mem_finRange c)
          rw [List.length_finRange] at this
          have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
          omega
        rcases hsub_erase with h1 | h2
        · have := h1.length_le; omega
        · omega
      have hge : ∀ a : Fin k, (S.fn a).val ≤ (T.fn a).val := kSub_le_of_subset T S hsurj
      symm; apply kSub_ext; funext a
      exact Fin.ext (Nat.le_antisymm (hge a) (hle a))
    rcases hex with ⟨r₀, hr₀⟩
    have hdet0 : detBool (fun r c => mat2One n (S.fn r) (T.fn c)) = false := by
      apply detBool_eq_false_of_zero_row _ r₀
      intro c; exact decide_eq_false (hr₀ c)
    rw [hdet0, boolToK, if_neg (by decide), field_zero_mul]

private theorem extPowAct_mul (K : Char2Field) {n k : Nat} (A B : GL2 n)
    (v : KSub n k → K.carrier) :
    extPowAct K (gl2Mul A B) v = extPowAct K A (extPowAct K B v) := by
  funext S
  dsimp only [extPowAct, gl2Mul]
  have h1 : ∀ U ∈ allKSubs n k,
      K.mul (boolToK K (detBool (fun r c => mat2Mul A.mat B.mat (S.fn r) (U.fn c)))) (v U) =
      fieldSum K (allKSubs n k) (fun T =>
        K.mul (boolToK K (detBool (fun r c => A.mat (S.fn r) (T.fn c))))
              (K.mul (boolToK K (detBool (fun r c => B.mat (T.fn r) (U.fn c)))) (v U))) := by
    intro U _
    rw [cauchy_binet, ← fieldSum_boolToK, fieldSum_mul_r]
    apply fieldSum_congr; intro T _
    rw [boolToK_and, K.mul_assoc]
  rw [fieldSum_congr K h1, fieldSum_swap]
  apply fieldSum_congr; intro T _
  rw [fieldSum_mul_l]

private def extPowMod (K : Char2Field) (n k : Nat) : GL2Mod K n (KSub n k → K.carrier) where
  zero := fun _ => K.zero
  add u v := fun S => K.add (u S) (v S)
  smul c v := fun S => K.mul c (v S)
  act := extPowAct K
  add_assoc u v w := by funext S; exact K.add_assoc _ _ _
  add_comm u v := by funext S; exact K.add_comm _ _
  zero_add u := by funext S; exact K.zero_add _
  add_self u := by funext S; exact K.add_self _
  smul_add c u v := by funext S; exact K.left_distrib _ _ _
  add_smul c d u := by funext S; exact field_right_distrib K _ _ _
  mul_smul c d u := by funext S; exact K.mul_assoc _ _ _
  one_smul u := by funext S; exact K.one_mul _
  act_one := extPowAct_one K
  act_mul := extPowAct_mul K
  act_add A u v := by
    funext S; dsimp only [extPowAct]
    rw [← fieldSum_add]
    exact fieldSum_congr K (fun T _ => K.left_distrib _ _ _)
  act_smul A c u := by
    funext S; dsimp only [extPowAct]
    rw [fieldSum_mul_l]
    apply fieldSum_congr K; intro T _
    rw [← K.mul_assoc, K.mul_comm (boolToK K _), K.mul_assoc]

/-! ### Helper: `kSubMem`, `swapKSub`, `replaceKSub`, and action of swaps/transvections -/

private def kSubMem {n k : Nat} (x : Fin n) (S : KSub n k) : Bool :=
  (List.finRange k).any (fun a => decide (S.fn a = x))

private theorem kSubMem_iff {n k : Nat} (x : Fin n) (S : KSub n k) :
    kSubMem x S = true ↔ ∃ a : Fin k, S.fn a = x := by
  dsimp only [kSubMem]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, _, ha⟩; exact ⟨a, of_decide_eq_true ha⟩
  · rintro ⟨a, ha⟩; exact ⟨a, List.mem_finRange a, decide_eq_true ha⟩

private theorem kSub_eq_of_same_mem {n k : Nat} {S T : KSub n k}
    (h : ∀ x : Fin n, kSubMem x S = kSubMem x T) : S = T := by
  have hsub : ∀ (X Y : KSub n k), (∀ x, kSubMem x X = true → kSubMem x Y = true) →
      ∀ a, (Y.fn a).val ≤ (X.fn a).val := fun X Y hxy =>
    kSub_le_of_subset X Y (fun a => (kSubMem_iff _ _).mp (hxy (X.fn a) ((kSubMem_iff _ _).mpr ⟨a, rfl⟩)))
  apply kSub_ext; funext a
  exact Fin.ext (Nat.le_antisymm
    (hsub T S (fun x hx => by rw [h x]; exact hx) a)
    (hsub S T (fun x hx => by rw [← h x]; exact hx) a))

private theorem exists_kSub_of_filter {n k : Nat} (p : Fin n → Bool)
    (hlen : ((List.finRange n).filter p).length = k) :
    ∃ T : KSub n k, ∀ x : Fin n, kSubMem x T = p x := by
  let s := (List.finRange n).filter p
  have hs_len : s.length = k := hlen
  have hs_str : ∀ a b : Fin k, a.val < b.val →
      (s[a.val]'(by omega)).val < (s[b.val]'(by omega)).val := by
    have hgen : ∀ (r : List (Fin n)),
        (∀ i j (hi : i < r.length) (hj : j < r.length), i < j → (r[i]'hi).val < (r[j]'hj).val) →
        ∀ i j (hi : i < (r.filter p).length) (hj : j < (r.filter p).length),
          i < j → ((r.filter p)[i]'hi).val < ((r.filter p)[j]'hj).val := by
      intro r hr
      induction r with
      | nil => intro i _ hi; simp at hi
      | cons x rest ih =>
        have hrest : ∀ i j (hi : i < rest.length) (hj : j < rest.length), i < j →
            (rest[i]'hi).val < (rest[j]'hj).val := fun i j hi hj hij => by
          have := hr (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
          simpa using this
        dsimp only [List.filter]
        cases hp : p x
        · exact ih hrest
        · intro i j hi hj hij
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have hmem_rest : (rest.filter p)[j]'(by simpa using hj) ∈ rest :=
                (List.mem_filter.mp (List.getElem_mem _)).1
              rcases List.getElem_of_mem hmem_rest with ⟨idx, hidx, heq⟩
              have := hr 0 (idx + 1) (by simp) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ _)
              simpa [heq] using this
          | succ i =>
            cases j with
            | zero => omega
            | succ j =>
              simp only [List.getElem_cons_succ]
              exact ih hrest i j (by simpa using hi) (by simpa using hj) (Nat.lt_of_succ_lt_succ hij)
    intro a b hab
    exact hgen (List.finRange n) (fun i j hi hj hij => by simp [hij]) a.val b.val (show a.val < (List.filter p (List.finRange n)).length by rw [hlen]; exact a.isLt) (show b.val < (List.filter p (List.finRange n)).length by rw [hlen]; exact b.isLt) hab
  let T : KSub n k := ⟨fun a => s[a.val]'(by omega), hs_str⟩
  refine ⟨T, fun x => ?_⟩
  cases hpx : p x
  · cases hmx : kSubMem x T
    · rfl
    · rcases (kSubMem_iff x T).mp hmx with ⟨a, ha⟩
      have hxs : x ∈ s := ha ▸ List.getElem_mem _
      have := (List.mem_filter.mp hxs).2
      rw [hpx] at this; cases this
  · apply (kSubMem_iff x T).mpr
    have hxs : x ∈ s := List.mem_filter.mpr ⟨List.mem_finRange x, hpx⟩
    rcases List.getElem_of_mem hxs with ⟨idx, hidx, heq⟩
    exact ⟨⟨idx, by omega⟩, heq⟩

private theorem filter_length_kSubMem {n k : Nat} (S : KSub n k) :
    ((List.finRange n).filter (fun x => kSubMem x S)).length = k := by
  have hperm : ((List.finRange n).filter (fun x => kSubMem x S)).Perm ((List.finRange k).map S.fn) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
        (nodup_map_of_inj_on (List.nodup_finRange k) (fun _ _ _ _ h => kSub_inj S h))]
    intro x
    simp only [List.mem_filter, List.mem_finRange, true_and, kSubMem_iff, List.mem_map]
  rw [hperm.length_eq, List.length_map, List.length_finRange]

private theorem exists_swapKSub {n k : Nat} (i j : Fin n) (S : KSub n k) :
    ∃ T : KSub n k, ∀ x : Fin n, kSubMem x T = kSubMem (swapFin i j x) S := by
  have hlen : ((List.finRange n).filter (fun x => kSubMem (swapFin i j x) S)).length = k := by
    have hperm : (((List.finRange n).filter (fun x => kSubMem (swapFin i j x) S)).map (swapFin i j)).Perm
        ((List.finRange n).filter (fun x => kSubMem x S)) := by
      have hnd1 : (((List.finRange n).filter (fun x => kSubMem (swapFin i j x) S)).map (swapFin i j)).Nodup := by
        refine nodup_map_of_inj_on ((List.nodup_finRange n).filter _) (fun a _ b _ hab => ?_)
        calc a = swapFin i j (swapFin i j a) := (swapFin_invol _ _ _).symm
          _ = swapFin i j (swapFin i j b) := by rw [hab]
          _ = b := swapFin_invol _ _ _
      rw [List.perm_ext_iff_of_nodup hnd1 ((List.nodup_finRange n).filter _)]
      intro x
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx; exact ⟨swapFin i j x, by rw [swapFin_invol]; exact hx, swapFin_invol _ _ _⟩
    have h1 := hperm.length_eq
    rw [List.length_map, filter_length_kSubMem] at h1
    exact h1
  exact exists_kSub_of_filter (fun x => kSubMem (swapFin i j x) S) hlen

private theorem extPowAct_swap (K : Char2Field) {n k : Nat} (i j : Fin n)
    (v : KSub n k → K.carrier) (S T : KSub n k)
    (hST : ∀ x, kSubMem x T = kSubMem (swapFin i j x) S) :
    extPowAct K (gl2Swap i j) v S = v T := by
  dsimp only [extPowAct, gl2Swap]
  rw [fieldSum_single K (nodup_allKSubs n k) (mem_allKSubs T)]
  · -- detBool (fun r c => mat2Swap i j (S.fn r) (T.fn c)) = true
    have hbij : ∀ r : Fin k, ∃ c : Fin k, T.fn c = swapFin i j (S.fn r) := fun r => by
      have hm : kSubMem (swapFin i j (S.fn r)) T = true := by
        rw [hST, swapFin_invol]; exact (kSubMem_iff _ _).mpr ⟨r, rfl⟩
      exact (kSubMem_iff _ _).mp hm
    let σ : Fin k → Fin k := fun r =>
      match (List.finRange k).find? (fun c => decide (T.fn c = swapFin i j (S.fn r))) with
      | some c => c
      | none => r
    have hσ : ∀ r, T.fn (σ r) = swapFin i j (S.fn r) := fun r => by
      dsimp only [σ]
      rcases hbij r with ⟨c₀, hc₀⟩
      cases hf : (List.finRange k).find? (fun c => decide (T.fn c = swapFin i j (S.fn r))) with
      | none => have := List.find?_eq_none.mp hf c₀ (List.mem_finRange c₀); simp [hc₀] at this
      | some c => dsimp only; have hfs := List.find?_some hf; exact of_decide_eq_true hfs
    have hσ_inj : ∀ r₁ r₂, σ r₁ = σ r₂ → r₁ = r₂ := fun r₁ r₂ h => by
      have h1 : swapFin i j (S.fn r₁) = swapFin i j (S.fn r₂) := by rw [← hσ r₁, ← hσ r₂, h]
      apply kSub_inj S
      calc S.fn r₁ = swapFin i j (swapFin i j (S.fn r₁)) := (swapFin_invol _ _ _).symm
        _ = swapFin i j (swapFin i j (S.fn r₂)) := by rw [h1]
        _ = S.fn r₂ := swapFin_invol _ _ _
    have hbij_inv : ∀ c : Fin k, ∃ r : Fin k, S.fn r = swapFin i j (T.fn c) := fun c => by
      have hm : kSubMem (swapFin i j (T.fn c)) S = true := by
        rw [← hST]; exact (kSubMem_iff _ _).mpr ⟨c, rfl⟩
      exact (kSubMem_iff _ _).mp hm
    let σinv : Fin k → Fin k := fun c =>
      match (List.finRange k).find? (fun r => decide (S.fn r = swapFin i j (T.fn c))) with
      | some r => r
      | none => c
    have hσinv : ∀ c, S.fn (σinv c) = swapFin i j (T.fn c) := fun c => by
      dsimp only [σinv]
      rcases hbij_inv c with ⟨r₀, hr₀⟩
      cases hf : (List.finRange k).find? (fun r => decide (S.fn r = swapFin i j (T.fn c))) with
      | none => have := List.find?_eq_none.mp hf r₀ (List.mem_finRange r₀); simp [hr₀] at this
      | some r => dsimp only; have hfs := List.find?_some hf; exact of_decide_eq_true hfs
    have hlr : ∀ r, σinv (σ r) = r := fun r =>
      kSub_inj S (by rw [hσinv, hσ, swapFin_invol])
    have hrl : ∀ c, σ (σinv c) = c := fun c =>
      kSub_inj T (by rw [hσ, hσinv, swapFin_invol])
    have hmat : (fun r c => mat2Swap i j (S.fn r) (T.fn c)) = (fun r c => mat2One k (σ r) c) := by
      funext r c; rw [mat2Swap_eq, ← hσ r]
      dsimp only [mat2One]
      exact decide_eq_decide.mpr ⟨fun h => (kSub_inj T h).symm, fun h => h ▸ rfl⟩
    rw [hmat, detBool_perm_rows (mat2One k) σ σinv hlr hrl, detBool_one, boolToK, if_pos rfl, K.one_mul]
  · intro T' _ hne
    have hex : ∃ r : Fin k, ∀ c : Fin k, T'.fn c ≠ swapFin i j (S.fn r) := by
      by_contra hall
      apply hne
      apply kSub_eq_of_same_mem
      intro x
      rw [hST x]
      -- kSubMem x T' = kSubMem (swapFin i j x) S
      have hsub : ∀ r : Fin k, kSubMem (swapFin i j (S.fn r)) T' = true := fun r => by
        by_contra hn
        exact hall ⟨r, fun c h => hn ((kSubMem_iff _ _).mpr ⟨c, h⟩)⟩
      -- Both T' and T have size k and T ⊆ T', so T' = T
      have hsub_T : ∀ y, kSubMem y T = true → kSubMem y T' = true := fun y hy => by
        rw [hST y] at hy
        rcases (kSubMem_iff _ _).mp hy with ⟨r, hr⟩
        have h1 : y = swapFin i j (S.fn r) := by rw [hr, swapFin_invol]
        rw [h1]; exact hsub r
      have hmem_eq : ∀ y, kSubMem y T' = kSubMem y T := by
        intro y
        cases hT : kSubMem y T
        · cases hT' : kSubMem y T'
          · rfl
          · exfalso
            have hsub_list : ((List.finRange n).filter (fun z => kSubMem z T)).Sublist
                ((List.finRange n).filter (fun z => kSubMem z T')) := by
              have hgen : ∀ (l : List (Fin n)), (∀ z, kSubMem z T = true → kSubMem z T' = true) →
                  (l.filter (fun z => kSubMem z T)).Sublist (l.filter (fun z => kSubMem z T')) := by
                intro l h
                induction l with
                | nil => exact List.Sublist.slnil
                | cons a rest ih =>
                  dsimp only [List.filter]
                  cases h1 : kSubMem a T
                  · cases kSubMem a T'
                    · exact ih
                    · exact List.Sublist.cons a ih
                  · rw [h a h1]; exact List.Sublist.cons_cons a ih
              exact hgen (List.finRange n) hsub_T
            have hlen_eq : ((List.finRange n).filter (fun z => kSubMem z T)).length =
                ((List.finRange n).filter (fun z => kSubMem z T')).length := by
              rw [filter_length_kSubMem, filter_length_kSubMem]
            have heq_list := hsub_list.eq_of_length hlen_eq
            have hym : y ∈ (List.finRange n).filter (fun z => kSubMem z T') :=
              List.mem_filter.mpr ⟨List.mem_finRange y, hT'⟩
            rw [← heq_list, List.mem_filter] at hym
            rw [hT] at hym; cases hym.2
        · exact hsub_T y hT
      rw [hmem_eq x, hST x]
    rcases hex with ⟨r₀, hr₀⟩
    have hdet0 : detBool (fun r c => mat2Swap i j (S.fn r) (T'.fn c)) = false := by
      apply detBool_eq_false_of_zero_row _ r₀
      intro c; rw [mat2Swap_eq]; exact decide_eq_false (hr₀ c)
    rw [hdet0, boolToK, if_neg (by decide), field_zero_mul]

private theorem exists_replaceKSub {n k : Nat} {i j : Fin n} (hij : i ≠ j)
    (S : KSub n k) (hi : kSubMem i S = true) (hj : kSubMem j S = false) :
    ∃ T : KSub n k, ∀ x : Fin n,
      kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S) := by
  let p : Fin n → Bool := fun x => if x = i then false else if x = j then true else kSubMem x S
  have hlen : ((List.finRange n).filter p).length = k := by
    let fS := (List.finRange n).filter (fun x => kSubMem x S)
    let fT := (List.finRange n).filter p
    have hperm : (i :: fT).Perm (j :: fS) := by
      have hi_fT : i ∉ fT := by simp [fT, p]
      have hj_fS : j ∉ fS := by simp [fS, hj]
      rw [List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨hi_fT, (List.nodup_finRange n).filter _⟩)
          (List.nodup_cons.mpr ⟨hj_fS, (List.nodup_finRange n).filter _⟩)]
      intro x
      simp only [List.mem_cons, List.mem_filter, List.mem_finRange, true_and, fT, fS, p]
      by_cases hxi : x = i
      · subst hxi; simp [hi]
      · by_cases hxj : x = j
        · subst hxj; simp [hxi]
        · simp [hxi, hxj]
    have h1 := hperm.length_eq
    simp only [List.length_cons, fS, fT, filter_length_kSubMem] at h1
    omega
  exact exists_kSub_of_filter p hlen

private theorem detBool_transv_minor {n k : Nat} {i j : Fin n} (hij : i ≠ j)
    (S T : KSub n k) :
    detBool (fun r c => mat2Transv i j (S.fn r) (T.fn c)) =
    xor (kSubEq S T)
        (kSubMem i S && !kSubMem j S &&
         (List.finRange n).all (fun x =>
           decide (kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S)))) := by
  -- Helper: determinant of a matrix where row r₀ is replaced by v₁ ^^ v₂ is xor of the two dets
  have hdet_row_xor : ∀ (M₁ M₂ : Mat2 k) (r₀ : Fin k),
      (∀ r c, r ≠ r₀ → M₁ r c = M₂ r c) →
      detBool (fun r c => if r = r₀ then xor (M₁ r₀ c) (M₂ r₀ c) else M₁ r c) =
      xor (detBool M₁) (detBool M₂) := by
    intro M₁ M₂ r₀ hother
    dsimp only [detBool]
    rw [← boolSum_add]
    apply boolSum_congr; intro p hp
    have hlen := listPerms_len hp
    have hprod_split : ∀ (f : Fin k → Bool),
        boolProd (List.finRange k) f =
        (f r₀ && boolProd ((List.finRange k).erase r₀) f) := fun f => by
      have hperm := List.perm_cons_erase (List.mem_finRange r₀)
      rw [boolProd_perm hperm f]; rfl
    rw [hprod_split, hprod_split, hprod_split]
    have her : ∀ (M : Mat2 k), (∀ r c, r ≠ r₀ → M r c = M₁ r c) →
        boolProd ((List.finRange k).erase r₀) (fun r => match p[r.val]? with | some c => M r c | none => false) =
        boolProd ((List.finRange k).erase r₀) (fun r => match p[r.val]? with | some c => M₁ r c | none => false) := by
      intro M hM
      apply boolProd_congr; intro r hr
      have hne : r ≠ r₀ := mem_erase_ne_of_nodup (List.nodup_finRange k) hr
      rw [List.getElem?_eq_getElem (show r.val < p.length by omega)]
      exact hM r _ hne
    have her1 := her (fun r c => if r = r₀ then xor (M₁ r₀ c) (M₂ r₀ c) else M₁ r c) (fun r c h => if_neg h)
    have her2 := her M₂ (fun r c h => (hother r c h).symm)
    rw [List.getElem?_eq_getElem (by omega)]; dsimp only; rw [if_pos rfl]
    calc (xor (M₁ r₀ (p[r₀.val]'(by omega))) (M₂ r₀ (p[r₀.val]'(by omega))) &&
          boolProd ((List.finRange k).erase r₀) (fun r =>
            match p[r.val]? with | some c => if r = r₀ then xor (M₁ r₀ c) (M₂ r₀ c) else M₁ r c | none => false))
        = (xor (M₁ r₀ (p[r₀.val]'(by omega))) (M₂ r₀ (p[r₀.val]'(by omega))) &&
          boolProd ((List.finRange k).erase r₀) (fun r =>
            match p[r.val]? with | some c => M₁ r c | none => false)) := congrArg (_ && ·) her1
      _ = xor (M₁ r₀ (p[r₀.val]'(by omega)) &&
          boolProd ((List.finRange k).erase r₀) (fun r =>
            match p[r.val]? with | some c => M₁ r c | none => false))
          (M₂ r₀ (p[r₀.val]'(by omega)) &&
          boolProd ((List.finRange k).erase r₀) (fun r =>
            match p[r.val]? with | some c => M₁ r c | none => false)) := xor_and_b _ _ _
      _ = xor (M₁ r₀ (p[r₀.val]'(by omega)) &&
          boolProd ((List.finRange k).erase r₀) (fun r =>
            match p[r.val]? with | some c => M₁ r c | none => false))
          (M₂ r₀ (p[r₀.val]'(by omega)) &&
          boolProd ((List.finRange k).erase r₀) (fun r =>
            match p[r.val]? with | some c => M₂ r c | none => false)) := congrArg (xor _) (congrArg (_ && ·) her2.symm)
  -- Helper: det of identity minor (S, T) is kSubEq S T
  have hdet_id : ∀ (X Y : KSub n k), detBool (fun r c => mat2One n (X.fn r) (Y.fn c)) = kSubEq X Y := by
    intro X Y
    cases heq : kSubEq X Y
    · have hne : X ≠ Y := fun h => by rw [(kSubEq_eq_true X Y).mpr h] at heq; cases heq
      have hex : ∃ r : Fin k, ∀ c : Fin k, X.fn r ≠ Y.fn c := by
        by_contra hall
        apply hne; apply kSub_eq_of_same_mem
        have hsub : ∀ x, kSubMem x X = true → kSubMem x Y = true := fun x hx => by
          rcases (kSubMem_iff x X).mp hx with ⟨r, rfl⟩
          by_contra hn; exact hall ⟨r, fun c hc => hn ((kSubMem_iff _ _).mpr ⟨c, hc.symm⟩)⟩
        intro x
        cases hX : kSubMem x X
        · cases hY : kSubMem x Y
          · rfl
          · exfalso
            have hsl : ((List.finRange n).filter (fun z => kSubMem z X)).Sublist
                ((List.finRange n).filter (fun z => kSubMem z Y)) := by
              have hgen : ∀ l : List (Fin n),
                  (l.filter (fun z => kSubMem z X)).Sublist (l.filter (fun z => kSubMem z Y)) := by
                intro l; induction l with
                | nil => exact List.Sublist.slnil
                | cons a t ih =>
                  dsimp only [List.filter]
                  cases h1 : kSubMem a X
                  · cases kSubMem a Y
                    · exact ih
                    · exact List.Sublist.cons a ih
                  · rw [hsub a h1]; exact List.Sublist.cons_cons a ih
              exact hgen (List.finRange n)
            have heql := hsl.eq_of_length (by rw [filter_length_kSubMem, filter_length_kSubMem])
            have hxm : x ∈ (List.finRange n).filter (fun z => kSubMem z Y) :=
              List.mem_filter.mpr ⟨List.mem_finRange x, hY⟩
            rw [← heql, List.mem_filter] at hxm
            rw [hX] at hxm; cases hxm.2
        · exact (hsub x hX).symm
      rcases hex with ⟨r₀, hr₀⟩
      exact detBool_eq_false_of_zero_row _ r₀ (fun c => decide_eq_false (hr₀ c))
    · have hXY : X = Y := (kSubEq_eq_true X Y).mp heq
      subst hXY
      have h1 : (fun r c => mat2One n (X.fn r) (X.fn c)) = mat2One k := by
        funext r c; dsimp only [mat2One]
        exact decide_eq_decide.mpr ⟨kSub_inj X, fun h => h ▸ rfl⟩
      rw [h1, detBool_one]
  -- Case split on whether i ∈ S
  cases hiS : kSubMem i S
  · -- i ∉ S: transvection minor equals identity minor
    have hmat : (fun r c => mat2Transv i j (S.fn r) (T.fn c)) = (fun r c => mat2One n (S.fn r) (T.fn c)) := by
      funext r c; dsimp only [mat2Transv, mat2One]
      have hne : S.fn r ≠ i := fun h => by
        have := (kSubMem_iff i S).mpr ⟨r, h⟩
        rw [hiS] at this; cases this
      have hf : decide (S.fn r = i ∧ T.fn c = j) = false := decide_eq_false (fun h => hne h.1)
      rw [hf, Bool.xor_false]
    rw [hmat, hdet_id]
    simp
  · -- i ∈ S: let r₀ be the unique index with S.fn r₀ = i
    rcases (kSubMem_iff i S).mp hiS with ⟨r₀, hr₀⟩
    let M₁ : Mat2 k := fun r c => mat2One n (S.fn r) (T.fn c)
    let M₂ : Mat2 k := fun r c => if r = r₀ then decide (T.fn c = j) else mat2One n (S.fn r) (T.fn c)
    have hmat : (fun r c => mat2Transv i j (S.fn r) (T.fn c)) =
        (fun r c => if r = r₀ then xor (M₁ r₀ c) (M₂ r₀ c) else M₁ r c) := by
      funext r c; dsimp only [mat2Transv, mat2One, M₁, M₂]
      by_cases hrr0 : r = r₀
      · subst hrr0; simp [hr₀, eq_comm]
      · have hne : S.fn r ≠ i := fun h => hrr0 (kSub_inj S (h.trans hr₀.symm))
        have hf : decide (S.fn r = i ∧ T.fn c = j) = false := decide_eq_false (fun h => hne h.1)
        rw [if_neg hrr0, hf, Bool.xor_false]
    rw [hmat, hdet_row_xor M₁ M₂ r₀ (fun r c h => (if_neg h).symm), hdet_id]
    congr 1
    -- Now compute detBool M₂
    cases hjS : kSubMem j S
    · -- j ∉ S: let S' be replaceKSub i j S
      rcases exists_replaceKSub hij S hiS hjS with ⟨S', hS'⟩
      have hdetM2 : detBool M₂ = kSubEq S' T := by
        -- M₂ has rows corresponding to S' (possibly permuted)
        -- Specifically, the map r ↦ (if r = r₀ then j else S.fn r) is a bijection Fin k → im(S')
        let g : Fin k → Fin n := fun r => if r = r₀ then j else S.fn r
        have hg_mem : ∀ r, kSubMem (g r) S' = true := fun r => by
          rw [hS']; dsimp only [g]
          by_cases hrr0 : r = r₀
          · subst hrr0; simp [hij.symm]
          · have hne_i : S.fn r ≠ i := fun h => hrr0 (kSub_inj S (h.trans hr₀.symm))
            have hne_j : S.fn r ≠ j := fun h => by
              have := (kSubMem_iff j S).mpr ⟨r, h⟩; rw [hjS] at this; cases this
            simp [hrr0, hne_i, hne_j]; exact (kSubMem_iff _ _).mpr ⟨r, rfl⟩
        have hg_inj : ∀ r₁ r₂, g r₁ = g r₂ → r₁ = r₂ := fun r₁ r₂ h => by
          dsimp only [g] at h
          by_cases h1 : r₁ = r₀ <;> by_cases h2 : r₂ = r₀
          · exact h1.trans h2.symm
          · rw [if_pos h1, if_neg h2] at h
            have := (kSubMem_iff j S).mpr ⟨r₂, h.symm⟩; rw [hjS] at this; cases this
          · rw [if_neg h1, if_pos h2] at h
            have := (kSubMem_iff j S).mpr ⟨r₁, h⟩; rw [hjS] at this; cases this
          · rw [if_neg h1, if_neg h2] at h; exact kSub_inj S h
        let σ : Fin k → Fin k := fun r =>
          match (List.finRange k).find? (fun a => decide (S'.fn a = g r)) with
          | some a => a
          | none => r
        have hσ : ∀ r, S'.fn (σ r) = g r := fun r => by
          dsimp only [σ]
          rcases (kSubMem_iff (g r) S').mp (hg_mem r) with ⟨a₀, ha₀⟩
          cases hf : (List.finRange k).find? (fun a => decide (S'.fn a = g r)) with
          | none => have := List.find?_eq_none.mp hf a₀ (List.mem_finRange a₀); simp [ha₀] at this
          | some a => dsimp only; have hfs := List.find?_some hf; exact of_decide_eq_true hfs
        have hσ_surj : ∀ a : Fin k, ∃ r : Fin k, σ r = a := fun a => by
          have hm := (kSubMem_iff (S'.fn a) S').mpr ⟨a, rfl⟩
          rw [hS'] at hm
          by_cases h1 : S'.fn a = i
          · rw [if_pos h1] at hm; cases hm
          · by_cases h2 : S'.fn a = j
            · exact ⟨r₀, kSub_inj S' (by rw [hσ, h2]; simp [g])⟩
            · rw [if_neg h1, if_neg h2] at hm
              rcases (kSubMem_iff _ _).mp hm with ⟨r, hr⟩
              have hrr0 : r ≠ r₀ := fun h => h1 (by rw [← hr, h, hr₀])
              exact ⟨r, kSub_inj S' (by rw [hσ]; simp [g, hrr0, hr])⟩
        let σinv : Fin k → Fin k := fun a =>
          match (List.finRange k).find? (fun r => decide (σ r = a)) with
          | some r => r
          | none => a
        have hrl : ∀ a, σ (σinv a) = a := fun a => by
          dsimp only [σinv]
          rcases hσ_surj a with ⟨r₀', hr₀'⟩
          cases hf : (List.finRange k).find? (fun r => decide (σ r = a)) with
          | none => have := List.find?_eq_none.mp hf r₀' (List.mem_finRange r₀'); simp [hr₀'] at this
          | some r => dsimp only; have hfs := List.find?_some hf; exact of_decide_eq_true hfs
        have hlr : ∀ r, σinv (σ r) = r := fun r =>
          hg_inj _ _ (by rw [← hσ (σinv (σ r)), hrl, hσ])
        have hM2_eq : M₂ = fun r c => mat2One n (S'.fn (σ r)) (T.fn c) := by
          funext r c; rw [hσ r]
          dsimp only [M₂, g, mat2One]
          by_cases hrr0 : r = r₀
          · subst hrr0; simp [eq_comm]
          · simp [hrr0]
        rw [hM2_eq, detBool_perm_rows (fun r c => mat2One n (S'.fn r) (T.fn c)) σ σinv hlr hrl, hdet_id]
      rw [hdetM2]
      simp only [Bool.not_false, Bool.true_and]
      cases hST' : kSubEq S' T
      · symm; rw [Bool.eq_false_iff]; intro hall
        have hT_eq : T = S' := kSub_eq_of_same_mem (fun x => by
          rw [hS' x]
          exact of_decide_eq_true (List.all_eq_true.mp hall x (List.mem_finRange x)))
        rw [(kSubEq_eq_true S' T).mpr hT_eq.symm] at hST'; cases hST'
      · have hT_eq : S' = T := (kSubEq_eq_true S' T).mp hST'
        subst hT_eq
        symm; rw [List.all_eq_true]; intro x _
        exact decide_eq_true (hS' x)
    · -- j ∈ S: M₂ has two identical rows (r₀ and r_j), so detBool M₂ = false
      rcases (kSubMem_iff j S).mp hjS with ⟨r₁, hr₁⟩
      have hrne : r₀ ≠ r₁ := fun h => hij (hr₀.symm.trans (h ▸ hr₁))
      have hdet0 : detBool M₂ = false := by
        apply detBool_eq_false_of_dup_row M₂ hrne
        intro c
        dsimp only [M₂, mat2One]
        rw [if_pos rfl, if_neg hrne.symm, hr₁]
        exact decide_eq_decide.mpr eq_comm
      rw [hdet0]; simp

private theorem extPowAct_transv_add (K : Char2Field) {n k : Nat} {i j : Fin n} (hij : i ≠ j)
    (v : KSub n k → K.carrier) (S : KSub n k) :
    K.add (extPowAct K (gl2Transv hij) v S) (v S) =
    if kSubMem i S = true then
      if kSubMem j S = false then
        fieldSum K (allKSubs n k) (fun T =>
          if (List.finRange n).all (fun x =>
            decide (kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S)))
          then v T else K.zero)
      else K.zero
    else K.zero := by
  dsimp only [extPowAct, gl2Transv]
  have h1 : fieldSum K (allKSubs n k) (fun T =>
        K.mul (boolToK K (detBool (fun r c => mat2Transv i j (S.fn r) (T.fn c)))) (v T)) =
      K.add (v S) (fieldSum K (allKSubs n k) (fun T =>
        K.mul (boolToK K (kSubMem i S && !kSubMem j S &&
          (List.finRange n).all (fun x =>
            decide (kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S)))))
          (v T))) := by
    have hsplit : ∀ T ∈ allKSubs n k,
        K.mul (boolToK K (detBool (fun r c => mat2Transv i j (S.fn r) (T.fn c)))) (v T) =
        K.add (K.mul (boolToK K (kSubEq S T)) (v T))
              (K.mul (boolToK K (kSubMem i S && !kSubMem j S &&
                (List.finRange n).all (fun x =>
                  decide (kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S)))))
                (v T)) := by
      intro T _
      rw [detBool_transv_minor hij S T, boolToK_xor, field_right_distrib]
    rw [fieldSum_congr K hsplit, fieldSum_add]
    congr 1
    rw [fieldSum_single K (nodup_allKSubs n k) (mem_allKSubs S)]
    · rw [(kSubEq_eq_true S S).mpr rfl, boolToK, if_pos rfl, K.one_mul]
    · intro T _ hne
      have hf : kSubEq S T = false := by
        cases h : kSubEq S T
        · rfl
        · exact absurd ((kSubEq_eq_true S T).mp h).symm hne
      rw [hf, boolToK, if_neg (by decide), field_zero_mul]
  rw [h1, K.add_comm (v S), K.add_assoc, K.add_self, field_add_zero]
  by_cases hi : kSubMem i S = true
  · rw [if_pos hi]
    by_cases hj : kSubMem j S = false
    · rw [if_pos hj, hi, hj]
      apply fieldSum_congr K; intro T _
      simp only [Bool.not_false, Bool.true_and]
      cases (List.finRange n).all (fun x =>
        decide (kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S)))
      · simp [boolToK, field_zero_mul]
      · simp [boolToK, K.one_mul]
    · rw [if_neg hj]
      have hjt : kSubMem j S = true := by cases h : kSubMem j S <;> simp_all
      apply fieldSum_zero K; intro T _
      simp [hi, hjt, boolToK, field_zero_mul]
  · rw [if_neg hi]
    have hif : kSubMem i S = false := by cases h : kSubMem i S <;> simp_all
    apply fieldSum_zero K; intro T _
    simp [hif, boolToK, field_zero_mul]

private theorem extPowAct_transv_add_val (K : Char2Field) {n k : Nat} {i j : Fin n} (hij : i ≠ j)
    (v : KSub n k → K.carrier) (S T : KSub n k)
    (hi : kSubMem i S = true) (hj : kSubMem j S = false)
    (hST : ∀ x, kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S)) :
    K.add (extPowAct K (gl2Transv hij) v S) (v S) = v T := by
  rw [extPowAct_transv_add K hij v S, if_pos hi, if_pos hj]
  rw [fieldSum_single K (nodup_allKSubs n k) (mem_allKSubs T)]
  · have hall : (List.finRange n).all (fun x =>
        decide (kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S))) = true := by
      rw [List.all_eq_true]; intro x _; exact decide_eq_true (hST x)
    rw [if_pos hall]
  · intro T' _ hne
    have hf : (List.finRange n).all (fun x =>
        decide (kSubMem x T' = (if x = i then false else if x = j then true else kSubMem x S))) = false := by
      rw [Bool.eq_false_iff]; intro hall
      apply hne
      apply kSub_eq_of_same_mem; intro x
      rw [hST x]
      exact of_decide_eq_true (List.all_eq_true.mp hall x (List.mem_finRange x))
    rw [if_neg (by rw [hf]; decide)]

/-! ### Irreducibility of `extPowMod K n k` -/

private def kSubDelta (K : Char2Field) {n k : Nat} (T : KSub n k) : KSub n k → K.carrier :=
  fun S => if kSubEq S T then K.one else K.zero

private theorem extPowMod_simple (K : Char2Field) {n k : Nat} (hk : k ≤ n) :
    IsSimpleMod (extPowMod K n k) := by
  classical
  constructor
  · refine ⟨kSubDelta K (initSub n k hk), fun h => ?_⟩
    have h1 := congrFun h (initSub n k hk)
    dsimp only [kSubDelta, extPowMod] at h1
    rw [(kSubEq_eq_true _ _).mpr rfl, if_pos rfl] at h1
    exact K.zero_ne_one h1.symm
  · intro Sub hSub
    by_cases hzero : ∀ v, Sub v → v = (extPowMod K n k).zero
    · left; exact hzero
    · right
      -- Extract a nonzero vector in Sub
      have hex_nz : ∃ v, Sub v ∧ v ≠ (extPowMod K n k).zero := by
        by_contra hall
        exact hzero (fun v hv => Classical.byContradiction (fun hne => hall ⟨v, hv, hne⟩))
      -- Helper: any vector is a sum of scaled deltas
      have hspan : (∀ T : KSub n k, Sub (kSubDelta K T)) → ∀ v : KSub n k → K.carrier, Sub v := by
        intro hdeltas v
        have hv_eq : ∀ (l : List (KSub n k)),
            Sub (fun S => fieldSum K l (fun T => K.mul (v T) (kSubDelta K T S))) := by
          intro l
          induction l with
          | nil => exact hSub.1
          | cons T rest ih =>
            have h1 : Sub (fun S => K.mul (v T) (kSubDelta K T S)) := hSub.2.2.1 (v T) _ (hdeltas T)
            exact hSub.2.1 _ _ h1 ih
        have hEq : (fun S => fieldSum K (allKSubs n k) (fun T => K.mul (v T) (kSubDelta K T S))) = v := by
          funext S
          rw [fieldSum_single K (nodup_allKSubs n k) (mem_allKSubs S)]
          · dsimp only [kSubDelta]; rw [(kSubEq_eq_true S S).mpr rfl, if_pos rfl, field_mul_one]
          · intro T _ hne
            dsimp only [kSubDelta]
            have hf : kSubEq S T = false := by
              cases h : kSubEq S T
              · rfl
              · exact absurd ((kSubEq_eq_true S T).mp h).symm hne
            rw [if_neg (by rw [hf]; decide), field_mul_zero]
        rw [← hEq]; exact hv_eq (allKSubs n k)
      -- Helper: if Sub contains one delta_T, swaps give all delta_T'
      have htrans_delta : ∀ T₀ : KSub n k, Sub (kSubDelta K T₀) → ∀ T : KSub n k, Sub (kSubDelta K T) := by
        intro T₀ hT₀
        -- Number of elements of T not in T₀
        let diffCnt : KSub n k → KSub n k → Nat := fun A B =>
          ((List.finRange n).filter (fun x => kSubMem x A && !kSubMem x B)).length
        have hind : ∀ d : Nat, ∀ A B : KSub n k, diffCnt A B ≤ d → Sub (kSubDelta K A) → Sub (kSubDelta K B) := by
          intro d
          induction d with
          | zero =>
            intro A B hle hA
            have hzero_len : ((List.finRange n).filter (fun x => kSubMem x A && !kSubMem x B)).length = 0 :=
              Nat.eq_zero_of_le_zero hle
            have hAB : A = B := by
              apply kSub_eq_of_same_mem
              have hsub : ∀ x, kSubMem x A = true → kSubMem x B = true := fun x hx => by
                cases hB : kSubMem x B
                · exfalso
                  have hmem : x ∈ (List.finRange n).filter (fun z => kSubMem z A && !kSubMem z B) :=
                    List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hx, hB]⟩
                  have := List.length_pos_of_mem hmem; omega
                · rfl
              intro x
              cases hAx : kSubMem x A
              · cases hBx : kSubMem x B
                · rfl
                · exfalso
                  have hsl : ((List.finRange n).filter (fun z => kSubMem z A)).Sublist
                      ((List.finRange n).filter (fun z => kSubMem z B)) := by
                    have hgen : ∀ l : List (Fin n),
                        (l.filter (fun z => kSubMem z A)).Sublist (l.filter (fun z => kSubMem z B)) := by
                      intro l; induction l with
                      | nil => exact List.Sublist.slnil
                      | cons a t ih =>
                        dsimp only [List.filter]
                        cases h1 : kSubMem a A
                        · cases kSubMem a B
                          · exact ih
                          · exact List.Sublist.cons a ih
                        · rw [hsub a h1]; exact List.Sublist.cons_cons a ih
                    exact hgen (List.finRange n)
                  have heql := hsl.eq_of_length (by rw [filter_length_kSubMem, filter_length_kSubMem])
                  have hxm : x ∈ (List.finRange n).filter (fun z => kSubMem z B) :=
                    List.mem_filter.mpr ⟨List.mem_finRange x, hBx⟩
                  rw [← heql, List.mem_filter] at hxm
                  rw [hAx] at hxm; cases hxm.2
              · exact (hsub x hAx).symm
            subst hAB; exact hA
          | succ d ih =>
            intro A B hle hA
            by_cases h0 : diffCnt A B = 0
            · exact ih A B (by omega) hA
            · have hpos : 0 < ((List.finRange n).filter (fun x => kSubMem x A && !kSubMem x B)).length :=
                Nat.pos_of_ne_zero h0
              rcases List.exists_mem_of_length_pos hpos with ⟨i, hi⟩
              have hi_prop := (List.mem_filter.mp hi).2
              have hiA : kSubMem i A = true := by cases h1 : kSubMem i A <;> simp_all
              have hiB : kSubMem i B = false := by cases h1 : kSubMem i B <;> simp_all
              -- Also ∃ j ∈ B \ A (since |A| = |B| = k)
              have hj_ex : ∃ j : Fin n, kSubMem j B = true ∧ kSubMem j A = false := by
                by_contra hall
                have hsub : ∀ x, kSubMem x B = true → kSubMem x A = true := fun x hx => by
                  cases hAx : kSubMem x A
                  · exfalso; exact hall ⟨x, hx, hAx⟩
                  · rfl
                have hsl : ((List.finRange n).filter (fun z => kSubMem z B)).Sublist
                    ((List.finRange n).filter (fun z => kSubMem z A)) := by
                  have hgen : ∀ l : List (Fin n),
                      (l.filter (fun z => kSubMem z B)).Sublist (l.filter (fun z => kSubMem z A)) := by
                    intro l; induction l with
                    | nil => exact List.Sublist.slnil
                    | cons a t ih =>
                      dsimp only [List.filter]
                      cases h1 : kSubMem a B
                      · cases kSubMem a A
                        · exact ih
                        · exact List.Sublist.cons a ih
                      · rw [hsub a h1]; exact List.Sublist.cons_cons a ih
                  exact hgen (List.finRange n)
                have heql := hsl.eq_of_length (by rw [filter_length_kSubMem, filter_length_kSubMem])
                have him : i ∈ (List.finRange n).filter (fun z => kSubMem z A) :=
                  List.mem_filter.mpr ⟨List.mem_finRange i, hiA⟩
                rw [← heql, List.mem_filter] at him
                rw [hiB] at him; cases him.2
              rcases hj_ex with ⟨j, hjB, hjA⟩
              have hij : i ≠ j := fun h => by rw [h, hjA] at hiA; cases hiA
              rcases exists_swapKSub i j A with ⟨A', hA'⟩
              have hA'_sub : Sub (kSubDelta K A') := by
                have hact : extPowAct K (gl2Swap i j) (kSubDelta K A) = kSubDelta K A' := by
                  funext S
                  rcases exists_swapKSub i j S with ⟨S', hS'⟩
                  rw [extPowAct_swap K i j (kSubDelta K A) S S' hS']
                  dsimp only [kSubDelta]
                  have heq : kSubEq S' A = kSubEq S A' := by
                    cases h1 : kSubEq S' A
                    · cases h2 : kSubEq S A'
                      · rfl
                      · exfalso
                        have hSA' := (kSubEq_eq_true S A').mp h2
                        have hS'A : S' = A := kSub_eq_of_same_mem (fun x => by
                          rw [hS' x, hSA', hA', swapFin_invol])
                        rw [(kSubEq_eq_true S' A).mpr hS'A] at h1; cases h1
                    · have hS'A := (kSubEq_eq_true S' A).mp h1
                      have hSA' : S = A' := kSub_eq_of_same_mem (fun x => by
                        rw [hA' x, ← hS'A, hS', swapFin_invol])
                      exact ((kSubEq_eq_true S A').mpr hSA').symm
                  rw [heq]
                rw [← hact]
                exact hSub.2.2.2 (gl2Swap i j) _ hA
              have hdec : diffCnt A' B < diffCnt A B := by
                -- A' \ B = (A \ B) \ {i}
                let lA := (List.finRange n).filter (fun x => kSubMem x A && !kSubMem x B)
                let lA' := (List.finRange n).filter (fun x => kSubMem x A' && !kSubMem x B)
                have hperm : (i :: lA').Perm lA := by
                  have hi_lA' : i ∉ lA' := by
                    simp [lA', hA', swapFin, hjA]
                  rw [List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨hi_lA', (List.nodup_finRange n).filter _⟩)
                      ((List.nodup_finRange n).filter _)]
                  intro x
                  simp only [List.mem_cons, List.mem_filter, List.mem_finRange, true_and, lA', hA']
                  by_cases hxi : x = i
                  · subst hxi; simp [hiA, hiB]
                  · by_cases hxj : x = j
                    · subst hxj; simp [hxi, hjB]
                    · simp [hxi, swapFin, hxj]
                have h1 := hperm.length_eq
                simp only [List.length_cons] at h1
                change lA'.length < lA.length; omega
              exact ih A' B (by omega) hA'_sub
        exact fun T => hind n T₀ T (by
          calc diffCnt T₀ T ≤ (List.finRange n).length := List.length_filter_le _ _
            _ = n := List.length_finRange) hT₀
      -- Descent on support size to obtain some delta_T in Sub
      let suppCount : (KSub n k → K.carrier) → Nat := fun v =>
        ((allKSubs n k).filter (fun T => !decide (v T = K.zero))).length
      have hdesc : ∀ m : Nat, ∀ v : KSub n k → K.carrier,
          Sub v → v ≠ (extPowMod K n k).zero → suppCount v ≤ m →
          ∃ T : KSub n k, Sub (kSubDelta K T) := by
        intro m
        induction m with
        | zero =>
          intro v _ hne hle
          exfalso; apply hne; funext T
          have h0 : ((allKSubs n k).filter (fun X => !decide (v X = K.zero))).length = 0 :=
            Nat.eq_zero_of_le_zero hle
          by_contra hnz
          have hm : T ∈ (allKSubs n k).filter (fun X => !decide (v X = K.zero)) :=
            List.mem_filter.mpr ⟨mem_allKSubs T, by dsimp only [extPowMod] at hnz; simp [hnz]⟩
          have := List.length_pos_of_mem hm; omega
        | succ m ih =>
          intro v hv hne hle
          -- Find T₁ in supp(v)
          have hT1 : ∃ T₁ : KSub n k, v T₁ ≠ K.zero := by
            by_contra hall
            apply hne; funext T
            exact Classical.byContradiction (fun h => hall ⟨T, h⟩)
          rcases hT1 with ⟨T₁, hv1⟩
          by_cases hother : ∃ T₂ : KSub n k, T₂ ≠ T₁ ∧ v T₂ ≠ K.zero
          · rcases hother with ⟨T₂, hne12, hv2⟩
            -- Find j ∈ T₁ \ T₂ and i ∈ T₂ \ T₁
            have hj_ex : ∃ j : Fin n, kSubMem j T₁ = true ∧ kSubMem j T₂ = false := by
              by_contra hall
              apply hne12
              have hsub : ∀ x, kSubMem x T₁ = true → kSubMem x T₂ = true := fun x hx => by
                cases h2 : kSubMem x T₂
                · exfalso; exact hall ⟨x, hx, h2⟩
                · rfl
              symm; apply kSub_eq_of_same_mem; intro x
              cases h1 : kSubMem x T₁
              · cases h2 : kSubMem x T₂
                · rfl
                · exfalso
                  have hsl : ((List.finRange n).filter (fun z => kSubMem z T₁)).Sublist
                      ((List.finRange n).filter (fun z => kSubMem z T₂)) := by
                    have hgen : ∀ l : List (Fin n),
                        (l.filter (fun z => kSubMem z T₁)).Sublist (l.filter (fun z => kSubMem z T₂)) := by
                      intro l; induction l with
                      | nil => exact List.Sublist.slnil
                      | cons a t ih' =>
                        dsimp only [List.filter]
                        cases ha1 : kSubMem a T₁
                        · cases kSubMem a T₂
                          · exact ih'
                          · exact List.Sublist.cons a ih'
                        · rw [hsub a ha1]; exact List.Sublist.cons_cons a ih'
                    exact hgen (List.finRange n)
                  have heql := hsl.eq_of_length (by rw [filter_length_kSubMem, filter_length_kSubMem])
                  have hxm : x ∈ (List.finRange n).filter (fun z => kSubMem z T₂) :=
                    List.mem_filter.mpr ⟨List.mem_finRange x, h2⟩
                  rw [← heql, List.mem_filter] at hxm
                  rw [h1] at hxm; cases hxm.2
              · exact (hsub x h1).symm
            have hi_ex : ∃ i : Fin n, kSubMem i T₂ = true ∧ kSubMem i T₁ = false := by
              by_contra hall
              apply hne12
              have hsub : ∀ x, kSubMem x T₂ = true → kSubMem x T₁ = true := fun x hx => by
                cases h1 : kSubMem x T₁
                · exfalso; exact hall ⟨x, hx, h1⟩
                · rfl
              apply kSub_eq_of_same_mem; intro x
              cases h2 : kSubMem x T₂
              · cases h1 : kSubMem x T₁
                · rfl
                · exfalso
                  have hsl : ((List.finRange n).filter (fun z => kSubMem z T₂)).Sublist
                      ((List.finRange n).filter (fun z => kSubMem z T₁)) := by
                    have hgen : ∀ l : List (Fin n),
                        (l.filter (fun z => kSubMem z T₂)).Sublist (l.filter (fun z => kSubMem z T₁)) := by
                      intro l; induction l with
                      | nil => exact List.Sublist.slnil
                      | cons a t ih' =>
                        dsimp only [List.filter]
                        cases ha2 : kSubMem a T₂
                        · cases kSubMem a T₁
                          · exact ih'
                          · exact List.Sublist.cons a ih'
                        · rw [hsub a ha2]; exact List.Sublist.cons_cons a ih'
                    exact hgen (List.finRange n)
                  have heql := hsl.eq_of_length (by rw [filter_length_kSubMem, filter_length_kSubMem])
                  have hxm : x ∈ (List.finRange n).filter (fun z => kSubMem z T₁) :=
                    List.mem_filter.mpr ⟨List.mem_finRange x, h1⟩
                  rw [← heql, List.mem_filter] at hxm
                  rw [h2] at hxm; cases hxm.2
              · exact (hsub x h2).symm
            rcases hj_ex with ⟨j, hj1, hj2⟩
            rcases hi_ex with ⟨i, hi2, hi1⟩
            have hij : i ≠ j := fun h => by rw [h, hj1] at hi1; cases hi1
            -- w = (E_{ij} + I) v ∈ Sub
            let w : KSub n k → K.carrier := (extPowMod K n k).add (extPowAct K (gl2Transv hij) v) v
            have hw_sub : Sub w := hSub.2.1 _ _ (hSub.2.2.2 (gl2Transv hij) v hv) hv
            -- w is nonzero at S₁ = replaceKSub j i T₁
            rcases exists_replaceKSub hij.symm T₁ hj1 hi1 with ⟨S₁, hS₁⟩
            have hS1_i : kSubMem i S₁ = true := by rw [hS₁]; simp [hij]
            have hS1_j : kSubMem j S₁ = false := by rw [hS₁]; simp
            have hS1_T1 : ∀ x, kSubMem x T₁ = (if x = i then false else if x = j then true else kSubMem x S₁) := by
              intro x; rw [hS₁]
              by_cases hxi : x = i
              · subst hxi; simp [hi1]
              · by_cases hxj : x = j
                · subst hxj; simp [hxi, hj1]
                · simp [hxi, hxj]
            have hw_S1 : w S₁ = v T₁ := extPowAct_transv_add_val K hij v S₁ T₁ hS1_i hS1_j hS1_T1
            have hw_ne : w ≠ (extPowMod K n k).zero := fun h => hv1 (hw_S1.symm.trans (congrFun h S₁))
            -- suppCount w < suppCount v (injection from supp(w) into supp(v) \ {T₂})
            let sw := (allKSubs n k).filter (fun S => !decide (w S = K.zero))
            let sv := (allKSubs n k).filter (fun T => !decide (v T = K.zero))
            have hsw_lt : sw.length < sv.length := by
              -- Map S ∈ sw to T = replaceKSub i j S ∈ sv.erase T₂
              have hmap_ex : ∀ S ∈ sw, ∃ T ∈ sv, T ≠ T₂ ∧
                  ∀ x, kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S) := by
                intro S hS
                have hwS_nz : w S ≠ K.zero := by
                  have := (List.mem_filter.mp hS).2; simpa using this
                have hS_ij : kSubMem i S = true ∧ kSubMem j S = false := by
                  by_contra hnot
                  have hw0 : w S = K.zero := by
                    dsimp only [w, extPowMod]
                    rw [extPowAct_transv_add K hij v S]
                    by_cases hiS : kSubMem i S = true
                    · rw [if_pos hiS]
                      by_cases hjS : kSubMem j S = false
                      · exact absurd ⟨hiS, hjS⟩ hnot
                      · rw [if_neg hjS]
                    · rw [if_neg hiS]
                  exact hwS_nz hw0
                rcases exists_replaceKSub hij S hS_ij.1 hS_ij.2 with ⟨T, hT⟩
                have hwS_eq : w S = v T := extPowAct_transv_add_val K hij v S T hS_ij.1 hS_ij.2 hT
                have hT_sv : T ∈ sv :=
                  List.mem_filter.mpr ⟨mem_allKSubs T, by simp [← hwS_eq, hwS_nz]⟩
                have hT_ne2 : T ≠ T₂ := fun h => by
                  have h1 := hT j
                  rw [h, hj2, if_neg hij.symm, if_pos rfl] at h1
                  cases h1
                exact ⟨T, hT_sv, hT_ne2, hT⟩
              -- Construct injective function sw → sv.erase T₂
              let φ : KSub n k → KSub n k := fun S =>
                match (allKSubs n k).find? (fun T =>
                  (List.finRange n).all (fun x =>
                    decide (kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S)))) with
                | some T => T
                | none => S
              have hφ_prop : ∀ S ∈ sw, φ S ∈ sv.erase T₂ ∧
                  ∀ x, kSubMem x (φ S) = (if x = i then false else if x = j then true else kSubMem x S) := by
                intro S hS
                rcases hmap_ex S hS with ⟨T₀, hT₀_sv, hT₀_ne, hT₀_mem⟩
                dsimp only [φ]
                cases hf : (allKSubs n k).find? (fun T =>
                    (List.finRange n).all (fun x =>
                      decide (kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S)))) with
                | none =>
                  have := List.find?_eq_none.mp hf T₀ (mem_allKSubs T₀)
                  have hall : (List.finRange n).all (fun x =>
                      decide (kSubMem x T₀ = (if x = i then false else if x = j then true else kSubMem x S))) = true :=
                    List.all_eq_true.mpr (fun x _ => decide_eq_true (hT₀_mem x))
                  exact False.elim (this hall)
                | some T =>
                  have hT_mem : ∀ x, kSubMem x T = (if x = i then false else if x = j then true else kSubMem x S) := fun x =>
                    of_decide_eq_true (List.all_eq_true.mp (by have := List.find?_some hf; exact this) x (List.mem_finRange x))
                  have hTT0 : T = T₀ := kSub_eq_of_same_mem (fun x => (hT_mem x).trans (hT₀_mem x).symm)
                  subst hTT0
                  exact ⟨(List.mem_erase_of_ne hT₀_ne).mpr hT₀_sv, hT_mem⟩
              have hφ_inj : ∀ S₁ ∈ sw, ∀ S₂ ∈ sw, φ S₁ = φ S₂ → S₁ = S₂ := by
                intro S₁ hS₁ S₂ hS₂ heq
                have h1 := (hφ_prop S₁ hS₁).2
                have h2 := (hφ_prop S₂ hS₂).2
                have hS1_ij : kSubMem i S₁ = true ∧ kSubMem j S₁ = false := by
                  have hnz : w S₁ ≠ K.zero := by have := (List.mem_filter.mp hS₁).2; simpa using this
                  by_contra hnot; apply hnz; dsimp only [w, extPowMod]
                  rw [extPowAct_transv_add K hij v S₁]
                  by_cases hi' : kSubMem i S₁ = true
                  · rw [if_pos hi']; by_cases hj' : kSubMem j S₁ = false
                    · exact absurd ⟨hi', hj'⟩ hnot
                    · rw [if_neg hj']
                  · rw [if_neg hi']
                have hS2_ij : kSubMem i S₂ = true ∧ kSubMem j S₂ = false := by
                  have hnz : w S₂ ≠ K.zero := by have := (List.mem_filter.mp hS₂).2; simpa using this
                  by_contra hnot; apply hnz; dsimp only [w, extPowMod]
                  rw [extPowAct_transv_add K hij v S₂]
                  by_cases hi' : kSubMem i S₂ = true
                  · rw [if_pos hi']; by_cases hj' : kSubMem j S₂ = false
                    · exact absurd ⟨hi', hj'⟩ hnot
                    · rw [if_neg hj']
                  · rw [if_neg hi']
                apply kSub_eq_of_same_mem; intro x
                by_cases hxi : x = i
                · subst hxi; rw [hS1_ij.1, hS2_ij.1]
                · by_cases hxj : x = j
                  · subst hxj; rw [hS1_ij.2, hS2_ij.2]
                  · have hx := congrArg (fun T => kSubMem x T) heq
                    rw [h1 x, h2 x, if_neg hxi, if_neg hxj, if_neg hxi, if_neg hxj] at hx
                    exact hx
              have hnd_map : (sw.map φ).Nodup :=
                nodup_map_of_inj_on ((nodup_allKSubs n k).filter _) hφ_inj
              have hle_len : sw.length ≤ (sv.erase T₂).length := by
                rw [← List.length_map (f := φ)]
                exact nodup_length_le_of_subset hnd_map (fun y hy => by
                  rcases List.mem_map.mp hy with ⟨S, hS, rfl⟩
                  exact (hφ_prop S hS).1)
              have hT2_sv : T₂ ∈ sv := List.mem_filter.mpr ⟨mem_allKSubs T₂, by simp [hv2]⟩
              have her := List.length_erase_of_mem hT2_sv
              have hsv_pos : 0 < sv.length := List.length_pos_of_mem hT2_sv
              omega
            exact ih w hw_sub hw_ne (by dsimp only [suppCount] at hle ⊢; change sw.length ≤ m; change sv.length ≤ m + 1 at hle; omega)
          · -- Only T₁ is in supp(v), so (v T₁)⁻¹ • v = kSubDelta K T₁
            have hv_delta : (extPowMod K n k).smul (K.inv (v T₁)) v = kSubDelta K T₁ := by
              funext T
              dsimp only [extPowMod, kSubDelta]
              by_cases hTT1 : T = T₁
              · subst hTT1
                rw [(kSubEq_eq_true T T).mpr rfl, if_pos rfl, field_inv_mul_cancel K hv1]
              · have hf : kSubEq T T₁ = false := by
                  cases h : kSubEq T T₁
                  · rfl
                  · exact absurd ((kSubEq_eq_true T T₁).mp h) hTT1
                rw [if_neg (by rw [hf]; decide)]
                have hvT : v T = K.zero := Classical.byContradiction (fun h => hother ⟨T, hTT1, h⟩)
                rw [hvT, field_mul_zero]
            exact ⟨T₁, hv_delta ▸ hSub.2.2.1 (K.inv (v T₁)) v hv⟩
      rcases hex_nz with ⟨v₀, hv₀, hv₀_ne⟩
      rcases hdesc (suppCount v₀) v₀ hv₀ hv₀_ne (Nat.le_refl _) with ⟨T₀, hT₀⟩
      exact hspan (htrans_delta T₀ hT₀)

/-! ### Highest-weight `U_n`-fixed line and parabolic stabilizer for `extPowMod K n k` (`k < n`) -/

private theorem extPowMod_hw_properties (K : Char2Field) {n k : Nat} (hk : k < n) :
    let hk' : k ≤ n := Nat.le_of_lt hk
    let hw : KSub n k → K.carrier := fun S => if isInitSub S then K.one else K.zero
    (∀ U : GL2 n, IsUpperUnitriangular U → extPowAct K U hw = hw) ∧
    (∀ v : KSub n k → K.carrier, (∀ U : GL2 n, IsUpperUnitriangular U → extPowAct K U v = v) →
      ∀ S, v S = K.mul (v (initSub n k hk')) (hw S)) ∧
    (∀ (r : Nat) (hr : r + 1 < n) (P : GL2 n),
      P.mat = mat2Swap ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩ →
      (extPowAct K P hw = hw ↔ r + 1 ≠ k)) := by
  intro hk' hw
  have hhw_eq : hw = kSubDelta K (initSub n k hk') := by
    funext S; dsimp only [hw, kSubDelta]
    by_cases hS : S = initSub n k hk'
    · subst hS; rw [(isInitSub_iff hk' _).mpr rfl, (kSubEq_eq_true _ _).mpr rfl]
    · have h1 : isInitSub S = false := by
        cases h : isInitSub S
        · rfl
        · exact absurd ((isInitSub_iff hk' S).mp h) hS
      have h2 : kSubEq S (initSub n k hk') = false := by
        cases h : kSubEq S (initSub n k hk')
        · rfl
        · exact absurd ((kSubEq_eq_true S _).mp h) hS
      rw [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · -- U_n fixes hw
    intro U hU
    funext S
    dsimp only [extPowAct]
    rw [hhw_eq, fieldSum_single K (nodup_allKSubs n k) (mem_allKSubs (initSub n k hk'))]
    · dsimp only [kSubDelta]
      rw [(kSubEq_eq_true _ _).mpr rfl, if_pos rfl, field_mul_one]
      by_cases hS : S = initSub n k hk'
      · subst hS
        rw [(kSubEq_eq_true _ _).mpr rfl, if_pos rfl]
        -- detBool of k×k leading principal submatrix of upper unitriangular U is true
        have hdet1 : detBool (fun r c => U.mat ((initSub n k hk').fn r) ((initSub n k hk').fn c)) = true := by
          dsimp only [detBool]
          rw [boolSum_single (nodup_listPerms (List.nodup_finRange k))
              (mem_listPerms_iff.mpr (List.Perm.refl _))]
          · apply boolProd_true; intro r _
            rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
            exact hU.1 _
          · intro p hp hne
            -- If p ≠ finRange k, then some index r has p[r] < r (since sum of values is equal!)
            have hlen := listPerms_len hp
            have hex_lt : ∃ r : Fin k, (p[r.val]'(by omega)).val < r.val := by
              by_contra hall
              have hge : ∀ r : Fin k, r.val ≤ (p[r.val]'(by omega)).val := fun r =>
                Nat.le_of_not_lt (fun h => hall ⟨r, h⟩)
              -- Since p is a permutation of finRange k, p[r] ≥ r for all r implies p = finRange k
              have heq_all : ∀ d (r : Fin k), k - 1 - r.val ≤ d → (p[r.val]'(by omega)) = r := by
                intro d
                induction d with
                | zero => intro r hr; have := (p[r.val]'(by omega)).isLt; have := hge r; exact Fin.ext (by omega)
                | succ d ih =>
                  intro r hr
                  by_cases hlt : (p[r.val]'(by omega)).val = r.val
                  · exact Fin.ext hlt
                  · exfalso
                    have hgt : r.val < (p[r.val]'(by omega)).val := Nat.lt_of_le_of_ne (hge r) (Ne.symm hlt)
                    let c : Fin k := p[r.val]'(by omega)
                    have hc_eq : p[c.val]'(by omega) = c := ih c (by omega)
                    have hidx := nodup_getElem_inj (listPerms_nodup_elem hp) _ _ hc_eq
                    have : c.val = r.val := by simpa using hidx
                    omega
              apply hne
              apply List.ext_getElem (by rw [hlen, List.length_finRange])
              intro i hi1 hi2
              rw [List.getElem_finRange]
              exact heq_all k ⟨i, by omega⟩ (by omega)
            rcases hex_lt with ⟨r₀, hr₀⟩
            apply boolProd_eq_false_of_mem (List.mem_finRange r₀)
            rw [List.getElem?_eq_getElem (by omega)]
            exact hU.2 _ _ hr₀
        rw [hdet1]; rfl
      · have hf : kSubEq S (initSub n k hk') = false := by
          cases h : kSubEq S (initSub n k hk')
          · rfl
          · exact absurd ((kSubEq_eq_true S _).mp h) hS
        rw [if_neg (by rw [hf]; decide)]
        -- Since S ≠ initSub n k, there is some r with (S.fn r).val ≥ k (specifically the last index k-1)
        have hkpos : 0 < k := by
          cases k with
          | zero => exfalso; apply hS; apply kSub_ext; funext a; exact Fin.elim0 a
          | succ _ => exact Nat.zero_lt_succ _
        have hlast : k ≤ (S.fn ⟨k - 1, by omega⟩).val := by
          by_contra hlt
          have hle_all : ∀ a : Fin k, a.val ≤ (S.fn a).val := by
            have hgen : ∀ (m : Nat) (hm : m < k), m ≤ (S.fn ⟨m, hm⟩).val := by
              intro m; induction m with
              | zero => intro _; exact Nat.zero_le _
              | succ m ih => intro hm; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm)) (S.strict ⟨m, Nat.lt_of_succ_lt hm⟩ ⟨m + 1, hm⟩ (Nat.lt_succ_self _)))
            intro a; exact hgen a.val a.isLt
          have hge_all : ∀ d (a : Fin k), k - 1 - a.val ≤ d → (S.fn a).val ≤ a.val := by
            intro d
            induction d with
            | zero =>
              intro a ha
              have := a.isLt; have ha_eq : a = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha_eq]; dsimp; omega
            | succ d ih =>
              intro a ha
              by_cases hl : a.val + 1 < k
              · have h1 := S.strict a ⟨a.val + 1, hl⟩ (Nat.lt_succ_self _)
                have h2 := ih ⟨a.val + 1, hl⟩ (by dsimp; omega)
                dsimp at h2; omega
              · have := a.isLt; have ha_eq : a = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [ha_eq]; dsimp; omega
          apply hS; apply kSub_ext; funext a
          exact Fin.ext (Nat.le_antisymm (hge_all k a (by omega)) (hle_all a))
        have hdet0 : detBool (fun r c => U.mat (S.fn r) ((initSub n k hk').fn c)) = false := by
          apply detBool_eq_false_of_zero_row _ ⟨k - 1, by omega⟩
          intro c
          exact hU.2 _ _ (Nat.lt_of_lt_of_le c.isLt hlast)
        rw [hdet0]; rfl
    · intro T _ hne
      dsimp only [kSubDelta]
      have hf : kSubEq T (initSub n k hk') = false := by
        cases h : kSubEq T (initSub n k hk')
        · rfl
        · exact absurd ((kSubEq_eq_true T _).mp h) hne
      rw [if_neg (by rw [hf]; decide), field_mul_zero]
  · -- Any U_n-fixed vector is a scalar multiple of hw
    intro v hv S
    by_cases hS : S = initSub n k hk'
    · subst hS; dsimp only [hw]
      rw [(isInitSub_iff hk' _).mpr rfl, if_pos rfl, field_mul_one]
    · have hf : isInitSub S = false := by
        cases h : isInitSub S
        · rfl
        · exact absurd ((isInitSub_iff hk' S).mp h) hS
      dsimp only [hw]; rw [if_neg (by rw [hf]; decide), field_mul_zero]
      -- Find i < j with i ∉ S and j ∈ S
      have hkpos : 0 < k := by
        cases k with
        | zero => exfalso; apply hS; apply kSub_ext; funext a; exact Fin.elim0 a
        | succ _ => exact Nat.zero_lt_succ _
      have hlast : k ≤ (S.fn ⟨k - 1, by omega⟩).val := by
        by_contra hlt
        have hle_all : ∀ a : Fin k, a.val ≤ (S.fn a).val := by
          have hgen : ∀ (m : Nat) (hm : m < k), m ≤ (S.fn ⟨m, hm⟩).val := by
            intro m; induction m with
            | zero => intro _; exact Nat.zero_le _
            | succ m ih => intro hm; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm)) (S.strict ⟨m, Nat.lt_of_succ_lt hm⟩ ⟨m + 1, hm⟩ (Nat.lt_succ_self _)))
          intro a; exact hgen a.val a.isLt
        have hge_all : ∀ d (a : Fin k), k - 1 - a.val ≤ d → (S.fn a).val ≤ a.val := by
          intro d
          induction d with
          | zero =>
            intro a ha
            have := a.isLt; have ha_eq : a = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [ha_eq]; dsimp; omega
          | succ d ih =>
            intro a ha
            by_cases hl : a.val + 1 < k
            · have h1 := S.strict a ⟨a.val + 1, hl⟩ (Nat.lt_succ_self _)
              have h2 := ih ⟨a.val + 1, hl⟩ (by dsimp; omega)
              dsimp at h2; omega
            · have := a.isLt; have ha_eq : a = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha_eq]; dsimp; omega
        apply hS; apply kSub_ext; funext a
        exact Fin.ext (Nat.le_antisymm (hge_all k a (by omega)) (hle_all a))
      let j : Fin n := S.fn ⟨k - 1, by omega⟩
      have hjS : kSubMem j S = true := (kSubMem_iff j S).mpr ⟨⟨k - 1, by omega⟩, rfl⟩
      have hi_ex : ∃ i : Fin n, i.val < k ∧ kSubMem i S = false := by
        by_contra hall
        have hall_mem : ∀ a : Fin k, kSubMem ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk'⟩ S = true := fun a => by
          cases h : kSubMem ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk'⟩ S
          · exfalso; exact hall ⟨⟨a.val, Nat.lt_of_lt_of_le a.isLt hk'⟩, a.isLt, h⟩
          · rfl
        -- Then initSub ⊆ S, so initSub = S
        have hsub : ∀ x, kSubMem x (initSub n k hk') = true → kSubMem x S = true := fun x hx => by
          rcases (kSubMem_iff x _).mp hx with ⟨a, rfl⟩
          exact hall_mem a
        have hsl : ((List.finRange n).filter (fun z => kSubMem z (initSub n k hk'))).Sublist
            ((List.finRange n).filter (fun z => kSubMem z S)) := by
          have hgen : ∀ l : List (Fin n),
              (l.filter (fun z => kSubMem z (initSub n k hk'))).Sublist (l.filter (fun z => kSubMem z S)) := by
            intro l; induction l with
            | nil => exact List.Sublist.slnil
            | cons a t ih =>
              dsimp only [List.filter]
              cases h1 : kSubMem a (initSub n k hk')
              · cases kSubMem a S
                · exact ih
                · exact List.Sublist.cons a ih
              · rw [hsub a h1]; exact List.Sublist.cons_cons a ih
          exact hgen (List.finRange n)
        have heql := hsl.eq_of_length (by rw [filter_length_kSubMem, filter_length_kSubMem])
        have hjm : j ∈ (List.finRange n).filter (fun z => kSubMem z S) :=
          List.mem_filter.mpr ⟨List.mem_finRange j, hjS⟩
        rw [← heql, List.mem_filter] at hjm
        rcases (kSubMem_iff j _).mp hjm.2 with ⟨a, ha⟩
        have h1 : a.val = j.val := congrArg Fin.val ha
        have := a.isLt; omega
      rcases hi_ex with ⟨i, hik, hiS⟩
      have hij_lt : i.val < j.val := Nat.lt_of_lt_of_le hik hlast
      have hij : i ≠ j := fun h => by rw [h] at hij_lt; exact Nat.lt_irrefl _ hij_lt
      have hU : IsUpperUnitriangular (gl2Transv hij) := by
        refine ⟨fun a => ?_, fun a b hba => ?_⟩
        · dsimp only [gl2Transv, mat2Transv]
          rw [decide_eq_true rfl, decide_eq_false (fun h => hij (h.1.symm.trans h.2))]; rfl
        · dsimp only [gl2Transv, mat2Transv]
          have hab : a ≠ b := fun h => by rw [h] at hba; exact Nat.lt_irrefl _ hba
          rw [decide_eq_false hab, decide_eq_false (fun h => by rw [h.1, h.2] at hba; omega)]; rfl
      rcases exists_replaceKSub hij.symm S hjS hiS with ⟨S', hS'⟩
      have hS'_i : kSubMem i S' = true := by rw [hS']; simp [hij]
      have hS'_j : kSubMem j S' = false := by rw [hS']; simp
      have hS'_S : ∀ x, kSubMem x S = (if x = i then false else if x = j then true else kSubMem x S') := by
        intro x; rw [hS']
        by_cases hxi : x = i
        · subst hxi; simp [hiS]
        · by_cases hxj : x = j
          · subst hxj; simp [hxi, hjS]
          · simp [hxi, hxj]
      have h1 := extPowAct_transv_add_val K hij v S' S hS'_i hS'_j hS'_S
      rw [hv (gl2Transv hij) hU, K.add_self] at h1
      exact h1.symm
  · -- Simple reflection s_r = P_{r, r+1} fixes hw iff r + 1 ≠ k
    intro r hr P hP
    let i : Fin n := ⟨r, Nat.lt_of_succ_lt hr⟩
    let j : Fin n := ⟨r + 1, hr⟩
    have hP_eq : P = gl2Swap i j := gl2_ext hP
    subst hP_eq
    rcases exists_swapKSub i j (initSub n k hk') with ⟨T, hT⟩
    have hact : extPowAct K (gl2Swap i j) hw = kSubDelta K T := by
      funext S
      rcases exists_swapKSub i j S with ⟨S', hS'⟩
      rw [hhw_eq, extPowAct_swap K i j (kSubDelta K (initSub n k hk')) S S' hS']
      dsimp only [kSubDelta]
      have heq : kSubEq S' (initSub n k hk') = kSubEq S T := by
        cases h1 : kSubEq S' (initSub n k hk')
        · cases h2 : kSubEq S T
          · rfl
          · exfalso
            have hST := (kSubEq_eq_true S T).mp h2
            have hS'I : S' = initSub n k hk' := kSub_eq_of_same_mem (fun x => by
              rw [hS' x, hST, hT, swapFin_invol])
            rw [(kSubEq_eq_true S' _).mpr hS'I] at h1; cases h1
        · have hS'I := (kSubEq_eq_true S' _).mp h1
          have hST : S = T := kSub_eq_of_same_mem (fun x => by
            rw [hT x, ← hS'I, hS', swapFin_invol])
          exact ((kSubEq_eq_true S T).mpr hST).symm
      rw [heq]
    rw [hact, hhw_eq]
    have hinit_mem : ∀ x : Fin n, kSubMem x (initSub n k hk') = decide (x.val < k) := by
      intro x
      cases h : decide (x.val < k)
      · cases hm : kSubMem x (initSub n k hk')
        · rfl
        · rcases (kSubMem_iff x _).mp hm with ⟨a, ha⟩
          have h1 : a.val = x.val := congrArg Fin.val ha
          have h2 : ¬ x.val < k := of_decide_eq_false h
          omega
      · exact (kSubMem_iff x _).mpr ⟨⟨x.val, of_decide_eq_true h⟩, rfl⟩
    constructor
    · intro heq hreq
      have hT_init : T = initSub n k hk' := by
        by_contra hne
        have h1 := congrFun heq (initSub n k hk')
        dsimp only [kSubDelta] at h1
        have hf : kSubEq (initSub n k hk') T = false := by
          cases h : kSubEq (initSub n k hk') T
          · rfl
          · exact absurd ((kSubEq_eq_true _ T).mp h).symm hne
        rw [(kSubEq_eq_true _ _).mpr rfl, if_pos rfl, if_neg (by rw [hf]; decide)] at h1
        exact K.zero_ne_one h1
      have h1 := hT i
      rw [hT_init, hinit_mem, hinit_mem] at h1
      have hsw : swapFin i j i = j := by simp [swapFin]
      rw [hsw] at h1
      have hi_lt : i.val < k := by dsimp [i]; omega
      have hj_ge : ¬ j.val < k := by dsimp [j]; omega
      rw [decide_eq_true hi_lt, decide_eq_false hj_ge] at h1
      cases h1
    · intro hne
      have hT_init : T = initSub n k hk' := by
        apply kSub_eq_of_same_mem; intro x
        rw [hT x, hinit_mem, hinit_mem]
        by_cases hxi : x = i
        · subst hxi
          have hsw : swapFin i j i = j := by simp [swapFin]
          rw [hsw]; dsimp [i, j]; exact decide_eq_decide.mpr (by omega)
        · by_cases hxj : x = j
          · subst hxj
            have hsw : swapFin i j j = i := by simp [swapFin, hxi]
            rw [hsw]; dsimp [i, j]; exact decide_eq_decide.mpr (by omega)
          · have hsw : swapFin i j x = x := by simp [swapFin, hxi, hxj]
            rw [hsw]
      rw [hT_init]

private theorem extPowMod_noniso (K : Char2Field) {n k₁ k₂ : Nat} (h₁ : k₁ < n) (h₂ : k₂ < n)
    (hiso : Nonempty (ModIso (extPowMod K n k₁) (extPowMod K n k₂))) : k₁ = k₂ := by
  rcases hiso with ⟨φ⟩
  have hp1 := extPowMod_hw_properties K h₁
  have hp2 := extPowMod_hw_properties K h₂
  let hw₁ : KSub n k₁ → K.carrier := fun S => if isInitSub S then K.one else K.zero
  let hw₂ : KSub n k₂ → K.carrier := fun S => if isInitSub S then K.one else K.zero
  have hfix : ∀ U : GL2 n, IsUpperUnitriangular U → extPowAct K U (φ.toFun hw₁) = φ.toFun hw₁ := by
    intro U hU
    calc extPowAct K U (φ.toFun hw₁) = φ.toFun (extPowAct K U hw₁) := (φ.map_act U hw₁).symm
      _ = φ.toFun hw₁ := by rw [hp1.1 U hU]
  have hmul : ∀ S, φ.toFun hw₁ S = K.mul (φ.toFun hw₁ (initSub n k₂ (Nat.le_of_lt h₂))) (hw₂ S) :=
    hp2.2.1 (φ.toFun hw₁) hfix
  let c := φ.toFun hw₁ (initSub n k₂ (Nat.le_of_lt h₂))
  have hc_nz : c ≠ K.zero := by
    intro hc0
    have hphi0 : φ.toFun hw₁ = (extPowMod K n k₂).zero := by
      funext S; rw [hmul S]; change K.mul c (hw₂ S) = K.zero; rw [hc0, field_zero_mul]
    have hzero_map : φ.toFun (extPowMod K n k₁).zero = (extPowMod K n k₂).zero := by
      have h := φ.map_add (extPowMod K n k₁).zero (extPowMod K n k₁).zero
      rw [(extPowMod K n k₁).add_self, (extPowMod K n k₂).add_self] at h
      exact h
    have hhw1_0 : hw₁ = (extPowMod K n k₁).zero := by
      calc hw₁ = φ.invFun (φ.toFun hw₁) := (φ.left_inv hw₁).symm
        _ = φ.invFun (φ.toFun (extPowMod K n k₁).zero) := by rw [hphi0, hzero_map]
        _ = (extPowMod K n k₁).zero := φ.left_inv _
    have h1 := congrFun hhw1_0 (initSub n k₁ (Nat.le_of_lt h₁))
    dsimp only [hw₁, extPowMod] at h1
    rw [(isInitSub_iff (Nat.le_of_lt h₁) _).mpr rfl, if_pos rfl] at h1
    exact K.zero_ne_one h1.symm
  have hiff : ∀ (r : Nat) (hr : r + 1 < n), r + 1 ≠ k₁ ↔ r + 1 ≠ k₂ := by
    intro r hr
    let P := gl2Swap ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩
    rw [← hp1.2.2 r hr P rfl, ← hp2.2.2 r hr P rfl]
    constructor
    · intro h
      have h1 : extPowAct K P (φ.toFun hw₁) = φ.toFun hw₁ := by
        change (extPowMod K n k₂).act P (φ.toFun hw₁) = φ.toFun hw₁
        rw [← φ.map_act P hw₁]; exact congrArg φ.toFun h
      have h2 : φ.toFun hw₁ = (extPowMod K n k₂).smul c hw₂ := funext hmul
      rw [h2] at h1
      have h3 : (extPowMod K n k₂).smul c (extPowAct K P hw₂) = (extPowMod K n k₂).smul c hw₂ := by
        change (extPowMod K n k₂).smul c ((extPowMod K n k₂).act P hw₂) = (extPowMod K n k₂).smul c hw₂
        rw [← (extPowMod K n k₂).act_smul P c hw₂]; exact h1
      funext S
      have h4 := congrArg (K.mul (K.inv c)) (congrFun h3 S)
      dsimp only [extPowMod] at h4
      rw [← K.mul_assoc, ← K.mul_assoc, field_inv_mul_cancel K hc_nz, K.one_mul, K.one_mul] at h4
      exact h4
    · intro h
      have h2 : φ.toFun hw₁ = (extPowMod K n k₂).smul c hw₂ := funext hmul
      have h1 : φ.toFun (extPowAct K P hw₁) = φ.toFun hw₁ := by
        change φ.toFun ((extPowMod K n k₁).act P hw₁) = φ.toFun hw₁
        rw [φ.map_act P hw₁, h2, (extPowMod K n k₂).act_smul P c hw₂]
        exact congrArg ((extPowMod K n k₂).smul c) h
      calc extPowAct K P hw₁ = φ.invFun (φ.toFun (extPowAct K P hw₁)) := (φ.left_inv _).symm
        _ = φ.invFun (φ.toFun hw₁) := by rw [h1]
        _ = hw₁ := φ.left_inv _
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < k₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    have hr : (k₂ - 1) + 1 < n := by omega
    have h1 := (hiff (k₂ - 1) hr).mp (by omega)
    omega
  · have hpos : 0 < k₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
    have hr : (k₁ - 1) + 1 < n := by omega
    have h1 := (hiff (k₁ - 1) hr).mpr (by omega)
    omega

/-! ## Section 5: Complete Classification for `GL_2(F_2)` & Steinberg `St_3 = sl_3(K)` (Part 3) -/


private theorem fin2_forall (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) : ∀ i : Fin 2, P i := by
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1

private theorem fin3_forall (P : Fin 3 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) : ∀ i : Fin 3, P i := by
  rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private theorem finRange_two :
    List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl

private theorem listPerms_two :
    listPerms (List.finRange 2) =
      [[⟨0, by decide⟩, ⟨1, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩]] := by decide

private theorem finRange_three :
    List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl

private theorem gl2_2_decomp (A : GL2 2) :
    let u : GL2 2 := gl2Transv (show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ by decide)
    let s : GL2 2 := gl2Swap ⟨0, by decide⟩ ⟨1, by decide⟩
    A = gl2One 2 ∨ A = u ∨ A = s ∨ A = gl2Mul u s ∨ A = gl2Mul s u ∨ A = gl2Mul u (gl2Mul s u) := by
  intro u s
  have hdet := detBool_gl2 A
  -- Case split on the 4 Boolean entries of A.mat
  have hm : ∀ (X : GL2 2),
      A.mat ⟨0, by decide⟩ ⟨0, by decide⟩ = X.mat ⟨0, by decide⟩ ⟨0, by decide⟩ →
      A.mat ⟨0, by decide⟩ ⟨1, by decide⟩ = X.mat ⟨0, by decide⟩ ⟨1, by decide⟩ →
      A.mat ⟨1, by decide⟩ ⟨0, by decide⟩ = X.mat ⟨1, by decide⟩ ⟨0, by decide⟩ →
      A.mat ⟨1, by decide⟩ ⟨1, by decide⟩ = X.mat ⟨1, by decide⟩ ⟨1, by decide⟩ →
      A = X := by
    intro X h00 h01 h10 h11
    apply gl2_ext; funext i j
    exact fin2_forall (fun i => ∀ j, A.mat i j = X.mat i j)
      (fin2_forall _ h00 h01) (fin2_forall _ h10 h11) i j
  have hdet_eq : detBool A.mat =
      xor (A.mat ⟨0, by decide⟩ ⟨0, by decide⟩ && A.mat ⟨1, by decide⟩ ⟨1, by decide⟩)
          (A.mat ⟨0, by decide⟩ ⟨1, by decide⟩ && A.mat ⟨1, by decide⟩ ⟨0, by decide⟩) := by
    dsimp only [detBool]
    rw [listPerms_two, finRange_two]
    simp only [boolSum, boolProd, List.getElem?_cons_zero, List.getElem?_cons_succ]
    cases A.mat ⟨0, by decide⟩ ⟨0, by decide⟩ <;>
    cases A.mat ⟨0, by decide⟩ ⟨1, by decide⟩ <;>
    cases A.mat ⟨1, by decide⟩ ⟨0, by decide⟩ <;>
    cases A.mat ⟨1, by decide⟩ ⟨1, by decide⟩ <;> rfl
  rw [hdet_eq] at hdet
  cases h00 : A.mat ⟨0, by decide⟩ ⟨0, by decide⟩ <;>
  cases h01 : A.mat ⟨0, by decide⟩ ⟨1, by decide⟩ <;>
  cases h10 : A.mat ⟨1, by decide⟩ ⟨0, by decide⟩ <;>
  cases h11 : A.mat ⟨1, by decide⟩ ⟨1, by decide⟩ <;>
  simp only [h00, h01, h10, h11] at hdet
  · cases hdet
  · cases hdet
  · cases hdet
  · cases hdet
  · cases hdet
  · cases hdet
  · right; right; left; exact hm s h00 h01 h10 h11
  · right; right; right; right; left; exact hm (gl2Mul s u) h00 h01 h10 h11
  · cases hdet
  · left; exact hm (gl2One 2) h00 h01 h10 h11
  · cases hdet
  · right; right; right; right; right; exact hm (gl2Mul u (gl2Mul s u)) h00 h01 h10 h11
  · cases hdet
  · right; left; exact hm u h00 h01 h10 h11
  · right; right; right; left; exact hm (gl2Mul u s) h00 h01 h10 h11
  · cases hdet

private theorem gl2_2_simple_classification (K : Char2Field) (V : Type) (M : GL2Mod K 2 V)
    (hSimple : IsSimpleMod M) :
    Nonempty (ModIso M (extPowMod K 2 0)) ∨ Nonempty (ModIso M (extPowMod K 2 1)) := by
  let u : GL2 2 := gl2Transv (show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ by decide)
  let s : GL2 2 := gl2Swap ⟨0, by decide⟩ ⟨1, by decide⟩
  have hu2 : gl2Mul u u = gl2One 2 := gl2_ext (mat2Transv_sq (show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ by decide))
  have hs2 : gl2Mul s s = gl2One 2 := gl2_ext (mat2Swap_sq _ _)
  have hbraid : gl2Mul s (gl2Mul u s) = gl2Mul u (gl2Mul s u) := by
    apply gl2_ext; funext i j
    exact fin2_forall (fun i => ∀ j, (gl2Mul s (gl2Mul u s)).mat i j = (gl2Mul u (gl2Mul s u)).mat i j)
      (fin2_forall _ rfl rfl) (fin2_forall _ rfl rfl) i j
  have hzero_smul : ∀ x : V, M.smul K.zero x = M.zero := fun x => by
    have h1 : M.add (M.smul K.zero x) (M.smul K.zero x) = M.smul K.zero x := by
      rw [← M.add_smul, K.zero_add]
    rw [M.add_self] at h1; exact h1.symm
  have hsmul_zero : ∀ c : K.carrier, M.smul c M.zero = M.zero := fun c => by
    have h1 : M.add (M.smul c M.zero) (M.smul c M.zero) = M.smul c M.zero := by
      rw [← M.smul_add, M.zero_add]
    rw [M.add_self] at h1; exact h1.symm
  have hadd_zero : ∀ x : V, M.add x M.zero = x := fun x => by rw [M.add_comm, M.zero_add]
  have hact_zero : ∀ g : GL2 2, M.act g M.zero = M.zero := fun g => by
    have h1 : M.add (M.act g M.zero) (M.act g M.zero) = M.act g M.zero := by
      rw [← M.act_add, M.zero_add]
    rw [M.add_self] at h1; exact h1.symm
  have hadd_eq_zero : ∀ x y : V, M.add x y = M.zero ↔ x = y := fun x y => by
    constructor
    · intro h
      have h1 := congrArg (M.add x) h
      rw [← M.add_assoc, M.add_self, M.zero_add, hadd_zero] at h1
      exact h1.symm
    · intro h; subst h; exact M.add_self x
  -- Helper: closure under u and s implies closure under all GL2 2
  have hgen_act : ∀ (P : V → Prop), (∀ x, P x → P (M.act u x)) → (∀ x, P x → P (M.act s x)) →
      ∀ g x, P x → P (M.act g x) := by
    intro P hPu hPs g x hx
    rcases gl2_2_decomp g with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [M.act_one]; exact hx
    · exact hPu x hx
    · exact hPs x hx
    · rw [M.act_mul]; exact hPu _ (hPs x hx)
    · rw [M.act_mul]; exact hPs _ (hPu x hx)
    · rw [M.act_mul, M.act_mul]; exact hPu _ (hPs _ (hPu x hx))
  -- Step 1: find nonzero u-fixed vector v
  rcases hSimple.1 with ⟨x₀, hx₀⟩
  have hex_v : ∃ v : V, v ≠ M.zero ∧ M.act u v = v := by
    by_cases hfix : M.act u x₀ = x₀
    · exact ⟨x₀, hx₀, hfix⟩
    · refine ⟨M.add x₀ (M.act u x₀), fun h => hfix ((hadd_eq_zero _ _).mp h).symm, ?_⟩
      rw [M.act_add, ← M.act_mul, hu2, M.act_one, M.add_comm]
  rcases hex_v with ⟨v, hv_ne, hv_u⟩
  -- Step 2: consider w = v + s·v + u·(s·v)
  let w : V := M.add (M.add v (M.act s v)) (M.act u (M.act s v))
  have hw_u : M.act u w = w := by
    dsimp only [w]
    rw [M.act_add, M.act_add, hv_u]
    have huus : M.act u (M.act u (M.act s v)) = M.act s v := by rw [← M.act_mul, hu2, M.act_one]
    rw [huus, M.add_assoc, M.add_comm (M.act u (M.act s v)), ← M.add_assoc]
  have hw_s : M.act s w = w := by
    dsimp only [w]
    rw [M.act_add, M.act_add, ← M.act_mul, hs2, M.act_one]
    have h1 : M.act s (M.act u (M.act s v)) = M.act u (M.act s v) := by
      rw [← M.act_mul, ← M.act_mul, gl2Mul_assoc, hbraid, M.act_mul, M.act_mul, hv_u]
    rw [h1, M.add_comm (M.act s v) v]
  have hw_all : ∀ g : GL2 2, M.act g w = w := by
    intro g
    rcases gl2_2_decomp g with rfl | rfl | rfl | rfl | rfl | rfl
    · exact M.act_one w
    · exact hw_u
    · exact hw_s
    · rw [M.act_mul, hw_s, hw_u]
    · rw [M.act_mul, hw_u, hw_s]
    · rw [M.act_mul, M.act_mul, hw_u, hw_s, hw_u]
  by_cases hw0 : w = M.zero
  · -- Case 2: w = 0 => u·(s·v) = v + s·v, so M ≅ L(1) = extPowMod K 2 1
    right
    have husv : M.act u (M.act s v) = M.add v (M.act s v) :=
      ((hadd_eq_zero _ _).mp hw0).symm
    -- v and s·v are linearly independent
    have hindep : ∀ a b : K.carrier, M.add (M.smul a v) (M.smul b (M.act s v)) = M.zero →
        a = K.zero ∧ b = K.zero := by
      intro a b hab
      have hact_u : M.add (M.smul a v) (M.smul b (M.add v (M.act s v))) = M.zero := by
        have h1 := congrArg (M.act u) hab
        rw [M.act_add, M.act_smul, M.act_smul, hv_u, husv, hact_zero] at h1
        exact h1
      have hdiff : M.smul b v = M.zero := by
        have h1 := congrArg (M.add (M.add (M.smul a v) (M.smul b (M.act s v)))) hact_u
        have h2 : M.add (M.add (M.smul a v) (M.smul b (M.act s v)))
                        (M.add (M.smul a v) (M.add (M.smul b v) (M.smul b (M.act s v)))) = M.smul b v := by
          rw [M.add_comm (M.smul b v) (M.smul b (M.act s v))]
          rw [← M.add_assoc (M.smul a v) (M.smul b (M.act s v)) (M.smul b v)]
          rw [← M.add_assoc, M.add_self, M.zero_add]
        rw [M.smul_add, h2, hab, M.zero_add] at h1
        exact h1
      have hb0 : b = K.zero := by
        by_contra hb
        have h1 := congrArg (M.smul (K.inv b)) hdiff
        rw [← M.mul_smul, field_inv_mul_cancel K hb, M.one_smul, hsmul_zero] at h1
        exact hv_ne h1
      subst hb0
      rw [hzero_smul, hadd_zero] at hab
      have ha0 : a = K.zero := by
        by_contra ha
        have h1 := congrArg (M.smul (K.inv a)) hab
        rw [← M.mul_smul, field_inv_mul_cancel K ha, M.one_smul, hsmul_zero] at h1
        exact hv_ne h1
      exact ⟨ha0, rfl⟩
    -- Span {a•v + b•(s•v)} is a nonzero submodule, hence equals all of V
    let Span2 : V → Prop := fun x => ∃ a b : K.carrier, x = M.add (M.smul a v) (M.smul b (M.act s v))
    have hSpan2_sub : IsSubmodule M Span2 := by
      refine ⟨⟨K.zero, K.zero, by rw [hzero_smul, hzero_smul, M.zero_add]⟩, ?_, ?_, ?_⟩
      · rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨K.add a₁ a₂, K.add b₁ b₂, ?_⟩
        rw [M.add_smul, M.add_smul, M.add_assoc, M.add_assoc]
        congr 1
        rw [← M.add_assoc (M.smul b₁ _), M.add_comm (M.smul b₁ _), M.add_assoc]
      · rintro c x ⟨a, b, rfl⟩
        exact ⟨K.mul c a, K.mul c b, by rw [M.smul_add, M.mul_smul, M.mul_smul]⟩
      · apply hgen_act Span2
        · rintro x ⟨a, b, rfl⟩
          refine ⟨K.add a b, b, ?_⟩
          rw [M.act_add, M.act_smul, M.act_smul, hv_u, husv, M.smul_add, M.add_smul, M.add_assoc]
        · rintro x ⟨a, b, rfl⟩
          refine ⟨b, a, ?_⟩
          rw [M.act_add, M.act_smul, M.act_smul, ← M.act_mul, hs2, M.act_one, M.add_comm]
    have hSpan2_all : ∀ x : V, Span2 x := by
      rcases hSimple.2 Span2 hSpan2_sub with hz | hall
      · exfalso
        have hv_in : Span2 v := ⟨K.one, K.zero, by rw [M.one_smul, hzero_smul, hadd_zero]⟩
        exact hv_ne (hz v hv_in)
      · exact hall
    -- Build ModIso M (extPowMod K 2 1)
    let S0 : KSub 2 1 := ⟨fun _ => ⟨0, by decide⟩, fun a b h => by omega⟩
    let S1 : KSub 2 1 := ⟨fun _ => ⟨1, by decide⟩, fun a b h => by omega⟩
    have hKSub21 : ∀ S : KSub 2 1, S = S0 ∨ S = S1 := fun S => by
      have h0 := (S.fn ⟨0, by decide⟩).isLt
      cases hv0 : (S.fn ⟨0, by decide⟩).val with
      | zero => left; apply kSub_ext; funext a; have : a = ⟨0, by decide⟩ := Fin.ext (by omega); subst this; exact Fin.ext hv0
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0
        right; apply kSub_ext; funext a; have : a = ⟨0, by decide⟩ := Fin.ext (by omega); subst this; exact Fin.ext hv0
    let invF : (KSub 2 1 → K.carrier) → V := fun f => M.add (M.smul (f S0) v) (M.smul (f S1) (M.act s v))
    let toF : V → (KSub 2 1 → K.carrier) := fun x =>
      let ab := Classical.choose (hSpan2_all x)
      let b := Classical.choose (Classical.choose_spec (hSpan2_all x))
      fun S => if (S.fn ⟨0, by decide⟩).val = 0 then ab else b
    have htoF_spec : ∀ x : V, invF (toF x) = x := fun x => by
      dsimp only [invF, toF, S0, S1]
      rw [if_pos rfl, if_neg (by decide)]
      exact (Classical.choose_spec (Classical.choose_spec (hSpan2_all x))).symm
    have hinvF_inj : ∀ f₁ f₂, invF f₁ = invF f₂ → f₁ = f₂ := by
      intro f₁ f₂ h
      have h0 : M.add (M.smul (K.add (f₁ S0) (f₂ S0)) v) (M.smul (K.add (f₁ S1) (f₂ S1)) (M.act s v)) = M.zero := by
        rw [M.add_smul, M.add_smul]
        have h1 : M.add (invF f₁) (invF f₂) = M.zero := (hadd_eq_zero _ _).mpr h
        dsimp only [invF] at h1
        rw [M.add_assoc, ← M.add_assoc (M.smul (f₁ S1) _), M.add_comm (M.smul (f₁ S1) _), M.add_assoc, ← M.add_assoc] at h1
        exact h1
      rcases hindep _ _ h0 with ⟨hS0, hS1⟩
      have heq0 := (field_add_eq_zero_iff K _ _).mp hS0
      have heq1 := (field_add_eq_zero_iff K _ _).mp hS1
      funext S
      rcases hKSub21 S with rfl | rfl
      · exact heq0
      · exact heq1
    have hinvF_add : ∀ f₁ f₂, invF ((extPowMod K 2 1).add f₁ f₂) = M.add (invF f₁) (invF f₂) := by
      intro f₁ f₂; dsimp only [invF, extPowMod]
      rw [M.add_smul, M.add_smul, M.add_assoc, M.add_assoc]
      congr 1; rw [← M.add_assoc, M.add_comm (M.smul (f₂ S0) _) (M.smul (f₁ S1) _), M.add_assoc]
    have hinvF_smul : ∀ c f, invF ((extPowMod K 2 1).smul c f) = M.smul c (invF f) := by
      intro c f; dsimp only [invF, extPowMod]
      rw [M.smul_add, M.mul_smul, M.mul_smul]
    -- Check invF equivariance on u and s, hence all GL2 2
    have hinvF_u : ∀ f, invF (extPowAct K u f) = M.act u (invF f) := by
      intro f
      have h0 : extPowAct K u f S0 = K.add (f S0) (f S1) := by
        have h1 := extPowAct_transv_add_val K (show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ by decide)
          f S0 S1 (by decide) (by decide) (fin2_forall _ (by decide) (by decide))
        have h2 := congrArg (K.add (f S0)) h1
        rw [K.add_comm (f S0), K.add_assoc, K.add_self, field_add_zero] at h2
        change extPowAct K (gl2Transv _) f S0 = _
        exact h2
      have h1 : extPowAct K u f S1 = f S1 := by
        have h2 := extPowAct_transv_add K (show (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ by decide) f S1
        have hf : ¬ kSubMem ⟨0, by decide⟩ S1 = true := by decide
        rw [if_neg hf] at h2
        exact (field_add_eq_zero_iff K _ _).mp h2
      dsimp only [invF]
      rw [h0, h1, M.act_add, M.act_smul, M.act_smul, hv_u, husv, M.smul_add, M.add_smul, M.add_assoc]
    have hinvF_s : ∀ f, invF (extPowAct K s f) = M.act s (invF f) := by
      intro f
      have h0 : extPowAct K s f S0 = f S1 :=
        extPowAct_swap K ⟨0, by decide⟩ ⟨1, by decide⟩ f S0 S1 (fin2_forall _ (by decide) (by decide))
      have h1 : extPowAct K s f S1 = f S0 :=
        extPowAct_swap K ⟨0, by decide⟩ ⟨1, by decide⟩ f S1 S0 (fin2_forall _ (by decide) (by decide))
      dsimp only [invF]
      rw [h0, h1, M.act_add, M.act_smul, M.act_smul, ← M.act_mul, hs2, M.act_one, M.add_comm]
    have hinvF_act : ∀ g f, invF (extPowAct K g f) = M.act g (invF f) := by
      intro g f
      rcases gl2_2_decomp g with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [extPowAct_one, M.act_one]
      · exact hinvF_u f
      · exact hinvF_s f
      · rw [extPowAct_mul, hinvF_u, hinvF_s, M.act_mul]
      · rw [extPowAct_mul, hinvF_s, hinvF_u, M.act_mul]
      · rw [extPowAct_mul, extPowAct_mul, hinvF_u, hinvF_s, hinvF_u, M.act_mul, M.act_mul]
    exact ⟨{
      toFun := toF
      invFun := invF
      left_inv := htoF_spec
      right_inv := fun f => hinvF_inj _ _ (htoF_spec (invF f))
      map_add := fun x y => hinvF_inj _ _ (by rw [htoF_spec, hinvF_add, htoF_spec, htoF_spec])
      map_smul := fun c x => hinvF_inj _ _ (by rw [htoF_spec, hinvF_smul, htoF_spec])
      map_act := fun g x => hinvF_inj _ _ (by rw [htoF_spec]; dsimp only [extPowMod]; rw [hinvF_act, htoF_spec])
    }⟩
  · -- Case 1: w ≠ 0 => K•w is a nonzero submodule, hence M ≅ L(0) = extPowMod K 2 0
    left
    let Span1 : V → Prop := fun x => ∃ c : K.carrier, x = M.smul c w
    have hSpan1_sub : IsSubmodule M Span1 := by
      refine ⟨⟨K.zero, (hzero_smul w).symm⟩, ?_, ?_, ?_⟩
      · rintro x y ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨K.add c₁ c₂, (M.add_smul c₁ c₂ w).symm⟩
      · rintro c x ⟨d, rfl⟩; exact ⟨K.mul c d, (M.mul_smul c d w).symm⟩
      · rintro g x ⟨c, rfl⟩; exact ⟨c, by rw [M.act_smul, hw_all g]⟩
    have hSpan1_all : ∀ x : V, Span1 x := by
      rcases hSimple.2 Span1 hSpan1_sub with hz | hall
      · exfalso; exact hw0 (hz w ⟨K.one, (M.one_smul w).symm⟩)
      · exact hall
    let S0 : KSub 2 0 := initSub 2 0 (Nat.zero_le 2)
    have hKSub20 : ∀ S : KSub 2 0, S = S0 := fun S => kSub_ext (funext (fun a => Fin.elim0 a))
    let invF : (KSub 2 0 → K.carrier) → V := fun f => M.smul (f S0) w
    let toF : V → (KSub 2 0 → K.carrier) := fun x _ => Classical.choose (hSpan1_all x)
    have htoF_spec : ∀ x : V, invF (toF x) = x := fun x =>
      (Classical.choose_spec (hSpan1_all x)).symm
    have hinvF_inj : ∀ f₁ f₂, invF f₁ = invF f₂ → f₁ = f₂ := by
      intro f₁ f₂ h
      have h1 : M.smul (K.add (f₁ S0) (f₂ S0)) w = M.zero := by
        rw [M.add_smul]; exact (hadd_eq_zero _ _).mpr h
      have heq : f₁ S0 = f₂ S0 := by
        apply (field_add_eq_zero_iff K _ _).mp
        by_contra hne
        have h2 := congrArg (M.smul (K.inv (K.add (f₁ S0) (f₂ S0)))) h1
        rw [← M.mul_smul, field_inv_mul_cancel K hne, M.one_smul, hsmul_zero] at h2
        exact hw0 h2
      funext S; rw [hKSub20 S]; exact heq
    have hL0_triv : ∀ (g : GL2 2) (f : KSub 2 0 → K.carrier), extPowAct K g f = f := by
      intro g f; funext S; rw [hKSub20 S]
      dsimp only [extPowAct]
      rw [fieldSum_single K (nodup_allKSubs 2 0) (mem_allKSubs S0)]
      · have hdet : detBool (fun r c => g.mat (S0.fn r) (S0.fn c)) = true := by
          dsimp only [detBool, listPerms, List.finRange, boolSum, boolProd]; rfl
        rw [hdet, boolToK, if_pos rfl, K.one_mul]
      · intro T _ hne; exact absurd (hKSub20 T) hne
    exact ⟨{
      toFun := toF
      invFun := invF
      left_inv := htoF_spec
      right_inv := fun f => hinvF_inj _ _ (htoF_spec (invF f))
      map_add := fun x y => hinvF_inj _ _ (by
        rw [htoF_spec]; dsimp only [invF, extPowMod]; rw [M.add_smul]
        exact congrArg₂ M.add (htoF_spec x).symm (htoF_spec y).symm)
      map_smul := fun c x => hinvF_inj _ _ (by
        rw [htoF_spec]; dsimp only [invF, extPowMod]; rw [M.mul_smul]
        exact congrArg (M.smul c) (htoF_spec x).symm)
      map_act := fun g x => hinvF_inj _ _ (by
        rw [htoF_spec]; dsimp only [invF, extPowMod]; rw [hL0_triv, ← hw_all g, ← M.act_smul]
        exact congrArg (M.act g) (htoF_spec x).symm)
    }⟩

/-! ### `MatK` lemmas and the 8-dimensional Steinberg module `St_3 = sl_3(K)` -/

private theorem matKTrace_three (K : Char2Field) (A : MatK K 3) :
    matKTrace K A = K.add (A ⟨0, by decide⟩ ⟨0, by decide⟩)
      (K.add (A ⟨1, by decide⟩ ⟨1, by decide⟩) (A ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
  dsimp only [matKTrace]
  rw [finRange_three]
  dsimp only [fieldSum]
  rw [field_add_zero]

private theorem matKMul_assoc (K : Char2Field) {n : Nat} (A B C : MatK K n) :
    matKMul K (matKMul K A B) C = matKMul K A (matKMul K B C) := by
  funext i j; dsimp only [matKMul]
  have hL : fieldSum K (List.finRange n) (fun k => K.mul (fieldSum K (List.finRange n) (fun r => K.mul (A i r) (B r k))) (C k j)) =
      fieldSum K (List.finRange n) (fun k => fieldSum K (List.finRange n) (fun r => K.mul (K.mul (A i r) (B r k)) (C k j))) :=
    fieldSum_congr K (fun k _ => fieldSum_mul_r K _ _ _)
  have hR : fieldSum K (List.finRange n) (fun r => K.mul (A i r) (fieldSum K (List.finRange n) (fun k => K.mul (B r k) (C k j)))) =
      fieldSum K (List.finRange n) (fun r => fieldSum K (List.finRange n) (fun k => K.mul (A i r) (K.mul (B r k) (C k j)))) :=
    fieldSum_congr K (fun r _ => fieldSum_mul_l K _ _ _)
  rw [hL, hR, fieldSum_swap]
  exact fieldSum_congr K (fun r _ => fieldSum_congr K (fun k _ => K.mul_assoc _ _ _))

private theorem matKMul_one_left (K : Char2Field) {n : Nat} (A : MatK K n) :
    matKMul K (matKOne K n) A = A := by
  funext i j; dsimp only [matKMul, matKOne]
  rw [fieldSum_single K (List.nodup_finRange n) (List.mem_finRange i) (fun x _ hx => by
    rw [if_neg (Ne.symm hx), field_zero_mul])]
  rw [if_pos rfl, K.one_mul]

private theorem matKMul_one_right (K : Char2Field) {n : Nat} (A : MatK K n) :
    matKMul K A (matKOne K n) = A := by
  funext i j; dsimp only [matKMul, matKOne]
  rw [fieldSum_single K (List.nodup_finRange n) (List.mem_finRange j) (fun x _ hx => by
    rw [if_neg hx, field_mul_zero])]
  rw [if_pos rfl, field_mul_one]

private theorem mat2Embed_one (K : Char2Field) (n : Nat) :
    mat2Embed K (mat2One n) = matKOne K n := by
  funext i j; dsimp only [mat2Embed, mat2One, matKOne, boolToK]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem mat2Embed_mul (K : Char2Field) {n : Nat} (A B : Mat2 n) :
    mat2Embed K (mat2Mul A B) = matKMul K (mat2Embed K A) (mat2Embed K B) := by
  funext i j; dsimp only [mat2Embed, mat2Mul, matKMul]
  rw [← fieldSum_boolToK]
  exact fieldSum_congr K (fun k _ => boolToK_and K _ _)

private theorem matKTrace_mul_comm (K : Char2Field) {n : Nat} (A B : MatK K n) :
    matKTrace K (matKMul K A B) = matKTrace K (matKMul K B A) := by
  dsimp only [matKTrace, matKMul]
  rw [fieldSum_swap]
  exact fieldSum_congr K (fun k _ => fieldSum_congr K (fun i _ => K.mul_comm _ _))

private theorem matKTrace_conj (K : Char2Field) {n : Nat} (A : GL2 n) (M : MatK K n) :
    matKTrace K (matKMul K (matKMul K (mat2Embed K A.mat) M) (mat2Embed K A.inv)) =
    matKTrace K M := by
  rw [matKTrace_mul_comm, ← matKMul_assoc, ← mat2Embed_mul, A.inv_mul, mat2Embed_one, matKMul_one_left]

private theorem sl3_ext {K : Char2Field} {M N : Sl3Carrier K} (h : M.val = N.val) : M = N :=
  Subtype.ext h

private def st3Mod (K : Char2Field) : GL2Mod K 3 (Sl3Carrier K) where
  zero := ⟨fun _ _ => K.zero, fieldSum_zero K (fun _ _ => rfl)⟩
  add M N := ⟨fun i j => K.add (M.val i j) (N.val i j), by
    have hM := M.property; have hN := N.property
    dsimp only [matKTrace] at hM hN ⊢
    rw [fieldSum_add, hM, hN, K.zero_add]⟩
  smul c M := ⟨fun i j => K.mul c (M.val i j), by
    have hM := M.property
    dsimp only [matKTrace] at hM ⊢
    rw [← fieldSum_mul_l, hM, field_mul_zero]⟩
  act A M := ⟨matKMul K (matKMul K (mat2Embed K A.mat) M.val) (mat2Embed K A.inv), by
    rw [matKTrace_conj, M.property]⟩
  add_assoc u v w := sl3_ext (by funext i j; exact K.add_assoc _ _ _)
  add_comm u v := sl3_ext (by funext i j; exact K.add_comm _ _)
  zero_add u := sl3_ext (by funext i j; exact K.zero_add _)
  add_self u := sl3_ext (by funext i j; exact K.add_self _)
  smul_add c u v := sl3_ext (by funext i j; exact K.left_distrib _ _ _)
  add_smul c d u := sl3_ext (by funext i j; exact field_right_distrib K _ _ _)
  mul_smul c d u := sl3_ext (by funext i j; exact K.mul_assoc _ _ _)
  one_smul u := sl3_ext (by funext i j; exact K.one_mul _)
  act_one u := sl3_ext (by
    dsimp only [gl2One]
    rw [mat2Embed_one, matKMul_one_left, matKMul_one_right])
  act_mul A B u := sl3_ext (by
    dsimp only [gl2Mul]
    rw [mat2Embed_mul, mat2Embed_mul]
    rw [matKMul_assoc, matKMul_assoc, matKMul_assoc, matKMul_assoc, matKMul_assoc])
  act_add A u v := sl3_ext (by
    funext i j; dsimp only [matKMul]
    rw [← fieldSum_add]
    apply fieldSum_congr K; intro k _
    rw [← field_right_distrib, ← fieldSum_add]
    congr 1; apply fieldSum_congr K; intro r _
    exact K.left_distrib _ _ _)
  act_smul A c u := sl3_ext (by
    funext i j; dsimp only [matKMul]
    rw [fieldSum_mul_l]
    apply fieldSum_congr K; intro k _
    rw [← K.mul_assoc, fieldSum_mul_l]
    congr 1; apply fieldSum_congr K; intro r _
    rw [← K.mul_assoc, K.mul_comm (mat2Embed K A.mat i r), K.mul_assoc])

private def elemMat3 (K : Char2Field) (a b : Fin 3) : MatK K 3 :=
  fun i j => if i = a ∧ j = b then K.one else K.zero

private def elemSl3 (K : Char2Field) {a b : Fin 3} (hab : a ≠ b) : Sl3Carrier K :=
  ⟨elemMat3 K a b, by
    dsimp only [matKTrace, elemMat3]
    apply fieldSum_zero K; intro i _
    rw [if_neg (fun h => hab (h.1.symm.trans h.2))]⟩

private theorem matKMul_swap_conj (K : Char2Field) (p q : Fin 3) (M : MatK K 3) :
    matKMul K (matKMul K (mat2Embed K (mat2Swap p q)) M) (mat2Embed K (mat2Swap p q)) =
    fun i j => M (swapFin p q i) (swapFin p q j) := by
  funext i j
  dsimp only [matKMul, mat2Embed]
  have hR : ∀ k : Fin 3,
      fieldSum K (List.finRange 3) (fun r => K.mul (boolToK K (mat2Swap p q i r)) (M r k)) =
      M (swapFin p q i) k := fun k => by
    rw [fieldSum_single K (List.nodup_finRange 3) (List.mem_finRange (swapFin p q i)) (fun r _ hr => by
      rw [mat2Swap_eq, decide_eq_false hr]; exact field_zero_mul K _)]
    rw [mat2Swap_eq, decide_eq_true rfl]; exact K.one_mul _
  rw [fieldSum_congr K (fun k _ => by rw [hR k])]
  rw [fieldSum_single K (List.nodup_finRange 3) (List.mem_finRange (swapFin p q j)) (fun k _ hk => by
    rw [mat2Swap_eq]
    have hne : j ≠ swapFin p q k := fun h => hk (by
      calc k = swapFin p q (swapFin p q k) := (swapFin_invol _ _ _).symm
        _ = swapFin p q j := by rw [← h])
    rw [decide_eq_false hne]; exact field_mul_zero K _)]
  rw [mat2Swap_eq, swapFin_invol, decide_eq_true rfl]; exact field_mul_one K _

private theorem matKMul_transv_conj_add (K : Char2Field) {p q : Fin 3} (hpq : p ≠ q)
    (M : MatK K 3) (i j : Fin 3) :
    K.add (matKMul K (matKMul K (mat2Embed K (mat2Transv p q)) M) (mat2Embed K (mat2Transv p q)) i j)
          (M i j) =
    K.add (if i = p then M q j else K.zero)
          (K.add (if j = q then M i p else K.zero)
                 (if i = p ∧ j = q then M q p else K.zero)) := by
  -- Left multiply by E_{pq} = I + e_{pq}: (E_{pq} M) r k = M r k + (if r = p then M q k else 0)
  have hL : ∀ r k : Fin 3,
      matKMul K (mat2Embed K (mat2Transv p q)) M r k =
      K.add (M r k) (if r = p then M q k else K.zero) := by
    intro r k; dsimp only [matKMul, mat2Embed, mat2Transv]
    have hsplit : ∀ t ∈ List.finRange 3,
        K.mul (boolToK K (xor (decide (r = t)) (decide (r = p ∧ t = q)))) (M t k) =
        K.add (K.mul (boolToK K (decide (r = t))) (M t k))
              (K.mul (boolToK K (decide (r = p ∧ t = q))) (M t k)) := fun t _ => by
      rw [boolToK_xor, field_right_distrib]
    rw [fieldSum_congr K hsplit, fieldSum_add]
    congr 1
    · rw [fieldSum_single K (List.nodup_finRange 3) (List.mem_finRange r) (fun t _ ht => by
        rw [decide_eq_false (Ne.symm ht)]; exact field_zero_mul K _)]
      rw [decide_eq_true rfl]; exact K.one_mul _
    · rw [fieldSum_single K (List.nodup_finRange 3) (List.mem_finRange q) (fun t _ ht => by
        rw [decide_eq_false (fun h => ht h.2)]; exact field_zero_mul K _)]
      by_cases hrp : r = p
      · subst hrp; simp [boolToK, K.one_mul]
      · simp [hrp, boolToK, field_zero_mul]
  -- Right multiply N by E_{pq}: (N E_{pq}) i j = N i j + (if j = q then N i p else 0)
  have hR : ∀ (N : MatK K 3),
      matKMul K N (mat2Embed K (mat2Transv p q)) i j =
      K.add (N i j) (if j = q then N i p else K.zero) := by
    intro N; dsimp only [matKMul, mat2Embed, mat2Transv]
    have hsplit : ∀ t ∈ List.finRange 3,
        K.mul (N i t) (boolToK K (xor (decide (t = j)) (decide (t = p ∧ j = q)))) =
        K.add (K.mul (N i t) (boolToK K (decide (t = j))))
              (K.mul (N i t) (boolToK K (decide (t = p ∧ j = q)))) := fun t _ => by
      rw [boolToK_xor, K.left_distrib]
    rw [fieldSum_congr K hsplit, fieldSum_add]
    congr 1
    · rw [fieldSum_single K (List.nodup_finRange 3) (List.mem_finRange j) (fun t _ ht => by
        rw [decide_eq_false ht]; exact field_mul_zero K _)]
      rw [decide_eq_true rfl]; exact field_mul_one K _
    · rw [fieldSum_single K (List.nodup_finRange 3) (List.mem_finRange p) (fun t _ ht => by
        rw [decide_eq_false (fun h => ht h.1)]; exact field_mul_zero K _)]
      by_cases hjq : j = q
      · subst hjq; simp [boolToK, field_mul_one]
      · simp [hjq, boolToK, field_mul_zero]
  rw [hR, hL i j, hL i p]
  have hcancel : ∀ a b : K.carrier, K.add (K.add (K.add a b) (if j = q then K.add (M i p) (if i = p then M q p else K.zero) else K.zero)) a =
      K.add b (if j = q then K.add (M i p) (if i = p then M q p else K.zero) else K.zero) := by
    intro a b
    rw [K.add_comm (K.add a b), K.add_assoc, K.add_comm a b, K.add_assoc, K.add_self, field_add_zero, K.add_comm]
  rw [hcancel]
  congr 1
  by_cases hjq : j = q
  · subst hjq
    by_cases hip : i = p
    · subst hip; simp
    · simp [hip]
  · simp [hjq, K.zero_add]

private theorem st3Mod_simple (K : Char2Field) : IsSimpleMod (st3Mod K) := by
  let f0 : Fin 3 := ⟨0, by decide⟩
  let f1 : Fin 3 := ⟨1, by decide⟩
  let f2 : Fin 3 := ⟨2, by decide⟩
  have h01 : f0 ≠ f1 := by decide
  have h12 : f1 ≠ f2 := by decide
  have h02 : f0 ≠ f2 := by decide
  have h10 : f1 ≠ f0 := by decide
  have h21 : f2 ≠ f1 := by decide
  have h20 : f2 ≠ f0 := by decide
  constructor
  · refine ⟨elemSl3 K h02, fun h => ?_⟩
    have h1 := congrFun (congrFun (congrArg Subtype.val h) f0) f2
    dsimp only [elemSl3, elemMat3, st3Mod] at h1
    rw [if_pos ⟨rfl, rfl⟩] at h1
    exact K.zero_ne_one h1.symm
  · intro Sub hSub
    by_cases hzero : ∀ M, Sub M → M = (st3Mod K).zero
    · left; exact hzero
    · right
      -- Helper: if e_{02} ∈ Sub, then all of Sl3Carrier K is in Sub
      have hfrom_e02 : Sub (elemSl3 K h02) → ∀ M : Sl3Carrier K, Sub M := by
        intro he02
        -- Conjugating e_{ab} by swap P_{pq} gives e_{swap a, swap b}
        have hswap_elem : ∀ (p q a b : Fin 3) (hab : a ≠ b) (hsw : swapFin p q a ≠ swapFin p q b),
            Sub (elemSl3 K hab) → Sub (elemSl3 K hsw) := by
          intro p q a b hab hsw hSub_ab
          have heq : (st3Mod K).act (gl2Swap p q) (elemSl3 K hab) = elemSl3 K hsw := by
            apply sl3_ext; dsimp only [st3Mod, gl2Swap, elemSl3]
            rw [matKMul_swap_conj]
            funext i j; dsimp only [elemMat3]
            have hiff : (swapFin p q i = a ∧ swapFin p q j = b) ↔ (i = swapFin p q a ∧ j = swapFin p q b) := by
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1, swapFin_invol], by rw [← h2, swapFin_invol]⟩
              · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, swapFin_invol], by rw [h2, swapFin_invol]⟩
            by_cases h : i = swapFin p q a ∧ j = swapFin p q b
            · rw [if_pos h, if_pos (hiff.mpr h)]
            · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
          rw [← heq]; exact hSub.2.2.2 (gl2Swap p q) _ hSub_ab
        have he12 : Sub (elemSl3 K h12) := hswap_elem f0 f1 f0 f2 h02 h12 he02
        have he01 : Sub (elemSl3 K h01) := hswap_elem f1 f2 f0 f2 h02 h01 he02
        have he20 : Sub (elemSl3 K h20) := hswap_elem f0 f2 f0 f2 h02 h20 he02
        have he21 : Sub (elemSl3 K h21) := hswap_elem f0 f1 f2 f0 h20 h21 he20
        have he10 : Sub (elemSl3 K h10) := hswap_elem f0 f1 f0 f1 h01 h10 he01
        -- Construct diagonal basis elements d01 = e_{00} + e_{11} and d12 = e_{11} + e_{22}
        let d01 : Sl3Carrier K := ⟨fun i j => if (i = f0 ∧ j = f0) ∨ (i = f1 ∧ j = f1) then K.one else K.zero, by
          dsimp only [matKTrace]; rw [finRange_three]; dsimp only [fieldSum]; simp [f0, f1, field_add_zero, K.add_self]⟩
        let d12 : Sl3Carrier K := ⟨fun i j => if (i = f1 ∧ j = f1) ∨ (i = f2 ∧ j = f2) then K.one else K.zero, by
          dsimp only [matKTrace]; rw [finRange_three]; dsimp only [fieldSum]; simp [f1, f2, K.zero_add, field_add_zero, K.add_self]⟩
        have hd01 : Sub d01 := by
          have heq : (st3Mod K).add ((st3Mod K).add ((st3Mod K).act (gl2Transv h10) (elemSl3 K h01)) (elemSl3 K h01))
              (elemSl3 K h10) = d01 := by
            apply sl3_ext; funext i j
            dsimp only [st3Mod, gl2Transv, elemSl3, d01]
            rw [matKMul_transv_conj_add K h10]
            revert i j
            refine fin3_forall _
              (fin3_forall _ ?_ ?_ ?_) (fin3_forall _ ?_ ?_ ?_) (fin3_forall _ ?_ ?_ ?_) <;>
              simp [elemMat3, f0, f1, K.zero_add, field_add_zero, K.add_self]
          rw [← heq]
          exact hSub.2.1 _ _ (hSub.2.1 _ _ (hSub.2.2.2 (gl2Transv h10) _ he01) he01) he10
        have hd12 : Sub d12 := by
          have heq : (st3Mod K).add ((st3Mod K).add ((st3Mod K).act (gl2Transv h21) (elemSl3 K h12)) (elemSl3 K h12))
              (elemSl3 K h21) = d12 := by
            apply sl3_ext; funext i j
            dsimp only [st3Mod, gl2Transv, elemSl3, d12]
            rw [matKMul_transv_conj_add K h21]
            revert i j
            refine fin3_forall _
              (fin3_forall _ ?_ ?_ ?_) (fin3_forall _ ?_ ?_ ?_) (fin3_forall _ ?_ ?_ ?_) <;>
              simp [elemMat3, f1, f2, K.zero_add, field_add_zero, K.add_self]
          rw [← heq]
          exact hSub.2.1 _ _ (hSub.2.1 _ _ (hSub.2.2.2 (gl2Transv h21) _ he12) he12) he21
        -- Every M ∈ sl_3(K) is a linear combination of the 6 e_{ij} + d01 + d12
        intro M
        have hM11 : M.val f1 f1 = K.add (M.val f0 f0) (M.val f2 f2) := by
          have htr : matKTrace K M.val = K.zero := M.property
          rw [matKTrace_three] at htr
          have h1 := congrArg (K.add (M.val f1 f1)) htr
          dsimp only [f0, f1, f2] at h1 ⊢
          rw [field_add_zero, ← K.add_assoc, K.add_comm (M.val ⟨1, by decide⟩ ⟨1, by decide⟩),
              K.add_assoc, ← K.add_assoc (M.val ⟨1, by decide⟩ ⟨1, by decide⟩),
              K.add_self, K.zero_add] at h1
          exact h1.symm
        let lin : Sl3Carrier K :=
          (st3Mod K).add ((st3Mod K).smul (M.val f0 f1) (elemSl3 K h01))
          ((st3Mod K).add ((st3Mod K).smul (M.val f0 f2) (elemSl3 K h02))
          ((st3Mod K).add ((st3Mod K).smul (M.val f1 f0) (elemSl3 K h10))
          ((st3Mod K).add ((st3Mod K).smul (M.val f1 f2) (elemSl3 K h12))
          ((st3Mod K).add ((st3Mod K).smul (M.val f2 f0) (elemSl3 K h20))
          ((st3Mod K).add ((st3Mod K).smul (M.val f2 f1) (elemSl3 K h21))
          ((st3Mod K).add ((st3Mod K).smul (M.val f0 f0) d01)
                          ((st3Mod K).smul (M.val f2 f2) d12)))))))
        have hlin_eq : lin = M := by
          apply sl3_ext; funext i j
          revert i j
          refine fin3_forall _
            (fin3_forall _ ?_ ?_ ?_) (fin3_forall _ ?_ ?_ ?_) (fin3_forall _ ?_ ?_ ?_) <;>
            simp [lin, st3Mod, elemSl3, elemMat3, d01, d12, f0, f1, f2, K.zero_add, field_add_zero, field_mul_one, field_mul_zero]
          exact hM11.symm
        rw [← hlin_eq]
        exact hSub.2.1 _ _ (hSub.2.2.1 _ _ he01)
          (hSub.2.1 _ _ (hSub.2.2.1 _ _ he02)
          (hSub.2.1 _ _ (hSub.2.2.1 _ _ he10)
          (hSub.2.1 _ _ (hSub.2.2.1 _ _ he12)
          (hSub.2.1 _ _ (hSub.2.2.1 _ _ he20)
          (hSub.2.1 _ _ (hSub.2.2.1 _ _ he21)
          (hSub.2.1 _ _ (hSub.2.2.1 _ _ hd01)
                        (hSub.2.2.1 _ _ hd12)))))))
      -- Helper: for ANY M ∈ Sub, (E_{12}+I)(E_{01}+I)(E_{02}+I) M = (M 2 0) • e_{02}
      have htriple : ∀ M : Sl3Carrier K, Sub M → M.val f2 f0 ≠ K.zero → Sub (elemSl3 K h02) := by
        intro M hM hM20
        let ad : ∀ {p q : Fin 3}, p ≠ q → Sl3Carrier K → Sl3Carrier K := fun hpq X =>
          (st3Mod K).add ((st3Mod K).act (gl2Transv hpq) X) X
        have had_sub : ∀ {p q : Fin 3} (hpq : p ≠ q) {X}, Sub X → Sub (ad hpq X) := fun hpq _ hX =>
          hSub.2.1 _ _ (hSub.2.2.2 (gl2Transv hpq) _ hX) hX
        let N3 := ad h12 (ad h01 (ad h02 M))
        have hN3_sub : Sub N3 := had_sub h12 (had_sub h01 (had_sub h02 hM))
        have hN3_eq : N3 = (st3Mod K).smul (M.val f2 f0) (elemSl3 K h02) := by
          apply sl3_ext; funext i j
          dsimp only [N3, ad, st3Mod, gl2Transv, elemSl3]
          rw [matKMul_transv_conj_add K h12]
          simp only [matKMul_transv_conj_add K h01, matKMul_transv_conj_add K h02]
          revert i j
          refine fin3_forall _
            (fin3_forall _ ?_ ?_ ?_) (fin3_forall _ ?_ ?_ ?_) (fin3_forall _ ?_ ?_ ?_) <;>
            simp [elemMat3, f0, f1, f2, K.zero_add, field_add_zero, field_mul_one, field_mul_zero]
        have hsc : (st3Mod K).smul (K.inv (M.val f2 f0)) N3 = elemSl3 K h02 := by
          rw [hN3_eq, ← (st3Mod K).mul_smul, field_inv_mul_cancel K hM20, (st3Mod K).one_smul]
        rw [← hsc]; exact hSub.2.2.1 _ _ hN3_sub
      -- Extract a nonzero M ∈ Sub
      have hex_nz : ∃ M, Sub M ∧ M ≠ (st3Mod K).zero := by
        by_contra hall
        exact hzero (fun M hM => Classical.byContradiction (fun hne => hall ⟨M, hM, hne⟩))
      rcases hex_nz with ⟨M, hM, hMne⟩
      -- Case split: does M have a nonzero off-diagonal entry?
      by_cases hoff : ∃ a b : Fin 3, a ≠ b ∧ M.val a b ≠ K.zero
      · rcases hoff with ⟨a, b, hab, hMab⟩
        -- Move (a, b) to (f2, f0) using at most two swaps
        -- Step 1: swap a with f2
        let M1 := (st3Mod K).act (gl2Swap a f2) M
        have hM1_sub : Sub M1 := hSub.2.2.2 (gl2Swap a f2) M hM
        let b1 := swapFin a f2 b
        have hsw_af2 : swapFin a f2 f2 = a := by dsimp only [swapFin]; by_cases h : f2 = a <;> simp [h]
        have hb1_ne : b1 ≠ f2 := fun h => hab (by
          calc a = swapFin a f2 f2 := hsw_af2.symm
            _ = swapFin a f2 b1 := by rw [h]
            _ = b := swapFin_invol a f2 b)
        have hM1_val : M1.val f2 b1 = M.val a b := by
          dsimp only [M1, st3Mod, gl2Swap]
          rw [matKMul_swap_conj]; dsimp only
          rw [hsw_af2, swapFin_invol]
        -- Step 2: swap b1 with f0 (fixes f2 since b1 ≠ f2 and f0 ≠ f2)
        let M2 := (st3Mod K).act (gl2Swap b1 f0) M1
        have hM2_sub : Sub M2 := hSub.2.2.2 (gl2Swap b1 f0) M1 hM1_sub
        have hM2_val : M2.val f2 f0 = M.val a b := by
          dsimp only [M2, st3Mod, gl2Swap]
          rw [matKMul_swap_conj]; dsimp only
          have h1 : swapFin b1 f0 f2 = f2 := by simp [swapFin, hb1_ne.symm, h02.symm]
          have h2 : swapFin b1 f0 f0 = b1 := by dsimp only [swapFin]; by_cases h : f0 = b1 <;> simp [h]
          rw [h1, h2, hM1_val]
        exact hfrom_e02 (htriple M2 hM2_sub (hM2_val.symm ▸ hMab))
      · -- M is diagonal and nonzero; since trace = 0, two diagonal entries differ!
        have hdiag : ∀ a b : Fin 3, a ≠ b → M.val a b = K.zero := fun a b hab =>
          Classical.byContradiction (fun h => hoff ⟨a, b, hab, h⟩)
        have hdiff : ∃ a b : Fin 3, a ≠ b ∧ M.val a a ≠ M.val b b := by
          by_contra hall
          have h01_eq : M.val f0 f0 = M.val f1 f1 :=
            Classical.byContradiction (fun h => hall ⟨f0, f1, h01, h⟩)
          have h02_eq : M.val f0 f0 = M.val f2 f2 :=
            Classical.byContradiction (fun h => hall ⟨f0, f2, h02, h⟩)
          have htr : matKTrace K M.val = K.zero := M.property
          rw [matKTrace_three, ← h01_eq, ← h02_eq, K.add_self, field_add_zero] at htr
          apply hMne; apply sl3_ext; funext i j
          by_cases hij : i = j
          · subst hij
            exact fin3_forall (fun i => M.val i i = K.zero) htr (h01_eq.symm.trans htr) (h02_eq.symm.trans htr) i
          · exact hdiag i j hij
        rcases hdiff with ⟨a, b, hab, hne_diag⟩
        -- Apply (E_{ab} + I) to diagonal M: yields (M a a + M b b) • e_{ab}
        let N := (st3Mod K).add ((st3Mod K).act (gl2Transv hab) M) M
        have hN_sub : Sub N := hSub.2.1 _ _ (hSub.2.2.2 (gl2Transv hab) M hM) hM
        have hN_ab : N.val a b = K.add (M.val b b) (M.val a a) := by
          dsimp only [N, st3Mod, gl2Transv]
          rw [matKMul_transv_conj_add K hab, if_pos rfl, if_pos rfl, if_pos ⟨rfl, rfl⟩,
              hdiag b a hab.symm, field_add_zero]
        have hN_nz : N.val a b ≠ K.zero := by
          rw [hN_ab]; intro h; exact hne_diag ((field_add_eq_zero_iff K _ _).mp h).symm
        -- Now N has a nonzero off-diagonal entry at (a, b), so swap (a, b) to (f2, f0) and finish!
        let N1 := (st3Mod K).act (gl2Swap a f2) N
        have hN1_sub : Sub N1 := hSub.2.2.2 (gl2Swap a f2) N hN_sub
        let b1 := swapFin a f2 b
        have hsw_af2 : swapFin a f2 f2 = a := by dsimp only [swapFin]; by_cases h : f2 = a <;> simp [h]
        have hb1_ne : b1 ≠ f2 := fun h => hab (by
          calc a = swapFin a f2 f2 := hsw_af2.symm
            _ = swapFin a f2 b1 := by rw [h]
            _ = b := swapFin_invol a f2 b)
        have hN1_val : N1.val f2 b1 = N.val a b := by
          dsimp only [N1, st3Mod, gl2Swap]; rw [matKMul_swap_conj]; dsimp only
          rw [hsw_af2, swapFin_invol]
        let N2 := (st3Mod K).act (gl2Swap b1 f0) N1
        have hN2_sub : Sub N2 := hSub.2.2.2 (gl2Swap b1 f0) N1 hN1_sub
        have hN2_val : N2.val f2 f0 = N.val a b := by
          dsimp only [N2, st3Mod, gl2Swap]; rw [matKMul_swap_conj]; dsimp only
          have h1 : swapFin b1 f0 f2 = f2 := by simp [swapFin, hb1_ne.symm, h02.symm]
          have h2 : swapFin b1 f0 f0 = b1 := by dsimp only [swapFin]; by_cases h : f0 = b1 <;> simp [h]
          rw [h1, h2, hN1_val]
        exact hfrom_e02 (htriple N2 hN2_sub (hN2_val.symm ▸ hN_nz))

private theorem st3Mod_noniso_ext (K : Char2Field) (k : Nat) (hk : k < 3) :
    ¬ Nonempty (ModIso (extPowMod K 3 k) (st3Mod K)) := by
  rintro ⟨φ⟩
  let f0 : Fin 3 := ⟨0, by decide⟩
  let f1 : Fin 3 := ⟨1, by decide⟩
  let f2 : Fin 3 := ⟨2, by decide⟩
  have h01 : f0 ≠ f1 := by decide
  have h12 : f1 ≠ f2 := by decide
  have h02 : f0 ≠ f2 := by decide
  have hU_transv : ∀ {a b : Fin 3} (hab : a ≠ b), a.val < b.val → IsUpperUnitriangular (gl2Transv hab) := by
    intro a b hab hlt
    refine ⟨fun i => ?_, fun i j hji => ?_⟩
    · dsimp only [gl2Transv, mat2Transv]
      rw [decide_eq_true rfl, decide_eq_false (fun h => hab (h.1.symm.trans h.2))]; rfl
    · dsimp only [gl2Transv, mat2Transv]
      have hij : i ≠ j := fun h => by rw [h] at hji; exact Nat.lt_irrefl _ hji
      rw [decide_eq_false hij, decide_eq_false (fun h => by rw [h.1, h.2] at hji; omega)]; rfl
  have hp := extPowMod_hw_properties K hk
  let hw : KSub 3 k → K.carrier := fun S => if isInitSub S then K.one else K.zero
  let M : Sl3Carrier K := φ.toFun hw
  have hM_fix : ∀ U : GL2 3, IsUpperUnitriangular U → (st3Mod K).act U M = M := fun U hU => by
    dsimp only [M]; rw [← φ.map_act U hw]; exact congrArg φ.toFun (hp.1 U hU)
  -- M is fixed by E_{01}, E_{12}, E_{02}, so M = (M 0 2) • e_{02}
  have hadd0 : ∀ {a b : Fin 3} (hab : a ≠ b), a.val < b.val →
      ∀ i j, K.add ((st3Mod K).act (gl2Transv hab) M |>.val i j) (M.val i j) = K.zero := by
    intro a b hab hlt i j
    rw [hM_fix (gl2Transv hab) (hU_transv hab hlt), K.add_self]
  have h02_0 := hadd0 h02 (by decide)
  have h01_0 := hadd0 h01 (by decide)
  have h12_0 := hadd0 h12 (by decide)
  have hM20 : M.val f2 f0 = K.zero := by
    have h := h02_0 f0 f0; dsimp only [st3Mod, gl2Transv] at h
    rw [matKMul_transv_conj_add K h02] at h
    simpa [f0, f2, field_add_zero, K.zero_add] using h
  have hM21 : M.val f2 f1 = K.zero := by
    have h := h02_0 f0 f1; dsimp only [st3Mod, gl2Transv] at h
    rw [matKMul_transv_conj_add K h02] at h
    simpa [f0, f1, f2, field_add_zero, K.zero_add] using h
  have hM10 : M.val f1 f0 = K.zero := by
    have h := h02_0 f1 f2; dsimp only [st3Mod, gl2Transv] at h
    rw [matKMul_transv_conj_add K h02] at h
    simpa [f0, f1, f2, field_add_zero, K.zero_add] using h
  have hM00_22 : M.val f0 f0 = M.val f2 f2 := by
    have h := h02_0 f0 f2; dsimp only [st3Mod, gl2Transv] at h
    rw [matKMul_transv_conj_add K h02] at h
    rw [if_pos rfl, if_pos rfl, if_pos ⟨rfl, rfl⟩, hM20, field_add_zero] at h
    exact ((field_add_eq_zero_iff K _ _).mp h).symm
  have hM12 : M.val f1 f2 = K.zero := by
    have h := h01_0 f0 f2; dsimp only [st3Mod, gl2Transv] at h
    rw [matKMul_transv_conj_add K h01] at h
    simpa [f0, f1, f2, field_add_zero, K.zero_add] using h
  have hM00_11 : M.val f0 f0 = M.val f1 f1 := by
    have h := h01_0 f0 f1; dsimp only [st3Mod, gl2Transv] at h
    rw [matKMul_transv_conj_add K h01] at h
    rw [if_pos rfl, if_pos rfl, if_pos ⟨rfl, rfl⟩, hM10, field_add_zero] at h
    exact ((field_add_eq_zero_iff K _ _).mp h).symm
  have hM00 : M.val f0 f0 = K.zero := by
    have htr : matKTrace K M.val = K.zero := M.property
    rw [matKTrace_three, ← hM00_11, ← hM00_22, K.add_self, field_add_zero] at htr
    exact htr
  have hM11 : M.val f1 f1 = K.zero := hM00_11.symm.trans hM00
  have hM22 : M.val f2 f2 = K.zero := hM00_22.symm.trans hM00
  have hM01 : M.val f0 f1 = K.zero := by
    have h := h12_0 f0 f2; dsimp only [st3Mod, gl2Transv] at h
    rw [matKMul_transv_conj_add K h12] at h
    simpa [f0, f1, f2, field_add_zero, K.zero_add] using h
  have hM02_nz : M.val f0 f2 ≠ K.zero := by
    intro h0
    have hM_zero : M = (st3Mod K).zero := by
      apply sl3_ext; funext i j
      exact fin3_forall (fun i => ∀ j, M.val i j = K.zero)
        (fin3_forall _ hM00 hM01 h0)
        (fin3_forall _ hM10 hM11 hM12)
        (fin3_forall _ hM20 hM21 hM22) i j
    have hzero_map : φ.toFun (extPowMod K 3 k).zero = (st3Mod K).zero := by
      have h := φ.map_add (extPowMod K 3 k).zero (extPowMod K 3 k).zero
      rw [(extPowMod K 3 k).add_self, (st3Mod K).add_self] at h; exact h
    have hhw0 : hw = (extPowMod K 3 k).zero := by
      calc hw = φ.invFun (φ.toFun hw) := (φ.left_inv hw).symm
        _ = φ.invFun (φ.toFun (extPowMod K 3 k).zero) := by rw [show φ.toFun hw = M from rfl, hM_zero, hzero_map]
        _ = (extPowMod K 3 k).zero := φ.left_inv _
    have h1 := congrFun hhw0 (initSub 3 k (Nat.le_of_lt hk))
    dsimp only [hw, extPowMod] at h1
    rw [(isInitSub_iff (Nat.le_of_lt hk) _).mpr rfl, if_pos rfl] at h1
    exact K.zero_ne_one h1.symm
  -- Neither s_0 = P_{01} nor s_1 = P_{12} fixes M!
  have hs0_ne : (st3Mod K).act (gl2Swap f0 f1) M ≠ M := by
    intro h
    have h1 := congrFun (congrFun (congrArg Subtype.val h) f1) f2
    dsimp only [st3Mod, gl2Swap] at h1
    rw [matKMul_swap_conj] at h1; dsimp only at h1
    have hsw1 : swapFin f0 f1 f1 = f0 := by simp [swapFin]
    have hsw2 : swapFin f0 f1 f2 = f2 := by simp [swapFin, h02.symm, h12.symm]
    rw [hsw1, hsw2, hM12] at h1
    exact hM02_nz h1
  have hs1_ne : (st3Mod K).act (gl2Swap f1 f2) M ≠ M := by
    intro h
    have h1 := congrFun (congrFun (congrArg Subtype.val h) f0) f1
    dsimp only [st3Mod, gl2Swap] at h1
    rw [matKMul_swap_conj] at h1; dsimp only at h1
    have hsw0 : swapFin f1 f2 f0 = f0 := by simp [swapFin, h01, h02]
    have hsw1 : swapFin f1 f2 f1 = f2 := by simp [swapFin]
    rw [hsw0, hsw1, hM01] at h1
    exact hM02_nz h1
  -- Yet for k < 3, at least one of r = 0 (r+1=1) or r = 1 (r+1=2) has r+1 ≠ k!
  by_cases hk1 : k = 1
  · have hfix_s1 : extPowAct K (gl2Swap f1 f2) hw = hw :=
      (hp.2.2 1 (by decide) (gl2Swap f1 f2) rfl).mpr (by omega)
    exact hs1_ne (by dsimp only [M]; rw [← φ.map_act]; exact congrArg φ.toFun hfix_s1)
  · have hfix_s0 : extPowAct K (gl2Swap f0 f1) hw = hw :=
      (hp.2.2 0 (by decide) (gl2Swap f0 f1) rfl).mpr (by omega)
    exact hs0_ne (by dsimp only [M]; rw [← φ.map_act]; exact congrArg φ.toFun hfix_s0)

/-! ## Section 6: Frobenius Twists for `GL_n(K)` (Part 4) -/

private theorem frobPow_zero (K : Char2Field) (r : Nat) : frobPow K r K.zero = K.zero := by
  induction r with
  | zero => rfl
  | succ r ih => dsimp only [frobPow]; rw [ih, field_mul_zero]

private theorem frobPow_one (K : Char2Field) (r : Nat) : frobPow K r K.one = K.one := by
  induction r with
  | zero => rfl
  | succ r ih => dsimp only [frobPow]; rw [ih, K.one_mul]

private theorem frobPow_add (K : Char2Field) (r : Nat) (x y : K.carrier) :
    frobPow K r (K.add x y) = K.add (frobPow K r x) (frobPow K r y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [frobPow]
    rw [ih, K.left_distrib, field_right_distrib, field_right_distrib]
    rw [K.mul_comm (frobPow K r y) (frobPow K r x)]
    rw [K.add_assoc, ← K.add_assoc (K.mul (frobPow K r x) (frobPow K r y)),
        K.add_self, K.zero_add]

private theorem frobPow_mul (K : Char2Field) (r : Nat) (x y : K.carrier) :
    frobPow K r (K.mul x y) = K.mul (frobPow K r x) (frobPow K r y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [frobPow]
    rw [ih, K.mul_assoc, K.mul_assoc]
    congr 1
    rw [← K.mul_assoc (frobPow K r y), K.mul_comm (frobPow K r y) (frobPow K r x), K.mul_assoc]

private theorem frobPow_fieldSum (K : Char2Field) {α : Type} (r : Nat) (l : List α) (f : α → K.carrier) :
    frobPow K r (fieldSum K l f) = fieldSum K l (fun x => frobPow K r (f x)) := by
  induction l with
  | nil => exact frobPow_zero K r
  | cons a t ih => dsimp only [fieldSum]; rw [frobPow_add, ih]

private theorem frobPow_boolToK (K : Char2Field) (r : Nat) (b : Bool) :
    frobPow K r (boolToK K b) = boolToK K b := by
  cases b
  · exact frobPow_zero K r
  · exact frobPow_one K r

private def frobTwistMod (K : Char2Field) (n r : Nat) : GLKMod K n (Fin n → K.carrier) where
  zero := fun _ => K.zero
  add u v := fun i => K.add (u i) (v i)
  smul c v := fun i => K.mul c (v i)
  act := frobTwistAct K r
  add_assoc u v w := by funext i; exact K.add_assoc _ _ _
  add_comm u v := by funext i; exact K.add_comm _ _
  zero_add u := by funext i; exact K.zero_add _
  add_self u := by funext i; exact K.add_self _
  smul_add c u v := by funext i; exact K.left_distrib _ _ _
  add_smul c d u := by funext i; exact field_right_distrib K _ _ _
  mul_smul c d u := by funext i; exact K.mul_assoc _ _ _
  one_smul u := by funext i; exact K.one_mul _
  act_one g hg v := by
    funext i; dsimp only [frobTwistAct]
    rw [hg, fieldSum_single K (List.nodup_finRange n) (List.mem_finRange i) (fun j _ hj => by
      dsimp only [matKOne]; rw [if_neg (Ne.symm hj), frobPow_zero, field_zero_mul])]
    dsimp only [matKOne]; rw [if_pos rfl, frobPow_one, K.one_mul]
  act_mul g h gh hgh v := by
    funext i; dsimp only [frobTwistAct]
    rw [hgh]
    dsimp only [glkMulMat, matKMul]
    have h1 : ∀ k ∈ List.finRange n,
        K.mul (frobPow K r (fieldSum K (List.finRange n) (fun j => K.mul (g.mat i j) (h.mat j k)))) (v k) =
        fieldSum K (List.finRange n) (fun j => K.mul (frobPow K r (g.mat i j)) (K.mul (frobPow K r (h.mat j k)) (v k))) := by
      intro k _
      rw [frobPow_fieldSum, fieldSum_mul_r]
      apply fieldSum_congr K; intro j _
      rw [frobPow_mul, K.mul_assoc]
    rw [fieldSum_congr K h1, fieldSum_swap]
    apply fieldSum_congr K; intro j _
    rw [fieldSum_mul_l]
  act_add g u v := by
    funext i; dsimp only [frobTwistAct]
    rw [← fieldSum_add]
    exact fieldSum_congr K (fun j _ => K.left_distrib _ _ _)
  act_smul g c u := by
    funext i; dsimp only [frobTwistAct]
    rw [fieldSum_mul_l]
    apply fieldSum_congr K; intro j _
    rw [← K.mul_assoc, K.mul_comm (frobPow K r _), K.mul_assoc]

private def gl2ToGLK (K : Char2Field) {n : Nat} (A : GL2 n) : GLK K n where
  mat := mat2Embed K A.mat
  inv := mat2Embed K A.inv
  mul_inv := by rw [← mat2Embed_mul, A.mul_inv, mat2Embed_one]
  inv_mul := by rw [← mat2Embed_mul, A.inv_mul, mat2Embed_one]

private def stdBasisK (K : Char2Field) {n : Nat} (a : Fin n) : Fin n → K.carrier :=
  fun i => if i = a then K.one else K.zero

private theorem frobTwistMod_simple (K : Char2Field) {n : Nat} (hn : 2 ≤ n) (r : Nat) :
    IsSimpleModK (frobTwistMod K n r) := by
  let f0 : Fin n := ⟨0, by omega⟩
  constructor
  · refine ⟨stdBasisK K f0, fun h => ?_⟩
    have h1 := congrFun h f0
    dsimp only [stdBasisK, frobTwistMod] at h1
    rw [if_pos rfl] at h1; exact K.zero_ne_one h1.symm
  · intro Sub hSub
    by_cases hzero : ∀ v, Sub v → v = (frobTwistMod K n r).zero
    · left; exact hzero
    · right
      have hex_nz : ∃ v, Sub v ∧ v ≠ (frobTwistMod K n r).zero := by
        by_contra hall
        exact hzero (fun v hv => Classical.byContradiction (fun hne => hall ⟨v, hv, hne⟩))
      rcases hex_nz with ⟨v, hv, hvne⟩
      have hex_j : ∃ j : Fin n, v j ≠ K.zero := by
        by_contra hall; apply hvne; funext j
        exact Classical.byContradiction (fun h => hall ⟨j, h⟩)
      rcases hex_j with ⟨j, hvj⟩
      -- Pick i ≠ j (possible since n ≥ 2)
      have hex_i : ∃ i : Fin n, i ≠ j := by
        by_cases hj0 : j.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => hj0 (congrArg Fin.val h).symm⟩
      rcases hex_i with ⟨i, hij⟩
      -- (E_{ij} + I) · v = (v j) • e_i
      let E := gl2ToGLK K (gl2Transv hij)
      have hEi : (frobTwistMod K n r).add (frobTwistAct K r E v) v =
          (frobTwistMod K n r).smul (v j) (stdBasisK K i) := by
        funext a
        dsimp only [frobTwistMod, frobTwistAct, E, gl2ToGLK, gl2Transv, mat2Embed, mat2Transv, stdBasisK]
        have hsplit : ∀ k ∈ List.finRange n,
            K.mul (frobPow K r (boolToK K (xor (decide (a = k)) (decide (a = i ∧ k = j))))) (v k) =
            K.add (K.mul (boolToK K (decide (a = k))) (v k))
                  (K.mul (boolToK K (decide (a = i ∧ k = j))) (v k)) := fun k _ => by
          rw [frobPow_boolToK, boolToK_xor, field_right_distrib]
        rw [fieldSum_congr K hsplit, fieldSum_add]
        have h1 : fieldSum K (List.finRange n) (fun k => K.mul (boolToK K (decide (a = k))) (v k)) = v a := by
          rw [fieldSum_single K (List.nodup_finRange n) (List.mem_finRange a) (fun k _ hk => by
            rw [decide_eq_false (Ne.symm hk)]; exact field_zero_mul K _)]
          rw [decide_eq_true rfl]; exact K.one_mul _
        have h2 : fieldSum K (List.finRange n) (fun k => K.mul (boolToK K (decide (a = i ∧ k = j))) (v k)) =
            if a = i then v j else K.zero := by
          rw [fieldSum_single K (List.nodup_finRange n) (List.mem_finRange j) (fun k _ hk => by
            rw [decide_eq_false (fun h => hk h.2)]; exact field_zero_mul K _)]
          by_cases hai : a = i
          · subst hai; simp [boolToK, K.one_mul]
          · simp [hai, boolToK, field_zero_mul]
        rw [h1, h2, K.add_comm (v a), K.add_assoc, K.add_self, field_add_zero]
        by_cases hai : a = i
        · subst hai; rw [if_pos rfl, if_pos rfl, field_mul_one]
        · rw [if_neg hai, if_neg hai, field_mul_zero]
      have hei_sub : Sub (stdBasisK K i) := by
        have h1 : Sub ((frobTwistMod K n r).add (frobTwistAct K r E v) v) := hSub.2.1 _ _ (hSub.2.2.2 E v hv) hv
        rw [hEi] at h1
        have h2 := hSub.2.2.1 (K.inv (v j)) _ h1
        rw [← (frobTwistMod K n r).mul_smul, field_inv_mul_cancel K hvj, (frobTwistMod K n r).one_smul] at h2
        exact h2
      -- Swaps give all e_a ∈ Sub
      have hea_sub : ∀ a : Fin n, Sub (stdBasisK K a) := fun a => by
        let P := gl2ToGLK K (gl2Swap i a)
        have hPa : frobTwistAct K r P (stdBasisK K i) = stdBasisK K a := by
          funext c
          dsimp only [frobTwistAct, P, gl2ToGLK, gl2Swap, mat2Embed, stdBasisK]
          rw [fieldSum_single K (List.nodup_finRange n) (List.mem_finRange i) (fun k _ hk => by
            rw [if_neg hk, field_mul_zero])]
          rw [if_pos rfl, field_mul_one, frobPow_boolToK, mat2Swap_eq]
          have hiff : i = swapFin i a c ↔ c = a := by
            constructor
            · intro h
              calc c = swapFin i a (swapFin i a c) := (swapFin_invol _ _ _).symm
                _ = swapFin i a i := by rw [← h]
                _ = a := by simp [swapFin]
            · intro h; subst h; dsimp only [swapFin]; by_cases hci : c = i <;> simp [hci]
          by_cases hca : c = a
          · rw [if_pos hca, decide_eq_true (hiff.mpr hca)]; rfl
          · rw [if_neg hca, decide_eq_false (fun h => hca (hiff.mp h))]; rfl
        rw [← hPa]; exact hSub.2.2.2 P _ hei_sub
      -- Every vector w is a sum of (w a) • e_a
      intro w
      have hspan : ∀ l : List (Fin n),
          Sub (fun c => fieldSum K l (fun a => K.mul (w a) (stdBasisK K a c))) := by
        intro l
        induction l with
        | nil => exact hSub.1
        | cons a t ih => exact hSub.2.1 _ _ (hSub.2.2.1 (w a) _ (hea_sub a)) ih
      have hw_eq : (fun c => fieldSum K (List.finRange n) (fun a => K.mul (w a) (stdBasisK K a c))) = w := by
        funext c
        rw [fieldSum_single K (List.nodup_finRange n) (List.mem_finRange c) (fun a _ ha => by
          dsimp only [stdBasisK]; rw [if_neg (Ne.symm ha), field_mul_zero])]
        dsimp only [stdBasisK]; rw [if_pos rfl, field_mul_one]
      rw [← hw_eq]; exact hspan (List.finRange n)

private def diagGLK (K : Char2Field) {n : Nat} {α : K.carrier} (hα : α ≠ K.zero) :
    GLK K n where
  mat i j := if i = j then (if i.val = 0 then α else K.one) else K.zero
  inv i j := if i = j then (if i.val = 0 then K.inv α else K.one) else K.zero
  mul_inv := by
    funext i j; dsimp only [matKMul, matKOne]
    rw [fieldSum_single K (List.nodup_finRange n) (List.mem_finRange i) (fun k _ hk => by
      rw [if_neg (Ne.symm hk), field_zero_mul])]
    rw [if_pos rfl]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0, if_pos hi0, K.mul_inv_cancel hα]
      · rw [if_neg hi0, if_neg hi0, K.one_mul]
    · rw [if_neg hij, if_neg hij, field_mul_zero]
  inv_mul := by
    funext i j; dsimp only [matKMul, matKOne]
    rw [fieldSum_single K (List.nodup_finRange n) (List.mem_finRange i) (fun k _ hk => by
      rw [if_neg (Ne.symm hk), field_zero_mul])]
    rw [if_pos rfl]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0, if_pos hi0, field_inv_mul_cancel K hα]
      · rw [if_neg hi0, if_neg hi0, K.one_mul]
    · rw [if_neg hij, if_neg hij, field_mul_zero]

private theorem frobTwistMod_noniso (K : Char2Field) {n : Nat} (hn : 2 ≤ n) {r₁ r₂ : Nat}
    (hdiff : ∃ α : K.carrier, frobPow K r₁ α ≠ frobPow K r₂ α) :
    ¬ Nonempty (ModIsoK (frobTwistMod K n r₁) (frobTwistMod K n r₂)) := by
  rintro ⟨φ⟩
  rcases hdiff with ⟨α, hα_diff⟩
  have hα_nz : α ≠ K.zero := by
    intro h0; subst h0; rw [frobPow_zero, frobPow_zero] at hα_diff; exact hα_diff rfl
  let D : GLK K n := diagGLK K hα_nz
  let f0 : Fin n := ⟨0, by omega⟩
  have hD_act : ∀ (r : Nat) (v : Fin n → K.carrier) (i : Fin n),
      frobTwistAct K r D v i = K.mul (if i.val = 0 then frobPow K r α else K.one) (v i) := by
    intro r v i; dsimp only [frobTwistAct, D, diagGLK]
    rw [fieldSum_single K (List.nodup_finRange n) (List.mem_finRange i) (fun j _ hj => by
      rw [if_neg (Ne.symm hj), frobPow_zero, field_zero_mul])]
    rw [if_pos rfl]
    by_cases hi0 : i.val = 0
    · rw [if_pos hi0, if_pos hi0]
    · rw [if_neg hi0, if_neg hi0, frobPow_one]
  -- Helper: if c₁ ≠ c₂ and c₁ ≠ 1, any isomorphism from r₁ to r₂ is impossible
  have hcontra : ∀ {s₁ s₂ : Nat},
      ModIsoK (frobTwistMod K n s₁) (frobTwistMod K n s₂) →
      frobPow K s₁ α ≠ frobPow K s₂ α →
      frobPow K s₁ α ≠ K.one → False := by
    intro s₁ s₂ ψ hne hne1
    let e0 := stdBasisK K f0
    let w := ψ.toFun e0
    have he0_eig : frobTwistAct K s₁ D e0 = (frobTwistMod K n s₁).smul (frobPow K s₁ α) e0 := by
      funext i; rw [hD_act]
      dsimp only [e0, stdBasisK, frobTwistMod, f0]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; simp
      · have hval : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        rw [if_neg hi0, if_neg hval, field_mul_zero, field_mul_zero]
    have hw_eig : frobTwistAct K s₂ D w = (frobTwistMod K n s₂).smul (frobPow K s₁ α) w := by
      dsimp only [w]
      calc frobTwistAct K s₂ D (ψ.toFun e0) = ψ.toFun (frobTwistAct K s₁ D e0) := (ψ.map_act D e0).symm
        _ = ψ.toFun ((frobTwistMod K n s₁).smul (frobPow K s₁ α) e0) := by rw [he0_eig]
        _ = (frobTwistMod K n s₂).smul (frobPow K s₁ α) (ψ.toFun e0) := ψ.map_smul _ _
    have hw_zero : w = (frobTwistMod K n s₂).zero := by
      funext i
      have hi := congrFun hw_eig i
      rw [hD_act] at hi
      dsimp only [frobTwistMod] at hi ⊢
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0] at hi
        have hsum : K.mul (K.add (frobPow K s₂ α) (frobPow K s₁ α)) (w i) = K.zero := by
          rw [field_right_distrib]; exact (field_add_eq_zero_iff K _ _).mpr hi
        have hnz : K.add (frobPow K s₂ α) (frobPow K s₁ α) ≠ K.zero := fun h =>
          hne ((field_add_eq_zero_iff K _ _).mp h).symm
        exact field_mul_eq_zero_right K hnz hsum
      · rw [if_neg hi0] at hi
        have hsum : K.mul (K.add K.one (frobPow K s₁ α)) (w i) = K.zero := by
          rw [field_right_distrib]; exact (field_add_eq_zero_iff K _ _).mpr hi
        have hnz : K.add K.one (frobPow K s₁ α) ≠ K.zero := fun h =>
          hne1 ((field_add_eq_zero_iff K _ _).mp h).symm
        exact field_mul_eq_zero_right K hnz hsum
    have hzero_map : ψ.toFun (frobTwistMod K n s₁).zero = (frobTwistMod K n s₂).zero := by
      have h := ψ.map_add (frobTwistMod K n s₁).zero (frobTwistMod K n s₁).zero
      rw [(frobTwistMod K n s₁).add_self, (frobTwistMod K n s₂).add_self] at h; exact h
    have he0_zero : e0 = (frobTwistMod K n s₁).zero := by
      calc e0 = ψ.invFun (ψ.toFun e0) := (ψ.left_inv e0).symm
        _ = ψ.invFun (ψ.toFun (frobTwistMod K n s₁).zero) := by rw [show ψ.toFun e0 = w from rfl, hw_zero, hzero_map]
        _ = (frobTwistMod K n s₁).zero := ψ.left_inv _
    have h1 := congrFun he0_zero f0
    dsimp only [e0, stdBasisK, frobTwistMod] at h1
    rw [if_pos rfl] at h1; exact K.zero_ne_one h1.symm
  by_cases h1 : frobPow K r₁ α = K.one
  · -- Then frobPow K r₂ α ≠ K.one; invert φ!
    have h2 : frobPow K r₂ α ≠ K.one := fun h => hα_diff (h1.trans h.symm)
    let φinv : ModIsoK (frobTwistMod K n r₂) (frobTwistMod K n r₁) := {
      toFun := φ.invFun
      invFun := φ.toFun
      left_inv := φ.right_inv
      right_inv := φ.left_inv
      map_add := fun u v => by
        calc φ.invFun ((frobTwistMod K n r₂).add u v)
            = φ.invFun ((frobTwistMod K n r₂).add (φ.toFun (φ.invFun u)) (φ.toFun (φ.invFun v))) := by rw [φ.right_inv, φ.right_inv]
          _ = φ.invFun (φ.toFun ((frobTwistMod K n r₁).add (φ.invFun u) (φ.invFun v))) := by rw [φ.map_add]
          _ = (frobTwistMod K n r₁).add (φ.invFun u) (φ.invFun v) := φ.left_inv _
      map_smul := fun c u => by
        calc φ.invFun ((frobTwistMod K n r₂).smul c u)
            = φ.invFun ((frobTwistMod K n r₂).smul c (φ.toFun (φ.invFun u))) := by rw [φ.right_inv]
          _ = φ.invFun (φ.toFun ((frobTwistMod K n r₁).smul c (φ.invFun u))) := by rw [φ.map_smul]
          _ = (frobTwistMod K n r₁).smul c (φ.invFun u) := φ.left_inv _
      map_act := fun g u => by
        calc φ.invFun ((frobTwistMod K n r₂).act g u)
            = φ.invFun ((frobTwistMod K n r₂).act g (φ.toFun (φ.invFun u))) := by rw [φ.right_inv]
          _ = φ.invFun (φ.toFun ((frobTwistMod K n r₁).act g (φ.invFun u))) := by rw [φ.map_act]
          _ = (frobTwistMod K n r₁).act g (φ.invFun u) := φ.left_inv _
    }
    exact hcontra φinv hα_diff.symm h2
  · exact hcontra φ hα_diff h1

/-! ## Section 7: Assemble the Main Solution -/

private theorem main_proof : type_of% @OMA.S_mo_312392.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Group structure of GL_n(F_2)
    intro n
    refine ⟨gl2Mul_assoc,
            fun A => ⟨gl2Mul_one_left A, gl2Mul_one_right A⟩,
            fun A => ⟨gl2Mul_inv_left A, gl2Mul_inv_right A⟩,
            ⟨isUpperUnitriangular_one n,
             fun A B hA hB => isUpperUnitriangular_mul hA hB,
             fun A hA => isUpperUnitriangular_inv hA⟩,
            fun i j hij => ⟨gl2Transv hij, rfl, gl2_ext (mat2Transv_sq hij)⟩,
            fun i j => ⟨gl2Swap i j, rfl, gl2_ext (mat2Swap_sq i j)⟩,
            detBool_gl2⟩
  · -- Part 2: Fundamental exterior-power representations Lambda^k(K^n)
    intro K n _
    refine ⟨fun k _ => extPowMod K n k, ?_, ?_, ?_⟩
    · intro k hk
      exact ⟨rfl, rfl, rfl, extPowMod_simple K hk⟩
    · intro k hk
      exact extPowMod_hw_properties K hk
    · intro k₁ k₂ h₁ h₂ hiso
      exact extPowMod_noniso K h₁ h₂ hiso
  · -- Part 3: Complete classification for GL_2(F_2) & complete 4-irreducible family for GL_3(F_2)
    intro K
    constructor
    · refine ⟨extPowMod K 2 0, extPowMod K 2 1, rfl, rfl,
              extPowMod_simple K (by decide), extPowMod_simple K (by decide),
              fun h => by have := extPowMod_noniso K (by decide) (by decide) h; omega,
              fun V M hM => gl2_2_simple_classification K V M hM⟩
    · refine ⟨extPowMod K 3 0, extPowMod K 3 1, extPowMod K 3 2, st3Mod K,
              rfl, rfl, rfl,
              fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
              extPowMod_simple K (by decide), extPowMod_simple K (by decide),
              extPowMod_simple K (by decide), st3Mod_simple K,
              fun h => by have := extPowMod_noniso K (by decide) (by decide) h; omega,
              fun h => by have := extPowMod_noniso K (by decide) (by decide) h; omega,
              st3Mod_noniso_ext K 0 (by decide),
              fun h => by have := extPowMod_noniso K (by decide) (by decide) h; omega,
              st3Mod_noniso_ext K 1 (by decide),
              st3Mod_noniso_ext K 2 (by decide)⟩
  · -- Part 4: Frobenius twists for GL_n(K)
    intro K n hn
    refine ⟨fun r => frobTwistMod K n r, ?_, ?_⟩
    · intro r
      exact ⟨rfl, rfl, rfl, frobTwistMod_simple K hn r⟩
    · intro r₁ r₂ hdiff
      exact frobTwistMod_noniso K hn hdiff
  · -- Part 5: Frobenius on F_2 vs F_4
    constructor
    · intro r x
      induction r with
      | zero => rfl
      | succ r ih => dsimp only [frobPow]; rw [ih]; cases x <;> rfl
    · exact ⟨(false, true), fun h => by cases h⟩

end OMA.P_mo_312392

theorem OMA.solution : type_of% @OMA.S_mo_312392.main :=
  OMA.P_mo_312392.main_proof
