import OMAStatements.S_mo_85855

namespace OMA.P_mo_85855

open OMA.S_mo_85855

/-! ### Section 1: Characteristic-2 field arithmetic and list sums -/

private theorem add_zero (K : Char2Field) (x : K.carrier) : K.add x K.zero = x := by
  rw [K.add_comm, K.zero_add]

private theorem add_left_cancel (K : Char2Field) {x y z : K.carrier}
    (h : K.add x y = K.add x z) : y = z := by
  have h1 := congrArg (K.add x) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_self, K.zero_add, K.zero_add] at h1
  exact h1

private theorem add_right_cancel (K : Char2Field) {x y z : K.carrier}
    (h : K.add y x = K.add z x) : y = z := by
  rw [K.add_comm y x, K.add_comm z x] at h
  exact add_left_cancel K h

private theorem eq_of_add_eq_zero (K : Char2Field) {x y : K.carrier}
    (h : K.add x y = K.zero) : x = y := by
  apply add_right_cancel K (x := y)
  rw [h, K.add_self]

private theorem mul_zero (K : Char2Field) (x : K.carrier) : K.mul x K.zero = K.zero := by
  apply add_left_cancel K (x := K.mul x K.zero)
  rw [← K.left_distrib, K.zero_add, add_zero]

private theorem zero_mul (K : Char2Field) (x : K.carrier) : K.mul K.zero x = K.zero := by
  rw [K.mul_comm, mul_zero]

private theorem mul_one (K : Char2Field) (x : K.carrier) : K.mul x K.one = x := by
  rw [K.mul_comm, K.one_mul]

private theorem right_distrib (K : Char2Field) (x y z : K.carrier) :
    K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm z x, K.mul_comm z y]

private theorem inv_mul_cancel (K : Char2Field) {x : K.carrier} (hx : x ≠ K.zero) :
    K.mul (K.inv x) x = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel x hx]

private theorem mul_left_cancel (K : Char2Field) {a x y : K.carrier} (ha : a ≠ K.zero)
    (h : K.mul a x = K.mul a y) : x = y := by
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, ← K.mul_assoc, inv_mul_cancel K ha, K.one_mul, K.one_mul] at h1
  exact h1

private theorem fieldSum_zero (K : Char2Field) {α : Type} (l : List α) :
    fieldSum K l (fun _ => K.zero) = K.zero := by
  induction l with
  | nil => rfl
  | cons _ t ih => dsimp only [fieldSum]; rw [K.zero_add, ih]

private theorem fieldSum_congr (K : Char2Field) {α : Type} {l : List α} {f g : α → K.carrier}
    (h : ∀ x ∈ l, f x = g x) : fieldSum K l f = fieldSum K l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [fieldSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem fieldSum_add (K : Char2Field) {α : Type} (l : List α) (f g : α → K.carrier) :
    fieldSum K l (fun x => K.add (f x) (g x)) = K.add (fieldSum K l f) (fieldSum K l g) := by
  induction l with
  | nil => dsimp only [fieldSum]; rw [K.zero_add]
  | cons a t ih =>
    dsimp only [fieldSum]
    rw [ih, K.add_assoc, K.add_assoc]
    congr 1
    rw [← K.add_assoc (g a), K.add_comm (g a), K.add_assoc]

private theorem fieldSum_mul_left (K : Char2Field) {α : Type} (l : List α) (c : K.carrier)
    (f : α → K.carrier) :
    fieldSum K l (fun x => K.mul c (f x)) = K.mul c (fieldSum K l f) := by
  induction l with
  | nil => dsimp only [fieldSum]; rw [mul_zero]
  | cons a t ih => dsimp only [fieldSum]; rw [ih, K.left_distrib]

private theorem fieldSum_mul_right (K : Char2Field) {α : Type} (l : List α) (c : K.carrier)
    (f : α → K.carrier) :
    fieldSum K l (fun x => K.mul (f x) c) = K.mul (fieldSum K l f) c := by
  induction l with
  | nil => dsimp only [fieldSum]; rw [zero_mul]
  | cons a t ih => dsimp only [fieldSum]; rw [ih, right_distrib]

private theorem fieldSum_append (K : Char2Field) {α : Type} (l₁ l₂ : List α) (f : α → K.carrier) :
    fieldSum K (l₁ ++ l₂) f = K.add (fieldSum K l₁ f) (fieldSum K l₂ f) := by
  induction l₁ with
  | nil => dsimp only [List.nil_append, fieldSum]; rw [K.zero_add]
  | cons a t ih => dsimp only [List.cons_append, fieldSum]; rw [ih, K.add_assoc]

private theorem fieldSum_map (K : Char2Field) {α β : Type} (l : List α) (g : α → β)
    (f : β → K.carrier) :
    fieldSum K (l.map g) f = fieldSum K l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => dsimp only [List.map, fieldSum]; rw [ih]

private theorem fieldSum_swap (K : Char2Field) {α β : Type} (la : List α) (lb : List β)
    (f : α → β → K.carrier) :
    fieldSum K la (fun a => fieldSum K lb (fun b => f a b)) =
      fieldSum K lb (fun b => fieldSum K la (fun a => f a b)) := by
  induction la with
  | nil => dsimp only [fieldSum]; rw [fieldSum_zero]
  | cons a t ih =>
    dsimp only [fieldSum]
    rw [ih, ← fieldSum_add]

private theorem fieldSum_eq_single (K : Char2Field) {α : Type} {l : List α} {a : α}
    (hnd : l.Nodup) (hmem : a ∈ l) {f : α → K.carrier}
    (hzero : ∀ x ∈ l, x ≠ a → f x = K.zero) :
    fieldSum K l f = f a := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    rw [List.nodup_cons] at hnd
    dsimp only [fieldSum]
    rcases List.mem_cons.mp hmem with rfl | ht
    · have ht0 : fieldSum K t f = K.zero := by
        rw [fieldSum_congr K (fun x hx => hzero x (List.mem_cons_of_mem _ hx) (fun heq => hnd.1 (heq ▸ hx)))]
        exact fieldSum_zero K t
      rw [ht0, add_zero]
    · have hb0 : f b = K.zero := hzero b List.mem_cons_self (fun heq => hnd.1 (heq ▸ ht))
      rw [hb0, K.zero_add]
      exact ih hnd.2 ht (fun x hx hne => hzero x (List.mem_cons_of_mem _ hx) hne)

private theorem fieldSum_erase (K : Char2Field) {α : Type} [DecidableEq α] {l : List α} {a : α}
    (hmem : a ∈ l) (f : α → K.carrier) :
    fieldSum K l f = K.add (f a) (fieldSum K (l.erase a) f) := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    dsimp only [fieldSum]
    by_cases hba : b = a
    · subst hba
      rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (by simp [hba])]
      dsimp only [fieldSum]
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact absurd rfl hba
      · rw [ih ht, ← K.add_assoc, K.add_comm (f b) (f a), K.add_assoc]

private theorem fieldSum_nodup_equiv (K : Char2Field) {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (f : α → K.carrier) :
    fieldSum K l₁ f = fieldSum K l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((heq b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l₂ := (heq a).mp List.mem_cons_self
    dsimp only [fieldSum]
    rw [fieldSum_erase K ha2 f]
    congr 1
    apply ih h1.2 (h2.erase a)
    intro x
    constructor
    · intro hxt
      have hxa : x ≠ a := fun h => h1.1 (h ▸ hxt)
      exact (List.mem_erase_of_ne hxa).mpr ((heq x).mp (List.mem_cons_of_mem a hxt))
    · intro hx2
      have hxa : x ≠ a := fun h => by
        subst h
        exact ((List.Nodup.mem_erase_iff h2).mp hx2).1 rfl
      rcases List.mem_cons.mp ((heq x).mpr (List.mem_of_mem_erase hx2)) with rfl | ht
      · exact absurd rfl hxa
      · exact ht

private theorem nodup_map {α β : Type} {l : List α} {f : α → β}
    (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
    exact hl.1 (hinj x a heq ▸ hx)

private theorem fieldSum_bijection (K : Char2Field) {α β : Type} [DecidableEq β]
    {la : List α} {lb : List β} (ha : la.Nodup) (hb : lb.Nodup)
    (φ : α → β) (hcomp_a : ∀ a, a ∈ la) (hcomp_b : ∀ b, b ∈ lb)
    (hinj : ∀ a₁ a₂, φ a₁ = φ a₂ → a₁ = a₂)
    (hsurj : ∀ b, ∃ a, φ a = b) (f : β → K.carrier) :
    fieldSum K la (fun a => f (φ a)) = fieldSum K lb f := by
  rw [← fieldSum_map K la φ f]
  apply fieldSum_nodup_equiv K (nodup_map hinj ha) hb
  intro b
  constructor
  · intro _; exact hcomp_b b
  · intro _
    rcases hsurj b with ⟨a, rfl⟩
    exact List.mem_map_of_mem (hcomp_a a)

/-! ### Section 2: Part 1 — Group structure of `Q_{2^n}`, unique involution, and center -/

private theorem qElem_ext {n : Nat} {x y : QElem n}
    (hi : x.idx.val = y.idx.val) (hb : x.hasB = y.hasB) : x = y := by
  cases x; cases y
  dsimp only at hi hb
  subst hb
  congr 1
  exact Fin.ext hi

private def decEqQElem (n : Nat) : DecidableEq (QElem n) := fun x y =>
  if h : x.idx.val = y.idx.val ∧ x.hasB = y.hasB then
    isTrue (qElem_ext h.1 h.2)
  else
    isFalse (fun heq => h ⟨congrArg (fun z => z.idx.val) heq, congrArg QElem.hasB heq⟩)

private theorem qHalf_eq_two_quarter {n : Nat} (hn : 3 ≤ n) :
    qHalfOrder n = 2 * qQuarterOrder n := by
  dsimp only [qHalfOrder, qQuarterOrder]
  have h1 : n - 1 = (n - 2) + 1 := by omega
  rw [h1, Nat.pow_succ, Nat.mul_comm]

private theorem qQuarter_ge_two {n : Nat} (hn : 3 ≤ n) : 2 ≤ qQuarterOrder n := by
  dsimp only [qQuarterOrder]
  have h1 : 1 ≤ n - 2 := by omega
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) h1

private theorem qHalf_ge_four {n : Nat} (hn : 3 ≤ n) : 4 ≤ qHalfOrder n := by
  have := qHalf_eq_two_quarter hn
  have := qQuarter_ge_two hn
  omega

private theorem qElems_nodup (n : Nat) : (qElems n).Nodup := by
  dsimp only [qElems]
  rw [List.nodup_append]
  refine ⟨nodup_map (fun _ _ h => by cases h; rfl) (List.nodup_finRange _),
          nodup_map (fun _ _ h => by cases h; rfl) (List.nodup_finRange _), ?_⟩
  intro x hx y hy hxy
  subst hxy
  rcases List.mem_map.mp hx with ⟨_, _, h1⟩
  rcases List.mem_map.mp hy with ⟨_, _, h2⟩
  rw [← h1] at h2
  cases h2

private theorem qElems_complete {n : Nat} (g : QElem n) : g ∈ qElems n := by
  dsimp only [qElems]
  rw [List.mem_append]
  cases g with
  | mk i hb =>
    cases hb
    · exact Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem sub_add_mod {m x y : Nat} (hx : x < m) (hy : y < m) :
    (m - (x + y) % m) % m = ((m - x) + (m - y)) % m := by
  by_cases h0 : x + y = 0
  · have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0
    have : (m + m) % m = 0 := by
      rw [show m + m = 2 * m by omega, Nat.mul_mod_left]
    simp [this]
  · by_cases hlt : x + y < m
    · rw [Nat.mod_eq_of_lt hlt]
      have h1 : m - x + (m - y) = (m - (x + y)) + m := by omega
      rw [h1, Nat.add_mod_right]
    · have h1 : (x + y) % m = x + y - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : m - (x + y - m) = (m - x) + (m - y) := by omega
      rw [h2]

private theorem sub_sub_mod {m x y : Nat} (hx : x < m) (hy : y < m) :
    (m - (x + (m - y)) % m) % m = (y + (m - x)) % m := by
  by_cases hlt : x + (m - y) < m
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : m - (x + (m - y)) = y - x := by omega
    have h2 : y + (m - x) = (y - x) + m := by omega
    rw [h1, h2, Nat.add_mod_right]
  · by_cases heq : x + (m - y) = m
    · have hxy : x = y := by omega
      subst hxy
      rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    · have h1 : (x + (m - y)) % m = x - y := by
        have : x + (m - y) = (x - y) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : m - (x - y) = y + (m - x) := by omega
      rw [h2]

private theorem sub_sub_h_mod {m h x y : Nat} (hm : m = 2 * h) (hx : x < m) (hy : y < m) :
    (m - (x + (m - y) + h) % m) % m = (y + (m - x) + h) % m := by
  have h1 : (x + (m - y) + h) % m = ((x + (m - y)) % m + h) % m := (Nat.mod_add_mod _ _ _).symm
  have h2 : ((x + (m - y)) % m) < m := Nat.mod_lt _ (by omega)
  have h3 : h < m := by omega
  rw [h1, sub_add_mod h2 h3]
  have h4 : ((m - (x + (m - y)) % m) + (m - h)) % m =
      ((m - (x + (m - y)) % m) % m + (m - h)) % m := (Nat.mod_add_mod _ _ _).symm
  rw [h4, sub_sub_mod hx hy, Nat.mod_add_mod]
  have hmh : m - h = h := by omega
  rw [hmh]

private theorem qMul_assoc {n : Nat} (hn : 3 ≤ n) (x y z : QElem n) :
    qMul (qMul x y) z = qMul x (qMul y z) := by
  have hm := qHalf_eq_two_quarter hn
  rcases x with ⟨⟨xi, hxi⟩, xb⟩
  rcases y with ⟨⟨yi, hyi⟩, yb⟩
  rcases z with ⟨⟨zi, hzi⟩, zb⟩
  cases xb <;> cases yb <;> cases zb <;> refine qElem_ext ?_ rfl <;> dsimp only [qMul]
  · rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  · rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  · rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  · rw [Nat.add_assoc ((xi + yi) % qHalfOrder n), Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.add_assoc]
  · have hR : (xi + (qHalfOrder n - (yi + zi) % qHalfOrder n)) % qHalfOrder n =
        (xi + ((qHalfOrder n - yi) + (qHalfOrder n - zi))) % qHalfOrder n := by
      rw [← Nat.add_mod_mod, sub_add_mod hyi hzi, Nat.add_mod_mod]
    rw [Nat.mod_add_mod, hR, Nat.add_assoc]
  · have hL : ((xi + (qHalfOrder n - yi)) % qHalfOrder n + (qHalfOrder n - zi) + qQuarterOrder n) % qHalfOrder n =
        (xi + ((qHalfOrder n - yi) + (qHalfOrder n - zi)) + qQuarterOrder n) % qHalfOrder n := by
      rw [Nat.add_assoc ((xi + (qHalfOrder n - yi)) % qHalfOrder n), Nat.mod_add_mod]
      congr 1; omega
    have hR : (xi + (qHalfOrder n - (yi + zi) % qHalfOrder n) + qQuarterOrder n) % qHalfOrder n =
        (xi + ((qHalfOrder n - yi) + (qHalfOrder n - zi)) + qQuarterOrder n) % qHalfOrder n := by
      rw [Nat.add_assoc xi, ← Nat.add_mod_mod,
          ← Nat.mod_add_mod (qHalfOrder n - (yi + zi) % qHalfOrder n),
          sub_add_mod hyi hzi, Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.add_assoc]
    exact hL.trans hR.symm
  · have hL : ((xi + (qHalfOrder n - yi) + qQuarterOrder n) % qHalfOrder n + zi) % qHalfOrder n =
        (xi + (zi + (qHalfOrder n - yi)) + qQuarterOrder n) % qHalfOrder n := by
      rw [Nat.mod_add_mod]; congr 1; omega
    have hR : (xi + (qHalfOrder n - (yi + (qHalfOrder n - zi)) % qHalfOrder n) + qQuarterOrder n) % qHalfOrder n =
        (xi + (zi + (qHalfOrder n - yi)) + qQuarterOrder n) % qHalfOrder n := by
      rw [Nat.add_assoc xi, ← Nat.add_mod_mod,
          ← Nat.mod_add_mod (qHalfOrder n - (yi + (qHalfOrder n - zi)) % qHalfOrder n),
          sub_sub_mod hyi hzi, Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.add_assoc]
    exact hL.trans hR.symm
  · have hR : (xi + (qHalfOrder n - (yi + (qHalfOrder n - zi) + qQuarterOrder n) % qHalfOrder n)) % qHalfOrder n =
        (xi + (zi + (qHalfOrder n - yi) + qQuarterOrder n)) % qHalfOrder n := by
      rw [← Nat.add_mod_mod, sub_sub_h_mod hm hyi hzi, Nat.add_mod_mod]
    rw [Nat.mod_add_mod, hR]; congr 1; omega

private theorem qMul_one {n : Nat} (x : QElem n) : qMul x (qOne n) = x := by
  rcases x with ⟨⟨xi, hxi⟩, xb⟩
  cases xb <;> refine qElem_ext ?_ rfl <;> dsimp only [qMul, qOne]
  · rw [Nat.add_zero, Nat.mod_eq_of_lt hxi]
  · rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hxi]

private theorem qOne_mul {n : Nat} (x : QElem n) : qMul (qOne n) x = x := by
  rcases x with ⟨⟨xi, hxi⟩, xb⟩
  cases xb <;> refine qElem_ext ?_ rfl <;> dsimp only [qMul, qOne]
  · rw [Nat.zero_add, Nat.mod_eq_of_lt hxi]
  · rw [Nat.zero_add, Nat.mod_eq_of_lt hxi]

private theorem qInv_mul {n : Nat} (hn : 3 ≤ n) (x : QElem n) : qMul (qInv x) x = qOne n := by
  have hm := qHalf_eq_two_quarter hn
  rcases x with ⟨⟨xi, hxi⟩, xb⟩
  cases xb <;> refine qElem_ext ?_ rfl <;> dsimp only [qMul, qInv, qOne]
  · rw [Nat.mod_add_mod]
    have : qHalfOrder n - xi + xi = qHalfOrder n := by omega
    rw [this, Nat.mod_self]
  · rw [Nat.add_assoc, Nat.mod_add_mod, ← Nat.add_assoc]
    have : xi + qQuarterOrder n + (qHalfOrder n - xi) + qQuarterOrder n = 2 * qHalfOrder n := by omega
    rw [this, Nat.mul_mod_left]

private theorem qMul_inv {n : Nat} (hn : 3 ≤ n) (x : QElem n) : qMul x (qInv x) = qOne n := by
  have hm := qHalf_eq_two_quarter hn
  rcases x with ⟨⟨xi, hxi⟩, xb⟩
  cases xb <;> refine qElem_ext ?_ rfl <;> dsimp only [qMul, qInv, qOne]
  · rw [Nat.add_mod_mod]
    have : xi + (qHalfOrder n - xi) = qHalfOrder n := by omega
    rw [this, Nat.mod_self]
  · have hlt : (xi + qQuarterOrder n) % qHalfOrder n < qHalfOrder n := Nat.mod_lt _ (by omega)
    have hsub : (xi + (qHalfOrder n - (xi + qQuarterOrder n) % qHalfOrder n) + qQuarterOrder n) % qHalfOrder n =
        (xi + qQuarterOrder n + (qHalfOrder n - (xi + qQuarterOrder n) % qHalfOrder n)) % qHalfOrder n := by
      congr 1; omega
    rw [hsub, ← Nat.mod_add_mod]
    have : (xi + qQuarterOrder n) % qHalfOrder n + (qHalfOrder n - (xi + qQuarterOrder n) % qHalfOrder n) =
        qHalfOrder n := by omega
    rw [this, Nat.mod_self]

private theorem qInv_inv {n : Nat} (hn : 3 ≤ n) (x : QElem n) : qInv (qInv x) = x := by
  have h1 : qMul (qInv (qInv x)) (qInv x) = qOne n := qInv_mul hn (qInv x)
  have h2 := congrArg (fun t => qMul t x) h1
  rw [qMul_assoc hn, qInv_mul hn, qMul_one, qOne_mul] at h2
  exact h2

private theorem qInv_mul_rev {n : Nat} (hn : 3 ≤ n) (x y : QElem n) :
    qInv (qMul x y) = qMul (qInv y) (qInv x) := by
  have h1 : qMul (qMul (qInv y) (qInv x)) (qMul x y) = qOne n := by
    rw [qMul_assoc hn, ← qMul_assoc hn (qInv x) x y, qInv_mul hn, qOne_mul, qInv_mul hn]
  have h2 := congrArg (fun t => qMul t (qInv (qMul x y))) h1
  rw [qMul_assoc hn, qMul_inv hn, qMul_one, qOne_mul] at h2
  exact h2.symm

private theorem qPow_genA {n : Nat} (k : Nat) :
    qPow (qGenA n) k = ⟨⟨k % qHalfOrder n, Nat.mod_lt _ (Nat.two_pow_pos (n - 1))⟩, false⟩ := by
  induction k with
  | zero =>
    apply qElem_ext
    · dsimp only [qPow, qOne]; exact (Nat.zero_mod _).symm
    · rfl
  | succ k ih =>
    dsimp only [qPow]
    rw [ih]
    apply qElem_ext
    · dsimp only [qMul, qGenA]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
    · rfl

private theorem part1 {n : Nat} (hn : 3 ≤ n) :
    (∀ x y z : QElem n, qMul (qMul x y) z = qMul x (qMul y z)) ∧
    (∀ x : QElem n, qMul (qOne n) x = x ∧ qMul x (qOne n) = x) ∧
    (∀ x : QElem n, qMul (qInv x) x = qOne n ∧ qMul x (qInv x) = qOne n) ∧
    qPow (qGenA n) (qHalfOrder n) = qOne n ∧
    qMul (qGenB n) (qGenB n) = qCentralZ n ∧
    qCentralZ n = qPow (qGenA n) (qQuarterOrder n) ∧
    qMul (qMul (qGenB n) (qGenA n)) (qInv (qGenB n)) = qInv (qGenA n) ∧
    (∀ g : QElem n, (qMul g g = qOne n ∧ g ≠ qOne n) ↔ g = qCentralZ n) ∧
    (∀ g : QElem n, (∀ x : QElem n, qMul g x = qMul x g) ↔ (g = qOne n ∨ g = qCentralZ n)) := by
  have hm := qHalf_eq_two_quarter hn
  have hq := qQuarter_ge_two hn
  have hm4 := qHalf_ge_four hn
  refine ⟨qMul_assoc hn, fun x => ⟨qOne_mul x, qMul_one x⟩, fun x => ⟨qInv_mul hn x, qMul_inv hn x⟩,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qPow_genA]; apply qElem_ext; exact Nat.mod_self _; rfl
  · apply qElem_ext
    · dsimp only [qMul, qGenB, qCentralZ]
      rw [Nat.sub_zero, Nat.zero_add, Nat.add_comm, Nat.add_mod_right]
    · rfl
  · rw [qPow_genA]; rfl
  · refine qElem_ext ?_ rfl
    dsimp only [qMul, qGenB, qGenA, qInv]
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < qHalfOrder n),
        Nat.zero_add, Nat.mod_eq_of_lt (by omega : qHalfOrder n - 1 < qHalfOrder n),
        Nat.mod_eq_of_lt (by omega : qQuarterOrder n < qHalfOrder n)]
    have h1 : qHalfOrder n - 1 + (qHalfOrder n - qQuarterOrder n) + qQuarterOrder n =
        (qHalfOrder n - 1) + qHalfOrder n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · intro g
    constructor
    · rintro ⟨hsq, hne⟩
      rcases g with ⟨⟨gi, hgi⟩, gb⟩
      cases gb
      · have h0 : (gi + gi) % qHalfOrder n = 0 := congrArg (fun t => t.idx.val) hsq
        have hgi0 : gi ≠ 0 := fun h => hne (qElem_ext h rfl)
        have hgi_eq : gi = qQuarterOrder n := by
          by_cases hlt : gi + gi < qHalfOrder n
          · rw [Nat.mod_eq_of_lt hlt] at h0; omega
          · have h2 : (gi + gi) % qHalfOrder n = gi + gi - qHalfOrder n := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h2] at h0; omega
        apply qElem_ext
        · dsimp only [qCentralZ]; rw [Nat.mod_eq_of_lt (by omega)]; exact hgi_eq
        · rfl
      · have h0 : (gi + (qHalfOrder n - gi) + qQuarterOrder n) % qHalfOrder n = 0 :=
          congrArg (fun t => t.idx.val) hsq
        have h1 : gi + (qHalfOrder n - gi) + qQuarterOrder n = qQuarterOrder n + qHalfOrder n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
        omega
    · rintro rfl
      constructor
      · apply qElem_ext
        · dsimp only [qMul, qCentralZ, qOne]
          rw [Nat.mod_eq_of_lt (by omega : qQuarterOrder n < qHalfOrder n)]
          have : qQuarterOrder n + qQuarterOrder n = qHalfOrder n := by omega
          rw [this, Nat.mod_self]
        · rfl
      · intro heq
        have h0 := congrArg (fun t => t.idx.val) heq
        dsimp only [qCentralZ, qOne] at h0
        rw [Nat.mod_eq_of_lt (by omega)] at h0
        omega
  · intro g
    constructor
    · intro hcomm
      rcases g with ⟨⟨gi, hgi⟩, gb⟩
      cases gb
      · have hb := congrArg (fun t => t.idx.val) (hcomm (qGenB n))
        dsimp only [qMul, qGenB] at hb
        rw [Nat.add_zero, Nat.zero_add, Nat.mod_eq_of_lt hgi] at hb
        by_cases h0 : gi = 0
        · exact Or.inl (qElem_ext h0 rfl)
        · rw [Nat.mod_eq_of_lt (by omega : qHalfOrder n - gi < qHalfOrder n)] at hb
          have hgi_eq : gi = qQuarterOrder n := by omega
          exact Or.inr (qElem_ext (by dsimp only [qCentralZ]; rw [Nat.mod_eq_of_lt (by omega)]; exact hgi_eq) rfl)
      · have ha := congrArg (fun t => t.idx.val) (hcomm (qGenA n))
        dsimp only [qMul, qGenA] at ha
        rw [Nat.mod_eq_of_lt (by omega : 1 < qHalfOrder n)] at ha
        have hdiff : (gi + (qHalfOrder n - 1)) % qHalfOrder n = (1 + gi) % qHalfOrder n := ha
        by_cases h0 : gi = 0
        · subst h0
          rw [Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hdiff
          omega
        · have hL : (gi + (qHalfOrder n - 1)) % qHalfOrder n = gi - 1 := by
            have : gi + (qHalfOrder n - 1) = (gi - 1) + qHalfOrder n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hL] at hdiff
          by_cases htop : 1 + gi < qHalfOrder n
          · rw [Nat.mod_eq_of_lt htop] at hdiff; omega
          · have hR : (1 + gi) % qHalfOrder n = 0 := by
              have : 1 + gi = qHalfOrder n := by omega
              rw [this, Nat.mod_self]
            rw [hR] at hdiff; omega
    · rintro (rfl | rfl)
      · intro x; rw [qOne_mul, qMul_one]
      · intro x
        rcases x with ⟨⟨xi, hxi⟩, xb⟩
        cases xb <;> refine qElem_ext ?_ rfl <;> dsimp only [qMul, qCentralZ]
        · rw [Nat.add_comm]
        · rw [Nat.mod_eq_of_lt (by omega : qQuarterOrder n < qHalfOrder n)]
          have : qQuarterOrder n + xi = xi + (qHalfOrder n - qQuarterOrder n) := by omega
          rw [this]

/-! ### Section 3: Part 2 — Group algebra `K[Q_{2^n}]`, nilpotent augmentation ideal, locality, symmetric socle -/

private theorem algAdd_assoc (K : Char2Field) {n : Nat} (r s t : QAlg K n) :
    algAdd K (algAdd K r s) t = algAdd K r (algAdd K s t) :=
  funext fun g => K.add_assoc (r g) (s g) (t g)

private theorem algAdd_comm (K : Char2Field) {n : Nat} (r s : QAlg K n) :
    algAdd K r s = algAdd K s r :=
  funext fun g => K.add_comm (r g) (s g)

private theorem algZero_add (K : Char2Field) {n : Nat} (r : QAlg K n) :
    algAdd K (algZero K n) r = r :=
  funext fun g => K.zero_add (r g)

private theorem algAdd_zero (K : Char2Field) {n : Nat} (r : QAlg K n) :
    algAdd K r (algZero K n) = r :=
  funext fun g => add_zero K (r g)

private theorem algAdd_self (K : Char2Field) {n : Nat} (r : QAlg K n) :
    algAdd K r r = algZero K n :=
  funext fun g => K.add_self (r g)

private theorem algAdd_left_cancel (K : Char2Field) {n : Nat} {r s t : QAlg K n}
    (h : algAdd K r s = algAdd K r t) : s = t :=
  funext fun g => add_left_cancel K (congrFun h g)

private theorem algEq_of_add_eq_zero (K : Char2Field) {n : Nat} {r s : QAlg K n}
    (h : algAdd K r s = algZero K n) : r = s :=
  funext fun g => eq_of_add_eq_zero K (congrFun h g)

private theorem algMul_zero (K : Char2Field) {n : Nat} (r : QAlg K n) :
    algMul K r (algZero K n) = algZero K n := by
  funext g
  dsimp only [algMul, algZero]
  rw [fieldSum_congr K (fun x _ => mul_zero K (r x)), fieldSum_zero]

private theorem algZero_mul (K : Char2Field) {n : Nat} (r : QAlg K n) :
    algMul K (algZero K n) r = algZero K n := by
  funext g
  dsimp only [algMul, algZero]
  rw [fieldSum_congr K (fun x _ => zero_mul K _), fieldSum_zero]

private theorem algMul_add (K : Char2Field) {n : Nat} (r s t : QAlg K n) :
    algMul K r (algAdd K s t) = algAdd K (algMul K r s) (algMul K r t) := by
  funext g
  dsimp only [algMul, algAdd]
  rw [fieldSum_congr K (fun x _ => K.left_distrib _ _ _), fieldSum_add]

private theorem algAdd_mul (K : Char2Field) {n : Nat} (r s t : QAlg K n) :
    algMul K (algAdd K r s) t = algAdd K (algMul K r t) (algMul K s t) := by
  funext g
  dsimp only [algMul, algAdd]
  rw [fieldSum_congr K (fun x _ => right_distrib K _ _ _), fieldSum_add]

private theorem algSmul_mul_left (K : Char2Field) {n : Nat} (c : K.carrier) (r s : QAlg K n) :
    algMul K (algSmul K c r) s = algSmul K c (algMul K r s) := by
  funext g
  dsimp only [algMul, algSmul]
  rw [fieldSum_congr K (fun x _ => K.mul_assoc c (r x) _), fieldSum_mul_left]

private theorem algSmul_mul_right (K : Char2Field) {n : Nat} (c : K.carrier) (r s : QAlg K n) :
    algMul K r (algSmul K c s) = algSmul K c (algMul K r s) := by
  funext g
  dsimp only [algMul, algSmul]
  rw [fieldSum_congr K (fun x _ => by rw [← K.mul_assoc, K.mul_comm (r x) c, K.mul_assoc]), fieldSum_mul_left]

private theorem algSmul_add (K : Char2Field) {n : Nat} (c : K.carrier) (r s : QAlg K n) :
    algSmul K c (algAdd K r s) = algAdd K (algSmul K c r) (algSmul K c s) :=
  funext fun g => K.left_distrib c (r g) (s g)

private theorem algSmul_smul (K : Char2Field) {n : Nat} (c d : K.carrier) (r : QAlg K n) :
    algSmul K c (algSmul K d r) = algSmul K (K.mul c d) r :=
  funext fun g => (K.mul_assoc c d (r g)).symm

private theorem algSmul_one (K : Char2Field) {n : Nat} (r : QAlg K n) :
    algSmul K K.one r = r :=
  funext fun g => K.one_mul (r g)

private theorem algSmul_zero (K : Char2Field) {n : Nat} (r : QAlg K n) :
    algSmul K K.zero r = algZero K n :=
  funext fun g => zero_mul K (r g)

private theorem algBasis_self (K : Char2Field) {n : Nat} (g : QElem n) :
    algBasis K g g = K.one := by
  dsimp only [algBasis]; rw [if_pos ⟨rfl, rfl⟩]

private theorem algBasis_ne (K : Char2Field) {n : Nat} {g x : QElem n} (h : x ≠ g) :
    algBasis K g x = K.zero := by
  dsimp only [algBasis]
  rw [if_neg (fun hp => h (qElem_ext hp.1 hp.2))]

private theorem algMul_basis_left (K : Char2Field) {n : Nat} (g : QElem n) (r : QAlg K n) :
    algMul K (algBasis K g) r = fun x => r (qMul (qInv g) x) := by
  funext x
  dsimp only [algMul]
  rw [fieldSum_eq_single K (qElems_nodup n) (qElems_complete g)]
  · rw [algBasis_self, K.one_mul]
  · intro y _ hne
    rw [algBasis_ne K hne, zero_mul]

private theorem algMul_basis_right (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r : QAlg K n) (g : QElem n) :
    algMul K r (algBasis K g) = fun x => r (qMul x (qInv g)) := by
  funext x
  dsimp only [algMul]
  rw [fieldSum_eq_single K (qElems_nodup n) (qElems_complete (qMul x (qInv g)))]
  · have h1 : qMul (qInv (qMul x (qInv g))) x = g := by
      rw [qInv_mul_rev hn, qInv_inv hn, qMul_assoc hn, qInv_mul hn, qMul_one]
    rw [h1, algBasis_self, mul_one]
  · intro y _ hne
    have hne2 : qMul (qInv y) x ≠ g := by
      intro heq
      apply hne
      have h1 := congrArg (fun t => qMul y (qMul t (qInv g))) heq
      rw [← qMul_assoc hn, ← qMul_assoc hn, qMul_inv hn, qOne_mul] at h1
      rw [qMul_inv hn, qMul_one] at h1
      exact h1.symm
    rw [algBasis_ne K hne2, mul_zero]

private theorem algBasis_mul (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (g h : QElem n) :
    algMul K (algBasis K g) (algBasis K h) = algBasis K (qMul g h) := by
  rw [algMul_basis_left]
  funext x
  let _ : DecidableEq (QElem n) := decEqQElem n
  by_cases hx : x = qMul g h
  · subst hx
    rw [← qMul_assoc hn, qInv_mul hn, qOne_mul, algBasis_self, algBasis_self]
  · have hne : qMul (qInv g) x ≠ h := by
      intro heq
      apply hx
      have h1 := congrArg (qMul g) heq
      rw [← qMul_assoc hn, qMul_inv hn, qOne_mul] at h1
      exact h1
    rw [algBasis_ne K hne, algBasis_ne K hx]

private theorem algOne_mul (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r : QAlg K n) :
    algMul K (algOne K n) r = r := by
  dsimp only [algOne]
  rw [algMul_basis_left]
  funext x
  have hinv : qInv (qOne n) = qOne n := by
    have := qMul_inv hn (qOne n)
    rw [qOne_mul] at this
    exact this
  rw [hinv, qOne_mul]

private theorem algMul_one (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r : QAlg K n) :
    algMul K r (algOne K n) = r := by
  dsimp only [algOne]
  rw [algMul_basis_right K hn]
  funext x
  have hinv : qInv (qOne n) = qOne n := by
    have := qMul_inv hn (qOne n)
    rw [qOne_mul] at this
    exact this
  rw [hinv, qMul_one]

private theorem algMul_assoc (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r s t : QAlg K n) :
    algMul K (algMul K r s) t = algMul K r (algMul K s t) := by
  let _ : DecidableEq (QElem n) := decEqQElem n
  funext g
  dsimp only [algMul]
  rw [fieldSum_congr K (fun x _ => (fieldSum_mul_right K (qElems n) _ _).symm)]
  rw [fieldSum_swap]
  apply fieldSum_congr
  intro y _
  rw [fieldSum_congr K (fun x _ => K.mul_assoc (r y) _ _), fieldSum_mul_left]
  congr 1
  have hbij := fieldSum_bijection K (qElems_nodup n) (qElems_nodup n)
    (fun x => qMul (qInv y) x) qElems_complete qElems_complete
    (fun x₁ x₂ heq => by
      have h1 := congrArg (qMul y) heq
      rw [← qMul_assoc hn, ← qMul_assoc hn, qMul_inv hn, qOne_mul, qOne_mul] at h1
      exact h1)
    (fun z => ⟨qMul y z, by rw [← qMul_assoc hn, qInv_mul hn, qOne_mul]⟩)
    (fun z => K.mul (s z) (t (qMul (qInv z) (qMul (qInv y) g))))
  rw [← hbij]
  apply fieldSum_congr
  intro x _
  congr 2
  rw [qInv_mul_rev hn, qInv_inv hn, qMul_assoc hn, ← qMul_assoc hn y (qInv y) g, qMul_inv hn, qOne_mul]

private theorem algAug_zero (K : Char2Field) (n : Nat) :
    algAug K (algZero K n) = K.zero :=
  fieldSum_zero K (qElems n)

private theorem algAug_one (K : Char2Field) (n : Nat) :
    algAug K (algOne K n) = K.one := by
  dsimp only [algAug, algOne]
  rw [fieldSum_eq_single K (qElems_nodup n) (qElems_complete (qOne n))]
  · exact algBasis_self K _
  · intro x _ hne; exact algBasis_ne K hne

private theorem algAug_basis (K : Char2Field) {n : Nat} (g : QElem n) :
    algAug K (algBasis K g) = K.one := by
  dsimp only [algAug]
  rw [fieldSum_eq_single K (qElems_nodup n) (qElems_complete g)]
  · exact algBasis_self K _
  · intro x _ hne; exact algBasis_ne K hne

private theorem algAug_add (K : Char2Field) {n : Nat} (r s : QAlg K n) :
    algAug K (algAdd K r s) = K.add (algAug K r) (algAug K s) :=
  fieldSum_add K (qElems n) r s

private theorem algAug_smul (K : Char2Field) {n : Nat} (c : K.carrier) (r : QAlg K n) :
    algAug K (algSmul K c r) = K.mul c (algAug K r) :=
  fieldSum_mul_left K (qElems n) c r

private theorem algAug_mul (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r s : QAlg K n) :
    algAug K (algMul K r s) = K.mul (algAug K r) (algAug K s) := by
  let _ : DecidableEq (QElem n) := decEqQElem n
  change fieldSum K (qElems n) (fun g => fieldSum K (qElems n) (fun x => K.mul (r x) (s (qMul (qInv x) g)))) =
      K.mul (fieldSum K (qElems n) r) (fieldSum K (qElems n) s)
  rw [fieldSum_swap]
  rw [← fieldSum_mul_right]
  apply fieldSum_congr
  intro x _
  rw [fieldSum_mul_left]
  congr 1
  exact fieldSum_bijection K (qElems_nodup n) (qElems_nodup n)
    (fun g => qMul (qInv x) g) qElems_complete qElems_complete
    (fun g₁ g₂ heq => by
      have h1 := congrArg (qMul x) heq
      rw [← qMul_assoc hn, ← qMul_assoc hn, qMul_inv hn, qOne_mul, qOne_mul] at h1
      exact h1)
    (fun z => ⟨qMul x z, by rw [← qMul_assoc hn, qInv_mul hn, qOne_mul]⟩) s

private theorem algPow_add (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r : QAlg K n) (a b : Nat) :
    algPow K r (a + b) = algMul K (algPow K r a) (algPow K r b) := by
  induction a with
  | zero => rw [Nat.zero_add]; dsimp only [algPow]; rw [algOne_mul K hn]
  | succ a ih =>
    rw [Nat.succ_add]
    dsimp only [algPow]
    rw [ih, algMul_assoc K hn]

private theorem algPow_mul (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r : QAlg K n) (a b : Nat) :
    algPow K r (a * b) = algPow K (algPow K r a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.mul_succ, Nat.add_comm, algPow_add K hn, ih]
    rfl

private theorem algPow_basis (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (g : QElem n) (k : Nat) :
    algPow K (algBasis K g) k = algBasis K (qPow g k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [algPow, qPow]
    rw [ih, algBasis_mul K hn]

private theorem algPow_add_two_pow (K : Char2Field) {n : Nat} (hn : 3 ≤ n)
    {r s : QAlg K n} (hcomm : algMul K r s = algMul K s r) :
    ∀ k : Nat, algPow K (algAdd K r s) (2 ^ k) = algAdd K (algPow K r (2 ^ k)) (algPow K s (2 ^ k))
  | 0 => by
    dsimp only [Nat.pow_zero, algPow]
    rw [algMul_one K hn, algMul_one K hn, algMul_one K hn]
  | k + 1 => by
    have hcomm_r : ∀ j, algMul K r (algPow K s j) = algMul K (algPow K s j) r := by
      intro j; induction j with
      | zero => dsimp only [algPow]; rw [algMul_one K hn, algOne_mul K hn]
      | succ j ih =>
        dsimp only [algPow]
        rw [← algMul_assoc K hn, hcomm, algMul_assoc K hn, ih, ← algMul_assoc K hn]
    have hcomm_ab : ∀ a b, algMul K (algPow K r a) (algPow K s b) = algMul K (algPow K s b) (algPow K r a) := by
      intro a b; induction a with
      | zero => dsimp only [algPow]; rw [algOne_mul K hn, algMul_one K hn]
      | succ a iha =>
        dsimp only [algPow]
        rw [algMul_assoc K hn, iha, ← algMul_assoc K hn, hcomm_r b, algMul_assoc K hn]
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hpow2, algPow_add K hn, algPow_add K hn, algPow_add K hn, algPow_add_two_pow K hn hcomm k]
    rw [algAdd_mul, algMul_add, algMul_add, hcomm_ab (2 ^ k) (2 ^ k)]
    rw [algAdd_assoc, ← algAdd_assoc K (algMul K (algPow K s (2 ^ k)) (algPow K r (2 ^ k))),
        algAdd_self, algZero_add]

private theorem algGenX_pow_half (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algPow K (algGenX K n) (qHalfOrder n) = algZero K n := by
  have h1 : algPow K (algGenX K n) (qHalfOrder n) =
      algAdd K (algPow K (algBasis K (qGenA n)) (qHalfOrder n)) (algPow K (algOne K n) (qHalfOrder n)) :=
    algPow_add_two_pow K hn (by rw [algMul_one K hn, algOne_mul K hn]) (n - 1)
  rw [h1, algPow_basis K hn, (part1 hn).2.2.2.1]
  have hone : ∀ k, algPow K (algOne K n) k = algOne K n := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [algPow]; rw [algOne_mul K hn, ih]
  rw [hone]
  exact algAdd_self K (algOne K n)

private theorem algGenY_sq (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algPow K (algGenY K n) 2 = algPow K (algGenX K n) (qQuarterOrder n) := by
  have h1 : algPow K (algGenY K n) 2 =
      algAdd K (algPow K (algBasis K (qGenB n)) 2) (algPow K (algOne K n) 2) :=
    algPow_add_two_pow K hn (by rw [algMul_one K hn, algOne_mul K hn]) 1
  have h2 : algPow K (algGenX K n) (qQuarterOrder n) =
      algAdd K (algPow K (algBasis K (qGenA n)) (qQuarterOrder n)) (algPow K (algOne K n) (qQuarterOrder n)) :=
    algPow_add_two_pow K hn (by rw [algMul_one K hn, algOne_mul K hn]) (n - 2)
  have hone : ∀ k, algPow K (algOne K n) k = algOne K n := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [algPow]; rw [algOne_mul K hn, ih]
  rw [h1, h2, hone, hone, algPow_basis K hn, algPow_basis K hn]
  have hb2 : qPow (qGenB n) 2 = qCentralZ n := by
    dsimp only [qPow]; rw [qMul_one, (part1 hn).2.2.2.2.1]
  rw [hb2, (part1 hn).2.2.2.2.2.1]

private theorem algGenY_pow_four (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algPow K (algGenY K n) 4 = algZero K n := by
  have h4 : 4 = 2 * 2 := rfl
  rw [h4, algPow_mul K hn, algGenY_sq K hn, ← algPow_mul K hn]
  have hm : qQuarterOrder n * 2 = qHalfOrder n := by
    have := qHalf_eq_two_quarter hn; omega
  rw [hm, algGenX_pow_half K hn]

-- Coset sums and explicit division by `X = a + 1`
private def aCosetSum (K : Char2Field) {n : Nat} (r : QAlg K n) (hb : Bool) : K.carrier :=
  fieldSum K (List.finRange (qHalfOrder n)) (fun i => r ⟨i, hb⟩)

private theorem algAug_eq_aCosetSum (K : Char2Field) {n : Nat} (r : QAlg K n) :
    algAug K r = K.add (aCosetSum K r false) (aCosetSum K r true) := by
  dsimp only [algAug, qElems, aCosetSum]
  rw [fieldSum_append, fieldSum_map, fieldSum_map]

private def prefixSumA (K : Char2Field) {n : Nat} (r : QAlg K n) (hb : Bool) : Nat → K.carrier
  | 0 => K.zero
  | k + 1 =>
    if hk : k < qHalfOrder n then
      K.add (prefixSumA K r hb k) (r ⟨⟨k, hk⟩, hb⟩)
    else prefixSumA K r hb k

private theorem algMul_genX_apply (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r : QAlg K n) (g : QElem n) :
    algMul K r (algGenX K n) g =
      K.add (r (qMul g (qInv (qGenA n)))) (r g) := by
  dsimp only [algGenX]
  rw [algMul_add, algMul_basis_right K hn, algMul_one K hn]
  rfl

private theorem aCosetSum_mul_genX (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r : QAlg K n) (hb : Bool) :
    aCosetSum K (algMul K r (algGenX K n)) hb = K.zero := by
  dsimp only [aCosetSum]
  rw [fieldSum_congr K (fun i _ => algMul_genX_apply K hn r ⟨i, hb⟩), fieldSum_add]
  have hbij : fieldSum K (List.finRange (qHalfOrder n)) (fun i => r (qMul ⟨i, hb⟩ (qInv (qGenA n)))) =
      fieldSum K (List.finRange (qHalfOrder n)) (fun i => r ⟨i, hb⟩) := by
    let φ : Fin (qHalfOrder n) → Fin (qHalfOrder n) := fun i => (qMul ⟨i, hb⟩ (qInv (qGenA n))).idx
    have hq : ∀ i : Fin (qHalfOrder n), qMul ⟨i, hb⟩ (qInv (qGenA n)) = ⟨φ i, hb⟩ := fun i => by
      cases hb <;> rfl
    rw [fieldSum_congr K (fun i _ => by rw [hq i])]
    exact fieldSum_bijection K (List.nodup_finRange _) (List.nodup_finRange _) φ
      List.mem_finRange List.mem_finRange
      (fun i₁ i₂ heq => by
        have h1 : qMul ⟨i₁, hb⟩ (qInv (qGenA n)) = qMul ⟨i₂, hb⟩ (qInv (qGenA n)) :=
          qElem_ext (congrArg Fin.val heq) (by cases hb <;> rfl)
        have h2 := congrArg (fun t => qMul t (qGenA n)) h1
        rw [qMul_assoc hn, qMul_assoc hn, qInv_mul hn, qMul_one, qMul_one] at h2
        exact Fin.ext (congrArg (fun t => t.idx.val) h2))
      (fun j => ⟨(qMul ⟨j, hb⟩ (qGenA n)).idx, by
        have h1 : qMul ⟨(qMul ⟨j, hb⟩ (qGenA n)).idx, hb⟩ (qInv (qGenA n)) = ⟨j, hb⟩ := by
          have hb_eq : (qMul ⟨j, hb⟩ (qGenA n)).hasB = hb := by cases hb <;> rfl
          have h2 : (⟨(qMul ⟨j, hb⟩ (qGenA n)).idx, hb⟩ : QElem n) = qMul ⟨j, hb⟩ (qGenA n) :=
            qElem_ext rfl hb_eq.symm
          rw [h2, qMul_assoc hn, qMul_inv hn, qMul_one]
        exact Fin.ext (congrArg (fun t => t.idx.val) h1)⟩)
      (fun i => r ⟨i, hb⟩)
  rw [hbij, K.add_self]

private theorem prefixSumA_full (K : Char2Field) {n : Nat} (r : QAlg K n) (hb : Bool) :
    prefixSumA K r hb (qHalfOrder n) = aCosetSum K r hb := by
  have hgen : ∀ k (hk : k ≤ qHalfOrder n),
      prefixSumA K r hb k =
        fieldSum K ((List.finRange (qHalfOrder n)).take k) (fun i => r ⟨i, hb⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hlt : k < qHalfOrder n := by omega
      dsimp only [prefixSumA]
      rw [dif_pos hlt, ih (by omega)]
      have htake : (List.finRange (qHalfOrder n)).take (k + 1) =
          (List.finRange (qHalfOrder n)).take k ++ [⟨k, hlt⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          by_cases hik : i < k
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
          · have heq : i = k := by simp at h1; omega
            subst heq
            rw [List.getElem_take, List.getElem_finRange, List.getElem_append_right (by simp; omega)]
            apply Fin.ext
            simp [Nat.min_eq_left (Nat.le_of_lt hlt)]
      rw [htake, fieldSum_append]
      dsimp only [fieldSum]
      rw [add_zero]
  rw [hgen (qHalfOrder n) (Nat.le_refl _)]
  have hfull : (List.finRange (qHalfOrder n)).take (qHalfOrder n) = List.finRange (qHalfOrder n) := by
    rw [List.take_of_length_le (by simp)]
  rw [hfull]; rfl

private theorem qMul_inv_genA_false {n : Nat} (hn : 3 ≤ n) (i : Fin (qHalfOrder n)) :
    (qMul ⟨i, false⟩ (qInv (qGenA n))).idx.val =
      if i.val = 0 then qHalfOrder n - 1 else i.val - 1 := by
  have hm4 := qHalf_ge_four hn
  have hi := i.isLt
  dsimp only [qMul, qInv, qGenA]
  rw [Nat.mod_eq_of_lt (by omega : 1 < qHalfOrder n),
      Nat.mod_eq_of_lt (by omega : qHalfOrder n - 1 < qHalfOrder n)]
  by_cases h0 : i.val = 0
  · rw [if_pos h0, h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h0]
    have : i.val + (qHalfOrder n - 1) = (i.val - 1) + qHalfOrder n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem qMul_inv_genA_true {n : Nat} (hn : 3 ≤ n) (i : Fin (qHalfOrder n)) :
    (qMul ⟨i, true⟩ (qInv (qGenA n))).idx.val =
      if i.val + 1 = qHalfOrder n then 0 else i.val + 1 := by
  have hm4 := qHalf_ge_four hn
  have hi := i.isLt
  dsimp only [qMul, qInv, qGenA]
  rw [Nat.mod_eq_of_lt (by omega : 1 < qHalfOrder n),
      Nat.mod_eq_of_lt (by omega : qHalfOrder n - 1 < qHalfOrder n)]
  have hsub : qHalfOrder n - (qHalfOrder n - 1) = 1 := by omega
  rw [hsub]
  by_cases htop : i.val + 1 = qHalfOrder n
  · rw [if_pos htop, htop, Nat.mod_self]
  · rw [if_neg htop, Nat.mod_eq_of_lt (by omega)]

/-- Explicit division by `X = a + 1` on the right. -/
private theorem decomp_mod_genX (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r : QAlg K n) :
    ∃ v : QAlg K n,
      r = algAdd K
            (algAdd K (algSmul K (aCosetSum K r false) (algOne K n))
                      (algSmul K (aCosetSum K r true) (algBasis K (qGenB n))))
            (algMul K v (algGenX K n)) := by
  have hm4 := qHalf_ge_four hn
  let c0 := aCosetSum K r false
  let c1 := aCosetSum K r true
  let v : QAlg K n := fun g =>
    match g.hasB with
    | false => prefixSumA K r false (g.idx.val + 1)
    | true  => if g.idx.val = 0 then K.zero else K.add c1 (prefixSumA K r true g.idx.val)
  refine ⟨v, funext fun g => ?_⟩
  change r g = K.add (K.add (K.mul c0 (algOne K n g)) (K.mul c1 (algBasis K (qGenB n) g)))
                     (algMul K v (algGenX K n) g)
  rw [algMul_genX_apply K hn]
  rcases g with ⟨i, hb⟩
  have hi := i.isLt
  cases hb
  · have hnb : algBasis K (qGenB n) ⟨i, false⟩ = K.zero := algBasis_ne K (fun h => by cases h)
    rw [hnb, mul_zero, add_zero]
    have hq : qMul ⟨i, false⟩ (qInv (qGenA n)) =
        ⟨⟨if i.val = 0 then qHalfOrder n - 1 else i.val - 1, by split <;> omega⟩, false⟩ :=
      qElem_ext (qMul_inv_genA_false hn i) rfl
    rw [hq]
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      have hone : algOne K n ⟨i, false⟩ = K.one := by
        rw [hi0]; exact algBasis_self K (qOne n)
      rw [hone, mul_one]
      dsimp only [v]
      rw [if_pos h0, h0]
      have hm1 : qHalfOrder n - 1 + 1 = qHalfOrder n := by omega
      rw [hm1, prefixSumA_full]
      dsimp only [prefixSumA]
      rw [dif_pos (by omega : 0 < qHalfOrder n), K.zero_add, ← K.add_assoc, K.add_self, K.zero_add]
      congr 1; exact qElem_ext h0 rfl
    · have hone : algOne K n ⟨i, false⟩ = K.zero :=
        algBasis_ne K (fun h => h0 (congrArg (fun t => t.idx.val) h))
      rw [hone, mul_zero, K.zero_add]
      dsimp only [v]
      rw [if_neg h0]
      have hpred : i.val - 1 + 1 = i.val := by omega
      rw [hpred]
      dsimp only [prefixSumA]
      rw [dif_pos hi, ← K.add_assoc, K.add_self, K.zero_add]
  · have hno : algOne K n ⟨i, true⟩ = K.zero := algBasis_ne K (fun h => by cases h)
    rw [hno, mul_zero, K.zero_add]
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      have hgb : algBasis K (qGenB n) ⟨i, true⟩ = K.one := by
        rw [hi0]; exact algBasis_self K (qGenB n)
      rw [hgb, mul_one]
      have hq : qMul ⟨i, true⟩ (qInv (qGenA n)) = ⟨⟨1, by omega⟩, true⟩ := by
        refine qElem_ext ?_ rfl
        rw [qMul_inv_genA_true hn i, if_neg (by omega)]
        dsimp only; omega
      rw [hq]
      dsimp only [v]
      rw [if_neg (by omega : ¬(1 = 0)), if_pos h0, add_zero]
      dsimp only [prefixSumA]
      rw [dif_pos (by omega : 0 < qHalfOrder n), K.zero_add, ← K.add_assoc, K.add_self, K.zero_add]
      congr 1; exact qElem_ext h0 rfl
    · have hgb : algBasis K (qGenB n) ⟨i, true⟩ = K.zero :=
        algBasis_ne K (fun h => h0 (congrArg (fun t => t.idx.val) h))
      rw [hgb, mul_zero, K.zero_add]
      by_cases htop : i.val + 1 = qHalfOrder n
      · have hq : qMul ⟨i, true⟩ (qInv (qGenA n)) = ⟨⟨0, by omega⟩, true⟩ := by
          refine qElem_ext ?_ rfl
          rw [qMul_inv_genA_true hn i, if_pos htop]
        rw [hq]
        dsimp only [v]
        rw [if_pos rfl, if_neg h0, K.zero_add]
        have hfull : c1 = prefixSumA K r true (i.val + 1) := by rw [htop, prefixSumA_full]
        rw [hfull]
        dsimp only [prefixSumA]
        rw [dif_pos hi, K.add_comm (prefixSumA K r true i.val) (r ⟨i, true⟩),
            K.add_assoc, K.add_self, add_zero]
      · have hq : qMul ⟨i, true⟩ (qInv (qGenA n)) = ⟨⟨i.val + 1, by omega⟩, true⟩ := by
          refine qElem_ext ?_ rfl
          rw [qMul_inv_genA_true hn i, if_neg htop]
        rw [hq]
        dsimp only [v]
        rw [if_neg (by omega : ¬(i.val + 1 = 0)), if_neg h0]
        dsimp only [prefixSumA]
        rw [dif_pos hi]
        have h4 : ∀ a b c d : K.carrier,
            K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := fun a b c d => by
          rw [K.add_assoc, K.add_assoc]; congr 1
          rw [← K.add_assoc b, K.add_comm b c, K.add_assoc]
        rw [h4, K.add_self, K.zero_add, K.add_comm (prefixSumA K r true i.val) (r ⟨i, true⟩),
            K.add_assoc, K.add_self, add_zero]

/-- Two-sided ideal property of `X = a + 1`: `R * X ⊆ X * R` (via `b X = X a⁻¹ b`). -/
private theorem mul_genX_comm_left (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (s : QAlg K n) :
    ∃ t : QAlg K n, algMul K s (algGenX K n) = algMul K (algGenX K n) t := by
  let t : QAlg K n := fun g =>
    match g.hasB with
    | false => s g
    | true  => s (qMul (qGenA n) g)
  refine ⟨t, funext fun g => ?_⟩
  rw [algMul_genX_apply K hn]
  have hL : algMul K (algGenX K n) t g = K.add (t (qMul (qInv (qGenA n)) g)) (t g) := by
    dsimp only [algGenX]
    rw [algAdd_mul, algMul_basis_left, algOne_mul K hn]
    rfl
  rw [hL]
  rcases g with ⟨i, hb⟩
  cases hb
  · have hcomm : qMul ⟨i, false⟩ (qInv (qGenA n)) = qMul (qInv (qGenA n)) ⟨i, false⟩ := by
      apply qElem_ext
      · dsimp only [qMul, qInv, qGenA]; rw [Nat.add_comm]
      · rfl
    have hb1 : (qMul (qInv (qGenA n)) ⟨i, false⟩).hasB = false := rfl
    dsimp only [t]
    rw [hb1, hcomm]
  · have hb1 : (qMul (qInv (qGenA n)) ⟨i, true⟩).hasB = true := rfl
    dsimp only [t]
    rw [hb1, ← qMul_assoc hn, qMul_inv hn, qOne_mul]
    have hshift : qMul ⟨i, true⟩ (qInv (qGenA n)) = qMul (qGenA n) ⟨i, true⟩ := by
      have hm4 := qHalf_ge_four hn
      apply qElem_ext
      · dsimp only [qMul, qInv, qGenA]
        rw [Nat.mod_eq_of_lt (by omega : 1 < qHalfOrder n),
            Nat.mod_eq_of_lt (by omega : qHalfOrder n - 1 < qHalfOrder n)]
        have : qHalfOrder n - (qHalfOrder n - 1) = 1 := by omega
        rw [this, Nat.add_comm]
      · rfl
    rw [hshift, K.add_comm]

/-- Every element of the augmentation ideal decomposes as `c · Y + X · t`. -/
private theorem aug_decomp_Y_X (K : Char2Field) {n : Nat} (hn : 3 ≤ n) {r : QAlg K n}
    (hr : algAug K r = K.zero) :
    ∃ (c : K.carrier) (t : QAlg K n),
      r = algAdd K (algSmul K c (algGenY K n)) (algMul K (algGenX K n) t) := by
  rcases decomp_mod_genX K hn r with ⟨v, hv⟩
  have hc : aCosetSum K r false = aCosetSum K r true := by
    apply eq_of_add_eq_zero K
    rw [← algAug_eq_aCosetSum, hr]
  rcases mul_genX_comm_left K hn v with ⟨t, ht⟩
  let c := aCosetSum K r false
  refine ⟨c, t, ?_⟩
  have hce : aCosetSum K r true = c := hc.symm
  refine hv.trans ?_
  rw [hce, ht]
  congr 1
  dsimp only [algGenY]
  rw [algSmul_add, algAdd_comm]

/-- Product of two augmentation ideal elements lies in `X · R`. -/
private theorem aug_mul_aug_in_X (K : Char2Field) {n : Nat} (hn : 3 ≤ n) {r₁ r₂ : QAlg K n}
    (h1 : algAug K r₁ = K.zero) (h2 : algAug K r₂ = K.zero) :
    ∃ t : QAlg K n, algMul K r₁ r₂ = algMul K (algGenX K n) t := by
  rcases aug_decomp_Y_X K hn h1 with ⟨c₁, t₁, rfl⟩
  rcases aug_decomp_Y_X K hn h2 with ⟨c₂, t₂, rfl⟩
  have hY2 : algMul K (algGenY K n) (algGenY K n) =
      algMul K (algGenX K n) (algPow K (algGenX K n) (qQuarterOrder n - 1)) := by
    have hq := qQuarter_ge_two hn
    have hsq : algMul K (algGenY K n) (algGenY K n) = algPow K (algGenY K n) 2 := by
      dsimp only [algPow]; rw [algMul_one K hn]
    rw [hsq, algGenY_sq K hn]
    have hk : qQuarterOrder n = (qQuarterOrder n - 1) + 1 := by omega
    have hpow : algPow K (algGenX K n) (qQuarterOrder n) =
        algMul K (algGenX K n) (algPow K (algGenX K n) (qQuarterOrder n - 1)) := by
      rw [hk]; rfl
    exact hpow
  rcases mul_genX_comm_left K hn (algGenY K n) with ⟨tYX, htYX⟩
  rw [algAdd_mul, algMul_add, algSmul_mul_left, algSmul_mul_right, algSmul_mul_left,
      hY2, ← algMul_assoc K hn (algGenY K n), htYX, algMul_assoc K hn, algMul_assoc K hn]
  refine ⟨algAdd K (algAdd K (algSmul K c₁ (algSmul K c₂ (algPow K (algGenX K n) (qQuarterOrder n - 1))))
                             (algSmul K c₁ (algMul K tYX t₂)))
                   (algMul K t₁ (algAdd K (algSmul K c₂ (algGenY K n)) (algMul K (algGenX K n) t₂))), ?_⟩
  simp only [algMul_add, algSmul_mul_right]

/-- List product in `K[Q_{2^n}]`. -/
private def algListProd (K : Char2Field) (n : Nat) : List (QAlg K n) → QAlg K n
  | [] => algOne K n
  | r :: rs => algMul K r (algListProd K n rs)

private theorem algListProd_aug_X_pow (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    ∀ (k : Nat) (L : List (QAlg K n)),
      L.length = 2 * k → (∀ r ∈ L, algAug K r = K.zero) →
      ∃ t : QAlg K n, algListProd K n L = algMul K (algPow K (algGenX K n) k) t
  | 0, L, hlen, _ => by
    cases L with
    | nil => exact ⟨algOne K n, (algOne_mul K hn _).symm⟩
    | cons _ _ => simp at hlen
  | k + 1, L, hlen, haug => by
    cases L with
    | nil => simp at hlen
    | cons r₁ L₁ =>
      cases L₁ with
      | nil => simp at hlen; omega
      | cons r₂ L₂ =>
        have hlen2 : L₂.length = 2 * k := by simp at hlen; omega
        rcases aug_mul_aug_in_X K hn (haug r₁ List.mem_cons_self)
          (haug r₂ (List.mem_cons_of_mem _ List.mem_cons_self)) with ⟨t₁, ht₁⟩
        rcases algListProd_aug_X_pow K hn k L₂ hlen2
          (fun r hr => haug r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) with ⟨t₂, ht₂⟩
        -- Push `t₁` past `X^k` by induction on `k`
        have hpush : ∀ j (s : QAlg K n), ∃ s', algMul K s (algPow K (algGenX K n) j) =
            algMul K (algPow K (algGenX K n) j) s' := by
          intro j; induction j with
          | zero => intro s; exact ⟨s, by dsimp only [algPow]; rw [algMul_one K hn, algOne_mul K hn]⟩
          | succ j ihj =>
            intro s
            dsimp only [algPow]
            rcases mul_genX_comm_left K hn s with ⟨s₁, hs₁⟩
            rcases ihj s₁ with ⟨s₂, hs₂⟩
            refine ⟨s₂, ?_⟩
            rw [← algMul_assoc K hn, hs₁, algMul_assoc K hn, hs₂, ← algMul_assoc K hn]
        rcases hpush k t₁ with ⟨t₁', ht₁'⟩
        refine ⟨algMul K t₁' t₂, ?_⟩
        dsimp only [algListProd]
        rw [← algMul_assoc K hn, ht₁, ht₂, algMul_assoc K hn, ← algMul_assoc K hn t₁,
            ht₁', algMul_assoc K hn, ← algMul_assoc K hn (algGenX K n)]
        rfl

private theorem algListProd_aug_zero (K : Char2Field) {n : Nat} (hn : 3 ≤ n)
    (L : List (QAlg K n)) (hlen : L.length = 2 ^ n)
    (haug : ∀ r ∈ L, algAug K r = K.zero) :
    algListProd K n L = algZero K n := by
  have h2m : 2 ^ n = 2 * qHalfOrder n := by
    dsimp only [qHalfOrder]
    have h1 := Nat.pow_succ 2 (n - 1)
    rw [show (n - 1).succ = n by omega, Nat.mul_comm] at h1
    exact h1
  rw [h2m] at hlen
  rcases algListProd_aug_X_pow K hn (qHalfOrder n) L hlen haug with ⟨t, ht⟩
  rw [ht, algGenX_pow_half K hn, algZero_mul]

private theorem algPow_eq_listProd (K : Char2Field) {n : Nat} (r : QAlg K n) (k : Nat) :
    algPow K r k = algListProd K n (List.replicate k r) := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [algPow, List.replicate, algListProd]; rw [ih]

private theorem algPow_aug_zero (K : Char2Field) {n : Nat} (hn : 3 ≤ n)
    {r : QAlg K n} (hr : algAug K r = K.zero) :
    algPow K r (2 ^ n) = algZero K n := by
  rw [algPow_eq_listProd]
  exact algListProd_aug_zero K hn (List.replicate (2 ^ n) r) (List.length_replicate)
    (fun s hs => by rw [List.eq_of_mem_replicate hs]; exact hr)

private def algGeomSum (K : Char2Field) {n : Nat} (r : QAlg K n) : Nat → QAlg K n
  | 0 => algZero K n
  | k + 1 => algAdd K (algPow K r k) (algGeomSum K r k)

private theorem algGeomSum_mul_one_add (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r : QAlg K n) (k : Nat) :
    algMul K (algAdd K (algOne K n) r) (algGeomSum K r k) = algAdd K (algOne K n) (algPow K r k) := by
  induction k with
  | zero =>
    dsimp only [algGeomSum, algPow]
    rw [algMul_zero, algAdd_self]
  | succ k ih =>
    dsimp only [algGeomSum]
    rw [algMul_add, ih, algAdd_mul, algOne_mul K hn]
    change algAdd K (algAdd K (algPow K r k) (algPow K r (k + 1))) (algAdd K (algOne K n) (algPow K r k)) =
      algAdd K (algOne K n) (algPow K r (k + 1))
    rw [algAdd_comm K (algPow K r k) (algPow K r (k + 1)), algAdd_assoc,
        algAdd_comm K (algPow K r k) (algAdd K (algOne K n) (algPow K r k)),
        algAdd_assoc, algAdd_self, algAdd_zero, algAdd_comm]

private theorem algGeomSum_comm (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r : QAlg K n) (k : Nat) :
    algMul K (algGeomSum K r k) r = algMul K r (algGeomSum K r k) := by
  have hpow : ∀ j, algMul K (algPow K r j) r = algMul K r (algPow K r j) := fun j => by
    induction j with
    | zero => dsimp only [algPow]; rw [algOne_mul K hn, algMul_one K hn]
    | succ j ih => dsimp only [algPow]; rw [algMul_assoc K hn, ih]
  induction k with
  | zero => dsimp only [algGeomSum]; rw [algZero_mul, algMul_zero]
  | succ k ih =>
    dsimp only [algGeomSum]
    rw [algAdd_mul, algMul_add, hpow, ih]

private theorem part2 (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    (∀ r s t : QAlg K n, algMul K (algMul K r s) t = algMul K r (algMul K s t)) ∧
    (∀ r : QAlg K n, algMul K (algOne K n) r = r ∧ algMul K r (algOne K n) = r) ∧
    (∀ r s t : QAlg K n,
      algMul K r (algAdd K s t) = algAdd K (algMul K r s) (algMul K r t) ∧
      algMul K (algAdd K r s) t = algAdd K (algMul K r t) (algMul K s t)) ∧
    (algAug K (algOne K n) = K.one ∧
     (∀ r s : QAlg K n, algAug K (algAdd K r s) = K.add (algAug K r) (algAug K s)) ∧
     (∀ r s : QAlg K n, algAug K (algMul K r s) = K.mul (algAug K r) (algAug K s))) ∧
    algPow K (algGenX K n) (qHalfOrder n) = algZero K n ∧
    algPow K (algGenY K n) 2 = algPow K (algGenX K n) (qQuarterOrder n) ∧
    algPow K (algGenY K n) 4 = algZero K n ∧
    (∀ r : QAlg K n, algAug K r = K.zero → algPow K r (2 ^ n) = algZero K n) ∧
    (∀ u : QAlg K n,
      (∃ v : QAlg K n, algMul K u v = algOne K n ∧ algMul K v u = algOne K n) ↔
        algAug K u ≠ K.zero) ∧
    (∀ r s : QAlg K n, algTrace K (algMul K r s) = algTrace K (algMul K s r)) ∧
    (∀ r : QAlg K n, (∀ s : QAlg K n, algTrace K (algMul K r s) = K.zero) → r = algZero K n) ∧
    (∀ r : QAlg K n,
      (∀ g : QElem n, algMul K (algBasis K g) r = r) ↔
        ∃ c : K.carrier, r = algSmul K c (algNormQ K n)) := by
  let _ : DecidableEq (QElem n) := decEqQElem n
  refine ⟨algMul_assoc K hn, fun r => ⟨algOne_mul K hn r, algMul_one K hn r⟩,
          fun r s t => ⟨algMul_add K r s t, algAdd_mul K r s t⟩,
          ⟨algAug_one K n, algAug_add K, algAug_mul K hn⟩,
          algGenX_pow_half K hn, algGenY_sq K hn, algGenY_pow_four K hn,
          fun r hr => algPow_aug_zero K hn hr, ?_, ?_, ?_, ?_⟩
  · intro u
    constructor
    · rintro ⟨v, huv, _⟩ h0
      have h1 := congrArg (algAug K) huv
      rw [algAug_mul K hn, h0, zero_mul, algAug_one] at h1
      exact K.zero_ne_one h1
    · intro hne
      let c := algAug K u
      let r := algAdd K (algOne K n) (algSmul K (K.inv c) u)
      have hr : algAug K r = K.zero := by
        dsimp only [r]
        rw [algAug_add, algAug_one, algAug_smul, inv_mul_cancel K hne, K.add_self]
      have hu : u = algSmul K c (algAdd K (algOne K n) r) := by
        dsimp only [r]
        rw [← algAdd_assoc, algAdd_self, algZero_add, algSmul_smul, K.mul_inv_cancel c hne, algSmul_one]
      let gsum := algGeomSum K r (2 ^ n)
      refine ⟨algSmul K (K.inv c) gsum, ?_, ?_⟩
      · rw [hu, algSmul_mul_left, algSmul_mul_right, algSmul_smul, K.mul_inv_cancel c hne, algSmul_one]
        rw [algGeomSum_mul_one_add K hn, algPow_aug_zero K hn hr, algAdd_zero]
      · rw [hu, algSmul_mul_left, algSmul_mul_right, algSmul_smul, inv_mul_cancel K hne, algSmul_one]
        rw [algMul_add, algMul_one K hn, algGeomSum_comm K hn, ← algOne_mul K hn gsum, ← algAdd_mul]
        rw [algGeomSum_mul_one_add K hn, algPow_aug_zero K hn hr, algAdd_zero]
  · intro r s
    dsimp only [algTrace, algMul]
    rw [fieldSum_congr K (fun x _ => by rw [qMul_one, K.mul_comm])]
    exact fieldSum_bijection K (qElems_nodup n) (qElems_nodup n) qInv
      qElems_complete qElems_complete
      (fun x₁ x₂ heq => by rw [← qInv_inv hn x₁, ← qInv_inv hn x₂, heq])
      (fun y => ⟨qInv y, qInv_inv hn y⟩)
      (fun y => K.mul (s y) (r (qMul (qInv y) (qOne n)))) |> fun hbij => by
        rw [← hbij]
        apply fieldSum_congr
        intro x _
        rw [qInv_inv hn, qMul_one]
  · intro r htr
    funext g
    have h1 := htr (algBasis K (qInv g))
    dsimp only [algTrace] at h1
    rw [algMul_basis_right K hn] at h1
    dsimp only at h1
    rw [qInv_inv hn, qOne_mul] at h1
    exact h1
  · intro r
    constructor
    · intro hinv
      refine ⟨r (qOne n), funext fun g => ?_⟩
      have h1 := congrFun (hinv (qInv g)) (qOne n)
      rw [algMul_basis_left] at h1
      dsimp only at h1
      rw [qInv_inv hn, qMul_one] at h1
      dsimp only [algSmul, algNormQ]
      rw [mul_one, h1]
    · rintro ⟨c, rfl⟩ g
      rw [algMul_basis_left]
      rfl

/-! ### Section 4: Part 3 — Fixed-point theorem and uniqueness of the simple `K[Q_{2^n}]`-module -/

private theorem mod_add_zero {K : Char2Field} {n : Nat} (M : QMod K n) (u : M.carrier) :
    M.add u M.zero = u := by
  rw [M.add_comm, M.zero_add]

private theorem mod_smul_zero {K : Char2Field} {n : Nat} (M : QMod K n) (c : K.carrier) :
    M.smul c M.zero = M.zero := by
  have h1 := M.smul_add c M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (M.add (M.smul c M.zero)) h1
  rw [← M.add_assoc, M.add_self, M.zero_add] at h2
  exact h2.symm

private theorem mod_zero_smul {K : Char2Field} {n : Nat} (M : QMod K n) (u : M.carrier) :
    M.smul K.zero u = M.zero := by
  have h1 := M.add_smul K.zero K.zero u
  rw [K.zero_add] at h1
  have h2 := congrArg (M.add (M.smul K.zero u)) h1
  rw [← M.add_assoc, M.add_self, M.zero_add] at h2
  exact h2.symm

private theorem mod_eq_of_add_eq_zero {K : Char2Field} {n : Nat} (M : QMod K n) {u v : M.carrier}
    (h : M.add u v = M.zero) : u = v := by
  have h1 := congrArg (fun x => M.add x v) h
  rw [M.add_assoc, M.add_self, mod_add_zero, M.zero_add] at h1
  exact h1

private def modSum {K : Char2Field} {n : Nat} (M : QMod K n) {α : Type} :
    List α → (α → M.carrier) → M.carrier
  | [], _ => M.zero
  | a :: t, f => M.add (f a) (modSum M t f)

private theorem modSum_zero {K : Char2Field} {n : Nat} (M : QMod K n) {α : Type} (l : List α) :
    modSum M l (fun _ => M.zero) = M.zero := by
  induction l with
  | nil => rfl
  | cons _ t ih => dsimp only [modSum]; rw [M.zero_add, ih]

private theorem modSum_congr {K : Char2Field} {n : Nat} (M : QMod K n) {α : Type}
    {l : List α} {f g : α → M.carrier} (h : ∀ x ∈ l, f x = g x) :
    modSum M l f = modSum M l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [modSum]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem modSum_add {K : Char2Field} {n : Nat} (M : QMod K n) {α : Type}
    (l : List α) (f g : α → M.carrier) :
    modSum M l (fun x => M.add (f x) (g x)) = M.add (modSum M l f) (modSum M l g) := by
  induction l with
  | nil => dsimp only [modSum]; rw [M.zero_add]
  | cons a t ih =>
    dsimp only [modSum]
    rw [ih, M.add_assoc, M.add_assoc]
    congr 1
    rw [← M.add_assoc (g a), M.add_comm (g a), M.add_assoc]

private theorem modSum_smul {K : Char2Field} {n : Nat} (M : QMod K n) {α : Type}
    (l : List α) (c : K.carrier) (f : α → M.carrier) :
    modSum M l (fun x => M.smul c (f x)) = M.smul c (modSum M l f) := by
  induction l with
  | nil => dsimp only [modSum]; rw [mod_smul_zero]
  | cons a t ih => dsimp only [modSum]; rw [ih, M.smul_add]

private theorem modSum_act {K : Char2Field} {n : Nat} (M : QMod K n) {α : Type}
    (l : List α) (g : QElem n) (f : α → M.carrier) :
    modSum M l (fun x => M.act g (f x)) = M.act g (modSum M l f) := by
  have hzero : M.act g M.zero = M.zero := by
    have h1 := M.act_add g M.zero M.zero
    rw [M.zero_add] at h1
    have h2 := congrArg (M.add (M.act g M.zero)) h1
    rw [← M.add_assoc, M.add_self, M.zero_add] at h2
    exact h2.symm
  induction l with
  | nil => dsimp only [modSum]; rw [hzero]
  | cons a t ih => dsimp only [modSum]; rw [ih, M.act_add]

private theorem modSum_fieldSum_smul {K : Char2Field} {n : Nat} (M : QMod K n) {α : Type}
    (l : List α) (f : α → K.carrier) (u : M.carrier) :
    M.smul (fieldSum K l f) u = modSum M l (fun x => M.smul (f x) u) := by
  induction l with
  | nil => dsimp only [fieldSum, modSum]; exact mod_zero_smul M u
  | cons a t ih => dsimp only [fieldSum, modSum]; rw [M.add_smul, ih]

private theorem modSum_swap {K : Char2Field} {n : Nat} (M : QMod K n) {α β : Type}
    (la : List α) (lb : List β) (f : α → β → M.carrier) :
    modSum M la (fun a => modSum M lb (fun b => f a b)) =
      modSum M lb (fun b => modSum M la (fun a => f a b)) := by
  induction la with
  | nil => dsimp only [modSum]; rw [modSum_zero]
  | cons a t ih => dsimp only [modSum]; rw [ih, ← modSum_add]

private theorem modSum_eq_single {K : Char2Field} {n : Nat} (M : QMod K n) {α : Type}
    {l : List α} {a : α} (hnd : l.Nodup) (hmem : a ∈ l) {f : α → M.carrier}
    (hzero : ∀ x ∈ l, x ≠ a → f x = M.zero) :
    modSum M l f = f a := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    rw [List.nodup_cons] at hnd
    dsimp only [modSum]
    rcases List.mem_cons.mp hmem with rfl | ht
    · have ht0 : modSum M t f = M.zero := by
        rw [modSum_congr M (fun x hx => hzero x (List.mem_cons_of_mem _ hx) (fun heq => hnd.1 (heq ▸ hx)))]
        exact modSum_zero M t
      rw [ht0, mod_add_zero]
    · have hb0 : f b = M.zero := hzero b List.mem_cons_self (fun heq => hnd.1 (heq ▸ ht))
      rw [hb0, M.zero_add]
      exact ih hnd.2 ht (fun x hx hne => hzero x (List.mem_cons_of_mem _ hx) hne)

private theorem modSum_erase {K : Char2Field} {n : Nat} (M : QMod K n) {α : Type} [DecidableEq α]
    {l : List α} {a : α} (hmem : a ∈ l) (f : α → M.carrier) :
    modSum M l f = M.add (f a) (modSum M (l.erase a) f) := by
  induction l with
  | nil => cases hmem
  | cons b t ih =>
    dsimp only [modSum]
    by_cases hba : b = a
    · subst hba; rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (by simp [hba])]
      dsimp only [modSum]
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact absurd rfl hba
      · rw [ih ht, ← M.add_assoc, M.add_comm (f b) (f a), M.add_assoc]

private theorem modSum_nodup_equiv {K : Char2Field} {n : Nat} (M : QMod K n) {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (f : α → M.carrier) :
    modSum M l₁ f = modSum M l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((heq b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l₂ := (heq a).mp List.mem_cons_self
    dsimp only [modSum]
    rw [modSum_erase M ha2 f]
    congr 1
    apply ih h1.2 (h2.erase a)
    intro x
    constructor
    · intro hxt
      have hxa : x ≠ a := fun h => h1.1 (h ▸ hxt)
      exact (List.mem_erase_of_ne hxa).mpr ((heq x).mp (List.mem_cons_of_mem a hxt))
    · intro hx2
      have hxa : x ≠ a := fun h => by
        subst h
        exact ((List.Nodup.mem_erase_iff h2).mp hx2).1 rfl
      rcases List.mem_cons.mp ((heq x).mpr (List.mem_of_mem_erase hx2)) with rfl | ht
      · exact absurd rfl hxa
      · exact ht

private theorem modSum_map {K : Char2Field} {n : Nat} (M : QMod K n) {α β : Type}
    (l : List α) (g : α → β) (f : β → M.carrier) :
    modSum M (l.map g) f = modSum M l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => dsimp only [List.map, modSum]; rw [ih]

private theorem modSum_bijection {K : Char2Field} {n : Nat} (M : QMod K n) {α β : Type} [DecidableEq β]
    {la : List α} {lb : List β} (ha : la.Nodup) (hb : lb.Nodup)
    (φ : α → β) (hcomp_a : ∀ a, a ∈ la) (hcomp_b : ∀ b, b ∈ lb)
    (hinj : ∀ a₁ a₂, φ a₁ = φ a₂ → a₁ = a₂)
    (hsurj : ∀ b, ∃ a, φ a = b) (f : β → M.carrier) :
    modSum M la (fun a => f (φ a)) = modSum M lb f := by
  rw [← modSum_map M la φ f]
  apply modSum_nodup_equiv M (nodup_map hinj ha) hb
  intro b
  constructor
  · intro _; exact hcomp_b b
  · intro _
    rcases hsurj b with ⟨a, rfl⟩
    exact List.mem_map_of_mem (hcomp_a a)

/-- Action of the group algebra `K[Q_{2^n}]` on any `QMod K n`. -/
private def modActAlg {K : Char2Field} {n : Nat} (M : QMod K n) (r : QAlg K n) (u : M.carrier) :
    M.carrier :=
  modSum M (qElems n) (fun g => M.smul (r g) (M.act g u))

private theorem modActAlg_zero {K : Char2Field} {n : Nat} (M : QMod K n) (u : M.carrier) :
    modActAlg M (algZero K n) u = M.zero := by
  dsimp only [modActAlg, algZero]
  rw [modSum_congr M (fun x _ => mod_zero_smul M _), modSum_zero]

private theorem modActAlg_basis {K : Char2Field} {n : Nat} (M : QMod K n) (g : QElem n) (u : M.carrier) :
    modActAlg M (algBasis K g) u = M.act g u := by
  dsimp only [modActAlg]
  rw [modSum_eq_single M (qElems_nodup n) (qElems_complete g)]
  · rw [algBasis_self, M.one_smul]
  · intro x _ hne; rw [algBasis_ne K hne, mod_zero_smul]

private theorem modActAlg_one {K : Char2Field} {n : Nat} (M : QMod K n) (u : M.carrier) :
    modActAlg M (algOne K n) u = u := by
  dsimp only [algOne]
  rw [modActAlg_basis, M.act_one]

private theorem modActAlg_add {K : Char2Field} {n : Nat} (M : QMod K n) (r s : QAlg K n) (u : M.carrier) :
    modActAlg M (algAdd K r s) u = M.add (modActAlg M r u) (modActAlg M s u) := by
  dsimp only [modActAlg, algAdd]
  rw [modSum_congr M (fun x _ => M.add_smul _ _ _), modSum_add]

private theorem modActAlg_mul {K : Char2Field} {n : Nat} (hn : 3 ≤ n) (M : QMod K n)
    (r s : QAlg K n) (u : M.carrier) :
    modActAlg M (algMul K r s) u = modActAlg M r (modActAlg M s u) := by
  let _ : DecidableEq (QElem n) := decEqQElem n
  dsimp only [modActAlg, algMul]
  rw [modSum_congr M (fun g _ => modSum_fieldSum_smul M (qElems n) _ _)]
  rw [modSum_swap]
  apply modSum_congr
  intro x _
  rw [← modSum_act, ← modSum_smul]
  exact modSum_bijection M (qElems_nodup n) (qElems_nodup n)
    (fun g => qMul (qInv x) g) qElems_complete qElems_complete
    (fun g₁ g₂ heq => by
      have h1 := congrArg (qMul x) heq
      rw [← qMul_assoc hn, ← qMul_assoc hn, qMul_inv hn, qOne_mul, qOne_mul] at h1
      exact h1)
    (fun y => ⟨qMul x y, by rw [← qMul_assoc hn, qInv_mul hn, qOne_mul]⟩)
    (fun y => M.smul (r x) (M.act x (M.smul (s y) (M.act y u)))) |> fun hbij => by
      rw [← hbij]
      apply modSum_congr
      intro g _
      rw [M.act_smul, M.mul_smul, ← M.act_mul, ← qMul_assoc hn, qMul_inv hn, qOne_mul]

private theorem fixed_of_genA_genB {K : Char2Field} {n : Nat} (M : QMod K n) {v : M.carrier}
    (hA : M.act (qGenA n) v = v) (hB : M.act (qGenB n) v = v) (g : QElem n) :
    M.act g v = v := by
  have hApow : ∀ k, M.act (qPow (qGenA n) k) v = v := fun k => by
    induction k with
    | zero => exact M.act_one v
    | succ k ih => dsimp only [qPow]; rw [M.act_mul, ih, hA]
  rcases g with ⟨⟨i, hi⟩, hb⟩
  have ha_eq : (⟨⟨i, hi⟩, false⟩ : QElem n) = qPow (qGenA n) i := by
    rw [qPow_genA]; exact qElem_ext (Nat.mod_eq_of_lt hi).symm rfl
  cases hb
  · rw [ha_eq]; exact hApow i
  · have hmul : (⟨⟨i, hi⟩, true⟩ : QElem n) = qMul (qPow (qGenA n) i) (qGenB n) := by
      rw [← ha_eq]
      apply qElem_ext
      · dsimp only [qMul, qGenB]; rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
      · rfl
    rw [hmul, M.act_mul, hB, hApow i]

private theorem part3 (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    (∀ M : QMod K n, (∃ u : M.carrier, u ≠ M.zero) →
      ∃ v : M.carrier, v ≠ M.zero ∧ ∀ g : QElem n, M.act g v = v) ∧
    (∀ M : QMod K n, IsSimpleMod M →
      (∀ g : QElem n, ∀ u : M.carrier, M.act g u = u) ∧
      ∃ v : M.carrier, v ≠ M.zero ∧ ∀ u : M.carrier, ∃ c : K.carrier, u = M.smul c v) := by
  have hfix : ∀ M : QMod K n, (∃ u : M.carrier, u ≠ M.zero) →
      ∃ v : M.carrier, v ≠ M.zero ∧ ∀ g : QElem n, M.act g v = v := by
    intro M ⟨u₀, hu₀⟩
    have hind : ∀ k (u : M.carrier), u ≠ M.zero →
        (∀ L : List (QAlg K n), L.length = k → (∀ r ∈ L, algAug K r = K.zero) →
          modActAlg M (algListProd K n L) u = M.zero) →
        ∃ v : M.carrier, v ≠ M.zero ∧ ∀ g : QElem n, M.act g v = v := by
      intro k
      induction k with
      | zero =>
        intro u hu hnil
        have h1 := hnil [] rfl (fun _ h => nomatch h)
        dsimp only [algListProd] at h1
        rw [modActAlg_one] at h1
        exact absurd h1 hu
      | succ k ih =>
        intro u hu hvan
        by_cases hA : M.act (qGenA n) u = u
        · by_cases hB : M.act (qGenB n) u = u
          · exact ⟨u, hu, fixed_of_genA_genB M hA hB⟩
          · let u' := modActAlg M (algGenY K n) u
            have hu' : u' ≠ M.zero := by
              intro h0
              dsimp only [u', algGenY] at h0
              rw [modActAlg_add, modActAlg_basis, modActAlg_one] at h0
              exact hB (mod_eq_of_add_eq_zero M h0)
            apply ih u' hu'
            intro L hlen haug
            have hYaug : algAug K (algGenY K n) = K.zero := by
              dsimp only [algGenY]; rw [algAug_add, algAug_basis, algAug_one, K.add_self]
            have hL := hvan (L ++ [algGenY K n]) (by simp [hlen]) (fun r hr => by
              rcases List.mem_append.mp hr with h1 | h2
              · exact haug r h1
              · rw [List.mem_singleton.mp h2]; exact hYaug)
            have hprod : algListProd K n (L ++ [algGenY K n]) =
                algMul K (algListProd K n L) (algGenY K n) := by
              clear hvan hL hlen haug
              induction L with
              | nil => dsimp only [List.nil_append, algListProd]; rw [algOne_mul K hn, algMul_one K hn]
              | cons a t iht => dsimp only [List.cons_append, algListProd]; rw [iht, algMul_assoc K hn]
            rw [hprod, modActAlg_mul hn] at hL
            exact hL
        · let u' := modActAlg M (algGenX K n) u
          have hu' : u' ≠ M.zero := by
            intro h0
            dsimp only [u', algGenX] at h0
            rw [modActAlg_add, modActAlg_basis, modActAlg_one] at h0
            exact hA (mod_eq_of_add_eq_zero M h0)
          apply ih u' hu'
          intro L hlen haug
          have hXaug : algAug K (algGenX K n) = K.zero := by
            dsimp only [algGenX]; rw [algAug_add, algAug_basis, algAug_one, K.add_self]
          have hL := hvan (L ++ [algGenX K n]) (by simp [hlen]) (fun r hr => by
            rcases List.mem_append.mp hr with h1 | h2
            · exact haug r h1
            · rw [List.mem_singleton.mp h2]; exact hXaug)
          have hprod : algListProd K n (L ++ [algGenX K n]) =
              algMul K (algListProd K n L) (algGenX K n) := by
            clear hvan hL hlen haug
            induction L with
            | nil => dsimp only [List.nil_append, algListProd]; rw [algOne_mul K hn, algMul_one K hn]
            | cons a t iht => dsimp only [List.cons_append, algListProd]; rw [iht, algMul_assoc K hn]
          rw [hprod, modActAlg_mul hn] at hL
          exact hL
    exact hind (2 ^ n) u₀ hu₀ (fun L hlen haug => by
      rw [algListProd_aug_zero K hn L hlen haug, modActAlg_zero])
  refine ⟨hfix, ?_⟩
  intro M ⟨hnonz, hsimp⟩
  rcases hfix M hnonz with ⟨v, hv0, hvfix⟩
  let S : M.carrier → Prop := fun u => ∃ c : K.carrier, u = M.smul c v
  have hS : IsSubmodule M S := by
    refine ⟨⟨K.zero, (mod_zero_smul M v).symm⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨K.add c₁ c₂, (M.add_smul c₁ c₂ v).symm⟩
    · rintro c _ ⟨d, rfl⟩; exact ⟨K.mul c d, (M.mul_smul c d v).symm⟩
    · rintro g _ ⟨c, rfl⟩; exact ⟨c, by rw [M.act_smul, hvfix g]⟩
  have hSv : S v := ⟨K.one, (M.one_smul v).symm⟩
  have hall : ∀ u, S u := by
    rcases hsimp S hS with htriv | hall
    · exact absurd (htriv v hSv) hv0
    · exact hall
  refine ⟨?_, ⟨v, hv0, hall⟩⟩
  intro g u
  rcases hall u with ⟨c, rfl⟩
  rw [M.act_smul, hvfix g]

/-! ### Section 5: Part 4 — Exact 4-periodic free `K[Q_{2^n}]`-resolution of `K` -/

/-- Norm of the cyclic subgroup `⟨a⟩`: `N_a = ∑_{i=0}^{2^{n-1}-1} a^i`. -/
private def algNormA (K : Char2Field) (n : Nat) : QAlg K n :=
  fun g => if !g.hasB then K.one else K.zero

private theorem algHalfNormA_mul_genX (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algMul K (algHalfNormA K n) (algGenX K n) = algAdd K (algBasis K (qCentralZ n)) (algOne K n) := by
  have hm := qHalf_eq_two_quarter hn
  have hq := qQuarter_ge_two hn
  have hm4 := qHalf_ge_four hn
  funext g
  rw [algMul_genX_apply K hn]
  rcases g with ⟨i, hb⟩
  have hi := i.isLt
  cases hb
  · by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      have hq0 : qMul ⟨i, false⟩ (qInv (qGenA n)) = ⟨⟨qHalfOrder n - 1, by omega⟩, false⟩ := by
        refine qElem_ext ?_ rfl
        rw [qMul_inv_genA_false hn i, if_pos h0]
      have hneZ : (⟨i, false⟩ : QElem n) ≠ qCentralZ n := by
        intro heq
        have hv := congrArg (fun t => t.idx.val) heq
        dsimp only [qCentralZ] at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have h1 : algBasis K (qCentralZ n) ⟨i, false⟩ = K.zero := algBasis_ne K hneZ
      have h2 : algOne K n ⟨i, false⟩ = K.one := by rw [hi0]; exact algBasis_self K (qOne n)
      dsimp only [algAdd]
      rw [hq0, h1, h2, K.zero_add]
      dsimp only [algHalfNormA]
      simp only [Bool.not_false, true_and]
      rw [if_neg (by omega), if_pos (by omega), K.zero_add]
    · have hq0 : qMul ⟨i, false⟩ (qInv (qGenA n)) = ⟨⟨i.val - 1, by omega⟩, false⟩ := by
        refine qElem_ext ?_ rfl
        rw [qMul_inv_genA_false hn i, if_neg h0]
      have hne1 : (⟨i, false⟩ : QElem n) ≠ qOne n := fun h => h0 (congrArg (fun t => t.idx.val) h)
      have h2 : algOne K n ⟨i, false⟩ = K.zero := algBasis_ne K hne1
      by_cases hZ : i.val = qQuarterOrder n
      · have hEqZ : (⟨i, false⟩ : QElem n) = qCentralZ n :=
          qElem_ext (by dsimp only [qCentralZ]; rw [Nat.mod_eq_of_lt (by omega)]; exact hZ) rfl
        have h1 : algBasis K (qCentralZ n) ⟨i, false⟩ = K.one := by rw [hEqZ]; exact algBasis_self K _
        dsimp only [algAdd]
        rw [hq0, h1, h2, add_zero]
        dsimp only [algHalfNormA]
        simp only [Bool.not_false, true_and]
        rw [if_pos (by omega), if_neg (by omega), add_zero]
      · have hneZ : (⟨i, false⟩ : QElem n) ≠ qCentralZ n := by
          intro heq
          have hv := congrArg (fun t => t.idx.val) heq
          dsimp only [qCentralZ] at hv
          rw [Nat.mod_eq_of_lt (by omega)] at hv; exact hZ hv
        have h1 : algBasis K (qCentralZ n) ⟨i, false⟩ = K.zero := algBasis_ne K hneZ
        dsimp only [algAdd]
        rw [hq0, h1, h2, K.zero_add]
        dsimp only [algHalfNormA]
        simp only [Bool.not_false, true_and]
        by_cases hlt : i.val < qQuarterOrder n
        · rw [if_pos (by omega), if_pos (by omega), K.add_self]
        · rw [if_neg (by omega), if_neg (by omega), K.zero_add]
  · have hq1 : (qMul ⟨i, true⟩ (qInv (qGenA n))).hasB = true := rfl
    have h1 : algBasis K (qCentralZ n) ⟨i, true⟩ = K.zero := algBasis_ne K (fun h => by cases h)
    have h2 : algOne K n ⟨i, true⟩ = K.zero := algBasis_ne K (fun h => by cases h)
    dsimp only [algAdd]
    rw [h1, h2, K.zero_add]
    dsimp only [algHalfNormA]
    rw [hq1]
    simp only [Bool.not_true, Bool.false_eq_true, false_and, ite_false, K.zero_add]

private theorem algGenX_mul_halfNormA (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algMul K (algGenX K n) (algHalfNormA K n) = algAdd K (algBasis K (qCentralZ n)) (algOne K n) := by
  have hm := qHalf_eq_two_quarter hn
  have hq := qQuarter_ge_two hn
  have hm4 := qHalf_ge_four hn
  have hcomm : algMul K (algGenX K n) (algHalfNormA K n) = algMul K (algHalfNormA K n) (algGenX K n) := by
    funext g
    rw [algMul_genX_apply K hn]
    have hL : algMul K (algGenX K n) (algHalfNormA K n) g =
        K.add (algHalfNormA K n (qMul (qInv (qGenA n)) g)) (algHalfNormA K n g) := by
      dsimp only [algGenX]
      rw [algAdd_mul, algMul_basis_left, algOne_mul K hn]
      rfl
    rw [hL]
    rcases g with ⟨i, hb⟩
    cases hb
    · have hEq : qMul (qInv (qGenA n)) ⟨i, false⟩ = qMul ⟨i, false⟩ (qInv (qGenA n)) := by
        refine qElem_ext ?_ rfl; dsimp only [qMul, qInv, qGenA]; rw [Nat.add_comm]
      rw [hEq]
    · have h1 : (qMul (qInv (qGenA n)) ⟨i, true⟩).hasB = true := rfl
      have h2 : (qMul ⟨i, true⟩ (qInv (qGenA n))).hasB = true := rfl
      dsimp only [algHalfNormA]; rw [h1, h2]
      simp only [Bool.not_true, Bool.false_eq_true, false_and, ite_false]
  rw [hcomm, algHalfNormA_mul_genX K hn]

private theorem algMul_genX_eq_zero_iff (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (r : QAlg K n) :
    algMul K r (algGenX K n) = algZero K n ↔
      ∃ α β : K.carrier,
        r = algAdd K (algSmul K α (algNormA K n))
                     (algSmul K β (algMul K (algNormA K n) (algBasis K (qGenB n)))) := by
  have hm4 := qHalf_ge_four hn
  constructor
  · intro h0
    have hstep : ∀ g : QElem n, r (qMul g (qInv (qGenA n))) = r g := fun g => by
      have hg := congrFun h0 g
      rw [algMul_genX_apply K hn] at hg
      exact eq_of_add_eq_zero K hg
    have hstepA : ∀ g : QElem n, r (qMul g (qGenA n)) = r g := fun g => by
      have h1 := hstep (qMul g (qGenA n))
      rw [qMul_assoc hn, qMul_inv hn, qMul_one] at h1
      exact h1.symm
    have hfalse : ∀ k (hk : k < qHalfOrder n), r ⟨⟨k, hk⟩, false⟩ = r (qOne n) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hmul : qMul ⟨⟨k, by omega⟩, false⟩ (qGenA n) = ⟨⟨k + 1, hk⟩, false⟩ := by
          apply qElem_ext
          · dsimp only [qMul, qGenA]
            rw [Nat.mod_eq_of_lt (by omega : 1 < qHalfOrder n), Nat.mod_eq_of_lt hk]
          · rfl
        rw [← hmul, hstepA, hprev]
    have htrue : ∀ k (hk : k < qHalfOrder n), r ⟨⟨k, hk⟩, true⟩ = r (qGenB n) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hmul : qMul ⟨⟨k, by omega⟩, true⟩ (qInv (qGenA n)) = ⟨⟨k + 1, hk⟩, true⟩ := by
          refine qElem_ext ?_ rfl
          rw [qMul_inv_genA_true hn ⟨k, by omega⟩]
          dsimp only
          rw [if_neg (by omega)]
        rw [← hmul, hstep, hprev]
    refine ⟨r (qOne n), r (qGenB n), funext fun g => ?_⟩
    rcases g with ⟨⟨i, hi⟩, hb⟩
    have hNb : ∀ x : QElem n, algMul K (algNormA K n) (algBasis K (qGenB n)) x =
        if x.hasB then K.one else K.zero := fun x => by
      rw [algMul_basis_right K hn]
      dsimp only [algNormA]
      rcases x with ⟨_, xb⟩; cases xb <;> rfl
    dsimp only [algAdd, algSmul]
    rw [hNb]
    cases hb
    · dsimp only [algNormA]
      simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, mul_one, mul_zero, add_zero]
      exact hfalse i hi
    · dsimp only [algNormA]
      simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, mul_one, mul_zero, K.zero_add]
      exact htrue i hi
  · rintro ⟨α, β, rfl⟩
    funext g
    rw [algMul_genX_apply K hn]
    have hNb : ∀ x : QElem n, algMul K (algNormA K n) (algBasis K (qGenB n)) x =
        if x.hasB then K.one else K.zero := fun x => by
      rw [algMul_basis_right K hn]
      dsimp only [algNormA]
      rcases x with ⟨_, xb⟩; cases xb <;> rfl
    have hhb : (qMul g (qInv (qGenA n))).hasB = g.hasB := by rcases g with ⟨_, gb⟩; cases gb <;> rfl
    dsimp only [algAdd, algSmul, algNormA, algZero]
    rw [hNb, hNb, hhb]
    exact K.add_self _

private theorem algNormQ_mul_eq (K : Char2Field) {n : Nat} (z : QAlg K n) :
    algMul K z (algNormQ K n) = algSmul K (algAug K z) (algNormQ K n) := by
  funext g
  dsimp only [algMul, algSmul, algNormQ, algAug]
  rw [fieldSum_congr K (fun x _ => mul_one K (z x)), mul_one]

private theorem algMul_genY_sq_eq (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algMul K (algGenY K n) (algGenY K n) = algAdd K (algBasis K (qCentralZ n)) (algOne K n) := by
  have h1 : algMul K (algGenY K n) (algGenY K n) = algPow K (algGenY K n) 2 := by
    dsimp only [algPow]; rw [algMul_one K hn]
  rw [h1]
  dsimp only [algGenY]
  rw [show (2 : Nat) = 2 ^ 1 from rfl, algPow_add_two_pow K hn (by rw [algMul_one K hn, algOne_mul K hn])]
  rw [algPow_basis K hn]
  have hb2 : qPow (qGenB n) 2 = qCentralZ n := by
    dsimp only [qPow]; rw [qMul_one, (part1 hn).2.2.2.2.1]
  have hone2 : algPow K (algOne K n) 2 = algOne K n := by
    dsimp only [algPow]; rw [algOne_mul K hn, algMul_one K hn]
  rw [hb2, hone2]

private theorem algAB1_mul_genX (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algMul K (algAdd K (algBasis K (qMul (qGenA n) (qGenB n))) (algOne K n)) (algGenX K n) =
      algMul K (algGenX K n) (algGenY K n) := by
  have hba : qMul (qGenB n) (qGenA n) = qMul (qInv (qGenA n)) (qGenB n) := by
    have h1 := (part1 hn).2.2.2.2.2.2.1
    have h2 := congrArg (fun x => qMul x (qGenB n)) h1
    rw [qMul_assoc hn, qInv_mul hn, qMul_one] at h2
    exact h2
  have haba : qMul (qMul (qGenA n) (qGenB n)) (qGenA n) = qGenB n := by
    rw [qMul_assoc hn, hba, ← qMul_assoc hn, qMul_inv hn, qOne_mul]
  dsimp only [algGenX, algGenY]
  rw [algAdd_mul, algMul_add, algMul_add, algAdd_mul, algMul_add, algMul_add]
  rw [algBasis_mul K hn, haba, algMul_one K hn, algOne_mul K hn, algOne_mul K hn,
      algBasis_mul K hn, algMul_one K hn, algOne_mul K hn]
  rw [algAdd_comm K (algBasis K (qGenB n)), algAdd_assoc, algAdd_assoc]
  congr 1
  rw [← algAdd_assoc K (algBasis K (qGenB n)), algAdd_comm K (algBasis K (qGenB n)), algAdd_assoc]

private theorem algAB1_sq (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algMul K (algAdd K (algBasis K (qMul (qGenA n) (qGenB n))) (algOne K n))
             (algAdd K (algBasis K (qMul (qGenA n) (qGenB n))) (algOne K n)) =
      algAdd K (algBasis K (qCentralZ n)) (algOne K n) := by
  have hba : qMul (qGenB n) (qGenA n) = qMul (qInv (qGenA n)) (qGenB n) := by
    have h1 := (part1 hn).2.2.2.2.2.2.1
    have h2 := congrArg (fun x => qMul x (qGenB n)) h1
    rw [qMul_assoc hn, qInv_mul hn, qMul_one] at h2
    exact h2
  have hab2 : qMul (qMul (qGenA n) (qGenB n)) (qMul (qGenA n) (qGenB n)) = qCentralZ n := by
    rw [qMul_assoc hn, ← qMul_assoc hn (qGenB n) (qGenA n) (qGenB n), hba,
        ← qMul_assoc hn, ← qMul_assoc hn, qMul_inv hn, qOne_mul, (part1 hn).2.2.2.2.1]
  rw [algAdd_mul, algMul_add, algMul_add, algBasis_mul K hn, hab2, algMul_one K hn, algOne_mul K hn,
      algOne_mul K hn, algAdd_assoc, ← algAdd_assoc K (algBasis K (qMul (qGenA n) (qGenB n))),
      algAdd_self, algZero_add]

private theorem algNormA_eq_one_add_Z_mul_halfNormA (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algMul K (algAdd K (algBasis K (qCentralZ n)) (algOne K n)) (algHalfNormA K n) = algNormA K n := by
  have hm := qHalf_eq_two_quarter hn
  have hq := qQuarter_ge_two hn
  have hm4 := qHalf_ge_four hn
  have hZinv : qInv (qCentralZ n) = qCentralZ n := by
    have hsq := ((part1 hn).2.2.2.2.2.2.2.1 (qCentralZ n)).mpr rfl |>.1
    have h1 := congrArg (fun t => qMul (qInv (qCentralZ n)) t) hsq
    rw [← qMul_assoc hn, qInv_mul hn, qOne_mul, qMul_one] at h1
    exact h1.symm
  funext g
  rw [algAdd_mul, algMul_basis_left, algOne_mul K hn, hZinv]
  rcases g with ⟨⟨i, hi⟩, hb⟩
  cases hb
  · have hqZ : (qMul (qCentralZ n) ⟨⟨i, hi⟩, false⟩).idx.val =
        if i < qQuarterOrder n then i + qQuarterOrder n else i - qQuarterOrder n := by
      dsimp only [qMul, qCentralZ]
      rw [Nat.mod_eq_of_lt (by omega : qQuarterOrder n < qHalfOrder n)]
      by_cases hlt : i < qQuarterOrder n
      · rw [if_pos hlt, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
      · rw [if_neg hlt]
        have : qQuarterOrder n + i = (i - qQuarterOrder n) + qHalfOrder n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hqZb : (qMul (qCentralZ n) ⟨⟨i, hi⟩, false⟩).hasB = false := rfl
    dsimp only [algAdd, algHalfNormA, algNormA]
    rw [hqZb, hqZ]
    simp only [Bool.not_false, true_and, ite_true]
    by_cases hlt : i < qQuarterOrder n
    · rw [if_pos hlt, if_neg (by omega), if_pos hlt, K.zero_add]
    · rw [if_neg hlt, if_pos (by omega), if_neg hlt, add_zero]
  · have hqZb : (qMul (qCentralZ n) ⟨⟨i, hi⟩, true⟩).hasB = true := rfl
    dsimp only [algAdd, algHalfNormA, algNormA]
    rw [hqZb]
    simp [K.zero_add]

private theorem algGenB_mul_T_add_T_mul_ab (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algAdd K (algMul K (algBasis K (qGenB n)) (algHalfNormA K n))
             (algMul K (algHalfNormA K n) (algBasis K (qMul (qGenA n) (qGenB n)))) =
      algMul K (algNormA K n) (algBasis K (qGenB n)) := by
  have hm := qHalf_eq_two_quarter hn
  have hq := qQuarter_ge_two hn
  have hm4 := qHalf_ge_four hn
  have hinv_ab : qInv (qMul (qGenA n) (qGenB n)) = qMul (qCentralZ n) (qMul (qGenA n) (qGenB n)) := by
    have hba : qMul (qGenB n) (qGenA n) = qMul (qInv (qGenA n)) (qGenB n) := by
      have h1 := (part1 hn).2.2.2.2.2.2.1
      have h2 := congrArg (fun x => qMul x (qGenB n)) h1
      rw [qMul_assoc hn, qInv_mul hn, qMul_one] at h2
      exact h2
    have hsq : qMul (qMul (qGenA n) (qGenB n)) (qMul (qGenA n) (qGenB n)) = qCentralZ n := by
      rw [qMul_assoc hn, ← qMul_assoc hn (qGenB n) (qGenA n) (qGenB n), hba,
          ← qMul_assoc hn, ← qMul_assoc hn, qMul_inv hn, qOne_mul, (part1 hn).2.2.2.2.1]
    have hZ2 : qMul (qCentralZ n) (qCentralZ n) = qOne n :=
      (((part1 hn).2.2.2.2.2.2.2.1 (qCentralZ n)).mpr rfl).1
    have h1 : qMul (qMul (qCentralZ n) (qMul (qGenA n) (qGenB n))) (qMul (qGenA n) (qGenB n)) = qOne n := by
      rw [qMul_assoc hn, hsq, hZ2]
    have h2 := congrArg (fun t => qMul t (qInv (qMul (qGenA n) (qGenB n)))) h1
    rw [qMul_assoc hn, qMul_inv hn, qMul_one, qOne_mul] at h2
    exact h2.symm
  funext g
  dsimp only [algAdd]
  rw [algMul_basis_left, algMul_basis_right K hn, algMul_basis_right K hn]
  rcases g with ⟨⟨i, hi⟩, hb⟩
  cases hb
  · have hb1 : (qMul (qInv (qGenB n)) ⟨⟨i, hi⟩, false⟩).hasB = true := rfl
    have hb2 : (qMul ⟨⟨i, hi⟩, false⟩ (qInv (qMul (qGenA n) (qGenB n)))).hasB = true := rfl
    have hb3 : (qMul ⟨⟨i, hi⟩, false⟩ (qInv (qGenB n))).hasB = true := rfl
    dsimp only [algHalfNormA, algNormA]
    rw [hb1, hb2, hb3]
    simp [K.zero_add]
  · have hb1 : (qMul (qInv (qGenB n)) ⟨⟨i, hi⟩, true⟩).hasB = false := rfl
    have hb2 : (qMul ⟨⟨i, hi⟩, true⟩ (qInv (qMul (qGenA n) (qGenB n)))).hasB = false := rfl
    have hb3 : (qMul ⟨⟨i, hi⟩, true⟩ (qInv (qGenB n))).hasB = false := rfl
    have hi1 : (qMul (qInv (qGenB n)) ⟨⟨i, hi⟩, true⟩).idx.val = (qHalfOrder n - i) % qHalfOrder n := by
      dsimp only [qMul, qInv, qGenB]
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : qQuarterOrder n < qHalfOrder n)]
      have : qQuarterOrder n + (qHalfOrder n - i) + qQuarterOrder n = (qHalfOrder n - i) + qHalfOrder n := by omega
      rw [this, Nat.add_mod_right]
    have hi2 : (qMul ⟨⟨i, hi⟩, true⟩ (qInv (qMul (qGenA n) (qGenB n)))).idx.val =
        (i + (qHalfOrder n - 1)) % qHalfOrder n := by
      rw [hinv_ab]
      dsimp only [qMul, qCentralZ, qGenA, qGenB]
      rw [Nat.mod_eq_of_lt (by omega : qQuarterOrder n < qHalfOrder n),
          Nat.mod_eq_of_lt (by omega : 1 < qHalfOrder n),
          Nat.add_zero, Nat.mod_eq_of_lt (by omega : 1 < qHalfOrder n),
          Nat.mod_eq_of_lt (by omega : qQuarterOrder n + 1 < qHalfOrder n)]
      have : i + (qHalfOrder n - (qQuarterOrder n + 1)) + qQuarterOrder n = i + (qHalfOrder n - 1) := by omega
      rw [this]
    dsimp only [algHalfNormA, algNormA]
    rw [hb1, hb2, hb3, hi1, hi2]
    simp only [Bool.not_false, true_and, ite_true]
    by_cases h0 : i = 0
    · subst h0
      rw [Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [if_pos (by omega), if_neg (by omega), add_zero]
    · have h2 : (i + (qHalfOrder n - 1)) % qHalfOrder n = i - 1 := by
        have : i + (qHalfOrder n - 1) = (i - 1) + qHalfOrder n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h1 : (qHalfOrder n - i) % qHalfOrder n = qHalfOrder n - i := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      by_cases hle : i ≤ qQuarterOrder n
      · rw [if_neg (by omega), if_pos (by omega), K.zero_add]
      · rw [if_pos (by omega), if_neg (by omega), add_zero]

private theorem algNormA_mul_ab1 (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algMul K (algNormA K n) (algAdd K (algBasis K (qMul (qGenA n) (qGenB n))) (algOne K n)) =
      algNormQ K n := by
  funext g
  rw [algMul_add, algMul_basis_right K hn, algMul_one K hn]
  dsimp only [algAdd, algNormA, algNormQ]
  rcases g with ⟨i, hb⟩
  cases hb
  · have h1 : (qMul ⟨i, false⟩ (qInv (qMul (qGenA n) (qGenB n)))).hasB = true := rfl
    rw [h1]; simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, K.zero_add]
  · have h1 : (qMul ⟨i, true⟩ (qInv (qMul (qGenA n) (qGenB n)))).hasB = false := rfl
    rw [h1]; simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, add_zero]

private theorem algNormA_b_mul_ab1 (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algMul K (algMul K (algNormA K n) (algBasis K (qGenB n)))
             (algAdd K (algBasis K (qMul (qGenA n) (qGenB n))) (algOne K n)) =
      algNormQ K n := by
  funext g
  rw [algMul_add, algMul_assoc K hn, algBasis_mul K hn, algMul_basis_right K hn,
      algMul_one K hn, algMul_basis_right K hn]
  dsimp only [algAdd, algNormA, algNormQ]
  have hba : (qMul (qGenB n) (qMul (qGenA n) (qGenB n))).hasB = false := rfl
  have hinv_ba : (qInv (qMul (qGenB n) (qMul (qGenA n) (qGenB n)))).hasB = false := by
    have : ∀ x : QElem n, x.hasB = false → (qInv x).hasB = false := fun x hx => by
      cases x with | mk _ b => cases b <;> simp_all [qInv]
    exact this _ hba
  have hmul_f : ∀ x : QElem n, (qMul x (qInv (qMul (qGenB n) (qMul (qGenA n) (qGenB n))))).hasB = x.hasB := by
    intro x
    have hy : qInv (qMul (qGenB n) (qMul (qGenA n) (qGenB n))) =
        ⟨(qInv (qMul (qGenB n) (qMul (qGenA n) (qGenB n)))).idx, false⟩ := qElem_ext rfl hinv_ba
    rw [hy]
    rcases x with ⟨_, xb⟩; cases xb <;> rfl
  cases g with
  | mk i hb =>
    cases hb
    · have h1 : (qMul ⟨i, false⟩ (qInv (qMul (qGenB n) (qMul (qGenA n) (qGenB n))))).hasB = false := hmul_f _
      have h2 : (qMul ⟨i, false⟩ (qInv (qGenB n))).hasB = true := rfl
      rw [h1, h2]
      simp [add_zero]
    · have h1 : (qMul ⟨i, true⟩ (qInv (qMul (qGenB n) (qMul (qGenA n) (qGenB n))))).hasB = true := hmul_f _
      have h2 : (qMul ⟨i, true⟩ (qInv (qGenB n))).hasB = false := rfl
      rw [h1, h2]
      simp [K.zero_add]

private theorem algNormA_add_normAb (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algAdd K (algNormA K n) (algMul K (algNormA K n) (algBasis K (qGenB n))) = algNormQ K n := by
  funext g
  rw [algMul_basis_right K hn]
  dsimp only [algAdd, algNormA, algNormQ]
  rcases g with ⟨i, hb⟩
  cases hb
  · have h1 : (qMul ⟨i, false⟩ (qInv (qGenB n))).hasB = true := rfl
    rw [h1]; simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
  · have h1 : (qMul ⟨i, true⟩ (qInv (qGenB n))).hasB = false := rfl
    rw [h1]; simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, K.zero_add]

private theorem algAdd_four_swap (K : Char2Field) {n : Nat} (a b c d : QAlg K n) :
    algAdd K (algAdd K a b) (algAdd K c d) = algAdd K (algAdd K a c) (algAdd K b d) := by
  rw [algAdd_assoc, algAdd_assoc]; congr 1
  rw [← algAdd_assoc, algAdd_comm K b c, algAdd_assoc]

private theorem resD1_comp_resD2 (K : Char2Field) {n : Nat} (hn : 3 ≤ n)
    (q : QAlg K n × QAlg K n) :
    resD1 K n (resD2 K n q) = algZero K n := by
  dsimp only [resD1, resD2]
  rw [algAdd_mul, algAdd_mul, algMul_assoc K hn, algMul_assoc K hn,
      algMul_assoc K hn, algMul_assoc K hn]
  rw [algHalfNormA_mul_genX K hn, algMul_genY_sq_eq K hn, algAB1_mul_genX K hn]
  rw [algAdd_four_swap, algAdd_self, algAdd_self, algZero_add]

private theorem resD2_comp_resD3 (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (w : QAlg K n) :
    resD2 K n (resD3 K n w) = (algZero K n, algZero K n) := by
  dsimp only [resD2, resD3]
  apply Prod.ext <;> dsimp only
  · rw [algMul_assoc K hn, algMul_assoc K hn, algGenX_mul_halfNormA K hn, algAB1_sq K hn, algAdd_self]
  · rw [algMul_assoc K hn, algMul_assoc K hn, algAB1_mul_genX K hn, algAdd_self]

private theorem resD3_comp_resD4 (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (z : QAlg K n) :
    resD3 K n (resD4 K n z) = (algZero K n, algZero K n) := by
  have hNq_right : ∀ g : QElem n, algMul K (algNormQ K n) (algBasis K g) = algNormQ K n := fun g => by
    rw [algMul_basis_right K hn]; rfl
  dsimp only [resD3, resD4]
  apply Prod.ext <;> dsimp only
  · rw [algMul_assoc K hn]; dsimp only [algGenX]
    rw [algMul_add, hNq_right, algMul_one K hn, algAdd_self, algMul_zero]
  · rw [algMul_assoc K hn]
    rw [algMul_add, hNq_right, algMul_one K hn, algAdd_self, algMul_zero]

private theorem resD4_comp_resD1 (K : Char2Field) {n : Nat} (hn : 3 ≤ n)
    (p : QAlg K n × QAlg K n) :
    resD4 K n (resD1 K n p) = algZero K n := by
  dsimp only [resD4, resD1]
  rw [algNormQ_mul_eq K, algAug_add, algAug_mul K hn, algAug_mul K hn]
  have hX : algAug K (algGenX K n) = K.zero := by
    dsimp only [algGenX]; rw [algAug_add, algAug_basis, algAug_one, K.add_self]
  have hY : algAug K (algGenY K n) = K.zero := by
    dsimp only [algGenY]; rw [algAug_add, algAug_basis, algAug_one, K.add_self]
  rw [hX, hY, mul_zero, mul_zero, K.zero_add, algSmul_zero]

private theorem part4 (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    (∀ c : K.carrier, ∃ r : QAlg K n, algAug K r = c) ∧
    (∀ r : QAlg K n, algAug K r = K.zero ↔ ∃ p, resD1 K n p = r) ∧
    (∀ p : QAlg K n × QAlg K n, resD1 K n p = algZero K n ↔ ∃ q, resD2 K n q = p) ∧
    (∀ q : QAlg K n × QAlg K n, resD2 K n q = (algZero K n, algZero K n) ↔ ∃ w, resD3 K n w = q) ∧
    (∀ w : QAlg K n, resD3 K n w = (algZero K n, algZero K n) ↔ ∃ z, resD4 K n z = w) ∧
    (∀ z : QAlg K n, resD4 K n z = algZero K n ↔ ∃ p, resD1 K n p = z) := by
  have hker_eps : ∀ r : QAlg K n, algAug K r = K.zero ↔ ∃ p, resD1 K n p = r := by
    intro r
    constructor
    · intro hr
      rcases decomp_mod_genX K hn r with ⟨v, hv⟩
      have hc : aCosetSum K r false = aCosetSum K r true := by
        apply eq_of_add_eq_zero K
        rw [← algAug_eq_aCosetSum, hr]
      let c := aCosetSum K r false
      refine ⟨(v, algSmul K c (algOne K n)), ?_⟩
      dsimp only [resD1]
      have hce : aCosetSum K r true = c := hc.symm
      refine (hv.trans ?_).symm
      rw [hce, algSmul_mul_left, algOne_mul K hn, algAdd_comm]
      congr 1
      dsimp only [algGenY]
      rw [algSmul_add, algAdd_comm]
    · rintro ⟨p, rfl⟩
      dsimp only [resD1]
      rw [algAug_add, algAug_mul K hn, algAug_mul K hn]
      have hX : algAug K (algGenX K n) = K.zero := by
        dsimp only [algGenX]; rw [algAug_add, algAug_basis, algAug_one, K.add_self]
      have hY : algAug K (algGenY K n) = K.zero := by
        dsimp only [algGenY]; rw [algAug_add, algAug_basis, algAug_one, K.add_self]
      rw [hX, hY, mul_zero, mul_zero, K.zero_add]
  refine ⟨fun c => ⟨algSmul K c (algOne K n), by rw [algAug_smul, algAug_one, mul_one]⟩,
          hker_eps, ?_, ?_, ?_, ?_⟩
  -- Exactness at d1: ker d1 = im d2
  · intro ⟨x, y⟩
    constructor
    · intro hd1
      rcases decomp_mod_genX K hn y with ⟨v, hv⟩
      let c0 := aCosetSum K y false
      let c1 := aCosetSum K y true
      let y' := algAdd K (algSmul K c0 (algOne K n)) (algSmul K c1 (algBasis K (qGenB n)))
      let ab1 := algAdd K (algBasis K (qMul (qGenA n) (qGenB n))) (algOne K n)
      let x' := algAdd K x (algMul K v ab1)
      have hd1' : resD1 K n (x', y') = algZero K n := by
        have hsum : (x', y') = (algAdd K x (resD2 K n (algZero K n, v)).1,
                                algAdd K y (resD2 K n (algZero K n, v)).2) := by
          apply Prod.ext
          · dsimp only [x', resD2, ab1]; rw [algZero_mul, algZero_add]
          · dsimp only [y', resD2]
            rw [algZero_mul, algZero_add, hv, algAdd_assoc, algAdd_self, algAdd_zero]
        dsimp only [resD1] at hd1 ⊢
        rw [show x' = algAdd K x (resD2 K n (algZero K n, v)).1 from congrArg Prod.fst hsum,
            show y' = algAdd K y (resD2 K n (algZero K n, v)).2 from congrArg Prod.snd hsum]
        rw [algAdd_mul, algAdd_mul]
        have hcomp := resD1_comp_resD2 K hn (algZero K n, v)
        dsimp only [resD1] at hcomp
        rw [algAdd_four_swap, hd1, hcomp, algZero_add]
      -- Extract c0 = c1 by taking aCosetSum on the `true` coset of `resD1 (x', y') = 0`
      have hc01 : c0 = c1 := by
        have hsum_t := congrArg (fun r => aCosetSum K r true) hd1'
        have hzero_t : aCosetSum K (algZero K n) true = K.zero := fieldSum_zero K _
        have hadd_t : ∀ (r s : QAlg K n), aCosetSum K (algAdd K r s) true = K.add (aCosetSum K r true) (aCosetSum K s true) :=
          fun r s => fieldSum_add K _ _ _
        dsimp only [resD1] at hsum_t
        rw [hadd_t, aCosetSum_mul_genX K hn, K.zero_add, hzero_t] at hsum_t
        have hy'Y : algMul K y' (algGenY K n) =
            algAdd K (algAdd K (algSmul K c0 (algBasis K (qGenB n))) (algSmul K c0 (algOne K n)))
                     (algAdd K (algSmul K c1 (algBasis K (qCentralZ n))) (algSmul K c1 (algBasis K (qGenB n)))) := by
          dsimp only [y', algGenY]
          rw [algAdd_mul, algSmul_mul_left, algSmul_mul_left, algOne_mul K hn, algSmul_add,
              algMul_add, algBasis_mul K hn, (part1 hn).2.2.2.2.1, algMul_one K hn, algSmul_add]
        have hcs_false : ∀ g : QElem n, g.hasB = false → aCosetSum K (algBasis K g) true = K.zero := fun g hg => by
          dsimp only [aCosetSum]
          rw [fieldSum_congr K (fun i _ => algBasis_ne K (fun heq => by
            have := congrArg QElem.hasB heq; dsimp only at this; rw [hg] at this; cases this)), fieldSum_zero]
        have hcs_b : aCosetSum K (algBasis K (qGenB n)) true = K.one := by
          dsimp only [aCosetSum]
          rw [fieldSum_eq_single K (List.nodup_finRange (qHalfOrder n)) (List.mem_finRange (⟨0, Nat.two_pow_pos (n - 1)⟩ : Fin (qHalfOrder n)))]
          · exact algBasis_self K (qGenB n)
          · intro i _ hne
            exact algBasis_ne K (fun heq => hne (Fin.ext (congrArg (fun t => t.idx.val) heq)))
        have hcs_smul : ∀ (c : K.carrier) (r : QAlg K n), aCosetSum K (algSmul K c r) true = K.mul c (aCosetSum K r true) :=
          fun c r => fieldSum_mul_left K _ c _
        rw [hy'Y, hadd_t, hadd_t, hadd_t, hcs_smul, hcs_smul, hcs_smul, hcs_smul,
            hcs_b, show aCosetSum K (algOne K n) true = K.zero from hcs_false (qOne n) rfl, hcs_false (qCentralZ n) rfl,
            mul_one, mul_zero, mul_zero, mul_one, add_zero, K.zero_add] at hsum_t
        exact eq_of_add_eq_zero K hsum_t
      -- Now y' = c0 * (b + 1) = (c0 * 1) * Y
      let u1 := algSmul K c0 (algOne K n)
      let x'' := algAdd K x' (algMul K u1 (algHalfNormA K n))
      have hx''X : algMul K x'' (algGenX K n) = algZero K n := by
        dsimp only [x'', u1]
        rw [algAdd_mul, algMul_assoc K hn, algSmul_mul_left, algOne_mul K hn, algHalfNormA_mul_genX K hn]
        dsimp only [resD1] at hd1'
        have hy'Y2 : algMul K y' (algGenY K n) = algSmul K c0 (algAdd K (algBasis K (qCentralZ n)) (algOne K n)) := by
          have hy'eq : y' = algSmul K c0 (algGenY K n) := by
            dsimp only [y', algGenY]; rw [← hc01, algSmul_add, algAdd_comm]
          rw [hy'eq, algSmul_mul_left, algMul_genY_sq_eq K hn]
        rw [hy'Y2] at hd1'
        exact hd1'
      rcases (algMul_genX_eq_zero_iff K hn x'').mp hx''X with ⟨α, β, hx''eq⟩
      -- Explicit preimages: d2(1+b, T) = (N_a b, 0), d2(1+b, T + N_a) = (N_a, 0)
      have hd2_Nab : resD2 K n (algGenY K n, algHalfNormA K n) =
          (algMul K (algNormA K n) (algBasis K (qGenB n)), algZero K n) := by
        dsimp only [resD2]
        apply Prod.ext <;> dsimp only
        · dsimp only [algGenY]
          rw [algAdd_mul, algOne_mul K hn, algMul_add, algMul_one K hn]
          rw [algAdd_four_swap, algAdd_self, algAdd_zero]
          exact algGenB_mul_T_add_T_mul_ab K hn
        · rw [algMul_genY_sq_eq K hn, algHalfNormA_mul_genX K hn, algAdd_self]
      have hd2_Na : resD2 K n (algGenY K n, algAdd K (algHalfNormA K n) (algNormA K n)) =
          (algNormA K n, algZero K n) := by
        have hNaX : algMul K (algNormA K n) (algGenX K n) = algZero K n :=
          (algMul_genX_eq_zero_iff K hn (algNormA K n)).mpr ⟨K.one, K.zero, by
            rw [algSmul_one, algSmul_zero, algAdd_zero]⟩
        have hfst_Nab : algAdd K (algMul K (algGenY K n) (algHalfNormA K n))
            (algMul K (algHalfNormA K n) ab1) = algMul K (algNormA K n) (algBasis K (qGenB n)) :=
          congrArg Prod.fst hd2_Nab
        have hsnd_Nab : algAdd K (algMul K (algGenY K n) (algGenY K n))
            (algMul K (algHalfNormA K n) (algGenX K n)) = algZero K n :=
          congrArg Prod.snd hd2_Nab
        dsimp only [resD2]
        apply Prod.ext <;> dsimp only
        · rw [algAdd_mul, ← algAdd_assoc]
          change algAdd K (algAdd K (algMul K (algGenY K n) (algHalfNormA K n))
              (algMul K (algHalfNormA K n) ab1)) (algMul K (algNormA K n) ab1) = algNormA K n
          rw [hfst_Nab, algNormA_mul_ab1 K hn, ← algNormA_add_normAb K hn,
              algAdd_comm K (algNormA K n), ← algAdd_assoc, algAdd_self, algZero_add]
        · rw [algAdd_mul, ← algAdd_assoc, hsnd_Nab, algZero_add, hNaX]
      -- Combine u = u1 + α*(1+b) + β*(1+b), w = v + α*(T+N_a) + β*T
      let u := algAdd K u1 (algAdd K (algSmul K α (algGenY K n)) (algSmul K β (algGenY K n)))
      let w := algAdd K v (algAdd K (algSmul K α (algAdd K (algHalfNormA K n) (algNormA K n)))
                                    (algSmul K β (algHalfNormA K n)))
      refine ⟨(u, w), ?_⟩
      apply Prod.ext <;> dsimp only [resD2, u, w]
      · rw [algAdd_mul, algAdd_mul, algAdd_mul, algAdd_mul, algSmul_mul_left, algSmul_mul_left,
            algSmul_mul_left, algSmul_mul_left, algSmul_mul_left]
        rw [algAdd_four_swap, algAdd_four_swap K (algSmul K α _) (algSmul K β _) (algSmul K α _) (algSmul K β _), ← algSmul_add, ← algSmul_add]
        have hfst_Na : algAdd K (algMul K (algGenY K n) (algHalfNormA K n))
            (algMul K (algAdd K (algHalfNormA K n) (algNormA K n)) ab1) = algNormA K n :=
          congrArg Prod.fst hd2_Na
        have hfst_Nab : algAdd K (algMul K (algGenY K n) (algHalfNormA K n))
            (algMul K (algHalfNormA K n) ab1) = algMul K (algNormA K n) (algBasis K (qGenB n)) :=
          congrArg Prod.fst hd2_Nab
        rw [← algSmul_mul_left K c0 (algOne K n) (algHalfNormA K n)]
        change algAdd K (algAdd K (algMul K u1 (algHalfNormA K n)) (algMul K v ab1))
          (algAdd K (algSmul K α (algAdd K (algMul K (algGenY K n) (algHalfNormA K n))
              (algMul K (algAdd K (algHalfNormA K n) (algNormA K n)) ab1)))
            (algSmul K β (algAdd K (algMul K (algGenY K n) (algHalfNormA K n))
              (algMul K (algHalfNormA K n) ab1)))) = x
        rw [hfst_Na, hfst_Nab, ← hx''eq]
        dsimp only [x'', x']
        rw [algAdd_comm K (algMul K u1 (algHalfNormA K n)) (algMul K v ab1),
            algAdd_four_swap, algAdd_self, algAdd_zero, algAdd_comm K x,
            ← algAdd_assoc, algAdd_self, algZero_add]
      · rw [algAdd_mul, algAdd_mul, algAdd_mul, algAdd_mul, algSmul_mul_left, algSmul_mul_left,
            algSmul_mul_left, algSmul_mul_left, algSmul_mul_left]
        rw [algAdd_four_swap, algAdd_four_swap K (algSmul K α _) (algSmul K β _) (algSmul K α _) (algSmul K β _), ← algSmul_add, ← algSmul_add]
        have hsnd_Na : algAdd K (algMul K (algGenY K n) (algGenY K n))
            (algMul K (algAdd K (algHalfNormA K n) (algNormA K n)) (algGenX K n)) = algZero K n :=
          congrArg Prod.snd hd2_Na
        have hsnd_Nab : algAdd K (algMul K (algGenY K n) (algGenY K n))
            (algMul K (algHalfNormA K n) (algGenX K n)) = algZero K n :=
          congrArg Prod.snd hd2_Nab
        rw [hsnd_Na, hsnd_Nab]
        have hsz : ∀ c, algSmul K c (algZero K n) = algZero K n := fun c => funext fun _ => mul_zero K c
        rw [hsz, hsz, algAdd_zero, algAdd_zero]
        rw [algOne_mul K hn]
        refine (hv.trans ?_).symm
        rw [show aCosetSum K y true = c0 from hc01.symm]
        congr 1
        dsimp only [algGenY]
        rw [algSmul_add, algAdd_comm]
    · rintro ⟨q, hq⟩
      rw [← hq]
      exact resD1_comp_resD2 K hn q
  -- Exactness at d2: ker d2 = im d3
  · intro ⟨u, v⟩
    constructor
    · intro hd2
      rcases decomp_mod_genX K hn u with ⟨w, hw⟩
      let c0 := aCosetSum K u false
      let c1 := aCosetSum K u true
      let ab1 := algAdd K (algBasis K (qMul (qGenA n) (qGenB n))) (algOne K n)
      let u' := algAdd K (algSmul K c0 (algOne K n)) (algSmul K c1 (algBasis K (qGenB n)))
      let v' := algAdd K v (algMul K w ab1)
      have hd2' : resD2 K n (u', v') = (algZero K n, algZero K n) := by
        have hcomp := resD2_comp_resD3 K hn w
        have hu' : u' = algAdd K u (resD3 K n w).1 := by
          dsimp only [u', resD3]; rw [hw, algAdd_assoc, algAdd_self, algAdd_zero]
        have hv' : v' = algAdd K v (resD3 K n w).2 := rfl
        have hlin : resD2 K n (algAdd K u (resD3 K n w).1, algAdd K v (resD3 K n w).2) =
            (algAdd K (resD2 K n (u, v)).1 (resD2 K n (resD3 K n w)).1,
             algAdd K (resD2 K n (u, v)).2 (resD2 K n (resD3 K n w)).2) := by
          dsimp only [resD2]
          apply Prod.ext <;> dsimp only
          · rw [algAdd_mul, algAdd_mul, algAdd_four_swap]
          · rw [algAdd_mul, algAdd_mul, algAdd_four_swap]
        rw [hu', hv', hlin, hd2, hcomp]
        exact Prod.ext (algZero_add K _) (algZero_add K _)
      have heq1 : algAdd K (algMul K u' (algHalfNormA K n)) (algMul K v' ab1) = algZero K n :=
        congrArg Prod.fst hd2'
      have heq2 : algAdd K (algMul K u' (algGenY K n)) (algMul K v' (algGenX K n)) = algZero K n :=
        congrArg Prod.snd hd2'
      -- From heq2, taking `aCosetSum _ true` gives c0 = c1
      have hc01 : c0 = c1 := by
        have hsum_t := congrArg (fun r => aCosetSum K r true) heq2
        have hzero_t : aCosetSum K (algZero K n) true = K.zero := fieldSum_zero K _
        have hadd_t : ∀ (r s : QAlg K n), aCosetSum K (algAdd K r s) true = K.add (aCosetSum K r true) (aCosetSum K s true) :=
          fun r s => fieldSum_add K _ _ _
        rw [hadd_t, aCosetSum_mul_genX K hn, add_zero, hzero_t] at hsum_t
        have hu'Y : algMul K u' (algGenY K n) =
            algAdd K (algAdd K (algSmul K c0 (algBasis K (qGenB n))) (algSmul K c0 (algOne K n)))
                     (algAdd K (algSmul K c1 (algBasis K (qCentralZ n))) (algSmul K c1 (algBasis K (qGenB n)))) := by
          dsimp only [u', algGenY]
          rw [algAdd_mul, algSmul_mul_left, algSmul_mul_left, algOne_mul K hn, algSmul_add,
              algMul_add, algBasis_mul K hn, (part1 hn).2.2.2.2.1, algMul_one K hn, algSmul_add]
        have hcs_false : ∀ g : QElem n, g.hasB = false → aCosetSum K (algBasis K g) true = K.zero := fun g hg => by
          dsimp only [aCosetSum]
          rw [fieldSum_congr K (fun i _ => algBasis_ne K (fun heq => by
            have := congrArg QElem.hasB heq; dsimp only at this; rw [hg] at this; cases this)), fieldSum_zero]
        have hcs_b : aCosetSum K (algBasis K (qGenB n)) true = K.one := by
          dsimp only [aCosetSum]
          rw [fieldSum_eq_single K (List.nodup_finRange (qHalfOrder n)) (List.mem_finRange (⟨0, Nat.two_pow_pos (n - 1)⟩ : Fin (qHalfOrder n)))]
          · exact algBasis_self K (qGenB n)
          · intro i _ hne
            exact algBasis_ne K (fun heq => hne (Fin.ext (congrArg (fun t => t.idx.val) heq)))
        have hcs_smul : ∀ (c : K.carrier) (r : QAlg K n), aCosetSum K (algSmul K c r) true = K.mul c (aCosetSum K r true) :=
          fun c r => fieldSum_mul_left K _ c _
        rw [hu'Y, hadd_t, hadd_t, hadd_t, hcs_smul, hcs_smul, hcs_smul, hcs_smul,
            hcs_b, show aCosetSum K (algOne K n) true = K.zero from hcs_false (qOne n) rfl, hcs_false (qCentralZ n) rfl,
            mul_one, mul_zero, mul_zero, mul_one, add_zero, K.zero_add] at hsum_t
        exact eq_of_add_eq_zero K hsum_t
      have hu'eq : u' = algSmul K c0 (algGenY K n) := by
        dsimp only [u', algGenY]; rw [← hc01, algSmul_add, algAdd_comm]
      -- From heq2: (v' + c0 * T) * X = 0
      have hv'X : algMul K (algAdd K v' (algSmul K c0 (algHalfNormA K n))) (algGenX K n) = algZero K n := by
        rw [algAdd_mul, algSmul_mul_left, algHalfNormA_mul_genX K hn]
        rw [hu'eq, algSmul_mul_left, algMul_genY_sq_eq K hn] at heq2
        rw [algAdd_comm]; exact heq2
      rcases (algMul_genX_eq_zero_iff K hn _).mp hv'X with ⟨α, β, hv'eq⟩
      have hv'form : v' = algAdd K (algSmul K c0 (algHalfNormA K n))
                                   (algAdd K (algSmul K α (algNormA K n))
                                             (algSmul K β (algMul K (algNormA K n) (algBasis K (qGenB n))))) := by
        have h1 := congrArg (algAdd K (algSmul K c0 (algHalfNormA K n))) hv'eq
        rw [algAdd_comm K v', ← algAdd_assoc, algAdd_self, algZero_add] at h1
        exact h1
      -- Substitute u' and v' into heq1: c0 * N_a b + (α + β) * N_Q = 0
      rw [hu'eq, hv'form, algSmul_mul_left, algAdd_mul, algAdd_mul,
          algSmul_mul_left, algSmul_mul_left, algSmul_mul_left] at heq1
      rw [algNormA_mul_ab1 K hn, algNormA_b_mul_ab1 K hn] at heq1
      have hTterm : algAdd K (algMul K (algGenY K n) (algHalfNormA K n)) (algMul K (algHalfNormA K n) ab1) =
          algMul K (algNormA K n) (algBasis K (qGenB n)) := by
        dsimp only [algGenY, ab1]
        rw [algAdd_mul, algOne_mul K hn, algMul_add, algMul_one K hn,
            algAdd_four_swap, algAdd_self, algAdd_zero]
        exact algGenB_mul_T_add_T_mul_ab K hn
      rw [← algAdd_assoc, ← algSmul_add, hTterm] at heq1
      -- Evaluate heq1 at `qOne n` to get `α = β`, then at `qGenB n` to get `c0 = 0`
      have hαβ : α = β := by
        have h1 := congrFun heq1 (qOne n)
        dsimp only [algAdd, algSmul, algNormQ, algZero] at h1
        rw [algMul_basis_right K hn] at h1
        have hb1 : (qMul (qOne n) (qInv (qGenB n))).hasB = true := rfl
        dsimp only [algNormA] at h1
        rw [hb1] at h1
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, mul_zero, K.zero_add, mul_one] at h1
        exact eq_of_add_eq_zero K h1
      have hc0_zero : c0 = K.zero := by
        have h1 := congrFun heq1 (qGenB n)
        dsimp only [algAdd, algSmul, algNormQ, algZero] at h1
        rw [hαβ, K.add_self, add_zero, algMul_basis_right K hn] at h1
        dsimp only at h1
        rw [qMul_inv hn] at h1
        dsimp only [algNormA, qOne] at h1
        simp only [Bool.not_false, ite_true, mul_one] at h1
        exact h1
      -- Therefore u' = 0 and v' = α * N_Q = d3(α * N_a).2!
      refine ⟨algAdd K w (algSmul K α (algNormA K n)), ?_⟩
      dsimp only [resD3]
      apply Prod.ext <;> dsimp only
      · rw [algAdd_mul, algSmul_mul_left]
        have hNaX : algMul K (algNormA K n) (algGenX K n) = algZero K n :=
          (algMul_genX_eq_zero_iff K hn (algNormA K n)).mpr ⟨K.one, K.zero, by
            rw [algSmul_one, algSmul_zero, algAdd_zero]⟩
        rw [hNaX, show algSmul K α (algZero K n) = algZero K n from funext fun _ => mul_zero K α, algAdd_zero]
        have hc1_zero : aCosetSum K u true = K.zero := hc01.symm.trans hc0_zero
        have hc0_zero' : aCosetSum K u false = K.zero := hc0_zero
        refine (hw.trans ?_).symm
        rw [hc0_zero', hc1_zero, algSmul_zero, algSmul_zero, algAdd_zero, algZero_add]
      · rw [algAdd_mul, algSmul_mul_left, algNormA_mul_ab1 K hn]
        have hv'simp : v' = algSmul K α (algNormQ K n) := by
          rw [hv'form, hc0_zero, algSmul_zero, algZero_add, ← hαβ, ← algSmul_add, algNormA_add_normAb K hn]
        dsimp only [v'] at hv'simp
        have h1 := congrArg (algAdd K (algMul K w ab1)) hv'simp
        rw [algAdd_comm K v (algMul K w ab1), ← algAdd_assoc, algAdd_self, algZero_add] at h1
        exact h1.symm
    · rintro ⟨w, hw⟩
      rw [← hw]
      exact resD2_comp_resD3 K hn w
  -- Exactness at d3: ker d3 = im d4
  · intro w
    constructor
    · intro hd3
      have hX : algMul K w (algGenX K n) = algZero K n := congrArg Prod.fst hd3
      have hAB : algMul K w (algAdd K (algBasis K (qMul (qGenA n) (qGenB n))) (algOne K n)) = algZero K n :=
        congrArg Prod.snd hd3
      rcases (algMul_genX_eq_zero_iff K hn w).mp hX with ⟨α, β, rfl⟩
      rw [algAdd_mul, algSmul_mul_left, algSmul_mul_left,
          algNormA_mul_ab1 K hn, algNormA_b_mul_ab1 K hn] at hAB
      have hαβ : α = β := by
        have h1 := congrFun hAB (qOne n)
        dsimp only [algAdd, algSmul, algNormQ, algZero] at h1
        rw [mul_one, mul_one] at h1
        exact eq_of_add_eq_zero K h1
      refine ⟨algSmul K α (algOne K n), ?_⟩
      dsimp only [resD4]
      rw [algNormQ_mul_eq K, algAug_smul, algAug_one, mul_one, ← hαβ, ← algSmul_add, algNormA_add_normAb K hn]
    · rintro ⟨z, rfl⟩
      exact resD3_comp_resD4 K hn z
  -- Exactness at d4: ker d4 = im d1
  · intro z
    constructor
    · intro hd4
      dsimp only [resD4] at hd4
      rw [algNormQ_mul_eq K] at hd4
      have haug : algAug K z = K.zero := by
        have h1 := congrFun hd4 (qOne n)
        dsimp only [algSmul, algNormQ, algZero] at h1
        rw [mul_one] at h1
        exact h1
      exact (hker_eps z).mp haug
    · rintro ⟨p, rfl⟩
      exact resD4_comp_resD1 K hn p

/-! ### Section 6: Part 5 — One-parameter family of 2D indecomposable `K[Q_{2^n}]`-modules -/

private def kronCoeff (K : Char2Field) {n : Nat} (lam : K.carrier) (g : QElem n) : K.carrier :=
  K.add (if g.idx.val % 2 = 1 then K.one else K.zero)
        (if g.hasB then lam else K.zero)

private theorem kronCoeff_mul (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (lam : K.carrier)
    (g₁ g₂ : QElem n) :
    kronCoeff K lam (qMul g₁ g₂) = K.add (kronCoeff K lam g₁) (kronCoeff K lam g₂) := by
  have hm := qHalf_eq_two_quarter hn
  have hq := qQuarter_ge_two hn
  have hm_even : qHalfOrder n % 2 = 0 := by omega
  have hh_even : qQuarterOrder n % 2 = 0 := by
    dsimp only [qQuarterOrder]
    have h1 : n - 2 = (n - 3) + 1 := by omega
    rw [h1, Nat.pow_succ]; omega
  have hmod_even : ∀ a : Nat, (a % qHalfOrder n) % 2 = a % 2 := fun a => by
    have h2 : 2 ∣ qHalfOrder n := ⟨qQuarterOrder n, hm⟩
    exact Nat.mod_mod_of_dvd a h2
  have hsub_par : ∀ y : Nat, y < qHalfOrder n → (qHalfOrder n - y) % 2 = y % 2 := fun y hy => by omega
  rcases g₁ with ⟨⟨i₁, hi₁⟩, b₁⟩
  rcases g₂ with ⟨⟨i₂, hi₂⟩, b₂⟩
  have hpar_add : ∀ a b : Nat,
      (if (a + b) % 2 = 1 then K.one else K.zero) =
        K.add (if a % 2 = 1 then K.one else K.zero) (if b % 2 = 1 then K.one else K.zero) := fun a b => by
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), K.zero_add]
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), K.zero_add]
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), add_zero]
    · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), K.add_self]
  cases b₁ <;> cases b₂ <;> dsimp only [kronCoeff, qMul]
  · rw [hmod_even, hpar_add]
    simp only [Bool.false_eq_true, ite_false, add_zero]
  · rw [hmod_even, hpar_add]
    simp only [Bool.false_eq_true, ite_true, ite_false, add_zero, K.add_assoc]
  · rw [hmod_even]
    have hp : (i₁ + (qHalfOrder n - i₂)) % 2 = (i₁ + i₂) % 2 := by
      have := hsub_par i₂ hi₂; omega
    rw [hp, hpar_add]
    simp only [Bool.false_eq_true, ite_true, ite_false, add_zero]
    rw [K.add_assoc, K.add_comm (if i₂ % 2 = 1 then K.one else K.zero) lam, ← K.add_assoc]
  · rw [hmod_even]
    have hp : (i₁ + (qHalfOrder n - i₂) + qQuarterOrder n) % 2 = (i₁ + i₂) % 2 := by
      have := hsub_par i₂ hi₂; omega
    rw [hp, hpar_add]
    simp only [Bool.false_eq_true, ite_true, ite_false, add_zero]
    rw [K.add_assoc, ← K.add_assoc lam, K.add_comm lam (if i₂ % 2 = 1 then K.one else K.zero),
        K.add_assoc, K.add_self, add_zero]

private def kronMod (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (lam : K.carrier) : QMod K n where
  carrier := K.carrier × K.carrier
  zero := (K.zero, K.zero)
  add u v := (K.add u.1 v.1, K.add u.2 v.2)
  smul c u := (K.mul c u.1, K.mul c u.2)
  act g u := (K.add u.1 (K.mul (kronCoeff K lam g) u.2), u.2)
  add_assoc u v w := Prod.ext (K.add_assoc _ _ _) (K.add_assoc _ _ _)
  add_comm u v := Prod.ext (K.add_comm _ _) (K.add_comm _ _)
  zero_add u := Prod.ext (K.zero_add _) (K.zero_add _)
  add_self u := Prod.ext (K.add_self _) (K.add_self _)
  smul_add c u v := Prod.ext (K.left_distrib _ _ _) (K.left_distrib _ _ _)
  add_smul c d u := Prod.ext (right_distrib K _ _ _) (right_distrib K _ _ _)
  mul_smul c d u := Prod.ext (K.mul_assoc _ _ _) (K.mul_assoc _ _ _)
  one_smul u := Prod.ext (K.one_mul _) (K.one_mul _)
  act_one u := by
    apply Prod.ext
    · dsimp only [kronCoeff, qOne]
      rw [if_neg (by decide), if_neg (by decide), K.zero_add, zero_mul, add_zero]
    · rfl
  act_mul g h u := by
    apply Prod.ext
    · rw [kronCoeff_mul K hn, right_distrib, K.add_comm (K.mul (kronCoeff K lam g) u.2), ← K.add_assoc]
    · rfl
  act_add g u v := by
    apply Prod.ext
    · rw [K.left_distrib, K.add_assoc, K.add_assoc]
      congr 1
      rw [← K.add_assoc v.1, K.add_comm v.1, K.add_assoc]
    · rfl
  act_smul g c u := by
    apply Prod.ext
    · rw [K.left_distrib, ← K.mul_assoc, K.mul_comm (kronCoeff K lam g) c, K.mul_assoc]
    · rfl

private theorem kronCoeff_genA (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (lam : K.carrier) :
    kronCoeff K lam (qGenA n) = K.one := by
  have hm4 := qHalf_ge_four hn
  have h1 : 1 % qHalfOrder n = 1 := Nat.mod_eq_of_lt (by omega)
  dsimp only [kronCoeff, qGenA]
  simp only [h1, Bool.false_eq_true, ite_true, ite_false, add_zero]

private theorem kronCoeff_genB (K : Char2Field) {n : Nat} (lam : K.carrier) :
    kronCoeff K lam (qGenB n) = lam := by
  dsimp only [kronCoeff, qGenB]
  rw [if_neg (by decide), if_pos rfl, K.zero_add]

private theorem part5 (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    ∃ M : K.carrier → QMod K n,
      (∀ lam : K.carrier, (M lam).carrier = (K.carrier × K.carrier)) ∧
      (∀ lam : K.carrier, IsIndecomposableMod (M lam)) ∧
      (∀ lam mu : K.carrier, ModIso (M lam) (M mu) → lam = mu) := by
  refine ⟨kronMod K hn, fun _ => rfl, ?_, ?_⟩
  -- Indecomposability of M_λ
  · intro lam
    refine ⟨⟨(K.one, K.zero), fun h => K.zero_ne_one (congrArg Prod.fst h).symm⟩, ?_⟩
    intro U W hU hW hspan hdisj
    -- Any submodule containing a vector with nonzero second coordinate contains (1, 0)
    have hcont : ∀ S : (K.carrier × K.carrier) → Prop, IsSubmodule (kronMod K hn lam) S →
        (∃ x y, S (x, y) ∧ y ≠ K.zero) → S (K.one, K.zero) := by
      rintro S ⟨_, hadd, hsmul, hact⟩ ⟨x, y, hxy, hy0⟩
      have ha := hact (qGenA n) (x, y) hxy
      dsimp only [kronMod] at ha
      rw [kronCoeff_genA K hn, K.one_mul] at ha
      have hdiff := hadd (K.add x y, y) (x, y) ha hxy
      dsimp only [kronMod] at hdiff
      rw [K.add_comm x y, K.add_assoc, K.add_self, add_zero, K.add_self] at hdiff
      have hsc := hsmul (K.inv y) (y, K.zero) hdiff
      dsimp only [kronMod] at hsc
      rw [inv_mul_cancel K hy0, mul_zero] at hsc
      exact hsc
    -- Any submodule containing a nonzero vector (x, 0) also contains (1, 0)
    have hcont0 : ∀ S : (K.carrier × K.carrier) → Prop, IsSubmodule (kronMod K hn lam) S →
        (∃ x, S (x, K.zero) ∧ x ≠ K.zero) → S (K.one, K.zero) := by
      rintro S ⟨_, _, hsmul, _⟩ ⟨x, hx0, hne⟩
      have hsc := hsmul (K.inv x) (x, K.zero) hx0
      dsimp only [kronMod] at hsc
      rw [inv_mul_cancel K hne, mul_zero] at hsc
      exact hsc
    rcases hspan (K.zero, K.one) with ⟨⟨u1, u2⟩, ⟨w1, w2⟩, hu, hw, hsum⟩
    have h2 : K.one = K.add u2 w2 := congrArg Prod.snd hsum
    by_cases hu2 : u2 = K.zero
    · have hw2 : w2 ≠ K.zero := by
        intro hw0
        rw [hu2, hw0, K.zero_add] at h2
        exact K.zero_ne_one h2.symm
      have hW10 : W (K.one, K.zero) := hcont W hW ⟨w1, w2, hw, hw2⟩
      left
      intro ⟨x1, x2⟩ hx
      by_cases hx2 : x2 = K.zero
      · subst hx2
        by_cases hx1 : x1 = K.zero
        · subst hx1; rfl
        · have hU10 : U (K.one, K.zero) := hcont0 U hU ⟨x1, hx, hx1⟩
          exact absurd (congrArg Prod.fst (hdisj (K.one, K.zero) hU10 hW10)).symm K.zero_ne_one
      · have hU10 : U (K.one, K.zero) := hcont U hU ⟨x1, x2, hx, hx2⟩
        exact absurd (congrArg Prod.fst (hdisj (K.one, K.zero) hU10 hW10)).symm K.zero_ne_one
    · have hU10 : U (K.one, K.zero) := hcont U hU ⟨u1, u2, hu, hu2⟩
      right
      intro ⟨x1, x2⟩ hx
      by_cases hx2 : x2 = K.zero
      · subst hx2
        by_cases hx1 : x1 = K.zero
        · subst hx1; rfl
        · have hW10 : W (K.one, K.zero) := hcont0 W hW ⟨x1, hx, hx1⟩
          exact absurd (congrArg Prod.fst (hdisj (K.one, K.zero) hU10 hW10)).symm K.zero_ne_one
      · have hW10 : W (K.one, K.zero) := hcont W hW ⟨x1, x2, hx, hx2⟩
        exact absurd (congrArg Prod.fst (hdisj (K.one, K.zero) hU10 hW10)).symm K.zero_ne_one
  -- Pairwise non-isomorphism: ModIso (M lam) (M mu) → lam = mu
  · intro lam mu ⟨f, g, hgf, _, hadd, hsmul, hact⟩
    let p := f (K.one, K.zero)
    let q := f (K.zero, K.one)
    have hp2 : p.2 = K.zero := by
      have ha := hact (qGenA n) (K.one, K.zero)
      dsimp only [kronMod] at ha
      rw [kronCoeff_genA K hn, kronCoeff_genA K hn, mul_zero, add_zero, K.one_mul] at ha
      have h1 := congrArg Prod.fst ha
      have h2 : K.add p.1 p.2 = K.add p.1 K.zero := by rw [add_zero]; exact h1.symm
      exact add_left_cancel K h2
    have hp1_ne : p.1 ≠ K.zero := by
      intro h0
      have hp0 : p = (K.zero, K.zero) := Prod.ext h0 hp2
      have hf0 : f (K.zero, K.zero) = (K.zero, K.zero) := by
        have h1 := hsmul K.zero (K.zero, K.zero)
        dsimp only [kronMod] at h1
        simp only [zero_mul] at h1
        exact h1
      have h10 : (K.one, K.zero) = (K.zero, K.zero) := by
        rw [← hgf (K.one, K.zero), ← hgf (K.zero, K.zero)]
        exact congrArg g (hp0.trans hf0.symm)
      exact K.zero_ne_one (congrArg Prod.fst h10).symm
    have hq2_eq : p.1 = q.2 := by
      have ha := hact (qGenA n) (K.zero, K.one)
      dsimp only [kronMod] at ha
      rw [kronCoeff_genA K hn, kronCoeff_genA K hn, K.one_mul, K.zero_add, K.one_mul] at ha
      have hsplit : (K.one, K.one) = (kronMod K hn lam).add (K.one, K.zero) (K.zero, K.one) := by
        dsimp only [kronMod]; rw [add_zero, K.zero_add]
      have hadd1 := hadd (K.one, K.zero) (K.zero, K.one)
      rw [hsplit, hadd1] at ha
      dsimp only [kronMod] at ha
      have h1 := congrArg Prod.fst ha
      rw [K.add_comm p.1 q.1] at h1
      exact add_left_cancel K h1
    have hlam_eq : K.mul lam p.1 = K.mul mu q.2 := by
      have hb := hact (qGenB n) (K.zero, K.one)
      dsimp only [kronMod] at hb
      rw [kronCoeff_genB K, kronCoeff_genB K, mul_one, K.zero_add] at hb
      have hsplit : (lam, K.one) =
          (kronMod K hn lam).add ((kronMod K hn lam).smul lam (K.one, K.zero)) (K.zero, K.one) := by
        dsimp only [kronMod]; rw [mul_one, mul_zero, add_zero, K.zero_add]
      have hadd1 := hadd ((kronMod K hn lam).smul lam (K.one, K.zero)) (K.zero, K.one)
      have hsmul1 := hsmul lam (K.one, K.zero)
      rw [hsplit, hadd1, hsmul1] at hb
      dsimp only [kronMod] at hb
      have h1 := congrArg Prod.fst hb
      rw [K.add_comm (K.mul lam p.1) q.1] at h1
      exact add_left_cancel K h1
    rw [← hq2_eq, K.mul_comm lam p.1, K.mul_comm mu p.1] at hlam_eq
    exact mul_left_cancel K hp1_ne hlam_eq

private theorem main_proved : type_of% @OMA.S_mo_85855.main :=
  fun _ hn => ⟨part1 hn, fun K => ⟨part2 K hn, part3 K hn, part4 K hn, part5 K hn⟩⟩

end OMA.P_mo_85855

theorem OMA.solution : type_of% @OMA.S_mo_85855.main :=
  OMA.P_mo_85855.main_proved
