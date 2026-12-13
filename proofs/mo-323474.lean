import OMAStatements.S_mo_323474

/-!
# Proof of mo-323474: Chromatic polynomial and the circle

Self-contained proof (zero extra imports) of all four
parts of `OMA.S_mo_323474.main`:
1. Whitney's subset-expansion theorem via constructive inclusion-exclusion and an
   explicit base-`k` encoding/decoding bijection on connected components.
2. Genuine bigraded cochain complex structure on the Helme-Guizon-Rong complex `C_A(G)`
   over `A = Z[x]/(x^2)`: cohomological degree shift `+1`, preservation of internal
   `x`-degree, functoriality of `mergeMask`, and `chromDiff^2 = 0` via exact opposite-sign
   cancellation for every unordered pair of edges `{e_1, e_2}`.
3. Categorification: `gradedEuler G d t = whitneyPoly G (1 + t^d)` via constructive
   subset-mask generating functions, recovering `properColoringCount G k` at `d = 1, t = k - 1`.
4. `S^1` vs `S^2` topological specialization (`t = -1`) and explicit `K_2` / `K_3` separation.
-/

namespace OMA.P_mo_323474

open OMA.S_mo_323474

/-! ## Section 1: `sumInt`, List, and Bitwise Helpers -/

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a), Int.add_assoc]

private theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl

private theorem sumInt_cons {α : Type} (a : α) (l : List α) (f : α → Int) :
    sumInt (a :: l) f = f a + sumInt l f := by
  unfold sumInt
  simp only [List.foldl_cons, Int.zero_add]
  exact foldl_add_shift l f (f a)

private theorem sumInt_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    sumInt (l₁ ++ l₂) f = sumInt l₁ f + sumInt l₂ f := by
  induction l₁ with
  | nil => simp [sumInt_nil]
  | cons a l₁ ih =>
    rw [List.cons_append, sumInt_cons, sumInt_cons, ih, Int.add_assoc]

private theorem sumInt_congr {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumInt l f = sumInt l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumInt_cons, sumInt_cons, h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

private theorem sumInt_zero {α : Type} (l : List α) : sumInt l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumInt_cons, ih, Int.add_zero]

private theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons a l ih =>
    rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]
    omega

private theorem sumInt_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumInt l (fun x => c * f x) = c * sumInt l f := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons a l ih =>
    rw [sumInt_cons, sumInt_cons, ih, Int.mul_add]

private theorem sumInt_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumInt l (fun x => f x * c) = sumInt l f * c := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons a l ih =>
    rw [sumInt_cons, sumInt_cons, ih, Int.add_mul]

private theorem sumInt_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    sumInt l₁ (fun a => sumInt l₂ (fun b => f a b)) =
    sumInt l₂ (fun b => sumInt l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    rw [sumInt_nil]
    symm
    exact (sumInt_congr l₂ (fun _ _ => sumInt_nil _)).trans (sumInt_zero l₂)
  | cons a l₁ ih =>
    rw [sumInt_cons, ih]
    have hstep : sumInt l₂ (fun b => sumInt (a :: l₁) (fun x => f x b)) =
        sumInt l₂ (fun b => f a b + sumInt l₁ (fun x => f x b)) :=
      sumInt_congr l₂ (fun b _ => sumInt_cons a l₁ (fun x => f x b))
    rw [hstep, sumInt_add]

private theorem sumInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumInt (l.map g) f = sumInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, sumInt_cons, sumInt_cons, ih]

private theorem sumInt_filter_one {α : Type} (l : List α) (p : α → Bool) :
    sumInt l (fun x => if p x then 1 else 0) = ((l.filter p).length : Int) := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons a l ih =>
    rw [sumInt_cons, List.filter_cons]
    cases hp : p a <;> simp [ih, Int.add_comm]

private theorem sumInt_range_succ (n : Nat) (f : Nat → Int) :
    sumInt (List.range (n + 1)) f = sumInt (List.range n) f + f n := by
  rw [List.range_succ, sumInt_append, sumInt_cons, sumInt_nil, Int.add_zero]

private theorem sumInt_range_add (a b : Nat) (f : Nat → Int) :
    sumInt (List.range (a + b)) f =
    sumInt (List.range a) f + sumInt (List.range b) (fun x => f (a + x)) := by
  induction b with
  | zero => simp [sumInt_nil]
  | succ b ih =>
    rw [← Nat.add_assoc, sumInt_range_succ, ih, sumInt_range_succ, Int.add_assoc]

private theorem sumInt_single_of_nodup {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (f : α → Int) :
    sumInt l (fun x => if x == a then f x else 0) = f a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [sumInt_cons]
    have hnd' := List.nodup_cons.mp hnd
    by_cases hba : b = a
    · subst hba
      have hrest : sumInt l (fun x => if x == b then f x else 0) = 0 := by
        refine (sumInt_congr l (fun x hx => ?_)).trans (sumInt_zero l)
        have hne : x ≠ b := fun h => hnd'.1 (h ▸ hx)
        simp [hne]
      rw [beq_self_eq_true, hrest, Int.add_zero]; rfl
    · have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd rfl hba
        · exact h
      have hbne : (b == a) = false := beq_false_of_ne hba
      rw [hbne, if_neg Bool.false_ne_true, Int.zero_add]
      exact ih hnd'.2 ha'

private theorem sumInt_unique_nat (B : Nat) (a : Nat) (ha : a < B) (f : Nat → Int) :
    sumInt (List.range B) (fun x => if x == a then f x else 0) = f a :=
  sumInt_single_of_nodup (List.range B) (List.nodup_range) a (List.mem_range.mpr ha) f

private theorem sumInt_group_by {α : Type} (l : List α) (B : Nat) (key : α → Nat)
    (hkey : ∀ x ∈ l, key x < B) (f : α → Int) :
    sumInt (List.range B) (fun k => sumInt l (fun x => if key x == k then f x else 0)) =
    sumInt l f := by
  rw [sumInt_swap]
  refine sumInt_congr l (fun x hx => ?_)
  have h1 : sumInt (List.range B) (fun k => if key x == k then f x else 0) =
      sumInt (List.range B) (fun k => if k == key x then f x else 0) :=
    sumInt_congr _ (fun k _ => by if h : key x = k then subst h; simp else simp [h, Ne.symm h])
  rw [h1]
  exact sumInt_unique_nat B (key x) (hkey x hx) (fun _ => f x)

private theorem negOnePow_zero : negOnePow 0 = 1 := rfl

private theorem negOnePow_succ (k : Nat) : negOnePow (k + 1) = -negOnePow k := by
  unfold negOnePow
  have : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases this with h | h <;> simp [Nat.add_mod, h]

private theorem negOnePow_add (a b : Nat) : negOnePow (a + b) = negOnePow a * negOnePow b := by
  induction b with
  | zero => simp [negOnePow_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, negOnePow_succ, negOnePow_succ, ih, Int.mul_neg]

private theorem negOnePow_eq_of_add_one (a b : Nat) (h : a + 1 = b) :
    negOnePow a + negOnePow b = 0 := by
  rw [← h, negOnePow_succ]; omega

/-! ### Bitwise and `popcount` lemmas -/

private theorem testBit_eq_div_mod (x i : Nat) :
    Nat.testBit x i = decide ((x / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have : (x / 2 ^ i) % 2 = 0 ∨ (x / 2 ^ i) % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

private theorem testBit_lt_of_ge {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) :
    Nat.testBit x i = false := by
  rw [testBit_eq_div_mod]
  have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hdiv : x / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hpow)
  simp [hdiv]

private theorem pow2_le_of_testBit {x i : Nat} (h : Nat.testBit x i = true) :
    2 ^ i ≤ x := by
  rw [testBit_eq_div_mod] at h
  have hmod : (x / 2 ^ i) % 2 = 1 := of_decide_eq_true h
  have hpos : 0 < x / 2 ^ i := by cases hq : x / 2 ^ i with | zero => simp [hq] at hmod | succ _ => exact Nat.zero_lt_succ _
  have h1 : 1 * 2 ^ i ≤ (x / 2 ^ i) * 2 ^ i := Nat.mul_le_mul_right _ hpos
  have h2 : (x / 2 ^ i) * 2 ^ i ≤ x := Nat.div_mul_le_self x (2 ^ i)
  omega

private theorem testBit_add_pow2 {S e i : Nat} (hSe : Nat.testBit S e = false) :
    Nat.testBit (S + 2 ^ e) i = if i == e then true else Nat.testBit S i := by
  rw [testBit_eq_div_mod, testBit_eq_div_mod] at *
  have hmodE : (S / 2 ^ e) % 2 = 0 := by
    have : (S / 2 ^ e) % 2 = 0 ∨ (S / 2 ^ e) % 2 = 1 := by omega
    rcases this with h | h
    · exact h
    · simp [h] at hSe
  by_cases hie : i = e
  · subst hie
    simp only [beq_self_eq_true, if_true]
    have hpow : 0 < 2 ^ i := Nat.pow_pos (by omega)
    rw [Nat.add_div_right S hpow]
    simp [Nat.add_mod, hmodE]
  · have hbeq : (i == e) = false := beq_false_of_ne hie
    rw [hbeq, if_neg Bool.false_ne_true]
    by_cases hlt : i < e
    · have he : e = i + (e - i) := by omega
      have hdiv : 2 ^ e = 2 ^ i * 2 ^ (e - i) := by rw [← Nat.pow_add, ← he]
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
      rw [hdiv, Nat.mul_comm (2 ^ i), Nat.add_mul_div_right _ _ hpos]
      have heven : 2 ^ (e - i) % 2 = 0 := by
        have h1 : e - i = (e - i - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]; omega
      simp [Nat.add_mod, heven]
    · have hgt : e < i := by omega
      -- Since bit `e` of `S` is `0`, `S % 2^i + 2^e < 2^i`, so `(S + 2^e) / 2^i = S / 2^i`!
      have hi_eq : i = e + 1 + (i - e - 1) := by omega
      have hrem : S % 2 ^ i + 2 ^ e < 2 ^ i := by
        have h1 : S % 2 ^ i < 2 ^ i := Nat.mod_lt S (Nat.pow_pos (by omega))
        -- Write `S % 2^i = q * 2^(e+1) + r` with `r < 2^(e+1)`.
        -- Since `(S / 2^e) % 2 = 0`, we have `r < 2^e`!
        have hdvd : 2 ^ (e + 1) ∣ 2 ^ i := ⟨2 ^ (i - e - 1), by rw [← Nat.pow_add, ← hi_eq]⟩
        have hmod_eq : (S % 2 ^ i) % 2 ^ (e + 1) = S % 2 ^ (e + 1) := Nat.mod_mod_of_dvd S hdvd
        have hr_lt : S % 2 ^ (e + 1) < 2 ^ e := by
          have hdiv_e : S % 2 ^ (e + 1) / 2 ^ e = (S / 2 ^ e) % 2 := by
            rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
          have hlt2 : S % 2 ^ (e + 1) < 2 ^ (e + 1) := Nat.mod_lt S (Nat.pow_pos (by omega))
          have hq : S % 2 ^ (e + 1) / 2 ^ e = 0 := by rw [hdiv_e, hmodE]
          have h2 : S % 2 ^ (e + 1) = (S % 2 ^ (e + 1) / 2 ^ e) * 2 ^ e + (S % 2 ^ (e + 1)) % 2 ^ e := by
            rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
          have h3 : (S % 2 ^ (e + 1)) % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.pow_pos (by omega))
          rw [hq, Nat.zero_mul, Nat.zero_add] at h2; omega
        have hdecomp := Nat.div_add_mod (S % 2 ^ i) (2 ^ (e + 1))
        have hq_lt : (S % 2 ^ i) / 2 ^ (e + 1) < 2 ^ (i - e - 1) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]
          have : 2 ^ (i - e - 1) * 2 ^ (e + 1) = 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
          rw [this]; exact h1
        have hstep : 2 ^ (e + 1) * ((S % 2 ^ i) / 2 ^ (e + 1)) + 2 ^ (e + 1) ≤ 2 ^ i := by
          have hle : (S % 2 ^ i) / 2 ^ (e + 1) + 1 ≤ 2 ^ (i - e - 1) := hq_lt
          have := Nat.mul_le_mul_left (2 ^ (e + 1)) hle
          rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at this
          have heq2 : e + 1 + (i - e - 1) = i := by omega
          rw [heq2] at this; exact this
        rw [hmod_eq] at hdecomp
        have hpow2 : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [Nat.pow_succ]; omega
        omega
      have hdiv_eq : (S + 2 ^ e) / 2 ^ i = S / 2 ^ i := by
        have hdecomp := Nat.div_add_mod S (2 ^ i)
        have hadd : S + 2 ^ e = 2 ^ i * (S / 2 ^ i) + (S % 2 ^ i + 2 ^ e) := by omega
        rw [hadd, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hrem, Nat.add_zero]
      rw [hdiv_eq]

private theorem testBit_sub_pow2 {T e i : Nat} (hTe : Nat.testBit T e = true) :
    Nat.testBit (T - 2 ^ e) i = if i == e then false else Nat.testBit T i := by
  have hle : 2 ^ e ≤ T := pow2_le_of_testBit hTe
  -- First show `testBit (T - 2^e) e = false`
  have hfalse : Nat.testBit (T - 2 ^ e) e = false := by
    rw [testBit_eq_div_mod] at hTe ⊢
    have hmod : (T / 2 ^ e) % 2 = 1 := of_decide_eq_true hTe
    have hpos : 0 < 2 ^ e := Nat.pow_pos (by omega)
    have hdiv : (T - 2 ^ e) / 2 ^ e = T / 2 ^ e - 1 := by
      have h1 : T = (T - 2 ^ e) + 2 ^ e := (Nat.sub_add_cancel hle).symm
      have h2 := Nat.add_div_right (T - 2 ^ e) hpos
      rw [← h1] at h2; exact (Nat.sub_eq_of_eq_add h2).symm
    rw [hdiv]
    have : (T / 2 ^ e - 1) % 2 = 0 := by cases hq : T / 2 ^ e with | zero => simp [hq] at hmod | succ q => simp [hq] at hmod; omega
    simp [this]
  have hadd := testBit_add_pow2 (S := T - 2 ^ e) (e := e) (i := i) hfalse
  rw [Nat.sub_add_cancel hle] at hadd
  by_cases hie : i = e
  · subst hie; simp [hfalse]
  · have hbeq : (i == e) = false := beq_false_of_ne hie
    rw [hbeq, if_neg Bool.false_ne_true] at hadd ⊢
    exact hadd.symm

private theorem add_pow2_lt {S e m : Nat} (hS : S < 2 ^ m) (he : e < m)
    (hSe : Nat.testBit S e = false) : S + 2 ^ e < 2 ^ m := by
  -- Use `testBit` on bit `m`: since `S < 2^m`, `S + 2^e < 2^(m+1)` and bit `m` is `0`!
  have hbm := testBit_add_pow2 (S := S) (e := e) (i := m) hSe
  have hne : (m == e) = false := beq_false_of_ne (by omega)
  rw [hne, if_neg Bool.false_ne_true, testBit_lt_of_ge hS (Nat.le_refl m)] at hbm
  rw [testBit_eq_div_mod] at hbm
  have hlt2 : S + 2 ^ e < 2 ^ m + 2 ^ m := by
    have : 2 ^ e ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt he)
    omega
  have hdiv_le : (S + 2 ^ e) / 2 ^ m ≤ 1 := by
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
    have : (S + 2 ^ e) / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]; omega
    omega
  have hdiv0 : (S + 2 ^ e) / 2 ^ m = 0 := by
    have : (S + 2 ^ e) / 2 ^ m = 0 ∨ (S + 2 ^ e) / 2 ^ m = 1 := by have := Nat.zero_le ((S + 2 ^ e) / 2 ^ m); omega
    rcases this with h | h
    · exact h
    · simp [h] at hbm
  have hdecomp := Nat.div_add_mod (S + 2 ^ e) (2 ^ m)
  rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdecomp
  have hmod_lt : (S + 2 ^ e) % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by omega))
  omega

private theorem nat_eq_of_testBit_eq {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ i < n, Nat.testBit a i = Nat.testBit b i) : a = b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    have hdiv : a / 2 = b / 2 := by
      apply ih (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega)
      intro i hi
      have h1 := h (i + 1) (Nat.succ_lt_succ hi)
      rw [testBit_eq_div_mod, testBit_eq_div_mod] at h1 ⊢
      have hp : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
      exact h1
    have h0 := h 0 (Nat.zero_lt_succ n)
    rw [testBit_eq_div_mod, testBit_eq_div_mod] at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hmod : a % 2 = b % 2 := by
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2] at h0 <;> omega
    omega

private theorem popcount_congr {n a b : Nat} (h : ∀ i < n, Nat.testBit a i = Nat.testBit b i) :
    popcount n a = popcount n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [popcount]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem popcount_le (n mask : Nat) : popcount n mask ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => simp only [popcount]; split <;> omega

private theorem popcount_add_pow2 {m S e : Nat} (he : e < m) (hSe : Nat.testBit S e = false) :
    popcount m (S + 2 ^ e) = popcount m S + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [popcount]
    by_cases hem : e = m
    · subst hem
      have hlow : popcount e (S + 2 ^ e) = popcount e S :=
        popcount_congr (fun i hi => by
          rw [testBit_add_pow2 hSe, beq_false_of_ne (by omega)]; rfl)
      rw [hlow, testBit_add_pow2 hSe, beq_self_eq_true]
      simp [hSe]
    · have he' : e < m := by omega
      rw [ih he', testBit_add_pow2 hSe, beq_false_of_ne (by omega)]
      simp; omega

private theorem popcount_sub_pow2 {m T e : Nat} (he : e < m) (hTe : Nat.testBit T e = true) :
    popcount m T = popcount m (T - 2 ^ e) + 1 := by
  have hle : 2 ^ e ≤ T := pow2_le_of_testBit hTe
  have hfalse : Nat.testBit (T - 2 ^ e) e = false := by
    rw [testBit_sub_pow2 hTe, beq_self_eq_true]; rfl
  have h := popcount_add_pow2 (S := T - 2 ^ e) he hfalse
  rw [Nat.sub_add_cancel hle] at h
  exact h

private theorem popcount_sub_pow2_of_le {m T e : Nat} (hle : m ≤ e) (hTe : Nat.testBit T e = true) :
    popcount m (T - 2 ^ e) = popcount m T :=
  popcount_congr (fun i hi => by
    rw [testBit_sub_pow2 hTe, beq_false_of_ne (by omega)]; rfl)

private theorem popcount_eq_filter_finRange (n mask : Nat) :
    popcount n mask = ((List.finRange n).filter (fun i => Nat.testBit mask i.val)).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [popcount, List.finRange_succ_last, List.filter_append, List.filter_cons,
      List.filter_nil, List.length_append]
    have hmap : ((List.finRange n).map Fin.castSucc).filter (fun i => Nat.testBit mask i.val) =
        ((List.finRange n).filter (fun i => Nat.testBit mask i.val)).map Fin.castSucc := by
      rw [List.filter_map]; rfl
    rw [hmap, List.length_map, ← ih]
    simp only [Fin.val_last]
    by_cases hbn : Nat.testBit mask n = true <;> simp [hbn]

/-! ## Section 2: Graph Connectivity & Canonical Component Representatives -/

private theorem stepReach_refl (G : FinGraph) (S : Nat) (u : Fin G.numVerts) :
    stepReach G S u u = true := by
  simp [stepReach]

private theorem stepReach_symm (G : FinGraph) (S : Nat) {u v : Fin G.numVerts}
    (h : stepReach G S u v = true) : stepReach G S v u = true := by
  unfold stepReach at h ⊢
  rw [Bool.or_eq_true] at h ⊢
  rcases h with huv | hany
  · left; rw [beq_iff_eq] at huv ⊢; exact huv.symm
  · right
    rw [List.any_eq_true] at hany ⊢
    rcases hany with ⟨idx, hmem, hcond⟩
    refine ⟨idx, hmem, ?_⟩
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcond ⊢
    refine ⟨hcond.1, ?_⟩
    rcases hcond.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

private theorem stepReach_mono (G : FinGraph) {S T : Nat}
    (hsub : ∀ idx : Fin G.edges.length, Nat.testBit S idx.val = true → Nat.testBit T idx.val = true)
    {u v : Fin G.numVerts} (h : stepReach G S u v = true) : stepReach G T u v = true := by
  unfold stepReach at h ⊢
  rw [Bool.or_eq_true] at h ⊢
  rcases h with huv | hany
  · exact Or.inl huv
  · right
    rw [List.any_eq_true] at hany ⊢
    rcases hany with ⟨idx, hmem, hcond⟩
    rw [Bool.and_eq_true] at hcond
    exact ⟨idx, hmem, (Bool.and_eq_true _ _).mpr ⟨hsub idx hcond.1, hcond.2⟩⟩

private theorem reachN_refl (G : FinGraph) (S : Nat) (k : Nat) (u : Fin G.numVerts) :
    reachN G S k u u = true := by
  induction k with
  | zero => simp [reachN]
  | succ k ih => simp [reachN, ih]

private theorem reachN_mono_steps (G : FinGraph) (S : Nat) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    {u v : Fin G.numVerts} (h : reachN G S k₁ u v = true) : reachN G S k₂ u v = true := by
  induction hle with
  | refl => exact h
  | step _ ih => simp [reachN, ih]

private theorem reachN_step_right (G : FinGraph) (S : Nat) {k : Nat} {u w v : Fin G.numVerts}
    (h1 : reachN G S k u w = true) (h2 : stepReach G S w v = true) :
    reachN G S (k + 1) u v = true := by
  unfold reachN
  rw [Bool.or_eq_true]; right
  rw [List.any_eq_true]
  exact ⟨w, List.mem_finRange w, (Bool.and_eq_true _ _).mpr ⟨h1, h2⟩⟩

private theorem reachN_trans (G : FinGraph) (S : Nat) {k₁ k₂ : Nat} {u w v : Fin G.numVerts}
    (h1 : reachN G S k₁ u w = true) (h2 : reachN G S k₂ w v = true) :
    reachN G S (k₁ + k₂) u v = true := by
  induction k₂ generalizing v with
  | zero =>
    simp only [reachN, beq_iff_eq] at h2
    subst h2; exact h1
  | succ k₂ ih =>
    unfold reachN at h2
    rw [Bool.or_eq_true] at h2
    rcases h2 with h2' | hany
    · exact reachN_mono_steps G S (Nat.le_succ _) (ih h2')
    · rw [List.any_eq_true] at hany
      rcases hany with ⟨z, _, hz⟩
      rw [Bool.and_eq_true] at hz
      exact reachN_step_right G S (ih hz.1) hz.2

private theorem reachN_symm (G : FinGraph) (S : Nat) {k : Nat} {u v : Fin G.numVerts}
    (h : reachN G S k u v = true) : reachN G S k v u = true := by
  induction k generalizing u v with
  | zero =>
    simp only [reachN, beq_iff_eq] at h ⊢
    exact h.symm
  | succ k ih =>
    unfold reachN at h
    rw [Bool.or_eq_true] at h
    rcases h with h' | hany
    · exact reachN_mono_steps G S (Nat.le_succ _) (ih h')
    · rw [List.any_eq_true] at hany
      rcases hany with ⟨w, _, hw⟩
      rw [Bool.and_eq_true] at hw
      have h1 : reachN G S 1 v w = true := by
        have := reachN_step_right G S (reachN_refl G S 0 v) (stepReach_symm G S hw.2)
        exact this
      have h2 := ih hw.1
      have h3 := reachN_trans G S h1 h2
      rw [Nat.add_comm] at h3
      exact h3

private theorem reachN_mono_edges (G : FinGraph) {S T : Nat}
    (hsub : ∀ idx : Fin G.edges.length, Nat.testBit S idx.val = true → Nat.testBit T idx.val = true)
    {k : Nat} {u v : Fin G.numVerts} (h : reachN G S k u v = true) :
    reachN G T k u v = true := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    unfold reachN at h ⊢
    rw [Bool.or_eq_true] at h ⊢
    rcases h with h' | hany
    · exact Or.inl (ih h')
    · right
      rw [List.any_eq_true] at hany ⊢
      rcases hany with ⟨w, hmem, hw⟩
      rw [Bool.and_eq_true] at hw
      exact ⟨w, hmem, (Bool.and_eq_true _ _).mpr ⟨ih hw.1, stepReach_mono G hsub hw.2⟩⟩

/-- Constructive path extraction: if `reachN G S k u v = true`, there is an explicit
walk `p` of length `≤ k + 1` from `u` to `v`. -/
private def IsWalk (G : FinGraph) (S : Nat) : List (Fin G.numVerts) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => stepReach G S a b = true ∧ IsWalk G S (b :: rest)

private theorem reachN_to_walk (G : FinGraph) (S : Nat) {k : Nat} {u v : Fin G.numVerts}
    (h : reachN G S k u v = true) :
    ∃ p : List (Fin G.numVerts), p.head? = some u ∧ p.getLast? = some v ∧
      IsWalk G S p ∧ p.length ≤ k + 1 := by
  induction k generalizing v with
  | zero =>
    simp only [reachN, beq_iff_eq] at h
    subst h
    exact ⟨[u], rfl, rfl, trivial, Nat.le_refl 1⟩
  | succ k ih =>
    unfold reachN at h
    rw [Bool.or_eq_true] at h
    rcases h with h' | hany
    · rcases ih h' with ⟨p, hhead, hlast, hwalk, hlen⟩
      exact ⟨p, hhead, hlast, hwalk, Nat.le_succ_of_le hlen⟩
    · rw [List.any_eq_true] at hany
      rcases hany with ⟨w, _, hw⟩
      rw [Bool.and_eq_true] at hw
      rcases ih hw.1 with ⟨p, hhead, hlast, hwalk, hlen⟩
      refine ⟨p ++ [v], ?_, ?_, ?_, ?_⟩
      · cases p with
        | nil => cases hhead
        | cons x xs => exact hhead
      · simp
      · clear hhead hlen ih
        induction p with
        | nil => cases hlast
        | cons x xs ihp =>
          cases xs with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hlast
            exact ⟨hw.2, trivial⟩
          | cons y ys =>
            simp only [List.cons_append]
            exact ⟨hwalk.1, ihp hlast hwalk.2⟩
      · simp; omega

private theorem walk_to_reachN (G : FinGraph) (S : Nat) (p : List (Fin G.numVerts))
    {u v : Fin G.numVerts} (hhead : p.head? = some u) (hlast : p.getLast? = some v)
    (hwalk : IsWalk G S p) : reachN G S (p.length - 1) u v = true := by
  induction p generalizing u with
  | nil => cases hhead
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact reachN_refl G S 0 a
    | cons b ys =>
      have h1 : reachN G S 1 a b = true :=
        reachN_step_right G S (reachN_refl G S 0 a) hwalk.1
      have h2 := ih rfl hlast hwalk.2
      have h3 := reachN_trans G S h1 h2
      have hlen : 1 + ((b :: ys).length - 1) = (a :: b :: ys).length - 1 := by simp; omega
      rw [hlen] at h3
      exact h3

private theorem exists_dup_of_gt {n : Nat} (p : List (Fin n)) (hgt : n < p.length) :
    ∃ p₁ x p₂ p₃, p = p₁ ++ x :: p₂ ++ x :: p₃ := by
  have hnotnd : ¬ p.Nodup := by
    intro hnd
    have hsub : ∀ x ∈ p, x ∈ List.finRange n := fun x _ => List.mem_finRange x
    -- Count: `p.length ≤ (List.finRange n).length = n`
    have hle : ∀ (l₁ l₂ : List (Fin n)), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a l₁ ih =>
        intro l₂ hnd₁ hsub₁
        have hnd' := List.nodup_cons.mp hnd₁
        have ha : a ∈ l₂ := hsub₁ a (List.Mem.head _)
        have hl₂_eq : (l₂.erase a).length + 1 = l₂.length := by
          have hpos : 0 < l₂.length := List.length_pos_of_mem ha
          have := List.length_erase_of_mem ha; omega
        have hsub₂ : ∀ x ∈ l₁, x ∈ l₂.erase a := by
          intro x hx
          have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hsub₁ x (List.Mem.tail _ hx))
        have := ih (l₂.erase a) hnd'.2 hsub₂
        simp; omega
    have hle_n := hle p (List.finRange n) hnd hsub
    rw [List.length_finRange] at hle_n
    exact Nat.not_lt.mpr hle_n hgt
  clear hgt
  induction p with
  | nil => exact absurd List.nodup_nil hnotnd
  | cons a rest ih =>
    by_cases hmem : a ∈ rest
    · rcases List.append_of_mem hmem with ⟨p₂, p₃, rfl⟩
      exact ⟨[], a, p₂, p₃, rfl⟩
    · have hnotnd' : ¬ rest.Nodup := fun hnd => hnotnd (List.nodup_cons.mpr ⟨hmem, hnd⟩)
      rcases ih hnotnd' with ⟨p₁, x, p₂, p₃, rfl⟩
      exact ⟨a :: p₁, x, p₂, p₃, rfl⟩

private theorem isWalk_shortcut (G : FinGraph) (S : Nat) (p₁ : List (Fin G.numVerts))
    (x : Fin G.numVerts) (p₂ p₃ : List (Fin G.numVerts))
    (hwalk : IsWalk G S (p₁ ++ x :: p₂ ++ x :: p₃)) :
    IsWalk G S (p₁ ++ x :: p₃) := by
  induction p₁ with
  | nil =>
    simp only [List.nil_append] at hwalk ⊢
    suffices ∀ (a : Fin G.numVerts) (q : List (Fin G.numVerts)),
        IsWalk G S (a :: q ++ x :: p₃) → IsWalk G S (x :: p₃) from this x p₂ hwalk
    intro a q
    induction q generalizing a with
    | nil => intro hw; exact hw.2
    | cons y ys ih => intro hw; exact ih y hw.2
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hwalk ⊢
      exact ⟨hwalk.1, ih hwalk.2⟩
    | cons b bs =>
      simp only [List.cons_append] at hwalk ⊢
      exact ⟨hwalk.1, ih hwalk.2⟩

private theorem reachN_stabilize (G : FinGraph) (S : Nat) {k : Nat} {u v : Fin G.numVerts}
    (h : reachN G S k u v = true) : connected G S u v = true := by
  rcases reachN_to_walk G S h with ⟨p, hhead, hlast, hwalk, _⟩
  suffices ∀ (m : Nat) (q : List (Fin G.numVerts)), q.length ≤ m →
      q.head? = some u → q.getLast? = some v → IsWalk G S q → connected G S u v = true from
    this p.length p (Nat.le_refl _) hhead hlast hwalk
  intro m
  induction m with
  | zero =>
    intro q hlen hhead _ _
    cases q with
    | nil => cases hhead
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro q hlen hhead hlast hwalk
    by_cases hle : q.length ≤ G.numVerts
    · exact reachN_mono_steps G S (by omega) (walk_to_reachN G S q hhead hlast hwalk)
    · rcases exists_dup_of_gt q (by omega) with ⟨p₁, x, p₂, p₃, rfl⟩
      have hwalk' := isWalk_shortcut G S p₁ x p₂ p₃ hwalk
      have hlen' : (p₁ ++ x :: p₃).length ≤ m := by simp at hlen ⊢; omega
      have hhead' : (p₁ ++ x :: p₃).head? = some u := by
        cases p₁ with
        | nil => exact hhead
        | cons _ _ => exact hhead
      have hlast' : (p₁ ++ x :: p₃).getLast? = some v := by
        have hgl : ∀ (l₁ : List (Fin G.numVerts)) (y : Fin G.numVerts) (l₂ : List (Fin G.numVerts)),
            (l₁ ++ y :: l₂).getLast? = (y :: l₂).getLast? := by
          intro l₁ y l₂
          induction l₁ with
          | nil => rfl
          | cons a rest ih' =>
            cases rest with
            | nil => simp
            | cons b bs => simpa [List.cons_append] using ih'
        have h1 : (p₁ ++ x :: p₂ ++ x :: p₃).getLast? = (x :: p₃).getLast? :=
          hgl (p₁ ++ x :: p₂) x p₃
        have h2 : (p₁ ++ x :: p₃).getLast? = (x :: p₃).getLast? := hgl p₁ x p₃
        rw [h2, ← h1]; exact hlast
      exact ih (p₁ ++ x :: p₃) hlen' hhead' hlast' hwalk'

private theorem connected_refl (G : FinGraph) (S : Nat) (u : Fin G.numVerts) :
    connected G S u u = true :=
  reachN_refl G S G.numVerts u

private theorem connected_symm (G : FinGraph) (S : Nat) {u v : Fin G.numVerts}
    (h : connected G S u v = true) : connected G S v u = true :=
  reachN_symm G S h

private theorem connected_trans (G : FinGraph) (S : Nat) {u w v : Fin G.numVerts}
    (h1 : connected G S u w = true) (h2 : connected G S w v = true) :
    connected G S u v = true :=
  reachN_stabilize G S (reachN_trans G S h1 h2)

private theorem connected_mono (G : FinGraph) {S T : Nat}
    (hsub : ∀ idx : Fin G.edges.length, Nat.testBit S idx.val = true → Nat.testBit T idx.val = true)
    {u v : Fin G.numVerts} (h : connected G S u v = true) : connected G T u v = true :=
  reachN_mono_edges G hsub h

private theorem connected_of_edge (G : FinGraph) (S : Nat) (idx : Fin G.edges.length)
    (hbit : Nat.testBit S idx.val = true) :
    connected G S (G.edges.get idx).1 (G.edges.get idx).2 = true := by
  have hstep : stepReach G S (G.edges.get idx).1 (G.edges.get idx).2 = true := by
    unfold stepReach
    rw [Bool.or_eq_true]; right
    rw [List.any_eq_true]
    exact ⟨idx, List.mem_finRange idx, by simp [hbit]⟩
  exact reachN_stabilize G S (reachN_step_right G S (reachN_refl G S 0 _) hstep)

private theorem headD_filter_mem {α : Type} (l : List α) (p : α → Bool) (d : α)
    (hne : (l.filter p) ≠ []) : (l.filter p).headD d ∈ l ∧ p ((l.filter p).headD d) = true := by
  cases h : l.filter p with
  | nil => exact absurd h hne
  | cons x xs =>
    have hx : x ∈ l.filter p := h ▸ List.Mem.head _
    exact List.mem_filter.mp hx

private theorem compRep_connected (G : FinGraph) (S : Nat) (u : Fin G.numVerts) :
    connected G S u (compRep G S u) = true := by
  unfold compRep
  have hne : (List.finRange G.numVerts).filter (fun w => connected G S u w) ≠ [] := by
    intro h
    have hu : u ∈ (List.finRange G.numVerts).filter (fun w => connected G S u w) :=
      List.mem_filter.mpr ⟨List.mem_finRange u, connected_refl G S u⟩
    rw [h] at hu; cases hu
  exact (headD_filter_mem _ _ u hne).2

private theorem compRep_eq_of_connected (G : FinGraph) (S : Nat) {u v : Fin G.numVerts}
    (h : connected G S u v = true) : compRep G S u = compRep G S v := by
  unfold compRep
  have hfilt : (List.finRange G.numVerts).filter (fun w => connected G S u w) =
      (List.finRange G.numVerts).filter (fun w => connected G S v w) := by
    congr 1
    funext w
    cases hu : connected G S u w <;> cases hv : connected G S v w
    · rfl
    · have := connected_trans G S h hv; rw [hu] at this; cases this
    · have := connected_trans G S (connected_symm G S h) hu; rw [hv] at this; cases this
    · rfl
  have hne : (List.finRange G.numVerts).filter (fun w => connected G S u w) ≠ [] := by
    intro hnil
    have hu : u ∈ (List.finRange G.numVerts).filter (fun w => connected G S u w) :=
      List.mem_filter.mpr ⟨List.mem_finRange u, connected_refl G S u⟩
    rw [hnil] at hu; cases hu
  rw [hfilt]
  cases hlist : (List.finRange G.numVerts).filter (fun w => connected G S v w) with
  | nil => rw [hfilt] at hne; exact absurd hlist hne
  | cons x xs => rfl

private theorem compRep_idem (G : FinGraph) (S : Nat) (u : Fin G.numVerts) :
    compRep G S (compRep G S u) = compRep G S u :=
  (compRep_eq_of_connected G S (compRep_connected G S u)).symm

private theorem isCompRep_compRep (G : FinGraph) (S : Nat) (u : Fin G.numVerts) :
    isCompRep G S (compRep G S u) = true := by
  simp [isCompRep, compRep_idem]

private theorem compRep_of_isCompRep (G : FinGraph) (S : Nat) {u : Fin G.numVerts}
    (h : isCompRep G S u = true) : compRep G S u = u := by
  simp only [isCompRep, beq_iff_eq] at h; exact h

private theorem compRep_compRep_of_sub (G : FinGraph) {S T : Nat}
    (hsub : ∀ idx : Fin G.edges.length, Nat.testBit S idx.val = true → Nat.testBit T idx.val = true)
    (u : Fin G.numVerts) : compRep G T (compRep G S u) = compRep G T u :=
  (compRep_eq_of_connected G T (connected_mono G hsub (compRep_connected G S u))).symm

/-! ## Section 3: Part 1 — Whitney's Subset-Expansion Theorem -/

private def isSubmask (m S M : Nat) : Bool :=
  (List.finRange m).all fun i => !Nat.testBit S i.val || Nat.testBit M i.val

private theorem isSubmask_iff (m S M : Nat) :
    isSubmask m S M = true ↔ ∀ i : Fin m, Nat.testBit S i.val = true → Nat.testBit M i.val = true := by
  unfold isSubmask
  rw [List.all_eq_true]
  constructor
  · intro h i hS
    have hi := h i (List.mem_finRange i)
    rw [hS] at hi; simpa using hi
  · intro h i _
    cases hS : Nat.testBit S i.val
    · rfl
    · simp [h i hS]

private theorem isSubmask_succ_low {m S M : Nat} (hS : S < 2 ^ m) :
    isSubmask (m + 1) S M = isSubmask m S M := by
  have hbit : Nat.testBit S m = false := testBit_lt_of_ge hS (Nat.le_refl m)
  cases h1 : isSubmask (m + 1) S M <;> cases h2 : isSubmask m S M
  · rfl
  · exfalso
    have h2' := (isSubmask_iff m S M).mp h2
    have h1' : isSubmask (m + 1) S M = true := (isSubmask_iff (m + 1) S M).mpr fun i hi => by
      by_cases him : i.val = m
      · rw [him, hbit] at hi; cases hi
      · exact h2' ⟨i.val, by omega⟩ hi
    rw [h1] at h1'; cases h1'
  · exfalso
    have h1' := (isSubmask_iff (m + 1) S M).mp h1
    have h2' : isSubmask m S M = true := (isSubmask_iff m S M).mpr fun i hi =>
      h1' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi
    rw [h2] at h2'; cases h2'
  · rfl

private theorem isSubmask_succ_high {m S M : Nat} (hS : S < 2 ^ m) :
    isSubmask (m + 1) (2 ^ m + S) M = (Nat.testBit M m && isSubmask m S M) := by
  have hSm : Nat.testBit S m = false := testBit_lt_of_ge hS (Nat.le_refl m)
  have hadd : 2 ^ m + S = S + 2 ^ m := Nat.add_comm _ _
  cases h1 : isSubmask (m + 1) (2 ^ m + S) M <;> cases h2 : (Nat.testBit M m && isSubmask m S M)
  · rfl
  · exfalso
    rw [Bool.and_eq_true] at h2
    have h2' := (isSubmask_iff m S M).mp h2.2
    have h1' : isSubmask (m + 1) (2 ^ m + S) M = true := (isSubmask_iff (m + 1) (2 ^ m + S) M).mpr fun i hi => by
      rw [hadd, testBit_add_pow2 hSm] at hi
      by_cases him : i.val = m
      · rw [him]; exact h2.1
      · rw [beq_false_of_ne him, if_neg Bool.false_ne_true] at hi
        exact h2' ⟨i.val, by omega⟩ hi
    rw [h1] at h1'; cases h1'
  · exfalso
    have h1' := (isSubmask_iff (m + 1) (2 ^ m + S) M).mp h1
    have hMm : Nat.testBit M m = true := by
      apply h1' ⟨m, Nat.lt_succ_self m⟩
      rw [hadd, testBit_add_pow2 hSm, beq_self_eq_true]; rfl
    have hsub : isSubmask m S M = true := (isSubmask_iff m S M).mpr fun i hi => by
      apply h1' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)).val ≠ m := Nat.ne_of_lt i.isLt
      rw [hadd, testBit_add_pow2 hSm, beq_false_of_ne hne, if_neg Bool.false_ne_true]
      exact hi
    rw [hMm, hsub] at h2; cases h2
  · rfl

private theorem sumInt_submask_alternating (m M : Nat) (hM : M < 2 ^ m) :
    sumInt (List.range (2 ^ m)) (fun S => if isSubmask m S M then negOnePow (popcount m S) else 0) =
    if M == 0 then 1 else 0 := by
  induction m generalizing M with
  | zero =>
    have hM0 : M = 0 := by simp at hM; omega
    subst hM0; decide
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [hpow, sumInt_range_add]
    have hlow : sumInt (List.range (2 ^ m)) (fun S =>
        if isSubmask (m + 1) S M then negOnePow (popcount (m + 1) S) else 0) =
        sumInt (List.range (2 ^ m)) (fun S =>
        if isSubmask m S (M % 2 ^ m) then negOnePow (popcount m S) else 0) := by
      refine sumInt_congr _ (fun S hS => ?_)
      have hSlt := List.mem_range.mp hS
      have hbit : Nat.testBit S m = false := testBit_lt_of_ge hSlt (Nat.le_refl m)
      have hpc : popcount (m + 1) S = popcount m S := by simp [popcount, hbit]
      have hsub : isSubmask (m + 1) S M = isSubmask m S (M % 2 ^ m) := by
        rw [isSubmask_succ_low hSlt]
        have hMmod : ∀ i : Fin m, Nat.testBit M i.val = Nat.testBit (M % 2 ^ m) i.val := by
          intro i
          rw [testBit_eq_div_mod, testBit_eq_div_mod]
          have hq : M / 2 ^ i.val = (M / 2 ^ m) * 2 ^ (m - i.val) + (M % 2 ^ m) / 2 ^ i.val := by
            have hdecomp := Nat.div_add_mod M (2 ^ m)
            have hpow2 : 2 ^ m = 2 ^ (m - i.val) * 2 ^ i.val := by rw [← Nat.pow_add]; congr 1; omega
            have h1 : M = ((M / 2 ^ m) * 2 ^ (m - i.val)) * 2 ^ i.val + M % 2 ^ m := by
              rw [Nat.mul_assoc, ← hpow2, Nat.mul_comm (M / 2 ^ m)]; exact hdecomp.symm
            calc M / 2 ^ i.val
                = (((M / 2 ^ m) * 2 ^ (m - i.val)) * 2 ^ i.val + M % 2 ^ m) / 2 ^ i.val := by rw [← h1]
              _ = (2 ^ i.val * ((M / 2 ^ m) * 2 ^ (m - i.val)) + M % 2 ^ m) / 2 ^ i.val := by rw [Nat.mul_comm _ (2 ^ i.val)]
              _ = (M / 2 ^ m) * 2 ^ (m - i.val) + (M % 2 ^ m) / 2 ^ i.val := Nat.mul_add_div (Nat.pow_pos (by omega)) _ _
          rw [hq]
          have heven : 2 ^ (m - i.val) % 2 = 0 := by
            have h1 : m - i.val = (m - i.val - 1) + 1 := by omega
            rw [h1, Nat.pow_succ]; omega
          simp [Nat.add_mod, Nat.mul_mod, heven]
        cases ha : isSubmask m S M <;> cases hb : isSubmask m S (M % 2 ^ m)
        · rfl
        · exfalso
          have hb' := (isSubmask_iff m S _).mp hb
          have ha' := (isSubmask_iff m S M).mpr (fun i hi => by rw [hMmod i]; exact hb' i hi)
          rw [ha] at ha'; cases ha'
        · exfalso
          have ha' := (isSubmask_iff m S M).mp ha
          have hb' := (isSubmask_iff m S _).mpr (fun i hi => by rw [← hMmod i]; exact ha' i hi)
          rw [hb] at hb'; cases hb'
        · rfl
      rw [hsub, hpc]
    have hhigh : sumInt (List.range (2 ^ m)) (fun S =>
        if isSubmask (m + 1) (2 ^ m + S) M then negOnePow (popcount (m + 1) (2 ^ m + S)) else 0) =
        if Nat.testBit M m then
          -(sumInt (List.range (2 ^ m)) (fun S =>
            if isSubmask m S (M % 2 ^ m) then negOnePow (popcount m S) else 0))
        else 0 := by
      cases hMm : Nat.testBit M m
      · simp only [Bool.false_eq_true, if_false]
        refine (sumInt_congr _ (fun S hS => ?_)).trans (sumInt_zero _)
        have hSlt := List.mem_range.mp hS
        rw [isSubmask_succ_high hSlt, hMm]; rfl
      · simp only [if_true]
        rw [← Int.neg_one_mul, ← sumInt_mul_left]
        refine sumInt_congr _ (fun S hS => ?_)
        have hSlt := List.mem_range.mp hS
        rw [isSubmask_succ_high hSlt, hMm, Bool.true_and]
        have hSm : Nat.testBit S m = false := testBit_lt_of_ge hSlt (Nat.le_refl m)
        have hpc : popcount (m + 1) (2 ^ m + S) = popcount m S + 1 := by
          rw [Nat.add_comm (2 ^ m) S]
          have := popcount_add_pow2 (m := m + 1) (S := S) (e := m) (Nat.lt_succ_self m) hSm
          have hlowpc : popcount (m + 1) S = popcount m S := by simp [popcount, hSm]
          rw [hlowpc] at this; exact this
        have hMmod : ∀ i : Fin m, Nat.testBit M i.val = Nat.testBit (M % 2 ^ m) i.val := by
          intro i
          rw [testBit_eq_div_mod, testBit_eq_div_mod]
          have hdecomp := Nat.div_add_mod M (2 ^ m)
          have hpow2 : 2 ^ m = 2 ^ (m - i.val) * 2 ^ i.val := by rw [← Nat.pow_add]; congr 1; omega
          have h1 : M = ((M / 2 ^ m) * 2 ^ (m - i.val)) * 2 ^ i.val + M % 2 ^ m := by
            rw [Nat.mul_assoc, ← hpow2, Nat.mul_comm (M / 2 ^ m)]; exact hdecomp.symm
          have hq : M / 2 ^ i.val = (M / 2 ^ m) * 2 ^ (m - i.val) + (M % 2 ^ m) / 2 ^ i.val := by
            calc M / 2 ^ i.val
                = (((M / 2 ^ m) * 2 ^ (m - i.val)) * 2 ^ i.val + M % 2 ^ m) / 2 ^ i.val := by rw [← h1]
              _ = (2 ^ i.val * ((M / 2 ^ m) * 2 ^ (m - i.val)) + M % 2 ^ m) / 2 ^ i.val := by rw [Nat.mul_comm _ (2 ^ i.val)]
              _ = (M / 2 ^ m) * 2 ^ (m - i.val) + (M % 2 ^ m) / 2 ^ i.val := Nat.mul_add_div (Nat.pow_pos (by omega)) _ _
          rw [hq]
          have heven : 2 ^ (m - i.val) % 2 = 0 := by
            have h1 : m - i.val = (m - i.val - 1) + 1 := by omega
            rw [h1, Nat.pow_succ]; omega
          simp [Nat.add_mod, Nat.mul_mod, heven]
        have hsub : isSubmask m S M = isSubmask m S (M % 2 ^ m) := by
          cases ha : isSubmask m S M <;> cases hb : isSubmask m S (M % 2 ^ m)
          · rfl
          · exfalso; have hb' := (isSubmask_iff m S _).mp hb
            have ha' := (isSubmask_iff m S M).mpr (fun i hi => by rw [hMmod i]; exact hb' i hi)
            rw [ha] at ha'; cases ha'
          · exfalso; have ha' := (isSubmask_iff m S M).mp ha
            have hb' := (isSubmask_iff m S _).mpr (fun i hi => by rw [← hMmod i]; exact ha' i hi)
            rw [hb] at hb'; cases hb'
          · rfl
        rw [hsub, hpc, negOnePow_succ]
        cases isSubmask m S (M % 2 ^ m) <;> simp
    rw [hlow, hhigh, ih (M % 2 ^ m) (Nat.mod_lt M (Nat.pow_pos (by omega)))]
    cases hMm : Nat.testBit M m
    · simp only [Bool.false_eq_true, if_false, Int.add_zero]
      have hdiv0 : M / 2 ^ m = 0 := by
        rw [testBit_eq_div_mod] at hMm
        have hlt2 : M / 2 ^ m < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]; omega
        have : M / 2 ^ m = 0 ∨ M / 2 ^ m = 1 := by have := Nat.zero_le (M / 2 ^ m); omega
        rcases this with h | h
        · exact h
        · simp [h] at hMm
      have hMeq : M = M % 2 ^ m := by
        have := Nat.div_add_mod M (2 ^ m)
        rw [hdiv0, Nat.mul_zero, Nat.zero_add] at this; exact this.symm
      rw [← hMeq]
    · simp only [if_true]
      have hMne : M ≠ 0 := by
        have := pow2_le_of_testBit hMm
        have : 0 < 2 ^ m := Nat.pow_pos (by omega)
        omega
      rw [beq_false_of_ne hMne, if_neg Bool.false_ne_true]
      omega

/-- Base-`k` encoding of a function `f : Fin n → Nat` with values `< k`. -/
private def encodeBaseK (k : Nat) : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => encodeBaseK k n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ * k ^ n

private theorem encodeBaseK_lt {k n : Nat} (f : Fin n → Nat) (hf : ∀ i, f i < k) :
    encodeBaseK k n f < k ^ n := by
  induction n with
  | zero => simp [encodeBaseK]
  | succ n ih =>
    simp only [encodeBaseK]
    have hlow := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have hhi := hf ⟨n, Nat.lt_succ_self n⟩
    have hle : (f ⟨n, Nat.lt_succ_self n⟩ + 1) * k ^ n ≤ k * k ^ n :=
      Nat.mul_le_mul_right (k ^ n) hhi
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k (k ^ n)] at hle
    rw [Nat.pow_succ]
    have hlt := Nat.add_lt_add_right hlow (f ⟨n, Nat.lt_succ_self n⟩ * k ^ n)
    rw [Nat.add_comm (k ^ n)] at hlt
    exact Nat.lt_of_lt_of_le hlt hle

private theorem decodeColor_encodeBaseK {k n : Nat} (f : Fin n → Nat) (hf : ∀ i, f i < k)
    (i : Fin n) : decodeColor k (encodeBaseK k n f) i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [encodeBaseK, decodeColor]
    have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (hf i)
    have hlow := encodeBaseK_lt (fun j : Fin n => f j.castSucc) (fun j => hf j.castSucc)
    by_cases hin : i.val = n
    · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin
      subst hi_eq
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hkpos), Nat.div_eq_of_lt hlow, Nat.zero_add,
          Nat.mod_eq_of_lt (hf ⟨n, Nat.lt_succ_self n⟩)]
    · have hilt : i.val < n := by omega
      have hpow : k ^ n = k ^ (n - i.val) * k ^ i.val := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos hkpos)]
      have hmulk : k ∣ k ^ (n - i.val) := by
        have h1 : n - i.val = (n - i.val - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]; exact ⟨k ^ (n - i.val - 1), Nat.mul_comm _ _⟩
      rcases hmulk with ⟨q, hq⟩
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ k, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      exact ih (fun j => f j.castSucc) (fun j => hf j.castSucc) ⟨i.val, hilt⟩

private theorem encodeBaseK_decodeColor {k n c : Nat} (hc : c < k ^ n) :
    encodeBaseK k n (fun i => decodeColor k c i.val) = c := by
  induction n generalizing c with
  | zero => simp at hc; simp [encodeBaseK, hc]
  | succ n ih =>
    simp only [encodeBaseK, decodeColor]
    have hkpos : 0 < k := by
      cases k with
      | zero => rw [Nat.zero_pow (Nat.zero_lt_succ n)] at hc; omega
      | succ k => exact Nat.zero_lt_succ k
    have hmod_lt : c % k ^ n < k ^ n := Nat.mod_lt c (Nat.pow_pos hkpos)
    have hdiv_lt : c / k ^ n < k := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hkpos)]
      rw [Nat.pow_succ, Nat.mul_comm] at hc; exact hc
    have hlow : encodeBaseK k n (fun i : Fin n => (c / k ^ i.val) % k) =
        encodeBaseK k n (fun i : Fin n => ((c % k ^ n) / k ^ i.val) % k) := by
      congr 1; funext i
      have hdecomp := Nat.div_add_mod c (k ^ n)
      have hpow : k ^ n = k ^ (n - i.val) * k ^ i.val := by rw [← Nat.pow_add]; congr 1; omega
      have h1 : c = ((c / k ^ n) * k ^ (n - i.val)) * k ^ i.val + c % k ^ n := by
        rw [Nat.mul_assoc, ← hpow, Nat.mul_comm (c / k ^ n)]; exact hdecomp.symm
      have hdiv : c / k ^ i.val = (c / k ^ n) * k ^ (n - i.val) + (c % k ^ n) / k ^ i.val := by
        calc c / k ^ i.val
            = (((c / k ^ n) * k ^ (n - i.val)) * k ^ i.val + c % k ^ n) / k ^ i.val := by rw [← h1]
          _ = (k ^ i.val * ((c / k ^ n) * k ^ (n - i.val)) + c % k ^ n) / k ^ i.val := by rw [Nat.mul_comm _ (k ^ i.val)]
          _ = (c / k ^ n) * k ^ (n - i.val) + (c % k ^ n) / k ^ i.val := Nat.mul_add_div (Nat.pow_pos hkpos) _ _
      rw [hdiv]
      have hmulk : k ∣ k ^ (n - i.val) := by
        have h2 : n - i.val = (n - i.val - 1) + 1 := by omega
        rw [h2, Nat.pow_succ]; exact ⟨k ^ (n - i.val - 1), Nat.mul_comm _ _⟩
      rcases hmulk with ⟨q, hq⟩
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ k, Nat.mul_assoc, Nat.mul_add_mod]
    simp only [Fin.val_castSucc]
    have hih := ih hmod_lt
    simp only [decodeColor] at hih
    rw [hlow, hih, Nat.mod_eq_of_lt hdiv_lt, Nat.add_comm, Nat.mul_comm]
    exact Nat.div_add_mod c (k ^ n)

/-- Length equality from an explicit bijection between two `Nodup` lists. -/
private theorem length_eq_of_bijection {α β : Type} [DecidableEq α] [DecidableEq β]
    (l₁ : List α) (l₂ : List β) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (f : α → β) (g : β → α)
    (hf : ∀ a ∈ l₁, f a ∈ l₂) (hg : ∀ b ∈ l₂, g b ∈ l₁)
    (hfg : ∀ a ∈ l₁, g (f a) = a) (hgf : ∀ b ∈ l₂, f (g b) = b) :
    l₁.length = l₂.length := by
  have hle : ∀ {γ δ : Type} [DecidableEq γ] [DecidableEq δ] (a : List γ) (b : List δ),
      a.Nodup → (φ : γ → δ) → (∀ x ∈ a, φ x ∈ b) →
      (∀ x ∈ a, ∀ y ∈ a, φ x = φ y → x = y) → a.length ≤ b.length := by
    intro γ δ _ _ a
    induction a with
    | nil => intro _ _ _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro b hnd φ hmem hinj
      have hnd' := List.nodup_cons.mp hnd
      have hx : φ x ∈ b := hmem x (List.Mem.head _)
      have hb_len : (b.erase (φ x)).length + 1 = b.length := by
        have hpos : 0 < b.length := List.length_pos_of_mem hx
        have := List.length_erase_of_mem hx; omega
      have hmem' : ∀ y ∈ xs, φ y ∈ b.erase (φ x) := by
        intro y hy
        have hne : φ y ≠ φ x := fun heq => hnd'.1 (hinj y (List.Mem.tail _ hy) x (List.Mem.head _) heq ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hmem y (List.Mem.tail _ hy))
      have hinj' : ∀ y ∈ xs, ∀ z ∈ xs, φ y = φ z → y = z :=
        fun y hy z hz heq => hinj y (List.Mem.tail _ hy) z (List.Mem.tail _ hz) heq
      have := ih (b.erase (φ x)) hnd'.2 φ hmem' hinj'
      simp; omega
  have h1 := hle l₁ l₂ hnd₁ f hf (fun x hx y hy heq => by rw [← hfg x hx, ← hfg y hy, heq])
  have h2 := hle l₂ l₁ hnd₂ g hg (fun x hx y hy heq => by rw [← hgf x hx, ← hgf y hy, heq])
  exact Nat.le_antisymm h1 h2

private def isConstOnEdges (G : FinGraph) (S k c : Nat) : Bool :=
  (List.finRange G.edges.length).all fun idx =>
    !Nat.testBit S idx.val ||
      decide (decodeColor k c (G.edges.get idx).1.val = decodeColor k c (G.edges.get idx).2.val)

private theorem const_on_connected_of_constOnEdges (G : FinGraph) (S k c : Nat)
    (hconst : isConstOnEdges G S k c = true) {u v : Fin G.numVerts}
    (hconn : connected G S u v = true) :
    decodeColor k c u.val = decodeColor k c v.val := by
  have hstep : ∀ a b : Fin G.numVerts, stepReach G S a b = true →
      decodeColor k c a.val = decodeColor k c b.val := by
    intro a b hab
    unfold stepReach at hab
    rw [Bool.or_eq_true] at hab
    rcases hab with h | hany
    · rw [beq_iff_eq] at h; rw [h]
    · rw [List.any_eq_true] at hany
      rcases hany with ⟨idx, _, hcond⟩
      rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcond
      have he := (List.all_eq_true.mp hconst) idx (List.mem_finRange idx)
      rw [hcond.1] at he
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at he
      rcases hcond.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [beq_iff_eq] at h1 h2; rw [← h1, ← h2]; exact he
      · rw [beq_iff_eq] at h1 h2; rw [← h1, ← h2]; exact he.symm
  have hreach : ∀ (m : Nat) (a b : Fin G.numVerts), reachN G S m a b = true →
      decodeColor k c a.val = decodeColor k c b.val := by
    intro m
    induction m with
    | zero => intro a b h; simp only [reachN, beq_iff_eq] at h; rw [h]
    | succ m ih =>
      intro a b h
      unfold reachN at h
      rw [Bool.or_eq_true] at h
      rcases h with h' | hany
      · exact ih a b h'
      · rw [List.any_eq_true] at hany
        rcases hany with ⟨w, _, hw⟩
        rw [Bool.and_eq_true] at hw
        exact (ih a w hw.1).trans (hstep w b hw.2)
  exact hreach G.numVerts u v hconn

private theorem count_constOnEdges_eq_pow_components (G : FinGraph) (S k : Nat) :
    ((List.range (k ^ G.numVerts)).filter (isConstOnEdges G S k)).length =
    k ^ (numComponents G S) := by
  cases k with
  | zero =>
    rcases G with ⟨V, E, hloop, hnd⟩
    cases V with
    | zero =>
      have hE : E = [] := by
        cases E with
        | nil => rfl
        | cons e _ => exact Fin.elim0 e.1
      subst hE
      rfl
    | succ n =>
      let G' : FinGraph := ⟨n + 1, E, hloop, hnd⟩
      let reps := (List.finRange (n + 1)).filter (isCompRep G' S)
      have hmem : compRep G' S ⟨0, Nat.zero_lt_succ n⟩ ∈ reps :=
        List.mem_filter.mpr ⟨List.mem_finRange _, isCompRep_compRep G' S ⟨0, Nat.zero_lt_succ n⟩⟩
      have hpos : 0 < reps.length := List.length_pos_of_mem hmem
      change ((List.range (0 ^ (n + 1))).filter (isConstOnEdges G' S 0)).length = 0 ^ reps.length
      rw [Nat.zero_pow (Nat.zero_lt_succ n), Nat.zero_pow hpos]
      rfl
  | succ k' =>
    let reps := (List.finRange G.numVerts).filter (isCompRep G S)
    change ((List.range ((k' + 1) ^ G.numVerts)).filter (isConstOnEdges G S (k' + 1))).length = (k' + 1) ^ reps.length
    let k := k' + 1
    have hkpos : 0 < k := Nat.zero_lt_succ k'
    have hreps_nd : reps.Nodup := List.Pairwise.filter _ (List.nodup_finRange G.numVerts)
    let f : Nat → Nat := fun c =>
      encodeBaseK k reps.length (fun j => decodeColor k c (reps.get j).val)
    let g : Nat → Nat := fun d =>
      encodeBaseK k G.numVerts (fun u => decodeColor k d (reps.idxOf (compRep G S u)))
    have hlen : ((List.range (k ^ G.numVerts)).filter (isConstOnEdges G S k)).length =
        (List.range (k ^ reps.length)).length := by
      apply length_eq_of_bijection
        ((List.range (k ^ G.numVerts)).filter (isConstOnEdges G S k))
        (List.range (k ^ reps.length))
        (List.Pairwise.filter _ List.nodup_range) List.nodup_range f g
      · intro c _
        exact List.mem_range.mpr (encodeBaseK_lt _ (fun j => Nat.mod_lt _ hkpos))
      · intro d hd
        have hdlt := List.mem_range.mp hd
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (encodeBaseK_lt _ (fun u => Nat.mod_lt _ hkpos)), ?_⟩
        unfold isConstOnEdges
        rw [List.all_eq_true]
        intro idx _
        cases hbit : Nat.testBit S idx.val
        · rfl
        · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
          dsimp only [g]
          rw [decodeColor_encodeBaseK (k := k) (n := G.numVerts)
                (fun u => decodeColor k d (reps.idxOf (compRep G S u)))
                (fun _ => Nat.mod_lt _ hkpos) (G.edges.get idx).1,
              decodeColor_encodeBaseK (k := k) (n := G.numVerts)
                (fun u => decodeColor k d (reps.idxOf (compRep G S u)))
                (fun _ => Nat.mod_lt _ hkpos) (G.edges.get idx).2]
          congr 2
          exact compRep_eq_of_connected G S (connected_of_edge G S idx hbit)
      · intro c hc
        rcases List.mem_filter.mp hc with ⟨hclt, hconst⟩
        have hclt' := List.mem_range.mp hclt
        dsimp only [f, g]
        have hfun : (fun u : Fin G.numVerts =>
            decodeColor k (encodeBaseK k reps.length (fun j => decodeColor k c (reps.get j).val))
              (reps.idxOf (compRep G S u))) =
            (fun u : Fin G.numVerts => decodeColor k c u.val) := by
          funext u
          have hmem : compRep G S u ∈ reps :=
            List.mem_filter.mpr ⟨List.mem_finRange _, isCompRep_compRep G S u⟩
          have hidx_lt : reps.idxOf (compRep G S u) < reps.length := List.idxOf_lt_length_of_mem hmem
          have hdec := decodeColor_encodeBaseK (k := k) (n := reps.length)
            (fun j => decodeColor k c (reps.get j).val) (fun _ => Nat.mod_lt _ hkpos)
            ⟨reps.idxOf (compRep G S u), hidx_lt⟩
          rw [hdec]
          have hget : reps.get ⟨reps.idxOf (compRep G S u), hidx_lt⟩ = compRep G S u := by
            simp [List.get_eq_getElem]
          rw [hget]
          exact (const_on_connected_of_constOnEdges G S k c hconst (compRep_connected G S u)).symm
        rw [hfun]
        exact encodeBaseK_decodeColor hclt'
      · intro d hd
        have hdlt := List.mem_range.mp hd
        dsimp only [f, g]
        have hfun : (fun j : Fin reps.length =>
            decodeColor k (encodeBaseK k G.numVerts (fun u => decodeColor k d (reps.idxOf (compRep G S u))))
              (reps.get j).val) =
            (fun j : Fin reps.length => decodeColor k d j.val) := by
          funext j
          rw [decodeColor_encodeBaseK (k := k) (n := G.numVerts)
                (fun u => decodeColor k d (reps.idxOf (compRep G S u)))
                (fun _ => Nat.mod_lt _ hkpos) (reps.get j)]
          have hrep : isCompRep G S (reps.get j) = true :=
            (List.mem_filter.mp (List.get_mem reps j)).2
          rw [compRep_of_isCompRep G S hrep]
          have hidx : reps.idxOf (reps.get j) = j.val := by
            suffices ∀ (l : List (Fin G.numVerts)), l.Nodup → ∀ (i : Fin l.length), l.idxOf (l.get i) = i.val from
              this reps hreps_nd j
            intro l
            induction l with
            | nil => intro _ i; exact Fin.elim0 i
            | cons a l ih =>
              intro hnd i
              have hnd' := List.nodup_cons.mp hnd
              cases i using Fin.cases with
              | zero => simp [List.idxOf_cons_self]
              | succ i' =>
                have hne : a ≠ l[i'.val] := fun h => hnd'.1 (h ▸ List.getElem_mem i'.isLt)
                have hbeq : (a == l[i'.val]) = false := beq_false_of_ne hne
                simp only [List.idxOf, List.findIdx_cons, List.get_eq_getElem, List.getElem_cons_succ,
                  Fin.val_succ, hbeq, cond_false]
                have hih := ih hnd'.2 i'
                simp only [List.idxOf, List.get_eq_getElem] at hih
                omega
          rw [hidx]
        rw [hfun]
        exact encodeBaseK_decodeColor hdlt
    rw [hlen, List.length_range]

private def monoMask (G : FinGraph) (k c : Nat) : Nat :=
  (List.finRange G.edges.length).foldl (fun acc idx =>
    if decodeColor k c (G.edges.get idx).1.val == decodeColor k c (G.edges.get idx).2.val then
      acc + 2 ^ idx.val
    else acc) 0

private theorem foldl_bit_sum {m : Nat} (p : Fin m → Bool) :
    let val := (List.finRange m).foldl (fun acc idx => if p idx then acc + 2 ^ idx.val else acc) 0
    val < 2 ^ m ∧ ∀ i : Fin m, Nat.testBit val i.val = p i := by
  induction m with
  | zero => exact ⟨Nat.zero_lt_one, fun i => Fin.elim0 i⟩
  | succ m ih =>
    let p' : Fin m → Bool := fun i => p i.castSucc
    rcases ih p' with ⟨hval_lt, hval_bit⟩
    simp only [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_map, Fin.val_castSucc, Fin.val_last]
    let v := (List.finRange m).foldl (fun acc idx => if p' idx then acc + 2 ^ idx.val else acc) 0
    have hvm : Nat.testBit v m = false := testBit_lt_of_ge hval_lt (Nat.le_refl m)
    change (if p (Fin.last m) then v + 2 ^ m else v) < 2 ^ (m + 1) ∧
      ∀ i : Fin (m + 1), Nat.testBit (if p (Fin.last m) then v + 2 ^ m else v) i.val = p i
    cases hp : p (Fin.last m)
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨Nat.lt_of_lt_of_le hval_lt (Nat.pow_le_pow_right (by omega) (Nat.le_succ m)), ?_⟩
      intro i
      by_cases him : i.val = m
      · have : i = Fin.last m := Fin.ext him
        subst this; simp only [Fin.val_last]; rw [hvm, hp]
      · exact hval_bit ⟨i.val, by omega⟩
    · simp only [if_true]
      refine ⟨add_pow2_lt (Nat.lt_of_lt_of_le hval_lt (Nat.pow_le_pow_right (by omega) (Nat.le_succ m)))
        (Nat.lt_succ_self m) hvm, ?_⟩
      intro i
      rw [testBit_add_pow2 hvm]
      by_cases him : i.val = m
      · have : i = Fin.last m := Fin.ext him
        subst this; simp [Fin.val_last, hp]
      · rw [beq_false_of_ne him, if_neg Bool.false_ne_true]
        exact hval_bit ⟨i.val, by omega⟩

private theorem part1_whitney (G : FinGraph) (k : Nat) :
    (properColoringCount G k : Int) = whitneyPoly G k := by
  unfold properColoringCount whitneyPoly
  rw [← sumInt_filter_one]
  -- Rewrite each `isProperColorCode` via inclusion-exclusion over `S < 2^|E|`!
  have hie : ∀ c ∈ List.range (k ^ G.numVerts),
      (if isProperColorCode G k c then (1 : Int) else 0) =
      sumInt (List.range (2 ^ G.edges.length)) fun S =>
        if isConstOnEdges G S k c then negOnePow (popcount G.edges.length S) else 0 := by
    intro c _
    have hmono := foldl_bit_sum (m := G.edges.length) (fun idx =>
      decodeColor k c (G.edges.get idx).1.val == decodeColor k c (G.edges.get idx).2.val)
    change monoMask G k c < 2 ^ G.edges.length ∧ ∀ i : Fin G.edges.length, Nat.testBit (monoMask G k c) i.val = (decodeColor k c (G.edges.get i).1.val == decodeColor k c (G.edges.get i).2.val) at hmono
    have hsub_eq : ∀ S, isConstOnEdges G S k c = isSubmask G.edges.length S (monoMask G k c) := by
      intro S
      unfold isConstOnEdges isSubmask
      congr 1; funext idx
      rw [hmono.2 idx]
      simp only [List.get_eq_getElem]
      by_cases heq : decodeColor k c (G.edges[idx.val]).1.val = decodeColor k c (G.edges[idx.val]).2.val <;>
        simp [heq]
    have hprop_eq : isProperColorCode G k c = (monoMask G k c == 0) := by
      cases h1 : isProperColorCode G k c <;> cases h2 : (monoMask G k c == 0)
      · rfl
      · exfalso
        rw [beq_iff_eq] at h2
        have hall : isProperColorCode G k c = true := by
          unfold isProperColorCode
          rw [List.all_eq_true]
          intro e he
          rcases List.mem_iff_get.mp he with ⟨idx, rfl⟩
          have hb := hmono.2 idx
          rw [h2, Nat.zero_testBit] at hb
          simp only [decide_eq_true_eq]
          intro heq
          rw [heq, beq_self_eq_true] at hb; cases hb
        rw [h1] at hall; cases hall
      · exfalso
        have hzero : monoMask G k c = 0 := by
          apply nat_eq_of_testBit_eq hmono.1 (Nat.pow_pos (by omega))
          intro i hi
          rw [hmono.2 ⟨i, hi⟩, Nat.zero_testBit]
          have hall := List.all_eq_true.mp h1 (G.edges.get ⟨i, hi⟩) (List.get_mem _ _)
          simp only [decide_eq_true_eq] at hall
          exact beq_false_of_ne hall
        rw [hzero] at h2; cases h2
      · rfl
    rw [hprop_eq, ← sumInt_submask_alternating G.edges.length (monoMask G k c) hmono.1]
    exact sumInt_congr _ (fun S _ => by rw [hsub_eq S])
  rw [sumInt_congr _ hie, sumInt_swap]
  refine sumInt_congr _ (fun S _ => ?_)
  have hpull : sumInt (List.range (k ^ G.numVerts)) (fun c =>
      if isConstOnEdges G S k c then negOnePow (popcount G.edges.length S) else 0) =
      negOnePow (popcount G.edges.length S) *
        sumInt (List.range (k ^ G.numVerts)) (fun c => if isConstOnEdges G S k c then 1 else 0) := by
    rw [← sumInt_mul_left]
    refine sumInt_congr _ (fun c _ => by cases isConstOnEdges G S k c <;> simp)
  rw [hpull, sumInt_filter_one, count_constOnEdges_eq_pow_components G S k]
  simp

/-! ## Section 4: Part 2 — Genuine Bigraded Chromatic Cochain Complex (`d^2 = 0`) -/

private theorem foldl_nat_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

private theorem foldl_nat_eq_filter_sum {n : Nat} (p q : Fin n → Bool)
    (hpq : ∀ u, q u = true → p u = true) :
    let val := ((List.finRange n).filter p).foldl (fun acc u => if q u then acc + 2 ^ u.val else acc) 0
    val < 2 ^ n ∧ ∀ u : Fin n, Nat.testBit val u.val = q u := by
  have heq : ((List.finRange n).filter p).foldl (fun acc u => if q u then acc + 2 ^ u.val else acc) 0 =
      (List.finRange n).foldl (fun acc u => if q u then acc + 2 ^ u.val else acc) 0 := by
    suffices ∀ (l : List (Fin n)) (init : Nat),
        (l.filter p).foldl (fun acc u => if q u then acc + 2 ^ u.val else acc) init =
        l.foldl (fun acc u => if q u then acc + 2 ^ u.val else acc) init from this _ 0
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro init
      rw [List.filter_cons]
      cases hpa : p a
      · simp only [Bool.false_eq_true, if_false, List.foldl_cons]
        cases hqa : q a
        · exact ih init
        · have := hpq a hqa; rw [hpa] at this; cases this
      · simp only [if_true, List.foldl_cons]
        exact ih _
  rw [heq]
  exact foldl_bit_sum q

private theorem sum_countXInTarget (G : FinGraph) (S T : Nat)
    (maskS : Nat) (hvalidS : isValidState G S maskS = true) :
    ((List.finRange G.numVerts).filter (isCompRep G T)).foldl
      (fun acc u => acc + countXInTarget G S T maskS u) 0 = popcount G.numVerts maskS := by
  have hsupp : ∀ v : Fin G.numVerts, Nat.testBit maskS v.val = true → isCompRep G S v = true := by
    unfold isValidState at hvalidS
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hvalidS
    intro v hv
    have := hvalidS.2 v (List.mem_finRange v)
    rw [hv] at this; simpa using this
  -- Convert both sides to `sumInt` and swap!
  have h1 : ((((List.finRange G.numVerts).filter (isCompRep G T)).foldl
      (fun acc u => acc + countXInTarget G S T maskS u) 0 : Nat) : Int) =
      sumInt ((List.finRange G.numVerts).filter (isCompRep G T))
        (fun u => (countXInTarget G S T maskS u : Int)) := by
    suffices ∀ (l : List (Fin G.numVerts)) (init : Nat),
        ((l.foldl (fun acc u => acc + countXInTarget G S T maskS u) init : Nat) : Int) =
        (init : Int) + sumInt l (fun u => (countXInTarget G S T maskS u : Int)) by
      have := this ((List.finRange G.numVerts).filter (isCompRep G T)) 0
      simpa using this
    intro l
    induction l with
    | nil => intro init; simp [sumInt_nil]
    | cons a l ih =>
      intro init
      rw [List.foldl_cons, ih, sumInt_cons]
      omega
  have h2 : sumInt ((List.finRange G.numVerts).filter (isCompRep G T))
      (fun u => (countXInTarget G S T maskS u : Int)) = (popcount G.numVerts maskS : Int) := by
    have hinner : ∀ u ∈ (List.finRange G.numVerts).filter (isCompRep G T),
        (countXInTarget G S T maskS u : Int) =
        sumInt (List.finRange G.numVerts) (fun w =>
          if isCompRep G S w && Nat.testBit maskS w.val && (compRep G T w == u) then 1 else 0) :=
      fun u _ => (sumInt_filter_one _ _).symm
    rw [sumInt_congr _ hinner, sumInt_swap]
    have houter : ∀ w ∈ List.finRange G.numVerts,
        sumInt ((List.finRange G.numVerts).filter (isCompRep G T)) (fun u =>
          if isCompRep G S w && Nat.testBit maskS w.val && (compRep G T w == u) then 1 else 0) =
        if Nat.testBit maskS w.val then 1 else 0 := by
      intro w _
      cases hbw : Nat.testBit maskS w.val
      · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
        exact sumInt_zero _
      · have hrepS : isCompRep G S w = true := hsupp w hbw
        simp only [hrepS, Bool.and_true, Bool.true_and, if_true]
        have hmem : compRep G T w ∈ (List.finRange G.numVerts).filter (isCompRep G T) :=
          List.mem_filter.mpr ⟨List.mem_finRange _, isCompRep_compRep G T w⟩
        have hcomm : sumInt ((List.finRange G.numVerts).filter (isCompRep G T))
            (fun u => if compRep G T w == u then (1 : Int) else 0) =
            sumInt ((List.finRange G.numVerts).filter (isCompRep G T))
            (fun u => if u == compRep G T w then (1 : Int) else 0) :=
          sumInt_congr _ (fun u _ => by if h : compRep G T w = u then subst h; simp else simp [h, Ne.symm h])
        rw [hcomm]
        exact sumInt_single_of_nodup _ (List.Pairwise.filter _ (List.nodup_finRange _)) _ hmem (fun _ => 1)
    rw [sumInt_congr _ houter, sumInt_filter_one, ← popcount_eq_filter_finRange]
  have h3 : ((((List.finRange G.numVerts).filter (isCompRep G T)).foldl
      (fun acc u => acc + countXInTarget G S T maskS u) 0 : Nat) : Int) = (popcount G.numVerts maskS : Int) :=
    h1.trans h2
  exact Int.ofNat.inj h3

private theorem mergeMask_valid_and_popcount (G : FinGraph) {S T maskS maskT : Nat}
    (hT : T < 2 ^ G.edges.length)
    (hvalidS : isValidState G S maskS = true)
    (hmerge : mergeMask G S T maskS = some maskT) :
    isValidState G T maskT = true ∧ popcount G.numVerts maskT = popcount G.numVerts maskS := by
  unfold mergeMask at hmerge
  dsimp only at hmerge
  split at hmerge
  · cases hmerge
  · next hno =>
    simp only [Option.some.injEq] at hmerge
    subst hmerge
    have hle1 : ∀ u ∈ (List.finRange G.numVerts).filter (isCompRep G T),
        countXInTarget G S T maskS u ≤ 1 := by
      intro u hu
      have hnot : ¬ (2 ≤ countXInTarget G S T maskS u) := by
        intro hge
        apply hno
        rw [List.any_eq_true]
        exact ⟨u, hu, decide_eq_true hge⟩
      omega
    let q : Fin G.numVerts → Bool := fun u =>
      isCompRep G T u && (countXInTarget G S T maskS u == 1)
    have hbit := foldl_nat_eq_filter_sum (p := isCompRep G T) (q := q) (fun u hu => ((Bool.and_eq_true _ _).mp hu).1)
    have hsame : ((List.finRange G.numVerts).filter (isCompRep G T)).foldl
        (fun acc u => if countXInTarget G S T maskS u == 1 then acc + 2 ^ u.val else acc) 0 =
        ((List.finRange G.numVerts).filter (isCompRep G T)).foldl
        (fun acc u => if q u then acc + 2 ^ u.val else acc) 0 := by
      suffices ∀ (l : List (Fin G.numVerts)) (init : Nat), (∀ u ∈ l, isCompRep G T u = true) →
          l.foldl (fun acc u => if countXInTarget G S T maskS u == 1 then acc + 2 ^ u.val else acc) init =
          l.foldl (fun acc u => if q u then acc + 2 ^ u.val else acc) init from
        this _ 0 (fun u hu => (List.mem_filter.mp hu).2)
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons a l ih =>
        intro init hall
        have ha : isCompRep G T a = true := hall a (List.Mem.head _)
        simp only [List.foldl_cons, q, ha, Bool.true_and]
        exact ih _ (fun u hu => hall u (List.Mem.tail _ hu))
    rw [hsame]
    refine ⟨?_, ?_⟩
    · unfold isValidState
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨decide_eq_true hT, decide_eq_true hbit.1⟩, fun v _ => ?_⟩
      rw [hbit.2 v]
      cases hr : isCompRep G T v <;> simp [q, hr]
    · rw [popcount_eq_filter_finRange]
      have hfilt : (List.finRange G.numVerts).filter (fun v =>
          Nat.testBit (((List.finRange G.numVerts).filter (isCompRep G T)).foldl
            (fun acc u => if q u then acc + 2 ^ u.val else acc) 0) v.val) =
          ((List.finRange G.numVerts).filter (isCompRep G T)).filter
            (fun u => countXInTarget G S T maskS u == 1) := by
        rw [List.filter_filter]
        congr 1; funext v
        rw [hbit.2 v]; simp [q, Bool.and_comm]
      rw [hfilt, ← sum_countXInTarget G S T maskS hvalidS]
      suffices ∀ (l : List (Fin G.numVerts)), (∀ u ∈ l, countXInTarget G S T maskS u ≤ 1) →
          (l.filter (fun u => countXInTarget G S T maskS u == 1)).length =
          l.foldl (fun acc u => acc + countXInTarget G S T maskS u) 0 from
        this _ hle1
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro hall
        have ha := hall a (List.Mem.head _)
        rw [List.filter_cons, List.foldl_cons, Nat.zero_add, foldl_nat_shift,
            ← ih (fun u hu => hall u (List.Mem.tail _ hu))]
        have : countXInTarget G S T maskS a = 0 ∨ countXInTarget G S T maskS a = 1 := by omega
        rcases this with h0 | h1
        · simp [h0]
        · simp [h1, Nat.add_comm]

/-- Functoriality of `mergeMask`: for `S ⊆ M ⊆ T`, merging `S → M → T` equals merging `S → T`. -/
private theorem mergeMask_comp (G : FinGraph) {S M T maskS : Nat}
    (hSM : ∀ idx : Fin G.edges.length, Nat.testBit S idx.val = true → Nat.testBit M idx.val = true)
    (hMT : ∀ idx : Fin G.edges.length, Nat.testBit M idx.val = true → Nat.testBit T idx.val = true) :
    (match mergeMask G S M maskS with
     | none => none
     | some maskM => mergeMask G M T maskM) = mergeMask G S T maskS := by
  have hST : ∀ idx : Fin G.edges.length, Nat.testBit S idx.val = true → Nat.testBit T idx.val = true :=
    fun idx h => hMT idx (hSM idx h)
  -- Key counting identity: for every `u ∈ repsT`,
  -- `countXInTarget G S T maskS u = ∑_{w ∈ repsM, compRep G T w = u} countXInTarget G S M maskS w`.
  have hcount_split : ∀ u : Fin G.numVerts,
      (countXInTarget G S T maskS u : Int) =
      sumInt ((List.finRange G.numVerts).filter (isCompRep G M)) (fun w =>
        if compRep G T w == u then (countXInTarget G S M maskS w : Int) else 0) := by
    intro u
    unfold countXInTarget
    rw [← sumInt_filter_one]
    have hinner : ∀ w ∈ (List.finRange G.numVerts).filter (isCompRep G M),
        (if compRep G T w == u then
          (((List.finRange G.numVerts).filter fun v =>
            isCompRep G S v && Nat.testBit maskS v.val && (compRep G M v == w)).length : Int)
         else 0) =
        sumInt (List.finRange G.numVerts) (fun v =>
          if isCompRep G S v && Nat.testBit maskS v.val && (compRep G M v == w) && (compRep G T w == u)
          then 1 else 0) := by
      intro w _
      cases hwu : compRep G T w == u
      · simp only [Bool.and_false, Bool.false_eq_true, if_false]
        exact (sumInt_zero _).symm
      · simp only [Bool.and_true, if_true]
        exact (sumInt_filter_one _ _).symm
    rw [sumInt_congr _ hinner, sumInt_swap]
    refine sumInt_congr _ (fun v _ => ?_)
    have hmemM : compRep G M v ∈ (List.finRange G.numVerts).filter (isCompRep G M) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, isCompRep_compRep G M v⟩
    have hcomm : sumInt ((List.finRange G.numVerts).filter (isCompRep G M)) (fun w =>
        if isCompRep G S v && Nat.testBit maskS v.val && (compRep G M v == w) && (compRep G T w == u)
        then (1 : Int) else 0) =
        sumInt ((List.finRange G.numVerts).filter (isCompRep G M)) (fun w =>
        if w == compRep G M v then
          (if isCompRep G S v && Nat.testBit maskS v.val && (compRep G T w == u) then 1 else 0)
        else 0) := by
      refine sumInt_congr _ (fun w _ => ?_)
      by_cases hmw : compRep G M v = w
      · subst hmw; simp
      · have h1 : (compRep G M v == w) = false := beq_false_of_ne hmw
        have h2 : (w == compRep G M v) = false := beq_false_of_ne (Ne.symm hmw)
        simp [h1, h2]
    rw [hcomm, sumInt_single_of_nodup _ (List.Pairwise.filter _ (List.nodup_finRange _)) _ hmemM,
        compRep_compRep_of_sub G hMT v]
  -- Now compare `mergeMask G S M maskS`
  cases hSM_res : mergeMask G S M maskS with
  | none =>
    unfold mergeMask at hSM_res
    dsimp only at hSM_res
    split at hSM_res
    · next hany =>
      rw [List.any_eq_true] at hany
      rcases hany with ⟨w, hw_mem, hw_ge⟩
      have hw_ge2 : 2 ≤ countXInTarget G S M maskS w := of_decide_eq_true hw_ge
      -- Show `u := compRep G T w` has `countXInTarget G S T maskS u ≥ 2`!
      let u := compRep G T w
      have hu_mem : u ∈ (List.finRange G.numVerts).filter (isCompRep G T) :=
        List.mem_filter.mpr ⟨List.mem_finRange _, isCompRep_compRep G T w⟩
      have hge_term : ∀ (l : List (Fin G.numVerts)) (f : Fin G.numVerts → Int),
          (∀ x ∈ l, 0 ≤ f x) → ∀ x ∈ l, f x ≤ sumInt l f := by
        intro l f hnn
        induction l with
        | nil => intro _ hx; cases hx
        | cons a l ih =>
          intro x hx
          rw [sumInt_cons]
          have hrest : 0 ≤ sumInt l f := by
            have hnn_sum : ∀ (qs : List (Fin G.numVerts)), (∀ z ∈ qs, 0 ≤ f z) → 0 ≤ sumInt qs f := by
              intro qs
              induction qs with
              | nil => intro _; exact Int.le_refl 0
              | cons b qs' ih' =>
                intro hq
                rw [sumInt_cons]
                exact Int.add_nonneg (hq b (List.Mem.head _)) (ih' (fun z hz => hq z (List.Mem.tail _ hz)))
            exact hnn_sum l (fun z hz => hnn z (List.Mem.tail _ hz))
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have h1 := ih (fun z hz => hnn z (List.Mem.tail _ hz)) x hx'
            have h2 := hnn a (List.Mem.head _)
            omega
      have hu_ge2 : 2 ≤ countXInTarget G S T maskS u := by
        have hle := hge_term ((List.finRange G.numVerts).filter (isCompRep G M))
          (fun w' => if compRep G T w' == u then (countXInTarget G S M maskS w' : Int) else 0)
          (fun w' _ => by split <;> omega) w hw_mem
        rw [← hcount_split u] at hle
        dsimp only [u] at hle ⊢
        simp only [beq_self_eq_true, if_true] at hle
        omega
      symm; unfold mergeMask
      rw [if_pos (List.any_eq_true.mpr ⟨u, hu_mem, decide_eq_true hu_ge2⟩)]
    · cases hSM_res
  | some maskM =>
    -- Every `w ∈ repsM` has `countXInTarget G S M maskS w ≤ 1` and `testBit maskM w = (countX == 1)`!
    unfold mergeMask at hSM_res
    dsimp only at hSM_res
    split at hSM_res
    · cases hSM_res
    · next hno =>
      simp only [Option.some.injEq] at hSM_res
      have hle1 : ∀ w ∈ (List.finRange G.numVerts).filter (isCompRep G M),
          countXInTarget G S M maskS w ≤ 1 := by
        intro w hw
        have hnot : ¬ (2 ≤ countXInTarget G S M maskS w) := fun hge =>
          hno (List.any_eq_true.mpr ⟨w, hw, decide_eq_true hge⟩)
        omega
      let q : Fin G.numVerts → Bool := fun w =>
        isCompRep G M w && (countXInTarget G S M maskS w == 1)
      have hbitM := foldl_nat_eq_filter_sum (p := isCompRep G M) (q := q)
        (fun w hw => ((Bool.and_eq_true _ _).mp hw).1)
      have hmaskM_eq : maskM = ((List.finRange G.numVerts).filter (isCompRep G M)).foldl
          (fun acc w => if q w then acc + 2 ^ w.val else acc) 0 := by
        rw [← hSM_res]
        suffices ∀ (l : List (Fin G.numVerts)) (init : Nat), (∀ w ∈ l, isCompRep G M w = true) →
            l.foldl (fun acc w => if countXInTarget G S M maskS w == 1 then acc + 2 ^ w.val else acc) init =
            l.foldl (fun acc w => if q w then acc + 2 ^ w.val else acc) init from
          this _ 0 (fun w hw => (List.mem_filter.mp hw).2)
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons a l ih =>
          intro init hall
          have ha : isCompRep G M a = true := hall a (List.Mem.head _)
          simp only [List.foldl_cons, q, ha, Bool.true_and]
          exact ih _ (fun w hw => hall w (List.Mem.tail _ hw))
      -- Show `countXInTarget G M T maskM u = countXInTarget G S T maskS u` for every `u`!
      have hcount_eq : ∀ u : Fin G.numVerts,
          countXInTarget G M T maskM u = countXInTarget G S T maskS u := by
        intro u
        apply Int.ofNat.inj
        change (countXInTarget G M T maskM u : Int) = (countXInTarget G S T maskS u : Int)
        rw [hcount_split u]
        have hfilt_eq : sumInt ((List.finRange G.numVerts).filter (isCompRep G M))
            (fun w => if compRep G T w == u then (countXInTarget G S M maskS w : Int) else 0) =
            sumInt (List.finRange G.numVerts)
            (fun w => if isCompRep G M w then
              (if compRep G T w == u then (countXInTarget G S M maskS w : Int) else 0) else 0) := by
          suffices ∀ (l : List (Fin G.numVerts)) (p : Fin G.numVerts → Bool) (f : Fin G.numVerts → Int),
              sumInt (l.filter p) f = sumInt l (fun x => if p x then f x else 0) from this _ _ _
          intro l p f
          induction l with
          | nil => rfl
          | cons a l ih =>
            rw [List.filter_cons, sumInt_cons]
            cases p a <;> simp [sumInt_cons, ih]
        rw [hfilt_eq]
        change ((((List.finRange G.numVerts).filter (fun w =>
          isCompRep G M w && Nat.testBit maskM w.val && (compRep G T w == u))).length : Nat) : Int) = _
        rw [← sumInt_filter_one]
        refine sumInt_congr _ (fun w _ => ?_)
        rw [hmaskM_eq, hbitM.2 w]
        cases hrepM : isCompRep G M w
        · simp [q, hrepM]
        · have hw_mem : w ∈ (List.finRange G.numVerts).filter (isCompRep G M) :=
            List.mem_filter.mpr ⟨List.mem_finRange w, hrepM⟩
          have hw_le := hle1 w hw_mem
          have : countXInTarget G S M maskS w = 0 ∨ countXInTarget G S M maskS w = 1 := by omega
          rcases this with h0 | h1
          · simp [q, hrepM, h0]
          · cases compRep G T w == u <;> simp [q, hrepM, h1]
      unfold mergeMask
      simp [hcount_eq]

private theorem part2_bigrading (G : FinGraph) (i j : Nat) (v : Cochain)
    (hv : ∀ S maskS, (popcount G.edges.length S ≠ i ∨ popcount G.numVerts maskS ≠ j) → v S maskS = 0)
    (T maskT : Nat) (hTdeg : popcount G.edges.length T ≠ i + 1 ∨ popcount G.numVerts maskT ≠ j) :
    chromDiff G v T maskT = 0 := by
  unfold chromDiff
  cases hvalT : isValidState G T maskT
  · rfl
  · simp only [if_true]
    have hTlt : T < 2 ^ G.edges.length := by
      unfold isValidState at hvalT
      rw [Bool.and_eq_true, Bool.and_eq_true] at hvalT
      exact of_decide_eq_true hvalT.1.1
    refine (sumInt_congr _ (fun idx _ => ?_)).trans (sumInt_zero _)
    cases hbit : Nat.testBit T idx.val
    · rfl
    · simp only [if_true]
      have hsub : ∀ idx' : Fin G.edges.length,
          Nat.testBit (T - 2 ^ idx.val) idx'.val = true → Nat.testBit T idx'.val = true := by
        intro idx' h'
        rw [testBit_sub_pow2 hbit] at h'
        by_cases heq : idx'.val = idx.val
        · rw [heq, beq_self_eq_true] at h'; cases h'
        · rw [beq_false_of_ne heq, if_neg Bool.false_ne_true] at h'; exact h'
      have hpcS : popcount G.edges.length T = popcount G.edges.length (T - 2 ^ idx.val) + 1 :=
        popcount_sub_pow2 idx.isLt hbit
      have hinner : sumInt (List.range (2 ^ G.numVerts)) (fun maskS =>
          if isValidState G (T - 2 ^ idx.val) maskS &&
            (mergeMask G (T - 2 ^ idx.val) T maskS == some maskT) then
            v (T - 2 ^ idx.val) maskS else 0) = 0 := by
        refine (sumInt_congr _ (fun maskS _ => ?_)).trans (sumInt_zero _)
        cases hvalS : isValidState G (T - 2 ^ idx.val) maskS
        · rfl
        · cases hm : mergeMask G (T - 2 ^ idx.val) T maskS == some maskT
          · rfl
          · simp only [Bool.true_and, if_true]
            have hmerge : mergeMask G (T - 2 ^ idx.val) T maskS = some maskT := beq_iff_eq.mp hm
            have hpcM := (mergeMask_valid_and_popcount G hTlt hvalS hmerge).2
            apply hv
            rcases hTdeg with h1 | h2
            · left; omega
            · right; omega
      rw [hinner, Int.mul_zero]

private theorem part2_d_sq_zero (G : FinGraph) (v : Cochain) (T maskT : Nat) :
    chromDiff G (chromDiff G v) T maskT = 0 := by
  unfold chromDiff
  cases hvalT : isValidState G T maskT
  · rfl
  · simp only [if_true]
    have hTlt : T < 2 ^ G.edges.length := by
      unfold isValidState at hvalT
      rw [Bool.and_eq_true, Bool.and_eq_true] at hvalT
      exact of_decide_eq_true hvalT.1.1
    -- For each `idx2` with `testBit T idx2 = true`, simplify the inner `maskM` sum into a sum over `idx1 ≠ idx2`!
    have hstep1 : ∀ idx2 ∈ List.finRange G.edges.length,
        (if Nat.testBit T idx2.val then
          let M := T - 2 ^ idx2.val
          negOnePow (popcount idx2.val M) *
            sumInt (List.range (2 ^ G.numVerts)) fun maskM =>
              if isValidState G M maskM && (mergeMask G M T maskM == some maskT) then
                (if isValidState G M maskM then
                  sumInt (List.finRange G.edges.length) fun idx1 =>
                    if Nat.testBit M idx1.val then
                      let S := M - 2 ^ idx1.val
                      negOnePow (popcount idx1.val S) *
                        sumInt (List.range (2 ^ G.numVerts)) fun maskS =>
                          if isValidState G S maskS && (mergeMask G S M maskS == some maskM) then
                            v S maskS else 0
                    else 0
                else 0)
              else 0
        else 0) =
        sumInt (List.finRange G.edges.length) fun idx1 =>
          if Nat.testBit T idx2.val && Nat.testBit T idx1.val && (idx1 != idx2) then
            let S := (T - 2 ^ idx2.val) - 2 ^ idx1.val
            negOnePow (popcount idx2.val (T - 2 ^ idx2.val)) *
              negOnePow (popcount idx1.val S) *
              sumInt (List.range (2 ^ G.numVerts)) fun maskS =>
                if isValidState G S maskS && (mergeMask G S T maskS == some maskT) then
                  v S maskS else 0
          else 0 := by
      intro idx2 _
      cases hbit2 : Nat.testBit T idx2.val
      · simp only [Bool.false_and, Bool.false_eq_true, if_false]
        exact (sumInt_zero _).symm
      · simp only [Bool.true_and, if_true]
        let M := T - 2 ^ idx2.val
        have hMlt : M < 2 ^ G.edges.length := by
          have hpos : 0 < 2 ^ idx2.val := Nat.pow_pos (by omega)
          have hle := pow2_le_of_testBit hbit2; omega
        have hMT : ∀ idx : Fin G.edges.length, Nat.testBit M idx.val = true → Nat.testBit T idx.val = true := by
          intro idx h
          rw [testBit_sub_pow2 hbit2] at h
          by_cases heq : idx.val = idx2.val
          · rw [heq, beq_self_eq_true] at h; cases h
          · rw [beq_false_of_ne heq, if_neg Bool.false_ne_true] at h; exact h
        -- Pull the `idx1` sum outside the `maskM` sum via `sumInt_swap`!
        have hpull1 : sumInt (List.range (2 ^ G.numVerts)) (fun maskM =>
            if isValidState G M maskM && (mergeMask G M T maskM == some maskT) then
              (if isValidState G M maskM then
                sumInt (List.finRange G.edges.length) fun idx1 =>
                  if Nat.testBit M idx1.val then
                    let S := M - 2 ^ idx1.val
                    negOnePow (popcount idx1.val S) *
                      sumInt (List.range (2 ^ G.numVerts)) fun maskS =>
                        if isValidState G S maskS && (mergeMask G S M maskS == some maskM) then
                          v S maskS else 0
                  else 0
              else 0)
            else 0) =
            sumInt (List.finRange G.edges.length) (fun idx1 =>
              if Nat.testBit M idx1.val then
                let S := M - 2 ^ idx1.val
                negOnePow (popcount idx1.val S) *
                  sumInt (List.range (2 ^ G.numVerts)) fun maskS =>
                    if isValidState G S maskS && (mergeMask G S T maskS == some maskT) then
                      v S maskS else 0
              else 0) := by
          have hrewrite : sumInt (List.range (2 ^ G.numVerts)) (fun maskM =>
              if isValidState G M maskM && (mergeMask G M T maskM == some maskT) then
                (if isValidState G M maskM then
                  sumInt (List.finRange G.edges.length) fun idx1 =>
                    if Nat.testBit M idx1.val then
                      let S := M - 2 ^ idx1.val
                      negOnePow (popcount idx1.val S) *
                        sumInt (List.range (2 ^ G.numVerts)) fun maskS =>
                          if isValidState G S maskS && (mergeMask G S M maskS == some maskM) then
                            v S maskS else 0
                    else 0
                else 0)
              else 0) =
              sumInt (List.range (2 ^ G.numVerts)) (fun maskM =>
                sumInt (List.finRange G.edges.length) fun idx1 =>
                  if Nat.testBit M idx1.val then
                    let S := M - 2 ^ idx1.val
                    negOnePow (popcount idx1.val S) *
                      (if isValidState G M maskM && (mergeMask G M T maskM == some maskT) then
                        sumInt (List.range (2 ^ G.numVerts)) fun maskS =>
                          if isValidState G S maskS && (mergeMask G S M maskS == some maskM) then
                            v S maskS else 0
                      else 0)
                  else 0) := by
            refine sumInt_congr _ (fun maskM _ => ?_)
            cases hvalM : isValidState G M maskM <;> cases hmt : mergeMask G M T maskM == some maskT
            · simp only [Bool.false_and, Bool.false_eq_true, if_false, Int.mul_zero]
              exact (sumInt_congr _ (fun idx1 _ => by split <;> rfl)).trans (sumInt_zero _) |>.symm
            · simp only [Bool.false_and, Bool.false_eq_true, if_false, Int.mul_zero]
              exact (sumInt_congr _ (fun idx1 _ => by split <;> rfl)).trans (sumInt_zero _) |>.symm
            · simp only [Bool.and_false, Bool.false_eq_true, if_false, Int.mul_zero]
              exact (sumInt_congr _ (fun idx1 _ => by split <;> rfl)).trans (sumInt_zero _) |>.symm
            · simp only [Bool.and_true, if_true]
          rw [hrewrite, sumInt_swap]
          refine sumInt_congr _ (fun idx1 _ => ?_)
          cases hbit1 : Nat.testBit M idx1.val
          · simp only [Bool.false_eq_true, if_false]
            exact sumInt_zero _
          · simp only [if_true]
            let S := M - 2 ^ idx1.val
            have hSM : ∀ idx : Fin G.edges.length, Nat.testBit S idx.val = true → Nat.testBit M idx.val = true := by
              intro idx h
              rw [testBit_sub_pow2 hbit1] at h
              by_cases heq : idx.val = idx1.val
              · rw [heq, beq_self_eq_true] at h; cases h
              · rw [beq_false_of_ne heq, if_neg Bool.false_ne_true] at h; exact h
            rw [sumInt_mul_left]
            congr 1
            -- Swap `maskM` and `maskS` and collapse via `mergeMask_comp`!
            have hpull2 : sumInt (List.range (2 ^ G.numVerts)) (fun maskM =>
                if isValidState G M maskM && (mergeMask G M T maskM == some maskT) then
                  sumInt (List.range (2 ^ G.numVerts)) fun maskS =>
                    if isValidState G S maskS && (mergeMask G S M maskS == some maskM) then
                      v S maskS else 0
                else 0) =
                sumInt (List.range (2 ^ G.numVerts)) (fun maskM =>
                  sumInt (List.range (2 ^ G.numVerts)) fun maskS =>
                    if isValidState G M maskM && (mergeMask G M T maskM == some maskT) &&
                       isValidState G S maskS && (mergeMask G S M maskS == some maskM) then
                      v S maskS else 0) := by
              refine sumInt_congr _ (fun maskM _ => ?_)
              cases isValidState G M maskM && (mergeMask G M T maskM == some maskT)
              · simp only [Bool.false_and, Bool.false_eq_true, if_false]
                exact (sumInt_zero _).symm
              · simp only [Bool.true_and, if_true]
            rw [hpull2, sumInt_swap]
            refine sumInt_congr _ (fun maskS _ => ?_)
            cases hvalS : isValidState G S maskS
            · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
              exact sumInt_zero _
            · simp only [Bool.and_true, Bool.true_and]
              have hcomp := mergeMask_comp G (S := S) (M := M) (T := T) (maskS := maskS) hSM hMT
              cases hsm : mergeMask G S M maskS with
              | none =>
                rw [hsm] at hcomp
                dsimp only at hcomp
                rw [← hcomp]
                refine (sumInt_congr _ (fun maskM _ => by simp)).trans (sumInt_zero _)
              | some maskM0 =>
                rw [hsm] at hcomp
                have hvalidM0 := (mergeMask_valid_and_popcount G hMlt hvalS hsm).1
                have hM0lt : maskM0 < 2 ^ G.numVerts := by
                  unfold isValidState at hvalidM0
                  rw [Bool.and_eq_true, Bool.and_eq_true] at hvalidM0
                  exact of_decide_eq_true hvalidM0.1.2
                have huniq : sumInt (List.range (2 ^ G.numVerts)) (fun maskM =>
                    if isValidState G M maskM && (mergeMask G M T maskM == some maskT) &&
                       (some maskM0 == some maskM) then v S maskS else 0) =
                    sumInt (List.range (2 ^ G.numVerts)) (fun maskM =>
                    if maskM == maskM0 then
                      (if isValidState G M maskM && (mergeMask G M T maskM == some maskT) then v S maskS else 0)
                    else 0) := by
                  refine sumInt_congr _ (fun maskM _ => ?_)
                  have hbeq : (some maskM0 == some maskM) = (maskM == maskM0) := by
                    by_cases h : maskM = maskM0
                    · subst h; simp
                    · have h1 : (maskM == maskM0) = false := beq_false_of_ne h
                      have h2 : (some maskM0 == some maskM) = false :=
                        beq_false_of_ne (fun heq => h (Option.some.inj heq).symm)
                      rw [h1, h2]
                  rw [hbeq]
                  cases maskM == maskM0 <;> simp
                dsimp only at hcomp
                rw [huniq, sumInt_unique_nat _ maskM0 hM0lt, hvalidM0, Bool.true_and, hcomp]
        rw [hpull1, ← sumInt_mul_left]
        refine sumInt_congr _ (fun idx1 _ => ?_)
        have hbit1_eq : Nat.testBit M idx1.val = (Nat.testBit T idx1.val && (idx1 != idx2)) := by
          rw [testBit_sub_pow2 hbit2]
          by_cases heq : idx1 = idx2
          · subst heq; simp
          · have hne : idx1.val ≠ idx2.val := fun h => heq (Fin.ext h)
            simp [beq_false_of_ne hne, bne_iff_ne, heq]
        rw [hbit1_eq]
        cases Nat.testBit T idx1.val && (idx1 != idx2)
        · simp
        · simp only [if_true, Int.mul_assoc]; rfl
    rw [sumInt_congr _ hstep1]
    -- Now pair `(idx2, idx1)` with `(idx1, idx2)`!
    -- Show `2 * sum = sum + sum_swapped = 0`!
    let F : Fin G.edges.length → Fin G.edges.length → Int := fun idx2 idx1 =>
      if Nat.testBit T idx2.val && Nat.testBit T idx1.val && (idx1 != idx2) then
        let S := (T - 2 ^ idx2.val) - 2 ^ idx1.val
        negOnePow (popcount idx2.val (T - 2 ^ idx2.val)) *
          negOnePow (popcount idx1.val S) *
          sumInt (List.range (2 ^ G.numVerts)) fun maskS =>
            if isValidState G S maskS && (mergeMask G S T maskS == some maskT) then
              v S maskS else 0
      else 0
    have hanti : ∀ idx2 idx1 : Fin G.edges.length, F idx2 idx1 + F idx1 idx2 = 0 := by
      intro idx2 idx1
      dsimp only [F]
      by_cases h1 : Nat.testBit T idx1.val = true
      · by_cases h2 : Nat.testBit T idx2.val = true
        · by_cases hne : idx1 = idx2
          · subst hne; simp
          · have hb1 : (idx1 != idx2) = true := bne_iff_ne.mpr hne
            have hb2 : (idx2 != idx1) = true := bne_iff_ne.mpr (Ne.symm hne)
            simp only [h1, h2, hb1, hb2, Bool.and_true, if_true]
            have hS_eq : (T - 2 ^ idx2.val) - 2 ^ idx1.val = (T - 2 ^ idx1.val) - 2 ^ idx2.val := by
              rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm]
            rw [hS_eq, ← Int.add_mul, ← negOnePow_add, ← negOnePow_add]
            have hsign : negOnePow (popcount idx2.val (T - 2 ^ idx2.val) +
                  popcount idx1.val (T - 2 ^ idx1.val - 2 ^ idx2.val)) +
                negOnePow (popcount idx1.val (T - 2 ^ idx1.val) +
                  popcount idx2.val (T - 2 ^ idx1.val - 2 ^ idx2.val)) = 0 := by
              have h12 : Nat.testBit (T - 2 ^ idx1.val) idx2.val = true := by
                rw [testBit_sub_pow2 h1, beq_false_of_ne (fun h => hne (Fin.ext h.symm))]; exact h2
              have h21 : Nat.testBit (T - 2 ^ idx2.val) idx1.val = true := by
                rw [testBit_sub_pow2 h2, beq_false_of_ne (fun h => hne (Fin.ext h))]; exact h1
              have hp2 : popcount idx2.val (T - 2 ^ idx2.val) = popcount idx2.val T :=
                popcount_sub_pow2_of_le (Nat.le_refl _) h2
              have hp1 : popcount idx1.val (T - 2 ^ idx1.val) = popcount idx1.val T :=
                popcount_sub_pow2_of_le (Nat.le_refl _) h1
              rw [hp2, hp1]
              by_cases hlt : idx1.val < idx2.val
              · have ha : popcount idx1.val (T - 2 ^ idx1.val - 2 ^ idx2.val) = popcount idx1.val T := by
                  rw [popcount_sub_pow2_of_le (Nat.le_of_lt hlt) h12,
                      popcount_sub_pow2_of_le (Nat.le_refl _) h1]
                have hb : popcount idx2.val (T - 2 ^ idx1.val - 2 ^ idx2.val) + 1 = popcount idx2.val T := by
                  rw [popcount_sub_pow2_of_le (Nat.le_refl _) h12]
                  exact (popcount_sub_pow2 hlt h1).symm
                rw [ha]
                have := negOnePow_eq_of_add_one
                  (popcount idx1.val T + popcount idx2.val (T - 2 ^ idx1.val - 2 ^ idx2.val))
                  (popcount idx2.val T + popcount idx1.val T) (by omega)
                omega
              · have hgt : idx2.val < idx1.val := by
                  have : idx1.val ≠ idx2.val := fun h => hne (Fin.ext h)
                  omega
                have ha : popcount idx2.val (T - 2 ^ idx1.val - 2 ^ idx2.val) = popcount idx2.val T := by
                  rw [← hS_eq, popcount_sub_pow2_of_le (Nat.le_of_lt hgt) h21,
                      popcount_sub_pow2_of_le (Nat.le_refl _) h2]
                have hb : popcount idx1.val (T - 2 ^ idx1.val - 2 ^ idx2.val) + 1 = popcount idx1.val T := by
                  rw [← hS_eq, popcount_sub_pow2_of_le (Nat.le_refl _) h21]
                  exact (popcount_sub_pow2 hgt h2).symm
                rw [ha]
                exact negOnePow_eq_of_add_one
                  (popcount idx2.val T + popcount idx1.val (T - 2 ^ idx1.val - 2 ^ idx2.val))
                  (popcount idx1.val T + popcount idx2.val T) (by omega)
            rw [hsign, Int.zero_mul]
        · have h2f : Nat.testBit T idx2.val = false := by cases h : Nat.testBit T idx2.val <;> simp_all
          simp [h2f]
      · have h1f : Nat.testBit T idx1.val = false := by cases h : Nat.testBit T idx1.val <;> simp_all
        simp [h1f]
    let total := sumInt (List.finRange G.edges.length) (fun idx2 =>
      sumInt (List.finRange G.edges.length) (fun idx1 => F idx2 idx1))
    change total = 0
    have hdouble : total + total = 0 := by
      have hswap : total = sumInt (List.finRange G.edges.length) (fun idx2 =>
          sumInt (List.finRange G.edges.length) (fun idx1 => F idx1 idx2)) :=
        sumInt_swap _ _ F
      have h1 : total + total =
          sumInt (List.finRange G.edges.length) (fun idx2 =>
            sumInt (List.finRange G.edges.length) (fun idx1 => F idx2 idx1)) +
          sumInt (List.finRange G.edges.length) (fun idx2 =>
            sumInt (List.finRange G.edges.length) (fun idx1 => F idx1 idx2)) :=
        congrArg (total + ·) hswap
      rw [h1, ← sumInt_add]
      refine (sumInt_congr _ (fun idx2 _ => ?_)).trans (sumInt_zero _)
      rw [← sumInt_add]
      exact (sumInt_congr _ (fun idx1 _ => hanti idx2 idx1)).trans (sumInt_zero _)
    omega

/-! ## Section 5: Parts 3 & 4 — Categorification & `S^1` vs `S^2` Dichotomy -/

private def maskSupported (n : Nat) (p : Fin n → Bool) (mask : Nat) : Bool :=
  (List.finRange n).all fun v => !Nat.testBit mask v.val || p v

private theorem sumInt_maskSupported_pow (n : Nat) (p : Fin n → Bool) (y : Int) :
    sumInt (List.range (2 ^ n)) (fun mask =>
      if maskSupported n p mask then y ^ (popcount n mask) else 0) =
    (1 + y) ^ ((List.finRange n).filter p).length := by
  induction n with
  | zero => simp [sumInt, maskSupported, popcount]
  | succ n ih =>
    let p' : Fin n → Bool := fun i => p i.castSucc
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [hpow, sumInt_range_add]
    have hlen : ((List.finRange (n + 1)).filter p).length =
        ((List.finRange n).filter p').length + (if p (Fin.last n) then 1 else 0) := by
      rw [List.finRange_succ_last, List.filter_append, List.filter_cons, List.filter_nil, List.length_append]
      have hmap : ((List.finRange n).map Fin.castSucc).filter p =
          ((List.finRange n).filter p').map Fin.castSucc := by
        rw [List.filter_map]; rfl
      rw [hmap, List.length_map]
      cases p (Fin.last n) <;> simp
    have hlow : sumInt (List.range (2 ^ n)) (fun mask =>
        if maskSupported (n + 1) p mask then y ^ (popcount (n + 1) mask) else 0) =
        sumInt (List.range (2 ^ n)) (fun mask =>
        if maskSupported n p' mask then y ^ (popcount n mask) else 0) := by
      refine sumInt_congr _ (fun mask hm => ?_)
      have hlt := List.mem_range.mp hm
      have hbn : Nat.testBit mask n = false := testBit_lt_of_ge hlt (Nat.le_refl n)
      have hpc : popcount (n + 1) mask = popcount n mask := by simp [popcount, hbn]
      have hsup : maskSupported (n + 1) p mask = maskSupported n p' mask := by
        unfold maskSupported
        rw [List.finRange_succ_last, List.all_append, List.all_cons, List.all_nil, List.all_map]
        simp only [Fin.val_last, hbn, Bool.not_false, Bool.true_or, Bool.and_true]
        rfl
      rw [hsup, hpc]
    have hhigh : sumInt (List.range (2 ^ n)) (fun mask =>
        if maskSupported (n + 1) p (2 ^ n + mask) then y ^ (popcount (n + 1) (2 ^ n + mask)) else 0) =
        if p (Fin.last n) then
          y * sumInt (List.range (2 ^ n)) (fun mask =>
            if maskSupported n p' mask then y ^ (popcount n mask) else 0)
        else 0 := by
      cases hpn : p (Fin.last n)
      · simp only [Bool.false_eq_true, if_false]
        refine (sumInt_congr _ (fun mask hm => ?_)).trans (sumInt_zero _)
        have hlt := List.mem_range.mp hm
        have hbn : Nat.testBit mask n = false := testBit_lt_of_ge hlt (Nat.le_refl n)
        have hsup : maskSupported (n + 1) p (2 ^ n + mask) = false := by
          unfold maskSupported
          rw [List.finRange_succ_last, List.all_append, List.all_cons, List.all_nil]
          have hb1 : Nat.testBit (2 ^ n + mask) n = true := by
            rw [Nat.add_comm, testBit_add_pow2 hbn, beq_self_eq_true]; rfl
          simp only [Fin.val_last, hb1, hpn, Bool.not_true, Bool.false_or, Bool.false_and, Bool.and_false]
        rw [hsup]; rfl
      · simp only [if_true]
        rw [← sumInt_mul_left]
        refine sumInt_congr _ (fun mask hm => ?_)
        have hlt := List.mem_range.mp hm
        have hbn : Nat.testBit mask n = false := testBit_lt_of_ge hlt (Nat.le_refl n)
        have hpc : popcount (n + 1) (2 ^ n + mask) = popcount n mask + 1 := by
          rw [Nat.add_comm (2 ^ n) mask]
          have := popcount_add_pow2 (m := n + 1) (S := mask) (e := n) (Nat.lt_succ_self n) hbn
          have hlowpc : popcount (n + 1) mask = popcount n mask := by simp [popcount, hbn]
          rw [hlowpc] at this; exact this
        have hsup : maskSupported (n + 1) p (2 ^ n + mask) = maskSupported n p' mask := by
          unfold maskSupported
          rw [List.finRange_succ_last, List.all_append, List.all_cons, List.all_nil, List.all_map]
          have hsub : List.all (List.finRange n) ((fun v => !Nat.testBit (2 ^ n + mask) v.val || p v) ∘ Fin.castSucc) =
              List.all (List.finRange n) (fun v => !Nat.testBit mask v.val || p' v) := by
            congr 1; funext v
            simp only [Function.comp, Fin.val_castSucc, p']
            have hvlt := v.isLt
            rw [Nat.add_comm (2 ^ n) mask, testBit_add_pow2 hbn, beq_false_of_ne (by omega)]; rfl
          rw [hsub, hpn]; simp
        rw [hsup, hpc]
        cases maskSupported n p' mask
        · simp
        · simp [Int.pow_succ, Int.mul_comm]
    rw [hlow, hhigh, ih p', hlen]
    cases p (Fin.last n)
    · simp
    · simp only [if_true, Int.pow_succ]
      rw [Int.mul_add, Int.mul_one, Int.mul_comm y]

private theorem chainRank_eq_sumInt (G : FinGraph) (i j : Nat) :
    (chainRank G i j : Int) =
    sumInt (List.range (2 ^ G.edges.length)) fun S =>
      if popcount G.edges.length S == i then
        sumInt (List.range (2 ^ G.numVerts)) fun mask =>
          if isValidState G S mask && (popcount G.numVerts mask == j) then 1 else 0
      else 0 := by
  unfold chainRank
  suffices ∀ (l : List Nat) (init : Nat),
      ((l.foldl (fun acc S =>
        if popcount G.edges.length S == i then
          acc + ((List.range (2 ^ G.numVerts)).filter fun mask =>
            isValidState G S mask && (popcount G.numVerts mask == j)).length
        else acc) init : Nat) : Int) =
      (init : Int) + sumInt l (fun S =>
        if popcount G.edges.length S == i then
          sumInt (List.range (2 ^ G.numVerts)) fun mask =>
            if isValidState G S mask && (popcount G.numVerts mask == j) then 1 else 0
        else 0) by
    have := this (List.range (2 ^ G.edges.length)) 0
    simpa using this
  intro l
  induction l with
  | nil => intro init; simp [sumInt_nil]
  | cons a l ih =>
    intro init
    rw [List.foldl_cons, sumInt_cons]
    cases popcount G.edges.length a == i
    · simp only [Bool.false_eq_true, if_false, Int.zero_add]; exact ih init
    · simp only [if_true]
      rw [ih, sumInt_filter_one]
      omega

private theorem part3_categorification (G : FinGraph) (d : Nat) (t : Int) :
    gradedEuler G d t = whitneyPoly G (1 + t ^ d) := by
  unfold gradedEuler whitneyPoly
  -- Expand `chainRank` and swap `i` with `S`!
  have hinner_S : ∀ i ∈ List.range (G.edges.length + 1),
      negOnePow i * sumInt (List.range (G.numVerts + 1)) (fun j => t ^ (d * j) * (chainRank G i j : Int)) =
      sumInt (List.range (2 ^ G.edges.length)) (fun S =>
        if popcount G.edges.length S == i then
          negOnePow i * sumInt (List.range (G.numVerts + 1)) (fun j =>
            t ^ (d * j) * sumInt (List.range (2 ^ G.numVerts)) (fun mask =>
              if isValidState G S mask && (popcount G.numVerts mask == j) then 1 else 0))
        else 0) := by
    intro i _
    have h1 : sumInt (List.range (G.numVerts + 1)) (fun j => t ^ (d * j) * (chainRank G i j : Int)) =
        sumInt (List.range (2 ^ G.edges.length)) (fun S =>
          if popcount G.edges.length S == i then
            sumInt (List.range (G.numVerts + 1)) (fun j =>
              t ^ (d * j) * sumInt (List.range (2 ^ G.numVerts)) (fun mask =>
                if isValidState G S mask && (popcount G.numVerts mask == j) then 1 else 0))
          else 0) := by
      have h2 : sumInt (List.range (G.numVerts + 1)) (fun j => t ^ (d * j) * (chainRank G i j : Int)) =
          sumInt (List.range (G.numVerts + 1)) (fun j =>
            sumInt (List.range (2 ^ G.edges.length)) (fun S =>
              if popcount G.edges.length S == i then
                t ^ (d * j) * sumInt (List.range (2 ^ G.numVerts)) (fun mask =>
                  if isValidState G S mask && (popcount G.numVerts mask == j) then 1 else 0)
              else 0)) := by
        refine sumInt_congr _ (fun j _ => ?_)
        rw [chainRank_eq_sumInt, ← sumInt_mul_left]
        exact sumInt_congr _ (fun S _ => by split <;> simp)
      rw [h2, sumInt_swap]
      refine sumInt_congr _ (fun S _ => ?_)
      cases popcount G.edges.length S == i
      · exact sumInt_zero _
      · rfl
    rw [h1, ← sumInt_mul_left]
    exact sumInt_congr _ (fun S _ => by split <;> simp)
  rw [sumInt_congr _ hinner_S, sumInt_swap]
  refine sumInt_congr _ (fun S hS => ?_)
  have hSlt := List.mem_range.mp hS
  have hpc_lt : popcount G.edges.length S < G.edges.length + 1 :=
    Nat.lt_succ_of_le (popcount_le G.edges.length S)
  have hcomm : sumInt (List.range (G.edges.length + 1)) (fun i =>
      if popcount G.edges.length S == i then
        negOnePow i * sumInt (List.range (G.numVerts + 1)) (fun j =>
          t ^ (d * j) * sumInt (List.range (2 ^ G.numVerts)) (fun mask =>
            if isValidState G S mask && (popcount G.numVerts mask == j) then 1 else 0))
      else 0) =
      sumInt (List.range (G.edges.length + 1)) (fun i =>
      if i == popcount G.edges.length S then
        negOnePow i * sumInt (List.range (G.numVerts + 1)) (fun j =>
          t ^ (d * j) * sumInt (List.range (2 ^ G.numVerts)) (fun mask =>
            if isValidState G S mask && (popcount G.numVerts mask == j) then 1 else 0))
      else 0) :=
    sumInt_congr _ (fun i _ => by if h : popcount G.edges.length S = i then subst h; simp else simp [h, Ne.symm h])
  rw [hcomm, sumInt_unique_nat _ _ hpc_lt]
  congr 1
  -- Group `mask` sum by `j = popcount G.numVerts mask`!
  have hgroup : sumInt (List.range (G.numVerts + 1)) (fun j =>
      t ^ (d * j) * sumInt (List.range (2 ^ G.numVerts)) (fun mask =>
        if isValidState G S mask && (popcount G.numVerts mask == j) then 1 else 0)) =
      sumInt (List.range (G.numVerts + 1)) (fun j =>
        sumInt (List.range (2 ^ G.numVerts)) (fun mask =>
          if popcount G.numVerts mask == j then
            (if isValidState G S mask then (t ^ d) ^ (popcount G.numVerts mask) else 0)
          else 0)) := by
    refine sumInt_congr _ (fun j _ => ?_)
    rw [← sumInt_mul_left]
    refine sumInt_congr _ (fun mask _ => ?_)
    by_cases hj : popcount G.numVerts mask = j
    · subst hj
      simp only [beq_self_eq_true, Bool.and_true, if_true]
      cases isValidState G S mask
      · simp
      · simp [Int.pow_mul]
    · have hb : (popcount G.numVerts mask == j) = false := beq_false_of_ne hj
      simp [hb]
  rw [hgroup, sumInt_group_by _ _ (popcount G.numVerts)
      (fun mask _ => Nat.lt_succ_of_le (popcount_le G.numVerts mask))]
  have hsup : sumInt (List.range (2 ^ G.numVerts)) (fun mask =>
      if isValidState G S mask then (t ^ d) ^ (popcount G.numVerts mask) else 0) =
      sumInt (List.range (2 ^ G.numVerts)) (fun mask =>
      if maskSupported G.numVerts (isCompRep G S) mask then (t ^ d) ^ (popcount G.numVerts mask) else 0) := by
    refine sumInt_congr _ (fun mask hm => ?_)
    have hmlt := List.mem_range.mp hm
    have hval : isValidState G S mask = maskSupported G.numVerts (isCompRep G S) mask := by
      unfold isValidState maskSupported
      simp [hSlt, hmlt]
    rw [hval]
  rw [hsup, sumInt_maskSupported_pow]
  rfl

private theorem part3_colorings (G : FinGraph) (k : Nat) :
    gradedEuler G 1 ((k : Int) - 1) = (properColoringCount G k : Int) := by
  rw [part3_categorification, Int.pow_one]
  have h : (1 : Int) + ((k : Int) - 1) = (k : Int) := by omega
  rw [h, ← part1_whitney]

private theorem neg_one_pow_odd {d : Nat} (hd : d % 2 = 1) : (-1 : Int) ^ d = -1 := by
  have h : d = 2 * (d / 2) + 1 := by omega
  rw [h, Int.pow_succ, Int.pow_mul]
  have hsq : (-1 : Int) ^ 2 = 1 := rfl
  rw [hsq]
  have hone : ∀ m : Nat, (1 : Int) ^ m = 1 := by
    intro m; induction m with | zero => rfl | succ m ih => simp [Int.pow_succ, ih]
  rw [hone]; rfl

private theorem neg_one_pow_even {d : Nat} (hd : d % 2 = 0) : (-1 : Int) ^ d = 1 := by
  have h : d = 2 * (d / 2) := by omega
  rw [h, Int.pow_mul]
  have hsq : (-1 : Int) ^ 2 = 1 := rfl
  rw [hsq]
  have hone : ∀ m : Nat, (1 : Int) ^ m = 1 := by
    intro m; induction m with | zero => rfl | succ m ih => simp [Int.pow_succ, ih]
  exact hone _

private theorem part4_odd_vanish (G : FinGraph) (d : Nat) (hd : d % 2 = 1) (hV : 1 ≤ G.numVerts) :
    gradedEuler G d (-1) = 0 := by
  rw [part3_categorification, neg_one_pow_odd hd]
  have h0 : (1 : Int) + (-1 : Int) = (0 : Nat) := rfl
  rw [h0, ← part1_whitney]
  unfold properColoringCount
  rw [Nat.zero_pow (by omega)]
  rfl

private theorem part4_even_two_colorings (G : FinGraph) (d : Nat) (hd : d % 2 = 0) :
    gradedEuler G d (-1) = (properColoringCount G 2 : Int) := by
  rw [part3_categorification, neg_one_pow_even hd]
  have h2 : (1 : Int) + 1 = (2 : Nat) := rfl
  rw [h2, ← part1_whitney]

private theorem part4_examples :
    gradedEuler graphK2 1 (-1) = 0 ∧
    gradedEuler graphK2 2 (-1) = 2 ∧
    gradedEuler graphK3 1 (-1) = 0 ∧
    gradedEuler graphK3 2 (-1) = 0 ∧
    gradedEuler graphK3 1 2 = 6 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end OMA.P_mo_323474

/-- Official solution theorem matching `OMA.S_mo_323474.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_323474.main :=
  ⟨OMA.P_mo_323474.part1_whitney,
   OMA.P_mo_323474.part2_bigrading,
   OMA.P_mo_323474.part2_d_sq_zero,
   OMA.P_mo_323474.part3_categorification,
   OMA.P_mo_323474.part3_colorings,
   OMA.P_mo_323474.part4_odd_vanish,
   OMA.P_mo_323474.part4_even_two_colorings,
   OMA.P_mo_323474.part4_examples⟩
