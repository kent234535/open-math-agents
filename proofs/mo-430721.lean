import OMAStatements.S_mo_430721

open OMA.S_mo_430721

/-! ## Section 1: Basic `Rat` and `QVec` Algebra Helpers -/

private instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel 1 (by decide)
  rw [Rat.one_mul] at h
  exact h

private theorem rat_add_right_neg (a : Rat) : a + -a = 0 := by
  rw [Rat.add_comm, Rat.neg_add_cancel]

private theorem rat_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, rat_add_right_neg]

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem rat_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

private theorem rat_inv_mul_cancel (a : Rat) (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [Rat.mul_comm, Rat.mul_inv_cancel a ha]

private theorem rat_mul_eq_zero {a b : Rat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (a⁻¹ * ·) h
    rw [← Rat.mul_assoc, rat_inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1
    exact h1

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  cases rat_mul_eq_zero h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

private theorem rat_neg_ne_zero {a : Rat} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h
  have h1 := congrArg (- ·) h
  rw [Rat.neg_neg, Rat.neg_zero] at h1
  exact ha h1

private theorem rat_eq_of_sub_eq_zero {a b : Rat} (h : a - b = 0) : a = b := by
  have h1 := congrArg (· + b) h
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h1
  exact h1

private theorem rat_mul_left_cancel {a b c : Rat} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (a⁻¹ * ·) h
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, rat_inv_mul_cancel a ha, Rat.one_mul, Rat.one_mul] at h1
  exact h1

private theorem rat_natCast_ne_zero (m : Nat) (hm : m ≠ 0) : (m : Rat) ≠ 0 := by
  intro h
  have h1 : (m : Int) = (0 : Int) := congrArg Rat.num h
  exact hm (Int.ofNat.inj h1)

private theorem rat_natCast_sub_ne_zero {a b : Nat} (hne : a ≠ b) : (a : Rat) - (b : Rat) ≠ 0 := by
  intro h
  have h1 := rat_eq_of_sub_eq_zero h
  have hnum : (a : Int) = (b : Int) := congrArg Rat.num h1
  exact hne (Int.ofNat.inj hnum)

private theorem ratPow_mul (a b : Rat) (n : Nat) : ratPow (a * b) n = ratPow a n * ratPow b n := by
  induction n with
  | zero => exact (Rat.mul_one 1).symm
  | succ n ih =>
    unfold ratPow
    rw [ih, Rat.mul_assoc, ← Rat.mul_assoc b (ratPow a n), Rat.mul_comm b (ratPow a n),
      Rat.mul_assoc (ratPow a n), ← Rat.mul_assoc]

private theorem ratPow_add (a : Rat) (m n : Nat) : ratPow a (m + n) = ratPow a m * ratPow a n := by
  induction m with
  | zero => rw [Nat.zero_add]; unfold ratPow; exact (Rat.one_mul _).symm
  | succ m ih =>
    rw [Nat.succ_add]
    change a * ratPow a (m + n) = (a * ratPow a m) * ratPow a n
    rw [ih, Rat.mul_assoc]

private theorem ratPow_zero_succ (k : Nat) : ratPow 0 (k + 1) = 0 := by
  unfold ratPow; exact Rat.zero_mul _

private theorem ratPow_one (n : Nat) : ratPow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold ratPow; rw [ih, Rat.one_mul]

private theorem ratPow_ne_zero {a : Rat} (ha : a ≠ 0) (n : Nat) : ratPow a n ≠ 0 := by
  induction n with
  | zero => change (1 : Rat) ≠ 0; decide
  | succ n ih => unfold ratPow; exact rat_mul_ne_zero ha ih

private theorem ratPow_inv (a : Rat) (ha : a ≠ 0) (n : Nat) : ratPow a⁻¹ n = (ratPow a n)⁻¹ := by
  have h1 : ratPow a n * ratPow a⁻¹ n = 1 := by
    rw [← ratPow_mul, Rat.mul_inv_cancel a ha, ratPow_one]
  have h2 := congrArg ((ratPow a n)⁻¹ * ·) h1
  rw [← Rat.mul_assoc, rat_inv_mul_cancel _ (ratPow_ne_zero ha n), Rat.one_mul, Rat.mul_one] at h2
  exact h2

private theorem qvec_add_right_neg (V : QVec) (x : V.Carrier) : V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem qvec_neg_unique (V : QVec) (x y : V.Carrier) (h : V.add x y = V.zero) :
    y = V.neg x := by
  have h1 := congrArg (V.add (V.neg x)) h
  rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_zero] at h1
  exact h1

private theorem qvec_neg_eq_smul (V : QVec) (x : V.Carrier) : V.neg x = V.smul (-1) x := by
  symm
  apply qvec_neg_unique V x (V.smul (-1) x)
  have h1 : V.add x (V.smul (-1) x) = V.add (V.smul 1 x) (V.smul (-1) x) := by rw [V.one_smul]
  rw [h1, ← V.add_smul, rat_add_right_neg, V.zero_smul]

private theorem qlin_ext {V W : QVec} {f g : QLinMap V W} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; congr 1; funext x; exact h x

private theorem qlin_map_neg {V W : QVec} (T : QLinMap V W) (x : V.Carrier) :
    T.fn (V.neg x) = W.neg (T.fn x) := by
  rw [qvec_neg_eq_smul, T.map_smul, ← qvec_neg_eq_smul]

private theorem sl2hom_ext {M N : Sl2Mod} {f g : Sl2Hom M N} (h : ∀ x, f.toLin.fn x = g.toLin.fn x) :
    f = g := by
  cases f; cases g; congr 1; exact qlin_ext h

private theorem qvec_add_eq_of_sub {V : QVec} {a b c : V.Carrier}
    (h : V.add a (V.neg b) = c) : a = V.add c b := by
  have h1 := congrArg (fun z => V.add z b) h
  rw [V.add_assoc, V.add_left_neg, V.add_zero] at h1
  exact h1

private theorem submod_neg_mem {M : Sl2Mod} (S : Sl2Submod M) {x : M.V.Carrier} (hx : S.P x) :
    S.P (M.V.neg x) := by
  rw [qvec_neg_eq_smul]
  exact S.smul_mem (-1) x hx

private theorem submod_smul_cancel {M : Sl2Mod} (S : Sl2Submod M) {r : Rat} (hr : r ≠ 0)
    {x : M.V.Carrier} (hx : S.P (M.V.smul r x)) : S.P x := by
  have h1 := S.smul_mem r⁻¹ _ hx
  rw [← M.V.mul_smul, rat_inv_mul_cancel r hr, M.V.one_smul] at h1
  exact h1

/-! ## Section 2: Canonical Finite-Support Sequences (`PolySeq`) & Verma Module `V_n` -/

private def trimZeros : List Rat → List Rat
  | [] => []
  | a :: l =>
    match trimZeros l with
    | [] => if a = 0 then [] else [a]
    | t => a :: t

private theorem trimZeros_idem (l : List Rat) : trimZeros (trimZeros l) = trimZeros l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    conv => lhs; arg 1; unfold trimZeros
    conv => rhs; unfold trimZeros
    cases h : trimZeros l with
    | nil =>
      by_cases ha : a = 0
      · simp [ha, trimZeros]
      · simp [ha, trimZeros]
    | cons b t =>
      rw [h] at ih
      change (match trimZeros (b :: t) with | [] => if a = 0 then [] else [a] | u => a :: u) = a :: b :: t
      rw [ih]

private theorem getD_trimZeros (l : List Rat) (k : Nat) :
    (trimZeros l).getD k 0 = l.getD k 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    unfold trimZeros
    cases h : trimZeros l with
    | nil =>
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte]
        cases k with
        | zero => simp [List.getD]
        | succ k =>
          have hk := ih k
          rw [h] at hk
          simp only [List.getD, List.getElem?_nil, Option.getD_none] at hk ⊢
          exact hk
      · simp only [ha, ↓reduceIte]
        cases k with
        | zero => rfl
        | succ k =>
          have hk := ih k
          rw [h] at hk
          simp only [List.getD, List.getElem?_nil, Option.getD_none, List.getElem?_cons_succ] at hk ⊢
          exact hk
    | cons b t =>
      cases k with
      | zero => rfl
      | succ k =>
        have hk := ih k
        rw [h] at hk
        simp only [List.getD, List.getElem?_cons_succ] at hk ⊢
        exact hk

private theorem trimZeros_eq_of_getD {l1 l2 : List Rat}
    (h : ∀ k, l1.getD k 0 = l2.getD k 0) : trimZeros l1 = trimZeros l2 := by
  induction l1 generalizing l2 with
  | nil =>
    induction l2 with
    | nil => rfl
    | cons b l2 ih2 =>
      have hb : (0 : Rat) = b := h 0
      have ht := ih2 (fun k => h (k + 1))
      unfold trimZeros
      rw [← ht, hb.symm]
      rfl
  | cons a l1 ih1 =>
    cases l2 with
    | nil =>
      have ha : a = 0 := h 0
      have ht := ih1 (l2 := []) (fun k => h (k + 1))
      unfold trimZeros
      rw [ht, ha]
      rfl
    | cons b l2 =>
      have hab : a = b := h 0
      have ht := ih1 (fun k => h (k + 1))
      unfold trimZeros
      rw [ht, hab]

private abbrev PolySeq : Type 0 := { l : List Rat // trimZeros l = l }

private def pCoeff (x : PolySeq) (k : Nat) : Rat := x.1.getD k 0

private theorem pCoeff_ge_len (x : PolySeq) {k : Nat} (hk : x.1.length ≤ k) : pCoeff x k = 0 := by
  unfold pCoeff List.getD
  rw [List.getElem?_eq_none hk]
  rfl

private theorem polySeq_ext {x y : PolySeq} (h : ∀ k, pCoeff x k = pCoeff y k) : x = y := by
  apply Subtype.ext
  have ht := trimZeros_eq_of_getD h
  rw [x.2, y.2] at ht
  exact ht

private def mkPolySeq (len : Nat) (f : Nat → Rat) : PolySeq :=
  ⟨trimZeros (List.ofFn (fun i : Fin len => f i.1)), trimZeros_idem _⟩

private theorem pCoeff_mkPolySeq (len : Nat) (f : Nat → Rat) (k : Nat) :
    pCoeff (mkPolySeq len f) k = if k < len then f k else 0 := by
  unfold pCoeff mkPolySeq
  rw [getD_trimZeros]
  unfold List.getD
  by_cases hk : k < len
  · rw [if_pos hk]
    have hlen : k < (List.ofFn (fun i : Fin len => f i.1)).length := by simp [hk]
    rw [List.getElem?_eq_getElem hlen]
    simp
  · rw [if_neg hk]
    have hge : (List.ofFn (fun i : Fin len => f i.1)).length ≤ k := by simp; omega
    rw [List.getElem?_eq_none hge]
    rfl

private abbrev polySeqVec : QVec where
  Carrier := PolySeq
  zero := ⟨[], rfl⟩
  add x y := mkPolySeq (Nat.max x.1.length y.1.length) (fun k => pCoeff x k + pCoeff y k)
  neg x := mkPolySeq x.1.length (fun k => -pCoeff x k)
  smul r x := mkPolySeq x.1.length (fun k => r * pCoeff x k)
  add_assoc x y z := polySeq_ext fun k => by
    have hadd : ∀ a b : PolySeq,
        pCoeff (mkPolySeq (Nat.max a.1.length b.1.length) (fun j => pCoeff a j + pCoeff b j)) k =
        pCoeff a k + pCoeff b k := by
      intro a b
      rw [pCoeff_mkPolySeq]
      by_cases h : k < Nat.max a.1.length b.1.length
      · rw [if_pos h]
      · rw [if_neg h, pCoeff_ge_len a (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_not_lt h)), pCoeff_ge_len b (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_not_lt h)), Rat.zero_add]
    rw [hadd, hadd, hadd, hadd, Rat.add_assoc]
  zero_add x := polySeq_ext fun k => by
    rw [pCoeff_mkPolySeq]
    by_cases hx : k < x.1.length
    · have h1 : k < Nat.max ([] : List Rat).length x.1.length := Nat.lt_of_lt_of_le hx (Nat.le_max_right _ _)
      rw [if_pos h1]; exact Rat.zero_add _
    · have h1 : ¬ k < Nat.max ([] : List Rat).length x.1.length := by simp; omega
      rw [if_neg h1, pCoeff_ge_len x (Nat.le_of_not_lt hx)]
  add_zero x := polySeq_ext fun k => by
    rw [pCoeff_mkPolySeq]
    by_cases hx : k < x.1.length
    · have h1 : k < Nat.max x.1.length ([] : List Rat).length := Nat.lt_of_lt_of_le hx (Nat.le_max_left _ _)
      rw [if_pos h1]; exact Rat.add_zero _
    · have h1 : ¬ k < Nat.max x.1.length ([] : List Rat).length := by simp; omega
      rw [if_neg h1, pCoeff_ge_len x (Nat.le_of_not_lt hx)]
  add_left_neg x := polySeq_ext fun k => by
    rw [pCoeff_mkPolySeq]
    by_cases h : k < Nat.max (mkPolySeq x.1.length (fun k => -pCoeff x k)).1.length x.1.length
    · rw [if_pos h, pCoeff_mkPolySeq]
      by_cases hx : k < x.1.length
      · rw [if_pos hx, Rat.neg_add_cancel]; rfl
      · rw [if_neg hx, pCoeff_ge_len x (Nat.le_of_not_lt hx), Rat.zero_add]; rfl
    · rw [if_neg h]; rfl
  add_comm x y := polySeq_ext fun k => by
    rw [pCoeff_mkPolySeq, pCoeff_mkPolySeq]
    have hm : Nat.max x.1.length y.1.length = Nat.max y.1.length x.1.length := Nat.max_comm _ _
    rw [hm]
    split
    · exact Rat.add_comm _ _
    · rfl
  smul_zero r := polySeq_ext fun k => by
    rw [pCoeff_mkPolySeq]; simp; rfl
  zero_smul x := polySeq_ext fun k => by
    rw [pCoeff_mkPolySeq]
    split
    · exact Rat.zero_mul _
    · rfl
  one_smul x := polySeq_ext fun k => by
    rw [pCoeff_mkPolySeq]
    by_cases hx : k < x.1.length
    · rw [if_pos hx, Rat.one_mul]
    · rw [if_neg hx, pCoeff_ge_len x (Nat.le_of_not_lt hx)]
  mul_smul r s x := polySeq_ext fun k => by
    have hsm : ∀ t (a : PolySeq), pCoeff (mkPolySeq a.1.length (fun j => t * pCoeff a j)) k = t * pCoeff a k := by
      intro t a; rw [pCoeff_mkPolySeq]
      by_cases h : k < a.1.length
      · rw [if_pos h]
      · rw [if_neg h, pCoeff_ge_len a (Nat.le_of_not_lt h), Rat.mul_zero]
    rw [hsm, hsm, hsm, Rat.mul_assoc]
  smul_add r x y := polySeq_ext fun k => by
    have hadd : ∀ a b : PolySeq,
        pCoeff (mkPolySeq (Nat.max a.1.length b.1.length) (fun j => pCoeff a j + pCoeff b j)) k =
        pCoeff a k + pCoeff b k := by
      intro a b; rw [pCoeff_mkPolySeq]
      by_cases h : k < Nat.max a.1.length b.1.length
      · rw [if_pos h]
      · rw [if_neg h, pCoeff_ge_len a (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_not_lt h)), pCoeff_ge_len b (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_not_lt h)), Rat.zero_add]
    have hsm : ∀ t (a : PolySeq), pCoeff (mkPolySeq a.1.length (fun j => t * pCoeff a j)) k = t * pCoeff a k := by
      intro t a; rw [pCoeff_mkPolySeq]
      by_cases h : k < a.1.length
      · rw [if_pos h]
      · rw [if_neg h, pCoeff_ge_len a (Nat.le_of_not_lt h), Rat.mul_zero]
    rw [hsm, hadd, hadd, hsm, hsm, Rat.mul_add]
  add_smul r s x := polySeq_ext fun k => by
    have hadd : ∀ a b : PolySeq,
        pCoeff (mkPolySeq (Nat.max a.1.length b.1.length) (fun j => pCoeff a j + pCoeff b j)) k =
        pCoeff a k + pCoeff b k := by
      intro a b; rw [pCoeff_mkPolySeq]
      by_cases h : k < Nat.max a.1.length b.1.length
      · rw [if_pos h]
      · rw [if_neg h, pCoeff_ge_len a (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_not_lt h)), pCoeff_ge_len b (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_not_lt h)), Rat.zero_add]
    have hsm : ∀ t (a : PolySeq), pCoeff (mkPolySeq a.1.length (fun j => t * pCoeff a j)) k = t * pCoeff a k := by
      intro t a; rw [pCoeff_mkPolySeq]
      by_cases h : k < a.1.length
      · rw [if_pos h]
      · rw [if_neg h, pCoeff_ge_len a (Nat.le_of_not_lt h), Rat.mul_zero]
    rw [hsm, hadd, hsm, hsm, Rat.add_mul]

private theorem pCoeff_zero (k : Nat) : pCoeff polySeqVec.zero k = 0 := rfl

private theorem pCoeff_add (x y : PolySeq) (k : Nat) :
    pCoeff (polySeqVec.add x y) k = pCoeff x k + pCoeff y k := by
  change pCoeff (mkPolySeq (Nat.max x.1.length y.1.length) (fun k => pCoeff x k + pCoeff y k)) k = _
  rw [pCoeff_mkPolySeq]
  by_cases h : k < Nat.max x.1.length y.1.length
  · rw [if_pos h]
  · rw [if_neg h, pCoeff_ge_len x (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_not_lt h)), pCoeff_ge_len y (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_not_lt h)), Rat.zero_add]

private theorem pCoeff_neg (x : PolySeq) (k : Nat) :
    pCoeff (polySeqVec.neg x) k = -pCoeff x k := by
  change pCoeff (mkPolySeq x.1.length (fun k => -pCoeff x k)) k = _
  rw [pCoeff_mkPolySeq]
  by_cases h : k < x.1.length
  · rw [if_pos h]
  · rw [if_neg h, pCoeff_ge_len x (Nat.le_of_not_lt h), Rat.neg_zero]

private theorem pCoeff_smul (r : Rat) (x : PolySeq) (k : Nat) :
    pCoeff (polySeqVec.smul r x) k = r * pCoeff x k := by
  change pCoeff (mkPolySeq x.1.length (fun k => r * pCoeff x k)) k = _
  rw [pCoeff_mkPolySeq]
  by_cases h : k < x.1.length
  · rw [if_pos h]
  · rw [if_neg h, pCoeff_ge_len x (Nat.le_of_not_lt h), Rat.mul_zero]

private def vermaBasis (j : Nat) : PolySeq :=
  mkPolySeq (j + 1) (fun k => if k = j then 1 else 0)

private theorem pCoeff_vermaBasis (j k : Nat) :
    pCoeff (vermaBasis j) k = if k = j then 1 else 0 := by
  unfold vermaBasis
  rw [pCoeff_mkPolySeq]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

private def vermaE (n : Nat) : QLinMap polySeqVec polySeqVec where
  fn x := mkPolySeq x.1.length (fun k => ((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat)) * pCoeff x (k + 1))
  map_zero := polySeq_ext fun k => by rw [pCoeff_mkPolySeq]; rfl
  map_add x y := polySeq_ext fun k => by
    have h1 : ∀ z : PolySeq, pCoeff (mkPolySeq z.1.length (fun j => ((j + 1 : Nat) : Rat) * ((n : Rat) - (j : Rat)) * pCoeff z (j + 1))) k =
        ((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat)) * pCoeff z (k + 1) := by
      intro z; rw [pCoeff_mkPolySeq]
      by_cases h : k < z.1.length
      · rw [if_pos h]
      · rw [if_neg h, pCoeff_ge_len z (by omega), Rat.mul_zero]
    rw [pCoeff_add, h1 (polySeqVec.add x y), h1 x, h1 y, pCoeff_add, Rat.mul_add]
  map_smul r x := polySeq_ext fun k => by
    have h1 : ∀ z : PolySeq, pCoeff (mkPolySeq z.1.length (fun j => ((j + 1 : Nat) : Rat) * ((n : Rat) - (j : Rat)) * pCoeff z (j + 1))) k =
        ((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat)) * pCoeff z (k + 1) := by
      intro z; rw [pCoeff_mkPolySeq]
      by_cases h : k < z.1.length
      · rw [if_pos h]
      · rw [if_neg h, pCoeff_ge_len z (by omega), Rat.mul_zero]
    rw [pCoeff_smul, h1 (polySeqVec.smul r x), h1 x, pCoeff_smul]
    rw [← Rat.mul_assoc, Rat.mul_comm _ r, Rat.mul_assoc]

private def vermaH (n : Nat) : QLinMap polySeqVec polySeqVec where
  fn x := mkPolySeq x.1.length (fun k => ((n : Rat) - 2 * (k : Rat)) * pCoeff x k)
  map_zero := polySeq_ext fun k => by rw [pCoeff_mkPolySeq]; rfl
  map_add x y := polySeq_ext fun k => by
    have h1 : ∀ z : PolySeq, pCoeff (mkPolySeq z.1.length (fun j => ((n : Rat) - 2 * (j : Rat)) * pCoeff z j)) k =
        ((n : Rat) - 2 * (k : Rat)) * pCoeff z k := by
      intro z; rw [pCoeff_mkPolySeq]
      by_cases h : k < z.1.length
      · rw [if_pos h]
      · rw [if_neg h, pCoeff_ge_len z (Nat.le_of_not_lt h), Rat.mul_zero]
    rw [pCoeff_add, h1 (polySeqVec.add x y), h1 x, h1 y, pCoeff_add, Rat.mul_add]
  map_smul r x := polySeq_ext fun k => by
    have h1 : ∀ z : PolySeq, pCoeff (mkPolySeq z.1.length (fun j => ((n : Rat) - 2 * (j : Rat)) * pCoeff z j)) k =
        ((n : Rat) - 2 * (k : Rat)) * pCoeff z k := by
      intro z; rw [pCoeff_mkPolySeq]
      by_cases h : k < z.1.length
      · rw [if_pos h]
      · rw [if_neg h, pCoeff_ge_len z (Nat.le_of_not_lt h), Rat.mul_zero]
    rw [pCoeff_smul, h1 (polySeqVec.smul r x), h1 x, pCoeff_smul]
    rw [← Rat.mul_assoc, Rat.mul_comm _ r, Rat.mul_assoc]

private def vermaF : QLinMap polySeqVec polySeqVec where
  fn x := mkPolySeq (x.1.length + 1) (fun k => match k with | 0 => 0 | j + 1 => pCoeff x j)
  map_zero := polySeq_ext fun k => by
    rw [pCoeff_mkPolySeq]
    cases k <;> rfl
  map_add x y := polySeq_ext fun k => by
    rw [pCoeff_add, pCoeff_mkPolySeq, pCoeff_mkPolySeq, pCoeff_mkPolySeq]
    cases k with
    | zero => simp [Rat.zero_add]
    | succ j =>
      have h1 : ∀ z : PolySeq, (if j + 1 < z.1.length + 1 then pCoeff z j else 0) = pCoeff z j := by
        intro z
        by_cases h : j + 1 < z.1.length + 1
        · rw [if_pos h]
        · rw [if_neg h, pCoeff_ge_len z (by omega)]
      rw [h1 (polySeqVec.add x y), h1 x, h1 y, pCoeff_add]
  map_smul r x := polySeq_ext fun k => by
    rw [pCoeff_smul, pCoeff_mkPolySeq, pCoeff_mkPolySeq]
    cases k with
    | zero => simp [Rat.mul_zero]
    | succ j =>
      have h1 : ∀ z : PolySeq, (if j + 1 < z.1.length + 1 then pCoeff z j else 0) = pCoeff z j := by
        intro z
        by_cases h : j + 1 < z.1.length + 1
        · rw [if_pos h]
        · rw [if_neg h, pCoeff_ge_len z (by omega)]
      rw [h1 (polySeqVec.smul r x), h1 x, pCoeff_smul]

private theorem pCoeff_vermaE (n : Nat) (x : PolySeq) (k : Nat) :
    pCoeff ((vermaE n).fn x) k = ((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat)) * pCoeff x (k + 1) := by
  change pCoeff (mkPolySeq x.1.length _) k = _
  rw [pCoeff_mkPolySeq]
  by_cases h : k < x.1.length
  · rw [if_pos h]
  · rw [if_neg h, pCoeff_ge_len x (by omega), Rat.mul_zero]

private theorem pCoeff_vermaH (n : Nat) (x : PolySeq) (k : Nat) :
    pCoeff ((vermaH n).fn x) k = ((n : Rat) - 2 * (k : Rat)) * pCoeff x k := by
  change pCoeff (mkPolySeq x.1.length _) k = _
  rw [pCoeff_mkPolySeq]
  by_cases h : k < x.1.length
  · rw [if_pos h]
  · rw [if_neg h, pCoeff_ge_len x (Nat.le_of_not_lt h), Rat.mul_zero]

private theorem pCoeff_vermaF (x : PolySeq) (k : Nat) :
    pCoeff (vermaF.fn x) k = match k with | 0 => 0 | j + 1 => pCoeff x j := by
  change pCoeff (mkPolySeq (x.1.length + 1) _) k = _
  rw [pCoeff_mkPolySeq]
  cases k with
  | zero => simp
  | succ j =>
    change (if j + 1 < x.1.length + 1 then pCoeff x j else 0) = pCoeff x j
    by_cases h : j + 1 < x.1.length + 1
    · rw [if_pos h]
    · rw [if_neg h, pCoeff_ge_len x (by omega)]

private theorem rat_verma_he_coeff (n k : Nat) :
    ((n : Rat) - 2 * (k : Rat)) - ((n : Rat) - 2 * ((k + 1 : Nat) : Rat)) = 2 := by
  rw [Rat.natCast_add k 1]
  change (n : Rat) - 2 * (k : Rat) - ((n : Rat) - 2 * ((k : Rat) + 1)) = 2
  simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_one, Rat.neg_add, Rat.neg_neg]
  have h : (n : Rat) + -(2 * (k : Rat)) + (-(n : Rat) + (2 * (k : Rat) + 2)) =
      ((n : Rat) + -(n : Rat)) + (-(2 * (k : Rat)) + 2 * (k : Rat)) + 2 := by ac_rfl
  rw [h, rat_add_right_neg, Rat.neg_add_cancel, Rat.zero_add, Rat.zero_add]

private theorem rat_verma_hf_coeff (n j : Nat) :
    ((n : Rat) - 2 * ((j + 1 : Nat) : Rat)) - ((n : Rat) - 2 * (j : Rat)) = -2 := by
  have h := congrArg (- ·) (rat_verma_he_coeff n j)
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm] at h
  rw [Rat.sub_eq_add_neg]
  exact h

private theorem rat_verma_ef_coeff (n j : Nat) :
    ((j + 2 : Nat) : Rat) * ((n : Rat) - ((j + 1 : Nat) : Rat)) -
    ((j + 1 : Nat) : Rat) * ((n : Rat) - (j : Rat)) =
    (n : Rat) - 2 * ((j + 1 : Nat) : Rat) := by
  have h1 : ((j + 2 : Nat) : Rat) = (j : Rat) + 2 := by rw [Rat.natCast_add j 2]; rfl
  have h2 : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add j 1]; rfl
  rw [h1, h2]
  simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.add_mul, Rat.mul_neg,
    Rat.neg_add, Rat.neg_neg, Rat.one_mul, Rat.mul_one]
  have h2_eq : (2 : Rat) = 1 + 1 := by
    change ((1 + 1 : Nat) : Rat) = (1 : Rat) + (1 : Rat)
    exact Rat.natCast_add 1 1
  have h2n : 2 * (n : Rat) = (n : Rat) + (n : Rat) := by rw [h2_eq, Rat.add_mul, Rat.one_mul]
  rw [h2n]
  let a := (j : Rat) * (n : Rat)
  let b := (j : Rat) * (j : Rat)
  let j' := (j : Rat)
  let n' := (n : Rat)
  have hlhs : a + (n' + n') + (-b + -(2 * j') + (-j' + -2)) + (-a + -n' + (b + j')) =
      (a + -a) + (-b + b) + (-j' + j') + (n' + -n') + (n' + (-(2 * j') + -2)) := by
    ac_rfl
  rw [hlhs, rat_add_right_neg, Rat.neg_add_cancel, Rat.neg_add_cancel, rat_add_right_neg,
    Rat.zero_add, Rat.zero_add, Rat.zero_add, Rat.zero_add]

private abbrev vermaMod (n : Nat) : Sl2Mod where
  V := polySeqVec
  actE := vermaE n
  actH := vermaH n
  actF := vermaF
  bracket_HE v := polySeq_ext fun k => by
    rw [pCoeff_add, pCoeff_neg, pCoeff_smul, pCoeff_vermaH, pCoeff_vermaE, pCoeff_vermaE, pCoeff_vermaH]
    let c := ((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat)) * pCoeff v (k + 1)
    have hcomm : ((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat)) *
        (((n : Rat) - 2 * ((k + 1 : Nat) : Rat)) * pCoeff v (k + 1)) =
        ((n : Rat) - 2 * ((k + 1 : Nat) : Rat)) * c := by
      dsimp only [c]
      rw [← Rat.mul_assoc, Rat.mul_comm (((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat))),
        Rat.mul_assoc]
    rw [hcomm, ← Rat.neg_mul, ← Rat.add_mul, ← Rat.sub_eq_add_neg, rat_verma_he_coeff]
  bracket_HF v := polySeq_ext fun k => by
    rw [pCoeff_add, pCoeff_neg, pCoeff_smul, pCoeff_vermaH, pCoeff_vermaF, pCoeff_vermaF]
    cases k with
    | zero => simp [Rat.mul_zero, Rat.neg_zero, Rat.zero_add]
    | succ j =>
      change ((n : Rat) - 2 * ((j + 1 : Nat) : Rat)) * pCoeff v j + -pCoeff ((vermaH n).fn v) j = -2 * pCoeff v j
      rw [pCoeff_vermaH, ← Rat.neg_mul, ← Rat.add_mul, ← Rat.sub_eq_add_neg, rat_verma_hf_coeff]
  bracket_EF v := polySeq_ext fun k => by
    rw [pCoeff_add, pCoeff_neg, pCoeff_vermaE, pCoeff_vermaF, pCoeff_vermaF, pCoeff_vermaH]
    cases k with
    | zero =>
      simp only [Rat.neg_zero, Rat.add_zero]
      have h1 : ((0 + 1 : Nat) : Rat) = 1 := rfl
      have h0 : ((0 : Nat) : Rat) = 0 := rfl
      rw [h1, h0, Rat.one_mul, Rat.mul_zero, rat_sub_zero]
    | succ j =>
      change ((j + 2 : Nat) : Rat) * ((n : Rat) - ((j + 1 : Nat) : Rat)) * pCoeff v (j + 1) +
        -pCoeff ((vermaE n).fn v) j = ((n : Rat) - 2 * ((j + 1 : Nat) : Rat)) * pCoeff v (j + 1)
      rw [pCoeff_vermaE, ← Rat.neg_mul, ← Rat.add_mul, ← Rat.sub_eq_add_neg, rat_verma_ef_coeff]

private def vermaGen (n : Nat) : BPlusHWVec (vermaMod n) n where
  vec := vermaBasis 0
  wtH := polySeq_ext fun k => by
    dsimp only [vermaMod]
    rw [pCoeff_vermaH, pCoeff_smul, pCoeff_vermaBasis]
    by_cases hk : k = 0
    · subst hk; simp [Rat.mul_zero, rat_sub_zero]
    · simp [hk, Rat.mul_zero]
  annE := polySeq_ext fun k => by
    dsimp only [vermaMod]
    rw [pCoeff_vermaE, pCoeff_vermaBasis, pCoeff_zero]
    simp

private theorem vermaF_basis (j : Nat) : vermaF.fn (vermaBasis j) = vermaBasis (j + 1) := by
  apply polySeq_ext; intro k
  rw [pCoeff_vermaF, pCoeff_vermaBasis]
  cases k with
  | zero => simp
  | succ k' =>
    change pCoeff (vermaBasis j) k' = if k' + 1 = j + 1 then 1 else 0
    rw [pCoeff_vermaBasis]
    by_cases h : k' = j
    · subst h; simp
    · have h2 : k' + 1 ≠ j + 1 := fun heq => h (Nat.succ.inj heq)
      simp [h]

private theorem vermaE_basis_succ (n j : Nat) :
    (vermaE n).fn (vermaBasis (j + 1)) =
    polySeqVec.smul (((j + 1 : Nat) : Rat) * ((n : Rat) - (j : Rat))) (vermaBasis j) := by
  apply polySeq_ext; intro k
  rw [pCoeff_vermaE, pCoeff_smul, pCoeff_vermaBasis, pCoeff_vermaBasis]
  by_cases h : k = j
  · subst h; simp
  · simp [h, Rat.mul_zero]

private theorem vermaH_basis (n j : Nat) :
    (vermaH n).fn (vermaBasis j) = polySeqVec.smul ((n : Rat) - 2 * (j : Rat)) (vermaBasis j) := by
  apply polySeq_ext; intro k
  rw [pCoeff_vermaH, pCoeff_smul, pCoeff_vermaBasis]
  by_cases h : k = j
  · subst h; rfl
  · simp [h, Rat.mul_zero]

/-! ### Verma Universal Property (`b^+`-Induction) -/

private def iterF (W : Sl2Mod) (w : W.V.Carrier) : Nat → W.V.Carrier
  | 0 => w
  | k + 1 => W.actF.fn (iterF W w k)

private theorem iterF_wtH (W : Sl2Mod) (n : Nat) (w : BPlusHWVec W n) (k : Nat) :
    W.actH.fn (iterF W w.vec k) = W.V.smul ((n : Rat) - 2 * (k : Rat)) (iterF W w.vec k) := by
  induction k with
  | zero =>
    change W.actH.fn w.vec = W.V.smul ((n : Rat) - 2 * (0 : Rat)) w.vec
    rw [Rat.mul_zero, rat_sub_zero]
    exact w.wtH
  | succ k ih =>
    unfold iterF
    have hbr := qvec_add_eq_of_sub (W.bracket_HF (iterF W w.vec k))
    rw [ih, W.actF.map_smul, ← W.V.add_smul] at hbr
    have hcoeff : (-2 : Rat) + ((n : Rat) - 2 * (k : Rat)) = (n : Rat) - 2 * ((k + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add k 1]
      change (-2 : Rat) + ((n : Rat) - 2 * (k : Rat)) = (n : Rat) - 2 * ((k : Rat) + 1)
      simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_one, Rat.neg_add]
      ac_rfl
    rw [hcoeff] at hbr
    exact hbr

private theorem iterF_actE_succ (W : Sl2Mod) (n : Nat) (w : BPlusHWVec W n) (k : Nat) :
    W.actE.fn (iterF W w.vec (k + 1)) =
    W.V.smul (((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat))) (iterF W w.vec k) := by
  induction k with
  | zero =>
    unfold iterF
    have hbr := qvec_add_eq_of_sub (W.bracket_EF w.vec)
    rw [w.annE, W.actF.map_zero, W.V.add_zero, w.wtH] at hbr
    have h1 : ((0 + 1 : Nat) : Rat) * ((n : Rat) - ((0 : Nat) : Rat)) = (n : Rat) := by
      change 1 * ((n : Rat) - 0) = (n : Rat)
      rw [Rat.one_mul, rat_sub_zero]
    rw [h1]
    exact hbr
  | succ k ih =>
    change W.actE.fn (W.actF.fn (iterF W w.vec (k + 1))) = _
    have hbr := qvec_add_eq_of_sub (W.bracket_EF (iterF W w.vec (k + 1)))
    rw [iterF_wtH W n w (k + 1), ih, W.actF.map_smul] at hbr
    change W.actE.fn (W.actF.fn (iterF W w.vec (k + 1))) =
      W.V.add (W.V.smul ((n : Rat) - 2 * ((k + 1 : Nat) : Rat)) (iterF W w.vec (k + 1)))
        (W.V.smul (((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat))) (iterF W w.vec (k + 1))) at hbr
    rw [← W.V.add_smul] at hbr
    have hcoeff : ((n : Rat) - 2 * ((k + 1 : Nat) : Rat)) +
        ((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat)) =
        ((k + 2 : Nat) : Rat) * ((n : Rat) - ((k + 1 : Nat) : Rat)) := by
      have h := rat_verma_ef_coeff n k
      have h1 := congrArg (· + ((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat))) h
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
      exact h1.symm
    rw [hcoeff] at hbr
    exact hbr

private def qvecSum (V : QVec) : (m : Nat) → (Nat → V.Carrier) → V.Carrier
  | 0, _ => V.zero
  | m + 1, f => V.add (qvecSum V m f) (f m)

private theorem qvecSum_add (V : QVec) (m : Nat) (f g : Nat → V.Carrier) :
    qvecSum V m (fun k => V.add (f k) (g k)) = V.add (qvecSum V m f) (qvecSum V m g) := by
  induction m with
  | zero => exact (V.zero_add V.zero).symm
  | succ m ih =>
    unfold qvecSum
    rw [ih, V.add_assoc, ← V.add_assoc (qvecSum V m g), V.add_comm (qvecSum V m g) (f m),
      V.add_assoc (f m), ← V.add_assoc]

private theorem qvecSum_smul (V : QVec) (r : Rat) (m : Nat) (f : Nat → V.Carrier) :
    qvecSum V m (fun k => V.smul r (f k)) = V.smul r (qvecSum V m f) := by
  induction m with
  | zero => exact (V.smul_zero r).symm
  | succ m ih => unfold qvecSum; rw [ih, V.smul_add]

private theorem qvecSum_map {V W : QVec} (T : QLinMap V W) (m : Nat) (f : Nat → V.Carrier) :
    T.fn (qvecSum V m f) = qvecSum W m (fun k => T.fn (f k)) := by
  induction m with
  | zero => exact T.map_zero
  | succ m ih => unfold qvecSum; rw [T.map_add, ih]

private theorem qvecSum_congr (V : QVec) (m : Nat) {f g : Nat → V.Carrier}
    (h : ∀ k, k < m → f k = g k) : qvecSum V m f = qvecSum V m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold qvecSum
    rw [ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self m))), h m (Nat.lt_succ_self m)]

private theorem qvecSum_extend (V : QVec) (m1 m2 : Nat) (hle : m1 ≤ m2) (f : Nat → V.Carrier)
    (hzero : ∀ k, m1 ≤ k → f k = V.zero) : qvecSum V m1 f = qvecSum V m2 f := by
  induction m2 with
  | zero =>
    have hm : m1 = 0 := by omega
    subst hm; rfl
  | succ m2 ih =>
    by_cases hlt : m1 ≤ m2
    · change qvecSum V m1 f = V.add (qvecSum V m2 f) (f m2)
      rw [← ih hlt, hzero m2 hlt, V.add_zero]
    · have hm : m1 = m2 + 1 := by omega
      subst hm; rfl

private theorem qvecSum_shift (V : QVec) (m : Nat) (f : Nat → V.Carrier) (hf0 : f 0 = V.zero) :
    qvecSum V (m + 1) f = qvecSum V m (fun k => f (k + 1)) := by
  induction m with
  | zero => change V.add V.zero (f 0) = V.zero; rw [hf0, V.zero_add]
  | succ m ih => change V.add (qvecSum V (m + 1) f) (f (m + 1)) = V.add (qvecSum V m (fun k => f (k + 1))) (f (m + 1)); rw [ih]

private theorem polySeq_eq_sum (x : PolySeq) :
    x = qvecSum polySeqVec x.1.length (fun k => polySeqVec.smul (pCoeff x k) (vermaBasis k)) := by
  apply polySeq_ext; intro j
  have hsum : ∀ m : Nat, pCoeff (qvecSum polySeqVec m (fun k => polySeqVec.smul (pCoeff x k) (vermaBasis k))) j =
      if j < m then pCoeff x j else 0 := by
    intro m
    induction m with
    | zero => change pCoeff polySeqVec.zero j = if j < 0 then pCoeff x j else 0; rw [if_neg (Nat.not_lt_zero j)]; rfl
    | succ m ih =>
      change pCoeff (polySeqVec.add (qvecSum polySeqVec m _) (polySeqVec.smul (pCoeff x m) (vermaBasis m))) j = _
      rw [pCoeff_add, ih, pCoeff_smul, pCoeff_vermaBasis]
      by_cases hjm : j = m
      · subst hjm; simp [Rat.zero_add, Rat.mul_one]
      · by_cases hlt : j < m
        · have hlt2 : j < m + 1 := Nat.lt_trans hlt (Nat.lt_succ_self m)
          simp [hjm, hlt, hlt2, Rat.mul_zero, Rat.add_zero]
        · have hlt2 : ¬ j < m + 1 := by omega
          simp [hjm, hlt, hlt2, Rat.mul_zero, Rat.add_zero]
  rw [hsum x.1.length]
  by_cases h : j < x.1.length
  · rw [if_pos h]
  · rw [if_neg h, pCoeff_ge_len x (Nat.le_of_not_lt h)]

private def vermaIndMap (n : Nat) (W : Sl2Mod) (w : BPlusHWVec W n) :
    Sl2Hom (vermaMod n) W where
  toLin :=
    { fn := fun x => qvecSum W.V x.1.length (fun k => W.V.smul (pCoeff x k) (iterF W w.vec k))
      map_zero := rfl
      map_add := fun x y => by
        let M := Nat.max (polySeqVec.add x y).1.length (Nat.max x.1.length y.1.length)
        have h1 := qvecSum_extend W.V (polySeqVec.add x y).1.length M (Nat.le_max_left _ _)
          (fun k => W.V.smul (pCoeff (polySeqVec.add x y) k) (iterF W w.vec k))
          (fun k hk => by rw [pCoeff_ge_len _ hk, W.V.zero_smul])
        have h2 := qvecSum_extend W.V x.1.length M (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          (fun k => W.V.smul (pCoeff x k) (iterF W w.vec k))
          (fun k hk => by rw [pCoeff_ge_len _ hk, W.V.zero_smul])
        have h3 := qvecSum_extend W.V y.1.length M (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          (fun k => W.V.smul (pCoeff y k) (iterF W w.vec k))
          (fun k hk => by rw [pCoeff_ge_len _ hk, W.V.zero_smul])
        dsimp only [vermaMod]
        rw [h1, h2, h3, ← qvecSum_add]
        apply qvecSum_congr; intro k _
        rw [pCoeff_add, W.V.add_smul]
      map_smul := fun r x => by
        let M := Nat.max (polySeqVec.smul r x).1.length x.1.length
        have h1 := qvecSum_extend W.V (polySeqVec.smul r x).1.length M (Nat.le_max_left _ _)
          (fun k => W.V.smul (pCoeff (polySeqVec.smul r x) k) (iterF W w.vec k))
          (fun k hk => by rw [pCoeff_ge_len _ hk, W.V.zero_smul])
        have h2 := qvecSum_extend W.V x.1.length M (Nat.le_max_right _ _)
          (fun k => W.V.smul (pCoeff x k) (iterF W w.vec k))
          (fun k hk => by rw [pCoeff_ge_len _ hk, W.V.zero_smul])
        dsimp only [vermaMod]
        rw [h1, h2, ← qvecSum_smul]
        apply qvecSum_congr; intro k _
        rw [pCoeff_smul, W.V.mul_smul] }
  commE x := by
    let M := Nat.max ((vermaE n).fn x).1.length x.1.length
    have h1 := qvecSum_extend W.V ((vermaE n).fn x).1.length M (Nat.le_max_left _ _)
      (fun k => W.V.smul (pCoeff ((vermaE n).fn x) k) (iterF W w.vec k))
      (fun k hk => by rw [pCoeff_ge_len _ hk, W.V.zero_smul])
    have h2 := qvecSum_extend W.V x.1.length (M + 1) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ M))
      (fun k => W.V.smul (pCoeff x k) (iterF W w.vec k))
      (fun k hk => by rw [pCoeff_ge_len _ hk, W.V.zero_smul])
    dsimp only
    rw [h1, h2, qvecSum_map]
    rw [qvecSum_shift W.V M (fun k => W.actE.fn (W.V.smul (pCoeff x k) (iterF W w.vec k)))
      (by rw [W.actE.map_smul]; change W.V.smul (pCoeff x 0) (W.actE.fn w.vec) = W.V.zero; rw [w.annE, W.V.smul_zero])]
    apply qvecSum_congr; intro k _
    rw [pCoeff_vermaE, W.actE.map_smul, iterF_actE_succ W n w k, ← W.V.mul_smul,
      Rat.mul_comm (pCoeff x (k + 1))]
  commH x := by
    let M := Nat.max ((vermaH n).fn x).1.length x.1.length
    have h1 := qvecSum_extend W.V ((vermaH n).fn x).1.length M (Nat.le_max_left _ _)
      (fun k => W.V.smul (pCoeff ((vermaH n).fn x) k) (iterF W w.vec k))
      (fun k hk => by rw [pCoeff_ge_len _ hk, W.V.zero_smul])
    have h2 := qvecSum_extend W.V x.1.length M (Nat.le_max_right _ _)
      (fun k => W.V.smul (pCoeff x k) (iterF W w.vec k))
      (fun k hk => by rw [pCoeff_ge_len _ hk, W.V.zero_smul])
    dsimp only
    rw [h1, h2, qvecSum_map]
    apply qvecSum_congr; intro k _
    rw [pCoeff_vermaH, W.actH.map_smul, iterF_wtH W n w k, ← W.V.mul_smul,
      Rat.mul_comm (pCoeff x k)]
  commF x := by
    let M := Nat.max (vermaF.fn x).1.length (x.1.length + 1)
    have h1 := qvecSum_extend W.V (vermaF.fn x).1.length (M + 1)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ M))
      (fun k => W.V.smul (pCoeff (vermaF.fn x) k) (iterF W w.vec k))
      (fun k hk => by rw [pCoeff_ge_len _ hk, W.V.zero_smul])
    have h2 := qvecSum_extend W.V x.1.length M
      (Nat.le_trans (Nat.le_succ _) (Nat.le_max_right _ _))
      (fun k => W.V.smul (pCoeff x k) (iterF W w.vec k))
      (fun k hk => by rw [pCoeff_ge_len _ hk, W.V.zero_smul])
    dsimp only
    rw [h1, h2, qvecSum_map]
    rw [qvecSum_shift W.V M (fun k => W.V.smul (pCoeff (vermaF.fn x) k) (iterF W w.vec k))
      (by rw [pCoeff_vermaF]; exact W.V.zero_smul _)]
    apply qvecSum_congr; intro k _
    rw [pCoeff_vermaF, W.actF.map_smul]; rfl

private theorem verma_univ (n : Nat) (W : Sl2Mod) (w : BPlusHWVec W n) :
    ∃ f : Sl2Hom (vermaMod n) W, f.toLin.fn (vermaGen n).vec = w.vec ∧
      ∀ g : Sl2Hom (vermaMod n) W, g.toLin.fn (vermaGen n).vec = w.vec → g = f := by
  refine ⟨vermaIndMap n W w, ?_, ?_⟩
  · change qvecSum W.V (vermaBasis 0).1.length (fun k => W.V.smul (pCoeff (vermaBasis 0) k) (iterF W w.vec k)) = w.vec
    have hlen : (vermaBasis 0).1 = [1] := by
      change trimZeros [1] = [1]
      rfl
    rw [hlen]
    change W.V.add W.V.zero (W.V.smul (pCoeff (vermaBasis 0) 0) w.vec) = w.vec
    rw [pCoeff_vermaBasis]; simp [W.V.one_smul, W.V.zero_add]
  · intro g hg
    have hg_basis : ∀ k : Nat, g.toLin.fn (vermaBasis k) = iterF W w.vec k := by
      intro k
      induction k with
      | zero => exact hg
      | succ k ih =>
        have hc := g.commF (vermaBasis k)
        change g.toLin.fn (vermaF.fn (vermaBasis k)) = W.actF.fn (g.toLin.fn (vermaBasis k)) at hc
        rw [vermaF_basis] at hc
        exact hc.trans (congrArg W.actF.fn ih)
    apply sl2hom_ext; intro x
    have hx := polySeq_eq_sum x
    have hlhs : g.toLin.fn x = g.toLin.fn (qvecSum (vermaMod n).V x.1.length (fun k => (vermaMod n).V.smul (pCoeff x k) (vermaBasis k))) :=
      congrArg g.toLin.fn hx
    rw [hlhs, qvecSum_map]
    apply qvecSum_congr; intro k _
    rw [g.toLin.map_smul, hg_basis k]

/-! ### Simple Quotient `L_n = V_n / M_n` and Irreducibility -/

private abbrev finVec (m : Nat) : QVec where
  Carrier := Fin m → Rat
  zero _ := 0
  add x y i := x i + y i
  neg x i := -x i
  smul r x i := r * x i
  add_assoc _ _ _ := funext fun _ => Rat.add_assoc _ _ _
  zero_add _ := funext fun _ => Rat.zero_add _
  add_zero _ := funext fun _ => Rat.add_zero _
  add_left_neg _ := funext fun _ => Rat.neg_add_cancel _
  add_comm _ _ := funext fun _ => Rat.add_comm _ _
  smul_zero r := funext fun _ => Rat.mul_zero r
  zero_smul _ := funext fun _ => Rat.zero_mul _
  one_smul _ := funext fun _ => Rat.one_mul _
  mul_smul r s _ := funext fun _ => Rat.mul_assoc r s _
  smul_add r _ _ := funext fun _ => Rat.mul_add r _ _
  add_smul r s _ := funext fun _ => Rat.add_mul r s _

private abbrev simpleMod (n : Nat) : Sl2Mod where
  V := finVec (n + 1)
  actE :=
    { fn := fun y i =>
        if h : i.1 + 1 < n + 1 then
          ((i.1 + 1 : Nat) : Rat) * ((n : Rat) - (i.1 : Rat)) * y ⟨i.1 + 1, h⟩
        else 0
      map_zero := funext fun i => by change (if h : i.1 + 1 < n + 1 then _ * (0 : Rat) else 0) = 0; split; exact Rat.mul_zero _; rfl
      map_add := fun x y => funext fun i => by
        dsimp only [finVec]
        split
        · exact Rat.mul_add _ _ _
        · exact (Rat.zero_add 0).symm
      map_smul := fun r x => funext fun i => by
        dsimp only [finVec]
        split
        · rw [← Rat.mul_assoc, Rat.mul_comm _ r, Rat.mul_assoc]
        · exact (Rat.mul_zero r).symm }
  actH :=
    { fn := fun y i => ((n : Rat) - 2 * (i.1 : Rat)) * y i
      map_zero := funext fun _ => Rat.mul_zero _
      map_add := fun _ _ => funext fun _ => Rat.mul_add _ _ _
      map_smul := fun r _ => funext fun _ => by rw [← Rat.mul_assoc, Rat.mul_comm _ r, Rat.mul_assoc] }
  actF :=
    { fn := fun y i =>
        match i with
        | ⟨0, _⟩ => 0
        | ⟨j + 1, hj⟩ => y ⟨j, Nat.lt_of_succ_lt hj⟩
      map_zero := funext fun i => by cases i with | mk iv hiv => cases iv <;> rfl
      map_add := fun _ _ => funext fun i => by
        cases i with | mk iv hiv => cases iv with | zero => exact (Rat.zero_add 0).symm | succ _ => rfl
      map_smul := fun r _ => funext fun i => by
        cases i with | mk iv hiv => cases iv with | zero => exact (Rat.mul_zero r).symm | succ _ => rfl }
  bracket_HE v := funext fun i => by
    dsimp only [finVec]
    by_cases h : i.1 + 1 < n + 1
    · rw [dif_pos h, dif_pos h]
      let c := ((i.1 + 1 : Nat) : Rat) * ((n : Rat) - (i.1 : Rat)) * v ⟨i.1 + 1, h⟩
      have hcomm : ((i.1 + 1 : Nat) : Rat) * ((n : Rat) - (i.1 : Rat)) *
          (((n : Rat) - 2 * ((i.1 + 1 : Nat) : Rat)) * v ⟨i.1 + 1, h⟩) =
          ((n : Rat) - 2 * ((i.1 + 1 : Nat) : Rat)) * c := by
        dsimp only [c]
        rw [← Rat.mul_assoc, Rat.mul_comm (((i.1 + 1 : Nat) : Rat) * ((n : Rat) - (i.1 : Rat))),
          Rat.mul_assoc]
      rw [hcomm, ← Rat.neg_mul, ← Rat.add_mul, ← Rat.sub_eq_add_neg, rat_verma_he_coeff]
    · rw [dif_neg h, dif_neg h, Rat.mul_zero, Rat.neg_zero, Rat.add_zero, Rat.mul_zero]
  bracket_HF v := funext fun i => by
    dsimp only [finVec]
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero => simp [Rat.mul_zero, Rat.neg_zero, Rat.zero_add]
      | succ j =>
        rw [← Rat.neg_mul, ← Rat.add_mul, ← Rat.sub_eq_add_neg, rat_verma_hf_coeff]
  bracket_EF v := funext fun i => by
    dsimp only [finVec]
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero =>
        by_cases h1 : 1 < n + 1
        · rw [dif_pos h1, Rat.neg_zero, Rat.add_zero]
          have h01 : ((0 + 1 : Nat) : Rat) = 1 := rfl
          have h00 : ((0 : Nat) : Rat) = 0 := rfl
          rw [h01, h00, Rat.one_mul, Rat.mul_zero, rat_sub_zero]
        · rw [dif_neg h1, Rat.neg_zero, Rat.add_zero]
          have hn0 : n = 0 := by omega
          subst hn0
          change (0 : Rat) = ((0 : Rat) - 2 * 0) * v ⟨0, hiv⟩
          rw [Rat.mul_zero, rat_sub_zero, Rat.zero_mul]
      | succ j =>
        by_cases h : j + 1 + 1 < n + 1
        · have hj1 : j + 1 < n + 1 := by omega
          change (if h' : j + 1 + 1 < n + 1 then ((j + 1 + 1 : Nat) : Rat) * ((n : Rat) - ((j + 1 : Nat) : Rat)) * v ⟨j + 1, hj1⟩ else 0) +
            -(if h' : j + 1 < n + 1 then ((j + 1 : Nat) : Rat) * ((n : Rat) - (j : Rat)) * v ⟨j + 1, h'⟩ else 0) = _
          rw [dif_pos h, dif_pos hj1, ← Rat.neg_mul, ← Rat.add_mul, ← Rat.sub_eq_add_neg, rat_verma_ef_coeff]
        · have hjn : j + 1 = n := by omega
          have hj1 : j + 1 < n + 1 := by omega
          change (if h' : j + 1 + 1 < n + 1 then ((j + 1 + 1 : Nat) : Rat) * ((n : Rat) - ((j + 1 : Nat) : Rat)) * v ⟨j + 1, _⟩ else 0) +
            -(if h' : j + 1 < n + 1 then ((j + 1 : Nat) : Rat) * ((n : Rat) - (j : Rat)) * v ⟨j + 1, h'⟩ else 0) = _
          rw [dif_neg h, dif_pos hj1, Rat.zero_add]
          have hcoeff : -(((j + 1 : Nat) : Rat) * ((n : Rat) - (j : Rat))) =
              (n : Rat) - 2 * ((j + 1 : Nat) : Rat) := by
            have h0 : ((n : Rat) - ((j + 1 : Nat) : Rat)) = 0 := by rw [hjn, rat_sub_self]
            have hef := rat_verma_ef_coeff n j
            rw [h0, Rat.mul_zero, rat_zero_sub] at hef
            exact hef
          rw [← Rat.neg_mul, hcoeff]

private def vermaProj (n : Nat) : Sl2Hom (vermaMod n) (simpleMod n) where
  toLin :=
    { fn := fun x i => pCoeff x i.1
      map_zero := funext fun _ => rfl
      map_add := fun x y => funext fun i => pCoeff_add x y i.1
      map_smul := fun r x => funext fun i => pCoeff_smul r x i.1 }
  commE x := funext fun i => by
    change pCoeff ((vermaE n).fn x) i.1 =
      if h : i.1 + 1 < n + 1 then ((i.1 + 1 : Nat) : Rat) * ((n : Rat) - (i.1 : Rat)) * pCoeff x (i.1 + 1) else 0
    rw [pCoeff_vermaE]
    by_cases h : i.1 + 1 < n + 1
    · rw [dif_pos h]
    · rw [dif_neg h]
      have hin : i.1 = n := by omega
      rw [hin, rat_sub_self, Rat.mul_zero, Rat.zero_mul]
  commH x := funext fun i => pCoeff_vermaH n x i.1
  commF x := funext fun i => by
    change pCoeff (vermaF.fn x) i.1 = _
    rw [pCoeff_vermaF]
    cases i with | mk iv hiv => cases iv <;> rfl

private def simpleEmbed (n : Nat) (y : (simpleMod n).V.Carrier) : PolySeq :=
  mkPolySeq (n + 1) (fun k => if h : k < n + 1 then y ⟨k, h⟩ else 0)

private theorem vermaProj_surj (n : Nat) (y : (simpleMod n).V.Carrier) :
    ∃ x : (vermaMod n).V.Carrier, (vermaProj n).toLin.fn x = y := by
  refine ⟨simpleEmbed n y, funext fun i => ?_⟩
  change pCoeff (mkPolySeq (n + 1) _) i.1 = y i
  rw [pCoeff_mkPolySeq, if_pos i.2, dif_pos i.2]

private theorem vermaProj_nontriv (n : Nat) :
    ∃ x : (vermaMod n).V.Carrier, (vermaProj n).toLin.fn x ≠ (simpleMod n).V.zero := by
  refine ⟨vermaBasis 0, ?_⟩
  intro h
  have h0 := congrFun h ⟨0, Nat.zero_lt_succ n⟩
  change pCoeff (vermaBasis 0) 0 = 0 at h0
  rw [pCoeff_vermaBasis] at h0
  simp at h0

/-! ### Weight-Space Elimination, Maximality of `ker pi`, and Irreducibility of `L_n` -/

private theorem weight_elim {M : Sl2Mod} (S : Sl2Submod M)
    (u : Nat → M.V.Carrier) (lam : Nat → Rat)
    (hwt : ∀ k, M.actH.fn (u k) = M.V.smul (lam k) (u k))
    (hinj : ∀ a b, a ≠ b → lam a ≠ lam b) :
    ∀ (m : Nat) (c : Nat → Rat),
      S.P (qvecSum M.V m (fun k => M.V.smul (c k) (u k))) →
      ∀ j, j < m → S.P (M.V.smul (c j) (u j)) := by
  intro m
  induction m with
  | zero => intro _ _ j hj; omega
  | succ m ih =>
    intro c hmem j hj
    let y := qvecSum M.V (m + 1) (fun k => M.V.smul (c k) (u k))
    have hy' : S.P (M.V.add (M.actH.fn y) (M.V.neg (M.V.smul (lam m) y))) :=
      S.add_mem _ _ (S.actH_mem _ hmem) (submod_neg_mem S (S.smul_mem _ _ hmem))
    have heq : M.V.add (M.actH.fn y) (M.V.neg (M.V.smul (lam m) y)) =
        qvecSum M.V m (fun k => M.V.smul ((lam k - lam m) * c k) (u k)) := by
      have hH : M.actH.fn y = qvecSum M.V (m + 1) (fun k => M.V.smul (lam k * c k) (u k)) := by
        dsimp only [y]
        rw [qvecSum_map]
        apply qvecSum_congr; intro k _
        rw [M.actH.map_smul, hwt k, ← M.V.mul_smul, Rat.mul_comm (c k)]
      have hneg : M.V.neg (M.V.smul (lam m) y) =
          qvecSum M.V (m + 1) (fun k => M.V.smul ((-(lam m)) * c k) (u k)) := by
        dsimp only [y]
        rw [qvec_neg_eq_smul, ← M.V.mul_smul, ← qvecSum_smul]
        apply qvecSum_congr; intro k _
        rw [← M.V.mul_smul, Rat.neg_mul, Rat.one_mul]
      rw [hH, hneg, ← qvecSum_add]
      have hsum : qvecSum M.V (m + 1)
            (fun k => M.V.add (M.V.smul (lam k * c k) (u k)) (M.V.smul (-lam m * c k) (u k))) =
          qvecSum M.V (m + 1) (fun k => M.V.smul ((lam k - lam m) * c k) (u k)) := by
        apply qvecSum_congr; intro k _
        rw [← M.V.add_smul, ← Rat.add_mul, ← Rat.sub_eq_add_neg]
      rw [hsum]
      change M.V.add (qvecSum M.V m _) (M.V.smul ((lam m - lam m) * c m) (u m)) = _
      rw [rat_sub_self, Rat.zero_mul, M.V.zero_smul, M.V.add_zero]
    rw [heq] at hy'
    have hlt_all : ∀ k, k < m → S.P (M.V.smul (c k) (u k)) := by
      intro k hk
      have hck := ih (fun i => (lam i - lam m) * c i) hy' k hk
      rw [M.V.mul_smul] at hck
      have hne : lam k - lam m ≠ 0 := fun h0 => hinj k m (by omega) (rat_eq_of_sub_eq_zero h0)
      exact submod_smul_cancel S hne hck
    by_cases hjm : j < m
    · exact hlt_all j hjm
    · have hjeq : j = m := by omega
      rw [hjeq]
      have hprefix : S.P (qvecSum M.V m (fun k => M.V.smul (c k) (u k))) := by
        clear hmem hy' heq y
        suffices ∀ r, r ≤ m → S.P (qvecSum M.V r (fun k => M.V.smul (c k) (u k))) from this m (Nat.le_refl m)
        intro r
        induction r with
        | zero => intro _; exact S.zero_mem
        | succ r ihr =>
          intro hrm
          unfold qvecSum
          exact S.add_mem _ _ (ihr (Nat.le_of_succ_le hrm)) (hlt_all r (Nat.lt_of_succ_le hrm))
      have hdiff := S.add_mem _ _ hmem (submod_neg_mem S hprefix)
      change S.P (M.V.add (M.V.add (qvecSum M.V m (fun k => M.V.smul (c k) (u k)))
        (M.V.smul (c m) (u m))) (M.V.neg (qvecSum M.V m (fun k => M.V.smul (c k) (u k))))) at hdiff
      rw [M.V.add_comm (qvecSum M.V m _), M.V.add_assoc, qvec_add_right_neg, M.V.add_zero] at hdiff
      exact hdiff

private theorem weight_distinct (n : Nat) (a b : Nat) (hne : a ≠ b) :
    ((n : Rat) - 2 * (a : Rat)) ≠ ((n : Rat) - 2 * (b : Rat)) := by
  intro h
  have h1 := congrArg (fun z => ((n : Rat) - z)) h
  have hcancel : ∀ r : Rat, (n : Rat) - ((n : Rat) - r) = r := by
    intro r
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
      ← Rat.add_assoc, rat_add_right_neg, Rat.zero_add]
  rw [hcancel, hcancel] at h1
  have h2 := rat_mul_left_cancel (by decide : (2 : Rat) ≠ 0) h1
  have h3 : (a : Rat) - (b : Rat) = 0 := by rw [h2, rat_sub_self]
  exact rat_natCast_sub_ne_zero hne h3

private theorem verma_submod_all_of_nontriv (n : Nat) (S : Sl2Submod (vermaMod n))
    (x : (vermaMod n).V.Carrier) (hx : S.P x) (i : Fin (n + 1)) (hni : pCoeff x i.1 ≠ 0) :
    ∀ z : (vermaMod n).V.Carrier, S.P z := by
  have hi_lt : i.1 < x.1.length := by
    by_cases hlt : i.1 < x.1.length
    · exact hlt
    · exact absurd (pCoeff_ge_len x (Nat.le_of_not_lt hlt)) hni
  have hxsum := polySeq_eq_sum x
  rw [hxsum] at hx
  have hci := weight_elim S vermaBasis (fun k => (n : Rat) - 2 * (k : Rat))
    (vermaH_basis n) (weight_distinct n) x.1.length (pCoeff x) hx i.1 hi_lt
  have hbi : S.P (vermaBasis i.1) := submod_smul_cancel S hni hci
  have hdown : ∀ j : Nat, j ≤ n → S.P (vermaBasis j) → S.P (vermaBasis 0) := by
    intro j
    induction j with
    | zero => intro _ h; exact h
    | succ j ihj =>
      intro hjn hbj
      have hE := S.actE_mem _ hbj
      change S.P ((vermaE n).fn (vermaBasis (j + 1))) at hE
      rw [vermaE_basis_succ] at hE
      have hcne : ((j + 1 : Nat) : Rat) * ((n : Rat) - (j : Rat)) ≠ 0 :=
        rat_mul_ne_zero (rat_natCast_ne_zero (j + 1) (Nat.succ_ne_zero j))
          (rat_natCast_sub_ne_zero (by omega))
      exact ihj (Nat.le_of_succ_le hjn) (submod_smul_cancel S hcne hE)
  have hb0 : S.P (vermaBasis 0) := hdown i.1 (Nat.le_of_lt_succ i.2) hbi
  have hall_basis : ∀ k : Nat, S.P (vermaBasis k) := by
    intro k
    induction k with
    | zero => exact hb0
    | succ k ihk =>
      have hF := S.actF_mem _ ihk
      change S.P (vermaF.fn (vermaBasis k)) at hF
      rw [vermaF_basis] at hF
      exact hF
  intro z
  rw [polySeq_eq_sum z]
  suffices ∀ m, S.P (qvecSum polySeqVec m (fun k => polySeqVec.smul (pCoeff z k) (vermaBasis k))) from this z.1.length
  intro m
  induction m with
  | zero => exact S.zero_mem
  | succ m ihm =>
    unfold qvecSum
    exact S.add_mem _ _ ihm (S.smul_mem _ _ (hall_basis m))

private theorem verma_submod_maximal (n : Nat) (S : Sl2Submod (vermaMod n))
    (hprop : IsProperSubmod S) (x : (vermaMod n).V.Carrier) (hx : S.P x) :
    (vermaProj n).toLin.fn x = (simpleMod n).V.zero := by
  funext i
  by_cases hzero : pCoeff x i.1 = 0
  · exact hzero
  · exfalso
    rcases hprop with ⟨z, hz⟩
    exact hz (verma_submod_all_of_nontriv n S x hx i hzero z)

private theorem exists_ne_zero_fin {m : Nat} (v : Fin m → Rat) (hv : v ≠ fun _ => 0) :
    ∃ i : Fin m, v i ≠ 0 := by
  induction m with
  | zero => exact absurd (funext fun i => i.elim0) hv
  | succ m ih =>
    by_cases hlast : v ⟨m, Nat.lt_succ_self m⟩ = 0
    · have hprev : (fun i : Fin m => v i.castSucc) ≠ fun _ => 0 := by
        intro h
        apply hv; funext i
        by_cases him : i.1 < m
        · exact congrFun h ⟨i.1, him⟩
        · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change i.1 = m; have := i.isLt; omega)
          rw [heq, hlast]
      rcases ih (fun i => v i.castSucc) hprev with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩

private theorem simple_irreducible (n : Nat) : IsIrreducible (simpleMod n) := by
  constructor
  · refine ⟨fun i => if i.1 = 0 then 1 else 0, ?_⟩
    intro h
    have h0 := congrFun h ⟨0, Nat.zero_lt_succ n⟩
    change (1 : Rat) = 0 at h0
    exact absurd h0 (by decide)
  · intro S v hv hvne y
    let S' : Sl2Submod (vermaMod n) :=
      { P := fun x => S.P ((vermaProj n).toLin.fn x)
        zero_mem := by rw [(vermaProj n).toLin.map_zero]; exact S.zero_mem
        add_mem := fun a b ha hb => by rw [(vermaProj n).toLin.map_add]; exact S.add_mem _ _ ha hb
        smul_mem := fun r a ha => by rw [(vermaProj n).toLin.map_smul]; exact S.smul_mem r _ ha
        actE_mem := fun a ha => by rw [(vermaProj n).commE]; exact S.actE_mem _ ha
        actH_mem := fun a ha => by rw [(vermaProj n).commH]; exact S.actH_mem _ ha
        actF_mem := fun a ha => by rw [(vermaProj n).commF]; exact S.actF_mem _ ha }
    rcases exists_ne_zero_fin v hvne with ⟨i, hi⟩
    rcases vermaProj_surj n v with ⟨x, hx⟩
    have hxS : S'.P x := by change S.P ((vermaProj n).toLin.fn x); rw [hx]; exact hv
    have hxi : pCoeff x i.1 ≠ 0 := by
      have h1 : pCoeff x i.1 = v i := congrFun hx i
      rw [h1]; exact hi
    rcases vermaProj_surj n y with ⟨z, hz⟩
    have hzS : S'.P z := verma_submod_all_of_nontriv n S' x hxS i hxi z
    change S.P ((vermaProj n).toLin.fn z) at hzS
    rw [hz] at hzS
    exact hzS

/-! ## Section 3: Borel-Weil Module `BW_n`, Isomorphism `L_n ≃ BW_n`, and Polynomial Sections -/

private abbrev bwMod (n : Nat) : Sl2Mod where
  V := finVec (n + 1)
  actE :=
    { fn := fun c i =>
        if h : i.1 + 1 < n + 1 then
          -(((i.1 + 1 : Nat) : Rat)) * c ⟨i.1 + 1, h⟩
        else 0
      map_zero := funext fun i => by change (if h : i.1 + 1 < n + 1 then _ * (0 : Rat) else 0) = 0; split; exact Rat.mul_zero _; rfl
      map_add := fun x y => funext fun i => by
        dsimp only [finVec]
        split
        · exact Rat.mul_add _ _ _
        · exact (Rat.zero_add 0).symm
      map_smul := fun r x => funext fun i => by
        dsimp only [finVec]
        split
        · rw [← Rat.mul_assoc, Rat.mul_comm _ r, Rat.mul_assoc]
        · exact (Rat.mul_zero r).symm }
  actH :=
    { fn := fun c i => ((n : Rat) - 2 * (i.1 : Rat)) * c i
      map_zero := funext fun _ => Rat.mul_zero _
      map_add := fun _ _ => funext fun _ => Rat.mul_add _ _ _
      map_smul := fun r _ => funext fun _ => by rw [← Rat.mul_assoc, Rat.mul_comm _ r, Rat.mul_assoc] }
  actF :=
    { fn := fun c i =>
        match i with
        | ⟨0, _⟩ => 0
        | ⟨j + 1, hj⟩ => -((n : Rat) - (j : Rat)) * c ⟨j, Nat.lt_of_succ_lt hj⟩
      map_zero := funext fun i => by
        cases i with
        | mk iv hiv => cases iv with | zero => rfl | succ _ => exact Rat.mul_zero _
      map_add := fun _ _ => funext fun i => by
        cases i with
        | mk iv hiv => cases iv with | zero => exact (Rat.zero_add 0).symm | succ _ => exact Rat.mul_add _ _ _
      map_smul := fun r _ => funext fun i => by
        cases i with
        | mk iv hiv =>
          cases iv with
          | zero => exact (Rat.mul_zero r).symm
          | succ _ => change _ * (r * _) = r * (_ * _); rw [← Rat.mul_assoc, Rat.mul_comm _ r, Rat.mul_assoc] }
  bracket_HE v := funext fun i => by
    dsimp only [finVec]
    by_cases h : i.1 + 1 < n + 1
    · rw [dif_pos h, dif_pos h]
      let c := -((i.1 + 1 : Nat) : Rat) * v ⟨i.1 + 1, h⟩
      have hcomm : -((i.1 + 1 : Nat) : Rat) * (((n : Rat) - 2 * ((i.1 + 1 : Nat) : Rat)) * v ⟨i.1 + 1, h⟩) =
          ((n : Rat) - 2 * ((i.1 + 1 : Nat) : Rat)) * c := by
        dsimp only [c]
        rw [← Rat.mul_assoc, Rat.mul_comm (-((i.1 + 1 : Nat) : Rat)), Rat.mul_assoc]
      rw [hcomm, ← Rat.neg_mul, ← Rat.add_mul, ← Rat.sub_eq_add_neg, rat_verma_he_coeff]
    · rw [dif_neg h, dif_neg h, Rat.mul_zero, Rat.neg_zero, Rat.add_zero, Rat.mul_zero]
  bracket_HF v := funext fun i => by
    dsimp only [finVec]
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero => simp [Rat.mul_zero, Rat.neg_zero, Rat.zero_add]
      | succ j =>
        change ((n : Rat) - 2 * ((j + 1 : Nat) : Rat)) * (-((n : Rat) - (j : Rat)) * v ⟨j, Nat.lt_of_succ_lt hiv⟩) +
          -(-((n : Rat) - (j : Rat)) * (((n : Rat) - 2 * (j : Rat)) * v ⟨j, Nat.lt_of_succ_lt hiv⟩)) =
          (-2 : Rat) * (-((n : Rat) - (j : Rat)) * v ⟨j, Nat.lt_of_succ_lt hiv⟩)
        let c := -((n : Rat) - (j : Rat)) * v ⟨j, Nat.lt_of_succ_lt hiv⟩
        have hcomm : -((n : Rat) - (j : Rat)) * (((n : Rat) - 2 * (j : Rat)) * v ⟨j, Nat.lt_of_succ_lt hiv⟩) =
            ((n : Rat) - 2 * (j : Rat)) * c := by
          dsimp only [c]
          rw [← Rat.mul_assoc, Rat.mul_comm (-((n : Rat) - (j : Rat))), Rat.mul_assoc]
        rw [hcomm, ← Rat.neg_mul, ← Rat.add_mul, ← Rat.sub_eq_add_neg, rat_verma_hf_coeff]
  bracket_EF v := funext fun i => by
    dsimp only [finVec]
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero =>
        by_cases h1 : 1 < n + 1
        · rw [dif_pos h1, Rat.neg_zero, Rat.add_zero]
          have h01 : ((0 + 1 : Nat) : Rat) = 1 := rfl
          have h00 : ((0 : Nat) : Rat) = 0 := rfl
          rw [h01, h00, rat_sub_zero, Rat.mul_zero, rat_sub_zero, ← Rat.mul_assoc,
            Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
        · rw [dif_neg h1, Rat.neg_zero, Rat.add_zero]
          have hn0 : n = 0 := by omega
          subst hn0
          change (0 : Rat) = ((0 : Rat) - 2 * 0) * v ⟨0, hiv⟩
          rw [Rat.mul_zero, rat_sub_zero, Rat.zero_mul]
      | succ j =>
        by_cases h : j + 1 + 1 < n + 1
        · have hj1 : j + 1 < n + 1 := by omega
          change (if h' : j + 1 + 1 < n + 1 then -((j + 1 + 1 : Nat) : Rat) * (-((n : Rat) - ((j + 1 : Nat) : Rat)) * v ⟨j + 1, hj1⟩) else 0) +
            -(-((n : Rat) - (j : Rat)) * (if h' : j + 1 < n + 1 then -((j + 1 : Nat) : Rat) * v ⟨j + 1, h'⟩ else 0)) = _
          rw [dif_pos h, dif_pos hj1]
          rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg,
            Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_comm ((n : Rat) - (j : Rat)) ((j + 1 : Nat) : Rat),
            ← Rat.neg_mul, ← Rat.add_mul, ← Rat.sub_eq_add_neg, rat_verma_ef_coeff]
        · have hjn : j + 1 = n := by omega
          have hj1 : j + 1 < n + 1 := by omega
          change (if h' : j + 1 + 1 < n + 1 then -((j + 1 + 1 : Nat) : Rat) * (-((n : Rat) - ((j + 1 : Nat) : Rat)) * v ⟨j + 1, hj1⟩) else 0) +
            -(-((n : Rat) - (j : Rat)) * (if h' : j + 1 < n + 1 then -((j + 1 : Nat) : Rat) * v ⟨j + 1, h'⟩ else 0)) = _
          rw [dif_neg h, dif_pos hj1, Rat.zero_add]
          rw [← Rat.mul_assoc, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg,
            Rat.mul_comm ((n : Rat) - (j : Rat)) ((j + 1 : Nat) : Rat), ← Rat.neg_mul]
          have hcoeff : -(((j + 1 : Nat) : Rat) * ((n : Rat) - (j : Rat))) =
              (n : Rat) - 2 * ((j + 1 : Nat) : Rat) := by
            have h0 : ((n : Rat) - ((j + 1 : Nat) : Rat)) = 0 := by rw [hjn, rat_sub_self]
            have hef := rat_verma_ef_coeff n j
            rw [h0, Rat.mul_zero, rat_zero_sub] at hef
            exact hef
          rw [hcoeff]

private def bwScale (n : Nat) : Nat → Rat
  | 0 => 1
  | j + 1 => -((n : Rat) - (j : Rat)) * bwScale n j

private theorem bwScale_ne_zero (n j : Nat) (hjn : j ≤ n) : bwScale n j ≠ 0 := by
  induction j with
  | zero => change (1 : Rat) ≠ 0; decide
  | succ j ih =>
    unfold bwScale
    exact rat_mul_ne_zero (rat_neg_ne_zero (rat_natCast_sub_ne_zero (by omega)))
      (ih (Nat.le_of_succ_le hjn))

private def simpleToBW (n : Nat) : Sl2Hom (simpleMod n) (bwMod n) where
  toLin :=
    { fn := fun y i => bwScale n i.1 * y i
      map_zero := funext fun _ => Rat.mul_zero _
      map_add := fun _ _ => funext fun _ => Rat.mul_add _ _ _
      map_smul := fun r _ => funext fun _ => by
        change bwScale n _ * (r * _) = r * (bwScale n _ * _)
        rw [← Rat.mul_assoc, Rat.mul_comm _ r, Rat.mul_assoc] }
  commE y := funext fun i => by
    dsimp only [simpleMod, bwMod]
    by_cases h : i.1 + 1 < n + 1
    · rw [dif_pos h, dif_pos h]
      have hsc : bwScale n (i.1 + 1) = -((n : Rat) - (i.1 : Rat)) * bwScale n i.1 := rfl
      rw [hsc]
      have hc : bwScale n i.1 * (((i.1 + 1 : Nat) : Rat) * ((n : Rat) - (i.1 : Rat))) =
          -((i.1 + 1 : Nat) : Rat) * (-((n : Rat) - (i.1 : Rat)) * bwScale n i.1) := by
        rw [Rat.neg_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        ac_rfl
      rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_assoc (bwScale n i.1), hc]; ac_rfl
    · rw [dif_neg h, dif_neg h, Rat.mul_zero]
  commH y := funext fun i => by
    dsimp only [simpleMod, bwMod]
    rw [← Rat.mul_assoc, Rat.mul_comm (bwScale n i.1), Rat.mul_assoc]
  commF y := funext fun i => by
    dsimp only [simpleMod, bwMod]
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero => exact Rat.mul_zero _
      | succ j =>
        change (-((n : Rat) - (j : Rat)) * bwScale n j) * y ⟨j, Nat.lt_of_succ_lt hiv⟩ =
          -((n : Rat) - (j : Rat)) * (bwScale n j * y ⟨j, Nat.lt_of_succ_lt hiv⟩)
        rw [Rat.mul_assoc]

private def bwToSimple (n : Nat) : Sl2Hom (bwMod n) (simpleMod n) where
  toLin :=
    { fn := fun c i => (bwScale n i.1)⁻¹ * c i
      map_zero := funext fun _ => Rat.mul_zero _
      map_add := fun _ _ => funext fun _ => Rat.mul_add _ _ _
      map_smul := fun r _ => funext fun _ => by
        change (bwScale n _)⁻¹ * (r * _) = r * ((bwScale n _)⁻¹ * _)
        rw [← Rat.mul_assoc, Rat.mul_comm _ r, Rat.mul_assoc] }
  commE c := funext fun i => by
    dsimp only [simpleMod, bwMod]
    by_cases h : i.1 + 1 < n + 1
    · rw [dif_pos h, dif_pos h]
      have hsc : bwScale n (i.1 + 1) = -((n : Rat) - (i.1 : Rat)) * bwScale n i.1 := rfl
      have hne1 : bwScale n i.1 ≠ 0 := bwScale_ne_zero n i.1 (Nat.le_of_lt_succ i.2)
      have hne12 : bwScale n (i.1 + 1) ≠ 0 := bwScale_ne_zero n (i.1 + 1) (Nat.le_of_lt_succ h)
      have hcoeff : (bwScale n i.1)⁻¹ * -((i.1 + 1 : Nat) : Rat) =
          ((i.1 + 1 : Nat) : Rat) * ((n : Rat) - (i.1 : Rat)) * (bwScale n (i.1 + 1))⁻¹ := by
        have hstep : (bwScale n i.1)⁻¹ * -((i.1 + 1 : Nat) : Rat) * bwScale n (i.1 + 1) =
            ((i.1 + 1 : Nat) : Rat) * ((n : Rat) - (i.1 : Rat)) := by
          rw [hsc]
          have hr : (bwScale n i.1)⁻¹ * -((i.1 + 1 : Nat) : Rat) * (-((n : Rat) - (i.1 : Rat)) * bwScale n i.1) =
              ((bwScale n i.1)⁻¹ * bwScale n i.1) * (-((i.1 + 1 : Nat) : Rat) * -((n : Rat) - (i.1 : Rat))) := by
            ac_rfl
          rw [hr, rat_inv_mul_cancel _ hne1, Rat.one_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        have hstep2 := congrArg (· * (bwScale n (i.1 + 1))⁻¹) hstep
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne12, Rat.mul_one] at hstep2
        exact hstep2
      rw [← Rat.mul_assoc, ← Rat.mul_assoc, hcoeff]
    · rw [dif_neg h, dif_neg h, Rat.mul_zero]
  commH c := funext fun i => by
    dsimp only [simpleMod, bwMod]
    rw [← Rat.mul_assoc, Rat.mul_comm (bwScale n i.1)⁻¹, Rat.mul_assoc]
  commF c := funext fun i => by
    dsimp only [simpleMod, bwMod]
    cases i with
    | mk iv hiv =>
      cases iv with
      | zero => exact Rat.mul_zero _
      | succ j =>
        have hne1 : bwScale n j ≠ 0 := bwScale_ne_zero n j (by omega)
        have hne2 : bwScale n (j + 1) ≠ 0 := bwScale_ne_zero n (j + 1) (Nat.le_of_lt_succ hiv)
        have hcoeff : (bwScale n (j + 1))⁻¹ * -((n : Rat) - (j : Rat)) = (bwScale n j)⁻¹ := by
          have h1 : bwScale n (j + 1) = -((n : Rat) - (j : Rat)) * bwScale n j := rfl
          have h2 : (bwScale n (j + 1))⁻¹ * -((n : Rat) - (j : Rat)) * bwScale n j = 1 := by
            rw [Rat.mul_assoc, ← h1, rat_inv_mul_cancel _ hne2]
          have h3 := congrArg (· * (bwScale n j)⁻¹) h2
          rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne1, Rat.mul_one, Rat.one_mul] at h3
          exact h3
        rw [← Rat.mul_assoc, hcoeff]

private theorem bw_iso_left (n : Nat) (y : (simpleMod n).V.Carrier) :
    (bwToSimple n).toLin.fn ((simpleToBW n).toLin.fn y) = y := by
  funext i
  change (bwScale n i.1)⁻¹ * (bwScale n i.1 * y i) = y i
  rw [← Rat.mul_assoc, rat_inv_mul_cancel _ (bwScale_ne_zero n i.1 (Nat.le_of_lt_succ i.2)), Rat.one_mul]

private theorem bw_iso_right (n : Nat) (c : (bwMod n).V.Carrier) :
    (simpleToBW n).toLin.fn ((bwToSimple n).toLin.fn c) = c := by
  funext i
  change bwScale n i.1 * ((bwScale n i.1)⁻¹ * c i) = c i
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (bwScale_ne_zero n i.1 (Nat.le_of_lt_succ i.2)), Rat.one_mul]

/-! ### Polynomial Evaluation of `BW_n` on `SL_2(Q)` -/

private def bwEvalPoly4 (n : Nat) (c : (bwMod n).V.Carrier) : Poly4 :=
  List.ofFn (fun i : Fin (n + 1) => (0, i.1, 0, n - i.1, c i))

private def bwEvalSec (n : Nat) (c : (bwMod n).V.Carrier) (g : SL2) : Rat :=
  evalPoly4 (bwEvalPoly4 n c) g.a g.b g.c g.d

private theorem evalPoly4_nil (a b c d : Rat) : evalPoly4 [] a b c d = 0 := rfl

private theorem evalPoly4_cons (m : Nat × Nat × Nat × Nat × Rat) (P : Poly4) (a b c d : Rat) :
    evalPoly4 (m :: P) a b c d =
    m.2.2.2.2 * ratPow a m.1 * ratPow b m.2.1 * ratPow c m.2.2.1 * ratPow d m.2.2.2.1 +
      evalPoly4 P a b c d := rfl

private theorem bwEvalSec_is_section (n : Nat) (c : (bwMod n).V.Carrier) :
    IsBorelWeilSectionMinus n (bwEvalSec n c) := by
  refine ⟨⟨bwEvalPoly4 n c, fun _ => rfl⟩, ?_⟩
  intro g t ht u
  unfold bwEvalSec bwEvalPoly4
  have hfold : ∀ (l : List (Fin (n + 1))),
      evalPoly4 (l.map (fun i => (0, i.1, 0, n - i.1, c i)))
        (SL2.mul g (bMinus t ht u)).a (SL2.mul g (bMinus t ht u)).b
        (SL2.mul g (bMinus t ht u)).c (SL2.mul g (bMinus t ht u)).d =
      (ratPow t n)⁻¹ *
        evalPoly4 (l.map (fun i => (0, i.1, 0, n - i.1, c i))) g.a g.b g.c g.d := by
    intro l
    induction l with
    | nil => simp [evalPoly4_nil, Rat.mul_zero]
    | cons i l ih =>
      simp only [List.map_cons, evalPoly4_cons]
      rw [ih, Rat.mul_add]
      apply congrArg (· + _)
      have hb : (SL2.mul g (bMinus t ht u)).b = g.b * t⁻¹ := by
        change g.a * 0 + g.b * t⁻¹ = g.b * t⁻¹
        rw [Rat.mul_zero, Rat.zero_add]
      have hd : (SL2.mul g (bMinus t ht u)).d = g.d * t⁻¹ := by
        change g.c * 0 + g.d * t⁻¹ = g.d * t⁻¹
        rw [Rat.mul_zero, Rat.zero_add]
      rw [hb, hd]
      change c i * 1 * ratPow (g.b * t⁻¹) i.1 * 1 * ratPow (g.d * t⁻¹) (n - i.1) =
        (ratPow t n)⁻¹ * (c i * 1 * ratPow g.b i.1 * 1 * ratPow g.d (n - i.1))
      rw [Rat.mul_one, Rat.mul_one, Rat.mul_one, ratPow_mul, ratPow_mul]
      have hpow : ratPow t⁻¹ i.1 * ratPow t⁻¹ (n - i.1) = (ratPow t n)⁻¹ := by
        rw [← ratPow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2), ratPow_inv t ht n]
      have hrearr : c i * (ratPow g.b i.1 * ratPow t⁻¹ i.1) * (ratPow g.d (n - i.1) * ratPow t⁻¹ (n - i.1)) =
          (ratPow t⁻¹ i.1 * ratPow t⁻¹ (n - i.1)) * (c i * ratPow g.b i.1 * ratPow g.d (n - i.1)) := by
        ac_rfl
      rw [hrearr, hpow]
  have hofFn : ∀ {m : Nat} (f : Fin m → Nat × Nat × Nat × Nat × Rat),
      List.ofFn f = (List.finRange m).map f := by
    intro m f
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.ofFn_succ, List.finRange_succ, List.map_cons, List.map_map]
      exact congrArg (f 0 :: ·) (ih (fun i => f i.succ))
  rw [hofFn]
  exact hfold (List.finRange (n + 1))

private theorem bwEvalSec_one (n : Nat) (c : (bwMod n).V.Carrier) :
    bwEvalSec n c SL2.one = c ⟨0, Nat.zero_lt_succ n⟩ := by
  unfold bwEvalSec bwEvalPoly4
  rw [List.ofFn_succ, evalPoly4_cons]
  have htail : ∀ (m : Nat) (f : Fin m → Fin (n + 1)) (hpos : ∀ i, 1 ≤ (f i).1),
      evalPoly4 (List.ofFn (fun i => (0, (f i).1, 0, n - (f i).1, c (f i))))
        SL2.one.a SL2.one.b SL2.one.c SL2.one.d = 0 := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro f hpos
      rw [List.ofFn_succ, evalPoly4_cons, ih (fun i => f i.succ) (fun i => hpos i.succ), Rat.add_zero]
      have h0 : ∃ k, (f 0).1 = k + 1 := ⟨(f 0).1 - 1, by have := hpos 0; omega⟩
      rcases h0 with ⟨k, hk⟩
      change c (f 0) * 1 * ratPow 0 (f 0).1 * 1 * ratPow 1 (n - (f 0).1) = 0
      rw [hk, ratPow_zero_succ, Rat.mul_zero, Rat.zero_mul, Rat.zero_mul]
  have ht := htail n Fin.succ (fun i => Nat.succ_le_succ (Nat.zero_le i.1))
  change c ⟨0, Nat.zero_lt_succ n⟩ * 1 * 1 * 1 * ratPow 1 (n - 0) + evalPoly4 (List.ofFn (fun i : Fin n => (0, (Fin.succ i).1, 0, n - (Fin.succ i).1, c (Fin.succ i)))) SL2.one.a SL2.one.b SL2.one.c SL2.one.d = c ⟨0, Nat.zero_lt_succ n⟩
  rw [ht, Rat.add_zero]
  rw [ratPow_one, Rat.mul_one, Rat.mul_one, Rat.mul_one, Rat.mul_one]

private def bwEvOne (n : Nat) : BMinusProj (bwMod n) n where
  func :=
    { fn := fun c => c ⟨0, Nat.zero_lt_succ n⟩
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  wtH c := by
    change ((n : Rat) - 2 * 0) * c ⟨0, Nat.zero_lt_succ n⟩ = _
    rw [Rat.mul_zero, rat_sub_zero]
  annF _ := rfl

/-! ## Section 4: Univariate/Bivariate Polynomial Identity & Hartogs Lemma on `SL_2(Q)` -/

private def evalUni : List Rat → Rat → Rat
  | [], _ => 0
  | a :: rest, x => a + x * evalUni rest x

private def addUni : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addUni p q

private def scaleUni (r : Rat) (p : List Rat) : List Rat :=
  p.map (fun a => r * a)

private theorem evalUni_add (p q : List Rat) (x : Rat) :
    evalUni (addUni p q) x = evalUni p x + evalUni q x := by
  induction p generalizing q with
  | nil => simp [addUni, evalUni, Rat.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [addUni, evalUni, Rat.add_zero]
    | cons b q =>
      simp only [addUni, evalUni]
      rw [ih q, Rat.mul_add]
      ac_rfl

private theorem evalUni_scale (r : Rat) (p : List Rat) (x : Rat) :
    evalUni (scaleUni r p) x = r * evalUni p x := by
  induction p with
  | nil => simp [scaleUni, evalUni, Rat.mul_zero]
  | cons a p ih =>
    change r * a + x * evalUni (scaleUni r p) x = r * (a + x * evalUni p x)
    rw [ih, Rat.mul_add, ← Rat.mul_assoc, Rat.mul_comm x r, Rat.mul_assoc]

private theorem getD_scaleUni (r : Rat) (p : List Rat) (k : Nat) :
    (scaleUni r p).getD k 0 = r * p.getD k 0 := by
  unfold scaleUni
  induction p generalizing k with
  | nil => simp [List.getD, Rat.mul_zero]
  | cons a p ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [List.map_cons, List.getD, List.getElem?_cons_succ]; exact ih k

private theorem addUni_length (p q : List Rat) :
    (addUni p q).length = Nat.max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addUni]
  | cons a p ih =>
    cases q with
    | nil => simp [addUni]
    | cons b q =>
      simp only [addUni, List.length_cons, ih q]
      exact (Nat.succ_max_succ p.length q.length).symm

private theorem scaleUni_length (r : Rat) (p : List Rat) : (scaleUni r p).length = p.length := by
  unfold scaleUni; simp

private def divLin : List Rat → Rat → List Rat
  | [], _ => []
  | _ :: rest, r => addUni rest (scaleUni r (divLin rest r))

private theorem divLin_length_le (p : List Rat) (r : Rat) : (divLin p r).length ≤ p.length := by
  induction p with
  | nil => simp [divLin]
  | cons a rest ih =>
    unfold divLin
    rw [addUni_length, scaleUni_length]
    simp only [List.length_cons]
    exact Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_refl _, ih⟩) (Nat.le_succ _)

private theorem divLin_length_lt (a : Rat) (rest : List Rat) (r : Rat) :
    (divLin (a :: rest) r).length < (a :: rest).length := by
  unfold divLin
  rw [addUni_length, scaleUni_length]
  have h := divLin_length_le rest r
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (Nat.max_le.mpr ⟨Nat.le_refl _, h⟩)

private theorem evalUni_divLin (p : List Rat) (r x : Rat) :
    evalUni p x = (x - r) * evalUni (divLin p r) x + evalUni p r := by
  induction p with
  | nil => simp [evalUni, divLin, Rat.mul_zero, Rat.add_zero]
  | cons a rest ih =>
    unfold divLin
    rw [evalUni_add, evalUni_scale]
    change a + x * evalUni rest x =
      (x - r) * (evalUni rest x + r * evalUni (divLin rest r) x) + (a + r * evalUni rest r)
    rw [Rat.mul_add, ← Rat.mul_assoc (x - r) r, Rat.mul_comm (x - r) r, Rat.mul_assoc r (x - r)]
    have hsplit : r * ((x - r) * evalUni (divLin rest r) x) + r * evalUni rest r = r * evalUni rest x := by
      rw [← Rat.mul_add, ← ih]
    have hrearr : (x - r) * evalUni rest x + r * ((x - r) * evalUni (divLin rest r) x) + (a + r * evalUni rest r) =
        a + ((x - r) * evalUni rest x + (r * ((x - r) * evalUni (divLin rest r) x) + r * evalUni rest r)) := by
      ac_rfl
    rw [hrearr, hsplit, ← Rat.add_mul, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

private theorem evalUni_zero_of_all_coeff_zero (p : List Rat) (h : ∀ k, p.getD k 0 = 0) (x : Rat) :
    evalUni p x = 0 := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    unfold evalUni
    have ha : a = 0 := h 0
    rw [ha, ih (fun k => h (k + 1)), Rat.mul_zero, Rat.add_zero]

private theorem uni_zero_of_cofinite_aux (N : Nat) :
    ∀ (p : List Rat), p.length ≤ N → ∀ (K : Nat),
      (∀ m : Nat, K ≤ m → evalUni p (m : Rat) = 0) →
      ∀ k, p.getD k 0 = 0 := by
  induction N with
  | zero =>
    intro p hp _ _ k
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  | succ N ih =>
    intro p hp K hval
    cases p with
    | nil => intro _; rfl
    | cons a rest =>
      have hK : evalUni (a :: rest) (K : Rat) = 0 := hval K (Nat.le_refl K)
      have hq_val : ∀ m : Nat, K + 1 ≤ m → evalUni (divLin (a :: rest) (K : Rat)) (m : Rat) = 0 := by
        intro m hm
        have h1 := evalUni_divLin (a :: rest) (K : Rat) (m : Rat)
        rw [hval m (Nat.le_of_succ_le hm), hK, Rat.add_zero] at h1
        have hne : (m : Rat) - (K : Rat) ≠ 0 := rat_natCast_sub_ne_zero (by omega)
        cases rat_mul_eq_zero h1.symm with
        | inl h0 => exact absurd h0 hne
        | inr h0 => exact h0
      have hq_len : (divLin (a :: rest) (K : Rat)).length ≤ N := by
        have hlt := divLin_length_lt a rest (K : Rat)
        omega
      have hq_zero := ih (divLin (a :: rest) (K : Rat)) hq_len (K + 1) hq_val
      have hall : ∀ x : Rat, evalUni (a :: rest) x = 0 := by
        intro x
        rw [evalUni_divLin (a :: rest) (K : Rat) x, evalUni_zero_of_all_coeff_zero _ hq_zero,
          Rat.mul_zero, hK, Rat.add_zero]
      have ha : a = 0 := by
        have h0 := hall 0
        unfold evalUni at h0
        rw [Rat.zero_mul, Rat.add_zero] at h0
        exact h0
      have hrest_val : ∀ m : Nat, 1 ≤ m → evalUni rest (m : Rat) = 0 := by
        intro m hm
        have h1 := hall (m : Rat)
        unfold evalUni at h1
        rw [ha, Rat.zero_add] at h1
        cases rat_mul_eq_zero h1 with
        | inl h0 => exact absurd h0 (rat_natCast_ne_zero m (by omega))
        | inr h0 => exact h0
      have hrest_zero := ih rest (by simp at hp; omega) 1 hrest_val
      intro k
      cases k with
      | zero => exact ha
      | succ k' => exact hrest_zero k'

private theorem uni_zero_of_cofinite (p : List Rat) (K : Nat)
    (hval : ∀ m : Nat, K ≤ m → evalUni p (m : Rat) = 0) :
    ∀ k, p.getD k 0 = 0 :=
  uni_zero_of_cofinite_aux p.length p (Nat.le_refl _) K hval

private def monoUni (k : Nat) (c : Rat) : List Rat :=
  match k with
  | 0 => [c]
  | k + 1 => 0 :: monoUni k c

private theorem evalUni_monoUni (k : Nat) (c x : Rat) :
    evalUni (monoUni k c) x = c * ratPow x k := by
  induction k with
  | zero => simp [monoUni, evalUni, ratPow, Rat.mul_zero, Rat.add_zero, Rat.mul_one]
  | succ k ih =>
    unfold monoUni evalUni ratPow
    rw [ih, Rat.zero_add, ← Rat.mul_assoc, Rat.mul_comm x c, Rat.mul_assoc]

private theorem getD_monoUni (k j : Nat) (c : Rat) :
    (monoUni k c).getD j 0 = if j = k then c else 0 := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp [monoUni, List.getD]
    | succ j => simp [monoUni, List.getD]
  | succ k ih =>
    cases j with
    | zero => simp [monoUni, List.getD]
    | succ j =>
      simp only [monoUni, List.getD, List.getElem?_cons_succ] at ih ⊢
      have h := ih j
      by_cases hjk : j = k
      · subst hjk; simp [h]
      · simp [hjk] at h ⊢; exact h

/-! ### Bivariate Polynomials `BiPoly = List (List Rat)` -/

private abbrev BiPoly := List (List Rat)

private def evalBi (Q : BiPoly) (x y : Rat) : Rat :=
  evalUni (Q.map (fun row => evalUni row y)) x

private def biCoeff (Q : BiPoly) (i j : Nat) : Rat :=
  (Q.getD i []).getD j 0

private def addBi : BiPoly → BiPoly → BiPoly
  | [], Q2 => Q2
  | Q1, [] => Q1
  | r1 :: Q1, r2 :: Q2 => addUni r1 r2 :: addBi Q1 Q2

private def negBi (Q : BiPoly) : BiPoly :=
  Q.map (scaleUni (-1))

private def singleBi (i j : Nat) (c : Rat) : BiPoly :=
  match i with
  | 0 => [monoUni j c]
  | i + 1 => [] :: singleBi i j c

private def shiftXBi : Nat → BiPoly → BiPoly
  | 0, Q => Q
  | d + 1, Q => [] :: shiftXBi d Q

private def shiftYBi (d : Nat) (Q : BiPoly) : BiPoly :=
  Q.map (fun row => List.replicate d 0 ++ row)

private theorem evalBi_add (Q1 Q2 : BiPoly) (x y : Rat) :
    evalBi (addBi Q1 Q2) x y = evalBi Q1 x y + evalBi Q2 x y := by
  unfold evalBi
  induction Q1 generalizing Q2 with
  | nil => simp [addBi, evalUni, Rat.zero_add]
  | cons r1 Q1 ih =>
    cases Q2 with
    | nil => simp [addBi, evalUni, Rat.add_zero]
    | cons r2 Q2 =>
      simp only [addBi, List.map_cons, evalUni]
      rw [evalUni_add, ih Q2, Rat.mul_add]
      ac_rfl

private theorem evalBi_neg (Q : BiPoly) (x y : Rat) :
    evalBi (negBi Q) x y = -evalBi Q x y := by
  unfold evalBi negBi
  induction Q with
  | nil => simp [evalUni, Rat.neg_zero]
  | cons r Q ih =>
    simp only [List.map_cons, evalUni]
    rw [evalUni_scale, ih, Rat.neg_mul, Rat.one_mul, Rat.mul_neg, Rat.neg_add]

private theorem evalBi_single (i j : Nat) (c x y : Rat) :
    evalBi (singleBi i j c) x y = c * ratPow x i * ratPow y j := by
  unfold evalBi
  induction i with
  | zero =>
    simp only [singleBi, List.map_cons, List.map_nil, evalUni, evalUni_monoUni, ratPow]
    rw [Rat.mul_zero, Rat.add_zero, Rat.mul_one]
  | succ i ih =>
    simp only [singleBi, List.map_cons, evalUni, ratPow]
    rw [ih, Rat.zero_add, ← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc,
      Rat.mul_comm x c, Rat.mul_assoc c x]

private theorem evalBi_shiftX (d : Nat) (Q : BiPoly) (x y : Rat) :
    evalBi (shiftXBi d Q) x y = ratPow x d * evalBi Q x y := by
  unfold evalBi
  induction d with
  | zero => unfold shiftXBi ratPow; exact (Rat.one_mul _).symm
  | succ d ih =>
    simp only [shiftXBi, List.map_cons, evalUni, ratPow]
    rw [ih, Rat.zero_add, Rat.mul_assoc]

private theorem evalUni_replicate_zero (d : Nat) (row : List Rat) (y : Rat) :
    evalUni (List.replicate d 0 ++ row) y = ratPow y d * evalUni row y := by
  induction d with
  | zero => simp [ratPow, Rat.one_mul]
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, evalUni, ratPow]
    rw [ih, Rat.zero_add, Rat.mul_assoc]

private theorem evalBi_shiftY (d : Nat) (Q : BiPoly) (x y : Rat) :
    evalBi (shiftYBi d Q) x y = ratPow y d * evalBi Q x y := by
  unfold evalBi shiftYBi
  induction Q with
  | nil => simp [evalUni, Rat.mul_zero]
  | cons r Q ih =>
    simp only [List.map_cons, evalUni]
    rw [evalUni_replicate_zero, ih, Rat.mul_add, ← Rat.mul_assoc x, Rat.mul_comm x (ratPow y d),
      Rat.mul_assoc]

private theorem biCoeff_add (Q1 Q2 : BiPoly) (i j : Nat) :
    biCoeff (addBi Q1 Q2) i j = biCoeff Q1 i j + biCoeff Q2 i j := by
  unfold biCoeff
  have hgetD_add : ∀ (r1 r2 : List Rat) (k : Nat),
      (addUni r1 r2).getD k 0 = r1.getD k 0 + r2.getD k 0 := by
    intro r1
    induction r1 with
    | nil => intro r2 k; simp [addUni, List.getD, Rat.zero_add]
    | cons a r1 ih =>
      intro r2 k
      cases r2 with
      | nil => simp [addUni, List.getD, Rat.add_zero]
      | cons b r2 =>
        cases k with
        | zero => rfl
        | succ k =>
          simp only [addUni, List.getD, List.getElem?_cons_succ]
          exact ih r2 k
  induction Q1 generalizing Q2 i with
  | nil => simp [addBi, List.getD, Rat.zero_add]
  | cons r1 Q1 ih =>
    cases Q2 with
    | nil => simp [addBi, List.getD, Rat.add_zero]
    | cons r2 Q2 =>
      cases i with
      | zero => exact hgetD_add r1 r2 j
      | succ i =>
        simp only [addBi, List.getD, List.getElem?_cons_succ]
        exact ih Q2 i

private theorem biCoeff_neg (Q : BiPoly) (i j : Nat) :
    biCoeff (negBi Q) i j = -biCoeff Q i j := by
  unfold biCoeff negBi
  have hgetD_sc : ∀ (r : List Rat) (k : Nat), (scaleUni (-1) r).getD k 0 = -(r.getD k 0) := by
    intro r
    induction r with
    | nil => intro k; simp [scaleUni, List.getD, Rat.neg_zero]
    | cons a r ih =>
      intro k
      cases k with
      | zero => simp [scaleUni, List.getD, Rat.neg_mul, Rat.one_mul]
      | succ k =>
        simp only [scaleUni, List.map_cons, List.getD, List.getElem?_cons_succ]
        exact ih k
  induction Q generalizing i with
  | nil => simp [List.getD, Rat.neg_zero]
  | cons r Q ih =>
    cases i with
    | zero => exact hgetD_sc r j
    | succ i =>
      simp only [List.map_cons, List.getD, List.getElem?_cons_succ]
      exact ih i

private theorem biCoeff_shiftX (d : Nat) (Q : BiPoly) (i j : Nat) :
    biCoeff (shiftXBi d Q) i j = if i < d then 0 else biCoeff Q (i - d) j := by
  unfold biCoeff
  induction d generalizing i with
  | zero => simp [shiftXBi]
  | succ d ih =>
    cases i with
    | zero => simp [shiftXBi, List.getD]
    | succ i =>
      simp only [shiftXBi, List.getD, List.getElem?_cons_succ]
      have h := ih i
      by_cases hlt : i < d
      · have hlt2 : i + 1 < d + 1 := Nat.succ_lt_succ hlt
        simp [hlt, hlt2] at h ⊢; exact h
      · have hlt2 : ¬ (i + 1 < d + 1) := by omega
        rw [if_neg hlt] at h
        rw [if_neg hlt2, Nat.succ_sub_succ]
        exact h

private theorem biCoeff_shiftY (d : Nat) (Q : BiPoly) (i j : Nat) :
    biCoeff (shiftYBi d Q) i j = if j < d then 0 else biCoeff Q i (j - d) := by
  unfold biCoeff shiftYBi
  have hrep : ∀ (r : List Rat), (List.replicate d 0 ++ r).getD j 0 = if j < d then 0 else r.getD (j - d) 0 := by
    intro r
    induction d generalizing j with
    | zero => simp
    | succ d ihd =>
      cases j with
      | zero => simp [List.replicate_succ, List.getD]
      | succ j =>
        simp only [List.replicate_succ, List.cons_append, List.getD, List.getElem?_cons_succ]
        have h := ihd j
        by_cases hlt : j < d
        · have hlt2 : j + 1 < d + 1 := Nat.succ_lt_succ hlt
          simp [hlt, hlt2] at h ⊢; exact h
        · have hlt2 : ¬ (j + 1 < d + 1) := by omega
          rw [if_neg hlt] at h
          rw [if_neg hlt2, Nat.succ_sub_succ]
          exact h
  induction Q generalizing i with
  | nil => simp [List.getD]
  | cons r Q ih =>
    cases i with
    | zero => exact hrep r
    | succ i =>
      simp only [List.map_cons, List.getD, List.getElem?_cons_succ]
      exact ih i

private theorem bi_zero_of_cofinite (Q : BiPoly)
    (hval : ∀ m1 m2 : Nat, 1 ≤ m1 → 1 ≤ m2 → evalBi Q (m1 : Rat) (m2 : Rat) = 0) :
    ∀ i j, biCoeff Q i j = 0 := by
  intro i j
  have hrow : ∀ m2 : Nat, 1 ≤ m2 → evalUni (Q.getD i []) (m2 : Rat) = 0 := by
    intro m2 hm2
    have hu := uni_zero_of_cofinite (Q.map (fun row => evalUni row (m2 : Rat))) 1
      (fun m1 hm1 => hval m1 m2 hm1 hm2) i
    have hmap : (Q.map (fun row => evalUni row (m2 : Rat))).getD i 0 = evalUni (Q.getD i []) (m2 : Rat) := by
      clear hval hu
      induction Q generalizing i with
      | nil => simp [List.getD, evalUni]
      | cons r Q ih =>
        cases i with
        | zero => rfl
        | succ i =>
          simp only [List.map_cons, List.getD, List.getElem?_cons_succ]
          exact ih i
    rw [← hmap]; exact hu
  exact uni_zero_of_cofinite (Q.getD i []) 1 hrow j

private theorem evalBi_drop (d : Nat) (Q : BiPoly)
    (hlow : ∀ i j, i < d → biCoeff Q i j = 0) (x y : Rat) :
    evalBi Q x y = ratPow x d * evalBi (Q.drop d) x y := by
  induction d generalizing Q with
  | zero => simp [ratPow, Rat.one_mul]
  | succ d ih =>
    cases Q with
    | nil => simp [evalBi, evalUni, Rat.mul_zero]
    | cons r Q =>
      have hr0 : evalUni r y = 0 :=
        evalUni_zero_of_all_coeff_zero r (fun j => hlow 0 j (Nat.zero_lt_succ d)) y
      have hQlow : ∀ i j, i < d → biCoeff Q i j = 0 :=
        fun i j hi => hlow (i + 1) j (Nat.succ_lt_succ hi)
      have h1 : evalBi (r :: Q) x y = x * evalBi Q x y := by
        unfold evalBi
        simp only [List.map_cons, evalUni, hr0, Rat.zero_add]
      rw [h1, ih Q hQlow, List.drop_succ_cons, ← Rat.mul_assoc]; rfl

private theorem evalBi_eq_of_coeff_eq {Q1 Q2 : BiPoly}
    (h : ∀ i j, biCoeff Q1 i j = biCoeff Q2 i j) (x y : Rat) :
    evalBi Q1 x y = evalBi Q2 x y := by
  have hdiff : evalBi (addBi Q1 (negBi Q2)) x y = 0 := by
    have hzero : ∀ i j, biCoeff (addBi Q1 (negBi Q2)) i j = 0 := by
      intro i j
      rw [biCoeff_add, biCoeff_neg, h i j, rat_add_right_neg]
    unfold evalBi
    apply evalUni_zero_of_all_coeff_zero
    intro i
    have hmap : ((addBi Q1 (negBi Q2)).map (fun row => evalUni row y)).getD i 0 =
        evalUni ((addBi Q1 (negBi Q2)).getD i []) y := by
      generalize addBi Q1 (negBi Q2) = R
      induction R generalizing i with
      | nil => simp [List.getD, evalUni]
      | cons r R ih =>
        cases i with
        | zero => rfl
        | succ i =>
          simp only [List.map_cons, List.getD, List.getElem?_cons_succ]
          exact ih i
    rw [hmap]
    exact evalUni_zero_of_all_coeff_zero _ (fun j => hzero i j) y
  rw [evalBi_add, evalBi_neg] at hdiff
  exact rat_eq_of_sub_eq_zero (by rw [Rat.sub_eq_add_neg]; exact hdiff)

/-! ### Converting `Poly4` Restrictions to `BiPoly` & Hartogs Extension Lemma -/

private def maxDeg4 : Poly4 → Nat
  | [] => 0
  | m :: rest =>
    Nat.max (Nat.max m.1 (Nat.max m.2.1 (Nat.max m.2.2.1 m.2.2.2.1))) (maxDeg4 rest)

private def poly4ToBiA (D : Nat) : Poly4 → BiPoly
  | [] => []
  | m :: rest =>
    let tail := poly4ToBiA D rest
    if m.2.1 = 0 then
      addBi (singleBi (m.1 + (D - m.2.2.2.1)) m.2.2.1 m.2.2.2.2) tail
    else tail

private def poly4ToBiC (D : Nat) : Poly4 → BiPoly
  | [] => []
  | m :: rest =>
    let tail := poly4ToBiC D rest
    if m.2.2.2.1 = 0 then
      addBi (singleBi m.1 (m.2.2.1 + (D - m.2.1)) (m.2.2.2.2 * ratPow (-1) m.2.1)) tail
    else tail

private theorem evalBi_poly4ToBiA (D : Nat) (P : Poly4) (hD : maxDeg4 P ≤ D)
    (a : Rat) (ha : a ≠ 0) (c : Rat) :
    evalBi (poly4ToBiA D P) a c = ratPow a D * evalPoly4 P a 0 c a⁻¹ := by
  induction P with
  | nil => simp [poly4ToBiA, evalBi, evalUni, evalPoly4_nil, Rat.mul_zero]
  | cons m rest ih =>
    have hD' : Nat.max (Nat.max m.1 (Nat.max m.2.1 (Nat.max m.2.2.1 m.2.2.2.1))) (maxDeg4 rest) ≤ D := hD
    have hm_le : m.2.2.2.1 ≤ D :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hD')))
    have hrest_le : maxDeg4 rest ≤ D :=
      Nat.le_trans (Nat.le_max_right _ _) hD'
    unfold poly4ToBiA
    rw [evalPoly4_cons, Rat.mul_add, ← ih hrest_le]
    cases hj : m.2.1 with
    | zero =>
      simp only [↓reduceIte]
      rw [evalBi_add, evalBi_single]
      apply congrArg (· + _)
      rw [ratPow_add, ratPow_inv a ha m.2.2.2.1]
      have hpow : ratPow a D * (ratPow a m.2.2.2.1)⁻¹ = ratPow a (D - m.2.2.2.1) := by
        have hsplit : ratPow a D = ratPow a (D - m.2.2.2.1) * ratPow a m.2.2.2.1 := by
          rw [← ratPow_add, Nat.sub_add_cancel hm_le]
        rw [hsplit, Rat.mul_assoc, Rat.mul_inv_cancel _ (ratPow_ne_zero ha m.2.2.2.1), Rat.mul_one]
      have hrearr : ratPow a D * (m.2.2.2.2 * ratPow a m.1 * 1 * ratPow c m.2.2.1 * (ratPow a m.2.2.2.1)⁻¹) =
          m.2.2.2.2 * (ratPow a m.1 * (ratPow a D * (ratPow a m.2.2.2.1)⁻¹)) * ratPow c m.2.2.1 := by
        rw [Rat.mul_one]; ac_rfl
      change m.2.2.2.2 * (ratPow a m.1 * ratPow a (D - m.2.2.2.1)) * ratPow c m.2.2.1 =
        ratPow a D * (m.2.2.2.2 * ratPow a m.1 * 1 * ratPow c m.2.2.1 * (ratPow a m.2.2.2.1)⁻¹)
      rw [hrearr, hpow]
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [ratPow_zero_succ, Rat.mul_zero, Rat.zero_mul, Rat.zero_mul, Rat.mul_zero, Rat.zero_add]

private theorem evalBi_poly4ToBiC (D : Nat) (P : Poly4) (hD : maxDeg4 P ≤ D)
    (a c : Rat) (hc : c ≠ 0) :
    evalBi (poly4ToBiC D P) a c = ratPow c D * evalPoly4 P a (-c⁻¹) c 0 := by
  induction P with
  | nil => simp [poly4ToBiC, evalBi, evalUni, evalPoly4_nil, Rat.mul_zero]
  | cons m rest ih =>
    have hD' : Nat.max (Nat.max m.1 (Nat.max m.2.1 (Nat.max m.2.2.1 m.2.2.2.1))) (maxDeg4 rest) ≤ D := hD
    have hm_le : m.2.1 ≤ D :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hD'))
    have hrest_le : maxDeg4 rest ≤ D :=
      Nat.le_trans (Nat.le_max_right _ _) hD'
    unfold poly4ToBiC
    rw [evalPoly4_cons, Rat.mul_add, ← ih hrest_le]
    cases hl : m.2.2.2.1 with
    | zero =>
      simp only [↓reduceIte]
      rw [evalBi_add, evalBi_single]
      apply congrArg (· + _)
      have hneg : -c⁻¹ = (-1 : Rat) * c⁻¹ := by rw [Rat.neg_mul, Rat.one_mul]
      rw [hneg, ratPow_mul, ratPow_inv c hc m.2.1, ratPow_add]
      have hpow : ratPow c D * (ratPow c m.2.1)⁻¹ = ratPow c (D - m.2.1) := by
        have hsplit : ratPow c D = ratPow c (D - m.2.1) * ratPow c m.2.1 := by
          rw [← ratPow_add, Nat.sub_add_cancel hm_le]
        rw [hsplit, Rat.mul_assoc, Rat.mul_inv_cancel _ (ratPow_ne_zero hc m.2.1), Rat.mul_one]
      have hrearr : ratPow c D * (m.2.2.2.2 * ratPow a m.1 * (ratPow (-1) m.2.1 * (ratPow c m.2.1)⁻¹) * ratPow c m.2.2.1 * 1) =
          m.2.2.2.2 * ratPow (-1) m.2.1 * ratPow a m.1 * (ratPow c m.2.2.1 * (ratPow c D * (ratPow c m.2.1)⁻¹)) := by
        rw [Rat.mul_one]; ac_rfl
      change m.2.2.2.2 * ratPow (-1) m.2.1 * ratPow a m.1 * (ratPow c m.2.2.1 * ratPow c (D - m.2.1)) =
        ratPow c D * (m.2.2.2.2 * ratPow a m.1 * (ratPow (-1) m.2.1 * (ratPow c m.2.1)⁻¹) * ratPow c m.2.2.1 * 1)
      rw [hrearr, hpow]
    | succ l' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [ratPow_zero_succ, Rat.mul_zero, Rat.mul_zero, Rat.zero_add]

private theorem hartogs_poly4 (P : Poly4)
    (hagree : ∀ (a c : Rat), a ≠ 0 → c ≠ 0 → evalPoly4 P a 0 c a⁻¹ = evalPoly4 P a (-c⁻¹) c 0) :
    ∃ H : BiPoly,
      (∀ (a c : Rat), a ≠ 0 → evalPoly4 P a 0 c a⁻¹ = evalBi H a c) ∧
      (∀ (a c : Rat), c ≠ 0 → evalPoly4 P a (-c⁻¹) c 0 = evalBi H a c) := by
  let D := maxDeg4 P
  let Q1 := poly4ToBiA D P
  let Q2 := poly4ToBiC D P
  have hdiff_val : ∀ m1 m2 : Nat, 1 ≤ m1 → 1 ≤ m2 →
      evalBi (addBi (shiftYBi D Q1) (negBi (shiftXBi D Q2))) (m1 : Rat) (m2 : Rat) = 0 := by
    intro m1 m2 hm1 hm2
    have hne1 : (m1 : Rat) ≠ 0 := rat_natCast_ne_zero m1 (by omega)
    have hne2 : (m2 : Rat) ≠ 0 := rat_natCast_ne_zero m2 (by omega)
    rw [evalBi_add, evalBi_neg, evalBi_shiftY, evalBi_shiftX,
      evalBi_poly4ToBiA D P (Nat.le_refl D) _ hne1 _,
      evalBi_poly4ToBiC D P (Nat.le_refl D) _ _ hne2,
      hagree _ _ hne1 hne2]
    have hcomm : ratPow (m2 : Rat) D * (ratPow (m1 : Rat) D * evalPoly4 P (m1 : Rat) (-(m2 : Rat)⁻¹) (m2 : Rat) 0) =
        ratPow (m1 : Rat) D * (ratPow (m2 : Rat) D * evalPoly4 P (m1 : Rat) (-(m2 : Rat)⁻¹) (m2 : Rat) 0) := by
      ac_rfl
    rw [hcomm, rat_add_right_neg]
  have hdiff_zero := bi_zero_of_cofinite _ hdiff_val
  have hlow : ∀ i j, i < D → biCoeff Q1 i j = 0 := by
    intro i j hi
    have h0 := hdiff_zero i (j + D)
    rw [biCoeff_add, biCoeff_neg, biCoeff_shiftY, biCoeff_shiftX, if_pos hi,
      if_neg (by omega : ¬ j + D < D), Nat.add_sub_cancel, Rat.neg_zero, Rat.add_zero] at h0
    exact h0
  let H := Q1.drop D
  have hA : ∀ (a c : Rat), a ≠ 0 → evalPoly4 P a 0 c a⁻¹ = evalBi H a c := by
    intro a c ha
    have h1 := evalBi_poly4ToBiA D P (Nat.le_refl D) a ha c
    rw [evalBi_drop D Q1 hlow a c] at h1
    exact rat_mul_left_cancel (ratPow_ne_zero ha D) h1.symm
  have hC : ∀ (a c : Rat), c ≠ 0 → evalPoly4 P a (-c⁻¹) c 0 = evalBi H a c := by
    intro a c hc
    have hQ2_low : ∀ i j, j < D → biCoeff Q2 i j = 0 := by
      intro i j hj
      have h0 := hdiff_zero (i + D) j
      rw [biCoeff_add, biCoeff_neg, biCoeff_shiftY, biCoeff_shiftX, if_pos hj,
        if_neg (by omega : ¬ i + D < D), Nat.add_sub_cancel, Rat.zero_add] at h0
      have h1 := congrArg (- ·) h0
      rw [Rat.neg_neg, Rat.neg_zero] at h1
      exact h1
    have hQ2_eq : ∀ i j, biCoeff Q2 i j = biCoeff (shiftYBi D H) i j := by
      intro i j
      rw [biCoeff_shiftY]
      by_cases hj : j < D
      · rw [if_pos hj]; exact hQ2_low i j hj
      · rw [if_neg hj]
        have h0 := hdiff_zero (i + D) j
        rw [biCoeff_add, biCoeff_neg, biCoeff_shiftY, biCoeff_shiftX, if_neg hj,
          if_neg (by omega : ¬ i + D < D), Nat.add_sub_cancel] at h0
        have h1 := rat_eq_of_sub_eq_zero (by rw [Rat.sub_eq_add_neg]; exact h0)
        have hdrop : biCoeff Q1 (i + D) (j - D) = biCoeff H i (j - D) := by
          unfold biCoeff H
          have hget : ∀ (d : Nat) (R : BiPoly), (R.drop d).getD i [] = R.getD (d + i) [] := by
            intro d
            induction d with
            | zero => intro R; simp
            | succ d ihd =>
              intro R
              cases R with
              | nil => simp [List.getD]
              | cons r R =>
                rw [List.drop_succ_cons, Nat.succ_add]
                exact ihd R
          rw [Nat.add_comm i D, hget D Q1]
        rw [← h1, hdrop]
    have h2 := evalBi_poly4ToBiC D P (Nat.le_refl D) a c hc
    rw [evalBi_eq_of_coeff_eq hQ2_eq a c, evalBi_shiftY] at h2
    exact rat_mul_left_cancel (ratPow_ne_zero hc D) h2.symm
  exact ⟨H, hA, hC⟩

/-! ### Part 4: Sharp Wrong-Borel Obstruction for `B^+` (`n >= 1`) -/

private def biScalePoly (Q : BiPoly) (a c : Rat) : List Rat :=
  let rec go (i : Nat) : BiPoly → List Rat
    | [] => []
    | row :: rest =>
      let rec goRow (j : Nat) : List Rat → List Rat
        | [] => []
        | coeff :: rrest =>
          addUni (monoUni (i + j) (coeff * ratPow a i * ratPow c j)) (goRow (j + 1) rrest)
      addUni (goRow 0 row) (go (i + 1) rest)
  go 0 Q

private theorem evalUni_biScalePoly_go (i : Nat) (Q : BiPoly) (a c t : Rat) :
    evalUni (biScalePoly.go a c i Q) t =
    ratPow a i * ratPow t i * evalBi Q (a * t) (c * t) := by
  induction Q generalizing i with
  | nil => simp [biScalePoly.go, evalBi, evalUni, Rat.mul_zero]
  | cons row rest ih =>
    unfold biScalePoly.go
    rw [evalUni_add, ih (i + 1)]
    have hrow : ∀ (j : Nat) (r : List Rat),
        evalUni (biScalePoly.go.goRow a c i j r) t =
        ratPow a i * ratPow c j * ratPow t (i + j) * evalUni r (c * t) := by
      intro j r
      induction r generalizing j with
      | nil => simp [biScalePoly.go.goRow, evalUni, Rat.mul_zero]
      | cons coeff rrest ihr =>
        unfold biScalePoly.go.goRow
        rw [evalUni_add, evalUni_monoUni, ihr (j + 1)]
        change coeff * ratPow a i * ratPow c j * ratPow t (i + j) +
          ratPow a i * ratPow c (j + 1) * ratPow t (i + (j + 1)) * evalUni rrest (c * t) =
          ratPow a i * ratPow c j * ratPow t (i + j) * (coeff + c * t * evalUni rrest (c * t))
        rw [Rat.mul_add]
        have h1 : coeff * ratPow a i * ratPow c j * ratPow t (i + j) =
            ratPow a i * ratPow c j * ratPow t (i + j) * coeff := by ac_rfl
        have h2 : ratPow a i * ratPow c (j + 1) * ratPow t (i + (j + 1)) * evalUni rrest (c * t) =
            ratPow a i * ratPow c j * ratPow t (i + j) * (c * t * evalUni rrest (c * t)) := by
          have hc : ratPow c (j + 1) = c * ratPow c j := rfl
          have ht : ratPow t (i + (j + 1)) = t * ratPow t (i + j) := by
            rw [← Nat.add_assoc]; rfl
          rw [hc, ht]; ac_rfl
        rw [h1, h2]
    rw [hrow 0 row, Nat.add_zero]
    change ratPow a i * 1 * ratPow t i * evalUni row (c * t) +
      ratPow a (i + 1) * ratPow t (i + 1) * evalBi rest (a * t) (c * t) =
      ratPow a i * ratPow t i * (evalUni row (c * t) + a * t * evalBi rest (a * t) (c * t))
    rw [Rat.mul_add]
    have hleft : ratPow a i * 1 * ratPow t i * evalUni row (c * t) =
        ratPow a i * ratPow t i * evalUni row (c * t) := by rw [Rat.mul_one]
    have hright : ratPow a (i + 1) * ratPow t (i + 1) * evalBi rest (a * t) (c * t) =
        ratPow a i * ratPow t i * (a * t * evalBi rest (a * t) (c * t)) := by
      have ha : ratPow a (i + 1) = a * ratPow a i := rfl
      have ht : ratPow t (i + 1) = t * ratPow t i := rfl
      rw [ha, ht]; ac_rfl
    rw [hleft, hright]

private theorem evalUni_biScalePoly (Q : BiPoly) (a c t : Rat) :
    evalUni (biScalePoly Q a c) t = evalBi Q (a * t) (c * t) := by
  unfold biScalePoly
  rw [evalUni_biScalePoly_go]
  change 1 * 1 * evalBi Q (a * t) (c * t) = _
  rw [Rat.mul_one, Rat.one_mul]

private theorem part4_wrong_borel_vanishing (n : Nat) (hn : 1 ≤ n)
    (F : SL2 → Rat) (hF : IsBorelWeilSectionPlus n F) (g : SL2) : F g = 0 := by
  rcases hF with ⟨⟨P, hP⟩, heq⟩
  have hagree : ∀ (a c : Rat), a ≠ 0 → c ≠ 0 → evalPoly4 P a 0 c a⁻¹ = evalPoly4 P a (-c⁻¹) c 0 := by
    intro a c ha hc
    let g1 : SL2 := ⟨a, 0, c, a⁻¹, by rw [Rat.mul_inv_cancel a ha, Rat.zero_mul, rat_sub_zero]⟩
    have h1 := heq g1 1 (by decide) (-a⁻¹ * c⁻¹)
    rw [ratPow_one] at h1
    have h1inv : (1 : Rat)⁻¹ * F g1 = F g1 := by
      have : (1 : Rat)⁻¹ = 1 := rat_inv_one
      rw [this, Rat.one_mul]
    rw [h1inv, hP, hP] at h1
    have hmul_a : (SL2.mul g1 (bPlus 1 (by decide) (-a⁻¹ * c⁻¹))).a = a := by
      change a * 1 + 0 * 0 = a; rw [Rat.mul_one, Rat.mul_zero, Rat.add_zero]
    have hmul_b : (SL2.mul g1 (bPlus 1 (by decide) (-a⁻¹ * c⁻¹))).b = -c⁻¹ := by
      change a * (-a⁻¹ * c⁻¹) + 0 * (1 : Rat)⁻¹ = -c⁻¹
      rw [Rat.zero_mul, Rat.add_zero, Rat.neg_mul, Rat.mul_neg, ← Rat.mul_assoc,
        Rat.mul_inv_cancel a ha, Rat.one_mul]
    have hmul_c : (SL2.mul g1 (bPlus 1 (by decide) (-a⁻¹ * c⁻¹))).c = c := by
      change c * 1 + a⁻¹ * 0 = c; rw [Rat.mul_one, Rat.mul_zero, Rat.add_zero]
    have hmul_d : (SL2.mul g1 (bPlus 1 (by decide) (-a⁻¹ * c⁻¹))).d = 0 := by
      change c * (-a⁻¹ * c⁻¹) + a⁻¹ * (1 : Rat)⁻¹ = 0
      have h1i : (1 : Rat)⁻¹ = 1 := rat_inv_one
      rw [h1i, Rat.mul_one, Rat.neg_mul, Rat.mul_neg, ← Rat.mul_assoc, Rat.mul_comm c a⁻¹,
        Rat.mul_assoc, Rat.mul_inv_cancel c hc, Rat.mul_one, Rat.neg_add_cancel]
    rw [hmul_a, hmul_b, hmul_c, hmul_d] at h1
    exact h1.symm
  rcases hartogs_poly4 P hagree with ⟨H, hA, hC⟩
  have hH_zero : ∀ a c : Rat, evalBi H a c = 0 := by
    intro a c
    have hscale : ∀ (a0 c0 : Rat), a0 ≠ 0 → evalBi H a0 c0 = 0 := by
      intro a0 c0 ha0
      let q := addUni (List.replicate n 0 ++ biScalePoly H a0 c0) [-(evalBi H a0 c0)]
      have hq_val : ∀ m : Nat, 1 ≤ m → evalUni q (m : Rat) = 0 := by
        intro m hm
        have hmne : (m : Rat) ≠ 0 := rat_natCast_ne_zero m (by omega)
        unfold q
        rw [evalUni_add, evalUni_replicate_zero, evalUni_biScalePoly]
        change ratPow (m : Rat) n * evalBi H (a0 * (m : Rat)) (c0 * (m : Rat)) +
          (-(evalBi H a0 c0) + (m : Rat) * 0) = 0
        rw [Rat.mul_zero, Rat.add_zero]
        let g0 : SL2 := ⟨a0, 0, c0, a0⁻¹, by rw [Rat.mul_inv_cancel a0 ha0, Rat.zero_mul, rat_sub_zero]⟩
        have heq0 := heq g0 (m : Rat) hmne 0
        rw [hP, hP] at heq0
        have ha' : (SL2.mul g0 (bPlus (m : Rat) hmne 0)).a = a0 * (m : Rat) := by
          change a0 * (m : Rat) + 0 * 0 = _; rw [Rat.mul_zero, Rat.add_zero]
        have hb' : (SL2.mul g0 (bPlus (m : Rat) hmne 0)).b = 0 := by
          change a0 * 0 + 0 * (m : Rat)⁻¹ = 0; rw [Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
        have hc' : (SL2.mul g0 (bPlus (m : Rat) hmne 0)).c = c0 * (m : Rat) := by
          change c0 * (m : Rat) + a0⁻¹ * 0 = _; rw [Rat.mul_zero, Rat.add_zero]
        have hd' : (SL2.mul g0 (bPlus (m : Rat) hmne 0)).d = (a0 * (m : Rat))⁻¹ := by
          change c0 * 0 + a0⁻¹ * (m : Rat)⁻¹ = (a0 * (m : Rat))⁻¹
          rw [Rat.mul_zero, Rat.zero_add]
          have hinv : (a0 * (m : Rat)) * (a0⁻¹ * (m : Rat)⁻¹) = 1 := by
            have hr : (a0 * (m : Rat)) * (a0⁻¹ * (m : Rat)⁻¹) = (a0 * a0⁻¹) * ((m : Rat) * (m : Rat)⁻¹) := by ac_rfl
            rw [hr, Rat.mul_inv_cancel a0 ha0, Rat.mul_inv_cancel _ hmne, Rat.mul_one]
          exact rat_mul_left_cancel (rat_mul_ne_zero ha0 hmne) (hinv.trans (Rat.mul_inv_cancel _ (rat_mul_ne_zero ha0 hmne)).symm)
        rw [ha', hb', hc', hd', hA _ _ (rat_mul_ne_zero ha0 hmne), hA _ _ ha0] at heq0
        rw [heq0, ← Rat.mul_assoc, Rat.mul_inv_cancel _ (ratPow_ne_zero hmne n), Rat.one_mul,
          rat_add_right_neg]
      have hq0 := uni_zero_of_cofinite q 1 hq_val 0
      unfold q at hq0
      cases hn1 : n with
      | zero => omega
      | succ n' =>
        rw [hn1, List.replicate_succ, List.cons_append] at hq0
        change (0 : Rat) + -(evalBi H a0 c0) = 0 at hq0
        rw [Rat.zero_add] at hq0
        have hneg := congrArg (- ·) hq0
        rw [Rat.neg_neg, Rat.neg_zero] at hneg
        exact hneg
    by_cases ha : a = 0
    · subst ha
      have hu : ∀ m : Nat, 1 ≤ m → evalUni (H.map (fun row => evalUni row c)) (m : Rat) = 0 :=
        fun m hm => hscale (m : Rat) c (rat_natCast_ne_zero m (by omega))
      have h0 := evalUni_zero_of_all_coeff_zero _ (uni_zero_of_cofinite _ 1 hu) 0
      exact h0
    · exact hscale a c ha
  by_cases ha : g.a = 0
  · have hbc : -g.b * g.c = 1 := by
      have hd := g.det_eq
      rw [ha, Rat.zero_mul, rat_zero_sub, ← Rat.neg_mul] at hd
      exact hd
    have hc : g.c ≠ 0 := by
      intro hc0; rw [hc0, Rat.mul_zero] at hbc; exact absurd hbc (by decide)
    have hb : g.b = -g.c⁻¹ := by
      have h1 : g.b * g.c = -1 := by
        have := congrArg (- ·) hbc
        rw [Rat.neg_mul, Rat.neg_neg] at this; exact this
      have h2 := congrArg (· * g.c⁻¹) h1
      rw [Rat.mul_assoc, Rat.mul_inv_cancel g.c hc, Rat.mul_one, Rat.neg_mul, Rat.one_mul] at h2
      exact h2
    have heq1 := heq g 1 (by decide) (-g.d * g.c⁻¹)
    rw [ratPow_one] at heq1
    have h1i : (1 : Rat)⁻¹ = 1 := rat_inv_one
    rw [h1i, Rat.one_mul, hP] at heq1
    have hma : (SL2.mul g (bPlus 1 (by decide) (-g.d * g.c⁻¹))).a = 0 := by
      change g.a * 1 + g.b * 0 = 0; rw [ha, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    have hmb : (SL2.mul g (bPlus 1 (by decide) (-g.d * g.c⁻¹))).b = -g.c⁻¹ := by
      change g.a * (-g.d * g.c⁻¹) + g.b * (1 : Rat)⁻¹ = -g.c⁻¹
      rw [ha, Rat.zero_mul, Rat.zero_add, h1i, Rat.mul_one, hb]
    have hmc : (SL2.mul g (bPlus 1 (by decide) (-g.d * g.c⁻¹))).c = g.c := by
      change g.c * 1 + g.d * 0 = g.c; rw [Rat.mul_one, Rat.mul_zero, Rat.add_zero]
    have hmd : (SL2.mul g (bPlus 1 (by decide) (-g.d * g.c⁻¹))).d = 0 := by
      change g.c * (-g.d * g.c⁻¹) + g.d * (1 : Rat)⁻¹ = 0
      rw [h1i, Rat.mul_one, Rat.neg_mul, Rat.mul_neg, ← Rat.mul_assoc, Rat.mul_comm g.c g.d,
        Rat.mul_assoc, Rat.mul_inv_cancel g.c hc, Rat.mul_one, Rat.neg_add_cancel]
    rw [hma, hmb, hmc, hmd, hC 0 g.c hc, hH_zero 0 g.c] at heq1
    exact heq1.symm
  · have heq1 := heq g 1 (by decide) (-g.b * g.a⁻¹)
    rw [ratPow_one] at heq1
    have h1i : (1 : Rat)⁻¹ = 1 := rat_inv_one
    rw [h1i, Rat.one_mul, hP] at heq1
    have hma : (SL2.mul g (bPlus 1 (by decide) (-g.b * g.a⁻¹))).a = g.a := by
      change g.a * 1 + g.b * 0 = g.a; rw [Rat.mul_one, Rat.mul_zero, Rat.add_zero]
    have hmb : (SL2.mul g (bPlus 1 (by decide) (-g.b * g.a⁻¹))).b = 0 := by
      change g.a * (-g.b * g.a⁻¹) + g.b * (1 : Rat)⁻¹ = 0
      rw [h1i, Rat.mul_one, Rat.neg_mul, Rat.mul_neg, ← Rat.mul_assoc, Rat.mul_comm g.a g.b,
        Rat.mul_assoc, Rat.mul_inv_cancel g.a ha, Rat.mul_one, Rat.neg_add_cancel]
    have hmc : (SL2.mul g (bPlus 1 (by decide) (-g.b * g.a⁻¹))).c = g.c := by
      change g.c * 1 + g.d * 0 = g.c; rw [Rat.mul_one, Rat.mul_zero, Rat.add_zero]
    have hmd : (SL2.mul g (bPlus 1 (by decide) (-g.b * g.a⁻¹))).d = g.a⁻¹ := by
      have hdet := (SL2.mul g (bPlus 1 (by decide) (-g.b * g.a⁻¹))).det_eq
      rw [hma, hmb, Rat.zero_mul, rat_sub_zero] at hdet
      exact rat_mul_left_cancel ha (hdet.trans (Rat.mul_inv_cancel g.a ha).symm)
    rw [hma, hmb, hmc, hmd, hA g.a g.c ha, hH_zero g.a g.c] at heq1
    exact heq1.symm

/-! ### Part 2: Full Characterization of Borel-Weil Sections on `SL_2 / B^-` -/

private def swapPoly4 (P : Poly4) : Poly4 :=
  P.map (fun m => (m.2.2.2.1, m.2.2.1, m.2.1, m.1, m.2.2.2.2))

private theorem evalPoly4_swap (P : Poly4) (a b c d : Rat) :
    evalPoly4 (swapPoly4 P) d c b a = evalPoly4 P a b c d := by
  induction P with
  | nil => rfl
  | cons m rest ih =>
    change m.2.2.2.2 * ratPow d m.2.2.2.1 * ratPow c m.2.2.1 * ratPow b m.2.1 * ratPow a m.1 +
      evalPoly4 (swapPoly4 rest) d c b a = _
    rw [ih]
    have hm : m.2.2.2.2 * ratPow d m.2.2.2.1 * ratPow c m.2.2.1 * ratPow b m.2.1 * ratPow a m.1 =
        m.2.2.2.2 * ratPow a m.1 * ratPow b m.2.1 * ratPow c m.2.2.1 * ratPow d m.2.2.2.1 := by ac_rfl
    rw [hm]; rfl

private def homogBiFrom (n : Nat) (c : Fin (n + 1) → Rat) (k : Nat) :
    (m : Nat) → k + m ≤ n + 1 → BiPoly
  | 0, _ => []
  | m + 1, hm =>
    addBi (singleBi (n - k) k (c ⟨k, by omega⟩))
      (homogBiFrom n c (k + 1) m (by omega))

private theorem biCoeff_single (i0 j0 : Nat) (c : Rat) (i j : Nat) :
    biCoeff (singleBi i0 j0 c) i j = if i = i0 ∧ j = j0 then c else 0 := by
  unfold biCoeff
  induction i0 generalizing i with
  | zero =>
    cases i with
    | zero =>
      change (monoUni j0 c).getD j 0 = if 0 = 0 ∧ j = j0 then c else 0
      rw [getD_monoUni]
      by_cases hj : j = j0 <;> simp [hj]
    | succ i =>
      simp [singleBi, List.getD]
  | succ i0 ih =>
    cases i with
    | zero => simp [singleBi, List.getD]
    | succ i =>
      simp only [singleBi, List.getD, List.getElem?_cons_succ]
      have h := ih i
      by_cases h1 : i = i0 ∧ j = j0
      · rcases h1 with ⟨rfl, rfl⟩; simp at h ⊢; exact h
      · simp [h1] at h ⊢; exact h

private theorem biCoeff_homogBiFrom (n : Nat) (c : Fin (n + 1) → Rat) (k m : Nat) (hm : k + m ≤ n + 1)
    (i j : Nat) :
    biCoeff (homogBiFrom n c k m hm) i j =
    if h : k ≤ j ∧ j < k + m ∧ i + j = n then c ⟨j, by omega⟩ else 0 := by
  induction m generalizing k with
  | zero =>
    have hnot : ¬ (k ≤ j ∧ j < k + 0 ∧ i + j = n) := by omega
    rw [dif_neg hnot]
    simp [homogBiFrom, biCoeff, List.getD]
  | succ m ih =>
    unfold homogBiFrom
    rw [biCoeff_add, biCoeff_single, ih (k + 1) (by omega)]
    by_cases hjk : j = k
    · subst hjk
      have hnot2 : ¬ (j + 1 ≤ j ∧ j < j + 1 + m ∧ i + j = n) := by omega
      rw [dif_neg hnot2, Rat.add_zero]
      by_cases hin : i + j = n
      · have hi : i = n - j := by omega
        have hcond : j ≤ j ∧ j < j + (m + 1) ∧ i + j = n := ⟨Nat.le_refl j, by omega, hin⟩
        rw [if_pos ⟨hi, rfl⟩, dif_pos hcond]
      · have hnot1 : ¬ (i = n - j ∧ j = j) := fun ⟨hi, _⟩ => hin (by omega)
        have hnotc : ¬ (j ≤ j ∧ j < j + (m + 1) ∧ i + j = n) := fun h => hin h.2.2
        rw [if_neg hnot1, dif_neg hnotc]
    · have hnot1 : ¬ (i = n - k ∧ j = k) := fun ⟨_, h⟩ => hjk h
      rw [if_neg hnot1, Rat.zero_add]
      by_cases hcond2 : k + 1 ≤ j ∧ j < k + 1 + m ∧ i + j = n
      · have hcond1 : k ≤ j ∧ j < k + (m + 1) ∧ i + j = n := ⟨by omega, by omega, hcond2.2.2⟩
        rw [dif_pos hcond2, dif_pos hcond1]
      · have hnotc : ¬ (k ≤ j ∧ j < k + (m + 1) ∧ i + j = n) := fun h =>
          hcond2 ⟨by omega, by omega, h.2.2⟩
        rw [dif_neg hcond2, dif_neg hnotc]

private theorem evalBi_homogBiFrom (n : Nat) (c : Fin (n + 1) → Rat) (k m : Nat) (hm : k + m ≤ n + 1)
    (g : SL2) :
    evalBi (homogBiFrom n c k m hm) g.d g.b =
    evalPoly4 (List.ofFn (fun t : Fin m => (0, k + t.1, 0, n - (k + t.1), c ⟨k + t.1, by omega⟩)))
      g.a g.b g.c g.d := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    unfold homogBiFrom
    rw [evalBi_add, evalBi_single, ih (k + 1) (by omega), List.ofFn_succ, evalPoly4_cons]
    have hfun : (fun t : Fin m => (0, k + t.succ.1, 0, n - (k + t.succ.1), c ⟨k + t.succ.1, by omega⟩)) =
        (fun t : Fin m => (0, k + 1 + t.1, 0, n - (k + 1 + t.1), c ⟨k + 1 + t.1, by omega⟩)) := by
      funext t
      have hidx : k + t.succ.1 = k + 1 + t.1 := by change k + (t.1 + 1) = k + 1 + t.1; omega
      simp only [hidx]
    rw [hfun]
    apply congrArg (· + _)
    change c ⟨k, by omega⟩ * ratPow g.d (n - k) * ratPow g.b k =
      c ⟨k + 0, by omega⟩ * 1 * ratPow g.b (k + 0) * 1 * ratPow g.d (n - (k + 0))
    simp only [Nat.add_zero, Rat.mul_one]
    ac_rfl

private theorem evalBi_homog_eq_bwEvalSec (n : Nat) (H : BiPoly)
    (hhom : ∀ i j, i + j ≠ n → biCoeff H i j = 0) (g : SL2) :
    evalBi H g.d g.b = bwEvalSec n (fun k => biCoeff H (n - k.1) k.1) g := by
  let c : Fin (n + 1) → Rat := fun k => biCoeff H (n - k.1) k.1
  have hcoeff : ∀ i j, biCoeff H i j = biCoeff (homogBiFrom n c 0 (n + 1) (by omega)) i j := by
    intro i j
    rw [biCoeff_homogBiFrom]
    by_cases hin : i + j = n
    · have hcond : 0 ≤ j ∧ j < 0 + (n + 1) ∧ i + j = n := ⟨Nat.zero_le j, by omega, hin⟩
      rw [dif_pos hcond]
      dsimp only [c]
      have hi : n - j = i := by omega
      rw [hi]
    · have hnot : ¬ (0 ≤ j ∧ j < 0 + (n + 1) ∧ i + j = n) := fun h => hin h.2.2
      rw [dif_neg hnot]
      exact hhom i j hin
  rw [evalBi_eq_of_coeff_eq hcoeff g.d g.b, evalBi_homogBiFrom]
  unfold bwEvalSec bwEvalPoly4
  have hfn : (fun t : Fin (n + 1) => (0, 0 + t.1, 0, n - (0 + t.1), c ⟨0 + t.1, by omega⟩)) =
      (fun i : Fin (n + 1) => (0, i.1, 0, n - i.1, c i)) := by
    funext t; simp only [Nat.zero_add]
  rw [hfn]

private def scaleRow2 (i j : Nat) : List Rat → List Rat
  | [] => []
  | a :: rest => ratPow (2 : Rat) (i + j) * a :: scaleRow2 i (j + 1) rest

private def scaleBi2 (i : Nat) : BiPoly → BiPoly
  | [] => []
  | row :: rest => scaleRow2 i 0 row :: scaleBi2 (i + 1) rest

private theorem biCoeff_biScalePoly_homog (n : Nat) (H : BiPoly)
    (hscale : ∀ (d b s : Rat), evalBi H (d * s) (b * s) = ratPow s n * evalBi H d b) :
    ∀ i j, i + j ≠ n → biCoeff H i j = 0 := by
  intro i j hne
  have hevalRow : ∀ (i j : Nat) (r : List Rat) (b : Rat),
      evalUni (scaleRow2 i j r) b = ratPow (2 : Rat) (i + j) * evalUni r (b * 2) := by
    intro i j r b
    induction r generalizing j with
    | nil => simp [scaleRow2, evalUni, Rat.mul_zero]
    | cons a rest ih =>
      simp only [scaleRow2, evalUni]
      rw [ih (j + 1), Rat.mul_add]
      have hterm : b * (ratPow (2 : Rat) (i + (j + 1)) * evalUni rest (b * 2)) =
          ratPow (2 : Rat) (i + j) * (b * 2 * evalUni rest (b * 2)) := by
        have hpow : ratPow (2 : Rat) (i + (j + 1)) = 2 * ratPow (2 : Rat) (i + j) := by
          rw [← Nat.add_assoc]; rfl
        rw [hpow]; ac_rfl
      rw [hterm]
  have hevalBi : ∀ (i : Nat) (Q : BiPoly) (d b : Rat),
      evalBi (scaleBi2 i Q) d b = ratPow (2 : Rat) i * evalBi Q (d * 2) (b * 2) := by
    intro i Q d b
    induction Q generalizing i with
    | nil => simp [scaleBi2, evalBi, evalUni, Rat.mul_zero]
    | cons row rest ih =>
      unfold scaleBi2 evalBi
      simp only [List.map_cons, evalUni]
      rw [hevalRow i 0 row b, Nat.add_zero]
      change ratPow (2 : Rat) i * evalUni row (b * 2) + d * evalBi (scaleBi2 (i + 1) rest) d b = _
      rw [ih (i + 1), Rat.mul_add]
      have hterm : d * (ratPow (2 : Rat) (i + 1) * evalBi rest (d * 2) (b * 2)) =
          ratPow (2 : Rat) i * (d * 2 * evalBi rest (d * 2) (b * 2)) := by
        have hpow : ratPow (2 : Rat) (i + 1) = 2 * ratPow (2 : Rat) i := rfl
        rw [hpow]; ac_rfl
      rw [hterm]; rfl
  have hcoeffRow : ∀ (i j k : Nat) (r : List Rat),
      (scaleRow2 i j r).getD k 0 = ratPow (2 : Rat) (i + j + k) * r.getD k 0 := by
    intro i j k r
    induction r generalizing j k with
    | nil => simp [scaleRow2, List.getD, Rat.mul_zero]
    | cons a rest ih =>
      cases k with
      | zero => simp [scaleRow2, List.getD]
      | succ k =>
        simp only [scaleRow2, List.getD, List.getElem?_cons_succ]
        have h := ih (j + 1) k
        have hidx : i + (j + 1) + k = i + j + (k + 1) := by omega
        rw [hidx] at h
        exact h
  have hcoeffBi : ∀ (i0 i j : Nat) (Q : BiPoly),
      biCoeff (scaleBi2 i0 Q) i j = ratPow (2 : Rat) (i0 + i + j) * biCoeff Q i j := by
    intro i0 i j Q
    unfold biCoeff
    induction Q generalizing i0 i with
    | nil => simp [scaleBi2, List.getD, Rat.mul_zero]
    | cons row rest ih =>
      cases i with
      | zero =>
        simp only [scaleBi2, List.getD, List.getElem?_cons_zero, Option.getD_some]
        have h := hcoeffRow i0 0 j row
        simp only [Nat.add_zero] at h ⊢
        exact h
      | succ i =>
        simp only [scaleBi2, List.getD, List.getElem?_cons_succ]
        have h := ih (i0 + 1) i
        have hidx : i0 + 1 + i + j = i0 + (i + 1) + j := by omega
        rw [hidx] at h
        exact h
  let scaleN : BiPoly := H.map (scaleUni (ratPow (2 : Rat) n))
  have hevalN : ∀ d b : Rat, evalBi scaleN d b = ratPow (2 : Rat) n * evalBi H d b := by
    intro d b
    unfold scaleN evalBi
    have hmap : ∀ R : BiPoly, (R.map (scaleUni (ratPow (2 : Rat) n))).map (fun row => evalUni row b) =
        scaleUni (ratPow (2 : Rat) n) (R.map (fun row => evalUni row b)) := by
      intro R
      induction R with
      | nil => rfl
      | cons row rest ih =>
        simp only [List.map_cons, scaleUni] at ih ⊢
        rw [← evalUni_scale, ih]; rfl
    rw [hmap H, evalUni_scale]
  have hcoeffN : ∀ a b, biCoeff scaleN a b = ratPow (2 : Rat) n * biCoeff H a b := by
    intro a b
    unfold scaleN biCoeff
    have haux : ∀ (R : BiPoly) (a : Nat), ((R.map (scaleUni (ratPow (2 : Rat) n))).getD a []).getD b 0 =
        ratPow (2 : Rat) n * (R.getD a []).getD b 0 := by
      intro R
      induction R with
      | nil => intro _; simp [List.getD, Rat.mul_zero]
      | cons row rest ih =>
        intro a
        cases a with
        | zero =>
          change (scaleUni (ratPow (2 : Rat) n) row).getD b 0 = _
          exact getD_scaleUni (ratPow (2 : Rat) n) row b
        | succ a =>
          simp only [List.map_cons, List.getD, List.getElem?_cons_succ]
          exact ih a
    exact haux H a
  let D : BiPoly := addBi (scaleBi2 0 H) (negBi scaleN)
  have hD_zero : ∀ p q : Nat, 1 ≤ p → 1 ≤ q → evalBi D (p : Rat) (q : Rat) = 0 := by
    intro p q _ _
    unfold D
    rw [evalBi_add, evalBi_neg, hevalBi 0 H, hevalN]
    change 1 * evalBi H ((p : Rat) * 2) ((q : Rat) * 2) + -(ratPow (2 : Rat) n * evalBi H (p : Rat) (q : Rat)) = 0
    rw [Rat.one_mul, hscale (p : Rat) (q : Rat) 2, rat_add_right_neg]
  have hD_ij := bi_zero_of_cofinite D hD_zero i j
  unfold D at hD_ij
  rw [biCoeff_add, biCoeff_neg, hcoeffBi 0 i j H, Nat.zero_add, hcoeffN i j,
    ← Rat.neg_mul, ← Rat.add_mul, ← Rat.sub_eq_add_neg] at hD_ij
  have hpow_ne : ratPow (2 : Rat) (i + j) - ratPow (2 : Rat) n ≠ 0 := by
    have hpow_nat : ∀ k : Nat, ratPow (2 : Rat) k = ((2 ^ k : Nat) : Rat) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change (2 : Rat) * ratPow (2 : Rat) k = ((2 ^ (k + 1) : Nat) : Rat)
        rw [ih, Nat.pow_succ, Nat.mul_comm, Rat.natCast_mul]
        rfl
    rw [hpow_nat (i + j), hpow_nat n]
    apply rat_natCast_sub_ne_zero
    intro heq
    have hlt : ∀ a b : Nat, a < b → 2 ^ a < 2 ^ b := by
      intro a b hab
      exact Nat.pow_lt_pow_right (by omega) hab
    rcases Nat.lt_trichotomy (i + j) n with h1 | h2 | h3
    · exact Nat.ne_of_lt (hlt _ _ h1) heq
    · exact hne h2
    · exact Nat.ne_of_gt (hlt _ _ h3) heq
  exact rat_mul_left_cancel hpow_ne (hD_ij.trans (Rat.mul_zero _).symm)

private def biScaleXPoly (b s : Rat) (i : Nat) : BiPoly → List Rat
  | [] => []
  | row :: rest => (evalUni row (b * s) * ratPow s i) :: biScaleXPoly b s (i + 1) rest

private theorem evalUni_biScaleXPoly (b s : Rat) (i : Nat) (Q : BiPoly) (x : Rat) :
    evalUni (biScaleXPoly b s i Q) x = ratPow s i * evalBi Q (x * s) (b * s) := by
  induction Q generalizing i with
  | nil => simp [biScaleXPoly, evalBi, evalUni, Rat.mul_zero]
  | cons row rest ih =>
    change evalUni row (b * s) * ratPow s i + x * evalUni (biScaleXPoly b s (i + 1) rest) x =
      ratPow s i * (evalUni row (b * s) + x * s * evalBi rest (x * s) (b * s))
    rw [ih (i + 1), Rat.mul_add]
    have h1 : evalUni row (b * s) * ratPow s i = ratPow s i * evalUni row (b * s) := Rat.mul_comm _ _
    have h2 : x * (ratPow s (i + 1) * evalBi rest (x * s) (b * s)) =
        ratPow s i * (x * s * evalBi rest (x * s) (b * s)) := by
      have hp : ratPow s (i + 1) = s * ratPow s i := rfl
      rw [hp]; ac_rfl
    rw [h1, h2]

private theorem part2_bw_bijection (n : Nat) (F : SL2 → Rat) (hF : IsBorelWeilSectionMinus n F) :
    ∃ c : (bwMod n).V.Carrier, bwEvalSec n c = F ∧
      ∀ c' : (bwMod n).V.Carrier, bwEvalSec n c' = F → c' = c := by
  rcases hF with ⟨⟨P, hP⟩, heq⟩
  -- Apply hartogs_poly4 to swapPoly4 P so variables (d, b) play the role of (a, c).
  have hagree : ∀ (d b : Rat), d ≠ 0 → b ≠ 0 →
      evalPoly4 (swapPoly4 P) d 0 b d⁻¹ = evalPoly4 (swapPoly4 P) d (-b⁻¹) b 0 := by
    intro d b hd hb
    rw [evalPoly4_swap, evalPoly4_swap]
    let g1 : SL2 := ⟨d⁻¹, b, 0, d, by rw [Rat.inv_mul_cancel d hd, Rat.mul_zero, rat_sub_zero]⟩
    have h1 := heq g1 1 (by decide) (-d⁻¹ * b⁻¹)
    rw [ratPow_one] at h1
    have h1i : (1 : Rat)⁻¹ = 1 := rat_inv_one
    rw [h1i, Rat.one_mul, hP, hP] at h1
    have ha : (SL2.mul g1 (bMinus 1 (by decide) (-d⁻¹ * b⁻¹))).a = 0 := by
      change d⁻¹ * 1 + b * (-d⁻¹ * b⁻¹) = 0
      rw [Rat.mul_one, Rat.neg_mul, Rat.mul_neg, ← Rat.mul_assoc, Rat.mul_comm b d⁻¹,
        Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one, rat_add_right_neg]
    have hb' : (SL2.mul g1 (bMinus 1 (by decide) (-d⁻¹ * b⁻¹))).b = b := by
      change d⁻¹ * 0 + b * (1 : Rat)⁻¹ = b
      rw [Rat.mul_zero, Rat.zero_add, h1i, Rat.mul_one]
    have hc : (SL2.mul g1 (bMinus 1 (by decide) (-d⁻¹ * b⁻¹))).c = -b⁻¹ := by
      change 0 * 1 + d * (-d⁻¹ * b⁻¹) = -b⁻¹
      rw [Rat.zero_mul, Rat.zero_add, Rat.neg_mul, Rat.mul_neg, ← Rat.mul_assoc,
        Rat.mul_inv_cancel d hd, Rat.one_mul]
    have hd' : (SL2.mul g1 (bMinus 1 (by decide) (-d⁻¹ * b⁻¹))).d = d := by
      change 0 * 0 + d * (1 : Rat)⁻¹ = d
      rw [Rat.zero_mul, Rat.zero_add, h1i, Rat.mul_one]
    rw [ha, hb', hc, hd'] at h1
    exact h1.symm
  rcases hartogs_poly4 (swapPoly4 P) hagree with ⟨H, hA, hC⟩
  -- For every g ∈ SL2, F g = evalBi H g.d g.b!
  have hF_eq_H : ∀ g : SL2, F g = evalBi H g.d g.b := by
    intro g
    by_cases hd : g.d = 0
    · have hbc : -g.b * g.c = 1 := by
        have hdet := g.det_eq
        rw [hd, Rat.mul_zero, rat_zero_sub, ← Rat.neg_mul] at hdet
        exact hdet
      have hb : g.b ≠ 0 := by
        intro hb0; rw [hb0, Rat.neg_zero, Rat.zero_mul] at hbc; exact absurd hbc (by decide)
      have hc : g.c = -g.b⁻¹ := by
        have h1 : g.b * g.c = -1 := by
          have := congrArg (- ·) hbc
          rw [Rat.neg_mul, Rat.neg_neg] at this; exact this
        have h2 := congrArg (g.b⁻¹ * ·) h1
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel g.b hb, Rat.one_mul, Rat.mul_neg, Rat.mul_one] at h2
        exact h2
      have h1 := heq g 1 (by decide) (-g.a * g.b⁻¹)
      rw [ratPow_one] at h1
      have h1i : (1 : Rat)⁻¹ = 1 := rat_inv_one
      rw [h1i, Rat.one_mul, hP] at h1
      have ha' : (SL2.mul g (bMinus 1 (by decide) (-g.a * g.b⁻¹))).a = 0 := by
        change g.a * 1 + g.b * (-g.a * g.b⁻¹) = 0
        rw [Rat.mul_one, Rat.neg_mul, Rat.mul_neg, ← Rat.mul_assoc, Rat.mul_comm g.b g.a,
          Rat.mul_assoc, Rat.mul_inv_cancel g.b hb, Rat.mul_one, rat_add_right_neg]
      have hb' : (SL2.mul g (bMinus 1 (by decide) (-g.a * g.b⁻¹))).b = g.b := by
        change g.a * 0 + g.b * (1 : Rat)⁻¹ = g.b
        rw [Rat.mul_zero, Rat.zero_add, h1i, Rat.mul_one]
      have hc' : (SL2.mul g (bMinus 1 (by decide) (-g.a * g.b⁻¹))).c = -g.b⁻¹ := by
        change g.c * 1 + g.d * (-g.a * g.b⁻¹) = -g.b⁻¹
        rw [Rat.mul_one, hd, Rat.zero_mul, Rat.add_zero, hc]
      have hd' : (SL2.mul g (bMinus 1 (by decide) (-g.a * g.b⁻¹))).d = 0 := by
        change g.c * 0 + g.d * (1 : Rat)⁻¹ = 0
        rw [Rat.mul_zero, hd, Rat.zero_mul, Rat.add_zero]
      rw [ha', hb', hc', hd', ← evalPoly4_swap, hC 0 g.b hb] at h1
      rw [hd]; exact h1.symm
    · have h1 := heq g 1 (by decide) (-g.c * g.d⁻¹)
      rw [ratPow_one] at h1
      have h1i : (1 : Rat)⁻¹ = 1 := rat_inv_one
      rw [h1i, Rat.one_mul, hP] at h1
      have hb' : (SL2.mul g (bMinus 1 (by decide) (-g.c * g.d⁻¹))).b = g.b := by
        change g.a * 0 + g.b * (1 : Rat)⁻¹ = g.b
        rw [Rat.mul_zero, Rat.zero_add, h1i, Rat.mul_one]
      have hc' : (SL2.mul g (bMinus 1 (by decide) (-g.c * g.d⁻¹))).c = 0 := by
        change g.c * 1 + g.d * (-g.c * g.d⁻¹) = 0
        rw [Rat.mul_one, Rat.neg_mul, Rat.mul_neg, ← Rat.mul_assoc, Rat.mul_comm g.d g.c,
          Rat.mul_assoc, Rat.mul_inv_cancel g.d hd, Rat.mul_one, rat_add_right_neg]
      have hd' : (SL2.mul g (bMinus 1 (by decide) (-g.c * g.d⁻¹))).d = g.d := by
        change g.c * 0 + g.d * (1 : Rat)⁻¹ = g.d
        rw [Rat.mul_zero, Rat.zero_add, h1i, Rat.mul_one]
      have ha' : (SL2.mul g (bMinus 1 (by decide) (-g.c * g.d⁻¹))).a = g.d⁻¹ := by
        have hdet := (SL2.mul g (bMinus 1 (by decide) (-g.c * g.d⁻¹))).det_eq
        rw [hb', hc', hd', Rat.mul_zero, rat_sub_zero] at hdet
        exact rat_mul_left_cancel hd ((Rat.mul_comm _ _).trans (hdet.trans (Rat.mul_inv_cancel g.d hd).symm))
      rw [ha', hb', hc', hd', ← evalPoly4_swap, hA g.d g.b hd] at h1
      exact h1.symm
  -- Homogeneity of H: for all d, b, s ∈ Q, evalBi H (d * s) (b * s) = s^n * evalBi H d b.
  have hscale_nz : ∀ (d b s : Rat), d ≠ 0 → s ≠ 0 →
      evalBi H (d * s) (b * s) = ratPow s n * evalBi H d b := by
    intro d b s hd hs
    let g0 : SL2 := ⟨d⁻¹, b, 0, d, by rw [Rat.inv_mul_cancel d hd, Rat.mul_zero, rat_sub_zero]⟩
    have hs_inv : s⁻¹ ≠ 0 := fun h0 => by
      have h1 := Rat.mul_inv_cancel s hs
      rw [h0, Rat.mul_zero] at h1; exact absurd h1 (by decide)
    have heq0 := heq g0 s⁻¹ hs_inv 0
    rw [hF_eq_H, hF_eq_H] at heq0
    have hsi : (s⁻¹)⁻¹ = s := by
      have h1 : s⁻¹ * s = 1 := Rat.inv_mul_cancel s hs
      exact rat_mul_left_cancel hs_inv ((Rat.mul_inv_cancel s⁻¹ hs_inv).trans h1.symm)
    have hdb : (SL2.mul g0 (bMinus s⁻¹ hs_inv 0)).d = d * s := by
      change 0 * 0 + d * (s⁻¹)⁻¹ = d * s
      rw [Rat.zero_mul, Rat.zero_add, hsi]
    have hbb : (SL2.mul g0 (bMinus s⁻¹ hs_inv 0)).b = b * s := by
      change d⁻¹ * 0 + b * (s⁻¹)⁻¹ = b * s
      rw [Rat.mul_zero, Rat.zero_add, hsi]
    rw [hdb, hbb, ratPow_inv s hs n] at heq0
    have hpow_inv : ((ratPow s n)⁻¹)⁻¹ = ratPow s n := by
      have hne := ratPow_ne_zero hs n
      have hne_i : (ratPow s n)⁻¹ ≠ 0 := fun h0 => by
        have h1 := Rat.mul_inv_cancel _ hne
        rw [h0, Rat.mul_zero] at h1; exact absurd h1 (by decide)
      exact rat_mul_left_cancel hne_i ((Rat.mul_inv_cancel _ hne_i).trans (Rat.inv_mul_cancel _ hne).symm)
    rw [hpow_inv] at heq0
    exact heq0
  have hscale : ∀ (d b s : Rat), evalBi H (d * s) (b * s) = ratPow s n * evalBi H d b := by
    intro d b s
    -- Fix s and b: both sides are polynomials in d agreeing on all d = m ≥ 1 (for s ≠ 0),
    -- and for s = 0 fix d, b: both sides are polynomials in s agreeing on all s = m ≥ 1 (for d ≠ 0).
    have hfor_d_nz : ∀ (d0 b0 s0 : Rat), d0 ≠ 0 →
        evalBi H (d0 * s0) (b0 * s0) = ratPow s0 n * evalBi H d0 b0 := by
      intro d0 b0 s0 hd0
      let q := addUni (biScalePoly H d0 b0) (monoUni n (-(evalBi H d0 b0)))
      have hq : ∀ m : Nat, 1 ≤ m → evalUni q (m : Rat) = 0 := by
        intro m hm
        unfold q
        rw [evalUni_add, evalUni_biScalePoly, evalUni_monoUni,
          hscale_nz d0 b0 (m : Rat) hd0 (rat_natCast_ne_zero m (by omega)),
          Rat.neg_mul, Rat.mul_comm (evalBi H d0 b0), rat_add_right_neg]
      have hq0 := evalUni_zero_of_all_coeff_zero q (uni_zero_of_cofinite q 1 hq) s0
      unfold q at hq0
      rw [evalUni_add, evalUni_biScalePoly, evalUni_monoUni, Rat.neg_mul,
        Rat.mul_comm (evalBi H d0 b0)] at hq0
      exact rat_eq_of_sub_eq_zero (by rw [Rat.sub_eq_add_neg]; exact hq0)
    by_cases hd : d = 0
    · subst hd
      let q := addUni (biScaleXPoly b s 0 H) (scaleUni (-(ratPow s n)) (H.map (fun row => evalUni row b)))
      have hq : ∀ m : Nat, 1 ≤ m → evalUni q (m : Rat) = 0 := by
        intro m hm
        unfold q
        rw [evalUni_add, evalUni_biScaleXPoly b s 0 H (m : Rat), evalUni_scale]
        change 1 * evalBi H ((m : Rat) * s) (b * s) + -(ratPow s n) * evalBi H (m : Rat) b = 0
        rw [Rat.one_mul, hfor_d_nz (m : Rat) b s (rat_natCast_ne_zero m (by omega)),
          Rat.neg_mul, rat_add_right_neg]
      have hq0 := evalUni_zero_of_all_coeff_zero q (uni_zero_of_cofinite q 1 hq) 0
      unfold q at hq0
      rw [evalUni_add, evalUni_biScaleXPoly b s 0 H 0, evalUni_scale] at hq0
      change 1 * evalBi H (0 * s) (b * s) + -(ratPow s n) * evalBi H 0 b = 0 at hq0
      rw [Rat.one_mul, Rat.neg_mul] at hq0
      exact rat_eq_of_sub_eq_zero (by rw [Rat.sub_eq_add_neg]; exact hq0)
    · exact hfor_d_nz d b s hd
  have hhom := biCoeff_biScalePoly_homog n H hscale
  let c : (bwMod n).V.Carrier := fun k => biCoeff H (n - k.1) k.1
  refine ⟨c, funext fun g => ?_, ?_⟩
  · rw [hF_eq_H g, evalBi_homog_eq_bwEvalSec n H hhom g]
  · intro c' hc'
    -- Uniqueness: evaluate bwEvalSec n c' = bwEvalSec n c on g_m = ⟨1, m, 0, 1⟩ ∈ SL2 for all m : Nat!
    have hdiff : ∀ m : Nat, 0 ≤ m →
        evalUni (List.ofFn (fun k : Fin (n + 1) => c' k - c k)) (m : Rat) = 0 := by
      intro m _
      let gm : SL2 := ⟨1, (m : Rat), 0, 1, by rw [Rat.mul_one, Rat.mul_zero, rat_sub_zero]⟩
      have hgm : bwEvalSec n c' gm = bwEvalSec n c gm := by
        have h1 := congrFun hc' gm
        have h2 : bwEvalSec n c gm = F gm := by
          rw [hF_eq_H gm, evalBi_homog_eq_bwEvalSec n H hhom gm]
        exact h1.trans h2.symm
      have heval_gm : ∀ (v : (bwMod n).V.Carrier),
          bwEvalSec n v gm = evalUni (List.ofFn v) (m : Rat) := by
        intro v
        unfold bwEvalSec bwEvalPoly4
        have haux : ∀ (k len : Nat) (hk : k + len ≤ n + 1),
            evalPoly4 (List.ofFn (fun t : Fin len => (0, k + t.1, 0, n - (k + t.1), v ⟨k + t.1, by omega⟩)))
              1 (m : Rat) 0 1 =
            ratPow (m : Rat) k * evalUni (List.ofFn (fun t : Fin len => v ⟨k + t.1, by omega⟩)) (m : Rat) := by
          intro k len hk
          induction len generalizing k with
          | zero => simp [evalPoly4_nil, evalUni, Rat.mul_zero]
          | succ len ih =>
            rw [List.ofFn_succ, List.ofFn_succ, evalPoly4_cons, evalUni, Rat.mul_add]
            have hfn1 : (fun t : Fin len => (0, k + t.succ.1, 0, n - (k + t.succ.1), v ⟨k + t.succ.1, by omega⟩)) =
                (fun t : Fin len => (0, k + 1 + t.1, 0, n - (k + 1 + t.1), v ⟨k + 1 + t.1, by omega⟩)) := by
              funext t
              have hidx : k + t.succ.1 = k + 1 + t.1 := by change k + (t.1 + 1) = k + 1 + t.1; omega
              simp only [hidx]
            have hfn2 : (fun t : Fin len => v ⟨k + t.succ.1, by omega⟩) =
                (fun t : Fin len => v ⟨k + 1 + t.1, by omega⟩) := by
              funext t
              have hidx : k + t.succ.1 = k + 1 + t.1 := by change k + (t.1 + 1) = k + 1 + t.1; omega
              simp only [hidx]
            rw [hfn1, hfn2, ih (k + 1) (by omega)]
            have h1 : v ⟨k + 0, by omega⟩ * 1 * ratPow (m : Rat) (k + 0) * 1 * ratPow (1 : Rat) (n - (k + 0)) =
                ratPow (m : Rat) k * v ⟨k + 0, by omega⟩ := by
              simp only [Nat.add_zero, ratPow_one, Rat.mul_one]
              exact Rat.mul_comm _ _
            have h2 : ratPow (m : Rat) (k + 1) * evalUni (List.ofFn (fun t : Fin len => v ⟨k + 1 + t.1, by omega⟩)) (m : Rat) =
                ratPow (m : Rat) k * ((m : Rat) * evalUni (List.ofFn (fun t : Fin len => v ⟨k + 1 + t.1, by omega⟩)) (m : Rat)) := by
              have hp : ratPow (m : Rat) (k + 1) = (m : Rat) * ratPow (m : Rat) k := rfl
              rw [hp]; ac_rfl
            change v ⟨k + 0, by omega⟩ * 1 * ratPow (m : Rat) (k + 0) * 1 * ratPow (1 : Rat) (n - (k + 0)) +
              ratPow (m : Rat) (k + 1) * evalUni (List.ofFn (fun t : Fin len => v ⟨k + 1 + t.1, by omega⟩)) (m : Rat) =
              ratPow (m : Rat) k * v ⟨k + 0, by omega⟩ +
              ratPow (m : Rat) k * ((m : Rat) * evalUni (List.ofFn (fun t : Fin len => v ⟨k + 1 + t.1, by omega⟩)) (m : Rat))
            rw [h1, h2]
        have h0 := haux 0 (n + 1) (by omega)
        have hfnA : (fun t : Fin (n + 1) => (0, 0 + t.1, 0, n - (0 + t.1), v ⟨0 + t.1, by omega⟩)) =
            (fun i : Fin (n + 1) => (0, i.1, 0, n - i.1, v i)) := by
          funext t; simp only [Nat.zero_add]
        have hfnB : (fun t : Fin (n + 1) => v ⟨0 + t.1, by omega⟩) = v := by
          funext t; simp only [Nat.zero_add]
        rw [hfnA, hfnB] at h0
        change evalPoly4 (List.ofFn (fun i : Fin (n + 1) => (0, i.1, 0, n - i.1, v i))) 1 (m : Rat) 0 1 = _
        rw [h0]; exact Rat.one_mul _
      have hsub_ofFn : ∀ (len : Nat) (f g : Fin len → Rat) (x : Rat),
          evalUni (List.ofFn (fun i => f i - g i)) x =
          evalUni (List.ofFn f) x - evalUni (List.ofFn g) x := by
        intro len f g x
        induction len with
        | zero => simp [evalUni, rat_sub_self]
        | succ len ih =>
          rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, evalUni, evalUni, evalUni, ih]
          simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.neg_add]
          ac_rfl
      rw [hsub_ofFn, ← heval_gm c', ← heval_gm c, hgm, rat_sub_self]
    have hcoeff0 := uni_zero_of_cofinite _ 0 hdiff
    funext k
    have hk := hcoeff0 k.1
    have hget : (List.ofFn (fun i : Fin (n + 1) => c' i - c i)).getD k.1 0 = c' k - c k := by
      unfold List.getD
      have hlen : k.1 < (List.ofFn (fun i : Fin (n + 1) => c' i - c i)).length := by simp [k.2]
      rw [List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn]
    rw [hget] at hk
    exact rat_eq_of_sub_eq_zero hk

/-! ## Section 5: Borel-Flip Duality, Shapovalov Factorization, and Main Assembly -/

private def bMinusToHW (n : Nat) (W : Sl2Mod) (p : BMinusProj W n) : BPlusHWVec (tauDual W) n where
  vec := p.func
  wtH := by
    apply qlin_ext; intro v
    exact p.wtH v
  annE := by
    apply qlin_ext; intro v
    exact p.annF v

private def hwToBMinus (n : Nat) (W : Sl2Mod) (w : BPlusHWVec (tauDual W) n) : BMinusProj W n where
  func := w.vec
  wtH v := congrArg (fun f => f.fn v) w.wtH
  annF v := congrArg (fun f => f.fn v) w.annE

private def vermaPhi0 (n : Nat) : BMinusProj (vermaMod n) n where
  func :=
    { fn := fun x => pCoeff x 0
      map_zero := rfl
      map_add := fun x y => pCoeff_add x y 0
      map_smul := fun r x => pCoeff_smul r x 0 }
  wtH x := by
    change pCoeff ((vermaH n).fn x) 0 = (n : Rat) * pCoeff x 0
    rw [pCoeff_vermaH]
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0, Rat.mul_zero, rat_sub_zero]
  annF x := by
    change pCoeff (vermaF.fn x) 0 = 0
    rw [pCoeff_vermaF]

private def shapHom (n : Nat) : Sl2Hom (vermaMod n) (tauDual (vermaMod n)) :=
  vermaIndMap n (tauDual (vermaMod n)) (bMinusToHW n (vermaMod n) (vermaPhi0 n))

private def shapDiag (n : Nat) : Nat → Rat
  | 0 => 1
  | k + 1 => ((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat)) * shapDiag n k

private theorem shapDiag_ne_zero (n : Nat) : ∀ k, k ≤ n → shapDiag n k ≠ 0 := by
  intro k
  induction k with
  | zero => intro _; change (1 : Rat) ≠ 0; decide
  | succ k ih =>
    intro hk
    unfold shapDiag
    apply rat_mul_ne_zero
    · exact rat_mul_ne_zero (rat_natCast_ne_zero (k + 1) (Nat.succ_ne_zero k))
        (rat_natCast_sub_ne_zero (by omega))
    · exact ih (Nat.le_of_succ_le hk)

private theorem shapDiag_eq_zero (n : Nat) : ∀ k, n < k → shapDiag n k = 0 := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    unfold shapDiag
    by_cases hkn : k = n
    · subst hkn; rw [rat_sub_self, Rat.mul_zero, Rat.zero_mul]
    · rw [ih (by omega), Rat.mul_zero]

private theorem iterF_tauDual_vermaPhi0 (n : Nat) (k : Nat) (y : PolySeq) :
    (iterF (tauDual (vermaMod n)) (vermaPhi0 n).func k).fn y = shapDiag n k * pCoeff y k := by
  induction k generalizing y with
  | zero =>
    change pCoeff y 0 = 1 * pCoeff y 0
    exact (Rat.one_mul _).symm
  | succ k ih =>
    change (iterF (tauDual (vermaMod n)) (vermaPhi0 n).func k).fn ((vermaE n).fn y) =
      (((k + 1 : Nat) : Rat) * ((n : Rat) - (k : Rat)) * shapDiag n k) * pCoeff y (k + 1)
    rw [ih ((vermaE n).fn y), pCoeff_vermaE]
    ac_rfl

private theorem qvecSum_dual_eval {V : QVec} (m : Nat) (f : Nat → QLinMap V qVecRat) (y : V.Carrier) :
    (qvecSum (dualQVec V) m f).fn y =
    qvecSum qVecRat m (fun k => (f k).fn y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold qvecSum
    change (qvecSum (dualQVec V) m f).fn y + (f m).fn y = _
    rw [ih]

private theorem shapHom_eval_basis (n : Nat) (x : PolySeq) (j : Nat) :
    ((shapHom n).toLin.fn x).fn (vermaBasis j) = pCoeff x j * shapDiag n j := by
  unfold shapHom vermaIndMap
  have hdual := qvecSum_dual_eval (V := polySeqVec) x.1.length
    (fun k => (dualQVec polySeqVec).smul (pCoeff x k)
      (iterF (tauDual (vermaMod n)) (vermaPhi0 n).func k)) (vermaBasis j)
  change (qvecSum (dualQVec polySeqVec) x.1.length
    (fun k => (dualQVec polySeqVec).smul (pCoeff x k)
      (iterF (tauDual (vermaMod n)) (vermaPhi0 n).func k))).fn (vermaBasis j) = _
  rw [hdual]
  let M := Nat.max x.1.length (j + 1)
  have hext := qvecSum_extend qVecRat x.1.length M (Nat.le_max_left _ _)
    (fun k => ((dualQVec polySeqVec).smul (pCoeff x k)
      (iterF (tauDual (vermaMod n)) (vermaPhi0 n).func k)).fn (vermaBasis j))
    (fun k hk => by
      change pCoeff x k * (iterF (tauDual (vermaMod n)) (vermaPhi0 n).func k).fn (vermaBasis j) = 0
      rw [pCoeff_ge_len x hk, Rat.zero_mul])
  rw [hext]
  have hcongr : qvecSum qVecRat M
      (fun k => ((dualQVec polySeqVec).smul (pCoeff x k)
        (iterF (tauDual (vermaMod n)) (vermaPhi0 n).func k)).fn (vermaBasis j)) =
      qvecSum qVecRat M (fun k => if k = j then pCoeff x j * shapDiag n j else 0) := by
    apply qvecSum_congr; intro k _
    change pCoeff x k * (iterF (tauDual (vermaMod n)) (vermaPhi0 n).func k).fn (vermaBasis j) = _
    rw [iterF_tauDual_vermaPhi0, pCoeff_vermaBasis]
    by_cases hkj : k = j
    · subst hkj; simp [Rat.mul_one]
    · simp [hkj, Rat.mul_zero]
  rw [hcongr]
  have hjM : j < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_max_right _ _)
  have hsum : ∀ m, j < m → qvecSum qVecRat m (fun k => if k = j then pCoeff x j * shapDiag n j else 0) = pCoeff x j * shapDiag n j := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm
      unfold qvecSum
      dsimp only
      by_cases hjm : m = j
      · subst hjm
        rw [if_pos rfl]
        have hzero : ∀ r, r ≤ m → qvecSum qVecRat r (fun k => if k = m then pCoeff x m * shapDiag n m else 0) = 0 := by
          intro r
          induction r with
          | zero => intro _; rfl
          | succ r ihr =>
            intro hr
            unfold qvecSum
            dsimp only
            rw [ihr (Nat.le_of_succ_le hr), if_neg (by omega)]
            exact Rat.zero_add 0
        rw [hzero m (Nat.le_refl m)]
        exact Rat.zero_add _
      · rw [if_neg hjm, ih (by omega)]
        exact Rat.add_zero _
  exact hsum M hjM

private theorem shapHom_ker_iff (n : Nat) (x : PolySeq) :
    (shapHom n).toLin.fn x = (tauDual (vermaMod n)).V.zero ↔
    (vermaProj n).toLin.fn x = (simpleMod n).V.zero := by
  constructor
  · intro h
    funext i
    have hi := congrArg (fun f => f.fn (vermaBasis i.1)) h
    rw [shapHom_eval_basis] at hi
    change pCoeff x i.1 * shapDiag n i.1 = 0 at hi
    have hne := shapDiag_ne_zero n i.1 (Nat.le_of_lt_succ i.2)
    exact rat_mul_left_cancel hne ((Rat.mul_comm _ _).trans (hi.trans (Rat.mul_zero _).symm))
  · intro h
    apply qlin_ext; intro y
    have hy := polySeq_eq_sum y
    have hlhs : ((shapHom n).toLin.fn x).fn y = ((shapHom n).toLin.fn x).fn (qvecSum polySeqVec y.1.length (fun k => polySeqVec.smul (pCoeff y k) (vermaBasis k))) :=
      congrArg ((shapHom n).toLin.fn x).fn hy
    rw [hlhs, qvecSum_map ((shapHom n).toLin.fn x)]
    change qvecSum qVecRat y.1.length (fun k => ((shapHom n).toLin.fn x).fn (polySeqVec.smul (pCoeff y k) (vermaBasis k))) = 0
    have hzero : ∀ r, qvecSum qVecRat r (fun k => ((shapHom n).toLin.fn x).fn (polySeqVec.smul (pCoeff y k) (vermaBasis k))) = 0 := by
      intro r
      induction r with
      | zero => rfl
      | succ r ihr =>
        unfold qvecSum
        have hsm := ((shapHom n).toLin.fn x).map_smul (pCoeff y r) (vermaBasis r)
        change qvecSum qVecRat r (fun k => ((shapHom n).toLin.fn x).fn (polySeqVec.smul (pCoeff y k) (vermaBasis k))) +
          ((shapHom n).toLin.fn x).fn (polySeqVec.smul (pCoeff y r) (vermaBasis r)) = 0
        rw [ihr, hsm, shapHom_eval_basis]
        have hterm : pCoeff x r * shapDiag n r = 0 := by
          by_cases hr : r < n + 1
          · have hxr := congrFun h ⟨r, hr⟩
            change pCoeff x r = 0 at hxr
            rw [hxr, Rat.zero_mul]
          · rw [shapDiag_eq_zero n r (by omega), Rat.mul_zero]
        change (0 : Rat) + pCoeff y r * (pCoeff x r * shapDiag n r) = 0
        rw [hterm, Rat.mul_zero, Rat.zero_add]
    exact hzero y.1.length

private theorem shapHom_factor (n : Nat) (x : PolySeq) :
    (shapHom n).toLin.fn (simpleEmbed n ((vermaProj n).toLin.fn x)) = (shapHom n).toLin.fn x := by
  have hdiff_ker : (vermaProj n).toLin.fn
      (polySeqVec.add (simpleEmbed n ((vermaProj n).toLin.fn x)) (polySeqVec.neg x)) =
      (simpleMod n).V.zero := by
    rw [(vermaProj n).toLin.map_add, qlin_map_neg]
    funext i
    change pCoeff (mkPolySeq (n + 1) _) i.1 + -pCoeff x i.1 = 0
    rw [pCoeff_mkPolySeq, if_pos i.2, dif_pos i.2]
    exact rat_add_right_neg _
  have hsh := (shapHom_ker_iff n _).mpr hdiff_ker
  rw [(shapHom n).toLin.map_add, qlin_map_neg] at hsh
  have h2 := congrArg (fun z => (tauDual (vermaMod n)).V.add z ((shapHom n).toLin.fn x)) hsh
  dsimp only at h2
  rw [(tauDual (vermaMod n)).V.add_assoc,
    (tauDual (vermaMod n)).V.add_comm ((tauDual (vermaMod n)).V.neg _),
    qvec_add_right_neg, (tauDual (vermaMod n)).V.add_zero,
    (tauDual (vermaMod n)).V.zero_add] at h2
  exact h2

private theorem vermaProj_simpleEmbed (n : Nat) (y : (simpleMod n).V.Carrier) :
    (vermaProj n).toLin.fn (simpleEmbed n y) = y := by
  funext i
  change pCoeff (mkPolySeq (n + 1) _) i.1 = y i
  rw [pCoeff_mkPolySeq, if_pos i.2, dif_pos i.2]

private def simpleToDual (n : Nat) : Sl2Hom (simpleMod n) (tauDual (vermaMod n)) where
  toLin :=
    { fn := fun y => (shapHom n).toLin.fn (simpleEmbed n y)
      map_zero := by
        have h0 : (vermaProj n).toLin.fn (simpleEmbed n (simpleMod n).V.zero) = (simpleMod n).V.zero :=
          vermaProj_simpleEmbed n _
        exact (shapHom_ker_iff n _).mpr h0
      map_add := fun y1 y2 => by
        have h1 : (vermaProj n).toLin.fn (polySeqVec.add (simpleEmbed n y1) (simpleEmbed n y2)) =
            (simpleMod n).V.add y1 y2 := by
          rw [(vermaProj n).toLin.map_add, vermaProj_simpleEmbed, vermaProj_simpleEmbed]
        rw [← h1, shapHom_factor, (shapHom n).toLin.map_add]
      map_smul := fun r y => by
        have h1 : (vermaProj n).toLin.fn (polySeqVec.smul r (simpleEmbed n y)) =
            (simpleMod n).V.smul r y := by
          rw [(vermaProj n).toLin.map_smul, vermaProj_simpleEmbed]
        rw [← h1, shapHom_factor, (shapHom n).toLin.map_smul] }
  commE y := by
    have h1 : (vermaProj n).toLin.fn ((vermaMod n).actE.fn (simpleEmbed n y)) =
        (simpleMod n).actE.fn y := by
      rw [(vermaProj n).commE, vermaProj_simpleEmbed]
    rw [← h1, shapHom_factor, (shapHom n).commE]
  commH y := by
    have h1 : (vermaProj n).toLin.fn ((vermaMod n).actH.fn (simpleEmbed n y)) =
        (simpleMod n).actH.fn y := by
      rw [(vermaProj n).commH, vermaProj_simpleEmbed]
    rw [← h1, shapHom_factor, (shapHom n).commH]
  commF y := by
    have h1 : (vermaProj n).toLin.fn ((vermaMod n).actF.fn (simpleEmbed n y)) =
        (simpleMod n).actF.fn y := by
      rw [(vermaProj n).commF, vermaProj_simpleEmbed]
    rw [← h1, shapHom_factor, (shapHom n).commF]

private def sl2hom_comp {M N P : Sl2Mod} (g : Sl2Hom N P) (f : Sl2Hom M N) : Sl2Hom M P where
  toLin :=
    { fn := fun x => g.toLin.fn (f.toLin.fn x)
      map_zero := by rw [f.toLin.map_zero, g.toLin.map_zero]
      map_add := fun x y => by rw [f.toLin.map_add, g.toLin.map_add]
      map_smul := fun r x => by rw [f.toLin.map_smul, g.toLin.map_smul] }
  commE x := by dsimp only; rw [f.commE, g.commE]
  commH x := by dsimp only; rw [f.commH, g.commH]
  commF x := by dsimp only; rw [f.commF, g.commF]

private def bwToDual (n : Nat) : Sl2Hom (bwMod n) (tauDual (vermaMod n)) :=
  sl2hom_comp (simpleToDual n) (bwToSimple n)

private theorem bwToDual_inj (n : Nat) (z1 z2 : (bwMod n).V.Carrier)
    (h : (bwToDual n).toLin.fn z1 = (bwToDual n).toLin.fn z2) : z1 = z2 := by
  have hdiff : (shapHom n).toLin.fn
      (polySeqVec.add (simpleEmbed n ((bwToSimple n).toLin.fn z1))
        (polySeqVec.neg (simpleEmbed n ((bwToSimple n).toLin.fn z2)))) =
      (tauDual (vermaMod n)).V.zero := by
    rw [(shapHom n).toLin.map_add, qlin_map_neg]
    change (tauDual (vermaMod n)).V.add ((bwToDual n).toLin.fn z1)
      ((tauDual (vermaMod n)).V.neg ((bwToDual n).toLin.fn z2)) = _
    rw [h, qvec_add_right_neg]
  have hker := (shapHom_ker_iff n _).mp hdiff
  rw [(vermaProj n).toLin.map_add, qlin_map_neg, vermaProj_simpleEmbed, vermaProj_simpleEmbed] at hker
  have h2 : (bwToSimple n).toLin.fn z1 = (bwToSimple n).toLin.fn z2 := by
    have htmp := qvec_add_eq_of_sub hker
    rw [(simpleMod n).V.zero_add] at htmp
    exact htmp
  have h3 := congrArg (simpleToBW n).toLin.fn h2
  rw [bw_iso_right, bw_iso_right] at h3
  exact h3

private theorem bwToDual_img_iff (n : Nat) (phi : (tauDual (vermaMod n)).V.Carrier) :
    (∃ z : (bwMod n).V.Carrier, (bwToDual n).toLin.fn z = phi) ↔
    (∃ x : (vermaMod n).V.Carrier, (shapHom n).toLin.fn x = phi) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨simpleEmbed n ((bwToSimple n).toLin.fn z), hz⟩
  · rintro ⟨x, hx⟩
    refine ⟨(simpleToBW n).toLin.fn ((vermaProj n).toLin.fn x), ?_⟩
    change (shapHom n).toLin.fn (simpleEmbed n ((bwToSimple n).toLin.fn
      ((simpleToBW n).toLin.fn ((vermaProj n).toLin.fn x)))) = phi
    rw [bw_iso_left, shapHom_factor, hx]

private theorem bwEvOne_nontriv (n : Nat) :
    ∃ x : (bwMod n).V.Carrier, (bwEvOne n).func.fn x ≠ 0 :=
  ⟨fun _ => 1, by change (1 : Rat) ≠ 0; decide⟩

/-! ## Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_430721.main := by
  intro n
  refine ⟨vermaMod n, simpleMod n, bwMod n, vermaGen n, vermaProj n, bwEvalSec n,
    verma_univ n,
    vermaProj_surj n,
    vermaProj_nontriv n,
    verma_submod_maximal n,
    simple_irreducible n,
    bwEvalSec_is_section n,
    part2_bw_bijection n,
    ⟨bwEvOne n, fun x => (bwEvalSec_one n x).symm, bwEvOne_nontriv n⟩,
    ⟨simpleToBW n, bwToSimple n, bw_iso_left n, bw_iso_right n⟩,
    ⟨shapHom n, bwToDual n, shapHom_ker_iff n, bwToDual_inj n, bwToDual_img_iff n⟩,
    fun W => ⟨bMinusToHW n W, hwToBMinus n W, fun _ => rfl, fun _ => rfl⟩,
    part4_wrong_borel_vanishing n⟩

