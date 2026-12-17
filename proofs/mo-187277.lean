import OMAStatements.S_mo_187277

open OMA.S_mo_187277

private def dedupInt : List Int → List Int
  | [] => []
  | k :: ks =>
    let rest := dedupInt ks
    if k ∈ rest then rest else k :: rest

private def noDupInt : List Int → Prop
  | [] => True
  | k :: ks => k ∉ ks ∧ noDupInt ks

private theorem mem_dedupInt {k : Int} {ks : List Int} : k ∈ dedupInt ks ↔ k ∈ ks := by
  induction ks with
  | nil =>
    simp only [dedupInt]
  | cons a t ih =>
    simp only [dedupInt]
    by_cases h : a ∈ dedupInt t
    · rw [if_pos h]
      constructor
      · intro hk
        exact List.mem_cons_of_mem a (ih.mp hk)
      · intro hk
        cases hk with
        | head => exact h
        | tail _ ht => exact ih.mpr ht
    · rw [if_neg h]
      constructor
      · intro hk
        cases hk with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem a (ih.mp ht)
      · intro hk
        cases hk with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem a (ih.mpr ht)

private theorem noDupInt_dedupInt (ks : List Int) : noDupInt (dedupInt ks) := by
  induction ks with
  | nil => trivial
  | cons a t ih =>
    simp only [dedupInt]
    by_cases h : a ∈ dedupInt t
    · rw [if_pos h]
      exact ih
    · rw [if_neg h]
      exact ⟨h, ih⟩

private def sumOver (ks : List Int) (p : LPoly) : Int :=
  match ks with
  | [] => 0
  | k :: rest => coeff p k * signPow k + sumOver rest p

private theorem sumOver_eq_of_lEq {p q : LPoly} (h : lEq p q) (ks : List Int) :
    sumOver ks p = sumOver ks q := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [sumOver, h k, ih]

private theorem sumOver_cons_poly (ks : List Int) (c e : Int) (t : LPoly) :
    sumOver ks ((c, e) :: t) = sumOver ks [(c, e)] + sumOver ks t := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [sumOver, coeff, Int.add_zero]
    rw [ih, Int.add_mul]
    omega

private theorem sumOver_singleton_not_mem (ks : List Int) (c e : Int) (hne : e ∉ ks) :
    sumOver ks [(c, e)] = 0 := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    have h1 : e ≠ k := fun heq => hne (heq ▸ List.mem_cons_self)
    have h2 : e ∉ rest := fun hmem => hne (List.mem_cons_of_mem k hmem)
    simp only [sumOver, coeff, Int.add_zero, if_neg h1, ih h2]
    omega

private theorem sumOver_singleton_mem (ks : List Int) (c e : Int)
    (hnd : noDupInt ks) (hmem : e ∈ ks) :
    sumOver ks [(c, e)] = c * signPow e := by
  induction ks with
  | nil => cases hmem
  | cons k rest ih =>
    cases hmem with
    | head =>
      simp only [sumOver, coeff, Int.add_zero, ite_true]
      rw [sumOver_singleton_not_mem rest c e hnd.1]
      omega
    | tail _ hrest =>
      have hne : e ≠ k := fun heq => hnd.1 (heq ▸ hrest)
      simp only [sumOver, coeff, Int.add_zero, if_neg hne, ih hnd.2 hrest]
      omega

private theorem sumOver_eq_evalNeg1 (ks : List Int) (p : LPoly)
    (hnd : noDupInt ks) (hsub : ∀ x, x ∈ p → x.2 ∈ ks) :
    sumOver ks p = evalNeg1 p := by
  induction p with
  | nil =>
    induction ks with
    | nil => rfl
    | cons k rest ihk =>
      simp only [sumOver, coeff, ihk hnd.2 (fun _ hx => by cases hx)]
      omega
  | cons a t ih =>
    cases a with
    | mk c e =>
      rw [sumOver_cons_poly]
      have he : e ∈ ks := hsub (c, e) List.mem_cons_self
      rw [sumOver_singleton_mem ks c e hnd he]
      rw [ih (fun x hx => hsub x (List.mem_cons_of_mem (c, e) hx))]
      rfl

private theorem evalNeg1_eq_of_lEq {p q : LPoly} (h : lEq p q) :
    evalNeg1 p = evalNeg1 q := by
  let ks := dedupInt (p.map Prod.snd ++ q.map Prod.snd)
  have hnd : noDupInt ks := noDupInt_dedupInt _
  have hp : ∀ x, x ∈ p → x.2 ∈ ks := by
    intro x hx
    exact mem_dedupInt.mpr (List.mem_append_left _ (List.mem_map_of_mem hx))
  have hq : ∀ x, x ∈ q → x.2 ∈ ks := by
    intro x hx
    exact mem_dedupInt.mpr (List.mem_append_right _ (List.mem_map_of_mem hx))
  calc evalNeg1 p = sumOver ks p := (sumOver_eq_evalNeg1 ks p hnd hp).symm
    _ = sumOver ks q := sumOver_eq_of_lEq h ks
    _ = evalNeg1 q := sumOver_eq_evalNeg1 ks q hnd hq

private theorem signPow_neg (e : Int) : signPow (-e) = signPow e := by
  simp only [signPow]
  by_cases h : e % 2 = 0
  · have h2 : (-e) % 2 = 0 := by omega
    rw [if_pos h2, if_pos h]
  · have h2 : (-e) % 2 ≠ 0 := by omega
    rw [if_neg h2, if_neg h]

private theorem signPow_add (a b : Int) : signPow (a + b) = signPow a * signPow b := by
  simp only [signPow]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    rw [if_pos hab, if_pos ha, if_pos hb]
    rfl
  · have hab : (a + b) % 2 ≠ 0 := by omega
    rw [if_neg hab, if_pos ha, if_neg hb]
    rfl
  · have hab : (a + b) % 2 ≠ 0 := by omega
    rw [if_neg hab, if_neg ha, if_pos hb]
    rfl
  · have hab : (a + b) % 2 = 0 := by omega
    rw [if_pos hab, if_neg ha, if_neg hb]
    rfl

private theorem evalNeg1_append (p q : LPoly) :
    evalNeg1 (p ++ q) = evalNeg1 p + evalNeg1 q := by
  induction p with
  | nil =>
    simp only [List.nil_append, evalNeg1]
    omega
  | cons a t ih =>
    cases a with
    | mk c e =>
      simp only [List.cons_append, evalNeg1, ih]
      omega

private theorem evalNeg1_map_mul (c e : Int) (q : LPoly) :
    evalNeg1 (q.map (fun x => (c * x.1, e + x.2))) = c * signPow e * evalNeg1 q := by
  induction q with
  | nil =>
    simp only [List.map_nil, evalNeg1, Int.mul_zero]
  | cons a t ih =>
    cases a with
    | mk c2 e2 =>
      simp only [List.map_cons, evalNeg1, ih, signPow_add]
      rw [Int.mul_add]
      have hterm : c * c2 * (signPow e * signPow e2) = c * signPow e * (c2 * signPow e2) := by
        calc c * c2 * (signPow e * signPow e2)
            = c * (c2 * (signPow e * signPow e2)) := Int.mul_assoc c c2 _
          _ = c * (signPow e * (c2 * signPow e2)) := by rw [Int.mul_left_comm c2 (signPow e) (signPow e2)]
          _ = c * signPow e * (c2 * signPow e2) := (Int.mul_assoc c (signPow e) _).symm
      rw [hterm]

private theorem evalNeg1_lMul (p q : LPoly) :
    evalNeg1 (lMul p q) = evalNeg1 p * evalNeg1 q := by
  induction p with
  | nil =>
    simp only [lMul, evalNeg1, Int.zero_mul]
  | cons a t ih =>
    cases a with
    | mk c e =>
      simp only [lMul, evalNeg1, evalNeg1_append, evalNeg1_map_mul, ih, Int.add_mul]

private theorem evalNeg1_lInv (p : LPoly) : evalNeg1 (lInv p) = evalNeg1 p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | mk c e =>
      simp only [lInv, List.map_cons, evalNeg1, signPow_neg]
      exact congrArg (c * signPow e + ·) ih

private theorem evalNeg1_lShift (d : Int) (p : LPoly) :
    evalNeg1 (lShift d p) = signPow d * evalNeg1 p := by
  induction p with
  | nil =>
    simp only [lShift, List.map_nil, evalNeg1, Int.mul_zero]
  | cons a t ih =>
    cases a with
    | mk c e =>
      simp only [lShift] at ih ⊢
      simp only [List.map_cons, evalNeg1, signPow_add]
      rw [ih, Int.mul_add]
      have hterm : c * (signPow e * signPow d) = signPow d * (c * signPow e) := by
        calc c * (signPow e * signPow d) = c * (signPow d * signPow e) := by rw [Int.mul_comm (signPow e) (signPow d)]
          _ = signPow d * (c * signPow e) := Int.mul_left_comm c (signPow d) (signPow e)
      rw [hterm]

private theorem evalNeg1_lNeg (p : LPoly) : evalNeg1 (lNeg p) = -(evalNeg1 p) := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | mk c e =>
      simp only [lNeg] at ih ⊢
      simp only [List.map_cons, evalNeg1, Int.neg_mul]
      rw [ih]
      omega

private theorem evalNeg1_mod_two (p : LPoly) : evalNeg1 p % 2 = eval1 p % 2 := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | mk c e =>
      simp only [evalNeg1, eval1, signPow]
      by_cases he : e % 2 = 0
      · rw [if_pos he, Int.mul_one]
        omega
      · rw [if_neg he]
        have hneg : c * -1 = -c := by omega
        rw [hneg]
        omega

private theorem sq_mod_eight_of_odd (s : Int) (hodd : s % 2 ≠ 0) : (s * s) % 8 = 1 := by
  let q := s / 8
  let r := s % 8
  have hs : s = 8 * q + r := by omega
  have hsq : s * s = 8 * (8 * q * q + 2 * q * r) + r * r := by
    rw [hs]
    have h1 : (8 * q + r) * (8 * q + r) = 8 * q * (8 * q) + 8 * q * r + (r * (8 * q) + r * r) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [h1]
    have h2 : 8 * q * (8 * q) = 8 * (8 * q * q) := by
      calc 8 * q * (8 * q) = 8 * (q * (8 * q)) := Int.mul_assoc 8 q (8 * q)
        _ = 8 * (8 * (q * q)) := by rw [Int.mul_left_comm q 8 q]
        _ = 8 * (8 * q * q) := by rw [← Int.mul_assoc 8 q q]
    have h3 : r * (8 * q) = 8 * q * r := Int.mul_comm r (8 * q)
    have h4 : 8 * q * r + 8 * q * r = 8 * (2 * q * r) := by
      have hqr : 8 * q * r = 8 * (q * r) := Int.mul_assoc 8 q r
      have h2qr : 2 * q * r = q * r + q * r := by
        rw [Int.mul_assoc 2 q r]
        omega
      rw [hqr, h2qr, Int.mul_add]
    rw [h2, h3, ← Int.add_assoc, Int.add_assoc (8 * (8 * q * q)), h4, ← Int.mul_add]
  have hmod : (s * s) % 8 = (r * r) % 8 := by
    rw [hsq]
    omega
  rw [hmod]
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  rcases hr with h | h | h | h <;> rw [h] <;> rfl

private theorem sq_mod_four (s : Int) : (s * s) % 4 = 0 ∨ (s * s) % 4 = 1 := by
  let q := s / 4
  let r := s % 4
  have hs : s = 4 * q + r := by omega
  have hsq : s * s = 4 * (4 * q * q + 2 * q * r) + r * r := by
    rw [hs]
    have h1 : (4 * q + r) * (4 * q + r) = 4 * q * (4 * q) + 4 * q * r + (r * (4 * q) + r * r) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [h1]
    have h2 : 4 * q * (4 * q) = 4 * (4 * q * q) := by
      calc 4 * q * (4 * q) = 4 * (q * (4 * q)) := Int.mul_assoc 4 q (4 * q)
        _ = 4 * (4 * (q * q)) := by rw [Int.mul_left_comm q 4 q]
        _ = 4 * (4 * q * q) := by rw [← Int.mul_assoc 4 q q]
    have h3 : r * (4 * q) = 4 * q * r := Int.mul_comm r (4 * q)
    have h4 : 4 * q * r + 4 * q * r = 4 * (2 * q * r) := by
      have hqr : 4 * q * r = 4 * (q * r) := Int.mul_assoc 4 q r
      have h2qr : 2 * q * r = q * r + q * r := by
        rw [Int.mul_assoc 2 q r]
        omega
      rw [hqr, h2qr, Int.mul_add]
    rw [h2, h3, ← Int.add_assoc, Int.add_assoc (4 * (4 * q * q)), h4, ← Int.mul_add]
  have hmod : (s * s) % 4 = (r * r) % 4 := by
    rw [hsq]
    omega
  rw [hmod]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with h | h | h | h
  · rw [h]; exact Or.inl rfl
  · rw [h]; exact Or.inr rfl
  · rw [h]; exact Or.inl rfl
  · rw [h]; exact Or.inr rfl

private theorem foxMilnor_det_sq (Δ : LPoly) (hfm : isFoxMilnor Δ) :
    ∃ s : Int, evalNeg1 Δ = s * s ∨ evalNeg1 Δ = -(s * s) := by
  rcases hfm with ⟨f, k, hpos | hneg⟩
  · refine ⟨evalNeg1 f, ?_⟩
    have hev := evalNeg1_eq_of_lEq hpos
    rw [evalNeg1_lShift, evalNeg1_lMul, evalNeg1_lInv] at hev
    simp only [signPow] at hev
    by_cases hk : k % 2 = 0
    · rw [if_pos hk, Int.one_mul] at hev
      exact Or.inl hev
    · rw [if_neg hk] at hev
      have h2 : -1 * (evalNeg1 f * evalNeg1 f) = -(evalNeg1 f * evalNeg1 f) := by omega
      rw [h2] at hev
      exact Or.inr hev
  · refine ⟨evalNeg1 f, ?_⟩
    have hev := evalNeg1_eq_of_lEq hneg
    rw [evalNeg1_lNeg, evalNeg1_lShift, evalNeg1_lMul, evalNeg1_lInv] at hev
    simp only [signPow] at hev
    by_cases hk : k % 2 = 0
    · rw [if_pos hk, Int.one_mul] at hev
      exact Or.inr hev
    · rw [if_neg hk] at hev
      have h2 : -(-1 * (evalNeg1 f * evalNeg1 f)) = evalNeg1 f * evalNeg1 f := by omega
      rw [h2] at hev
      exact Or.inl hev

private theorem foxMilnor_arf_mod8 (Δ : LPoly)
    (h1 : eval1 Δ = 1 ∨ eval1 Δ = -1) (hfm : isFoxMilnor Δ) :
    ∃ s : Int, (evalNeg1 Δ = s * s ∨ evalNeg1 Δ = -(s * s)) ∧ (s * s) % 8 = 1 := by
  rcases foxMilnor_det_sq Δ hfm with ⟨s, hs⟩
  have hoddΔ : evalNeg1 Δ % 2 = 1 := by
    rw [evalNeg1_mod_two]
    rcases h1 with h1 | h1 <;> rw [h1] <;> rfl
  have hodd_sq : (s * s) % 2 = 1 := by
    rcases hs with hpos | hneg
    · rw [← hpos]; exact hoddΔ
    · omega
  have hodd_s : s % 2 ≠ 0 := by
    intro heven
    let q := s / 2
    have hdiv : s = 2 * q := by omega
    have hmul : s * s = 2 * (2 * q * q) := by
      rw [hdiv]
      calc 2 * q * (2 * q) = 2 * (q * (2 * q)) := Int.mul_assoc _ _ _
        _ = 2 * (2 * (q * q)) := by rw [Int.mul_left_comm q 2 q]
        _ = 2 * (2 * q * q) := by rw [← Int.mul_assoc 2 q q]
    omega
  exact ⟨s, hs, sq_mod_eight_of_odd s hodd_s⟩

private theorem twist_foxMilnor_iff (a : Int) :
    isFoxMilnor (twistAlex a) ↔ ∃ m : Nat, a = -((m : Int) * ((m : Int) + 1)) := by
  constructor
  · intro hfm
    rcases foxMilnor_det_sq (twistAlex a) hfm with ⟨s, hs⟩
    have hev : evalNeg1 (twistAlex a) = 1 - 4 * a := by
      have hs1 : signPow 1 = -1 := rfl
      have hs0 : signPow 0 = 1 := rfl
      have hsm1 : signPow (-1) = -1 := rfl
      simp only [twistAlex, evalNeg1, hs1, hs0, hsm1]
      omega
    rw [hev] at hs
    rcases hs with hpos | hneg
    · let u : Nat := s.natAbs
      have hu_sq : s * s = (u : Int) * (u : Int) := by
        cases Int.natAbs_eq s with
        | inl h =>
          have h1 : s = (u : Int) := h
          rw [h1]
        | inr h =>
          have hneg_s : s = -(u : Int) := by omega
          rw [hneg_s, Int.neg_mul_neg]
      have hodd : u % 2 = 1 := by
        have hmod : (1 - 4 * a) % 2 = 1 := by omega
        rw [hpos, hu_sq] at hmod
        have hnat : ((u * u : Nat) : Int) % 2 = 1 := by
          rw [Int.natCast_mul]
          exact hmod
        have hnat2 : (u * u) % 2 = 1 := by omega
        by_cases he : u % 2 = 0
        · have hmul : (u * u) % 2 = 0 := by
            rw [Nat.mul_mod, he]
          omega
        · omega
      let m : Nat := u / 2
      have hm_eq : (u : Int) = 2 * (m : Int) + 1 := by omega
      refine ⟨m, ?_⟩
      rw [hu_sq, hm_eq] at hpos
      have hexp : (2 * (m : Int) + 1) * (2 * (m : Int) + 1) =
          4 * ((m : Int) * ((m : Int) + 1)) + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
        have h1 : 2 * (m : Int) * (2 * (m : Int)) = 4 * ((m : Int) * (m : Int)) := by
          calc 2 * (m : Int) * (2 * (m : Int)) = 2 * ((m : Int) * (2 * (m : Int))) := Int.mul_assoc _ _ _
            _ = 2 * (2 * ((m : Int) * (m : Int))) := by rw [Int.mul_left_comm (m : Int) 2 (m : Int)]
            _ = 4 * ((m : Int) * (m : Int)) := by rw [← Int.mul_assoc 2 2 _]; rfl
        rw [h1]
        omega
      rw [hexp] at hpos
      omega
    · have hmod4 := sq_mod_four s
      omega
  · intro hm
    rcases hm with ⟨m, rfl⟩
    let f : LPoly := [((m : Int) + 1, 1), (-(m : Int), 0)]
    refine ⟨f, 0, Or.inl ?_⟩
    intro k
    simp only [twistAlex, f, lShift, lMul, lInv, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, coeff, Int.add_zero]
    by_cases h1 : k = 1
    · subst h1
      simp only [ite_true]
      have h0 : (0 : Int) ≠ 1 := by omega
      have hm1 : (-1 : Int) ≠ 1 := by omega
      have h1pm1 : (1 : Int) + -1 ≠ 1 := by omega
      have h1p0 : (1 : Int) + -0 = 1 := by omega
      have h0pm1 : (0 : Int) + -1 ≠ 1 := by omega
      have h0p0 : (0 : Int) + -0 ≠ 1 := by omega
      rw [if_neg h0, if_neg hm1, if_neg h1pm1, if_pos h1p0, if_neg h0pm1, if_neg h0p0]
      rw [Int.mul_neg, Int.mul_comm]
      omega
    · by_cases h0 : k = 0
      · subst h0
        simp only [ite_true]
        have h1' : (1 : Int) ≠ 0 := by omega
        have hm1' : (-1 : Int) ≠ 0 := by omega
        have h1pm1 : (1 : Int) + -1 = 0 := by omega
        have h1p0 : (1 : Int) + -0 ≠ 0 := by omega
        have h0pm1 : (0 : Int) + -1 ≠ 0 := by omega
        have h0p0 : (0 : Int) + -0 = 0 := by omega
        rw [if_neg h1', if_neg hm1', if_pos h1pm1, if_neg h1p0, if_neg h0pm1, if_pos h0p0]
        rw [Int.add_mul, Int.mul_add, Int.neg_mul_neg]
        omega
      · by_cases hm1 : k = -1
        · subst hm1
          simp only [ite_true]
          have h1' : (1 : Int) ≠ -1 := by omega
          have h0' : (0 : Int) ≠ -1 := by omega
          have h1pm1 : (1 : Int) + -1 ≠ -1 := by omega
          have h1p0 : (1 : Int) + -0 ≠ -1 := by omega
          have h0pm1 : (0 : Int) + -1 = -1 := by omega
          have h0p0 : (0 : Int) + -0 ≠ -1 := by omega
          rw [if_neg h1', if_neg h0', if_neg h1pm1, if_neg h1p0, if_pos h0pm1, if_neg h0p0]
          rw [Int.neg_mul]
          omega
        · have ha : (1 : Int) ≠ k := fun h => h1 h.symm
          have hb : (0 : Int) ≠ k := fun h => h0 h.symm
          have hc : (-1 : Int) ≠ k := fun h => hm1 h.symm
          have h1pm1 : (1 : Int) + -1 ≠ k := by omega
          have h1p0 : (1 : Int) + -0 ≠ k := by omega
          have h0pm1 : (0 : Int) + -1 ≠ k := by omega
          have h0p0 : (0 : Int) + -0 ≠ k := by omega
          rw [if_neg ha, if_neg hb, if_neg hc, if_neg h1pm1, if_neg h1p0, if_neg h0pm1, if_neg h0p0]
          omega

private theorem hasPronic_iff (k r : Nat) :
    hasPronic k r = true ↔ ∃ m : Nat, m ≤ r ∧ m * (m + 1) = k := by
  induction r with
  | zero =>
    simp only [hasPronic]
    constructor
    · intro h
      have hk : 0 = k := of_decide_eq_true h
      exact ⟨0, Nat.le_refl 0, hk⟩
    · intro h
      rcases h with ⟨m, hm, heq⟩
      have hm0 : m = 0 := by omega
      subst hm0
      exact decide_eq_true heq
  | succ r ih =>
    simp only [hasPronic, Bool.or_eq_true]
    constructor
    · intro h
      rcases h with h1 | h2
      · exact ⟨r + 1, Nat.le_refl (r + 1), of_decide_eq_true h1⟩
      · rcases ih.mp h2 with ⟨m, hm, heq⟩
        exact ⟨m, Nat.le_trans hm (Nat.le_succ r), heq⟩
    · intro h
      rcases h with ⟨m, hm, heq⟩
      by_cases hmr : m = r + 1
      · subst hmr
        exact Or.inl (decide_eq_true heq)
      · exact Or.inr (ih.mpr ⟨m, by omega, heq⟩)

private theorem isNegPronic_iff_pronic (a : Int) :
    isNegPronic a = true ↔ ∃ m : Nat, a = -((m : Int) * ((m : Int) + 1)) := by
  simp only [isNegPronic]
  by_cases ha : a ≤ 0
  · rw [if_pos ha, hasPronic_iff]
    constructor
    · intro h
      rcases h with ⟨m, _, heq⟩
      refine ⟨m, ?_⟩
      have hcast : (((m * (m + 1) : Nat) : Int)) = ((-a).toNat : Int) := congrArg Nat.cast heq
      rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hcast
      omega
    · intro h
      rcases h with ⟨m, rfl⟩
      have htoNat : (- -((m : Int) * ((m : Int) + 1))).toNat = m * (m + 1) := by
        have h1 : - -((m : Int) * ((m : Int) + 1)) = ((m * (m + 1) : Nat) : Int) := by
          rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
          omega
        rw [h1, Int.toNat_natCast]
      rw [htoNat]
      refine ⟨m, ?_, rfl⟩
      calc m = m * 1 := (Nat.mul_one m).symm
        _ ≤ m * (m + 1) := Nat.mul_le_mul_left m (Nat.succ_le_succ (Nat.zero_le m))
  · rw [if_neg ha]
    constructor
    · intro h; cases h
    · intro h
      rcases h with ⟨m, rfl⟩
      have hnonneg : 0 ≤ (m : Int) * ((m : Int) + 1) := by
        have h1 : ((m * (m + 1) : Nat) : Int) = (m : Int) * ((m : Int) + 1) := by
          rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
        rw [← h1]
        exact Int.natCast_nonneg _
      omega

private theorem low_crossing_prime_knots :
    ¬ isFoxMilnor (twistAlex 1) ∧
    ¬ isFoxMilnor (twistAlex (-1)) ∧
    ¬ isFoxMilnor alex5_1 ∧
    ¬ isFoxMilnor (twistAlex 2) ∧
    isFoxMilnor (twistAlex (-2)) ∧
    ¬ isFoxMilnor alex6_2 ∧
    ¬ isFoxMilnor alex6_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases (twist_foxMilnor_iff 1).mp h with ⟨m, hm⟩
    have hnonneg : 0 ≤ (m : Int) * ((m : Int) + 1) := by
      have h1 : ((m * (m + 1) : Nat) : Int) = (m : Int) * ((m : Int) + 1) := by
        rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [← h1]; exact Int.natCast_nonneg _
    omega
  · intro h
    rcases (twist_foxMilnor_iff (-1)).mp h with ⟨m, hm⟩
    have hmul : m * (m + 1) = 1 := by
      have h1 : ((m * (m + 1) : Nat) : Int) = 1 := by
        rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; omega
      omega
    cases m with
    | zero => omega
    | succ k =>
      have hge : 2 ≤ (k + 1) * (k + 1 + 1) := by
        calc 2 = 1 * 2 := rfl
          _ ≤ (k + 1) * (k + 1 + 1) := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
      omega
  · intro h
    rcases foxMilnor_arf_mod8 alex5_1 (Or.inl rfl) h with ⟨s, hs, h8⟩
    have hev : evalNeg1 alex5_1 = 5 := rfl
    rw [hev] at hs
    rcases hs with hpos | hneg <;> omega
  · intro h
    rcases (twist_foxMilnor_iff 2).mp h with ⟨m, hm⟩
    have hnonneg : 0 ≤ (m : Int) * ((m : Int) + 1) := by
      have h1 : ((m * (m + 1) : Nat) : Int) = (m : Int) * ((m : Int) + 1) := by
        rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [← h1]; exact Int.natCast_nonneg _
    omega
  · exact (twist_foxMilnor_iff (-2)).mpr ⟨1, rfl⟩
  · intro h
    rcases foxMilnor_arf_mod8 alex6_2 (Or.inl rfl) h with ⟨s, hs, h8⟩
    have hev : evalNeg1 alex6_2 = -11 := rfl
    rw [hev] at hs
    rcases hs with hpos | hneg <;> omega
  · intro h
    rcases foxMilnor_arf_mod8 alex6_3 (Or.inl rfl) h with ⟨s, hs, h8⟩
    have hev : evalNeg1 alex6_3 = 13 := rfl
    rw [hev] at hs
    rcases hs with hpos | hneg <;> omega

private theorem countInRange_add (lo : Int) (a b : Nat) (P : Int → Bool) :
    countInRange lo (a + b) P = countInRange lo a P + countInRange (lo + a) b P := by
  induction a generalizing lo with
  | zero =>
    simp only [Nat.zero_add, countInRange, Int.natCast_zero, Int.add_zero]
  | succ n ih =>
    have h1 : n + 1 + b = (n + b) + 1 := by omega
    rw [h1]
    simp only [countInRange]
    rw [ih (lo + 1)]
    have h2 : lo + 1 + (n : Int) = lo + ((n + 1 : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_one]; omega
    rw [h2]
    omega

private theorem countInRange_pos_zero (lo : Int) (n : Nat) (hlo : 0 < lo) :
    countInRange lo n isNegPronic = 0 := by
  induction n generalizing lo with
  | zero => rfl
  | succ k ih =>
    have hnot : ¬ (lo ≤ 0) := by omega
    simp only [countInRange, isNegPronic, if_neg hnot, Bool.false_eq_true, ite_false, Nat.zero_add]
    exact ih (lo + 1) (by omega)

private def countPronicUpTo : Nat → Nat
  | 0 => if hasPronic 0 0 then 1 else 0
  | n + 1 => countPronicUpTo n + (if hasPronic (n + 1) (n + 1) then 1 else 0)

private theorem countInRange_neg_eq (N : Nat) :
    countInRange (-(N : Int)) (N + 1) isNegPronic = countPronicUpTo N := by
  induction N with
  | zero =>
    simp only [countInRange, countPronicUpTo, isNegPronic]
    rfl
  | succ n ih =>
    rw [countInRange]
    have hlo : (-(n + 1 : Nat) : Int) + 1 = -(n : Int) := by
      rw [Int.natCast_add, Int.natCast_one]; omega
    rw [hlo, ih]
    simp only [countPronicUpTo, isNegPronic]
    have hle : (-(n + 1 : Nat) : Int) ≤ 0 := by omega
    have hto : (-(-(n + 1 : Nat) : Int)).toNat = n + 1 := by
      have h1 : -(-(n + 1 : Nat) : Int) = ((n + 1 : Nat) : Int) := by omega
      rw [h1, Int.toNat_natCast]
    simp only [if_pos hle, hto]
    omega

private theorem countFMTwist_eq_pronic (N : Nat) : countFMTwist N = countPronicUpTo N := by
  unfold countFMTwist
  have hlen : 2 * N + 1 = (N + 1) + N := by omega
  rw [hlen, countInRange_add]
  have h1 : -(N : Int) + ((N + 1 : Nat) : Int) = 1 := by
    rw [Int.natCast_add, Int.natCast_one]; omega
  rw [h1, countInRange_pos_zero 1 N (by omega), Nat.add_zero]
  exact countInRange_neg_eq N

private def countMUpTo (N : Nat) : Nat → Nat
  | 0 => if 0 * 1 ≤ N then 1 else 0
  | r + 1 => countMUpTo N r + (if (r + 1) * (r + 2) ≤ N then 1 else 0)

private theorem countMUpTo_step (N r : Nat) :
    countMUpTo (N + 1) r = countMUpTo N r + (if hasPronic (N + 1) r then 1 else 0) := by
  induction r with
  | zero =>
    simp only [countMUpTo, hasPronic]
    have h1 : 0 * 1 ≤ N + 1 := Nat.zero_le _
    have h2 : 0 * 1 ≤ N := Nat.zero_le _
    have h3 : decide (0 = N + 1) = false := decide_eq_false (by omega)
    simp only [if_pos h1, if_pos h2, h3]
    rfl
  | succ m ih =>
    simp only [countMUpTo, hasPronic]
    rw [ih]
    by_cases hlt : (m + 1) * (m + 2) ≤ N
    · have hle : (m + 1) * (m + 2) ≤ N + 1 := Nat.le_trans hlt (Nat.le_succ N)
      have hne : (m + 1) * (m + 2) ≠ N + 1 := by omega
      simp only [if_pos hlt, if_pos hle, decide_eq_false hne, Bool.false_or]
      omega
    · by_cases heq : (m + 1) * (m + 2) = N + 1
      · have hle : (m + 1) * (m + 2) ≤ N + 1 := by omega
        have hnotprev : hasPronic (N + 1) m = false := by
          cases hprev : hasPronic (N + 1) m with
          | false => rfl
          | true =>
            rcases (hasPronic_iff (N + 1) m).mp hprev with ⟨j, hjm, hj⟩
            have hltj : j * (j + 1) < (m + 1) * (m + 2) := by
              have h1 : j * (j + 1) ≤ m * (m + 1) := Nat.mul_le_mul hjm (Nat.succ_le_succ hjm)
              have h2 : m * (m + 1) < (m + 1) * (m + 2) := by
                have h3 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
                  rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm (m + 1) 2]
                omega
              omega
            omega
        simp only [if_neg hlt, if_pos hle, decide_eq_true heq, Bool.true_or, hnotprev,
          ite_true, Bool.false_eq_true, ite_false]
      · have hgt : ¬ ((m + 1) * (m + 2) ≤ N + 1) := by omega
        simp only [if_neg hlt, if_neg hgt, decide_eq_false heq, Bool.false_or]
        omega

private theorem countPronicUpTo_eq_countMUpTo (N : Nat) :
    countPronicUpTo N = countMUpTo N N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [countPronicUpTo, countMUpTo]
    have hgt : ¬ ((n + 1) * (n + 2) ≤ n + 1) := by
      have h1 : (n + 1) * 2 ≤ (n + 1) * (n + 2) := Nat.mul_le_mul_left (n + 1) (by omega)
      omega
    have hnot : (n + 1) * (n + 2) ≠ n + 1 := by omega
    rw [if_neg hgt, Nat.add_zero, countMUpTo_step n n, ih]
    simp only [hasPronic, decide_eq_false hnot, Bool.false_or, Nat.add_zero]

private theorem countMUpTo_le (N B r : Nat) (hNB : N < B * (B + 1)) :
    countMUpTo N r ≤ B := by
  induction r with
  | zero =>
    simp only [countMUpTo]
    cases B with
    | zero => omega
    | succ b =>
      by_cases h : 0 * 1 ≤ N
      · rw [if_pos h]; omega
      · rw [if_neg h]; omega
  | succ m ih =>
    simp only [countMUpTo]
    by_cases hlt : m + 1 < B
    · have htriv : ∀ k, countMUpTo N k ≤ k + 1 := by
        intro k
        induction k with
        | zero =>
          simp only [countMUpTo]
          by_cases h : 0 * 1 ≤ N
          · rw [if_pos h]; omega
          · rw [if_neg h]; omega
        | succ j ihj =>
          simp only [countMUpTo]
          by_cases h : (j + 1) * (j + 2) ≤ N
          · rw [if_pos h]; omega
          · rw [if_neg h]; omega
      have h1 := htriv m
      by_cases h : (m + 1) * (m + 2) ≤ N
      · rw [if_pos h]; omega
      · rw [if_neg h]; omega
    · have hge : B ≤ m + 1 := by omega
      have hprod : B * (B + 1) ≤ (m + 1) * (m + 2) :=
        Nat.mul_le_mul hge (Nat.succ_le_succ hge)
      have hnot : ¬ ((m + 1) * (m + 2) ≤ N) := by omega
      rw [if_neg hnot, Nat.add_zero]
      exact ih

private theorem countFMTwist_density :
    (∀ (N B : Nat), N < B * (B + 1) → countFMTwist N ≤ B) ∧
    (∀ (D : Nat), 0 < D → ∀ (N : Nat), D * D ≤ N → D * countFMTwist N < 2 * N + 1) := by
  have hbound : ∀ (N B : Nat), N < B * (B + 1) → countFMTwist N ≤ B := by
    intro N B hNB
    rw [countFMTwist_eq_pronic, countPronicUpTo_eq_countMUpTo]
    exact countMUpTo_le N B N hNB
  refine ⟨hbound, ?_⟩
  intro D hD N hN
  let c := countFMTwist N
  change D * c < 2 * N + 1
  by_cases hcD : c ≤ D
  · have h1 : D * c ≤ D * D := Nat.mul_le_mul_left D hcD
    omega
  · have hgt : D ≤ c - 1 := by omega
    have hprod : (c - 1) * c ≤ N := by
      by_cases hle : (c - 1) * c ≤ N
      · exact hle
      · have hlt : N < (c - 1) * ((c - 1) + 1) := by
          have hcm : (c - 1) + 1 = c := by omega
          rw [hcm]
          omega
        have hcontr : c ≤ c - 1 := hbound N (c - 1) hlt
        omega
    have h1 : D * c ≤ (c - 1) * c := Nat.mul_le_mul_right c hgt
    omega

theorem OMA.solution : type_of% @OMA.S_mo_187277.main :=
  ⟨⟨foxMilnor_det_sq, foxMilnor_arf_mod8⟩,
   fun a => ⟨twist_foxMilnor_iff a, (isNegPronic_iff_pronic a).trans (twist_foxMilnor_iff a).symm⟩,
   low_crossing_prime_knots,
   countFMTwist_density⟩
