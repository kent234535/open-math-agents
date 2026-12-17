import OMAStatements.S_mo_341990

namespace OMA.S_mo_341990

private theorem polyMul_go_single (P Q : IntPoly) (n j : Nat) (hj : j ≤ n)
    (h0 : ∀ k, k ≤ n → k ≠ j → P k * Q (n - k) = 0) :
    polyMul.go P Q n n = P j * Q (n - j) := by
  suffices ∀ m, m ≤ n → polyMul.go P Q n m = if j ≤ m then P j * Q (n - j) else 0 by
    have := this n (Nat.le_refl n)
    simp only [hj, ↓reduceIte] at this
    exact this
  intro m hm
  induction m with
  | zero =>
    simp only [polyMul.go]
    by_cases hj0 : j ≤ 0
    · have hjz : j = 0 := by omega
      subst hjz
      simp only [Nat.le_refl, ↓reduceIte, Nat.sub_zero]
    · simp only [hj0, ↓reduceIte]
      exact h0 0 (Nat.zero_le n) (by omega)
  | succ m ih =>
    simp only [polyMul.go]
    rw [ih (Nat.le_of_succ_le hm)]
    by_cases hjm : j ≤ m
    · have hjm1 : j ≤ m + 1 := Nat.le_succ_of_le hjm
      simp only [hjm, hjm1, ↓reduceIte]
      rw [h0 (m + 1) hm (by omega), Int.add_zero]
    · by_cases hjeq : j = m + 1
      · subst hjeq
        simp only [hjm, Nat.le_refl, ↓reduceIte, Int.zero_add]
      · have hjm1 : ¬ j ≤ m + 1 := by omega
        simp only [hjm, hjm1, ↓reduceIte]
        rw [h0 (m + 1) hm (by omega), Int.add_zero]

private theorem polyMul_one_right (P : IntPoly) : polyMul P polyOne = P := by
  funext n
  change polyMul.go P polyOne n n = P n
  rw [polyMul_go_single P polyOne n n (Nat.le_refl n)]
  · simp only [polyOne, Nat.sub_self, BEq.rfl, ↓reduceIte, Int.mul_one]
  · intro k hk hne
    have hne0 : n - k ≠ 0 := by omega
    have hbeq : ((n - k) == 0) = false := beq_false_of_ne hne0
    simp only [polyOne, hbeq, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]

private theorem polyMul_polyQ_eval (P : IntPoly) (n : Nat) :
    polyMul polyQ P n = if n = 0 then 0 else P (n - 1) := by
  change polyMul.go polyQ P n n = _
  cases n with
  | zero =>
    simp only [↓reduceIte, polyMul.go, polyQ]
    change 0 * P 0 = 0
    exact Int.zero_mul (P 0)
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [polyMul_go_single polyQ P (n + 1) 1 (Nat.succ_le_succ (Nat.zero_le n))]
    · simp only [polyQ, BEq.rfl, ↓reduceIte, Int.one_mul, Nat.add_sub_cancel]
    · intro k hk hne
      have hbeq : (k == 1) = false := beq_false_of_ne hne
      simp only [polyQ, hbeq, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]

private theorem polyMul_qSubOne_eval (P : IntPoly) (n : Nat) :
    polyMul (polySub polyQ polyOne) P n = (if n = 0 then 0 else P (n - 1)) - P n := by
  change polyMul.go (polySub polyQ polyOne) P n n = _
  cases n with
  | zero =>
    simp only [↓reduceIte, polyMul.go, polySub, polyQ, polyOne, BEq.rfl]
    change (0 - 1) * P 0 = 0 - P 0
    rw [Int.zero_sub, Int.neg_mul, Int.one_mul, Int.zero_sub]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    suffices ∀ m, m ≤ n + 1 →
        polyMul.go (polySub polyQ polyOne) P (n + 1) m =
          if m = 0 then - P (n + 1) else P n - P (n + 1) by
      have h := this (n + 1) (Nat.le_refl (n + 1))
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h
      exact h
    intro m hm
    induction m with
    | zero =>
      simp only [↓reduceIte, polyMul.go, polySub, polyQ, polyOne, BEq.rfl]
      change (0 - 1) * P (n + 1) = -P (n + 1)
      rw [Int.zero_sub, Int.neg_mul, Int.one_mul]
    | succ m ih =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, polyMul.go]
      rw [ih (Nat.le_of_succ_le hm)]
      cases m with
      | zero =>
        simp only [↓reduceIte, polySub, polyQ, polyOne, BEq.rfl, Nat.add_sub_cancel]
        change -P (n + 1) + (1 - 0) * P n = P n - P (n + 1)
        rw [Int.sub_zero, Int.one_mul, Int.add_comm, Int.sub_eq_add_neg]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, polySub, polyQ, polyOne]
        have hb1 : (m + 2 == 1) = false := beq_false_of_ne (by omega)
        have hb0 : (m + 2 == 0) = false := beq_false_of_ne (by omega)
        simp only [hb1, hb0, Bool.false_eq_true, ↓reduceIte, Int.sub_self, Int.zero_mul,
          Int.add_zero]

private def dihRPoly (d : Nat) : IntPoly :=
  fun i =>
    if d = 0 then (if i = 0 then 1 else 0)
    else if i = d then 1
    else if d < i then 0
    else if i = 0 then (if d % 2 = 0 then 1 else -1)
    else if (d - i) % 2 = 0 then 2 else -2

private theorem dihRPoly_one : dihRPoly 1 = polySub polyQ polyOne := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ _ => rfl

private theorem dihRPoly_add_succ (d : Nat) (hd : 1 ≤ d) (i : Nat) :
    dihRPoly (d + 1) i + dihRPoly d i =
      if i = d + 1 then 1 else if i = d then -1 else 0 := by
  simp only [dihRPoly]
  have hd0 : ¬ d = 0 := by omega
  have hd1 : ¬ d + 1 = 0 := by omega
  simp only [hd0, hd1, ↓reduceIte]
  by_cases hi1 : i = d + 1
  · subst hi1
    have hlt : d < d + 1 := Nat.lt_succ_self d
    have hne : ¬ d + 1 = d := by omega
    simp only [hne, hlt, ↓reduceIte, Int.add_zero]
  · by_cases hi2 : i = d
    · subst hi2
      have hlt : ¬ i + 1 < i := by omega
      have hne0 : ¬ i = 0 := by omega
      have hmod0 : ¬ (i + 1 - i) % 2 = 0 := by omega
      simp only [hi1, hlt, hne0, hmod0, ↓reduceIte]
      rfl
    · simp only [hi1, hi2, ↓reduceIte]
      by_cases hgt : d + 1 < i
      · have hgt' : d < i := by omega
        simp only [hgt, hgt', ↓reduceIte, Int.add_zero]
      · have hgt' : ¬ d < i := by omega
        simp only [hgt, hgt', ↓reduceIte]
        by_cases hiz : i = 0
        · simp only [hiz, ↓reduceIte]
          by_cases hev : d % 2 = 0
          · have hodd : ¬ (d + 1) % 2 = 0 := by omega
            simp only [hev, hodd, ↓reduceIte]
            rfl
          · have hev1 : (d + 1) % 2 = 0 := by omega
            simp only [hev, hev1, ↓reduceIte]
            rfl
        · simp only [hiz, ↓reduceIte]
          by_cases hev : (d - i) % 2 = 0
          · have hodd : ¬ (d + 1 - i) % 2 = 0 := by omega
            simp only [hev, hodd, ↓reduceIte]
            rfl
          · have hev1 : (d + 1 - i) % 2 = 0 := by omega
            simp only [hev, hev1, ↓reduceIte]
            rfl

private theorem dihRPoly_two_eq :
    dihRPoly 2 = polyMul (polySub polyQ polyOne) (dihRPoly 1) := by
  funext i
  rw [polyMul_qSubOne_eval]
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ _ => rfl

private theorem dihRPoly_rec (d : Nat) (hd : 1 ≤ d) :
    dihRPoly (d + 2) =
      polyAdd (polyMul polyQ (dihRPoly d))
              (polyMul (polySub polyQ polyOne) (dihRPoly (d + 1))) := by
  funext i
  simp only [polyAdd]
  rw [polyMul_polyQ_eval, polyMul_qSubOne_eval]
  cases i with
  | zero =>
    simp only [↓reduceIte, Int.zero_add, Int.zero_sub, dihRPoly]
    have h1 : ¬ d + 2 = 0 := by omega
    have h2 : ¬ 0 = d + 2 := by omega
    have h3 : ¬ d + 2 < 0 := by omega
    have h4 : ¬ d + 1 = 0 := by omega
    have h5 : ¬ 0 = d + 1 := by omega
    have h6 : ¬ d + 1 < 0 := by omega
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
    by_cases hev : (d + 1) % 2 = 0
    · have hodd : ¬ (d + 2) % 2 = 0 := by omega
      simp only [hev, hodd, ↓reduceIte]
    · have hev2 : (d + 2) % 2 = 0 := by omega
      simp only [hev, hev2, ↓reduceIte]
      rfl
  | succ i =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsum := dihRPoly_add_succ d hd i
    have hrew : dihRPoly d i + (dihRPoly (d + 1) i - dihRPoly (d + 1) (i + 1)) =
        (dihRPoly (d + 1) i + dihRPoly d i) - dihRPoly (d + 1) (i + 1) := by omega
    rw [hrew, hsum]
    have hsum2 := dihRPoly_add_succ (d + 1) (by omega) (i + 1)
    by_cases h1 : i = d + 1
    · subst h1
      simp only [↓reduceIte]
      have h0 : dihRPoly (d + 1) (d + 2) = 0 := by
        simp only [dihRPoly]
        have ha : ¬ d + 1 = 0 := by omega
        have hb : ¬ d + 2 = d + 1 := by omega
        have hc : d + 1 < d + 2 := by omega
        simp only [ha, hb, hc, ↓reduceIte]
      have h1' : dihRPoly (d + 2) (d + 2) = 1 := by
        simp only [dihRPoly]
        have ha : ¬ d + 2 = 0 := by omega
        simp only [ha, ↓reduceIte]
      rw [h0, h1']
      rfl
    · by_cases h2 : i = d
      · subst h2
        simp only [h1, ↓reduceIte]
        have h1' : dihRPoly (i + 1) (i + 1) = 1 := by
          simp only [dihRPoly]
          have ha : ¬ i + 1 = 0 := by omega
          simp only [ha, ↓reduceIte]
        have h2' : dihRPoly (i + 2) (i + 1) = -2 := by
          simp only [dihRPoly]
          have ha : ¬ i + 2 = 0 := by omega
          have hb : ¬ i + 1 = i + 2 := by omega
          have hc : ¬ i + 2 < i + 1 := by omega
          have he : ¬ i + 1 = 0 := by omega
          have hf : ¬ (i + 2 - (i + 1)) % 2 = 0 := by omega
          simp only [ha, hb, hc, he, hf, ↓reduceIte]
        rw [h1', h2']
        rfl
      · simp only [h1, h2, ↓reduceIte]
        have h3 : ¬ i + 1 = d + 2 := by omega
        have h4 : ¬ i + 1 = d + 1 := by omega
        simp only [h3, h4, ↓reduceIte] at hsum2
        change dihRPoly (d + 2) (i + 1) + dihRPoly (d + 1) (i + 1) = 0 at hsum2
        omega

private theorem dihedral_telescope (d : Nat) (hd : 1 ≤ d) (i : Nat) :
    polyFinSum (d - 1) (fun j => polyAdd (dihRPoly (j + 1)) (dihRPoly (j + 1))) i +
      dihRPoly d i =
    polySub (polyRev d polyOne) polyOne i := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      simp only [Nat.sub_self, polyFinSum, polyZero, Int.zero_add, polySub, polyOne, polyRev]
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ _ => rfl
    | succ d =>
      have hlen : d + 2 - 1 = (d + 1 - 1) + 1 := by omega
      rw [hlen]
      change (polyFinSum (d + 1 - 1) (fun j => polyAdd (dihRPoly (j + 1)) (dihRPoly (j + 1))) i +
          (dihRPoly (d + 1) i + dihRPoly (d + 1) i)) + dihRPoly (d + 2) i = _
      have hih := ih (by omega)
      have hstep := dihRPoly_add_succ (d + 1) (by omega) i
      have hre :
          (polyFinSum (d + 1 - 1) (fun j => polyAdd (dihRPoly (j + 1)) (dihRPoly (j + 1))) i +
            (dihRPoly (d + 1) i + dihRPoly (d + 1) i)) + dihRPoly (d + 2) i =
          (polyFinSum (d + 1 - 1) (fun j => polyAdd (dihRPoly (j + 1)) (dihRPoly (j + 1))) i +
            dihRPoly (d + 1) i) + (dihRPoly (d + 2) i + dihRPoly (d + 1) i) := by omega
      rw [hre, hih, hstep]
      simp only [polySub, polyRev, polyOne]
      by_cases hi2 : i = d + 2
      · subst hi2
        have hlt : ¬ d + 2 ≤ d + 1 := by omega
        have hle : d + 2 ≤ d + 2 := Nat.le_refl _
        simp only [hlt, hle, Nat.sub_self, BEq.rfl, ↓reduceIte]
        have hne0 : (d + 2 == 0) = false := beq_false_of_ne (by omega)
        simp only [hne0, Bool.false_eq_true, ↓reduceIte]
        rfl
      · by_cases hi1 : i = d + 1
        · subst hi1
          have hle1 : d + 1 ≤ d + 1 := Nat.le_refl _
          have hle2 : d + 1 ≤ d + 2 := by omega
          have hsub : (d + 2 - (d + 1) == 0) = false := beq_false_of_ne (by omega)
          simp only [hi2, hle1, hle2, Nat.sub_self, BEq.rfl, hsub, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [hi2, hi1, ↓reduceIte, Int.add_zero]
          by_cases hle1 : i ≤ d + 1
          · have hle2 : i ≤ d + 2 := by omega
            have hne1 : (d + 1 - i == 0) = false := beq_false_of_ne (by omega)
            have hne2 : (d + 2 - i == 0) = false := beq_false_of_ne (by omega)
            simp only [hle1, hle2, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
          · have hle2 : ¬ i ≤ d + 2 := by omega
            simp only [hle1, hle2, ↓reduceIte]

private theorem dihedralElem_ext {m : Nat} {x y : DihedralElem m}
    (hl : x.len = y.len) (hs : x.side = y.side) : x = y := by
  cases x; cases y; simp only at hl hs; subst hl; subst hs; rfl

private instance instDecidableEqDihedralElem (m : Nat) : DecidableEq (DihedralElem m) := fun x y =>
  if hl : x.len = y.len then
    if hs : x.side = y.side then isTrue (dihedralElem_ext hl hs)
    else isFalse (fun h => hs (congrArg DihedralElem.side h))
  else isFalse (fun h => hl (congrArg DihedralElem.len h))

private instance instDecidableDihedralBruhatLe (m : Nat) (x y : DihedralElem m) :
    Decidable (dihedralBruhatLe x y) := by
  unfold dihedralBruhatLe
  infer_instance

private def dihR (m : Nat) (x w : DihedralElem m) : IntPoly :=
  if x = w then polyOne
  else if x.len < w.len then dihRPoly (w.len - x.len)
  else polyZero

private theorem dihedralMulGen_len_lt {m : Nat} (hm : 3 ≤ m) (x : DihedralElem m) (g : Bool) :
    (dihedralMulGen m hm x g).len < x.len ↔
      (x.len = m ∨ (x.len ≠ 0 ∧ x.side = g)) := by
  have hle := x.len_le
  have hm0 : m ≠ 0 := by omega
  simp only [dihedralMulGen]
  by_cases h0 : x.len = 0
  · simp only [h0, ↓reduceDIte]
    constructor <;> intro h <;> omega
  · by_cases htop : x.len = m
    · simp only [htop, hm0, ↓reduceDIte]
      constructor
      · intro _; exact Or.inl trivial
      · intro _; omega
    · simp only [h0, htop, ↓reduceDIte]
      by_cases hsg : x.side = g
      · have hbeq : (x.side == g) = true := beq_iff_eq.mpr hsg
        simp only [hbeq, ↓reduceIte]
        by_cases h1 : x.len = 1
        · simp only [h1, ↓reduceDIte]
          constructor <;> intro _
          · exact Or.inr ⟨by omega, hsg⟩
          · omega
        · simp only [h1, ↓reduceDIte]
          constructor <;> intro _
          · exact Or.inr ⟨h0, hsg⟩
          · omega
      · have hbeq : (x.side == g) = false := beq_false_of_ne hsg
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hnext : x.len + 1 = m
        · simp only [hnext, ↓reduceDIte]
          constructor
          · intro h; omega
          · intro h
            rcases h with h | ⟨_, h'⟩
            · exact False.elim h
            · exact absurd h' hsg
        · simp only [hnext, ↓reduceDIte]
          constructor
          · intro h; omega
          · intro h
            rcases h with h | ⟨_, h'⟩
            · exact False.elim h
            · exact absurd h' hsg

private theorem dihedralMulGen_down_len {m : Nat} (hm : 3 ≤ m) (x : DihedralElem m) (g : Bool)
    (h : (dihedralMulGen m hm x g).len < x.len) :
    (dihedralMulGen m hm x g).len = x.len - 1 := by
  have hle := x.len_le
  have hm0 : m ≠ 0 := by omega
  have hcond := (dihedralMulGen_len_lt hm x g).mp h
  simp only [dihedralMulGen]
  by_cases h0 : x.len = 0
  · rcases hcond with h1 | ⟨h1, _⟩ <;> omega
  · by_cases htop : x.len = m
    · simp only [htop, hm0, ↓reduceDIte]
    · rcases hcond with h1 | ⟨_, hsg⟩
      · omega
      · have hbeq : (x.side == g) = true := beq_iff_eq.mpr hsg
        simp only [h0, htop, ↓reduceDIte, hbeq, ↓reduceIte]
        by_cases h1 : x.len = 1
        · simp only [h1, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]

private theorem dihedralMulGen_up_len {m : Nat} (hm : 3 ≤ m) (x : DihedralElem m) (g : Bool)
    (h : ¬ (dihedralMulGen m hm x g).len < x.len) :
    (dihedralMulGen m hm x g).len = x.len + 1 := by
  have hle := x.len_le
  have hcond : ¬ (x.len = m ∨ (x.len ≠ 0 ∧ x.side = g)) :=
    fun hc => h ((dihedralMulGen_len_lt hm x g).mpr hc)
  simp only [dihedralMulGen]
  by_cases h0 : x.len = 0
  · simp only [h0, ↓reduceDIte]
  · have htop : x.len ≠ m := fun ht => hcond (Or.inl ht)
    have hsg : x.side ≠ g := fun hs => hcond (Or.inr ⟨h0, hs⟩)
    have hbeq : (x.side == g) = false := beq_false_of_ne hsg
    simp only [h0, htop, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hnext : x.len + 1 = m
    · simp only [hnext, ↓reduceDIte]
    · simp only [hnext, ↓reduceDIte]

private theorem dihedralMulGen_up_ne_down {m : Nat} (hm : 3 ≤ m) (x w : DihedralElem m) (g : Bool)
    (hdown : (dihedralMulGen m hm w g).len < w.len)
    (hup : ¬ (dihedralMulGen m hm x g).len < x.len)
    (hlen : x.len + 2 = w.len) :
    dihedralMulGen m hm x g ≠ dihedralMulGen m hm w g := by
  have hle := x.len_le
  have hwle := w.len_le
  have hm0 : m ≠ 0 := by omega
  have hcond_w := (dihedralMulGen_len_lt hm w g).mp hdown
  have hcond_x : ¬ (x.len = m ∨ (x.len ≠ 0 ∧ x.side = g)) :=
    fun hc => hup ((dihedralMulGen_len_lt hm x g).mpr hc)
  intro heq
  have hs := congrArg DihedralElem.side heq
  have hside_x : (dihedralMulGen m hm x g).side = g := by
    simp only [dihedralMulGen]
    by_cases h0 : x.len = 0
    · simp only [h0, ↓reduceDIte]
    · have htop : x.len ≠ m := by omega
      have hsg : x.side ≠ g := fun h => hcond_x (Or.inr ⟨h0, h⟩)
      have hbeq : (x.side == g) = false := beq_false_of_ne hsg
      have hnext : x.len + 1 ≠ m := by omega
      simp only [h0, htop, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte, hnext]
  have hside_w : (dihedralMulGen m hm w g).side = !g := by
    simp only [dihedralMulGen]
    have hw0 : w.len ≠ 0 := by omega
    by_cases hwtop : w.len = m
    · simp only [hwtop, hm0, ↓reduceDIte]
    · rcases hcond_w with h1 | ⟨_, hsg⟩
      · omega
      · have hbeq : (w.side == g) = true := beq_iff_eq.mpr hsg
        have hw1 : w.len ≠ 1 := by omega
        simp only [hw0, hwtop, ↓reduceDIte, hbeq, ↓reduceIte, hw1]
  rw [hside_x, hside_w] at hs
  cases g <;> cases hs

-- Exact S_4 compact 7-coefficient polynomial representation for fast kernel verification
private structure Vec7 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  deriving DecidableEq

private def v7Zero : Vec7 := ⟨0, 0, 0, 0, 0, 0, 0⟩
private def v7One : Vec7 := ⟨1, 0, 0, 0, 0, 0, 0⟩
private def v7OnePlusQ : Vec7 := ⟨1, 1, 0, 0, 0, 0, 0⟩

private def v7Add (a b : Vec7) : Vec7 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6⟩

private def v7Sub (a b : Vec7) : Vec7 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.c5 - b.c5, a.c6 - b.c6⟩

private def v7MulQ (a : Vec7) : Vec7 :=
  ⟨0, a.c0, a.c1, a.c2, a.c3, a.c4, a.c5⟩

private def v7MulQSubOne (a : Vec7) : Vec7 :=
  v7Sub (v7MulQ a) a

private def v7MulOnePlusQ (a : Vec7) : Vec7 :=
  v7Add a (v7MulQ a)

private def v7Get (a : Vec7) (i : Nat) : Int :=
  match i with
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3
  | 4 => a.c4
  | 5 => a.c5
  | 6 => a.c6
  | _ => 0

private def v7Rev (d : Nat) (a : Vec7) : Vec7 :=
  ⟨if 0 ≤ d then v7Get a (d - 0) else 0,
   if 1 ≤ d then v7Get a (d - 1) else 0,
   if 2 ≤ d then v7Get a (d - 2) else 0,
   if 3 ≤ d then v7Get a (d - 3) else 0,
   if 4 ≤ d then v7Get a (d - 4) else 0,
   if 5 ≤ d then v7Get a (d - 5) else 0,
   if 6 ≤ d then v7Get a (d - 6) else 0⟩

private def s4MulGen (u : Fin 24) (k : Fin 3) : Fin 24 :=
  match u.val, k.val with
  |  0, 0 => ⟨6, by omega⟩ |  0, 1 => ⟨2, by omega⟩ |  0, _ => ⟨1, by omega⟩
  |  1, 0 => ⟨7, by omega⟩ |  1, 1 => ⟨4, by omega⟩ |  1, _ => ⟨0, by omega⟩
  |  2, 0 => ⟨12, by omega⟩ |  2, 1 => ⟨0, by omega⟩ |  2, _ => ⟨3, by omega⟩
  |  3, 0 => ⟨13, by omega⟩ |  3, 1 => ⟨5, by omega⟩ |  3, _ => ⟨2, by omega⟩
  |  4, 0 => ⟨18, by omega⟩ |  4, 1 => ⟨1, by omega⟩ |  4, _ => ⟨5, by omega⟩
  |  5, 0 => ⟨19, by omega⟩ |  5, 1 => ⟨3, by omega⟩ |  5, _ => ⟨4, by omega⟩
  |  6, 0 => ⟨0, by omega⟩ |  6, 1 => ⟨8, by omega⟩ |  6, _ => ⟨7, by omega⟩
  |  7, 0 => ⟨1, by omega⟩ |  7, 1 => ⟨10, by omega⟩ |  7, _ => ⟨6, by omega⟩
  |  8, 0 => ⟨14, by omega⟩ |  8, 1 => ⟨6, by omega⟩ |  8, _ => ⟨9, by omega⟩
  |  9, 0 => ⟨15, by omega⟩ |  9, 1 => ⟨11, by omega⟩ |  9, _ => ⟨8, by omega⟩
  | 10, 0 => ⟨20, by omega⟩ | 10, 1 => ⟨7, by omega⟩ | 10, _ => ⟨11, by omega⟩
  | 11, 0 => ⟨21, by omega⟩ | 11, 1 => ⟨9, by omega⟩ | 11, _ => ⟨10, by omega⟩
  | 12, 0 => ⟨2, by omega⟩ | 12, 1 => ⟨14, by omega⟩ | 12, _ => ⟨13, by omega⟩
  | 13, 0 => ⟨3, by omega⟩ | 13, 1 => ⟨16, by omega⟩ | 13, _ => ⟨12, by omega⟩
  | 14, 0 => ⟨8, by omega⟩ | 14, 1 => ⟨12, by omega⟩ | 14, _ => ⟨15, by omega⟩
  | 15, 0 => ⟨9, by omega⟩ | 15, 1 => ⟨17, by omega⟩ | 15, _ => ⟨14, by omega⟩
  | 16, 0 => ⟨22, by omega⟩ | 16, 1 => ⟨13, by omega⟩ | 16, _ => ⟨17, by omega⟩
  | 17, 0 => ⟨23, by omega⟩ | 17, 1 => ⟨15, by omega⟩ | 17, _ => ⟨16, by omega⟩
  | 18, 0 => ⟨4, by omega⟩ | 18, 1 => ⟨20, by omega⟩ | 18, _ => ⟨19, by omega⟩
  | 19, 0 => ⟨5, by omega⟩ | 19, 1 => ⟨22, by omega⟩ | 19, _ => ⟨18, by omega⟩
  | 20, 0 => ⟨10, by omega⟩ | 20, 1 => ⟨18, by omega⟩ | 20, _ => ⟨21, by omega⟩
  | 21, 0 => ⟨11, by omega⟩ | 21, 1 => ⟨23, by omega⟩ | 21, _ => ⟨20, by omega⟩
  | 22, 0 => ⟨16, by omega⟩ | 22, 1 => ⟨19, by omega⟩ | 22, _ => ⟨23, by omega⟩
  | 23, 0 => ⟨17, by omega⟩ | 23, 1 => ⟨21, by omega⟩ | 23, _ => ⟨22, by omega⟩
  | _, _ => ⟨0, by omega⟩

private def s4FirstDescent (w : Fin 24) : Fin 3 :=
  if s4Entry w 0 > s4Entry w 1 then ⟨0, by omega⟩
  else if s4Entry w 1 > s4Entry w 2 then ⟨1, by omega⟩
  else ⟨2, by omega⟩

private def s4RVecGo : Nat → Fin 24 → Fin 24 → Vec7
  | 0, x, w => if x == w then v7One else v7Zero
  | fuel + 1, x, w =>
    if x == w then v7One
    else if !s4BruhatLe x w then v7Zero
    else
      let k := s4FirstDescent w
      let ws := s4MulGen w k
      let xs := s4MulGen x k
      if s4Len xs < s4Len x then
        s4RVecGo fuel xs ws
      else
        v7Add (v7MulQ (s4RVecGo fuel xs ws)) (v7MulQSubOne (s4RVecGo fuel x ws))

private def s4RVec (x w : Fin 24) : Vec7 :=
  s4RVecGo (s4Len w) x w

private def s4IsNontriv (x w : Fin 24) : Bool :=
  (w.val == 16 && (x.val == 0 || x.val == 2)) ||
  (w.val == 21 && (x.val == 0 || x.val == 1 || x.val == 6 || x.val == 7))

private def s4PVec (x w : Fin 24) : Vec7 :=
  if !s4BruhatLe x w then v7Zero
  else if s4IsNontriv x w then v7OnePlusQ
  else v7One

private def s4RPProd (x z w : Fin 24) : Vec7 :=
  let r := s4RVec x z
  if !s4BruhatLe z w then v7Zero
  else if s4IsNontriv z w then v7MulOnePlusQ r
  else r

private def s4IntervalSumV7 (x w : Fin 24) : Vec7 :=
  let rec go : Nat → Vec7
    | 0 => v7Zero
    | n + 1 =>
      let prev := go n
      if h : n < 24 then
        let z : Fin 24 := ⟨n, h⟩
        if z != x && s4BruhatLe x z && s4BruhatLe z w then
          v7Add prev (s4RPProd x z w)
        else prev
      else prev
  go 24

private theorem s4MulGen_unique (u v : Fin 24) (k : Fin 3) (h : s4IsRightMul u v k) :
    v = s4MulGen u k := by
  have hall : ∀ (u v : Fin 24) (k : Fin 3),
      (match k.val with
       | 0 => s4Entry v 0 == s4Entry u 1 && s4Entry v 1 == s4Entry u 0 &&
              s4Entry v 2 == s4Entry u 2 && s4Entry v 3 == s4Entry u 3
       | 1 => s4Entry v 0 == s4Entry u 0 && s4Entry v 1 == s4Entry u 2 &&
              s4Entry v 2 == s4Entry u 1 && s4Entry v 3 == s4Entry u 3
       | _ => s4Entry v 0 == s4Entry u 0 && s4Entry v 1 == s4Entry u 1 &&
              s4Entry v 2 == s4Entry u 3 && s4Entry v 3 == s4Entry u 2) = true →
      v = s4MulGen u k := by
    decide
  apply hall u v k
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _ =>
    rcases h with ⟨h0, h1, h2, h3⟩
    simp only [h0, h1, h2, h3, BEq.rfl, Bool.and_self]
  | 1, _ =>
    rcases h with ⟨h0, h1, h2, h3⟩
    simp only [h0, h1, h2, h3, BEq.rfl, Bool.and_self]
  | 2, _ =>
    rcases h with ⟨h0, h1, h2, h3⟩
    simp only [h0, h1, h2, h3, BEq.rfl, Bool.and_self]

private theorem v7Get_add (a b : Vec7) (i : Nat) :
    v7Get (v7Add a b) i = v7Get a i + v7Get b i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

private theorem v7Get_sub (a b : Vec7) (i : Nat) :
    v7Get (v7Sub a b) i = v7Get a i - v7Get b i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

private theorem v7Get_mulQ (a : Vec7) (h6 : a.c6 = 0) (i : Nat) :
    v7Get (v7MulQ a) i = polyMul polyQ (v7Get a) i := by
  rw [polyMul_polyQ_eval]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | 7 => exact h6.symm
  | _ + 8 => rfl

private theorem v7Get_mulQSubOne (a : Vec7) (h6 : a.c6 = 0) (i : Nat) :
    v7Get (v7MulQSubOne a) i = polyMul (polySub polyQ polyOne) (v7Get a) i := by
  rw [v7MulQSubOne, v7Get_sub, v7Get_mulQ a h6 i, polyMul_polyQ_eval, polyMul_qSubOne_eval]

private theorem v7Get_mulOnePlusQ (a : Vec7) (h6 : a.c6 = 0) (i : Nat) :
    v7Get (v7MulOnePlusQ a) i = polyMul (v7Get a) (polyAdd polyOne polyQ) i := by
  rw [v7MulOnePlusQ, v7Get_add, v7Get_mulQ a h6 i, polyMul_polyQ_eval]
  change v7Get a i + (if i = 0 then 0 else v7Get a (i - 1)) =
    polyMul.go (v7Get a) (polyAdd polyOne polyQ) i i
  cases i with
  | zero =>
    simp only [↓reduceIte, Int.add_zero, polyMul.go, polyAdd, polyOne, polyQ, BEq.rfl]
    change v7Get a 0 = v7Get a 0 * (1 + 0)
    rw [Int.add_zero, Int.mul_one]
  | succ i =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    suffices ∀ m, m ≤ i + 1 →
        polyMul.go (v7Get a) (polyAdd polyOne polyQ) (i + 1) m =
          if m < i then 0 else if m = i then v7Get a i else v7Get a i + v7Get a (i + 1) by
      have h := this (i + 1) (Nat.le_refl (i + 1))
      have h1 : ¬ i + 1 < i := by omega
      have h2 : ¬ i + 1 = i := by omega
      simp only [h1, h2, ↓reduceIte] at h
      rw [h, Int.add_comm]
    intro m hm
    induction m with
    | zero =>
      simp only [polyMul.go, polyAdd, polyOne, polyQ]
      cases i with
      | zero =>
        simp only [Nat.lt_irrefl, ↓reduceIte, BEq.rfl]
        change v7Get a 0 * (0 + 1) = v7Get a 0
        rw [Int.zero_add, Int.mul_one]
      | succ i =>
        have hlt : 0 < i + 1 := Nat.zero_lt_succ i
        have hb0 : (i + 2 == 0) = false := beq_false_of_ne (by omega)
        have hb1 : (i + 2 == 1) = false := beq_false_of_ne (by omega)
        simp only [hlt, hb0, hb1, Bool.false_eq_true, ↓reduceIte, Int.add_zero, Int.mul_zero]
    | succ m ih =>
      simp only [polyMul.go]
      rw [ih (Nat.le_of_succ_le hm)]
      by_cases hlt : m + 1 < i
      · have hlt' : m < i := by omega
        have hb0 : ((i + 1 - (m + 1)) == 0) = false := beq_false_of_ne (by omega)
        have hb1 : ((i + 1 - (m + 1)) == 1) = false := beq_false_of_ne (by omega)
        simp only [hlt, hlt', polyAdd, polyOne, polyQ, hb0, hb1, Bool.false_eq_true, ↓reduceIte,
          Int.add_zero, Int.mul_zero]
      · by_cases heq : m + 1 = i
        · subst heq
          have hlt' : m < m + 1 := Nat.lt_succ_self m
          have hsub : m + 1 + 1 - (m + 1) = 1 := by omega
          simp only [Nat.lt_irrefl, hlt', hsub, polyAdd, polyOne, polyQ, BEq.rfl, ↓reduceIte]
          change 0 + v7Get a (m + 1) * (0 + 1) = v7Get a (m + 1)
          rw [Int.zero_add, Int.zero_add, Int.mul_one]
        · have heq' : m = i := by omega
          subst heq'
          have h1 : ¬ m < m := Nat.lt_irrefl m
          have h2 : ¬ m + 1 < m := by omega
          have h3 : ¬ m + 1 = m := by omega
          simp only [h1, h2, h3, Nat.sub_self, polyAdd, polyOne, polyQ, BEq.rfl, ↓reduceIte]
          change v7Get a m + v7Get a (m + 1) * (1 + 0) = v7Get a m + v7Get a (m + 1)
          rw [Int.add_zero, Int.mul_one]

private theorem s4R_deg_lt_six :
    ∀ (x w : Fin 24), s4Len w < 6 → (s4RVec x w).c6 = 0 := by
  decide

private theorem s4R_rec_v7 :
    ∀ (x w : Fin 24) (k : Fin 3),
      s4BruhatLe x w = true → x ≠ w →
      s4Len (s4MulGen w k) < s4Len w →
      if s4Len (s4MulGen x k) < s4Len x then
        s4RVec x w = s4RVec (s4MulGen x k) (s4MulGen w k)
      else
        s4RVec x w = v7Add (v7MulQ (s4RVec (s4MulGen x k) (s4MulGen w k)))
                           (v7MulQSubOne (s4RVec x (s4MulGen w k))) := by
  decide

private theorem s4R_false_v7 :
    ∀ (x w : Fin 24), s4BruhatLe x w = false → s4RVec x w = v7Zero := by
  decide

private theorem s4R_diag_v7 :
    ∀ (w : Fin 24), s4RVec w w = v7One := by
  decide

private theorem s4P_kl_v7 :
    ∀ (x w : Fin 24), s4BruhatLe x w = true → x ≠ w →
      v7Sub (v7Rev (s4Len w - s4Len x) (s4PVec x w)) (s4PVec x w) = s4IntervalSumV7 x w := by
  decide

private theorem s4RP_top_zero :
    ∀ (x z w : Fin 24),
      z ≠ x → s4BruhatLe x z = true → s4BruhatLe z w = true → s4IsNontriv z w = true →
      (s4RVec x z).c6 = 0 := by
  decide

private theorem s4P_deg_ok :
    ∀ (x w : Fin 24), s4BruhatLe x w = true → x ≠ w →
      s4IsNontriv x w = true → 1 ≤ (s4Len w - s4Len x - 1) / 2 := by
  decide

private theorem s4P_mono_bool :
    ∀ (x y w : Fin 24), s4BruhatLe x y = true → s4BruhatLe y w = true →
      (s4IsNontriv y w = true → s4IsNontriv x w = true) ∧ s4BruhatLe x w = true := by
  decide

private theorem s4Len_le_six : ∀ (w : Fin 24), s4Len w ≤ 6 := by
  decide

end OMA.S_mo_341990

open OMA.S_mo_341990

theorem OMA.solution : type_of% @OMA.S_mo_341990.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d P Q hd hP hQ hEq
    funext i
    by_cases hi : i ≤ (d - 1) / 2
    · have h1 := congrFun hEq i
      simp only [polySub, polyRev] at h1
      have hle : i ≤ d := by omega
      have hgt : (d - 1) / 2 < d - i := by omega
      simp only [hle, ↓reduceIte] at h1
      rw [hP (d - i) hgt, hQ (d - i) hgt] at h1
      omega
    · have hgt : (d - 1) / 2 < i := by omega
      rw [hP i hgt, hQ i hgt]
  · intro W len ble P hlen h0 hdiag hdeg x y w hxy hyw hxw hdiff
    have hPone : ∀ u v, ble u v → len v - len u ≤ 2 → P u v = polyOne := by
      intro u v huv hd
      funext i
      cases i with
      | zero => exact h0 u v huv
      | succ i =>
        by_cases heq : u = v
        · exact hdiag u v huv heq (i + 1) (Nat.zero_lt_succ i)
        · have hbound : (len v - len u - 1) / 2 = 0 := by omega
          have hdeg' := hdeg u v huv heq (i + 1)
          rw [hbound] at hdeg'
          exact hdeg' (Nat.zero_lt_succ i)
    have hle_xy : len x ≤ len y := by
      by_cases heq : x = y
      · subst heq; exact Nat.le_refl _
      · exact Nat.le_of_lt (hlen x y hxy heq)
    have hxw1 : P x w = polyOne := hPone x w hxw hdiff
    have hyw1 : P y w = polyOne := hPone y w hyw (by omega)
    refine ⟨hxw1, hyw1, fun i => ?_⟩
    rw [hxw1, hyw1]
    exact Int.le_refl _
  · intro m hm
    refine ⟨dihR m, fun x w => if dihedralBruhatLe x w then polyOne else polyZero,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x w hnot
      simp only [dihR]
      have hne : x ≠ w := fun h => hnot (Or.inl h)
      have hlt : ¬ x.len < w.len := fun h => hnot (Or.inr h)
      simp only [hne, hlt, ↓reduceIte]
    · intro w
      simp only [dihR, ↓reduceIte]
    · intro x w g hle hne hdown
      have hxlt : x.len < w.len := by
        rcases hle with rfl | h
        · exact absurd rfl hne
        · exact h
      have hws_len : (dihedralMulGen m hm w g).len = w.len - 1 :=
        dihedralMulGen_down_len hm w g hdown
      by_cases hxd : (dihedralMulGen m hm x g).len < x.len
      · simp only [hxd, ↓reduceIte]
        have hxs_len : (dihedralMulGen m hm x g).len = x.len - 1 :=
          dihedralMulGen_down_len hm x g hxd
        have hxpos : 1 ≤ x.len := by omega
        have hne' : dihedralMulGen m hm x g ≠ dihedralMulGen m hm w g := by
          intro heq
          have := congrArg DihedralElem.len heq
          omega
        have hlt' : (dihedralMulGen m hm x g).len < (dihedralMulGen m hm w g).len := by omega
        simp only [dihR, hne, hxlt, hne', hlt', ↓reduceIte]
        have hdiff : w.len - x.len = (dihedralMulGen m hm w g).len - (dihedralMulGen m hm x g).len := by
          omega
        rw [hdiff]
      · simp only [hxd, ↓reduceIte]
        have hxs_len : (dihedralMulGen m hm x g).len = x.len + 1 :=
          dihedralMulGen_up_len hm x g hxd
        by_cases hd1 : w.len - x.len = 1
        · have hlen_eq : (dihedralMulGen m hm w g).len = x.len := by omega
          have hxw_eq : x = dihedralMulGen m hm w g := by
            have hle_x := x.len_le
            have hle_w := w.len_le
            have hm0 : m ≠ 0 := by omega
            have hcond_w := (dihedralMulGen_len_lt hm w g).mp hdown
            have hcond_x : ¬ (x.len = m ∨ (x.len ≠ 0 ∧ x.side = g)) :=
              fun hc => hxd ((dihedralMulGen_len_lt hm x g).mpr hc)
            apply dihedralElem_ext hlen_eq.symm
            by_cases hx0 : x.len = 0
            · rw [x.side_zero hx0, (dihedralMulGen m hm w g).side_zero (by omega)]
            · have hxside : x.side = !g := by
                have hne_g : x.side ≠ g := fun h => hcond_x (Or.inr ⟨hx0, h⟩)
                cases hs : x.side <;> cases g <;> simp_all
              have hwside : (dihedralMulGen m hm w g).side = !g := by
                simp only [dihedralMulGen]
                have hw0 : w.len ≠ 0 := by omega
                by_cases hwtop : w.len = m
                · simp only [hwtop, hm0, ↓reduceDIte]
                · rcases hcond_w with h1 | ⟨_, hsg⟩
                  · omega
                  · have hbeq : (w.side == g) = true := beq_iff_eq.mpr hsg
                    have hw1 : w.len ≠ 1 := by omega
                    simp only [hw0, hwtop, ↓reduceDIte, hbeq, ↓reduceIte, hw1]
              rw [hxside, hwside]
          have hxs_gt : ¬ (dihedralMulGen m hm x g).len < (dihedralMulGen m hm w g).len := by omega
          have hxs_ne : dihedralMulGen m hm x g ≠ dihedralMulGen m hm w g := by
            intro heq; have := congrArg DihedralElem.len heq; omega
          have hr1 : dihR m x w = polySub polyQ polyOne := by
            simp only [dihR, hne, hxlt, ↓reduceIte, hd1, dihRPoly_one]
          have hr2 : dihR m (dihedralMulGen m hm x g) (dihedralMulGen m hm w g) = polyZero := by
            simp only [dihR, hxs_ne, hxs_gt, ↓reduceIte]
          have hr3 : dihR m x (dihedralMulGen m hm w g) = polyOne := by
            rw [← hxw_eq]; simp only [dihR, ↓reduceIte]
          rw [hr1, hr2, hr3]
          funext i
          simp only [polyAdd, polyMul_polyQ_eval, polyZero, polyMul_one_right]
          cases i <;> simp
        · by_cases hd2 : w.len - x.len = 2
          · have hxs_ne : dihedralMulGen m hm x g ≠ dihedralMulGen m hm w g :=
              dihedralMulGen_up_ne_down hm x w g hdown hxd (by omega)
            have hxs_notlt : ¬ (dihedralMulGen m hm x g).len < (dihedralMulGen m hm w g).len := by
              omega
            have hx_ne_ws : x ≠ dihedralMulGen m hm w g := by
              intro heq; have := congrArg DihedralElem.len heq; omega
            have hx_lt_ws : x.len < (dihedralMulGen m hm w g).len := by omega
            have hdiff1 : (dihedralMulGen m hm w g).len - x.len = 1 := by omega
            simp only [dihR, hne, hxlt, hxs_ne, hxs_notlt, hx_ne_ws, hx_lt_ws, ↓reduceIte,
              hd2, hdiff1, dihRPoly_two_eq]
            funext i
            simp only [polyAdd, polyMul_polyQ_eval, polyZero]
            cases i <;> simp
          · have hxs_ne : dihedralMulGen m hm x g ≠ dihedralMulGen m hm w g := by
              intro heq; have := congrArg DihedralElem.len heq; omega
            have hxs_lt : (dihedralMulGen m hm x g).len < (dihedralMulGen m hm w g).len := by omega
            have hx_ne_ws : x ≠ dihedralMulGen m hm w g := by
              intro heq; have := congrArg DihedralElem.len heq; omega
            have hx_lt_ws : x.len < (dihedralMulGen m hm w g).len := by omega
            have h1 : w.len - x.len = (w.len - x.len - 2) + 2 := by omega
            have h2 : (dihedralMulGen m hm w g).len - (dihedralMulGen m hm x g).len =
                w.len - x.len - 2 := by omega
            have h3 : (dihedralMulGen m hm w g).len - x.len = (w.len - x.len - 2) + 1 := by omega
            simp only [dihR, hne, hxlt, hxs_ne, hxs_lt, hx_ne_ws, hx_lt_ws, ↓reduceIte, h2, h3]
            have hrec := dihRPoly_rec (w.len - x.len - 2) (by omega)
            rw [← h1] at hrec
            exact hrec
    · intro w
      have hrefl : dihedralBruhatLe w w := Or.inl rfl
      simp only [hrefl, ↓reduceIte]
    · intro x w hle hne
      have hxlt : x.len < w.len := by
        rcases hle with rfl | h
        · exact absurd rfl hne
        · exact h
      simp only [hle, ↓reduceIte]
      refine ⟨fun i hi => by
          have hne0 : (i == 0) = false := beq_false_of_ne (by omega)
          simp only [polyOne, hne0, Bool.false_eq_true, ↓reduceIte], ?_⟩
      funext i
      rw [← dihedral_telescope (w.len - x.len) (by omega) i]
      simp only [dihedralIntervalSum, hxlt, ↓reduceDIte, polyAdd]
      have hterm_w : polyMul (dihR m x w) (if dihedralBruhatLe w w then polyOne else polyZero) i =
          dihRPoly (w.len - x.len) i := by
        have hww : dihedralBruhatLe w w := Or.inl rfl
        simp only [hww, ↓reduceIte, polyMul_one_right, dihR, hne, hxlt]
      rw [hterm_w]
      apply congrArg (fun a => a + dihRPoly (w.len - x.len) i)
      have hsum_eq : ∀ n, n ≤ w.len - x.len - 1 →
          polyFinSum n (fun j => polyAdd (dihRPoly (j + 1)) (dihRPoly (j + 1))) i =
          polyFinSum n (fun j =>
            if hk : x.len + 1 + j < m then
              polyAdd
                (polyMul (dihR m x ⟨x.len + 1 + j, false, by omega, fun h => by omega, fun h => by omega⟩)
                  (if dihedralBruhatLe ⟨x.len + 1 + j, false, by omega, fun h => by omega, fun h => by omega⟩ w
                   then polyOne else polyZero))
                (polyMul (dihR m x ⟨x.len + 1 + j, true, by omega, fun h => by omega, fun h => by omega⟩)
                  (if dihedralBruhatLe ⟨x.len + 1 + j, true, by omega, fun h => by omega, fun h => by omega⟩ w
                   then polyOne else polyZero))
            else polyZero) i := by
        intro n hn
        induction n with
        | zero => rfl
        | succ n ihn =>
          simp only [polyFinSum, polyAdd]
          rw [ihn (Nat.le_of_succ_le hn)]
          have hwle := w.len_le
          have hkm : x.len + 1 + n < m := by omega
          simp only [hkm, ↓reduceDIte]
          have hle_f : dihedralBruhatLe
              ⟨x.len + 1 + n, false, by omega, fun h => by omega, fun h => by omega⟩ w :=
            Or.inr (by dsimp only; omega)
          have hle_t : dihedralBruhatLe
              ⟨x.len + 1 + n, true, by omega, fun h => by omega, fun h => by omega⟩ w :=
            Or.inr (by dsimp only; omega)
          have hne_f : x ≠ ⟨x.len + 1 + n, false, by omega, fun h => by omega, fun h => by omega⟩ := by
            intro h; have := congrArg DihedralElem.len h; dsimp only at this; omega
          have hne_t : x ≠ ⟨x.len + 1 + n, true, by omega, fun h => by omega, fun h => by omega⟩ := by
            intro h; have := congrArg DihedralElem.len h; dsimp only at this; omega
          have hlt_n : x.len < x.len + 1 + n := by omega
          have hsub_n : x.len + 1 + n - x.len = n + 1 := by omega
          simp only [hle_f, hle_t, ↓reduceIte, polyMul_one_right, dihR, hne_f, hne_t, hlt_n, hsub_n]
          rfl
      exact hsum_eq (w.len - x.len - 1) (Nat.le_refl _)
    · intro x w hle
      simp only [hle, ↓reduceIte]
      refine ⟨trivial, fun i => ?_⟩
      cases i with
      | zero => decide
      | succ n =>
        have hb : (n + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero n)
        simp only [polyOne, hb, Bool.false_eq_true, ↓reduceIte]
        exact Int.le_refl 0
    · intro x y w hxy hyw
      have hxw : dihedralBruhatLe x w := by
        rcases hxy with rfl | h1
        · exact hyw
        · rcases hyw with rfl | h2
          · exact Or.inr h1
          · exact Or.inr (Nat.lt_trans h1 h2)
      simp only [hyw, hxw, ↓reduceIte]
      intro i
      exact Int.le_refl _
  · refine ⟨fun x w => v7Get (s4RVec x w), fun x w => v7Get (s4PVec x w),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x w hf
      dsimp only
      rw [s4R_false_v7 x w hf]
      funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => rfl
    · intro w
      dsimp only
      rw [s4R_diag_v7 w]
      funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => rfl
    · intro x w k xs ws hle hne hxs hws hdown
      dsimp only
      have hxseq : xs = s4MulGen x k := s4MulGen_unique x xs k hxs
      have hwseq : ws = s4MulGen w k := s4MulGen_unique w ws k hws
      subst hxseq; subst hwseq
      have hrec := s4R_rec_v7 x w k hle hne hdown
      have hlt6 : s4Len (s4MulGen w k) < 6 := by
        have := s4Len_le_six w; omega
      by_cases hxd : s4Len (s4MulGen x k) < s4Len x
      · simp only [hxd, ↓reduceIte] at hrec ⊢
        rw [hrec]
      · simp only [hxd, ↓reduceIte] at hrec ⊢
        rw [hrec]
        funext i
        rw [v7Get_add, v7Get_mulQ _ (s4R_deg_lt_six _ _ hlt6),
          v7Get_mulQSubOne _ (s4R_deg_lt_six _ _ hlt6)]
        rfl
    · intro w
      dsimp only
      have hww : s4BruhatLe w w = true := by
        have : ∀ u : Fin 24, s4BruhatLe u u = true := by decide
        exact this w
      have hnt : s4IsNontriv w w = false := by
        have : ∀ u : Fin 24, s4IsNontriv u u = false := by decide
        exact this w
      simp only [s4PVec, hww, hnt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | _ + 7 => rfl
    · intro x w hle hne
      dsimp only
      constructor
      · intro i hi
        simp only [s4PVec, hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hnt : s4IsNontriv x w = true
        · simp only [hnt, ↓reduceIte]
          have h1 : 1 ≤ (s4Len w - s4Len x - 1) / 2 := s4P_deg_ok x w hle hne hnt
          match i, hi with
          | 0, _ => omega
          | 1, _ => omega
          | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
          | _ + 7, _ => rfl
        · simp only [hnt]
          match i, hi with
          | 0, _ => omega
          | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
          | _ + 7, _ => rfl
      · funext i
        have hkl := congrArg (fun v => v7Get v i) (s4P_kl_v7 x w hle hne)
        rw [v7Get_sub] at hkl
        have hrev : v7Get (v7Rev (s4Len w - s4Len x) (s4PVec x w)) i =
            polyRev (s4Len w - s4Len x) (v7Get (s4PVec x w)) i := by
          have hdle : s4Len w - s4Len x ≤ 6 := by
            have := s4Len_le_six w; omega
          simp only [polyRev, v7Rev]
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
          | n + 7 =>
            have hgt : ¬ n + 7 ≤ s4Len w - s4Len x := by omega
            simp only [hgt, ↓reduceIte]
            rfl
        rw [hrev] at hkl
        simp only [polySub]
        rw [hkl]
        have hsum_eq : ∀ n, n ≤ 24 →
            v7Get (s4IntervalSumV7.go x w n) i =
            polyFinSum n (fun m =>
              if h : m < 24 then
                let z : Fin 24 := ⟨m, h⟩
                if z ≠ x ∧ s4BruhatLe x z = true ∧ s4BruhatLe z w = true then
                  polyMul (v7Get (s4RVec x z)) (v7Get (s4PVec z w))
                else polyZero
              else polyZero) i := by
          intro n hn
          induction n with
          | zero =>
            simp only [s4IntervalSumV7.go, polyFinSum, polyZero]
            match i with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
            | _ + 7 => rfl
          | succ n ihn =>
            simp only [s4IntervalSumV7.go, polyFinSum, polyAdd]
            have hlt24 : n < 24 := by omega
            simp only [hlt24, ↓reduceDIte]
            rw [← ihn (Nat.le_of_succ_le hn)]
            by_cases hcond : (⟨n, hlt24⟩ : Fin 24) ≠ x ∧ s4BruhatLe x ⟨n, hlt24⟩ = true ∧ s4BruhatLe ⟨n, hlt24⟩ w = true
            · have hcondb : ((⟨n, hlt24⟩ : Fin 24) != x && s4BruhatLe x ⟨n, hlt24⟩ && s4BruhatLe ⟨n, hlt24⟩ w) = true := by
                have hne' : ((⟨n, hlt24⟩ : Fin 24) != x) = true := bne_iff_ne.mpr hcond.1
                simp only [hne', hcond.2.1, hcond.2.2, Bool.and_self]
              rw [if_pos hcondb, if_pos hcond, v7Get_add]
              apply congrArg (Int.add _)
              simp only [s4RPProd, s4PVec, hcond.2.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hnt : s4IsNontriv ⟨n, hlt24⟩ w = true
              · simp only [hnt, ↓reduceIte]
                have h6 : (s4RVec x ⟨n, hlt24⟩).c6 = 0 :=
                  s4RP_top_zero x ⟨n, hlt24⟩ w hcond.1 hcond.2.1 hcond.2.2 hnt
                have hv : v7Get v7OnePlusQ = polyAdd polyOne polyQ := by
                  funext j
                  match j with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
                  | _ + 7 => rfl
                rw [hv]
                exact v7Get_mulOnePlusQ (s4RVec x ⟨n, hlt24⟩) h6 i
              · have hntf : s4IsNontriv ⟨n, hlt24⟩ w = false := Bool.eq_false_iff.mpr hnt
                simp only [hntf, Bool.false_eq_true, ↓reduceIte]
                have hv : v7Get v7One = polyOne := by
                  funext j
                  match j with
                  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
                  | _ + 7 => rfl
                rw [hv, polyMul_one_right]
            · have hcondb : ((⟨n, hlt24⟩ : Fin 24) != x && s4BruhatLe x ⟨n, hlt24⟩ && s4BruhatLe ⟨n, hlt24⟩ w) = false := by
                cases h1 : ((⟨n, hlt24⟩ : Fin 24) != x) with
                | false => rfl
                | true =>
                  cases h2 : s4BruhatLe x ⟨n, hlt24⟩ with
                  | false => rfl
                  | true =>
                    cases h3 : s4BruhatLe ⟨n, hlt24⟩ w with
                    | false => rfl
                    | true => exact absurd ⟨bne_iff_ne.mp h1, h2, h3⟩ hcond
              simp only [hcond, hcondb, Bool.false_eq_true, ↓reduceIte, polyZero, Int.add_zero]
        exact hsum_eq 24 (Nat.le_refl 24)
    · intro x w hle i
      dsimp only
      simp only [s4PVec, hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hnt : s4IsNontriv x w = true
      · simp only [hnt, ↓reduceIte]
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
        | _ + 7 => exact Int.le_refl 0
      · have hntf : s4IsNontriv x w = false := Bool.eq_false_iff.mpr hnt
        simp only [hntf, Bool.false_eq_true, ↓reduceIte]
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
        | _ + 7 => exact Int.le_refl 0
    · intro x y w hxy hyw i
      dsimp only
      have ⟨himp, hxw⟩ := s4P_mono_bool x y w hxy hyw
      simp only [s4PVec, hyw, hxw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hnty : s4IsNontriv y w = true
      · have hntx := himp hnty
        simp only [hnty, hntx, ↓reduceIte]
        exact Int.le_refl _
      · simp only [hnty]
        by_cases hntx : s4IsNontriv x w = true
        · simp only [hntx, ↓reduceIte]
          match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
          | _ + 7 => exact Int.le_refl 0
        · simp only [hntx]
          exact Int.le_refl _
    · funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
      | _ + 7 => rfl
    · funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
      | _ + 7 => rfl
    · funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
      | _ + 7 => rfl
