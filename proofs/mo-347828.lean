import OMAStatements.S_mo_347828

namespace OMA.S_mo_347828

/-! ### Part 1: Cochain Complex Cohomology & Shift Lemmas -/

private theorem hasZeroCohomology_shift (C : IntCochainComplex) (s k : Int) :
    HasZeroCohomology (shiftComplex C s) k ↔ HasZeroCohomology C (s + k) := by
  constructor
  · intro h m hm x hx
    have hms : s + (m - s) = m := by omega
    have hm' : (m - s) + 1 = k := by omega
    have hx' : (shiftComplex C s).d k x = ((shiftComplex C s).obj (k + 1)).zero := by
      change (Int.add_assoc s k 1) ▸ C.d (s + k) x = (C.obj (s + (k + 1))).zero
      rw [hx]
      have h0 : ∀ {a b : Int} (e : a = b), e ▸ (C.obj a).zero = (C.obj b).zero := by
        intro _ _ e; cases e; rfl
      exact h0 (Int.add_assoc s k 1)
    rcases h (m - s) hm' x hx' with ⟨y, hy⟩
    refine ⟨hms ▸ y, ?_⟩
    have htr : ∀ {a b c : Int} (e1 : a + 1 = b) (e2 : b = c) (e3 : a + 1 = c)
        (u : (C.obj a).carrier),
        e2 ▸ (e1 ▸ C.d a u) = e3 ▸ C.d a u := by
      intro _ _ _ e1 e2 e3 _; cases e1; cases e2; rfl
    have hgen : ∀ {a b c : Int} (e1 : a = b) (e2 : a + 1 = c) (e3 : b + 1 = c)
        (u : (C.obj a).carrier),
        e3 ▸ C.d b (e1 ▸ u) = e2 ▸ C.d a u := by
      intro _ _ _ e1 e2 e3 _; cases e1; rfl
    have hdep : ∀ {u v : Int} (e : u = v) (z : (C.obj (s + u)).carrier),
        ((congrArg (s + ·) e) ▸ z : (C.obj (s + v)).carrier) =
          (e ▸ (z : ((shiftComplex C s).obj u).carrier) : ((shiftComplex C s).obj v).carrier) := by
      intro _ _ e _; cases e; rfl
    have hEq : s + (m - s) + 1 = s + k := by omega
    have h1 := hgen hms hEq hm y
    have h2 := htr (Int.add_assoc s (m - s) 1) (congrArg (s + ·) hm') hEq y
    have h3 := hdep hm' ((shiftComplex C s).d (m - s) y)
    exact Eq.trans h1 (Eq.trans h2.symm (Eq.trans h3 hy))
  · intro h m hm x hx
    subst hm
    have hx' : C.d (s + (m + 1)) x = (C.obj ((s + (m + 1)) + 1)).zero := by
      change (Int.add_assoc s (m + 1) 1) ▸ C.d (s + (m + 1)) x =
        (C.obj (s + (m + 1 + 1))).zero at hx
      have h0 : ∀ {a b : Int} (e : a = b) (z : (C.obj a).carrier),
          e ▸ z = (C.obj b).zero → z = (C.obj a).zero := by
        intro _ _ e _ hz; cases e; exact hz
      exact h0 (Int.add_assoc s (m + 1) 1) _ hx
    rcases h (s + m) (Int.add_assoc s m 1) x hx' with ⟨y, hy⟩
    exact ⟨y, hy⟩

private theorem hasNonzeroCohomology_shift (C : IntCochainComplex) (s k : Int) :
    HasNonzeroCohomology (shiftComplex C s) k ↔ HasNonzeroCohomology C (s + k) := by
  simp only [HasNonzeroCohomology, hasZeroCohomology_shift]

private theorem ptComplex_nonzero_zero : HasNonzeroCohomology ptComplex 0 := by
  intro h
  rcases h (-1) (by omega) (1 : Int) rfl with ⟨y, hy⟩
  change (0 : Int) = (1 : Int) at hy
  omega

private theorem ptComplex_zero_ne (k : Int) (hk : k ≠ 0) : HasZeroCohomology ptComplex k := by
  intro m hm x _
  refine ⟨(ptComplex.obj m).zero, ?_⟩
  subst hm
  have hobj : ptComplex.obj (m + 1) = TrivialAb := by
    change (if m + 1 = 0 then ZAb else TrivialAb) = TrivialAb
    simp only [hk, if_false]
  have hsub : ∀ {G : AbGroupData}, G = TrivialAb → ∀ a b : G.carrier, a = b := by
    intro G e a b; cases e; cases a; cases b; rfl
  exact hsub hobj _ _

private theorem sphereComplex_nonzero (n : Nat) (k : Int) (hk : k = 0 ∨ k = (n : Int)) :
    HasNonzeroCohomology (sphereComplex n) k := by
  intro h
  have hobj : (sphereComplex n).obj k = ZAb := by
    change (if k = 0 ∨ k = (n : Int) then ZAb else TrivialAb) = ZAb
    simp only [hk, if_true]
  let oneK : ((sphereComplex n).obj k).carrier := hobj.symm ▸ (1 : Int)
  have hcocyc : (sphereComplex n).d k oneK = ((sphereComplex n).obj (k + 1)).zero := rfl
  rcases h (k - 1) (by omega) oneK hcocyc with ⟨y, hy⟩
  have hzero : ((by omega : (k - 1) + 1 = k) ▸ (sphereComplex n).d (k - 1) y) =
      ((sphereComplex n).obj k).zero := by
    change ((by omega : (k - 1) + 1 = k) ▸ ((sphereComplex n).obj ((k - 1) + 1)).zero) =
      ((sphereComplex n).obj k).zero
    have h0 : ∀ {a b : Int} (e : a = b),
        e ▸ ((sphereComplex n).obj a).zero = ((sphereComplex n).obj b).zero := by
      intro _ _ e; cases e; rfl
    exact h0 (by omega)
  rw [hzero] at hy
  have h01 : (0 : Int) = (1 : Int) := by
    have hcast : ∀ {G : AbGroupData} (e : G = ZAb),
        G.zero = e.symm ▸ (1 : Int) → (0 : Int) = (1 : Int) := by
      intro G e he; cases e; exact he
    exact hcast hobj hy
  omega

private theorem part1_r1_perverse : IsPerverseAtPoint (shiftComplex nearby1Stalk (-1)) := by
  constructor
  · rw [hasNonzeroCohomology_shift, nearby1Stalk, hasNonzeroCohomology_shift]
    have h0 : (1 : Int) + (-1 + 0) = 0 := by omega
    rw [h0]
    exact ptComplex_nonzero_zero
  · intro k hk
    rw [hasZeroCohomology_shift, nearby1Stalk, hasZeroCohomology_shift]
    have hne : (1 : Int) + (-1 + k) ≠ 0 := by omega
    exact ptComplex_zero_ne _ hne

private theorem part1_higher_fails (r : Nat) (hr : 2 ≤ r) :
    HasNonzeroCohomology (naiveNearbyStalk r) (-(r : Int)) ∧
    HasNonzeroCohomology (naiveNearbyStalk r) ((r : Int) - 1) ∧
    ((r : Int) - 1) - (-(r : Int)) ≥ 3 ∧
    ∀ s : Int, ¬ IsPerverseAtPoint (shiftComplex (naiveNearbyStalk r) s) := by
  have hlow : HasNonzeroCohomology (naiveNearbyStalk r) (-(r : Int)) := by
    rw [naiveNearbyStalk, hasNonzeroCohomology_shift]
    apply sphereComplex_nonzero
    left; omega
  have hhigh : HasNonzeroCohomology (naiveNearbyStalk r) ((r : Int) - 1) := by
    rw [naiveNearbyStalk, hasNonzeroCohomology_shift]
    apply sphereComplex_nonzero
    right; omega
  refine ⟨hlow, hhigh, by omega, ?_⟩
  intro s ⟨_, hvan⟩
  if hs : s = -(r : Int) then
    have hne : ((r : Int) - 1 - s) ≠ 0 := by omega
    have hz := hvan ((r : Int) - 1 - s) hne
    rw [hasZeroCohomology_shift] at hz
    have heq : s + ((r : Int) - 1 - s) = (r : Int) - 1 := by omega
    rw [heq] at hz
    exact hhigh hz
  else
    have hne : (-(r : Int) - s) ≠ 0 := by omega
    have hz := hvan (-(r : Int) - s) hne
    rw [hasZeroCohomology_shift] at hz
    have heq : s + (-(r : Int) - s) = -(r : Int) := by omega
    rw [heq] at hz
    exact hlow hz

/-! ### Part 2: Alternating Čech Complex on `𝔸^r \ {0}` -/

private theorem countTrueUpTo_le {r : Nat} (mask : Fin r → Bool) :
    ∀ (k : Nat) (hk : k ≤ r), countTrueUpTo mask k hk ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    simp only [countTrueUpTo]
    have ih := countTrueUpTo_le mask k (Nat.le_of_succ_le hk)
    cases mask ⟨k, hk⟩ <;> simp <;> omega

private theorem countTrueUpTo_allTrue {r : Nat} :
    ∀ (k : Nat) (hk : k ≤ r), countTrueUpTo (fun _ : Fin r => true) k hk = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [countTrueUpTo, ite_true, countTrueUpTo_allTrue k (Nat.le_of_succ_le hk)]

private theorem countTrueUpTo_lt_of_false {r : Nat} (mask : Fin r → Bool) (i : Fin r)
    (hi : mask i = false) :
    ∀ (k : Nat) (hk : k ≤ r), i.val < k → countTrueUpTo mask k hk < k
  | 0, _, hlt => by omega
  | k + 1, hk, hlt => by
    simp only [countTrueUpTo]
    if heq : i.val = k then
      have hfin : (⟨k, hk⟩ : Fin r) = i := Fin.ext heq.symm
      rw [hfin, hi]
      have hle := countTrueUpTo_le mask k (Nat.le_of_succ_le hk)
      simp; omega
    else
      have ih := countTrueUpTo_lt_of_false mask i hi k (Nat.le_of_succ_le hk) (by omega)
      cases mask ⟨k, hk⟩ <;> simp <;> omega

private theorem countTrueUpTo_clearBit_le {r : Nat} (mask : Fin r → Bool) (i : Fin r) :
    ∀ (k : Nat) (hk : k ≤ r), k ≤ i.val →
      countTrueUpTo (clearBit mask i) k hk = countTrueUpTo mask k hk
  | 0, _, _ => rfl
  | k + 1, hk, hle => by
    simp only [countTrueUpTo]
    have hne : (⟨k, hk⟩ : Fin r) ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [clearBit, hne, ite_false]
    rw [countTrueUpTo_clearBit_le mask i k (Nat.le_of_succ_le hk) (by omega)]

private theorem countTrueUpTo_clearBit_gt {r : Nat} (mask : Fin r → Bool) (i : Fin r)
    (hi : mask i = true) :
    ∀ (k : Nat) (hk : k ≤ r), i.val < k →
      countTrueUpTo (clearBit mask i) k hk + 1 = countTrueUpTo mask k hk
  | 0, _, hlt => by omega
  | k + 1, hk, hlt => by
    simp only [countTrueUpTo]
    if heq : i.val = k then
      have hfin : (⟨k, hk⟩ : Fin r) = i := Fin.ext heq.symm
      rw [hfin, hi]
      simp only [clearBit, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [countTrueUpTo_clearBit_le mask i k (Nat.le_of_succ_le hk) (by omega)]
    else
      have hne : (⟨k, hk⟩ : Fin r) ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [clearBit, hne, ite_false]
      have ih := countTrueUpTo_clearBit_gt mask i hi k (Nat.le_of_succ_le hk) (by omega)
      cases mask ⟨k, hk⟩ <;> simp <;> omega

private theorem clearBit_comm {r : Nat} (mask : Fin r → Bool) (i j : Fin r) :
    clearBit (clearBit mask i) j = clearBit (clearBit mask j) i := by
  funext t
  simp only [clearBit]
  if ht1 : t = j then
    subst ht1
    if ht2 : t = i then
      subst ht2; simp
    else
      simp [ht2]
  else
    if ht2 : t = i then
      subst ht2; simp [ht1]
    else
      simp [ht1, ht2]

private theorem altSign_succ_add (n : Nat) : altSign (n + 1) + altSign n = 0 := by
  simp only [altSign]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h
  · have h1 : (n + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem sumFinUpTo_zero {r : Nat} (f : Fin r → Int) :
    ∀ (k : Nat) (hk : k ≤ r), (∀ i : Fin r, i.val < k → f i = 0) → sumFinUpTo f k hk = 0
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    simp only [sumFinUpTo]
    rw [sumFinUpTo_zero f k (Nat.le_of_succ_le hk) (fun i hi => h i (by omega)),
        h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    rfl

private theorem sumFinUpTo_congr {r : Nat} (f g : Fin r → Int) :
    ∀ (k : Nat) (hk : k ≤ r), (∀ i : Fin r, i.val < k → f i = g i) →
      sumFinUpTo f k hk = sumFinUpTo g k hk
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    simp only [sumFinUpTo]
    rw [sumFinUpTo_congr f g k (Nat.le_of_succ_le hk) (fun i hi => h i (by omega)),
        h ⟨k, hk⟩ (Nat.lt_succ_self k)]

private theorem sumFinUpTo_add {r : Nat} (f g : Fin r → Int) :
    ∀ (k : Nat) (hk : k ≤ r),
      sumFinUpTo (fun i => f i + g i) k hk = sumFinUpTo f k hk + sumFinUpTo g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumFinUpTo, sumFinUpTo_add f g k (Nat.le_of_succ_le hk)]
    omega

private theorem sumFinUpTo_mul_left {r : Nat} (a : Int) (f : Fin r → Int) :
    ∀ (k : Nat) (hk : k ≤ r), sumFinUpTo (fun i => a * f i) k hk = a * sumFinUpTo f k hk
  | 0, _ => by simp only [sumFinUpTo, Int.mul_zero]
  | k + 1, hk => by
    simp only [sumFinUpTo, sumFinUpTo_mul_left a f k (Nat.le_of_succ_le hk), Int.mul_add]

private theorem sumFinUpTo_antisymm {r : Nat} (F : Fin r → Fin r → Int)
    (hdiag : ∀ i : Fin r, F i i = 0)
    (hanti : ∀ i j : Fin r, F i j + F j i = 0) :
    ∀ (k : Nat) (hk : k ≤ r),
      sumFinUpTo (fun i => sumFinUpTo (fun j => F i j) k hk) k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumFinUpTo]
    have hsplit : sumFinUpTo (fun i => sumFinUpTo (fun j => F i j) k (Nat.le_of_succ_le hk) + F i ⟨k, hk⟩)
        k (Nat.le_of_succ_le hk) =
      sumFinUpTo (fun i => sumFinUpTo (fun j => F i j) k (Nat.le_of_succ_le hk)) k (Nat.le_of_succ_le hk) +
      sumFinUpTo (fun i => F i ⟨k, hk⟩) k (Nat.le_of_succ_le hk) :=
      sumFinUpTo_add _ _ k (Nat.le_of_succ_le hk)
    rw [hsplit, sumFinUpTo_antisymm F hdiag hanti k (Nat.le_of_succ_le hk), hdiag ⟨k, hk⟩]
    have hpair : sumFinUpTo (fun i => F i ⟨k, hk⟩) k (Nat.le_of_succ_le hk) +
        sumFinUpTo (fun j => F ⟨k, hk⟩ j) k (Nat.le_of_succ_le hk) = 0 := by
      rw [← sumFinUpTo_add]
      exact sumFinUpTo_zero _ k (Nat.le_of_succ_le hk) (fun i _ => hanti i ⟨k, hk⟩)
    omega

private theorem cechDiff_preserves {r : Nat} {m : Fin r → Int} {q : Int}
    {c : (Fin r → Bool) → Int} (hc : IsCechCochain r m q c) :
    IsCechCochain r m (q + 1) (cechDiff r c) := by
  intro mask hbad
  simp only [cechDiff]
  apply sumFinUpTo_zero
  intro i _
  cases hmi : mask i with
  | false => simp
  | true =>
    simp only [ite_true]
    have hci : c (clearBit mask i) = 0 := by
      apply hc (clearBit mask i)
      rcases hbad with hsz | hmon
      · left
        have hgt := countTrueUpTo_clearBit_gt mask i hmi r (Nat.le_refl r) i.isLt
        omega
      · right
        intro hsub
        apply hmon
        intro t ht
        have hst := hsub t ht
        simp only [clearBit] at hst
        if hti : t = i then
          subst hti; exact hmi
        else
          simp only [hti, ite_false] at hst
          exact hst
    rw [hci, Int.mul_zero]

private theorem cechDiff_sq {r : Nat} (c : (Fin r → Bool) → Int) (mask : Fin r → Bool) :
    cechDiff r (cechDiff r c) mask = 0 := by
  let F : Fin r → Fin r → Int := fun i j =>
    if mask i then
      if clearBit mask i j then
        altSign (countTrueUpTo mask i.val (Nat.le_of_lt i.isLt)) *
        (altSign (countTrueUpTo (clearBit mask i) j.val (Nat.le_of_lt j.isLt)) *
          c (clearBit (clearBit mask i) j))
      else 0
    else 0
  have hrew : cechDiff r (cechDiff r c) mask =
      sumFinUpTo (fun i => sumFinUpTo (fun j => F i j) r (Nat.le_refl r)) r (Nat.le_refl r) := by
    simp only [cechDiff]
    apply sumFinUpTo_congr
    intro i _
    cases hmi : mask i with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      symm
      exact sumFinUpTo_zero _ r (Nat.le_refl r) (fun j _ => by simp only [F, hmi, Bool.false_eq_true, ite_false])
    | true =>
      simp only [ite_true]
      rw [← sumFinUpTo_mul_left]
      apply sumFinUpTo_congr
      intro j _
      cases hcb : clearBit mask i j with
      | false =>
        dsimp only [F]
        rw [hmi, hcb]
        exact Int.mul_zero _
      | true =>
        dsimp only [F]
        rw [hmi, hcb]
        rfl
  rw [hrew]
  apply sumFinUpTo_antisymm F
  · intro i
    simp only [F, clearBit, ite_true]
    cases mask i <;> rfl
  · intro i j
    cases hmi : mask i with
    | false =>
      have hcb : clearBit mask j i = false := by
        simp only [clearBit]
        if hij : i = j then simp [hij] else simp [hij, hmi]
      simp only [F, hmi, hcb]
      cases mask j <;> rfl
    | true =>
      cases hmj : mask j with
      | false =>
        have hcb : clearBit mask i j = false := by
          simp only [clearBit]
          if hji : j = i then simp [hji] else simp [hji, hmj]
        simp only [F, hmi, hmj, hcb, ite_true]; rfl
      | true =>
        if hij : i = j then
          subst hij
          simp only [F, hmi, clearBit, ite_true]; rfl
        else
          have hji : j ≠ i := fun h => hij h.symm
          have hcb1 : clearBit mask i j = true := by simp [clearBit, hji, hmj]
          have hcb2 : clearBit mask j i = true := by simp [clearBit, hij, hmi]
          simp only [F, hmi, hmj, hcb1, hcb2, ite_true]
          rw [clearBit_comm mask i j]
          have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
          if hlt : i.val < j.val then
            have hr1 : countTrueUpTo (clearBit mask j) i.val (Nat.le_of_lt i.isLt) =
                countTrueUpTo mask i.val (Nat.le_of_lt i.isLt) :=
              countTrueUpTo_clearBit_le mask j i.val (Nat.le_of_lt i.isLt) (by omega)
            have hr2 : countTrueUpTo (clearBit mask i) j.val (Nat.le_of_lt j.isLt) + 1 =
                countTrueUpTo mask j.val (Nat.le_of_lt j.isLt) :=
              countTrueUpTo_clearBit_gt mask i hmi j.val (Nat.le_of_lt j.isLt) hlt
            rw [hr1, ← hr2]
            have hfac : ∀ (a v : Int) (b : Nat),
                a * (altSign b * v) + altSign (b + 1) * (a * v) = 0 := by
              intro a v b
              have hsign := altSign_succ_add b
              have h1 : a * (altSign b * v) + altSign (b + 1) * (a * v) =
                  a * ((altSign (b + 1) + altSign b) * v) := by
                rw [Int.add_mul, Int.mul_add, Int.mul_left_comm a (altSign (b + 1)) v, Int.add_comm]
              rw [h1, hsign, Int.zero_mul, Int.mul_zero]
            exact hfac _ _ _
          else
            have hgt : j.val < i.val := by omega
            have hr1 : countTrueUpTo (clearBit mask i) j.val (Nat.le_of_lt j.isLt) =
                countTrueUpTo mask j.val (Nat.le_of_lt j.isLt) :=
              countTrueUpTo_clearBit_le mask i j.val (Nat.le_of_lt j.isLt) (by omega)
            have hr2 : countTrueUpTo (clearBit mask j) i.val (Nat.le_of_lt i.isLt) + 1 =
                countTrueUpTo mask i.val (Nat.le_of_lt i.isLt) :=
              countTrueUpTo_clearBit_gt mask j hmj i.val (Nat.le_of_lt i.isLt) hgt
            rw [hr1, ← hr2]
            have hfac : ∀ (b v : Int) (a : Nat),
                altSign (a + 1) * (b * v) + b * (altSign a * v) = 0 := by
              intro b v a
              have hsign := altSign_succ_add a
              have h1 : altSign (a + 1) * (b * v) + b * (altSign a * v) =
                  b * ((altSign (a + 1) + altSign a) * v) := by
                rw [Int.add_mul, Int.mul_add, Int.mul_left_comm b (altSign (a + 1)) v]
              rw [h1, hsign, Int.zero_mul, Int.mul_zero]
            exact hfac _ _ _

private theorem part2_r1_affine (m : Fin 1 → Int) (q : Int) (hq : 1 ≤ q)
    (c : (Fin 1 → Bool) → Int) (hc : IsCechCochain 1 m q c) (mask : Fin 1 → Bool) :
    c mask = 0 := by
  apply hc mask
  left
  have hle := countTrueUpTo_le mask 1 (Nat.le_refl 1)
  omega

private theorem part2_higher_non_affine (r : Nat) (_ : 2 ≤ r) :
    ∃ c : (Fin r → Bool) → Int,
      IsCechCochain r (fun _ => -1) ((r : Int) - 1) c ∧
      (∀ mask : Fin r → Bool, cechDiff r c mask = 0) ∧
      (∀ b : (Fin r → Bool) → Int,
        IsCechCochain r (fun _ => -1) ((r : Int) - 2) b →
        ∃ mask : Fin r → Bool, cechDiff r b mask ≠ c mask) := by
  let cTop : (Fin r → Bool) → Int := fun mask =>
    if countTrueUpTo mask r (Nat.le_refl r) = r then 1 else 0
  refine ⟨cTop, ?_, ?_, ?_⟩
  · intro mask hbad
    simp only [cTop]
    rcases hbad with hsz | hmon
    · have hne : countTrueUpTo mask r (Nat.le_refl r) ≠ r := by omega
      simp [hne]
    · have hne : countTrueUpTo mask r (Nat.le_refl r) ≠ r := by
        intro heq
        apply hmon
        intro i _
        cases hmi : mask i with
        | true => rfl
        | false =>
          have hlt := countTrueUpTo_lt_of_false mask i hmi r (Nat.le_refl r) i.isLt
          omega
      simp [hne]
  · intro mask
    simp only [cechDiff]
    apply sumFinUpTo_zero
    intro i _
    cases hmi : mask i with
    | false => simp
    | true =>
      simp only [ite_true, cTop]
      have hgt := countTrueUpTo_clearBit_gt mask i hmi r (Nat.le_refl r) i.isLt
      have hle := countTrueUpTo_le mask r (Nat.le_refl r)
      have hne : countTrueUpTo (clearBit mask i) r (Nat.le_refl r) ≠ r := by omega
      simp [hne]
  · intro b hb
    refine ⟨fun _ => true, ?_⟩
    have hctop : cTop (fun _ => true) = 1 := by
      simp only [cTop, countTrueUpTo_allTrue, ite_true]
    have hdb : cechDiff r b (fun _ => true) = 0 := by
      simp only [cechDiff]
      apply sumFinUpTo_zero
      intro i _
      simp only [ite_true]
      have hbi : b (clearBit (fun _ => true) i) = 0 := by
        apply hb
        right
        intro hmon
        have hfalse := hmon i (by decide : (-1 : Int) < 0)
        simp [clearBit] at hfalse
      rw [hbi, Int.mul_zero]
    rw [hdb, hctop]
    omega

/-! ### Part 3 & Part 4: Monodromy, CW 2-Skeleton & Blow-Up `Bl_0(𝔸^r) → 𝔸^r` -/

private theorem part4_blowup_nonzero (r : Nat) (x : Fin r → Int) (hnz : NonZeroVec r x) :
    (∃ p : BlowUpPoint r, p.base = x) ∧
    (∀ p q : BlowUpPoint r, p.base = x → q.base = x → Collinear r p.dir q.dir) := by
  constructor
  · exact ⟨⟨x, x, hnz, fun i j => Int.mul_comm (x i) (x j)⟩, rfl⟩
  · intro p q hp hq i j
    rcases hnz with ⟨k, hxk⟩
    have hp' : ∀ a b : Fin r, x a * p.dir b = x b * p.dir a := by
      intro a b; have := p.incident a b; rw [hp] at this; exact this
    have hq' : ∀ a b : Fin r, x a * q.dir b = x b * q.dir a := by
      intro a b; have := q.incident a b; rw [hq] at this; exact this
    have hmul : x k * (p.dir i * q.dir j) = x k * (p.dir j * q.dir i) := by
      calc x k * (p.dir i * q.dir j)
          = (x k * p.dir i) * q.dir j := (Int.mul_assoc _ _ _).symm
        _ = (x i * p.dir k) * q.dir j := by rw [hp' k i]
        _ = p.dir k * (x i * q.dir j) := by rw [Int.mul_comm (x i) (p.dir k), Int.mul_assoc]
        _ = p.dir k * (x j * q.dir i) := by rw [hq' i j]
        _ = (x j * p.dir k) * q.dir i := by rw [← Int.mul_assoc, Int.mul_comm (p.dir k) (x j)]
        _ = (x k * p.dir j) * q.dir i := by rw [← hp' k j]
        _ = x k * (p.dir j * q.dir i) := Int.mul_assoc _ _ _
    exact Int.eq_of_mul_eq_mul_left hxk hmul

private theorem part4_blowup_higher (r : Nat) (hr : 2 ≤ r) :
    ∃ p0 p1 : BlowUpPoint r,
      p0.base = (fun _ => 0) ∧ p1.base = (fun _ => 0) ∧
      (∀ t : Int, t ≠ 0 → ∀ q : BlowUpPoint r, q.base = (fun i => t * p0.dir i) → Collinear r q.dir p0.dir) ∧
      (∀ t : Int, t ≠ 0 → ∀ q : BlowUpPoint r, q.base = (fun i => t * p1.dir i) → Collinear r q.dir p1.dir) ∧
      ¬ Collinear r p0.dir p1.dir := by
  let e0 : Fin r → Int := fun i => if i.val = 0 then 1 else 0
  let e1 : Fin r → Int := fun i => if i.val = 1 then 1 else 0
  let p0 : BlowUpPoint r :=
    { base := fun _ => 0
      dir := e0
      dir_nz := ⟨⟨0, by omega⟩, by simp [e0]⟩
      incident := fun _ _ => by simp }
  let p1 : BlowUpPoint r :=
    { base := fun _ => 0
      dir := e1
      dir_nz := ⟨⟨1, by omega⟩, by simp [e1]⟩
      incident := fun _ _ => by simp }
  refine ⟨p0, p1, rfl, rfl, ?_, ?_, ?_⟩
  · intro t ht q hq i j
    have hinc := q.incident j i
    rw [hq] at hinc
    have hmul : t * (q.dir i * e0 j) = t * (q.dir j * e0 i) := by
      calc t * (q.dir i * e0 j) = (t * e0 j) * q.dir i := by
            rw [Int.mul_comm (q.dir i) (e0 j), Int.mul_assoc]
        _ = (t * e0 i) * q.dir j := hinc
        _ = t * (q.dir j * e0 i) := by
            rw [Int.mul_assoc, Int.mul_comm (e0 i) (q.dir j)]
    exact Int.eq_of_mul_eq_mul_left ht hmul
  · intro t ht q hq i j
    have hinc := q.incident j i
    rw [hq] at hinc
    have hmul : t * (q.dir i * e1 j) = t * (q.dir j * e1 i) := by
      calc t * (q.dir i * e1 j) = (t * e1 j) * q.dir i := by
            rw [Int.mul_comm (q.dir i) (e1 j), Int.mul_assoc]
        _ = (t * e1 i) * q.dir j := hinc
        _ = t * (q.dir j * e1 i) := by
            rw [Int.mul_assoc, Int.mul_comm (e1 i) (q.dir j)]
    exact Int.eq_of_mul_eq_mul_left ht hmul
  · intro hcol
    have h01 := hcol ⟨0, by omega⟩ ⟨1, by omega⟩
    simp [p0, p1, e0, e1] at h01

end OMA.S_mo_347828

theorem OMA.solution : type_of% @OMA.S_mo_347828.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_347828.part1_r1_perverse
  · exact OMA.S_mo_347828.part1_higher_fails
  · intro _ _ _ _ hc
    exact ⟨OMA.S_mo_347828.cechDiff_preserves hc, OMA.S_mo_347828.cechDiff_sq _⟩
  · exact OMA.S_mo_347828.part2_r1_affine
  · exact OMA.S_mo_347828.part2_higher_non_affine
  · exact ⟨fun a b x => by simp only [OMA.S_mo_347828.deckAction1]; omega,
           fun n x h => by simp only [OMA.S_mo_347828.deckAction1] at h; omega⟩
  · intro r d hr hd; rcases hd with rfl | rfl <;> omega
  · exact OMA.S_mo_347828.part4_blowup_nonzero
  · intro p q _ _ i j
    have hij : i = j := Fin.ext (by omega)
    subst hij
    rfl
  · exact OMA.S_mo_347828.part4_blowup_higher
