import OMAStatements.S_mo_450345

open OMA.S_mo_450345

private theorem lBar_lBar (f : Laurent) : lBar (lBar f) = f := by
  funext k
  simp only [lBar, Int.neg_neg]

private theorem lBar_lOne : lBar lOne = lOne := by
  funext k
  simp only [lBar, lOne]
  by_cases hk : k = 0
  · subst hk
    rfl
  · have hnk : -k ≠ 0 := by omega
    rw [if_neg hnk, if_neg hk]

private theorem lBar_lShift (d : Int) (f : Laurent) :
    lBar (lShift d f) = lShift (-d) (lBar f) := by
  funext k
  simp only [lBar, lShift]
  apply congrArg f
  omega

private theorem isNegDeg_lZero : isNegDeg lZero := by
  intro _ _
  rfl

private theorem isNegDeg_lAdd {f g : Laurent} (hf : isNegDeg f) (hg : isNegDeg g) :
    isNegDeg (lAdd f g) := by
  intro k hk
  simp only [lAdd, hf k hk, hg k hk]
  rfl

private theorem isNegDeg_lNeg {f : Laurent} (hf : isNegDeg f) :
    isNegDeg (lNeg f) := by
  intro k hk
  simp only [lNeg, hf k hk]
  rfl

private theorem isNegDeg_lSub {f g : Laurent} (hf : isNegDeg f) (hg : isNegDeg g) :
    isNegDeg (lSub f g) :=
  isNegDeg_lAdd hf (isNegDeg_lNeg hg)

private theorem isNegDeg_lShift {d : Int} {f : Laurent} (hd : d ≤ 0) (hf : isNegDeg f) :
    isNegDeg (lShift d f) := by
  intro k hk
  simp only [lShift]
  exact hf (k - d) (by omega)

private theorem eq_lZero_of_isBarInv_isNegDeg {f : Laurent}
    (hbar : isBarInv f) (hneg : isNegDeg f) : f = lZero := by
  funext k
  change f k = 0
  by_cases hk : 0 ≤ k
  · exact hneg k hk
  · have hnk : 0 ≤ -k := by omega
    have hfk : f k = f (-k) := (congrFun hbar k).symm
    rw [hfk]
    exact hneg (-k) hnk

private theorem lSub_self (f : Laurent) : lSub f f = lZero := by
  funext k
  simp only [lSub, lAdd, lNeg, lZero]
  omega

private theorem eq_of_lSub_eq_lZero {f g : Laurent} (h : lSub f g = lZero) : f = g := by
  funext k
  have hk : f k + -(g k) = 0 := congrFun h k
  omega

private theorem upperTriBar_vanish
    (barM : (Nat → Laurent) → (Nat → Laurent)) (n : Nat) (x : Nat → Laurent)
    (htri : isUpperTriBar barM)
    (hfix : barM x = x)
    (hsupp : ∀ j, n ≤ j → x j = lZero)
    (hneg : ∀ j, isNegDeg (x j)) :
    ∀ j, x j = lZero := by
  induction n with
  | zero =>
    intro j
    exact hsupp j (Nat.zero_le j)
  | succ m ih =>
    have hxm : x m = lZero := by
      have hbar_m : barM x m = lBar (x m) :=
        htri.2 x m (fun j hj => hsupp j (by omega))
      have hfix_m : barM x m = x m := congrFun hfix m
      have hinv_m : isBarInv (x m) := hbar_m.symm.trans hfix_m
      exact eq_lZero_of_isBarInv_isNegDeg hinv_m (hneg m)
    apply ih
    intro j hj
    by_cases hjm : j = m
    · subst hjm
      exact hxm
    · exact hsupp j (by omega)

private theorem canonical_unique
    (barM : (Nat → Laurent) → (Nat → Laurent)) (i : Nat) (b1 b2 : Nat → Laurent)
    (htri : isUpperTriBar barM)
    (hb1 : isCanonicalAt barM i b1)
    (hb2 : isCanonicalAt barM i b2) :
    ∀ j, b1 j = b2 j := by
  have hfix : barM (vSub b1 b2) = vSub b1 b2 := by
    rw [htri.1 b1 b2, hb1.1, hb2.1]
  have hsupp : ∀ j, i + 1 ≤ j → vSub b1 b2 j = lZero := by
    intro j hj
    have h1 : b1 j = lZero := hb1.2.2.1 j (by omega)
    have h2 : b2 j = lZero := hb2.2.2.1 j (by omega)
    simp only [vSub, h1, h2, lSub_self]
  have hneg : ∀ j, isNegDeg (vSub b1 b2 j) := by
    intro j
    by_cases hlt : j < i
    · exact isNegDeg_lSub (hb1.2.2.2 j hlt) (hb2.2.2.2 j hlt)
    · by_cases heq : j = i
      · subst heq
        simp only [vSub, hb1.2.1, hb2.2.1, lSub_self]
        exact isNegDeg_lZero
      · have hgt : i < j := by omega
        simp only [vSub, hb1.2.2.1 j hgt, hb2.2.2.1 j hgt, lSub_self]
        exact isNegDeg_lZero
  have hzero : ∀ j, vSub b1 b2 j = lZero :=
    upperTriBar_vanish barM (i + 1) (vSub b1 b2) htri hfix hsupp hneg
  intro j
  exact eq_of_lSub_eq_lZero (hzero j)

private theorem barSL2_invol (x : Laurent × Laurent) : barSL2 (barSL2 x) = x := by
  cases x with
  | mk x1 x2 =>
    apply Prod.ext
    · funext k
      simp only [barSL2, lAdd, lSub, lNeg, lShift, lBar]
      have h1 : -(-k) = k := by omega
      have h2 : -(-k - -1) = k - 1 := by omega
      have h3 : -(-k - 1) = k + 1 := by omega
      have h4 : -(-(k - -1)) = k + 1 := by omega
      have h5 : -(-(k - 1)) = k - 1 := by omega
      rw [h1, h2, h3, h4, h5]
      omega
    · exact lBar_lBar x2

private theorem barSL2_c0 : barSL2 (lOne, lZero) = (lOne, lZero) := by
  apply Prod.ext
  · funext k
    simp only [barSL2, lAdd, lSub, lNeg, lShift, lBar, lZero]
    have h1 : lOne (-k) = lOne k := congrFun lBar_lOne k
    rw [h1]
    omega
  · funext k
    rfl

private theorem barSL2_c1 : barSL2 (lShift (-1) lOne, lOne) = (lShift (-1) lOne, lOne) := by
  apply Prod.ext
  · funext k
    simp only [barSL2, lAdd, lSub, lNeg, lShift, lBar]
    have h1 : -k - -1 = -(k - 1) := by omega
    have h2 : -(k - -1) = -(k + 1) := by omega
    have h3 : k - -1 = k + 1 := by omega
    have h4 : lOne (-(k + 1)) = lOne (k + 1) := congrFun lBar_lOne (k + 1)
    rw [h1, h2, h3, h4]
    omega
  · exact lBar_lOne

private theorem isNegDeg_vInv : isNegDeg (lShift (-1) lOne) := by
  intro k hk
  simp only [lShift, lOne]
  have hne : k - -1 ≠ 0 := by omega
  rw [if_neg hne]

private theorem barSL2_c1_unique (p : Laurent)
    (hneg : isNegDeg p) (hfix : barSL2 (p, lOne) = (p, lOne)) :
    p = lShift (-1) lOne := by
  have hp1 : lAdd (lBar p) (lSub (lShift (-1) (lBar lOne)) (lShift 1 (lBar lOne))) = p :=
    congrArg Prod.fst hfix
  have hc1 : lAdd (lBar (lShift (-1) lOne)) (lSub (lShift (-1) (lBar lOne)) (lShift 1 (lBar lOne))) =
      lShift (-1) lOne :=
    congrArg Prod.fst barSL2_c1
  have hinv : isBarInv (lSub p (lShift (-1) lOne)) := by
    funext k
    have hk1 := congrFun hp1 k
    have hk2 := congrFun hc1 k
    simp only [lAdd, lSub, lNeg, lBar] at hk1 hk2 ⊢
    omega
  have hneg_diff : isNegDeg (lSub p (lShift (-1) lOne)) :=
    isNegDeg_lSub hneg isNegDeg_vInv
  exact eq_of_lSub_eq_lZero (eq_lZero_of_isBarInv_isNegDeg hinv hneg_diff)

theorem OMA.solution : type_of% @OMA.S_mo_450345.main :=
  ⟨⟨lBar_lBar,
    fun _ _ => rfl,
    fun _ => rfl,
    lBar_lOne,
    lBar_lShift,
    isNegDeg_lZero,
    fun _ _ hf hg => isNegDeg_lAdd hf hg,
    fun _ hf => isNegDeg_lNeg hf,
    fun _ _ hd hf => isNegDeg_lShift hd hf,
    fun _ hbar hneg => eq_lZero_of_isBarInv_isNegDeg hbar hneg⟩,
   upperTriBar_vanish,
   canonical_unique,
   ⟨barSL2_invol, barSL2_c0, barSL2_c1, isNegDeg_vInv, barSL2_c1_unique⟩⟩
