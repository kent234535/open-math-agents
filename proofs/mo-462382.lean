import OMAStatements.S_mo_462382

namespace OMA.S_mo_462382

private lemma finSum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change finSum (fun i => f i.castSucc) + f (Fin.last n) =
      finSum (fun i => g i.castSucc) + g (Fin.last n)
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private lemma finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change finSum (fun _ : Fin n => (0 : Rat)) + 0 = 0
    rw [ih, add_zero]

private lemma finSum_add {n : Nat} (f g : Fin n → Rat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => exact (add_zero (0 : Rat)).symm
  | succ n ih =>
    change finSum (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last n) + g (Fin.last n)) =
      (finSum (fun i => f i.castSucc) + f (Fin.last n)) +
      (finSum (fun i => g i.castSucc) + g (Fin.last n))
    rw [ih]
    exact add_add_add_comm _ _ _ _

private lemma finSum_neg {n : Nat} (f : Fin n → Rat) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => exact neg_zero.symm
  | succ n ih =>
    change finSum (fun i => -f i.castSucc) + (-f (Fin.last n)) =
      -(finSum (fun i => f i.castSucc) + f (Fin.last n))
    rw [ih, neg_add]

private lemma finSum_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    change 0 ≤ finSum (fun i => f i.castSucc) + f (Fin.last n)
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))

private lemma finSum_le_finSum {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    change finSum (fun i => f i.castSucc) + f (Fin.last n) ≤
      finSum (fun i => g i.castSucc) + g (Fin.last n)
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

private lemma finSum_eq_zero_iff {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact i.elim0
    · intro _
      rfl
  | succ n ih =>
    change finSum (fun i => f i.castSucc) + f (Fin.last n) = 0 ↔ ∀ i, f i = 0
    have h1 : 0 ≤ finSum (fun i => f i.castSucc) := finSum_nonneg (fun i => h i.castSucc)
    have h2 : 0 ≤ f (Fin.last n) := h (Fin.last n)
    constructor
    · intro hsum i
      have hpair := (add_eq_zero_iff_of_nonneg h1 h2).mp hsum
      by_cases hi : i = Fin.last n
      · rw [hi]
        exact hpair.2
      · have hlt : i.val < n :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun heq => hi (Fin.ext heq))
        have hcast : (⟨i.val, hlt⟩ : Fin n).castSucc = i := Fin.ext rfl
        rw [← hcast]
        exact (ih (fun j => h j.castSucc)).mp hpair.1 ⟨i.val, hlt⟩
    · intro hall
      rw [(ih (fun j => h j.castSucc)).mpr (fun j => hall j.castSucc), hall (Fin.last n), add_zero]

private lemma finSum_lt_of_le_of_lt {n : Nat} {f g : Fin n → Rat}
    (hle : ∀ i, f i ≤ g i) (hlt : ∃ i, f i < g i) : finSum f < finSum g := by
  induction n with
  | zero =>
    rcases hlt with ⟨i, _⟩
    exact i.elim0
  | succ n ih =>
    change finSum (fun i => f i.castSucc) + f (Fin.last n) <
      finSum (fun i => g i.castSucc) + g (Fin.last n)
    rcases hlt with ⟨i₀, hi₀⟩
    by_cases hlast : i₀ = Fin.last n
    · rw [hlast] at hi₀
      exact add_lt_add_of_le_of_lt (finSum_le_finSum (fun i => hle i.castSucc)) hi₀
    · have hlt_val : i₀.val < n :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.isLt) (fun heq => hlast (Fin.ext heq))
      have hcast : (⟨i₀.val, hlt_val⟩ : Fin n).castSucc = i₀ := Fin.ext rfl
      have hsub : finSum (fun i => f i.castSucc) < finSum (fun i => g i.castSucc) :=
        ih (fun i => hle i.castSucc) ⟨⟨i₀.val, hlt_val⟩, by rwa [hcast]⟩
      exact add_lt_add_of_lt_of_le hsub (hle (Fin.last n))

private lemma finSum_ite_eq {n : Nat} (j : Fin n) (a : Rat) :
    finSum (fun k : Fin n => if k = j then a else 0) = a := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    change finSum (fun k : Fin n => if k.castSucc = j then a else 0) +
      (if Fin.last n = j then a else 0) = a
    by_cases hj : j = Fin.last n
    · subst hj
      have hzero : finSum (fun k : Fin n => if k.castSucc = Fin.last n then a else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero n
        · intro k
          have hne : k.castSucc ≠ Fin.last n := by
            intro h
            have hv : k.val = n := congrArg Fin.val h
            exact Nat.ne_of_lt k.isLt hv
          simp [hne]
      rw [hzero]
      simp
    · have hlt : j.val < n :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun heq => hj (Fin.ext heq))
      let j' : Fin n := ⟨j.val, hlt⟩
      have hj' : j'.castSucc = j := Fin.ext rfl
      have hne_last : Fin.last n ≠ j := fun h => hj h.symm
      have hsub : finSum (fun k : Fin n => if k.castSucc = j then a else 0) = a := by
        rw [finSum_congr (g := fun k : Fin n => if k = j' then a else 0)]
        · exact ih j'
        · intro k
          by_cases hk : k = j'
          · subst hk
            simp [hj']
          · have hne : k.castSucc ≠ j := by
              intro h
              apply hk
              apply Fin.ext
              have hv : k.val = j.val := congrArg Fin.val h
              exact hv
            simp [hk, hne]
      rw [hsub]
      simp [hne_last]

private lemma finMin_le {N : Nat} (f : Fin (N + 1) → Rat) (k : Fin (N + 1)) :
    finMin f ≤ f k := by
  induction N with
  | zero =>
    have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    rw [hk]
    exact le_refl _
  | succ N ih =>
    change min (finMin (fun j => f j.castSucc)) (f (Fin.last (N + 1))) ≤ f k
    by_cases hk : k = Fin.last (N + 1)
    · rw [hk]
      exact min_le_right _ _
    · have hlt : k.val < N + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun heq => hk (Fin.ext heq))
      have hcast : (⟨k.val, hlt⟩ : Fin (N + 1)).castSucc = k := Fin.ext rfl
      rw [← hcast]
      exact le_trans (min_le_left _ _) (ih (fun j => f j.castSucc) ⟨k.val, hlt⟩)

private lemma le_finMin {N : Nat} {c : Rat} {f : Fin (N + 1) → Rat} (h : ∀ k, c ≤ f k) :
    c ≤ finMin f := by
  induction N with
  | zero => exact h 0
  | succ N ih =>
    change c ≤ min (finMin (fun j => f j.castSucc)) (f (Fin.last (N + 1)))
    exact le_min (ih (fun j => h j.castSucc)) (h (Fin.last (N + 1)))

private lemma finMin_const {N : Nat} (c : Rat) :
    finMin (fun _ : Fin (N + 1) => c) = c :=
  le_antisymm (finMin_le (fun _ => c) 0) (le_finMin (fun _ => le_refl c))

private lemma finMin_single_one {N : Nat} (hN : 1 ≤ N) :
    finMin (fun k : Fin (N + 1) => if k = (0 : Fin (N + 1)) then (1 : Rat) else 0) = 0 := by
  apply le_antisymm
  · let k₁ : Fin (N + 1) := ⟨1, Nat.succ_le_succ hN⟩
    have hne : k₁ ≠ (0 : Fin (N + 1)) := by
      intro h
      have hv : (1 : Nat) = 0 := congrArg Fin.val h
      exact Nat.one_ne_zero hv
    have hle := finMin_le (fun k : Fin (N + 1) => if k = (0 : Fin (N + 1)) then (1 : Rat) else 0) k₁
    simpa [hne] using hle
  · apply le_finMin
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]

private lemma borelDot_borelSlope {n N : Nat} {F : CompleteFan n} (ψ : PLFunction F)
    (σ : F.ConeIdx) (J : Fin n → Fin (N + 1)) (u : Fin n → Fin (N + 1) → Rat) :
    borelDot (fun i k => (borelSlope N ψ σ J i k : Rat)) u =
      finSum (fun i => -(ψ.slope σ i : Rat) * u i (J i)) := by
  unfold borelDot borelSlope
  apply finSum_congr
  intro i
  rw [finSum_congr (g := fun k => if k = J i then -(ψ.slope σ i : Rat) * u i (J i) else 0)]
  · exact finSum_ite_eq (J i) (-(ψ.slope σ i : Rat) * u i (J i))
  · intro k
    by_cases hk : k = J i
    · subst hk
      simp
    · simp [hk]

private lemma borelVal_sub_borelDot {n N : Nat} {F : CompleteFan n} (ψ : PLFunction F)
    (σ : F.ConeIdx) (J : Fin n → Fin (N + 1)) (u : Fin n → Fin (N + 1) → Rat) :
    borelVal ψ u - borelDot (fun i k => (borelSlope N ψ σ J i k : Rat)) u =
      (ψ.val (borelFiberProj u) - dot (fun i => (ψ.slope σ i : Rat)) (borelFiberProj u)) +
      finSum (fun i => (ψ.slope σ i : Rat) * (u i (J i) - finMin (u i))) := by
  rw [borelDot_borelSlope]
  unfold borelVal dot borelFiberProj
  have hterm :
      finSum (fun i => (ψ.slope σ i : Rat) * (u i (J i) - finMin (u i))) =
        finSum (fun i => (ψ.slope σ i : Rat) * (-finMin (u i))) -
        finSum (fun i => -(ψ.slope σ i : Rat) * u i (J i)) := by
    rw [sub_eq_add_neg, ← finSum_neg, ← finSum_add]
    apply finSum_congr
    intro i
    rw [mul_sub, sub_eq_add_neg, mul_neg, neg_mul, neg_neg, add_comm]
  rw [hterm, sub_add_sub_cancel]

private lemma main_char_ge_one {n N : Nat} (F : CompleteFan n) (ψ : PLFunction F)
    (hN : 1 ≤ N) :
    IsBorelStrictlyConvex N ψ ↔ IsStrictlyConvex ψ ∧ AllSlopesPositive ψ := by
  constructor
  · intro hB
    constructor
    · intro σ v
      let J : Fin n → Fin (N + 1) := fun _ => 0
      let u : Fin n → Fin (N + 1) → Rat := fun i _ => -v i
      have hproj : borelFiberProj u = v := by
        funext i
        unfold borelFiberProj
        dsimp only [u]
        rw [finMin_const, neg_neg]
      have hdot : borelDot (fun i k => (borelSlope N ψ σ J i k : Rat)) u =
          dot (fun i => (ψ.slope σ i : Rat)) v := by
        rw [borelDot_borelSlope]
        unfold dot
        apply finSum_congr
        intro i
        dsimp only [u, J]
        exact neg_mul_neg _ _
      have hval : borelVal ψ u = ψ.val v := by
        unfold borelVal
        rw [hproj]
      have hcone : borelInCone F N σ J u ↔ F.inCone σ v := by
        unfold borelInCone
        rw [hproj]
        constructor
        · exact fun h => h.1
        · intro hv
          refine ⟨hv, fun i => ?_⟩
          dsimp only [u, J]
          rw [finMin_const]
      rcases hB σ J u with ⟨hle, heq⟩
      rw [hdot, hval] at hle heq
      rw [hcone] at heq
      exact ⟨hle, heq⟩
    · intro σ i₀
      let J : Fin n → Fin (N + 1) := fun _ => 0
      let u : Fin n → Fin (N + 1) → Rat :=
        fun i k => if i = i₀ then (if k = (0 : Fin (N + 1)) then 1 else 0) else 0
      have hmin : ∀ i : Fin n, finMin (u i) = 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          have hu : u i = fun k => if k = (0 : Fin (N + 1)) then (1 : Rat) else 0 := by
            funext k
            simp [u]
          rw [hu]
          exact finMin_single_one hN
        · have hu : u i = fun _ => (0 : Rat) := by
            funext k
            simp [u, hi]
          rw [hu]
          exact finMin_const 0
      have hproj : borelFiberProj u = fun _ => 0 := by
        funext i
        unfold borelFiberProj
        rw [hmin i, neg_zero]
      have hT1 : ψ.val (borelFiberProj u) -
          dot (fun i => (ψ.slope σ i : Rat)) (borelFiberProj u) = 0 := by
        rw [ψ.linear_on_cone σ (borelFiberProj u) (by rw [hproj]; exact F.zero_mem σ), sub_self]
      have hT2 : finSum (fun i => (ψ.slope σ i : Rat) * (u i (J i) - finMin (u i))) =
          (ψ.slope σ i₀ : Rat) := by
        rw [finSum_congr (g := fun i => if i = i₀ then (ψ.slope σ i₀ : Rat) else 0)]
        · exact finSum_ite_eq i₀ (ψ.slope σ i₀ : Rat)
        · intro i
          rw [hmin i, sub_zero]
          by_cases hi : i = i₀
          · subst hi
            simp [u, J]
          · simp [u, J, hi]
      have hdiff : borelVal ψ u - borelDot (fun i k => (borelSlope N ψ σ J i k : Rat)) u =
          (ψ.slope σ i₀ : Rat) := by
        rw [borelVal_sub_borelDot, hT1, zero_add, hT2]
      have hnot : ¬ borelInCone F N σ J u := by
        intro hmem
        have h10 : u i₀ (J i₀) = finMin (u i₀) := hmem.2 i₀
        rw [hmin i₀] at h10
        simp [u, J] at h10
      rcases hB σ J u with ⟨hle, heq⟩
      have hne : borelVal ψ u ≠ borelDot (fun i k => (borelSlope N ψ σ J i k : Rat)) u :=
        fun h => hnot (heq.mp h)
      have hpos_rat : (0 : Rat) < (ψ.slope σ i₀ : Rat) := by
        rw [← hdiff]
        exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hne))
      exact Int.cast_pos.mp hpos_rat
  · rintro ⟨hconv, hpos⟩ σ J u
    have hT1_le : 0 ≤ ψ.val (borelFiberProj u) -
        dot (fun i => (ψ.slope σ i : Rat)) (borelFiberProj u) :=
      sub_nonneg.mpr (hconv σ (borelFiberProj u)).1
    have hterm_le : ∀ i : Fin n,
        0 ≤ (ψ.slope σ i : Rat) * (u i (J i) - finMin (u i)) := by
      intro i
      have hsi : (0 : Rat) < (ψ.slope σ i : Rat) := Int.cast_pos.mpr (hpos σ i)
      exact mul_nonneg (le_of_lt hsi) (sub_nonneg.mpr (finMin_le (u i) (J i)))
    have hT2_le : 0 ≤ finSum (fun i => (ψ.slope σ i : Rat) * (u i (J i) - finMin (u i))) :=
      finSum_nonneg hterm_le
    have hdiff := borelVal_sub_borelDot ψ σ J u
    constructor
    · exact sub_nonneg.mp (hdiff ▸ add_nonneg hT1_le hT2_le)
    · constructor
      · intro heq
        have hsum0 :
            (ψ.val (borelFiberProj u) - dot (fun i => (ψ.slope σ i : Rat)) (borelFiberProj u)) +
            finSum (fun i => (ψ.slope σ i : Rat) * (u i (J i) - finMin (u i))) = 0 :=
          hdiff.symm.trans (sub_eq_zero.mpr heq)
        have hpair := (add_eq_zero_iff_of_nonneg hT1_le hT2_le).mp hsum0
        have h1 : F.inCone σ (borelFiberProj u) :=
          (hconv σ (borelFiberProj u)).2.mp (sub_eq_zero.mp hpair.1)
        have h2 : ∀ i : Fin n, u i (J i) = finMin (u i) := by
          intro i
          have hmul0 := (finSum_eq_zero_iff hterm_le).mp hpair.2 i
          have hsi : (ψ.slope σ i : Rat) ≠ 0 :=
            ne_of_gt (Int.cast_pos.mpr (hpos σ i))
          rcases mul_eq_zero.mp hmul0 with h0 | hsub0
          · exact False.elim (hsi h0)
          · exact sub_eq_zero.mp hsub0
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hT1_0 : ψ.val (borelFiberProj u) -
            dot (fun i => (ψ.slope σ i : Rat)) (borelFiberProj u) = 0 :=
          sub_eq_zero.mpr ((hconv σ (borelFiberProj u)).2.mpr h1)
        have hT2_0 : finSum (fun i => (ψ.slope σ i : Rat) * (u i (J i) - finMin (u i))) = 0 := by
          rw [finSum_congr (g := fun _ => 0)]
          · exact finSum_zero n
          · intro i
            rw [h2 i, sub_self, mul_zero]
        apply sub_eq_zero.mp
        rw [hdiff, hT1_0, hT2_0, add_zero]

private lemma main_char_zero {n : Nat} (F : CompleteFan n) (ψ : PLFunction F) :
    IsBorelStrictlyConvex 0 ψ ↔ IsStrictlyConvex ψ := by
  constructor
  · intro hB σ v
    let J : Fin n → Fin 1 := fun _ => 0
    let u : Fin n → Fin 1 → Rat := fun i _ => -v i
    have hproj : borelFiberProj u = v := by
      funext i
      unfold borelFiberProj
      change -(-v i) = v i
      exact neg_neg (v i)
    have hdot : borelDot (fun i k => (borelSlope 0 ψ σ J i k : Rat)) u =
        dot (fun i => (ψ.slope σ i : Rat)) v := by
      rw [borelDot_borelSlope]
      unfold dot
      apply finSum_congr
      intro i
      dsimp only [u, J]
      exact neg_mul_neg _ _
    have hval : borelVal ψ u = ψ.val v := by
      unfold borelVal
      rw [hproj]
    have hcone : borelInCone F 0 σ J u ↔ F.inCone σ v := by
      unfold borelInCone
      rw [hproj]
      constructor
      · exact fun h => h.1
      · exact fun hv => ⟨hv, fun _ => rfl⟩
    rcases hB σ J u with ⟨hle, heq⟩
    rw [hdot, hval] at hle heq
    rw [hcone] at heq
    exact ⟨hle, heq⟩
  · intro hconv σ J u
    have hJ0 : ∀ i : Fin n, u i (J i) = finMin (u i) := by
      intro i
      have hj : J i = 0 := Fin.ext (Nat.lt_one_iff.mp (J i).isLt)
      rw [hj]
      rfl
    have hT2_0 : finSum (fun i => (ψ.slope σ i : Rat) * (u i (J i) - finMin (u i))) = 0 := by
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero n
      · intro i
        rw [hJ0 i, sub_self, mul_zero]
    have hdiff := borelVal_sub_borelDot ψ σ J u
    rw [hT2_0, add_zero] at hdiff
    rcases hconv σ (borelFiberProj u) with ⟨hle, heq⟩
    constructor
    · exact sub_nonneg.mp (hdiff ▸ sub_nonneg.mpr hle)
    · constructor
      · intro hbe
        have hv : ψ.val (borelFiberProj u) = dot (fun i => (ψ.slope σ i : Rat)) (borelFiberProj u) :=
          sub_eq_zero.mp (hdiff.symm.trans (sub_eq_zero.mpr hbe))
        exact ⟨heq.mp hv, hJ0⟩
      · rintro ⟨hmem, _⟩
        exact sub_eq_zero.mp (hdiff.trans (sub_eq_zero.mpr (heq.mpr hmem)))

private lemma main_indep {n N N' : Nat} (F : CompleteFan n) (ψ : PLFunction F)
    (hN : 1 ≤ N) (hN' : 1 ≤ N') :
    IsBorelStrictlyConvex N ψ ↔ IsBorelStrictlyConvex N' ψ :=
  (main_char_ge_one F ψ hN).trans (main_char_ge_one F ψ hN').symm

private lemma shiftPL_strictConvex {n : Nat} {F : CompleteFan n}
    (ψ : PLFunction F) (c : Fin n → Int) (hconv : IsStrictlyConvex ψ) :
    IsStrictlyConvex (shiftPL ψ c) := by
  intro σ v
  have hdot : dot (fun i => ((shiftPL ψ c).slope σ i : Rat)) v =
      dot (fun i => (ψ.slope σ i : Rat)) v + dot (fun i => (c i : Rat)) v := by
    unfold dot shiftPL
    rw [← finSum_add]
    apply finSum_congr
    intro i
    dsimp only
    rw [Int.cast_add, add_mul]
  have hval : (shiftPL ψ c).val v = ψ.val v + dot (fun i => (c i : Rat)) v := rfl
  rcases hconv σ v with ⟨hle, heq⟩
  rw [hdot, hval]
  constructor
  · exact add_le_add hle (le_refl _)
  · constructor
    · intro h
      exact heq.mp (add_right_cancel h)
    · intro hv
      rw [heq.mpr hv]

private lemma fin_int_lower_bound {m : Nat} (f : Fin m → Int) :
    ∃ M : Int, ∀ k : Fin m, M ≤ f k := by
  induction m with
  | zero => exact ⟨0, fun k => k.elim0⟩
  | succ m ih =>
    rcases ih (fun k => f k.castSucc) with ⟨M, hM⟩
    refine ⟨min M (f (Fin.last m)), fun k => ?_⟩
    by_cases hk : k = Fin.last m
    · rw [hk]
      exact min_le_right _ _
    · have hlt : k.val < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun heq => hk (Fin.ext heq))
      have hcast : (⟨k.val, hlt⟩ : Fin m).castSucc = k := Fin.ext rfl
      rw [← hcast]
      exact le_trans (min_le_left _ _) (hM ⟨k.val, hlt⟩)

private lemma main_shift_exists {n m N : Nat} (F : CompleteFan n)
    (e : Fin m → F.ConeIdx) (ψ : PLFunction F)
    (he : ∀ σ : F.ConeIdx, ∃ k : Fin m, e k = σ)
    (hconv : IsStrictlyConvex ψ) :
    ∃ c : Fin n → Int, IsBorelStrictlyConvex N (shiftPL ψ c) := by
  have hbounds : ∀ i : Fin n, ∃ M : Int, ∀ k : Fin m, M ≤ ψ.slope (e k) i :=
    fun i => fin_int_lower_bound (fun k => ψ.slope (e k) i)
  have hex : ∀ {k : Nat} (g : Fin k → Int → Prop),
      (∀ i, ∃ x, g i x) → ∃ c : Fin k → Int, ∀ i, g i (c i) := by
    intro k
    induction k with
    | zero =>
      intro _ _
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro g hg
      rcases ih (fun i => g i.castSucc) (fun i => hg i.castSucc) with ⟨c', hc'⟩
      rcases hg (Fin.last k) with ⟨xlast, hxlast⟩
      refine ⟨fun i => if h : i.val < k then c' ⟨i.val, h⟩ else xlast, fun i => ?_⟩
      by_cases hi : i.val < k
      · simp only [dif_pos hi]
        have hcast : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
        have := hc' ⟨i.val, hi⟩
        rwa [hcast] at this
      · simp only [dif_neg hi]
        have hlast : i = Fin.last k :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hi))
        rw [hlast]
        exact hxlast
  rcases hex (fun i M => ∀ k : Fin m, M ≤ ψ.slope (e k) i) hbounds with ⟨M, hM⟩
  let c : Fin n → Int := fun i => 1 - M i
  refine ⟨c, ?_⟩
  have hsc : IsStrictlyConvex (shiftPL ψ c) := shiftPL_strictConvex ψ c hconv
  cases N with
  | zero => exact (main_char_zero F (shiftPL ψ c)).mpr hsc
  | succ N' =>
    refine (main_char_ge_one F (shiftPL ψ c) (Nat.succ_le_succ (Nat.zero_le N'))).mpr ⟨hsc, ?_⟩
    intro σ i
    rcases he σ with ⟨k, rfl⟩
    change 0 < ψ.slope (e k) i + (1 - M i)
    have hmk := hM i k
    omega

private lemma main_mono_iff {n : Nat} (F : CompleteFan n) (ψ : PLFunction F)
    (hint : HasInteriorPoints F) (hconv : IsStrictlyConvex ψ) :
    AllSlopesPositive ψ ↔ StrictCoordIncreasing ψ.val := by
  constructor
  · intro hpos v w hle hlt
    rcases F.complete v with ⟨σ, hv⟩
    have hv_eq : ψ.val v = dot (fun i => (ψ.slope σ i : Rat)) v :=
      ψ.linear_on_cone σ v hv
    have hw_le : dot (fun i => (ψ.slope σ i : Rat)) w ≤ ψ.val w := (hconv σ w).1
    have hdot_lt : dot (fun i => (ψ.slope σ i : Rat)) v <
        dot (fun i => (ψ.slope σ i : Rat)) w := by
      unfold dot
      apply finSum_lt_of_le_of_lt
      · intro i
        have hsi : (0 : Rat) < (ψ.slope σ i : Rat) := Int.cast_pos.mpr (hpos σ i)
        exact mul_le_mul_of_nonneg_left (hle i) (le_of_lt hsi)
      · rcases hlt with ⟨i₀, hi₀⟩
        have hsi : (0 : Rat) < (ψ.slope σ i₀ : Rat) := Int.cast_pos.mpr (hpos σ i₀)
        exact ⟨i₀, mul_lt_mul_of_pos_left hi₀ hsi⟩
    rw [hv_eq]
    exact lt_of_lt_of_le hdot_lt hw_le
  · intro hinc σ i
    rcases hint σ with ⟨v, hv, hdir⟩
    rcases hdir i with ⟨ε, hε, hw⟩
    let w : Fin n → Rat := fun j => if j = i then v j + ε else v j
    have hle : ∀ j : Fin n, v j ≤ w j := by
      intro j
      by_cases hj : j = i
      · simp only [w, if_pos hj]
        exact le_add_of_nonneg_right (le_of_lt hε)
      · simp only [w, if_neg hj]
        exact le_refl _
    have hlt : ∃ j : Fin n, v j < w j :=
      ⟨i, by simp only [w, if_pos rfl]; exact lt_add_of_pos_right (v i) hε⟩
    have hval_lt : ψ.val v < ψ.val w := hinc v w hle hlt
    rw [ψ.linear_on_cone σ v hv, ψ.linear_on_cone σ w hw] at hval_lt
    have hdiff : dot (fun j => (ψ.slope σ j : Rat)) w -
        dot (fun j => (ψ.slope σ j : Rat)) v = (ψ.slope σ i : Rat) * ε := by
      unfold dot
      rw [sub_eq_add_neg, ← finSum_neg, ← finSum_add]
      rw [finSum_congr (g := fun j => if j = i then (ψ.slope σ i : Rat) * ε else 0)]
      · exact finSum_ite_eq i ((ψ.slope σ i : Rat) * ε)
      · intro j
        by_cases hj : j = i
        · subst hj
          simp only [w, if_pos rfl, ite_true]
          rw [mul_add, add_comm ((ψ.slope σ j : Rat) * v j), add_assoc, add_neg_cancel, add_zero]
        · simp only [w, if_neg hj, add_neg_cancel]
    have hmul_pos : (0 : Rat) < (ψ.slope σ i : Rat) * ε := hdiff ▸ sub_pos.mpr hval_lt
    have hpos_rat : (0 : Rat) < (ψ.slope σ i : Rat) :=
      pos_of_mul_pos_left hmul_pos (le_of_lt hε)
    exact Int.cast_pos.mp hpos_rat

/-- The complete fan of ℙ¹ in ℚ¹ with cones ℝ_≥0 (true) and ℝ_≤0 (false). -/
private def p1Fan : CompleteFan 1 where
  ConeIdx := Bool
  inCone b v := match b with
    | true => 0 ≤ v 0
    | false => v 0 ≤ 0
  zero_mem b := by cases b <;> exact le_refl 0
  cone_smul b c hc v hv := by
    cases b with
    | true => exact mul_nonneg hc hv
    | false => exact mul_nonpos_of_nonneg_of_nonpos hc hv
  cone_add b u v hu hv := by
    cases b with
    | true => exact add_nonneg hu hv
    | false => exact add_nonpos hu hv
  complete v := by
    by_cases h : 0 ≤ v 0
    · exact ⟨true, h⟩
    · exact ⟨false, le_of_not_ge h⟩

/-- Integral PL function ψ(v) = max(v, 0) on ℙ¹: ample on ℙ¹, not Borel-ample for N ≥ 1. -/
private def p1PL : PLFunction p1Fan where
  val v := max (v 0) 0
  slope b _ := match b with
    | true => 1
    | false => 0
  linear_on_cone b v hv := by
    cases b with
    | true =>
      change max (v 0) 0 = 0 + ((1 : Int) : Rat) * v 0
      rw [Int.cast_one, zero_add, one_mul, max_eq_left hv]
    | false =>
      change max (v 0) 0 = 0 + ((0 : Int) : Rat) * v 0
      rw [Int.cast_zero, zero_add, zero_mul, max_eq_right hv]

private lemma p1PL_strictConvex : IsStrictlyConvex p1PL := by
  intro b v
  cases b with
  | true =>
    change 0 + ((1 : Int) : Rat) * v 0 ≤ max (v 0) 0 ∧
      (max (v 0) 0 = 0 + ((1 : Int) : Rat) * v 0 ↔ 0 ≤ v 0)
    rw [Int.cast_one, zero_add, one_mul]
    exact ⟨le_max_left _ _, max_eq_left_iff⟩
  | false =>
    change 0 + ((0 : Int) : Rat) * v 0 ≤ max (v 0) 0 ∧
      (max (v 0) 0 = 0 + ((0 : Int) : Rat) * v 0 ↔ v 0 ≤ 0)
    rw [Int.cast_zero, zero_add, zero_mul]
    exact ⟨le_max_right _ _, max_eq_right_iff⟩

private lemma main_strict_sep :
    ∃ (F : CompleteFan 1) (ψ : PLFunction F),
      IsStrictlyConvex ψ ∧ ¬ IsBorelStrictlyConvex 1 ψ := by
  refine ⟨p1Fan, p1PL, p1PL_strictConvex, fun hB => ?_⟩
  have hpos := ((main_char_ge_one p1Fan p1PL (le_refl 1)).mp hB).2 false 0
  change (0 : Int) < 0 at hpos
  exact lt_irrefl 0 hpos

end OMA.S_mo_462382

theorem OMA.solution : type_of% @OMA.S_mo_462382.main :=
  ⟨fun _ _ F ψ hN => OMA.S_mo_462382.main_char_ge_one F ψ hN,
   fun _ F ψ => OMA.S_mo_462382.main_char_zero F ψ,
   fun _ _ _ F ψ hN hN' => OMA.S_mo_462382.main_indep F ψ hN hN',
   fun _ _ _ F e ψ he hconv => OMA.S_mo_462382.main_shift_exists F e ψ he hconv,
   fun _ F ψ hint hconv => OMA.S_mo_462382.main_mono_iff F ψ hint hconv,
   OMA.S_mo_462382.main_strict_sep⟩
