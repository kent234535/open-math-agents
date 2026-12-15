import OMAStatements.S_mo_84586

namespace OMA.S_mo_84586

/-! ### Section 0: Finite-Index and Sum Helpers -/

private lemma fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private lemma fin6_all {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (j : Fin 6) : P j := by
  match j with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5

private lemma fin24_eq_mogIdx (i : Fin 24) :
    mogIdx ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩ = i := by
  apply Fin.ext
  simp only [mogIdx]
  omega

private lemma mogIdx_div (j : Fin 6) (r : Fin 4) : (mogIdx j r).val / 4 = j.val := by
  simp only [mogIdx]
  omega

private lemma mogIdx_mod (j : Fin 6) (r : Fin 4) : (mogIdx j r).val % 4 = r.val := by
  simp only [mogIdx]
  omega

private lemma sum4_add (f g : Fin 4 → Int) :
    sum4 (fun r => f r + g r) = sum4 f + sum4 g := by
  simp only [sum4]; omega

private lemma sum6_add (f g : Fin 6 → Int) :
    sum6 (fun j => f j + g j) = sum6 f + sum6 g := by
  simp only [sum6]; omega

private lemma vec24Sum_add (f g : Fin 24 → Int) :
    vec24Sum (fun i => f i + g i) = vec24Sum f + vec24Sum g := by
  simp only [vec24Sum, sum4_add, sum6_add]

private lemma vec24Sum_neg (f : Fin 24 → Int) :
    vec24Sum (fun i => -f i) = -vec24Sum f := by
  simp only [vec24Sum, sum6, sum4]; omega

private lemma sum4_le (f g : Fin 4 → Int) (h : ∀ r : Fin 4, f r ≤ g r) :
    sum4 f ≤ sum4 g := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [sum4]; omega

private lemma sum6_le (f g : Fin 6 → Int) (h : ∀ j : Fin 6, f j ≤ g j) :
    sum6 f ≤ sum6 g := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [sum6]; omega

private lemma vec24Sum_le (f g : Fin 24 → Int) (h : ∀ i : Fin 24, f i ≤ g i) :
    vec24Sum f ≤ vec24Sum g :=
  sum6_le _ _ (fun j => sum4_le _ _ (fun r => h (mogIdx j r)))

private lemma vec24Sum_mul_left (c : Int) (f : Fin 24 → Int) :
    vec24Sum (fun i => c * f i) = c * vec24Sum f := by
  simp only [vec24Sum, sum6, sum4, Int.mul_add]

private lemma vec24Sum_congr (f g : Fin 24 → Int) (h : ∀ i : Fin 24, f i = g i) :
    vec24Sum f = vec24Sum g := by
  have hfn : f = g := funext h
  rw [hfn]

private lemma boolToInt_false : boolToInt false = 0 := rfl
private lemma boolToInt_true : boolToInt true = 1 := rfl

private lemma int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private lemma colWeight_cast (c : Fin 4 → Bool) :
    (colWeight c : Int) = boolToInt (c 0) + boolToInt (c 1) + boolToInt (c 2) + boolToInt (c 3) := by
  simp only [colWeight]
  cases c 0 <;> cases c 1 <;> cases c 2 <;> cases c 3 <;> rfl

/-! ### Section 1: Part 1 — Hexacode H_6 and MOG Golay Code G_24 -/

private lemma gf4Add_comm (a b : Fin 4) : gf4Add a b = gf4Add b a := by
  revert a b; decide

private lemma gf4Add_assoc (a b c : Fin 4) :
    gf4Add (gf4Add a b) c = gf4Add a (gf4Add b c) := by
  revert a b c; decide

private lemma gf4Mul_add_left (a b c : Fin 4) :
    gf4Mul (gf4Add a b) c = gf4Add (gf4Mul a c) (gf4Mul b c) := by
  revert a b c; decide

private lemma hexacodeWord_add (a1 b1 c1 a2 b2 c2 : Fin 4) (j : Fin 6) :
    gf4Add (hexacodeWord a1 b1 c1 j) (hexacodeWord a2 b2 c2 j) =
      hexacodeWord (gf4Add a1 a2) (gf4Add b1 b2) (gf4Add c1 c2) j := by
  simp only [hexacodeWord, gf4Mul_add_left]
  generalize gf4Mul a1 (hexacodeGen 0 j) = x1
  generalize gf4Mul b1 (hexacodeGen 1 j) = y1
  generalize gf4Mul c1 (hexacodeGen 2 j) = z1
  generalize gf4Mul a2 (hexacodeGen 0 j) = x2
  generalize gf4Mul b2 (hexacodeGen 1 j) = y2
  generalize gf4Mul c2 (hexacodeGen 2 j) = z2
  rw [gf4Add_assoc (gf4Add x1 y1) z1, ← gf4Add_assoc z1 (gf4Add x2 y2) z2,
    gf4Add_comm z1 (gf4Add x2 y2), gf4Add_assoc (gf4Add x2 y2) z1 z2,
    ← gf4Add_assoc (gf4Add x1 y1) (gf4Add x2 y2) (gf4Add z1 z2)]
  congr 1
  rw [gf4Add_assoc x1 y1 (gf4Add x2 y2), ← gf4Add_assoc y1 x2 y2,
    gf4Add_comm y1 x2, gf4Add_assoc x2 y1 y2, ← gf4Add_assoc x1 x2 (gf4Add y1 y2)]

private lemma hexacode_word_props (a b c : Fin 4) :
    hexWeight (hexacodeWord a b c) % 2 = 0 ∧
      ((∃ j : Fin 6, hexacodeWord a b c j ≠ 0) → 4 ≤ hexWeight (hexacodeWord a b c)) := by
  revert a b c; decide

private lemma hexacode_props (h : Fin 6 → Fin 4) (hh : inHexacode h) :
    hexWeight h % 2 = 0 ∧ (h ≠ (fun _ => 0) → 4 ≤ hexWeight h) := by
  obtain ⟨a, b, c, habc⟩ := hh
  have heq : h = hexacodeWord a b c := funext habc
  subst heq
  obtain ⟨heven, hmin⟩ := hexacode_word_props a b c
  refine ⟨heven, fun hne => hmin ?_⟩
  by_cases h0 : hexacodeWord a b c 0 = 0
  · by_cases h1 : hexacodeWord a b c 1 = 0
    · by_cases h2 : hexacodeWord a b c 2 = 0
      · by_cases h3 : hexacodeWord a b c 3 = 0
        · by_cases h4 : hexacodeWord a b c 4 = 0
          · by_cases h5 : hexacodeWord a b c 5 = 0
            · exfalso
              exact hne (funext (fin6_all h0 h1 h2 h3 h4 h5))
            · exact ⟨5, h5⟩
          · exact ⟨4, h4⟩
        · exact ⟨3, h3⟩
      · exact ⟨2, h2⟩
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

private lemma colParity_xor (c1 c2 : Fin 4 → Bool) :
    colParity (fun r => xor (c1 r) (c2 r)) = xor (colParity c1) (colParity c2) := by
  have h : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
      xor (xor (xor a0 b0) (xor a1 b1)) (xor (xor a2 b2) (xor a3 b3)) =
        xor (xor (xor a0 a1) (xor a2 a3)) (xor (xor b0 b1) (xor b2 b3)) := by decide
  exact h (c1 0) (c1 1) (c1 2) (c1 3) (c2 0) (c2 1) (c2 2) (c2 3)

private lemma colProj_xor (c1 c2 : Fin 4 → Bool) :
    colProj (fun r => xor (c1 r) (c2 r)) = gf4Add (colProj c1) (colProj c2) := by
  have h : ∀ a1 a2 a3 b1 b2 b3 : Bool,
      gf4Add (gf4Add (if xor a1 b1 then 1 else 0) (if xor a2 b2 then 2 else 0))
        (if xor a3 b3 then 3 else 0) =
      gf4Add (gf4Add (gf4Add (if a1 then 1 else 0) (if a2 then 2 else 0)) (if a3 then 3 else 0))
        (gf4Add (gf4Add (if b1 then 1 else 0) (if b2 then 2 else 0)) (if b3 then 3 else 0)) := by
    decide
  exact h (c1 1) (c1 2) (c1 3) (c2 1) (c2 2) (c2 3)

private lemma mogCol_parity (p : Bool) (s : Fin 4) (top : Bool) :
    colParity (mogCol p s top) = p := by
  revert p s top; decide

private lemma mogCol_proj (p : Bool) (s : Fin 4) (top : Bool) :
    colProj (mogCol p s top) = s := by
  revert p s top; decide

private lemma mogCol_top (p : Bool) (s : Fin 4) (top : Bool) :
    mogCol p s top 0 = top := by
  revert p s top; decide

private lemma col_eq_mogCol (c : Fin 4 → Bool) :
    c = mogCol (colParity c) (colProj c) (c 0) := by
  funext r
  have h : ∀ b0 b1 b2 b3 : Bool, ∀ r : Fin 4,
      (match r.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) =
      mogCol (xor (xor b0 b1) (xor b2 b3))
        (gf4Add (gf4Add (if b1 then 1 else 0) (if b2 then 2 else 0)) (if b3 then 3 else 0))
        b0 r := by decide
  have hr := h (c 0) (c 1) (c 2) (c 3) r
  have hmatch : (match r.val with | 0 => c 0 | 1 => c 1 | 2 => c 2 | _ => c 3) = c r := by
    match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  rw [← hmatch]
  exact hr

private lemma colWeight_mod4 (c : Fin 4 → Bool) :
    (colParity c = false → colWeight c % 4 = 2 * (if colProj c = 0 then 0 else 1)) ∧
    (colParity c = true →
      colWeight c % 4 = ((3 + 2 * (if colProj c = 0 then 0 else 1)) + 2 * (if c 0 then 1 else 0)) % 4) := by
  have h : ∀ b0 b1 b2 b3 : Bool,
      let f : Fin 4 → Bool := fun r => match r.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
      (colParity f = false → colWeight f % 4 = 2 * (if colProj f = 0 then 0 else 1)) ∧
      (colParity f = true →
        colWeight f % 4 = ((3 + 2 * (if colProj f = 0 then 0 else 1)) + 2 * (if f 0 then 1 else 0)) % 4) := by
    decide
  have hfn : (fun r : Fin 4 => match r.val with | 0 => c 0 | 1 => c 1 | 2 => c 2 | _ => c 3) = c :=
    funext (fun r => by revert r; exact fin4_all rfl rfl rfl rfl)
  have res := h (c 0) (c 1) (c 2) (c 3)
  rw [hfn] at res
  exact res

private lemma colWeight_bounds (c : Fin 4 → Bool) :
    (colParity c = true → 1 ≤ colWeight c) ∧
    (colParity c = false → colProj c ≠ 0 → 2 ≤ colWeight c) ∧
    (colParity c = false → colProj c = 0 → colWeight c = 4 * (if c 0 then 1 else 0)) ∧
    (colWeight c = 0 → ∀ r : Fin 4, c r = false) := by
  have h : ∀ b0 b1 b2 b3 : Bool,
      let f : Fin 4 → Bool := fun r => match r.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
      (colParity f = true → 1 ≤ colWeight f) ∧
      (colParity f = false → colProj f ≠ 0 → 2 ≤ colWeight f) ∧
      (colParity f = false → colProj f = 0 → colWeight f = 4 * (if f 0 then 1 else 0)) ∧
      (colWeight f = 0 → ∀ r : Fin 4, f r = false) := by
    decide
  have hfn : (fun r : Fin 4 => match r.val with | 0 => c 0 | 1 => c 1 | 2 => c 2 | _ => c 3) = c :=
    funext (fun r => by revert r; exact fin4_all rfl rfl rfl rfl)
  have res := h (c 0) (c 1) (c 2) (c 3)
  rw [hfn] at res
  exact res

private lemma golay_zero : inGolay (fun _ => false) := by
  refine ⟨false, fun _ => rfl, rfl, ⟨0, 0, 0, fun j => by revert j; decide⟩⟩

private lemma golay_ones : inGolay (fun _ => true) := by
  refine ⟨false, fun _ => rfl, rfl, ⟨0, 0, 0, fun j => by revert j; decide⟩⟩

private lemma golay_xor (u v : Fin 24 → Bool) (hu : inGolay u) (hv : inGolay v) :
    inGolay (fun i => xor (u i) (v i)) := by
  obtain ⟨pu, hpu_col, hpu_top, a1, b1, c1, hh1⟩ := hu
  obtain ⟨pv, hpv_col, hpv_top, a2, b2, c2, hh2⟩ := hv
  refine ⟨xor pu pv, ?_, ?_, gf4Add a1 a2, gf4Add b1 b2, gf4Add c1 c2, ?_⟩
  · intro j
    have heq : extractCol (fun i => xor (u i) (v i)) j =
        fun r => xor (extractCol u j r) (extractCol v j r) := rfl
    rw [heq, colParity_xor, hpu_col j, hpv_col j]
  · have h6 : ∀ x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : Bool,
        xor (xor (xor (xor x0 y0) (xor x1 y1)) (xor (xor x2 y2) (xor x3 y3)))
            (xor (xor x4 y4) (xor x5 y5)) =
        xor (xor (xor (xor x0 x1) (xor x2 x3)) (xor x4 x5))
            (xor (xor y0 y1) (xor y2 y3) |> fun t => xor t (xor y4 y5)) := by decide
    have h6' := h6 (extractCol u 0 0) (extractCol u 1 0) (extractCol u 2 0)
      (extractCol u 3 0) (extractCol u 4 0) (extractCol u 5 0)
      (extractCol v 0 0) (extractCol v 1 0) (extractCol v 2 0)
      (extractCol v 3 0) (extractCol v 4 0) (extractCol v 5 0)
    simp only [extractCol] at h6' hpu_top hpv_top ⊢
    rw [h6', hpu_top, hpv_top]
  · intro j
    dsimp only at hh1 hh2 ⊢
    have heq : extractCol (fun i => xor (u i) (v i)) j =
        fun r => xor (extractCol u j r) (extractCol v j r) := rfl
    rw [heq, colProj_xor, hh1 j, hh2 j, hexacodeWord_add]

private lemma xor6_mod2 (b0 b1 b2 b3 b4 b5 : Bool) :
    ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
     (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0)) % 2 =
    if xor (xor (xor b0 b1) (xor b2 b3)) (xor b4 b5) then 1 else 0 := by
  revert b0 b1 b2 b3 b4 b5; decide

private lemma golay_weight_props (w : Fin 24 → Bool) (hw : inGolay w) :
    golayWeight w % 4 = 0 ∧ (w ≠ (fun _ => false) → 8 ≤ golayWeight w) := by
  obtain ⟨p, hp_col, hp_top, hh⟩ := hw
  let h : Fin 6 → Fin 4 := fun j => colProj (extractCol w j)
  obtain ⟨h_even, h_min⟩ := hexacode_props h hh
  have hm0 := colWeight_mod4 (extractCol w 0)
  have hm1 := colWeight_mod4 (extractCol w 1)
  have hm2 := colWeight_mod4 (extractCol w 2)
  have hm3 := colWeight_mod4 (extractCol w 3)
  have hm4 := colWeight_mod4 (extractCol w 4)
  have hm5 := colWeight_mod4 (extractCol w 5)
  have hmod4 : golayWeight w % 4 = 0 := by
    cases p with
    | false =>
      have c0 := hm0.1 (hp_col 0); have c1 := hm1.1 (hp_col 1)
      have c2 := hm2.1 (hp_col 2); have c3 := hm3.1 (hp_col 3)
      have c4 := hm4.1 (hp_col 4); have c5 := hm5.1 (hp_col 5)
      simp only [golayWeight]
      simp only [hexWeight, h] at h_even
      omega
    | true =>
      have c0 := hm0.2 (hp_col 0); have c1 := hm1.2 (hp_col 1)
      have c2 := hm2.2 (hp_col 2); have c3 := hm3.2 (hp_col 3)
      have c4 := hm4.2 (hp_col 4); have c5 := hm5.2 (hp_col 5)
      have htop := xor6_mod2 (extractCol w 0 0) (extractCol w 1 0) (extractCol w 2 0)
        (extractCol w 3 0) (extractCol w 4 0) (extractCol w 5 0)
      rw [hp_top] at htop
      simp only [ite_true] at htop
      simp only [golayWeight]
      simp only [hexWeight, h] at h_even
      omega
  refine ⟨hmod4, fun hne => ?_⟩
  have hb0 := colWeight_bounds (extractCol w 0)
  have hb1 := colWeight_bounds (extractCol w 1)
  have hb2 := colWeight_bounds (extractCol w 2)
  have hb3 := colWeight_bounds (extractCol w 3)
  have hb4 := colWeight_bounds (extractCol w 4)
  have hb5 := colWeight_bounds (extractCol w 5)
  cases p with
  | true =>
    have b0 := hb0.1 (hp_col 0); have b1 := hb1.1 (hp_col 1)
    have b2 := hb2.1 (hp_col 2); have b3 := hb3.1 (hp_col 3)
    have b4 := hb4.1 (hp_col 4); have b5 := hb5.1 (hp_col 5)
    simp only [golayWeight] at hmod4 ⊢
    omega
  | false =>
    by_cases hh0 : h = (fun _ => 0)
    · have z0 : colProj (extractCol w 0) = 0 := congrFun hh0 0
      have z1 : colProj (extractCol w 1) = 0 := congrFun hh0 1
      have z2 : colProj (extractCol w 2) = 0 := congrFun hh0 2
      have z3 : colProj (extractCol w 3) = 0 := congrFun hh0 3
      have z4 : colProj (extractCol w 4) = 0 := congrFun hh0 4
      have z5 : colProj (extractCol w 5) = 0 := congrFun hh0 5
      have w0 := hb0.2.2.1 (hp_col 0) z0; have w1 := hb1.2.2.1 (hp_col 1) z1
      have w2 := hb2.2.2.1 (hp_col 2) z2; have w3 := hb3.2.2.1 (hp_col 3) z3
      have w4 := hb4.2.2.1 (hp_col 4) z4; have w5 := hb5.2.2.1 (hp_col 5) z5
      have htop := xor6_mod2 (extractCol w 0 0) (extractCol w 1 0) (extractCol w 2 0)
        (extractCol w 3 0) (extractCol w 4 0) (extractCol w 5 0)
      rw [hp_top] at htop
      simp only [Bool.false_eq_true, ite_false] at htop
      have hpos : golayWeight w ≠ 0 := by
        intro hw0
        simp only [golayWeight] at hw0
        apply hne
        funext i
        rw [← fin24_eq_mogIdx i]
        generalize (⟨i.val / 4, by omega⟩ : Fin 6) = j
        generalize (⟨i.val % 4, by omega⟩ : Fin 4) = r
        revert j
        refine fin6_all ?_ ?_ ?_ ?_ ?_ ?_
        · exact hb0.2.2.2 (by omega) r
        · exact hb1.2.2.2 (by omega) r
        · exact hb2.2.2.2 (by omega) r
        · exact hb3.2.2.2 (by omega) r
        · exact hb4.2.2.2 (by omega) r
        · exact hb5.2.2.2 (by omega) r
      simp only [golayWeight, w0, w1, w2, w3, w4, w5] at hpos ⊢
      omega
    · have h4 := h_min hh0
      have g0 : 2 * (if h 0 = 0 then 0 else 1) ≤ colWeight (extractCol w 0) := by
        by_cases hc : h 0 = 0
        · simp [hc]
        · simp only [hc, ite_false]; exact hb0.2.1 (hp_col 0) hc
      have g1 : 2 * (if h 1 = 0 then 0 else 1) ≤ colWeight (extractCol w 1) := by
        by_cases hc : h 1 = 0
        · simp [hc]
        · simp only [hc, ite_false]; exact hb1.2.1 (hp_col 1) hc
      have g2 : 2 * (if h 2 = 0 then 0 else 1) ≤ colWeight (extractCol w 2) := by
        by_cases hc : h 2 = 0
        · simp [hc]
        · simp only [hc, ite_false]; exact hb2.2.1 (hp_col 2) hc
      have g3 : 2 * (if h 3 = 0 then 0 else 1) ≤ colWeight (extractCol w 3) := by
        by_cases hc : h 3 = 0
        · simp [hc]
        · simp only [hc, ite_false]; exact hb3.2.1 (hp_col 3) hc
      have g4 : 2 * (if h 4 = 0 then 0 else 1) ≤ colWeight (extractCol w 4) := by
        by_cases hc : h 4 = 0
        · simp [hc]
        · simp only [hc, ite_false]; exact hb4.2.1 (hp_col 4) hc
      have g5 : 2 * (if h 5 = 0 then 0 else 1) ≤ colWeight (extractCol w 5) := by
        by_cases hc : h 5 = 0
        · simp [hc]
        · simp only [hc, ite_false]; exact hb5.2.1 (hp_col 5) hc
      simp only [golayWeight]
      simp only [hexWeight] at h4
      omega

/-! ### Section 2: Part 2 — Leech Lattice Lambda_24, Minimum Norm 32, and Packing Radius -/

private lemma golayWeight_eq_vec24Sum (w : Fin 24 → Bool) :
    (golayWeight w : Int) = vec24Sum (fun i => boolToInt (w i)) := by
  have hcol : ∀ c : Fin 4 → Bool, (colWeight c : Int) = sum4 (fun r => boolToInt (c r)) := by
    intro c
    simp only [colWeight, sum4, boolToInt]
    cases c 0 <;> cases c 1 <;> cases c 2 <;> cases c 3 <;> rfl
  simp only [golayWeight, vec24Sum, sum6, Int.natCast_add, hcol, extractCol]

private lemma leech_zero : inLeech (fun _ => 0) := by
  refine ⟨false, fun _ => rfl, ?_, rfl⟩
  exact golay_zero

private lemma leech_neg (x : Fin 24 → Int) (hx : inLeech x) : inLeech (vecNeg x) := by
  obtain ⟨m, hm, hg, hsum⟩ := hx
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i
    have hi := hm i
    cases m <;> simp only [vecNeg, boolToInt_false, boolToInt_true] at hi ⊢ <;> omega
  · cases m with
    | false =>
      have heq : (fun i => decide (((vecNeg x i - boolToInt false) / 2) % 2 = 1)) =
          (fun i => decide (((x i - boolToInt false) / 2) % 2 = 1)) := by
        funext i
        have hi := hm i
        simp only [vecNeg, boolToInt_false] at hi ⊢
        by_cases h1 : (x i - 0) / 2 % 2 = 1
        · have h2 : (-x i - 0) / 2 % 2 = 1 := by omega
          exact (decide_eq_true h2).trans (decide_eq_true h1).symm
        · have h2 : (-x i - 0) / 2 % 2 ≠ 1 := by omega
          exact (decide_eq_false h2).trans (decide_eq_false h1).symm
      rw [heq]; exact hg
    | true =>
      have heq : (fun i => decide (((vecNeg x i - boolToInt true) / 2) % 2 = 1)) =
          (fun i => xor true (decide (((x i - boolToInt true) / 2) % 2 = 1))) := by
        funext i
        have hi := hm i
        simp only [vecNeg, boolToInt_true] at hi ⊢
        by_cases h1 : (x i - 1) / 2 % 2 = 1
        · have h2 : (-x i - 1) / 2 % 2 ≠ 1 := by omega
          simp [h1, h2]
        · have h2 : (-x i - 1) / 2 % 2 = 1 := by omega
          simp [h1, h2]
      rw [heq]
      exact golay_xor (fun _ => true) _ golay_ones hg
  · have hneg : vec24Sum (vecNeg x) = -vec24Sum x := vec24Sum_neg x
    rw [hneg]
    cases m <;> simp only [boolToInt_false, boolToInt_true] at hsum ⊢ <;> omega

private lemma leech_add (x y : Fin 24 → Int) (hx : inLeech x) (hy : inLeech y) :
    inLeech (vecAdd x y) := by
  obtain ⟨mx, hmx, hgx, hsumx⟩ := hx
  obtain ⟨my, hmy, hgy, hsumy⟩ := hy
  refine ⟨xor mx my, ?_, ?_, ?_⟩
  · intro i
    have hx' := hmx i; have hy' := hmy i
    cases mx <;> cases my <;> simp only [vecAdd, Bool.xor_false, Bool.false_xor, Bool.xor_self,
      boolToInt_false, boolToInt_true] at hx' hy' ⊢ <;> omega
  · cases mx <;> cases my
    · have heq : (fun i => decide (((vecAdd x y i - boolToInt (xor false false)) / 2) % 2 = 1)) =
          (fun i => xor (decide (((x i - boolToInt false) / 2) % 2 = 1))
                        (decide (((y i - boolToInt false) / 2) % 2 = 1))) := by
        funext i; have hx' := hmx i; have hy' := hmy i
        simp only [vecAdd, Bool.xor_false, boolToInt_false, Int.sub_zero] at hx' hy' ⊢
        by_cases a : x i / 2 % 2 = 1 <;> by_cases b : y i / 2 % 2 = 1 <;>
          simp only [a, b, decide_true, decide_false, Bool.xor_false, Bool.false_xor, Bool.xor_self]
        · exact decide_eq_false (by omega)
        · exact decide_eq_true (by omega)
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)
      rw [heq]; exact golay_xor _ _ hgx hgy
    · have heq : (fun i => decide (((vecAdd x y i - boolToInt (xor false true)) / 2) % 2 = 1)) =
          (fun i => xor (decide (((x i - boolToInt false) / 2) % 2 = 1))
                        (decide (((y i - boolToInt true) / 2) % 2 = 1))) := by
        funext i; have hx' := hmx i; have hy' := hmy i
        simp only [vecAdd, Bool.false_xor, boolToInt_false, boolToInt_true, Int.sub_zero] at hx' hy' ⊢
        by_cases a : x i / 2 % 2 = 1 <;> by_cases b : (y i - 1) / 2 % 2 = 1 <;>
          simp only [a, b, decide_true, decide_false, Bool.xor_false, Bool.false_xor, Bool.xor_self]
        · exact decide_eq_false (by omega)
        · exact decide_eq_true (by omega)
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)
      rw [heq]; exact golay_xor _ _ hgx hgy
    · have heq : (fun i => decide (((vecAdd x y i - boolToInt (xor true false)) / 2) % 2 = 1)) =
          (fun i => xor (decide (((x i - boolToInt true) / 2) % 2 = 1))
                        (decide (((y i - boolToInt false) / 2) % 2 = 1))) := by
        funext i; have hx' := hmx i; have hy' := hmy i
        simp only [vecAdd, Bool.xor_false, boolToInt_false, boolToInt_true, Int.sub_zero] at hx' hy' ⊢
        by_cases a : (x i - 1) / 2 % 2 = 1 <;> by_cases b : y i / 2 % 2 = 1 <;>
          simp only [a, b, decide_true, decide_false, Bool.xor_false, Bool.false_xor, Bool.xor_self]
        · exact decide_eq_false (by omega)
        · exact decide_eq_true (by omega)
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)
      rw [heq]; exact golay_xor _ _ hgx hgy
    · have heq : (fun i => decide (((vecAdd x y i - boolToInt (xor true true)) / 2) % 2 = 1)) =
          (fun i => xor true (xor (decide (((x i - boolToInt true) / 2) % 2 = 1))
                                  (decide (((y i - boolToInt true) / 2) % 2 = 1)))) := by
        funext i; have hx' := hmx i; have hy' := hmy i
        simp only [vecAdd, Bool.xor_self, boolToInt_false, boolToInt_true, Int.sub_zero] at hx' hy' ⊢
        by_cases a : (x i - 1) / 2 % 2 = 1 <;> by_cases b : (y i - 1) / 2 % 2 = 1 <;>
          simp only [a, b, decide_true, decide_false, Bool.xor_false, Bool.false_xor, Bool.xor_self]
        · exact decide_eq_true (by omega)
        · exact decide_eq_false (by omega)
        · exact decide_eq_false (by omega)
        · exact decide_eq_true (by omega)
      rw [heq]; exact golay_xor (fun _ => true) _ golay_ones (golay_xor _ _ hgx hgy)
  · have hadd : vec24Sum (vecAdd x y) = vec24Sum x + vec24Sum y := vec24Sum_add x y
    rw [hadd]
    cases mx <;> cases my <;> simp only [Bool.xor_false, Bool.false_xor, Bool.xor_self,
      boolToInt_false, boolToInt_true] at hsumx hsumy ⊢ <;> omega

private lemma int_sq_mod16_even (x : Int) (hx : x % 2 = 0) :
    (x * x) % 16 = (4 * boolToInt ((x / 2) % 2 = 1)) % 16 := by
  let q := x / 4
  let r := x % 4
  have hdiv : 4 * q + r = x := Int.mul_ediv_add_emod x 4
  have hr0 : 0 ≤ r := Int.emod_nonneg x (by omega)
  have hr4 : r < 4 := Int.emod_lt_of_pos x (by omega)
  have hrm : r = 0 ∨ r = 2 := by omega
  rcases hrm with h0 | h2
  · have hx4 : x = 4 * q := by omega
    have hbit : (x / 2) % 2 ≠ 1 := by omega
    simp only [hbit, decide_false, boolToInt_false]
    rw [hx4]
    have hsq : 4 * q * (4 * q) = 16 * (q * q) := by
      rw [Int.mul_assoc, ← Int.mul_assoc q 4 q, Int.mul_comm q 4, Int.mul_assoc 4 q q, ← Int.mul_assoc]
      rfl
    rw [hsq]; omega
  · have hx4 : x = 4 * q + 2 := by omega
    have hbit : (x / 2) % 2 = 1 := by omega
    simp only [hbit, decide_true, boolToInt_true]
    rw [hx4]
    have hsq : (4 * q + 2) * (4 * q + 2) = 16 * (q * q + q) + 4 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
      have t1 : 4 * q * (4 * q) = 16 * (q * q) := by
        rw [Int.mul_assoc, ← Int.mul_assoc q 4 q, Int.mul_comm q 4, Int.mul_assoc 4 q q, ← Int.mul_assoc]
        rfl
      have t2 : 4 * q * 2 = 8 * q := by
        rw [Int.mul_assoc, Int.mul_comm q 2, ← Int.mul_assoc]; rfl
      have t3 : 2 * (4 * q) = 8 * q := by rw [← Int.mul_assoc]; rfl
      omega
    rw [hsq]; omega

private lemma int_sq_mod16_odd_exact (x : Int) (hx : x % 2 = 1) :
    let c := decide (((x - 1) / 2) % 2 = 1)
    let k := (x - 1 - 2 * boolToInt c) / 4
    (x * x - (1 + 8 * boolToInt c + 8 * k)) % 16 = 0 ∧
    x = 1 + 2 * boolToInt c + 4 * k := by
  dsimp only
  let c : Bool := decide (((x - 1) / 2) % 2 = 1)
  let k : Int := (x - 1 - 2 * boolToInt c) / 4
  have hx_eq : x = 1 + 2 * boolToInt c + 4 * k := by
    have hdiv : 4 * k + (x - 1 - 2 * boolToInt c) % 4 = x - 1 - 2 * boolToInt c :=
      Int.mul_ediv_add_emod (x - 1 - 2 * boolToInt c) 4
    have hmod : (x - 1 - 2 * boolToInt c) % 4 = 0 := by
      simp only [c]
      by_cases h1 : (x - 1) / 2 % 2 = 1
      · simp only [h1, decide_true, boolToInt_true]; omega
      · simp only [h1, decide_false, boolToInt_false]; omega
    omega
  refine ⟨?_, hx_eq⟩
  have hcalc : ∀ b : Bool, (1 + 2 * boolToInt b + 4 * k) * (1 + 2 * boolToInt b + 4 * k) -
      (1 + 8 * boolToInt b + 8 * k) = 16 * (k * k + boolToInt b * k) := by
    intro b
    cases b <;> simp only [boolToInt_false, boolToInt_true]
    · have h1 : 1 + 2 * 0 + 4 * k = 1 + 4 * k := by omega
      rw [h1, Int.add_mul, Int.mul_add, Int.mul_add]
      have t1 : 4 * k * (4 * k) = 16 * (k * k) := by
        rw [Int.mul_assoc, ← Int.mul_assoc k 4 k, Int.mul_comm k 4, Int.mul_assoc 4 k k, ← Int.mul_assoc]
        rfl
      omega
    · have h1 : 1 + 2 * 1 + 4 * k = 3 + 4 * k := by omega
      rw [h1, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
      have t1 : 4 * k * (4 * k) = 16 * (k * k) := by
        rw [Int.mul_assoc, ← Int.mul_assoc k 4 k, Int.mul_comm k 4, Int.mul_assoc 4 k k, ← Int.mul_assoc]
        rfl
      have t2 : 3 * (4 * k) = 12 * k := by rw [← Int.mul_assoc]; rfl
      have t3 : 4 * k * 3 = 12 * k := by
        rw [Int.mul_assoc, Int.mul_comm k 3, ← Int.mul_assoc]; rfl
      omega
  have hx2 : x * x - (1 + 8 * boolToInt c + 8 * k) = 16 * (k * k + boolToInt c * k) := by
    have hmul : x * x = (1 + 2 * boolToInt c + 4 * k) * (1 + 2 * boolToInt c + 4 * k) := by
      rw [← hx_eq]
    rw [hmul]
    exact hcalc c
  rw [hx2]; omega

private lemma vec24Sum_mod16_zero (f : Fin 24 → Int) (h : ∀ i : Fin 24, f i % 16 = 0) :
    vec24Sum f % 16 = 0 := by
  have h4 : ∀ g : Fin 4 → Int, (∀ r, g r % 16 = 0) → sum4 g % 16 = 0 := by
    intro g hg
    have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
    simp only [sum4]; omega
  have h6 : ∀ g : Fin 6 → Int, (∀ j, g j % 16 = 0) → sum6 g % 16 = 0 := by
    intro g hg
    have h0 := hg 0; have h1 := hg 1; have h2 := hg 2
    have h3 := hg 3; have h4' := hg 4; have h5 := hg 5
    simp only [sum6]; omega
  exact h6 _ (fun j => h4 _ (fun r => h (mogIdx j r)))

private lemma int_sq_ge_one (x : Int) (hx : x ≠ 0) : 1 ≤ x * x := by
  by_cases hpos : 0 < x
  · have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ x by omega) (by omega : (0 : Int) ≤ x)
    omega
  · have hneg : x ≤ -1 := by omega
    have := Int.mul_le_mul_of_nonpos_right hneg (by omega : x ≤ 0)
    omega

private lemma int_sq_ge_nine (x : Int) (h1 : x % 2 = 1) (h2 : x ≠ 1) (h3 : x ≠ -1) : 9 ≤ x * x := by
  by_cases hpos : 0 < x
  · have h3' : 3 ≤ x := by omega
    have := Int.mul_le_mul h3' h3' (by omega) (by omega)
    omega
  · have h3' : x ≤ -3 := by omega
    have hpos' : 3 ≤ -x := by omega
    have := Int.mul_le_mul hpos' hpos' (by omega) (by omega)
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

private lemma leech_sqNorm_props (x : Fin 24 → Int) (hx : inLeech x) :
    sqNorm x % 16 = 0 ∧ (x ≠ (fun _ => 0) → 32 ≤ sqNorm x) := by
  obtain ⟨m, hm, hg, hsum⟩ := hx
  let w : Fin 24 → Bool := fun i => ((x i - boolToInt m) / 2) % 2 = 1
  obtain ⟨hwt4, hwt8⟩ := golay_weight_props w hg
  have hwt_sum : (golayWeight w : Int) = vec24Sum (fun i => boolToInt (w i)) :=
    golayWeight_eq_vec24Sum w
  have hmod16 : sqNorm x % 16 = 0 := by
    cases m with
    | false =>
      have hdiff : vec24Sum (fun i => x i * x i - 4 * boolToInt (w i)) % 16 = 0 := by
        refine vec24Sum_mod16_zero _ (fun i => ?_)
        have hi := int_sq_mod16_even (x i) (hm i)
        have hw_eq : boolToInt (w i) = boolToInt ((x i / 2) % 2 = 1) := by
          simp only [w, boolToInt_false, Int.sub_zero]
        rw [hw_eq]; omega
      have hsplit : vec24Sum (fun i => x i * x i - 4 * boolToInt (w i)) =
          sqNorm x - 4 * vec24Sum (fun i => boolToInt (w i)) := by
        have h1 : (fun i => x i * x i - 4 * boolToInt (w i)) =
            (fun i => x i * x i + -(4 * boolToInt (w i))) := funext (fun _ => Int.sub_eq_add_neg)
        rw [h1, vec24Sum_add, vec24Sum_neg, vec24Sum_mul_left]
        exact (Int.sub_eq_add_neg).symm
      rw [hsplit, ← hwt_sum] at hdiff
      omega
    | true =>
      let k : Fin 24 → Int := fun i => (x i - 1 - 2 * boolToInt (w i)) / 4
      have hdiff : vec24Sum (fun i => x i * x i - (1 + 8 * boolToInt (w i) + 8 * k i)) % 16 = 0 := by
        refine vec24Sum_mod16_zero _ (fun i => ?_)
        exact (int_sq_mod16_odd_exact (x i) (hm i)).1
      have hx_decomp : ∀ i : Fin 24, x i = 1 + 2 * boolToInt (w i) + 4 * k i :=
        fun i => (int_sq_mod16_odd_exact (x i) (hm i)).2
      have hsum_x : vec24Sum x = 24 + 2 * vec24Sum (fun i => boolToInt (w i)) + 4 * vec24Sum k := by
        rw [vec24Sum_congr x (fun i => (1 + 2 * boolToInt (w i)) + 4 * k i) hx_decomp,
          vec24Sum_add, vec24Sum_add, vec24Sum_mul_left, vec24Sum_mul_left]
        have h24 : vec24Sum (fun _ => (1 : Int)) = 24 := rfl
        rw [h24]
      have hk_odd : vec24Sum k % 2 = 1 := by
        rw [hsum_x, ← hwt_sum] at hsum
        simp only [boolToInt_true] at hsum
        omega
      have hsplit : vec24Sum (fun i => x i * x i - (1 + 8 * boolToInt (w i) + 8 * k i)) =
          sqNorm x - (24 + 8 * (golayWeight w : Int) + 8 * vec24Sum k) := by
        have h1 : (fun i => x i * x i - (1 + 8 * boolToInt (w i) + 8 * k i)) =
            (fun i => x i * x i + -((1 + 8 * boolToInt (w i)) + 8 * k i)) :=
          funext (fun _ => Int.sub_eq_add_neg)
        rw [h1, vec24Sum_add, vec24Sum_neg, vec24Sum_add, vec24Sum_add,
          vec24Sum_mul_left, vec24Sum_mul_left, ← hwt_sum]
        have h24 : vec24Sum (fun _ => (1 : Int)) = 24 := rfl
        rw [h24]
        exact (Int.sub_eq_add_neg).symm
      rw [hsplit] at hdiff
      omega
  refine ⟨hmod16, fun hne => ?_⟩
  cases m with
  | true =>
    by_cases hall1 : ∀ i : Fin 24, x i = 1 ∨ x i = -1
    · exfalso
      have hx_pm : ∀ i : Fin 24, x i = 1 - 2 * boolToInt (w i) := by
        intro i
        rcases hall1 i with h1 | hm1
        · simp only [w, boolToInt, h1]; rfl
        · simp only [w, boolToInt, hm1]; rfl
      have hsum_pm : vec24Sum x = 24 - 2 * (golayWeight w : Int) := by
        rw [vec24Sum_congr x (fun i => 1 + -(2 * boolToInt (w i)))
          (fun i => by rw [hx_pm i]; omega),
          vec24Sum_add, vec24Sum_neg, vec24Sum_mul_left, ← hwt_sum]
        have h24 : vec24Sum (fun _ => (1 : Int)) = 24 := rfl
        rw [h24]; omega
      rw [hsum_pm] at hsum
      simp only [boolToInt_true] at hsum
      omega
    · have hex : ∃ i : Fin 24, x i ≠ 1 ∧ x i ≠ -1 := by
        by_cases h0 : ∃ i : Fin 24, ¬(x i = 1 ∨ x i = -1)
        · obtain ⟨i, hi⟩ := h0
          exact ⟨i, fun h => hi (Or.inl h), fun h => hi (Or.inr h)⟩
        · exfalso; apply hall1; intro i
          by_cases h1 : x i = 1
          · exact Or.inl h1
          · by_cases hm1 : x i = -1
            · exact Or.inr hm1
            · exfalso; exact h0 ⟨i, fun hc => hc.elim h1 hm1⟩
      obtain ⟨i0, hi1, hi2⟩ := hex
      have hge : vec24Sum (fun i => if i = i0 then (9 : Int) else 1) ≤ sqNorm x := by
        refine vec24Sum_le _ _ (fun i => ?_)
        by_cases heq : i = i0
        · subst heq; simp only [ite_true]; exact int_sq_ge_nine (x i) (hm i) hi1 hi2
        · simp only [heq, ite_false]
          have hne0 : x i ≠ 0 := by have := hm i; simp only [boolToInt_true] at this; omega
          exact int_sq_ge_one (x i) hne0
      have h32 : vec24Sum (fun i => if i = i0 then (9 : Int) else 1) = 32 := by
        have hadd : (fun i => if i = i0 then (9 : Int) else 1) =
            (fun i => (1 : Int) + (if i = i0 then 8 else 0)) := by
          funext i
          by_cases h : i = i0
          · simp only [h, ite_true]; rfl
          · simp only [h, ite_false]; rfl
        rw [hadd, vec24Sum_add]
        have h24 : vec24Sum (fun _ => (1 : Int)) = 24 := rfl
        have h8 : vec24Sum (fun i => if i = i0 then (8 : Int) else 0) = 8 := by
          have hall : ∀ k : Fin 24, vec24Sum (fun i => if i = k then (8 : Int) else 0) = 8 := by decide
          exact hall i0
        rw [h24, h8]; rfl
      omega
  | false =>
    by_cases hw0 : w = (fun _ => false)
    · have h4 : ∀ i : Fin 24, x i % 4 = 0 := by
        intro i
        have hwi : w i = false := congrFun hw0 i
        have hi := hm i
        simp only [w, boolToInt_false, Int.sub_zero, decide_eq_false_iff_not] at hwi hi
        omega
      by_cases htwo : ∃ i1 i2 : Fin 24, i1 ≠ i2 ∧ x i1 ≠ 0 ∧ x i2 ≠ 0
      · obtain ⟨i1, i2, hne12, hx1, hx2⟩ := htwo
        have hge : vec24Sum (fun i => if i = i1 ∨ i = i2 then (16 : Int) else 0) ≤ sqNorm x := by
          refine vec24Sum_le _ _ (fun i => ?_)
          by_cases h : i = i1 ∨ i = i2
          · simp only [h, ite_true]
            have hxi : x i ≠ 0 := h.elim (fun e => e ▸ hx1) (fun e => e ▸ hx2)
            have h4i := h4 i
            have hq : x i / 4 ≠ 0 := by omega
            have hq1 := int_sq_ge_one (x i / 4) hq
            have hxi_eq : x i = 4 * (x i / 4) := by omega
            rw [hxi_eq]
            have hmul : 4 * (x i / 4) * (4 * (x i / 4)) = 16 * ((x i / 4) * (x i / 4)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (x i / 4) 4, Int.mul_comm (x i / 4) 4,
                Int.mul_assoc 4, ← Int.mul_assoc]; rfl
            rw [hmul]; omega
          · simp only [h, ite_false]; exact int_sq_nonneg (x i)
        have h32 : vec24Sum (fun i => if i = i1 ∨ i = i2 then (16 : Int) else 0) = 32 := by
          have hall : ∀ a b : Fin 24, a ≠ b → vec24Sum (fun i => if i = a ∨ i = b then (16 : Int) else 0) = 32 := by decide
          exact hall i1 i2 hne12
        omega
      · have hex1 : ∃ i0 : Fin 24, x i0 ≠ 0 := by
          by_cases h : ∃ i : Fin 24, x i ≠ 0
          · exact h
          · exfalso; apply hne; funext i
            by_cases hi : x i = 0
            · exact hi
            · exfalso; exact h ⟨i, hi⟩
        obtain ⟨i0, hi0⟩ := hex1
        have hother : ∀ i : Fin 24, i ≠ i0 → x i = 0 := by
          intro i hnei
          by_cases hxi : x i = 0
          · exact hxi
          · exfalso; exact htwo ⟨i0, i, Ne.symm hnei, hi0, hxi⟩
        have hsum_single : vec24Sum x = x i0 := by
          have heq : x = (fun i => if i = i0 then x i0 else 0) := by
            funext i
            by_cases h : i = i0
            · subst h; simp
            · simp [h, hother i h]
          have hmul : (fun i => if i = i0 then x i0 else 0) =
              (fun i => x i0 * (if i = i0 then 1 else 0)) := by
            funext i
            by_cases h : i = i0
            · simp only [h, ite_true, Int.mul_one]
            · simp only [h, ite_false, Int.mul_zero]
          have h1 : vec24Sum (fun i => if i = i0 then (1 : Int) else 0) = 1 := by
            have hall : ∀ k : Fin 24, vec24Sum (fun i => if i = k then (1 : Int) else 0) = 1 := by decide
            exact hall i0
          calc vec24Sum x = vec24Sum (fun i => if i = i0 then x i0 else 0) := congrArg vec24Sum heq
            _ = vec24Sum (fun i => x i0 * (if i = i0 then 1 else 0)) := congrArg vec24Sum hmul
            _ = x i0 * vec24Sum (fun i => if i = i0 then (1 : Int) else 0) := vec24Sum_mul_left _ _
            _ = x i0 := by rw [h1, Int.mul_one]
        rw [hsum_single] at hsum
        simp only [boolToInt_false] at hsum
        have h8 : x i0 % 8 = 0 := by omega
        have hq : x i0 / 8 ≠ 0 := by omega
        have hq1 := int_sq_ge_one (x i0 / 8) hq
        have hx8 : x i0 = 8 * (x i0 / 8) := by omega
        have hsq64 : 64 ≤ x i0 * x i0 := by
          rw [hx8]
          have hmul : 8 * (x i0 / 8) * (8 * (x i0 / 8)) = 64 * ((x i0 / 8) * (x i0 / 8)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (x i0 / 8) 8, Int.mul_comm (x i0 / 8) 8,
              Int.mul_assoc 8, ← Int.mul_assoc]; rfl
          rw [hmul]; omega
        have hge : vec24Sum (fun i => if i = i0 then (64 : Int) else 0) ≤ sqNorm x := by
          refine vec24Sum_le _ _ (fun i => ?_)
          by_cases h : i = i0
          · subst h; simp [hsq64]
          · simp [h, int_sq_nonneg (x i)]
        have h64 : vec24Sum (fun i => if i = i0 then (64 : Int) else 0) = 64 := by
          have hall : ∀ k : Fin 24, vec24Sum (fun i => if i = k then (64 : Int) else 0) = 64 := by decide
          exact hall i0
        omega
    · have hw8 := hwt8 hw0
      have hge : vec24Sum (fun i => 4 * boolToInt (w i)) ≤ sqNorm x := by
        refine vec24Sum_le _ _ (fun i => ?_)
        by_cases hwi : w i = true
        · simp only [hwi, boolToInt_true]
          have hxi : x i ≠ 0 := by
            intro hz
            simp only [w, hz, boolToInt_false] at hwi
            contradiction
          have hi := hm i
          simp only [boolToInt_false] at hi
          have hq : x i / 2 ≠ 0 := by
            simp only [w, boolToInt_false, Int.sub_zero, decide_eq_true_eq] at hwi; omega
          have hq1 := int_sq_ge_one (x i / 2) hq
          have hx2 : x i = 2 * (x i / 2) := by omega
          rw [hx2]
          have hmul : 2 * (x i / 2) * (2 * (x i / 2)) = 4 * ((x i / 2) * (x i / 2)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (x i / 2) 2, Int.mul_comm (x i / 2) 2,
              Int.mul_assoc 2, ← Int.mul_assoc]; rfl
          rw [hmul]; omega
        · simp only [hwi, boolToInt_false, Int.mul_zero]
          exact int_sq_nonneg (x i)
      rw [vec24Sum_mul_left, ← hwt_sum] at hge
      omega

private lemma leechMin1_ok : inLeech leechMin1 ∧ sqNorm leechMin1 = 32 := by
  refine ⟨⟨false, ?_, ?_, ?_⟩, by decide⟩
  · intro i; revert i; decide
  · refine ⟨false, fun j => by revert j; decide, by decide, ⟨0, 0, 0, fun j => by revert j; decide⟩⟩
  · decide

private lemma leechMin2_ok : inLeech leechMin2 ∧ sqNorm leechMin2 = 32 := by
  refine ⟨⟨false, ?_, ?_, ?_⟩, by decide⟩
  · intro i; revert i; decide
  · refine ⟨false, fun j => by revert j; decide, by decide, ⟨0, 0, 0, fun j => by revert j; decide⟩⟩
  · decide

private lemma leechMin3_ok : inLeech leechMin3 ∧ sqNorm leechMin3 = 32 := by
  refine ⟨⟨true, ?_, ?_, ?_⟩, by decide⟩
  · intro i; revert i; decide
  · refine ⟨false, fun j => by revert j; decide, by decide, ⟨0, 0, 0, fun j => by revert j; decide⟩⟩
  · decide

private lemma sq_sub_le_two_sq (a b : Int) :
    (a - b) * (a - b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have h0 : 0 ≤ (a + b) * (a + b) := int_sq_nonneg (a + b)
  have h1 : (a - b) * (a - b) + (a + b) * (a + b) = 2 * (a * a) + 2 * (b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.mul_comm b a]
    omega
  omega

private lemma leech_packing_unique (r v1 v2 : Fin 24 → Int)
    (hv1 : inLeech v1) (hv2 : inLeech v2)
    (hd1 : sqDist r v1 < 8) (hd2 : sqDist r v2 < 8) : v1 = v2 := by
  have hdiff_in : inLeech (vecAdd v1 (vecNeg v2)) := leech_add v1 (vecNeg v2) hv1 (leech_neg v2 hv2)
  have hle : sqNorm (vecAdd v1 (vecNeg v2)) ≤ 2 * sqDist r v1 + 2 * sqDist r v2 := by
    simp only [sqNorm, sqDist]
    rw [← vec24Sum_mul_left, ← vec24Sum_mul_left, ← vec24Sum_add]
    refine vec24Sum_le _ _ (fun i => ?_)
    have heq : vecAdd v1 (vecNeg v2) i = (r i - v2 i) - (r i - v1 i) := by
      simp only [vecAdd, vecNeg]; omega
    rw [heq]
    have hsq := sq_sub_le_two_sq (r i - v2 i) (r i - v1 i)
    omega
  by_cases h0 : vecAdd v1 (vecNeg v2) = (fun _ => 0)
  · funext i
    have hi := congrFun h0 i
    simp only [vecAdd, vecNeg] at hi
    omega
  · have h32 := (leech_sqNorm_props _ hdiff_in).2 h0
    omega

/-! ### Section 3: Part 3 — Exact ML & Bounded-Distance Optimality of `leechDecode` -/

private lemma quant1_quad_helpers (rem d : Int) (hlo : -2 ≤ rem) (hhi : rem ≤ 1) :
    rem * rem ≤ (rem - 4 * d) * (rem - 4 * d) ∧
    (0 ≤ rem → d ≠ 0 → (rem - 4) * (rem - 4) ≤ (rem - 4 * d) * (rem - 4 * d)) ∧
    (rem < 0 → d ≠ 0 → (rem + 4) * (rem + 4) ≤ (rem - 4 * d) * (rem - 4 * d)) := by
  have hexp : ∀ t : Int, (rem - 4 * t) * (rem - 4 * t) - rem * rem = 8 * t * (2 * t - rem) := by
    intro t
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have t1 : 4 * t * (4 * t) = 8 * t * (2 * t) := by
      rw [Int.mul_assoc 4, ← Int.mul_assoc t 4 t, Int.mul_comm t 4, Int.mul_assoc 4 t t, ← Int.mul_assoc 4 4,
        Int.mul_assoc 8, ← Int.mul_assoc t 2 t, Int.mul_comm t 2, Int.mul_assoc 2 t t, ← Int.mul_assoc 8 2]
      rfl
    have t2 : rem * (4 * t) = 4 * t * rem := Int.mul_comm rem (4 * t)
    have t3 : 8 * t * rem = 4 * t * rem + 4 * t * rem := by
      have h8 : (8 : Int) * t = 4 * t + 4 * t := by omega
      rw [h8, Int.add_mul]
    omega
  have h1 : rem * rem ≤ (rem - 4 * d) * (rem - 4 * d) := by
    have e := hexp d
    by_cases hd0 : d = 0
    · subst hd0; omega
    · by_cases hdpos : 0 < d
      · have := Int.mul_nonneg (by omega : 0 ≤ 8 * d) (by omega : 0 ≤ 2 * d - rem)
        omega
      · have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : 8 * d ≤ 0) (by omega : 2 * d - rem ≤ 0)
        omega
  have h2 : 0 ≤ rem → d ≠ 0 → (rem - 4) * (rem - 4) ≤ (rem - 4 * d) * (rem - 4 * d) := by
    intro hrem hd
    have e1 := hexp d
    have e2 := hexp 1
    have hdiff : (rem - 4 * d) * (rem - 4 * d) - (rem - 4) * (rem - 4) =
        (8 * d - 8) * (2 * d + 2 - rem) := by
      have h41 : rem - 4 * 1 = rem - 4 := by omega
      rw [h41] at e2
      have hprod : (8 * d - 8) * (2 * d + 2 - rem) =
          8 * d * (2 * d - rem) - 8 * 1 * (2 * 1 - rem) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub]
        have c1 : 8 * d * 2 = 8 * (2 * d) := by
          rw [Int.mul_assoc 8 d 2, Int.mul_comm d 2, ← Int.mul_assoc 8 2 d, Int.mul_assoc 8 2 d]
        have c2 : 8 * 1 * (2 * 1) = 8 * 2 := rfl
        have c3 : 8 * 1 * rem = 8 * rem := by rw [Int.mul_one]
        omega
      omega
    by_cases hdpos : 0 < d
    · have := Int.mul_nonneg (by omega : 0 ≤ 8 * d - 8) (by omega : 0 ≤ 2 * d + 2 - rem)
      omega
    · have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : 8 * d - 8 ≤ 0) (by omega : 2 * d + 2 - rem ≤ 0)
      omega
  have h3 : rem < 0 → d ≠ 0 → (rem + 4) * (rem + 4) ≤ (rem - 4 * d) * (rem - 4 * d) := by
    intro hrem hd
    have e1 := hexp d
    have e2 := hexp (-1)
    have hdiff : (rem - 4 * d) * (rem - 4 * d) - (rem + 4) * (rem + 4) =
        (8 * d + 8) * (2 * d - 2 - rem) := by
      have h41 : rem - 4 * (-1) = rem + 4 := by omega
      rw [h41] at e2
      have hprod : (8 * d + 8) * (2 * d - 2 - rem) =
          8 * d * (2 * d - rem) - 8 * (-1) * (2 * (-1) - rem) := by
        rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have c1 : 8 * d * 2 = 8 * (2 * d) := by
          rw [Int.mul_assoc 8 d 2, Int.mul_comm d 2, ← Int.mul_assoc 8 2 d, Int.mul_assoc 8 2 d]
        have c2 : 8 * (-1) * (2 * (-1)) = 8 * 2 := rfl
        have c3 : 8 * (-1) * rem = -(8 * rem) := by
          have : (8 : Int) * (-1) = -8 := rfl
          rw [this, Int.neg_mul]
        omega
      omega
    by_cases hdpos : 0 < d
    · have := Int.mul_nonneg (by omega : 0 ≤ 8 * d + 8) (by omega : 0 ≤ 2 * d - 2 - rem)
      omega
    · have := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : 8 * d + 8 ≤ 0) (by omega : 2 * d - 2 - rem ≤ 0)
      omega
  exact ⟨h1, h2, h3⟩

private lemma quant1_props (r a : Int) :
    let q := quant1 r a
    let x0 := q.1
    let k0 := q.2.1
    let x1 := q.2.2.1
    let k1 := q.2.2.2
    x0 = a + 4 * k0 ∧
    x1 = a + 4 * k1 ∧
    (k0 % 2 = 1) ≠ (k1 % 2 = 1) ∧
    (r - x0) * (r - x0) ≤ (r - x1) * (r - x1) ∧
    (∀ k : Int, (r - x0) * (r - x0) ≤ (r - (a + 4 * k)) * (r - (a + 4 * k))) ∧
    (∀ k : Int, (k % 2 = 1) ≠ (k0 % 2 = 1) →
      (r - x1) * (r - x1) ≤ (r - (a + 4 * k)) * (r - (a + 4 * k))) := by
  dsimp only [quant1]
  generalize hk0_def : (r - a + 2) / 4 = k0
  generalize hrem_def : r - a - 4 * k0 = rem
  have hdiv : 4 * k0 + (r - a + 2) % 4 = r - a + 2 := by
    rw [← hk0_def]; exact Int.mul_ediv_add_emod (r - a + 2) 4
  have hm0 : 0 ≤ (r - a + 2) % 4 := Int.emod_nonneg (r - a + 2) (by omega)
  have hm4 : (r - a + 2) % 4 < 4 := Int.emod_lt_of_pos (r - a + 2) (by omega)
  have hlo : -2 ≤ rem := by omega
  have hhi : rem ≤ 1 := by omega
  have hpar : (k0 % 2 = 1) ≠ ((if 0 ≤ rem then k0 + 1 else k0 - 1) % 2 = 1) := by
    by_cases h : 0 ≤ rem
    · rw [if_pos h]
      intro heq
      have hiff : (k0 % 2 = 1) ↔ ((k0 + 1) % 2 = 1) := heq ▸ Iff.rfl
      omega
    · rw [if_neg h]
      intro heq
      have hiff : (k0 % 2 = 1) ↔ ((k0 - 1) % 2 = 1) := heq ▸ Iff.rfl
      omega
  have hmin0 : ∀ k : Int, (r - (a + 4 * k0)) * (r - (a + 4 * k0)) ≤
      (r - (a + 4 * k)) * (r - (a + 4 * k)) := by
    intro k
    have e0 : r - (a + 4 * k0) = rem := by omega
    have ek : r - (a + 4 * k) = rem - 4 * (k - k0) := by omega
    rw [e0, ek]
    exact (quant1_quad_helpers rem (k - k0) hlo hhi).1
  have hmin1 : ∀ k : Int, (k % 2 = 1) ≠ (k0 % 2 = 1) →
      (r - (a + 4 * (if 0 ≤ rem then k0 + 1 else k0 - 1))) *
      (r - (a + 4 * (if 0 ≤ rem then k0 + 1 else k0 - 1))) ≤
      (r - (a + 4 * k)) * (r - (a + 4 * k)) := by
    intro k hkp
    have hd : k - k0 ≠ 0 := by
      intro hz; exact hkp (congrArg (fun t => t % 2 = 1) (by omega : k = k0))
    have ek : r - (a + 4 * k) = rem - 4 * (k - k0) := by omega
    rw [ek]
    by_cases hrem : 0 ≤ rem
    · rw [if_pos hrem]
      have e1 : r - (a + 4 * (k0 + 1)) = rem - 4 := by omega
      rw [e1]
      exact (quant1_quad_helpers rem (k - k0) hlo hhi).2.1 hrem hd
    · rw [if_neg hrem]
      have e1 : r - (a + 4 * (k0 - 1)) = rem + 4 := by omega
      rw [e1]
      exact (quant1_quad_helpers rem (k - k0) hlo hhi).2.2 (by omega) hd
  exact ⟨rfl, rfl, hpar, hmin0 _, hmin0, hmin1⟩

private def colMatches (m : Bool) (col : Fin 4 → Bool) (targetPar : Bool) (x4 : Fin 4 → Int) : Prop :=
  ∃ k : Fin 4 → Int,
    (∀ r : Fin 4, x4 r = boolToInt m + 2 * boolToInt (col r) + 4 * k r) ∧
    xor (xor (k 0 % 2 = 1) (k 1 % 2 = 1)) (xor (k 2 % 2 = 1) (k 3 % 2 = 1)) = targetPar

private def colSqDist (r4 x4 : Fin 4 → Int) : Int :=
  sum4 (fun r => (r4 r - x4 r) * (r4 r - x4 r))

private lemma colDecode4_props (r4 : Fin 4 → Int) (m : Bool) (col : Fin 4 → Bool) (targetPar : Bool) :
    let res := colDecode4 r4 m col targetPar
    colMatches m col targetPar res.1 ∧
    res.2 = colSqDist r4 res.1 ∧
    (∀ y4 : Fin 4 → Int, colMatches m col targetPar y4 → res.2 ≤ colSqDist r4 y4) := by
  dsimp only [colDecode4]
  let q0 := quant1 (r4 0) (boolToInt m + 2 * boolToInt (col 0))
  let q1 := quant1 (r4 1) (boolToInt m + 2 * boolToInt (col 1))
  let q2 := quant1 (r4 2) (boolToInt m + 2 * boolToInt (col 2))
  let q3 := quant1 (r4 3) (boolToInt m + 2 * boolToInt (col 3))
  have p0 := quant1_props (r4 0) (boolToInt m + 2 * boolToInt (col 0))
  have p1 := quant1_props (r4 1) (boolToInt m + 2 * boolToInt (col 1))
  have p2 := quant1_props (r4 2) (boolToInt m + 2 * boolToInt (col 2))
  have p3 := quant1_props (r4 3) (boolToInt m + 2 * boolToInt (col 3))
  dsimp only at p0 p1 p2 p3
  change _ at p0 p1 p2 p3
  let d00 := (r4 0 - q0.1) * (r4 0 - q0.1)
  let d01 := (r4 1 - q1.1) * (r4 1 - q1.1)
  let d02 := (r4 2 - q2.1) * (r4 2 - q2.1)
  let d03 := (r4 3 - q3.1) * (r4 3 - q3.1)
  let curPar : Bool :=
    xor (xor (q0.2.1 % 2 = 1) (q1.2.1 % 2 = 1)) (xor (q2.2.1 % 2 = 1) (q3.2.1 % 2 = 1))
  by_cases hpar : curPar = targetPar
  · rw [if_pos hpar]
    refine ⟨⟨fun r => match r.val with | 0 => q0.2.1 | 1 => q1.2.1 | 2 => q2.2.1 | _ => q3.2.1,
      fin4_all p0.1 p1.1 p2.1 p3.1, hpar⟩, rfl, ?_⟩
    rintro y4 ⟨ky, hky, _⟩
    simp only [colSqDist, sum4, hky 0, hky 1, hky 2, hky 3]
    have l0 := p0.2.2.2.2.1 (ky 0)
    have l1 := p1.2.2.2.2.1 (ky 1)
    have l2 := p2.2.2.2.2.1 (ky 2)
    have l3 := p3.2.2.2.2.1 (ky 3)
    omega
  · rw [if_neg hpar]
    let d10 := (r4 0 - q0.2.2.1) * (r4 0 - q0.2.2.1)
    let d11 := (r4 1 - q1.2.2.1) * (r4 1 - q1.2.2.1)
    let d12 := (r4 2 - q2.2.2.1) * (r4 2 - q2.2.2.1)
    let d13 := (r4 3 - q3.2.2.1) * (r4 3 - q3.2.2.1)
    let del0 := d10 - d00
    let del1 := d11 - d01
    let del2 := d12 - d02
    let del3 := d13 - d03
    have hflip : ∀ b0 b1 b2 b3 b0' : Bool, b0 ≠ b0' →
        xor (xor b0 b1) (xor b2 b3) ≠ targetPar →
        xor (xor b0' b1) (xor b2 b3) = targetPar := by
      intro b0 b1 b2 b3 b0'; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        cases b0' <;> cases targetPar <;> decide
    have hdel0 : del0 = d10 - d00 := rfl
    have hdel1 : del1 = d11 - d01 := rfl
    have hdel2 : del2 = d12 - d02 := rfl
    have hdel3 : del3 = d13 - d03 := rfl
    have hopt_common : ∀ y4 : Fin 4 → Int, colMatches m col targetPar y4 →
        (d00 + d01 + d02 + d03 + del0 ≤ colSqDist r4 y4) ∨
        (d00 + d01 + d02 + d03 + del1 ≤ colSqDist r4 y4) ∨
        (d00 + d01 + d02 + d03 + del2 ≤ colSqDist r4 y4) ∨
        (d00 + d01 + d02 + d03 + del3 ≤ colSqDist r4 y4) := by
      rintro y4 ⟨ky, hky, hky_par⟩
      have l0 : d00 ≤ (r4 0 - (boolToInt m + 2 * boolToInt (col 0) + 4 * ky 0)) *
          (r4 0 - (boolToInt m + 2 * boolToInt (col 0) + 4 * ky 0)) := p0.2.2.2.2.1 (ky 0)
      have l1 : d01 ≤ (r4 1 - (boolToInt m + 2 * boolToInt (col 1) + 4 * ky 1)) *
          (r4 1 - (boolToInt m + 2 * boolToInt (col 1) + 4 * ky 1)) := p1.2.2.2.2.1 (ky 1)
      have l2 : d02 ≤ (r4 2 - (boolToInt m + 2 * boolToInt (col 2) + 4 * ky 2)) *
          (r4 2 - (boolToInt m + 2 * boolToInt (col 2) + 4 * ky 2)) := p2.2.2.2.2.1 (ky 2)
      have l3 : d03 ≤ (r4 3 - (boolToInt m + 2 * boolToInt (col 3) + 4 * ky 3)) *
          (r4 3 - (boolToInt m + 2 * boolToInt (col 3) + 4 * ky 3)) := p3.2.2.2.2.1 (ky 3)
      simp only [colSqDist, sum4, hky 0, hky 1, hky 2, hky 3]
      by_cases e0 : (ky 0 % 2 = 1) = (q0.2.1 % 2 = 1)
      · by_cases e1 : (ky 1 % 2 = 1) = (q1.2.1 % 2 = 1)
        · by_cases e2 : (ky 2 % 2 = 1) = (q2.2.1 % 2 = 1)
          · have e3 : (ky 3 % 2 = 1) ≠ (q3.2.1 % 2 = 1) := by
              intro h3; apply hpar
              have : curPar = targetPar := by
                simp only [curPar, ← hky_par, ← e0, ← e1, ← e2, ← h3]
              exact this
            have u3 : d13 ≤ (r4 3 - (boolToInt m + 2 * boolToInt (col 3) + 4 * ky 3)) *
                (r4 3 - (boolToInt m + 2 * boolToInt (col 3) + 4 * ky 3)) := p3.2.2.2.2.2 (ky 3) e3
            exact Or.inr (Or.inr (Or.inr (by omega)))
          · have u2 : d12 ≤ (r4 2 - (boolToInt m + 2 * boolToInt (col 2) + 4 * ky 2)) *
                (r4 2 - (boolToInt m + 2 * boolToInt (col 2) + 4 * ky 2)) := p2.2.2.2.2.2 (ky 2) e2
            exact Or.inr (Or.inr (Or.inl (by omega)))
        · have u1 : d11 ≤ (r4 1 - (boolToInt m + 2 * boolToInt (col 1) + 4 * ky 1)) *
              (r4 1 - (boolToInt m + 2 * boolToInt (col 1) + 4 * ky 1)) := p1.2.2.2.2.2 (ky 1) e1
          exact Or.inr (Or.inl (by omega))
      · have u0 : d10 ≤ (r4 0 - (boolToInt m + 2 * boolToInt (col 0) + 4 * ky 0)) *
            (r4 0 - (boolToInt m + 2 * boolToInt (col 0) + 4 * ky 0)) := p0.2.2.2.2.2 (ky 0) e0
        exact Or.inl (by omega)
    have hflip_bool : ∀ (a b : Prop) [Decidable a] [Decidable b],
        (a ≠ b) → (decide a ≠ decide b) := by
      intro a b _ _ hne hd; apply hne; exact propext ⟨fun ha => of_decide_eq_true (hd ▸ decide_eq_true ha),
        fun hb => of_decide_eq_true (hd.symm ▸ decide_eq_true hb)⟩
    by_cases c0 : del0 ≤ del1 ∧ del0 ≤ del2 ∧ del0 ≤ del3
    · rw [if_pos c0]
      refine ⟨⟨fun r => match r.val with | 0 => q0.2.2.2 | 1 => q1.2.1 | 2 => q2.2.1 | _ => q3.2.1,
        fin4_all p0.2.1 p1.1 p2.1 p3.1, ?_⟩, rfl, ?_⟩
      · exact hflip _ _ _ _ _ (hflip_bool _ _ p0.2.2.1) hpar
      · intro y4 hy4; show d10 + d01 + d02 + d03 ≤ colSqDist r4 y4; rcases hopt_common y4 hy4 with h | h | h | h <;> omega
    · rw [if_neg c0]
      by_cases c1 : del1 ≤ del2 ∧ del1 ≤ del3
      · rw [if_pos c1]
        refine ⟨⟨fun r => match r.val with | 0 => q0.2.1 | 1 => q1.2.2.2 | 2 => q2.2.1 | _ => q3.2.1,
          fin4_all p0.1 p1.2.1 p2.1 p3.1, ?_⟩, rfl, ?_⟩
        · have hflip1 : ∀ b0 b1 b2 b3 b1' : Bool, b1 ≠ b1' →
              xor (xor b0 b1) (xor b2 b3) ≠ targetPar →
              xor (xor b0 b1') (xor b2 b3) = targetPar := by
            intro b0 b1 b2 b3 b1'; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
              cases b1' <;> cases targetPar <;> decide
          exact hflip1 _ _ _ _ _ (hflip_bool _ _ p1.2.2.1) hpar
        · intro y4 hy4; show d00 + d11 + d02 + d03 ≤ colSqDist r4 y4; rcases hopt_common y4 hy4 with h | h | h | h <;> omega
      · rw [if_neg c1]
        by_cases c2 : del2 ≤ del3
        · rw [if_pos c2]
          refine ⟨⟨fun r => match r.val with | 0 => q0.2.1 | 1 => q1.2.1 | 2 => q2.2.2.2 | _ => q3.2.1,
            fin4_all p0.1 p1.1 p2.2.1 p3.1, ?_⟩, rfl, ?_⟩
          · have hflip2 : ∀ b0 b1 b2 b3 b2' : Bool, b2 ≠ b2' →
                xor (xor b0 b1) (xor b2 b3) ≠ targetPar →
                xor (xor b0 b1) (xor b2' b3) = targetPar := by
              intro b0 b1 b2 b3 b2'; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
                cases b2' <;> cases targetPar <;> decide
            exact hflip2 _ _ _ _ _ (hflip_bool _ _ p2.2.2.1) hpar
          · intro y4 hy4; show d00 + d01 + d12 + d03 ≤ colSqDist r4 y4; rcases hopt_common y4 hy4 with h | h | h | h <;> omega
        · rw [if_neg c2]
          refine ⟨⟨fun r => match r.val with | 0 => q0.2.1 | 1 => q1.2.1 | 2 => q2.2.1 | _ => q3.2.2.2,
            fin4_all p0.1 p1.1 p2.1 p3.2.1, ?_⟩, rfl, ?_⟩
          · have hflip3 : ∀ b0 b1 b2 b3 b3' : Bool, b3 ≠ b3' →
                xor (xor b0 b1) (xor b2 b3) ≠ targetPar →
                xor (xor b0 b1) (xor b2 b3') = targetPar := by
              intro b0 b1 b2 b3 b3'; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
                cases b3' <;> cases targetPar <;> decide
            exact hflip3 _ _ _ _ _ (hflip_bool _ _ p3.2.2.1) hpar
          · intro y4 hy4; show d00 + d01 + d02 + d13 ≤ colSqDist r4 y4; rcases hopt_common y4 hy4 with h | h | h | h <;> omega

private lemma pickBest_spec {α : Type} {P : α → Int → Prop} (c1 c2 : α × Int)
    (h1 : P c1.1 c1.2) (h2 : P c2.1 c2.2) :
    P (pickBest c1 c2).1 (pickBest c1 c2).2 ∧
    (pickBest c1 c2).2 ≤ c1.2 ∧ (pickBest c1 c2).2 ≤ c2.2 := by
  simp only [pickBest]
  by_cases h : c1.2 ≤ c2.2
  · rw [if_pos h]; exact ⟨h1, Int.le_refl _, h⟩
  · rw [if_neg h]; exact ⟨h2, by omega, Int.le_refl _⟩

private lemma minOverBool_spec {α : Type} {P : α → Int → Prop} (f : Bool → α × Int)
    (hf : ∀ b : Bool, P (f b).1 (f b).2) :
    P (minOverBool f).1 (minOverBool f).2 ∧
    (∀ b : Bool, (minOverBool f).2 ≤ (f b).2) := by
  obtain ⟨hp, h0, h1⟩ := pickBest_spec (P := P) (f false) (f true) (hf false) (hf true)
  exact ⟨hp, fun b => by cases b <;> assumption⟩

private lemma minOverFin4_spec {α : Type} {P : α → Int → Prop} (f : Fin 4 → α × Int)
    (hf : ∀ i : Fin 4, P (f i).1 (f i).2) :
    P (minOverFin4 f).1 (minOverFin4 f).2 ∧
    (∀ i : Fin 4, (minOverFin4 f).2 ≤ (f i).2) := by
  obtain ⟨hp01, h0, h1⟩ := pickBest_spec (P := P) (f 0) (f 1) (hf 0) (hf 1)
  obtain ⟨hp23, h2, h3⟩ := pickBest_spec (P := P) (f 2) (f 3) (hf 2) (hf 3)
  obtain ⟨hp, ha, hb⟩ := pickBest_spec (P := P) _ _ hp01 hp23
  refine ⟨hp, fin4_all (Int.le_trans ha h0) (Int.le_trans ha h1)
    (Int.le_trans hb h2) (Int.le_trans hb h3)⟩

private def prefixCost (r : Fin 24 → Int) (cols : Fin 6 → Fin 4 → Int) : Nat → Int
  | 0 => colSqDist (extractCol r 0) (cols 0)
  | 1 => colSqDist (extractCol r 0) (cols 0) + colSqDist (extractCol r 1) (cols 1)
  | 2 => colSqDist (extractCol r 0) (cols 0) + colSqDist (extractCol r 1) (cols 1) +
         colSqDist (extractCol r 2) (cols 2)
  | 3 => colSqDist (extractCol r 0) (cols 0) + colSqDist (extractCol r 1) (cols 1) +
         colSqDist (extractCol r 2) (cols 2) + colSqDist (extractCol r 3) (cols 3)
  | 4 => colSqDist (extractCol r 0) (cols 0) + colSqDist (extractCol r 1) (cols 1) +
         colSqDist (extractCol r 2) (cols 2) + colSqDist (extractCol r 3) (cols 3) +
         colSqDist (extractCol r 4) (cols 4)
  | _ => colSqDist (extractCol r 0) (cols 0) + colSqDist (extractCol r 1) (cols 1) +
         colSqDist (extractCol r 2) (cols 2) + colSqDist (extractCol r 3) (cols 3) +
         colSqDist (extractCol r 4) (cols 4) + colSqDist (extractCol r 5) (cols 5)

private def prefixXor (f : Fin 6 → Bool) : Nat → Bool
  | 0 => f 0
  | 1 => xor (f 0) (f 1)
  | 2 => xor (xor (f 0) (f 1)) (f 2)
  | 3 => xor (xor (xor (f 0) (f 1)) (f 2)) (f 3)
  | 4 => xor (xor (xor (xor (f 0) (f 1)) (f 2)) (f 3)) (f 4)
  | _ => xor (xor (xor (xor (xor (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)

private def prefixMatches (m p : Bool) (h : Fin 6 → Fin 4) (k : Nat)
    (topPar sumPar : Bool) (cols : Fin 6 → Fin 4 → Int) : Prop :=
  ∃ (tops ts : Fin 6 → Bool),
    (∀ j : Fin 6, j.val ≤ k → colMatches m (mogCol p (h j) (tops j)) (ts j) (cols j)) ∧
    prefixXor tops k = topPar ∧
    prefixXor ts k = sumPar

private def dpValid (r : Fin 24 → Int) (m p : Bool) (h : Fin 6 → Fin 4) (k : Nat)
    (dp : Bool → Bool → (Fin 6 → Fin 4 → Int) × Int) : Prop :=
  ∀ topPar sumPar : Bool,
    prefixMatches m p h k topPar sumPar (dp topPar sumPar).1 ∧
    (dp topPar sumPar).2 = prefixCost r (dp topPar sumPar).1 k ∧
    (∀ y : Fin 6 → Fin 4 → Int,
      prefixMatches m p h k topPar sumPar y →
      (dp topPar sumPar).2 ≤ prefixCost r y k)

private lemma dpStepCol_preserves (r : Fin 24 → Int) (m p : Bool) (h : Fin 6 → Fin 4)
    (k : Nat) (hk : k < 5)
    (dp : Bool → Bool → (Fin 6 → Fin 4 → Int) × Int)
    (hdp : dpValid r m p h k dp) :
    dpValid r m p h (k + 1)
      (dpStepCol dp ⟨k + 1, by omega⟩ (extractCol r ⟨k + 1, by omega⟩) m p (h ⟨k + 1, by omega⟩)) := by
  let jNew : Fin 6 := ⟨k + 1, by omega⟩
  have hcost_step : ∀ (cols : Fin 6 → Fin 4 → Int) (c : Fin 4 → Int),
      prefixCost r (fun idx => if idx = jNew then c else cols idx) (k + 1) =
        prefixCost r cols k + colSqDist (extractCol r jNew) c := by
    intro cols c
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;>
      simp only [prefixCost, jNew] <;>
      have hne : ∀ a b : Fin 6, a.val ≠ b.val → a ≠ b := fun a b h e => h (congrArg Fin.val e) <;>
      simp [hne]
  have hcost_split : ∀ (y : Fin 6 → Fin 4 → Int),
      prefixCost r y (k + 1) = prefixCost r y k + colSqDist (extractCol r jNew) (y jNew) := by
    intro y
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hxor_step : ∀ (f : Fin 6 → Bool) (b : Bool),
      prefixXor (fun idx => if idx = jNew then b else f idx) (k + 1) =
        xor (prefixXor f k) b := by
    intro f b
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;>
      simp only [prefixXor, jNew] <;>
      have hne : ∀ a b : Fin 6, a.val ≠ b.val → a ≠ b := fun a b h e => h (congrArg Fin.val e) <;>
      simp [hne]
  have hxor_split : ∀ (f : Fin 6 → Bool),
      prefixXor f (k + 1) = xor (prefixXor f k) (f jNew) := by
    intro f
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;> rfl
  intro topNew sumNew
  let P : (Fin 6 → Fin 4 → Int) → Int → Prop := fun cols cost =>
    prefixMatches m p h (k + 1) topNew sumNew cols ∧ cost = prefixCost r cols (k + 1)
  have hcand : ∀ topj tj : Bool,
      let prevState := dp (xor topNew topj) (xor sumNew tj)
      let curCol := colDecode4 (extractCol r jNew) m (mogCol p (h jNew) topj) tj
      P (fun c => if c = jNew then curCol.1 else prevState.1 c) (prevState.2 + curCol.2) := by
    intro topj tj
    dsimp only [P]
    obtain ⟨⟨tops, ts, hmatch_prev, htop_prev, hsum_prev⟩, hcost_prev, _⟩ :=
      hdp (xor topNew topj) (xor sumNew tj)
    obtain ⟨hmatch_cur, hcost_cur, _⟩ :=
      colDecode4_props (extractCol r jNew) m (mogCol p (h jNew) topj) tj
    refine ⟨⟨fun idx => if idx = jNew then topj else tops idx,
             fun idx => if idx = jNew then tj else ts idx, ?_, ?_, ?_⟩, ?_⟩
    · intro j hj
      by_cases heq : j = jNew
      · subst heq; simp only [ite_true]; exact hmatch_cur
      · simp only [heq, ite_false]
        have hj_le : j.val ≤ k := by
          have : j.val ≠ k + 1 := fun hval => heq (Fin.ext hval)
          omega
        exact hmatch_prev j hj_le
    · rw [hxor_step, htop_prev]
      cases topNew <;> cases topj <;> rfl
    · rw [hxor_step, hsum_prev]
      cases sumNew <;> cases tj <;> rfl
    · rw [hcost_step, hcost_prev, hcost_cur]
  have hmin := minOverBool_spec (P := P)
    (fun topj => minOverBool fun tj =>
      let prevState := dp (xor topNew topj) (xor sumNew tj)
      let curCol := colDecode4 (extractCol r jNew) m (mogCol p (h jNew) topj) tj
      (fun c => if c = jNew then curCol.1 else prevState.1 c, prevState.2 + curCol.2))
    (fun topj => (minOverBool_spec (P := P) _ (fun tj => hcand topj tj)).1)
  refine ⟨hmin.1.1, hmin.1.2, ?_⟩
  rintro y ⟨tops, ts, hy_match, hy_top, hy_sum⟩
  have h1 := hmin.2 (tops jNew)
  have h2 := (minOverBool_spec (P := P)
    (fun tj =>
      let prevState := dp (xor topNew (tops jNew)) (xor sumNew tj)
      let curCol := colDecode4 (extractCol r jNew) m (mogCol p (h jNew) (tops jNew)) tj
      (fun c => if c = jNew then curCol.1 else prevState.1 c, prevState.2 + curCol.2))
    (fun tj => hcand (tops jNew) tj)).2 (ts jNew)
  have hle_cand : (dpStepCol dp jNew (extractCol r jNew) m p (h jNew) topNew sumNew).2 ≤
      (dp (xor topNew (tops jNew)) (xor sumNew (ts jNew))).2 +
      (colDecode4 (extractCol r jNew) m (mogCol p (h jNew) (tops jNew)) (ts jNew)).2 :=
    Int.le_trans h1 h2
  have hprev_y : prefixMatches m p h k (xor topNew (tops jNew)) (xor sumNew (ts jNew)) y := by
    refine ⟨tops, ts, fun j hj => hy_match j (by omega), ?_, ?_⟩
    · rw [← hy_top, hxor_split]; cases prefixXor tops k <;> cases tops jNew <;> rfl
    · rw [← hy_sum, hxor_split]; cases prefixXor ts k <;> cases ts jNew <;> rfl
  have hprev_le := (hdp (xor topNew (tops jNew)) (xor sumNew (ts jNew))).2.2 y hprev_y
  have hcur_le := (colDecode4_props (extractCol r jNew) m (mogCol p (h jNew) (tops jNew)) (ts jNew)).2.2
    (y jNew) (hy_match jNew (by simp [jNew]))
  rw [hcost_split y]
  exact Int.le_trans hle_cand (Int.add_le_add hprev_le hcur_le)

private lemma prefixXor5_eq (f : Fin 6 → Bool) :
    prefixXor f 5 = xor (xor (xor (f 0) (f 1)) (xor (f 2) (f 3))) (xor (f 4) (f 5)) := by
  simp only [prefixXor]
  generalize f 0 = b0; generalize f 1 = b1; generalize f 2 = b2
  generalize f 3 = b3; generalize f 4 = b4; generalize f 5 = b5
  revert b0 b1 b2 b3 b4 b5; decide

private lemma boolToInt_xor6 (b0 b1 b2 b3 b4 b5 : Bool) :
    (boolToInt b0 + boolToInt b1 + boolToInt b2 +
     boolToInt b3 + boolToInt b4 + boolToInt b5) % 2 =
    boolToInt (xor (xor (xor b0 b1) (xor b2 b3)) (xor b4 b5)) := by
  revert b0 b1 b2 b3 b4 b5; decide

private lemma colMatches_to_leech_col (m : Bool) (col : Fin 4 → Bool) (t : Bool) (x4 : Fin 4 → Int)
    (hm : colMatches m col t x4) :
    (∀ r : Fin 4, x4 r % 2 = boolToInt m) ∧
    (∀ r : Fin 4, decide (((x4 r - boolToInt m) / 2) % 2 = 1) = col r) ∧
    (sum4 x4 - 4 * boolToInt m - 2 * (colWeight col : Int)) % 8 = 4 * boolToInt t := by
  obtain ⟨k, hk, ht⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [hk r]
    cases m <;> cases col r <;> simp only [boolToInt_false, boolToInt_true] <;> omega
  · intro r
    rw [hk r]
    cases m <;> cases col r <;> simp only [boolToInt_false, boolToInt_true]
    · exact decide_eq_false (by omega)
    · exact decide_eq_true (by omega)
    · exact decide_eq_false (by omega)
    · exact decide_eq_true (by omega)
  · have hsum : sum4 x4 - 4 * boolToInt m - 2 * (colWeight col : Int) = 4 * sum4 k := by
      rw [colWeight_cast]
      simp only [sum4, hk 0, hk 1, hk 2, hk 3]
      omega
    rw [hsum]
    have hpar4 : ∀ k0 k1 k2 k3 : Int,
        ((k0 + k1 + k2 + k3) % 2 = 1) ↔
        xor (xor (k0 % 2 = 1) (k1 % 2 = 1)) (xor (k2 % 2 = 1) (k3 % 2 = 1)) = true := by
      intro k0 k1 k2 k3
      by_cases h0 : k0 % 2 = 1 <;> by_cases h1 : k1 % 2 = 1 <;>
      by_cases h2 : k2 % 2 = 1 <;> by_cases h3 : k3 % 2 = 1 <;>
        simp [h0, h1, h2, h3] <;> omega
    have hp := hpar4 (k 0) (k 1) (k 2) (k 3)
    rw [ht] at hp
    simp only [sum4]
    cases t with
    | false =>
      have hne : (k 0 + k 1 + k 2 + k 3) % 2 ≠ 1 := fun h => by
        have := hp.mp h; contradiction
      simp only [boolToInt_false]; omega
    | true =>
      have heq := hp.mpr rfl
      simp only [boolToInt_true]; omega

private lemma hexBranchDecode_props (r : Fin 24 → Int) (m p : Bool) (a b c : Fin 4) :
    let res := hexBranchDecode r m p a b c
    inLeech res.1 ∧
    res.2 = sqDist r res.1 ∧
    (∀ v : Fin 24 → Int,
      (∀ i : Fin 24, v i % 2 = boolToInt m) →
      (let w : Fin 24 → Bool := fun i => ((v i - boolToInt m) / 2) % 2 = 1
       (∀ j : Fin 6, colParity (extractCol w j) = p) ∧
       xor (xor (xor (extractCol w 0 0) (extractCol w 1 0))
                (xor (extractCol w 2 0) (extractCol w 3 0)))
           (xor (extractCol w 4 0) (extractCol w 5 0)) = p ∧
       (∀ j : Fin 6, colProj (extractCol w j) = hexacodeWord a b c j)) →
      vec24Sum v % 8 = 4 * boolToInt m →
      res.2 ≤ sqDist r v) := by
  dsimp only [hexBranchDecode]
  let h := hexacodeWord a b c
  let dp0 : Bool → Bool → (Fin 6 → Fin 4 → Int) × Int := fun top0 t0 =>
    let col0 := colDecode4 (extractCol r 0) m (mogCol p (h 0) top0) t0
    (fun j => if j = 0 then col0.1 else fun _ => 0, col0.2)
  have hdp0 : dpValid r m p h 0 dp0 := by
    intro top0 t0
    obtain ⟨hm0, hc0, ho0⟩ := colDecode4_props (extractCol r 0) m (mogCol p (h 0) top0) t0
    refine ⟨⟨fun _ => top0, fun _ => t0, ?_, rfl, rfl⟩, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      simp only [dp0, ite_true]; exact hm0
    · simp only [dp0, prefixCost, ite_true]; exact hc0
    · rintro y ⟨tops, ts, hym, hyt, hys⟩
      simp only [prefixXor] at hyt hys
      subst hyt; subst hys
      simp only [dp0, prefixCost]
      exact ho0 (y 0) (hym 0 (Nat.le_refl 0))
  have hdp1 := dpStepCol_preserves r m p h 0 (by omega) dp0 hdp0
  have hdp2 := dpStepCol_preserves r m p h 1 (by omega) _ hdp1
  have hdp3 := dpStepCol_preserves r m p h 2 (by omega) _ hdp2
  have hdp4 := dpStepCol_preserves r m p h 3 (by omega) _ hdp3
  have hdp5 := dpStepCol_preserves r m p h 4 (by omega) _ hdp4
  obtain ⟨⟨tops, ts, hmatch, htop5, hsum5⟩, hcost5, hopt5⟩ := hdp5 p m
  let res := dpStepCol (dpStepCol (dpStepCol (dpStepCol (dpStepCol dp0
    1 (extractCol r 1) m p (h 1))
    2 (extractCol r 2) m p (h 2))
    3 (extractCol r 3) m p (h 3))
    4 (extractCol r 4) m p (h 4))
    5 (extractCol r 5) m p (h 5) p m
  let x : Fin 24 → Int := fun i => res.1 ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩
  have hx_col : ∀ j : Fin 6, extractCol x j = res.1 j := by
    intro j; funext r'
    simp only [extractCol, x]
    have hd : (⟨(mogIdx j r').val / 4, by omega⟩ : Fin 6) = j := Fin.ext (mogIdx_div j r')
    have hm' : (⟨(mogIdx j r').val % 4, by omega⟩ : Fin 4) = r' := Fin.ext (mogIdx_mod j r')
    rw [hd, hm']
  have hcol_props : ∀ j : Fin 6,
      (∀ r' : Fin 4, x (mogIdx j r') % 2 = boolToInt m) ∧
      (∀ r' : Fin 4, decide (((x (mogIdx j r') - boolToInt m) / 2) % 2 = 1) =
        mogCol p (h j) (tops j) r') ∧
      (sum4 (extractCol x j) - 4 * boolToInt m - 2 * (colWeight (mogCol p (h j) (tops j)) : Int)) % 8 =
        4 * boolToInt (ts j) := by
    intro j
    have hm_j := colMatches_to_leech_col m (mogCol p (h j) (tops j)) (ts j) (res.1 j)
      (hmatch j (by omega))
    rw [← hx_col j] at hm_j
    exact hm_j
  have hgolay : inGolay (fun i => ((x i - boolToInt m) / 2) % 2 = 1) := by
    have heq_col : ∀ j : Fin 6,
        extractCol (fun i => decide (((x i - boolToInt m) / 2) % 2 = 1)) j =
        mogCol p (h j) (tops j) := by
      intro j; funext r'; exact (hcol_props j).2.1 r'
    refine ⟨p, ?_, ?_, a, b, c, ?_⟩
    · intro j; rw [heq_col j, mogCol_parity]
    · rw [heq_col 0, heq_col 1, heq_col 2, heq_col 3, heq_col 4, heq_col 5,
        mogCol_top, mogCol_top, mogCol_top, mogCol_top, mogCol_top, mogCol_top,
        ← prefixXor5_eq tops, htop5]
    · intro j; dsimp only; rw [heq_col j, mogCol_proj]
  have hx_in : inLeech x := by
    refine ⟨m, ?_, hgolay, ?_⟩
    · intro i
      rw [← fin24_eq_mogIdx i]
      exact (hcol_props ⟨i.val / 4, by omega⟩).1 ⟨i.val % 4, by omega⟩
    · have hwt4 := (golay_weight_props _ hgolay).1
      have heq_col : ∀ j : Fin 6,
          extractCol (fun i => decide (((x i - boolToInt m) / 2) % 2 = 1)) j =
          mogCol p (h j) (tops j) := by
        intro j; funext r'; exact (hcol_props j).2.1 r'
      have hwt_eq : golayWeight (fun i => decide (((x i - boolToInt m) / 2) % 2 = 1)) =
          colWeight (mogCol p (h 0) (tops 0)) + colWeight (mogCol p (h 1) (tops 1)) +
          colWeight (mogCol p (h 2) (tops 2)) + colWeight (mogCol p (h 3) (tops 3)) +
          colWeight (mogCol p (h 4) (tops 4)) + colWeight (mogCol p (h 5) (tops 5)) := by
        simp only [golayWeight, heq_col]
      have hs0 := (hcol_props 0).2.2; have hs1 := (hcol_props 1).2.2
      have hs2 := (hcol_props 2).2.2; have hs3 := (hcol_props 3).2.2
      have hs4 := (hcol_props 4).2.2; have hs5 := (hcol_props 5).2.2
      have hts_mod : (boolToInt (ts 0) + boolToInt (ts 1) + boolToInt (ts 2) +
          boolToInt (ts 3) + boolToInt (ts 4) + boolToInt (ts 5)) % 2 = boolToInt m := by
        rw [boolToInt_xor6, ← prefixXor5_eq ts, hsum5]
      have hx_sum : vec24Sum x = sum4 (extractCol x 0) + sum4 (extractCol x 1) +
          sum4 (extractCol x 2) + sum4 (extractCol x 3) +
          sum4 (extractCol x 4) + sum4 (extractCol x 5) := rfl
      rw [hx_sum]
      rw [hwt_eq] at hwt4
      cases m <;> simp only [boolToInt_false, boolToInt_true] at hs0 hs1 hs2 hs3 hs4 hs5 hts_mod ⊢ <;> omega
  have hx_dist : res.2 = sqDist r x := by
    have hcost5' : res.2 = prefixCost r res.1 5 := hcost5
    have hxe : ∀ j r', x (mogIdx j r') = res.1 j r' := fun j r' => congrFun (hx_col j) r'
    rw [hcost5']
    simp only [prefixCost, colSqDist, sqDist, vec24Sum, sum6, extractCol, hxe]
  refine ⟨hx_in, hx_dist, ?_⟩
  intro v hvm ⟨hvp_col, hvp_top, hvp_proj⟩ hvsum
  let w : Fin 24 → Bool := fun i => ((v i - boolToInt m) / 2) % 2 = 1
  let y : Fin 6 → Fin 4 → Int := fun j => extractCol v j
  let tops_v : Fin 6 → Bool := fun j => extractCol w j 0
  let k_v : Fin 6 → Fin 4 → Int := fun j r' =>
    (y j r' - boolToInt m - 2 * boolToInt (extractCol w j r')) / 4
  let ts_v : Fin 6 → Bool := fun j =>
    xor (xor (k_v j 0 % 2 = 1) (k_v j 1 % 2 = 1)) (xor (k_v j 2 % 2 = 1) (k_v j 3 % 2 = 1))
  have hw_col_eq : ∀ j : Fin 6, extractCol w j = mogCol p (h j) (tops_v j) := by
    intro j
    have hc := col_eq_mogCol (extractCol w j)
    rw [hvp_col j, hvp_proj j] at hc
    exact hc
  have hy_match : ∀ j : Fin 6, j.val ≤ 5 →
      colMatches m (mogCol p (h j) (tops_v j)) (ts_v j) (y j) := by
    intro j _
    refine ⟨k_v j, ?_, rfl⟩
    intro r'
    rw [← hw_col_eq j]
    have hi := hvm (mogIdx j r')
    have hdecomp : ∀ (z : Int) (b : Bool), z % 2 = boolToInt m →
        (b = true ↔ (z - boolToInt m) / 2 % 2 = 1) →
        z = boolToInt m + 2 * boolToInt b + 4 * ((z - boolToInt m - 2 * boolToInt b) / 4) := by
      intro z b hz hiff
      cases m <;> cases b <;> simp only [boolToInt_false, boolToInt_true] at hz hiff ⊢
      · have hne : (z - 0) / 2 % 2 ≠ 1 := fun h => Bool.noConfusion (hiff.mpr h)
        omega
      · have heq : (z - 0) / 2 % 2 = 1 := hiff.mp trivial
        omega
      · have hne : (z - 1) / 2 % 2 ≠ 1 := fun h => Bool.noConfusion (hiff.mpr h)
        omega
      · have heq : (z - 1) / 2 % 2 = 1 := hiff.mp trivial
        omega
    exact hdecomp (y j r') (extractCol w j r') hi (by simp only [y, w, extractCol, decide_eq_true_eq])
  have hv_golay : inGolay w := ⟨p, hvp_col, hvp_top, ⟨a, b, c, hvp_proj⟩⟩
  have hv_wt4 : golayWeight w % 4 = 0 := (golay_weight_props w hv_golay).1
  have hts_v_sum : prefixXor ts_v 5 = m := by
    have hcs : ∀ j : Fin 6,
        (sum4 (y j) - 4 * boolToInt m - 2 * (colWeight (extractCol w j) : Int)) % 8 =
          4 * boolToInt (ts_v j) := by
      intro j
      have hc := (colMatches_to_leech_col m (mogCol p (h j) (tops_v j)) (ts_v j) (y j)
        (hy_match j (by omega))).2.2
      rw [← hw_col_eq j] at hc
      exact hc
    have hs0 := hcs 0; have hs1 := hcs 1; have hs2 := hcs 2
    have hs3 := hcs 3; have hs4 := hcs 4; have hs5 := hcs 5
    have hvsum_y : vec24Sum v = sum4 (y 0) + sum4 (y 1) + sum4 (y 2) +
        sum4 (y 3) + sum4 (y 4) + sum4 (y 5) := rfl
    rw [hvsum_y] at hvsum
    simp only [golayWeight] at hv_wt4
    have hmod2 : (boolToInt (ts_v 0) + boolToInt (ts_v 1) + boolToInt (ts_v 2) +
        boolToInt (ts_v 3) + boolToInt (ts_v 4) + boolToInt (ts_v 5)) % 2 = boolToInt m := by
      cases m <;> simp only [boolToInt_false, boolToInt_true] at hvsum hs0 hs1 hs2 hs3 hs4 hs5 ⊢ <;> omega
    rw [boolToInt_xor6, ← prefixXor5_eq ts_v] at hmod2
    cases hpx : prefixXor ts_v 5 <;> cases hm_v : m
    · rfl
    · rw [hpx, hm_v] at hmod2; simp only [boolToInt_false, boolToInt_true] at hmod2; omega
    · rw [hpx, hm_v] at hmod2; simp only [boolToInt_false, boolToInt_true] at hmod2; omega
    · rfl
  have hy_pm : prefixMatches m p h 5 p m y := by
    refine ⟨tops_v, ts_v, hy_match, ?_, hts_v_sum⟩
    rw [prefixXor5_eq tops_v]
    exact hvp_top
  have hle := hopt5 y hy_pm
  have hcost_v : prefixCost r y 5 = sqDist r v := by
    simp only [prefixCost, colSqDist, sqDist, vec24Sum, sum6, y, extractCol]
  rw [← hcost_v]
  exact hle

private lemma leechDecode_mem_and_optimal (r : Fin 24 → Int) :
    inLeech (leechDecode r) ∧
    (∀ v : Fin 24 → Int, inLeech v → sqDist r (leechDecode r) ≤ sqDist r v) := by
  let P : (Fin 24 → Int) → Int → Prop := fun x cost => inLeech x ∧ cost = sqDist r x
  have hbranch : ∀ m p : Bool, ∀ a b c : Fin 4,
      P (hexBranchDecode r m p a b c).1 (hexBranchDecode r m p a b c).2 := by
    intro m p a b c
    have hp := hexBranchDecode_props r m p a b c
    exact ⟨hp.1, hp.2.1⟩
  have hmin :=
    minOverBool_spec (P := P) (fun m =>
      minOverBool fun p =>
        minOverFin4 fun a =>
          minOverFin4 fun b =>
            minOverFin4 fun c => hexBranchDecode r m p a b c)
    (fun m => (minOverBool_spec (P := P) _ (fun p =>
      (minOverFin4_spec (P := P) _ (fun a =>
        (minOverFin4_spec (P := P) _ (fun b =>
          (minOverFin4_spec (P := P) _ (fun c => hbranch m p a b c)).1)).1)).1)).1)
  refine ⟨hmin.1.1, ?_⟩
  intro v hv
  obtain ⟨m, hvm, ⟨p, hvp_col, hvp_top, ⟨a, b, c, hvp_proj⟩⟩, hvsum⟩ := hv
  have hle_m := hmin.2 m
  have hle_p := (minOverBool_spec (P := P)
    (fun p => minOverFin4 fun a => minOverFin4 fun b => minOverFin4 fun c => hexBranchDecode r m p a b c)
    (fun p => (minOverFin4_spec (P := P) _ (fun a =>
      (minOverFin4_spec (P := P) _ (fun b =>
        (minOverFin4_spec (P := P) _ (fun c => hbranch m p a b c)).1)).1)).1)).2 p
  have hle_a := (minOverFin4_spec (P := P)
    (fun a => minOverFin4 fun b => minOverFin4 fun c => hexBranchDecode r m p a b c)
    (fun a => (minOverFin4_spec (P := P) _ (fun b =>
      (minOverFin4_spec (P := P) _ (fun c => hbranch m p a b c)).1)).1)).2 a
  have hle_b := (minOverFin4_spec (P := P)
    (fun b => minOverFin4 fun c => hexBranchDecode r m p a b c)
    (fun b => (minOverFin4_spec (P := P) _ (fun c => hbranch m p a b c)).1)).2 b
  have hle_c := (minOverFin4_spec (P := P)
    (fun c => hexBranchDecode r m p a b c)
    (fun c => hbranch m p a b c)).2 c
  have hle_branch := (hexBranchDecode_props r m p a b c).2.2 v hvm ⟨hvp_col, hvp_top, hvp_proj⟩ hvsum
  have hcost_eq : (minOverBool fun m => minOverBool fun p => minOverFin4 fun a =>
      minOverFin4 fun b => minOverFin4 fun c => hexBranchDecode r m p a b c).2 =
      sqDist r (leechDecode r) := hmin.1.2
  rw [← hcost_eq]
  exact Int.le_trans hle_m (Int.le_trans hle_p (Int.le_trans hle_a
    (Int.le_trans hle_b (Int.le_trans hle_c hle_branch))))

private lemma leechDecode_bdd (v e : Fin 24 → Int) (hv : inLeech v) (he : sqNorm e < 8) :
    leechDecode (vecAdd v e) = v := by
  obtain ⟨hmem, hopt⟩ := leechDecode_mem_and_optimal (vecAdd v e)
  have hdist_v : sqDist (vecAdd v e) v = sqNorm e := by
    refine vec24Sum_congr _ _ (fun i => ?_)
    simp only [vecAdd]
    have hsub : v i + e i - v i = e i := by omega
    rw [hsub]
  have hd1 : sqDist (vecAdd v e) (leechDecode (vecAdd v e)) < 8 := by
    have := hopt v hv
    omega
  have hd2 : sqDist (vecAdd v e) v < 8 := by omega
  exact leech_packing_unique (vecAdd v e) (leechDecode (vecAdd v e)) v hmem hv hd1 hd2

/-! ### Section 4: Concrete Norm-7 Certifications and Main Theorem -/

private lemma errWeight7A_norm : sqNorm errWeight7A = 7 := by decide
private lemma errWeight7B_norm : sqNorm errWeight7B = 7 := by decide

end OMA.S_mo_84586

theorem OMA.solution : type_of% @OMA.S_mo_84586.main := by
  open OMA.S_mo_84586 in
  refine ⟨⟨hexacode_props, golay_zero, golay_xor, golay_weight_props⟩,
          ⟨leech_zero, leech_neg, leech_add, leech_sqNorm_props,
           ⟨leechMin1_ok.1, leechMin1_ok.2, leechMin2_ok.1, leechMin2_ok.2,
            leechMin3_ok.1, leechMin3_ok.2⟩,
           leech_packing_unique⟩,
          ⟨fun r => (leechDecode_mem_and_optimal r).1,
           fun r v hv => (leechDecode_mem_and_optimal r).2 v hv,
           leechDecode_bdd⟩,
          ⟨errWeight7A_norm, errWeight7B_norm,
           leechDecode_bdd leechMin1 errWeight7A leechMin1_ok.1 (by rw [errWeight7A_norm]; omega),
           leechDecode_bdd leechMin1 errWeight7B leechMin1_ok.1 (by rw [errWeight7B_norm]; omega),
           leechDecode_bdd leechMin2 errWeight7A leechMin2_ok.1 (by rw [errWeight7A_norm]; omega),
           leechDecode_bdd leechMin2 errWeight7B leechMin2_ok.1 (by rw [errWeight7B_norm]; omega),
           leechDecode_bdd leechMin3 errWeight7A leechMin3_ok.1 (by rw [errWeight7A_norm]; omega),
           leechDecode_bdd leechMin3 errWeight7B leechMin3_ok.1 (by rw [errWeight7B_norm]; omega)⟩⟩
