import OMAStatements.S_mo_288146

/-!
# Proof of MO-288146: Consequences of the Definition of Perverse Sheaves
-/

namespace OMA.P_mo_288146

open OMA.S_mo_288146

/-! ## Part 1: Upper and Lower Cohomological Vanishing `[-d, 0]` -/

private theorem vanish_pos {d : Nat} (C : ConstructibleVerdierCtx d) (M : C.Obj)
    (hM : SatisfiesSupport C M) :
    ∀ i : Int, 0 < i → C.suppDim M i = none := by
  intro i hi
  have hle := hM i
  cases h : C.suppDim M i with
  | none => rfl
  | some s =>
    rw [h] at hle
    unfold suppDimLe at hle
    omega

private theorem dual_vanish_below {d : Nat} (C : ConstructibleVerdierCtx d) :
    ∀ (len : Nat) (N : C.Obj) (a : Int),
      SatisfiesSupport C N →
      (∀ j : Int, (j < a ∨ a + (len : Int) ≤ j) → C.suppDim N j = none) →
      ∀ i : Int, i < -(d : Int) → C.suppDim (C.dual N) i = none := by
  intro len
  induction len with
  | zero =>
    intro N a _ hbound i _
    apply C.dual_zero_sheaf N
    intro j
    apply hbound j
    omega
  | succ k ih =>
    intro N a hN hbound i hi
    have hlow : ∀ j : Int, j < a → C.suppDim N j = none :=
      fun j hj => hbound j (Or.inl hj)
    have hN'_supp : SatisfiesSupport C (C.truncGt N a) := by
      intro j
      rw [C.suppDim_truncGt]
      split
      · exact hN j
      · trivial
    have hN'_bound : ∀ j : Int, (j < a + 1 ∨ (a + 1) + (k : Int) ≤ j) →
        C.suppDim (C.truncGt N a) j = none := by
      intro j hj
      rw [C.suppDim_truncGt]
      split
      · rename_i hlt
        apply hbound j
        omega
      · rfl
    have h_trunc : C.suppDim (C.dual (C.truncGt N a)) i = none :=
      ih (C.truncGt N a) (a + 1) hN'_supp hN'_bound i hi
    have h_coh : C.suppDim (C.dual (C.shift (C.cohAt N a) (-a))) i = none := by
      rw [C.suppDim_dual_shift]
      have hconc : ∀ j : Int, j ≠ 0 → C.suppDim (C.cohAt N a) j = none := by
        intro j hj
        rw [C.suppDim_cohAt, if_neg hj]
      cases ha : C.suppDim N a with
      | none =>
        apply C.dual_zero_sheaf (C.cohAt N a)
        intro j
        rw [C.suppDim_cohAt]
        split
        · exact ha
        · rfl
      | some s =>
        have hs_le_d : s ≤ d := C.suppDim_le_dim N a s ha
        have hs_le_na : (s : Int) ≤ -a := by
          have h := hN a
          rw [ha] at h
          exact h
        have h0 : C.suppDim (C.cohAt N a) 0 = some s := by
          rw [C.suppDim_cohAt, if_pos rfl, ha]
        apply C.dual_sheaf_vanish_low (C.cohAt N a) s hconc h0 (i - -a)
        omega
    exact C.trunc_dual_exact_mid N a i hlow h_trunc h_coh

private theorem vanish_below {d : Nat} (C : ConstructibleVerdierCtx d) (M : C.Obj)
    (hDM : SatisfiesSupport C (C.dual M)) :
    ∀ i : Int, i < -(d : Int) → C.suppDim M i = none := by
  intro i hi
  rw [← C.suppDim_dual_dual M i]
  rcases C.bounded (C.dual M) with ⟨a, b, hbound⟩
  let len : Nat := (max 0 (b - a + 1)).toNat
  have hbound' : ∀ j : Int, (j < a ∨ a + (len : Int) ≤ j) → C.suppDim (C.dual M) j = none := by
    intro j hj
    apply hbound j
    omega
  exact dual_vanish_below C len (C.dual M) a hDM hbound' i hi

/-! ## Part 2: Smooth Curve (`d = 1`) — No Point-Supported Sections of `H^{-1}(M)` -/

private theorem smooth_curve_perverse (C : ConstructibleVerdierCtx 1) (M : C.Obj)
    (hM : IsPerverse C M) :
    (∀ i : Int, i ≠ -1 → i ≠ 0 → C.suppDim M i = none) ∧
    suppDimLe (C.suppDim M 0) 0 ∧
    C.suppDim (C.dual (C.cohAt M (-1))) 0 = none ∧
    ¬ HasPointSupportedSubsheaf C (C.cohAt M (-1)) := by
  rcases hM with ⟨hsupp, hcosupp⟩
  have hvan_pos : ∀ i : Int, 0 < i → C.suppDim M i = none := vanish_pos C M hsupp
  have hvan_low : ∀ i : Int, i < -1 → C.suppDim M i = none := vanish_below C M hcosupp
  have hvan_out : ∀ i : Int, i ≠ -1 → i ≠ 0 → C.suppDim M i = none := by
    intro i hm1 h0
    by_cases hgt : 0 < i
    · exact hvan_pos i hgt
    · exact hvan_low i (by omega)
  have h0_le : suppDimLe (C.suppDim M 0) 0 := hsupp 0
  have hD_coh_m1 : C.suppDim (C.dual (C.cohAt M (-1))) 0 = none := by
    have hDM1 : C.suppDim (C.dual M) 1 = none := vanish_pos C (C.dual M) hcosupp 1 (by omega)
    have htrunc_conc : ∀ j : Int, j ≠ 0 → C.suppDim (C.truncGt M (-1)) j = none := by
      intro j hj0
      rw [C.suppDim_truncGt]
      split
      · rename_i hlt
        exact hvan_pos j (by omega)
      · rfl
    have hDtrunc2 : C.suppDim (C.dual (C.truncGt M (-1))) (1 + 1) = none :=
      C.dual_sheaf_vanish_pos (C.truncGt M (-1)) htrunc_conc (1 + 1) (by omega)
    have hshift := C.trunc_dual_exact_right M (-1) 1 hvan_low hDM1 hDtrunc2
    rw [C.suppDim_dual_shift] at hshift
    exact hshift
  have hno_pt : ¬ HasPointSupportedSubsheaf C (C.cohAt M (-1)) := by
    rintro ⟨S, Q, hses, hS0⟩
    rcases C.ses_concentrated S (C.cohAt M (-1)) Q hses with ⟨hS_conc, _, hQ_conc⟩
    have hDQ1 : C.suppDim (C.dual Q) 1 = none :=
      C.dual_sheaf_vanish_pos Q hQ_conc 1 (by omega)
    have hDS0 : C.suppDim (C.dual S) 0 = none :=
      C.ses_dual_exact S (C.cohAt M (-1)) Q hses hD_coh_m1 hDQ1
    exact C.dual_point_sheaf_nonzero S hS_conc hS0 hDS0
  exact ⟨hvan_out, h0_le, hD_coh_m1, hno_pt⟩

/-! ## Part 3: Concrete Non-Trivial Model on a Smooth Curve (`d = 1`) -/

private structure CurveComplex where
  loc : Int → Nat
  sky : Int → Nat
  lo : Int
  hi : Int
  vanish : ∀ i : Int, (i < lo ∨ hi < i) → loc i = 0 ∧ sky i = 0

private def curveSuppDim (M : CurveComplex) (i : Int) : Option Nat :=
  if M.loc i > 0 then some 1
  else if M.sky i > 0 then some 0
  else none

private def curveDual (M : CurveComplex) : CurveComplex where
  loc := fun i => M.loc (-2 - i)
  sky := fun i => M.sky (-i)
  lo := min (-2 - M.hi) (-M.hi)
  hi := max (-2 - M.lo) (-M.lo)
  vanish := by
    intro i hi
    constructor
    · exact (M.vanish (-2 - i) (by omega)).1
    · exact (M.vanish (-i) (by omega)).2

private def curveShift (M : CurveComplex) (m : Int) : CurveComplex where
  loc := fun i => M.loc (i + m)
  sky := fun i => M.sky (i + m)
  lo := M.lo - m
  hi := M.hi - m
  vanish := by
    intro i hi
    exact M.vanish (i + m) (by omega)

private def curveCohAt (M : CurveComplex) (a : Int) : CurveComplex where
  loc := fun i => if i = 0 then M.loc a else 0
  sky := fun i => if i = 0 then M.sky a else 0
  lo := 0
  hi := 0
  vanish := by
    intro i hi
    have hne : i ≠ 0 := by omega
    simp [hne]

private def curveTruncGt (M : CurveComplex) (a : Int) : CurveComplex where
  loc := fun i => if a < i then M.loc i else 0
  sky := fun i => if a < i then M.sky i else 0
  lo := M.lo
  hi := M.hi
  vanish := by
    intro i hi
    have hv := M.vanish i hi
    constructor <;> split <;> omega

private def curveIsSES (S F Q : CurveComplex) : Prop :=
  (∀ i : Int, i ≠ 0 → S.loc i = 0 ∧ S.sky i = 0) ∧
  (∀ i : Int, i ≠ 0 → F.loc i = 0 ∧ F.sky i = 0) ∧
  (∀ i : Int, i ≠ 0 → Q.loc i = 0 ∧ Q.sky i = 0) ∧
  F.loc 0 = S.loc 0 + Q.loc 0 ∧
  F.sky 0 = S.sky 0 + Q.sky 0

private theorem curveSuppDim_none_iff (M : CurveComplex) (i : Int) :
    curveSuppDim M i = none ↔ M.loc i = 0 ∧ M.sky i = 0 := by
  unfold curveSuppDim
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · cases h
      · omega
  · intro ⟨h1, h2⟩
    rw [if_neg (by omega), if_neg (by omega)]

private def curveModel : ConstructibleVerdierCtx 1 where
  Obj := CurveComplex
  suppDim := curveSuppDim
  suppDim_le_dim := by
    intro M i s h
    unfold curveSuppDim at h
    split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h
  bounded := by
    intro M
    refine ⟨M.lo, M.hi, fun i hi => (curveSuppDim_none_iff M i).mpr (M.vanish i hi)⟩
  dual := curveDual
  shift := curveShift
  suppDim_shift := by
    intro M m i; rfl
  suppDim_dual_dual := by
    intro M i
    unfold curveSuppDim curveDual
    have h1 : -2 - (-2 - i) = i := by omega
    have h2 : - -i = i := by omega
    simp only [h1, h2]
  suppDim_dual_shift := by
    intro M m i
    unfold curveSuppDim curveDual curveShift
    have h1 : -2 - i + m = -2 - (i - m) := by omega
    have h2 : -i + m = -(i - m) := by omega
    simp only [h1, h2]
  cohAt := curveCohAt
  suppDim_cohAt := by
    intro M a i
    unfold curveSuppDim curveCohAt
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
      decide
  truncGt := curveTruncGt
  suppDim_truncGt := by
    intro M a i
    unfold curveSuppDim curveTruncGt
    by_cases hlt : a < i
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      decide
  dual_sheaf_vanish_pos := by
    intro F hconc p hp
    rw [curveSuppDim_none_iff]
    unfold curveDual
    exact ⟨((curveSuppDim_none_iff F (-2 - p)).mp (hconc (-2 - p) (by omega))).1,
           ((curveSuppDim_none_iff F (-p)).mp (hconc (-p) (by omega))).2⟩
  dual_sheaf_vanish_low := by
    intro F s hconc hF0 p hp
    rw [curveSuppDim_none_iff]
    dsimp only [curveDual]
    unfold curveSuppDim at hF0
    split at hF0
    · cases hF0
      exact ⟨((curveSuppDim_none_iff F (-2 - p)).mp (hconc (-2 - p) (by omega))).1,
             ((curveSuppDim_none_iff F (-p)).mp (hconc (-p) (by omega))).2⟩
    · split at hF0
      · cases hF0
        constructor
        · by_cases h2p : -2 - p = 0
          · rw [h2p]; omega
          · exact ((curveSuppDim_none_iff F (-2 - p)).mp (hconc (-2 - p) h2p)).1
        · exact ((curveSuppDim_none_iff F (-p)).mp (hconc (-p) (by omega))).2
      · cases hF0
  dual_zero_sheaf := by
    intro F hzero p
    rw [curveSuppDim_none_iff]
    unfold curveDual
    exact ⟨((curveSuppDim_none_iff F (-2 - p)).mp (hzero (-2 - p))).1,
           ((curveSuppDim_none_iff F (-p)).mp (hzero (-p))).2⟩
  dual_point_sheaf_nonzero := by
    intro S _ hS0 hnone
    rw [curveSuppDim_none_iff] at hnone
    dsimp only [curveDual] at hnone
    unfold curveSuppDim at hS0
    split at hS0
    · cases hS0
    · split at hS0
      · have h0 : (-0 : Int) = 0 := rfl
        rw [h0] at hnone
        omega
      · cases hS0
  trunc_dual_exact_mid := by
    intro M a i hlow htr hcoh
    rw [curveSuppDim_none_iff] at htr hcoh ⊢
    dsimp only [curveDual, curveTruncGt, curveShift, curveCohAt] at htr hcoh ⊢
    constructor
    · by_cases h1 : a < -2 - i
      · rw [if_pos h1] at htr; exact htr.1
      · by_cases h2 : -2 - i = a
        · have h3 : -2 - i + -a = 0 := by omega
          rw [if_pos h3] at hcoh
          rw [h2]; exact hcoh.1
        · exact ((curveSuppDim_none_iff M (-2 - i)).mp (hlow (-2 - i) (by omega))).1
    · by_cases h1 : a < -i
      · rw [if_pos h1] at htr; exact htr.2
      · by_cases h2 : -i = a
        · have h3 : -i + -a = 0 := by omega
          rw [if_pos h3] at hcoh
          rw [h2]; exact hcoh.2
        · exact ((curveSuppDim_none_iff M (-i)).mp (hlow (-i) (by omega))).2
  trunc_dual_exact_right := by
    intro M a i _ hDM _
    rw [curveSuppDim_none_iff] at hDM ⊢
    dsimp only [curveDual, curveShift, curveCohAt] at hDM ⊢
    constructor
    · split
      · rename_i heq
        have h : a = -2 - i := by omega
        rw [h]; exact hDM.1
      · rfl
    · split
      · rename_i heq
        have h : a = -i := by omega
        rw [h]; exact hDM.2
      · rfl
  IsShortExactSheaf := curveIsSES
  ses_concentrated := by
    intro S F Q ⟨hS, hF, hQ, _, _⟩
    exact ⟨fun i hi => (curveSuppDim_none_iff S i).mpr (hS i hi),
           fun i hi => (curveSuppDim_none_iff F i).mpr (hF i hi),
           fun i hi => (curveSuppDim_none_iff Q i).mpr (hQ i hi)⟩
  ses_dual_exact := by
    intro S F Q ⟨hS, _, _, _, hsky⟩ hDF0 _
    rw [curveSuppDim_none_iff] at hDF0 ⊢
    dsimp only [curveDual] at hDF0 ⊢
    have h0 : (-0 : Int) = 0 := rfl
    rw [h0] at hDF0 ⊢
    have hS_loc : S.loc (-2 - 0) = 0 := (hS (-2 - 0) (by omega)).1
    exact ⟨hS_loc, by omega⟩

/-- Shifted constant sheaf `ℚ_X[1]` on the smooth curve. -/
private def mLoc : CurveComplex where
  loc := fun i => if i = -1 then 1 else 0
  sky := fun _ => 0
  lo := -1
  hi := -1
  vanish := by
    intro i hi
    have hne : i ≠ -1 := by omega
    simp [hne]

/-- Skyscraper sheaf `i_* ℚ[0]` supported at a point on the smooth curve. -/
private def mSky : CurveComplex where
  loc := fun _ => 0
  sky := fun i => if i = 0 then 1 else 0
  lo := 0
  hi := 0
  vanish := by
    intro i hi
    have hne : i ≠ 0 := by omega
    simp [hne]

/-- Shifted skyscraper sheaf `i_* ℚ[1]` (sharp non-perverse counterexample). -/
private def mBad : CurveComplex where
  loc := fun _ => 0
  sky := fun i => if i = -1 then 1 else 0
  lo := -1
  hi := -1
  vanish := by
    intro i hi
    have hne : i ≠ -1 := by omega
    simp [hne]

/-- Zero complex on the smooth curve. -/
private def mZero : CurveComplex where
  loc := fun _ => 0
  sky := fun _ => 0
  lo := 0
  hi := 0
  vanish := fun _ _ => ⟨rfl, rfl⟩

private theorem part3_concrete_model :
    ∃ (C : ConstructibleVerdierCtx 1) (M_loc M_sky M_bad : C.Obj),
      IsPerverse C M_loc ∧ C.suppDim M_loc (-1) = some 1 ∧ C.suppDim M_loc 0 = none ∧
      IsPerverse C M_sky ∧ C.suppDim M_sky 0 = some 0 ∧ C.suppDim M_sky (-1) = none ∧
      SatisfiesSupport C M_bad ∧
      (∀ i : Int, i ≠ -1 → i ≠ 0 → C.suppDim M_bad i = none) ∧
      HasPointSupportedSubsheaf C (C.cohAt M_bad (-1)) ∧
      ¬ IsPerverse C M_bad := by
  refine ⟨curveModel, mLoc, mSky, mBad, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsPerverse curveModel mLoc
    constructor
    · intro i
      show suppDimLe (curveSuppDim mLoc i) (-i)
      unfold curveSuppDim mLoc
      by_cases hi : i = -1
      · subst hi; simp [suppDimLe]
      · simp [hi, suppDimLe]
    · intro i
      show suppDimLe (curveSuppDim (curveDual mLoc) i) (-i)
      unfold curveSuppDim curveDual mLoc
      by_cases hi : -2 - i = -1
      · have hi' : i = -1 := by omega
        subst hi'; simp [suppDimLe]
      · simp [hi, suppDimLe]
  · -- suppDim mLoc (-1) = some 1
    decide
  · -- suppDim mLoc 0 = none
    decide
  · -- IsPerverse curveModel mSky
    constructor
    · intro i
      show suppDimLe (curveSuppDim mSky i) (-i)
      unfold curveSuppDim mSky
      by_cases hi : i = 0
      · subst hi; simp [suppDimLe]
      · simp [hi, suppDimLe]
    · intro i
      show suppDimLe (curveSuppDim (curveDual mSky) i) (-i)
      unfold curveSuppDim curveDual mSky
      by_cases hi : -i = 0
      · have hi' : i = 0 := by omega
        subst hi'; simp [suppDimLe]
      · simp [hi, suppDimLe]
  · -- suppDim mSky 0 = some 0
    decide
  · -- suppDim mSky (-1) = none
    decide
  · -- SatisfiesSupport curveModel mBad
    intro i
    show suppDimLe (curveSuppDim mBad i) (-i)
    unfold curveSuppDim mBad
    by_cases hi : i = -1
    · subst hi; simp [suppDimLe]
    · simp [hi, suppDimLe]
  · -- vanishes outside {-1, 0}
    intro i hm1 _
    show curveSuppDim mBad i = none
    unfold curveSuppDim mBad
    simp [hm1]
  · -- HasPointSupportedSubsheaf curveModel (cohAt mBad (-1))
    refine ⟨mSky, mZero, ?_, by decide⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; unfold mSky; simp [hi]
    · intro i hi; unfold curveModel curveCohAt mBad; simp [hi]
    · intro i _; exact ⟨rfl, rfl⟩
    · decide
    · decide
  · -- ¬ IsPerverse curveModel mBad
    intro hP
    have h := hP.2 1
    have h1 : curveModel.suppDim (curveModel.dual mBad) 1 = some 0 := by decide
    rw [h1] at h
    unfold suppDimLe at h
    omega

end OMA.P_mo_288146

theorem OMA.solution : type_of% @OMA.S_mo_288146.main :=
  ⟨fun _ C M hM => OMA.P_mo_288146.vanish_pos C M hM,
   fun _ C M hDM => OMA.P_mo_288146.vanish_below C M hDM,
   fun C M hM => OMA.P_mo_288146.smooth_curve_perverse C M hM,
   OMA.P_mo_288146.part3_concrete_model⟩
