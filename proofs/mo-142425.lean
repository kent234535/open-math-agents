import OMAStatements.S_mo_142425

open OMA.S_mo_142425

namespace OMA.P_mo_142425

private lemma modReg_iff (P : CohomologyProfile) (m : Int) :
    ModuleRegular P m ↔
      SheafRegular P m ∧
      (∀ d : Int, d > m → P.dimH 0 d = 0) ∧
      (∀ d : Int, d ≥ m → P.dimH 1 d = 0) := by
  constructor
  · intro hMod
    refine ⟨?_, ?_, ?_⟩
    · intro j hj d hdj
      rw [P.serre_comparison j hj d]
      exact hMod (j + 1) d (by omega)
    · intro d hdm
      exact hMod 0 d (by omega)
    · intro d hdm
      exact hMod 1 d (by omega)
  · rintro ⟨hSh, h0, h1⟩ i d hdi
    cases i with
    | zero => exact h0 d (by omega)
    | succ k =>
        cases k with
        | zero => exact h1 d (by omega)
        | succ j =>
            have hcmp := P.serre_comparison (j + 1) (by omega) d
            rw [← hcmp]
            exact hSh (j + 1) (by omega) d (by omega)

/-- Cohomology profile of the saturated ideal module `S(-1)` of a point on `P^1`,
    with sheafification `O_(P^1)(-1)`. -/
private def p1PointProfile : CohomologyProfile where
  dimH := fun i d =>
    match i with
    | 2 => if d ≤ -1 then (-d).toNat else 0
    | _ => 0
  dimSheafH := fun j d =>
    match j with
    | 0 => if 1 ≤ d then d.toNat else 0
    | 1 => if d ≤ -1 then (-d).toNat else 0
    | _ => 0
  dimMod := fun d => if 1 ≤ d then d.toNat else 0
  serre_comparison := fun j hj d => by
    cases j with
    | zero => omega
    | succ k =>
        cases k with
        | zero => rfl
        | succ _ => rfl
  exact_euler := fun d => by
    simp

private lemma p1Point_sheafReg_one : SheafRegular p1PointProfile 1 := by
  intro j hj d hdj
  cases j with
  | zero => omega
  | succ k =>
      cases k with
      | zero =>
          change (if d ≤ -1 then (-d).toNat else 0) = 0
          have hnot : ¬ (d ≤ -1) := by omega
          simp [hnot]
      | succ _ => rfl

private lemma p1Point_not_sheafReg_zero : ¬ SheafRegular p1PointProfile 0 := by
  intro h0
  have h := h0 1 (by omega) (-1) (by omega)
  change (if (-1 : Int) ≤ -1 then (-(-1 : Int)).toNat else 0) = 0 at h
  exact absurd h (by decide)

end OMA.P_mo_142425

theorem OMA.solution : type_of% @OMA.S_mo_142425.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P m hMod
    exact ((OMA.P_mo_142425.modReg_iff P m).mp hMod).1
  · exact OMA.P_mo_142425.modReg_iff
  · intro P h0 h1 m
    rw [OMA.P_mo_142425.modReg_iff P m]
    constructor
    · intro h; exact h.1
    · intro hSh; exact ⟨hSh, fun d _ => h0 d, fun d _ => h1 d⟩
  · intro P r
    constructor
    · intro m
      rfl
    · intro hne m hmr hMod
      have h1 := hMod 1 (r - 1) (by omega)
      change (if r - 1 < r then P.dimSheafH 0 (r - 1) else 0) = 0 at h1
      have hlt : r - 1 < r := by omega
      simp [hlt] at h1
      exact hne h1
  · intro r hr
    refine ⟨truncateProfile OMA.P_mo_142425.p1PointProfile r, ?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_142425.p1Point_sheafReg_one
    · exact OMA.P_mo_142425.p1Point_not_sheafReg_zero
    · rw [OMA.P_mo_142425.modReg_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro j hj d hdj
        exact OMA.P_mo_142425.p1Point_sheafReg_one j hj d (by omega)
      · intro d _
        rfl
      · intro d hdr
        change (if d < r then OMA.P_mo_142425.p1PointProfile.dimSheafH 0 d else 0) = 0
        have hnot : ¬ (d < r) := by omega
        simp [hnot]
    · intro m hmr hMod
      have h1 := hMod 1 (r - 1) (by omega)
      change (if r - 1 < r then (if 1 ≤ r - 1 then (r - 1).toNat else 0) else 0) = 0 at h1
      have hlt : r - 1 < r := by omega
      have hge : 1 ≤ r - 1 := by omega
      simp [hlt, hge] at h1
      omega
