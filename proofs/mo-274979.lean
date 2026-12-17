import OMAStatements.S_mo_274979

namespace OMA.P_mo_274979

open OMA.S_mo_274979

private theorem wall_nef_plus (F : Rank2FlipData) :
    pair F.D1 F.C1plus = 0 ∧ 0 ≤ pair F.D1 F.C2plus := by
  constructor
  · rw [F.flip_sign_reversal F.D1, F.D1_contracts_C1]
    exact Int.mul_zero _
  · exact Int.le_of_lt F.D1_pos_C2plus

private theorem neg_mul_pos_lt_zero {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    -a * b < 0 := by
  have hmul : 0 < a * b := Int.mul_pos ha hb
  rw [Int.neg_mul]
  omega

private theorem neg_mul_neg_gt_zero {a b : Int} (ha : 0 < a) (hb : b < 0) :
    0 < -a * b := by
  have hb' : 0 < -b := by omega
  have hmul : 0 < a * (-b) := Int.mul_pos ha hb'
  rw [Int.mul_neg] at hmul
  rw [Int.neg_mul]
  exact hmul

private theorem ampleX_not_semiAmplePlus (F : Rank2FlipData) (D2 : Int × Int)
    (h1 : 0 < pair D2 F.C1) (h2 : 0 < pair D2 F.C2) :
    F.baseLocusInR D2 ∧ ¬ F.semiAmplePlus D2 := by
  constructor
  · exact F.ampleX_implies_baseLocusInR D2 ⟨h1, h2⟩
  · intro hsa
    have hnef := (F.semiAmplePlus_implies_nefPlus D2 hsa).1
    have hneg : pair D2 F.C1plus < 0 := by
      rw [F.flip_sign_reversal D2]
      exact neg_mul_pos_lt_zero F.flipScale_pos h1
    omega

private theorem plus_chamber_semiAmplePlus (F : Rank2FlipData) (D2 : Int × Int)
    (h1 : pair D2 F.C1 < 0) (h2 : 0 < pair D2 F.C2plus) :
    F.semiAmplePlus D2 := by
  apply F.amplePlus_implies_semiAmplePlus D2
  refine ⟨?_, h2⟩
  rw [F.flip_sign_reversal D2]
  exact neg_mul_neg_gt_zero F.flipScale_pos h1

private theorem concrete_flip_model :
    ∃ (F : Rank2FlipData) (D2 D2' D2'' : Int × Int),
      (F.baseLocusInR D2 ∧ ¬ F.semiAmplePlus D2) ∧
      (pair D2' F.C1 < 0 ∧ ¬ F.semiAmplePlus D2') ∧
      (pair D2'' F.C1 < 0 ∧ F.semiAmplePlus D2'') := by
  let F : Rank2FlipData :=
    { D1 := (1, 0)
      C1 := (0, 1)
      C1plus := (0, -1)
      C2 := (1, 1)
      C2plus := (1, 1)
      flipScale := 1
      flipScale_pos := by decide
      D1_contracts_C1 := by decide
      D1_pos_C2 := by decide
      D1_pos_C2plus := by decide
      flip_sign_reversal := fun D => by
        unfold pair
        omega
      semiAmplePlus := fun D => 0 ≤ pair D (0, -1) ∧ 0 ≤ pair D (1, 1)
      semiAmplePlus_implies_nefPlus := fun _ h => h
      amplePlus_implies_semiAmplePlus := fun _ h => ⟨Int.le_of_lt h.1, Int.le_of_lt h.2⟩
      baseLocusInR := fun D => 0 < pair D (0, 1) ∧ 0 < pair D (1, 1)
      ampleX_implies_baseLocusInR := fun _ h => h }
  refine ⟨F, (1, 1), (0, -1), (2, -1), ?_, ?_, ?_⟩
  · exact ampleX_not_semiAmplePlus F (1, 1) (by decide) (by decide)
  · refine ⟨by decide, ?_⟩
    intro hsa
    have h2 := (F.semiAmplePlus_implies_nefPlus (0, -1) hsa).2
    have hneg : pair (0, -1) F.C2plus < 0 := by decide
    omega
  · exact ⟨by decide, plus_chamber_semiAmplePlus F (2, -1) (by decide) (by decide)⟩

end OMA.P_mo_274979

theorem OMA.solution : type_of% @OMA.S_mo_274979.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_274979.wall_nef_plus
  · exact OMA.P_mo_274979.ampleX_not_semiAmplePlus
  · exact OMA.P_mo_274979.plus_chamber_semiAmplePlus
  · exact OMA.P_mo_274979.concrete_flip_model
