import OMAStatements.S_mo_207177
import Mathlib.Init

/-!
# Proof of `mo-207177`: Castelnuovo–Mumford regularity in multigraded case

Constructive, zero-`Classical.choice` (`[propext, Quot.sound]`) proof of all parts of
`OMA.S_mo_207177.main` in pure `Mathlib.Init`.
-/

namespace OMA.S_mo_207177

private theorem inMSCone_iff_polyhedron (i : Nat) (m1 m2 p1 p2 : Int) :
    InMSCone i m1 m2 p1 p2 ↔ InMSPolyhedron i m1 m2 p1 p2 := by
  constructor
  · rintro ⟨l1, l2, hsum, hp1, hp2⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · have hl1 : (l1 : Int) ≤ ((i - 1 : Nat) : Int) := by omega
      omega
    · have hl2 : (l2 : Int) ≤ ((i - 1 : Nat) : Int) := by omega
      omega
    · have htot : (l1 : Int) + (l2 : Int) = ((i - 1 : Nat) : Int) := by omega
      omega
  · rintro ⟨hi, hp1, hp2, hsum⟩
    by_cases hle : m1 ≤ p1
    · refine ⟨0, i - 1, by omega, ?_, ?_⟩
      · have h0 : ((0 : Nat) : Int) = 0 := rfl
        rw [h0]
        omega
      · exact hp2
    · let l1 : Nat := (m1 - p1).toNat
      have hl1_eq : (l1 : Int) = m1 - p1 := by
        dsimp only [l1]
        omega
      have hl1_le : l1 ≤ i - 1 := by omega
      refine ⟨l1, (i - 1) - l1, by omega, ?_, ?_⟩
      · omega
      · have hl2_eq : (((i - 1) - l1 : Nat) : Int) = ((i - 1 : Nat) : Int) - (l1 : Int) := by
          omega
        omega

private theorem bigraded_upward_closed (vanishes : LocalCohomVanishing)
    (m1 m2 n1 n2 : Int) (hm1 : m1 ≤ n1) (hm2 : m2 ≤ n2)
    (hreg : IsBigradedRegular vanishes m1 m2) :
    IsBigradedRegular vanishes n1 n2 := by
  refine ⟨?_, ?_⟩
  · intro p1 p2 hp
    apply hreg.1 p1 p2
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · intro i p1 p2 hi hcone
    apply hreg.2 i p1 p2 hi
    rw [inMSCone_iff_polyhedron] at hcone ⊢
    rcases hcone with ⟨hi1, hp1, hp2, hsum⟩
    exact ⟨hi1, by omega, by omega, by omega⟩

private theorem totalDegReg_implies_bigraded (vanishes : LocalCohomVanishing) (r m1 m2 : Int)
    (htot : TotalDegRegLe vanishes r) (hr : r ≤ m1 + m2) :
    IsBigradedRegular vanishes m1 m2 := by
  refine ⟨?_, ?_⟩
  · intro p1 p2 hp
    apply htot 0 p1 p2
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · intro i p1 p2 hi hcone
    rw [inMSCone_iff_polyhedron] at hcone
    rcases hcone with ⟨_hi1, _hp1, _hp2, hsum⟩
    apply htot i p1 p2
    have hi_eq : ((i - 1 : Nat) : Int) = (i : Int) - 1 := by omega
    omega

private theorem p1p1Shift_regular_iff (a b m1 m2 : Int) :
    IsBigradedRegular (p1p1ShiftVanishes a b) m1 m2 ↔ (a ≤ m1 ∧ b ≤ m2) := by
  constructor
  · intro hreg
    have hm1 : a ≤ m1 := by
      by_cases hlt : a ≤ m1
      · exact hlt
      · have hfalse : p1p1ShiftVanishes a b 2 (a - 2) (max b (m2 + 1)) := by
          apply hreg.2 2 (a - 2) (max b (m2 + 1)) (by decide)
          rw [inMSCone_iff_polyhedron]
          have h1 : ((2 - 1 : Nat) : Int) = 1 := rfl
          refine ⟨by decide, by omega, ?_, ?_⟩
          · have hm2_le : m2 + 1 ≤ max b (m2 + 1) := Int.le_max_right b (m2 + 1)
            omega
          · have hm2_le : m2 + 1 ≤ max b (m2 + 1) := Int.le_max_right b (m2 + 1)
            omega
        unfold p1p1ShiftVanishes at hfalse
        rw [if_pos rfl] at hfalse
        have hb_le : b ≤ max b (m2 + 1) := Int.le_max_left b (m2 + 1)
        exact False.elim (hfalse (Or.inl ⟨Int.le_refl (a - 2), hb_le⟩))
    have hm2 : b ≤ m2 := by
      by_cases hlt : b ≤ m2
      · exact hlt
      · have hfalse : p1p1ShiftVanishes a b 2 (max a (m1 + 1)) (b - 2) := by
          apply hreg.2 2 (max a (m1 + 1)) (b - 2) (by decide)
          rw [inMSCone_iff_polyhedron]
          have h1 : ((2 - 1 : Nat) : Int) = 1 := rfl
          refine ⟨by decide, ?_, by omega, ?_⟩
          · have hm1_le : m1 + 1 ≤ max a (m1 + 1) := Int.le_max_right a (m1 + 1)
            omega
          · have hm1_le : m1 + 1 ≤ max a (m1 + 1) := Int.le_max_right a (m1 + 1)
            omega
        unfold p1p1ShiftVanishes at hfalse
        rw [if_pos rfl] at hfalse
        have ha_le : a ≤ max a (m1 + 1) := Int.le_max_left a (m1 + 1)
        exact False.elim (hfalse (Or.inr ⟨ha_le, Int.le_refl (b - 2)⟩))
    exact ⟨hm1, hm2⟩
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · intro p1 p2 _hp
      unfold p1p1ShiftVanishes
      trivial
    · intro i p1 p2 hi hcone
      rw [inMSCone_iff_polyhedron] at hcone
      rcases hcone with ⟨_hi1, hp1, hp2, hsum⟩
      unfold p1p1ShiftVanishes
      by_cases hi2 : i = 2
      · rw [if_pos hi2]
        subst hi2
        have h1 : ((2 - 1 : Nat) : Int) = 1 := rfl
        rw [h1] at hp1 hp2
        rintro (⟨h1', _⟩ | ⟨_, h2'⟩) <;> omega
      · rw [if_neg hi2]
        by_cases hi3 : i = 3
        · rw [if_pos hi3]
          subst hi3
          have h2 : ((3 - 1 : Nat) : Int) = 2 := rfl
          rw [h2] at hsum
          rintro ⟨h1', h2'⟩
          omega
        · rw [if_neg hi3]
          trivial

end OMA.S_mo_207177

theorem OMA.solution : type_of% @OMA.S_mo_207177.main :=
  ⟨OMA.S_mo_207177.inMSCone_iff_polyhedron,
   OMA.S_mo_207177.bigraded_upward_closed,
   OMA.S_mo_207177.totalDegReg_implies_bigraded,
   OMA.S_mo_207177.p1p1Shift_regular_iff⟩
