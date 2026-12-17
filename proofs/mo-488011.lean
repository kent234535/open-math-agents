import OMAStatements.S_mo_488011

namespace OMA.S_mo_488011

private theorem mt_base_tri {S : StableCat} {T : ThomSystem S} {r : Int}
    (F : MadsenTillmannFamily T r) (d : Nat) :
    S.DistTri (S.shift (-r) (MT F d)) (MT F (d + 1)) (T.suspInf (F.B (d + 1))) := by
  have h := F.sphere_thom_tri d (T.negB (F.gamma (d + 1)))
  rw [F.pull_neg_gamma d, T.Th_triv, T.add_neg_zero, T.Th_zero] at h
  exact h

private theorem mt_rot_tri {S : StableCat} {T : ThomSystem S} {r : Int}
    (F : MadsenTillmannFamily T r) (d : Nat) :
    S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (S.shift (1 - r) (MT F d)) := by
  have h := S.rot_right (mt_base_tri F d)
  rw [S.shift_add] at h
  have h1 : (1 : Int) + -r = 1 - r := rfl
  rw [h1] at h
  exact h

private theorem mt_fiber_tri {S : StableCat} {T : ThomSystem S} {r : Int}
    (F : MadsenTillmannFamily T r) (d : Nat) :
    S.DistTri (S.shift (r - 1) (T.suspInf (F.B (d + 1)))) (MT F d) (S.shift r (MT F (d + 1))) := by
  have h1 := S.shift_tri r (mt_base_tri F d)
  rw [S.shift_add, Int.add_right_neg, S.shift_zero] at h1
  have h2 := S.rot_left h1
  rw [S.shift_add] at h2
  have h3 : (-1 : Int) + r = r - 1 := by
    rw [Int.add_comm]
    rfl
  rw [h3] at h2
  exact h2

end OMA.S_mo_488011

open OMA.S_mo_488011 in
theorem OMA.solution : type_of% @OMA.S_mo_488011.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S T r F d
    exact ⟨mt_base_tri F d, mt_rot_tri F d, mt_fiber_tri F d⟩
  · intro S T F d
    have h1 := mt_rot_tri F d
    have h2 := mt_fiber_tri F d
    have hz : (1 : Int) - 1 = 0 := rfl
    rw [hz, S.shift_zero] at h1 h2
    exact ⟨h1, h2⟩
  · intro S T F d
    have h1 := mt_rot_tri F d
    have h2 := mt_fiber_tri F d
    have ha : (1 : Int) - 2 = -1 := rfl
    have hb : (2 : Int) - 1 = 1 := rfl
    rw [ha] at h1
    rw [hb] at h2
    exact ⟨h1, h2⟩
  · intro S T F d
    have h1 := mt_rot_tri F d
    have h2 := mt_fiber_tri F d
    have ha : (1 : Int) - 4 = -3 := rfl
    have hb : (4 : Int) - 1 = 3 := rfl
    rw [ha] at h1
    rw [hb] at h2
    exact ⟨h1, h2⟩
