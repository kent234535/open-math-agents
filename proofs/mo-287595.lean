import OMAStatements.S_mo_287595

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_287595.main := by
  intro K _ E hzero hnat A _ _ a
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp (E K[X] X).isUnit
  have h0 := hnat K[X] K (aeval (0 : K)) X
  rw [← hc, aeval_C, aeval_X, hzero, Units.val_one, Algebra.algebraMap_self_apply] at h0
  apply Units.ext
  have ha := hnat K[X] A (aeval a) X
  rw [← hc, aeval_C, aeval_X, h0, map_one] at ha
  exact ha.symm
