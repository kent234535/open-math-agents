import OMAStatements.S_mo_197787
import Mathlib

open OMA.S_mo_197787

namespace OMA.P_mo_197787

private lemma main_disproof : ¬ (∀ k t : ℕ, 1 ≤ k → k + 1 ≤ t →
    Subsingleton (Overlap ⧸ boundaries ((t : ℤ) - 2 * (k : ℤ)))) := by
  intro hmain
  have hsub : Subsingleton (Overlap ⧸ boundaries ((4 : ℕ) - 2 * (3 : ℕ) : ℤ)) :=
    hmain 3 4 (by omega) (by omega)
  have hm : ((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ) = -2 := by norm_num
  rw [hm] at hsub
  let g : Overlap := Finsupp.single (-1 : ℤ) (1 : ℂ)
  have hmem : g ∈ boundaries (-2) := by
    have hq : Submodule.Quotient.mk (p := boundaries (-2)) g = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp hq
  have hzero : ∀ f ∈ boundaries (-2), f (-1) = 0 := by
    intro f hf
    unfold boundaries at hf
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
      (fun c x _ hx => by simp [hx]) hf
    rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · have hne : (n : ℤ) ≠ -1 := by omega
      simp [Finsupp.single_apply, hne]
    · have hne : (-2 : ℤ) - (n : ℤ) ≠ -1 := by omega
      simp [Finsupp.single_apply, hne]
  have hg0 : g (-1) = 0 := hzero g hmem
  simp [g] at hg0

end OMA.P_mo_197787

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197787.main) :=
  OMA.P_mo_197787.main_disproof
