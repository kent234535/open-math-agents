import OMAStatements.S_mo_418731
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Interval.Finset.Nat

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_418731.main := by
  intro U hU
  have hf : (U : Filter ℕ) ≤ cofinite := by
    rcases U.le_cofinite_or_eq_pure with h | ⟨a, ha⟩
    · exact h
    · subst U
      exact (hU a (Ultrafilter.mem_pure.mpr rfl)).elim
  have transfer (P : ℕ → Prop) :
      Set.Infinite {p | P p} ↔ ∃ x : (U : Filter ℕ).Germ ℕ,
        (∀ k : ℕ, (k : (U : Filter ℕ).Germ ℕ) < x) ∧ x.LiftPred P := by
    rw [Set.infinite_iff_exists_gt]
    constructor
    · intro h
      let f := fun n => (h n).choose
      refine ⟨f, ?_, Germ.liftPred_coe.mpr (Eventually.of_forall fun n => (h n).choose_spec.1)⟩
      intro k
      have large : ∀ᶠ n in (U : Filter ℕ), k < n := by
        apply hf
        exact mem_cofinite.mpr ((Set.finite_Iic k).subset fun n hn => Nat.le_of_not_gt (show ¬ k < n from hn))
      exact (Germ.coe_lt (f := fun _ : ℕ => k) (g := f)).mpr
        (large.mono fun n hn => hn.trans (h n).choose_spec.2)
    · rintro ⟨x, hx, hp⟩ k
      revert hx hp
      refine Germ.inductionOn x ?_
      intro f hx hp
      have hk : ∀ᶠ n in (U : Filter ℕ), k < f n :=
        (Germ.coe_lt (f := fun _ : ℕ => k) (g := f)).mp (hx k)
      obtain ⟨n, hn, hn'⟩ := ((Germ.liftPred_coe.mp hp).and hk).exists
      exact ⟨f n, hn, hn'⟩
  exact ⟨transfer _, transfer _⟩
