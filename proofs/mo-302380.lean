import OMAStatements.S_mo_302380
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open OMA.S_mo_302380 Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_302380.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro I j hj
    let mkD : (I → ℂ) → Dual I := fun g =>
      Finsupp.lsum ℂ (fun i => g i • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
    have inj : Function.Injective mkD := by
      intro g h he
      funext i
      have hi := congrArg (fun φ : Dual I => φ (Finsupp.single i 1)) he
      simpa only [mkD, Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.id_apply,
        smul_eq_mul, mul_one] using hi
    have big : #ℂ < #(Dual I) := by
      have lt : #I < #(I → ℂ) := by
        rw [mk_arrow,lift_id,lift_id]
        exact Cardinal.cantor' _ (by rw [mk_complex]; exact one_lt_aleph0.trans aleph0_lt_continuum)
      exact lt_of_le_of_lt (mk_le_of_injective hj) (lt.trans_le (mk_le_of_injective inj))
    have any (H : Type) (c : H → (ℕ → ℂ)) (hc : Function.Injective c) :
        ¬ ∃ f : H → Dual I, Function.Surjective f := by
      rintro ⟨f,hf⟩
      have bound := (mk_le_of_surjective hf).trans (mk_le_of_injective hc)
      rw [mk_arrow,lift_id,lift_id,mk_complex,mk_nat,continuum_power_aleph0] at bound
      exact big.not_ge (by rw [mk_complex]; exact bound)
    refine ⟨?_,any Fock (fun f => fun n => f n) (fun _ _ h => lp.ext h),any⟩
    rintro ⟨f,hf⟩
    exact big.not_ge (mk_le_of_surjective hf)
  · intro m n
    exact add_comm _ _
  · norm_num [fieldEntry]
  · norm_num [fieldEntry]
  · intro C
    obtain ⟨n,hn⟩ := exists_nat_gt (C^2)
    refine ⟨n+1,n,?_⟩
    rw [fieldEntry,if_pos rfl,if_neg (by omega),add_zero]
    nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
      Real.sqrt_nonneg ((n:ℝ)+1)]
