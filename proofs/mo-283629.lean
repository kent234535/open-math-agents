import OMAStatements.S_mo_283629
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

open OMA.S_mo_283629 Filter Topology
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_283629.main := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro M E V W ι top mE nE mV nV F H e a b L cover smooth loc
    constructor
    · rintro ⟨D,hd⟩ i j x hi hj f hf
      let s := writeIn (e j) (a j) f
      have h : readIn (e j) (a j) s =ᶠ[𝓝 (e j x)] f := by
        filter_upwards [(e j).open_target.mem_nhds ((e j).map_source hj)] with u hu
        simp only [readIn,s,writeIn,Equiv.apply_symm_apply,(e j).right_inv hu]
      have h₁ := hd s i x hi (smooth i j x hi hj f hf)
      have h₂ := hd s j x hj (hf.congr_of_eventuallyEq h)
      rw [loc _ _ _ h] at h₂
      change L (readIn (e i) (a i) s) (e i x) = _
      rw [← h₁,← h₂,Equiv.symm_apply_apply]
    · intro hc
      choose c h using cover
      refine ⟨fun s x => (b (c x) x).symm
        (L (readIn (e (c x)) (a (c x)) s) (e (c x) x)), ?_⟩
      intro s i x hi hs
      let j := c x
      have hg : modelChange (e j) (e i) (a j) (a i) (readIn (e i) (a i) s)
          =ᶠ[𝓝 (e j x)] readIn (e j) (a j) s := by
        have hj : x ∈ (e j).source := h x
        have mem : (e j).symm (e j x) ∈ (e i).source := by rwa [(e j).left_inv hj]
        filter_upwards [((e j).continuousAt_symm ((e j).map_source hj))
          ((e i).open_source.mem_nhds mem)] with u hu
        have hu' : (e j).symm u ∈ (e i).source := hu
        have eq : readIn (e i) (a i) s (e i ((e j).symm u)) =
            a i ((e j).symm u) (s ((e j).symm u)) := by
          unfold readIn
          rw [(e i).left_inv hu']
        unfold modelChange
        rw [eq,Equiv.symm_apply_apply]
        rfl
      have Hji := hc j i x (h x) hi _ hs
      rw [loc _ _ _ hg] at Hji
      change b i x ((b j x).symm (L (readIn (e j) (a j) s) (e j x))) = _
      rw [Hji,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  · intro E m n φ x v w hφ
    constructor
    · intro h
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
      intro f
      have g := h f f.contDiff.contDiffAt
      rw [fderiv_comp x f.differentiableAt hφ,f.fderiv] at g
      exact g
    · intro he f hf
      rw [fderiv_comp x (hf.differentiableAt (by simp)) hφ,
        ContinuousLinearMap.comp_apply,he]
  · intro E m n v h
    apply (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).mpr
    intro f
    have he := h f f.contDiff.contDiffAt
    have hf : (f : E → ℝ) ∘ Neg.neg = -(f : E → ℝ) := by
      funext x
      exact map_neg f x
    rw [hf,fderiv_neg,f.fderiv,neg_apply] at he
    exact CharZero.neg_eq_self_iff.mp he
