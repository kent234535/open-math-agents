import OMAStatements.S_mo_291032

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_291032.main := by
  intro X _ μ H _ _ _ _ _ _ F
  let S : Submodule ℂ (Lp H 2 μ) :=
    { carrier := {f : Lp H 2 μ | ∀ᵐ x ∂μ, F.P x (f x) = f x}
      zero_mem' := by
        filter_upwards [Lp.coeFn_zero H 2 μ] with x hx
        rw [hx, Pi.zero_apply, map_zero]
      add_mem' := by
        intro f g hf hg
        filter_upwards [hf, hg, Lp.coeFn_add f g] with x hfx hgx hadd
        rw [hadd, Pi.add_apply, map_add, hfx, hgx]
      smul_mem' := by
        intro c f hf
        filter_upwards [hf, Lp.coeFn_smul c f] with x hfx hsmul
        rw [hsmul, Pi.smul_apply, map_smul, hfx] }
  refine ⟨S, ?_, fun _ => Iff.rfl, fun f g => L2.inner_def (f : Lp H 2 μ) (g : Lp H 2 μ)⟩
  apply IsSeqClosed.isClosed
  intro u f hu htend
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, F.P x (u (φ n) x) = u (φ n) x :=
    ae_all_iff.mpr fun n => hu (φ n)
  filter_upwards [hφ, hall] with x hx_tend hx_fix
  have hP_tend : Filter.Tendsto (fun n => F.P x (u (φ n) x)) Filter.atTop (nhds (F.P x (f x))) :=
    (F.P x).continuous.continuousAt.tendsto.comp hx_tend
  have hEq : (fun n => F.P x (u (φ n) x)) = fun n => u (φ n) x := funext hx_fix
  rw [hEq] at hP_tend
  exact tendsto_nhds_unique hP_tend hx_tend
