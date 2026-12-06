import OMAStatements.S_mo_216313

/-!
# Proof of MathOverflow 216313 (abstract pathwise compactness + uniqueness criterion)

On the full-measure event where relative sequential compactness, subsequential limit
identification, and pathwise uniqueness all hold, every subsequence of `n ↦ u n w` has a further
subsequence converging to the unique solution `x` of `Sol w`, so the full sequence converges to
`x`. Setting `U w := limUnder atTop (fun n => u n w)` gives `Sol w (U w)` and
`Tendsto (fun n => u n w) atTop (𝓝 (U w))` almost everywhere, and `AEMeasurable U μ` follows from
`aemeasurable_of_tendsto_metrizable_ae`.
-/

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_216313.main := by
  intro Ω E _ μ _ _ _ _ _ u Sol hu hcomp hid huniq
  classical
  have hconv : ∀ᵐ w ∂μ, ∃ x : E, Sol w x ∧ Tendsto (fun n => u n w) atTop (𝓝 x) := by
    filter_upwards [hcomp, hid, huniq] with w hcw hiw huw
    obtain ⟨r, hr_mono, x, hx_tend⟩ := hcw id strictMono_id
    have hx_sol : Sol w x := hiw r x hr_mono hx_tend
    refine ⟨x, hx_sol, ?_⟩
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hnext : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ dist (u n w) x := hfreq
    let s : ℕ → ℕ := Nat.rec
      (Classical.choose (hnext 0))
      (fun _ prev => Classical.choose (hnext (prev + 1)))
    have hs_step : ∀ k : ℕ, s k < s (k + 1) := by
      intro k
      have hge := (Classical.choose_spec (hnext (s k + 1))).1
      exact Nat.lt_of_succ_le hge
    have hs_mono : StrictMono s := strictMono_nat_of_lt_succ hs_step
    have hs_dist : ∀ k : ℕ, ε ≤ dist (u (s k) w) x := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hnext 0)).2
      | succ k => exact (Classical.choose_spec (hnext (s k + 1))).2
    obtain ⟨r', hr'_mono, y, hy_tend⟩ := hcw s hs_mono
    have hy_sol : Sol w y := hiw (s ∘ r') y (hs_mono.comp hr'_mono) hy_tend
    have hyx : y = x := huw y x hy_sol hx_sol
    rw [hyx] at hy_tend
    rw [Metric.tendsto_atTop] at hy_tend
    obtain ⟨N, hN⟩ := hy_tend ε hε
    have hlt := hN N le_rfl
    have hge := hs_dist (r' N)
    linarith
  let U : Ω → E := fun w => limUnder atTop (fun n => u n w)
  have hU_ae : ∀ᵐ w ∂μ, Sol w (U w) ∧ Tendsto (fun n => u n w) atTop (𝓝 (U w)) := by
    filter_upwards [hconv] with w ⟨x, hx_sol, hx_tend⟩
    have hUx : U w = x := hx_tend.limUnder_eq
    rw [hUx]
    exact ⟨hx_sol, hx_tend⟩
  have hU_meas : AEMeasurable U μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hu n).aemeasurable)
      (hU_ae.mono fun _ h => h.2)
  exact ⟨U, hU_meas, hU_ae⟩
