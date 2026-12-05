import OMAStatements.S_mo_384717

/-!
# Proof for MathOverflow 384717

Proves `OMA.S_mo_384717.main`: an everywhere convergent real analytic power series
`f x = ∑' k, p k (fun _ => x)` with `c * ‖x‖ ^ d ≤ p d (fun _ => x)` (`d > 0`, `c > 0`)
and `0 ≤ p k (fun _ => x)` for all `k > d` is proper.
Bounding the lower-degree terms `k < d` by `‖p k‖ * ‖x‖ ^ k` yields coercivity
`f x ≥ c * ‖x‖ ^ d - (∑ k < d, ‖p k‖) * ‖x‖ ^ (d - 1) → ∞` as `‖x‖ → ∞`, so preimages
of compact (hence bounded below and closed) subsets of `ℝ` are closed subsets of a compact ball.
-/

open Set

/-- An everywhere convergent power series satisfying the uniform degree-`d` coercivity and
nonnegative-tail conditions defines a proper map. -/
theorem OMA.solution : type_of% @OMA.S_mo_384717.main := by
  intro n f p d c hd hc hfa hf_sum hpd hpos
  have hf_cont : Continuous f := continuousOn_univ.mp hfa.continuousOn
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf_cont, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.bddAbove
  let S : ℝ := ∑ k ∈ Finset.range d, ‖p k‖
  let M : ℝ := max 1 ((|R| + S + 1) / c)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_bound : |R| + S + 1 ≤ c * M := by
    have h1 : (|R| + S + 1) / c ≤ M := le_max_right _ _
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp h1
  have hsub : f ⁻¹' K ⊆ Metric.closedBall (0 : OMA.S_mo_384717.Domain n) M := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    have hx_gt : M < ‖x‖ := lt_of_not_ge hlt
    have hx_ge1 : 1 ≤ ‖x‖ := le_trans hM_ge1 hx_gt.le
    have hx_pow_d1 : 1 ≤ ‖x‖ ^ (d - 1) := one_le_pow₀ hx_ge1
    have hlow_sum : -(S * ‖x‖ ^ (d - 1)) ≤ ∑ k ∈ Finset.range d, p k (fun _ => x) := by
      have hterm : ∀ k ∈ Finset.range d, -(‖p k‖ * ‖x‖ ^ (d - 1)) ≤ p k (fun _ => x) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hnorm : |p k (fun _ => x)| ≤ ‖p k‖ * ‖x‖ ^ k := by
          simpa [Real.norm_eq_abs, Finset.prod_const, Finset.card_fin] using
            (p k).le_opNorm (fun _ : Fin k => x)
        have hpow : ‖x‖ ^ k ≤ ‖x‖ ^ (d - 1) :=
          pow_le_pow_right₀ hx_ge1 (by omega)
        have hmul : ‖p k‖ * ‖x‖ ^ k ≤ ‖p k‖ * ‖x‖ ^ (d - 1) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        linarith [(abs_le.mp (le_trans hnorm hmul)).1]
      have hsum := Finset.sum_le_sum hterm
      simpa [S, Finset.sum_neg_distrib, Finset.sum_mul] using hsum
    have hsplit := ((hf_sum x).summable.sum_add_tsum_nat_add (d + 1)).symm
    have hfx_eq : f x = (∑ k ∈ Finset.range d, p k (fun _ => x)) + p d (fun _ => x) +
        ∑' k, p (k + (d + 1)) (fun _ => x) := by
      rw [← (hf_sum x).tsum_eq, hsplit, Finset.sum_range_succ]
    have htail : 0 ≤ ∑' k, p (k + (d + 1)) (fun _ => x) :=
      tsum_nonneg fun k => hpos (k + (d + 1)) (by omega) x
    have hpd_lb : c * ‖x‖ * ‖x‖ ^ (d - 1) ≤ p d (fun _ => x) := by
      have hpow_d : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd]
        rw [pow_succ']
      rw [mul_assoc, ← hpow_d]
      exact hpd x
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hfx_lb : (|R| + 1) * ‖x‖ ^ (d - 1) < f x := by
      have hcx : |R| + S + 1 < c * ‖x‖ := lt_of_le_of_lt hM_bound (mul_lt_mul_of_pos_left hx_gt hc)
      have hpos_pow : 0 < ‖x‖ ^ (d - 1) := lt_of_lt_of_le zero_lt_one hx_pow_d1
      have hmul_lt : (|R| + 1) * ‖x‖ ^ (d - 1) < (c * ‖x‖ - S) * ‖x‖ ^ (d - 1) :=
        mul_lt_mul_of_pos_right (by linarith) hpos_pow
      linarith
    have hR_lt : R < f x := by
      calc
        R ≤ |R| := le_abs_self R
        _ < |R| + 1 := by linarith
        _ = (|R| + 1) * 1 := by ring
        _ ≤ (|R| + 1) * ‖x‖ ^ (d - 1) := mul_le_mul_of_nonneg_left hx_pow_d1 (by positivity)
        _ < f x := hfx_lb
    exact not_le_of_gt hR_lt (hR hx)
  exact (isCompact_closedBall (0 : OMA.S_mo_384717.Domain n) M).of_isClosed_subset
    (hK.isClosed.preimage hf_cont) hsub
