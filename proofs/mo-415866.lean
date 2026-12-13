import OMAStatements.S_mo_415866

open MeasureTheory
open scoped Classical

private abbrev badSet : Set ℝ :=
  {x : ℝ | ∃ c : ℝ, 0 < c ∧
    ∀ (p : ℤ) (q : ℕ), 0 < q → c / (q : ℝ) ^ 2 < |x - (p : ℝ) / (q : ℝ)|}

private lemma dimH_Icc_unit_le (n : ℤ) : dimH (Set.Icc (n : ℝ) ((n : ℝ) + 1)) ≤ 1 := by
  refine dimH_le fun d hd_top => ?_
  by_contra hnot
  have hd_gt : (1 : ℝ) < (d : ℝ) := by
    have h1 : (1 : ENNReal) < (d : ENNReal) := lt_of_not_ge hnot
    exact_mod_cast h1
  let t : ∀ N : ℕ, Fin (N + 1) → Set ℝ := fun N i =>
    Set.Icc ((n : ℝ) + (i.1 : ℝ) / ((N : ℝ) + 1))
      ((n : ℝ) + ((i.1 : ℝ) + 1) / ((N : ℝ) + 1))
  let rad : ℕ → ENNReal := fun N => ENNReal.ofReal (1 / ((N : ℝ) + 1))
  have hrad : Filter.Tendsto rad Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    exact h2
  have hdiam : ∀ᶠ N in Filter.atTop, ∀ i : Fin (N + 1), Metric.ediam (t N i) ≤ rad N := by
    refine Filter.Eventually.of_forall fun N i => ?_
    refine Metric.ediam_le fun x hx y hy => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, abs_le]
    have hstep : ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) - (i.1 : ℝ) / ((N : ℝ) + 1) =
        1 / ((N : ℝ) + 1) := by ring
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hcov : ∀ᶠ N in Filter.atTop, Set.Icc (n : ℝ) ((n : ℝ) + 1) ⊆ ⋃ i : Fin (N + 1), t N i := by
    refine Filter.Eventually.of_forall fun N x hx => ?_
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    by_cases htop : x = (n : ℝ) + 1
    · refine Set.mem_iUnion.mpr ⟨⟨N, Nat.lt_succ_self N⟩, ?_⟩
      simp only [t, htop, Set.mem_Icc]
      constructor
      · have : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one hN1_pos).mpr (by linarith)
        linarith
      · rw [div_self hN1_pos.ne']
    · have hlt : x < (n : ℝ) + 1 := lt_of_le_of_ne hx.2 htop
      let k : ℕ := Nat.floor ((x - (n : ℝ)) * ((N : ℝ) + 1))
      have hk_nonneg : 0 ≤ (x - (n : ℝ)) * ((N : ℝ) + 1) := by nlinarith [hx.1]
      have hk_lt : k < N + 1 := by
        rw [Nat.floor_lt hk_nonneg]
        have : x - (n : ℝ) < 1 := by linarith
        push_cast
        nlinarith
      refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
      simp only [t, Set.mem_Icc]
      have h1 : (k : ℝ) ≤ (x - (n : ℝ)) * ((N : ℝ) + 1) := Nat.floor_le hk_nonneg
      have h2 : (x - (n : ℝ)) * ((N : ℝ) + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor
      · have : (k : ℝ) / ((N : ℝ) + 1) ≤ x - (n : ℝ) := (div_le_iff₀ hN1_pos).mpr h1
        linarith
      · have : x - (n : ℝ) ≤ ((k : ℝ) + 1) / ((N : ℝ) + 1) :=
          (le_div_iff₀ hN1_pos).mpr (le_of_lt h2)
        linarith
  have hlim := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum
    (d : ℝ) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) rad hrad t hdiam hcov
  have hbound : ∀ N : ℕ, (∑' i : Fin (N + 1), Metric.ediam (t N i) ^ (d : ℝ)) ≤ 1 := by
    intro N
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hterm : ∀ i : Fin (N + 1),
        Metric.ediam (t N i) ^ (d : ℝ) ≤ ENNReal.ofReal ((1 / ((N : ℝ) + 1)) ^ (d : ℝ)) := by
      intro i
      have h1 : Metric.ediam (t N i) ≤ rad N := by
        refine Metric.ediam_le fun x hx y hy => ?_
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.dist_eq, abs_le]
        have hstep : ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) - (i.1 : ℝ) / ((N : ℝ) + 1) =
            1 / ((N : ℝ) + 1) := by ring
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      calc Metric.ediam (t N i) ^ (d : ℝ)
          ≤ rad N ^ (d : ℝ) := ENNReal.rpow_le_rpow h1 d.coe_nonneg
        _ = ENNReal.ofReal ((1 / ((N : ℝ) + 1)) ^ (d : ℝ)) := by
            dsimp [rad]
            rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
    calc (∑' i : Fin (N + 1), Metric.ediam (t N i) ^ (d : ℝ))
        ≤ ∑' _i : Fin (N + 1), ENNReal.ofReal ((1 / ((N : ℝ) + 1)) ^ (d : ℝ)) :=
          ENNReal.tsum_le_tsum hterm
      _ = ((N + 1 : ℕ) : ENNReal) * ENNReal.ofReal ((1 / ((N : ℝ) + 1)) ^ (d : ℝ)) := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal (((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) ^ (d : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          push_cast
          rfl
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : (1 / ((N : ℝ) + 1)) ^ (d : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
            have hle1 : 1 / ((N : ℝ) + 1) ≤ 1 := (div_le_one hN1_pos).mpr (by linarith)
            have hpos1 : 0 < 1 / ((N : ℝ) + 1) := by positivity
            calc (1 / ((N : ℝ) + 1)) ^ (d : ℝ)
                ≤ (1 / ((N : ℝ) + 1)) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hpos1 hle1 (le_of_lt hd_gt)
              _ = 1 / ((N : ℝ) + 1) := Real.rpow_one _
          calc ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) ^ (d : ℝ)
              ≤ ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hpow (le_of_lt hN1_pos)
            _ = 1 := mul_one_div_cancel hN1_pos.ne'
  have hle1 : μH[(d : ℝ)] (Set.Icc (n : ℝ) ((n : ℝ) + 1)) ≤ 1 :=
    hlim.trans (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨N, hN⟩ := hb.exists
      exact hN.trans (hbound N))
  rw [hd_top] at hle1
  exact not_le_of_gt ENNReal.one_lt_top hle1

private lemma dimH_badSet_le_one : dimH badSet ≤ 1 := by
  have huniv : (Set.univ : Set ℝ) = ⋃ n : ℤ, Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Icc, true_iff]
    exact ⟨Int.floor x, Int.floor_le x, le_of_lt (Int.lt_floor_add_one x)⟩
  calc dimH badSet ≤ dimH (Set.univ : Set ℝ) := dimH_mono (Set.subset_univ _)
    _ = dimH (⋃ n : ℤ, Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by rw [huniv]
    _ = ⨆ n : ℤ, dimH (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := dimH_iUnion _
    _ ≤ 1 := iSup_le dimH_Icc_unit_le

/-- Standard `R`-adic closed interval `[(a : ℝ) / R^k, (a + 1) / R^k]`. -/
private def radicI (R k a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (R : ℝ) ^ k) (((a : ℝ) + 1) / (R : ℝ) ^ k)

private lemma radicI_child_subset (R k a : ℕ) (hR : 1 ≤ R) (j : Fin R) :
    radicI R (k + 1) (R * a + j.1) ⊆ radicI R k a := by
  intro x hx
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hRk_pos : (0 : ℝ) < (R : ℝ) ^ k := pow_pos hR_pos k
  simp only [radicI, Set.mem_Icc] at hx ⊢
  constructor
  · have h1 : (a : ℝ) / (R : ℝ) ^ k = ((R : ℝ) * (a : ℝ)) / (R : ℝ) ^ (k + 1) := by
      rw [pow_succ', mul_div_mul_left _ _ hR_pos.ne']
    rw [h1]
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hx.1
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j.1]
  · have h2 : ((a : ℝ) + 1) / (R : ℝ) ^ k = ((R : ℝ) * (a : ℝ) + (R : ℝ)) / (R : ℝ) ^ (k + 1) := by
      rw [pow_succ', ← mul_add_one, mul_div_mul_left _ _ hR_pos.ne']
    rw [h2]
    refine le_trans hx.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    have hj : (j.1 : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast j.2
    push_cast
    linarith

/-- A child `j : Fin R` of `radicI R k a` is bad if it hits a `c / q²`-neighborhood of some
rational `p / q` in the level-`k` denominator band `R^k / (2R) < q² ≤ R^(k+1) / (2R)`. -/
private def isBadChild (R k a : ℕ) (j : Fin R) : Prop :=
  ∃ (p : ℤ) (q : ℕ), 0 < q ∧
    (R : ℝ) ^ k / (2 * (R : ℝ)) < (q : ℝ) ^ 2 ∧
    (q : ℝ) ^ 2 ≤ (R : ℝ) ^ (k + 1) / (2 * (R : ℝ)) ∧
    ∃ x ∈ radicI R (k + 1) (R * a + j.1),
      |x - (p : ℝ) / (q : ℝ)| ≤ (1 / (4 * (R : ℝ) ^ 2)) / (q : ℝ) ^ 2

private lemma bad_children_card_le_two (R k a : ℕ) (hR : 5 ≤ R) :
    (Finset.univ.filter (fun j : Fin R => isBadChild R k a j)).card ≤ 2 := by
  classical
  set S : Finset (Fin R) := Finset.univ.filter (fun j : Fin R => isBadChild R k a j)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hR5 : (5 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRk_pos : (0 : ℝ) < (R : ℝ) ^ k := pow_pos hR_pos k
  have hRk1_pos : (0 : ℝ) < (R : ℝ) ^ (k + 1) := pow_pos hR_pos (k + 1)
  have hclose : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₂.1 ≤ j₁.1 + 1 := by
    intro j₁ hj₁ j₂ hj₂
    rcases (Finset.mem_filter.mp hj₁).2 with ⟨p₁, q₁, hq₁, hq₁_lo, hq₁_hi, x₁, hx₁, hd₁⟩
    rcases (Finset.mem_filter.mp hj₂).2 with ⟨p₂, q₂, hq₂, hq₂_lo, hq₂_hi, x₂, hx₂, hd₂⟩
    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
    have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by positivity
    have hband_eq : (R : ℝ) ^ (k + 1) / (2 * (R : ℝ)) = (R : ℝ) ^ k / 2 := by
      rw [pow_succ, mul_div_mul_right _ _ hR_pos.ne']
    have hrad₁ : (1 / (4 * (R : ℝ) ^ 2)) / (q₁ : ℝ) ^ 2 < 1 / (2 * (R : ℝ) ^ (k + 1)) := by
      have h1 : (1 / (4 * (R : ℝ) ^ 2)) / (q₁ : ℝ) ^ 2 <
          (1 / (4 * (R : ℝ) ^ 2)) / ((R : ℝ) ^ k / (2 * (R : ℝ))) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) hq₁_lo
      have h2 : (1 / (4 * (R : ℝ) ^ 2)) / ((R : ℝ) ^ k / (2 * (R : ℝ))) =
          1 / (2 * (R : ℝ) ^ (k + 1)) := by
        rw [div_div_eq_mul_div, pow_succ]
        field_simp [hR_pos.ne', hRk_pos.ne']
        ring
      linarith
    have hrad₂ : (1 / (4 * (R : ℝ) ^ 2)) / (q₂ : ℝ) ^ 2 < 1 / (2 * (R : ℝ) ^ (k + 1)) := by
      have h1 : (1 / (4 * (R : ℝ) ^ 2)) / (q₂ : ℝ) ^ 2 <
          (1 / (4 * (R : ℝ) ^ 2)) / ((R : ℝ) ^ k / (2 * (R : ℝ))) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) hq₂_lo
      have h2 : (1 / (4 * (R : ℝ) ^ 2)) / ((R : ℝ) ^ k / (2 * (R : ℝ))) =
          1 / (2 * (R : ℝ) ^ (k + 1)) := by
        rw [div_div_eq_mul_div, pow_succ]
        field_simp [hR_pos.ne', hRk_pos.ne']
        ring
      linarith
    have hrat_eq : (p₁ : ℝ) / (q₁ : ℝ) = (p₂ : ℝ) / (q₂ : ℝ) := by
      by_contra hne
      have hx₁_par : x₁ ∈ radicI R k a := radicI_child_subset R k a (by omega) j₁ hx₁
      have hx₂_par : x₂ ∈ radicI R k a := radicI_child_subset R k a (by omega) j₂ hx₂
      have hx_diff : |x₁ - x₂| ≤ 1 / (R : ℝ) ^ k := by
        simp only [radicI, Set.mem_Icc] at hx₁_par hx₂_par
        rw [abs_le]
        have : ((a : ℝ) + 1) / (R : ℝ) ^ k - (a : ℝ) / (R : ℝ) ^ k = 1 / (R : ℝ) ^ k := by ring
        constructor <;> linarith [hx₁_par.1, hx₁_par.2, hx₂_par.1, hx₂_par.2]
      have hupper : |(p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)| < 2 / (R : ℝ) ^ k := by
        have htri : |(p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)| ≤
            |x₁ - (p₁ : ℝ) / (q₁ : ℝ)| + |x₁ - x₂| + |x₂ - (p₂ : ℝ) / (q₂ : ℝ)| := by
          have h1 : (p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ) =
              -((x₁ - (p₁ : ℝ) / (q₁ : ℝ)) - (x₁ - x₂) - (x₂ - (p₂ : ℝ) / (q₂ : ℝ))) := by ring
          rw [h1, abs_neg]
          calc |(x₁ - (p₁ : ℝ) / (q₁ : ℝ)) - (x₁ - x₂) - (x₂ - (p₂ : ℝ) / (q₂ : ℝ))|
              ≤ |(x₁ - (p₁ : ℝ) / (q₁ : ℝ)) - (x₁ - x₂)| + |x₂ - (p₂ : ℝ) / (q₂ : ℝ)| :=
                abs_sub _ _
            _ ≤ |x₁ - (p₁ : ℝ) / (q₁ : ℝ)| + |x₁ - x₂| + |x₂ - (p₂ : ℝ) / (q₂ : ℝ)| := by
                linarith [abs_sub (x₁ - (p₁ : ℝ) / (q₁ : ℝ)) (x₁ - x₂)]
        have hsmall : 1 / (R : ℝ) ^ (k + 1) < 1 / (R : ℝ) ^ k := by
          rw [pow_succ]
          exact div_lt_div_of_pos_left one_pos hRk_pos (by nlinarith)
        have hhalf : 1 / (2 * (R : ℝ) ^ (k + 1)) + 1 / (2 * (R : ℝ) ^ (k + 1)) =
            1 / (R : ℝ) ^ (k + 1) := by ring
        have htwo : 1 / (R : ℝ) ^ k + 1 / (R : ℝ) ^ k = 2 / (R : ℝ) ^ k := by ring
        linarith
      have hnum_ne : p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ) ≠ 0 := by
        intro h0
        apply hne
        have h0r : (p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ) = 0 := by exact_mod_cast h0
        rw [div_eq_div_iff hq₁_pos.ne' hq₂_pos.ne']
        linarith
      have hnum_ge : (1 : ℝ) ≤ |(p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ)| :=
          Int.one_le_abs hnum_ne
        exact_mod_cast h1
      have hlower : 2 / (R : ℝ) ^ k ≤ |(p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)| := by
        have heq : (p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ) =
            ((p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
          rw [div_sub_div _ _ hq₁_pos.ne' hq₂_pos.ne']; ring
        rw [heq, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
        have hprod_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (R : ℝ) ^ k / 2 := by
          rw [hband_eq] at hq₁_hi hq₂_hi
          have hsq : ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2 ≤ ((R : ℝ) ^ k / 2) ^ 2 := by
            rw [mul_pow, pow_two ((R : ℝ) ^ k / 2)]
            exact mul_le_mul hq₁_hi hq₂_hi (sq_nonneg _) (by positivity)
          nlinarith [mul_pos hq₁_pos hq₂_pos]
        calc 2 / (R : ℝ) ^ k = 1 / ((R : ℝ) ^ k / 2) := by ring
          _ ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
              div_le_div_of_nonneg_left zero_le_one (mul_pos hq₁_pos hq₂_pos) hprod_le
          _ ≤ |(p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
              div_le_div_of_nonneg_right hnum_ge (le_of_lt (mul_pos hq₁_pos hq₂_pos))
      linarith
    have hx_close : |x₂ - x₁| < 1 / (R : ℝ) ^ (k + 1) := by
      have htri : |x₂ - x₁| ≤ |x₂ - (p₂ : ℝ) / (q₂ : ℝ)| + |x₁ - (p₁ : ℝ) / (q₁ : ℝ)| := by
        rw [← hrat_eq]
        have h1 : x₂ - x₁ = (x₂ - (p₁ : ℝ) / (q₁ : ℝ)) - (x₁ - (p₁ : ℝ) / (q₁ : ℝ)) := by ring
        rw [h1]
        exact abs_sub _ _
      have hhalf : 1 / (2 * (R : ℝ) ^ (k + 1)) + 1 / (2 * (R : ℝ) ^ (k + 1)) =
          1 / (R : ℝ) ^ (k + 1) := by ring
      linarith
    by_contra hgt
    have hge2 : j₁.1 + 2 ≤ j₂.1 := by omega
    simp only [radicI, Set.mem_Icc] at hx₁ hx₂
    have hsep : 1 / (R : ℝ) ^ (k + 1) ≤ x₂ - x₁ := by
      have h1 : ((R * a + j₁.1 : ℕ) : ℝ) + 1 + 1 ≤ ((R * a + j₂.1 : ℕ) : ℝ) := by
        exact_mod_cast (show R * a + j₁.1 + 1 + 1 ≤ R * a + j₂.1 by omega)
      have h2 : (((R * a + j₁.1 : ℕ) : ℝ) + 1) / (R : ℝ) ^ (k + 1) + 1 / (R : ℝ) ^ (k + 1) ≤
          ((R * a + j₂.1 : ℕ) : ℝ) / (R : ℝ) ^ (k + 1) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right h1 (le_of_lt hRk1_pos)
      linarith [hx₁.2, hx₂.1]
    have hle_abs : x₂ - x₁ ≤ |x₂ - x₁| := le_abs_self _
    linarith
  by_cases hne : S.Nonempty
  · let jmin : Fin R := S.min' hne
    have hjmin_mem : jmin ∈ S := Finset.min'_mem S hne
    have hsub : S.image Fin.val ⊆ ({jmin.1, jmin.1 + 1} : Finset ℕ) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      have hge : jmin.1 ≤ j.1 := Finset.min'_le S j hj
      have hle : j.1 ≤ jmin.1 + 1 := hclose jmin hjmin_mem j hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ ({jmin.1, jmin.1 + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private noncomputable def goodChild (R k a : ℕ) (hR : 5 ≤ R) : Fin (R - 2) ↪ Fin R := by
  classical
  let G : Finset (Fin R) := Finset.univ.filter (fun j : Fin R => ¬ isBadChild R k a j)
  have hcard : R - 2 ≤ G.card := by
    have hsum : (Finset.univ.filter (fun j : Fin R => isBadChild R k a j)).card + G.card =
        (Finset.univ : Finset (Fin R)).card :=
      Finset.card_filter_add_card_filter_not _
    have huniv : (Finset.univ : Finset (Fin R)).card = R := Fintype.card_fin R
    have hbad := bad_children_card_le_two R k a hR
    omega
  let H : Finset (Fin R) := (Finset.exists_subset_card_eq hcard).choose
  have hH_card : H.card = R - 2 := (Finset.exists_subset_card_eq hcard).choose_spec.2
  exact (H.equivFinOfCardEq hH_card).symm.toEmbedding.trans (Function.Embedding.subtype _)

private lemma goodChild_not_bad (R k a : ℕ) (hR : 5 ≤ R) (i : Fin (R - 2)) :
    ¬ isBadChild R k a (goodChild R k a hR i) := by
  classical
  dsimp [goodChild]
  set G : Finset (Fin R) := Finset.univ.filter (fun j : Fin R => ¬ isBadChild R k a j)
  have hcard : R - 2 ≤ G.card := by
    have hsum : (Finset.univ.filter (fun j : Fin R => isBadChild R k a j)).card + G.card =
        (Finset.univ : Finset (Fin R)).card :=
      Finset.card_filter_add_card_filter_not _
    have huniv : (Finset.univ : Finset (Fin R)).card = R := Fintype.card_fin R
    have hbad := bad_children_card_le_two R k a hR
    omega
  have hH_sub : (Finset.exists_subset_card_eq hcard).choose ⊆ G :=
    (Finset.exists_subset_card_eq hcard).choose_spec.1
  have hmem := hH_sub ((Finset.exists_subset_card_eq hcard).choose.equivFinOfCardEq
    (Finset.exists_subset_card_eq hcard).choose_spec.2 |>.symm i).2
  exact (Finset.mem_filter.mp hmem).2

private noncomputable def cantorIdx (R : ℕ) (hR : 5 ≤ R) :
    (k : ℕ) → (Fin k → Fin (R - 2)) → ℕ
  | 0, _ => 0
  | k + 1, w =>
    R * cantorIdx R hR k (Fin.init w) +
      (goodChild R k (cantorIdx R hR k (Fin.init w)) hR (w (Fin.last k))).1

private lemma cantorIdx_injective (R : ℕ) (hR : 5 ≤ R) (k : ℕ) :
    Function.Injective (cantorIdx R hR k) := by
  induction k with
  | zero =>
    intro w₁ w₂ _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro w₁ w₂ heq
    dsimp [cantorIdx] at heq
    set a₁ := cantorIdx R hR k (Fin.init w₁)
    set a₂ := cantorIdx R hR k (Fin.init w₂)
    set j₁ := goodChild R k a₁ hR (w₁ (Fin.last k))
    set j₂ := goodChild R k a₂ hR (w₂ (Fin.last k))
    have ha_eq : a₁ = a₂ := by
      have h1 : (R * a₁ + j₁.1) / R = a₁ := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₁.2, add_zero]
      have h2 : (R * a₂ + j₂.1) / R = a₂ := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₂.2, add_zero]
      rw [← h1, ← h2, heq]
    have hinit : Fin.init w₁ = Fin.init w₂ := ih ha_eq
    have hj_val : j₁.1 = j₂.1 := by rw [ha_eq] at heq; omega
    have hlast : w₁ (Fin.last k) = w₂ (Fin.last k) := by
      apply (goodChild R k a₁ hR).injective
      apply Fin.ext
      simpa [j₁, j₂, ha_eq] using hj_val
    funext i
    refine Fin.lastCases hlast (fun i' => ?_) i
    exact congrFun hinit i'


private lemma cantorIdx_trunc_subset (R : ℕ) (hR : 5 ≤ R) {k M : ℕ} (hM : k ≤ M)
    (w : Fin M → Fin (R - 2)) :
    radicI R M (cantorIdx R hR M w) ⊆
      radicI R k (cantorIdx R hR k (fun i => w ⟨i.1, lt_of_lt_of_le i.2 hM⟩)) := by
  induction M with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hM
    subst hk0
    exact Set.Subset.rfl
  | succ M ih =>
    rcases eq_or_lt_of_le hM with rfl | hltM
    · exact Set.Subset.rfl
    · have hkM : k ≤ M := Nat.lt_succ_iff.mp hltM
      have hstep : radicI R (M + 1) (cantorIdx R hR (M + 1) w) ⊆
          radicI R M (cantorIdx R hR M (Fin.init w)) :=
        radicI_child_subset R M _ (by omega) _
      exact hstep.trans (ih hkM (Fin.init w))

private noncomputable def cantorSet (R : ℕ) (hR : 5 ≤ R) : Set ℝ :=
  ⋂ k : ℕ, ⋃ w : Fin k → Fin (R - 2), radicI R k (cantorIdx R hR k w)

private lemma cantorSet_isCompact (R : ℕ) (hR : 5 ≤ R) :
    IsCompact (cantorSet R hR) := by
  have hclosed : IsClosed (cantorSet R hR) := by
    refine isClosed_iInter fun k => isClosed_iUnion_of_finite fun w => isClosed_Icc
  have hsub : cantorSet R hR ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have h0 := Set.mem_iInter.mp hx 0
    rcases Set.mem_iUnion.mp h0 with ⟨w, hw⟩
    simpa [radicI, cantorIdx] using hw
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private lemma cantorSet_inter_nonempty (R : ℕ) (hR : 5 ≤ R) (k : ℕ) (w : Fin k → Fin (R - 2)) :
    (cantorSet R hR ∩ radicI R k (cantorIdx R hR k w)).Nonempty := by
  let ω : ℕ → Fin (R - 2) := fun i => if h : i < k then w ⟨i, h⟩ else ⟨0, by omega⟩
  let pref : (n : ℕ) → Fin n → Fin (R - 2) := fun n i => ω i.1
  have hpref_k : pref k = w := by
    funext i
    simp [pref, ω, i.2]
  have hpref_init : ∀ n : ℕ, Fin.init (pref (n + 1)) = pref n := by
    intro n; funext i; rfl
  let K : ℕ → Set ℝ := fun n => radicI R (k + n) (cantorIdx R hR (k + n) (pref (k + n)))
  have hK_anti : Antitone K := by
    refine antitone_nat_of_succ_le fun n => ?_
    dsimp [K]
    rw [show k + (n + 1) = (k + n) + 1 by omega]
    dsimp [cantorIdx]
    rw [hpref_init (k + n)]
    exact radicI_child_subset R (k + n) _ (by omega) _
  have hK_nonempty : ∀ n : ℕ, (K n).Nonempty := by
    intro n
    refine ⟨(cantorIdx R hR (k + n) (pref (k + n)) : ℝ) / (R : ℝ) ^ (k + n), ?_⟩
    simp only [K, radicI, Set.mem_Icc]
    refine ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  have hK_compact : ∀ n : ℕ, IsCompact (K n) := fun _ => isCompact_Icc
  have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun _ => isClosed_Icc
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K (fun n => hK_anti (Nat.le_succ n)) hK_nonempty (hK_compact 0) hK_closed
  refine ⟨x, ?_, ?_⟩
  · refine Set.mem_iInter.mpr fun j => ?_
    by_cases hjk : k ≤ j
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjk
      exact Set.mem_iUnion.mpr ⟨pref (k + n), Set.mem_iInter.mp hx n⟩
    · have hx0 : x ∈ radicI R k (cantorIdx R hR k (pref k)) := Set.mem_iInter.mp hx 0
      have hdesc : ∀ d : ℕ, radicI R (j + d) (cantorIdx R hR (j + d) (pref (j + d))) ⊆
          radicI R j (cantorIdx R hR j (pref j)) := by
        intro d
        induction d with
        | zero => exact Set.Subset.rfl
        | succ d ih =>
          rw [show j + (d + 1) = (j + d) + 1 by omega]
          dsimp [cantorIdx]
          rw [hpref_init (j + d)]
          exact (radicI_child_subset R (j + d) _ (by omega) _).trans ih
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hjk)
      have hx_jd : x ∈ radicI R (j + d) (cantorIdx R hR (j + d) (pref (j + d))) := by
        cases hd; exact hx0
      exact Set.mem_iUnion.mpr ⟨pref j, hdesc d hx_jd⟩
  · have hx0 : x ∈ K 0 := Set.mem_iInter.mp hx 0
    simpa [K, hpref_k] using hx0

private lemma cantorSet_subset_bad (R : ℕ) (hR : 5 ≤ R) :
    cantorSet R hR ⊆ badSet := by
  intro x hx
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  refine ⟨1 / (4 * (R : ℝ) ^ 2), by positivity, ?_⟩
  intro p q hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hex : ∃ k : ℕ, (q : ℝ) ^ 2 ≤ (R : ℝ) ^ (k + 1) / (2 * (R : ℝ)) := by
    have hgt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt1).eventually_gt_atTop ((q : ℝ) ^ 2 * 2)).exists
    refine ⟨k, ?_⟩
    rw [pow_succ (R : ℝ) k, mul_div_mul_right _ _ hR_pos.ne']
    linarith
  classical
  let k : ℕ := Nat.find hex
  have hk_hi : (q : ℝ) ^ 2 ≤ (R : ℝ) ^ (k + 1) / (2 * (R : ℝ)) := Nat.find_spec hex
  have hk_lo : (R : ℝ) ^ k / (2 * (R : ℝ)) < (q : ℝ) ^ 2 := by
    cases hk0 : k with
    | zero =>
      rw [pow_zero]
      have h1 : 1 / (2 * (R : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by
        have : (5 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        linarith)
      linarith
    | succ m =>
      have hlt : m < k := by omega
      exact lt_of_not_ge (Nat.find_min hex hlt)
  have hx_k1 := Set.mem_iInter.mp hx (k + 1)
  rcases Set.mem_iUnion.mp hx_k1 with ⟨w, hw⟩
  have hnb := goodChild_not_bad R k (cantorIdx R hR k (Fin.init w)) hR (w (Fin.last k))
  by_contra hle
  apply hnb
  exact ⟨p, q, hq, hk_lo, hk_hi, x, hw, le_of_not_gt hle⟩

private lemma rpow_add_le_add_rpow {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs0 : 0 < s) (hs1 : s ≤ 1) : (a + b) ^ s ≤ a ^ s + b ^ s := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, add_zero, Real.zero_rpow hs0.ne', add_zero]
  · have h1 : a / (a + b) ≤ (a / (a + b)) ^ s := by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · simp [Real.zero_rpow hs0.ne']
      · have hle1 : a / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        calc a / (a + b) = (a / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (a / (a + b)) ^ s := Real.rpow_le_rpow_of_exponent_ge (div_pos hapos hpos) hle1 hs1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ s := by
      rcases eq_or_lt_of_le hb with rfl | hbpos
      · simp [Real.zero_rpow hs0.ne']
      · have hle1 : b / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        calc b / (a + b) = (b / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (b / (a + b)) ^ s := Real.rpow_le_rpow_of_exponent_ge (div_pos hbpos hpos) hle1 hs1
    have hsum : 1 ≤ (a / (a + b)) ^ s + (b / (a + b)) ^ s := by
      have : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hpos.ne']
      linarith
    rw [Real.div_rpow ha (le_of_lt hpos), Real.div_rpow hb (le_of_lt hpos),
      ← add_div, one_le_div (Real.rpow_pos_of_pos hpos s)] at hsum
    exact hsum

private lemma cantorSet_hausdorff_pos (R : ℕ) (hR : 5 ≤ R) :
    let s : ℝ := Real.log ((R - 2 : ℕ) : ℝ) / Real.log (R : ℝ)
    0 < s ∧ ENNReal.ofReal (1 / (8 * (R : ℝ) ^ s)) ≤ μH[s] (cantorSet R hR) := by
  intro s
  have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (show 1 < R by omega)
  have hm_gt1 : (1 : ℝ) < ((R - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < R - 2 by omega)
  have hm_lt_R : ((R - 2 : ℕ) : ℝ) < (R : ℝ) := by exact_mod_cast (show R - 2 < R by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos hR_gt1
  have hlogm_pos : 0 < Real.log ((R - 2 : ℕ) : ℝ) := Real.log_pos hm_gt1
  have hs_pos : 0 < s := div_pos hlogm_pos hlogR_pos
  have hs_lt1 : s < 1 := by
    rw [div_lt_one hlogR_pos]
    exact Real.log_lt_log (by positivity) hm_lt_R
  have hRs : (R : ℝ) ^ s = ((R - 2 : ℕ) : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (R : ℝ)),
      mul_div_cancel₀ _ hlogR_pos.ne', Real.exp_log (by positivity)]
  refine ⟨hs_pos, ?_⟩
  rw [MeasureTheory.Measure.hausdorffMeasure_apply]
  let r0 : ENNReal := ENNReal.ofReal (1 / (4 * (R : ℝ)))
  have hr0_pos : 0 < r0 := ENNReal.ofReal_pos.mpr (by positivity)
  refine le_iSup₂_of_le r0 hr0_pos ?_
  refine le_iInf fun t => le_iInf fun ht_cov => le_iInf fun ht_diam => ?_
  by_contra hlt_raw
  have hlt : (∑' n : ℕ, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) <
      ENNReal.ofReal (1 / (8 * (R : ℝ) ^ s)) := lt_of_not_ge hlt_raw
  let ε : ℕ → ℝ := fun n =>
    min (1 / (4 * (R : ℝ)))
      (((1 / (16 * (R : ℝ) ^ s)) * (1 / 2 : ℝ) ^ (n + 1)) ^ (1 / s) / 2)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => lt_min (by positivity) (by positivity)
  classical
  let U : ℕ → Set ℝ := fun n =>
    if h : (t n).Nonempty then
      Metric.ball h.choose ((Metric.ediam (t n)).toReal + ε n)
    else ∅
  have hU_open : ∀ n : ℕ, IsOpen (U n) := by
    intro n
    dsimp [U]
    split_ifs
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  have ht_sub_U : ∀ n : ℕ, t n ⊆ U n := by
    intro n x hx
    have hne : (t n).Nonempty := ⟨x, hx⟩
    simp only [U, dif_pos hne, Metric.mem_ball]
    have hfin : Metric.ediam (t n) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam n)
    have hle : dist x hne.choose ≤ (Metric.ediam (t n)).toReal := by
      have h1 : edist x hne.choose ≤ Metric.ediam (t n) :=
        Metric.edist_le_ediam_of_mem hx hne.choose_spec
      have h2 := ENNReal.toReal_mono hfin h1
      rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h2
    linarith [hε_pos n]
  have hcov_U : cantorSet R hR ⊆ ⋃ n : ℕ, U n :=
    ht_cov.trans (Set.iUnion_mono ht_sub_U)
  obtain ⟨F, hF_cov⟩ := (cantorSet_isCompact R hR).elim_finite_subcover U hU_open hcov_U
  have hρ_bounds : ∀ n : ℕ, (t n).Nonempty →
      let ρ := (Metric.ediam (t n)).toReal + ε n
      0 < 2 * ρ ∧ 2 * ρ < 1 := by
    intro n _ ρ
    have h1 : (Metric.ediam (t n)).toReal ≤ 1 / (4 * (R : ℝ)) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam n)
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have h2 : ε n ≤ 1 / (4 * (R : ℝ)) := min_le_left _ _
    have hR5 : (5 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    refine ⟨by linarith [ENNReal.toReal_nonneg (a := Metric.ediam (t n)), hε_pos n], ?_⟩
    have : 2 * (1 / (4 * (R : ℝ)) + 1 / (4 * (R : ℝ))) = 1 / (R : ℝ) := by ring
    have : 1 / (R : ℝ) < 1 := (div_lt_one (by positivity)).mpr hR_gt1
    linarith
  have hk_exists : ∀ n : ℕ, (t n).Nonempty →
      ∃ k : ℕ, 1 / (R : ℝ) ^ (k + 1) ≤ 2 * ((Metric.ediam (t n)).toReal + ε n) ∧
        2 * ((Metric.ediam (t n)).toReal + ε n) < 1 / (R : ℝ) ^ k := by
    intro n hn
    obtain ⟨hpos, hlt1⟩ := hρ_bounds n hn
    let ρ2 := 2 * ((Metric.ediam (t n)).toReal + ε n)
    have hex : ∃ k : ℕ, 1 / (R : ℝ) ^ (k + 1) ≤ ρ2 := by
      obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hR_gt1).eventually_gt_atTop (1 / ρ2)).exists
      refine ⟨k, ?_⟩
      have h1 : (1 / ρ2) < (R : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        nlinarith [pow_pos (by positivity : (0 : ℝ) < (R : ℝ)) k]
      rw [div_le_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hpos).mp h1
      linarith
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases hk0 : Nat.find hex with
    | zero => simpa [pow_zero] using hlt1
    | succ m =>
      have := Nat.find_min hex (show m < Nat.find hex by omega)
      exact lt_of_not_ge this
  classical
  let k_fn : ℕ → ℕ := fun n => if h : (t n).Nonempty then (hk_exists n h).choose else 0
  let N : ℕ := F.sup k_fn
  have hcount_ball : ∀ n ∈ F, (t n).Nonempty →
      (Finset.univ.filter fun w : Fin N → Fin (R - 2) =>
        (radicI R N (cantorIdx R hR N w) ∩ U n).Nonempty).card ≤
      2 * (R - 2) ^ (N - k_fn n) := by
    intro n hnF hn_ne
    have hk_le : k_fn n ≤ N := Finset.le_sup (f := k_fn) hnF
    have hk_spec := (hk_exists n hn_ne).choose_spec
    have hk_hi : 2 * ((Metric.ediam (t n)).toReal + ε n) < 1 / (R : ℝ) ^ (k_fn n) := by
      simpa [k_fn, dif_pos hn_ne] using hk_spec.2
    let k := k_fn n
    let W_k : Finset (Fin k → Fin (R - 2)) :=
      Finset.univ.filter fun v => (radicI R k (cantorIdx R hR k v) ∩ U n).Nonempty
    have hWk_card : W_k.card ≤ 2 := by
      have hclose : ∀ v₁ ∈ W_k, ∀ v₂ ∈ W_k,
          cantorIdx R hR k v₂ ≤ cantorIdx R hR k v₁ + 1 := by
        intro v₁ hv₁ v₂ hv₂
        rcases (Finset.mem_filter.mp hv₁).2 with ⟨y₁, hy₁_I, hy₁_U⟩
        rcases (Finset.mem_filter.mp hv₂).2 with ⟨y₂, hy₂_I, hy₂_U⟩
        simp only [U, dif_pos hn_ne, Metric.mem_ball] at hy₁_U hy₂_U
        have hy_diff : |y₂ - y₁| < 1 / (R : ℝ) ^ k := by
          have htri : dist y₂ y₁ ≤ dist y₂ hn_ne.choose + dist y₁ hn_ne.choose :=
            dist_triangle_right y₂ y₁ hn_ne.choose
          rw [Real.dist_eq] at htri
          linarith
        by_contra hgt
        have hge2 : cantorIdx R hR k v₁ + 2 ≤ cantorIdx R hR k v₂ := by omega
        simp only [radicI, Set.mem_Icc] at hy₁_I hy₂_I
        have hsep : 1 / (R : ℝ) ^ k ≤ y₂ - y₁ := by
          have h1 : (cantorIdx R hR k v₁ : ℝ) + 1 + 1 ≤ (cantorIdx R hR k v₂ : ℝ) := by
            exact_mod_cast hge2
          have h2 : ((cantorIdx R hR k v₁ : ℝ) + 1) / (R : ℝ) ^ k + 1 / (R : ℝ) ^ k ≤
              (cantorIdx R hR k v₂ : ℝ) / (R : ℝ) ^ k := by
            rw [← add_div]
            exact div_le_div_of_nonneg_right h1 (by positivity)
          linarith [hy₁_I.2, hy₂_I.1]
        linarith [le_abs_self (y₂ - y₁)]
      by_cases hWne : W_k.Nonempty
      · let img := W_k.image (cantorIdx R hR k)
        have himg_ne : img.Nonempty := hWne.image _
        let amin := img.min' himg_ne
        obtain ⟨vmin, hvmin_mem, hvmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem img himg_ne)
        have hsub : img ⊆ ({amin, amin + 1} : Finset ℕ) := by
          intro a ha
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
          have hge : amin ≤ cantorIdx R hR k v := Finset.min'_le img _ (Finset.mem_image_of_mem _ hv)
          have hle : cantorIdx R hR k v ≤ amin + 1 := by
            change cantorIdx R hR k v ≤ img.min' himg_ne + 1
            rw [← hvmin_eq]; exact hclose vmin hvmin_mem v hv
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        calc W_k.card = img.card :=
              (Finset.card_image_of_injective W_k (cantorIdx_injective R hR k)).symm
          _ ≤ ({amin, amin + 1} : Finset ℕ).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hWne, Finset.card_empty]; omega
    let trunc : (Fin N → Fin (R - 2)) → (Fin k → Fin (R - 2)) :=
      fun w i => w ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩
    have htrunc_sub : ∀ w : Fin N → Fin (R - 2),
        radicI R N (cantorIdx R hR N w) ⊆ radicI R k (cantorIdx R hR k (trunc w)) :=
      fun w => cantorIdx_trunc_subset R hR hk_le w
    let target := Finset.univ.filter fun w : Fin N → Fin (R - 2) =>
      (radicI R N (cantorIdx R hR N w) ∩ U n).Nonempty
    have hmaps : ∀ w ∈ target, trunc w ∈ W_k := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp hw).2 with ⟨y, hyI, hyU⟩
      exact ⟨y, htrunc_sub w hyI, hyU⟩
    have hfiber : ∀ v ∈ W_k, (target.filter fun w => trunc w = v).card ≤ (R - 2) ^ (N - k) := by
      intro v _
      let suf : (Fin N → Fin (R - 2)) → (Fin (N - k) → Fin (R - 2)) :=
        fun w i => w ⟨k + i.1, by omega⟩
      have hinj : Set.InjOn suf (target.filter fun w => trunc w = v) := by
        intro w₁ hw₁ w₂ hw₂ hsuf
        have h1 : trunc w₁ = v := (Finset.mem_filter.mp hw₁).2
        have h2 : trunc w₂ = v := (Finset.mem_filter.mp hw₂).2
        funext i
        by_cases hi : i.1 < k
        · exact congrFun (h1.trans h2.symm) ⟨i.1, hi⟩
        · have := congrFun hsuf ⟨i.1 - k, by omega⟩
          simpa [suf, show k + (i.1 - k) = i.1 by omega] using this
      calc (target.filter fun w => trunc w = v).card
          = ((target.filter fun w => trunc w = v).image suf).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (N - k) → Fin (R - 2))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = (R - 2) ^ (N - k) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc target.card = ∑ v ∈ W_k, (target.filter fun w => trunc w = v).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _v ∈ W_k, (R - 2) ^ (N - k) := Finset.sum_le_sum hfiber
      _ = W_k.card * (R - 2) ^ (N - k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (R - 2) ^ (N - k) := Nat.mul_le_mul_right _ hWk_card
  have hcover_all : (Finset.univ : Finset (Fin N → Fin (R - 2))) ⊆
      F.biUnion (fun n => Finset.univ.filter fun w : Fin N → Fin (R - 2) =>
        (radicI R N (cantorIdx R hR N w) ∩ U n).Nonempty) := by
    intro w _
    obtain ⟨x, hxE, hxI⟩ := cantorSet_inter_nonempty R hR N w
    rcases Set.mem_iUnion₂.mp (hF_cov hxE) with ⟨n, hnF, hxU⟩
    exact Finset.mem_biUnion.mpr ⟨n, hnF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxI, hxU⟩⟩⟩
  have hcard_total : (R - 2) ^ N ≤
      ∑ n ∈ F.filter (fun n => (t n).Nonempty), 2 * (R - 2) ^ (N - k_fn n) := by
    calc (R - 2) ^ N = (Finset.univ : Finset (Fin N → Fin (R - 2))).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      _ ≤ (F.biUnion fun n => Finset.univ.filter fun w : Fin N → Fin (R - 2) =>
            (radicI R N (cantorIdx R hR N w) ∩ U n).Nonempty).card :=
          Finset.card_le_card hcover_all
      _ ≤ ∑ n ∈ F, (Finset.univ.filter fun w : Fin N → Fin (R - 2) =>
            (radicI R N (cantorIdx R hR N w) ∩ U n).Nonempty).card :=
          Finset.card_biUnion_le
      _ = ∑ n ∈ F.filter (fun n => (t n).Nonempty),
            (Finset.univ.filter fun w : Fin N → Fin (R - 2) =>
              (radicI R N (cantorIdx R hR N w) ∩ U n).Nonempty).card := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs with hne
          · rfl
          · simp [U, dif_neg hne]
      _ ≤ ∑ n ∈ F.filter (fun n => (t n).Nonempty), 2 * (R - 2) ^ (N - k_fn n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          exact hcount_ball n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
  have hreal_sum : (1 : ℝ) ≤
      ∑ n ∈ F.filter (fun n => (t n).Nonempty),
        2 * ((R - 2 : ℕ) : ℝ) ^ (-(k_fn n : ℤ)) := by
    have hcast : (((R - 2 : ℕ) : ℝ) ^ N) ≤
        ∑ n ∈ F.filter (fun n => (t n).Nonempty),
          (2 : ℝ) * ((R - 2 : ℕ) : ℝ) ^ (N - k_fn n) := by
      exact_mod_cast hcard_total
    have hmN_pos : (0 : ℝ) < ((R - 2 : ℕ) : ℝ) ^ N := by positivity
    rw [← div_self hmN_pos.ne']
    have hdiv := div_le_div_of_nonneg_right hcast (le_of_lt hmN_pos)
    rw [Finset.sum_div] at hdiv
    refine hdiv.trans_eq (Finset.sum_congr rfl fun n hn => ?_)
    have hk_le : k_fn n ≤ N := Finset.le_sup (f := k_fn) (Finset.mem_filter.mp hn).1
    rw [mul_div_assoc]
    congr 1
    have hsub : ((R - 2 : ℕ) : ℝ) ^ (N - k_fn n) * ((R - 2 : ℕ) : ℝ) ^ (k_fn n) =
        ((R - 2 : ℕ) : ℝ) ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [zpow_neg, zpow_natCast, div_eq_iff hmN_pos.ne', ← hsub,
      mul_comm (((R - 2 : ℕ) : ℝ) ^ (N - k_fn n)), ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  have hterm_bound : ∀ n ∈ F.filter (fun n => (t n).Nonempty),
      2 * ((R - 2 : ℕ) : ℝ) ^ (-(k_fn n : ℤ)) ≤
        4 * (R : ℝ) ^ s * ((Metric.ediam (t n)).toReal ^ s) +
          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n hn
    have hn_ne : (t n).Nonempty := (Finset.mem_filter.mp hn).2
    have hk_lo : 1 / (R : ℝ) ^ (k_fn n + 1) ≤ 2 * ((Metric.ediam (t n)).toReal + ε n) := by
      simpa [k_fn, dif_pos hn_ne] using (hk_exists n hn_ne).choose_spec.1
    have hm_pow : ((R - 2 : ℕ) : ℝ) ^ (-(k_fn n : ℤ)) =
        (R : ℝ) ^ s * (1 / (R : ℝ) ^ (k_fn n + 1)) ^ s := by
      rw [← hRs, one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast (R : ℝ),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (R : ℝ)),
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (R : ℝ)),
        ← Real.rpow_add (by positivity : (0 : ℝ) < (R : ℝ)),
        ← Real.rpow_intCast ((R : ℝ) ^ s),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (R : ℝ))]
      congr 1
      push_cast
      ring
    have hpow_le : (1 / (R : ℝ) ^ (k_fn n + 1)) ^ s ≤
        (2 * ((Metric.ediam (t n)).toReal + ε n)) ^ s :=
      Real.rpow_le_rpow (by positivity) hk_lo (le_of_lt hs_pos)
    have hsplit : (2 * ((Metric.ediam (t n)).toReal + ε n)) ^ s ≤
        2 * ((Metric.ediam (t n)).toReal ^ s) + (2 * ε n) ^ s := by
      rw [mul_add]
      have h1 := rpow_add_le_add_rpow (a := 2 * (Metric.ediam (t n)).toReal) (b := 2 * ε n)
        (by positivity) (by positivity) hs_pos (le_of_lt hs_lt1)
      have h2s : (2 : ℝ) ^ s ≤ 2 := by
        calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hs_lt1)
          _ = 2 := Real.rpow_one 2
      have h2m : (2 * (Metric.ediam (t n)).toReal) ^ s ≤ 2 * ((Metric.ediam (t n)).toReal ^ s) := by
        rw [Real.mul_rpow (by norm_num) ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_right h2s (Real.rpow_nonneg ENNReal.toReal_nonneg s)
      linarith
    have hε_bound : (2 * ε n) ^ s ≤ (1 / (16 * (R : ℝ) ^ s)) * (1 / 2 : ℝ) ^ (n + 1) := by
      have h1 : 2 * ε n ≤ ((1 / (16 * (R : ℝ) ^ s)) * (1 / 2 : ℝ) ^ (n + 1)) ^ (1 / s) := by
        have := min_le_right (1 / (4 * (R : ℝ)))
          (((1 / (16 * (R : ℝ) ^ s)) * (1 / 2 : ℝ) ^ (n + 1)) ^ (1 / s) / 2)
        linarith
      calc (2 * ε n) ^ s
          ≤ (((1 / (16 * (R : ℝ) ^ s)) * (1 / 2 : ℝ) ^ (n + 1)) ^ (1 / s)) ^ s :=
            Real.rpow_le_rpow (by positivity) h1 (le_of_lt hs_pos)
        _ = (1 / (16 * (R : ℝ) ^ s)) * (1 / 2 : ℝ) ^ (n + 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs_pos.ne', Real.rpow_one]
    have hRs_pos : 0 < (R : ℝ) ^ s := by positivity
    calc 2 * ((R - 2 : ℕ) : ℝ) ^ (-(k_fn n : ℤ))
        = 2 * (R : ℝ) ^ s * (1 / (R : ℝ) ^ (k_fn n + 1)) ^ s := by rw [hm_pow]; ring
      _ ≤ 2 * (R : ℝ) ^ s * (2 * ((Metric.ediam (t n)).toReal ^ s) + (2 * ε n) ^ s) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans hsplit) (by positivity)
      _ ≤ 2 * (R : ℝ) ^ s * (2 * ((Metric.ediam (t n)).toReal ^ s) +
            (1 / (16 * (R : ℝ) ^ s)) * (1 / 2 : ℝ) ^ (n + 1)) := by gcongr
      _ = 4 * (R : ℝ) ^ s * ((Metric.ediam (t n)).toReal ^ s) +
            (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
          have hne : (R : ℝ) ^ s ≠ 0 := hRs_pos.ne'
          field_simp
          ring
      _ ≤ 4 * (R : ℝ) ^ s * ((Metric.ediam (t n)).toReal ^ s) +
            (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
          linarith
  have hsum_le := hreal_sum.trans (Finset.sum_le_sum hterm_bound)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have hgeom_le : (∑ n ∈ F.filter (fun n => (t n).Nonempty), (1 / 2 : ℝ) ^ (n + 1)) ≤ 1 := by
    have hsum_geom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
      have h1 : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) = fun n => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
        funext n; ring
      rw [h1]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hval : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
      have h1 : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) = fun n => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
        funext n; ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    exact (hsum_geom.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hval
  have hdiam_sum_lt :
      (∑ n ∈ F.filter (fun n => (t n).Nonempty), (Metric.ediam (t n)).toReal ^ s) <
        1 / (8 * (R : ℝ) ^ s) := by
    have hfin_tot : (∑' n : ℕ, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) ≠ ⊤ :=
      ne_top_of_lt (hlt.trans_le le_top)
    have hle_enn : (∑ n ∈ F.filter (fun n => (t n).Nonempty),
          ENNReal.ofReal ((Metric.ediam (t n)).toReal ^ s)) ≤
        ∑' n : ℕ, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s := by
      calc (∑ n ∈ F.filter (fun n => (t n).Nonempty),
              ENNReal.ofReal ((Metric.ediam (t n)).toReal ^ s))
          = ∑ n ∈ F.filter (fun n => (t n).Nonempty),
              ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn_ne : (t n).Nonempty := (Finset.mem_filter.mp hn).2
            rw [ciSup_pos hn_ne]
            have hfin_n : Metric.ediam (t n) ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam n)
            rw [← ENNReal.ofReal_toReal hfin_n,
              ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (le_of_lt hs_pos),
              ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        _ ≤ ∑' n : ℕ, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s :=
            ENNReal.sum_le_tsum _
    have hlt_enn := hle_enn.trans_lt hlt
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg ENNReal.toReal_nonneg s)] at hlt_enn
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt_enn
  have h1 : 4 * (R : ℝ) ^ s * (∑ n ∈ F.filter (fun n => (t n).Nonempty),
      (Metric.ediam (t n)).toReal ^ s) < 1 / 2 := by
    have hRs_pos : 0 < (R : ℝ) ^ s := by positivity
    have hmul := mul_lt_mul_of_pos_left hdiam_sum_lt (show 0 < 4 * (R : ℝ) ^ s by positivity)
    have hrhs : 4 * (R : ℝ) ^ s * (1 / (8 * (R : ℝ) ^ s)) = 1 / 2 := by
      field_simp [hRs_pos.ne']
      ring
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_415866.main := by
  refine le_antisymm dimH_badSet_le_one ?_
  have hlow : ∀ R : ℕ, 5 ≤ R →
      ENNReal.ofReal (Real.log ((R - 2 : ℕ) : ℝ) / Real.log (R : ℝ)) ≤ dimH badSet := by
    intro R hR
    obtain ⟨hs_pos, hμ_ge⟩ := cantorSet_hausdorff_pos R hR
    set s : ℝ := Real.log ((R - 2 : ℕ) : ℝ) / Real.log (R : ℝ)
    let snn : NNReal := ⟨s, le_of_lt hs_pos⟩
    have hμ_ne : μH[(snn : ℝ)] (cantorSet R hR) ≠ 0 := by
      intro h0
      change μH[s] (cantorSet R hR) = 0 at h0
      rw [h0] at hμ_ge
      have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / (8 * (R : ℝ) ^ s)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      exact not_lt_of_ge hμ_ge hpos
    have hdim_cantor : (snn : ENNReal) ≤ dimH (cantorSet R hR) :=
      le_dimH_of_hausdorffMeasure_ne_zero hμ_ne
    have hcoe : ENNReal.ofReal s = (snn : ENNReal) := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    rw [hcoe]
    exact hdim_cantor.trans (dimH_mono (cantorSet_subset_bad R hR))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  by_cases hε1 : (1 : ENNReal) ≤ (ε : ENNReal)
  · exact hε1.trans le_add_self
  · have hε_lt : (ε : ℝ) < 1 := by
      have h1 : (ε : ENNReal) < (1 : ENNReal) := lt_of_not_ge hε1
      exact_mod_cast h1
    have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hex_R : ∃ R : ℕ, 5 ≤ R ∧ 1 - (ε : ℝ) ≤ Real.log ((R - 2 : ℕ) : ℝ) / Real.log (R : ℝ) := by
      have h1 : Filter.Tendsto (fun R : ℕ => Real.log ((R - 2 : ℕ) : ℝ) / Real.log (R : ℝ))
          Filter.atTop (nhds 1) := by
        have heq : ∀ᶠ R : ℕ in Filter.atTop,
            Real.log ((R - 2 : ℕ) : ℝ) / Real.log (R : ℝ) =
              1 + Real.log (1 - 2 / (R : ℝ)) / Real.log (R : ℝ) := by
          filter_upwards [Filter.eventually_ge_atTop 5] with R hR
          have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
          have hR5 : (5 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          have hlogR_ne : Real.log (R : ℝ) ≠ 0 :=
            (Real.log_pos (by linarith)).ne'
          have hsub : ((R - 2 : ℕ) : ℝ) = (R : ℝ) * (1 - 2 / (R : ℝ)) := by
            rw [Nat.cast_sub (by omega), Nat.cast_ofNat, mul_sub, mul_one,
              mul_div_cancel₀ _ hR_pos.ne']
          rw [hsub, Real.log_mul hR_pos.ne' (by
            have : 2 / (R : ℝ) < 1 := (div_lt_one hR_pos).mpr (by linarith)
            linarith), add_div, div_self hlogR_ne]
        refine Filter.Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
        have hdiv0 : Filter.Tendsto (fun R : ℕ => 2 / (R : ℝ)) Filter.atTop (nhds 0) := by
          simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
        have hsub1 : Filter.Tendsto (fun R : ℕ => 1 - 2 / (R : ℝ)) Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub hdiv0
        have hlog0 : Filter.Tendsto (fun R : ℕ => Real.log (1 - 2 / (R : ℝ)))
            Filter.atTop (nhds 0) := by
          have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hsub1
          rw [Real.log_one] at h
          exact h
        have hlog_inf : Filter.Tendsto (fun R : ℕ => Real.log (R : ℝ))
            Filter.atTop Filter.atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        have hquot : Filter.Tendsto (fun R : ℕ => Real.log (1 - 2 / (R : ℝ)) / Real.log (R : ℝ))
            Filter.atTop (nhds 0) :=
          hlog0.div_atTop hlog_inf
        simpa using tendsto_const_nhds.add hquot
      have hev := (h1.eventually (Ioi_mem_nhds (show 1 - (ε : ℝ) < 1 by linarith))).and
        (Filter.eventually_ge_atTop 5)
      obtain ⟨R, hR_gt, hR5⟩ := hev.exists
      exact ⟨R, hR5, le_of_lt hR_gt⟩
    obtain ⟨R, hR5, hR_ge⟩ := hex_R
    have hle1 : ENNReal.ofReal (1 - (ε : ℝ)) ≤ dimH badSet :=
      (ENNReal.ofReal_le_ofReal hR_ge).trans (hlow R hR5)
    calc (1 : ENNReal) = ENNReal.ofReal ((1 - (ε : ℝ)) + (ε : ℝ)) := by
          rw [sub_add_cancel, ENNReal.ofReal_one]
      _ = ENNReal.ofReal (1 - (ε : ℝ)) + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add (by linarith) (le_of_lt hε_pos)
      _ = ENNReal.ofReal (1 - (ε : ℝ)) + (ε : ENNReal) := by
          rw [ENNReal.ofReal_coe_nnreal]
      _ ≤ dimH badSet + (ε : ENNReal) := by gcongr
