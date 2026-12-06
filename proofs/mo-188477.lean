import OMAStatements.S_mo_188477

/-!
Proof of `OMA.S_mo_188477.main`:
1. `H := sampleHull p` is compact and convex (`barycenter p '' stdSimplex ℝ (Fin n)`), contained in
   `Set.Icc 0 1`, and contains every `p i` (via `Pi.single i 1`), so `sampleCount p H = n`.
   Applying the geometric distribution bound to `K = H` gives `volume.real H ≤ c₂`.
2. For any `f : Space d → ℝ`, `interpolant p f` is convex on `H` (by convexity of `stdSimplex`
   and linearity of `barycenter p`), hence continuous on `interior H` (`ConvexOn.continuousOn_interior`).
   Since `H` is closed and convex, `H \ interior H = frontier H` has Lebesgue measure zero
   (`Convex.addHaar_frontier`), so `volume.restrict H = volume.restrict (interior H)` and
   `(interpolant p f - interpolant p g)^2` is `AEStronglyMeasurable` on `H`.
3. For every `x ∈ H` and every `w ∈ stdSimplex ∩ barycenter p ⁻¹' {x}`,
   `|∑ i, w i * f (p i) - ∑ i, w i * g (p i)| ≤ B`, whence `|interpolant p f x - interpolant p g x| ≤ B`
   and `(interpolant p f x - interpolant p g x)^2 ≤ B^2`. Since `volume H < ⊤`, the squared error
   is integrable on `H` with integral at most `volume.real H * B^2 ≤ c₂ * B^2`.
-/

open scoped BigOperators
open Set Finset MeasureTheory OMA.S_mo_188477

private lemma fiber_nonempty {d n : ℕ} {p : Fin n → Space d} {x : Space d}
    (hx : x ∈ sampleHull p) :
    (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x}).Nonempty := by
  rcases hx with ⟨w, hw, rfl⟩
  exact ⟨w, hw, rfl⟩

private lemma image_bddBelow {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) (x : Space d) :
    BddBelow ((fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
      (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x})) := by
  refine ⟨- ∑ i : Fin n, |f (p i)|, ?_⟩
  rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
  have h1 : ∀ i : Fin n, -|f (p i)| ≤ w i * f (p i) := by
    intro i
    have hw0 : 0 ≤ w i := hw.1 i
    have hw1 : w i ≤ 1 := by
      have := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith [hw.2]
    have habs : |w i * f (p i)| ≤ |f (p i)| := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_of_le_one_left (abs_nonneg _) hw1
    linarith [(abs_le.mp habs).1]
  calc - ∑ i : Fin n, |f (p i)| = ∑ i : Fin n, -|f (p i)| := by rw [Finset.sum_neg_distrib]
    _ ≤ ∑ i : Fin n, w i * f (p i) := Finset.sum_le_sum fun i _ => h1 i

private lemma interpolant_convexOn {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) :
    ConvexOn ℝ (sampleHull p) (interpolant p f) := by
  have hH_conv : Convex ℝ (sampleHull p) :=
    (convex_stdSimplex ℝ (Fin n)).linear_image (barycenter p)
  refine ⟨hH_conv, ?_⟩
  intro x hx y hy a b ha hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hpair : ∀ w₁ ∈ stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x},
          ∀ w₂ ∈ stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {y},
            interpolant p f (a • x + b • y) ≤
              a * (∑ i, w₁ i * f (p i)) + b * (∑ i, w₂ i * f (p i)) := by
        intro w₁ hw₁ w₂ hw₂
        have hw_mem : a • w₁ + b • w₂ ∈
            stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {a • x + b • y} := by
          refine ⟨(convex_stdSimplex ℝ (Fin n)) hw₁.1 hw₂.1 ha hb hab, ?_⟩
          simp only [Set.mem_preimage, mem_singleton_iff, map_add, map_smul]
          have h1 : barycenter p w₁ = x := hw₁.2
          have h2 : barycenter p w₂ = y := hw₂.2
          rw [h1, h2]
        have hsum : (∑ i, (a • w₁ + b • w₂) i * f (p i)) =
            a * (∑ i, w₁ i * f (p i)) + b * (∑ i, w₂ i * f (p i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [← hsum]
        exact csInf_le (image_bddBelow p f (a • x + b • y)) ⟨a • w₁ + b • w₂, hw_mem, rfl⟩
      have hstep1 : ∀ w₂ ∈ stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {y},
          interpolant p f (a • x + b • y) ≤
            a * interpolant p f x + b * (∑ i, w₂ i * f (p i)) := by
        intro w₂ hw₂
        have hle : (interpolant p f (a • x + b • y) - b * (∑ i, w₂ i * f (p i))) / a ≤
            interpolant p f x := by
          refine le_csInf ((fiber_nonempty hx).image _) ?_
          rintro _ ⟨w₁, hw₁, rfl⟩
          rw [div_le_iff₀ ha_pos]
          linarith [hpair w₁ hw₁ w₂ hw₂]
        have := (div_le_iff₀ ha_pos).mp hle
        linarith
      have hstep2 : (interpolant p f (a • x + b • y) - a * interpolant p f x) / b ≤
          interpolant p f y := by
        refine le_csInf ((fiber_nonempty hy).image _) ?_
        rintro _ ⟨w₂, hw₂, rfl⟩
        rw [div_le_iff₀ hb_pos]
        linarith [hstep1 w₂ hw₂]
      have := (div_le_iff₀ hb_pos).mp hstep2
      simp only [smul_eq_mul]
      linarith

private lemma interpolant_sub_le {d n : ℕ} {p : Fin n → Space d} {f g : Space d → ℝ} {B : ℝ}
    (hfg : ∀ i, |f (p i) - g (p i)| ≤ B) {x : Space d} (hx : x ∈ sampleHull p) :
    interpolant p f x - interpolant p g x ≤ B := by
  have hle : interpolant p f x - B ≤ interpolant p g x := by
    refine le_csInf ((fiber_nonempty hx).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 : interpolant p f x ≤ ∑ i, w i * f (p i) :=
      csInf_le (image_bddBelow p f x) ⟨w, hw, rfl⟩
    have h2 : (∑ i, w i * f (p i)) - (∑ i, w i * g (p i)) ≤ B := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ i, (w i * f (p i) - w i * g (p i))
          ≤ ∑ i, w i * B := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hdiff : f (p i) - g (p i) ≤ B := (abs_le.mp (hfg i)).2
            have := mul_le_mul_of_nonneg_left hdiff (hw.1.1 i)
            linarith
        _ = (∑ i, w i) * B := by rw [← Finset.sum_mul]
        _ = B := by rw [hw.1.2, one_mul]
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_188477.main := by
  intro d n p f g c₁ c₂ B hdn _ hpIcc _ _ hgeom hB hfg
  let H : Set (Space d) := sampleHull p
  have hH_conv : Convex ℝ H := (convex_stdSimplex ℝ (Fin n)).linear_image (barycenter p)
  have hH_comp : IsCompact H :=
    (isCompact_stdSimplex ℝ (Fin n)).image (barycenter p).continuous_of_finiteDimensional
  have hH_closed : IsClosed H := hH_comp.isClosed
  have hH_sub : H ⊆ Set.Icc 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · simp only [barycenter, LinearMap.coe_sum, LinearMap.coe_smulRight, LinearMap.proj_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hpIcc i).1 j)
    · simp only [barycenter, LinearMap.coe_sum, LinearMap.coe_smulRight, LinearMap.proj_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      calc ∑ i, w i * p i j ≤ ∑ i, w i * 1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hpIcc i).2 j) (hw.1 i)
        _ = 1 := by simp [hw.2]
  have hp_mem : ∀ i : Fin n, p i ∈ H := by
    intro i
    refine ⟨Pi.single i 1, ?_, ?_⟩
    · refine ⟨fun j => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      · simp
    · ext j
      simp only [barycenter, LinearMap.coe_sum, LinearMap.coe_smulRight, LinearMap.proj_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  have hcount : sampleCount p H = n := by
    classical
    unfold sampleCount
    rw [Finset.filter_true_of_mem fun i _ => hp_mem i, Finset.card_univ, Fintype.card_fin]
  have hvol_le : volume.real H ≤ c₂ := by
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h := (hgeom H hH_conv hH_sub (by rw [hcount]; exact hdn)).2
    rw [hcount] at h
    have hsimp : (n : ℝ) * volume.real H / (n : ℝ) = volume.real H :=
      mul_div_cancel_left₀ _ (ne_of_gt hpos)
    linarith
  have hbound : ∀ x ∈ H, (interpolant p f x - interpolant p g x) ^ 2 ≤ B ^ 2 := by
    intro x hx
    have h1 : interpolant p f x - interpolant p g x ≤ B := interpolant_sub_le hfg hx
    have hfg' : ∀ i, |g (p i) - f (p i)| ≤ B := fun i => by
      rw [abs_sub_comm]; exact hfg i
    have h2 : interpolant p g x - interpolant p f x ≤ B := interpolant_sub_le hfg' hx
    have habs : |interpolant p f x - interpolant p g x| ≤ B := abs_le.mpr ⟨by linarith, h1⟩
    nlinarith [sq_abs (interpolant p f x - interpolant p g x)]
  let err : Space d → ℝ := fun x => (interpolant p f x - interpolant p g x) ^ 2
  have hcont_int : ContinuousOn err (interior H) :=
    (((interpolant_convexOn p f).continuousOn_interior).sub
      ((interpolant_convexOn p g).continuousOn_interior)).pow 2
  have hae_eq : (interior H : Set (Space d)) =ᵐ[volume] H := by
    have hfront : volume (frontier H) = 0 := hH_conv.addHaar_frontier volume
    have hdiff : H \ interior H = frontier H := by
      rw [frontier, hH_closed.closure_eq]
    change ∀ᵐ x ∂volume, (x ∈ interior H) = (x ∈ H)
    rw [ae_iff]
    have hsub : {x | ¬ ((x ∈ interior H) = (x ∈ H))} ⊆ frontier H := by
      intro x hx
      rw [← hdiff]
      by_cases hxH : x ∈ H
      · exact ⟨hxH, fun hxI => hx (by simp [hxI, hxH])⟩
      · have hxI : x ∉ interior H := fun h => hxH (interior_subset h)
        exact absurd (by simp [hxH, hxI]) hx
    exact measure_mono_null hsub hfront
  have hrestrict_eq : volume.restrict (interior H) = volume.restrict H :=
    Measure.restrict_congr_set hae_eq
  have haesm : AEStronglyMeasurable err (volume.restrict H) := by
    rw [← hrestrict_eq]
    exact hcont_int.aestronglyMeasurable isOpen_interior.measurableSet
  have hH_fin : volume H ≠ ⊤ := ne_of_lt hH_comp.measure_lt_top
  have hint_const : IntegrableOn (fun _ : Space d => B ^ 2) H volume :=
    integrableOn_const hH_fin
  have hint : IntegrableOn err H volume := by
    refine hint_const.mono' haesm ?_
    filter_upwards [ae_restrict_mem hH_closed.measurableSet] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound x hx
  refine ⟨hint, ?_⟩
  calc ∫ x in H, err x ≤ ∫ _ in H, B ^ 2 :=
        setIntegral_mono_on hint hint_const hH_closed.measurableSet hbound
    _ = volume.real H * B ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ c₂ * B ^ 2 := mul_le_mul_of_nonneg_right hvol_le (sq_nonneg B)
