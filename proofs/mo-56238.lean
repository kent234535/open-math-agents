import OMAStatements.S_mo_56238

open Set Function Filter MeasureTheory
open scoped NNReal Topology

namespace OMA.S_mo_56238

private theorem field_lip (a q ω β : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    LipschitzWith (rate a q ω β) (field a q ω β f t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let c := (a - 2 * q * Real.cos (ω * t)) * (ω ^ 2 / 4)
  let B := (|a| + 2 * |q|) * (ω ^ 2 / 4)
  have hc : |c| ≤ B := by
    dsimp [c, B]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ω ^ 2 / 4)]
    gcongr
    calc
      _ ≤ |a| + |2 * q * Real.cos (ω * t)| := abs_sub ..
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [Real.abs_cos_le_one (ω * t), mul_nonneg (abs_nonneg q)
          (sub_nonneg.mpr (Real.abs_cos_le_one (ω * t)))]
  have hx : |x.1 - y.1| ≤ ‖x - y‖ := le_max_left _ _
  have hy : |x.2 - y.2| ≤ ‖x - y‖ := le_max_right _ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def]
  change max |x.2 - y.2|
    |(f t - β * x.2 - c * x.1) - (f t - β * y.2 - c * y.1)| ≤
      (1 + |β| + B) * ‖x - y‖
  apply max_le
  · exact hy.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg β]))
  · rw [show (f t - β * x.2 - c * x.1) - (f t - β * y.2 - c * y.1) =
          -(β * (x.2 - y.2) + c * (x.1 - y.1)) by ring, abs_neg]
    calc
      _ ≤ |β * (x.2 - y.2)| + |c * (x.1 - y.1)| := abs_add_le ..
      _ ≤ |β| * ‖x - y‖ + B * ‖x - y‖ := by rw [abs_mul, abs_mul]; gcongr
      _ ≤ _ := by nlinarith [norm_nonneg (x - y)]

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F : ℝ → E → E} {l r : ℝ} {z₀ : E}

private theorem picard_deriv (hF : Continuous (uncurry F)) {g : ℝ → E}
    (hg : Continuous g) (t : ℝ) :
    HasDerivAt (ODE.picard F l z₀ g) (F t (g t)) t := by
  have h : Continuous (fun s => F s (g s)) := hF.comp (continuous_id.prodMk hg)
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable l t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add z₀

private noncomputable def extend (hlr : l ≤ r) (g : C(Icc l r, E)) (t : ℝ) : E :=
  g (projIcc l r hlr t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem extend_at (hlr : l ≤ r) (g : C(Icc l r, E)) (t : Icc l r) :
    extend hlr g t = g t := by simp [extend]

private noncomputable def next (hlr : l ≤ r) (hF : Continuous (uncurry F)) (z₀ : E)
    (g : C(Icc l r, E)) : C(Icc l r, E) :=
  ⟨fun t => ODE.picard F l z₀ (extend hlr g) t,
    (fun t => (picard_deriv hF (g.continuous.comp continuous_projIcc) t).continuousAt)
      |> fun h => (continuous_iff_continuousAt.mpr h).comp continuous_subtype_val⟩

private theorem integral_factor (l t : ℝ) (K D : ℝ) (n : ℕ) :
    (∫ s in l..t, K * (((K * (s - l)) ^ n / (n.factorial : ℝ)) * D)) =
      ((K * (t - l)) ^ (n + 1) / ((n + 1).factorial : ℝ)) * D := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  let A : ℝ := D / ((n + 1).factorial : ℝ)
  have h (s : ℝ) : HasDerivAt (fun w => A * (K * (w - l)) ^ (n + 1))
      (K * (((K * (s - l)) ^ n / (n.factorial : ℝ)) * D)) s := by
    have h₁ : HasDerivAt (fun w => K * (w - l)) K s := by
      simpa using ((hasDerivAt_id s).sub_const l).const_mul K
    have he : A * (↑(n + 1) * (K * (s - l)) ^ (n + 1 - 1) * K) =
        K * (((K * (s - l)) ^ n / (n.factorial : ℝ)) * D) := by
      simp only [A, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp <;> ring
    exact he ▸ (h₁.fun_pow (n + 1)).const_mul A
  have hcont : Continuous (fun s : ℝ => K * (((K * (s - l)) ^ n /
      (n.factorial : ℝ)) * D)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    (hcont.intervalIntegrable l t)]
  simp [A]
  ring

private theorem next_dist (hlr : l ≤ r) (hF : Continuous (uncurry F)) (z₀ : E)
    {K : ℝ≥0} (hlip : ∀ t, LipschitzWith K (F t)) (g h : C(Icc l r, E)) (n : ℕ)
    (t : Icc l r) :
    dist ((next hlr hF z₀)^[n] g t) ((next hlr hF z₀)^[n] h t) ≤
      ((K : ℝ) * ((t : ℝ) - l)) ^ n / (n.factorial : ℝ) * dist g h := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := g) (g := h) t
  | succ n ih =>
    let u := (next hlr hF z₀)^[n] g
    let v := (next hlr hF z₀)^[n] h
    have hu : Continuous (fun s => F s (extend hlr u s)) :=
      hF.comp (continuous_id.prodMk (u.continuous.comp continuous_projIcc))
    have hv : Continuous (fun s => F s (extend hlr v s)) :=
      hF.comp (continuous_id.prodMk (v.continuous.comp continuous_projIcc))
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
    change ‖(z₀ + ∫ s in l..(t : ℝ), F s (extend hlr u s)) -
      (z₀ + ∫ s in l..(t : ℝ), F s (extend hlr v s))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (hu.intervalIntegrable l t) (hv.intervalIntegrable l t), ← integral_factor]
    apply intervalIntegral.norm_integral_le_of_norm_le t.property.1
    · filter_upwards with s hs
      have hs' : s ∈ Icc l r := ⟨hs.1.le, hs.2.trans t.property.2⟩
      rw [← dist_eq_norm]
      change dist (F s (extend hlr u s)) (F s (extend hlr v s)) ≤ _
      rw [show extend hlr u s = u ⟨s, hs'⟩ from extend_at hlr u ⟨s, hs'⟩,
        show extend hlr v s = v ⟨s, hs'⟩ from extend_at hlr v ⟨s, hs'⟩]
      exact ((hlip s).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (ih ⟨s, hs'⟩) K.coe_nonneg)
    · exact (show Continuous (fun s : ℝ => (K : ℝ) *
          (((K : ℝ) * (s - l)) ^ n / (n.factorial : ℝ) * dist g h)) by
        fun_prop).intervalIntegrable l t

private theorem picard_agrees (hlr : l ≤ r) (hF : Continuous (uncurry F)) (z₀ : E)
    (n : ℕ) (t : Icc l r) :
    (ODE.picard F l z₀)^[n] (fun _ => z₀) t =
      (next hlr hF z₀)^[n] (ContinuousMap.const _ z₀) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply']
    change z₀ + _ = z₀ + _
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    have hs' : s ∈ Icc l r := ⟨hs.1, hs.2.trans t.property.2⟩
    exact congrArg (F s) ((ih ⟨s, hs'⟩).trans (extend_at hlr _ ⟨s, hs'⟩).symm)

end Integral

end OMA.S_mo_56238

open OMA.S_mo_56238 in
theorem OMA.solution : type_of% @OMA.S_mo_56238.main := by
  intro a q ω β l r f z₀ hlr hf
  let F := field a q ω β f
  let K := rate a q ω β
  change ∃ z : ℝ → (ℝ × ℝ), _
  have hF : Continuous (uncurry F) := by
    change Continuous (fun p : ℝ × (ℝ × ℝ) =>
      (p.2.2, f p.1 - β * p.2.2 - (a - 2 * q * Real.cos (ω * p.1)) *
        (ω ^ 2 / 4) * p.2.1))
    fun_prop
  have hlip : ∀ t, LipschitzWith K (F t) := field_lip a q ω β f
  let N := next hlr.le hF z₀
  let g₀ : C(Icc l r, ℝ × ℝ) := ContinuousMap.const _ z₀
  let : Nonempty C(Icc l r, ℝ × ℝ) := ⟨g₀⟩
  obtain ⟨m, hm⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ) * (r - l))
    |>.eventually (gt_mem_nhds zero_lt_one)).exists
  let L : ℝ≥0 := ⟨((K : ℝ) * (r - l)) ^ m / (m.factorial : ℝ), by positivity⟩
  have hN : ContractingWith L N^[m] := by
    refine ⟨hm, LipschitzWith.of_dist_le_mul fun u v => (ContinuousMap.dist_le
      (mul_nonneg L.coe_nonneg dist_nonneg)).2 fun t => ?_⟩
    refine (next_dist hlr.le hF z₀ hlip u v m t).trans ?_
    change ((K : ℝ) * ((t : ℝ) - l)) ^ m / (m.factorial : ℝ) * dist u v ≤
      ((K : ℝ) * (r - l)) ^ m / (m.factorial : ℝ) * dist u v
    have ht₀ : 0 ≤ (t : ℝ) - l := sub_nonneg.mpr t.property.1
    have ht₁ : (t : ℝ) - l ≤ r - l := sub_le_sub_right t.property.2 l
    gcongr
  let g := hN.fixedPoint _
  have hg : IsFixedPt N g := hN.isFixedPt_fixedPoint_iterate
  let z := ODE.picard F l z₀ (extend hlr.le g)
  have hz (t : Icc l r) : z t = g t := congrArg (fun u : C(Icc l r, ℝ × ℝ) => u t) hg.eq
  have hz₀ : z l = z₀ := by simp [z]
  have hzd (t : ℝ) (ht : t ∈ Icc l r) : HasDerivAt z (F t (z t)) t := by
    rw [hz ⟨t, ht⟩, ← extend_at hlr.le g ⟨t, ht⟩]
    exact picard_deriv hF (g.continuous.comp continuous_projIcc) t
  have hzc : ContinuousOn z (Icc l r) := HasDerivAt.continuousOn hzd
  have cert (u u' : ℝ → (ℝ × ℝ)) (δ ε : ℝ) (hu : ContinuousOn u (Icc l r))
      (hud : ∀ t ∈ Ico l r, HasDerivAt u (u' t) t)
      (he : ∀ t ∈ Ico l r, ‖u' t - F t (u t)‖ ≤ ε)
      (hi : dist (u l) z₀ ≤ δ) :
      ∀ t ∈ Icc l r, dist (u t) (z t) ≤ gronwallBound δ K ε (t - l) := by
    have hb := dist_le_of_approx_trajectories_ODE (εg := (0 : ℝ)) hlip hu
        (fun t ht => (hud t ht).hasDerivWithinAt)
        (fun t ht => by rw [dist_eq_norm]; exact he t ht) hzc
        (fun t ht => (hzd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
        (fun _ _ => by rw [dist_self]) (by rwa [hz₀] : dist (u l) (z l) ≤ δ)
    rwa [add_zero] at hb
  refine ⟨z, hz₀, hzd, ?_, cert⟩
  intro M hM n t ht
  have hd : dist g₀ g ≤ gronwallBound 0 K M (r - l) := by
    have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM l ⟨le_rfl, hlr⟩)
    have hbound := cert (fun _ => z₀) (fun _ => 0) 0 M continuous_const.continuousOn
      (fun t _ => hasDerivAt_const t z₀) (fun s hs => by simpa using hM s hs) (by simp)
    have hmono := gronwallBound_mono (δ := 0) (K := (K : ℝ)) (ε := M)
      le_rfl hM₀ K.coe_nonneg
    have hnonneg : 0 ≤ gronwallBound 0 K M (r - l) := by
      simpa only [gronwallBound_x0] using hmono (sub_nonneg.mpr hlr.le)
    refine (ContinuousMap.dist_le hnonneg).2 fun s => ?_
    calc
      dist (g₀ s) (g s) = dist z₀ (z s) := by rw [hz s]; rfl
      _ ≤ gronwallBound 0 K M ((s : ℝ) - l) := hbound s s.property
      _ ≤ _ := hmono (sub_le_sub_right s.property.2 l)
  let s : Icc l r := ⟨t, ht⟩
  have hgn : N^[n] g = g := (hg.iterate n).eq
  have h := next_dist hlr.le hF z₀ hlip g₀ g n s
  change dist (N^[n] g₀ s) (N^[n] g s) ≤ _ at h
  rw [hgn] at h
  rw [approx, picard_agrees hlr.le hF z₀ n s, hz s]
  have ht₀ : 0 ≤ t - l := sub_nonneg.mpr ht.1
  exact h.trans (mul_le_mul_of_nonneg_left hd (by positivity))
