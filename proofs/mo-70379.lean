import OMAStatements.S_mo_70379

noncomputable section

open Set Filter
open scoped Topology Interval

namespace OMA.S_mo_70379

private theorem diff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2

private theorem cdiff2 {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hd : ContDiff ℝ 1 (deriv f)) : ContDiff ℝ 2 f := by
  change ContDiff ℝ (1 + 1) f
  exact contDiff_succ_iff_deriv.mpr ⟨hf, by simp, hd⟩

private theorem cdiff1 {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hd : Continuous (deriv f)) : ContDiff ℝ 1 f :=
  contDiff_one_iff_deriv.mpr ⟨hf, hd⟩

private def er (r x : ℝ) : ℝ := Real.exp (r * x)

private theorem er_diff (r x : ℝ) : HasDerivAt (er r) (r * er r x) x := by
  change HasDerivAt (fun y => Real.exp (r * y)) (r * Real.exp (r * x)) x
  simpa [er, mul_comm] using ((hasDerivAt_id x).const_mul r).exp

private theorem er_smooth (r : ℝ) : ContDiff ℝ 2 (er r) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private theorem exp_cancel (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem continuous_op (a b c : ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (linOp a b c v) :=
  (continuous_const.mul hv.continuous |>.sub
    (continuous_const.mul (diff2 hv).continuous)).sub
    (continuous_const.mul ((contDiff_one_iff_deriv.mp (diff2 hv)).2))

private theorem op_add (a b c : ℝ) {f w : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hw : ContDiff ℝ 2 w) (x : ℝ) :
    linOp a b c (f + w) x = linOp a b c f x + linOp a b c w x := by
  have hd : deriv (f + w) = deriv f + deriv w :=
    funext fun y => ((hf.differentiable (by norm_num) y).hasDerivAt.add
      (hw.differentiable (by norm_num) y).hasDerivAt).deriv
  have hdd : deriv (deriv f + deriv w) x = deriv (deriv f) x + deriv (deriv w) x :=
    (((diff2 hf).differentiable (by norm_num) x).hasDerivAt.add
      ((diff2 hw).differentiable (by norm_num) x).hasDerivAt).deriv
  unfold linOp
  rw [hd, hdd]
  change c * (f x + w x) - b * (deriv f x + deriv w x) - _ = _
  ring

private theorem op_exp (a b c : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (x : ℝ) :
    linOp a b c (fun y => Real.exp y * v y) x =
      Real.exp x * linOp a (b + 2 * a) (c - b - a) v x := by
  have vd (y : ℝ) := (hv.differentiable (by norm_num) y).hasDerivAt
  have vdd := ((diff2 hv).differentiable (by norm_num) x).hasDerivAt
  have h₁ : deriv (fun y => Real.exp y * v y) =
      fun y => Real.exp y * (v y + deriv v y) := by
    funext y
    have h := ((Real.hasDerivAt_exp y).mul (vd y)).deriv
    change deriv (fun z => Real.exp z * v z) y = _ at h
    rw [h]
    ring
  have h₂ := ((Real.hasDerivAt_exp x).mul ((vd x).add vdd)).deriv
  change deriv (fun y => Real.exp y * (v y + deriv v y)) x =
    Real.exp x * (v x + deriv v x) + Real.exp x * (deriv v x + deriv (deriv v) x) at h₂
  unfold linOp
  rw [h₁, h₂]
  ring

private theorem primitive_diff {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, h t) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
    hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt

private def mode (r B : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  er r x * (B + ∫ t in (0 : ℝ)..x, er (-r) t * h t)

private theorem mode_deriv (r B : ℝ) {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (mode r B h) (r * mode r B h x + h x) x := by
  have hprod : HasDerivAt (mode r B h)
      (r * er r x * (B + ∫ t in (0 : ℝ)..x, er (-r) t * h t) +
        er r x * (er (-r) x * h x)) x :=
    (er_diff r x).mul
      (primitive_diff ((er_smooth (-r)).continuous.mul hh) x |>.const_add B)
  have he : er r x * er (-r) x = 1 := by
    unfold er
    rw [← Real.exp_add, show r * x + -r * x = 0 by ring, Real.exp_zero]
  have hval : r * er r x * (B + ∫ t in (0 : ℝ)..x, er (-r) t * h t) +
      er r x * (er (-r) x * h x) = r * mode r B h x + h x := by
    dsimp only [mode]
    linear_combination h x * he
  rwa [hval] at hprod

private theorem mode_repr (r : ℝ) {h w : ℝ → ℝ} (hh : Continuous h)
    (hw : ∀ x, HasDerivAt w (r * w x + h x) x) :
    w = mode r (w 0) h := by
  let z := mode r (w 0) h
  let k := fun x => er (-r) x * (w x - z x)
  have hk (x : ℝ) : HasDerivAt k 0 x := by
    have hx : HasDerivAt k (-r * er (-r) x * (w x - z x) +
        er (-r) x * (r * w x + h x - (r * z x + h x))) x :=
      (er_diff (-r) x).mul ((hw x).sub (mode_deriv r (w 0) hh x))
    rwa [show -r * er (-r) x * (w x - z x) +
      er (-r) x * (r * w x + h x - (r * z x + h x)) = 0 by ring] at hx
  have hk0 : k 0 = 0 := by simp [k, z, mode, er]
  funext x
  have hx := (is_const_of_deriv_eq_zero (fun y => (hk y).differentiableAt)
    (fun y => (hk y).deriv) x 0).trans hk0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne')

private theorem root_identities {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    let r := rootPlus a b c
    let s := rootMinus a b c
    s < r ∧ a * (r + s) = -b ∧ a * (r * s) = -c := by
  let d := Real.sqrt (b ^ 2 + 4 * a * c)
  have hd : d ^ 2 = b ^ 2 + 4 * a * c :=
    Real.sq_sqrt (by positivity)
  have hdpos : 0 < d := Real.sqrt_pos.2 (by positivity)
  change (-b - d) / (2 * a) < (-b + d) / (2 * a) ∧
    a * (((-b + d) / (2 * a)) + ((-b - d) / (2 * a))) = -b ∧
    a * (((-b + d) / (2 * a)) * ((-b - d) / (2 * a))) = -c
  refine ⟨(div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith), ?_, ?_⟩
  · field_simp; ring
  · field_simp; nlinarith [congrArg (fun x : ℝ => a * x) hd]

private theorem cont_modes (a b c A B : ℝ) (q : ℝ → ℝ)
    (ha : 0 < a) (hc : 0 < c) :
    let r := rootPlus a b c
    let s := rootMinus a b c
    let d := r - s
    let h := fun x => (-1 / a) * q x
    continuation a b c q A B =
      fun x => (mode r (d * A) h x - mode s (-(d * B)) h x) / d := by
  dsimp only
  funext x
  have hd : rootPlus a b c - rootMinus a b c ≠ 0 :=
    (sub_pos.mpr (root_identities ha hc).1).ne'
  have hi (k : ℝ) :
      (∫ t in (0 : ℝ)..x, er (-k) t * ((-1 / a) * q t)) =
        (-1 / a) * ∫ t in (0 : ℝ)..x, Real.exp (-k * t) * q t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [er]
    ring
  simp only [continuation, mode]
  rw [hi, hi]
  simp only [er]
  field_simp [ha.ne', hd]; ring

private theorem ode_formula {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {q : ℝ → ℝ} (hq : Continuous q) (f : ℝ → ℝ) :
    (ContDiff ℝ 2 f ∧ linOp a b c f = q) ↔
      ∃ A B, f = continuation a b c q A B := by
  let r := rootPlus a b c
  let s := rootMinus a b c
  let d := r - s
  let h := fun x => (-1 / a) * q x
  have hh : Continuous h := continuous_const.mul hq
  obtain ⟨hlt, hsum, hprod⟩ := root_identities (b := b) ha hc
  change s < r at hlt
  change a * (r + s) = -b at hsum
  change a * (r * s) = -c at hprod
  have hd : d ≠ 0 := (sub_pos.mpr hlt).ne'
  have haq (x : ℝ) : a * h x = -q x := by dsimp [h]; field_simp
  constructor
  · rintro ⟨hf, hL⟩
    let fd := hf.differentiable (by norm_num)
    let fdd := (diff2 hf).differentiable (by norm_num)
    have hm (k l : ℝ) (hsum' : a * (k + l) = -b) (hprod' : a * (k * l) = -c) :
        (fun x => deriv f x - l * f x) = mode k (deriv f 0 - l * f 0) h := by
      apply mode_repr k hh
      intro x
      have hdx := ((fdd x).hasDerivAt.sub ((fd x).hasDerivAt.const_mul l))
      have hLx := congrFun hL x
      unfold linOp at hLx
      have hv : deriv (deriv f) x - l * deriv f x = k * (deriv f x - l * f x) + h x := by
        apply mul_left_cancel₀ ha.ne'
        linear_combination -hLx - deriv f x * hsum' + f x * hprod' - haq x
      rwa [hv] at hdx
    have hr := hm r s hsum hprod
    have hs := hm s r (by simpa [add_comm] using hsum) (by simpa [mul_comm] using hprod)
    let A := (deriv f 0 - s * f 0) / d
    let B := (r * f 0 - deriv f 0) / d
    have hA : d * A = deriv f 0 - s * f 0 := by dsimp [A]; field_simp
    have hB : -(d * B) = deriv f 0 - r * f 0 := by dsimp [B]; field_simp; ring
    refine ⟨A, B, ?_⟩
    rw [show continuation a b c q A B =
      (fun x => (mode r (d * A) h x - mode s (-(d * B)) h x) / d)
      from cont_modes a b c A B q ha hc]
    rw [hA, hB, ← hr, ← hs]
    funext x
    apply (eq_div_iff hd).2
    dsimp [d]
    ring
  · rintro ⟨A, B, rfl⟩
    let z := mode r (d * A) h
    let w := mode s (-(d * B)) h
    let F := fun x => (z x - w x) / d
    rw [show continuation a b c q A B = F from cont_modes a b c A B q ha hc]
    have hz (x : ℝ) : HasDerivAt z (r * z x + h x) x := mode_deriv r _ hh x
    have hw (x : ℝ) : HasDerivAt w (s * w x + h x) x := mode_deriv s _ hh x
    have hF (x : ℝ) : HasDerivAt F (s * F x + z x) x := by
      have hx := ((hz x).sub (hw x)).div_const d
      change HasDerivAt F ((r * z x + h x - (s * w x + h x)) / d) x at hx
      have he : (r * z x + h x - (s * w x + h x)) / d = s * F x + z x := by
        dsimp only [F]
        field_simp [hd]
        dsimp [d]
        ring
      rwa [he] at hx
    have hFd : Differentiable ℝ F := fun x => (hF x).differentiableAt
    have hzd : Differentiable ℝ z := fun x => (hz x).differentiableAt
    have hDF : deriv F = fun x => s * F x + z x := funext fun x => (hF x).deriv
    have hz' : ContDiff ℝ 1 z := cdiff1 hzd (by
      rw [show deriv z = _ from funext fun x => (hz x).deriv]
      exact (continuous_const.mul hzd.continuous).add hh)
    have hF' : ContDiff ℝ 1 F := cdiff1 hFd (by
      rw [hDF]
      exact (continuous_const.mul hFd.continuous).add hzd.continuous)
    refine ⟨cdiff2 hFd ?_, funext fun x => ?_⟩
    · rw [hDF]
      exact (contDiff_const.mul hF').add hz'
    · have hdd : deriv (deriv F) x = s * (s * F x + z x) + (r * z x + h x) := by
        rw [hDF]
        exact (((hF x).const_mul s).add (hz x)).deriv
      unfold linOp
      rw [hdd, congrFun hDF x]
      linear_combination F x * hprod - (s * F x + z x) * hsum - haq x

private theorem kernel_formula (a b c : ℝ) (q : ℝ → ℝ) (hq : Continuous q)
    (A B x : ℝ) :
    let r := rootPlus a b c
    let s := rootMinus a b c
    continuation a b c q A B x =
      A * Real.exp (r * x) + B * Real.exp (s * x) -
        (∫ t in (0 : ℝ)..x, q (x - t) * (Real.exp (r * t) - Real.exp (s * t))) /
          (a * (r - s)) := by
  let r := rootPlus a b c
  let s := rootMinus a b c
  have hJ (k : ℝ) :
      Real.exp (k * x) * (∫ t in (0 : ℝ)..x, Real.exp (-k * t) * q t) =
        ∫ t in (0 : ℝ)..x, q (x - t) * Real.exp (k * t) := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ t in (0 : ℝ)..x, q t * Real.exp (k * (x - t)) := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only
        rw [← mul_assoc, ← Real.exp_add, show k * x + -k * t = k * (x - t) by ring, mul_comm]
      _ = _ := by
        have he := intervalIntegral.integral_comp_sub_left
          (f := fun t => q t * Real.exp (k * (x - t))) (a := (0 : ℝ)) (b := x) x
        simpa only [sub_self, sub_zero, sub_sub_cancel] using he.symm
  have hi (k : ℝ) :
      IntervalIntegrable (fun t => q (x - t) * Real.exp (k * t)) MeasureTheory.volume 0 x :=
    ((hq.comp (continuous_const.sub continuous_id)).mul (er_smooth k).continuous).intervalIntegrable _ _
  have hj : (∫ t in (0 : ℝ)..x, q (x - t) * (Real.exp (r * t) - Real.exp (s * t))) =
      (∫ t in (0 : ℝ)..x, q (x - t) * Real.exp (r * t)) -
        ∫ t in (0 : ℝ)..x, q (x - t) * Real.exp (s * t) := by
    simp only [mul_sub, intervalIntegral.integral_sub (hi r) (hi s)]
  dsimp only [continuation]
  change _ = A * Real.exp (r * x) + B * Real.exp (s * x) - _
  rw [hJ, hJ, hj]

private theorem min_zero {r w : ℝ} :
    min r w = 0 ↔ 0 ≤ r ∧ 0 ≤ w ∧ (0 < w → r = 0) := by
  constructor
  · intro h
    refine ⟨h ▸ min_le_left _ _, h ▸ min_le_right _ _, fun hw => ?_⟩
    rcases min_choice r w with e | e
    · linarith
    · linarith
  · rintro ⟨hr, hw, hh⟩
    rcases hw.eq_or_lt with e | e
    · rw [← e, min_eq_right hr]
    · rw [hh e, min_eq_left hw]

private theorem diffusion_pos {p : Parameters} (hp : Admissible p) : 0 < diffusion p := by
  have := hp.1
  unfold diffusion
  positivity

private theorem discount_pos {p : Parameters} (hp : Admissible p) : 0 < discount p :=
  hp.2.1.trans (hp.2.2.1.trans hp.2.2.2.1)

private theorem lower_lt_upper {p : Parameters} (hp : Admissible p) (x : ℝ) :
    lower p x < upper p x :=
  mul_lt_mul_of_pos_left hp.2.2.2.2.2 (Real.exp_pos x)

private theorem obstacle_op (p : Parameters) (D x : ℝ) :
    linOp (diffusion p) (drift p) (discount p) (fun y => Real.exp y * D) x =
      (discount p - p.mu) * (Real.exp x * D) := by
  rw [op_exp _ _ _ (v := fun _ => D) contDiff_const]
  simp [linOp, drift]
  ring

private theorem op_congr_at (a b c : ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) : linOp a b c f x = linOp a b c g x := by
  simp only [linOp, h.self_of_nhds, h.deriv_eq, h.deriv.deriv_eq]

private theorem allowed_region_iff {S : Set ℝ} {h : ℝ → ℝ} (hh : Continuous h) :
    AllowedRegion S h ↔ Continuous (restricted S h) ∧ ∀ x ∈ S, 0 < h x := by
  classical
  constructor
  · rintro ⟨hpos, hO, hC⟩
    have hboundary (x : ℝ) (hx : x ∈ frontier S) : h x = 0 := by
      have hnot : x ∉ S := by
        have hn : x ∉ interior S := hx.2
        rwa [hO.interior_eq] at hn
      have hcl : x ∈ closure S := hx.1
      have hu := closure_mono (show S ⊆ S ∪ {y | h y ≤ 0} from subset_union_left) hcl
      rw [hC.closure_eq] at hu
      have hle : h x ≤ 0 := Or.resolve_left hu hnot
      have hclosed : IsClosed {y | 0 ≤ h y} := isClosed_le continuous_const hh
      have hnon := closure_mono (show S ⊆ {y | 0 ≤ h y} from fun y hy => (hpos y hy).le) hcl
      rw [hclosed.closure_eq] at hnon
      exact le_antisymm hle hnon
    refine ⟨?_, hpos⟩
    have he : restricted S h = S.piecewise h (fun _ => 0) := by
      funext x
      by_cases hx : x ∈ S <;> simp [restricted, Set.piecewise, hx]
    rw [he]
    exact hh.piecewise hboundary continuous_const
  · rintro ⟨hcont, hpos⟩
    refine ⟨hpos, ?_, ?_⟩
    · have he : S = {x | 0 < restricted S h x} := by
        ext x
        by_cases hx : x ∈ S
        · simp [restricted, hx, hpos x hx]
        · simp [restricted, hx]
      rw [he]
      exact isOpen_lt continuous_const hcont
    · have he : S ∪ {x | h x ≤ 0} =
          {x | restricted S h x = h x} ∪ {x | h x ≤ 0} := by
        ext x
        change (x ∈ S ∨ h x ≤ 0) ↔ (restricted S h x = h x ∨ h x ≤ 0)
        by_cases hx : x ∈ S
        · simp [restricted, hx]
        · simp only [restricted, hx, if_false, false_or]
          exact ⟨Or.inr, fun he => he.elim (fun e => e.ge) id⟩
      rw [he]
      exact (isClosed_eq hcont hh).union (isClosed_le hh continuous_const)

private theorem reconstruction (p : Parameters) (g₁ g₂ : ℝ → ℝ)
    (hp : Admissible p) (hg : Data g₁ g₂) (f₁ f₂ : ℝ → ℝ) :
    Solution p g₁ g₂ f₁ f₂ ↔
      ∃ U L A B C E, Certificate p g₁ g₂ U L A B ∧
        f₁ = firstCandidate p g₁ g₂ U C E ∧
        f₂ = fun x => f₁ x + gapCandidate p g₁ g₂ U L A B x := by
  let a := diffusion p
  let b := drift p
  let c := discount p
  have ha : 0 < a := diffusion_pos hp
  have hc : 0 < c := discount_pos hp
  have hdata : Continuous (fun x => p.lambda * (g₂ x - g₁ x)) :=
    continuous_const.mul (hg.2.1.continuous.sub hg.1.continuous)
  have hUp : Continuous (upperExcess p g₁ g₂) := hdata.sub
    (continuous_const.mul (Real.continuous_exp.mul continuous_const))
  have hLow : Continuous (lowerExcess p g₁ g₂) :=
    (continuous_const.mul (Real.continuous_exp.mul continuous_const)).sub hdata
  constructor
  · rintro ⟨hf₁, hf₂, hh⟩
    let R₁ := residual p g₁ f₁
    let R₂ := residual p g₂ f₂
    let w := f₂ - f₁
    have hw : ContDiff ℝ 2 w := hf₂.sub hf₁
    have hR₁ : Continuous R₁ := (continuous_op a b c hf₁).sub
      (continuous_const.mul hg.1.continuous)
    have hR₂ : Continuous R₂ := (continuous_op a b c hf₂).sub
      (continuous_const.mul hg.2.1.continuous)
    have hF : f₂ = f₁ + w := by
      funext x
      change f₂ x = f₁ x + (f₂ x - f₁ x)
      ring
    have hOp (x : ℝ) : linOp a b c w x =
        R₂ x - R₁ x + p.lambda * (g₂ x - g₁ x) := by
      have he := congrArg (fun F => linOp a b c F x) hF
      rw [op_add a b c hf₁ hw] at he
      unfold R₁ R₂ residual
      change _ = (linOp a b c f₂ x - _) - (linOp a b c f₁ x - _) + _
      linarith
    have hmin (x : ℝ) :
        min (R₁ x) (upper p x - w x) = 0 ∧ min (R₂ x) (w x - lower p x) = 0 := by
      obtain ⟨h₁, h₂⟩ := hh x
      have e₁ : upper p x - w x = f₁ x - f₂ x + Real.exp x * p.D1 := by
        change Real.exp x * p.D1 - (f₂ x - f₁ x) = _
        ring
      exact ⟨e₁ ▸ h₁, h₂⟩
    have h₁ (x : ℝ) := min_zero.mp (hmin x).1
    have h₂ (x : ℝ) := min_zero.mp (hmin x).2
    let U := {x | 0 < R₁ x}
    let L := {x | 0 < R₂ x}
    have up (x : ℝ) (hx : x ∈ U) : w x = upper p x ∧ R₁ x = upperExcess p g₁ g₂ x := by
      have hn : ∀ᶠ y in 𝓝 x, 0 < R₁ y := hR₁.continuousAt (Ioi_mem_nhds hx)
      have he : w =ᶠ[𝓝 x] upper p := hn.mono fun y hy => by
        apply le_antisymm (sub_nonneg.mp (h₁ y).2.1)
        exact le_of_not_gt (fun h => hy.ne' ((h₁ y).2.2 (sub_pos.mpr h)))
      have hzero := (h₂ x).2.2 (by rw [he.self_of_nhds]; exact sub_pos.mpr (lower_lt_upper hp x))
      have h := hOp x
      rw [op_congr_at a b c he, hzero] at h
      change linOp a b c (fun y => Real.exp y * p.D1) x = _ at h
      rw [obstacle_op] at h
      exact ⟨he.self_of_nhds, by unfold upperExcess upper; change _ = _ - (c - p.mu) * _; linarith⟩
    have down (x : ℝ) (hx : x ∈ L) : w x = lower p x ∧ R₂ x = lowerExcess p g₁ g₂ x := by
      have hn : ∀ᶠ y in 𝓝 x, 0 < R₂ y := hR₂.continuousAt (Ioi_mem_nhds hx)
      have he : w =ᶠ[𝓝 x] lower p := hn.mono fun y hy => by
        apply le_antisymm _ (sub_nonneg.mp (h₂ y).2.1)
        exact le_of_not_gt (fun h => hy.ne' ((h₂ y).2.2 (sub_pos.mpr h)))
      have hzero := (h₁ x).2.2 (by rw [he.self_of_nhds]; exact sub_pos.mpr (lower_lt_upper hp x))
      have h := hOp x
      rw [op_congr_at a b c he, hzero] at h
      change linOp a b c (fun y => Real.exp y * p.D2) x = _ at h
      rw [obstacle_op] at h
      exact ⟨he.self_of_nhds, by unfold lowerExcess lower; change _ = (c - p.mu) * _ - _; linarith⟩
    have e₁ : restricted U (upperExcess p g₁ g₂) = R₁ := by
      funext x
      by_cases hx : x ∈ U
      · simpa [restricted, hx] using (up x hx).2.symm
      · rw [restricted, if_neg hx]
        exact le_antisymm (h₁ x).1 (le_of_not_gt hx)
    have e₂ : restricted L (lowerExcess p g₁ g₂) = R₂ := by
      funext x
      by_cases hx : x ∈ L
      · simpa [restricted, hx] using (down x hx).2.symm
      · rw [restricted, if_neg hx]
        exact le_antisymm (h₂ x).1 (le_of_not_gt hx)
    let q₁ := forcing p g₁ U (upperExcess p g₁ g₂)
    let q₂ := forcing p g₂ L (lowerExcess p g₁ g₂)
    have hq₁ : Continuous q₁ := by unfold q₁ forcing; rw [e₁]; exact
      (continuous_const.mul hg.1.continuous).add hR₁
    have hq₂ : Continuous q₂ := by unfold q₂ forcing; rw [e₂]; exact
      (continuous_const.mul hg.2.1.continuous).add hR₂
    have hwq : linOp a b c w = fun x => q₂ x - q₁ x := by
      funext x
      dsimp only [q₁, q₂, forcing]
      rw [e₁, e₂, hOp]
      ring
    have hfq : linOp a b c f₁ = q₁ := by
      funext x
      dsimp only [q₁, forcing]
      rw [e₁]
      unfold R₁ residual
      change linOp a b c f₁ x = _ + (linOp a b c f₁ x - _)
      ring
    obtain ⟨A, B, hew⟩ := (ode_formula ha hc (hq₂.sub hq₁) w).mp ⟨hw, hwq⟩
    obtain ⟨C, E, hef⟩ := (ode_formula ha hc hq₁ f₁).mp ⟨hf₁, hfq⟩
    change w = gapCandidate p g₁ g₂ U L A B at hew
    have hU := (allowed_region_iff hUp).mpr
      ⟨e₁ ▸ hR₁, fun x hx => (up x hx).2 ▸ (show 0 < R₁ x from hx)⟩
    have hL := (allowed_region_iff hLow).mpr
      ⟨e₂ ▸ hR₂, fun x hx => (down x hx).2 ▸ (show 0 < R₂ x from hx)⟩
    refine ⟨U, L, A, B, C, E, ⟨hU, hL, ?_⟩, hef, hew ▸ hF⟩
    intro x
    dsimp only
    rw [← hew]
    exact ⟨sub_nonneg.mp (h₂ x).2.1, sub_nonneg.mp (h₁ x).2.1,
      fun hx => (up x hx).1, fun hx => (down x hx).1⟩
  · rintro ⟨U, L, A, B, C, E, ⟨hU', hL', htests⟩, hf, hF⟩
    obtain ⟨hU, hUP⟩ := (allowed_region_iff hUp).mp hU'
    obtain ⟨hL, hLP⟩ := (allowed_region_iff hLow).mp hL'
    let w := gapCandidate p g₁ g₂ U L A B
    let q₁ := forcing p g₁ U (upperExcess p g₁ g₂)
    let q₂ := forcing p g₂ L (lowerExcess p g₁ g₂)
    have hq₁ : Continuous q₁ := (continuous_const.mul hg.1.continuous).add hU
    have hq₂ : Continuous q₂ := (continuous_const.mul hg.2.1.continuous).add hL
    obtain ⟨hf₁, e₁⟩ := (ode_formula ha hc hq₁ f₁).mpr ⟨C, E, hf⟩
    obtain ⟨hw, ew⟩ := (ode_formula ha hc (hq₂.sub hq₁) w).mpr ⟨A, B, rfl⟩
    change f₂ = f₁ + w at hF
    have hf₂ : ContDiff ℝ 2 f₂ := hF ▸ hf₁.add hw
    have e₂ : linOp a b c f₂ = q₂ := by
      funext x
      rw [hF, op_add a b c hf₁ hw, congrFun e₁ x, congrFun ew x]
      change q₁ x + (q₂ x - q₁ x) = q₂ x
      ring
    refine ⟨hf₁, hf₂, fun x => ?_⟩
    obtain ⟨hl, hu, hux, hlx⟩ := htests x
    change lower p x ≤ w x at hl
    change w x ≤ upper p x at hu
    change x ∈ U → w x = upper p x at hux
    change x ∈ L → w x = lower p x at hlx
    have hr₁ : residual p g₁ f₁ x = restricted U (upperExcess p g₁ g₂) x := by
      change linOp a b c f₁ x - _ = _
      rw [congrFun e₁ x]
      simp [q₁, forcing]
    have hr₂ : residual p g₂ f₂ x = restricted L (lowerExcess p g₁ g₂) x := by
      change linOp a b c f₂ x - _ = _
      rw [congrFun e₂ x]
      simp [q₂, forcing]
    have hob₁ : f₁ x - f₂ x + Real.exp x * p.D1 = upper p x - w x := by
      rw [hF]
      change f₁ x - (f₁ x + w x) + upper p x = upper p x - w x
      ring
    have hob₂ : f₂ x - f₁ x - Real.exp x * p.D2 = w x - lower p x := by
      rw [hF]
      change f₁ x + w x - f₁ x - lower p x = w x - lower p x
      ring
    rw [hr₁, hr₂, hob₁, hob₂]
    constructor
    · by_cases hx : x ∈ U
      · rw [restricted, if_pos hx, hux hx, sub_self, min_eq_right (hUP x hx).le]
      · rw [restricted, if_neg hx, min_eq_left (sub_nonneg.mpr hu)]
    · by_cases hx : x ∈ L
      · rw [restricted, if_pos hx, hlx hx, sub_self, min_eq_right (hLP x hx).le]
      · rw [restricted, if_neg hx, min_eq_left (sub_nonneg.mpr hl)]

private theorem solvability (p : Parameters) (g₁ g₂ : ℝ → ℝ)
    (hp : Admissible p) (hg : Data g₁ g₂) :
    (∃ f₁ f₂, Solution p g₁ g₂ f₁ f₂) ↔ ∃ U L A B, Certificate p g₁ g₂ U L A B := by
  constructor
  · rintro ⟨f₁, f₂, hs⟩
    obtain ⟨U, L, A, B, _, _, hcert, _, _⟩ := (reconstruction p g₁ g₂ hp hg f₁ f₂).mp hs
    exact ⟨U, L, A, B, hcert⟩
  · rintro ⟨U, L, A, B, hcert⟩
    let f₁ := firstCandidate p g₁ g₂ U 0 0
    let f₂ := fun x => f₁ x + gapCandidate p g₁ g₂ U L A B x
    exact ⟨f₁, f₂, (reconstruction p g₁ g₂ hp hg f₁ f₂).mpr ⟨U, L, A, B, 0, 0, hcert, rfl, rfl⟩⟩

private theorem res_diff (p : Parameters) (g₁ g₂ f₁ v : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f₁) (hv : ContDiff ℝ 2 v) (x : ℝ) :
    residual p g₂ (fun y => f₁ y + Real.exp y * v y) x - residual p g₁ f₁ x =
      Real.exp x * gapResidual p g₁ g₂ v x := by
  have he := exp_cancel x
  have hadd := op_add (diffusion p) (p.mu - diffusion p) (p.rho + p.lambda)
    hf (Real.contDiff_exp.mul hv) x
  have ht := op_exp (diffusion p) (p.mu - diffusion p) (p.rho + p.lambda) hv x
  rw [show p.mu - diffusion p + 2 * diffusion p = p.mu + diffusion p by ring,
    show p.rho + p.lambda - (p.mu - diffusion p) - diffusion p =
      p.rho + p.lambda - p.mu by ring] at ht
  unfold residual drift discount gapResidual
  change linOp _ _ _ (f₁ + fun y => Real.exp y * v y) x - _ - _ = _
  rw [hadd, ht]
  linear_combination (p.lambda * (g₂ x - g₁ x)) * he

private theorem normalized_gap {p : Parameters} {g₁ g₂ f₁ f₂ v : ℝ → ℝ}
    (hf : Solution p g₁ g₂ f₁ f₂) (heq : ∀ x, f₂ x - f₁ x = Real.exp x * v x) :
    GapSolution p g₁ g₂ v := by
  obtain ⟨hf₁, hf₂, hh⟩ := hf
  have hv_eq : v = fun x => Real.exp (-x) * (f₂ x - f₁ x) := by
    funext x
    rw [heq, ← mul_assoc, exp_cancel, one_mul]
  have hv : ContDiff ℝ 2 v := by
    rw [hv_eq]
    exact (Real.contDiff_exp.comp contDiff_id.neg).mul (hf₂.sub hf₁)
  refine ⟨hv, fun x => ?_⟩
  have hF : f₂ = fun x => f₁ x + Real.exp x * v x := by
    funext y
    linarith [heq y]
  have hR := res_diff p g₁ g₂ f₁ v hf₁ hv x
  rw [← hF] at hR
  have he := Real.exp_pos x
  obtain ⟨h₁, h₂⟩ := hh x
  have hob₁ : f₁ x - f₂ x + Real.exp x * p.D1 =
      Real.exp x * (p.D1 - v x) := by linear_combination -(heq x)
  have hob₂ : f₂ x - f₁ x - Real.exp x * p.D2 =
      Real.exp x * (v x - p.D2) := by linear_combination heq x
  rw [hob₁] at h₁
  rw [hob₂] at h₂
  obtain ⟨h₁a, h₁b, h₁c⟩ := min_zero.mp h₁
  obtain ⟨h₂a, h₂b, h₂c⟩ := min_zero.mp h₂
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right h₂b he),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right h₁b he), ?_, ?_⟩
  · intro h
    have hzero := h₁c (mul_pos he (sub_pos.mpr h))
    exact nonneg_of_mul_nonneg_right (by linarith) he
  · intro h
    have hzero := h₂c (mul_pos he (sub_pos.mpr h))
    exact nonpos_of_mul_nonpos_right (by linarith) he

private theorem left_limit {f : ℝ → ℝ} (hf : Continuous f) {k : ℝ}
    (hh : ∀ x < 0, f x = k) : f 0 = k := by
  have hclosed : IsClosed {x | f x = k} := isClosed_eq hf continuous_const
  have hs : Iio (0 : ℝ) ⊆ {x | f x = k} := by
    intro x hx
    exact hh x hx
  have hsub := closure_mono hs
  rw [hclosed.closure_eq, closure_Iio] at hsub
  exact hsub (show (0 : ℝ) ∈ Iic 0 from self_mem_Iic)

private theorem impossible {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (hb : ∀ x, 1 ≤ v x ∧ v x ≤ 2)
    (hr : ∀ x, (v x < 2 → 0 ≤ linOp 1 3 1 v x - (4 - 3 * Real.exp (-x))) ∧
      (1 < v x → linOp 1 3 1 v x - (4 - 3 * Real.exp (-x)) ≤ 0)) : False := by
  let H := fun x : ℝ => 4 - 3 * Real.exp (-x)
  let R := fun x => linOp 1 3 1 v x - H x
  have hH : Continuous H :=
    continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  have hR : Continuous R := (continuous_op 1 3 1 hv).sub hH
  have hvc := hv.continuous
  have hvd := hv.differentiable (by norm_num)
  have hvdd := (diff2 hv).differentiable (by norm_num)
  have plateau (x : ℝ) (hx : 0 < R x) :
      v x = 1 ∧ deriv v x = 0 ∧ R x = 1 - H x := by
    have hn : ∀ᶠ y in 𝓝 x, 0 < R y :=
      hR.continuousAt (Ioi_mem_nhds hx)
    have he : v =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := hn.mono fun y hy =>
      le_antisymm (le_of_not_gt (fun h => (not_lt_of_ge ((hr y).2 h)) hy)) (hb y).1
    have hd : deriv v x = 0 := by simpa using he.deriv_eq
    have hdd : deriv (deriv v) x = 0 := by simpa using he.deriv.deriv_eq
    refine ⟨he.self_of_nhds, hd, ?_⟩
    simp [R, linOp, he.self_of_nhds, hd, hdd]
  have seed : ∃ x < 0, 0 < R x := by
    by_contra! hn
    have mvt (a b : ℝ) (hab : b - a = 1) :
        ∃ x ∈ Ioo a b, -1 ≤ deriv v x ∧ deriv v x ≤ 1 := by
      obtain ⟨z, hz, hd⟩ := exists_deriv_eq_slope v (show a < b by linarith)
        hvc.continuousOn hvd.differentiableOn
      rw [hab, div_one] at hd
      exact ⟨z, hz, by linarith [(hb a).2, (hb b).1],
        by linarith [(hb a).1, (hb b).2]⟩
    obtain ⟨x, hx, hxd, _⟩ := mvt (-9) (-8) (by norm_num)
    obtain ⟨y, hy, _, hyd⟩ := mvt (-6) (-5) (by norm_num)
    let W := fun x => deriv v x + 3 * v x
    have hW : Differentiable ℝ W := hvdd.add (hvd.const_mul 3)
    obtain ⟨z, hz, hd⟩ := exists_deriv_eq_slope W (show x < y by linarith [hx.2, hy.1])
      hW.continuous.continuousOn hW.differentiableOn
    have hdz := ((hvdd z).hasDerivAt.add ((hvd z).hasDerivAt.const_mul 3)).deriv
    have hz₀ : z < 0 := by linarith [hz.2, hy.2]
    have hbound := hn z hz₀
    have hexp := Real.add_one_le_exp (-z)
    change deriv W z = _ at hdz
    rw [hdz] at hd
    dsimp [R, H, linOp] at hbound
    have hlarge : 10 ≤ deriv (deriv v) z + 3 * deriv v z := by
      linarith [hz.2, hy.2, (hb z).1]
    have hwide : 2 < y - x := by linarith [hx.2, hy.1]
    have hmul := (eq_div_iff (by linarith : y - x ≠ 0)).mp hd
    dsimp [W] at hmul
    nlinarith [mul_nonneg (show 0 ≤ y - x by linarith)
      (show 0 ≤ deriv (deriv v) z + 3 * deriv v z - 10 by linarith),
      (hb x).1, (hb y).2]
  obtain ⟨x₀, hx₀, hseed⟩ := seed
  let F := fun x => R x - (1 - H x) / 2
  have hF : Continuous F := hR.sub ((continuous_const.sub hH).div_const 2)
  have hforce (x : ℝ) (hx : x < 0) : 0 < 1 - H x := by
    have h := Real.exp_lt_exp.mpr (show 0 < -x by linarith)
    rw [Real.exp_zero] at h
    dsimp [H]
    linarith
  have hsign (x : ℝ) (hx : x < 0) : F x ≠ 0 := by
    have h := hforce x hx
    by_cases hp : 0 < R x
    · have he := (plateau x hp).2.2
      dsimp [F]
      linarith
    · dsimp [F]
      linarith
  have hleft (x : ℝ) (hx : x < 0) : 0 < R x := by
    by_contra! h
    have hneg : F x < 0 := by dsimp [F]; linarith [hforce x hx]
    have hpos : 0 < F x₀ := by
      dsimp [F]
      linarith [hforce x₀ hx₀, (plateau x₀ hseed).2.2]
    rcases le_total x x₀ with hle | hle
    · obtain ⟨y, hy, he⟩ := intermediate_value_Icc hle hF.continuousOn
        ⟨hneg.le, hpos.le⟩
      exact hsign y (hy.2.trans_lt hx₀) he
    · obtain ⟨y, hy, he⟩ := intermediate_value_Icc hle hF.neg.continuousOn
        (show (0 : ℝ) ∈ Icc ((-F) x₀) ((-F) x) from
          ⟨neg_nonpos.mpr hpos.le, neg_nonneg.mpr hneg.le⟩)
      exact hsign y (hy.2.trans_lt hx) (by simpa using he)
  have hv0 : v 0 = 1 := left_limit hvc fun x hx => (plateau x (hleft x hx)).1
  have hd0 : deriv v 0 = 0 :=
    left_limit (diff2 hv).continuous fun x hx => (plateau x (hleft x hx)).2.1
  have hrgt (x : ℝ) (hx : 0 < x) : R x ≤ 0 := by
    by_contra! h
    have he := (plateau x h).2.2
    have ht := Real.exp_lt_exp.mpr (show -x < 0 by linarith)
    rw [Real.exp_zero] at ht
    dsimp [H] at he
    linarith
  let J := fun x => H x - v x
  have hJd (x : ℝ) : HasDerivAt J (3 * Real.exp (-x) - deriv v x) x := by
    have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using ((hasDerivAt_id x).neg.exp)
    have ht := (he.const_mul 3).const_sub 4
    change HasDerivAt H (-(3 * -Real.exp (-x))) x at ht
    have hu := ht.sub (hvd x).hasDerivAt
    change HasDerivAt J (-(3 * -Real.exp (-x)) - deriv v x) x at hu
    simpa only [mul_neg, neg_neg] using hu
  have hJc : Continuous J := hH.sub hvc
  have hJ'c : Continuous (deriv J) := by
    rw [show deriv J = _ from funext fun x => (hJd x).deriv]
    exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).sub (diff2 hv).continuous
  have hJ'0 : 0 < deriv J 0 := by rw [(hJd 0).deriv, hd0]; simp
  have hn₁ : ∀ᶠ x in 𝓝 0, 0 < deriv J x :=
    hJ'c.continuousAt (Ioi_mem_nhds hJ'0)
  have hn₂ : ∀ᶠ x in 𝓝 0, v x < 2 :=
    hvc.continuousAt (Iio_mem_nhds (by rw [hv0]; norm_num))
  have hn : {x : ℝ | 0 < deriv J x ∧ v x < 2} ∈ 𝓝 0 := hn₁.and hn₂
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  let b := δ / 2
  have hb' : 0 < b := by dsimp [b]; positivity
  have bmem (x : ℝ) (hx : x ∈ Icc 0 b) : 0 < deriv J x ∧ v x < 2 := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    have hm := hx.2
    dsimp [b] at hm
    linarith
  have hJm := strictMonoOn_of_deriv_pos (convex_Icc 0 b) hJc.continuousOn
    (fun x hx => (bmem x (interior_subset hx)).1)
  have hJ0 : J 0 = 0 := by norm_num [J, H, hv0]
  let K := fun x => er 3 x * deriv v x
  have hK (x : ℝ) : HasDerivAt K
      (er 3 x * (deriv (deriv v) x + 3 * deriv v x)) x := by
    have ht : HasDerivAt K (3 * er 3 x * deriv v x +
        er 3 x * deriv (deriv v) x) x := (er_diff 3 x).mul (hvdd x).hasDerivAt
    rw [show er 3 x * (deriv (deriv v) x + 3 * deriv v x) =
      3 * er 3 x * deriv v x + er 3 x * deriv (deriv v) x by ring]
    exact ht
  have hKm := strictAntiOn_of_deriv_neg (convex_Icc 0 b)
    ((er_smooth 3).continuous.mul (diff2 hv).continuous).continuousOn
    (f := K) (fun x hx => by
      rw [interior_Icc] at hx
      have hmem : x ∈ Icc (0 : ℝ) b := Ioo_subset_Icc_self hx
      have hz : R x = 0 := le_antisymm (hrgt x hx.1) ((hr x).1 (bmem x hmem).2)
      have hpos := hJm (left_mem_Icc.mpr hb'.le) hmem hx.1
      rw [hJ0] at hpos
      rw [(hK x).deriv]
      apply mul_neg_of_pos_of_neg (Real.exp_pos _)
      dsimp [R, linOp] at hz
      dsimp [J] at hpos
      linarith)
  have hvm := strictAntiOn_of_deriv_neg (convex_Icc 0 b) hvc.continuousOn
    (fun x hx => by
      rw [interior_Icc] at hx
      have h := hKm (left_mem_Icc.mpr hb'.le) (Ioo_subset_Icc_self hx) hx.1
      have hk : K 0 = 0 := by simp [K, hd0]
      rw [hk] at h
      exact neg_of_mul_neg_right h (Real.exp_pos _).le)
  have ht := hvm (left_mem_Icc.mpr hb'.le) (right_mem_Icc.mpr hb'.le) hb'
  linarith [(hb b).1]

private theorem example_result :
    Admissible exampleParameters ∧ Data (fun _ => 3 / 2) (fun x => 2 * Real.exp x) ∧
      ¬ ∃ f₁ f₂, Solution exampleParameters (fun _ => 3 / 2) (fun x => 2 * Real.exp x) f₁ f₂ := by
  have ha : Admissible exampleParameters := by
    norm_num [Admissible, exampleParameters, Real.sqrt_pos.2]
  have hg : Data (fun _ => 3 / 2) (fun x => 2 * Real.exp x) := by
    refine ⟨contDiff_const, contDiff_const.mul Real.contDiff_exp, 2, 2, by norm_num,
      by norm_num, fun x => ?_⟩
    exact ⟨by norm_num, mul_nonneg (by norm_num) (Real.exp_pos x).le, by rw [mul_comm]⟩
  refine ⟨ha, hg, ?_⟩
  rintro ⟨f₁, f₂, hf⟩
  let v := fun x => Real.exp (-x) * (f₂ x - f₁ x)
  have heq (x : ℝ) : f₂ x - f₁ x = Real.exp x * v x := by
    dsimp [v]
    rw [← mul_assoc, mul_comm (Real.exp x), exp_cancel, one_mul]
  obtain ⟨hv, hgap⟩ := normalized_gap hf heq
  have hdiff : diffusion exampleParameters = 1 := by
    simp [diffusion, exampleParameters, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hR (x : ℝ) : gapResidual exampleParameters (fun _ => 3 / 2)
      (fun y => 2 * Real.exp y) v x = linOp 1 3 1 v x - (4 - 3 * Real.exp (-x)) := by
    unfold gapResidual
    rw [hdiff]
    norm_num [exampleParameters]
    nlinarith only [exp_cancel x]
  refine impossible hv (fun x => ⟨(hgap x).1, (hgap x).2.1⟩) (fun x => ?_)
  have h := (hgap x).2.2
  rw [hR x] at h
  exact h

end OMA.S_mo_70379

open OMA.S_mo_70379

theorem OMA.solution : type_of% @OMA.S_mo_70379.main :=
  ⟨fun a b c ha hc => by
    obtain ⟨hlt, hs, hp⟩ := root_identities (b := b) ha hc
    let r := rootPlus a b c
    let s := rootMinus a b c
    change a * (r + s) = -b at hs
    change a * (r * s) = -c at hp
    refine ⟨hlt, ?_, ?_, fun q hq => ⟨kernel_formula a b c q hq, ode_formula ha hc hq⟩⟩
    · change a * r ^ 2 + b * r - c = 0
      linear_combination r * hs - hp
    · change a * s ^ 2 + b * s - c = 0
      linear_combination s * hs - hp,
    (fun p g₁ g₂ hp hg => ⟨solvability p g₁ g₂ hp hg, reconstruction p g₁ g₂ hp hg⟩),
    example_result⟩
