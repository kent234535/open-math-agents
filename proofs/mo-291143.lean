import OMAStatements.S_mo_291143

open Set OMA.S_mo_291143
open scoped ENNReal

namespace OMA.RollingWidth

noncomputable section

private def projL (u : ℂ) : ℂ →L[ℝ] ℝ :=
  u.re • Complex.reCLM + u.im • Complex.imCLM

private lemma projL_apply (u z : ℂ) : projL u z = projection u z := by
  rfl

private lemma proj_cont (u : ℂ) : Continuous (projection u) := by
  change Continuous (projL u : ℂ → ℝ)
  exact (projL u).continuous

private lemma proj_combo (u x y : ℂ) (a b : ℝ) :
    projection u (a • x + b • y) = a * projection u x + b * projection u y := by
  simp only [← projL_apply, map_add, map_smul, smul_eq_mul]

private lemma unit_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe u
  change (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 at h
  simpa only [pow_two] using h

private lemma contact_projection (h k : Circle → ℝ) (u : Circle) :
    projection u (contact h k u) = h u := by
  rw [show h u = h u * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) by rw [unit_sq, mul_one]]
  simp only [contact, projection, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma point_coordinates (p : Circle → ℂ) :
    contact (fun u => projection u (p u))
      (fun u => projection (Complex.I * (u : ℂ)) (p u)) = p := by
  funext u
  have hs := unit_sq u
  apply Complex.ext
  · simp only [contact, projection, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination (p u).re * hs
  · simp only [contact, projection, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination (p u).im * hs

private lemma proj_self (u : Circle) : projection u u = 1 := by
  simpa only [projection, pow_two] using unit_sq u

private lemma proj_le_norm (u : Circle) (z : ℂ) : projection u z ≤ ‖z‖ := by
  have h := Complex.abs_re_le_norm (star (u : ℂ) * z)
  rw [norm_mul, norm_star, Circle.norm_coe, one_mul] at h
  exact (le_abs_self _).trans (by simpa [projection, Complex.mul_re] using h)

private lemma normalize_dual (l : ℂ →L[ℝ] ℝ) (hl : l ≠ 0) :
    ∃ (u : Circle) (R : ℝ), 0 < R ∧ ∀ z, l z = R * projection u z := by
  let d : ℂ := (l 1 : ℂ) + (l Complex.I : ℂ) * Complex.I
  have hrep (z : ℂ) : l z = projection d z := by
    have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      apply Complex.ext <;> simp
    calc
      l z = l (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg l hz.symm
      _ = z.re * l 1 + z.im * l Complex.I := by
        simp only [map_add, map_smul, smul_eq_mul]
      _ = _ := by simp [d, projection, Complex.mul_re, Complex.mul_im]; ring
  have hd : d ≠ 0 := by
    intro h
    apply hl
    ext z
    rw [hrep, h]
    simp [projection]
  have hp : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let u : Circle := ⟨‖d‖⁻¹ • d, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne'])⟩
  refine ⟨u, ‖d‖, hp, fun z => ?_⟩
  rw [hrep]
  change projection d z = ‖d‖ * projection (‖d‖⁻¹ • d) z
  simp only [projection, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  field_simp

private lemma inside_ball {K : Set ℂ} {c : ℂ} (hc : c ∈ interior K) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ K :=
  Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)

private lemma step_in_ball (c : ℂ) (u : Circle) {r : ℝ} (hr : 0 < r) :
    c + (r / 2) • (u : ℂ) ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_eq_norm, show c + (r / 2) • (u : ℂ) - c = (r / 2) • (u : ℂ) by abel,
    norm_smul, Real.norm_of_nonneg (by positivity), Circle.norm_coe, mul_one]
  linarith

private lemma proj_step (c : ℂ) (u : Circle) (r : ℝ) :
    projection u (c + r • (u : ℂ)) = projection u c + r := by
  simpa only [one_smul, proj_self, one_mul, mul_one] using
    (proj_combo u c u 1 r)

private lemma interior_lt {K : Set ℂ} {u : Circle} {a : ℝ} {z : ℂ}
    (hs : ∀ x ∈ K, projection u x ≤ a) (hz : z ∈ interior K) : projection u z < a := by
  obtain ⟨r, hr, hb⟩ := inside_ball hz
  have h := hs _ (hb (step_in_ball z u hr))
  rw [proj_step] at h
  linarith

private lemma support_unique {K : Set ℂ} (hK : StrictConvex ℝ K)
    (u : Circle) (x y : ℂ) (hx : x ∈ K) (hy : y ∈ K)
    (hs : ∀ z ∈ K, projection u z ≤ projection u x)
    (heq : projection u y = projection u x) : y = x := by
  by_contra hne
  have hi := hK hy hx hne (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have h := interior_lt hs hi
  rw [proj_combo, heq] at h
  linarith

private lemma convex_proj_le (u : ℂ) (a : ℝ) :
    Convex ℝ {z : ℂ | projection u z ≤ a} :=
  (convex_Iic a).linear_preimage (projL u).toLinearMap

private lemma convex_gap (u q : ℂ) (ε C a : ℝ) :
    Convex ℝ {z : ℂ | ‖z - q‖ ≤ ε + C * (a - projection u z)} := by
  intro x hx y hy s t hs ht hst
  change ‖x - q‖ ≤ _ at hx
  change ‖y - q‖ ≤ _ at hy
  change ‖s • x + t • y - q‖ ≤ ε + C * (a - projection u (s • x + t • y))
  have hsplit : s • x + t • y - q = s • (x - q) + t • (y - q) := by
    have hq : s • q + t • q = q := by rw [← add_smul, hst, one_smul]
    simp only [smul_sub]
    rw [show s • x - s • q + (t • y - t • q) =
      s • x + t • y - (s • q + t • q) by abel, hq]
  rw [hsplit, proj_combo]
  calc
    ‖s • (x - q) + t • (y - q)‖ ≤ s * ‖x - q‖ + t * ‖y - q‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] using
        norm_add_le (s • (x - q)) (t • (y - q))
    _ ≤ s * (ε + C * (a - projection u x)) + t * (ε + C * (a - projection u y)) :=
      add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
    _ = _ := by linear_combination (ε + C * a) * hst

private lemma uniform_gap {K : Set ℂ} (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (p : Circle → ℂ) (hp : ∀ u, p u ∈ K ∧ ∀ z ∈ K, projection u z ≤ projection u (p u))
    (M : ℝ) (hM : 0 ≤ M) (hm : ∀ z ∈ K, ‖z‖ ≤ M) (u : Circle) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Circle,
      ‖p v - p u‖ ≤ ε + C * (projection u (p u) - projection u (p v)) := by
  let S := K ∩ {z : ℂ | ε ≤ ‖z - p u‖}
  by_cases hS : S.Nonempty
  · have hcompact : IsCompact S :=
      hK.inter_right (isClosed_le continuous_const (by fun_prop))
    obtain ⟨y, hy, hymax⟩ := hcompact.exists_isMaxOn hS (proj_cont u).continuousOn
    have hyK : y ∈ K := hy.1
    have hyne : y ≠ p u := by
      intro heq
      have hy' : ε ≤ ‖y - p u‖ := hy.2
      simp [heq, he.not_ge] at hy'
    have hg : 0 < projection u (p u) - projection u y := by
      have hle := (hp u).2 y hyK
      exact sub_pos.mpr (lt_of_le_of_ne hle (fun hy' =>
        hyne (support_unique hs u (p u) y (hp u).1 hyK (hp u).2 hy')))
    let C := (2 * M) / (projection u (p u) - projection u y)
    have hc : 0 ≤ C := div_nonneg (by positivity) hg.le
    refine ⟨C, hc, fun v => ?_⟩
    by_cases hv : ε ≤ ‖p v - p u‖
    · have hle := hymax (show p v ∈ S from ⟨(hp v).1, hv⟩)
      have hmul := mul_le_mul_of_nonneg_left
        (sub_le_sub_left hle (projection u (p u))) hc
      have heq : C * (projection u (p u) - projection u y) = 2 * M :=
        div_mul_cancel₀ _ hg.ne'
      rw [heq] at hmul
      have hb := (norm_sub_le (p v) (p u)).trans (add_le_add (hm _ (hp v).1) (hm _ (hp u).1))
      linarith
    · have hmul := mul_nonneg hc (sub_nonneg.mpr ((hp u).2 _ (hp v).1))
      linarith [lt_of_not_ge hv]
  · refine ⟨0, le_rfl, fun v => ?_⟩
    by_contra! hv
    simp only [zero_mul, add_zero] at hv
    exact hS ⟨p v, (hp v).1, hv.le⟩

private lemma to_scalar {f : ℝ → ℝ} (hf : Realized f) : ScalarCriterion f := by
  obtain ⟨K, p, hK, hs, ⟨c, hc⟩, hp, hprofile⟩ := hf
  let h : Circle → ℝ := fun u => projection u (p u)
  let k : Circle → ℝ := fun u => projection (Complex.I * (u : ℂ)) (p u)
  have heq : contact h k = p := point_coordinates p
  obtain ⟨M, hMb⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  have hm : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz => by simpa [Metric.mem_closedBall] using hMb hz
  have hM := (norm_nonneg (p 1)).trans (hm _ (hp 1).1)
  obtain ⟨r, hr, hb⟩ := inside_ball hc
  refine ⟨h, k, ?_⟩
  rw [heq]
  refine ⟨⟨M, hM, fun u => hm _ (hp u).1⟩, ⟨c, r / 2, by positivity, ?_⟩,
    fun u v => (hp u).2 _ (hp v).1, uniform_gap hK hs p hp M hM hm, hprofile.1, hprofile.2.1, hprofile.2.2⟩
  intro u
  have hi := (hp u).2 _ (hb (step_in_ball c u hr))
  simpa only [proj_step] using hi

private lemma from_scalar {f : ℝ → ℝ} (hf : ScalarCriterion f) : Realized f := by
  obtain ⟨h, k, ⟨M, _, hM⟩, ⟨c, r, hr, hb⟩, hsup, hgap, hlen, hsurj, hvals⟩ := hf
  let p := contact h k
  let K := closedConvexHull ℝ (range p)
  have hconv : Convex ℝ K := convex_closedConvexHull
  have hclosed : IsClosed K := isClosed_closedConvexHull
  have hcontact (u : Circle) : p u ∈ K := subset_closedConvexHull (mem_range_self u)
  have hbounded : K ⊆ Metric.closedBall 0 M :=
    closedConvexHull_min (by rintro _ ⟨u, rfl⟩; simpa [Metric.mem_closedBall] using hM u)
      (convex_closedBall 0 M) Metric.isClosed_closedBall
  have hcompact := (isCompact_closedBall (0 : ℂ) M).of_isClosed_subset hclosed hbounded
  have hKsup (u : Circle) : ∀ z ∈ K, projection u z ≤ h u :=
    fun z hz => (closedConvexHull_min (by rintro _ ⟨v, rfl⟩; exact hsup u v)
      (convex_proj_le u (h u)) (isClosed_le (proj_cont u) continuous_const)) hz
  have hint : (interior K).Nonempty := by
    refine ⟨c, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, ?_⟩)⟩
    intro z hz
    by_contra hn
    obtain ⟨l, a, hl, hz'⟩ := geometric_hahn_banach_closed_point hconv hclosed hn
    have hne : l ≠ 0 := by
      intro hh
      have hi := hl (p 1) (hcontact 1)
      simp [hh] at hi hz'
      linarith
    obtain ⟨u, R, hR, hrepr⟩ := normalize_dual l hne
    have hsep := (hl (p u) (hcontact u)).trans hz'
    rw [hrepr, hrepr, contact_projection] at hsep
    have hzdist : ‖z - c‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hzle := proj_le_norm u (z - c)
    have hdiff : projection u (z - c) = projection u z - projection u c := by
      simp only [← projL_apply, map_sub]
    rw [hdiff] at hzle
    have hbound : projection u z ≤ h u := by linarith [hb u]
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hbound hR.le)) hsep
  have hunique (u : Circle) (z : ℂ) (hz : z ∈ K) (heq : projection u z = h u) : z = p u := by
    by_contra hn
    have he : 0 < ‖z - p u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    obtain ⟨C, _, hC⟩ := hgap u (‖z - p u‖ / 2) (by positivity)
    have hcut : K ⊆ {x : ℂ | ‖x - p u‖ ≤ ‖z - p u‖ / 2 + C * (h u - projection u x)} :=
      closedConvexHull_min (by rintro _ ⟨v, rfl⟩; exact hC v)
        (convex_gap u (p u) _ C (h u))
        (isClosed_le (by fun_prop)
          (continuous_const.add (continuous_const.mul (continuous_const.sub (proj_cont u)))))
    have hi := hcut hz
    change ‖z - p u‖ ≤ ‖z - p u‖ / 2 + C * (h u - projection u z) at hi
    rw [heq, sub_self, mul_zero, add_zero] at hi
    linarith
  have hstrict : StrictConvex ℝ K := by
    intro x hx y hy hxy s t hs ht hst
    by_contra hi
    obtain ⟨l, hl, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hconv hi hint
    obtain ⟨u, R, hR, hrepr⟩ := normalize_dual l hl
    have hcom := hle (p u) (hcontact u)
    rw [hrepr, hrepr, contact_projection] at hcom
    have hcomp := (mul_le_mul_iff_right₀ hR).mp hcom
    rw [proj_combo] at hcomp
    have hx' := hKsup u x hx
    have hy' := hKsup u y hy
    have hsum : s * (h u - projection u x) + t * (h u - projection u y) ≤ 0 := by
      linarith only [hcomp, show (s + t) * h u = h u by rw [hst, one_mul]]
    have hxx : projection u x = h u := by
      by_contra hne
      have hpos := mul_pos hs (sub_pos.mpr (lt_of_le_of_ne hx' hne))
      have hnon := mul_nonneg ht.le (sub_nonneg.mpr hy')
      linarith
    have hyy : projection u y = h u := by
      by_contra hne
      have hpos := mul_pos ht (sub_pos.mpr (lt_of_le_of_ne hy' hne))
      have hnon := mul_nonneg hs.le (sub_nonneg.mpr hx')
      linarith
    exact hxy ((hunique u x hx hxx).trans (hunique u y hy hyy).symm)
  refine ⟨K, p, hcompact, hstrict, hint, fun u => ⟨hcontact u, ?_⟩, hlen, hsurj, ?_⟩
  · rw [contact_projection]
    exact hKsup u
  · intro t ht
    simp only [p, contact_projection]
    exact hvals t ht

private lemma opposite_normal (t : ℝ) :
    (Circle.exp (t + Real.pi) : ℂ) = -(Circle.exp t : ℂ) := by
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp Real.pi, Complex.exp_pi_mul_I, mul_neg_one]

private lemma opposite_contacts {K : Set ℂ} (hK : (interior K).Nonempty)
    (p : Circle → ℂ) (hp : ∀ u, p u ∈ K ∧ ∀ z ∈ K, projection u z ≤ projection u (p u))
    (t : ℝ) : p (Circle.exp t) ≠ p (Circle.exp (t + Real.pi)) := by
  intro he
  obtain ⟨c, hc⟩ := hK
  have ha := interior_lt (hp (Circle.exp t)).2 hc
  have hb := interior_lt (hp (Circle.exp (t + Real.pi))).2 hc
  rw [← he, opposite_normal] at hb
  simp only [projection, Complex.neg_re, Complex.neg_im] at ha hb
  linarith

private lemma arc_le_one (p : Circle → ℂ) (hlen : arc p (2 * Real.pi) = 1)
    {t : ℝ} (ht : t ≤ 2 * Real.pi) : arc p t ≤ 1 := by
  rw [← hlen]
  exact eVariationOn.mono _ (Icc_subset_Icc_right ht)

private lemma arc_in_unit_interval (p : Circle → ℂ) (hlen : arc p (2 * Real.pi) = 1)
    {t : ℝ} (ht : t ≤ 2 * Real.pi) : (arc p t).toReal ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (arc_le_one p hlen ht)⟩

private lemma arc_strict (p : Circle → ℂ) (hlen : arc p (2 * Real.pi) = 1)
    {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 2 * Real.pi)
    (hne : p (Circle.exp s) ≠ p (Circle.exp t)) :
    (arc p s).toReal < (arc p t).toReal := by
  let e := eVariationOn (fun a => p (Circle.exp a)) (Icc s t)
  have hsplit : arc p s + e = arc p t := by
    simpa [arc, e] using
      (eVariationOn.Icc_add_Icc (fun a => p (Circle.exp a)) h0 hst (mem_univ s))
  have he : 0 < e := by
    have hdist : edist (p (Circle.exp s)) (p (Circle.exp t)) ≤ e :=
      eVariationOn.edist_le (fun a => p (Circle.exp a)) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
    exact (pos_iff_ne_zero.mpr (fun hz => hne (edist_eq_zero.mp hz))).trans_le hdist
  have hsfinite := ne_top_of_le_ne_top ENNReal.one_ne_top (arc_le_one p hlen (hst.trans ht))
  have htfinite := ne_top_of_le_ne_top ENNReal.one_ne_top (arc_le_one p hlen ht)
  apply (ENNReal.toReal_lt_toReal hsfinite htfinite).mpr
  rw [← hsplit]
  exact ENNReal.lt_add_right hsfinite he.ne'

private lemma opposite_height {f : ℝ → ℝ} {p : Circle → ℂ} (h : Profile f p)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ Real.pi) :
    f (arc p t).toReal = f (arc p (t + Real.pi)).toReal := by
  have hpi := Real.pi_pos
  rw [h.2.2 t ⟨ht, by linarith⟩, h.2.2 (t + Real.pi) ⟨by linarith, by linarith⟩]
  rw [show t + Real.pi + Real.pi = t + 2 * Real.pi by ring, Circle.exp_add_two_pi, add_comm]

private lemma repeated {f : ℝ → ℝ} (hf : Realized f) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, x ≠ y ∧ f x = f y := by
  obtain ⟨K, p, _, _, hK, hp, h⟩ := hf
  intro x hx
  obtain ⟨t, ht, rfl⟩ := h.2.1 hx
  have hpi := Real.pi_pos
  by_cases hsmall : t ≤ Real.pi
  · have hupper : t + Real.pi ≤ 2 * Real.pi := by linarith
    have hlt := arc_strict p h.1 ht.1 (show t ≤ t + Real.pi by linarith) hupper
      (opposite_contacts hK p hp t)
    exact ⟨(arc p (t + Real.pi)).toReal, arc_in_unit_interval p h.1 hupper, hlt.ne,
      opposite_height h ht.1 hsmall⟩
  · have h0 : 0 ≤ t - Real.pi := by linarith
    have hsmall' : t - Real.pi ≤ Real.pi := by linarith [ht.2]
    have ht' : t - Real.pi + Real.pi = t := sub_add_cancel t Real.pi
    have hne := opposite_contacts hK p hp (t - Real.pi)
    rw [ht'] at hne
    have hlt := arc_strict p h.1 h0 (show t - Real.pi ≤ t by linarith) ht.2 hne
    refine ⟨(arc p (t - Real.pi)).toReal, arc_in_unit_interval p h.1 (by linarith [ht.2]),
      hlt.ne', ?_⟩
    simpa only [ht'] using (opposite_height h h0 hsmall').symm

end
end OMA.RollingWidth

theorem OMA.solution : type_of% @OMA.S_mo_291143.main := by
  intro f
  exact ⟨⟨OMA.RollingWidth.to_scalar, OMA.RollingWidth.from_scalar⟩, OMA.RollingWidth.repeated⟩
