import OMAStatements.S_mo_222768
import Mathlib

namespace OMA.P_mo_222768

open Filter Topology Complex
open scoped BigOperators

private lemma mem_slitPlane_one_sub {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : w.re ≤ ‖w‖ := Complex.re_le_norm w
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma slitPlane_ne_zero' {w : ℂ} (hw : w ∈ slitPlane) : w ≠ 0 := by
  intro h0
  rcases Complex.mem_slitPlane_iff.mp hw with h | h <;> simp [h0] at h

private lemma electricField_eq_conj_sum {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ)
    {w : ℂ} (hw : ∀ k : Fin m, w ≠ z k) :
    OMA.S_mo_222768.electricField z q w =
      starRingEnd ℂ (∑ k : Fin m, (q k : ℂ) / (w - z k)) := by
  unfold OMA.S_mo_222768.electricField
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_div₀, Complex.conj_ofReal]
  have hne : w - z k ≠ 0 := sub_ne_zero.mpr (hw k)
  have hconj : starRingEnd ℂ (w - z k) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hne
  have hnorm : ((‖w - z k‖ ^ 2 : ℝ) : ℂ) = (w - z k) * starRingEnd ℂ (w - z k) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  field_simp [hne, hconj]

private lemma field_deriv_from_product {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ)
    {w v : ℂ} {r : ℝ} (hr : 0 < r) (hw : ∀ k : Fin m, w ≠ z k)
    (hprod : (∑ k : Fin m, (q k : ℂ) / (w - z k)) * v = (r : ℂ)) :
    ∃ c : ℝ, 0 < c ∧ v = c • OMA.S_mo_222768.electricField z q w := by
  set E : ℂ := OMA.S_mo_222768.electricField z q w
  have hEconj : starRingEnd ℂ E = ∑ k : Fin m, (q k : ℂ) / (w - z k) := by
    rw [show E = starRingEnd ℂ (∑ k : Fin m, (q k : ℂ) / (w - z k)) from
      electricField_eq_conj_sum z q hw]
    exact starRingEnd_self_apply _
  have hEv : starRingEnd ℂ E * v = (r : ℂ) := by rwa [hEconj]
  have hEne : E ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hEv
    have : (r : ℂ) = 0 := hEv.symm
    exact hr.ne' (Complex.ofReal_eq_zero.mp this)
  have hnorm_pos : 0 < ‖E‖ ^ 2 := pow_pos (norm_pos_iff.mpr hEne) 2
  refine ⟨r / ‖E‖ ^ 2, div_pos hr hnorm_pos, ?_⟩
  rw [Complex.real_smul, Complex.ofReal_div]
  have hmul : ((‖E‖ ^ 2 : ℝ) : ℂ) * v = (r : ℂ) * E := by
    calc
      ((‖E‖ ^ 2 : ℝ) : ℂ) * v = (E * starRingEnd ℂ E) * v := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = E * (starRingEnd ℂ E * v) := by ring
      _ = E * (r : ℂ) := by rw [hEv]
      _ = (r : ℂ) * E := by ring
  have hnorm_ne : ((‖E‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  rw [div_mul_eq_mul_div, eq_div_iff hnorm_ne]
  simpa [mul_comm] using hmul

private lemma radius_pos {m : ℕ} (z : Fin m → ℂ) :
    0 < 1 + ∑ k : Fin m, ‖z k‖ := by
  have hsum : 0 ≤ ∑ k : Fin m, ‖z k‖ := Finset.sum_nonneg fun k _ => norm_nonneg (z k)
  linarith

private lemma norm_lt_radius {m : ℕ} (z : Fin m → ℂ) (k : Fin m) :
    ‖z k‖ < 1 + ∑ j : Fin m, ‖z j‖ := by
  have hle : ‖z k‖ ≤ ∑ j : Fin m, ‖z j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ k)
  linarith

private noncomputable def potential {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ) (u : ℂ) : ℂ :=
  - ∑ k : Fin m, (q k : ℂ) * Complex.log (1 - z k * u)

private lemma potential_zero {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ) :
    potential z q 0 = 0 := by
  simp [potential]

private lemma hasStrictDerivAt_potential {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ)
    {u : ℂ} (hu : ‖u‖ < (1 + ∑ k : Fin m, ‖z k‖)⁻¹) :
    HasStrictDerivAt (potential z q) (∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u)) u := by
  have hRpos : 0 < 1 + ∑ k : Fin m, ‖z k‖ := radius_pos z
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      HasStrictDerivAt (fun x : ℂ => (q k : ℂ) * Complex.log (1 - z k * x))
        (-((q k : ℂ) * z k / (1 - z k * u))) u := by
    intro k _
    have hzk : ‖z k * u‖ < 1 := by
      rw [norm_mul]
      have h1 : ‖z k‖ < 1 + ∑ j : Fin m, ‖z j‖ := norm_lt_radius z k
      calc
        ‖z k‖ * ‖u‖ ≤ (1 + ∑ j : Fin m, ‖z j‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right h1.le (norm_nonneg u)
        _ < (1 + ∑ j : Fin m, ‖z j‖) * (1 + ∑ j : Fin m, ‖z j‖)⁻¹ :=
          mul_lt_mul_of_pos_left hu hRpos
        _ = 1 := mul_inv_cancel₀ hRpos.ne'
    have hslit : 1 - z k * u ∈ slitPlane := mem_slitPlane_one_sub hzk
    have hlin : HasStrictDerivAt (fun x : ℂ => 1 - z k * x) (-z k) u := by
      have hmul : HasStrictDerivAt (fun x : ℂ => z k * x) (z k) u := by
        simpa using (hasStrictDerivAt_id u).const_mul (z k)
      have hsub := (hasStrictDerivAt_const u (1 : ℂ)).sub hmul
      change HasStrictDerivAt (fun x : ℂ => 1 - z k * x) (0 - z k) u at hsub
      rwa [zero_sub] at hsub
    have hlog : HasStrictDerivAt (fun x : ℂ => Complex.log (1 - z k * x))
        ((1 - z k * u)⁻¹ * (-z k)) u := by
      exact HasStrictDerivAt.comp (h₂ := Complex.log) (h := fun x : ℂ => 1 - z k * x) u
        (Complex.hasStrictDerivAt_log hslit) hlin
    have hmulq := hlog.const_mul (q k : ℂ)
    have hder : (q k : ℂ) * ((1 - z k * u)⁻¹ * (-z k)) = -((q k : ℂ) * z k / (1 - z k * u)) := by
      ring
    exact hder ▸ hmulq
  have hsum := HasStrictDerivAt.fun_sum hterm
  have hneg := hsum.neg
  have hder_sum : -(∑ k : Fin m, -((q k : ℂ) * z k / (1 - z k * u))) =
      ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u) := by
    simp [Finset.sum_neg_distrib]
  exact hder_sum ▸ hneg

private lemma analyticAt_potential {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ) :
    AnalyticAt ℂ (potential z q) 0 := by
  set R : ℝ := 1 + ∑ k : Fin m, ‖z k‖
  have hRpos : 0 < R := radius_pos z
  have hd : DifferentiableOn ℂ (potential z q) (Metric.ball (0 : ℂ) R⁻¹) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact (hasStrictDerivAt_potential z q hu).hasDerivAt.differentiableAt.differentiableWithinAt
  exact hd.analyticAt (Metric.ball_mem_nhds 0 (inv_pos.mpr hRpos))

private lemma potential_not_eventually_zero {m : ℕ} (hm : 0 < m)
    (z : Fin m → ℂ) (q : Fin m → ℝ)
    (hz : Function.Injective z) (hq : ∀ k : Fin m, q k ≠ 0)
    (hsum0 : ∑ k : Fin m, q k = 0) :
    ¬ ∀ᶠ u in 𝓝 (0 : ℂ), potential z q u = 0 := by
  intro hev
  set R : ℝ := 1 + ∑ k : Fin m, ‖z k‖
  have hRpos : 0 < R := radius_pos z
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ₀, hδ₀pos, hδ₀⟩
  set δ : ℝ := min δ₀ R⁻¹
  have hδpos : 0 < δ := lt_min hδ₀pos (inv_pos.mpr hRpos)
  have hderiv0 : ∀ u ∈ Metric.ball (0 : ℂ) δ,
      ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u) = 0 := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have huR : ‖u‖ < R⁻¹ := lt_of_lt_of_le hu (min_le_right _ _)
    have h1 := (hasStrictDerivAt_potential z q huR).hasDerivAt
    have hzero : ∀ᶠ x in 𝓝 u, potential z q x = 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hu (min_le_left _ _) : u ∈ Metric.ball (0 : ℂ) δ₀)] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact hδ₀ (by simpa [dist_zero_right] using hx)
    have h2 : HasDerivAt (potential z q) 0 u :=
      (hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hzero
    exact h1.unique h2
  let P : Polynomial ℂ :=
    ∑ k : Fin m, Polynomial.C ((q k : ℂ) * z k) *
      ∏ j ∈ Finset.univ.erase k, (1 - Polynomial.C (z j) * Polynomial.X)
  have hPeval_zero : ∀ u ∈ Metric.ball (0 : ℂ) δ, P.eval u = 0 := by
    intro u hu
    have huR : ‖u‖ < R⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right] at hu
      exact lt_of_lt_of_le hu (min_le_right _ _)
    have hne_all : ∀ j : Fin m, 1 - z j * u ≠ 0 := by
      intro j
      have hzj : ‖z j * u‖ < 1 := by
        rw [norm_mul]
        calc
          ‖z j‖ * ‖u‖ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right (norm_lt_radius z j).le (norm_nonneg u)
          _ < R * R⁻¹ := mul_lt_mul_of_pos_left huR hRpos
          _ = 1 := mul_inv_cancel₀ hRpos.ne'
      exact slitPlane_ne_zero' (mem_slitPlane_one_sub hzj)
    have hprod_eq : P.eval u =
        (∏ j : Fin m, (1 - z j * u)) * (∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u)) := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j => 1 - z j * u) (Finset.mem_univ k)]
      have hnek : 1 - z k * u ≠ 0 := hne_all k
      field_simp [hnek]
      congr 1
      exact Finset.prod_congr rfl fun x _ => by ring
    rw [hprod_eq, hderiv0 u hu, mul_zero]
  have hPzero : P = 0 := by
    by_contra hPne
    let f : ℕ → ℂ := fun n => ((δ / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hab' : δ / ((a : ℝ) + 2) = δ / ((b : ℝ) + 2) := Complex.ofReal_injective hab
      have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
      have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
      have heq : (a : ℝ) + 2 = (b : ℝ) + 2 := by
        have hmul := (div_eq_div_iff ha.ne' hb.ne').mp hab'
        nlinarith
      exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
    have hf_mem : ∀ n : ℕ, f n ∈ P.roots.toFinset := by
      intro n
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      apply hPeval_zero
      rw [Metric.mem_ball, dist_zero_right]
      simp only [f, Complex.norm_real, Real.norm_eq_abs]
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [abs_of_pos (div_pos hδpos hn)]
      rw [div_lt_iff₀ hn]
      nlinarith
    have hcard : P.roots.card + 1 ≤ P.roots.toFinset.card := by
      have hsub : (Finset.range (P.roots.card + 1)).image f ⊆ P.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
        exact hf_mem n
      calc
        P.roots.card + 1 = (Finset.range (P.roots.card + 1)).card := (Finset.card_range _).symm
        _ = ((Finset.range (P.roots.card + 1)).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    have hle : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    omega
  have hk₀_exists : ∃ k₀ : Fin m, z k₀ ≠ 0 := by
    let k0 : Fin m := ⟨0, hm⟩
    by_cases h0 : z k0 = 0
    · by_contra hall
      push Not at hall
      have hsub : ∀ k : Fin m, k = k0 := fun k => hz ((hall k).trans h0.symm)
      have hsum_single : ∑ k : Fin m, q k = q k0 := by
        rw [Finset.sum_eq_single k0]
        · intro k _ hk; exact absurd (hsub k) hk
        · intro h; exact absurd (Finset.mem_univ k0) h
      rw [hsum_single] at hsum0
      exact hq k0 hsum0
    · exact ⟨k0, h0⟩
  rcases hk₀_exists with ⟨k₀, hzk₀⟩
  have heval0 : P.eval (z k₀)⁻¹ = 0 := by rw [hPzero, Polynomial.eval_zero]
  have hsingle : P.eval (z k₀)⁻¹ =
      (q k₀ : ℂ) * z k₀ * ∏ j ∈ Finset.univ.erase k₀, (1 - z j * (z k₀)⁻¹) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    rw [Finset.sum_eq_single k₀]
    · intro k _ hkk₀
      have hmem : k₀ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkk₀.symm, Finset.mem_univ k₀⟩
      have hzero_term : 1 - z k₀ * (z k₀)⁻¹ = 0 := by rw [mul_inv_cancel₀ hzk₀, sub_self]
      rw [Finset.prod_eq_zero hmem hzero_term, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [hsingle] at heval0
  have hprod_ne : ∏ j ∈ Finset.univ.erase k₀, (1 - z j * (z k₀)⁻¹) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hjk₀ : j ≠ k₀ := (Finset.mem_erase.mp hj).1
    intro hzero
    have h1 : z j * (z k₀)⁻¹ = 1 := (sub_eq_zero.mp hzero).symm
    have h2 : z j = z k₀ := by
      calc
        z j = z j * (z k₀)⁻¹ * z k₀ := by rw [mul_assoc, inv_mul_cancel₀ hzk₀, mul_one]
        _ = 1 * z k₀ := by rw [h1]
        _ = z k₀ := one_mul _
    exact hjk₀ (hz h2)
  have hqne : (q k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq k₀)
  exact mul_ne_zero (mul_ne_zero hqne hzk₀) hprod_ne heval0

private lemma unbounded_of_tendsto_zero {u : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hu0 : Tendsto u (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)))
    (hune : ∀ s ∈ Set.Ioo (0 : ℝ) ε, u s ≠ 0) :
    ∀ R : ℝ, ∃ s ∈ Set.Ioo (0 : ℝ) ε, R < ‖(u s)⁻¹‖ := by
  intro R
  set M : ℝ := max R 0 + 1
  have hMpos : 0 < M := by positivity
  have hmem : Metric.ball (0 : ℂ) M⁻¹ ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (inv_pos.mpr hMpos)
  rcases Metric.eventually_nhds_iff.mp (hu0 hmem) with ⟨δ, hδpos, hδ⟩
  set s : ℝ := min ε δ / 2
  have hs_pos : 0 < s := by positivity
  have hs_lt_ε : s < ε := by
    have hle : min ε δ ≤ ε := min_le_left _ _
    change min ε δ / 2 < ε
    linarith
  have hs_lt_δ : s < δ := by
    have hle : min ε δ ≤ δ := min_le_right _ _
    change min ε δ / 2 < δ
    linarith
  refine ⟨s, ⟨hs_pos, hs_lt_ε⟩, ?_⟩
  have hus : ‖u s‖ < M⁻¹ := by
    have hdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact hs_lt_δ
    simpa [Metric.mem_ball, dist_zero_right] using hδ hdist
  have hnorm_pos : 0 < ‖u s‖ := norm_pos_iff.mpr (hune s ⟨hs_pos, hs_lt_ε⟩)
  rw [norm_inv]
  have hMlt : M < ‖u s‖⁻¹ := by
    have h1 : M * ‖u s‖ < 1 := by
      calc
        M * ‖u s‖ < M * M⁻¹ := mul_lt_mul_of_pos_left hus hMpos
        _ = 1 := mul_inv_cancel₀ hMpos.ne'
    by_contra hle
    push Not at hle
    have hge : 1 ≤ M * ‖u s‖ := by
      calc
        1 = ‖u s‖⁻¹ * ‖u s‖ := (inv_mul_cancel₀ hnorm_pos.ne').symm
        _ ≤ M * ‖u s‖ := mul_le_mul_of_nonneg_right hle hnorm_pos.le
    linarith
  have hRM : R < M := lt_of_le_of_lt (le_max_left R 0) (by linarith)
  exact lt_trans hRM hMlt

private lemma case_nonzero_charge {m : ℕ} (z : Fin m → ℂ) (q : Fin m → ℝ)
    (hM₀ : ∑ k : Fin m, q k ≠ 0) :
    OMA.S_mo_222768.HasUnboundedFieldLine z q := by
  set R : ℝ := 1 + ∑ k : Fin m, ‖z k‖
  have hRpos : 0 < R := radius_pos z
  set M₀ : ℝ := ∑ k : Fin m, q k
  have hM₀C : (M₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM₀
  let W : ℂ → ℂ := potential z q
  let h : ℂ → ℂ := fun u => u * Complex.exp ((M₀ : ℂ)⁻¹ * W u)
  let h' : ℂ → ℂ := fun u =>
    Complex.exp ((M₀ : ℂ)⁻¹ * W u) *
      (1 + u * (M₀ : ℂ)⁻¹ * ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u))
  have hh_deriv : ∀ u ∈ Metric.ball (0 : ℂ) R⁻¹, HasStrictDerivAt h (h' u) u := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hW := hasStrictDerivAt_potential z q hu
    have harg : HasStrictDerivAt (fun x => (M₀ : ℂ)⁻¹ * W x)
        ((M₀ : ℂ)⁻¹ * ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u)) u :=
      hW.const_mul (M₀ : ℂ)⁻¹
    have hexp : HasStrictDerivAt (fun x => Complex.exp ((M₀ : ℂ)⁻¹ * W x))
        (Complex.exp ((M₀ : ℂ)⁻¹ * W u) *
          ((M₀ : ℂ)⁻¹ * ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u))) u :=
      (Complex.hasStrictDerivAt_exp _).comp u harg
    have hmul := (hasStrictDerivAt_id u).mul hexp
    have hder : 1 * Complex.exp ((M₀ : ℂ)⁻¹ * W u) +
        u * (Complex.exp ((M₀ : ℂ)⁻¹ * W u) *
          ((M₀ : ℂ)⁻¹ * ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u))) = h' u := by
      dsimp only [h']
      ring
    exact hder ▸ hmul
  have hh0_deriv : HasStrictDerivAt h 1 0 := by
    have h0 := hh_deriv 0 (Metric.mem_ball_self (inv_pos.mpr hRpos))
    convert h0 using 1
    simp [h', W, potential_zero]
  have hh0_val : h 0 = 0 := by simp [h]
  let e : OpenPartialHomeomorph ℂ ℂ :=
    (hh0_deriv.hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph h
  have he_coe : (e : ℂ → ℂ) = h :=
    (hh0_deriv.hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph_coe
  have h0_src : (0 : ℂ) ∈ e.source :=
    (hh0_deriv.hasStrictFDerivAt_equiv one_ne_zero).mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : ℂ) ∈ e.target := by
    have hmem := e.map_source h0_src
    rwa [he_coe, hh0_val] at hmem
  have he_symm0 : e.symm 0 = 0 := by
    have hleft := e.left_inv h0_src
    rwa [he_coe, hh0_val] at hleft
  have hh'_cont : ContinuousAt h' 0 := by
    have hWcont : ContinuousAt W 0 :=
      (hasStrictDerivAt_potential z q (by rw [norm_zero]; exact inv_pos.mpr hRpos)).hasDerivAt.continuousAt
    have hsum_cont : ContinuousAt (fun u : ℂ => ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u)) 0 := by
      have hterm : ∀ k : Fin m, ContinuousAt (fun u : ℂ => (q k : ℂ) * z k / (1 - z k * u)) 0 := fun k =>
        ContinuousAt.div continuousAt_const
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by simp)
      have hgen : ∀ s : Finset (Fin m),
          ContinuousAt (fun u : ℂ => ∑ k ∈ s, (q k : ℂ) * z k / (1 - z k * u)) 0 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)
        | cons a t ha ih =>
          have hadd : ContinuousAt (fun u : ℂ => (q a : ℂ) * z a / (1 - z a * u) +
              ∑ k ∈ t, (q k : ℂ) * z k / (1 - z k * u)) 0 := (hterm a).add ih
          exact hadd.congr (Filter.Eventually.of_forall fun u => by dsimp only; exact (Finset.sum_cons (f := fun k => (q k : ℂ) * z k / (1 - z k * u)) ha).symm)
      exact hgen Finset.univ
    have h1 : ContinuousAt (fun u => Complex.exp ((M₀ : ℂ)⁻¹ * W u)) 0 :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hWcont)
    have h2 : ContinuousAt (fun u => 1 + u * (M₀ : ℂ)⁻¹ *
        ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u)) 0 :=
      continuousAt_const.add ((continuousAt_id.mul continuousAt_const).mul hsum_cont)
    exact h1.mul h2
  have hh'0 : h' 0 ≠ 0 := by simp [h', W, potential_zero]
  have hgood_u : {u : ℂ | u ∈ Metric.ball (0 : ℂ) R⁻¹ ∧ h' u ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    Filter.inter_mem (Metric.ball_mem_nhds 0 (inv_pos.mpr hRpos))
      (hh'_cont.eventually_ne hh'0)
  have hgood_y : {y : ℂ | y ∈ e.target ∧ e.symm y ∈ Metric.ball (0 : ℂ) R⁻¹ ∧
      h' (e.symm y) ≠ 0} ∈ 𝓝 (0 : ℂ) := by
    have hsymm_cont : ContinuousAt e.symm 0 := e.symm.continuousAt h0_tgt
    have hpre : ∀ᶠ y in 𝓝 (0 : ℂ), e.symm y ∈ Metric.ball (0 : ℂ) R⁻¹ ∧ h' (e.symm y) ≠ 0 := by
      have ht : Tendsto e.symm (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa [he_symm0] using hsymm_cont.tendsto
      exact ht hgood_u
    exact Filter.inter_mem (e.open_target.mem_nhds h0_tgt) hpre
  rcases Metric.eventually_nhds_iff.mp hgood_y with ⟨ε, hεpos, hε⟩
  let u₀ : ℝ → ℂ := fun t => e.symm (t : ℂ)
  let γ₀ : ℝ → ℂ := fun t => (u₀ t)⁻¹
  have hu₀_good : ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      (t : ℂ) ∈ e.target ∧ u₀ t ∈ Metric.ball (0 : ℂ) R⁻¹ ∧ h' (u₀ t) ≠ 0 := by
    intro t ht
    apply hε
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2
  have hu₀_ne : ∀ t ∈ Set.Ioo (0 : ℝ) ε, u₀ t ≠ 0 := by
    intro t ht hzero
    have hright := e.right_inv (hu₀_good t ht).1
    rw [he_coe] at hright
    change h (u₀ t) = (t : ℂ) at hright
    rw [hzero, hh0_val] at hright
    exact ht.1.ne' (Complex.ofReal_eq_zero.mp hright.symm)
  have hγ₀_props : ∀ t ∈ Set.Ioo (0 : ℝ) ε,
      (∀ k : Fin m, γ₀ t ≠ z k) ∧
      ∃ v : ℂ, HasDerivAt γ₀ v t ∧
        (∑ k : Fin m, (q k : ℂ) / (γ₀ t - z k)) * v = -((M₀ / t : ℝ) : ℂ) := by
    intro t ht
    obtain ⟨htgt, hball, hh'ne⟩ := hu₀_good t ht
    have hut_ne : u₀ t ≠ 0 := hu₀_ne t ht
    have hγ_ne : ∀ k : Fin m, γ₀ t ≠ z k := by
      intro k heq
      rw [Metric.mem_ball, dist_zero_right] at hball
      have h1 : ‖z k‖ < R := norm_lt_radius z k
      have h2 : R < ‖γ₀ t‖ := by
        simp only [γ₀, norm_inv]
        have hpos : 0 < ‖u₀ t‖ := norm_pos_iff.mpr hut_ne
        have hmul : R * ‖u₀ t‖ < 1 := by
          calc
            R * ‖u₀ t‖ < R * R⁻¹ := mul_lt_mul_of_pos_left hball hRpos
            _ = 1 := mul_inv_cancel₀ hRpos.ne'
        by_contra hle
        push Not at hle
        have hge : 1 ≤ R * ‖u₀ t‖ := by
          calc
            1 = ‖u₀ t‖⁻¹ * ‖u₀ t‖ := (inv_mul_cancel₀ hpos.ne').symm
            _ ≤ R * ‖u₀ t‖ := mul_le_mul_of_nonneg_right hle hpos.le
        linarith
      rw [heq] at h2
      linarith
    refine ⟨hγ_ne, -(h' (u₀ t))⁻¹ / (u₀ t) ^ 2, ?_, ?_⟩
    · have he_symm_deriv : HasStrictDerivAt e.symm (h' (u₀ t))⁻¹ (t : ℂ) := by
        refine e.hasStrictDerivAt_symm htgt hh'ne ?_
        rw [he_coe]
        exact hh_deriv (u₀ t) hball
      have hu_deriv : HasDerivAt u₀ (h' (u₀ t))⁻¹ t :=
        he_symm_deriv.hasDerivAt.comp_ofReal
      exact hu_deriv.inv hut_ne
    · have hh_ut : h (u₀ t) = (t : ℂ) := by
        have hright := e.right_inv htgt
        rwa [he_coe] at hright
      have hexp_eq : Complex.exp ((M₀ : ℂ)⁻¹ * W (u₀ t)) = (t : ℂ) / u₀ t := by
        rw [eq_div_iff hut_ne]
        simpa [h, mul_comm] using hh_ut
      have hsum_ident :
          (M₀ : ℂ) + u₀ t * ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u₀ t) =
            (u₀ t)⁻¹ * ∑ k : Fin m, (q k : ℂ) / (γ₀ t - z k) := by
        have hM₀_sum : (M₀ : ℂ) = ∑ k : Fin m, (q k : ℂ) := by simp [M₀]
        rw [hM₀_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne2 : 1 - z k * u₀ t ≠ 0 := by
          rw [Metric.mem_ball, dist_zero_right] at hball
          have hzk : ‖z k * u₀ t‖ < 1 := by
            rw [norm_mul]
            calc
              ‖z k‖ * ‖u₀ t‖ ≤ R * ‖u₀ t‖ :=
                mul_le_mul_of_nonneg_right (norm_lt_radius z k).le (norm_nonneg _)
              _ < R * R⁻¹ := mul_lt_mul_of_pos_left hball hRpos
              _ = 1 := mul_inv_cancel₀ hRpos.ne'
          exact slitPlane_ne_zero' (mem_slitPlane_one_sub hzk)
        have hne2' : 1 - u₀ t * z k ≠ 0 := by simpa [mul_comm] using hne2
        have hrel : γ₀ t - z k = (1 - z k * u₀ t) / u₀ t := by
          simp only [γ₀]
          field_simp [hut_ne]
        rw [hrel]
        field_simp [hut_ne, hne2, hne2']
        ring
      have hh'_eq : h' (u₀ t) =
          (t : ℂ) / ((M₀ : ℂ) * (u₀ t) ^ 2) *
            ∑ k : Fin m, (q k : ℂ) / (γ₀ t - z k) := by
        simp only [h']
        rw [hexp_eq]
        have h1 : 1 + u₀ t * (M₀ : ℂ)⁻¹ * ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u₀ t) =
            (M₀ : ℂ)⁻¹ * ((M₀ : ℂ) + u₀ t * ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u₀ t)) := by
          field_simp [hM₀C]
        rw [h1, hsum_ident]
        field_simp [hut_ne, hM₀C]
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      have hsum_ne : ∑ k : Fin m, (q k : ℂ) / (γ₀ t - z k) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hh'_eq
        exact hh'ne hh'_eq
      rw [hh'_eq]
      push_cast
      field_simp [hut_ne, hM₀C, ht_ne, hsum_ne]
  have hu₀_tendsto : Tendsto u₀ (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
    have h2 : Tendsto e.symm (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa [he_symm0] using (e.symm.continuousAt h0_tgt).tendsto
    exact h2.comp h1
  have hγ₀_unbdd : ∀ R' : ℝ, ∃ t ∈ Set.Ioo (0 : ℝ) ε, R' < ‖γ₀ t‖ :=
    unbounded_of_tendsto_zero hεpos hu₀_tendsto hu₀_ne
  by_cases hM₀_pos : 0 < M₀
  · refine ⟨ε, fun s => γ₀ (ε - s), hεpos, ?_, ?_⟩
    · intro s hs
      have hmem : ε - s ∈ Set.Ioo (0 : ℝ) ε := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      obtain ⟨hγ_ne, v, hv_deriv, hv_prod⟩ := hγ₀_props (ε - s) hmem
      refine ⟨hγ_ne, ?_⟩
      have hsub_deriv : HasDerivAt (fun x : ℝ => ε - x) (-1 : ℝ) s := by
        have h1 := (hasDerivAt_const s ε).sub (hasDerivAt_id s)
        change HasDerivAt (fun x : ℝ => ε - x) (0 - 1) s at h1
        rwa [zero_sub] at h1
      have hcomp_deriv : HasDerivAt (fun x : ℝ => γ₀ (ε - x)) (-v) s := by
        have hcomp := hv_deriv.scomp s hsub_deriv
        change HasDerivAt (fun x : ℝ => γ₀ (ε - x)) ((-1 : ℝ) • v) s at hcomp
        rwa [neg_one_smul] at hcomp
      have hprod' : (∑ k : Fin m, (q k : ℂ) / (γ₀ (ε - s) - z k)) * (-v) =
          ((M₀ / (ε - s) : ℝ) : ℂ) := by
        rw [mul_neg, hv_prod, neg_neg]
      obtain ⟨c, hcpos, hceq⟩ :=
        field_deriv_from_product z q (div_pos hM₀_pos hmem.1) hγ_ne hprod'
      exact ⟨c, hcpos, hceq ▸ hcomp_deriv⟩
    · intro R'
      obtain ⟨t, ht, hR'⟩ := hγ₀_unbdd R'
      refine ⟨ε - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simpa [sub_sub_cancel] using hR'
  · have hM₀_neg : M₀ < 0 := lt_of_le_of_ne (not_lt.mp hM₀_pos) hM₀
    refine ⟨ε, γ₀, hεpos, ?_, hγ₀_unbdd⟩
    intro s hs
    obtain ⟨hγ_ne, v, hv_deriv, hv_prod⟩ := hγ₀_props s hs
    refine ⟨hγ_ne, ?_⟩
    have hprod' : (∑ k : Fin m, (q k : ℂ) / (γ₀ s - z k)) * v =
        (((-M₀) / s : ℝ) : ℂ) := by
      rw [hv_prod]
      push_cast
      ring
    obtain ⟨c, hcpos, hceq⟩ :=
      field_deriv_from_product z q (div_pos (neg_pos.mpr hM₀_neg) hs.1) hγ_ne hprod'
    exact ⟨c, hcpos, hceq ▸ hv_deriv⟩

private lemma case_zero_charge {m : ℕ} (hm : 0 < m)
    (z : Fin m → ℂ) (q : Fin m → ℝ)
    (hz : Function.Injective z) (hq : ∀ k : Fin m, q k ≠ 0)
    (hsum0 : ∑ k : Fin m, q k = 0) :
    OMA.S_mo_222768.HasUnboundedFieldLine z q := by
  set R : ℝ := 1 + ∑ k : Fin m, ‖z k‖
  have hRpos : 0 < R := radius_pos z
  let W : ℂ → ℂ := potential z q
  have hWan : AnalyticAt ℂ W 0 := analyticAt_potential z q
  have hWne : ¬ ∀ᶠ u in 𝓝 (0 : ℂ), W u = 0 :=
    potential_not_eventually_zero hm z q hz hq hsum0
  obtain ⟨d, g, hg_an, hg0_ne, hWeq⟩ :=
    hWan.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hWne
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h0 : W 0 = (0 - 0 : ℂ) ^ d • g 0 := hWeq.self_of_nhds
    simp [W, potential_zero, hd0] at h0
    exact hg0_ne h0.symm
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  have hdC_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
  set α : ℂ := Complex.exp (Complex.log (-(g 0)⁻¹) / (d : ℂ))
  have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
  have hα_pow : α ^ d = -(g 0)⁻¹ := by
    simp only [α]
    rw [← Complex.exp_nat_mul]
    have hcancel : (d : ℂ) * (Complex.log (-(g 0)⁻¹) / (d : ℂ)) = Complex.log (-(g 0)⁻¹) :=
      mul_div_cancel₀ _ hdC_ne
    rw [hcancel]
    exact Complex.exp_log (neg_ne_zero.mpr (inv_ne_zero hg0_ne))
  let h : ℂ → ℂ := fun u =>
    (u / α) * Complex.exp ((d : ℂ)⁻¹ * Complex.log (g u / g 0))
  let h' : ℂ → ℂ := fun u =>
    Complex.exp ((d : ℂ)⁻¹ * Complex.log (g u / g 0)) *
      (α⁻¹ + (u / α) * ((d : ℂ)⁻¹ * ((g u / g 0)⁻¹ * (deriv g u / g 0))))
  have hball_g : ∀ᶠ u in 𝓝 (0 : ℂ),
      AnalyticAt ℂ g u ∧ g u / g 0 ∈ slitPlane ∧ W u = u ^ d * g u := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), AnalyticAt ℂ g u := hg_an.eventually_analyticAt
    have h2 : ∀ᶠ u in 𝓝 (0 : ℂ), g u / g 0 ∈ slitPlane := by
      have hcont : ContinuousAt (fun u => g u / g 0) 0 :=
        hg_an.continuousAt.div_const (g 0)
      have hre : ContinuousAt (fun u => (g u / g 0).re) 0 :=
        Complex.continuous_re.continuousAt.comp hcont
      have hre0 : (0 : ℝ) < (g 0 / g 0).re := by simp [div_self hg0_ne]
      filter_upwards [hre.eventually (lt_mem_nhds hre0)] with u hu
      exact Complex.mem_slitPlane_iff.mpr (Or.inl hu)
    filter_upwards [h1, h2, hWeq] with u hu1 hu2 hu3
    refine ⟨hu1, hu2, ?_⟩
    simpa [sub_zero, smul_eq_mul] using hu3
  have hh_deriv : ∀ᶠ u in 𝓝 (0 : ℂ), HasStrictDerivAt h (h' u) u := by
    filter_upwards [hball_g] with u hu
    obtain ⟨hgan, hslit, _⟩ := hu
    have hg_sd : HasStrictDerivAt g (deriv g u) u :=
      (hgan.contDiffAt (n := 1)).hasStrictDerivAt one_ne_zero
    have hdiv_sd : HasStrictDerivAt (fun x => g x / g 0) (deriv g u / g 0) u :=
      hg_sd.div_const (g 0)
    have hlog_sd : HasStrictDerivAt (fun x => Complex.log (g x / g 0))
        ((g u / g 0)⁻¹ * (deriv g u / g 0)) u := by
      exact HasStrictDerivAt.comp (h₂ := Complex.log) (h := fun x => g x / g 0) u
        (Complex.hasStrictDerivAt_log hslit) hdiv_sd
    have hexp_sd : HasStrictDerivAt (fun x => Complex.exp ((d : ℂ)⁻¹ * Complex.log (g x / g 0)))
        (Complex.exp ((d : ℂ)⁻¹ * Complex.log (g u / g 0)) *
          ((d : ℂ)⁻¹ * ((g u / g 0)⁻¹ * (deriv g u / g 0)))) u :=
      (Complex.hasStrictDerivAt_exp _).comp u (hlog_sd.const_mul (d : ℂ)⁻¹)
    have hlin_sd : HasStrictDerivAt (fun x => x / α) α⁻¹ u := by
      simpa [div_eq_mul_inv] using (hasStrictDerivAt_id u).div_const α
    have hmul := hlin_sd.mul hexp_sd
    have hder : α⁻¹ * Complex.exp ((d : ℂ)⁻¹ * Complex.log (g u / g 0)) +
        (u / α) * (Complex.exp ((d : ℂ)⁻¹ * Complex.log (g u / g 0)) *
          ((d : ℂ)⁻¹ * ((g u / g 0)⁻¹ * (deriv g u / g 0)))) = h' u := by
      dsimp only [h']
      ring
    exact hder ▸ hmul
  have hh0_deriv : HasStrictDerivAt h α⁻¹ 0 := by
    have h0 := hh_deriv.self_of_nhds
    convert h0 using 1
    simp [h', div_self hg0_ne]
  have hh0_val : h 0 = 0 := by simp [h]
  have hαinv_ne : α⁻¹ ≠ 0 := inv_ne_zero hα_ne
  let e : OpenPartialHomeomorph ℂ ℂ :=
    (hh0_deriv.hasStrictFDerivAt_equiv hαinv_ne).toOpenPartialHomeomorph h
  have he_coe : (e : ℂ → ℂ) = h :=
    (hh0_deriv.hasStrictFDerivAt_equiv hαinv_ne).toOpenPartialHomeomorph_coe
  have h0_src : (0 : ℂ) ∈ e.source :=
    (hh0_deriv.hasStrictFDerivAt_equiv hαinv_ne).mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : ℂ) ∈ e.target := by
    have hmem := e.map_source h0_src
    rwa [he_coe, hh0_val] at hmem
  have he_symm0 : e.symm 0 = 0 := by
    have hleft := e.left_inv h0_src
    rwa [he_coe, hh0_val] at hleft
  have hh'_ne_ev : ∀ᶠ u in 𝓝 (0 : ℂ), h' u ≠ 0 := by
    have hdg_cont : ContinuousAt (deriv g) 0 :=
      (hg_an.deriv).continuousAt
    have h1 : ContinuousAt (fun u => Complex.exp ((d : ℂ)⁻¹ * Complex.log (g u / g 0))) 0 := by
      have hdiv : ContinuousAt (fun u => g u / g 0) 0 := hg_an.continuousAt.div_const (g 0)
      have h1mem : g 0 / g 0 ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [div_self hg0_ne]))
      have hlog_at : ContinuousAt Complex.log ((fun u => g u / g 0) 0) :=
        (Complex.hasStrictDerivAt_log h1mem).hasDerivAt.continuousAt
      have hlog : ContinuousAt (fun u => Complex.log (g u / g 0)) 0 := ContinuousAt.comp (g := Complex.log) (f := fun u => g u / g 0) hlog_at hdiv
      exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog)
    have h2 : ContinuousAt (fun u => α⁻¹ + (u / α) *
        ((d : ℂ)⁻¹ * ((g u / g 0)⁻¹ * (deriv g u / g 0)))) 0 := by
      refine continuousAt_const.add ((continuousAt_id.div_const α).mul ?_)
      refine continuousAt_const.mul ?_
      have hdiv_ne : g 0 / g 0 ≠ 0 := by rw [div_self hg0_ne]; exact one_ne_zero
      exact ((hg_an.continuousAt.div_const (g 0)).inv₀ hdiv_ne).mul (hdg_cont.div_const (g 0))
    have hh'_cont : ContinuousAt h' 0 := h1.mul h2
    have hh'0 : h' 0 ≠ 0 := by
      simp [h', div_self hg0_ne, hαinv_ne]
    exact hh'_cont.eventually_ne hh'0
  have hgood_u : ∀ᶠ u in 𝓝 (0 : ℂ),
      u ∈ Metric.ball (0 : ℂ) R⁻¹ ∧ HasStrictDerivAt h (h' u) u ∧ h' u ≠ 0 ∧
      g u / g 0 ∈ slitPlane ∧ W u = u ^ d * g u := by
    filter_upwards [Metric.ball_mem_nhds 0 (inv_pos.mpr hRpos), hh_deriv, hh'_ne_ev, hball_g] with
      u hu1 hu2 hu3 hu4
    exact ⟨hu1, hu2, hu3, hu4.2.1, hu4.2.2⟩
  have hgood_y : ∀ᶠ y in 𝓝 (0 : ℂ),
      y ∈ e.target ∧
      e.symm y ∈ Metric.ball (0 : ℂ) R⁻¹ ∧
      HasStrictDerivAt h (h' (e.symm y)) (e.symm y) ∧
      h' (e.symm y) ≠ 0 ∧
      g (e.symm y) / g 0 ∈ slitPlane ∧
      W (e.symm y) = (e.symm y) ^ d * g (e.symm y) := by
    have hsymm_tendsto : Tendsto e.symm (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa [he_symm0] using (e.symm.continuousAt h0_tgt).tendsto
    filter_upwards [e.open_target.mem_nhds h0_tgt, hsymm_tendsto hgood_u] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  rcases Metric.eventually_nhds_iff.mp hgood_y with ⟨ε, hεpos, hε⟩
  let u : ℝ → ℂ := fun s => e.symm (s : ℂ)
  let γ : ℝ → ℂ := fun s => (u s)⁻¹
  have hu_good : ∀ s ∈ Set.Ioo (0 : ℝ) ε,
      (s : ℂ) ∈ e.target ∧
      u s ∈ Metric.ball (0 : ℂ) R⁻¹ ∧
      HasStrictDerivAt h (h' (u s)) (u s) ∧
      h' (u s) ≠ 0 ∧
      g (u s) / g 0 ∈ slitPlane ∧
      W (u s) = (u s) ^ d * g (u s) := by
    intro s hs
    apply hε
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
    exact hs.2
  have hu_ne : ∀ s ∈ Set.Ioo (0 : ℝ) ε, u s ≠ 0 := by
    intro s hs hzero
    have hright := e.right_inv (hu_good s hs).1
    rw [he_coe] at hright
    change h (u s) = (s : ℂ) at hright
    rw [hzero, hh0_val] at hright
    exact hs.1.ne' (Complex.ofReal_eq_zero.mp hright.symm)
  have hWu_eq : ∀ s ∈ Set.Ioo (0 : ℝ) ε, W (u s) = -((s : ℂ) ^ d) := by
    intro s hs
    obtain ⟨htgt, _, _, _, hslit, hWmul⟩ := hu_good s hs
    have hright : h (u s) = (s : ℂ) := by
      have hr := e.right_inv htgt
      rwa [he_coe] at hr
    have hpow : (h (u s)) ^ d = -W (u s) := by
      simp only [h, mul_pow, div_pow]
      rw [hα_pow, ← Complex.exp_nat_mul]
      have hcancel : (d : ℂ) * ((d : ℂ)⁻¹ * Complex.log (g (u s) / g 0)) =
          Complex.log (g (u s) / g 0) := by
        rw [← mul_assoc, mul_inv_cancel₀ hdC_ne, one_mul]
      rw [hcancel, Complex.exp_log (slitPlane_ne_zero' hslit), hWmul]
      field_simp [hg0_ne]
    rw [hright] at hpow
    exact neg_eq_iff_eq_neg.mp hpow.symm
  refine ⟨ε, γ, hεpos, ?_, ?_⟩
  · intro s hs
    obtain ⟨htgt, hball, hhd, hh'ne, _, _⟩ := hu_good s hs
    have hus_ne : u s ≠ 0 := hu_ne s hs
    have hγ_ne : ∀ k : Fin m, γ s ≠ z k := by
      intro k heq
      rw [Metric.mem_ball, dist_zero_right] at hball
      have h1 : ‖z k‖ < R := norm_lt_radius z k
      have h2 : R < ‖γ s‖ := by
        simp only [γ, norm_inv]
        have hpos : 0 < ‖u s‖ := norm_pos_iff.mpr hus_ne
        have hmul : R * ‖u s‖ < 1 := by
          calc
            R * ‖u s‖ < R * R⁻¹ := mul_lt_mul_of_pos_left hball hRpos
            _ = 1 := mul_inv_cancel₀ hRpos.ne'
        by_contra hle
        push Not at hle
        have hge : 1 ≤ R * ‖u s‖ := by
          calc
            1 = ‖u s‖⁻¹ * ‖u s‖ := (inv_mul_cancel₀ hpos.ne').symm
            _ ≤ R * ‖u s‖ := mul_le_mul_of_nonneg_right hle hpos.le
        linarith
      rw [heq] at h2
      linarith
    refine ⟨hγ_ne, ?_⟩
    have he_symm_deriv : HasStrictDerivAt e.symm (h' (u s))⁻¹ (s : ℂ) := by
      refine e.hasStrictDerivAt_symm htgt hh'ne ?_
      rwa [he_coe]
    have hu_deriv : HasDerivAt u (h' (u s))⁻¹ s :=
      he_symm_deriv.hasDerivAt.comp_ofReal
    have hγ_deriv : HasDerivAt γ (-(h' (u s))⁻¹ / (u s) ^ 2) s :=
      hu_deriv.inv hus_ne
    have hW_deriv : HasDerivAt (fun t : ℝ => W (u t))
        ((∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u s)) * (h' (u s))⁻¹) s := by
      rw [Metric.mem_ball, dist_zero_right] at hball
      exact (hasStrictDerivAt_potential z q hball).hasDerivAt.comp s hu_deriv
    have hpow_deriv : HasDerivAt (fun t : ℝ => -((t : ℂ) ^ d))
        (-((d : ℂ) * (s : ℂ) ^ (d - 1))) s := by
      have h1 : HasDerivAt (fun t : ℂ => t ^ d) ((d : ℂ) * (s : ℂ) ^ (d - 1)) (s : ℂ) :=
        hasDerivAt_pow d (s : ℂ)
      exact (h1.comp_ofReal).neg
    have hWu_ev : (fun t : ℝ => W (u t)) =ᶠ[𝓝 s] (fun t : ℝ => -((t : ℂ) ^ d)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact hWu_eq t ht
    have hderiv_eq : (∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u s)) * (h' (u s))⁻¹ =
        -((d : ℂ) * (s : ℂ) ^ (d - 1)) :=
      hW_deriv.unique (hpow_deriv.congr_of_eventuallyEq hWu_ev)
    have hsum_ident :
        ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u s) =
          ((u s) ^ 2)⁻¹ * ∑ k : Fin m, (q k : ℂ) / (γ s - z k) := by
      have hsum0C : (∑ k : Fin m, (q k : ℂ)) = 0 := by exact_mod_cast hsum0
      have hsub : ∑ k : Fin m, (q k : ℂ) * z k / (1 - z k * u s) =
          (u s)⁻¹ * (∑ k : Fin m, ((q k : ℂ) * z k * u s / (1 - z k * u s) + (q k : ℂ))) := by
        rw [Finset.sum_add_distrib, hsum0C, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp [hus_ne]
      rw [hsub, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Metric.mem_ball, dist_zero_right] at hball
      have hne2 : 1 - z k * u s ≠ 0 := by
        have hzk : ‖z k * u s‖ < 1 := by
          rw [norm_mul]
          calc
            ‖z k‖ * ‖u s‖ ≤ R * ‖u s‖ :=
              mul_le_mul_of_nonneg_right (norm_lt_radius z k).le (norm_nonneg _)
            _ < R * R⁻¹ := mul_lt_mul_of_pos_left hball hRpos
            _ = 1 := mul_inv_cancel₀ hRpos.ne'
        exact slitPlane_ne_zero' (mem_slitPlane_one_sub hzk)
      have hrel : γ s - z k = (1 - z k * u s) / u s := by
        simp only [γ]
        field_simp [hus_ne]
      have hne2' : 1 - u s * z k ≠ 0 := by simpa [mul_comm] using hne2
      rw [hrel]
      field_simp [hus_ne, hne2, hne2']
      ring
    have hprod : (∑ k : Fin m, (q k : ℂ) / (γ s - z k)) * (-(h' (u s))⁻¹ / (u s) ^ 2) =
        (((d : ℝ) * s ^ (d - 1) : ℝ) : ℂ) := by
      rw [hsum_ident] at hderiv_eq
      push_cast
      calc
        (∑ k : Fin m, (q k : ℂ) / (γ s - z k)) * (-(h' (u s))⁻¹ / (u s) ^ 2)
            = -(((u s) ^ 2)⁻¹ * (∑ k : Fin m, (q k : ℂ) / (γ s - z k)) * (h' (u s))⁻¹) := by
              ring
        _ = -(-((d : ℂ) * (s : ℂ) ^ (d - 1))) := by rw [hderiv_eq]
        _ = (d : ℂ) * (s : ℂ) ^ (d - 1) := neg_neg _
    have hr_pos : 0 < (d : ℝ) * s ^ (d - 1) :=
      mul_pos (Nat.cast_pos.mpr hd_pos) (pow_pos hs.1 (d - 1))
    obtain ⟨c, hcpos, hceq⟩ := field_deriv_from_product z q hr_pos hγ_ne hprod
    exact ⟨c, hcpos, hceq ▸ hγ_deriv⟩
  · have hu_tendsto : Tendsto u (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        simpa [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
      have h2 : Tendsto e.symm (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa [he_symm0] using (e.symm.continuousAt h0_tgt).tendsto
      exact h2.comp h1
    exact unbounded_of_tendsto_zero hεpos hu_tendsto hu_ne

end OMA.P_mo_222768

theorem OMA.solution : type_of% @OMA.S_mo_222768.main := by
  intro m hm z q hz hq
  by_cases hsum : ∑ k : Fin m, q k = 0
  · exact OMA.P_mo_222768.case_zero_charge hm z q hz hq hsum
  · exact OMA.P_mo_222768.case_nonzero_charge z q hsum
