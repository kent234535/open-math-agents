import OMAStatements.S_mo_363298
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lyapunov–Perron Center-Stable Manifold Estimates for Cubic NLKG (mo-363298)

We prove all parts of `OMA.S_mo_363298.main` from first principles:
1. Exact Lebesgue integrals of `exp (c * t)` on `(a, b)` and `exp (-k * t)` on `(a, ∞)` and `ℝ`,
   Tonelli's theorem on `(0, T) × (0, T)`, and uniform-in-`T` `L¹(0, T)` and `L∞(T, ∞)` bounds
   for `lpMagnitude`.
2. Pointwise linearization of `cubicNonlin` under a priori `L∞` smallness and continuous
   bootstrap closure via the Intermediate Value Theorem.
3. Exact `L¹(0, T)` evaluation on pure `(T, ∞)` tail forcing demonstrating necessity of the
   `L∞(T, ∞)` norm.
-/

namespace OMA.P_mo_363298

open OMA.S_mo_363298 MeasureTheory

section Helpers

/-! ### 1. Exact Exponential Lebesgue Integrals -/

private lemma lintegral_Ioo_exp {a b c : ℝ} (hab : a ≤ b) (hc : c ≠ 0) :
    ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (Real.exp (c * t)) =
      ENNReal.ofReal ((Real.exp (c * b) - Real.exp (c * a)) / c) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hcont : Continuous (fun t : ℝ => Real.exp (c * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint : IntegrableOn (fun t : ℝ => Real.exp (c * t)) (Set.Ioc a b) volume :=
    hcont.integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun t => (Real.exp_pos (c * t)).le))]
  congr 1
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.exp (c * x) / c) (Real.exp (c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => c * x) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (c * x)) (Real.exp (c * t) * c) t :=
      (Real.hasDerivAt_exp (c * t)).comp t h1
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

private lemma lintegral_Ioi_exp_neg {a k : ℝ} (hk : 0 < k) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal (Real.exp (-k * t)) =
      ENNReal.ofReal (Real.exp (-k * a) / k) := by
  have hk_neg : -k ≠ 0 := by linarith
  let f : ℝ → ENNReal := fun t => ENNReal.ofReal (Real.exp (-k * t))
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))
  have hsup_pt : ∀ t : ℝ, Set.indicator (Set.Ioi a) f t =
      ⨆ n : ℕ, Set.indicator (Set.Ioo a (a + (n : ℝ))) f t := by
    intro t
    apply le_antisymm
    · by_cases ht : a < t
      · obtain ⟨n, hn⟩ := exists_nat_gt (t - a)
        have hmem : t ∈ Set.Ioo a (a + (n : ℝ)) := ⟨ht, by linarith⟩
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
        exact le_iSup_of_le n (by rw [Set.indicator_of_mem hmem])
      · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht)]; exact bot_le
    · refine iSup_le (fun n => ?_)
      by_cases hmem : t ∈ Set.Ioo a (a + (n : ℝ))
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioi.mpr hmem.1)]
      · rw [Set.indicator_of_notMem hmem]; exact bot_le
  have hmono : Monotone (fun n : ℕ => Set.indicator (Set.Ioo a (a + (n : ℝ))) f) := by
    intro m n hmn t
    dsimp only
    by_cases hm : t ∈ Set.Ioo a (a + (m : ℝ))
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hn : t ∈ Set.Ioo a (a + (n : ℝ)) := ⟨hm.1, by linarith [hm.2]⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hm]; exact bot_le
  have hstep : ∫⁻ t in Set.Ioi a, f t = ⨆ n : ℕ, ∫⁻ t in Set.Ioo a (a + (n : ℝ)), f t := by
    rw [← lintegral_indicator measurableSet_Ioi]
    simp_rw [hsup_pt]
    rw [lintegral_iSup (fun n => hfm.indicator measurableSet_Ioo) hmono]
    congr 1; ext n
    exact lintegral_indicator measurableSet_Ioo f
  rw [hstep]
  have heval : ∀ n : ℕ, ∫⁻ t in Set.Ioo a (a + (n : ℝ)), f t =
      ENNReal.ofReal ((Real.exp (-k * a) - Real.exp (-k * (a + (n : ℝ)))) / k) := by
    intro n
    have hle : a ≤ a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [lintegral_Ioo_exp hle hk_neg]
    congr 1
    field_simp [hk.ne']
    ring
  simp_rw [heval]
  apply le_antisymm
  · refine iSup_le (fun n => ENNReal.ofReal_le_ofReal ?_)
    have hpos : 0 < Real.exp (-k * (a + (n : ℝ))) := Real.exp_pos _
    exact div_le_div_of_nonneg_right (by linarith) hk.le
  · refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    set δ : ℝ := (ε : ℝ)
    have hδpos : 0 < δ := NNReal.coe_pos.mpr hε
    have hεeq : (ε : ENNReal) = ENNReal.ofReal δ := by
      simp [δ]
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (-k * a) / (k * k * δ))
    have hkn_pos : 0 < k * (n : ℝ) + 1 := by positivity
    have hexp_le : Real.exp (-k * (a + (n : ℝ))) ≤ Real.exp (-k * a) / (k * (n : ℝ) + 1) := by
      have h1 : k * (n : ℝ) + 1 ≤ Real.exp (k * (n : ℝ)) := Real.add_one_le_exp (k * (n : ℝ))
      have h2 : Real.exp (-k * (a + (n : ℝ))) = Real.exp (-k * a) / Real.exp (k * (n : ℝ)) := by
        rw [← Real.exp_sub]
        congr 1; ring
      rw [h2]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hkn_pos h1
    have htail_le : Real.exp (-k * (a + (n : ℝ))) / k ≤ δ := by
      have h1 : Real.exp (-k * a) / (k * (n : ℝ) + 1) / k ≤ δ := by
        have hkkδ : 0 < k * k * δ := by positivity
        have h2 : Real.exp (-k * a) < (n : ℝ) * (k * k * δ) := (div_lt_iff₀ hkkδ).mp hn
        rw [div_div, div_le_iff₀ (by positivity : 0 < (k * (n : ℝ) + 1) * k)]
        nlinarith [hk, hδpos]
      exact le_trans (div_le_div_of_nonneg_right hexp_le hk.le) h1
    refine le_trans ?_ (add_le_add (le_iSup_of_le n le_rfl) le_rfl)
    rw [hεeq, ← ENNReal.ofReal_add]
    · refine ENNReal.ofReal_le_ofReal ?_
      have : Real.exp (-k * a) / k =
          (Real.exp (-k * a) - Real.exp (-k * (a + (n : ℝ)))) / k +
          Real.exp (-k * (a + (n : ℝ))) / k := by ring
      linarith
    · refine div_nonneg ?_ hk.le
      have : -k * (a + (n : ℝ)) ≤ -k * a := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [Real.exp_le_exp.mpr this]
    · exact hδpos.le

private lemma lintegral_exp_abs_le {k t : ℝ} (hk : 0 < k) :
    ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-k * |t - s|)) ≤ ENNReal.ofReal (2 / k) := by
  have hunion : (Set.univ : Set ℝ) = Set.Iic t ∪ Set.Ioi t := by
    ext s; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, true_iff]
    exact le_or_gt s t
  have hdisj : Disjoint (Set.Iic t) (Set.Ioi t) := Set.Iic_disjoint_Ioi le_rfl
  rw [← setLIntegral_univ, hunion, lintegral_union measurableSet_Ioi hdisj]
  have hright : ∫⁻ s in Set.Ioi t, ENNReal.ofReal (Real.exp (-k * |t - s|)) =
      ENNReal.ofReal (1 / k) := by
    have hcongr : ∀ s ∈ Set.Ioi t, ENNReal.ofReal (Real.exp (-k * |t - s|)) =
        ENNReal.ofReal (Real.exp (k * t)) * ENNReal.ofReal (Real.exp (-k * s)) := by
      intro s hs
      have hts : |t - s| = s - t := by
        rw [abs_of_neg (by linarith [Set.mem_Ioi.mp hs])]; ring
      rw [hts, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioi_exp_neg hk, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [mul_div_assoc', ← Real.exp_add]
    have h0 : k * t + -k * t = 0 := by ring
    rw [h0, Real.exp_zero]
  have hleft : ∫⁻ s in Set.Iic t, ENNReal.ofReal (Real.exp (-k * |t - s|)) ≤
      ENNReal.ofReal (1 / k) := by
    rw [setLIntegral_congr Iio_ae_eq_Iic.symm]
    let g : ℝ → ENNReal := fun s => ENNReal.ofReal (Real.exp (-k * |t - s|))
    have hgm : Measurable g :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul ((measurable_const.sub measurable_id).norm)))
    have hsup_pt : ∀ s : ℝ, Set.indicator (Set.Iio t) g s =
        ⨆ n : ℕ, Set.indicator (Set.Ioo (t - (n : ℝ)) t) g s := by
      intro s
      apply le_antisymm
      · by_cases hs : s < t
        · obtain ⟨n, hn⟩ := exists_nat_gt (t - s)
          have hmem : s ∈ Set.Ioo (t - (n : ℝ)) t := ⟨by linarith, hs⟩
          rw [Set.indicator_of_mem (Set.mem_Iio.mpr hs)]
          exact le_iSup_of_le n (by rw [Set.indicator_of_mem hmem])
        · rw [Set.indicator_of_notMem (Set.mem_Iio.not.mpr hs)]; exact bot_le
      · refine iSup_le (fun n => ?_)
        by_cases hmem : s ∈ Set.Ioo (t - (n : ℝ)) t
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Iio.mpr hmem.2)]
        · rw [Set.indicator_of_notMem hmem]; exact bot_le
    have hmono : Monotone (fun n : ℕ => Set.indicator (Set.Ioo (t - (n : ℝ)) t) g) := by
      intro m n hmn s
      dsimp only
      by_cases hm : s ∈ Set.Ioo (t - (m : ℝ)) t
      · have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        have hn : s ∈ Set.Ioo (t - (n : ℝ)) t := ⟨by linarith [hm.1], hm.2⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    change ∫⁻ s in Set.Iio t, g s ≤ _
    rw [← lintegral_indicator measurableSet_Iio]
    simp_rw [hsup_pt]
    rw [lintegral_iSup (fun n => hgm.indicator measurableSet_Ioo) hmono]
    refine iSup_le (fun n => ?_)
    rw [lintegral_indicator measurableSet_Ioo]
    have hcongr : ∀ s ∈ Set.Ioo (t - (n : ℝ)) t, g s =
        ENNReal.ofReal (Real.exp (-k * t)) * ENNReal.ofReal (Real.exp (k * s)) := by
      intro s hs
      simp only [g]
      have hts : |t - s| = t - s := abs_of_pos (by linarith [hs.2])
      rw [hts, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioo_exp (by linarith [Nat.cast_nonneg (α := ℝ) n]) hk.ne',
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcancel : Real.exp (-k * t) * Real.exp (k * t) = 1 := by
      rw [← Real.exp_add]
      have : -k * t + k * t = 0 := by ring
      rw [this, Real.exp_zero]
    have h1 : Real.exp (-k * t) * ((Real.exp (k * t) - Real.exp (k * (t - (n : ℝ)))) / k) =
        (1 - Real.exp (-k * (n : ℝ))) / k := by
      have h2 : Real.exp (-k * t) * Real.exp (k * (t - (n : ℝ))) = Real.exp (-k * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-k * t) * ((Real.exp (k * t) - Real.exp (k * (t - (n : ℝ)))) / k)
          = (Real.exp (-k * t) * Real.exp (k * t) -
              Real.exp (-k * t) * Real.exp (k * (t - (n : ℝ)))) / k := by ring
        _ = (1 - Real.exp (-k * (n : ℝ))) / k := by rw [hcancel, h2]
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-k * (n : ℝ))]) hk.le
  calc (∫⁻ s in Set.Iic t, ENNReal.ofReal (Real.exp (-k * |t - s|))) +
        ∫⁻ s in Set.Ioi t, ENNReal.ofReal (Real.exp (-k * |t - s|))
      ≤ ENNReal.ofReal (1 / k) + ENNReal.ofReal (1 / k) := add_le_add hleft hright.le
    _ = ENNReal.ofReal (2 / k) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma lintegral_Ioi_split {T : ℝ} (hT : 0 < T) (f : ℝ → ENNReal) :
    ∫⁻ s in Set.Ioi (0 : ℝ), f s =
      (∫⁻ s in Set.Ioo (0 : ℝ) T, f s) + (∫⁻ s in Set.Ioi T, f s) := by
  have h1 : (Set.Ioi (0 : ℝ) : Set ℝ) = Set.Ioc (0 : ℝ) T ∪ Set.Ioi T := by
    ext s
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hs
      rcases le_or_gt s T with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr h
    · rintro (⟨hs, _⟩ | hs)
      · exact hs
      · linarith
  rw [h1, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl),
    ← setLIntegral_congr Ioo_ae_eq_Ioc]

/-! ### 2. Part (1): Uniform-in-`T` Lyapunov–Perron `L¹(0, T)` and `L∞(T, ∞)` Estimates -/

private lemma lp_tail_bound {k T M : ℝ} {N : ℝ → ℝ}
    (hk : 0 < k) (hT : 0 < T) (hM : 0 ≤ M) (hN_tail : ∀ s : ℝ, T < s → |N s| ≤ M) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * s) * |N s|) ≤
      l1NormReal T N + ENNReal.ofReal (M / k) := by
  rw [lintegral_Ioi_split hT]
  have h1 : ∫⁻ s in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * s) * |N s|) ≤
      l1NormReal T N := by
    unfold l1NormReal
    refine setLIntegral_mono' measurableSet_Ioo (fun s hs => ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-k * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hs.1]
    calc Real.exp (-k * s) * |N s| ≤ 1 * |N s| :=
          mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
      _ = |N s| := one_mul _
  have h2 : ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * s) * |N s|) ≤
      ENNReal.ofReal (M / k) := by
    calc ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * s) * |N s|)
        ≤ ∫⁻ s in Set.Ioi T, ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-k * s)) := by
          refine setLIntegral_mono' measurableSet_Ioi (fun s hs => ?_)
          rw [← ENNReal.ofReal_mul hM]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hN_tail s hs) (Real.exp_pos _).le
      _ = ENNReal.ofReal M * ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * s)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-k * T) / k) := by
          rw [lintegral_Ioi_exp_neg hk]
      _ ≤ ENNReal.ofReal (M / k) := by
          rw [← ENNReal.ofReal_mul hM]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp : Real.exp (-k * T) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith
          calc M * (Real.exp (-k * T) / k) ≤ M * (1 / k) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp hk.le) hM
            _ = M / k := by ring
  exact add_le_add h1 h2

private lemma lp_l1_estimate {k T lam0 M : ℝ} {N : ℝ → ℝ}
    (hk : 0 < k) (hT : 0 < T) (hM : 0 ≤ M) (hNm : Measurable N)
    (hN_tail : ∀ s : ℝ, T < s → |N s| ≤ M) :
    ∫⁻ t in Set.Ioo (0 : ℝ) T, lpMagnitude k lam0 N t ≤
      ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
      ENNReal.ofReal (3 / (2 * k ^ 2)) * l1NormReal T N +
      ENNReal.ofReal (M / k ^ 3) := by
  have hk_neg : -k ≠ 0 := by linarith
  have hexp_int : ∫⁻ t in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * t)) ≤
      ENNReal.ofReal (1 / k) := by
    rw [lintegral_Ioo_exp hT.le hk_neg]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (Real.exp (-k * T) - Real.exp (-k * 0)) / (-k) = (1 - Real.exp (-k * T)) / k := by
      simp only [mul_zero, Real.exp_zero]; field_simp [hk.ne']; ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-k * T)]) hk.le
  set A : ENNReal := ENNReal.ofReal |lam0| +
    ENNReal.ofReal (1 / (2 * k)) *
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * s) * |N s|)
  have hm_exp : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-k * t))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-k * t)) * A) :=
    hm_exp.mul_const A
  unfold lpMagnitude
  rw [lintegral_add_left hm1, lintegral_mul_const _ hm_exp,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Term 1 bound: (∫_0^T e^{-kt} dt) * A
  have hterm1 : (∫⁻ t in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * t))) * A ≤
      ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
      ENNReal.ofReal (1 / (2 * k ^ 2)) * l1NormReal T N +
      ENNReal.ofReal (M / (2 * k ^ 3)) := by
    have hA : A ≤ ENNReal.ofReal |lam0| +
        ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
        ENNReal.ofReal (M / (2 * k ^ 2)) := by
      calc A ≤ ENNReal.ofReal |lam0| +
              ENNReal.ofReal (1 / (2 * k)) * (l1NormReal T N + ENNReal.ofReal (M / k)) :=
            add_le_add le_rfl (mul_le_mul' le_rfl (lp_tail_bound hk hT hM hN_tail))
        _ = ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
              ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k) := by ring
        _ = ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
              ENNReal.ofReal (M / (2 * k ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    calc (∫⁻ t in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * t))) * A
        ≤ ENNReal.ofReal (1 / k) *
            (ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
              ENNReal.ofReal (M / (2 * k ^ 2))) :=
          mul_le_mul' hexp_int hA
      _ = ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
          (ENNReal.ofReal (1 / k) * ENNReal.ofReal (1 / (2 * k))) * l1NormReal T N +
          ENNReal.ofReal (1 / k) * ENNReal.ofReal (M / (2 * k ^ 2)) := by ring
      _ = ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
          ENNReal.ofReal (1 / (2 * k ^ 2)) * l1NormReal T N +
          ENNReal.ofReal (M / (2 * k ^ 3)) := by
          have h1 : ENNReal.ofReal (1 / k) * ENNReal.ofReal (1 / (2 * k)) =
              ENNReal.ofReal (1 / (2 * k ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          have h2 : ENNReal.ofReal (1 / k) * ENNReal.ofReal (M / (2 * k ^ 2)) =
              ENNReal.ofReal (M / (2 * k ^ 3)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          rw [h1, h2]
  -- Term 2 split into s ∈ (0, T) and s ∈ (T, ∞)
  have hsplit_s : ∀ t : ℝ,
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) =
        (∫⁻ s in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)) +
        (∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)) :=
    fun t => lintegral_Ioi_split hT _
  simp_rw [hsplit_s]
  have hker_meas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (-k * |p.1 - p.2|) * |N p.2|)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_fst.sub measurable_snd).norm))).mul
        (hNm.comp measurable_snd).norm)
  have hm2a : Measurable (fun t : ℝ =>
      ∫⁻ s in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)) :=
    hker_meas.lintegral_prod_right'
  rw [lintegral_add_left hm2a]
  -- Term 2a: Tonelli on (0, T) × (0, T)
  have hterm2a : ∫⁻ t in Set.Ioo (0 : ℝ) T,
      ∫⁻ s in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤
      ENNReal.ofReal (2 / k) * l1NormReal T N := by
    rw [lintegral_lintegral_swap hker_meas.aemeasurable]
    calc ∫⁻ s in Set.Ioo (0 : ℝ) T,
            ∫⁻ t in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)
        ≤ ∫⁻ s in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (2 / k) * ENNReal.ofReal |N s| := by
          refine setLIntegral_mono' measurableSet_Ioo (fun s _ => ?_)
          have hpull : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) =
              ENNReal.ofReal (Real.exp (-k * |s - t|)) * ENNReal.ofReal |N s| := by
            intro t
            rw [abs_sub_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
          simp_rw [hpull]
          have hmeas_s : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-k * |s - t|))) :=
            ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp
                (measurable_const.mul ((measurable_const.sub measurable_id).norm)))
          rw [lintegral_mul_const _ hmeas_s]
          exact mul_le_mul' (le_trans (setLIntegral_le_lintegral _ _) (lintegral_exp_abs_le hk)) le_rfl
      _ = ENNReal.ofReal (2 / k) * l1NormReal T N :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- Term 2b: s ∈ (T, ∞), t ∈ (0, T) => |t - s| = s - t
  have hterm2b : ∫⁻ t in Set.Ioo (0 : ℝ) T,
      ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤
      ENNReal.ofReal (M / k ^ 2) := by
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) T,
        ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤
          ENNReal.ofReal (M * Real.exp (-k * T) / k) * ENNReal.ofReal (Real.exp (k * t)) := by
      intro t ht
      calc ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)
          ≤ ∫⁻ s in Set.Ioi T,
              ENNReal.ofReal (M * Real.exp (k * t)) * ENNReal.ofReal (Real.exp (-k * s)) := by
            refine setLIntegral_mono' measurableSet_Ioi (fun s hs => ?_)
            have hts : |t - s| = s - t := by
              rw [abs_of_neg (by linarith [ht.2, Set.mem_Ioi.mp hs])]; ring
            rw [hts, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp : Real.exp (-k * (s - t)) = Real.exp (k * t) * Real.exp (-k * s) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]
            have hle := hN_tail s hs
            have hexp_pos : 0 ≤ Real.exp (k * t) * Real.exp (-k * s) := by positivity
            nlinarith [hle]
        _ = ENNReal.ofReal (M * Real.exp (k * t)) *
              ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * s)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (M * Real.exp (k * t)) * ENNReal.ofReal (Real.exp (-k * T) / k) := by
            rw [lintegral_Ioi_exp_neg hk]
        _ = ENNReal.ofReal (M * Real.exp (-k * T) / k) * ENNReal.ofReal (Real.exp (k * t)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    calc ∫⁻ t in Set.Ioo (0 : ℝ) T,
            ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)
        ≤ ∫⁻ t in Set.Ioo (0 : ℝ) T,
            ENNReal.ofReal (M * Real.exp (-k * T) / k) * ENNReal.ofReal (Real.exp (k * t)) :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = ENNReal.ofReal (M * Real.exp (-k * T) / k) *
            ∫⁻ t in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (k * t)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (M * Real.exp (-k * T) / k) *
            ENNReal.ofReal ((Real.exp (k * T) - Real.exp (k * 0)) / k) := by
          rw [lintegral_Ioo_exp hT.le hk.ne']
      _ ≤ ENNReal.ofReal (M / k ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [mul_zero, Real.exp_zero]
          have h1 : M * Real.exp (-k * T) / k * ((Real.exp (k * T) - 1) / k) =
              M * (1 - Real.exp (-k * T)) / k ^ 2 := by
            have hcancel : Real.exp (-k * T) * Real.exp (k * T) = 1 := by
              rw [← Real.exp_add]
              have : -k * T + k * T = 0 := by ring
              rw [this, Real.exp_zero]
            calc M * Real.exp (-k * T) / k * ((Real.exp (k * T) - 1) / k)
                = M * (Real.exp (-k * T) * Real.exp (k * T) - Real.exp (-k * T)) / k ^ 2 := by ring
              _ = M * (1 - Real.exp (-k * T)) / k ^ 2 := by rw [hcancel]
          rw [h1]
          exact div_le_div_of_nonneg_right
            (by nlinarith [Real.exp_pos (-k * T)]) (by positivity)
  have hterm2 : ENNReal.ofReal (1 / (2 * k)) *
      ((∫⁻ t in Set.Ioo (0 : ℝ) T,
          ∫⁻ s in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)) +
        ∫⁻ t in Set.Ioo (0 : ℝ) T,
          ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)) ≤
      ENNReal.ofReal (1 / k ^ 2) * l1NormReal T N + ENNReal.ofReal (M / (2 * k ^ 3)) := by
    calc _ ≤ ENNReal.ofReal (1 / (2 * k)) *
              (ENNReal.ofReal (2 / k) * l1NormReal T N + ENNReal.ofReal (M / k ^ 2)) :=
            mul_le_mul' le_rfl (add_le_add hterm2a hterm2b)
      _ = (ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (2 / k)) * l1NormReal T N +
            ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k ^ 2) := by ring
      _ = ENNReal.ofReal (1 / k ^ 2) * l1NormReal T N + ENNReal.ofReal (M / (2 * k ^ 3)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            have h1 : (1 : ℝ) / (2 * k) * (2 / k) = 1 / k ^ 2 := by field_simp [hk.ne']
            have h2 : (1 : ℝ) / (2 * k) * (M / k ^ 2) = M / (2 * k ^ 3) := by ring
            rw [h1, h2]
  calc _ ≤ (ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
            ENNReal.ofReal (1 / (2 * k ^ 2)) * l1NormReal T N +
            ENNReal.ofReal (M / (2 * k ^ 3))) +
            (ENNReal.ofReal (1 / k ^ 2) * l1NormReal T N + ENNReal.ofReal (M / (2 * k ^ 3))) :=
          add_le_add hterm1 hterm2
    _ = ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
        (ENNReal.ofReal (1 / (2 * k ^ 2)) + ENNReal.ofReal (1 / k ^ 2)) * l1NormReal T N +
        (ENNReal.ofReal (M / (2 * k ^ 3)) + ENNReal.ofReal (M / (2 * k ^ 3))) := by ring
    _ = ENNReal.ofReal (1 / k) * ENNReal.ofReal |lam0| +
        ENNReal.ofReal (3 / (2 * k ^ 2)) * l1NormReal T N +
        ENNReal.ofReal (M / k ^ 3) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have h1 : (1 : ℝ) / (2 * k ^ 2) + 1 / k ^ 2 = 3 / (2 * k ^ 2) := by ring
        have h2 : M / (2 * k ^ 3) + M / (2 * k ^ 3) = M / k ^ 3 := by ring
        rw [h1, h2]

private lemma lp_linf_estimate {k T lam0 M : ℝ} {N : ℝ → ℝ}
    (hk : 0 < k) (hT : 0 < T) (hM : 0 ≤ M)
    (hN_tail : ∀ s : ℝ, T < s → |N s| ≤ M) {t : ℝ} (ht : T < t) :
    lpMagnitude k lam0 N t ≤
      ENNReal.ofReal |lam0| +
      ENNReal.ofReal (1 / k) * l1NormReal T N +
      ENNReal.ofReal (3 * M / (2 * k ^ 2)) := by
  unfold lpMagnitude
  have hexp_le1 : ENNReal.ofReal (Real.exp (-k * t)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_le_one_iff]; nlinarith
  have h1 : ENNReal.ofReal (Real.exp (-k * t)) *
      (ENNReal.ofReal |lam0| +
        ENNReal.ofReal (1 / (2 * k)) *
          ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * s) * |N s|)) ≤
      ENNReal.ofReal |lam0| +
      ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
      ENNReal.ofReal (M / (2 * k ^ 2)) := by
    calc _ ≤ 1 * (ENNReal.ofReal |lam0| +
              ENNReal.ofReal (1 / (2 * k)) * (l1NormReal T N + ENNReal.ofReal (M / k))) :=
            mul_le_mul' hexp_le1 (add_le_add le_rfl (mul_le_mul' le_rfl (lp_tail_bound hk hT hM hN_tail)))
      _ = ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
            ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M / k) := by ring
      _ = ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
            ENNReal.ofReal (M / (2 * k ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have h2 : ENNReal.ofReal (1 / (2 * k)) *
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤
      ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N + ENNReal.ofReal (M / k ^ 2) := by
    rw [lintegral_Ioi_split hT]
    have h2a : ∫⁻ s in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤
        l1NormReal T N := by
      unfold l1NormReal
      refine setLIntegral_mono' measurableSet_Ioo (fun s _ => ENNReal.ofReal_le_ofReal ?_)
      have hexp : Real.exp (-k * |t - s|) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [abs_nonneg (t - s)]
      calc Real.exp (-k * |t - s|) * |N s| ≤ 1 * |N s| :=
            mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
        _ = |N s| := one_mul _
    have h2b : ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) ≤
        ENNReal.ofReal (2 * M / k) := by
      calc ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|)
          ≤ ∫⁻ s in Set.Ioi T, ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-k * |t - s|)) := by
            refine setLIntegral_mono' measurableSet_Ioi (fun s hs => ?_)
            rw [← ENNReal.ofReal_mul hM]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hN_tail s hs) (Real.exp_pos _).le
        _ = ENNReal.ofReal M * ∫⁻ s in Set.Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal (2 / k) :=
            mul_le_mul' le_rfl (le_trans (setLIntegral_le_lintegral _ _) (lintegral_exp_abs_le hk))
        _ = ENNReal.ofReal (2 * M / k) := by
            rw [← ENNReal.ofReal_mul hM]; congr 1; ring
    calc _ ≤ ENNReal.ofReal (1 / (2 * k)) * (l1NormReal T N + ENNReal.ofReal (2 * M / k)) :=
            mul_le_mul' le_rfl (add_le_add h2a h2b)
      _ = ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
            ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (2 * M / k) := by ring
      _ = ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N + ENNReal.ofReal (M / k ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [hk.ne']
  calc _ ≤ (ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N +
            ENNReal.ofReal (M / (2 * k ^ 2))) +
            (ENNReal.ofReal (1 / (2 * k)) * l1NormReal T N + ENNReal.ofReal (M / k ^ 2)) :=
          add_le_add h1 h2
    _ = ENNReal.ofReal |lam0| +
        (ENNReal.ofReal (1 / (2 * k)) + ENNReal.ofReal (1 / (2 * k))) * l1NormReal T N +
        (ENNReal.ofReal (M / (2 * k ^ 2)) + ENNReal.ofReal (M / k ^ 2)) := by ring
    _ = ENNReal.ofReal |lam0| + ENNReal.ofReal (1 / k) * l1NormReal T N +
        ENNReal.ofReal (3 * M / (2 * k ^ 2)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have h1' : (1 : ℝ) / (2 * k) + 1 / (2 * k) = 1 / k := by ring
        have h2' : M / (2 * k ^ 2) + M / k ^ 2 = 3 * M / (2 * k ^ 2) := by ring
        rw [h1', h2']

/-! ### 3. Part (2): Nonlinearity Linearization and Continuous Bootstrap Closure -/

private lemma cubicNonlin_l1_linearization {T q C₀ ν : ℝ} {a b : ℝ → ℝ}
    (hC₀ : 0 ≤ C₀) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (ha : Measurable a) (_hb : Measurable b)
    (ha_bd : ∀ t : ℝ, |a t| ≤ C₀ * ν) (hb_bd : ∀ t : ℝ, |b t| ≤ C₀ * ν) :
    l1NormReal T (fun t => cubicNonlin q (a t) (b t)) ≤
      ENNReal.ofReal ((6 * |q| * C₀ + 4 * C₀ ^ 2) * ν) *
        (l1NormReal T a + l1NormReal T b) := by
  have hconst_nn : 0 ≤ (6 * |q| * C₀ + 4 * C₀ ^ 2) * ν := by positivity
  have hpt : ∀ t : ℝ, ENNReal.ofReal |cubicNonlin q (a t) (b t)| ≤
      ENNReal.ofReal ((6 * |q| * C₀ + 4 * C₀ ^ 2) * ν) *
        (ENNReal.ofReal |a t| + ENNReal.ofReal |b t|) := by
    intro t
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_mul hconst_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    set s : ℝ := |a t| + |b t|
    have hs_nn : 0 ≤ s := by positivity
    have hs_bd : s ≤ 2 * C₀ * ν := by linarith [ha_bd t, hb_bd t]
    have hab_le : |a t + b t| ≤ s := abs_add_le (a t) (b t)
    have hsq : (a t + b t) ^ 2 ≤ s ^ 2 := by
      have : |a t + b t| ^ 2 ≤ s ^ 2 := by nlinarith [abs_nonneg (a t + b t)]
      rwa [sq_abs] at this
    have hcb : |(a t + b t) ^ 3| ≤ s ^ 3 := by
      rw [abs_pow]
      have h1 : |a t + b t| ^ 2 ≤ s ^ 2 := by nlinarith [abs_nonneg (a t + b t)]
      nlinarith [abs_nonneg (a t + b t), sq_nonneg s]
    have htri : |cubicNonlin q (a t) (b t)| ≤ 3 * |q| * s ^ 2 + s ^ 3 := by
      unfold cubicNonlin
      calc |3 * q * (a t + b t) ^ 2 + (a t + b t) ^ 3|
          ≤ |3 * q * (a t + b t) ^ 2| + |(a t + b t) ^ 3| := abs_add_le _ _
        _ = 3 * |q| * (a t + b t) ^ 2 + |(a t + b t) ^ 3| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
              abs_of_nonneg (sq_nonneg (a t + b t))]
        _ ≤ 3 * |q| * s ^ 2 + s ^ 3 := by nlinarith [abs_nonneg q]
    have hlin1 : 3 * |q| * s ^ 2 ≤ 6 * |q| * C₀ * ν * s := by
      have h3qs : 0 ≤ 3 * |q| * s := by positivity
      nlinarith [hs_bd]
    have hlin2 : s ^ 3 ≤ 4 * C₀ ^ 2 * ν * s := by
      have hνsq : ν ^ 2 ≤ ν := by nlinarith
      have hs2 : s ^ 2 ≤ 4 * C₀ ^ 2 * ν ^ 2 := by nlinarith
      have hs2' : s ^ 2 ≤ 4 * C₀ ^ 2 * ν := by nlinarith [sq_nonneg C₀]
      nlinarith
    linarith
  unfold l1NormReal
  calc ∫⁻ t in Set.Ioo (0 : ℝ) T, ENNReal.ofReal |cubicNonlin q (a t) (b t)|
      ≤ ∫⁻ t in Set.Ioo (0 : ℝ) T,
          ENNReal.ofReal ((6 * |q| * C₀ + 4 * C₀ ^ 2) * ν) *
            (ENNReal.ofReal |a t| + ENNReal.ofReal |b t|) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((6 * |q| * C₀ + 4 * C₀ ^ 2) * ν) *
          ∫⁻ t in Set.Ioo (0 : ℝ) T, (ENNReal.ofReal |a t| + ENNReal.ofReal |b t|) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((6 * |q| * C₀ + 4 * C₀ ^ 2) * ν) *
          ((∫⁻ t in Set.Ioo (0 : ℝ) T, ENNReal.ofReal |a t|) +
           (∫⁻ t in Set.Ioo (0 : ℝ) T, ENNReal.ofReal |b t|)) := by
        have hma : Measurable (fun t : ℝ => ENNReal.ofReal |a t|) :=
          ENNReal.measurable_ofReal.comp ha.norm
        rw [lintegral_add_left hma]

private lemma continuous_bootstrap_closure {X : ℝ → ℝ} {C₁ C₂ C₃ C₄ ν : ℝ}
    (hcont : ContinuousOn X (Set.Ici 0))
    (hC₁ : 0 < C₁) (hν : 0 < ν)
    (hinit : X 0 ≤ C₁ * ν)
    (hsmall : C₂ * ν + 2 * C₁ * C₃ * ν + 4 * C₁ ^ 2 * C₄ * ν ^ 2 < 1 / 2)
    (hboot : ∀ T : ℝ, 0 ≤ T →
      X T ≤ C₁ * ν + C₂ * ν * X T + C₃ * (X T) ^ 2 + C₄ * (X T) ^ 3) :
    ∀ T : ℝ, 0 ≤ T → X T ≤ 2 * C₁ * ν := by
  intro T hT
  by_contra hgt
  push Not at hgt
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun x hx => hx.1
  have hmem : 2 * C₁ * ν ∈ Set.Icc (X 0) (X T) := ⟨by nlinarith, hgt.le⟩
  have hIVT := intermediate_value_Icc hT (hcont.mono hsub) hmem
  rcases hIVT with ⟨t, ht, hXt⟩
  have hbt := hboot t ht.1
  rw [hXt] at hbt
  have hfactor : C₁ * ν + C₂ * ν * (2 * C₁ * ν) + C₃ * (2 * C₁ * ν) ^ 2 + C₄ * (2 * C₁ * ν) ^ 3 =
      C₁ * ν + (C₂ * ν + 2 * C₁ * C₃ * ν + 4 * C₁ ^ 2 * C₄ * ν ^ 2) * (2 * C₁ * ν) := by ring
  rw [hfactor] at hbt
  have hlt : (C₂ * ν + 2 * C₁ * C₃ * ν + 4 * C₁ ^ 2 * C₄ * ν ^ 2) * (2 * C₁ * ν) <
      (1 / 2) * (2 * C₁ * ν) := mul_lt_mul_of_pos_right hsmall (by positivity)
  linarith

/-! ### 4. Part (3): Exact `L¹(0, T)` Response to Pure `(T, ∞)` Tail Forcing -/

private lemma lp_pure_tail_exact {k T M : ℝ} (hk : 0 < k) (hT : 0 < T) (hM : 0 < M) :
    let N : ℝ → ℝ := Set.indicator (Set.Ioi T) (fun _ => M)
    l1NormReal T N = 0 ∧
    ∫⁻ t in Set.Ioo (0 : ℝ) T, lpMagnitude k 0 N t =
      ENNReal.ofReal (M * (1 - Real.exp (-2 * k * T)) / (2 * k ^ 3)) ∧
    0 < ∫⁻ t in Set.Ioo (0 : ℝ) T, lpMagnitude k 0 N t := by
  intro N
  have hk_neg : -k ≠ 0 := by linarith
  have hN_zero_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) T, N s = 0 := by
    intro s hs
    exact Set.indicator_of_notMem (by simp only [Set.mem_Ioi]; linarith [hs.2]) _
  have hN_Ioi : ∀ s ∈ Set.Ioi T, N s = M := fun s hs => Set.indicator_of_mem hs _
  have hl1_zero : l1NormReal T N = 0 := by
    unfold l1NormReal
    have h0 : ∀ s ∈ Set.Ioo (0 : ℝ) T, ENNReal.ofReal |N s| = 0 := by
      intro s hs; rw [hN_zero_Ioo s hs, abs_zero, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo h0, lintegral_zero]
  have hint1 : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * s) * |N s|) =
      ENNReal.ofReal (M * Real.exp (-k * T) / k) := by
    rw [lintegral_Ioi_split hT]
    have h0 : ∫⁻ s in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * s) * |N s|) = 0 := by
      have hz : ∀ s ∈ Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * s) * |N s|) = 0 := by
        intro s hs; rw [hN_zero_Ioo s hs, abs_zero, mul_zero, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hz, lintegral_zero]
    rw [h0, zero_add]
    have hcongr : ∀ s ∈ Set.Ioi T, ENNReal.ofReal (Real.exp (-k * s) * |N s|) =
        ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-k * s)) := by
      intro s hs
      rw [hN_Ioi s hs, abs_of_pos hM, mul_comm, ENNReal.ofReal_mul hM.le]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_exp_neg hk,
      ← ENNReal.ofReal_mul hM.le]
    congr 1; ring
  have hint2 : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) =
        ENNReal.ofReal (M * Real.exp (-k * T) / k) * ENNReal.ofReal (Real.exp (k * t)) := by
    intro t ht
    rw [lintegral_Ioi_split hT]
    have h0 : ∫⁻ s in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) = 0 := by
      have hz : ∀ s ∈ Set.Ioo (0 : ℝ) T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) = 0 := by
        intro s hs; rw [hN_zero_Ioo s hs, abs_zero, mul_zero, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hz, lintegral_zero]
    rw [h0, zero_add]
    have hcongr : ∀ s ∈ Set.Ioi T, ENNReal.ofReal (Real.exp (-k * |t - s|) * |N s|) =
        ENNReal.ofReal (M * Real.exp (k * t)) * ENNReal.ofReal (Real.exp (-k * s)) := by
      intro s hs
      have hts : |t - s| = s - t := by
        rw [abs_of_neg (by linarith [ht.2, Set.mem_Ioi.mp hs])]; ring
      rw [hN_Ioi s hs, abs_of_pos hM, hts, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_exp_neg hk,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hexact : ∫⁻ t in Set.Ioo (0 : ℝ) T, lpMagnitude k 0 N t =
      ENNReal.ofReal (M * (1 - Real.exp (-2 * k * T)) / (2 * k ^ 3)) := by
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) T, lpMagnitude k 0 N t =
        ENNReal.ofReal (M * Real.exp (-k * T) / (2 * k ^ 2)) *
          (ENNReal.ofReal (Real.exp (-k * t)) + ENNReal.ofReal (Real.exp (k * t))) := by
      intro t ht
      unfold lpMagnitude
      rw [abs_zero, ENNReal.ofReal_zero, zero_add, hint1, hint2 t ht]
      have hmul : ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M * Real.exp (-k * T) / k) =
          ENNReal.ofReal (M * Real.exp (-k * T) / (2 * k ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      calc ENNReal.ofReal (Real.exp (-k * t)) *
              (ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M * Real.exp (-k * T) / k)) +
            ENNReal.ofReal (1 / (2 * k)) *
              (ENNReal.ofReal (M * Real.exp (-k * T) / k) * ENNReal.ofReal (Real.exp (k * t)))
          = (ENNReal.ofReal (1 / (2 * k)) * ENNReal.ofReal (M * Real.exp (-k * T) / k)) *
              (ENNReal.ofReal (Real.exp (-k * t)) + ENNReal.ofReal (Real.exp (k * t))) := by ring
        _ = ENNReal.ofReal (M * Real.exp (-k * T) / (2 * k ^ 2)) *
              (ENNReal.ofReal (Real.exp (-k * t)) + ENNReal.ofReal (Real.exp (k * t))) := by
            rw [hmul]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (show Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-k * t))) from
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))),
      lintegral_Ioo_exp hT.le hk_neg, lintegral_Ioo_exp hT.le hk.ne']
    have hnn1 : 0 ≤ (Real.exp (-k * T) - Real.exp (-k * 0)) / (-k) := by
      have : (Real.exp (-k * T) - Real.exp (-k * 0)) / (-k) = (1 - Real.exp (-k * T)) / k := by
        simp only [mul_zero, Real.exp_zero]; field_simp [hk.ne']; ring
      rw [this]
      refine div_nonneg ?_ hk.le
      have : Real.exp (-k * T) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      linarith
    have hnn2 : 0 ≤ (Real.exp (k * T) - Real.exp (k * 0)) / k := by
      refine div_nonneg ?_ hk.le
      simp only [mul_zero, Real.exp_zero]
      have : 1 ≤ Real.exp (k * T) := by rw [Real.one_le_exp_iff]; nlinarith
      linarith
    rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [mul_zero, Real.exp_zero]
    have hcancel : Real.exp (-k * T) * Real.exp (k * T) = 1 := by
      rw [← Real.exp_add]
      have : -k * T + k * T = 0 := by ring
      rw [this, Real.exp_zero]
    have h2exp : Real.exp (-k * T) * Real.exp (-k * T) = Real.exp (-2 * k * T) := by
      rw [← Real.exp_add]; congr 1; ring
    calc M * Real.exp (-k * T) / (2 * k ^ 2) *
          ((Real.exp (-k * T) - 1) / (-k) + (Real.exp (k * T) - 1) / k)
        = M * (Real.exp (-k * T) * Real.exp (k * T) -
            Real.exp (-k * T) * Real.exp (-k * T)) / (2 * k ^ 3) := by ring
      _ = M * (1 - Real.exp (-2 * k * T)) / (2 * k ^ 3) := by rw [hcancel, h2exp]
  refine ⟨hl1_zero, hexact, ?_⟩
  rw [hexact, ENNReal.ofReal_pos]
  have hlt1 : Real.exp (-2 * k * T) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  exact div_pos (mul_pos hM (by linarith)) (by positivity)

end Helpers

end OMA.P_mo_363298

open OMA.S_mo_363298 OMA.P_mo_363298 in
theorem OMA.solution : type_of% @OMA.S_mo_363298.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (1): Uniform-in-`T` Lyapunov–Perron `L¹(0, T)` and `L∞(T, ∞)` estimates
    intro k T lam0 M N hk hT hM hNm hN_tail
    exact ⟨lp_l1_estimate hk hT hM hNm hN_tail,
      fun _t ht => lp_linf_estimate hk hT hM hN_tail ht⟩
  · -- Part (2a): A priori `L∞` smallness linearizes `3 q (a + b)^2 + (a + b)^3` in `L¹(0, T)`
    intro T q C₀ ν a b hC₀ hν0 hν1 ha hb ha_bd hb_bd
    exact cubicNonlin_l1_linearization hC₀ hν0 hν1 ha hb ha_bd hb_bd
  · -- Part (2b): Continuous bootstrap closure with quadratic and cubic norm terms
    intro X C₁ C₂ C₃ C₄ ν hcont _hnn hC₁ _hC₂ _hC₃ _hC₄ hν hinit hsmall hboot
    exact continuous_bootstrap_closure hcont hC₁ hν hinit hsmall hboot
  · -- Part (3): Exact `L¹(0, T)` response to pure `(T, ∞)` tail forcing
    intro k T M hk hT hM
    exact lp_pure_tail_exact hk hT hM
