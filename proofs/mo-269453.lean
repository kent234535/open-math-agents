import OMAStatements.S_mo_269453
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_269453 Filter Topology

private noncomputable def A (q ξ : ℂ) (v : ℕ × ℕ) :=
  (ξ * q^(v.1 + 1))^v.2 / v.2

private noncomputable def F (q ξ z : ℂ) (u : (ℕ × ℕ) × ℕ) :=
  term q ξ u.2 u.1 * z^u.2

private theorem absRow (q ξ z : ℂ) (v : ℕ × ℕ) :
    HasSum (fun k => ‖F q ξ z (v,k)‖) (‖A q ξ v‖ * Real.exp (v.2 * ‖z‖)) := by
  rw [Real.exp_eq_exp_ℝ]
  refine ((NormedSpace.expSeries_div_hasSum_exp ((v.2 : ℝ) * ‖z‖)).mul_left
    ‖A q ξ v‖).congr_fun ?_
  intro k
  simp only [F,term,A,norm_mul,norm_div,norm_pow,Complex.norm_natCast,mul_pow]
  ring

private theorem absolute {q ξ z : ℂ} (hq : ‖q‖ < 1) (hξ : ‖ξ‖ = 1)
    (hz : ‖q‖ * Real.exp ‖z‖ < 1) : Summable (F q ξ z) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (f := fun u => ‖F q ξ z u‖)
    (fun _ => norm_nonneg _)).mpr
  refine ⟨fun v => (absRow q ξ z v).summable, ?_⟩
  have g₁ := summable_geometric_of_lt_one (norm_nonneg _) hq
  have g₂ := summable_geometric_of_lt_one (by positivity) hz
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_
    (g₁.mul_of_nonneg g₂ (fun _ => by positivity) (fun _ => by positivity))
  rintro ⟨m,n⟩
  rw [(absRow q ξ z (m,n)).tsum_eq]
  simp only [A,norm_div,norm_pow,norm_mul,hξ,one_mul,Complex.norm_natCast,
    Real.exp_nat_mul,mul_pow,one_pow,← mul_assoc]
  by_cases hn : n = 0
  · subst n
    simp
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  refine (div_le_self (by positivity) hn').trans ?_
  rw [pow_succ,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_of_le_one (pow_nonneg (norm_nonneg q) m) (pow_le_one₀ (norm_nonneg _) hq.le) hn) (pow_nonneg (norm_nonneg q) n)

private theorem rowSum (q ξ z : ℂ) (v : ℕ × ℕ) :
    HasSum (fun k => F q ξ z (v,k)) ((ξ * Complex.exp z * q^(v.1+1))^v.2 / v.2) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((v.2 : ℂ) * z)).mul_left (A q ξ v)
  rw [← Complex.exp_eq_exp_ℂ,Complex.exp_nat_mul] at h
  convert! h using 1
  · funext k
    simp only [F,term,A,mul_pow]
    ring
  · simp only [A,mul_pow]
    ring

private theorem cols {q ξ z : ℂ} (h : Summable (F q ξ z)) :
    HasSum (fun k => coeff q ξ k * z^k) (∑' u, F q ξ z u) := by
  let t : ℕ × ℕ × ℕ → ℂ := fun u => F q ξ z u.swap
  have hs : Summable t := h.prod_symm
  have e : ∑' u, F q ξ z u = ∑' u, t u :=
    ((Equiv.prodComm ℕ (ℕ × ℕ)).tsum_eq (F q ξ z)).symm
  rw [e]
  apply hs.hasSum.prod_fiberwise
  intro k
  have row : Summable (fun p => term q ξ k p * z^k) := hs.prod_factor k
  unfold coeff
  rw [← tsum_mul_right]
  exact row.hasSum

private theorem grouped {x : ℕ → ℂ} {S : ℂ}
    (h : HasSum (fun p : ℕ × ℕ => x p.1 ^ p.2 / p.2) S) (small : ∀ m, ‖x m‖ < 1) :
    HasSum (fun m => -Complex.log (1 - x m)) S := by
  refine h.prod_fiberwise ?_
  intro m
  have hg := Complex.hasSum_taylorSeries_neg_log (z := x m) (small m)
  change HasSum (fun n : ℕ => x m ^ n / (n : ℂ)) (-Complex.log (1 - x m))
  refine hg.congr_fun ?_
  intro n
  rfl

private theorem cols' {q ξ z S : ℂ} (h : HasSum (F q ξ z) S)
    (small : ∀ m : ℕ, ‖ξ * Complex.exp z * q^(m+1)‖ < 1) :
    HasSum (fun m : ℕ => -Complex.log (1 - ξ * Complex.exp z * q^(m+1))) S := by
  have second : HasSum (fun v : ℕ × ℕ =>
      (ξ * Complex.exp z * q^(v.1+1))^v.2 / v.2) S :=
    h.prod_fiberwise (rowSum q ξ z)
  exact grouped (x := fun m => ξ * Complex.exp z * q^(m+1)) second small

private theorem bridge {q ξ z : ℂ} (h : Summable (F q ξ z)) :
    HasSum (F q ξ z) (series q ξ z) := by
  exact (congrArg (HasSum (F q ξ z)) (cols h).tsum_eq).mpr h.hasSum

private theorem product {q ξ z : ℂ} (hq : ‖q‖ < 1) (hξ : ‖ξ‖ = 1)
    (hz : ‖q‖ * Real.exp ‖z‖ < 1) :
    Summable (fun k => coeff q ξ k * z^k) ∧
      HasProd (fun m : ℕ => 1 - ξ * Complex.exp z * q^(m+1))
        (Complex.exp (-series q ξ z)) := by
  have hs := absolute hq hξ hz
  have small (m : ℕ) : ‖ξ * Complex.exp z * q^(m+1)‖ < 1 := by
    rw [norm_mul,norm_mul,hξ,one_mul,norm_pow,mul_comm]
    exact lt_of_le_of_lt (mul_le_mul
      (pow_le_of_le_one (norm_nonneg _) hq.le (Nat.succ_ne_zero _))
      (Complex.norm_exp_le_exp_norm z) (norm_nonneg _) (norm_nonneg _)) hz
  refine ⟨(cols hs).summable, ?_⟩
  have lg := cols' (bridge hs) small
  apply lg.neg.cexp.congr_fun
  intro m
  simp only [Function.comp_apply,neg_neg]
  have ne : 1 - ξ * Complex.exp z * q^(m+1) ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have hm := small m
    rw [← he,norm_one] at hm
    exact (lt_irrefl _) hm
  exact (Complex.exp_log ne).symm

theorem OMA.solution : type_of% @OMA.S_mo_269453.main := by
  intro q hq
  constructor
  · intro ξ hξ k
    have near : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖q‖ * Real.exp ‖z‖ < 1 := by
      have hc : Continuous (fun z : ℂ => ‖q‖ * Real.exp ‖z‖) :=
        continuous_const.mul (Real.continuous_exp.comp continuous_norm)
      exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using hq))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨w,hw,hw'⟩ := (near.and self_mem_nhdsWithin).exists
    have H : Summable (fun u => term q ξ k u * w^k) := (absolute hq hξ hw).prod_symm.prod_factor k
    have h0 : w ≠ 0 := hw'
    simpa only [mul_assoc,mul_inv_cancel₀ (pow_ne_zero k h0),mul_one] using
      H.mul_right (w^k)⁻¹
  intro a z ha hz
  have hp := product (ξ := Complex.exp a) hq (by simp [Complex.norm_exp,ha]) hz
  have hn := product (ξ := Complex.exp (-a)) (z := -z) hq
    (by simp [Complex.norm_exp,ha]) (by rwa [norm_neg])
  have hd := (product (ξ := 1) (z := 0) hq norm_one (by simpa using hq)).2
  have hd' := hd.mul hd
  have total := (hp.2.mul hn.2).div₀ hd'
    (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  have ratio : HasProd (factor q (a+z))
      (Complex.exp (2 * coeff q 1 0 - series q (Complex.exp a) z -
            series q (Complex.exp (-a)) (-z))) := by
    have e : series q 1 0 = coeff q 1 0 := by
      unfold series
      rw [tsum_eq_single 0]
      · simp
      · intro k hk
        simp [zero_pow hk]
    rw [e,← Complex.exp_add (-series q (Complex.exp a) z) (-series q (Complex.exp (-a)) (-z)),
      ← Complex.exp_add (-coeff q 1 0) (-coeff q 1 0),← Complex.exp_sub] at total
    rw [show 2 * coeff q 1 0 - series q (Complex.exp a) z -
            series q (Complex.exp (-a)) (-z) =
          -series q (Complex.exp a) z + -series q (Complex.exp (-a)) (-z) -
            (-coeff q 1 0 + -coeff q 1 0) by ring]
    refine total.congr_fun ?_
    intro m
    simp only [factor,neg_add,Complex.exp_add,Complex.exp_zero,one_mul,pow_two]
  exact ⟨hp.1,hn.1,ratio.multipliable,congrArg _ ratio.tprod_eq⟩
