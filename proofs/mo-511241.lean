import OMAStatements.S_mo_511241
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Sym.Card

open OMA.S_mo_511241

private lemma zpow_two_ne_one {a : ℤ} (ha : a ≠ 0) : (2 : ℂ) ^ a ≠ 1 := by
  intro h
  have hnorm : ‖(2 : ℂ) ^ a‖ = 1 := by rw [h, norm_one]
  rw [norm_zpow, Complex.norm_ofNat] at hnorm
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · have hlt' : (2 : ℝ) ^ a < (2 : ℝ) ^ (0 : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
    rw [zpow_zero] at hlt'
    linarith
  · have hgt' : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ a :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hgt
    rw [zpow_zero] at hgt'
    linarith

private lemma fixedLocus_eq_zero (n : ℕ) {a : ℤ} (ha : a ≠ 0) :
    fixedLocus n a = {0} := by
  ext x
  simp only [fixedLocus, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    have ht := hx (Units.mk0 (2 : ℂ) (by norm_num))
    simp only [onePSAction, gmAction, Units.val_zpow_eq_zpow_val, Units.val_mk0] at ht
    ext i
    have hi := congr_fun ht i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    have hmul : ((2 : ℂ) ^ a - 1) * x i = 0 := by linear_combination hi
    rcases mul_eq_zero.mp hmul with h0 | hx0
    · exact False.elim (zpow_two_ne_one ha (sub_eq_zero.mp h0))
    · exact hx0
  · rintro rfl t
    simp [onePSAction, gmAction]

private lemma hasFiberWeight_iff (n : ℕ) (a c : ℤ) (z : Fin (n + 1) → ℂ) (w : ℤ) :
    HasFiberWeight n a c z w ↔ w = a * c := by
  constructor
  · intro h
    have ht := h (Units.mk0 (2 : ℂ) (by norm_num)) 1
    simp only [linearizedAction, Units.val_zpow_eq_zpow_val, Units.val_mk0, mul_one] at ht
    rw [← zpow_mul] at ht
    have hdiff : (2 : ℂ) ^ (w - a * c) = 1 := by
      rw [zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), ← ht, div_self (zpow_ne_zero _ (by norm_num))]
    by_contra hne
    exact zpow_two_ne_one (sub_ne_zero.mpr hne) hdiff
  · rintro rfl t y
    simp only [linearizedAction, Units.val_zpow_eq_zpow_val, ← zpow_mul]

private lemma tendsto_zpow_zero_of_pos {a : ℤ} (ha : 0 < a) :
    Filter.Tendsto (fun t : ℂ => t ^ a) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
  have hcast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (le_of_lt ha)
  have hpos : 0 < a.toNat := by omega
  have hfun : (fun t : ℂ => t ^ a) = fun t : ℂ => t ^ a.toNat := by
    ext t
    conv_lhs => rw [← hcast]
    exact zpow_natCast t a.toNat
  rw [hfun]
  have hcont : Filter.Tendsto (fun t : ℂ => t ^ a.toNat) (nhds (0 : ℂ)) (nhds ((0 : ℂ) ^ a.toNat)) :=
    (continuous_pow a.toNat).tendsto 0
  rw [zero_pow (Nat.ne_of_gt hpos)] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

private lemma contractingLocus_pos (n : ℕ) {a : ℤ} (ha : 0 < a) :
    contractingLocus n a 0 = Set.univ := by
  ext x
  simp only [contractingLocus, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have h := (tendsto_zpow_zero_of_pos ha).smul (tendsto_const_nhds (x := x))
  simpa using h

private lemma nhdsWithin_zero_compl_neBot : (nhdsWithin (0 : ℂ) ({0}ᶜ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
    linarith
  · rw [Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith

private lemma contractingLocus_neg (n : ℕ) {a : ℤ} (ha : a < 0) :
    contractingLocus n a 0 = {0} := by
  ext x
  simp only [contractingLocus, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    ext i
    have hxi : Filter.Tendsto (fun t : ℂ => t ^ a * x i) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
      have h := ((continuous_apply i).tendsto 0).comp hx
      simpa [Function.comp_def, Pi.smul_apply, smul_eq_mul] using h
    have hneg : Filter.Tendsto (fun t : ℂ => t ^ (-a)) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
      tendsto_zpow_zero_of_pos (neg_pos.mpr ha)
    have hmul : Filter.Tendsto (fun t : ℂ => t ^ (-a) * (t ^ a * x i))
        (nhdsWithin 0 ({0}ᶜ)) (nhds (0 * 0)) := hneg.mul hxi
    rw [mul_zero] at hmul
    have hev : (fun t : ℂ => t ^ (-a) * (t ^ a * x i)) =ᶠ[nhdsWithin 0 ({0}ᶜ)] fun _ => x i := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
      rw [← mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, one_mul]
    have hconst : Filter.Tendsto (fun _ : ℂ => x i) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) :=
      hmul.congr' hev
    have : (nhdsWithin (0 : ℂ) ({0}ᶜ)).NeBot := nhdsWithin_zero_compl_neBot
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  · rintro rfl
    simp

private lemma hilbertMumfordSlope_of_pos {a : ℤ} (ha : 0 < a) (c : ℤ) :
    hilbertMumfordSlope a c = -(c : ℚ) := by
  have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt ha)
  have habs : (|a| : ℚ) = (a : ℚ) := by
    exact_mod_cast abs_of_pos ha
  rw [hilbertMumfordSlope, habs, Int.cast_mul]
  field_simp [ha0]

private lemma hilbertMumfordSlope_of_neg {a : ℤ} (ha : a < 0) (c : ℤ) :
    hilbertMumfordSlope a c = (c : ℚ) := by
  have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_lt ha)
  have habs : (|a| : ℚ) = -(a : ℚ) := by
    exact_mod_cast abs_of_neg ha
  rw [hilbertMumfordSlope, habs, Int.cast_mul]
  field_simp [ha0]

private lemma unstableLocus_one (n : ℕ) : unstableLocus n 1 = {0} := by
  ext x
  simp only [unstableLocus, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, ⟨z, hz, hxz⟩, hpos⟩
    rw [fixedLocus_eq_zero n ha, Set.mem_singleton_iff] at hz
    subst hz
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · rw [contractingLocus_neg n hlt, Set.mem_singleton_iff] at hxz
      exact hxz
    · rw [hilbertMumfordSlope_of_pos hgt 1] at hpos
      norm_num at hpos
  · rintro rfl
    refine ⟨-1, by norm_num, ⟨0, ?_, ?_⟩, ?_⟩
    · rw [fixedLocus_eq_zero n (by norm_num)]
      rfl
    · rw [contractingLocus_neg n (by norm_num)]
      rfl
    · rw [hilbertMumfordSlope_of_neg (by norm_num) 1]
      norm_num

private lemma unstableLocus_neg_one (n : ℕ) : unstableLocus n (-1) = Set.univ := by
  ext x
  simp only [unstableLocus, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨1, by norm_num, ⟨0, ?_, ?_⟩, ?_⟩
  · rw [fixedLocus_eq_zero n (by norm_num)]
    rfl
  · rw [contractingLocus_pos n (by norm_num)]
    trivial
  · rw [hilbertMumfordSlope_of_pos (by norm_num) (-1)]
    norm_num

private lemma eval_smul_homogeneous {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hf : f.IsHomogeneous d) (t : ℂ) (y : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (t • y) f = t ^ d * MvPolynomial.eval y f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : (∑ i : Fin (n + 1), s i) = d := by
    have hw := hf (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
    simpa using hw
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [hdeg]
  ring

private lemma eval_smul_eq_poly_eval {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℂ)
    (y : Fin (n + 1) → ℂ) (t : ℂ) :
    MvPolynomial.eval (t • y) f =
      Polynomial.eval t (∑ d ∈ Finset.range (f.totalDegree + 1),
        Polynomial.C (MvPolynomial.eval y (MvPolynomial.homogeneousComponent d f)) *
          Polynomial.X ^ d) := by
  have hdecomp : f = ∑ d ∈ Finset.range (f.totalDegree + 1),
      MvPolynomial.homogeneousComponent d f :=
    (MvPolynomial.sum_homogeneousComponent f).symm
  conv_lhs => rw [hdecomp]
  rw [map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_smul_homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous d f) t y,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

private lemma poly_eq_zero_of_eval_ne_zero {P : Polynomial ℂ}
    (hP : ∀ t : ℂ, t ≠ 0 → Polynomial.eval t P = 0) : P = 0 := by
  apply Polynomial.funext
  intro t
  by_cases ht : t = 0
  · subst ht
    by_contra h0
    have hinf : Set.Infinite {z : ℂ | Polynomial.IsRoot P z} := by
      refine Set.Infinite.mono ?_ (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ)))
      intro z hz
      exact hP z (Set.mem_sdiff_singleton.mp hz).2
    have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
    exact h0 (by simp [hP0])
  · simpa using hP t ht

private lemma equivariantPoly_eq_bot_of_neg (n : ℕ) {w : ℤ} (hw : w < 0) :
    equivariantPoly n w = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [MvPolynomial.funext_iff]
  intro y
  simp only [map_zero]
  let k : ℕ := (-w).toNat
  have hkpos : 0 < k := by omega
  have hwk : w = -(k : ℤ) := by omega
  let P : Polynomial ℂ := ∑ d ∈ Finset.range (f.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval y (MvPolynomial.homogeneousComponent d f)) * Polynomial.X ^ d
  let Q : Polynomial ℂ := Polynomial.X ^ k * P - Polynomial.C (MvPolynomial.eval y f)
  have hQ : Q = 0 := by
    apply poly_eq_zero_of_eval_ne_zero
    intro t ht
    have hfu := hf (Units.mk0 t ht) y
    simp only [gmAction, Units.val_mk0] at hfu
    rw [eval_smul_eq_poly_eval f y t] at hfu
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [hfu, hwk, zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k ht),
      one_mul, sub_self]
  have hc0 : Q.coeff 0 = 0 := by rw [hQ, Polynomial.coeff_zero]
  simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_pow_mul'] at hc0
  have h0k : ¬ (k ≤ 0) := by omega
  simp only [h0k, ↓reduceIte, zero_sub, neg_eq_zero] at hc0
  exact hc0

private lemma equivariantPoly_eq_homogeneousSubmodule (n d : ℕ) :
    equivariantPoly n (d : ℤ) = MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d := by
  ext f
  simp only [MvPolynomial.mem_homogeneousSubmodule]
  constructor
  · intro hf
    have hcomp : ∀ k : ℕ, k ≠ d → MvPolynomial.homogeneousComponent k f = 0 := by
      intro k hk
      rw [MvPolynomial.funext_iff]
      intro y
      simp only [map_zero]
      let P : Polynomial ℂ := ∑ j ∈ Finset.range (f.totalDegree + 1),
        Polynomial.C (MvPolynomial.eval y (MvPolynomial.homogeneousComponent j f)) *
          Polynomial.X ^ j
      let Q : Polynomial ℂ := P - Polynomial.C (MvPolynomial.eval y f) * Polynomial.X ^ d
      have hQ : Q = 0 := by
        apply poly_eq_zero_of_eval_ne_zero
        intro t ht
        have hfu := hf (Units.mk0 t ht) y
        simp only [gmAction, Units.val_mk0, zpow_natCast] at hfu
        rw [eval_smul_eq_poly_eval f y t] at hfu
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [hfu]
        ring
      have hck : Q.coeff k = 0 := by rw [hQ, Polynomial.coeff_zero]
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, hk, ↓reduceIte,
        sub_zero] at hck
      by_cases hkr : k ∈ Finset.range (f.totalDegree + 1)
      · have hPk : P.coeff k = MvPolynomial.eval y (MvPolynomial.homogeneousComponent k f) := by
          simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            simp [Ne.symm hjk]
          · intro hk'
            exact False.elim (hk' hkr)
        rwa [← hPk]
      · have hgt : f.totalDegree < k := by
          simp only [Finset.mem_range, not_lt] at hkr
          omega
        rw [MvPolynomial.homogeneousComponent_eq_zero k f hgt, map_zero]
    have hfeq : f = MvPolynomial.homogeneousComponent d f := by
      have hsum := (MvPolynomial.sum_homogeneousComponent f).symm
      by_cases hdr : d ∈ Finset.range (f.totalDegree + 1)
      · conv_lhs => rw [hsum]
        rw [Finset.sum_eq_single d]
        · intro k _ hkd
          exact hcomp k hkd
        · intro hd'
          exact False.elim (hd' hdr)
      · have hgt : f.totalDegree < d := by
          simp only [Finset.mem_range, not_lt] at hdr
          omega
        rw [MvPolynomial.homogeneousComponent_eq_zero d f hgt]
        conv_lhs => rw [hsum]
        refine Finset.sum_eq_zero fun k hk => ?_
        exact hcomp k (by intro h; exact hdr (h ▸ hk))
    rw [hfeq]
    exact MvPolynomial.homogeneousComponent_isHomogeneous d f
  · intro hf t y
    simp only [gmAction, zpow_natCast]
    exact eval_smul_homogeneous hf (t : ℂ) y

private lemma semistableBySections_one (n : ℕ) :
    semistableBySections n 1 = semistableLocus n 1 := by
  rw [semistableLocus, unstableLocus_one]
  ext x
  simp only [semistableBySections, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, f, hm, hf, hfx⟩ rfl
    simp only [mul_one] at hf
    have h0 := hf (Units.mk0 (2 : ℂ) (by norm_num)) 0
    simp only [gmAction, smul_zero, Units.val_mk0] at h0
    have hmul : ((2 : ℂ) ^ (m : ℤ) - 1) * MvPolynomial.eval 0 f = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp hmul with h2 | hzero
    · exact zpow_two_ne_one (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm)) (sub_eq_zero.mp h2)
    · exact hfx hzero
  · intro hx
    have hex : ∃ i : Fin (n + 1), x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    rcases hex with ⟨i, hi⟩
    refine ⟨1, MvPolynomial.X i, Nat.one_pos, ?_, ?_⟩
    · simp only [Nat.cast_one, mul_one]
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, equivariantPoly_eq_homogeneousSubmodule,
        MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_X ℂ i
    · simpa using hi

private lemma semistableBySections_neg_one (n : ℕ) :
    semistableBySections n (-1) = semistableLocus n (-1) := by
  rw [semistableLocus, unstableLocus_neg_one, Set.compl_univ]
  ext x
  simp only [semistableBySections, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro m f hm hf
  have hneg : (m : ℤ) * (-1) < 0 := by omega
  rw [equivariantPoly_eq_bot_of_neg n hneg, Submodule.mem_bot] at hf
  simp [hf]

private noncomputable def homogBasis (n d : ℕ) :
    Module.Basis { e : Fin (n + 1) →₀ ℕ // Finsupp.degree e = d } ℂ
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :=
  Module.Basis.mk
    (v := fun e => ⟨MvPolynomial.monomial e.1 (1 : ℂ), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_monomial (1 : ℂ) e.2⟩)
    (by
      rw [linearIndependent_iff']
      intro s c hc e he
      have hval : (∑ x ∈ s, c x • MvPolynomial.monomial x.1 (1 : ℂ)) = 0 := by
        have h := congrArg Subtype.val hc
        simpa [AddSubmonoidClass.coe_finsetSum] using h
      have hcoeff := congrArg (MvPolynomial.coeff e.1) hval
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
        MvPolynomial.coeff_monomial] at hcoeff
      rw [Finset.sum_eq_single e] at hcoeff
      · simpa using hcoeff
      · intro x _ hxe
        have hne : x.1 ≠ e.1 := fun h => hxe (Subtype.ext h)
        simp [hne]
      · intro he'
        exact False.elim (he' he))
    (by
      intro ⟨f, hf⟩ _
      rw [MvPolynomial.mem_homogeneousSubmodule] at hf
      have hdeg : ∀ e ∈ f.support, Finsupp.degree e = d := fun e he => by
        have hw := hf (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.degree_apply]
        simpa [Finsupp.weight_apply, Finsupp.sum] using hw
      have hsum : (⟨f, hf⟩ : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) =
          ∑ e ∈ f.support.attach,
            MvPolynomial.coeff e.1 f •
              ⟨MvPolynomial.monomial e.1 (1 : ℂ), by
                rw [MvPolynomial.mem_homogeneousSubmodule]
                exact MvPolynomial.isHomogeneous_monomial (1 : ℂ) (hdeg e.1 e.2)⟩ := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, MvPolynomial.smul_monomial,
          smul_eq_mul, mul_one]
        conv_lhs => rw [f.as_sum]
        rw [Finset.sum_attach f.support (fun s => MvPolynomial.monomial s (MvPolynomial.coeff s f))]
      rw [hsum]
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨e.1, hdeg e.1 e.2⟩, rfl⟩)

private noncomputable def finsuppSumEquivSym (n d : ℕ) :
    { e : Fin (n + 1) →₀ ℕ // Finsupp.degree e = d } ≃ Sym (Fin (n + 1)) d where
  toFun e := ⟨e.1.toMultiset, by
    rw [Finsupp.card_toMultiset]
    exact e.2⟩
  invFun s := ⟨Finsupp.equivFunOnFinite.symm (fun i => s.1.count i), by
    change (Finsupp.equivFunOnFinite.symm (fun i => s.1.count i)).sum (fun _ k => k) = d
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hcard : ∑ i : Fin (n + 1), (Finsupp.equivFunOnFinite.symm fun i => s.1.count i) i =
        Multiset.card s.1 := by
      simp
    exact hcard.trans s.2⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    simp [Finsupp.count_toMultiset]
  right_inv s := by
    apply Subtype.ext
    ext i
    simp [Finsupp.count_toMultiset]

private lemma finrank_homogeneousSubmodule (n d : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) =
      Nat.choose (d + n) n := by
  let : Fintype { e : Fin (n + 1) →₀ ℕ // Finsupp.degree e = d } :=
    Fintype.ofEquiv (Sym (Fin (n + 1)) d) (finsuppSumEquivSym n d).symm
  rw [Module.finrank_eq_card_basis (homogBasis n d),
    Fintype.card_congr (finsuppSumEquivSym n d),
    Sym.card_sym_eq_multichoose, Nat.multichoose_eq, Fintype.card_fin]
  have hsub : n + 1 + d - 1 = d + n := by omega
  rw [hsub, Nat.choose_symm_add]

private lemma filter_lt_insert_card {n : ℕ} (S : Finset (Fin (n + 1))) {i j : Fin (n + 1)}
    (hi : i ∉ S) :
    ((insert i S).filter (· < j)).card =
      (S.filter (· < j)).card + if i < j then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [hi]
  · simp

private lemma koszulDiff_comp_koszulDiff (n : ℕ) (x : Fin (n + 1) → ℂ) :
    (koszulDiff n x).comp (koszulDiff n x) = 0 := by
  apply LinearMap.ext
  intro v
  ext S
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, koszulDiff,
    LinearMap.coe_mk, AddHom.coe_mk]
  let f : Fin (n + 1) × Fin (n + 1) → ℂ := fun p =>
    if p.1 ∈ S then 0
    else if p.2 ∈ insert p.1 S then 0
    else ((-1 : ℂ) ^ (S.filter (· < p.1)).card) *
      ((-1 : ℂ) ^ ((insert p.1 S).filter (· < p.2)).card) *
      x p.1 * x p.2 * v (insert p.2 (insert p.1 S))
  have hrew : (∑ i : Fin (n + 1),
      if i ∈ S then (0 : ℂ)
      else ((-1 : ℂ) ^ (S.filter (· < i)).card) * x i *
        ∑ j : Fin (n + 1), if j ∈ insert i S then 0
          else ((-1 : ℂ) ^ ((insert i S).filter (· < j)).card) * x j * v (insert j (insert i S))) =
      ∑ p : Fin (n + 1) × Fin (n + 1), f p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [f, hi]
    · simp only [f, hi, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  rw [hrew]
  have hanti : ∀ p : Fin (n + 1) × Fin (n + 1), f p + f p.swap = 0 := by
    rintro ⟨i, j⟩
    simp only [Prod.swap_prod_mk, f]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [hi, hj]
      · have hij : i ∈ insert j S := Finset.mem_insert_of_mem hi
        simp [hi, hj, hij]
    · by_cases hj : j ∈ S
      · have hji : j ∈ insert i S := Finset.mem_insert_of_mem hj
        simp [hi, hj, hji]
      · by_cases hij : i = j
        · subst hij
          simp [hi]
        · have hji : j ∉ insert i S := by simp [hj, Ne.symm hij]
          have hij' : i ∉ insert j S := by simp [hi, hij]
          simp only [hi, hj, hji, hij', ↓reduceIte]
          rw [filter_lt_insert_card S hi, filter_lt_insert_card S hj,
            Finset.insert_comm j i S]
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
            simp only [hlt, hnot, ↓reduceIte, add_zero, pow_succ]
            ring
          · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
            simp only [hgt, hnot, ↓reduceIte, add_zero, pow_succ]
            ring
  have hsum : (∑ p : Fin (n + 1) × Fin (n + 1), f p) +
      (∑ p : Fin (n + 1) × Fin (n + 1), f p.swap) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ => hanti p
  have hswap : (∑ p : Fin (n + 1) × Fin (n + 1), f p.swap) =
      ∑ p : Fin (n + 1) × Fin (n + 1), f p :=
    Equiv.sum_comp (Equiv.prodComm (Fin (n + 1)) (Fin (n + 1))) f
  rw [hswap] at hsum
  linear_combination hsum / 2

private noncomputable def koszulHomotopy (n : ℕ) (x : Fin (n + 1) → ℂ) (i₀ : Fin (n + 1)) :
    (Finset (Fin (n + 1)) → ℂ) →ₗ[ℂ] (Finset (Fin (n + 1)) → ℂ) where
  toFun v S :=
    if i₀ ∈ S then (x i₀)⁻¹ * ((-1 : ℂ) ^ (S.filter (· < i₀)).card) * v (S.erase i₀)
    else 0
  map_add' v w := by
    ext S
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r v := by
    ext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma koszulDiff_homotopy (n : ℕ) {x : Fin (n + 1) → ℂ} {i₀ : Fin (n + 1)}
    (hx : x i₀ ≠ 0) :
    (koszulDiff n x).comp (koszulHomotopy n x i₀) +
      (koszulHomotopy n x i₀).comp (koszulDiff n x) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  ext S
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply,
    koszulDiff, koszulHomotopy, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi₀ : i₀ ∈ S
  · have herase_lt : ((S.erase i₀).filter (· < i₀)).card = (S.filter (· < i₀)).card := by
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hkS⟩, hlt⟩ => ⟨hkS, hlt⟩, fun ⟨hkS, hlt⟩ => ⟨⟨ne_of_lt hlt, hkS⟩, hlt⟩⟩
    have hterm_i₀ :
        (x i₀)⁻¹ * ((-1 : ℂ) ^ (S.filter (· < i₀)).card) *
          (if i₀ ∈ S.erase i₀ then (0 : ℂ)
            else ((-1 : ℂ) ^ ((S.erase i₀).filter (· < i₀)).card) * x i₀ *
              v (insert i₀ (S.erase i₀))) = v S := by
      rw [if_neg (Finset.notMem_erase i₀ S), herase_lt, Finset.insert_erase hi₀]
      have hsign : ((-1 : ℂ) ^ (S.filter (· < i₀)).card) * ((-1 : ℂ) ^ (S.filter (· < i₀)).card) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (x i₀)⁻¹ * ((-1 : ℂ) ^ (S.filter (· < i₀)).card) *
            (((-1 : ℂ) ^ (S.filter (· < i₀)).card) * x i₀ * v S)
          = ((x i₀)⁻¹ * x i₀) *
              (((-1 : ℂ) ^ (S.filter (· < i₀)).card) * ((-1 : ℂ) ^ (S.filter (· < i₀)).card)) * v S := by ring
        _ = v S := by rw [inv_mul_cancel₀ hx, hsign, one_mul, one_mul]
    rw [if_pos hi₀, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i₀]
    · simp only [hi₀, ↓reduceIte, zero_add]
      exact hterm_i₀
    · intro i _ hii₀
      by_cases hi : i ∈ S
      · have hi' : i ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨hii₀, hi⟩
        simp [hi, hi']
      · have hi' : i ∉ S.erase i₀ := fun h => hi (Finset.mem_of_mem_erase h)
        have hi₀_ins : i₀ ∈ insert i S := Finset.mem_insert_of_mem hi₀
        simp only [hi, hi', hi₀_ins, ↓reduceIte]
        have hins_erase : (insert i S).erase i₀ = insert i (S.erase i₀) :=
          Finset.erase_insert_of_ne hii₀
        rw [hins_erase, filter_lt_insert_card S hi]
        have herase_i : ((S.erase i₀).filter (· < i)).card + (if i₀ < i then 1 else 0) =
            (S.filter (· < i)).card := by
          have h := filter_lt_insert_card (S.erase i₀) (Finset.notMem_erase i₀ S) (j := i)
          rw [Finset.insert_erase hi₀] at h
          exact h.symm
        rcases lt_or_gt_of_ne hii₀ with hlt | hgt
        · have hnot : ¬ i₀ < i := not_lt.mpr (le_of_lt hlt)
          simp only [hlt, hnot, ↓reduceIte, add_zero] at herase_i ⊢
          rw [herase_i, pow_succ]
          ring
        · have hnot : ¬ i < i₀ := not_lt.mpr (le_of_lt hgt)
          simp only [hgt, hnot, ↓reduceIte, add_zero] at herase_i ⊢
          rw [← herase_i, pow_succ]
          ring
    · intro h
      exact False.elim (h (Finset.mem_univ i₀))
  · rw [if_neg hi₀, add_zero, Finset.sum_eq_single i₀]
    · have hi₀_ins : i₀ ∈ insert i₀ S := Finset.mem_insert_self i₀ S
      have hins_lt : ((insert i₀ S).filter (· < i₀)).card = (S.filter (· < i₀)).card := by
        rw [Finset.filter_insert, if_neg (lt_irrefl i₀)]
      rw [if_neg hi₀, if_pos hi₀_ins, hins_lt, Finset.erase_insert hi₀]
      have hsign : ((-1 : ℂ) ^ (S.filter (· < i₀)).card) * ((-1 : ℂ) ^ (S.filter (· < i₀)).card) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc ((-1 : ℂ) ^ (S.filter (· < i₀)).card) * x i₀ *
            ((x i₀)⁻¹ * ((-1 : ℂ) ^ (S.filter (· < i₀)).card) * v S)
          = (x i₀ * (x i₀)⁻¹) *
              (((-1 : ℂ) ^ (S.filter (· < i₀)).card) * ((-1 : ℂ) ^ (S.filter (· < i₀)).card)) * v S := by ring
        _ = v S := by rw [mul_inv_cancel₀ hx, hsign, one_mul, one_mul]
    · intro i _ hii₀
      have hi₀_not : i₀ ∉ insert i S := by simp [hi₀, Ne.symm hii₀]
      simp [hi₀_not]
    · intro h
      exact False.elim (h (Finset.mem_univ i₀))

theorem OMA.solution : type_of% @OMA.S_mo_511241.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact fixedLocus_eq_zero n ha
  · intro a c z w
    exact hasFiberWeight_iff n a c z w
  · intro a ha
    exact contractingLocus_pos n ha
  · intro a ha
    exact contractingLocus_neg n ha
  · refine ⟨?_, ?_, ?_, unstableLocus_one n, ?_, semistableBySections_one n⟩
    · rw [hilbertMumfordSlope_of_pos (by norm_num) 1]
      norm_num
    · rw [hilbertMumfordSlope_of_neg (by norm_num) 1]
      norm_num
    · intro a ha
      rw [hilbertMumfordSlope_of_neg (a := -1) (by norm_num) 1]
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · rw [hilbertMumfordSlope_of_neg hlt 1]
      · rw [hilbertMumfordSlope_of_pos hgt 1]
        norm_num
    · rw [semistableLocus, unstableLocus_one]
  · refine ⟨?_, ?_, ?_, unstableLocus_neg_one n, ?_, semistableBySections_neg_one n⟩
    · rw [hilbertMumfordSlope_of_pos (by norm_num) (-1)]
      norm_num
    · rw [hilbertMumfordSlope_of_neg (by norm_num) (-1)]
      norm_num
    · intro a ha
      rw [hilbertMumfordSlope_of_pos (a := 1) (by norm_num) (-1)]
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · rw [hilbertMumfordSlope_of_neg hlt (-1)]
        norm_num
      · rw [hilbertMumfordSlope_of_pos hgt (-1)]
    · rw [semistableLocus, unstableLocus_neg_one, Set.compl_univ]
  · intro t
    simp only [normalActionMap, LinearMap.det_smul, LinearMap.det_id, mul_one,
      Module.finrank_pi, Fintype.card_fin]
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    omega
  · refine ⟨?_, ?_⟩
    · ext k
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    · simp only [Int.card_Ico, sub_zero]
      omega
  · refine ⟨koszulDiff_comp_koszulDiff n, ?_, ?_⟩
    · intro x hx
      rw [semistableLocus, unstableLocus_one, Set.mem_compl_iff, Set.mem_singleton_iff] at hx
      have hex : ∃ i₀ : Fin (n + 1), x i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      rcases hex with ⟨i₀, hi₀⟩
      exact ⟨koszulHomotopy n x i₀, koszulDiff_homotopy n hi₀⟩
    · ext v S
      simp [koszulDiff]
  · intro i j
    refine ⟨?_, ?_, ?_⟩
    · intro hij
      exact equivariantPoly_eq_bot_of_neg n (by omega)
    · intro hij
      subst hij
      rw [sub_self, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
        equivariantPoly_eq_homogeneousSubmodule, finrank_homogeneousSubmodule]
      simp
    · intro hji
      have hcast : (i : ℤ) - (j : ℤ) = ((i.1 - j.1 : ℕ) : ℤ) := by omega
      rw [hcast, equivariantPoly_eq_homogeneousSubmodule, finrank_homogeneousSubmodule]

